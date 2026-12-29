//! Types, actions, commands and JSON output as WasmGC code.

use crate::runtime::{self as rt, count_loop};
use entia_check::core::{Dimension, Field, Ty};
use entia_check::run::{
    ArithOp, Expr, FnStmt, Function as RunFunction, OrderOp, Program, Role, export_name,
    state_of_case,
};
use entia_diagnostics::unmarked;
use std::collections::{HashMap, HashSet};
use wasm_encoder::{
    BlockType, CodeSection, CompositeInnerType, CompositeType, ConstExpr, DataCountSection,
    DataSection, EntityType, ExportKind, ExportSection, FieldType, Function, FunctionSection,
    GlobalSection, GlobalType, HeapType, ImportSection, Instruction as I, MemArg, MemArgTarget,
    MemorySection, MemoryType, Module, NameMap, NameSection, RefType, StorageType, StructType,
    SubType, TypeSection, ValType,
};

/// `array (mut i8)`: text.
pub const BYTES: u32 = 0;
/// `struct (mut (ref $bytes)) (mut i32)`: a growable buffer.
pub const BUF: u32 = 1;
const BOX_I32: u32 = 2;
const BOX_I64: u32 = 3;
/// `struct (ref null any) i32`: an aggregate the run made, as it is now, and
/// how the result writes it (SPEC.md §12.4).
pub const MADE: u32 = 4;
/// `array (mut (ref null $made))`: every one the run made, in the order
/// they were made; null for one that a store took or that was deleted.
pub const MADES: u32 = 5;
/// `struct i32 (ref null $made) (ref null $undo)`: what the one with this
/// number was before a change, and the change before that one.
pub const UNDO: u32 = 6;
const FIXED_TYPES: u32 = 7;

/// The global that says how many aggregates the run made.
pub const MADE_COUNT: u32 = 10;
/// The global that says in how many calls after a `try` the run is.
pub const TRYING: u32 = 11;
/// The global that holds the aggregates the run made, a [`MADES`].
pub const MADE_ALL: u32 = 12;
/// The global that holds the last change of one of them in a call after a
/// `try`, an [`UNDO`].
pub const MADE_UNDO: u32 = 13;

/// The type of every reference.
const ANY: HeapType = HeapType::Abstract {
    shared: false,
    ty: wasm_encoder::AbstractHeapType::Any,
};
/// The global that holds the failure of the action that just failed.
const FAIL: u32 = 0;
/// The most items a list literal puts on the stack at once.
const LIST_ON_STACK: usize = 16;
/// How deep the calls of a function run may nest (SPEC.md §12.8).
pub const CALL_DEPTH: i32 = 1000;
/// The failure global: a number went out of range, or the calls nested
/// too deep.
const FAILED_TOO_DEEP: i32 = 2;
/// The failure global: a value a command can catch (SPEC.md §7.60), which
/// is in the global of its own.
const FAILED_VALUE: i32 = 3;
/// The failure global, from this number on: in a module that checks the
/// rules of constants, the check with number `global - FAILED_BROKEN`
/// found its rule false (SPEC.md §7.42.6.2).
const FAILED_BROKEN: i32 = 16;

/// A rule that the run of a constant checks where the constant's body
/// gets to one of its places (SPEC.md §7.42.6.2): what the proofs would
/// otherwise prove there.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Check {
    /// The constant, by its index among the program's functions.
    pub function: usize,
    /// The place, among the function's sites.
    pub site: usize,
    pub rule: CheckedRule,
}

/// The rule a check is about.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CheckedRule {
    /// The invariant `name` of the value or refinement `value`.
    Invariant { value: String, name: String },
    /// The rule `name` of what `function` requires.
    Requires { function: String, name: String },
}

mod bodies;
mod failures;
mod made;
mod results;
mod stores;

use failures::END_OF_INPUT;

/// The functions a module may import (SPEC.md §7.26.6, §7.28.7), in this
/// order: module, name, parameters, results.
const IMPORTS: [(&str, &str, &[ValType], &[ValType]); 34] = [
    ("Console", "write", &[ValType::I32], &[]),
    ("Console", "prompt", &[ValType::I32], &[]),
    ("Console", "read", &[], &[ValType::I32]),
    (
        "entia",
        "argument",
        &[ValType::I32, ValType::I32],
        &[ValType::I32],
    ),
    // The stores, in the order of `STORES`: insert, save, get, all, delete,
    // change.
    ("FileDb", "insert", &[ValType::I32], &[ValType::I64]),
    ("FileDb", "save", &[ValType::I32], &[]),
    ("FileDb", "get", &[ValType::I32], &[ValType::I32]),
    ("FileDb", "all", &[ValType::I32], &[ValType::I32]),
    ("FileDb", "delete", &[ValType::I32], &[ValType::I32]),
    ("FileDb", "change", &[ValType::I32], &[]),
    ("MemoryDb", "insert", &[ValType::I32], &[ValType::I64]),
    ("MemoryDb", "save", &[ValType::I32], &[]),
    ("MemoryDb", "get", &[ValType::I32], &[ValType::I32]),
    ("MemoryDb", "all", &[ValType::I32], &[ValType::I32]),
    ("MemoryDb", "delete", &[ValType::I32], &[ValType::I32]),
    ("MemoryDb", "change", &[ValType::I32], &[]),
    // The cursor on what a store gave.
    ("entia", "enter", &[ValType::I32], &[]),
    ("entia", "item", &[ValType::I32], &[]),
    ("entia", "leave", &[], &[]),
    ("entia", "int", &[], &[ValType::I64]),
    ("entia", "bool", &[], &[ValType::I32]),
    ("entia", "isNull", &[], &[ValType::I32]),
    ("entia", "text", &[], &[ValType::I32]),
    ("entia", "count", &[], &[ValType::I32]),
    ("entia", "broken", &[], &[]),
    // The `commit` of an effect that has one (SPEC.md §7.32.2), run when a
    // command that uses it ends well.
    ("FileDb", "commit", &[], &[]),
    ("MemoryDb", "commit", &[], &[]),
    // What the stores hold is kept in mind, and got back or not (SPEC.md
    // §7.60.5).
    ("entia", "mark", &[], &[]),
    ("entia", "undo", &[], &[]),
    ("entia", "keep", &[], &[]),
    // The name of the one member of what the cursor is on: the case a
    // choice was written as (SPEC.md §7.29.6).
    ("entia", "case", &[], &[ValType::I32]),
    // A text that says a value of one of these types, in its one form.
    ("entia", "decimal", &[], &[ValType::I32]),
    ("entia", "date", &[], &[ValType::I32]),
    ("entia", "instant", &[], &[ValType::I32]),
];
const WRITE: usize = 0;
const PROMPT: usize = 1;
const READ: usize = 2;
const ARGUMENT: usize = 3;
const STORE_IMPORTS: usize = 4;
const IMPORT_ENTER: usize = 16;
const IMPORT_ITEM: usize = 17;
const IMPORT_LEAVE: usize = 18;
const IMPORT_INT: usize = 19;
const IMPORT_BOOL: usize = 20;
const IMPORT_IS_NULL: usize = 21;
const IMPORT_TEXT: usize = 22;
const IMPORT_COUNT: usize = 23;
const IMPORT_BROKEN: usize = 24;
const IMPORT_MARK: usize = 27;
const IMPORT_UNDO: usize = 28;
const IMPORT_KEEP: usize = 29;
const IMPORT_CASE: usize = 30;
const IMPORT_DECIMAL: usize = 31;
const IMPORT_DATE: usize = 32;
const IMPORT_INSTANT: usize = 33;
/// A call of import `k` is written `Call(IMPORTED + k)` until the module is
/// finished: the imports come first in the index space, and only those
/// used are imported.
const IMPORTED: u32 = u32::MAX - 64;

pub fn heap(index: u32) -> HeapType {
    HeapType::Concrete(index)
}

/// A non-null reference to a type.
pub fn rf(index: u32) -> ValType {
    ValType::Ref(RefType {
        nullable: false,
        heap_type: heap(index),
    })
}

pub fn nullable(ty: ValType) -> ValType {
    match ty {
        ValType::Ref(r) => ValType::Ref(RefType {
            nullable: true,
            heap_type: r.heap_type,
        }),
        other => other,
    }
}

fn is_nullable(ty: ValType) -> bool {
    matches!(ty, ValType::Ref(r) if r.nullable)
}

fn heap_of(ty: ValType) -> HeapType {
    match ty {
        ValType::Ref(r) => r.heap_type,
        _ => unreachable!("a reference type"),
    }
}

fn struct_type(fields: Vec<(ValType, bool)>, supertype: Option<u32>, is_final: bool) -> SubType {
    SubType {
        is_final,
        supertype_idxs: supertype.into_iter().collect(),
        composite_type: CompositeType {
            inner: CompositeInnerType::Struct(StructType {
                fields: fields
                    .into_iter()
                    .map(|(ty, mutable)| FieldType {
                        element_type: StorageType::Val(ty),
                        mutable,
                    })
                    .collect(),
            }),
            shared: false,
            descriptor: None,
            describes: None,
        },
    }
}

fn array_type(element_type: StorageType) -> SubType {
    SubType {
        is_final: true,
        supertype_idxs: Vec::new(),
        composite_type: CompositeType {
            inner: CompositeInnerType::Array(wasm_encoder::ArrayType(FieldType {
                element_type,
                mutable: true,
            })),
            shared: false,
            descriptor: None,
            describes: None,
        },
    }
}

fn get(struct_type_index: u32, field_index: u32) -> I<'static> {
    I::StructGet {
        struct_type_index,
        field_index,
    }
}

/// A function body under construction. A local of a non-null reference
/// type is declared nullable and read through `get`, which asserts it.
pub struct Fb {
    params: u32,
    locals: Vec<ValType>,
    asserted: Vec<bool>,
    code: Vec<I<'static>>,
    /// In the call after a `try`: the place in the code of the block that a
    /// failure leaves, to what catches it (SPEC.md §7.60.5).
    caught: Option<usize>,
    /// The step of the run the code belongs to, and what it is called
    /// (SPEC.md §12.4): the local with its number.
    step: Option<(u32, String)>,
}

impl Fb {
    pub fn new(params: u32) -> Self {
        Fb {
            params,
            locals: Vec::new(),
            asserted: Vec::new(),
            code: Vec::new(),
            caught: None,
            step: None,
        }
    }

    /// A branch out of the block that starts at `start` in the code.
    fn out_of(&mut self, start: usize) {
        let open = |i: &I<'_>| matches!(i, I::Block(_) | I::Loop(_) | I::If(_));
        let opened = self.code[start..].iter().filter(|i| open(i)).count();
        let ended = (self.code[start..].iter())
            .filter(|i| matches!(i, I::End))
            .count();
        self.op(I::Br((opened - ended - 1) as u32));
    }

    pub fn local(&mut self, ty: ValType) -> u32 {
        self.asserted
            .push(!is_nullable(ty) && matches!(ty, ValType::Ref(_)));
        self.locals.push(nullable(ty));
        self.params + self.locals.len() as u32 - 1
    }

    pub fn op(&mut self, instruction: I<'static>) {
        self.code.push(instruction);
    }

    pub fn ops(&mut self, instructions: impl IntoIterator<Item = I<'static>>) {
        self.code.extend(instructions);
    }

    pub fn get(&mut self, local: u32) {
        self.op(I::LocalGet(local));
        if local >= self.params && self.asserted[(local - self.params) as usize] {
            self.op(I::RefAsNonNull);
        }
    }

    fn set(&mut self, local: u32) {
        self.op(I::LocalSet(local));
    }
}

struct Func {
    name: String,
    params: Vec<ValType>,
    results: Vec<ValType>,
    body: Option<Fb>,
}

/// The layout of an aggregate or an entity as a struct: the fields, then
/// one reference per dimension. `dim_base[d]` is the type of dimension `d`; its state `s` is
/// the subtype `dim_base[d] + 1 + s`.
#[derive(Clone)]
struct Shape {
    ty: u32,
    fields: Vec<Field>,
    dims: Vec<Dimension>,
    dim_base: Vec<u32>,
    /// The stores whose it may be, by their places in `STORES`. A slot says
    /// which one's it is, by its place from 1, or 0 (SPEC.md §7.28.2); only an
    /// aggregate a store of the program may hold has one.
    stores: Vec<usize>,
    /// Whether it is an aggregate: its last slot is then its number among
    /// those the run made, from 1, and 0 for one a store gave (SPEC.md
    /// §12.4). A constructor sets it where it gives the aggregate, and every
    /// change keeps it.
    numbered: bool,
}

impl Shape {
    /// The slot that says which store's it is.
    fn store_slot(&self) -> u32 {
        (self.fields.len() + self.dims.len()) as u32
    }

    fn field_slot(&self, field: usize) -> u32 {
        field as u32
    }

    fn dim_slot(&self, dim: usize) -> u32 {
        (self.fields.len() + dim) as u32
    }

    /// The slot of its number among the aggregates the run made.
    fn number_slot(&self) -> u32 {
        self.store_slot() + u32::from(!self.stores.is_empty())
    }

    fn slots(&self) -> u32 {
        self.number_slot() + u32::from(self.numbered)
    }

    /// Makes one of the slots pushed before, which no store holds and which
    /// has no number yet.
    fn made(&self, f: &mut Fb) {
        for _ in self.store_slot()..self.slots() {
            f.op(I::I32Const(0));
        }
        f.op(I::StructNew(self.ty));
    }
}

/// What a generated helper is for; the key of the lazily made functions.
#[derive(Clone, PartialEq, Eq, Hash)]
enum Helper {
    Json(Ty),
    Eq(Ty, bool),
    JsonAggregate(usize),
    /// An `Unidentified<...>` of the aggregate: every member but its
    /// identity (SPEC.md §7.34, §12.4).
    JsonUnidentified(usize),
    /// An aggregate that declares its identity, as a store keeps it: the
    /// identity's field named in place of an id (SPEC.md §7.33.6).
    JsonKept(usize),
    /// The dimension `d` of an aggregate (`true`) or an entity, by index.
    JsonDim(bool, usize, usize),
    /// Reads what the host's cursor is on (SPEC.md §7.28.7).
    Read(Ty),
    ReadAggregate(usize),
    ReadDim(bool, usize, usize),
    /// Checks a value an operation gave against every invariant of its
    /// type, which has its refinements (SPEC.md §7.37).
    Check(Ty),
}

struct Gen<'p> {
    program: &'p Program,
    types: Vec<Option<SubType>>,
    arrays: HashMap<ValType, u32>,
    boxes: HashMap<ValType, u32>,
    values: Vec<u32>,
    /// Per choice, its struct: the index of its case, then per case an
    /// option of the case's value (SPEC.md §7.29.6).
    choices: Vec<u32>,
    entities: Vec<Shape>,
    aggregates: Vec<Shape>,
    funcs: Vec<Func>,
    helpers: HashMap<Helper, u32>,
    pending: Vec<(Helper, u32)>,
    data: Vec<u8>,
    texts: HashMap<Vec<u8>, u32>,
    /// The constructors, actions and deletions, by owner and name.
    bodies: HashMap<(String, String), (u32, bodies::Kind)>,
    /// Per function of the program, its WebAssembly function.
    functions: Vec<u32>,
    /// The function that writes the aggregates of a run's result (SPEC.md
    /// §12.4), once made.
    held_json: Option<u32>,
    /// The inner function of each command, by its index
    /// (SPEC.md §7.52.6).
    command_inner: Vec<u32>,
    /// The function that copies text in from memory, once made.
    mem_in: Option<u32>,
    /// The array type of the texts of deferred `Console.write` calls,
    /// once a command defers one (SPEC.md §7.32.3); the global that holds
    /// them follows the depth global.
    deferred: Option<u32>,
    /// The function that reads a text as an `Int`, once made.
    parse_int: Option<u32>,
    /// Per refinement rule (by its index among the invariants) the
    /// function that checks it, once made.
    rules: HashMap<usize, u32>,
    /// Per invariant of an aggregate or an entity, by its place among the
    /// `bodies`, the function that checks it, once made.
    body_rules: HashMap<(usize, usize), u32>,
    /// While a constructor, an action or a deletion is made, how it ends.
    after: Option<bodies::After>,
    /// The items around the expression being made, each in its local: the
    /// parameters that come before the function's own.
    items: Vec<(u32, Ty)>,
    /// The constants whose run checks their rules (SPEC.md §7.42.6.2), by
    /// name, with their index among the functions; empty in a module
    /// that is built or run.
    checked: HashMap<String, usize>,
    /// Whether what a run gives is read back as a value (`compile_constants`).
    read_back: bool,
    /// The checks made so far, by their number.
    checks: Vec<Check>,
    /// Per function and rule it requires, the function that tests it.
    requires_fns: HashMap<(usize, usize), u32>,
}

/// The module of `program` with an export for every command and function
/// that can be run.
pub fn compile(program: &Program) -> Vec<u8> {
    compile_with(program, &[], None, false).0
}

/// The module of `program` to run the exports `run` only: it holds the functions
/// those use, so machine code is made for no others.
pub fn compile_to_run(program: &Program, run: &[&str]) -> Vec<u8> {
    compile_with(program, &[], Some(run), false).0
}

/// As `compile_to_run`, for constants, whose values are read back (SPEC.md §7.42.6):
/// an option that holds an option is written as a list of it, since `none` and
/// an option that holds `none` are both `null` otherwise (§12.4).
pub fn compile_constants(program: &Program, run: &[&str]) -> Vec<u8> {
    compile_with(program, &[], Some(run), true).0
}

/// The module of `program` to run the functions `checked` only (constants, by
/// index), in which the run of each checks, where its body gets to one of its places,
/// the rule the proofs would prove there (SPEC.md §7.42.6.2). The first
/// that is false ends the run: it fails with `BrokenRule` and the number
/// of its check among those returned. Values are written as `compile_constants` does.
pub fn compile_checked(program: &Program, checked: &[usize]) -> (Vec<u8>, Vec<Check>) {
    let run: Vec<String> = (checked.iter())
        .filter_map(|&k| export_name(&program.functions[k].name))
        .collect();
    let run: Vec<&str> = run.iter().map(String::as_str).collect();
    compile_with(program, checked, Some(&run), true)
}

/// With only the exports `run`, or all of them.
fn compile_with(
    program: &Program,
    checked: &[usize],
    run: Option<&[&str]>,
    read_back: bool,
) -> (Vec<u8>, Vec<Check>) {
    let mut g = Gen {
        program,
        types: Vec::new(),
        arrays: HashMap::new(),
        boxes: HashMap::new(),
        values: Vec::new(),
        choices: Vec::new(),
        entities: Vec::new(),
        aggregates: Vec::new(),
        funcs: Vec::new(),
        helpers: HashMap::new(),
        pending: Vec::new(),
        data: Vec::new(),
        texts: HashMap::new(),
        bodies: HashMap::new(),
        functions: Vec::new(),
        held_json: None,
        command_inner: Vec::new(),
        mem_in: None,
        deferred: None,
        parse_int: None,
        rules: HashMap::new(),
        body_rules: HashMap::new(),
        after: None,
        items: Vec::new(),
        checked: checked
            .iter()
            .map(|&k| (program.functions[k].name.clone(), k))
            .collect(),
        checks: Vec::new(),
        read_back,
        requires_fns: HashMap::new(),
    };
    g.declare_types();
    for (name, params, results, body) in rt::functions() {
        g.funcs.push(Func {
            name: name.to_string(),
            params,
            results,
            body: Some(body),
        });
    }
    g.declare_bodies();
    // Before the bodies: their expressions may call functions.
    g.declare_functions();
    g.define_bodies();
    g.define_functions();
    let mut exports = Vec::new();
    for (k, function) in program.functions.iter().enumerate() {
        if function.params.is_empty()
            && let Some(name) = export_name(&function.name)
        {
            let index = g.function_entry(k, &name);
            exports.push((name, index));
        }
    }
    // The inner functions first: commands call each other (SPEC.md
    // §7.52.6).
    for command in &program.commands {
        let params: Vec<ValType> = command.params.iter().map(|p| g.rep(&p.ty)).collect();
        let index = g.funcs.len() as u32;
        let results = vec![g.rep(&command.result)];
        g.funcs.push(Func {
            name: format!("command {}", command.name),
            params,
            results,
            body: None,
        });
        g.command_inner.push(index);
    }
    for k in 0..program.commands.len() {
        // Only a command whose arguments can be read from outside runs
        // from outside (SPEC.md §7.52.1).
        if let Some(index) = g.effect_command(k) {
            exports.push((program.commands[k].name.clone(), index));
        }
    }
    let stores = |s: &FnStmt| matches!(s, FnStmt::Store { .. });
    if (program.commands.iter()).any(|c| g.somewhere(&c.body, &stores)) {
        let mut f = Fb::new(0);
        f.ops([
            I::GlobalGet(g.trace_global()),
            I::RefAsNonNull,
            I::Call(rt::OUT),
        ]);
        exports.push((crate::TRACE.to_string(), g.funcs.len() as u32));
        g.funcs.push(Func {
            name: "trace".to_string(),
            params: Vec::new(),
            results: vec![ValType::I32],
            body: Some(f),
        });
    }
    while let Some((helper, index)) = g.pending.pop() {
        let body = g.helper(&helper);
        g.funcs[index as usize].body = Some(body);
    }
    let checks = std::mem::take(&mut g.checks);
    if let Some(run) = run {
        // The host calls `TRACE` whatever it runs.
        exports.retain(|(name, _)| name == crate::TRACE || run.contains(&name.as_str()));
    }
    let imports = g.keep_used(&mut exports);
    (g.finish(&exports, imports), checks)
}

impl Gen<'_> {
    // ---- types ------------------------------------------------------------

    fn reserve(&mut self) -> u32 {
        self.types.push(None);
        self.types.len() as u32 - 1
    }

    fn declare_types(&mut self) {
        let program = self.program;
        self.types = vec![
            Some(array_type(StorageType::I8)),
            Some(struct_type(
                vec![(rf(BYTES), true), (ValType::I32, true)],
                None,
                true,
            )),
            Some(struct_type(vec![(ValType::I32, false)], None, true)),
            Some(struct_type(vec![(ValType::I64, false)], None, true)),
            Some(struct_type(
                vec![
                    (ValType::Ref(RefType::ANYREF), false),
                    (ValType::I32, false),
                ],
                None,
                true,
            )),
            Some(array_type(StorageType::Val(nullable(rf(MADE))))),
            Some(struct_type(
                vec![
                    (ValType::I32, false),
                    (nullable(rf(MADE)), false),
                    (nullable(rf(UNDO)), false),
                ],
                None,
                true,
            )),
        ];
        debug_assert_eq!(self.types.len() as u32, FIXED_TYPES);
        // Indices first: types refer to each other in any order.
        self.values = program.values.iter().map(|_| self.reserve()).collect();
        self.choices = program.choices.iter().map(|_| self.reserve()).collect();
        let dims = |g: &mut Self, dims: &[Dimension]| -> Vec<u32> {
            dims.iter()
                .map(|d| {
                    let base = g.reserve();
                    for _ in &d.states {
                        g.reserve();
                    }
                    base
                })
                .collect()
        };
        for entity in &program.entities {
            let ty = self.reserve();
            let dim_base = dims(self, &entity.dims);
            self.entities.push(Shape {
                ty,
                fields: entity.fields.clone(),
                dims: entity.dims.clone(),
                dim_base,
                stores: Vec::new(),
                numbered: false,
            });
        }
        for aggregate in &program.aggregates {
            let ty = self.reserve();
            let dim_base = dims(self, &aggregate.dims);
            self.aggregates.push(Shape {
                ty,
                fields: aggregate.fields.clone(),
                dims: aggregate.dims.clone(),
                dim_base,
                stores: stores::that_hold(program, &aggregate.name),
                numbered: true,
            });
        }
        // Then the definitions.
        for (value, index) in program.values.iter().zip(self.values.clone()) {
            let fields = value.fields.iter().map(|f| (self.rep(&f.ty), false));
            let fields = fields.collect();
            self.types[index as usize] = Some(struct_type(fields, None, true));
        }
        for (choice, index) in program.choices.iter().zip(self.choices.clone()) {
            let mut fields = vec![(ValType::I32, false)];
            for case in &choice.cases {
                fields.push((self.rep(&Ty::Option(Box::new(case.clone()))), false));
            }
            self.types[index as usize] = Some(struct_type(fields, None, true));
        }
        for shape in self
            .entities
            .clone()
            .into_iter()
            .chain(self.aggregates.clone())
        {
            let mut slots = Vec::new();
            for field in &shape.fields {
                slots.push((self.rep(&field.ty), false));
            }
            for (d, dim) in shape.dims.iter().enumerate() {
                let base = shape.dim_base[d];
                slots.push((rf(base), false));
                self.types[base as usize] = Some(struct_type(Vec::new(), None, false));
                for (s, state) in dim.states.iter().enumerate() {
                    let fields = state.fields.iter().map(|f| (self.rep(&f.ty), false));
                    let fields = fields.collect();
                    self.types[base as usize + 1 + s] = Some(struct_type(fields, Some(base), true));
                }
            }
            if !shape.stores.is_empty() {
                slots.push((ValType::I32, false));
            }
            if shape.numbered {
                slots.push((ValType::I32, true));
            }
            self.types[shape.ty as usize] = Some(struct_type(slots, None, true));
        }
    }

    /// The array type whose elements are stored as `element` (references
    /// are stored nullable, so that an array can be made before it is filled).
    fn array_of(&mut self, element: ValType) -> u32 {
        let stored = nullable(element);
        if let Some(index) = self.arrays.get(&stored) {
            return *index;
        }
        let index = self.reserve();
        self.types[index as usize] = Some(array_type(StorageType::Val(stored)));
        self.arrays.insert(stored, index);
        index
    }

    /// The box that makes `inner` optional when it has no null of its own.
    fn box_of(&mut self, inner: ValType) -> u32 {
        match inner {
            ValType::I32 => BOX_I32,
            ValType::I64 => BOX_I64,
            _ => {
                if let Some(index) = self.boxes.get(&inner) {
                    return *index;
                }
                let index = self.reserve();
                self.types[index as usize] = Some(struct_type(vec![(inner, false)], None, true));
                self.boxes.insert(inner, index);
                index
            }
        }
    }

    /// Whether `Option<T>` is `T`'s reference made nullable (otherwise a box).
    fn option_is_null(inner: ValType) -> bool {
        matches!(inner, ValType::Ref(r) if !r.nullable)
    }

    /// The WebAssembly type that holds a value of an Entia type.
    fn rep(&mut self, ty: &Ty) -> ValType {
        match ty {
            Ty::Refined { .. } | Ty::Identity { .. } | Ty::Deleted(_) | Ty::Function { .. } => {
                unreachable!("the run form has no refinements or identities (SPEC.md §7.23.6)")
            }
            Ty::Bool => ValType::I32,
            Ty::Int => ValType::I64,
            Ty::Decimal | Ty::String | Ty::Date | Ty::Instant => rf(BYTES),
            Ty::List(element) => {
                let element = self.rep(element);
                rf(self.array_of(element))
            }
            Ty::Option(inner) => {
                let inner = self.rep(inner);
                if Self::option_is_null(inner) {
                    nullable(inner)
                } else {
                    nullable(rf(self.box_of(inner)))
                }
            }
            Ty::ValueRef(name) => rf(self.values[self.value_index(name)]),
            Ty::Choice(name) => rf(self.choices[self.choice_index(name)]),
            Ty::EntityRef(name) => rf(self.entities[self.entity_index(name)].ty),
            Ty::Aggregate(name) | Ty::Unidentified(name) => {
                rf(self.aggregates[self.aggregate_index(name)].ty)
            }
        }
    }

    fn choice_index(&self, name: &str) -> usize {
        let found = self.program.choices.iter().position(|c| c.name == name);
        found.unwrap_or_else(|| panic!("a declared choice {name}"))
    }

    /// Makes the choice `choice` holding the value on the stack as its
    /// case `case` (SPEC.md §7.29.6).
    fn make_case(&mut self, f: &mut Fb, choice: usize, case: usize) {
        let cases = self.program.choices[choice].cases.clone();
        let value = f.local(self.rep(&cases[case]));
        f.set(value);
        f.op(I::I32Const(case as i32));
        for (k, ty) in cases.iter().enumerate() {
            let option = self.rep(&Ty::Option(Box::new(ty.clone())));
            if k == case {
                f.get(value);
                self.wrap(f, ty);
            } else {
                f.op(I::RefNull(heap_of(option)));
            }
        }
        f.op(I::StructNew(self.choices[choice]));
    }

    /// Replaces the choice `choice` on the stack by the value of its case
    /// `case`, which it holds.
    fn take_case(&mut self, f: &mut Fb, choice: usize, case: usize) {
        let ty = self.program.choices[choice].cases[case].clone();
        f.op(get(self.choices[choice], 1 + case as u32));
        self.unwrap(f, &ty);
    }

    fn value_index(&self, name: &str) -> usize {
        let found = self.program.values.iter().position(|v| v.name == name);
        found.unwrap_or_else(|| panic!("a declared value {name}"))
    }

    fn entity_index(&self, name: &str) -> usize {
        let found = self.program.entities.iter().position(|e| e.name == name);
        found.expect("a declared entity")
    }

    // ---- small pieces of code ---------------------------------------------

    /// A constant text as a new `$bytes`.
    fn text(&mut self, f: &mut Fb, text: &[u8]) {
        let offset = match self.texts.get(text) {
            Some(offset) => *offset,
            None => {
                let offset = self.data.len() as u32;
                self.data.extend_from_slice(text);
                self.texts.insert(text.to_vec(), offset);
                offset
            }
        };
        f.ops([
            I::I32Const(offset as i32),
            I::I32Const(text.len() as i32),
            I::ArrayNewData {
                array_type_index: BYTES,
                array_data_index: 0,
            },
        ]);
    }

    /// The name of a declaration, as the source has it, as a new `$bytes`.
    fn name(&mut self, f: &mut Fb, name: &str) {
        self.text(f, unmarked(name).as_bytes());
    }

    /// Appends a constant text to the buffer in local `buf`.
    fn put(&mut self, f: &mut Fb, buf: u32, text: &str) {
        // The names in it as the source has them.
        let text = &*unmarked(text);
        f.get(buf);
        if text.len() == 1 {
            f.ops([
                I::I32Const(i32::from(text.as_bytes()[0])),
                I::Call(rt::PUT_BYTE),
            ]);
        } else {
            self.text(f, text.as_bytes());
            f.op(I::Call(rt::PUT_BYTES));
        }
    }

    /// `"name":` with a leading comma unless it is the first of its object.
    fn key(&mut self, f: &mut Fb, buf: u32, name: &str, first: bool) {
        let comma = if first { "" } else { "," };
        self.put(f, buf, &format!("{comma}\"{name}\":"));
    }

    /// Wraps the value on the stack into an `Option` of its type.
    fn wrap(&mut self, f: &mut Fb, inner: &Ty) {
        let inner = self.rep(inner);
        if !Self::option_is_null(inner) {
            f.op(I::StructNew(self.box_of(inner)));
        }
    }

    /// Unwraps the non-empty `Option` on the stack.
    fn unwrap(&mut self, f: &mut Fb, inner: &Ty) {
        let inner = self.rep(inner);
        f.op(I::RefAsNonNull);
        if !Self::option_is_null(inner) {
            f.op(get(self.box_of(inner), 0));
        }
    }

    /// Reads element `[array, index]` (on the stack) of a list of `element`.
    fn element(&mut self, f: &mut Fb, element: &Ty) {
        let rep = self.rep(element);
        f.op(I::ArrayGet(self.array_of(rep)));
        if matches!(rep, ValType::Ref(r) if !r.nullable) {
            f.op(I::RefAsNonNull);
        }
    }

    fn helper_fn(&mut self, helper: Helper) -> u32 {
        if let Some(index) = self.helpers.get(&helper) {
            return *index;
        }
        let buf = rf(BUF);
        let (name, params, results) = match &helper {
            Helper::Json(ty) => (format!("json {ty:?}"), vec![buf, self.rep(ty)], vec![]),
            Helper::Eq(ty, digits) => {
                let rep = self.rep(ty);
                (
                    format!("eq {ty:?}{}", if *digits { " by digits" } else { "" }),
                    vec![rep, rep],
                    vec![ValType::I32],
                )
            }
            Helper::JsonAggregate(a) => (
                format!("json {}", self.program.aggregates[*a].name),
                vec![buf, rf(self.aggregates[*a].ty)],
                vec![],
            ),
            Helper::JsonUnidentified(a) => (
                format!("json unidentified {}", self.program.aggregates[*a].name),
                vec![buf, rf(self.aggregates[*a].ty)],
                vec![],
            ),
            Helper::JsonKept(a) => (
                format!("kept {}", self.program.aggregates[*a].name),
                vec![buf, rf(self.aggregates[*a].ty)],
                vec![],
            ),
            Helper::JsonDim(aggregate, owner, d) => {
                let shape = self.shape(*aggregate, *owner);
                (
                    format!("json {}", shape.dims[*d].name),
                    vec![buf, rf(shape.dim_base[*d])],
                    vec![],
                )
            }
            Helper::Read(ty) => (format!("read {ty:?}"), vec![], vec![self.rep(ty)]),
            Helper::ReadAggregate(a) => (
                format!("read {}", self.program.aggregates[*a].name),
                vec![],
                vec![rf(self.aggregates[*a].ty)],
            ),
            Helper::ReadDim(aggregate, owner, d) => {
                let shape = self.shape(*aggregate, *owner);
                (
                    format!("read {}", shape.dims[*d].name),
                    vec![],
                    vec![rf(shape.dim_base[*d])],
                )
            }
            Helper::Check(ty) => (format!("check {ty:?}"), self.check_params(ty), vec![]),
        };
        let index = self.funcs.len() as u32;
        self.funcs.push(Func {
            name,
            params,
            results,
            body: None,
        });
        self.helpers.insert(helper.clone(), index);
        self.pending.push((helper, index));
        index
    }

    fn shape(&self, aggregate: bool, owner: usize) -> Shape {
        if aggregate {
            self.aggregates[owner].clone()
        } else {
            self.entities[owner].clone()
        }
    }

    /// The function `(buf, value)` that writes a value as JSON.
    fn json_fn(&mut self, ty: &Ty) -> u32 {
        match ty {
            Ty::Int => rt::PUT_I64,
            Ty::Decimal | Ty::String | Ty::Date | Ty::Instant => rt::PUT_STR,
            Ty::Aggregate(name) | Ty::Unidentified(name) => {
                let a = self.aggregate_index(name);
                self.helper_fn(Helper::JsonAggregate(a))
            }
            _ => self.helper_fn(Helper::Json(ty.clone())),
        }
    }

    /// The function `(a, b) -> i32` that compares two values (SPEC.md §12.3).
    /// `digits`: a `Decimal` is equal to one with the same digits only, as what
    /// a lambda read is compared (§7.50.8).
    fn eq_fn(&mut self, ty: &Ty, digits: bool) -> u32 {
        match ty {
            Ty::String | Ty::Date | Ty::Instant => rt::BYTES_EQ,
            Ty::Decimal if digits => rt::BYTES_EQ,
            Ty::Decimal => rt::DEC_EQ,
            _ => self.helper_fn(Helper::Eq(ty.clone(), digits)),
        }
    }

    // ---- generated helpers ------------------------------------------------

    fn helper(&mut self, helper: &Helper) -> Fb {
        match helper {
            Helper::Json(ty) => self.json(ty),
            Helper::Eq(ty, digits) => self.eq(ty, *digits),
            Helper::Check(ty) => self.check_helper(ty),
            Helper::Read(_) | Helper::ReadAggregate(_) | Helper::ReadDim(..) => {
                self.read_helper(helper)
            }
            Helper::JsonAggregate(a) | Helper::JsonUnidentified(a) => {
                let mut f = Fb::new(2);
                let name = self.program.aggregates[*a].name.clone();
                self.put(&mut f, 0, &format!("{{\"aggregate\":\"{name}\""));
                let skip = matches!(helper, Helper::JsonUnidentified(_))
                    .then_some(self.program.aggregates[*a].key);
                self.members_but(&mut f, true, *a, false, skip);
                self.put(&mut f, 0, "}");
                f
            }
            Helper::JsonKept(a) => {
                let mut f = Fb::new(2);
                let prefix = self.stored_name(*a) + "/{";
                self.put(&mut f, 0, &prefix);
                self.members(&mut f, true, *a, true);
                self.put(&mut f, 0, "}");
                f
            }
            Helper::JsonDim(aggregate, owner, d) => {
                let shape = self.shape(*aggregate, *owner);
                let base = shape.dim_base[*d];
                let mut f = Fb::new(2);
                for (s, state) in shape.dims[*d].states.iter().enumerate() {
                    let ty = base + 1 + s as u32;
                    f.ops([
                        I::LocalGet(1),
                        I::RefTestNonNull(heap(ty)),
                        I::If(BlockType::Empty),
                    ]);
                    self.put(&mut f, 0, &format!("{{\"state\":\"{}\"", state.name));
                    for (k, field) in state.fields.iter().enumerate() {
                        self.key(&mut f, 0, &field.name, false);
                        f.ops([
                            I::LocalGet(0),
                            I::LocalGet(1),
                            I::RefCastNonNull(heap(ty)),
                            get(ty, k as u32),
                        ]);
                        f.op(I::Call(self.json_fn(&field.ty)));
                    }
                    self.put(&mut f, 0, "}");
                    f.ops([I::Return, I::End]);
                }
                f
            }
        }
    }

    /// The fields and dimensions of the struct in local 1 as JSON members.
    fn members(&mut self, f: &mut Fb, aggregate: bool, owner: usize, first: bool) {
        self.members_but(f, aggregate, owner, first, None);
    }

    /// The members, without the field `skip`.
    fn members_but(
        &mut self,
        f: &mut Fb,
        aggregate: bool,
        owner: usize,
        mut first: bool,
        skip: Option<usize>,
    ) {
        let shape = self.shape(aggregate, owner);
        for (k, field) in shape.fields.iter().enumerate() {
            if skip == Some(k) {
                continue;
            }
            self.key(f, 0, &field.name, first);
            first = false;
            f.ops([
                I::LocalGet(0),
                I::LocalGet(1),
                get(shape.ty, shape.field_slot(k)),
            ]);
            f.op(I::Call(self.json_fn(&field.ty)));
        }
        for (d, dim) in shape.dims.iter().enumerate() {
            self.key(f, 0, &dim.name, first);
            first = false;
            f.ops([
                I::LocalGet(0),
                I::LocalGet(1),
                get(shape.ty, shape.dim_slot(d)),
            ]);
            f.op(I::Call(
                self.helper_fn(Helper::JsonDim(aggregate, owner, d)),
            ));
        }
    }

    /// The fields of the value `name` in the local `held` as JSON members.
    fn value_members(&mut self, f: &mut Fb, name: &str, held: u32, first: bool) {
        let index = self.value_index(name);
        let ty = self.values[index];
        let fields = self.program.values[index].fields.clone();
        for (k, field) in fields.iter().enumerate() {
            self.key(f, 0, &field.name, first && k == 0);
            f.ops([I::LocalGet(0), I::LocalGet(held), get(ty, k as u32)]);
            f.op(I::Call(self.json_fn(&field.ty)));
        }
    }

    fn json(&mut self, ty: &Ty) -> Fb {
        let mut f = Fb::new(2);
        match ty {
            Ty::Refined { .. } | Ty::Identity { .. } | Ty::Deleted(_) | Ty::Function { .. } => {
                unreachable!("the run form has no refinements or identities (SPEC.md §7.23.6)")
            }
            // `{"Case": value}` (SPEC.md §7.29.6).
            Ty::Choice(name) => {
                let choice = self.choice_index(name);
                let (cases, names) = {
                    let choice = &self.program.choices[choice];
                    (choice.cases.clone(), choice.names.clone())
                };
                for (k, case) in cases.iter().enumerate() {
                    f.ops([
                        I::LocalGet(1),
                        get(self.choices[choice], 0),
                        I::I32Const(k as i32),
                        I::I32Eq,
                        I::If(BlockType::Empty),
                    ]);
                    // A state is written as an aggregate writes the one it is
                    // in (SPEC.md §7.1.3).
                    if let (Some(state), Ty::ValueRef(value)) = (state_of_case(case), case) {
                        self.put(&mut f, 0, &format!("{{\"state\":\"{state}\""));
                        let held = f.local(self.rep(case));
                        f.op(I::LocalGet(1));
                        self.take_case(&mut f, choice, k);
                        f.op(I::LocalSet(held));
                        self.value_members(&mut f, value, held, false);
                        self.put(&mut f, 0, "}");
                        f.op(I::End);
                        continue;
                    }
                    self.put(&mut f, 0, &format!("{{\"{}\":", names[k]));
                    f.ops([I::LocalGet(0), I::LocalGet(1)]);
                    self.take_case(&mut f, choice, k);
                    f.op(I::Call(self.json_fn(case)));
                    self.put(&mut f, 0, "}");
                    f.op(I::End);
                }
            }
            Ty::Bool => {
                f.ops([I::LocalGet(1), I::If(BlockType::Empty)]);
                self.put(&mut f, 0, "true");
                f.op(I::Else);
                self.put(&mut f, 0, "false");
                f.op(I::End);
            }
            Ty::List(element) => {
                let i = f.local(ValType::I32);
                let n = f.local(ValType::I32);
                self.put(&mut f, 0, "[");
                f.ops([I::LocalGet(1), I::ArrayLen, I::LocalSet(n)]);
                let call = self.json_fn(element);
                let mut inner = Fb::new(0);
                self.element(&mut inner, element);
                count_loop(&mut f, i, n, |f| {
                    f.ops([
                        I::LocalGet(i),
                        I::If(BlockType::Empty),
                        I::LocalGet(0),
                        I::I32Const(44),
                        I::Call(rt::PUT_BYTE),
                        I::End,
                        I::LocalGet(0),
                        I::LocalGet(1),
                        I::LocalGet(i),
                    ]);
                    f.ops(inner.code);
                    f.op(I::Call(call));
                });
                self.put(&mut f, 0, "]");
            }
            Ty::Option(inner) => {
                f.ops([I::LocalGet(1), I::RefIsNull, I::If(BlockType::Empty)]);
                self.put(&mut f, 0, "null");
                f.op(I::Else);
                let listed = self.read_back && matches!(**inner, Ty::Option(_));
                if listed {
                    self.put(&mut f, 0, "[");
                }
                f.ops([I::LocalGet(0), I::LocalGet(1)]);
                self.unwrap(&mut f, inner);
                f.op(I::Call(self.json_fn(inner)));
                if listed {
                    self.put(&mut f, 0, "]");
                }
                f.op(I::End);
            }
            Ty::ValueRef(name) => {
                self.put(&mut f, 0, "{");
                self.value_members(&mut f, name, 1, true);
                self.put(&mut f, 0, "}");
            }
            Ty::EntityRef(name) => {
                let index = self.entity_index(name);
                self.put(&mut f, 0, "{");
                self.members(&mut f, false, index, true);
                self.put(&mut f, 0, "}");
            }
            Ty::Int
            | Ty::Decimal
            | Ty::String
            | Ty::Date
            | Ty::Instant
            | Ty::Aggregate(_)
            | Ty::Unidentified(_) => {
                unreachable!("written by a runtime function or the aggregate's helper")
            }
        }
        f
    }

    fn eq(&mut self, ty: &Ty, digits: bool) -> Fb {
        let mut f = Fb::new(2);
        match ty {
            Ty::Refined { .. } | Ty::Identity { .. } | Ty::Deleted(_) | Ty::Function { .. } => {
                unreachable!("the run form has no refinements or identities (SPEC.md §7.23.6)")
            }
            // The same case, and equal values (SPEC.md §7.29.6).
            Ty::Choice(name) => {
                let digits = digits || name.starts_with("function(");
                let choice = self.choice_index(name);
                let ty = self.choices[choice];
                let cases = self.program.choices[choice].cases.clone();
                f.ops([
                    I::LocalGet(0),
                    get(ty, 0),
                    I::LocalGet(1),
                    get(ty, 0),
                    I::I32Ne,
                    I::If(BlockType::Empty),
                    I::I32Const(0),
                    I::Return,
                    I::End,
                ]);
                for (k, case) in cases.iter().enumerate() {
                    f.ops([
                        I::LocalGet(0),
                        get(ty, 0),
                        I::I32Const(k as i32),
                        I::I32Eq,
                        I::If(BlockType::Empty),
                    ]);
                    for side in 0..2 {
                        f.op(I::LocalGet(side));
                        self.take_case(&mut f, choice, k);
                    }
                    f.ops([I::Call(self.eq_fn(case, digits)), I::Return, I::End]);
                }
                f.op(I::I32Const(0));
            }
            Ty::Bool => f.ops([I::LocalGet(0), I::LocalGet(1), I::I32Eq]),
            Ty::Int => f.ops([I::LocalGet(0), I::LocalGet(1), I::I64Eq]),
            Ty::List(element) => {
                let i = f.local(ValType::I32);
                let n = f.local(ValType::I32);
                f.ops([
                    I::LocalGet(0),
                    I::ArrayLen,
                    I::LocalTee(n),
                    I::LocalGet(1),
                    I::ArrayLen,
                    I::I32Ne,
                    I::If(BlockType::Empty),
                    I::I32Const(0),
                    I::Return,
                    I::End,
                ]);
                let call = self.eq_fn(element, digits);
                let mut read = Fb::new(0);
                self.element(&mut read, element);
                count_loop(&mut f, i, n, |f| {
                    for side in 0..2 {
                        f.ops([I::LocalGet(side), I::LocalGet(i)]);
                        f.ops(read.code.iter().cloned());
                    }
                    f.ops([
                        I::Call(call),
                        I::I32Eqz,
                        I::If(BlockType::Empty),
                        I::I32Const(0),
                        I::Return,
                        I::End,
                    ]);
                });
                f.op(I::I32Const(1));
            }
            Ty::Option(inner) => {
                f.ops([
                    I::LocalGet(0),
                    I::RefIsNull,
                    I::LocalGet(1),
                    I::RefIsNull,
                    I::I32Or,
                    I::If(BlockType::Empty),
                    I::LocalGet(0),
                    I::RefIsNull,
                    I::LocalGet(1),
                    I::RefIsNull,
                    I::I32And,
                    I::Return,
                    I::End,
                ]);
                for side in 0..2 {
                    f.op(I::LocalGet(side));
                    self.unwrap(&mut f, inner);
                }
                f.op(I::Call(self.eq_fn(inner, digits)));
            }
            Ty::ValueRef(name) => {
                let index = self.value_index(name);
                let ty = self.values[index];
                let fields = self.program.values[index].fields.clone();
                for (k, field) in fields.iter().enumerate() {
                    for side in 0..2 {
                        f.ops([I::LocalGet(side), get(ty, k as u32)]);
                    }
                    f.ops([
                        I::Call(self.eq_fn(&field.ty, digits)),
                        I::I32Eqz,
                        I::If(BlockType::Empty),
                        I::I32Const(0),
                        I::Return,
                        I::End,
                    ]);
                }
                f.op(I::I32Const(1));
            }
            // Entities are compared by key where they are looked up;
            // aggregates are not compared (SPEC.md §7.28.2).
            Ty::EntityRef(_) | Ty::Aggregate(_) | Ty::Unidentified(_) => f.op(I::I32Const(0)),
            Ty::Decimal | Ty::String | Ty::Date | Ty::Instant => {
                unreachable!("compared by a runtime function")
            }
        }
        f
    }

    // ---- actions ----------------------------------------------------------

    fn array_type(&mut self, ty: &Ty) -> u32 {
        match self.rep(ty) {
            ValType::Ref(r) => match r.heap_type {
                HeapType::Concrete(index) => index,
                _ => unreachable!(),
            },
            _ => unreachable!(),
        }
    }

    /// Finds the first item of `list` that is in local `key`, or, of a list
    /// of `entity`, whose field with this index is: leaves its position in
    /// the returned local, or -1.
    fn find(
        &mut self,
        f: &mut Fb,
        list: u32,
        element: &Ty,
        entity: Option<(&Shape, usize)>,
        key: u32,
    ) -> u32 {
        let index = f.local(ValType::I32);
        let i = f.local(ValType::I32);
        let n = f.local(ValType::I32);
        f.ops([I::I32Const(-1), I::LocalSet(index)]);
        f.get(list);
        f.ops([I::ArrayLen, I::LocalSet(n)]);
        let key_ty = match entity {
            Some((shape, field)) => shape.fields[field].ty.clone(),
            None => element.clone(),
        };
        // An identity is a number, a text, or a value of those (SPEC.md
        // §7.35.1).
        let equal = match key_ty {
            Ty::Int => I::I64Eq,
            Ty::String | Ty::Date => I::Call(rt::BYTES_EQ),
            _ => I::Call(self.eq_fn(&key_ty, false)),
        };
        let mut read = Fb::new(0);
        self.element(&mut read, element);
        if let Some((shape, field)) = entity {
            read.op(get(shape.ty, shape.field_slot(field)));
        }
        count_loop(f, i, n, |f| {
            f.get(list);
            f.op(I::LocalGet(i));
            f.ops(read.code);
            f.get(key);
            f.ops([
                equal,
                I::If(BlockType::Empty),
                I::LocalGet(i),
                I::LocalSet(index),
                I::Br(2),
                I::End,
            ]);
        });
        index
    }

    /// A new array: `list` without the element at `index`, in a local.
    fn without(f: &mut Fb, array: u32, list: u32, index: u32) -> u32 {
        let new = f.local(rf(array));
        let copy = I::ArrayCopy {
            array_type_index_dst: array,
            array_type_index_src: array,
        };
        f.get(list);
        f.ops([
            I::ArrayLen,
            I::I32Const(1),
            I::I32Sub,
            I::ArrayNewDefault(array),
        ]);
        f.set(new);
        // [0, index)
        f.get(new);
        f.op(I::I32Const(0));
        f.get(list);
        f.ops([I::I32Const(0), I::LocalGet(index), copy.clone()]);
        // (index, len)
        f.get(new);
        f.op(I::LocalGet(index));
        f.get(list);
        f.ops([I::LocalGet(index), I::I32Const(1), I::I32Add]);
        f.get(list);
        f.ops([
            I::ArrayLen,
            I::LocalGet(index),
            I::I32Sub,
            I::I32Const(1),
            I::I32Sub,
            copy,
        ]);
        new
    }

    /// A new array: `list` with the value of local `value` at the end.
    fn with(f: &mut Fb, array: u32, list: u32, value: u32) -> u32 {
        let new = f.local(rf(array));
        f.get(list);
        f.ops([
            I::ArrayLen,
            I::I32Const(1),
            I::I32Add,
            I::ArrayNewDefault(array),
        ]);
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
        f.get(list);
        f.op(I::ArrayLen);
        f.op(I::LocalGet(value));
        f.op(I::ArraySet(array));
        new
    }

    // ---- commands ---------------------------------------------------------

    // ---- functions and expressions (SPEC.md §7.17, §12.8) -------------------

    /// The global that is 1 when a number went out of range in this run.
    fn overflow(&self) -> u32 {
        1
    }

    /// How deep the calls are nested right now (SPEC.md §12.8).
    fn depth(&self) -> u32 {
        self.overflow() + 1
    }

    /// The global that counts the calls of constructors, actions and
    /// deletions of a command's run (SPEC.md §12.4): the step of the next.
    fn step_global(&self) -> u32 {
        self.depth() + 1
    }

    /// The global that is 1 when the run was asked for its trace.
    fn tracing_global(&self) -> u32 {
        self.depth() + 2
    }

    /// The global that holds the trace of the run.
    fn trace_global(&self) -> u32 {
        self.depth() + 3
    }

    /// The global that holds where the run failed when a call failed:
    /// `"step":n,"action":"Order.confirm",`.
    fn failed_at_global(&self) -> u32 {
        self.depth() + 4
    }

    /// The global that says which declared value a failure is, by its index
    /// among the program's values (SPEC.md §7.60.5), and the one after it,
    /// which holds the value.
    fn failure_global(&self) -> u32 {
        self.depth() + 5
    }

    /// The global that holds the rules found broken in what an operation
    /// gave (SPEC.md §7.37.2), as a list or nothing.
    fn broken_global(&self) -> u32 {
        self.depth() + 7
    }

    /// The global that holds the texts of the deferred calls of the run
    /// (SPEC.md §7.32.3).
    fn deferred_global(&self) -> u32 {
        MADE_UNDO + 1
    }

    /// The array type of the deferred texts, made on first use.
    fn deferred_array(&mut self) -> u32 {
        if let Some(array) = self.deferred {
            return array;
        }
        let array = self.array_of(rf(BYTES));
        self.deferred = Some(array);
        array
    }

    /// Leaves the function with a placeholder: a failure is recorded.
    fn leave(&mut self, f: &mut Fb, function: &RunFunction, lets: &[u32]) {
        if let Some((n, dotted)) = f.step.clone() {
            self.failed_at(f, n, &dotted);
        }
        if let Some(start) = f.caught {
            return f.out_of(start);
        }
        if let Some(after) = self.after.clone() {
            return self.failed(f, &after);
        }
        self.placeholder(f, function, lets, &function.result);
        f.op(I::Return);
    }

    /// Pushes a value of type `ty` that nothing reads: what a function returns
    /// after a failure, since its callers return at once. A choice holds no
    /// case: what its cases hold may be a choice of the same type (a function
    /// that reads one, SPEC.md §7.50.5). An entity or an aggregate is in the
    /// first state of each dimension.
    fn placeholder(&mut self, f: &mut Fb, function: &RunFunction, lets: &[u32], ty: &Ty) {
        let shape = match ty {
            Ty::EntityRef(name) => self.entities[self.entity_index(name)].clone(),
            Ty::Aggregate(name) | Ty::Unidentified(name) => {
                self.aggregates[self.aggregate_index(name)].clone()
            }
            Ty::ValueRef(name) => {
                let value = self.value_index(name);
                for field in self.program.values[value].fields.clone() {
                    self.placeholder(f, function, lets, &field.ty);
                }
                f.op(I::StructNew(self.values[value]));
                return;
            }
            Ty::Choice(name) => {
                let choice = self.choice_index(name);
                f.op(I::I32Const(0));
                for ty in self.program.choices[choice].cases.clone() {
                    let option = self.rep(&Ty::Option(Box::new(ty)));
                    f.op(I::RefNull(heap_of(option)));
                }
                f.op(I::StructNew(self.choices[choice]));
                return;
            }
            Ty::Refined { .. } | Ty::Identity { .. } | Ty::Deleted(_) | Ty::Function { .. } => {
                unreachable!("the run form has no refinements or identities (SPEC.md §7.23.6)")
            }
            Ty::Bool => return f.op(I::I32Const(0)),
            Ty::Int => return f.op(I::I64Const(0)),
            Ty::Decimal => return self.text(f, b"0"),
            Ty::String | Ty::Date | Ty::Instant => return self.text(f, b""),
            Ty::List(element) => {
                let element = (**element).clone();
                let items = Vec::new();
                let list = Expr::List {
                    element,
                    items,
                    written: Default::default(),
                };
                return self.expr(f, function, lets, &list);
            }
            Ty::Option(of) => {
                let of = (**of).clone();
                return self.expr(f, function, lets, &Expr::None { of });
            }
        };
        for field in &shape.fields {
            self.placeholder(f, function, lets, &field.ty);
        }
        for (d, dim) in shape.dims.iter().enumerate() {
            for field in &dim.states[0].fields {
                self.placeholder(f, function, lets, &field.ty);
            }
            f.op(I::StructNew(shape.dim_base[d] + 1));
        }
        shape.made(f);
    }

    fn statements(&mut self, f: &mut Fb, function: &RunFunction, lets: &[u32], block: &[FnStmt]) {
        for statement in block {
            match statement {
                FnStmt::Let { slot, value } => {
                    self.expr(f, function, lets, value);
                    f.set(lets[*slot]);
                    self.value_failed(f);
                }
                FnStmt::If {
                    cond,
                    then,
                    otherwise,
                } => {
                    self.expr(f, function, lets, cond);
                    if self.after.is_some() {
                        let holds = f.local(ValType::I32);
                        f.set(holds);
                        self.value_failed(f);
                        f.get(holds);
                    }
                    f.op(I::If(BlockType::Empty));
                    self.statements(f, function, lets, then);
                    if !otherwise.is_empty() {
                        f.op(I::Else);
                        self.statements(f, function, lets, otherwise);
                    }
                    f.op(I::End);
                }
                FnStmt::Return(value) => {
                    self.expr(f, function, lets, value);
                    if let Some(after) = self.after.clone() {
                        self.give(f, &after);
                    }
                    self.given_new(f, function);
                    f.op(I::Return);
                }
                // The block of the case the choice holds (SPEC.md
                // §7.29.6): a chain of tests of its index, the last case
                // untested.
                FnStmt::Match { of, arms } => {
                    let Ty::Choice(name) = self.expr_ty(function, of) else {
                        unreachable!("`when` on a choice");
                    };
                    let choice = self.choice_index(&name);
                    // A function type kept in fields that no function is
                    // kept in has no values (SPEC.md §7.50.5): its call is
                    // never reached.
                    if arms.is_empty() {
                        f.op(I::Unreachable);
                        continue;
                    }
                    let tag = f.local(ValType::I32);
                    self.expr(f, function, lets, of);
                    f.op(get(self.choices[choice], 0));
                    f.op(I::LocalSet(tag));
                    self.value_failed(f);
                    let last = arms.len() - 1;
                    for (k, arm) in arms.iter().enumerate() {
                        if k < last {
                            f.ops([
                                I::LocalGet(tag),
                                I::I32Const(k as i32),
                                I::I32Eq,
                                I::If(BlockType::Empty),
                            ]);
                            self.statements(f, function, lets, arm);
                            f.op(I::Else);
                        } else {
                            self.statements(f, function, lets, arm);
                        }
                    }
                    for _ in 0..last {
                        f.op(I::End);
                    }
                }
                // A command (SPEC.md §7.26.4, §7.26.5).
                FnStmt::Stop => {
                    f.ops([I::I32Const(0), I::Return]);
                }
                // A call of a command (SPEC.md §7.52.6): a failure in it
                // fails this one.
                FnStmt::Command {
                    slot,
                    command,
                    args,
                    ..
                } => {
                    let k = self
                        .program
                        .commands
                        .iter()
                        .position(|c| c.name == *command)
                        .expect("the checker found the command");
                    let callee = &self.program.commands[k];
                    let held: Vec<u32> = callee
                        .params
                        .iter()
                        .map(|p| {
                            let rep = self.rep(&p.ty);
                            f.local(rep)
                        })
                        .collect();
                    for (arg, local) in args.iter().zip(&held) {
                        self.expr(f, function, lets, arg);
                        f.set(*local);
                        self.unless_failed(f, function, lets);
                    }
                    for local in &held {
                        f.get(*local);
                    }
                    self.undoing(f, |g, f| f.op(I::Call(g.command_inner[k])));
                    match slot {
                        Some(slot) => f.set(lets[*slot]),
                        None => f.op(I::Drop),
                    }
                    self.unless_failed(f, function, lets);
                }
                // Rounds until a `return` (SPEC.md §7.51): nothing follows.
                FnStmt::Repeat { body } => {
                    f.op(I::Loop(BlockType::Empty));
                    // After a failure nothing more is computed.
                    f.ops([I::GlobalGet(self.overflow()), I::If(BlockType::Empty)]);
                    self.leave(f, function, lets);
                    f.op(I::End);
                    self.statements(f, function, lets, body);
                    f.ops([I::Br(0), I::End, I::Unreachable]);
                }
                FnStmt::Fail { failure, value } => {
                    let value = self.failing(f, function, lets, failure, value);
                    self.fail(f, function, lets, failure, value);
                }
                FnStmt::Try {
                    body,
                    tag,
                    failures,
                } => self.tried(f, function, lets, body, lets[*tag], failures),
                FnStmt::Write(text) => {
                    let t = f.local(rf(BYTES));
                    self.expr(f, function, lets, text);
                    f.set(t);
                    self.unless_failed(f, function, lets);
                    f.get(t);
                    self.text_out(f);
                    f.op(self.import(WRITE));
                }
                FnStmt::Ask { slot, question } => {
                    self.ask(f, function, lets, *slot, question);
                }
                // The text is computed here and kept; it is written after
                // the command ended well (SPEC.md §7.32.3).
                FnStmt::Defer(call) => {
                    let FnStmt::Write(text) = &**call else {
                        unreachable!("only `Console.write` is deferred (SPEC.md §7.32.3)");
                    };
                    let array = self.deferred_array();
                    let t = f.local(rf(BYTES));
                    let list = f.local(rf(array));
                    self.expr(f, function, lets, text);
                    f.set(t);
                    self.unless_failed(f, function, lets);
                    f.ops([I::GlobalGet(self.deferred_global()), I::RefAsNonNull]);
                    f.set(list);
                    let new = Self::with(f, array, list, t);
                    f.get(new);
                    f.op(I::GlobalSet(self.deferred_global()));
                }
                // Proved, so not tested (SPEC.md §7.15.1).
                FnStmt::Check { .. } => {}
                // Aggregates and stores (SPEC.md §7.28).
                FnStmt::Make { .. }
                | FnStmt::Act { .. }
                | FnStmt::Store { .. }
                | FnStmt::Identify { .. } => {
                    self.store_statement(f, function, lets, statement);
                }
                FnStmt::For {
                    slot,
                    from,
                    to,
                    body,
                    ..
                } => {
                    let step = lets[*slot];
                    let last = f.local(ValType::I64);
                    self.expr(f, function, lets, from);
                    f.set(step);
                    self.expr(f, function, lets, to);
                    f.op(I::LocalSet(last));
                    f.ops([I::Block(BlockType::Empty), I::Loop(BlockType::Empty)]);
                    f.get(step);
                    f.ops([I::LocalGet(last), I::I64GtS, I::BrIf(1)]);
                    // After a failure nothing more is computed.
                    f.ops([I::GlobalGet(self.overflow()), I::If(BlockType::Empty)]);
                    self.leave(f, function, lets);
                    f.op(I::End);
                    self.statements(f, function, lets, body);
                    // The last round is not followed by a step that could
                    // leave the range of `Int`.
                    f.get(step);
                    f.ops([I::LocalGet(last), I::I64Eq, I::BrIf(1)]);
                    f.get(step);
                    f.ops([I::I64Const(1), I::I64Add]);
                    f.set(step);
                    f.ops([I::Br(0), I::End, I::End]);
                }
            }
        }
    }

    /// The functions a run calls, each with its place: those that only say
    /// what a constructor needs are read by the proof alone.
    fn run_functions(program: &Program) -> impl Iterator<Item = (usize, &RunFunction)> {
        (program.functions.iter().enumerate()).filter(|(_, f)| f.asks().is_none())
    }

    fn declare_functions(&mut self) {
        self.functions = vec![u32::MAX; self.program.functions.len()];
        for (k, function) in Self::run_functions(self.program) {
            let params = function.params.iter().map(|p| self.rep(&p.ty)).collect();
            let results = vec![self.rep(&function.result)];
            self.functions[k] = self.funcs.len() as u32;
            self.funcs.push(Func {
                name: format!("function {}", function.name),
                params,
                results,
                body: None,
            });
        }
    }

    fn define_functions(&mut self) {
        for (k, function) in Self::run_functions(self.program) {
            let f = self.function_body(function);
            self.funcs[self.functions[k] as usize].body = Some(f);
        }
    }

    fn function_body(&mut self, function: &RunFunction) -> Fb {
        let mut f = Fb::new(function.params.len() as u32);
        let lets: Vec<u32> = function
            .let_types
            .iter()
            .map(|ty| {
                let rep = self.rep(ty);
                f.local(rep)
            })
            .collect();
        self.statements(&mut f, function, &lets, &function.body);
        // Every path has returned (SPEC.md §7.17.2).
        f.op(I::Unreachable);
        f
    }

    /// The type of the aggregate or entity `name`.
    fn whole(&self, name: &str) -> Ty {
        match self.program.entities.iter().any(|e| e.name == name) {
            true => Ty::EntityRef(name.to_string()),
            false => Ty::Aggregate(name.to_string()),
        }
    }

    /// The type of a typed expression.
    fn expr_ty(&self, function: &RunFunction, e: &Expr) -> Ty {
        match e {
            Expr::Bool(_)
            | Expr::Order { .. }
            | Expr::TextBefore { .. }
            | Expr::Equal { .. }
            | Expr::Not(_)
            | Expr::And(..)
            | Expr::Or(..)
            | Expr::IsNone(_)
            | Expr::IsCase { .. }
            | Expr::Distinct { .. }
            | Expr::IsInt(_)
            | Expr::Implies(..) => Ty::Bool,
            Expr::Held(of) => match self.expr_ty(function, of) {
                Ty::Option(inner) => *inner,
                other => unreachable!("what {other:?} holds"),
            },
            Expr::Else { of, keep, .. } => match self.expr_ty(function, of) {
                Ty::Option(inner) if !keep => *inner,
                option => option,
            },
            Expr::Case { choice, .. } => Ty::Choice(self.program.choices[*choice].name.clone()),
            Expr::CaseOf { of, case, .. } => match self.expr_ty(function, of) {
                Ty::Choice(name) => {
                    self.program.choices[self.choice_index(&name)].cases[*case].clone()
                }
                other => unreachable!("a case of {other:?}"),
            },
            Expr::Int(_)
            | Expr::Length(_)
            | Expr::ListCount(_)
            | Expr::Remainder(..)
            | Expr::ToInt(..) => Ty::Int,
            Expr::ListAt { element, .. } => element.clone(),
            Expr::ListAppend { element, .. } => Ty::List(Box::new(element.clone())),
            Expr::Text(_) | Expr::Trim(_) | Expr::Join(_) => Ty::String,
            Expr::Dec(_) => Ty::Decimal,
            Expr::None { of } => Ty::Option(Box::new(of.clone())),
            Expr::Some(inner) => Ty::Option(Box::new(self.expr_ty(function, inner))),
            Expr::List { element, .. } => Ty::List(Box::new(element.clone())),
            Expr::Record { value, .. }
            | Expr::With { value, .. }
            | Expr::Shape { shape: value, .. } => {
                Ty::ValueRef(self.program.values[*value].name.clone())
            }
            Expr::At { of, .. } => self.expr_ty(function, of),
            Expr::Field { value, field, .. } => {
                self.program.values[*value].fields[*field].ty.clone()
            }
            Expr::AggregateField {
                aggregate, field, ..
            } => {
                let a = self.aggregate_index(aggregate);
                self.program.aggregates[a].fields[*field].ty.clone()
            }
            Expr::EntityField { entity, field, .. } => {
                let e = self.entity_index(entity);
                self.program.entities[e].fields[*field].ty.clone()
            }
            // A loop's value under tests of its entity's states (SPEC.md
            // §7.12.13).
            Expr::EntityState { .. } => Ty::Int,
            Expr::Choose { then, .. } => self.expr_ty(function, then),
            Expr::Once { .. } => self.expr_ty(function, &e.unfolded()),
            Expr::ListFind { .. } => Ty::Int,
            Expr::EntityWith { entity, .. }
            | Expr::EntityMove { entity, .. }
            | Expr::Entity { entity, .. } => self.whole(entity),
            Expr::ListUpdate { of, .. } | Expr::ListRemoveAt { of, .. } => {
                self.expr_ty(function, of)
            }
            Expr::StateField {
                entity,
                dim,
                state,
                index,
                ..
            } => self.shape_of(entity).dims[*dim].states[*state].fields[*index]
                .ty
                .clone(),
            Expr::State { .. } => unreachable!("a state is only in the entity it is of"),
            Expr::ListMap { to, .. } => Ty::List(Box::new(to.clone())),
            Expr::ListAll { .. } | Expr::ForEvery { .. } => Ty::Bool,
            Expr::Param(p) => match p.checked_sub(self.items.len()) {
                Some(p) => function.params[p].ty.clone(),
                None => self.items[self.items.len() - 1 - p].1.clone(),
            },
            Expr::Let(k) => function.let_types[*k].clone(),
            Expr::Call {
                function: callee, ..
            } => self.program.functions[*callee].result.clone(),
            Expr::Neg { dec, .. } | Expr::Arith { dec, .. } => {
                if *dec {
                    Ty::Decimal
                } else {
                    Ty::Int
                }
            }
        }
    }

    /// Calls `callee` with its arguments on the stack.
    fn call_tail(&mut self, f: &mut Fb, function: &RunFunction, lets: &[u32], callee: usize) {
        // Calls nest at most `CALL_DEPTH` deep (SPEC.md §12.8).
        f.ops([
            I::GlobalGet(self.depth()),
            I::I32Const(CALL_DEPTH),
            I::I32GeU,
            I::If(BlockType::Empty),
            I::GlobalGet(self.overflow()),
            I::I32Eqz,
            I::If(BlockType::Empty),
            I::I32Const(FAILED_TOO_DEEP),
            I::GlobalSet(self.overflow()),
            I::End,
        ]);
        self.leave(f, function, lets);
        f.op(I::End);
        f.ops([
            I::GlobalGet(self.depth()),
            I::I32Const(1),
            I::I32Add,
            I::GlobalSet(self.depth()),
            I::Call(self.functions[callee]),
            I::GlobalGet(self.depth()),
            I::I32Const(1),
            I::I32Sub,
            I::GlobalSet(self.depth()),
        ]);
        // After a failure nothing more is computed: the callers
        // return at once.
        f.ops([I::GlobalGet(self.overflow()), I::If(BlockType::Empty)]);
        self.leave(f, function, lets);
        f.op(I::End);
    }

    fn set_overflow(&self, f: &mut Fb) {
        f.ops([I::I32Const(1), I::GlobalSet(self.overflow())]);
    }

    /// Turns the text-or-null of a decimal operation into a text: null
    /// means out of range (SPEC.md §12.8).
    fn decimal_result(&mut self, f: &mut Fb) {
        let result = f.local(nullable(rf(BYTES)));
        f.ops([
            I::LocalTee(result),
            I::RefIsNull,
            I::If(BlockType::Result(rf(BYTES))),
        ]);
        self.set_overflow(f);
        self.text(f, b"0");
        f.ops([I::Else, I::LocalGet(result), I::RefAsNonNull, I::End]);
    }

    /// Leaves the value of an expression on the stack.
    fn expr(&mut self, f: &mut Fb, function: &RunFunction, lets: &[u32], e: &Expr) {
        match e {
            Expr::Bool(b) => f.op(I::I32Const(i32::from(*b))),
            Expr::Int(n) => f.op(I::I64Const(*n)),
            Expr::Text(text) | Expr::Dec(text) => self.text(f, text.as_bytes()),
            Expr::None { of } => {
                let rep = self.rep(&Ty::Option(Box::new(of.clone())));
                f.op(I::RefNull(heap_of(rep)));
            }
            Expr::Some(inner) => {
                self.expr(f, function, lets, inner);
                let ty = self.expr_ty(function, inner);
                self.wrap(f, &ty);
            }
            // A long list is filled item by item: with every item on the
            // stack at once, each allocation would list them all as live,
            // and compiling grows with the square of the count.
            Expr::List { element, items, .. } if items.len() > LIST_ON_STACK => {
                let rep = self.rep(element);
                let array = self.array_of(rep);
                let list = f.local(rf(array));
                f.ops([
                    I::I32Const(items.len() as i32),
                    I::ArrayNewDefault(array),
                    I::LocalSet(list),
                ]);
                for (k, item) in items.iter().enumerate() {
                    f.ops([I::LocalGet(list), I::I32Const(k as i32)]);
                    self.expr(f, function, lets, item);
                    f.op(I::ArraySet(array));
                }
                f.get(list);
            }
            Expr::List { element, items, .. } => {
                for item in items {
                    self.expr(f, function, lets, item);
                }
                let rep = self.rep(element);
                f.op(I::ArrayNewFixed {
                    array_type_index: self.array_of(rep),
                    array_size: items.len() as u32,
                });
            }
            Expr::Record { value, fields, .. } => {
                for field in fields {
                    self.expr(f, function, lets, field);
                }
                f.op(I::StructNew(self.values[*value]));
            }
            Expr::With {
                base,
                value,
                fields,
                ..
            } => {
                let ty = self.values[*value];
                let old = f.local(rf(ty));
                self.expr(f, function, lets, base);
                f.set(old);
                for k in 0..self.program.values[*value].fields.len() {
                    match fields.iter().find(|(field, _)| *field == k) {
                        Some((_, new)) => self.expr(f, function, lets, new),
                        None => {
                            f.get(old);
                            f.op(get(ty, k as u32));
                        }
                    }
                }
                f.op(I::StructNew(ty));
            }
            Expr::At { site, of } => match self.checked.get(&function.name) {
                Some(&k) => self.checked_at(f, function, lets, k, *site, of),
                None => self.expr(f, function, lets, of),
            },
            Expr::Shape { of, shape, fields } => {
                // A new struct of the shape with the fields it names.
                let Ty::ValueRef(name) = self.expr_ty(function, of) else {
                    unreachable!("a shape is made of a value");
                };
                let ty = self.values[self.value_index(&name)];
                let from = f.local(rf(ty));
                self.expr(f, function, lets, of);
                f.set(from);
                for field in fields {
                    f.get(from);
                    f.op(get(ty, *field as u32));
                }
                f.op(I::StructNew(self.values[*shape]));
            }
            Expr::Field { of, value, field } => {
                self.expr(f, function, lets, of);
                f.op(get(self.values[*value], *field as u32));
            }
            Expr::AggregateField {
                of,
                aggregate,
                field,
            } => {
                let shape = self.aggregates[self.aggregate_index(aggregate)].clone();
                self.expr(f, function, lets, of);
                f.op(get(shape.ty, shape.field_slot(*field)));
            }
            Expr::EntityField { of, entity, field } => {
                let shape = self.entities[self.entity_index(entity)].clone();
                self.expr(f, function, lets, of);
                f.op(get(shape.ty, shape.field_slot(*field)));
            }
            // The index of the state of the dimension, as an `Int`: the sum
            // of `k` times whether it is in state `k` (SPEC.md §7.12.13).
            Expr::EntityState { of, entity, dim } => {
                // Of an entity, or of an aggregate a command holds.
                let shape = match self.program.entities.iter().position(|e| e.name == *entity) {
                    Some(k) => self.entities[k].clone(),
                    None => self.aggregates[self.aggregate_index(entity)].clone(),
                };
                let base = shape.dim_base[*dim];
                let state = f.local(rf(base));
                self.expr(f, function, lets, of);
                f.op(get(shape.ty, shape.dim_slot(*dim)));
                f.set(state);
                f.op(I::I64Const(0));
                for k in 1..shape.dims[*dim].states.len() {
                    f.get(state);
                    f.ops([
                        I::RefTestNonNull(heap(base + 1 + k as u32)),
                        I::I64ExtendI32U,
                        I::I64Const(k as i64),
                        I::I64Mul,
                        I::I64Add,
                    ]);
                }
            }
            // The rest reads it as parameter 0.
            Expr::Once { ty, of, item } => {
                let rep = self.rep(ty);
                let held = f.local(rep);
                self.expr(f, function, lets, of);
                f.set(held);
                self.items.push((held, ty.clone()));
                self.expr(f, function, lets, item);
                self.items.pop();
            }
            Expr::Choose {
                cond,
                then,
                otherwise,
            } => {
                let mut one = &**then;
                while let Expr::At { of, .. } | Expr::Choose { then: of, .. } = one {
                    one = of;
                }
                let rep = match one {
                    Expr::State { entity, dim, .. } => rf(self.shape_of(entity).dim_base[*dim]),
                    _ => {
                        let ty = self.expr_ty(function, one);
                        self.rep(&ty)
                    }
                };
                self.expr(f, function, lets, cond);
                f.op(I::If(BlockType::Result(rep)));
                self.expr(f, function, lets, then);
                f.op(I::Else);
                self.expr(f, function, lets, otherwise);
                f.op(I::End);
            }
            // Each item made into one of the wider type (SPEC.md §7.63.4).
            Expr::ListMap { from, to, of, item } => {
                let rep = self.rep(from);
                let array = self.array_of(rep);
                let list = f.local(rf(array));
                self.expr(f, function, lets, of);
                f.set(list);
                let to = self.rep(to);
                let made_array = self.array_of(to);
                let made = f.local(rf(made_array));
                let (i, n) = (f.local(ValType::I32), f.local(ValType::I32));
                let old = f.local(rep);
                f.ops([
                    I::LocalGet(list),
                    I::ArrayLen,
                    I::LocalTee(n),
                    I::ArrayNewDefault(made_array),
                    I::LocalSet(made),
                ]);
                count_loop(f, i, n, |f| {
                    f.ops([I::LocalGet(list), I::LocalGet(i)]);
                    self.element(f, from);
                    f.set(old);
                    self.items.push((old, from.clone()));
                    f.ops([I::LocalGet(made), I::LocalGet(i)]);
                    self.expr(f, function, lets, item);
                    f.op(I::ArraySet(made_array));
                    self.items.pop();
                });
                f.get(made);
            }
            // The position of the entity with the identity, -1 without
            // one: a deletion's rules on data read the entity a drop names
            // (SPEC.md §7.25.2).
            Expr::ListFind {
                of,
                element,
                field,
                key,
            } => {
                let entity = match (element, field) {
                    (Ty::EntityRef(entity), Some(field)) => {
                        Some((self.shape_of(entity).clone(), *field))
                    }
                    _ => None,
                };
                let rep = self.rep(element);
                let array = self.array_of(rep);
                let list = f.local(rf(array));
                self.expr(f, function, lets, of);
                f.set(list);
                let key_ty = match &entity {
                    Some((shape, field)) => shape.fields[*field].ty.clone(),
                    None => element.clone(),
                };
                let k = f.local(self.rep(&key_ty));
                self.expr(f, function, lets, key);
                f.set(k);
                let entity = entity.as_ref().map(|(shape, field)| (shape, *field));
                let found = self.find(f, list, element, entity, k);
                f.ops([I::LocalGet(found), I::I64ExtendI32S]);
            }
            Expr::EntityWith { .. }
            | Expr::ListUpdate { .. }
            | Expr::EntityMove { .. }
            | Expr::StateField { .. }
            | Expr::Entity { .. }
            | Expr::State { .. }
            | Expr::ListRemoveAt { .. } => self.change_expr(f, function, lets, e),
            // Whether every item keeps a rule, tested on a constant (SPEC.md
            // §7.63.7).
            Expr::ListAll { element, of, item } => {
                let rep = self.rep(element);
                let array = self.array_of(rep);
                let list = f.local(rf(array));
                self.expr(f, function, lets, of);
                f.set(list);
                let (i, n) = (f.local(ValType::I32), f.local(ValType::I32));
                let all = f.local(ValType::I32);
                let old = f.local(rep);
                f.ops([
                    I::I32Const(1),
                    I::LocalSet(all),
                    I::LocalGet(list),
                    I::ArrayLen,
                    I::LocalSet(n),
                ]);
                count_loop(f, i, n, |f| {
                    f.ops([I::LocalGet(list), I::LocalGet(i)]);
                    self.element(f, element);
                    f.set(old);
                    self.items.push((old, element.clone()));
                    self.expr(f, function, lets, item);
                    f.ops([I::LocalGet(all), I::I32And, I::LocalSet(all)]);
                    self.items.pop();
                });
                f.get(all);
            }
            // The proofs tell (SPEC.md §7.63.7): no run asks it.
            Expr::ForEvery { .. } => f.op(I::I32Const(1)),
            Expr::Distinct { .. } => unreachable!("only proof steps have {e:?}"),
            Expr::Param(p) => match p.checked_sub(self.items.len()) {
                Some(p) => f.get(p as u32),
                None => f.get(self.items[self.items.len() - 1 - p].0),
            },
            Expr::Let(k) => f.get(lets[*k]),
            Expr::Call {
                function: callee,
                args,
                ..
            } => {
                for arg in args {
                    self.expr(f, function, lets, arg);
                }
                self.call_tail(f, function, lets, *callee);
            }
            Expr::Neg { dec: true, of, .. } => {
                self.expr(f, function, lets, of);
                f.op(I::Call(rt::DEC_NEG));
                self.decimal_result(f);
            }
            Expr::Neg { dec: false, of, .. } => {
                let x = f.local(ValType::I64);
                self.expr(f, function, lets, of);
                f.ops([
                    I::LocalTee(x),
                    I::I64Const(i64::MIN),
                    I::I64Eq,
                    I::If(BlockType::Empty),
                ]);
                self.set_overflow(f);
                f.ops([I::End, I::I64Const(0), I::LocalGet(x), I::I64Sub]);
            }
            Expr::Arith {
                op,
                dec: true,
                left,
                right,
                ..
            } => {
                self.expr(f, function, lets, left);
                self.expr(f, function, lets, right);
                match op {
                    ArithOp::Add => f.ops([I::I32Const(0), I::Call(rt::DEC_ADD)]),
                    ArithOp::Sub => f.ops([I::I32Const(1), I::Call(rt::DEC_ADD)]),
                    ArithOp::Mul => f.op(I::Call(rt::DEC_MUL)),
                }
                self.decimal_result(f);
            }
            Expr::Arith {
                op,
                dec: false,
                left,
                right,
                ..
            } => {
                let a = f.local(ValType::I64);
                let b = f.local(ValType::I64);
                let r = f.local(ValType::I64);
                self.expr(f, function, lets, left);
                f.set(a);
                self.expr(f, function, lets, right);
                f.set(b);
                let op = match op {
                    ArithOp::Add => rt::Checked::Add,
                    ArithOp::Sub => rt::Checked::Sub,
                    ArithOp::Mul => rt::Checked::Mul,
                };
                rt::checked(f, op, a, b, r);
                f.ops([I::I32Eqz, I::If(BlockType::Empty)]);
                self.set_overflow(f);
                f.ops([I::End, I::LocalGet(r)]);
            }
            Expr::Order {
                op,
                dec,
                left,
                right,
                ..
            } => {
                self.expr(f, function, lets, left);
                self.expr(f, function, lets, right);
                if *dec {
                    let c = f.local(ValType::I32);
                    f.ops([
                        I::Call(rt::DEC_CMP),
                        I::LocalTee(c),
                        I::I32Const(2),
                        I::I32Eq,
                        I::If(BlockType::Empty),
                    ]);
                    self.set_overflow(f);
                    f.ops([I::End, I::LocalGet(c), I::I32Const(0)]);
                    f.op(match op {
                        OrderOp::Lt => I::I32LtS,
                        OrderOp::Le => I::I32LeS,
                        OrderOp::Gt => I::I32GtS,
                        OrderOp::Ge => I::I32GeS,
                    });
                } else {
                    f.op(match op {
                        OrderOp::Lt => I::I64LtS,
                        OrderOp::Le => I::I64LeS,
                        OrderOp::Gt => I::I64GtS,
                        OrderOp::Ge => I::I64GeS,
                    });
                }
            }
            Expr::TextBefore { of, left, right } => {
                self.expr(f, function, lets, left);
                self.expr(f, function, lets, right);
                // Without the `Z` of each, `00Z` is before `00.5Z`.
                f.ops([
                    I::I32Const(i32::from(*of == Ty::Instant)),
                    I::Call(rt::TEXT_BEFORE),
                ]);
            }
            Expr::Equal { ty, left, right } => {
                self.expr(f, function, lets, left);
                self.expr(f, function, lets, right);
                f.op(I::Call(self.eq_fn(ty, false)));
            }
            Expr::Not(of) => {
                self.expr(f, function, lets, of);
                f.op(I::I32Eqz);
            }
            Expr::Length(of) => {
                self.expr(f, function, lets, of);
                f.op(I::Call(rt::TEXT_LEN));
            }
            Expr::ListCount(of) => {
                self.expr(f, function, lets, of);
                f.ops([I::ArrayLen, I::I64ExtendI32U]);
            }
            // The position is from 0, and proved to be in the list (SPEC.md
            // §7.40.2): outside it the read traps.
            Expr::ListAt {
                element,
                of,
                position,
                ..
            } => {
                self.expr(f, function, lets, of);
                self.expr(f, function, lets, position);
                self.list_at(f, element);
            }
            // A new array one longer: the items copied, then the item.
            Expr::ListAppend {
                element, of, item, ..
            } => {
                let rep = self.rep(element);
                let array = self.array_of(rep);
                let old = f.local(rf(array));
                let new = f.local(rf(array));
                let n = f.local(ValType::I32);
                self.expr(f, function, lets, of);
                f.set(old);
                f.get(old);
                f.ops([I::ArrayLen, I::LocalSet(n)]);
                f.ops([
                    I::LocalGet(n),
                    I::I32Const(1),
                    I::I32Add,
                    I::ArrayNewDefault(array),
                    I::LocalSet(new),
                ]);
                f.get(new);
                f.op(I::I32Const(0));
                f.get(old);
                f.ops([
                    I::I32Const(0),
                    I::LocalGet(n),
                    I::ArrayCopy {
                        array_type_index_dst: array,
                        array_type_index_src: array,
                    },
                ]);
                f.get(new);
                f.op(I::LocalGet(n));
                self.expr(f, function, lets, item);
                f.op(I::ArraySet(array));
                f.get(new);
            }
            Expr::Trim(of) => {
                self.expr(f, function, lets, of);
                f.op(I::Call(rt::TEXT_TRIM));
            }
            // Whether the text without the white space around it reads as
            // an `Int`, and the number it reads as (SPEC.md §7.27.2). The
            // number is asked for only where the text is proved to say one.
            Expr::IsInt(of) | Expr::ToInt(of, _) => {
                let ok = f.local(ValType::I32);
                self.expr(f, function, lets, of);
                f.op(I::Call(rt::TEXT_TRIM));
                f.op(I::Call(self.parse_int_fn()));
                match e {
                    Expr::IsInt(_) => f.ops([I::LocalSet(ok), I::Drop, I::LocalGet(ok)]),
                    _ => f.op(I::Drop),
                }
            }
            // A text with expressions inside (SPEC.md §7.30.4): the parts put
            // one after the other into a buffer, each as its word.
            Expr::Join(parts) => {
                let buf = f.local(rf(BUF));
                f.ops([I::Call(rt::BUF_NEW), I::LocalSet(buf)]);
                for part in parts {
                    f.get(buf);
                    self.expr(f, function, lets, part);
                    let ty = self.expr_ty(function, part);
                    self.put_word(f, &ty);
                }
                f.get(buf);
                f.op(I::Call(rt::BUF_TEXT));
            }
            // An option that holds nothing is a null reference (SPEC.md
            // §7.27.5, §12.5).
            Expr::IsNone(of) => {
                self.expr(f, function, lets, of);
                f.op(I::RefIsNull);
            }
            // A choice holding a case, and the case a `when` told it
            // holds (SPEC.md §7.29.6).
            Expr::Case { choice, case, of } => {
                self.expr(f, function, lets, of);
                self.make_case(f, *choice, *case);
            }
            Expr::IsCase { choice, case, of } => {
                self.expr(f, function, lets, of);
                f.op(get(self.choices[*choice], 0));
                f.ops([I::I32Const(*case as i32), I::I32Eq]);
            }
            Expr::CaseOf { of, case, .. } => {
                let Ty::Choice(name) = self.expr_ty(function, of) else {
                    unreachable!("a case of a choice");
                };
                let choice = self.choice_index(&name);
                self.expr(f, function, lets, of);
                self.take_case(f, choice, *case);
            }
            // What the option holds, or the fallback (SPEC.md §7.27.8).
            Expr::Else {
                of,
                otherwise,
                keep,
            } => {
                let option = self.expr_ty(function, of);
                let Ty::Option(inner) = &option else {
                    unreachable!("else on {option:?}");
                };
                let rep = self.rep(&option);
                let held = f.local(rep);
                let result = self.rep(&self.expr_ty(function, e));
                self.expr(f, function, lets, of);
                f.ops([
                    I::LocalTee(held),
                    I::RefIsNull,
                    I::If(BlockType::Result(result)),
                ]);
                self.expr(f, function, lets, otherwise);
                f.ops([I::Else, I::LocalGet(held)]);
                if !keep {
                    self.unwrap(f, inner);
                }
                f.op(I::End);
            }
            // A test told that it holds something (SPEC.md §7.27.4).
            Expr::Held(of) => {
                self.expr(f, function, lets, of);
                let ty = self.expr_ty(function, e);
                self.unwrap(f, &ty);
            }
            // The divisor is above zero (proved at the call): the remainder
            // of `i64.rem_s`, moved up by it when below zero (SPEC.md
            // §7.26.7).
            Expr::Remainder(a, b, _) => {
                self.expr(f, function, lets, a);
                self.expr(f, function, lets, b);
                self.remainder(f);
            }
            // The right side is not evaluated when the left side decides.
            Expr::And(left, right) => {
                self.expr(f, function, lets, left);
                f.op(I::If(BlockType::Result(ValType::I32)));
                self.expr(f, function, lets, right);
                f.ops([I::Else, I::I32Const(0), I::End]);
            }
            Expr::Or(left, right) => {
                self.expr(f, function, lets, left);
                f.ops([
                    I::If(BlockType::Result(ValType::I32)),
                    I::I32Const(1),
                    I::Else,
                ]);
                self.expr(f, function, lets, right);
                f.op(I::End);
            }
            Expr::Implies(left, right) => {
                self.expr(f, function, lets, left);
                f.op(I::If(BlockType::Result(ValType::I32)));
                self.expr(f, function, lets, right);
                f.ops([I::Else, I::I32Const(1), I::End]);
            }
        }
    }

    /// The item at a position from 0 of a list, both on the stack.
    fn list_at(&mut self, f: &mut Fb, element: &Ty) {
        f.ops([I::I32WrapI64]);
        self.element(f, element);
    }

    /// The remainder of two `Int`s on the stack, the divisor above zero.
    fn remainder(&mut self, f: &mut Fb) {
        let r = f.local(ValType::I64);
        let d = f.local(ValType::I64);
        f.ops([
            I::LocalTee(d),
            I::I64RemS,
            I::LocalTee(r),
            I::I64Const(0),
            I::I64LtS,
            I::If(BlockType::Result(ValType::I64)),
            I::LocalGet(r),
            I::LocalGet(d),
            I::I64Add,
            I::Else,
            I::LocalGet(r),
            I::End,
        ]);
    }

    /// `of` at the place `site` of the constant `k`, in a module that
    /// checks the rules of constants (SPEC.md §7.42.6.2): the rule the
    /// proofs would prove there is tested on the value the run has, and
    /// the first that is false ends the run. The places and their rules
    /// are those the proofs read (`at` in `entia_prove`).
    fn checked_at(
        &mut self,
        f: &mut Fb,
        function: &RunFunction,
        lets: &[u32],
        k: usize,
        site: usize,
        of: &Expr,
    ) {
        let program = self.program;
        // After a failure nothing more is computed or checked.
        self.unless_failed(f, function, lets);
        let check = |rule| Check {
            function: k,
            site,
            rule,
        };
        let invariant = |value: &str, name: &str| {
            check(CheckedRule::Invariant {
                value: value.to_string(),
                name: name.to_string(),
            })
        };
        let requires = |function: &str, name: &str| {
            check(CheckedRule::Requires {
                function: function.to_string(),
                name: name.to_string(),
            })
        };
        // Here `of` becomes a refinement: its own rules (SPEC.md §7.23.3).
        if let Some(&(_, refinement)) = function.refined.sites.iter().find(|(s, _)| *s == site) {
            let ty = self.expr_ty(function, of);
            let rep = self.rep(&ty);
            let value = f.local(rep);
            self.expr(f, function, lets, of);
            f.set(value);
            self.unless_failed(f, function, lets);
            let name = &program.refinements[refinement].name;
            for (index, rule) in program.invariants.iter().enumerate() {
                if rule.refinement && rule.value == refinement {
                    f.get(value);
                    f.op(I::Call(self.rule_fn(index)));
                    self.test(f, function, lets, invariant(name, &rule.name));
                }
            }
            f.get(value);
            return;
        }
        match of {
            // `isInt` is true of the text (SPEC.md §7.27.2).
            Expr::ToInt(text, _) => {
                let ok = f.local(ValType::I32);
                let number = f.local(ValType::I64);
                self.expr(f, function, lets, text);
                f.op(I::Call(rt::TEXT_TRIM));
                f.op(I::Call(self.parse_int_fn()));
                f.ops([I::LocalSet(ok), I::LocalSet(number)]);
                self.unless_failed(f, function, lets);
                f.get(ok);
                self.test(
                    f,
                    function,
                    lets,
                    requires("toInt", entia_check::standard::IS_NUMBER),
                );
                f.get(number);
            }
            // The position is from 0 to the count of the list less one
            // (SPEC.md §7.40.2).
            Expr::ListAt {
                element,
                of: list,
                position,
                ..
            } => {
                let rep = self.rep(&Ty::List(Box::new(element.clone())));
                let items = f.local(rep);
                let at = f.local(ValType::I64);
                self.expr(f, function, lets, list);
                f.set(items);
                self.expr(f, function, lets, position);
                f.set(at);
                self.unless_failed(f, function, lets);
                f.ops([I::LocalGet(at), I::I64Const(0), I::I64GeS, I::LocalGet(at)]);
                f.get(items);
                f.ops([I::ArrayLen, I::I64ExtendI32U, I::I64LtS, I::I32And]);
                self.test(
                    f,
                    function,
                    lets,
                    requires("at", entia_check::standard::IN_RANGE),
                );
                f.get(items);
                f.get(at);
                self.list_at(f, element);
            }
            // The divisor is above zero (SPEC.md §7.26.7).
            Expr::Remainder(a, b, _) => {
                let left = f.local(ValType::I64);
                let divisor = f.local(ValType::I64);
                self.expr(f, function, lets, a);
                f.set(left);
                self.expr(f, function, lets, b);
                f.set(divisor);
                self.unless_failed(f, function, lets);
                f.ops([I::LocalGet(divisor), I::I64Const(0), I::I64GtS]);
                self.test(
                    f,
                    function,
                    lets,
                    requires("remainder", entia_check::standard::POSITIVE_DIVISOR),
                );
                f.get(left);
                f.get(divisor);
                self.remainder(f);
            }
            // What the function called requires, of its arguments (SPEC.md
            // §7.19.2).
            Expr::Call {
                function: callee,
                args,
                ..
            } if !program.functions[*callee].requires.is_empty() => {
                let called = &program.functions[*callee];
                let locals: Vec<u32> = called
                    .params
                    .iter()
                    .map(|p| {
                        let rep = self.rep(&p.ty);
                        f.local(rep)
                    })
                    .collect();
                for (arg, local) in args.iter().zip(&locals) {
                    self.expr(f, function, lets, arg);
                    f.set(*local);
                }
                self.unless_failed(f, function, lets);
                for (r, rule) in called.requires.iter().enumerate() {
                    for local in &locals {
                        f.get(*local);
                    }
                    f.op(I::Call(self.requires_fn(*callee, r)));
                    let broken = match &rule.of {
                        Some(refinement) => invariant(refinement, &rule.name),
                        None => requires(&called.name, &rule.name),
                    };
                    self.test(f, function, lets, broken);
                }
                for local in &locals {
                    f.get(*local);
                }
                self.call_tail(f, function, lets, *callee);
            }
            Expr::Call { .. } => self.expr(f, function, lets, of),
            // A value that is made: its invariants (SPEC.md §7.19.4).
            _ => {
                let ty = self.expr_ty(function, of);
                self.expr(f, function, lets, of);
                let Ty::ValueRef(name) = &ty else {
                    return;
                };
                let v = self.value_index(name);
                let rules: Vec<usize> = (0..program.invariants.len())
                    .filter(|&i| {
                        !program.invariants[i].refinement && program.invariants[i].value == v
                    })
                    .collect();
                if rules.is_empty() {
                    return;
                }
                let rep = self.rep(&ty);
                let value = f.local(rep);
                f.set(value);
                self.unless_failed(f, function, lets);
                for index in rules {
                    for field in 0..program.values[v].fields.len() {
                        f.get(value);
                        f.op(get(self.values[v], field as u32));
                    }
                    f.op(I::Call(self.value_rule_fn(index)));
                    self.test(
                        f,
                        function,
                        lets,
                        invariant(name, &program.invariants[index].name),
                    );
                }
                f.get(value);
            }
        }
    }

    /// Tests the `Bool` on the stack: when it is false, the run ends with
    /// the failure of `check` (unless another came first).
    fn test(&mut self, f: &mut Fb, function: &RunFunction, lets: &[u32], check: Check) {
        let number = FAILED_BROKEN + self.checks.len() as i32;
        self.checks.push(check);
        f.ops([
            I::I32Eqz,
            I::If(BlockType::Empty),
            I::GlobalGet(self.overflow()),
            I::I32Eqz,
            I::If(BlockType::Empty),
            I::I32Const(number),
            I::GlobalSet(self.overflow()),
            I::End,
        ]);
        self.leave(f, function, lets);
        f.op(I::End);
    }

    /// The function `(params...) -> i32` that tests the rule `r` a
    /// function requires.
    fn requires_fn(&mut self, function: usize, r: usize) -> u32 {
        if let Some(index) = self.requires_fns.get(&(function, r)) {
            return *index;
        }
        let program = self.program;
        let called = &program.functions[function];
        let index = self.tester(
            format!("requires {}.{}", called.name, called.requires[r].name),
            called.params.clone(),
            &called.requires[r].expr,
        );
        self.requires_fns.insert((function, r), index);
        index
    }

    /// A function of `params` that gives the `Bool` of `expr`.
    fn tester(&mut self, name: String, params: Vec<Field>, expr: &Expr) -> u32 {
        let function = RunFunction {
            name: name.clone(),
            params,
            result: Ty::Bool,
            requires: Vec::new(),
            path: String::new(),
            sites: Vec::new(),
            let_types: Vec::new(),
            body: vec![FnStmt::Return(expr.clone())],
            commits: Vec::new(),
            fails: Vec::new(),
            pasted: Vec::new(),
            read_names: Default::default(),
            declared: None,
            role: Role::Plain,
            refined: Default::default(),
        };
        let reps: Vec<ValType> = function.params.iter().map(|p| self.rep(&p.ty)).collect();
        let index = self.funcs.len() as u32;
        self.funcs.push(Func {
            name,
            params: reps.clone(),
            results: vec![ValType::I32],
            body: None,
        });
        let mut f = Fb::new(reps.len() as u32);
        self.statements(&mut f, &function, &[], &function.body);
        f.op(I::Unreachable);
        self.funcs[index as usize].body = Some(f);
        index
    }

    /// The exported function of a function without parameters:
    /// `(trace: i32) -> length` (SPEC.md §12.8).
    fn function_entry(&mut self, k: usize, name: &str) -> u32 {
        let function = &self.program.functions[k];
        let mut f = Fb::new(1);
        let out = f.local(rf(BUF));
        let rep = self.rep(&function.result);
        let value = f.local(rep);
        f.ops([I::I32Const(0), I::GlobalSet(self.overflow())]);
        f.ops([I::I32Const(1), I::GlobalSet(self.depth())]);
        Self::nothing_made(&mut f);
        f.op(I::Call(self.functions[k]));
        f.set(value);
        f.ops([I::Call(rt::BUF_NEW), I::LocalSet(out)]);
        self.put(
            &mut f,
            out,
            &format!("{{\"function\":\"{}\",\"result\":", name),
        );
        f.ops([I::GlobalGet(self.overflow()), I::If(BlockType::Empty)]);
        self.put(&mut f, out, "\"failed\",\"failure\":{\"name\":\"");
        // A rule a constant's run checks (SPEC.md §7.42.6.2): the number
        // of its check.
        f.ops([
            I::GlobalGet(self.overflow()),
            I::I32Const(FAILED_BROKEN),
            I::I32GeS,
            I::If(BlockType::Empty),
        ]);
        self.put(&mut f, out, "BrokenRule\",\"check\":");
        f.get(out);
        f.ops([
            I::GlobalGet(self.overflow()),
            I::I32Const(FAILED_BROKEN),
            I::I32Sub,
            I::I64ExtendI32S,
            I::Call(rt::PUT_I64),
        ]);
        self.put(&mut f, out, "}}");
        f.op(I::Else);
        f.ops([
            I::GlobalGet(self.overflow()),
            I::I32Const(FAILED_TOO_DEEP),
            I::I32Eq,
            I::If(BlockType::Empty),
        ]);
        self.put(&mut f, out, "TooDeep");
        f.op(I::Else);
        self.put(&mut f, out, "Overflow");
        f.op(I::End);
        self.put(&mut f, out, "\"}}");
        f.op(I::End);
        f.op(I::Else);
        self.put(&mut f, out, "\"ok\",\"value\":");
        f.get(out);
        f.get(value);
        f.op(I::Call(self.json_fn(&function.result)));
        self.put(&mut f, out, "}");
        f.op(I::End);
        f.get(out);
        f.op(I::Call(rt::OUT));
        let index = self.funcs.len() as u32;
        self.funcs.push(Func {
            name: function.name.clone(),
            params: vec![ValType::I32],
            results: vec![ValType::I32],
            body: Some(f),
        });
        index
    }

    // ---- commands (SPEC.md §7.26) -------------------------------

    /// A call of import `k`.
    fn import(&self, k: usize) -> I<'static> {
        I::Call(IMPORTED + k as u32)
    }

    /// Copies the text on the stack to memory from address 0 and leaves its
    /// length.
    fn text_out(&mut self, f: &mut Fb) {
        let t = f.local(rf(BYTES));
        f.set(t);
        f.get(t);
        f.get(t);
        f.ops([I::ArrayLen, I::StructNew(BUF), I::Call(rt::OUT)]);
    }

    /// Leaves the function when a failure was recorded: nothing more
    /// happens outside the program after it.
    fn unless_failed(&mut self, f: &mut Fb, function: &RunFunction, lets: &[u32]) {
        f.ops([I::GlobalGet(self.overflow()), I::If(BlockType::Empty)]);
        self.leave(f, function, lets);
        f.op(I::End);
    }

    /// `mem_in(length) -> text`: the bytes in memory from address 0.
    fn mem_in_fn(&mut self) -> u32 {
        if let Some(index) = self.mem_in {
            return index;
        }
        let mut f = Fb::new(1);
        let i = f.local(ValType::I32);
        let res = f.local(rf(BYTES));
        f.ops([I::LocalGet(0), I::ArrayNewDefault(BYTES), I::LocalSet(res)]);
        count_loop(&mut f, i, 0, |f| {
            f.get(res);
            f.ops([
                I::LocalGet(i),
                I::LocalGet(i),
                I::I32Load8U(MemArg {
                    offset: 0,
                    align: 0,
                    target: MemArgTarget::Memory(0),
                    ordering: None,
                }),
                I::ArraySet(BYTES),
            ]);
        });
        f.get(res);
        let index = self.funcs.len() as u32;
        self.funcs.push(Func {
            name: "mem_in".to_string(),
            params: vec![ValType::I32],
            results: vec![rf(BYTES)],
            body: Some(f),
        });
        self.mem_in = Some(index);
        index
    }

    /// `parse_int(text) -> (value, ok)`: an optional `-` and decimal digits
    /// within the range of `Int` (SPEC.md §7.26.6, §7.27.2).
    fn parse_int_fn(&mut self) -> u32 {
        if let Some(index) = self.parse_int {
            return index;
        }
        let mut f = Fb::new(1);
        let n = f.local(ValType::I32);
        let i = f.local(ValType::I32);
        let c = f.local(ValType::I32);
        let acc = f.local(ValType::I64);
        let neg = f.local(ValType::I32);
        let not = [I::I64Const(0), I::I32Const(0), I::Return];
        f.ops([I::LocalGet(0), I::ArrayLen, I::LocalSet(n)]);
        f.ops([I::LocalGet(n), I::I32Eqz, I::If(BlockType::Empty)]);
        f.ops(not.clone());
        f.op(I::End);
        f.ops([
            I::LocalGet(0),
            I::I32Const(0),
            I::ArrayGetU(BYTES),
            I::I32Const(45),
            I::I32Eq,
            I::If(BlockType::Empty),
            I::I32Const(1),
            I::LocalSet(neg),
            I::I32Const(1),
            I::LocalSet(i),
            I::LocalGet(n),
            I::I32Const(1),
            I::I32Eq,
            I::If(BlockType::Empty),
        ]);
        f.ops(not.clone());
        f.ops([I::End, I::End]);
        // The digits are gathered below zero, where the range is one
        // larger.
        f.ops([
            I::Block(BlockType::Empty),
            I::Loop(BlockType::Empty),
            I::LocalGet(i),
            I::LocalGet(n),
            I::I32GeU,
            I::BrIf(1),
            I::LocalGet(0),
            I::LocalGet(i),
            I::ArrayGetU(BYTES),
            I::I32Const(48),
            I::I32Sub,
            I::LocalTee(c),
            I::I32Const(9),
            I::I32GtU,
            I::LocalGet(acc),
            I::I64Const(i64::MIN / 10),
            I::I64LtS,
            I::I32Or,
            I::If(BlockType::Empty),
        ]);
        f.ops(not.clone());
        f.ops([
            I::End,
            I::LocalGet(acc),
            I::I64Const(10),
            I::I64Mul,
            I::LocalTee(acc),
            I::I64Const(i64::MIN),
            I::LocalGet(c),
            I::I64ExtendI32U,
            I::I64Add,
            I::I64LtS,
            I::If(BlockType::Empty),
        ]);
        f.ops(not.clone());
        f.ops([
            I::End,
            I::LocalGet(acc),
            I::LocalGet(c),
            I::I64ExtendI32U,
            I::I64Sub,
            I::LocalSet(acc),
            I::LocalGet(i),
            I::I32Const(1),
            I::I32Add,
            I::LocalSet(i),
            I::Br(0),
            I::End,
            I::End,
            I::LocalGet(neg),
            I::I32Eqz,
            I::If(BlockType::Empty),
            I::LocalGet(acc),
            I::I64Const(i64::MIN),
            I::I64Eq,
            I::If(BlockType::Empty),
        ]);
        f.ops(not);
        f.ops([
            I::End,
            I::I64Const(0),
            I::LocalGet(acc),
            I::I64Sub,
            I::LocalSet(acc),
            I::End,
            I::LocalGet(acc),
            I::I32Const(1),
        ]);
        let index = self.funcs.len() as u32;
        self.funcs.push(Func {
            name: "parse_int".to_string(),
            params: vec![rf(BYTES)],
            results: vec![ValType::I64, ValType::I32],
            body: Some(f),
        });
        self.parse_int = Some(index);
        index
    }

    /// The function `(value) -> i32` that checks the refinement rule with
    /// this index among the invariants.
    fn rule_fn(&mut self, rule: usize) -> u32 {
        if let Some(index) = self.rules.get(&rule) {
            return *index;
        }
        let program = self.program;
        let invariant = &program.invariants[rule];
        let base = program.refinements[invariant.value].base.erased();
        let function = RunFunction {
            name: invariant.name.clone(),
            params: vec![Field {
                name: "value".to_string(),
                ty: base.clone(),
            }],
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
        let index = self.funcs.len() as u32;
        let rep = self.rep(&base);
        self.funcs.push(Func {
            name: format!("rule {}", invariant.name),
            params: vec![rep],
            results: vec![ValType::I32],
            body: None,
        });
        self.rules.insert(rule, index);
        let mut f = Fb::new(1);
        self.statements(&mut f, &function, &[], &function.body);
        f.op(I::Unreachable);
        self.funcs[index as usize].body = Some(f);
        index
    }

    /// `slot := Console.ask(question)` (SPEC.md §7.27.1): writes the
    /// question, reads one line and gives it as the text it is, or fails
    /// with `EndOfInput` when no line is left.
    fn ask(
        &mut self,
        f: &mut Fb,
        function: &RunFunction,
        lets: &[u32],
        slot: usize,
        question: &Expr,
    ) {
        let q = f.local(rf(BYTES));
        let n = f.local(ValType::I32);
        self.expr(f, function, lets, question);
        f.set(q);
        self.unless_failed(f, function, lets);
        f.get(q);
        self.text_out(f);
        f.op(self.import(PROMPT));
        f.op(self.import(READ));
        f.ops([
            I::LocalTee(n),
            I::I32Const(0),
            I::I32LtS,
            I::If(BlockType::Empty),
        ]);
        let ended = self.make_value(f, END_OF_INPUT);
        self.fail(f, function, lets, END_OF_INPUT, ended);
        f.ops([I::End, I::LocalGet(n), I::Call(self.mem_in_fn())]);
        f.set(lets[slot]);
        // Like everything an operation gives (SPEC.md §7.37); a `String`
        // has nothing to check.
        self.check_result(f, function, lets, lets[slot], &Ty::String, "Console.ask");
    }

    /// A command: its body as a function, and the exported
    /// `() -> i32` that reads its arguments, runs it and reports a failure
    /// (SPEC.md §7.26.6).
    fn effect_command(&mut self, k: usize) -> Option<u32> {
        let program = self.program;
        let command = &program.commands[k];
        let params: Vec<ValType> = command.params.iter().map(|p| self.rep(&p.ty)).collect();
        let inner = self.command_inner[k];
        let mut f = Fb::new(params.len() as u32);
        let lets: Vec<u32> = command
            .let_types
            .iter()
            .map(|ty| {
                let rep = self.rep(ty);
                f.local(rep)
            })
            .collect();
        self.statements(&mut f, command, &lets, &command.body);
        // The end of the body ends the command; one that gives a value
        // has returned on every path (SPEC.md §7.52.1).
        match command.refined.result {
            Some(_) => f.op(I::Unreachable),
            None => f.op(I::I32Const(0)),
        }
        self.funcs[inner as usize].body = Some(f);
        if !command
            .refined
            .params
            .iter()
            .all(entia_check::run::is_one_word)
        {
            return None;
        }

        // The exported function `(trace: i32) -> length`: the arguments are
        // read and checked at the boundary, every broken one listed; the
        // result, when there is one to print, is left in memory (SPEC.md
        // §12.4).
        let mut f = Fb::new(1);
        let out = f.local(rf(BUF));
        let values: Vec<u32> = params.iter().map(|rep| f.local(*rep)).collect();
        f.ops([I::RefNull(heap(BUF)), I::GlobalSet(FAIL)]);
        f.ops([I::RefNull(ANY), I::GlobalSet(self.broken_global())]);
        f.ops([I::I32Const(0), I::GlobalSet(self.overflow())]);
        f.ops([I::I32Const(1), I::GlobalSet(self.depth())]);
        f.ops([I::I32Const(0), I::GlobalSet(self.step_global())]);
        f.ops([I::LocalGet(0), I::GlobalSet(self.tracing_global())]);
        f.ops([I::Call(rt::BUF_NEW), I::GlobalSet(self.trace_global())]);
        f.ops([I::RefNull(heap(BUF)), I::GlobalSet(self.failed_at_global())]);
        // Nothing is deferred yet (SPEC.md §7.32.3), here or in the
        // commands it calls.
        let defers = self.defers_deep(&command.body);
        if defers {
            let array = self.deferred_array();
            f.ops([
                I::ArrayNewFixed {
                    array_type_index: array,
                    array_size: 0,
                },
                I::GlobalSet(self.deferred_global()),
            ]);
        }
        // The head of a failure: where the run failed, when a call failed.
        let opening = |g: &mut Self, f: &mut Fb| {
            f.ops([I::Call(rt::BUF_NEW), I::LocalSet(out)]);
            g.put(
                f,
                out,
                &format!(
                    "{{\"command\":\"{}\",\"result\":\"failed\",\"failure\":{{",
                    command.name
                ),
            );
            f.ops([
                I::GlobalGet(g.failed_at_global()),
                I::RefIsNull,
                I::I32Eqz,
                I::If(BlockType::Empty),
            ]);
            f.get(out);
            f.ops([
                I::GlobalGet(g.failed_at_global()),
                I::RefAsNonNull,
                I::Call(rt::PUT_BUF),
                I::End,
            ]);
        };
        let failure = |g: &mut Self, f: &mut Fb, head: String| {
            opening(g, f);
            g.put(f, out, &format!("\"name\":{head}"));
        };
        // The end of a failed run's result: its trace, and no aggregates.
        let closing = |g: &mut Self, f: &mut Fb| {
            g.put(f, out, "}");
            f.ops([I::GlobalGet(g.tracing_global()), I::If(BlockType::Empty)]);
            g.put(f, out, ",\"trace\":[");
            f.get(out);
            f.ops([
                I::GlobalGet(g.trace_global()),
                I::RefAsNonNull,
                I::Call(rt::PUT_BUF),
            ]);
            g.put(f, out, "]");
            f.op(I::End);
        };
        for (p, (param, ty)) in command
            .params
            .iter()
            .zip(&command.refined.params)
            .enumerate()
        {
            self.argument(&mut f, p, &param.name, ty, values[p]);
        }
        // A rule that failed while the arguments were checked (`Overflow`,
        // `TooDeep`) fails the run like a failure of the body.
        f.ops([
            I::GlobalGet(self.overflow()),
            I::I32Eqz,
            I::If(BlockType::Empty),
            I::GlobalGet(self.broken_global()),
            I::RefIsNull,
            I::I32Eqz,
            I::If(BlockType::Empty),
        ]);
        failure(
            self,
            &mut f,
            "\"BrokenInvariant\",\"fields\":{\"broken\":[".to_string(),
        );
        self.put_broken_arguments(&mut f, out);
        self.put(&mut f, out, "]}");
        closing(self, &mut f);
        self.put(&mut f, out, ",\"aggregates\":[]}");
        f.get(out);
        f.ops([I::Call(rt::OUT), I::Return, I::End]);
        // What the rules of the arguments worked out is not the command's.
        Self::nothing_made(&mut f);
        for value in &values {
            f.get(*value);
        }
        f.ops([I::Call(inner), I::Drop, I::End]);
        // The command ended well: the commits of its effects that have
        // one, in the order of its `uses` block, then its deferred calls,
        // in the order they were met (SPEC.md §7.32.2, §7.32.3).
        f.ops([
            I::GlobalGet(self.overflow()),
            I::I32Eqz,
            I::If(BlockType::Empty),
        ]);
        // Written before anything is kept: a value may nest too deep for it
        // (SPEC.md §12.8).
        let held = f.local(rf(BUF));
        f.ops([I::Call(self.held_json_fn()), I::LocalSet(held)]);
        for effect in &command.commits {
            let k = IMPORTS
                .iter()
                .position(|(module, name, ..)| module == effect && *name == "commit")
                .expect("the compiler provides the commit of an effect that has one");
            f.op(self.import(k));
        }
        if defers {
            let array = self.deferred_array();
            let list = f.local(rf(array));
            let i = f.local(ValType::I32);
            f.ops([I::GlobalGet(self.deferred_global()), I::RefAsNonNull]);
            f.set(list);
            f.ops([I::I32Const(0), I::LocalSet(i)]);
            f.ops([I::Block(BlockType::Empty), I::Loop(BlockType::Empty)]);
            f.ops([I::LocalGet(i)]);
            f.get(list);
            f.ops([I::ArrayLen, I::I32GeU, I::BrIf(1)]);
            f.get(list);
            f.ops([I::LocalGet(i), I::ArrayGet(array), I::RefAsNonNull]);
            self.text_out(&mut f);
            f.op(self.import(WRITE));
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
        // The result when it names aggregates or the trace was asked for
        // (SPEC.md §12.4); nothing to print otherwise.
        f.op(I::GlobalGet(self.tracing_global()));
        f.get(held);
        f.ops([
            get(BUF, 1),
            I::I32Or,
            I::I32Eqz,
            I::If(BlockType::Empty),
            I::I32Const(0),
            I::Return,
            I::End,
            I::Call(rt::BUF_NEW),
            I::LocalSet(out),
        ]);
        self.put(
            &mut f,
            out,
            &format!("{{\"command\":\"{}\",\"result\":\"ok\"", command.name),
        );
        f.ops([I::GlobalGet(self.tracing_global()), I::If(BlockType::Empty)]);
        self.put(&mut f, out, ",\"trace\":[");
        f.get(out);
        f.ops([
            I::GlobalGet(self.trace_global()),
            I::RefAsNonNull,
            I::Call(rt::PUT_BUF),
        ]);
        self.put(&mut f, out, "]");
        f.op(I::End);
        self.put(&mut f, out, ",\"aggregates\":[");
        f.get(out);
        f.get(held);
        f.op(I::Call(rt::PUT_BUF));
        self.put(&mut f, out, "]}");
        f.get(out);
        f.ops([I::Call(rt::OUT), I::Return, I::End]);
        // A failure of an action or a store: its JSON is in `FAIL`
        // (SPEC.md §7.28.7).
        f.ops([
            I::GlobalGet(self.overflow()),
            I::I32Const(stores::FAILED_STORE),
            I::I32Eq,
            I::If(BlockType::Empty),
        ]);
        opening(self, &mut f);
        f.get(out);
        f.ops([I::GlobalGet(FAIL), I::RefAsNonNull, I::Call(rt::PUT_BUF)]);
        f.op(I::End);
        // A failure is a value: its name, and its fields when it has some
        // (SPEC.md §7.60.6).
        f.ops([
            I::GlobalGet(self.overflow()),
            I::I32Const(FAILED_VALUE),
            I::I32Eq,
            I::If(BlockType::Empty),
        ]);
        for name in &command.fails {
            let value = self.if_failed_with(&mut f, name);
            failure(
                self,
                &mut f,
                format!("\"{}\"", entia_check::run::declared_name(name)),
            );
            let ty = program.failure_type(name).erased();
            let member = match &ty {
                Ty::ValueRef(_) => {
                    let fields = &program.values[self.value_index(name)].fields;
                    (!fields.is_empty()).then_some("fields")
                }
                _ => Some("value"),
            };
            if let Some(member) = member {
                self.put(&mut f, out, &format!(",\"{member}\":"));
                f.get(out);
                f.get(value);
                f.op(I::Call(self.json_fn(&ty)));
            }
            f.op(I::End);
        }
        f.op(I::End);
        for (code, name) in [(1, "Overflow"), (FAILED_TOO_DEEP, "TooDeep")] {
            f.ops([
                I::GlobalGet(self.overflow()),
                I::I32Const(code),
                I::I32Eq,
                I::If(BlockType::Empty),
            ]);
            failure(self, &mut f, format!("\"{name}\""));
            f.op(I::End);
        }
        closing(self, &mut f);
        self.put(&mut f, out, ",\"aggregates\":[]}");
        f.get(out);
        f.op(I::Call(rt::OUT));
        let index = self.funcs.len() as u32;
        self.funcs.push(Func {
            name: command.name.clone(),
            params: vec![ValType::I32],
            results: vec![ValType::I32],
            body: Some(f),
        });
        Some(index)
    }

    /// Whether a body defers a call, or calls a command that does
    /// (SPEC.md §7.32.3, §7.52.6).
    fn defers_deep(&self, body: &[FnStmt]) -> bool {
        self.somewhere(body, &|s| matches!(s, FnStmt::Defer(_)))
    }

    /// Whether `is` is true of a statement of the body, at any depth, or
    /// of one of a command it calls.
    fn somewhere(&self, body: &[FnStmt], is: &dyn Fn(&FnStmt) -> bool) -> bool {
        self.somewhere_but(body, is, &mut HashSet::new())
    }

    /// The same, not looking into the commands `seen` again.
    fn somewhere_but<'s>(
        &'s self,
        body: &'s [FnStmt],
        is: &dyn Fn(&FnStmt) -> bool,
        seen: &mut HashSet<&'s str>,
    ) -> bool {
        body.iter().any(|statement| {
            let called = match statement {
                FnStmt::Command { command, .. } if seen.insert(command) => {
                    (self.program.commands.iter())
                        .find(|c| c.name == *command)
                        .is_some_and(|c| self.somewhere_but(&c.body, is, seen))
                }
                _ => false,
            };
            called
                || is(statement)
                || (statement.blocks().iter()).any(|b| self.somewhere_but(b, is, seen))
        })
    }

    // ---- the module -------------------------------------------------------

    /// Leaves out every function that no export uses, through any number of
    /// calls, and says which of `IMPORTS` are used. A call by index is the
    /// only way one uses another.
    fn keep_used(&mut self, exports: &mut [(String, u32)]) -> [bool; IMPORTS.len()] {
        let called = |func: &Func| -> Vec<u32> {
            (func.body.as_ref().expect("defined").code.iter())
                .filter_map(|instruction| match instruction {
                    I::Call(index) => Some(*index),
                    I::RefFunc(_) | I::ReturnCall(_) => unreachable!("a use that is no call"),
                    _ => None,
                })
                .collect()
        };
        let mut used = vec![false; self.funcs.len()];
        let mut imports = [false; IMPORTS.len()];
        let mut left: Vec<u32> = exports.iter().map(|(_, index)| *index).collect();
        while let Some(index) = left.pop() {
            if let Some(import) = index.checked_sub(IMPORTED) {
                imports[import as usize] = true;
            } else if !std::mem::replace(&mut used[index as usize], true) {
                left.extend(called(&self.funcs[index as usize]));
            }
        }
        // Those that stay keep their order.
        let mut next = 0;
        let places: Vec<u32> = (used.iter())
            .map(|used| {
                next += u32::from(*used);
                next.wrapping_sub(1)
            })
            .collect();
        let mut at = 0;
        self.funcs.retain(|_| {
            at += 1;
            used[at - 1]
        });
        for func in &mut self.funcs {
            for instruction in &mut func.body.as_mut().expect("defined").code {
                if let I::Call(index) = instruction
                    && *index < IMPORTED
                {
                    *index = places[*index as usize];
                }
            }
        }
        for (_, index) in exports {
            *index = places[*index as usize];
        }
        imports
    }

    fn finish(mut self, exports: &[(String, u32)], imports: [bool; IMPORTS.len()]) -> Vec<u8> {
        // The imports come first in the index space (SPEC.md §7.26.6).
        let used: Vec<usize> = (0..IMPORTS.len()).filter(|&k| imports[k]).collect();
        let shift = used.len() as u32;
        let remap = |index: u32| match index.checked_sub(IMPORTED) {
            Some(k) => used
                .iter()
                .position(|&u| u == k as usize)
                .expect("a used import") as u32,
            None => index + shift,
        };
        for func in &mut self.funcs {
            for instruction in &mut func.body.as_mut().expect("defined").code {
                if let I::Call(index) = instruction {
                    *index = remap(*index);
                }
            }
        }
        let exports: Vec<(String, u32)> = exports
            .iter()
            .map(|(name, index)| (name.clone(), *index + shift))
            .collect();
        let mut module = Module::new();
        let mut types = TypeSection::new();
        let recursive: Vec<SubType> = self
            .types
            .into_iter()
            .map(|t| t.expect("every reserved type is defined"))
            .collect();
        let first_signature = recursive.len() as u32;
        types.ty().rec(recursive);
        let mut signatures: Vec<(Vec<ValType>, Vec<ValType>)> = Vec::new();
        let mut imports = ImportSection::new();
        for &k in &used {
            let (from, name, params, results) = IMPORTS[k];
            let signature = (params.to_vec(), results.to_vec());
            let index = match signatures.iter().position(|s| *s == signature) {
                Some(index) => index,
                None => {
                    types
                        .ty()
                        .function(signature.0.iter().copied(), signature.1.iter().copied());
                    signatures.push(signature);
                    signatures.len() - 1
                }
            };
            imports.import(
                from,
                name,
                EntityType::Function(first_signature + index as u32),
            );
        }
        let mut functions = FunctionSection::new();
        for func in &self.funcs {
            let signature = (func.params.clone(), func.results.clone());
            let index = match signatures.iter().position(|s| *s == signature) {
                Some(index) => index,
                None => {
                    types
                        .ty()
                        .function(signature.0.iter().copied(), signature.1.iter().copied());
                    signatures.push(signature);
                    signatures.len() - 1
                }
            };
            functions.function(first_signature + index as u32);
        }
        module.section(&types);
        if shift > 0 {
            module.section(&imports);
        }
        module.section(&functions);

        let mut memory = MemorySection::new();
        memory.memory(MemoryType {
            minimum: 1,
            maximum: None,
            memory64: false,
            shared: false,
            page_size_log2: None,
        });
        module.section(&memory);

        let mut globals = GlobalSection::new();
        globals.global(
            GlobalType {
                val_type: nullable(rf(BUF)),
                mutable: true,
                shared: false,
            },
            &ConstExpr::ref_null(heap(BUF)),
        );
        // The failure of a function run, 0 for none, and how deep its
        // calls are nested (SPEC.md §12.8).
        for _ in 0..2 {
            globals.global(
                GlobalType {
                    val_type: ValType::I32,
                    mutable: true,
                    shared: false,
                },
                &ConstExpr::i32_const(0),
            );
        }
        // The step and whether the run is traced; the trace and where the run
        // failed (SPEC.md §12.4).
        for _ in 0..2 {
            globals.global(
                GlobalType {
                    val_type: ValType::I32,
                    mutable: true,
                    shared: false,
                },
                &ConstExpr::i32_const(0),
            );
        }
        for _ in 0..2 {
            globals.global(
                GlobalType {
                    val_type: nullable(rf(BUF)),
                    mutable: true,
                    shared: false,
                },
                &ConstExpr::ref_null(heap(BUF)),
            );
        }
        // The failure: which value it is, and the value; the rules found
        // broken (SPEC.md §7.60.5, §7.37.2).
        globals.global(
            GlobalType {
                val_type: ValType::I32,
                mutable: true,
                shared: false,
            },
            &ConstExpr::i32_const(0),
        );
        for _ in 0..2 {
            globals.global(
                GlobalType {
                    val_type: ValType::Ref(RefType::ANYREF),
                    mutable: true,
                    shared: false,
                },
                &ConstExpr::ref_null(ANY),
            );
        }
        // The aggregates the run made (SPEC.md §12.4): `MADE_COUNT` and
        // `TRYING`, `MADE_ALL` and `MADE_UNDO`.
        debug_assert_eq!(globals.len(), MADE_COUNT);
        for _ in 0..2 {
            globals.global(
                GlobalType {
                    val_type: ValType::I32,
                    mutable: true,
                    shared: false,
                },
                &ConstExpr::i32_const(0),
            );
        }
        for ty in [MADES, UNDO] {
            globals.global(
                GlobalType {
                    val_type: nullable(rf(ty)),
                    mutable: true,
                    shared: false,
                },
                &ConstExpr::ref_null(heap(ty)),
            );
        }
        // The deferred texts (SPEC.md §7.32.3).
        if let Some(array) = self.deferred {
            globals.global(
                GlobalType {
                    val_type: nullable(rf(array)),
                    mutable: true,
                    shared: false,
                },
                &ConstExpr::ref_null(heap(array)),
            );
        }
        module.section(&globals);

        let mut export = ExportSection::new();
        export.export(crate::MEMORY, ExportKind::Memory, 0);
        for (name, index) in &exports {
            export.export(name, ExportKind::Func, *index);
        }
        module.section(&export);
        module.section(&DataCountSection { count: 1 });

        let mut code = CodeSection::new();
        let mut names = NameMap::new();
        for (k, &import) in used.iter().enumerate() {
            let (from, name, _, _) = IMPORTS[import];
            names.append(k as u32, &format!("{from}.{name}"));
        }
        for (index, func) in self.funcs.into_iter().enumerate() {
            names.append(index as u32 + shift, &func.name);
            let body = func.body.expect("every declared function is defined");
            let mut function = Function::new_with_locals_types(body.locals);
            for instruction in &body.code {
                function.instruction(instruction);
            }
            function.instruction(&I::End);
            code.function(&function);
        }
        module.section(&code);

        let mut data = DataSection::new();
        data.passive(self.data);
        module.section(&data);

        let mut name_section = NameSection::new();
        name_section.functions(&names);
        module.section(&name_section);
        module.finish()
    }
}
