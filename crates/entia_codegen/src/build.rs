//! Types, actions, commands and JSON output as WasmGC code.

use crate::runtime::{self as rt, count_loop};
use entia_check::core::{Dimension, Field, TagExpr, Ty};
use entia_check::run::{
    Action, Aggregate, ArithOp, Create, EachValue, Expr, Fill, FnStmt, Function as RunFunction,
    OrderOp, Program, StateRead, Stmt, Val, readable_type_name,
};
use std::collections::HashMap;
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
const FIXED_TYPES: u32 = 4;

/// The global that holds the failure of the action that just failed.
const FAIL: u32 = 0;
/// The most items a list literal puts on the stack at once.
const LIST_ON_STACK: usize = 16;
/// How deep the calls of a function run may nest (SPEC.md §12.8).
pub const CALL_DEPTH: i32 = 1000;
/// The failure global: a number went out of range, or the calls nested
/// too deep.
const FAILED_TOO_DEEP: i32 = 2;
/// The failure global: no line was left to read (SPEC.md §7.26.5).
const FAILED_END_OF_INPUT: i32 = 3;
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

mod results;
mod stores;

/// The functions a module may import (SPEC.md §7.26.6, §7.28.7), in this
/// order: module, name, parameters, results.
const IMPORTS: [(&str, &str, &[ValType], &[ValType]); 25] = [
    ("Console", "write", &[ValType::I32], &[]),
    ("Console", "prompt", &[ValType::I32], &[]),
    ("Console", "read", &[], &[ValType::I32]),
    ("entia", "argument", &[ValType::I32], &[ValType::I32]),
    // The stores, in the order of `STORES`: insert, save, get, all, delete.
    ("FileDb", "insert", &[ValType::I32], &[ValType::I64]),
    ("FileDb", "save", &[ValType::I32], &[]),
    ("FileDb", "get", &[ValType::I32], &[ValType::I32]),
    ("FileDb", "all", &[ValType::I32], &[ValType::I32]),
    ("FileDb", "delete", &[ValType::I32], &[ValType::I32]),
    ("MemoryDb", "insert", &[ValType::I32], &[ValType::I64]),
    ("MemoryDb", "save", &[ValType::I32], &[]),
    ("MemoryDb", "get", &[ValType::I32], &[ValType::I32]),
    ("MemoryDb", "all", &[ValType::I32], &[ValType::I32]),
    ("MemoryDb", "delete", &[ValType::I32], &[ValType::I32]),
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
];
const WRITE: usize = 0;
const PROMPT: usize = 1;
const READ: usize = 2;
const ARGUMENT: usize = 3;
const STORE_IMPORTS: usize = 4;
const IMPORT_ENTER: usize = 14;
const IMPORT_ITEM: usize = 15;
const IMPORT_LEAVE: usize = 16;
const IMPORT_INT: usize = 17;
const IMPORT_BOOL: usize = 18;
const IMPORT_IS_NULL: usize = 19;
const IMPORT_TEXT: usize = 20;
const IMPORT_COUNT: usize = 21;
const IMPORT_BROKEN: usize = 22;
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
}

impl Fb {
    pub fn new(params: u32) -> Self {
        Fb {
            params,
            locals: Vec::new(),
            asserted: Vec::new(),
            code: Vec::new(),
        }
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
}

impl Shape {
    fn field_slot(&self, field: usize) -> u32 {
        field as u32
    }

    fn dim_slot(&self, dim: usize) -> u32 {
        (self.fields.len() + dim) as u32
    }

    fn slots(&self) -> u32 {
        (self.fields.len() + self.dims.len()) as u32
    }
}

/// What a generated helper is for; the key of the lazily made functions.
#[derive(Clone, PartialEq, Eq, Hash)]
enum Helper {
    Json(Ty),
    Eq(Ty),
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

/// How an action function reports failure to its caller.
#[derive(Clone, Copy)]
enum Returns {
    /// A change action: the new aggregate, or null.
    Aggregate(u32),
    /// A delete action: 1, or 0.
    Flag,
}

/// The struct an action body changes: `old` is read, `cur` is rebuilt.
#[derive(Clone)]
struct Target {
    shape: Shape,
    old: u32,
    cur: u32,
}

/// A move: its dimension, source states, target state and how the
/// target's fields are filled.
#[derive(Clone, Copy)]
struct MoveOf<'m> {
    dim: usize,
    sources: &'m [usize],
    to: usize,
    fill: &'m [Fill],
}

impl<'m> MoveOf<'m> {
    fn new(dim: usize, sources: &'m [usize], to: usize, fill: &'m [Fill]) -> Self {
        MoveOf {
            dim,
            sources,
            to,
            fill,
        }
    }
}

#[derive(Clone)]
struct ActionCx<'a> {
    aggregate: &'a Aggregate,
    /// The action's data (SPEC.md §7.12.11) and the local of each of its
    /// let slots.
    data: Option<&'a RunFunction>,
    lets: Vec<u32>,
    /// The local of parameter 0.
    param_base: u32,
    returns: Returns,
    target: Target,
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
    /// Per aggregate: its `new` actions, then its change and delete actions.
    creates: Vec<Vec<u32>>,
    /// Per entity, the function of each of its constructors (SPEC.md §7.54).
    entity_creates: Vec<Vec<u32>>,
    /// Per aggregate, the functions of its constructors that make an
    /// `Unidentified<...>` (SPEC.md §7.34.2).
    drafts: Vec<Vec<u32>>,
    actions: Vec<Vec<u32>>,
    /// Per function of the program, its WebAssembly function.
    functions: Vec<u32>,
    /// The imports used so far, by their index in `IMPORTS`.
    imports: [bool; IMPORTS.len()],
    /// In the command being compiled, per let slot of an
    /// aggregate: the locals that say whether it is stored and in which
    /// store (SPEC.md §7.28.3).
    stored_flags: Vec<Option<(u32, u32)>>,
    /// Per let of an aggregate: whether it was made in the command and
    /// given to no store (SPEC.md §12.4).
    made_flags: Vec<Option<u32>>,
    /// The stores that command calls.
    command_stores: Vec<String>,
    /// While the body of a command is made: its lets that hold aggregates,
    /// as (local, aggregate, slot), which the command that was run reports
    /// at its end (SPEC.md §12.4).
    result_lets: Option<Vec<(u32, usize, usize)>>,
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
    /// Per aggregate and invariant that reads data (SPEC.md §7.44), the
    /// function that checks it, once made.
    aggregate_rules: HashMap<(usize, usize), u32>,
    /// The same for the invariants of entities, by the entity's index.
    entity_rule_fns: HashMap<(usize, usize), u32>,
    /// Whether code of an action is being made: a failed call there does
    /// not return at once; the action's checks after each value see the
    /// failure (SPEC.md §7.12.11).
    in_action: bool,
    /// In the action being made: per let slot a loop works out for each
    /// of its entities, the local of its array and how deep the loop is
    /// nested (SPEC.md §7.12.13): the array holds, per entity of the
    /// outermost loop, an array per entity of the next loop's list, and so
    /// on down to the values (just the values at depth 0); and inside such
    /// a loop, the local of the entity's position. `indices` are the
    /// positions of the entities of the loops around, the outermost first.
    each: HashMap<usize, (u32, usize)>,
    each_index: Option<u32>,
    indices: Vec<u32>,
    /// The constants whose run checks their rules (SPEC.md §7.42.6.2), by
    /// name, with their index among the functions; empty in a module
    /// that is built or run.
    checked: HashMap<String, usize>,
    /// The checks made so far, by their number.
    checks: Vec<Check>,
    /// Per function and rule it requires, the function that tests it.
    requires_fns: HashMap<(usize, usize), u32>,
}

/// The let slots of the values of the loops of a body, at any depth
/// (SPEC.md §7.12.13), each with how deep the loop it is the value of is
/// nested in its loop (0: its own).
fn each_slots(body: &[Stmt], out: &mut Vec<(usize, usize)>) {
    for stmt in body {
        match stmt {
            Stmt::ForEach { values, .. } => {
                out.extend(values.iter().map(|v| (v.slot, v.chain.len())))
            }
            Stmt::If {
                then, otherwise, ..
            } => {
                each_slots(then, out);
                each_slots(otherwise, out);
            }
            _ => {}
        }
    }
}

pub fn compile(program: &Program) -> Vec<u8> {
    compile_with(program, &[]).0
}

/// The module of `program` in which the run of each function of `checked`
/// (constants, by index) checks, where its body gets to one of its places,
/// the rule the proofs would prove there (SPEC.md §7.42.6.2). The first
/// that is false ends the run: it fails with `BrokenRule` and the number
/// of its check among those returned.
pub fn compile_checked(program: &Program, checked: &[usize]) -> (Vec<u8>, Vec<Check>) {
    compile_with(program, checked)
}

fn compile_with(program: &Program, checked: &[usize]) -> (Vec<u8>, Vec<Check>) {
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
        creates: Vec::new(),
        entity_creates: Vec::new(),
        drafts: Vec::new(),
        actions: Vec::new(),
        functions: Vec::new(),
        imports: [false; IMPORTS.len()],
        stored_flags: Vec::new(),
        made_flags: Vec::new(),
        command_stores: Vec::new(),
        result_lets: None,
        command_inner: Vec::new(),
        mem_in: None,
        deferred: None,
        parse_int: None,
        rules: HashMap::new(),
        aggregate_rules: HashMap::new(),
        entity_rule_fns: HashMap::new(),
        in_action: false,
        each: HashMap::new(),
        each_index: None,
        indices: Vec::new(),
        checked: checked
            .iter()
            .map(|&k| (program.functions[k].name.clone(), k))
            .collect(),
        checks: Vec::new(),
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
    g.declare_actions();
    // Before the actions: an action's expressions may call functions
    // (SPEC.md §7.12.11).
    g.declare_functions();
    g.define_actions();
    g.in_action = false;
    g.define_functions();
    let mut exports = Vec::new();
    for (k, function) in program.functions.iter().enumerate() {
        if function.params.is_empty() {
            let index = g.function_entry(k);
            exports.push((function.name.clone(), index));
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
    while let Some((helper, index)) = g.pending.pop() {
        let body = g.helper(&helper);
        g.funcs[index as usize].body = Some(body);
    }
    let checks = std::mem::take(&mut g.checks);
    (g.finish(&exports), checks)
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
            Ty::Refined { .. }
            | Ty::Identity { .. }
            | Ty::Unidentified(_)
            | Ty::Function { .. } => {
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
            Ty::Aggregate(name) => rf(self.aggregates[self.aggregate_index(name)].ty),
        }
    }

    fn choice_index(&self, name: &str) -> usize {
        let found = self.program.choices.iter().position(|c| c.name == name);
        found.expect("a declared choice")
    }

    /// Makes the choice `choice` holding the value on the stack as its
    /// case `case` (SPEC.md §7.29.6).
    fn make_case(&mut self, f: &mut Fb, choice: usize, case: usize) {
        let cases = self.program.choices[choice].cases.clone();
        // A choice without cases (a placeholder, SPEC.md §7.50.5).
        if cases.is_empty() {
            f.ops([I::Drop, I::I32Const(0), I::StructNew(self.choices[choice])]);
            return;
        }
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
        found.expect("a declared value")
    }

    fn entity_index(&self, name: &str) -> usize {
        let found = self.program.entities.iter().position(|e| e.name == name);
        found.expect("a declared entity")
    }

    /// The entity shape of an owned list of an aggregate.
    fn entity_of(&self, aggregate: &Aggregate, list: usize) -> (usize, Shape) {
        match &aggregate.fields[aggregate.lists[list]].ty {
            Ty::List(element) => match element.as_ref() {
                Ty::EntityRef(name) => {
                    let index = self.entity_index(name);
                    (index, self.entities[index].clone())
                }
                _ => unreachable!("an owned list holds entities"),
            },
            _ => unreachable!("an owned list is a list"),
        }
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

    /// Appends a constant text to the buffer in local `buf`.
    fn put(&mut self, f: &mut Fb, buf: u32, text: &str) {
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

    /// Whether the dimension reference in local `at` is in one of `states`.
    fn in_states(f: &mut Fb, base: u32, at: u32, states: &[usize]) {
        if states.is_empty() {
            f.op(I::I32Const(0));
        }
        for (k, state) in states.iter().enumerate() {
            f.get(at);
            f.op(I::RefTestNonNull(heap(base + 1 + *state as u32)));
            if k > 0 {
                f.op(I::I32Or);
            }
        }
    }

    /// Replaces slot `slot` of the target's struct by the value in local
    /// `value`: a new struct with every other slot copied.
    fn rebuild(f: &mut Fb, target: &Target, slot: u32, value: u32) {
        for k in 0..target.shape.slots() {
            if k == slot {
                f.get(value);
            } else {
                f.get(target.cur);
                f.op(get(target.shape.ty, k));
            }
        }
        f.op(I::StructNew(target.shape.ty));
        f.set(target.cur);
    }

    fn helper_fn(&mut self, helper: Helper) -> u32 {
        if let Some(index) = self.helpers.get(&helper) {
            return *index;
        }
        let buf = rf(BUF);
        let (name, params, results) = match &helper {
            Helper::Json(ty) => (format!("json {ty:?}"), vec![buf, self.rep(ty)], vec![]),
            Helper::Eq(ty) => {
                let rep = self.rep(ty);
                (format!("eq {ty:?}"), vec![rep, rep], vec![ValType::I32])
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
            Ty::Aggregate(name) => {
                let a = self.aggregate_index(name);
                self.helper_fn(Helper::JsonAggregate(a))
            }
            _ => self.helper_fn(Helper::Json(ty.clone())),
        }
    }

    /// The function `(a, b) -> i32` that compares two values (SPEC.md §12.3).
    fn eq_fn(&mut self, ty: &Ty) -> u32 {
        match ty {
            Ty::String | Ty::Date | Ty::Instant => rt::BYTES_EQ,
            Ty::Decimal => rt::DEC_EQ,
            _ => self.helper_fn(Helper::Eq(ty.clone())),
        }
    }

    // ---- generated helpers ------------------------------------------------

    fn helper(&mut self, helper: &Helper) -> Fb {
        match helper {
            Helper::Json(ty) => self.json(ty),
            Helper::Eq(ty) => self.eq(ty),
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
                let declared = &self.program.aggregates[*a];
                let key = declared.key;
                let prefix = format!(
                    "{{\"aggregate\":\"{}\",\"identity\":\"{}\"",
                    declared.name, declared.fields[key].name
                );
                self.put(&mut f, 0, &prefix);
                self.members(&mut f, true, *a, false);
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

    fn json(&mut self, ty: &Ty) -> Fb {
        let mut f = Fb::new(2);
        match ty {
            Ty::Refined { .. }
            | Ty::Identity { .. }
            | Ty::Unidentified(_)
            | Ty::Function { .. } => {
                unreachable!("the run form has no refinements or identities (SPEC.md §7.23.6)")
            }
            // `{"Case": value}` (SPEC.md §7.29.6).
            Ty::Choice(name) => {
                let choice = self.choice_index(name);
                let cases = self.program.choices[choice].cases.clone();
                for (k, case) in cases.iter().enumerate() {
                    f.ops([
                        I::LocalGet(1),
                        get(self.choices[choice], 0),
                        I::I32Const(k as i32),
                        I::I32Eq,
                        I::If(BlockType::Empty),
                    ]);
                    self.put(&mut f, 0, &format!("{{\"{}\":", case_name(case)));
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
                f.ops([I::Else, I::LocalGet(0), I::LocalGet(1)]);
                self.unwrap(&mut f, inner);
                f.op(I::Call(self.json_fn(inner)));
                f.op(I::End);
            }
            Ty::ValueRef(name) => {
                let index = self.value_index(name);
                let ty = self.values[index];
                self.put(&mut f, 0, "{");
                let fields = self.program.values[index].fields.clone();
                for (k, field) in fields.iter().enumerate() {
                    self.key(&mut f, 0, &field.name, k == 0);
                    f.ops([I::LocalGet(0), I::LocalGet(1), get(ty, k as u32)]);
                    f.op(I::Call(self.json_fn(&field.ty)));
                }
                self.put(&mut f, 0, "}");
            }
            Ty::EntityRef(name) => {
                let index = self.entity_index(name);
                self.put(&mut f, 0, "{");
                self.members(&mut f, false, index, true);
                self.put(&mut f, 0, "}");
            }
            Ty::Int | Ty::Decimal | Ty::String | Ty::Date | Ty::Instant | Ty::Aggregate(_) => {
                unreachable!("written by a runtime function or the aggregate's helper")
            }
        }
        f
    }

    fn eq(&mut self, ty: &Ty) -> Fb {
        let mut f = Fb::new(2);
        match ty {
            Ty::Refined { .. }
            | Ty::Identity { .. }
            | Ty::Unidentified(_)
            | Ty::Function { .. } => {
                unreachable!("the run form has no refinements or identities (SPEC.md §7.23.6)")
            }
            // The same case, and equal values (SPEC.md §7.29.6).
            Ty::Choice(name) => {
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
                    f.ops([I::Call(self.eq_fn(case)), I::Return, I::End]);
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
                let call = self.eq_fn(element);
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
                f.op(I::Call(self.eq_fn(inner)));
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
                        I::Call(self.eq_fn(&field.ty)),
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
            Ty::EntityRef(_) | Ty::Aggregate(_) => f.op(I::I32Const(0)),
            Ty::Decimal | Ty::String | Ty::Date | Ty::Instant => {
                unreachable!("compared by a runtime function")
            }
        }
        f
    }

    // ---- actions ----------------------------------------------------------

    fn declare_actions(&mut self) {
        let program = self.program;
        for (a, aggregate) in program.aggregates.iter().enumerate() {
            let ty = self.aggregates[a].ty;
            let params = |g: &mut Self, fields: &[Field], this: bool| -> Vec<ValType> {
                let mut out = if this { vec![rf(ty)] } else { Vec::new() };
                out.extend(fields.iter().map(|f| g.rep(&f.ty)));
                out
            };
            let mut creates = Vec::new();
            // A constructor gives null when a rule is broken or a value
            // fails (SPEC.md §7.25.1); the failure is in `FAIL`.
            for create in &aggregate.creates {
                creates.push(self.funcs.len() as u32);
                let params = params(self, &create.params, false);
                self.funcs.push(Func {
                    name: format!("{}.{}", aggregate.name, create.name),
                    params,
                    results: vec![nullable(rf(ty))],
                    body: None,
                });
            }
            let mut drafts = Vec::new();
            for create in &aggregate.drafts {
                drafts.push(self.funcs.len() as u32);
                let params = params(self, &create.params, false);
                self.funcs.push(Func {
                    name: format!("{}.{}", aggregate.name, create.name),
                    params,
                    results: vec![nullable(rf(ty))],
                    body: None,
                });
            }
            self.drafts.push(drafts);
            let mut actions = Vec::new();
            for action in &aggregate.actions {
                actions.push(self.funcs.len() as u32);
                let params = params(self, &action.params, true);
                let result = if action.delete {
                    ValType::I32
                } else {
                    nullable(rf(ty))
                };
                self.funcs.push(Func {
                    name: format!("{}.{}", aggregate.name, action.name),
                    params,
                    results: vec![result],
                    body: None,
                });
            }
            self.creates.push(creates);
            self.actions.push(actions);
        }
        // The constructors of entities, called by a command
        // (SPEC.md §7.54): like an aggregate's, null when one fails.
        for (e, made) in program.entity_creates.iter().enumerate() {
            let ty = self.entities[e].ty;
            let mut funcs = Vec::new();
            for create in made {
                funcs.push(self.funcs.len() as u32);
                let params = create.params.iter().map(|p| self.rep(&p.ty)).collect();
                self.funcs.push(Func {
                    name: format!("{}.{}", program.entities[e].name, create.name),
                    params,
                    results: vec![nullable(rf(ty))],
                    body: None,
                });
            }
            self.entity_creates.push(funcs);
        }
    }

    fn define_actions(&mut self) {
        let program = self.program;
        self.in_action = true;
        for (a, aggregate) in program.aggregates.iter().enumerate() {
            let lists = self.aggregate_lists(aggregate);
            for (k, create) in aggregate.creates.iter().enumerate() {
                let shape = self.aggregates[a].clone();
                let body = self.create(shape, a, &lists, create, &aggregate.creates, None);
                let index = self.creates[a][k];
                self.funcs[index as usize].body = Some(body);
            }
            for (k, create) in aggregate.drafts.iter().enumerate() {
                let shape = self.aggregates[a].clone();
                let body = self.create(
                    shape,
                    a,
                    &lists,
                    create,
                    &aggregate.drafts,
                    Some(aggregate.key),
                );
                let index = self.drafts[a][k];
                self.funcs[index as usize].body = Some(body);
            }
            for (k, action) in aggregate.actions.iter().enumerate() {
                let body = self.action(a, aggregate, action);
                let index = self.actions[a][k];
                self.funcs[index as usize].body = Some(body);
            }
        }
        // A constructor of an entity reads nothing of an aggregate:
        // `create` never reads its context's aggregate, so the first one
        // stands in for it.
        for (e, made) in program.entity_creates.iter().enumerate() {
            let lists = self.entity_lists(e);
            for (k, create) in made.iter().enumerate() {
                let shape = self.entities[e].clone();
                let body = self.create(shape, 0, &lists, create, made, None);
                let index = self.entity_creates[e][k];
                self.funcs[index as usize].body = Some(body);
            }
        }
    }

    /// A constructor: every field, every start state, then the identities
    /// of the entities it holds are checked unique (SPEC.md §7.14.1,
    /// §7.54.4, §12.3, 4). `lists`: the owned lists of what it makes, as
    /// (field, entity index).
    /// `without`: the identity's field, which an `Unidentified<...>`
    /// leaves to a store (SPEC.md §7.34.2); it holds 0 until then.
    /// `shape`: the aggregate's (`a`) or the entity's whose constructor it is.
    fn create(
        &mut self,
        shape: Shape,
        a: usize,
        lists: &[(usize, usize)],
        create: &Create,
        siblings: &[Create],
        without: Option<usize>,
    ) -> Fb {
        let program = self.program;
        let n = create.params.len();
        let mut f = Fb::new(n as u32);
        let lets = self.create_lets(&mut f, create);
        // Every rule is read, the broken ones are named; then the values
        // are worked out in order (SPEC.md §7.25.1).
        if let Some(data) = &create.data
            && !create.guards.is_empty()
        {
            let cx = ActionCx {
                aggregate: &program.aggregates[a],
                data: Some(data),
                lets: lets.clone(),
                param_base: 0,
                returns: Returns::Aggregate(shape.ty),
                target: Target {
                    shape: shape.clone(),
                    old: 0,
                    cur: 0,
                },
            };
            self.rules(&mut f, &cx, &create.guards, &create.rules);
        }
        // Its returns are tried in order (SPEC.md §7.57; a constructor
        // without `if` has one, whose way always holds): one is left as
        // soon as a condition on the way to it is false, and the first
        // whose way holds is made.
        let made = f.local(nullable(rf(shape.ty)));
        f.op(I::Block(BlockType::Empty));
        for (k, one) in std::iter::once(create)
            .chain(create.next.iter().map(|k| &siblings[*k]))
            .enumerate()
        {
            let own = match k {
                0 => lets.clone(),
                _ => self.create_lets(&mut f, one),
            };
            f.op(I::Block(BlockType::Empty));
            self.create_return(&mut f, &shape, a, one, &own, without, 0);
            f.set(made);
            f.ops([I::Br(1), I::End]);
        }
        f.ops([I::Unreachable, I::End]);
        f.get(made);
        f.op(I::RefAsNonNull);
        if !lists.is_empty() {
            let cur = f.local(nullable(rf(shape.ty)));
            f.set(cur);
            let cx = ActionCx {
                aggregate: &program.aggregates[a],
                data: create.data.as_ref(),
                lets,
                param_base: 0,
                returns: Returns::Aggregate(shape.ty),
                target: Target {
                    shape: shape.clone(),
                    old: cur,
                    cur,
                },
            };
            self.keys_unique(&mut f, &cx, cur, shape.ty, &shape, lists);
            f.get(cur);
        }
        f
    }

    /// A local for each let slot of a constructor's values.
    fn create_lets(&mut self, f: &mut Fb, create: &Create) -> Vec<u32> {
        create
            .data
            .iter()
            .flat_map(|d| &d.let_types)
            .map(|ty| {
                let rep = self.rep(ty);
                f.local(rep)
            })
            .collect()
    }

    /// The values of one return of a constructor, worked out in order,
    /// then what it makes on the stack. A condition on the way to it
    /// (SPEC.md §7.57) that is false branches out of the block `leave`
    /// levels up from here.
    #[allow(clippy::too_many_arguments)]
    fn create_return(
        &mut self,
        f: &mut Fb,
        shape: &Shape,
        a: usize,
        create: &Create,
        lets: &[u32],
        without: Option<usize>,
        leave: u32,
    ) {
        let program = self.program;
        let n = create.params.len();
        if let Some(data) = &create.data {
            let cx = ActionCx {
                aggregate: &program.aggregates[a],
                data: Some(data),
                lets: lets.to_vec(),
                param_base: 0,
                returns: Returns::Aggregate(shape.ty),
                target: Target {
                    shape: shape.clone(),
                    old: 0,
                    cur: 0,
                },
            };
            for (slot, value) in create.lets.iter().enumerate() {
                self.expr(f, data, lets, value);
                let rep = self.rep(&data.let_types[slot]);
                let held = f.local(rep);
                f.set(held);
                self.data_failed(f, &cx);
                f.get(held);
                f.set(lets[slot]);
                if create.path.contains(&slot) {
                    f.get(lets[slot]);
                    f.ops([I::I32Eqz, I::BrIf(leave)]);
                }
            }
        }
        let mut values = create.fields.iter();
        for (k, field) in shape.fields.iter().enumerate() {
            if without == Some(k) {
                f.op(I::I64Const(0));
                continue;
            }
            let value = values.next().expect("a value for every field set");
            match value {
                Val::Param(p) => f.op(I::LocalGet(*p as u32)),
                Val::Some(p) => {
                    f.op(I::LocalGet(*p as u32));
                    let Ty::Option(inner) = &field.ty else {
                        unreachable!("only an `Option` field wraps");
                    };
                    self.wrap(f, inner);
                }
                Val::Let(k) => f.get(lets[*k]),
                Val::Appended(_) | Val::Removed(_) | Val::Each(_) => {
                    unreachable!("a constructor sets whole fields")
                }
            }
        }
        for (d, start) in create.start.iter().enumerate() {
            for p in &start.fields {
                match p.checked_sub(n) {
                    Some(k) => f.get(lets[k]),
                    None => f.op(I::LocalGet(*p as u32)),
                }
            }
            f.op(I::StructNew(shape.dim_base[d] + 1 + start.state as u32));
        }
        f.op(I::StructNew(shape.ty));
    }

    /// The owned lists of `aggregate`, as (field, entity index).
    fn aggregate_lists(&self, aggregate: &Aggregate) -> Vec<(usize, usize)> {
        (0..aggregate.lists.len())
            .map(|l| (aggregate.lists[l], self.entity_of(aggregate, l).0))
            .collect()
    }

    fn action(&mut self, a: usize, aggregate: &Aggregate, action: &Action) -> Fb {
        let shape = self.aggregates[a].clone();
        let own = 1 + action.params.len();
        let mut f = Fb::new(own as u32);
        // The tests of states (SPEC.md §7.7.1), then the fields of states the
        // values read: the parameters after the action's own, so their
        // locals come first (SPEC.md §7.12.12).
        let read_types: Vec<Ty> = action
            .data
            .iter()
            .flat_map(|d| d.params.iter().skip(own))
            .map(|p| p.ty.clone())
            .collect();
        let read_locals: Vec<u32> = read_types
            .iter()
            .map(|ty| {
                let rep = self.rep(ty);
                f.local(rep)
            })
            .collect();
        let cur = f.local(rf(shape.ty));
        f.ops([I::LocalGet(0), I::LocalSet(cur)]);
        let lets: Vec<u32> = action
            .data
            .iter()
            .flat_map(|d| &d.let_types)
            .map(|ty| {
                let rep = self.rep(ty);
                f.local(rep)
            })
            .collect();
        // The arrays of the values loops work out (SPEC.md §7.12.13).
        self.each.clear();
        if let Some(data) = &action.data {
            let mut slots = Vec::new();
            each_slots(&action.body, &mut slots);
            for (slot, depth) in slots {
                let rep = self.nested_rep(&data.let_types[slot], depth);
                let array = self.array_of(rep);
                let local = f.local(ValType::Ref(RefType {
                    nullable: true,
                    heap_type: HeapType::Concrete(array),
                }));
                self.each.insert(slot, (local, depth));
            }
        }
        let cx = ActionCx {
            data: action.data.as_ref(),
            lets,
            aggregate,
            param_base: 1,
            returns: if action.delete {
                Returns::Flag
            } else {
                Returns::Aggregate(shape.ty)
            },
            target: Target { shape, old: 0, cur },
        };
        // The tests of states that mixed rules and conditions read, on the
        // aggregate before the step: the first parameters after the
        // action's own (SPEC.md §7.7.1).
        for (test, local) in action.tests.iter().zip(&read_locals) {
            self.cond(&mut f, &cx, test, None);
            f.set(*local);
        }
        // Every rule is read; the broken ones are named (SPEC.md §7.15.1).
        self.rules(&mut f, &cx, &action.guards, &action.rules);
        // The moves of a dimension whose state's fields are read, then the
        // fields (SPEC.md §7.12.12).
        for check in &action.checks {
            self.sources_hold(&mut f, &cx.target, check.dim, &check.sources);
            f.ops([I::I32Eqz, I::If(BlockType::Empty)]);
            let target = cx.target.clone();
            self.move_not_enabled(
                &mut f,
                &cx,
                &target,
                (check.dim, &check.sources, check.target),
                None,
            );
            f.op(I::End);
        }
        let tests = action.tests.len();
        for ((read, ty), local) in action
            .reads
            .iter()
            .zip(&read_types[tests..])
            .zip(&read_locals[tests..])
        {
            self.state_read(&mut f, &cx.target, read, ty);
            f.set(*local);
        }
        // Every value is worked out before any change (SPEC.md §12.3).
        if let Some(data) = cx.data {
            self.work_out(&mut f, &cx, data, &action.body);
        }
        self.stmts(&mut f, &cx, &action.body, None);
        if action.delete {
            f.op(I::I32Const(1));
        } else {
            self.keys_apart(&mut f, &cx);
            self.keys_deep(&mut f, &cx);
            f.get(cur);
        }
        f
    }

    /// An identity is unique in its aggregate per entity type (SPEC.md
    /// §7.14.1, §12.3, 4): `DuplicateKey` when an entity of an owned list
    /// has the identity of an entity in an earlier owned list of the same
    /// entity type. For each list, each earlier list of its type, then its
    /// entities in order; the first such identity is the failure's key.
    fn keys_apart(&mut self, f: &mut Fb, cx: &ActionCx<'_>) {
        let lists = cx.aggregate.lists.len();
        for later in 0..lists {
            for earlier in 0..later {
                let (index, shape) = self.entity_of(cx.aggregate, later);
                if self.entity_of(cx.aggregate, earlier).0 != index {
                    continue;
                }
                let key_field = self.program.entities[index].key;
                let key_ty = shape.fields[key_field].ty.clone();
                let (ty, array, slot) = self.owned(cx, later);
                let Ty::List(element) = &ty else {
                    unreachable!()
                };
                let (_, _, earlier_slot) = self.owned(cx, earlier);
                let first = f.local(rf(array));
                f.get(cx.target.cur);
                f.op(get(cx.target.shape.ty, earlier_slot));
                f.set(first);
                let second = f.local(rf(array));
                f.get(cx.target.cur);
                f.op(get(cx.target.shape.ty, slot));
                f.set(second);
                let i = f.local(ValType::I32);
                let n = f.local(ValType::I32);
                f.get(second);
                f.ops([I::ArrayLen, I::LocalSet(n)]);
                let key = f.local(self.rep(&key_ty));
                let mut read = Fb::new(0);
                self.element(&mut read, element);
                let (entity_ty, key_slot) = (shape.ty, shape.field_slot(key_field));
                count_loop(f, i, n, |f| {
                    f.get(second);
                    f.op(I::LocalGet(i));
                    f.ops(read.code);
                    f.op(get(entity_ty, key_slot));
                    f.set(key);
                    let found = self.find(f, first, element, &shape, key_field, key);
                    f.ops([
                        I::LocalGet(found),
                        I::I32Const(0),
                        I::I32GeS,
                        I::If(BlockType::Empty),
                    ]);
                    self.fail(f, cx, "DuplicateKey", Some((key, &key_ty)));
                    f.op(I::End);
                });
            }
        }
    }

    /// The owned lists of entity `index` (SPEC.md §7.14.10): its fields of
    /// type `List` of an entity, in field order, as (field, entity index).
    fn entity_lists(&self, index: usize) -> Vec<(usize, usize)> {
        let fields = &self.entities[index].fields;
        fields
            .iter()
            .enumerate()
            .filter_map(|(field, f)| match &f.ty {
                Ty::List(element) => match element.as_ref() {
                    Ty::EntityRef(name) => Some((field, self.entity_index(name))),
                    _ => None,
                },
                _ => None,
            })
            .collect()
    }

    /// An identity is unique in its aggregate per entity type at every
    /// depth (SPEC.md §7.14.10, §12.3, 4): when an entity owns entities,
    /// every entity of the aggregate is visited depth first, the lists in
    /// field order and each list in order; the first one whose identity an
    /// earlier entity of its type has is `DuplicateKey`.
    fn keys_deep(&mut self, f: &mut Fb, cx: &ActionCx<'_>) {
        let tops = self.aggregate_lists(cx.aggregate);
        // Only an aggregate whose entities own entities needs this; the
        // lists of the aggregate itself are `keys_apart`'s.
        if self
            .reachable(&tops)
            .iter()
            .all(|e| self.entity_lists(*e).is_empty())
        {
            return;
        }
        let (holder, holder_ty) = (cx.target.cur, cx.target.shape.ty);
        let holder_shape = cx.target.shape.clone();
        self.keys_unique(f, cx, holder, holder_ty, &holder_shape, &tops);
    }

    /// The entity types reachable through `lists`, at any depth.
    fn reachable(&self, lists: &[(usize, usize)]) -> Vec<usize> {
        let mut types = Vec::new();
        let mut todo: Vec<usize> = lists.iter().map(|(_, e)| *e).collect();
        while let Some(e) = todo.pop() {
            if !types.contains(&e) {
                types.push(e);
                todo.extend(self.entity_lists(e).into_iter().map(|(_, c)| c));
            }
        }
        types
    }

    /// Every entity held through `lists` of `holder`, visited depth first
    /// in field and list order: the first whose identity an earlier entity
    /// of its type has is `DuplicateKey` (SPEC.md §7.14.1, §12.3, 4).
    fn keys_unique(
        &mut self,
        f: &mut Fb,
        cx: &ActionCx<'_>,
        holder: u32,
        holder_ty: u32,
        holder_shape: &Shape,
        lists: &[(usize, usize)],
    ) {
        let types = self.reachable(lists);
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
        self.walk_keys(f, cx, holder, holder_ty, holder_shape, lists, &seen);
    }

    fn array_type(&mut self, ty: &Ty) -> u32 {
        match self.rep(ty) {
            ValType::Ref(r) => match r.heap_type {
                HeapType::Concrete(index) => index,
                _ => unreachable!(),
            },
            _ => unreachable!(),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn walk_keys(
        &mut self,
        f: &mut Fb,
        cx: &ActionCx<'_>,
        holder: u32,
        holder_ty: u32,
        holder_shape: &Shape,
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
            f.op(get(holder_ty, holder_shape.field_slot(field)));
            f.set(list);
            let i = f.local(ValType::I32);
            let n = f.local(ValType::I32);
            f.get(list);
            f.ops([I::ArrayLen, I::LocalSet(n)]);
            let item = f.local(self.rep(element));
            let key = f.local(self.rep(&key_ty));
            let mut read = Fb::new(0);
            self.element(&mut read, element);
            let children = self.entity_lists(e);
            count_loop(f, i, n, |f| {
                f.get(list);
                f.op(I::LocalGet(i));
                f.ops(read.code);
                f.set(item);
                f.get(item);
                f.op(get(shape.ty, shape.field_slot(key_field)));
                f.set(key);
                let found = self.find(f, seen_local, element, &shape, key_field, key);
                f.ops([
                    I::LocalGet(found),
                    I::I32Const(0),
                    I::I32GeS,
                    I::If(BlockType::Empty),
                ]);
                self.fail(f, cx, "DuplicateKey", Some((key, &key_ty)));
                f.op(I::End);
                let grown = Self::with(f, array, seen_local, item);
                f.get(grown);
                f.set(seen_local);
                if !children.is_empty() {
                    self.walk_keys(f, cx, item, shape.ty, &shape, &children, seen);
                }
            });
        }
    }

    /// Sets the failure and returns from the action. `key` is the local
    /// and type of the key of `NotFound` / `DuplicateKey`.
    fn fail(&mut self, f: &mut Fb, cx: &ActionCx<'_>, name: &str, key: Option<(u32, &Ty)>) {
        let buf = f.local(rf(BUF));
        f.ops([I::Call(rt::BUF_NEW), I::LocalSet(buf)]);
        match key {
            None => self.put(f, buf, &format!("\"name\":\"{name}\"")),
            Some((local, ty)) => {
                self.put(
                    f,
                    buf,
                    &format!("\"name\":\"{name}\",\"fields\":{{\"key\":"),
                );
                f.get(buf);
                f.get(local);
                f.op(I::Call(self.json_fn(ty)));
                self.put(f, buf, "}");
            }
        }
        f.get(buf);
        f.op(I::GlobalSet(FAIL));
        Self::fail_return(f, cx);
    }

    /// Starts the `broken` list of a `NotEnabled` (SPEC.md §7.15.1): a
    /// buffer and a count of its entries, in two locals; returns the first.
    fn broken_start(&mut self, f: &mut Fb) -> (u32, u32) {
        let buf = f.local(rf(BUF));
        let count = f.local(ValType::I32);
        f.ops([I::Call(rt::BUF_NEW), I::LocalSet(buf)]);
        self.put(f, buf, "\"name\":\"NotEnabled\",\"broken\":[");
        f.ops([I::I32Const(0), I::LocalSet(count)]);
        (buf, count)
    }

    /// Adds `entry`, a JSON object, to the list; with `key`, the local and
    /// type of an entity's key, the object gets a `key` member too.
    fn broken_entry(
        &mut self,
        f: &mut Fb,
        (buf, count): (u32, u32),
        entry: &str,
        key: Option<(u32, &Ty)>,
    ) {
        f.ops([I::LocalGet(count), I::If(BlockType::Empty)]);
        self.put(f, buf, ",");
        f.op(I::End);
        f.ops([
            I::LocalGet(count),
            I::I32Const(1),
            I::I32Add,
            I::LocalSet(count),
        ]);
        match key {
            None => self.put(f, buf, entry),
            Some((local, ty)) => {
                self.put(f, buf, &entry[..entry.len() - 1]);
                self.put(f, buf, ",\"key\":");
                f.get(buf);
                f.get(local);
                f.op(I::Call(self.json_fn(ty)));
                self.put(f, buf, "}");
            }
        }
    }

    /// Fails with the list when it has an entry.
    fn broken_end(&mut self, f: &mut Fb, cx: &ActionCx<'_>, (buf, count): (u32, u32)) {
        f.ops([I::LocalGet(count), I::If(BlockType::Empty)]);
        self.put(f, buf, "]");
        f.get(buf);
        f.op(I::GlobalSet(FAIL));
        Self::fail_return(f, cx);
        f.op(I::End);
    }

    /// `NotEnabled` for a move whose dimension is in none of its sources:
    /// the move as written, `status: Open or Picked to Shipped`.
    fn move_not_enabled(
        &mut self,
        f: &mut Fb,
        cx: &ActionCx<'_>,
        target: &Target,
        mv: (usize, &[usize], usize),
        key: Option<(u32, &Ty)>,
    ) {
        let (dim, sources, to) = mv;
        let dimension = &target.shape.dims[dim];
        let from: Vec<&str> = sources
            .iter()
            .map(|s| dimension.states[*s].name.as_str())
            .collect();
        let text = format!(
            "{{\"move\":\"{}: {} to {}\"}}",
            dimension.name,
            from.join(" or "),
            dimension.states[to].name
        );
        let broken = self.broken_start(f);
        self.broken_entry(f, broken, &text, key);
        self.broken_end(f, cx, broken);
    }

    /// The values of an action's body along the path its conditions
    /// choose, all read on the state before the step (SPEC.md §12.3).
    fn work_out(&mut self, f: &mut Fb, cx: &ActionCx<'_>, data: &RunFunction, body: &[Stmt]) {
        for stmt in body {
            match stmt {
                Stmt::Let { slot, value } => {
                    self.expr(f, data, &cx.lets, value);
                    // The value is set only when nothing failed.
                    let rep = self.rep(&data.let_types[*slot]);
                    let held = f.local(rep);
                    f.set(held);
                    self.data_failed(f, cx);
                    f.get(held);
                    f.set(cx.lets[*slot]);
                }
                Stmt::If {
                    cond,
                    then,
                    otherwise,
                } => {
                    self.cond(f, cx, cond, None);
                    f.op(I::If(BlockType::Empty));
                    self.work_out(f, cx, data, then);
                    f.op(I::Else);
                    self.work_out(f, cx, data, otherwise);
                    f.op(I::End);
                }
                // For every entity of the list before the step, in order
                // (SPEC.md §7.12.13): the entity is the data's parameter
                // `param`, whose local has its index.
                Stmt::ForEach { list, values, .. } => {
                    for value in values {
                        self.each_value(f, cx, data, *list, value);
                    }
                }
                _ => {}
            }
        }
    }

    /// A value of a loop for every entity of its list before the step, in
    /// order, into the array of its let slot (SPEC.md §7.12.13). The entity
    /// is the data's parameter `param`, whose local has its index.
    fn each_value(
        &mut self,
        f: &mut Fb,
        cx: &ActionCx<'_>,
        data: &RunFunction,
        list: usize,
        value: &EachValue,
    ) {
        let (_, ty, array, field_slot, _, shape) = self.list_in(cx, None, list);
        let Ty::List(element) = &ty else {
            unreachable!()
        };
        let old = Self::old_list_of(f, &cx.target, array, field_slot);
        // Of a loop nested `d` deep: per entity, an array per entity of
        // its own list of ... the values (SPEC.md §7.12.13).
        let chain: &[(usize, usize)] = value.chain.as_slice();
        let local = &value.local;
        let rep = self.nested_rep(&data.let_types[value.slot], chain.len());
        let values = self.array_of(rep);
        let out = self.each[&value.slot].0;
        let i = f.local(ValType::I32);
        let n = f.local(ValType::I32);
        let held = f.local(rep);
        f.get(old);
        f.ops([I::ArrayLen, I::LocalTee(n), I::ArrayNewDefault(values)]);
        f.set(out);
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
        f.get(old);
        f.op(I::LocalGet(i));
        self.element(f, element);
        f.op(I::LocalSet(value.param as u32));
        self.each_row(f, cx, data, value.slot, &shape, value.param, chain, local);
        f.set(held);
        f.get(out);
        f.op(I::LocalGet(i));
        f.get(held);
        f.ops([
            I::ArraySet(values),
            I::LocalGet(i),
            I::I32Const(1),
            I::I32Add,
            I::LocalSet(i),
            I::Br(0),
            I::End,
            I::End,
        ]);
    }

    /// How a loop's value `slot` of type `ty` is held per entity of a loop
    /// nested `d` deep in it: the value itself for `d = 0`, else an array
    /// per entity of the next loop's list of how it is held one deeper.
    fn nested_rep(&mut self, ty: &Ty, d: usize) -> ValType {
        let mut rep = self.rep(ty);
        for _ in 0..d {
            rep = ValType::Ref(RefType {
                nullable: true,
                heap_type: HeapType::Concrete(self.array_of(rep)),
            });
        }
        rep
    }

    /// Puts on the stack what a loop's value holds for the entity in
    /// `param`, of shape `shape`: with no loops below (`chain` empty) the
    /// value worked out for it; else, per entity of the list in field
    /// `chain[0].0` (each in parameter `chain[0].1`), what it holds one
    /// loop deeper. One rule at every depth (SPEC.md §7.12.13).
    #[allow(clippy::too_many_arguments)]
    fn each_row(
        &mut self,
        f: &mut Fb,
        cx: &ActionCx<'_>,
        data: &RunFunction,
        slot: usize,
        shape: &Shape,
        param: usize,
        chain: &[(usize, usize)],
        local: &Expr,
    ) {
        let Some((&(field, inner), rest)) = chain.split_first() else {
            self.expr(f, data, &cx.lets, local);
            self.data_failed(f, cx);
            return;
        };
        let Ty::List(inner_element) = shape.fields[field].ty.clone() else {
            unreachable!("a nested loop is over a list")
        };
        let Ty::EntityRef(name) = inner_element.as_ref() else {
            unreachable!("an owned list holds entities")
        };
        let inner_shape = self.entities[self.entity_index(name)].clone();
        let item_rep = self.rep(&inner_element);
        let items = f.local(rf(self.array_of(item_rep)));
        f.op(I::LocalGet(param as u32));
        f.op(get(shape.ty, shape.field_slot(field)));
        f.set(items);
        let element_rep = self.nested_rep(&data.let_types[slot], rest.len());
        let row_values = self.array_of(element_rep);
        let j = f.local(ValType::I32);
        let m = f.local(ValType::I32);
        let one = f.local(element_rep);
        let row = f.local(rf(row_values));
        f.get(items);
        f.ops([I::ArrayLen, I::LocalTee(m), I::ArrayNewDefault(row_values)]);
        f.set(row);
        f.ops([
            I::I32Const(0),
            I::LocalSet(j),
            I::Block(BlockType::Empty),
            I::Loop(BlockType::Empty),
            I::LocalGet(j),
            I::LocalGet(m),
            I::I32GeU,
            I::BrIf(1),
        ]);
        f.get(items);
        f.op(I::LocalGet(j));
        self.element(f, &inner_element);
        f.op(I::LocalSet(inner as u32));
        self.each_row(f, cx, data, slot, &inner_shape, inner, rest, local);
        f.set(one);
        f.get(row);
        f.op(I::LocalGet(j));
        f.get(one);
        f.ops([
            I::ArraySet(row_values),
            I::LocalGet(j),
            I::I32Const(1),
            I::I32Add,
            I::LocalSet(j),
            I::Br(0),
            I::End,
            I::End,
        ]);
        f.get(row);
    }

    /// After a value of the action's data: when it failed (`Overflow`,
    /// `TooDeep`), the action fails with that (SPEC.md §12.8).
    fn data_failed(&mut self, f: &mut Fb, cx: &ActionCx<'_>) {
        f.ops([I::GlobalGet(self.overflow()), I::If(BlockType::Empty)]);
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
        Self::fail_return(f, cx);
        f.op(I::End);
    }

    fn fail_return(f: &mut Fb, cx: &ActionCx<'_>) {
        match cx.returns {
            Returns::Aggregate(ty) => f.op(I::RefNull(heap(ty))),
            Returns::Flag => f.op(I::I32Const(0)),
        }
        f.op(I::Return);
    }

    /// A tag expression on the state before the step; leaves an i32.
    /// Every rule is read, the broken ones are named (SPEC.md §7.15.1):
    /// first the parts on data, each worked out once (`Value(k)` reads
    /// `rules[k]`, SPEC.md §7.7.1), then each rule as a condition.
    fn rules(
        &mut self,
        f: &mut Fb,
        cx: &ActionCx<'_>,
        guards: &[entia_check::run::NamedRule],
        rules: &[Expr],
    ) {
        if guards.is_empty() {
            return;
        }
        let mut values = Vec::new();
        for e in rules {
            let data = cx
                .data
                .expect("a rule on data is read with the action's data");
            self.expr(f, data, &cx.lets, e);
            self.data_failed(f, cx);
            let local = f.local(ValType::I32);
            f.set(local);
            values.push(local);
        }
        let read = ActionCx {
            lets: values,
            ..cx.clone()
        };
        let broken = self.broken_start(f);
        for rule in guards {
            self.cond(f, &read, &rule.cond, None);
            f.ops([I::I32Eqz, I::If(BlockType::Empty)]);
            let entry = match &rule.action {
                None => format!("{{\"rule\":\"{}\"}}", rule.name),
                Some(action) => {
                    format!("{{\"rule\":\"{}\",\"action\":\"{action}\"}}", rule.name)
                }
            };
            self.broken_entry(f, broken, &entry, None);
            f.op(I::End);
        }
        self.broken_end(f, cx, broken);
    }

    fn cond(&mut self, f: &mut Fb, cx: &ActionCx<'_>, expr: &TagExpr, entity: Option<&Target>) {
        match expr {
            TagExpr::Lit(b) => f.op(I::I32Const(i32::from(*b))),
            TagExpr::Not(e) => {
                self.cond(f, cx, e, entity);
                f.op(I::I32Eqz);
            }
            TagExpr::And(a, b) | TagExpr::Or(a, b) => {
                self.cond(f, cx, a, entity);
                self.cond(f, cx, b, entity);
                f.op(if matches!(expr, TagExpr::And(..)) {
                    I::I32And
                } else {
                    I::I32Or
                });
            }
            TagExpr::Is(d, states) => self.tag_is(f, &cx.target, *d, states),
            TagExpr::Line(d, states) => {
                let entity = entity.expect("a loop entity");
                self.tag_is(f, entity, *d, states);
            }
            TagExpr::Each(..) => unreachable!("only invariants hold `each`"),
            TagExpr::All(l, d, states) | TagExpr::Any(l, d, states) => {
                let all = matches!(expr, TagExpr::All(..));
                let (_, shape) = self.entity_of(cx.aggregate, *l);
                let list_ty = cx.aggregate.fields[cx.aggregate.lists[*l]].ty.clone();
                let slot = cx.target.shape.field_slot(cx.aggregate.lists[*l]);
                let holder = cx.target.clone();
                self.quantify(f, all, &holder, &list_ty, slot, &shape, *d, states);
            }
            // The loop entity's own list `l` (SPEC.md §7.14.10).
            TagExpr::Sub(all, l, d, states) => {
                let entity = entity.expect("a loop entity");
                let (holder, list_ty, _, slot, _, shape) = self.list_in(cx, Some(entity), *l);
                self.quantify(f, *all, &holder, &list_ty, slot, &shape, *d, states);
            }
            // The condition on data worked out for the loop's entity
            // (SPEC.md §7.56).
            TagExpr::Data(_, slot) => self.each_read(f, *slot, &Ty::Bool),
            // The part on data of a condition, worked out before the step
            // (SPEC.md §7.7.1).
            TagExpr::Value(slot) => f.get(cx.lets[*slot]),
        }
    }

    /// `all` (or `any`) entity of the list in field `slot` of `holder`,
    /// before the step, has dimension `d` in `states`; leaves an i32.
    #[allow(clippy::too_many_arguments)]
    fn quantify(
        &mut self,
        f: &mut Fb,
        all: bool,
        holder: &Target,
        list_ty: &Ty,
        slot: u32,
        shape: &Shape,
        d: usize,
        states: &[usize],
    ) {
        let Ty::List(element) = list_ty else {
            unreachable!()
        };
        let array = self.rep(list_ty);
        let list = f.local(array);
        let i = f.local(ValType::I32);
        let n = f.local(ValType::I32);
        let result = f.local(ValType::I32);
        let state = f.local(rf(shape.dim_base[d]));
        f.get(holder.old);
        f.op(get(holder.shape.ty, slot));
        f.set(list);
        f.get(list);
        f.ops([
            I::ArrayLen,
            I::LocalSet(n),
            I::I32Const(i32::from(all)),
            I::LocalSet(result),
        ]);
        let mut read = Fb::new(0);
        self.element(&mut read, element);
        let (ty, slot, base) = (shape.ty, shape.dim_slot(d), shape.dim_base[d]);
        count_loop(f, i, n, |f| {
            f.get(list);
            f.op(I::LocalGet(i));
            f.ops(read.code);
            f.op(get(ty, slot));
            f.set(state);
            Self::in_states(f, base, state, states);
            if all {
                f.op(I::I32Eqz);
            }
            // The first entity that decides it ends the loop.
            f.ops([
                I::If(BlockType::Empty),
                I::I32Const(i32::from(!all)),
                I::LocalSet(result),
                I::Br(2),
                I::End,
            ]);
        });
        f.op(I::LocalGet(result));
    }

    fn tag_is(&mut self, f: &mut Fb, target: &Target, d: usize, states: &[usize]) {
        let base = target.shape.dim_base[d];
        let state = f.local(rf(base));
        f.get(target.old);
        f.op(get(target.shape.ty, target.shape.dim_slot(d)));
        f.set(state);
        Self::in_states(f, base, state, states);
    }

    fn param(cx: &ActionCx<'_>, p: usize) -> u32 {
        cx.param_base + p as u32
    }

    /// Leaves the value an action writes into a field of type `field`.
    fn val(&mut self, f: &mut Fb, cx: &ActionCx<'_>, value: &Val, field: &Ty) {
        match value {
            Val::Param(p) => f.op(I::LocalGet(Self::param(cx, *p))),
            Val::Some(p) => {
                f.op(I::LocalGet(Self::param(cx, *p)));
                let Ty::Option(inner) = field else {
                    unreachable!("only an `Option` field wraps");
                };
                self.wrap(f, inner);
            }
            Val::Let(slot) => f.get(cx.lets[*slot]),
            // The value worked out for the loop's entity (SPEC.md §7.12.13).
            Val::Each(slot) => self.each_read(f, *slot, field),
            Val::Appended(_) | Val::Removed(_) => unreachable!("handled as a list edit"),
        }
    }

    /// The value of let slot `slot` a loop worked out for the entity it is
    /// at, of type `ty` (SPEC.md §7.12.13); in a loop nested `d` deep, the
    /// one in the arrays of the entities of the loops around it, the
    /// outermost first.
    fn each_read(&mut self, f: &mut Fb, slot: usize, ty: &Ty) {
        let (array, d) = self.each[&slot];
        f.get(array);
        let around = self.indices[self.indices.len() - 1 - d..self.indices.len() - 1].to_vec();
        for (k, index) in around.into_iter().enumerate() {
            f.get(index);
            let rep = self.nested_rep(ty, d - k);
            let array = self.array_of(rep);
            f.ops([I::ArrayGet(array), I::RefAsNonNull]);
        }
        f.get(self.each_index.expect("inside the loop"));
        self.element(f, ty);
    }

    /// Puts the field a state read reads on the stack, from the state its
    /// dimension is in before the step (SPEC.md §7.12.12): `ty` is the
    /// read's type, the field's or an option of it.
    fn state_read(&mut self, f: &mut Fb, target: &Target, read: &StateRead, ty: &Ty) {
        let shape = &target.shape;
        let base = shape.dim_base[read.dim];
        let states = shape.dims[read.dim].states.clone();
        let from = f.local(rf(base));
        f.get(target.old);
        f.op(get(shape.ty, shape.dim_slot(read.dim)));
        f.set(from);
        let rep = self.rep(ty);
        let held: Vec<(usize, usize, bool)> = read
            .states
            .iter()
            .enumerate()
            .filter_map(|(s, field)| field.map(|(i, option)| (s, i, option)))
            .collect();
        for (s, i, option) in &held {
            let state_ty = base + 1 + *s as u32;
            f.get(from);
            f.ops([
                I::RefTestNonNull(heap(state_ty)),
                I::If(BlockType::Result(rep)),
            ]);
            f.get(from);
            f.ops([I::RefCastNonNull(heap(state_ty)), get(state_ty, *i as u32)]);
            if !option && !read.unwrap {
                let field_ty = states[*s].fields[*i].ty.clone();
                self.wrap(f, &field_ty);
            }
            f.op(I::Else);
        }
        // A state without the field: none; with `unwrap` every state the
        // dimension can be in here has it.
        if read.unwrap {
            f.op(I::Unreachable);
        } else {
            f.op(I::RefNull(heap_of(rep)));
        }
        for _ in &held {
            f.op(I::End);
        }
    }

    /// A move on `target`: the test of its sources is left to the caller;
    /// this builds the target state from parameters and carried fields and
    /// puts it in the dimension's slot.
    fn fire(&mut self, f: &mut Fb, cx: &ActionCx<'_>, target: &Target, mv: &MoveOf<'_>) {
        let MoveOf {
            dim,
            sources,
            to,
            fill,
        } = *mv;
        let shape = &target.shape;
        let base = shape.dim_base[dim];
        let states = &shape.dims[dim].states;
        let from = f.local(rf(base));
        f.get(target.old);
        f.op(get(shape.ty, shape.dim_slot(dim)));
        f.set(from);
        for (field, how) in states[to].fields.iter().zip(fill) {
            match how {
                Fill::Param(p) => f.op(I::LocalGet(Self::param(cx, *p))),
                Fill::Let(slot) => f.get(cx.lets[*slot]),
                // What the loop worked out for its entity, which is in a
                // source: something (SPEC.md §7.12.13).
                Fill::Each(slot) => {
                    self.each_read(f, *slot, &Ty::Option(Box::new(field.ty.clone())));
                    self.unwrap(f, &field.ty);
                }
                // The field of the state the dimension is in when it
                // holds something, else the fallback (SPEC.md §7.12.3.2),
                // inside `for each` the one worked out for the entity.
                Fill::CarryElse(_) | Fill::CarryElseEach(_) => {
                    let rep = self.rep(&field.ty);
                    let fallback = match how {
                        Fill::CarryElse(slot) => cx.lets[*slot],
                        Fill::CarryElseEach(slot) => {
                            let held = f.local(rep);
                            self.each_read(f, *slot, &Ty::Option(Box::new(field.ty.clone())));
                            self.unwrap(f, &field.ty);
                            f.set(held);
                            held
                        }
                        _ => unreachable!(),
                    };
                    let target_option = matches!(field.ty, Ty::Option(_));
                    for (k, source) in sources.iter().enumerate() {
                        let ty = base + 1 + *source as u32;
                        let last = k + 1 == sources.len();
                        if !last {
                            f.get(from);
                            f.ops([I::RefTestNonNull(heap(ty)), I::If(BlockType::Result(rep))]);
                        }
                        let found = states[*source]
                            .fields
                            .iter()
                            .enumerate()
                            .find(|(_, g)| g.name == field.name);
                        match found {
                            Some((slot, g)) => {
                                f.get(from);
                                f.ops([I::RefCastNonNull(heap(ty)), get(ty, slot as u32)]);
                                match (&g.ty, target_option) {
                                    (Ty::Option(_), _) => {
                                        let held = f.local(self.rep(&g.ty));
                                        f.ops([
                                            I::LocalTee(held),
                                            I::RefIsNull,
                                            I::If(BlockType::Result(rep)),
                                        ]);
                                        f.get(fallback);
                                        f.ops([I::Else, I::LocalGet(held)]);
                                        if !target_option {
                                            self.unwrap(f, &field.ty);
                                        }
                                        f.op(I::End);
                                    }
                                    (_, true) => self.wrap(f, &g.ty),
                                    (_, false) => {}
                                }
                            }
                            None => f.get(fallback),
                        }
                        if !last {
                            f.op(I::Else);
                        }
                    }
                    for _ in 1..sources.len() {
                        f.op(I::End);
                    }
                }
                Fill::Carry | Fill::CarryOption => {
                    let rep = self.rep(&field.ty);
                    // The field of the same name in whichever source it is
                    // in; for an option carry a source may hold the bare
                    // value (wrapped here) or lack the field (`None`).
                    for (k, source) in sources.iter().enumerate() {
                        let ty = base + 1 + *source as u32;
                        let last = k + 1 == sources.len();
                        if !last {
                            f.get(from);
                            f.ops([I::RefTestNonNull(heap(ty)), I::If(BlockType::Result(rep))]);
                        }
                        let found = states[*source]
                            .fields
                            .iter()
                            .enumerate()
                            .find(|(_, g)| g.name == field.name);
                        match found {
                            Some((slot, g)) => {
                                f.get(from);
                                f.ops([I::RefCastNonNull(heap(ty)), get(ty, slot as u32)]);
                                if g.ty != field.ty {
                                    self.wrap(f, &g.ty);
                                }
                            }
                            None => f.op(I::RefNull(heap_of(rep))),
                        }
                        if !last {
                            f.op(I::Else);
                        }
                    }
                    for _ in 1..sources.len() {
                        f.op(I::End);
                    }
                }
            }
        }
        f.op(I::StructNew(base + 1 + to as u32));
        let state = f.local(rf(base));
        f.set(state);
        Self::rebuild(f, target, shape.dim_slot(dim), state);
    }

    /// Whether `target`'s dimension is in one of the sources (before the step).
    fn sources_hold(&mut self, f: &mut Fb, target: &Target, dim: usize, sources: &[usize]) {
        self.tag_is(f, target, dim, sources);
    }

    /// Finds the entity with the key in local `key`: leaves its index in
    /// the returned local, or -1.
    fn find(
        &mut self,
        f: &mut Fb,
        list: u32,
        element: &Ty,
        shape: &Shape,
        key_field: usize,
        key: u32,
    ) -> u32 {
        let index = f.local(ValType::I32);
        let i = f.local(ValType::I32);
        let n = f.local(ValType::I32);
        f.ops([I::I32Const(-1), I::LocalSet(index)]);
        f.get(list);
        f.ops([I::ArrayLen, I::LocalSet(n)]);
        let key_ty = shape.fields[key_field].ty.clone();
        // An identity is a number, a text, or a value of those (SPEC.md
        // §7.35.1).
        let equal = match key_ty {
            Ty::Int => I::I64Eq,
            Ty::String | Ty::Date => I::Call(rt::BYTES_EQ),
            _ => I::Call(self.eq_fn(&key_ty)),
        };
        let mut read = Fb::new(0);
        self.element(&mut read, element);
        let (ty, slot) = (shape.ty, shape.field_slot(key_field));
        count_loop(f, i, n, |f| {
            f.get(list);
            f.op(I::LocalGet(i));
            f.ops(read.code);
            f.op(get(ty, slot));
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

    /// The members of a body, in order (SPEC.md §12.3). `entity` is the
    /// loop's entity inside `for each`.
    fn stmts(&mut self, f: &mut Fb, cx: &ActionCx<'_>, body: &[Stmt], entity: Option<&Target>) {
        for stmt in body {
            self.stmt(f, cx, stmt, entity);
        }
    }

    /// The list field of an owned list: its type, its array type, its slot.
    fn owned(&mut self, cx: &ActionCx<'_>, list: usize) -> (Ty, u32, u32) {
        let field = cx.aggregate.lists[list];
        let ty = cx.aggregate.fields[field].ty.clone();
        let array = match self.rep(&ty) {
            ValType::Ref(r) => match r.heap_type {
                HeapType::Concrete(index) => index,
                _ => unreachable!(),
            },
            _ => unreachable!(),
        };
        (ty, array, cx.target.shape.field_slot(field))
    }

    /// Reads a list field of `target` before the step into a local.
    fn old_list_of(f: &mut Fb, target: &Target, array: u32, slot: u32) -> u32 {
        let list = f.local(rf(array));
        f.get(target.old);
        f.op(get(target.shape.ty, slot));
        f.set(list);
        list
    }

    /// Owned list `list` of the aggregate (`owner` none) or of the entity
    /// `owner` (SPEC.md §7.14.10): the target that holds it, the list's
    /// type, its array type and its slot, its entity's index and shape.
    fn list_in(
        &mut self,
        cx: &ActionCx<'_>,
        owner: Option<&Target>,
        list: usize,
    ) -> (Target, Ty, u32, u32, usize, Shape) {
        let target = owner.unwrap_or(&cx.target).clone();
        let field = match owner {
            None => cx.aggregate.lists[list],
            Some(t) => t
                .shape
                .fields
                .iter()
                .enumerate()
                .filter(
                    |(_, f)| matches!(&f.ty, Ty::List(e) if matches!(e.as_ref(), Ty::EntityRef(_))),
                )
                .nth(list)
                .expect("an owned list of the entity")
                .0,
        };
        let ty = target.shape.fields[field].ty.clone();
        let array = match self.rep(&ty) {
            ValType::Ref(r) => match r.heap_type {
                HeapType::Concrete(index) => index,
                _ => unreachable!(),
            },
            _ => unreachable!(),
        };
        let (index, shape) = match &ty {
            Ty::List(element) => match element.as_ref() {
                Ty::EntityRef(name) => {
                    let index = self.entity_index(name);
                    (index, self.entities[index].clone())
                }
                _ => unreachable!("an owned list holds entities"),
            },
            _ => unreachable!("an owned list is a list"),
        };
        let slot = target.shape.field_slot(field);
        (target, ty, array, slot, index, shape)
    }

    /// `field.append(param)` or `field.remove(param)` on a list field of
    /// `target` that is not an owned list: the list before the step with the
    /// parameter added, or without its first element equal to it.
    fn list_edit(
        &mut self,
        f: &mut Fb,
        cx: &ActionCx<'_>,
        target: &Target,
        field: usize,
        param: usize,
        append: bool,
    ) {
        let ty = target.shape.fields[field].ty.clone();
        let Ty::List(element) = &ty else {
            unreachable!("a list edit on a list")
        };
        let ValType::Ref(RefType {
            heap_type: HeapType::Concrete(array),
            ..
        }) = self.rep(&ty)
        else {
            unreachable!()
        };
        let slot = target.shape.field_slot(field);
        let list = {
            let list = f.local(rf(array));
            f.get(target.old);
            f.op(get(target.shape.ty, slot));
            f.set(list);
            list
        };
        let value = Self::param(cx, param);
        if append {
            let new = Self::with(f, array, list, value);
            Self::rebuild(f, target, slot, new);
        } else {
            // The first element equal to the parameter, if any.
            let index = f.local(ValType::I32);
            let i = f.local(ValType::I32);
            let n = f.local(ValType::I32);
            f.ops([I::I32Const(-1), I::LocalSet(index)]);
            f.get(list);
            f.ops([I::ArrayLen, I::LocalSet(n)]);
            let equal = self.eq_fn(element);
            let mut read = Fb::new(0);
            self.element(&mut read, element);
            count_loop(f, i, n, |f| {
                f.get(list);
                f.op(I::LocalGet(i));
                f.ops(read.code);
                f.ops([
                    I::LocalGet(value),
                    I::Call(equal),
                    I::If(BlockType::Empty),
                    I::LocalGet(i),
                    I::LocalSet(index),
                    I::Br(2),
                    I::End,
                ]);
            });
            f.ops([
                I::LocalGet(index),
                I::I32Const(0),
                I::I32GeS,
                I::If(BlockType::Empty),
            ]);
            let new = Self::without(f, array, list, index);
            Self::rebuild(f, target, slot, new);
            f.op(I::End);
        }
    }

    fn stmt(&mut self, f: &mut Fb, cx: &ActionCx<'_>, stmt: &Stmt, entity: Option<&Target>) {
        match stmt {
            // Worked out before (`work_out`).
            Stmt::Let { .. } => {}
            Stmt::Move {
                dim,
                sources,
                target: to,
                fill,
            } => match entity {
                // In `for each` a move is a filter.
                Some(entity) => {
                    self.sources_hold(f, entity, *dim, sources);
                    f.op(I::If(BlockType::Empty));
                    self.fire(f, cx, entity, &MoveOf::new(*dim, sources, *to, fill));
                    f.op(I::End);
                }
                None => {
                    self.sources_hold(f, &cx.target, *dim, sources);
                    f.ops([I::I32Eqz, I::If(BlockType::Empty)]);
                    let target = cx.target.clone();
                    self.move_not_enabled(f, cx, &target, (*dim, sources, *to), None);
                    f.op(I::End);
                    self.fire(f, cx, &cx.target, &MoveOf::new(*dim, sources, *to, fill));
                }
            },
            Stmt::Set {
                field,
                value: Val::Appended(param) | Val::Removed(param),
            } => {
                let append = matches!(
                    stmt,
                    Stmt::Set {
                        value: Val::Appended(_),
                        ..
                    }
                );
                self.list_edit(f, cx, entity.unwrap_or(&cx.target), *field, *param, append);
            }
            Stmt::Set { field, value } => {
                let target = entity.unwrap_or(&cx.target);
                let ty = target.shape.fields[*field].ty.clone();
                let local = f.local(self.rep(&ty));
                self.val(f, cx, value, &ty);
                f.set(local);
                Self::rebuild(f, target, target.shape.field_slot(*field), local);
            }
            Stmt::Append { field, param } | Stmt::Remove { field, param } => {
                let append = matches!(stmt, Stmt::Append { .. });
                self.list_edit(f, cx, &cx.target, *field, *param, append);
            }
            Stmt::Add { list, param } => {
                let (owner, ty, array, slot, index, shape) = self.list_in(cx, entity, *list);
                let Ty::List(element) = &ty else {
                    unreachable!()
                };
                let key_field = self.program.entities[index].key;
                let old = Self::old_list_of(f, &owner, array, slot);
                let value = Self::param(cx, *param);
                let key_ty = shape.fields[key_field].ty.clone();
                let key = f.local(self.rep(&key_ty));
                f.ops([
                    I::LocalGet(value),
                    get(shape.ty, shape.field_slot(key_field)),
                ]);
                f.set(key);
                let found = self.find(f, old, element, &shape, key_field, key);
                f.ops([
                    I::LocalGet(found),
                    I::I32Const(0),
                    I::I32GeS,
                    I::If(BlockType::Empty),
                ]);
                self.fail(f, cx, "DuplicateKey", Some((key, &key_ty)));
                f.op(I::End);
                let new = Self::with(f, array, old, value);
                Self::rebuild(f, &owner, slot, new);
            }
            Stmt::Drop {
                list,
                key,
                deletion,
                rules,
                ..
            } => {
                let (owner, ty, array, slot, index, shape) = self.list_in(cx, entity, *list);
                let Ty::List(element) = &ty else {
                    unreachable!()
                };
                let key_field = self.program.entities[index].key;
                let old = Self::old_list_of(f, &owner, array, slot);
                let key = Self::param(cx, *key);
                let found = self.find(f, old, element, &shape, key_field, key);
                self.not_found(f, cx, found, key, &shape.fields[key_field].ty);
                // The deletion's `requires` on the entity (SPEC.md §7.25.2).
                if !rules.is_empty() {
                    let entity = f.local(rf(shape.ty));
                    let mut read = Fb::new(0);
                    self.element(&mut read, element);
                    f.get(old);
                    f.op(I::LocalGet(found));
                    f.ops(read.code.iter().cloned());
                    f.set(entity);
                    let one = Target {
                        shape,
                        old: entity,
                        cur: entity,
                    };
                    let key_ty = one.shape.fields[key_field].ty.clone();
                    let broken = self.broken_start(f);
                    for rule in rules {
                        self.cond(f, cx, &rule.cond, Some(&one));
                        f.ops([I::I32Eqz, I::If(BlockType::Empty)]);
                        let entry =
                            format!("{{\"rule\":\"{}\",\"deletion\":\"{deletion}\"}}", rule.name);
                        self.broken_entry(f, broken, &entry, Some((key, &key_ty)));
                        f.op(I::End);
                    }
                    self.broken_end(f, cx, broken);
                }
                let new = Self::without(f, array, old, found);
                Self::rebuild(f, &owner, slot, new);
            }
            Stmt::At { list, key, change } => {
                let (owner, ty, array, slot, index, shape) = self.list_in(cx, entity, *list);
                let Ty::List(element) = &ty else {
                    unreachable!()
                };
                let key_field = self.program.entities[index].key;
                let old = Self::old_list_of(f, &owner, array, slot);
                let key = Self::param(cx, *key);
                let found = self.find(f, old, element, &shape, key_field, key);
                self.not_found(f, cx, found, key, &shape.fields[key_field].ty);
                // The list being built: a copy on the first change by key.
                let new = f.local(rf(array));
                f.get(owner.cur);
                f.op(get(owner.shape.ty, slot));
                f.set(new);
                f.get(new);
                f.get(old);
                f.ops([I::RefEq, I::If(BlockType::Empty)]);
                f.get(old);
                f.ops([I::ArrayLen, I::ArrayNewDefault(array)]);
                f.set(new);
                f.get(new);
                f.op(I::I32Const(0));
                f.get(old);
                f.op(I::I32Const(0));
                f.get(old);
                f.ops([
                    I::ArrayLen,
                    I::ArrayCopy {
                        array_type_index_dst: array,
                        array_type_index_src: array,
                    },
                ]);
                Self::rebuild(f, &owner, slot, new);
                f.op(I::End);
                let before = f.local(rf(shape.ty));
                let cur = f.local(rf(shape.ty));
                let mut read = Fb::new(0);
                self.element(&mut read, element);
                for (from, to) in [(old, before), (new, cur)] {
                    f.get(from);
                    f.op(I::LocalGet(found));
                    f.ops(read.code.iter().cloned());
                    f.set(to);
                }
                let one = Target {
                    shape,
                    old: before,
                    cur,
                };
                match change.as_ref() {
                    Stmt::Move {
                        dim,
                        sources,
                        target: to,
                        fill,
                    } => {
                        self.sources_hold(f, &one, *dim, sources);
                        f.ops([I::I32Eqz, I::If(BlockType::Empty)]);
                        let key_ty = one.shape.fields[key_field].ty.clone();
                        self.move_not_enabled(
                            f,
                            cx,
                            &one,
                            (*dim, sources, *to),
                            Some((key, &key_ty)),
                        );
                        f.op(I::End);
                        self.fire(f, cx, &one, &MoveOf::new(*dim, sources, *to, fill));
                    }
                    other => self.stmt(f, cx, other, Some(&one)),
                }
                f.get(new);
                f.op(I::LocalGet(found));
                f.get(cur);
                f.op(I::ArraySet(array));
            }
            Stmt::ForEach { list, body, .. } => {
                let (owner, ty, array, slot, _, shape) = self.list_in(cx, entity, *list);
                let Ty::List(element) = &ty else {
                    unreachable!()
                };
                let old = Self::old_list_of(f, &owner, array, slot);
                let new = f.local(rf(array));
                let i = f.local(ValType::I32);
                let n = f.local(ValType::I32);
                let before = f.local(rf(shape.ty));
                let cur = f.local(rf(shape.ty));
                f.get(old);
                f.ops([I::ArrayLen, I::LocalTee(n), I::ArrayNewDefault(array)]);
                f.set(new);
                let mut read = Fb::new(0);
                self.element(&mut read, element);
                let one = Target {
                    shape,
                    old: before,
                    cur,
                };
                // The loop is written out here: its body needs `self`.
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
                f.get(old);
                f.op(I::LocalGet(i));
                f.ops(read.code);
                f.ops([I::LocalTee(before), I::LocalSet(cur)]);
                let outer = self.each_index.replace(i);
                self.indices.push(i);
                self.stmts(f, cx, body, Some(&one));
                self.indices.pop();
                self.each_index = outer;
                f.get(new);
                f.op(I::LocalGet(i));
                f.get(cur);
                f.ops([
                    I::ArraySet(array),
                    I::LocalGet(i),
                    I::I32Const(1),
                    I::I32Add,
                    I::LocalSet(i),
                    I::Br(0),
                    I::End,
                    I::End,
                ]);
                Self::rebuild(f, &owner, slot, new);
            }
            Stmt::If {
                cond,
                then,
                otherwise,
            } => {
                self.cond(f, cx, cond, entity);
                f.op(I::If(BlockType::Empty));
                self.stmts(f, cx, then, entity);
                if !otherwise.is_empty() {
                    f.op(I::Else);
                    self.stmts(f, cx, otherwise, entity);
                }
                f.op(I::End);
            }
        }
    }

    /// Fails with `NotFound` when the index in `found` is -1.
    fn not_found(&mut self, f: &mut Fb, cx: &ActionCx<'_>, found: u32, key: u32, key_ty: &Ty) {
        f.ops([
            I::LocalGet(found),
            I::I32Const(0),
            I::I32LtS,
            I::If(BlockType::Empty),
        ]);
        self.fail(f, cx, "NotFound", Some((key, key_ty)));
        f.op(I::End);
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

    /// The global that says how deep the calls of commands are nested in
    /// the run: 0 in the command that was run (SPEC.md §7.52.6).
    fn nest_global(&self) -> u32 {
        self.depth() + 3
    }

    /// The global that holds the trace of the run.
    fn trace_global(&self) -> u32 {
        self.depth() + 4
    }

    /// The global that holds the aggregates the command that was run holds
    /// at its end, as the members of a JSON array (SPEC.md §12.4).
    fn result_global(&self) -> u32 {
        self.depth() + 5
    }

    /// The global that holds where the run failed when a call failed:
    /// `"step":n,"action":"Order.confirm",`.
    fn failed_at_global(&self) -> u32 {
        self.depth() + 6
    }

    /// The global that holds the texts of the deferred calls of the run
    /// (SPEC.md §7.32.3).
    fn deferred_global(&self) -> u32 {
        self.depth() + 7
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

    /// A value of type `ty`: what a function returns after a failure,
    /// where nothing reads it.
    fn placeholder(&self, ty: &Ty) -> Expr {
        match ty {
            Ty::Refined { .. }
            | Ty::Identity { .. }
            | Ty::Unidentified(_)
            | Ty::Function { .. } => {
                unreachable!("the run form has no refinements or identities (SPEC.md §7.23.6)")
            }
            Ty::Bool => Expr::Bool(false),
            Ty::Int => Expr::Int(0),
            Ty::Decimal => Expr::Dec("0".to_string()),
            Ty::String | Ty::Date | Ty::Instant => Expr::Text(String::new()),
            Ty::List(element) => Expr::List {
                element: (**element).clone(),
                items: Vec::new(),
            },
            Ty::Option(of) => Expr::None { of: (**of).clone() },
            Ty::ValueRef(name) => {
                let value = self.value_index(name);
                Expr::Record {
                    value,
                    fields: self.program.values[value]
                        .fields
                        .iter()
                        .map(|f| self.placeholder(&f.ty))
                        .collect(),
                }
            }
            // The choice holding its first case. A function type kept in
            // fields that no function is kept in has no case (SPEC.md
            // §7.50.5): `make_case` makes it without one.
            Ty::Choice(name) => {
                let choice = self.choice_index(name);
                if self.program.choices[choice].cases.is_empty() {
                    return Expr::Case {
                        choice,
                        case: 0,
                        of: Box::new(Expr::Bool(false)),
                    };
                }
                Expr::Case {
                    choice,
                    case: 0,
                    of: Box::new(self.placeholder(&self.program.choices[choice].cases[0])),
                }
            }
            Ty::EntityRef(_) | Ty::Aggregate(_) => {
                unreachable!("an entity or an aggregate is made by `placeholder_value`")
            }
        }
    }

    /// Leaves the function with a placeholder: a failure is recorded.
    fn leave(&mut self, f: &mut Fb, function: &RunFunction, lets: &[u32]) {
        self.placeholder_value(f, function, lets, &function.result);
        f.op(I::Return);
    }

    /// Pushes a placeholder of type `ty`. A function that reads entities or
    /// aggregates may give one back (an instance of `first` or of a
    /// function with a type parameter, SPEC.md §7.55, §7.58): its fields
    /// and the first state of each dimension hold placeholders.
    fn placeholder_value(&mut self, f: &mut Fb, function: &RunFunction, lets: &[u32], ty: &Ty) {
        let shape = match ty {
            Ty::EntityRef(name) => self.entities[self.entity_index(name)].clone(),
            Ty::Aggregate(name) => self.aggregates[self.aggregate_index(name)].clone(),
            _ => {
                let placeholder = self.placeholder(ty);
                self.expr(f, function, lets, &placeholder);
                return;
            }
        };
        for field in &shape.fields {
            self.placeholder_value(f, function, lets, &field.ty);
        }
        for (d, dim) in shape.dims.iter().enumerate() {
            for field in &dim.states[0].fields {
                self.placeholder_value(f, function, lets, &field.ty);
            }
            f.op(I::StructNew(shape.dim_base[d] + 1));
        }
        f.op(I::StructNew(shape.ty));
    }

    fn statements(&mut self, f: &mut Fb, function: &RunFunction, lets: &[u32], block: &[FnStmt]) {
        for statement in block {
            match statement {
                FnStmt::Let { slot, value } => {
                    self.expr(f, function, lets, value);
                    f.set(lets[*slot]);
                }
                FnStmt::If {
                    cond,
                    then,
                    otherwise,
                } => {
                    self.expr(f, function, lets, cond);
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
                    self.write_result(f);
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
                    self.write_result(f);
                    f.ops([I::I32Const(0), I::Return]);
                }
                // A call of a command (SPEC.md §7.52.6): a failure in it
                // fails this one.
                FnStmt::Command {
                    slot,
                    command,
                    args,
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
                    // The aggregates of a called command are not the
                    // run's result (SPEC.md §12.4).
                    f.ops([
                        I::GlobalGet(self.nest_global()),
                        I::I32Const(1),
                        I::I32Add,
                        I::GlobalSet(self.nest_global()),
                    ]);
                    f.op(I::Call(self.command_inner[k]));
                    f.ops([
                        I::GlobalGet(self.nest_global()),
                        I::I32Const(1),
                        I::I32Sub,
                        I::GlobalSet(self.nest_global()),
                    ]);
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
                FnStmt::Check { .. } => unreachable!("bodies are not compiled yet"),
                // Aggregates and stores (SPEC.md §7.28).
                FnStmt::Create { .. }
                | FnStmt::Make { .. }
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

    fn declare_functions(&mut self) {
        let program = self.program;
        for function in &program.functions {
            let params = function.params.iter().map(|p| self.rep(&p.ty)).collect();
            let results = vec![self.rep(&function.result)];
            self.functions.push(self.funcs.len() as u32);
            self.funcs.push(Func {
                name: format!("function {}", function.name),
                params,
                results,
                body: None,
            });
        }
    }

    fn define_functions(&mut self) {
        let program = self.program;
        for (k, function) in program.functions.iter().enumerate() {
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
            self.funcs[self.functions[k] as usize].body = Some(f);
        }
    }

    /// The type of a typed expression.
    fn expr_ty(&self, function: &RunFunction, e: &Expr) -> Ty {
        match e {
            Expr::Bool(_)
            | Expr::Order { .. }
            | Expr::Equal { .. }
            | Expr::Not(_)
            | Expr::And(..)
            | Expr::Or(..)
            | Expr::IsNone(_)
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
            Expr::CaseOf { of, case } => match self.expr_ty(function, of) {
                Ty::Choice(name) => {
                    self.program.choices[self.choice_index(&name)].cases[*case].clone()
                }
                other => unreachable!("a case of {other:?}"),
            },
            Expr::Int(_)
            | Expr::Length(_)
            | Expr::ListCount(_)
            | Expr::Remainder(..)
            | Expr::ToInt(_) => Ty::Int,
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
            Expr::ListFind { .. } => Ty::Int,
            Expr::EntityWith { .. }
            | Expr::ListUpdate { .. }
            | Expr::EntityMove { .. }
            | Expr::StateField { .. }
            | Expr::Entity { .. }
            | Expr::ListRemoveAt { .. }
            | Expr::ListMap { .. }
            | Expr::ListAll { .. } => unreachable!("only proof steps have {e:?}"),
            Expr::Param(p) => function.params[*p].ty.clone(),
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
        // Calls nest at most `CALL_DEPTH` deep (SPEC.md §12.8). An
        // action calls at depth 0, so only functions check.
        if !self.in_action {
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
        }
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
        if !self.in_action {
            f.ops([I::GlobalGet(self.overflow()), I::If(BlockType::Empty)]);
            self.leave(f, function, lets);
            f.op(I::End);
        }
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
            Expr::List { element, items } if items.len() > LIST_ON_STACK => {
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
            Expr::List { element, items } => {
                for item in items {
                    self.expr(f, function, lets, item);
                }
                let rep = self.rep(element);
                f.op(I::ArrayNewFixed {
                    array_type_index: self.array_of(rep),
                    array_size: items.len() as u32,
                });
            }
            Expr::Record { value, fields } => {
                for field in fields {
                    self.expr(f, function, lets, field);
                }
                f.op(I::StructNew(self.values[*value]));
            }
            Expr::With {
                base,
                value,
                fields,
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
            Expr::Choose {
                cond,
                then,
                otherwise,
            } => {
                let ty = self.expr_ty(function, then);
                let rep = self.rep(&ty);
                self.expr(f, function, lets, cond);
                f.op(I::If(BlockType::Result(rep)));
                self.expr(f, function, lets, then);
                f.op(I::Else);
                self.expr(f, function, lets, otherwise);
                f.op(I::End);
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
                let (Ty::EntityRef(entity), Some(field)) = (element, field) else {
                    unreachable!("only proof steps find an item that is no entity")
                };
                let shape = self.entities[self.entity_index(entity)].clone();
                let element = element.clone();
                let rep = self.rep(&element);
                let array = self.array_of(rep);
                let list = f.local(rf(array));
                self.expr(f, function, lets, of);
                f.set(list);
                let key_ty = shape.fields[*field].ty.clone();
                let k = f.local(self.rep(&key_ty));
                self.expr(f, function, lets, key);
                f.set(k);
                let found = self.find(f, list, &element, &shape, *field, k);
                f.ops([I::LocalGet(found), I::I64ExtendI32S]);
            }
            Expr::EntityWith { .. }
            | Expr::ListUpdate { .. }
            | Expr::EntityMove { .. }
            | Expr::StateField { .. }
            | Expr::Entity { .. }
            | Expr::ListRemoveAt { .. }
            | Expr::ListMap { .. }
            | Expr::ListAll { .. } => unreachable!("only proof steps have {e:?}"),
            Expr::Param(p) => f.get(*p as u32),
            Expr::Let(k) => f.get(lets[*k]),
            Expr::Call {
                function: callee,
                args,
            } => {
                for arg in args {
                    self.expr(f, function, lets, arg);
                }
                self.call_tail(f, function, lets, *callee);
            }
            Expr::Neg { dec: true, of } => {
                self.expr(f, function, lets, of);
                f.op(I::Call(rt::DEC_NEG));
                self.decimal_result(f);
            }
            Expr::Neg { dec: false, of } => {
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
            Expr::Equal { ty, left, right } => {
                self.expr(f, function, lets, left);
                self.expr(f, function, lets, right);
                f.op(I::Call(self.eq_fn(ty)));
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
            } => {
                self.expr(f, function, lets, of);
                self.expr(f, function, lets, position);
                self.list_at(f, element);
            }
            // A new array one longer: the items copied, then the item.
            Expr::ListAppend { element, of, item } => {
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
            Expr::IsInt(of) | Expr::ToInt(of) => {
                let ok = f.local(ValType::I32);
                self.expr(f, function, lets, of);
                f.op(I::Call(rt::TEXT_TRIM));
                f.op(I::Call(self.parse_int_fn()));
                match e {
                    Expr::IsInt(_) => f.ops([I::LocalSet(ok), I::Drop, I::LocalGet(ok)]),
                    _ => f.op(I::Drop),
                }
            }
            // A text with names inside (SPEC.md §7.30.4): the parts put
            // one after the other into a buffer, an `Int` in decimal and a
            // `Bool` as `true` or `false`.
            Expr::Join(parts) => {
                let buf = f.local(rf(BUF));
                f.ops([I::Call(rt::BUF_NEW), I::LocalSet(buf)]);
                for part in parts {
                    match self.expr_ty(function, part).plain() {
                        Ty::Int => {
                            f.get(buf);
                            self.expr(f, function, lets, part);
                            f.op(I::Call(rt::PUT_I64));
                        }
                        Ty::Bool => {
                            self.expr(f, function, lets, part);
                            f.op(I::If(BlockType::Empty));
                            self.put(f, buf, "true");
                            f.op(I::Else);
                            self.put(f, buf, "false");
                            f.op(I::End);
                        }
                        Ty::String => {
                            f.get(buf);
                            self.expr(f, function, lets, part);
                            f.op(I::Call(rt::PUT_BYTES));
                        }
                        other => unreachable!("a part of a text of type {other:?}"),
                    }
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
            Expr::CaseOf { of, case } => {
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
            Expr::Remainder(a, b) => {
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
            for (index, invariant) in program.invariants.iter().enumerate() {
                if invariant.refinement && invariant.value == refinement {
                    f.get(value);
                    f.op(I::Call(self.rule_fn(index)));
                    self.test(
                        f,
                        function,
                        lets,
                        check(CheckedRule::Invariant {
                            value: name.clone(),
                            name: invariant.name.clone(),
                        }),
                    );
                }
            }
            f.get(value);
            return;
        }
        match of {
            // `isInt` is true of the text (SPEC.md §7.27.2).
            Expr::ToInt(text) => {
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
            Expr::Remainder(a, b) => {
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
                    self.test(f, function, lets, requires(&called.name, &rule.name));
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
                        check(CheckedRule::Invariant {
                            value: name.clone(),
                            name: program.invariants[index].name.clone(),
                        }),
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
    fn function_entry(&mut self, k: usize) -> u32 {
        let function = &self.program.functions[k];
        let mut f = Fb::new(1);
        let out = f.local(rf(BUF));
        let rep = self.rep(&function.result);
        let value = f.local(rep);
        f.ops([I::I32Const(0), I::GlobalSet(self.overflow())]);
        f.ops([I::I32Const(1), I::GlobalSet(self.depth())]);
        f.op(I::Call(self.functions[k]));
        f.set(value);
        f.ops([I::Call(rt::BUF_NEW), I::LocalSet(out)]);
        self.put(
            &mut f,
            out,
            &format!("{{\"function\":\"{}\",\"result\":", function.name),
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
    fn import(&mut self, k: usize) -> I<'static> {
        self.imports[k] = true;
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

    /// Reads the text in local `line`, an argument of a command, as a
    /// value of the plain type of `ty` (SPEC.md §7.26.6): leaves the value
    /// and whether it was one.
    fn parse(&mut self, f: &mut Fb, line: u32, ty: &Ty) {
        match ty.plain() {
            Ty::String => {
                f.get(line);
                f.op(I::I32Const(1));
            }
            Ty::Int => {
                f.get(line);
                f.op(I::Call(rt::TEXT_TRIM));
                f.op(I::Call(self.parse_int_fn()));
            }
            Ty::Bool => {
                let yes = f.local(ValType::I32);
                f.get(line);
                self.text(f, b"true");
                f.ops([I::Call(rt::BYTES_EQ), I::LocalTee(yes)]);
                f.get(line);
                self.text(f, b"false");
                f.ops([I::Call(rt::BYTES_EQ), I::LocalGet(yes), I::I32Or]);
            }
            other => unreachable!("a readable type, not {other:?}"),
        }
    }

    /// Checks the rules of `ty` on the value in local `value`: for each
    /// broken one, `broken` runs with its name. A failure in a rule
    /// stays recorded.
    fn check_rules(
        &mut self,
        f: &mut Fb,
        value: u32,
        ty: &Ty,
        broken: &mut dyn FnMut(&mut Self, &mut Fb, &str),
    ) {
        for (name, rule) in self.program.rule_chain(ty) {
            let held = f.local(ValType::I32);
            f.get(value);
            f.ops([I::Call(self.rule_fn(rule)), I::LocalSet(held)]);
            f.ops([I::LocalGet(held), I::I32Eqz, I::If(BlockType::Empty)]);
            broken(self, f, &name);
            f.op(I::End);
        }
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
            I::I32Const(FAILED_END_OF_INPUT),
            I::GlobalSet(self.overflow()),
        ]);
        self.leave(f, function, lets);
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
        // Whether each let of an aggregate is stored, and where (SPEC.md
        // §7.28.3).
        self.stored_flags = command
            .let_types
            .iter()
            .map(|ty| {
                matches!(ty, Ty::Aggregate(_))
                    .then(|| (f.local(ValType::I32), f.local(ValType::I32)))
            })
            .collect();
        self.made_flags = command
            .let_types
            .iter()
            .map(|ty| matches!(ty, Ty::Aggregate(_)).then(|| f.local(ValType::I32)))
            .collect();
        self.command_stores = stores::stores_in(&command.body);
        self.result_lets = Some(
            command
                .let_types
                .iter()
                .enumerate()
                .filter_map(|(slot, ty)| match ty {
                    Ty::Aggregate(name) => Some((lets[slot], self.aggregate_index(name), slot)),
                    _ => None,
                })
                .collect(),
        );
        self.statements(&mut f, command, &lets, &command.body);
        // The end of the body ends the command; one that gives a value
        // has returned on every path (SPEC.md §7.52.1).
        match command.refined.result {
            Some(_) => f.op(I::Unreachable),
            None => {
                self.write_result(&mut f);
                f.op(I::I32Const(0));
            }
        }
        self.result_lets = None;
        self.funcs[inner as usize].body = Some(f);
        if !command
            .refined
            .params
            .iter()
            .all(entia_check::run::readable)
        {
            return None;
        }

        // The exported function `(trace: i32) -> length`: the arguments are
        // read and checked at the boundary, every broken one listed; the
        // result, when there is one to print, is left in memory (SPEC.md
        // §12.4).
        let mut f = Fb::new(1);
        let line = f.local(rf(BYTES));
        let ok = f.local(ValType::I32);
        let any = f.local(ValType::I32);
        let broken = f.local(rf(BUF));
        let out = f.local(rf(BUF));
        let values: Vec<u32> = params.iter().map(|rep| f.local(*rep)).collect();
        f.ops([I::RefNull(heap(BUF)), I::GlobalSet(FAIL)]);
        f.ops([I::I32Const(0), I::GlobalSet(self.overflow())]);
        f.ops([I::I32Const(1), I::GlobalSet(self.depth())]);
        f.ops([I::I32Const(0), I::GlobalSet(self.step_global())]);
        f.ops([I::I32Const(0), I::GlobalSet(self.nest_global())]);
        f.ops([I::LocalGet(0), I::GlobalSet(self.tracing_global())]);
        f.ops([I::Call(rt::BUF_NEW), I::GlobalSet(self.trace_global())]);
        f.ops([I::RefNull(heap(BUF)), I::GlobalSet(self.result_global())]);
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
        f.ops([I::Call(rt::BUF_NEW), I::LocalSet(broken)]);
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
            let entry = |g: &mut Self, f: &mut Fb, invariant: &str| {
                f.ops([I::LocalGet(any), I::If(BlockType::Empty)]);
                g.put(f, broken, ",");
                f.op(I::End);
                g.put(
                    f,
                    broken,
                    &format!(
                        "{{\"parameter\":\"{}\",\"type\":\"{}\",\"invariant\":\"{invariant}\"}}",
                        param.name,
                        readable_type_name(ty)
                    ),
                );
                f.ops([I::I32Const(1), I::LocalSet(any)]);
            };
            f.op(I::I32Const(p as i32));
            f.op(self.import(ARGUMENT));
            f.op(I::Call(self.mem_in_fn()));
            f.set(line);
            self.parse(&mut f, line, ty);
            f.op(I::LocalSet(ok));
            f.set(values[p]);
            f.ops([I::LocalGet(ok), I::I32Eqz, I::If(BlockType::Empty)]);
            // An identity that is not one breaks `Identity` (SPEC.md
            // §7.28.7).
            let invariant = match ty {
                Ty::Identity { .. } => "Identity".to_string(),
                _ => readable_type_name(ty.plain()),
            };
            entry(self, &mut f, &invariant);
            f.op(I::Else);
            self.check_rules(&mut f, values[p], ty, &mut |g, f, name| entry(g, f, name));
            f.op(I::End);
        }
        // A rule that failed while the arguments were checked (`Overflow`,
        // `TooDeep`) fails the run like a failure of the body.
        f.ops([
            I::GlobalGet(self.overflow()),
            I::I32Eqz,
            I::If(BlockType::Empty),
            I::LocalGet(any),
            I::If(BlockType::Empty),
        ]);
        failure(self, &mut f, "\"BrokenInvariant\",\"broken\":[".to_string());
        f.get(out);
        f.get(broken);
        f.op(I::Call(rt::PUT_BUF));
        self.put(&mut f, out, "]");
        closing(self, &mut f);
        self.put(&mut f, out, ",\"aggregates\":[]}");
        f.get(out);
        f.ops([I::Call(rt::OUT), I::Return, I::End]);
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
        // The result when it holds aggregates or the trace was asked for
        // (SPEC.md §12.4); nothing to print otherwise.
        f.ops([
            I::GlobalGet(self.tracing_global()),
            I::GlobalGet(self.result_global()),
            I::RefIsNull,
            I::If(BlockType::Result(ValType::I32)),
            I::I32Const(0),
            I::Else,
            I::GlobalGet(self.result_global()),
            I::RefAsNonNull,
            get(BUF, 1),
            I::I32Const(0),
            I::I32Ne,
            I::End,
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
        f.ops([
            I::GlobalGet(self.result_global()),
            I::RefIsNull,
            I::I32Eqz,
            I::If(BlockType::Empty),
        ]);
        f.get(out);
        f.ops([
            I::GlobalGet(self.result_global()),
            I::RefAsNonNull,
            I::Call(rt::PUT_BUF),
            I::End,
        ]);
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
        for (code, name) in [
            (1, "Overflow"),
            (FAILED_TOO_DEEP, "TooDeep"),
            (FAILED_END_OF_INPUT, "EndOfInput"),
        ] {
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

    /// In the body of the command that was run, where it ends well: the
    /// aggregates its lets hold that no store was given, in the order of
    /// the lets, go to the result (SPEC.md §12.4).
    fn write_result(&mut self, f: &mut Fb) {
        let Some(held) = self.result_lets.clone() else {
            return;
        };
        let buf = f.local(rf(BUF));
        let some = f.local(ValType::I32);
        f.ops([
            I::GlobalGet(self.nest_global()),
            I::I32Eqz,
            I::If(BlockType::Empty),
            I::Call(rt::BUF_NEW),
            I::LocalSet(buf),
            I::I32Const(0),
            I::LocalSet(some),
        ]);
        for (local, a, slot) in held {
            f.ops([
                I::LocalGet(local),
                I::RefIsNull,
                I::I32Eqz,
                I::LocalGet(self.made(slot)),
                I::I32Const(0),
                I::I32Ne,
                I::I32And,
                I::If(BlockType::Empty),
                I::LocalGet(some),
                I::If(BlockType::Empty),
            ]);
            self.put(f, buf, ",");
            f.ops([I::End, I::I32Const(1), I::LocalSet(some)]);
            // Made 1: an aggregate; made 2: an `Unidentified<...>`.
            let whole = self.helper_fn(Helper::JsonAggregate(a));
            let unidentified = self.helper_fn(Helper::JsonUnidentified(a));
            f.ops([
                I::LocalGet(self.made(slot)),
                I::I32Const(2),
                I::I32Eq,
                I::If(BlockType::Empty),
            ]);
            f.get(buf);
            f.ops([
                I::LocalGet(local),
                I::RefAsNonNull,
                I::Call(unidentified),
                I::Else,
            ]);
            f.get(buf);
            f.ops([I::LocalGet(local), I::RefAsNonNull, I::Call(whole), I::End]);
            f.op(I::End);
        }
        f.get(buf);
        f.ops([I::GlobalSet(self.result_global()), I::End]);
    }

    /// Whether a body defers a call, or calls a command that does
    /// (SPEC.md §7.32.3, §7.52.6).
    fn defers_deep(&self, body: &[FnStmt]) -> bool {
        fn called<'b>(body: &'b [FnStmt], out: &mut Vec<&'b str>) {
            for statement in body {
                match statement {
                    FnStmt::Command { command, .. } => out.push(command),
                    FnStmt::If {
                        then, otherwise, ..
                    } => {
                        called(then, out);
                        called(otherwise, out);
                    }
                    FnStmt::For { body, .. } | FnStmt::Repeat { body } => called(body, out),
                    FnStmt::Match { arms, .. } => arms.iter().for_each(|arm| called(arm, out)),
                    _ => {}
                }
            }
        }
        if defers(body) {
            return true;
        }
        let mut names = Vec::new();
        called(body, &mut names);
        // The checker refuses commands that call themselves (§7.52.4).
        names.iter().any(|name| {
            self.program
                .commands
                .iter()
                .find(|c| c.name == *name)
                .is_some_and(|c| self.defers_deep(&c.body))
        })
    }

    // ---- the module -------------------------------------------------------
    fn finish(mut self, exports: &[(String, u32)]) -> Vec<u8> {
        // The imports come first in the index space (SPEC.md §7.26.6).
        let used: Vec<usize> = (0..IMPORTS.len()).filter(|&k| self.imports[k]).collect();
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
        // The step, whether the run is traced, and how deep the calls of
        // commands are nested; the trace, the aggregates held at the end
        // and where the run failed (SPEC.md §12.4).
        for _ in 0..3 {
            globals.global(
                GlobalType {
                    val_type: ValType::I32,
                    mutable: true,
                    shared: false,
                },
                &ConstExpr::i32_const(0),
            );
        }
        for _ in 0..3 {
            globals.global(
                GlobalType {
                    val_type: nullable(rf(BUF)),
                    mutable: true,
                    shared: false,
                },
                &ConstExpr::ref_null(heap(BUF)),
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
        export.export("memory", ExportKind::Memory, 0);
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

/// The name of a case of a choice in JSON (SPEC.md §7.29.6): the name of
/// its value, or of its built-in type.
/// Whether a body defers a call (SPEC.md §7.32.3).
fn defers(body: &[FnStmt]) -> bool {
    body.iter().any(|statement| match statement {
        FnStmt::Defer(_) => true,
        FnStmt::If {
            then, otherwise, ..
        } => defers(then) || defers(otherwise),
        FnStmt::For { body, .. } | FnStmt::Repeat { body } => defers(body),
        FnStmt::Match { arms, .. } => arms.iter().any(|arm| defers(arm)),
        _ => false,
    })
}

fn case_name(ty: &Ty) -> String {
    match ty {
        Ty::ValueRef(name) => name.clone(),
        Ty::Bool => "Bool".to_string(),
        Ty::Int => "Int".to_string(),
        Ty::Decimal => "Decimal".to_string(),
        Ty::String => "String".to_string(),
        Ty::Date => "Date".to_string(),
        Ty::Instant => "Instant".to_string(),
        other => unreachable!("a case is a value, not {other:?}"),
    }
}
