//! The fixed helper functions of every module: a growable byte buffer on
//! the GC heap, JSON text, comparisons, and the copy of the result into
//! linear memory (SPEC.md §12.5).

use crate::build::{
    BUF, BYTES, Fb, MADE, MADE_ALL, MADE_COUNT, MADE_UNDO, MADES, TRYING, UNDO, nullable, rf,
};
use wasm_encoder::{BlockType, Instruction as I, MemArg, MemArgTarget, ValType};

pub const RESERVE: u32 = 0;
pub const BUF_NEW: u32 = 1;
pub const PUT_BYTE: u32 = 2;
pub const PUT_BYTES: u32 = 3;
pub const PUT_BUF: u32 = 4;
pub const PUT_I64: u32 = 5;
pub const PUT_STR: u32 = 6;
pub const PREFIX_EQ: u32 = 7;
pub const BYTES_EQ: u32 = 8;
pub const DEC_LEN: u32 = 9;
pub const DEC_EQ: u32 = 10;
pub const OUT: u32 = 11;
pub const DEC_UNITS: u32 = 12;
pub const DEC_SCALE: u32 = 13;
pub const DEC_ALIGN: u32 = 14;
pub const DEC_MAKE: u32 = 15;
pub const DEC_ADD: u32 = 16;
pub const DEC_MUL: u32 = 17;
pub const DEC_NEG: u32 = 18;
pub const DEC_CMP: u32 = 19;
pub const TEXT_LEN: u32 = 20;
pub const TEXT_TRIM: u32 = 21;
pub const BUF_TEXT: u32 = 22;
pub const TEXT_BEFORE: u32 = 23;
pub const ADD_MADE: u32 = 24;
pub const SET_MADE: u32 = 25;
pub const UNDO_MADE: u32 = 26;
pub const COUNT: u32 = 27;

const ARR: u32 = 0;
const LEN: u32 = 1;

fn get(struct_type_index: u32, field_index: u32) -> I<'static> {
    I::StructGet {
        struct_type_index,
        field_index,
    }
}

fn copy() -> I<'static> {
    I::ArrayCopy {
        array_type_index_dst: BYTES,
        array_type_index_src: BYTES,
    }
}

/// Adds `n` to the buffer's length.
fn advance(f: &mut Fb, buf: u32, n: &[I<'static>]) {
    f.ops([I::LocalGet(buf), I::LocalGet(buf), get(BUF, LEN)]);
    f.ops(n.iter().cloned());
    f.ops([
        I::I32Add,
        I::StructSet {
            struct_type_index: BUF,
            field_index: LEN,
        },
    ]);
}

/// A loop `for i in 0..n` around `body`; `i` and `n` are locals.
pub fn count_loop(f: &mut Fb, i: u32, n: u32, body: impl FnOnce(&mut Fb)) {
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
    body(f);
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

/// An arithmetic operator on `i64` whose result must stay in range
/// (SPEC.md §12.8).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Checked {
    Add,
    Sub,
    Mul,
}

/// Sets local `r` to `a op b` (wrapping) and leaves 1 on the stack when
/// the exact result is in the `i64` range, 0 otherwise.
pub fn checked(f: &mut Fb, op: Checked, a: u32, b: u32, r: u32) {
    let (a, b, r) = (I::LocalGet(a), I::LocalGet(b), I::LocalGet(r));
    match op {
        Checked::Add => {
            // Overflow iff both operands differ in sign from the result.
            f.ops([a.clone(), b.clone(), I::I64Add, set_of(&r)]);
            f.ops([a, r.clone(), I::I64Xor, b, r, I::I64Xor, I::I64And]);
            f.ops([I::I64Const(0), I::I64GeS]);
        }
        Checked::Sub => {
            // Overflow iff the operands differ in sign and the result's
            // sign differs from the left operand's.
            f.ops([a.clone(), b.clone(), I::I64Sub, set_of(&r)]);
            f.ops([a.clone(), b, I::I64Xor, a, r, I::I64Xor, I::I64And]);
            f.ops([I::I64Const(0), I::I64GeS]);
        }
        Checked::Mul => {
            f.ops([a.clone(), b.clone(), I::I64Mul, set_of(&r)]);
            f.ops([
                a.clone(),
                I::I64Eqz,
                I::If(BlockType::Result(ValType::I32)),
                I::I32Const(1),
                I::Else,
                a.clone(),
                I::I64Const(-1),
                I::I64Eq,
                I::If(BlockType::Result(ValType::I32)),
                // -1 * b is out of range only for the smallest b.
                b.clone(),
                I::I64Const(i64::MIN),
                I::I64Ne,
                I::Else,
                r,
                a,
                I::I64DivS,
                b,
                I::I64Eq,
                I::End,
                I::End,
            ]);
        }
    }
}

fn set_of(get: &I<'static>) -> I<'static> {
    match get {
        I::LocalGet(local) => I::LocalSet(*local),
        _ => unreachable!("a local"),
    }
}

/// The functions of the aggregates a run made (SPEC.md §12.4).
fn made_functions(out: &mut Vec<(&'static str, Vec<ValType>, Vec<ValType>, Fb)>) {
    let i32t = ValType::I32;
    let any = ValType::Ref(wasm_encoder::RefType::ANYREF);
    let undo = nullable(rf(UNDO));

    // add_made(aggregate, kind) -> number: one more, from 1. The array has
    // twice the room whenever it is full.
    let mut f = Fb::new(2);
    let all = f.local(rf(MADES));
    let more = f.local(rf(MADES));
    f.ops([
        I::GlobalGet(MADE_ALL),
        I::RefIsNull,
        I::If(BlockType::Empty),
        I::I32Const(16),
        I::ArrayNewDefault(MADES),
        I::GlobalSet(MADE_ALL),
        I::End,
        I::GlobalGet(MADE_ALL),
        I::LocalTee(all),
        I::ArrayLen,
        I::GlobalGet(MADE_COUNT),
        I::I32Eq,
        I::If(BlockType::Empty),
        I::GlobalGet(MADE_COUNT),
        I::I32Const(2),
        I::I32Mul,
        I::ArrayNewDefault(MADES),
        I::LocalTee(more),
        I::I32Const(0),
        I::LocalGet(all),
        I::I32Const(0),
        I::GlobalGet(MADE_COUNT),
        I::ArrayCopy {
            array_type_index_dst: MADES,
            array_type_index_src: MADES,
        },
        I::LocalGet(more),
        I::LocalTee(all),
        I::GlobalSet(MADE_ALL),
        I::End,
        I::LocalGet(all),
        I::GlobalGet(MADE_COUNT),
        I::LocalGet(0),
        I::LocalGet(1),
        I::StructNew(MADE),
        I::ArraySet(MADES),
        I::GlobalGet(MADE_COUNT),
        I::I32Const(1),
        I::I32Add,
        I::GlobalSet(MADE_COUNT),
        I::GlobalGet(MADE_COUNT),
    ]);
    out.push(("add_made", vec![any, i32t], vec![i32t], f));

    // set_made(number, aggregate, kind): what the one with this number is
    // now; null when it is gone. One a store gave has number 0.
    let mut f = Fb::new(3);
    let at = f.local(i32t);
    f.ops([
        I::LocalGet(0),
        I::I32Eqz,
        I::If(BlockType::Empty),
        I::Return,
        I::End,
        I::LocalGet(0),
        I::I32Const(1),
        I::I32Sub,
        I::LocalSet(at),
        I::GlobalGet(TRYING),
        I::If(BlockType::Empty),
        I::LocalGet(at),
        I::GlobalGet(MADE_ALL),
        I::LocalGet(at),
        I::ArrayGet(MADES),
        I::GlobalGet(MADE_UNDO),
        I::StructNew(UNDO),
        I::GlobalSet(MADE_UNDO),
        I::End,
        I::GlobalGet(MADE_ALL),
        I::LocalGet(at),
        I::LocalGet(1),
        I::RefIsNull,
        I::If(BlockType::Result(nullable(rf(MADE)))),
        I::RefNull(crate::build::heap(MADE)),
        I::Else,
        I::LocalGet(1),
        I::LocalGet(2),
        I::StructNew(MADE),
        I::End,
        I::ArraySet(MADES),
    ]);
    out.push(("set_made", vec![i32t, any, i32t], Vec::new(), f));

    // undo_made(count, undo): back to where the run had made `count` and
    // its last change was `undo`.
    let mut f = Fb::new(2);
    f.ops([
        I::Block(BlockType::Empty),
        I::Loop(BlockType::Empty),
        I::GlobalGet(MADE_UNDO),
        I::LocalGet(1),
        I::RefEq,
        I::BrIf(1),
        I::GlobalGet(MADE_ALL),
        I::GlobalGet(MADE_UNDO),
        get(UNDO, 0),
        I::GlobalGet(MADE_UNDO),
        get(UNDO, 1),
        I::ArraySet(MADES),
        I::GlobalGet(MADE_UNDO),
        get(UNDO, 2),
        I::GlobalSet(MADE_UNDO),
        I::Br(0),
        I::End,
        I::End,
        I::LocalGet(0),
        I::GlobalSet(MADE_COUNT),
    ]);
    out.push(("undo_made", vec![i32t, undo], Vec::new(), f));
}

/// The runtime functions, in index order: name, parameters, results, body.
pub fn functions() -> Vec<(&'static str, Vec<ValType>, Vec<ValType>, Fb)> {
    let buf = rf(BUF);
    let bytes = rf(BYTES);
    let i32t = ValType::I32;
    let mut out = Vec::new();

    // reserve(buf, n): room for n more bytes.
    let mut f = Fb::new(2);
    let need = f.local(i32t);
    let cap = f.local(i32t);
    let new = f.local(bytes);
    f.ops([
        I::LocalGet(0),
        get(BUF, LEN),
        I::LocalGet(1),
        I::I32Add,
        I::LocalSet(need),
        I::LocalGet(0),
        get(BUF, ARR),
        I::ArrayLen,
        I::LocalSet(cap),
        I::LocalGet(need),
        I::LocalGet(cap),
        I::I32GtU,
        I::If(BlockType::Empty),
        I::LocalGet(cap),
        I::I32Const(2),
        I::I32Mul,
        I::LocalSet(cap),
        I::LocalGet(cap),
        I::LocalGet(need),
        I::I32LtU,
        I::If(BlockType::Empty),
        I::LocalGet(need),
        I::LocalSet(cap),
        I::End,
        I::LocalGet(cap),
        I::ArrayNewDefault(BYTES),
        I::LocalSet(new),
    ]);
    f.get(new);
    f.ops([
        I::I32Const(0),
        I::LocalGet(0),
        get(BUF, ARR),
        I::I32Const(0),
        I::LocalGet(0),
        get(BUF, LEN),
        copy(),
        I::LocalGet(0),
    ]);
    f.get(new);
    f.ops([
        I::StructSet {
            struct_type_index: BUF,
            field_index: ARR,
        },
        I::End,
    ]);
    out.push(("reserve", vec![buf, i32t], vec![], f));

    // buf_new()
    let mut f = Fb::new(0);
    f.ops([
        I::I32Const(64),
        I::ArrayNewDefault(BYTES),
        I::I32Const(0),
        I::StructNew(BUF),
    ]);
    out.push(("buf_new", vec![], vec![buf], f));

    // put_byte(buf, c)
    let mut f = Fb::new(2);
    f.ops([
        I::LocalGet(0),
        I::I32Const(1),
        I::Call(RESERVE),
        I::LocalGet(0),
        get(BUF, ARR),
        I::LocalGet(0),
        get(BUF, LEN),
        I::LocalGet(1),
        I::ArraySet(BYTES),
    ]);
    advance(&mut f, 0, &[I::I32Const(1)]);
    out.push(("put_byte", vec![buf, i32t], vec![], f));

    // put_bytes(buf, s)
    let mut f = Fb::new(2);
    f.ops([
        I::LocalGet(0),
        I::LocalGet(1),
        I::ArrayLen,
        I::Call(RESERVE),
        I::LocalGet(0),
        get(BUF, ARR),
        I::LocalGet(0),
        get(BUF, LEN),
        I::LocalGet(1),
        I::I32Const(0),
        I::LocalGet(1),
        I::ArrayLen,
        copy(),
    ]);
    advance(&mut f, 0, &[I::LocalGet(1), I::ArrayLen]);
    out.push(("put_bytes", vec![buf, bytes], vec![], f));

    // put_buf(buf, other)
    let mut f = Fb::new(2);
    f.ops([
        I::LocalGet(0),
        I::LocalGet(1),
        get(BUF, LEN),
        I::Call(RESERVE),
        I::LocalGet(0),
        get(BUF, ARR),
        I::LocalGet(0),
        get(BUF, LEN),
        I::LocalGet(1),
        get(BUF, ARR),
        I::I32Const(0),
        I::LocalGet(1),
        get(BUF, LEN),
        copy(),
    ]);
    advance(&mut f, 0, &[I::LocalGet(1), get(BUF, LEN)]);
    out.push(("put_buf", vec![buf, buf], vec![], f));

    // put_i64(buf, v): decimal digits.
    let mut f = Fb::new(2);
    let u = f.local(ValType::I64);
    let tmp = f.local(bytes);
    let n = f.local(i32t);
    f.ops([
        I::LocalGet(1),
        I::I64Const(0),
        I::I64LtS,
        I::If(BlockType::Empty),
        I::LocalGet(0),
        I::I32Const(45),
        I::Call(PUT_BYTE),
        I::I64Const(0),
        I::LocalGet(1),
        I::I64Sub,
        I::LocalSet(u),
        I::Else,
        I::LocalGet(1),
        I::LocalSet(u),
        I::End,
        I::I32Const(20),
        I::ArrayNewDefault(BYTES),
        I::LocalSet(tmp),
        I::I32Const(20),
        I::LocalSet(n),
        I::Loop(BlockType::Empty),
        I::LocalGet(n),
        I::I32Const(1),
        I::I32Sub,
        I::LocalSet(n),
    ]);
    f.get(tmp);
    f.ops([
        I::LocalGet(n),
        I::LocalGet(u),
        I::I64Const(10),
        I::I64RemU,
        I::I32WrapI64,
        I::I32Const(48),
        I::I32Add,
        I::ArraySet(BYTES),
        I::LocalGet(u),
        I::I64Const(10),
        I::I64DivU,
        I::LocalTee(u),
        I::I64Const(0),
        I::I64Ne,
        I::BrIf(0),
        I::End,
        I::LocalGet(0),
        I::I32Const(20),
        I::LocalGet(n),
        I::I32Sub,
        I::Call(RESERVE),
        I::LocalGet(0),
        get(BUF, ARR),
        I::LocalGet(0),
        get(BUF, LEN),
    ]);
    f.get(tmp);
    f.ops([
        I::LocalGet(n),
        I::I32Const(20),
        I::LocalGet(n),
        I::I32Sub,
        copy(),
    ]);
    advance(&mut f, 0, &[I::I32Const(20), I::LocalGet(n), I::I32Sub]);
    out.push(("put_i64", vec![buf, ValType::I64], vec![], f));

    // put_str(buf, s): a JSON string.
    let mut f = Fb::new(2);
    let i = f.local(i32t);
    let n = f.local(i32t);
    let c = f.local(i32t);
    let byte = |f: &mut Fb, ops: &[I<'static>]| {
        f.op(I::LocalGet(0));
        f.ops(ops.iter().cloned());
        f.op(I::Call(PUT_BYTE));
    };
    let hex = |f: &mut Fb, digit: &[I<'static>]| {
        // '0' + d, or 'a' + d - 10
        f.op(I::LocalGet(0));
        f.ops(digit.iter().cloned());
        f.ops(digit.iter().cloned());
        f.ops([
            I::I32Const(10),
            I::I32LtU,
            I::If(BlockType::Result(ValType::I32)),
            I::I32Const(48),
            I::Else,
            I::I32Const(87),
            I::End,
            I::I32Add,
            I::Call(PUT_BYTE),
        ]);
    };
    byte(&mut f, &[I::I32Const(34)]);
    f.ops([I::LocalGet(1), I::ArrayLen, I::LocalSet(n)]);
    count_loop(&mut f, i, n, |f| {
        f.ops([
            I::LocalGet(1),
            I::LocalGet(i),
            I::ArrayGetU(BYTES),
            I::LocalSet(c),
            I::LocalGet(c),
            I::I32Const(34),
            I::I32Eq,
            I::LocalGet(c),
            I::I32Const(92),
            I::I32Eq,
            I::I32Or,
            I::If(BlockType::Empty),
        ]);
        byte(f, &[I::I32Const(92)]);
        byte(f, &[I::LocalGet(c)]);
        f.ops([
            I::Else,
            I::LocalGet(c),
            I::I32Const(32),
            I::I32LtU,
            I::If(BlockType::Empty),
            I::LocalGet(c),
            I::I32Const(10),
            I::I32Eq,
            I::If(BlockType::Empty),
        ]);
        byte(f, &[I::I32Const(92)]);
        byte(f, &[I::I32Const(110)]);
        f.ops([
            I::Else,
            I::LocalGet(c),
            I::I32Const(9),
            I::I32Eq,
            I::If(BlockType::Empty),
        ]);
        byte(f, &[I::I32Const(92)]);
        byte(f, &[I::I32Const(116)]);
        f.ops([
            I::Else,
            I::LocalGet(c),
            I::I32Const(13),
            I::I32Eq,
            I::If(BlockType::Empty),
        ]);
        byte(f, &[I::I32Const(92)]);
        byte(f, &[I::I32Const(114)]);
        f.op(I::Else);
        for ch in *b"\\u00" {
            byte(f, &[I::I32Const(i32::from(ch))]);
        }
        hex(f, &[I::LocalGet(c), I::I32Const(4), I::I32ShrU]);
        hex(f, &[I::LocalGet(c), I::I32Const(15), I::I32And]);
        f.ops([I::End, I::End, I::End, I::Else]);
        byte(f, &[I::LocalGet(c)]);
        f.ops([I::End, I::End]);
    });
    byte(&mut f, &[I::I32Const(34)]);
    out.push(("put_str", vec![buf, bytes], vec![], f));

    // prefix_eq(a, la, b, lb): the first la bytes of a equal the first lb of b.
    let mut f = Fb::new(4);
    let i = f.local(i32t);
    f.ops([
        I::LocalGet(1),
        I::LocalGet(3),
        I::I32Ne,
        I::If(BlockType::Empty),
        I::I32Const(0),
        I::Return,
        I::End,
    ]);
    count_loop(&mut f, i, 1, |f| {
        f.ops([
            I::LocalGet(0),
            I::LocalGet(i),
            I::ArrayGetU(BYTES),
            I::LocalGet(2),
            I::LocalGet(i),
            I::ArrayGetU(BYTES),
            I::I32Ne,
            I::If(BlockType::Empty),
            I::I32Const(0),
            I::Return,
            I::End,
        ]);
    });
    f.op(I::I32Const(1));
    out.push(("prefix_eq", vec![bytes, i32t, bytes, i32t], vec![i32t], f));

    // bytes_eq(a, b)
    let mut f = Fb::new(2);
    f.ops([
        I::LocalGet(0),
        I::LocalGet(0),
        I::ArrayLen,
        I::LocalGet(1),
        I::LocalGet(1),
        I::ArrayLen,
        I::Call(PREFIX_EQ),
    ]);
    out.push(("bytes_eq", vec![bytes, bytes], vec![i32t], f));

    // dec_len(a): the length without trailing fraction zeros (and the dot).
    let mut f = Fb::new(1);
    let i = f.local(i32t);
    let n = f.local(i32t);
    let dot = f.local(i32t);
    f.ops([I::LocalGet(0), I::ArrayLen, I::LocalSet(n)]);
    count_loop(&mut f, i, n, |f| {
        f.ops([
            I::LocalGet(0),
            I::LocalGet(i),
            I::ArrayGetU(BYTES),
            I::I32Const(46),
            I::I32Eq,
            I::If(BlockType::Empty),
            I::I32Const(1),
            I::LocalSet(dot),
            I::End,
        ]);
    });
    let last_is = |f: &mut Fb, ch: i32| {
        // n > 0 and a[n-1] == ch, read only when n > 0
        f.ops([
            I::LocalGet(n),
            I::I32Eqz,
            I::If(BlockType::Result(ValType::I32)),
            I::I32Const(0),
            I::Else,
            I::LocalGet(0),
            I::LocalGet(n),
            I::I32Const(1),
            I::I32Sub,
            I::ArrayGetU(BYTES),
            I::I32Const(ch),
            I::I32Eq,
            I::End,
        ]);
    };
    f.ops([
        I::LocalGet(dot),
        I::If(BlockType::Empty),
        I::Loop(BlockType::Empty),
    ]);
    last_is(&mut f, 48);
    f.ops([
        I::If(BlockType::Empty),
        I::LocalGet(n),
        I::I32Const(1),
        I::I32Sub,
        I::LocalSet(n),
        I::Br(1),
        I::End,
        I::End,
    ]);
    last_is(&mut f, 46);
    f.ops([
        I::If(BlockType::Empty),
        I::LocalGet(n),
        I::I32Const(1),
        I::I32Sub,
        I::LocalSet(n),
        I::End,
        I::End,
        I::LocalGet(n),
    ]);
    out.push(("dec_len", vec![bytes], vec![i32t], f));

    // dec_eq(a, b): equal as numbers.
    let mut f = Fb::new(2);
    f.ops([
        I::LocalGet(0),
        I::LocalGet(0),
        I::Call(DEC_LEN),
        I::LocalGet(1),
        I::LocalGet(1),
        I::Call(DEC_LEN),
        I::Call(PREFIX_EQ),
    ]);
    out.push(("dec_eq", vec![bytes, bytes], vec![i32t], f));

    // out(buf): copies the bytes to linear memory at 0, returns the length.
    let mut f = Fb::new(1);
    let i = f.local(i32t);
    let n = f.local(i32t);
    let pages = f.local(i32t);
    f.ops([
        I::LocalGet(0),
        get(BUF, LEN),
        I::LocalSet(n),
        I::LocalGet(n),
        I::I32Const(65535),
        I::I32Add,
        I::I32Const(16),
        I::I32ShrU,
        I::LocalSet(pages),
        I::LocalGet(pages),
        I::MemorySize(0),
        I::I32GtU,
        I::If(BlockType::Empty),
        I::LocalGet(pages),
        I::MemorySize(0),
        I::I32Sub,
        I::MemoryGrow(0),
        I::Drop,
        I::End,
    ]);
    count_loop(&mut f, i, n, |f| {
        f.ops([
            I::LocalGet(i),
            I::LocalGet(0),
            get(BUF, ARR),
            I::LocalGet(i),
            I::ArrayGetU(BYTES),
            I::I32Store8(MemArg {
                offset: 0,
                align: 0,
                target: MemArgTarget::Memory(0),
                ordering: None,
            }),
        ]);
    });
    f.op(I::LocalGet(n));
    out.push(("out", vec![buf], vec![i32t], f));

    decimals(&mut out);

    // text_len(s): the number of characters of the UTF-8 text s, the
    // bytes that do not continue a character (SPEC.md §7.23.7).
    let mut f = Fb::new(1);
    let i = f.local(i32t);
    let n = f.local(i32t);
    let count = f.local(i32t);
    f.ops([I::LocalGet(0), I::ArrayLen, I::LocalSet(n)]);
    count_loop(&mut f, i, n, |f| {
        f.ops([
            I::LocalGet(0),
            I::LocalGet(i),
            I::ArrayGetU(BYTES),
            I::I32Const(0xC0),
            I::I32And,
            I::I32Const(0x80),
            I::I32Ne,
            I::LocalGet(count),
            I::I32Add,
            I::LocalSet(count),
        ]);
    });
    f.ops([I::LocalGet(count), I::I64ExtendI32U]);
    out.push(("text_len", vec![bytes], vec![ValType::I64], f));

    // text_trim(s): s without the spaces, tabs, line feeds and carriage
    // returns at its start and its end (SPEC.md §7.23.8). They are single
    // bytes that never continue a character, so bytes are enough.
    let mut f = Fb::new(1);
    let start = f.local(i32t);
    let end = f.local(i32t);
    let res = f.local(bytes);
    // Leaves on the stack whether the byte at the index `at` pushes is
    // one that is trimmed away.
    let blank = |f: &mut Fb, at: &[I<'static>]| {
        let c = f.local(i32t);
        f.op(I::LocalGet(0));
        f.ops(at.iter().cloned());
        f.ops([I::ArrayGetU(BYTES), I::LocalSet(c)]);
        f.ops([I::LocalGet(c), I::I32Const(32), I::I32Eq]);
        for code in [9, 10, 13] {
            f.ops([I::LocalGet(c), I::I32Const(code), I::I32Eq, I::I32Or]);
        }
    };
    f.ops([I::LocalGet(0), I::ArrayLen, I::LocalSet(end)]);
    f.ops([
        I::Block(BlockType::Empty),
        I::Loop(BlockType::Empty),
        I::LocalGet(start),
        I::LocalGet(end),
        I::I32GeU,
        I::BrIf(1),
    ]);
    blank(&mut f, &[I::LocalGet(start)]);
    f.ops([
        I::I32Eqz,
        I::BrIf(1),
        I::LocalGet(start),
        I::I32Const(1),
        I::I32Add,
        I::LocalSet(start),
        I::Br(0),
        I::End,
        I::End,
    ]);
    f.ops([
        I::Block(BlockType::Empty),
        I::Loop(BlockType::Empty),
        I::LocalGet(end),
        I::LocalGet(start),
        I::I32LeU,
        I::BrIf(1),
    ]);
    blank(&mut f, &[I::LocalGet(end), I::I32Const(1), I::I32Sub]);
    f.ops([
        I::I32Eqz,
        I::BrIf(1),
        I::LocalGet(end),
        I::I32Const(1),
        I::I32Sub,
        I::LocalSet(end),
        I::Br(0),
        I::End,
        I::End,
    ]);
    f.ops([
        I::LocalGet(end),
        I::LocalGet(start),
        I::I32Sub,
        I::ArrayNewDefault(BYTES),
        I::LocalSet(res),
    ]);
    f.get(res);
    f.ops([
        I::I32Const(0),
        I::LocalGet(0),
        I::LocalGet(start),
        I::LocalGet(end),
        I::LocalGet(start),
        I::I32Sub,
        copy(),
    ]);
    f.get(res);
    out.push(("text_trim", vec![bytes], vec![bytes], f));

    // buf_text(buf): what was put into the buffer, as a text (SPEC.md
    // §7.30.4).
    let mut f = Fb::new(1);
    let res = f.local(bytes);
    f.ops([
        I::LocalGet(0),
        get(BUF, LEN),
        I::ArrayNewDefault(BYTES),
        I::LocalSet(res),
    ]);
    f.get(res);
    f.ops([
        I::I32Const(0),
        I::LocalGet(0),
        get(BUF, ARR),
        I::I32Const(0),
        I::LocalGet(0),
        get(BUF, LEN),
        copy(),
    ]);
    f.get(res);
    out.push(("buf_text", vec![buf], vec![bytes], f));

    // text_before(a, b, without): whether a is before b by their characters
    // (SPEC.md §7.17.7), without the last `without` bytes of each. The bytes
    // of UTF-8 are in the order of the characters.
    let mut f = Fb::new(3);
    let i = f.local(i32t);
    let n = f.local(i32t);
    let la = f.local(i32t);
    let lb = f.local(i32t);
    let x = f.local(i32t);
    let y = f.local(i32t);
    for (text, length) in [(0, la), (1, lb)] {
        f.ops([
            I::LocalGet(text),
            I::ArrayLen,
            I::LocalGet(2),
            I::I32Sub,
            I::LocalSet(length),
        ]);
    }
    f.ops([
        I::LocalGet(la),
        I::LocalGet(lb),
        I::LocalGet(la),
        I::LocalGet(lb),
        I::I32LtU,
        I::Select,
        I::LocalSet(n),
    ]);
    count_loop(&mut f, i, n, |f| {
        for (text, byte) in [(0, x), (1, y)] {
            f.ops([
                I::LocalGet(text),
                I::LocalGet(i),
                I::ArrayGetU(BYTES),
                I::LocalSet(byte),
            ]);
        }
        f.ops([
            I::LocalGet(x),
            I::LocalGet(y),
            I::I32Ne,
            I::If(BlockType::Empty),
            I::LocalGet(x),
            I::LocalGet(y),
            I::I32LtU,
            I::Return,
            I::End,
        ]);
    });
    f.ops([I::LocalGet(la), I::LocalGet(lb), I::I32LtU]);
    out.push(("text_before", vec![bytes, bytes, i32t], vec![i32t], f));

    made_functions(&mut out);
    debug_assert_eq!(out.len(), COUNT as usize);
    out
}

/// Decimal arithmetic (SPEC.md §12.8). A `Decimal` is text; its **units**
/// are its digits read as one integer (`12.50` is 1250) and its **scale**
/// the number of digits after the point. A result that is out of range is
/// reported to the caller: as a 0 flag, or as a null text.
fn decimals(out: &mut Vec<(&'static str, Vec<ValType>, Vec<ValType>, Fb)>) {
    let bytes = rf(BYTES);
    let maybe_bytes = nullable(bytes);
    let i32t = ValType::I32;
    let i64t = ValType::I64;

    // dec_units(a) -> (units, ok)
    let mut f = Fb::new(1);
    let i = f.local(i32t);
    let n = f.local(i32t);
    let c = f.local(i32t);
    let acc = f.local(i64t);
    let neg = f.local(i32t);
    let ok = f.local(i32t);
    f.ops([
        I::LocalGet(0),
        I::ArrayLen,
        I::LocalSet(n),
        I::I32Const(1),
        I::LocalSet(ok),
    ]);
    // The units are gathered below zero, where the range is one larger.
    count_loop(&mut f, i, n, |f| {
        f.ops([
            I::LocalGet(0),
            I::LocalGet(i),
            I::ArrayGetU(BYTES),
            I::LocalSet(c),
            I::LocalGet(c),
            I::I32Const(45),
            I::I32Eq,
            I::If(BlockType::Empty),
            I::I32Const(1),
            I::LocalSet(neg),
            I::Else,
            I::LocalGet(c),
            I::I32Const(46),
            I::I32Ne,
            I::If(BlockType::Empty),
            I::LocalGet(acc),
            I::I64Const(i64::MIN / 10),
            I::I64LtS,
            I::If(BlockType::Empty),
            I::I32Const(0),
            I::LocalSet(ok),
            I::End,
            I::LocalGet(acc),
            I::I64Const(10),
            I::I64Mul,
            I::LocalSet(acc),
            // acc - d < MIN  iff  acc < MIN + d
            I::LocalGet(acc),
            I::I64Const(i64::MIN),
            I::LocalGet(c),
            I::I32Const(48),
            I::I32Sub,
            I::I64ExtendI32U,
            I::I64Add,
            I::I64LtS,
            I::If(BlockType::Empty),
            I::I32Const(0),
            I::LocalSet(ok),
            I::End,
            I::LocalGet(acc),
            I::LocalGet(c),
            I::I32Const(48),
            I::I32Sub,
            I::I64ExtendI32U,
            I::I64Sub,
            I::LocalSet(acc),
            I::End,
            I::End,
        ]);
    });
    f.ops([
        I::LocalGet(neg),
        I::I32Eqz,
        I::If(BlockType::Empty),
        I::LocalGet(acc),
        I::I64Const(i64::MIN),
        I::I64Eq,
        I::If(BlockType::Empty),
        I::I32Const(0),
        I::LocalSet(ok),
        I::End,
        I::I64Const(0),
        I::LocalGet(acc),
        I::I64Sub,
        I::LocalSet(acc),
        I::End,
        I::LocalGet(acc),
        I::LocalGet(ok),
    ]);
    out.push(("dec_units", vec![bytes], vec![i64t, i32t], f));

    // dec_scale(a): the number of digits after the point.
    let mut f = Fb::new(1);
    let i = f.local(i32t);
    let n = f.local(i32t);
    let scale = f.local(i32t);
    f.ops([I::LocalGet(0), I::ArrayLen, I::LocalSet(n)]);
    count_loop(&mut f, i, n, |f| {
        f.ops([
            I::LocalGet(0),
            I::LocalGet(i),
            I::ArrayGetU(BYTES),
            I::I32Const(46),
            I::I32Eq,
            I::If(BlockType::Empty),
            I::LocalGet(n),
            I::LocalGet(i),
            I::I32Sub,
            I::I32Const(1),
            I::I32Sub,
            I::LocalSet(scale),
            I::End,
        ]);
    });
    f.op(I::LocalGet(scale));
    out.push(("dec_scale", vec![bytes], vec![i32t], f));

    // dec_align(units, by) -> (units * 10^by, ok)
    let mut f = Fb::new(2);
    let i = f.local(i32t);
    let ok = f.local(i32t);
    f.ops([
        I::I32Const(1),
        I::LocalSet(ok),
        I::LocalGet(0),
        I::I64Const(0),
        I::I64Ne,
        I::If(BlockType::Empty),
    ]);
    count_loop(&mut f, i, 1, |f| {
        f.ops([
            I::LocalGet(0),
            I::I64Const(i64::MAX / 10),
            I::I64GtS,
            I::LocalGet(0),
            I::I64Const(i64::MIN / 10),
            I::I64LtS,
            I::I32Or,
            I::If(BlockType::Empty),
            I::I32Const(0),
            I::LocalSet(ok),
            I::End,
            I::LocalGet(0),
            I::I64Const(10),
            I::I64Mul,
            I::LocalSet(0),
        ]);
    });
    f.ops([I::End, I::LocalGet(0), I::LocalGet(ok)]);
    out.push(("dec_align", vec![i64t, i32t], vec![i64t, i32t], f));

    // dec_make(units, scale): the text, with `scale` digits after the point.
    let mut f = Fb::new(2);
    let buf = f.local(rf(BUF));
    let mag = f.local(i64t);
    let tmp = f.local(bytes);
    let n = f.local(i32t);
    let count = f.local(i32t);
    let total = f.local(i32t);
    let pad = f.local(i32t);
    let k = f.local(i32t);
    let res = f.local(bytes);
    f.ops([I::Call(BUF_NEW), I::LocalSet(buf)]);
    f.ops([
        I::LocalGet(0),
        I::I64Const(0),
        I::I64LtS,
        I::If(BlockType::Empty),
    ]);
    f.get(buf);
    f.ops([
        I::I32Const(45),
        I::Call(PUT_BYTE),
        I::I64Const(0),
        I::LocalGet(0),
        I::I64Sub,
        I::LocalSet(mag),
        I::Else,
        I::LocalGet(0),
        I::LocalSet(mag),
        I::End,
        I::I32Const(20),
        I::ArrayNewDefault(BYTES),
        I::LocalSet(tmp),
        I::I32Const(20),
        I::LocalSet(n),
        I::Loop(BlockType::Empty),
        I::LocalGet(n),
        I::I32Const(1),
        I::I32Sub,
        I::LocalSet(n),
    ]);
    f.get(tmp);
    f.ops([
        I::LocalGet(n),
        I::LocalGet(mag),
        I::I64Const(10),
        I::I64RemU,
        I::I32WrapI64,
        I::I32Const(48),
        I::I32Add,
        I::ArraySet(BYTES),
        I::LocalGet(mag),
        I::I64Const(10),
        I::I64DivU,
        I::LocalTee(mag),
        I::I64Const(0),
        I::I64Ne,
        I::BrIf(0),
        I::End,
        I::I32Const(20),
        I::LocalGet(n),
        I::I32Sub,
        I::LocalSet(count),
        I::LocalGet(count),
        I::LocalSet(total),
        I::LocalGet(1),
        I::I32Const(1),
        I::I32Add,
        I::LocalGet(count),
        I::I32GtS,
        I::If(BlockType::Empty),
        I::LocalGet(1),
        I::I32Const(1),
        I::I32Add,
        I::LocalSet(total),
        I::End,
        I::LocalGet(total),
        I::LocalGet(count),
        I::I32Sub,
        I::LocalSet(pad),
    ]);
    count_loop(&mut f, k, total, |f| {
        f.ops([
            I::LocalGet(1),
            I::I32Const(0),
            I::I32Ne,
            I::LocalGet(k),
            I::LocalGet(total),
            I::LocalGet(1),
            I::I32Sub,
            I::I32Eq,
            I::I32And,
            I::If(BlockType::Empty),
        ]);
        f.get(buf);
        f.ops([I::I32Const(46), I::Call(PUT_BYTE), I::End]);
        f.get(buf);
        f.ops([
            I::LocalGet(k),
            I::LocalGet(pad),
            I::I32LtS,
            I::If(BlockType::Result(ValType::I32)),
            I::I32Const(48),
            I::Else,
        ]);
        f.get(tmp);
        f.ops([
            I::LocalGet(n),
            I::LocalGet(k),
            I::I32Add,
            I::LocalGet(pad),
            I::I32Sub,
            I::ArrayGetU(BYTES),
            I::End,
            I::Call(PUT_BYTE),
        ]);
    });
    f.get(buf);
    f.ops([get(BUF, LEN), I::ArrayNewDefault(BYTES), I::LocalSet(res)]);
    f.get(res);
    f.op(I::I32Const(0));
    f.get(buf);
    f.ops([get(BUF, ARR), I::I32Const(0)]);
    f.get(buf);
    f.ops([get(BUF, LEN), copy()]);
    f.get(res);
    out.push(("dec_make", vec![i64t, i32t], vec![bytes], f));

    /// Reads the units of both operands at their larger scale into `ua`
    /// and `ub`, that scale into `s`, and whether all is in range into `ok`.
    fn aligned(f: &mut Fb, ua: u32, ub: u32, s: u32, ok: u32) {
        let t = f.local(ValType::I32);
        let sa = f.local(ValType::I32);
        let sb = f.local(ValType::I32);
        f.ops([
            I::LocalGet(0),
            I::Call(DEC_UNITS),
            I::LocalSet(ok),
            I::LocalSet(ua),
            I::LocalGet(1),
            I::Call(DEC_UNITS),
            I::LocalSet(t),
            I::LocalSet(ub),
            I::LocalGet(ok),
            I::LocalGet(t),
            I::I32And,
            I::LocalSet(ok),
            I::LocalGet(0),
            I::Call(DEC_SCALE),
            I::LocalSet(sa),
            I::LocalGet(1),
            I::Call(DEC_SCALE),
            I::LocalSet(sb),
            I::LocalGet(sa),
            I::LocalGet(sb),
            I::LocalGet(sa),
            I::LocalGet(sb),
            I::I32GtS,
            I::Select,
            I::LocalSet(s),
            I::LocalGet(ua),
            I::LocalGet(s),
            I::LocalGet(sa),
            I::I32Sub,
            I::Call(DEC_ALIGN),
            I::LocalSet(t),
            I::LocalSet(ua),
            I::LocalGet(ok),
            I::LocalGet(t),
            I::I32And,
            I::LocalSet(ok),
            I::LocalGet(ub),
            I::LocalGet(s),
            I::LocalGet(sb),
            I::I32Sub,
            I::Call(DEC_ALIGN),
            I::LocalSet(t),
            I::LocalSet(ub),
            I::LocalGet(ok),
            I::LocalGet(t),
            I::I32And,
            I::LocalSet(ok),
        ]);
    }

    /// Ends a function that gives the text of `r` at scale `s`, or null
    /// when `ok` is 0.
    fn made(f: &mut Fb, r: u32, s: u32, ok: u32) {
        f.ops([
            I::LocalGet(ok),
            I::If(BlockType::Result(nullable(rf(BYTES)))),
            I::LocalGet(r),
            I::LocalGet(s),
            I::Call(DEC_MAKE),
            I::Else,
            I::RefNull(wasm_encoder::HeapType::Concrete(BYTES)),
            I::End,
        ]);
    }

    // dec_add(a, b, subtract): a + b or a - b, null when out of range.
    let mut f = Fb::new(3);
    let ua = f.local(i64t);
    let ub = f.local(i64t);
    let r = f.local(i64t);
    let s = f.local(i32t);
    let ok = f.local(i32t);
    aligned(&mut f, ua, ub, s, ok);
    f.ops([I::LocalGet(2), I::If(BlockType::Result(i32t))]);
    checked(&mut f, Checked::Sub, ua, ub, r);
    f.op(I::Else);
    checked(&mut f, Checked::Add, ua, ub, r);
    f.ops([I::End, I::LocalGet(ok), I::I32And, I::LocalSet(ok)]);
    made(&mut f, r, s, ok);
    out.push(("dec_add", vec![bytes, bytes, i32t], vec![maybe_bytes], f));

    // dec_mul(a, b): null when out of range.
    let mut f = Fb::new(2);
    let ua = f.local(i64t);
    let ub = f.local(i64t);
    let r = f.local(i64t);
    let s = f.local(i32t);
    let ok = f.local(i32t);
    let t = f.local(i32t);
    f.ops([
        I::LocalGet(0),
        I::Call(DEC_UNITS),
        I::LocalSet(ok),
        I::LocalSet(ua),
        I::LocalGet(1),
        I::Call(DEC_UNITS),
        I::LocalSet(t),
        I::LocalSet(ub),
        I::LocalGet(0),
        I::Call(DEC_SCALE),
        I::LocalGet(1),
        I::Call(DEC_SCALE),
        I::I32Add,
        I::LocalSet(s),
    ]);
    checked(&mut f, Checked::Mul, ua, ub, r);
    f.ops([
        I::LocalGet(ok),
        I::I32And,
        I::LocalGet(t),
        I::I32And,
        I::LocalSet(ok),
    ]);
    made(&mut f, r, s, ok);
    out.push(("dec_mul", vec![bytes, bytes], vec![maybe_bytes], f));

    // dec_neg(a): null when out of range.
    let mut f = Fb::new(1);
    let u = f.local(i64t);
    let s = f.local(i32t);
    let ok = f.local(i32t);
    f.ops([
        I::LocalGet(0),
        I::Call(DEC_UNITS),
        I::LocalSet(ok),
        I::LocalSet(u),
        I::LocalGet(u),
        I::I64Const(i64::MIN),
        I::I64Ne,
        I::LocalGet(ok),
        I::I32And,
        I::LocalSet(ok),
        I::I64Const(0),
        I::LocalGet(u),
        I::I64Sub,
        I::LocalSet(u),
        I::LocalGet(0),
        I::Call(DEC_SCALE),
        I::LocalSet(s),
    ]);
    made(&mut f, u, s, ok);
    out.push(("dec_neg", vec![bytes], vec![maybe_bytes], f));

    // dec_cmp(a, b): -1, 0 or 1; 2 when out of range.
    let mut f = Fb::new(2);
    let ua = f.local(i64t);
    let ub = f.local(i64t);
    let s = f.local(i32t);
    let ok = f.local(i32t);
    aligned(&mut f, ua, ub, s, ok);
    f.ops([
        I::LocalGet(ok),
        I::If(BlockType::Result(i32t)),
        I::LocalGet(ua),
        I::LocalGet(ub),
        I::I64GtS,
        I::LocalGet(ua),
        I::LocalGet(ub),
        I::I64LtS,
        I::I32Sub,
        I::Else,
        I::I32Const(2),
        I::End,
    ]);
    out.push(("dec_cmp", vec![bytes, bytes], vec![i32t], f));
}
