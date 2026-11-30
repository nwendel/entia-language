//! The fixed helper functions of every module: a growable byte buffer on
//! the GC heap, JSON text, comparisons, and the copy of the result into
//! linear memory (SPEC.md §12.5).

use crate::build::{BUF, BYTES, Fb, rf};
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
pub const COUNT: u32 = 12;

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

    debug_assert_eq!(out.len(), COUNT as usize);
    out
}
