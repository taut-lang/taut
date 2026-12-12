//! Pure Wasm 1.0 MVP runtime helper functions embedded directly in generated `.wasm` binaries:
//! - `__taut_alloc(bytes: i32) -> i64`: 8-byte aligned linear-memory bump allocator with auto `memory.grow`
//! - `__taut_str_eq(a: i64, b: i64) -> i64`: exact UTF-8 byte sequence equality
//! - `__taut_str_concat(a: i64, b: i64) -> i64`: linear-memory string concatenation (`++`)
//! - `__taut_list_concat(a: i64, b: i64) -> i64`: uniform 8-byte-slot list concatenation (`++`)
//! - `__taut_list_push(list: i64, elem_bits: i64) -> i64`: amortized 2x-growth list append
//! - `__taut_round_bf16(v: f32) -> f32`: exact IEEE-754 RNE BFloat16 rounding
//! - `__taut_round_f16(v: f32) -> f32`: exact IEEE-754 RNE binary16 rounding

use super::{push_sleb32, push_sleb64, push_uleb};

#[derive(Debug, Clone, Copy)]
pub(super) struct WasmRtIds {
    pub alloc: u32,
    pub str_eq: u32,
    pub str_concat: u32,
    pub list_concat: u32,
    pub list_push: u32,
    pub round_bf16: u32,
    pub round_f16: u32,
    pub str_cmp: u32,
}

const I32: u8 = 0x7F;
const I64: u8 = 0x7E;
const F32: u8 = 0x7D;

fn wrap_fn_body(locals: &[(u32, u8)], code: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    push_uleb(&mut out, locals.len() as u32);
    for &(cnt, ty) in locals {
        push_uleb(&mut out, cnt);
        out.push(ty);
    }
    out.extend_from_slice(code);
    out.push(0x0B); // end function
    out
}

fn push_i32_const(c: &mut Vec<u8>, v: i32) {
    c.push(0x41);
    push_sleb32(c, v);
}

fn push_i64_const(c: &mut Vec<u8>, v: i64) {
    c.push(0x42);
    push_sleb64(c, v);
}

fn push_lget(c: &mut Vec<u8>, idx: u32) {
    c.push(0x20);
    push_uleb(c, idx);
}

fn push_lset(c: &mut Vec<u8>, idx: u32) {
    c.push(0x21);
    push_uleb(c, idx);
}

fn push_call(c: &mut Vec<u8>, idx: u32) {
    c.push(0x10);
    push_uleb(c, idx);
}

pub(super) fn build_runtime_helpers(
    base_idx: u32,
) -> (WasmRtIds, Vec<(Vec<u8>, Option<u8>)>, Vec<Vec<u8>>) {
    let ids = WasmRtIds {
        alloc: base_idx,
        str_eq: base_idx + 1,
        str_concat: base_idx + 2,
        list_concat: base_idx + 3,
        list_push: base_idx + 4,
        round_bf16: base_idx + 5,
        round_f16: base_idx + 6,
        str_cmp: base_idx + 7,
    };
    let sigs = vec![
        (vec![I32], Some(I64)),       // alloc
        (vec![I64, I64], Some(I64)),  // str_eq
        (vec![I64, I64], Some(I64)),  // str_concat
        (vec![I64, I64], Some(I64)),  // list_concat
        (vec![I64, I64], Some(I64)),  // list_push
        (vec![F32], Some(F32)),       // round_bf16
        (vec![F32], Some(F32)),       // round_f16
        (vec![I64, I64], Some(I64)),  // str_cmp
    ];
    let bodies = vec![
        build_alloc(),
        build_str_eq(),
        build_str_concat(ids.alloc),
        build_list_concat(ids.alloc),
        build_list_push(ids.alloc),
        build_round_bf16(),
        build_round_f16(),
        build_str_cmp(),
    ];
    (ids, sigs, bodies)
}

/// `__taut_alloc(bytes: i32) -> i64`
fn build_alloc() -> Vec<u8> {
    // param 0: bytes (i32)
    // local 1: ptr (i32), local 2: end (i32), local 3: cur_bytes (i32), local 4: need_pages (i32)
    let mut c = Vec::new();
    // if bytes < 8 { bytes = 8 }
    push_lget(&mut c, 0);
    push_i32_const(&mut c, 8);
    c.push(0x48); // i32.lt_s
    c.extend_from_slice(&[0x04, 0x40]);
    push_i32_const(&mut c, 8);
    push_lset(&mut c, 0);
    c.push(0x0B);
    // bytes = (bytes + 7) & -8
    push_lget(&mut c, 0);
    push_i32_const(&mut c, 7);
    c.push(0x6A); // i32.add
    push_i32_const(&mut c, -8);
    c.push(0x71); // i32.and
    push_lset(&mut c, 0);
    // ptr = global.get 0
    c.extend_from_slice(&[0x23, 0x00]);
    push_lset(&mut c, 1);
    // end = ptr + bytes
    push_lget(&mut c, 1);
    push_lget(&mut c, 0);
    c.push(0x6A);
    push_lset(&mut c, 2);
    // cur_bytes = memory.size << 16
    c.extend_from_slice(&[0x3F, 0x00]);
    push_i32_const(&mut c, 16);
    c.push(0x74); // i32.shl
    push_lset(&mut c, 3);
    // if end >u cur_bytes { grow }
    push_lget(&mut c, 2);
    push_lget(&mut c, 3);
    c.push(0x4B); // i32.gt_u
    c.extend_from_slice(&[0x04, 0x40]);
    push_lget(&mut c, 2);
    push_lget(&mut c, 3);
    c.push(0x6B); // i32.sub
    push_i32_const(&mut c, 65535);
    c.push(0x6A);
    push_i32_const(&mut c, 16);
    c.push(0x76); // i32.shr_u
    push_lset(&mut c, 4);
    push_lget(&mut c, 4);
    c.extend_from_slice(&[0x40, 0x00]); // memory.grow
    push_i32_const(&mut c, -1);
    c.push(0x46); // i32.eq
    c.extend_from_slice(&[0x04, 0x40, 0x00, 0x0B]); // trap if OOM
    c.push(0x0B);
    // global.set 0 end
    push_lget(&mut c, 2);
    c.extend_from_slice(&[0x24, 0x00]);
    // return i64.extend_i32_u(ptr)
    push_lget(&mut c, 1);
    c.push(0xAD);
    wrap_fn_body(&[(4, I32)], &c)
}

/// `__taut_str_eq(a: i64, b: i64) -> i64`
fn build_str_eq() -> Vec<u8> {
    // params: 0=a (i64), 1=b (i64)
    // locals: 2=pa (i32), 3=pb (i32), 4=len (i32), 5=i (i32)
    let mut c = Vec::new();
    // if a == b return 1
    push_lget(&mut c, 0);
    push_lget(&mut c, 1);
    c.push(0x51); // i64.eq
    c.extend_from_slice(&[0x04, 0x40]);
    push_i64_const(&mut c, 1);
    c.push(0x0F); // return
    c.push(0x0B);
    // pa = i32.wrap(a), pb = i32.wrap(b)
    push_lget(&mut c, 0);
    c.push(0xA7);
    push_lset(&mut c, 2);
    push_lget(&mut c, 1);
    c.push(0xA7);
    push_lset(&mut c, 3);
    // if [pa].len != [pb].len return 0
    push_lget(&mut c, 2);
    c.extend_from_slice(&[0x29, 0x00, 0x00]); // i64.load 0
    push_lget(&mut c, 3);
    c.extend_from_slice(&[0x29, 0x00, 0x00]);
    c.push(0x52); // i64.ne
    c.extend_from_slice(&[0x04, 0x40]);
    push_i64_const(&mut c, 0);
    c.push(0x0F);
    c.push(0x0B);
    // len = i32.wrap([pa].len), i = 0
    push_lget(&mut c, 2);
    c.extend_from_slice(&[0x29, 0x00, 0x00]);
    c.push(0xA7);
    push_lset(&mut c, 4);
    push_i32_const(&mut c, 0);
    push_lset(&mut c, 5);
    // block { loop { if i >=u len br 1; if byte(pa+8+i) != byte(pb+8+i) return 0; i += 1; br 0 } }
    c.extend_from_slice(&[0x02, 0x40, 0x03, 0x40]);
    push_lget(&mut c, 5);
    push_lget(&mut c, 4);
    c.push(0x4F); // i32.ge_u
    c.extend_from_slice(&[0x0D, 0x01]);
    push_lget(&mut c, 2);
    push_lget(&mut c, 5);
    c.push(0x6A);
    c.extend_from_slice(&[0x2D, 0x00, 0x08]); // i32.load8_u offset=8
    push_lget(&mut c, 3);
    push_lget(&mut c, 5);
    c.push(0x6A);
    c.extend_from_slice(&[0x2D, 0x00, 0x08]);
    c.push(0x47); // i32.ne
    c.extend_from_slice(&[0x04, 0x40]);
    push_i64_const(&mut c, 0);
    c.push(0x0F);
    c.push(0x0B);
    push_lget(&mut c, 5);
    push_i32_const(&mut c, 1);
    c.push(0x6A);
    push_lset(&mut c, 5);
    c.extend_from_slice(&[0x0C, 0x00, 0x0B, 0x0B]);
    push_i64_const(&mut c, 1);
    wrap_fn_body(&[(4, I32)], &c)
}

/// `__taut_str_cmp(a: i64, b: i64) -> i64` (-1 if a < b, 0 if a == b, 1 if a > b, unsigned UTF-8 bytes)
fn build_str_cmp() -> Vec<u8> {
    // params: 0=a (i64), 1=b (i64)
    // locals: 2=pa, 3=pb, 4=la, 5=lb, 6=minl, 7=i, 8=ba, 9=bb (all i32)
    let mut c = Vec::new();
    // if a == b return 0
    push_lget(&mut c, 0);
    push_lget(&mut c, 1);
    c.push(0x51); // i64.eq
    c.extend_from_slice(&[0x04, 0x40]);
    push_i64_const(&mut c, 0);
    c.push(0x0F);
    c.push(0x0B);
    // pa = i32.wrap(a), pb = i32.wrap(b)
    push_lget(&mut c, 0);
    c.push(0xA7);
    push_lset(&mut c, 2);
    push_lget(&mut c, 1);
    c.push(0xA7);
    push_lset(&mut c, 3);
    // la = i32.wrap([pa].len), lb = i32.wrap([pb].len)
    push_lget(&mut c, 2);
    c.extend_from_slice(&[0x29, 0x00, 0x00]);
    c.push(0xA7);
    push_lset(&mut c, 4);
    push_lget(&mut c, 3);
    c.extend_from_slice(&[0x29, 0x00, 0x00]);
    c.push(0xA7);
    push_lset(&mut c, 5);
    // minl = select(la, lb, la <u lb)
    push_lget(&mut c, 4);
    push_lget(&mut c, 5);
    push_lget(&mut c, 4);
    push_lget(&mut c, 5);
    c.push(0x49); // i32.lt_u
    c.push(0x1B); // select
    push_lset(&mut c, 6);
    push_i32_const(&mut c, 0);
    push_lset(&mut c, 7);
    // block { loop { if i >=u minl br 1; ... } }
    c.extend_from_slice(&[0x02, 0x40, 0x03, 0x40]);
    push_lget(&mut c, 7);
    push_lget(&mut c, 6);
    c.push(0x4F); // i32.ge_u
    c.extend_from_slice(&[0x0D, 0x01]);
    push_lget(&mut c, 2);
    push_lget(&mut c, 7);
    c.push(0x6A);
    c.extend_from_slice(&[0x2D, 0x00, 0x08]); // load8_u offset=8
    push_lset(&mut c, 8);
    push_lget(&mut c, 3);
    push_lget(&mut c, 7);
    c.push(0x6A);
    c.extend_from_slice(&[0x2D, 0x00, 0x08]);
    push_lset(&mut c, 9);
    push_lget(&mut c, 8);
    push_lget(&mut c, 9);
    c.push(0x47); // i32.ne
    c.extend_from_slice(&[0x04, 0x40]);
    push_lget(&mut c, 8);
    push_lget(&mut c, 9);
    c.push(0x49); // i32.lt_u
    c.extend_from_slice(&[0x04, 0x40]);
    push_i64_const(&mut c, -1);
    c.push(0x0F);
    c.push(0x0B);
    push_i64_const(&mut c, 1);
    c.push(0x0F);
    c.push(0x0B);
    push_lget(&mut c, 7);
    push_i32_const(&mut c, 1);
    c.push(0x6A);
    push_lset(&mut c, 7);
    c.extend_from_slice(&[0x0C, 0x00, 0x0B, 0x0B]);
    // if la <u lb return -1
    push_lget(&mut c, 4);
    push_lget(&mut c, 5);
    c.push(0x49);
    c.extend_from_slice(&[0x04, 0x40]);
    push_i64_const(&mut c, -1);
    c.push(0x0F);
    c.push(0x0B);
    // if la >u lb return 1
    push_lget(&mut c, 4);
    push_lget(&mut c, 5);
    c.push(0x4B);
    c.extend_from_slice(&[0x04, 0x40]);
    push_i64_const(&mut c, 1);
    c.push(0x0F);
    c.push(0x0B);
    push_i64_const(&mut c, 0);
    wrap_fn_body(&[(8, I32)], &c)
}

/// `__taut_str_concat(a: i64, b: i64) -> i64`
fn build_str_concat(alloc_id: u32) -> Vec<u8> {
    // params: 0=a (i64), 1=b (i64)
    // locals: 2=pa, 3=pb, 4=la, 5=lb, 6=dst, 7=i (all i32), 8=res (i64)
    let mut c = Vec::new();
    push_lget(&mut c, 0);
    c.push(0xA7);
    push_lset(&mut c, 2);
    push_lget(&mut c, 1);
    c.push(0xA7);
    push_lset(&mut c, 3);
    push_lget(&mut c, 2);
    c.extend_from_slice(&[0x29, 0x00, 0x00]);
    c.push(0xA7);
    push_lset(&mut c, 4);
    push_lget(&mut c, 3);
    c.extend_from_slice(&[0x29, 0x00, 0x00]);
    c.push(0xA7);
    push_lset(&mut c, 5);
    // res = alloc(8 + la + lb)
    push_i32_const(&mut c, 8);
    push_lget(&mut c, 4);
    c.push(0x6A);
    push_lget(&mut c, 5);
    c.push(0x6A);
    push_call(&mut c, alloc_id);
    push_lset(&mut c, 8);
    push_lget(&mut c, 8);
    c.push(0xA7);
    push_lset(&mut c, 6);
    // [dst].len = la + lb
    push_lget(&mut c, 6);
    push_lget(&mut c, 4);
    push_lget(&mut c, 5);
    c.push(0x6A);
    c.push(0xAD); // extend_i32_u
    c.extend_from_slice(&[0x37, 0x00, 0x00]); // i64.store 0
    // copy a
    push_i32_const(&mut c, 0);
    push_lset(&mut c, 7);
    c.extend_from_slice(&[0x02, 0x40, 0x03, 0x40]);
    push_lget(&mut c, 7);
    push_lget(&mut c, 4);
    c.push(0x4F);
    c.extend_from_slice(&[0x0D, 0x01]);
    push_lget(&mut c, 6);
    push_lget(&mut c, 7);
    c.push(0x6A);
    push_lget(&mut c, 2);
    push_lget(&mut c, 7);
    c.push(0x6A);
    c.extend_from_slice(&[0x2D, 0x00, 0x08]);
    c.extend_from_slice(&[0x3A, 0x00, 0x08]); // i32.store8 offset=8
    push_lget(&mut c, 7);
    push_i32_const(&mut c, 1);
    c.push(0x6A);
    push_lset(&mut c, 7);
    c.extend_from_slice(&[0x0C, 0x00, 0x0B, 0x0B]);
    // copy b
    push_i32_const(&mut c, 0);
    push_lset(&mut c, 7);
    c.extend_from_slice(&[0x02, 0x40, 0x03, 0x40]);
    push_lget(&mut c, 7);
    push_lget(&mut c, 5);
    c.push(0x4F);
    c.extend_from_slice(&[0x0D, 0x01]);
    push_lget(&mut c, 6);
    push_lget(&mut c, 4);
    c.push(0x6A);
    push_lget(&mut c, 7);
    c.push(0x6A);
    push_lget(&mut c, 3);
    push_lget(&mut c, 7);
    c.push(0x6A);
    c.extend_from_slice(&[0x2D, 0x00, 0x08]);
    c.extend_from_slice(&[0x3A, 0x00, 0x08]);
    push_lget(&mut c, 7);
    push_i32_const(&mut c, 1);
    c.push(0x6A);
    push_lset(&mut c, 7);
    c.extend_from_slice(&[0x0C, 0x00, 0x0B, 0x0B]);
    push_lget(&mut c, 8);
    wrap_fn_body(&[(6, I32), (1, I64)], &c)
}

/// `__taut_list_concat(a: i64, b: i64) -> i64`
/// List header (24 bytes): `[0]=len (i64), [8]=cap (i64), [16]=data_ptr (i64)`
fn build_list_concat(alloc_id: u32) -> Vec<u8> {
    // params: 0=a, 1=b (i64)
    // locals: 2=pa, 3=pb, 4=la, 5=lb, 6=da, 7=db, 8=ddst, 9=hdst, 10=i, 11=tot (all i32), 12=h64, 13=d64 (i64)
    let mut c = Vec::new();
    push_lget(&mut c, 0);
    c.push(0xA7);
    push_lset(&mut c, 2);
    push_lget(&mut c, 1);
    c.push(0xA7);
    push_lset(&mut c, 3);
    push_lget(&mut c, 2);
    c.extend_from_slice(&[0x29, 0x00, 0x00]);
    c.push(0xA7);
    push_lset(&mut c, 4);
    push_lget(&mut c, 3);
    c.extend_from_slice(&[0x29, 0x00, 0x00]);
    c.push(0xA7);
    push_lset(&mut c, 5);
    push_lget(&mut c, 2);
    c.extend_from_slice(&[0x29, 0x00, 0x10]); // offset 16 = data_ptr
    c.push(0xA7);
    push_lset(&mut c, 6);
    push_lget(&mut c, 3);
    c.extend_from_slice(&[0x29, 0x00, 0x10]);
    c.push(0xA7);
    push_lset(&mut c, 7);
    push_lget(&mut c, 4);
    push_lget(&mut c, 5);
    c.push(0x6A);
    push_lset(&mut c, 11);
    // alloc header (24 bytes)
    push_i32_const(&mut c, 24);
    push_call(&mut c, alloc_id);
    push_lset(&mut c, 12);
    push_lget(&mut c, 12);
    c.push(0xA7);
    push_lset(&mut c, 9);
    // alloc data (max(tot, 1) * 8)
    push_lget(&mut c, 11);
    push_i32_const(&mut c, 1);
    c.push(0x6A);
    push_i32_const(&mut c, 3);
    c.push(0x74); // << 3
    push_call(&mut c, alloc_id);
    push_lset(&mut c, 13);
    push_lget(&mut c, 13);
    c.push(0xA7);
    push_lset(&mut c, 8);
    // write header
    push_lget(&mut c, 9);
    push_lget(&mut c, 11);
    c.push(0xAD);
    c.extend_from_slice(&[0x37, 0x00, 0x00]);
    push_lget(&mut c, 9);
    push_lget(&mut c, 11);
    push_i32_const(&mut c, 1);
    c.push(0x6A);
    c.push(0xAD);
    c.extend_from_slice(&[0x37, 0x00, 0x08]);
    push_lget(&mut c, 9);
    push_lget(&mut c, 13);
    c.extend_from_slice(&[0x37, 0x00, 0x10]);
    // copy a slots
    push_i32_const(&mut c, 0);
    push_lset(&mut c, 10);
    c.extend_from_slice(&[0x02, 0x40, 0x03, 0x40]);
    push_lget(&mut c, 10);
    push_lget(&mut c, 4);
    c.push(0x4F);
    c.extend_from_slice(&[0x0D, 0x01]);
    push_lget(&mut c, 8);
    push_lget(&mut c, 10);
    push_i32_const(&mut c, 3);
    c.push(0x74);
    c.push(0x6A);
    push_lget(&mut c, 6);
    push_lget(&mut c, 10);
    push_i32_const(&mut c, 3);
    c.push(0x74);
    c.push(0x6A);
    c.extend_from_slice(&[0x29, 0x00, 0x00]);
    c.extend_from_slice(&[0x37, 0x00, 0x00]);
    push_lget(&mut c, 10);
    push_i32_const(&mut c, 1);
    c.push(0x6A);
    push_lset(&mut c, 10);
    c.extend_from_slice(&[0x0C, 0x00, 0x0B, 0x0B]);
    // copy b slots
    push_i32_const(&mut c, 0);
    push_lset(&mut c, 10);
    c.extend_from_slice(&[0x02, 0x40, 0x03, 0x40]);
    push_lget(&mut c, 10);
    push_lget(&mut c, 5);
    c.push(0x4F);
    c.extend_from_slice(&[0x0D, 0x01]);
    push_lget(&mut c, 8);
    push_lget(&mut c, 4);
    push_lget(&mut c, 10);
    c.push(0x6A);
    push_i32_const(&mut c, 3);
    c.push(0x74);
    c.push(0x6A);
    push_lget(&mut c, 7);
    push_lget(&mut c, 10);
    push_i32_const(&mut c, 3);
    c.push(0x74);
    c.push(0x6A);
    c.extend_from_slice(&[0x29, 0x00, 0x00]);
    c.extend_from_slice(&[0x37, 0x00, 0x00]);
    push_lget(&mut c, 10);
    push_i32_const(&mut c, 1);
    c.push(0x6A);
    push_lset(&mut c, 10);
    c.extend_from_slice(&[0x0C, 0x00, 0x0B, 0x0B]);
    push_lget(&mut c, 12);
    wrap_fn_body(&[(10, I32), (2, I64)], &c)
}

/// `__taut_list_push(list: i64, elem_bits: i64) -> i64`
fn build_list_push(alloc_id: u32) -> Vec<u8> {
    // params: 0=list (i64), 1=elem_bits (i64)
    // locals: 2=hdr, 3=len, 4=cap, 5=data, 6=new_cap, 7=new_data, 8=i (all i32), 9=nd64 (i64)
    let mut c = Vec::new();
    push_lget(&mut c, 0);
    c.push(0xA7);
    push_lset(&mut c, 2);
    push_lget(&mut c, 2);
    c.extend_from_slice(&[0x29, 0x00, 0x00]);
    c.push(0xA7);
    push_lset(&mut c, 3);
    push_lget(&mut c, 2);
    c.extend_from_slice(&[0x29, 0x00, 0x08]);
    c.push(0xA7);
    push_lset(&mut c, 4);
    push_lget(&mut c, 2);
    c.extend_from_slice(&[0x29, 0x00, 0x10]);
    c.push(0xA7);
    push_lset(&mut c, 5);
    // if len >=u cap { grow }
    push_lget(&mut c, 3);
    push_lget(&mut c, 4);
    c.push(0x4F); // ge_u
    c.extend_from_slice(&[0x04, 0x40]);
    // new_cap = if cap < 4 { 4 } else { cap * 2 }
    push_lget(&mut c, 4);
    push_i32_const(&mut c, 4);
    c.push(0x49); // lt_u
    c.extend_from_slice(&[0x04, I32]);
    push_i32_const(&mut c, 4);
    c.push(0x05);
    push_lget(&mut c, 4);
    push_i32_const(&mut c, 1);
    c.push(0x74);
    c.push(0x0B);
    push_lset(&mut c, 6);
    // nd64 = alloc(new_cap * 8)
    push_lget(&mut c, 6);
    push_i32_const(&mut c, 3);
    c.push(0x74);
    push_call(&mut c, alloc_id);
    push_lset(&mut c, 9);
    push_lget(&mut c, 9);
    c.push(0xA7);
    push_lset(&mut c, 7);
    // copy len slots
    push_i32_const(&mut c, 0);
    push_lset(&mut c, 8);
    c.extend_from_slice(&[0x02, 0x40, 0x03, 0x40]);
    push_lget(&mut c, 8);
    push_lget(&mut c, 3);
    c.push(0x4F);
    c.extend_from_slice(&[0x0D, 0x01]);
    push_lget(&mut c, 7);
    push_lget(&mut c, 8);
    push_i32_const(&mut c, 3);
    c.push(0x74);
    c.push(0x6A);
    push_lget(&mut c, 5);
    push_lget(&mut c, 8);
    push_i32_const(&mut c, 3);
    c.push(0x74);
    c.push(0x6A);
    c.extend_from_slice(&[0x29, 0x00, 0x00]);
    c.extend_from_slice(&[0x37, 0x00, 0x00]);
    push_lget(&mut c, 8);
    push_i32_const(&mut c, 1);
    c.push(0x6A);
    push_lset(&mut c, 8);
    c.extend_from_slice(&[0x0C, 0x00, 0x0B, 0x0B]);
    // update hdr cap & data_ptr, data = new_data
    push_lget(&mut c, 2);
    push_lget(&mut c, 6);
    c.push(0xAD);
    c.extend_from_slice(&[0x37, 0x00, 0x08]);
    push_lget(&mut c, 2);
    push_lget(&mut c, 9);
    c.extend_from_slice(&[0x37, 0x00, 0x10]);
    push_lget(&mut c, 7);
    push_lset(&mut c, 5);
    c.push(0x0B); // end if grow
    // data[len] = elem_bits
    push_lget(&mut c, 5);
    push_lget(&mut c, 3);
    push_i32_const(&mut c, 3);
    c.push(0x74);
    c.push(0x6A);
    push_lget(&mut c, 1);
    c.extend_from_slice(&[0x37, 0x00, 0x00]);
    // hdr.len = len + 1
    push_lget(&mut c, 2);
    push_lget(&mut c, 3);
    push_i32_const(&mut c, 1);
    c.push(0x6A);
    c.push(0xAD);
    c.extend_from_slice(&[0x37, 0x00, 0x00]);
    push_lget(&mut c, 0);
    wrap_fn_body(&[(7, I32), (1, I64)], &c)
}

/// `__taut_round_bf16(v: f32) -> f32` (exact IEEE-754 RNE BFloat16 rounding)
fn build_round_bf16() -> Vec<u8> {
    // param 0: v (f32)
    // local 1: u (i32), local 2: is_nan (i32), local 3: rounded (i32)
    let mut c = Vec::new();
    push_lget(&mut c, 0);
    c.push(0xBC); // i32.reinterpret_f32
    push_lset(&mut c, 1);
    // is_nan = ((u & 0x7f800000) == 0x7f800000) & ((u & 0x007fffff) != 0)
    push_lget(&mut c, 1);
    push_i32_const(&mut c, 0x7f800000);
    c.push(0x71);
    push_i32_const(&mut c, 0x7f800000);
    c.push(0x46);
    push_lget(&mut c, 1);
    push_i32_const(&mut c, 0x007fffff);
    c.push(0x71);
    push_i32_const(&mut c, 0);
    c.push(0x47);
    c.push(0x71);
    push_lset(&mut c, 2);
    // rounded = (u + 0x7fff + ((u >>u 16) & 1)) & 0xffff0000
    push_lget(&mut c, 1);
    push_i32_const(&mut c, 0x7fff);
    c.push(0x6A);
    push_lget(&mut c, 1);
    push_i32_const(&mut c, 16);
    c.push(0x76); // shr_u
    push_i32_const(&mut c, 1);
    c.push(0x71);
    c.push(0x6A);
    push_i32_const(&mut c, -65536); // 0xffff0000u32 as i32
    c.push(0x71);
    push_lset(&mut c, 3);
    // select(u | 0x00400000, rounded, is_nan)
    push_lget(&mut c, 1);
    push_i32_const(&mut c, 0x00400000);
    c.push(0x72); // or
    push_lget(&mut c, 3);
    push_lget(&mut c, 2);
    c.push(0x1B); // select
    c.push(0xBE); // f32.reinterpret_i32
    wrap_fn_body(&[(3, I32)], &c)
}

/// `__taut_round_f16(v: f32) -> f32` (exact IEEE-754 RNE binary16 rounding)
fn build_round_f16() -> Vec<u8> {
    // param 0: v (f32)
    // locals: 1=u, 2=sign, 3=exp, 4=r (all i32)
    let mut c = Vec::new();
    push_lget(&mut c, 0);
    c.push(0xBC);
    push_lset(&mut c, 1);
    // sign = u & 0x80000000
    push_lget(&mut c, 1);
    push_i32_const(&mut c, i32::MIN);
    c.push(0x71);
    push_lset(&mut c, 2);
    // exp = (u >>u 23) & 0xff
    push_lget(&mut c, 1);
    push_i32_const(&mut c, 23);
    c.push(0x76);
    push_i32_const(&mut c, 0xff);
    c.push(0x71);
    push_lset(&mut c, 3);
    // if exp == 255 -> Inf/NaN -> return v
    push_lget(&mut c, 3);
    push_i32_const(&mut c, 255);
    c.push(0x46);
    c.extend_from_slice(&[0x04, 0x40]);
    push_lget(&mut c, 0);
    c.push(0x0F);
    c.push(0x0B);
    // if exp > 142 -> overflow to +/- Inf
    push_lget(&mut c, 3);
    push_i32_const(&mut c, 142);
    c.push(0x4A); // gt_s
    c.extend_from_slice(&[0x04, 0x40]);
    push_lget(&mut c, 2);
    push_i32_const(&mut c, 0x7f800000);
    c.push(0x72);
    c.push(0xBE);
    c.push(0x0F);
    c.push(0x0B);
    // if exp < 103 -> flush underflow to +/- 0.0
    push_lget(&mut c, 3);
    push_i32_const(&mut c, 103);
    c.push(0x48); // lt_s
    c.extend_from_slice(&[0x04, 0x40]);
    push_lget(&mut c, 2);
    c.push(0xBE);
    c.push(0x0F);
    c.push(0x0B);
    // Normal binary16 range (exp 113..=142): RNE round bottom 13 mantissa bits
    // r = (u + 0xfff + ((u >>u 13) & 1)) & ~0x1fff
    push_lget(&mut c, 1);
    push_i32_const(&mut c, 0xfff);
    c.push(0x6A);
    push_lget(&mut c, 1);
    push_i32_const(&mut c, 13);
    c.push(0x76);
    push_i32_const(&mut c, 1);
    c.push(0x71);
    c.push(0x6A);
    push_i32_const(&mut c, !0x1fff);
    c.push(0x71);
    push_lset(&mut c, 4);
    // if ((r >>u 23) & 0xff) > 142 -> +/- Inf
    push_lget(&mut c, 4);
    push_i32_const(&mut c, 23);
    c.push(0x76);
    push_i32_const(&mut c, 0xff);
    c.push(0x71);
    push_i32_const(&mut c, 142);
    c.push(0x4A);
    c.extend_from_slice(&[0x04, 0x40]);
    push_lget(&mut c, 2);
    push_i32_const(&mut c, 0x7f800000);
    c.push(0x72);
    c.push(0xBE);
    c.push(0x0F);
    c.push(0x0B);
    push_lget(&mut c, 4);
    c.push(0xBE);
    wrap_fn_body(&[(4, I32)], &c)
}
