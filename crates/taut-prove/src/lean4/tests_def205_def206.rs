//! Live Lean 4 regression tests for:
//! - `DEF-205`: `UnfoldPlan` structural closure ensuring every `synth.rs` proof pattern
//!   unfolds transitive pure helpers (`dsimp only [wrapper, helper, ...]`) across
//!   Patterns 1, 1b, 2 (shr/hi/lo), 2b (N-field bitpack + branching + 2-hop), and 2c (sext).
//! - `DEF-206`: Lean 4 sort-preservation matrix across `Bytes`, `BytesSlice`, `ByteStr`,
//!   `Span[UInt8]`, `List[UInt8]`, `List[Int]`, `UInt8..UInt64`, `Int8..Int64`, and `Bool`
//!   under indexing, `.get`/`.push`, `.as`/`.wrapping_as`, bitwise ops, and early-return normalization.

use super::*;

#[test]
fn def205_transitive_helper_unfold_all_synth_patterns_machine_check() {
    let src = r#"
pub alias RvReg = Int where 0 <= self && self <= 31
pub alias RvImm12 = Int where -2048 <= self && self <= 2047
pub alias U8Val = Int where 0 <= self && self <= 255

// --- Pattern 1: bitmask range bounds (`tautBand_mask_bounds`) ---
pure fn mask7_inner(x Int) Int {
    x & 127
}

pub pure fn mask7_wrap(x Int) Int
    ensures 0 <= result && result <= 127
{
    mask7_inner(x)
}

pub pure fn mask7_branch_wrap(flag Bool, a Int, b Int) Int
    ensures 0 <= result && result <= 127
{
    if flag { mask7_inner(a) } else { mask7_inner(b) }
}

// --- Pattern 1b: 2-field shifted bitpack bounds (`tautBor_shl_mask_bounds`) ---
pure fn pack1b_inner(hi Int, lo Int) Int {
    ((hi & 15) << 4) | (lo & 15)
}

pub pure fn pack1b_wrap(hi Int, lo Int) Int
    ensures 0 <= result && result <= 255
{
    pack1b_inner(hi, lo)
}

// --- Pattern 2: 2-field pack inverse (`tautPack_shr_hi_lo`, `tautPack_hi_lo.{1,2}`) ---
pure fn pack_pair_inner(hi U8Val, lo U8Val) Int {
    (hi << 8) | lo
}

pub pure fn pack_pair_wrap(hi U8Val, lo U8Val) Int
    ensures (result >> 8) == hi
    ensures ((result >> 8) & 255) == hi
    ensures (result & 255) == lo
{
    pack_pair_inner(hi, lo)
}

// --- Pattern 2b: Universal N-field `pack_bits` (straight-line, `let`, `if/else`, 2-hop) ---
pub pure fn enc_r(
    funct7 Int where 0 <= self && self <= 127,
    rs2 RvReg,
    rs1 RvReg,
    funct3 Int where 0 <= self && self <= 7,
    rd RvReg,
    opcode Int where 0 <= self && self <= 127
) UInt32
    ensures (((result.as!(Int)) >> 25) & 127) == funct7
    ensures (((result.as!(Int)) >> 20) & 31) == rs2
    ensures (((result.as!(Int)) >> 15) & 31) == rs1
    ensures (((result.as!(Int)) >> 12) & 7) == funct3
    ensures (((result.as!(Int)) >> 7) & 31) == rd
    ensures ((result.as!(Int)) & 127) == opcode
{
    pack_bits[UInt32](
        31..25: funct7,
        24..20: rs2,
        19..15: rs1,
        14..12: funct3,
        11..7: rd,
        6..0: opcode,
    )
}

pub pure fn rv_add(rd RvReg, rs1 RvReg, rs2 RvReg) UInt32
    ensures ((result.as!(Int)) & 127) == 51
{
    enc_r(0, rs2, rs1, 0, rd, 51)
}

pub pure fn rv_add_alias(rd RvReg, rs1 RvReg, rs2 RvReg) UInt32
    ensures ((result.as!(Int)) & 127) == 51
{
    rv_add(rd, rs1, rs2)
}

pub pure fn enc_s(
    imm12 RvImm12,
    rs2 RvReg,
    rs1 RvReg,
    funct3 Int where 0 <= self && self <= 7,
    opcode Int where 0 <= self && self <= 127
) UInt32
    ensures ((result.as!(Int)) & 127) == opcode
{
    let u = imm12 & 4095
    pack_bits[UInt32](
        31..25: (u >> 5) & 127,
        24..20: rs2,
        19..15: rs1,
        14..12: funct3,
        11..7: u & 31,
        6..0: opcode,
    )
}

pub pure fn rv_sw(rs2 RvReg, rs1 RvReg, off RvImm12) UInt32
    ensures ((result.as!(Int)) & 127) == 35
{
    enc_s(off, rs2, rs1, 2, 35)
}

pure fn enc_fp_inner(is_f64 Bool, rd RvReg, rn RvReg, rm RvReg) UInt32 {
    let base = if is_f64 { 509618176 } else { 505423872 }
    (base | (rm << 16) | (rn << 5) | rd).as!(UInt32)
}

pub pure fn rv_fp_wrap(is_f64 Bool, rd RvReg, rn RvReg, rm RvReg) UInt32
    ensures (((result.as!(Int)) >> 16) & 31) == rm
    ensures ((result.as!(Int)) & 31) == rd
{
    enc_fp_inner(is_f64, rd, rn, rm)
}

// --- Pattern 2c: Signed arithmetic sign-extension roundtrip (`taut_sext_roundtrip`) ---
pure fn sext12_inner(imm12 RvImm12) Int {
    (imm12 << 52) >> 52
}

pub pure fn sext12_wrap(imm12 RvImm12) Int
    ensures result == imm12
{
    sext12_inner(imm12)
}
"#;

    let prog = taut_syntax::parse(src).expect("parse DEF-205 pattern-complete suite");
    let tmp = std::env::temp_dir().join(format!(
        "taut_lean4_def205_transitive_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let manifest = write_lean4_export_dir(&tmp, &prog, "Def205TransitiveSpec").expect("export");
    let spec = fs::read_to_string(tmp.join(&manifest.spec_file)).unwrap();

    // Every single wrapper pattern MUST emit combined transitive unfolding:
    for expected in [
        "dsimp only [mask7_wrap, mask7_inner]",
        "dsimp only [mask7_branch_wrap, mask7_inner]",
        "dsimp only [pack1b_wrap, pack1b_inner]",
        "dsimp only [pack_pair_wrap, pack_pair_inner]",
        "dsimp only [rv_add, enc_r]",
        "dsimp only [rv_add_alias, rv_add, enc_r]",
        "dsimp only [rv_sw, enc_s]",
        "dsimp only [rv_fp_wrap, enc_fp_inner]",
        "dsimp only [sext12_wrap, sext12_inner]",
    ] {
        assert!(
            spec.contains(expected),
            "DEF-205: missing combined transitive unfold `{}` in exported Lean 4 spec:\n{}",
            expected,
            spec
        );
    }

    assert!(
        contains_unsound_lean_token(&spec).is_none(),
        "DEF-205: expected 0 sorry/admit/axiom in transitive wrapper spec:\n{}",
        spec
    );

    // 18 obligations total:
    // mask7_wrap(1) + mask7_branch_wrap(1) + pack1b_wrap(1) + pack_pair_wrap(3) +
    // enc_r(6) + rv_add(1) + rv_add_alias(1) + enc_s(1) + rv_sw(1) + rv_fp_wrap(2) + sext12_wrap(1) = 19
    assert_eq!(manifest.obligations.len(), 19);

    let rep = verify_lean4_certificates_dir(&tmp).expect("verify lean4 DEF-205");
    assert!(
        rep.ok && rep.verified == manifest.obligations.len(),
        "DEF-205: live Lean 4 kernel verification failed: {:?}",
        rep.failed
    );
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn def206_lean4_sort_preservation_matrix_machine_check() {
    let src = r#"
pub type PacketBytes = Bytes

pub record Packet {
    payload Bytes
    tag     UInt8
}

// 1. `Bytes` indexing + `.as(Int)` / `.as(UInt64)` + bitwise + early-return (`libkova_ffi.taut`)
pure fn read_u32_le_bytes(buf Bytes, off Int) Int {
    let n = len(buf)
    if off < 0 || off > 1000000000 || off + 4 > n { return 0 }
    let b0 = buf[off].as(Int)
    let b1 = buf[off + 1].as(Int)
    let b2 = buf[off + 2].as(Int)
    let b3 = buf[off + 3].as(Int)
    b0 | (b1 << 8) | (b2 << 16) | (b3 << 24)
}

pure fn read_i64_le_bytes(buf Bytes, off Int) Int {
    let n = len(buf)
    if off < 0 || off > 1000000000 || off + 8 > n { return 0 }
    let b0 = buf[off].as(UInt64)
    let b1 = buf[off + 1].as(UInt64)
    let b2 = buf[off + 2].as(UInt64)
    let b3 = buf[off + 3].as(UInt64)
    let lo = b0 | (b1 << 8u64) | (b2 << 16u64) | (b3 << 24u64)
    (lo >> 1u64).as(Int)
}

// 2. `Bytes` bare index, `.get()`, `.push()`, `.wrapping_as()`, `BytesSlice`, nominal alias,
//    record field, fn return, and `ByteStr` literal
pure fn bytes_bare_and_methods(buf Bytes, slice BytesSlice, pkt Packet, pb PacketBytes, off Int) Int {
    if off < 0 { return 0 }
    let a = buf[off]
    let b = buf.get(off).as(Int)
    let c = slice[off].as(Int)
    let d = pkt.payload[off].as(Int)
    let e = pb[off].as(Int)
    let w = buf[off].wrapping_as(Int8)
    let hex = b"0123456789abcdef"
    let h = hex[off & 15].as(Int)
    a | b | c | d | e | w | h
}

pure fn echo_bytes(b Bytes) Bytes {
    b
}

pure fn bytes_from_fn_and_push(buf Bytes, off Int, v UInt8) Int {
    let b2 = echo_bytes(buf)
    let b3 = b2.push(v)
    let direct = echo_bytes(buf)[off].as(Int)
    let written = bytes_write_u16_le(buf, off, 42)[off].as(Int)
    direct | written | b3[off].as(Int)
}

// 3. `Span[UInt8]` and `List[UInt8]` and `List[Int]` (including negative literal preservation)
pure fn read_span_u8(sp Span[UInt8], off Int) Int {
    if off < 0 || off + 2 > len(sp) { return 0 }
    let b0 = sp[off].as(Int)
    let b1 = sp[off + 1].as(Int)
    b0 | (b1 << 8)
}

pure fn read_list_u8(xs List[UInt8], off Int) Int {
    if off < 0 || off + 2 > len(xs) { return 0 }
    let b0 = xs[off].as(Int)
    let b1 = xs[off + 1].as(Int)
    b0 | (b1 << 8)
}

pub pure fn neg_list_int_not_hijacked() Int {
    let xs = [-1, 2, 3]
    xs[0]
}

// 4. All 8 fixed-width integer types (`UInt8..UInt64`, `Int8..Int64`) × cast + bitwise + early return
pure fn fixed_width_sort_matrix(
    u8v UInt8,
    u16v UInt16,
    u32v UInt32,
    u64v UInt64,
    i8v Int8,
    i16v Int16,
    i32v Int32,
    i64v Int64,
    flag Bool
) Int {
    if !flag { return 0 }
    let s1 = (u8v.as(Int) | (u16v.as(Int) << 8)) + (u32v >> 1u32).as(Int) + (u64v >> 1u64).as(Int)
    let s2 = i8v.as(Int) + i16v.as(Int) + i32v.as(Int) + i64v.as(Int)
    let b_int = flag.as(Int)
    let round_bool = (b_int.as(Bool)).as(Int)
    s1 + s2 + b_int + round_bool
}

pub pure fn bool_cast_roundtrip(flag Bool) Int
    ensures result == (if flag { 1 } else { 0 })
{
    flag.as(Int)
}
"#;

    let prog = taut_syntax::parse(src).expect("parse DEF-206 sort-preservation matrix");
    let tmp = std::env::temp_dir().join(format!(
        "taut_lean4_def206_sort_matrix_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let manifest = write_lean4_export_dir(&tmp, &prog, "Def206SortMatrixSpec").expect("export");
    let spec = fs::read_to_string(tmp.join(&manifest.spec_file)).unwrap();

    // Structural checks: all helper defs were exported with Int-lifted Bytes indexing & typed ByteStr
    for expected in [
        "def read_u32_le_bytes",
        "def read_i64_le_bytes",
        "def bytes_bare_and_methods",
        "def bytes_from_fn_and_push",
        "def read_span_u8",
        "def read_list_u8",
        "def neg_list_int_not_hijacked",
        "let xs := [(-1), 2, 3]; (tautIdx xs 0)",
        "def fixed_width_sort_matrix",
        "(Int.ofNat ((tautIdx buf off)).toNat)",
        ": Bytes)",
    ] {
        assert!(
            spec.contains(expected),
            "DEF-206: expected `{}` in exported Lean 4 spec:\n{}",
            expected,
            spec
        );
    }

    assert!(
        contains_unsound_lean_token(&spec).is_none(),
        "DEF-206: expected 0 sorry/admit/axiom in sort-preservation matrix:\n{}",
        spec
    );

    let rep = verify_lean4_certificates_dir(&tmp).expect("verify lean4 DEF-206");
    assert!(
        rep.ok && rep.verified == manifest.obligations.len(),
        "DEF-206: live Lean 4 sort-preservation matrix failed: {:?}",
        rep.failed
    );
    // Also verify concrete evaluation of `neg_list_int_not_hijacked = -1` inside the live Lean 4
    // kernel so `[-1, 2, 3]` is provably `List Int` (never hijacked to `List UInt8`).
    let check_neg = format!(
        "{}\ntheorem def206_check_neg_list : Def206SortMatrixSpec.neg_list_int_not_hijacked = -1 := by decide\n",
        spec
    );
    if resolve_lean_binary_and_version(None).is_some() {
        let chk = check_lean4_source_oneshot(&check_neg, None, None, None)
            .expect("invoke live Lean 4 oneshot");
        assert!(
            chk.ok,
            "DEF-206: live Lean 4 kernel check for `neg_list_int_not_hijacked = -1` failed: {} {}",
            chk.stdout,
            chk.stderr
        );
    }
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn def223_loop_vc_exporter_skips_extern_and_mutptr_fail_closed_with_live_lean4() {
    let src = r#"
extern "C" fn raw_ecall(op UInt64, addr UInt64, len UInt64) UInt64

// 1. Imperative `while` loop calling `extern "C"` inside `unsafe { ... }` (Keel `ksh.taut` shape).
pub fn write_chunks_extern(addr UInt64, total UInt64) UInt64 {
    var rem UInt64 = total
    var steps Int = 0
    while rem > 0u64 && steps < 16
        invariant steps >= 0 && steps <= 16
        decreases 16 - steps
    {
        steps = steps + 1
        let rc = unsafe { raw_ecall(1u64, addr, rem) }
        if rc == 0u64 {
            rem = 0u64
        } else {
            return rc
        }
    }
    rem
}

// 2. Imperative `while` loop branching on `unsafe { MutPtr.of(...) }` in pre-loop & body.
pub fn poll_mutptr_in_loop(limit Int) Int
    requires limit >= 0
{
    var buf [UInt8; 8] = [0u8; 8]
    let base_addr = unsafe { MutPtr.of(buf).as(UInt64) }
    var i Int = 0
    while i < limit
        invariant i >= 0 && i <= limit
        decreases limit - i
    {
        let p_addr = unsafe { MutPtr.of(buf).as(UInt64) }
        if p_addr == base_addr {
            i = i + 1
        } else {
            return -1
        }
    }
    i
}

// 3. Imperative `while` loop with `MutPtr.of` in post-loop return.
pub fn post_loop_mutptr_tail(n Int) UInt64
    requires n >= 0
{
    var buf [UInt8; 8] = [0u8; 8]
    var i Int = 0
    while i < n
        invariant i >= 0 && i <= n
        decreases n - i
    {
        i = i + 1
    }
    unsafe { MutPtr.of(buf).as(UInt64) }
}

// 4. Positive control: pure verified `while` loop in the same module MUST still emit & pass 0-sorry!
pub fn pure_count_loop(n Int) Int
    requires n >= 0
    ensures result == n
{
    var i Int = 0
    while i < n
        invariant i >= 0 && i <= n
        decreases n - i
    {
        i = i + 1
    }
    i
}
"#;

    let prog = taut_syntax::parse(src).expect("parse DEF-223 regression");
    let tmp = std::env::temp_dir().join(format!(
        "taut_lean4_def223_loop_ffi_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let manifest = write_lean4_export_dir(&tmp, &prog, "Def223LoopFfiSpec").expect("export");
    let spec = fs::read_to_string(tmp.join(&manifest.spec_file)).unwrap();

    // Never emit undeclared `MutPtr.of` or `raw_ecall` in any Lean theorem!
    assert!(
        !spec.contains("MutPtr.of") && !spec.contains("raw_ecall"),
        "DEF-223: exported Lean 4 spec MUST NOT reference undeclared `MutPtr.of` or `raw_ecall`:\n{}",
        spec
    );
    assert!(
        spec.contains("skipped fail-closed"),
        "DEF-223: skipped imperative loops should document fail-closed skip comment:\n{}",
        spec
    );
    // Pure positive control MUST still export all 3 Hoare VCs (init, pres, exit ensures).
    assert!(
        spec.contains("taut_obl_pure_count_loop_loop0_init")
            && spec.contains("taut_obl_pure_count_loop_loop0_pres")
            && spec.contains("taut_obl_pure_count_loop_ensures_0"),
        "DEF-223: pure loop positive control must still export all 3 VCs:\n{}",
        spec
    );
    assert!(
        contains_unsound_lean_token(&spec).is_none(),
        "DEF-223: expected 0 sorry/admit/axiom in exported spec:\n{}",
        spec
    );

    // Live Lean 4 kernel check (0 errors, 0 sorry)!
    let rep = verify_lean4_certificates_dir(&tmp).expect("verify lean4 DEF-223");
    assert!(
        rep.ok && rep.verified == manifest.obligations.len() && rep.verified >= 3,
        "DEF-223: live Lean 4 kernel verification failed (verified={}/{}): {:?}",
        rep.verified,
        manifest.obligations.len(),
        rep.failed
    );
    let _ = fs::remove_dir_all(&tmp);
}
