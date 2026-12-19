//! Unit & Fault-Injection Tests for MIR <-> Kova KIR `QF_BV` / `QF_FPBV` / `QF_ABV` TV.

use super::*;
use crate::{KirEmitOptions, emit_kir_from_mir, prepare_ssa_mir_for_kova};

fn emit_sample_kir(src: &str) -> (MirProgram, String) {
    let prog = taut_syntax::parse(src).expect("parse");
    let report = taut_verify::check_program(&prog);
    assert!(report.ok, "verify failed: {:?}", report.diagnostics);
    let mir = prepare_ssa_mir_for_kova(&prog, &report).expect("mir");
    let out = emit_kir_from_mir(
        &mir,
        &KirEmitOptions {
            module_name: "kir_tv_test".into(),
            checked_overflow: false,
            ..KirEmitOptions::default()
        },
    )
    .expect("emit kir");
    (mir, out.kir_text)
}

#[test]
fn kova_kir_tv_proves_u64_float_nan_casts_and_unbounded_loops_and_catches_faults() {
    let src = r#"
fn u64_ops(a UInt64, b UInt64) UInt64 {
    let hi = a >> 32
    if hi < b { hi.wrapping_add(b) } else { a.wrapping_mul(b) }
}
fn float_ne_nan(x Float, y Float) Bool {
    x != y
}
fn float_to_u64(x Float) UInt64 {
    x.as!(UInt64)
}
fn narrow_casts(x Int) Int {
    let a = (x.as!(Int8)).as!(Int)
    let b = (x.as!(UInt16)).as!(Int)
    a + b
}
fn sum_unbounded(n Int) Int {
    var i = 0
    var acc = 0
    while i < n {
        acc = acc.wrapping_add(i)
        i = i.wrapping_add(1)
    }
    acc
}
"#;
    let (mir, kir_text) = emit_sample_kir(src);
    let rep = validate_mir_to_kir(&mir, &kir_text).expect("validate_mir_to_kir");
    assert!(
        rep.ok && rep.proved == 5 && rep.failed == 0,
        "expected all 5 functions ProvedEquivalent, got: {:?}",
        rep
    );

    // Fault injection 1: corrupt `lshr.i64` -> `ashr.i64` on `u64_ops`
    let bad_shr = kir_text.replacen("lshr.i64", "ashr.i64", 1);
    assert_ne!(bad_shr, kir_text, "expected lshr.i64 in u64_ops KIR");
    let rep_shr = validate_mir_to_kir(&mir, &bad_shr).expect("tv");
    assert!(!rep_shr.ok && rep_shr.failed >= 1, "must catch ashr on UInt64: {:?}", rep_shr);

    // Fault injection 2: corrupt `icmp.ult.i1` -> `icmp.slt.i1` on `u64_ops`
    let bad_ult = kir_text.replacen("icmp.ult.i1", "icmp.slt.i1", 1);
    assert_ne!(bad_ult, kir_text, "expected icmp.ult.i1 in u64_ops KIR");
    let rep_ult = validate_mir_to_kir(&mir, &bad_ult).expect("tv");
    assert!(!rep_ult.ok && rep_ult.failed >= 1, "must catch slt on UInt64: {:?}", rep_ult);

    // Fault injection 3: corrupt `fcmp.oeq.i1` + `xor 1` -> `fcmp.one.i1` (NaN bug!)
    let bad_nan = if kir_text.contains("fcmp.une.i1") {
        kir_text.replacen("fcmp.une.i1", "fcmp.one.i1", 1)
    } else {
        kir_text.replacen("fcmp.oeq.i1", "fcmp.one.i1", 1)
    };
    assert_ne!(bad_nan, kir_text, "expected float cmp in KIR");
    let rep_nan = validate_mir_to_kir(&mir, &bad_nan).expect("tv");
    assert!(!rep_nan.ok && rep_nan.failed >= 1, "must catch NaN fcmp.one mismatch: {:?}", rep_nan);

    // Fault injection 4: corrupt `fptoui.i64` / `@kova_taut_f64_to_u64` -> signed `fptosi`
    let bad_fp = if kir_text.contains("fptoui.i64") {
        kir_text.replace("fptoui.i64", "fptosi.i64")
    } else {
        kir_text.replace("kova_taut_f64_to_u64", "kova_taut_f64_to_i64")
    };
    assert_ne!(bad_fp, kir_text, "expected fptoui/kova_taut_f64_to_u64 in KIR");
    let rep_fp = validate_mir_to_kir(&mir, &bad_fp).expect("tv");
    assert!(!rep_fp.ok && rep_fp.failed >= 1, "must catch fptosi for UInt64: {:?}", rep_fp);

    // Fault injection 5: corrupt `add.wrap.i64` -> `sub.wrap.i64` inside unbounded loop `sum_unbounded`
    let loop_pos = kir_text.find("fn @taut_fn_sum_unbounded").expect("sum_unbounded");
    let mut bad_loop = kir_text[..loop_pos].to_string();
    bad_loop.push_str(&kir_text[loop_pos..].replacen("add.wrap.i64", "sub.wrap.i64", 1));
    assert_ne!(bad_loop, kir_text, "expected add.wrap.i64 in sum_unbounded");
    let rep_loop = validate_mir_to_kir(&mir, &bad_loop).expect("tv");
    assert!(
        !rep_loop.ok && rep_loop.failed >= 1,
        "must catch corrupted arithmetic inside unbounded loop: {:?}",
        rep_loop
    );
}

#[test]
fn kova_kir_tv_narrow_integer_ops_and_casts_positive_and_fault_injection() {
    let src = r#"
fn narrow_i8_u8(a Int8, b UInt8) Int {
    let w1 = a.wrapping_add(10i8).as!(Int)
    let w2 = b.wrapping_add(200u8).as!(Int)
    let n1 = (~b).as!(Int)
    w1 + w2 + n1
}
fn narrow_i16_u16_widen_narrow(x Int, y Int16, z UInt16) Int {
    let s16 = (x.as!(Int16)).as!(Int)
    let u16v = (x.as!(UInt16)).as!(Int)
    let sh = (z << 3u16).as!(Int)
    let w = y.wrapping_sub(5i16).as!(Int)
    s16 + u16v + sh + w
}
fn narrow_i32_u32_ops(a Int32, b UInt32) Int {
    let m = a.wrapping_mul(3i32).as!(Int)
    let s = (b >> 4u32).as!(Int)
    let n = (b.wrapping_add(7u32)).as!(Int)
    let c = ((m + n).as!(Int32)).as!(Int)
    c + s
}
"#;
    let (mir, kir_text) = emit_sample_kir(src);
    let rep = validate_mir_to_kir(&mir, &kir_text).expect("validate narrow integer ops");
    assert!(
        rep.ok && rep.proved == 3 && rep.failed == 0,
        "expected all 3 narrow integer functions ProvedEquivalent, got: {:?}\nKIR:\n{}",
        rep,
        kir_text
    );

    // Fault 1: swap `sext.i64` -> `zext.i64` on `Int8` signed narrowing/wrapping
    let p1 = kir_text.find("fn @taut_fn_narrow_i8_u8").expect("narrow_i8_u8");
    let mut bad_sext = kir_text[..p1].to_string();
    bad_sext.push_str(&kir_text[p1..].replacen("sext.i64", "zext.i64", 1));
    assert_ne!(bad_sext, kir_text, "expected sext.i64 in narrow_i8_u8");
    let rep1 = validate_mir_to_kir(&mir, &bad_sext).expect("tv bad sext");
    assert!(
        !rep1.ok && rep1.failed >= 1,
        "TV MUST catch sext->zext bug on Int8: {:?}",
        rep1
    );

    // Fault 2: swap `zext.i64` -> `sext.i64` on `UInt8` unsigned wrap/bitnot
    let mut bad_zext = kir_text[..p1].to_string();
    bad_zext.push_str(&kir_text[p1..].replacen("zext.i64", "sext.i64", 1));
    assert_ne!(bad_zext, kir_text, "expected zext.i64 in narrow_i8_u8");
    let rep2 = validate_mir_to_kir(&mir, &bad_zext).expect("tv bad zext");
    assert!(
        !rep2.ok && rep2.failed >= 1,
        "TV MUST catch zext->sext bug on UInt8: {:?}",
        rep2
    );

    // Fault 3: corrupt `trunc.i16` -> `trunc.i8` in `narrow_i16_u16_widen_narrow`
    let p2 = kir_text
        .find("fn @taut_fn_narrow_i16_u16_widen_narrow")
        .expect("narrow_i16_u16_widen_narrow");
    let mut bad_trunc = kir_text[..p2].to_string();
    bad_trunc.push_str(&kir_text[p2..].replacen("trunc.i16", "trunc.i8", 1));
    assert_ne!(bad_trunc, kir_text, "expected trunc.i16 in narrow_i16_u16_widen_narrow");
    let rep3 = validate_mir_to_kir(&mir, &bad_trunc).expect("tv bad trunc16");
    assert!(
        !rep3.ok && rep3.failed >= 1,
        "TV MUST catch trunc.i16->trunc.i8 bug: {:?}",
        rep3
    );

    // Fault 4: corrupt `trunc.i32` -> `trunc.i16` in `narrow_i32_u32_ops`
    let p3 = kir_text
        .find("fn @taut_fn_narrow_i32_u32_ops")
        .expect("narrow_i32_u32_ops");
    let mut bad_t32 = kir_text[..p3].to_string();
    bad_t32.push_str(&kir_text[p3..].replacen("trunc.i32", "trunc.i16", 1));
    assert_ne!(bad_t32, kir_text, "expected trunc.i32 in narrow_i32_u32_ops");
    let rep4 = validate_mir_to_kir(&mir, &bad_t32).expect("tv bad trunc32");
    assert!(
        !rep4.ok && rep4.failed >= 1,
        "TV MUST catch trunc.i32->trunc.i16 bug: {:?}",
        rep4
    );
}

#[test]
fn kova_kir_tv_float_bitcasts_and_const_f64_positive_and_fault_injection() {
    let src = r#"
fn f64_bitcast_roundtrip(x Float) Float {
    let bits = f64_to_bits(x)
    let flipped = bits ^ 1
    f64_from_bits(flipped)
}
fn f32_bitcast_to_u32(x Float) Int {
    f32_to_bits(x.as!(Float32)).as!(Int)
}
fn f32_from_bits_and_scale(b Int) Float {
    let v = f32_from_bits(b.as!(UInt32)).as(Float)
    (v + 1.5) * 2.0
}
"#;
    let (mir, kir_text) = emit_sample_kir(src);
    assert!(
        kir_text.contains("bitcast.i64 ")
            && kir_text.contains("bitcast.f64 ")
            && kir_text.contains("bitcast.i32 ")
            && kir_text.contains("bitcast.f32 "),
        "expected all 4 float bitcast forms in KIR:\n{}",
        kir_text
    );
    let rep = validate_mir_to_kir(&mir, &kir_text).expect("validate float bitcasts");
    assert!(
        rep.ok && rep.proved == 3 && rep.failed == 0,
        "expected all 3 float bitcast functions ProvedEquivalent, got: {:?}\nKIR:\n{}",
        rep,
        kir_text
    );

    // Fault 1: corrupt `zext.i64` -> `sext.i64` after `bitcast.i32` in `f32_bitcast_to_u32`
    let p_f32 = kir_text
        .find("fn @taut_fn_f32_bitcast_to_u32")
        .expect("f32_bitcast_to_u32");
    let mut bad_f32_ext = kir_text[..p_f32].to_string();
    bad_f32_ext.push_str(&kir_text[p_f32..].replacen("zext.i64", "sext.i64", 1));
    assert_ne!(bad_f32_ext, kir_text, "expected zext.i64 in f32_bitcast_to_u32");
    let rep1 = validate_mir_to_kir(&mir, &bad_f32_ext).expect("tv bad f32 ext");
    assert!(
        !rep1.ok && rep1.failed >= 1,
        "TV MUST catch sext instead of zext on f32_to_bits: {:?}",
        rep1
    );

    // Fault 2: corrupt `xor.i64` -> `or.i64` after `bitcast.i64` in `f64_bitcast_roundtrip`
    let bad_f64_bc = kir_text.replacen("xor.i64", "or.i64", 1);
    assert_ne!(bad_f64_bc, kir_text, "expected xor.i64 in f64_bitcast_roundtrip");
    let rep2 = validate_mir_to_kir(&mir, &bad_f64_bc).expect("tv bad f64 bitcast");
    assert!(
        !rep2.ok && rep2.failed >= 1,
        "TV MUST catch bitcast.i64 bit manipulation bug: {:?}",
        rep2
    );

    // Fault 3: corrupt `const.f64` raw bits in `f32_from_bits_and_scale`
    let p_scale = kir_text
        .find("fn @taut_fn_f32_from_bits_and_scale")
        .expect("f32_from_bits_and_scale");
    let mut bad_const = kir_text[..p_scale].to_string();
    bad_const.push_str(&kir_text[p_scale..].replacen("4611686018427387904", "4613937818241073152", 1));
    assert_ne!(bad_const, kir_text, "expected const.f64 2.0 bits in KIR");
    let rep3 = validate_mir_to_kir(&mir, &bad_const).expect("tv bad const.f64");
    assert!(
        !rep3.ok && rep3.failed >= 1,
        "TV MUST catch corrupted const.f64 raw bits: {:?}",
        rep3
    );
}

#[test]
fn kova_kir_tv_bytes_read_le_align1_microkernels_positive_and_fault_injection() {
    let src = r#"
fn read_all_le(b Bytes, off Int) Int {
    let a = b.read_u16_le(off).as!(Int)
    let c = b.read_u32_le(off).as!(Int)
    let d = b.read_u64_le(off).as!(Int)
    a + c + d
}
"#;
    let (mir, kir_text) = emit_sample_kir(src);
    assert!(
        kir_text.contains("fn @__kova_mk_bytes_read_u16_le(")
            && kir_text.contains("fn @__kova_mk_bytes_read_u32_le(")
            && kir_text.contains("fn @__kova_mk_bytes_read_u64_le("),
        "expected all 3 Bytes.read_u*_le microkernels in KIR:\n{}",
        kir_text
    );
    let rep = validate_mir_to_kir(&mir, &kir_text).expect("validate bytes read_le microkernels");
    assert!(
        rep.ok && rep.proved >= 3 && rep.failed == 0,
        "expected all 3 Bytes.read_u*_le microkernels ProvedEquivalent, got: {:?}",
        rep
    );
    for mk in [
        "__kova_mk_bytes_read_u16_le",
        "__kova_mk_bytes_read_u32_le",
        "__kova_mk_bytes_read_u64_le",
    ] {
        assert!(
            rep.functions
                .iter()
                .any(|f| f.kir_symbol == mk && f.status == KirTvStatus::ProvedEquivalent),
            "missing ProvedEquivalent entry for {}: {:?}",
            mk,
            rep.functions
        );
    }

    // Fault 1: corrupt `align 1` -> `align 8` on `load.i16` (unaligned UB bug!)
    let bad_align = kir_text.replacen("load.i16 %ep, align 1", "load.i16 %ep, align 8", 1);
    assert_ne!(bad_align, kir_text);
    let r1 = validate_mir_to_kir(&mir, &bad_align).expect("tv bad align");
    assert!(
        !r1.ok && r1.failed >= 1,
        "TV MUST reject align != 1 in Bytes.read_u16_le: {:?}",
        r1
    );

    // Fault 2: corrupt `zext.i64` -> `sext.i64` in `__kova_mk_bytes_read_u32_le`
    let p32 = kir_text
        .find("fn @__kova_mk_bytes_read_u32_le(")
        .expect("read_u32_le");
    let mut bad_sext = kir_text[..p32].to_string();
    bad_sext.push_str(&kir_text[p32..].replacen("zext.i64 %raw", "sext.i64 %raw", 1));
    assert_ne!(bad_sext, kir_text);
    let r2 = validate_mir_to_kir(&mir, &bad_sext).expect("tv bad sext u32");
    assert!(
        !r2.ok && r2.failed >= 1,
        "TV MUST catch sext.i64 instead of zext.i64 in read_u32_le: {:?}",
        r2
    );

    // Fault 3: corrupt bounds check `icmp.ugt.i1` -> `icmp.uge.i1` (off-by-one OOB bug!)
    let p64 = kir_text
        .find("fn @__kova_mk_bytes_read_u64_le(")
        .expect("read_u64_le");
    let mut bad_oob = kir_text[..p64].to_string();
    bad_oob.push_str(&kir_text[p64..].replacen("icmp.ugt.i1", "icmp.uge.i1", 1));
    assert_ne!(bad_oob, kir_text);
    let r3 = validate_mir_to_kir(&mir, &bad_oob).expect("tv bad oob");
    assert!(
        !r3.ok && r3.failed >= 1,
        "TV MUST catch off-by-one icmp.uge in read_u64_le: {:?}",
        r3
    );

    // Fault 4: corrupt payload base offset `const.i64 40` -> `const.i64 32`
    let mut bad_off = kir_text[..p64].to_string();
    bad_off.push_str(&kir_text[p64..].replacen("const.i64 40", "const.i64 32", 1));
    assert_ne!(bad_off, kir_text);
    let r4 = validate_mir_to_kir(&mir, &bad_off).expect("tv bad data offset");
    assert!(
        !r4.ok && r4.failed >= 1,
        "TV MUST catch wrong payload offset in read_u64_le: {:?}",
        r4
    );
}

#[test]
fn kova_kir_tv_checked_shift_traps_positive_and_unguarded_negative_controls() {
    let src = r#"
fn checked_shl_i64(x Int, k Int) Int {
    x << k
}
fn checked_shr_i64(x Int, k Int) Int {
    x >> k
}
fn checked_ushr_u64(x UInt64, k UInt64) UInt64 {
    x >> k
}
fn checked_shl_u8(x UInt8, k UInt8) UInt8 {
    x << k
}
fn checked_shr_i8(x Int8, k Int8) Int8 {
    x >> k
}
fn checked_shl_u16(x UInt16, k UInt16) UInt16 {
    x << k
}
fn checked_shr_i32(x Int32, k Int32) Int32 {
    x >> k
}
fn checked_ushr_u32(x UInt32, k UInt32) UInt32 {
    x >> k
}
pub pure fn proved_safe_shift_elides_guard(x Int, k Int) Int
    requires k >= 0 && k < 64
{
    x << k
}
"#;
    let prog = taut_syntax::parse(src).expect("parse");
    let report = taut_verify::check_program(&prog);
    assert!(report.ok, "verify failed: {:?}", report.diagnostics);
    let mir = prepare_ssa_mir_for_kova(&prog, &report).expect("mir");
    let checked_opts = KirTvOptions { checked_overflow: true };
    let unchecked_opts = KirTvOptions { checked_overflow: false };

    // Construct truly unguarded KIR (by forcing `proved_no_overflow = true` on a cloned MIR)
    // and verify TV rejects all 8 unguarded dynamic shifts under BOTH `checked_overflow=true`
    // AND `checked_overflow=false` (shift-count traps are unconditional unless proved safe!).
    let mut unguarded_mir = mir.clone();
    for f in &mut unguarded_mir.functions {
        for bb in &mut f.blocks {
            for inst in &mut bb.insts {
                if let taut_mir::MirInst::BinOp { op, proved_no_overflow, .. } = inst
                    && matches!(op.as_str(), "Shl" | "Shr" | "UShr")
                {
                    *proved_no_overflow = true;
                }
            }
        }
    }
    let unguarded = emit_kir_from_mir(
        &unguarded_mir,
        &KirEmitOptions {
            module_name: "kir_tv_shift_unguarded".into(),
            checked_overflow: false,
            ..KirEmitOptions::default()
        },
    )
    .expect("emit unguarded kir");
    for opts in [&checked_opts, &unchecked_opts] {
        let rep_unguarded =
            validate_mir_vs_kir(&mir, &unguarded.kir_text, opts).expect("validate unguarded shifts");
        assert!(
            !rep_unguarded.ok && rep_unguarded.failed >= 8,
            "VF-06: TV MUST reject all 8 unguarded dynamic shifts under {:?}, got: {:?}",
            opts,
            rep_unguarded
        );
    }

    // Positive control 1: checked_overflow=true passes TV across all 9 functions (8 guarded + 1 proved-safe elided).
    let checked_kir = emit_kir_from_mir(
        &mir,
        &KirEmitOptions {
            module_name: "kir_tv_shift_checked".into(),
            checked_overflow: true,
            ..KirEmitOptions::default()
        },
    )
    .expect("emit checked kir");
    let rep = validate_mir_vs_kir(&mir, &checked_kir.kir_text, &checked_opts)
        .expect("validate checked shifts");
    assert!(
        rep.ok && rep.proved == 9 && rep.failed == 0 && rep.unknown == 0,
        "expected all 9 shift functions ProvedEquivalent under checked_overflow=true, got: {:?}\nKIR:\n{}",
        rep,
        checked_kir.kir_text
    );

    // Positive control 2 (P1 fix): checked_overflow=false MUST STILL emit shift-count trap guards
    // on unproved shifts (matching MIR's unconditional shift traps), elide on proved shifts, and pass TV!
    let unchecked_kir = emit_kir_from_mir(
        &mir,
        &KirEmitOptions {
            module_name: "kir_tv_shift_unchecked_mode".into(),
            checked_overflow: false,
            ..KirEmitOptions::default()
        },
    )
    .expect("emit unchecked-mode kir");
    assert!(
        unchecked_kir.kir_text.contains("trap 1"),
        "checked_overflow=false MUST still emit shift-count trap guards on unproved shifts:\n{}",
        unchecked_kir.kir_text
    );
    let rep_un = validate_mir_vs_kir(&mir, &unchecked_kir.kir_text, &unchecked_opts)
        .expect("validate unchecked-mode shifts");
    assert!(
        rep_un.ok && rep_un.proved == 9 && rep_un.failed == 0 && rep_un.unknown == 0,
        "expected all 9 shift functions ProvedEquivalent under checked_overflow=false, got: {:?}\nKIR:\n{}",
        rep_un,
        unchecked_kir.kir_text
    );

    // Proved-safe shift MUST NOT emit a trap block in either checked or unchecked mode.
    for kir_txt in [&checked_kir.kir_text, &unchecked_kir.kir_text] {
        let proved_pos = kir_txt
            .find("fn @taut_fn_proved_safe_shift_elides_guard")
            .expect("proved_safe_shift_elides_guard");
        let proved_body = &kir_txt[proved_pos..];
        let proved_end = proved_body.find("\n}\n").unwrap_or(proved_body.len());
        assert!(
            !proved_body[..proved_end].contains("trap "),
            "proved-safe shift should elide shift trap guard:\n{}",
            &proved_body[..proved_end]
        );
    }

    // Negative control 2: corrupt `icmp.uge.i1` -> `icmp.sge.i1` (misses negative shift counts!)
    let bad_signed_cmp = checked_kir.kir_text.replacen("icmp.uge.i1", "icmp.sge.i1", 1);
    assert_ne!(bad_signed_cmp, checked_kir.kir_text);
    let rep_sge = validate_mir_vs_kir(&mir, &bad_signed_cmp, &checked_opts).expect("tv sge");
    assert!(
        !rep_sge.ok && rep_sge.failed >= 1,
        "TV MUST catch signed sge shift check missing negative counts: {:?}",
        rep_sge
    );

    // Negative control 3: corrupt narrow `UInt8` shift limit `const.i64 8` -> `const.i64 64`
    let u8_pos = checked_kir
        .kir_text
        .find("fn @taut_fn_checked_shl_u8")
        .expect("checked_shl_u8");
    let mut bad_u8_lim = checked_kir.kir_text[..u8_pos].to_string();
    bad_u8_lim.push_str(&checked_kir.kir_text[u8_pos..].replacen("const.i64 8", "const.i64 64", 1));
    assert_ne!(bad_u8_lim, checked_kir.kir_text);
    let rep_u8 = validate_mir_vs_kir(&mir, &bad_u8_lim, &checked_opts).expect("tv u8 lim");
    assert!(
        !rep_u8.ok && rep_u8.failed >= 1,
        "TV MUST catch wrong 64-bit shift limit on UInt8: {:?}",
        rep_u8
    );
}

#[test]
fn kova_kir_tv_typed_saturating_ops_all_widths_and_fault_injection() {
    let src = r#"
fn sat_i64(a Int, b Int) Int {
    let s = a.saturating_add(b)
    let d = s.saturating_sub(b)
    d.saturating_mul(a)
}
fn sat_u64(a UInt64, b UInt64) UInt64 {
    let s = a.saturating_add(b)
    let d = s.saturating_sub(b)
    d.saturating_mul(a)
}
fn sat_u64_sub_only(a UInt64, b UInt64) UInt64 {
    a.saturating_sub(b)
}
fn sat_i8_u8(a Int8, b Int8, x UInt8, y UInt8) Int {
    let s1 = a.saturating_add(b).saturating_sub(b).saturating_mul(a).as!(Int)
    let s2 = x.saturating_add(y).saturating_sub(y).saturating_mul(x).as!(Int)
    s1.wrapping_add(s2)
}
fn sat_i16_u16(a Int16, b Int16, x UInt16, y UInt16) Int {
    let s1 = a.saturating_add(b).saturating_sub(b).saturating_mul(a).as!(Int)
    let s2 = x.saturating_add(y).saturating_sub(y).saturating_mul(x).as!(Int)
    s1.wrapping_add(s2)
}
fn sat_i32_u32(a Int32, b Int32, x UInt32, y UInt32) Int {
    let s1 = a.saturating_add(b).saturating_sub(b).saturating_mul(a).as!(Int)
    let s2 = x.saturating_add(y).saturating_sub(y).saturating_mul(x).as!(Int)
    s1.wrapping_add(s2)
}
"#;
    let prog = taut_syntax::parse(src).expect("parse");
    let report = taut_verify::check_program(&prog);
    assert!(report.ok, "verify failed: {:?}", report.diagnostics);
    let mir = prepare_ssa_mir_for_kova(&prog, &report).expect("mir");
    let kir = emit_kir_from_mir(
        &mir,
        &KirEmitOptions {
            module_name: "kir_tv_sat".into(),
            checked_overflow: true,
            ..KirEmitOptions::default()
        },
    )
    .expect("emit kir");
    assert!(
        kir.kir_text.contains("fn @kova_taut_saturating_mul_i64(")
            && kir.kir_text.contains("fn @kova_taut_saturating_add_u64(")
            && kir.kir_text.contains("fn @kova_taut_saturating_sub_u64(")
            && kir.kir_text.contains("fn @kova_taut_saturating_mul_u64("),
        "expected typed 64-bit saturating pure-KIR helpers:\n{}",
        kir.kir_text
    );
    let rep = validate_mir_vs_kir(&mir, &kir.kir_text, &KirTvOptions { checked_overflow: true })
        .expect("validate saturating ops");
    assert!(
        rep.ok && rep.proved == 6 && rep.failed == 0 && rep.unknown == 0,
        "expected all 6 saturating functions (including 2^128 smulh proof!) ProvedEquivalent, got: {:?}",
        rep
    );

    // Fault injection (DEF-162.2 regression guard): route UInt64.saturating_sub to signed i64 helper!
    let p_u64 = kir.kir_text.find("fn @taut_fn_sat_u64_sub_only").expect("sat_u64_sub_only");
    let mut bad_signed_u64 = kir.kir_text[..p_u64].to_string();
    bad_signed_u64.push_str(&kir.kir_text[p_u64..].replacen(
        "@kova_taut_saturating_sub_u64",
        "@kova_taut_saturating_sub_i64",
        1,
    ));
    assert_ne!(bad_signed_u64, kir.kir_text);
    let rep_bad = validate_mir_vs_kir(&mir, &bad_signed_u64, &KirTvOptions { checked_overflow: true })
        .expect("tv bad u64 sat");
    assert!(
        !rep_bad.ok && rep_bad.failed >= 1,
        "TV MUST reject signed i64 saturating_sub on UInt64: {:?}",
        rep_bad
    );
}

#[test]
fn kova_kir_tv_narrow_rotl_rotr_all_widths_and_fault_injection() {
    let src = r#"
fn rotl_u8(x UInt8, k Int) UInt64 { x.rotl(k) }
fn rotr_u8(x UInt8, k Int) UInt64 { x.rotr(k) }
fn rotl_i8(x Int8, k Int) UInt64 { x.rotl(k) }
fn rotl_u16(x UInt16, k Int) UInt64 { x.rotl(k) }
fn rotr_i16(x Int16, k Int) UInt64 { x.rotr(k) }
fn rotl_u32(x UInt32, k Int) UInt64 { x.rotl(k) }
fn rotr_u32(x UInt32, k Int) UInt64 { x.rotr(k) }
fn rotl_u64(x UInt64, k Int) UInt64 { x.rotl(k) }
fn rotr_u64(x UInt64, k Int) UInt64 { x.rotr(k) }
"#;
    let prog = taut_syntax::parse(src).expect("parse");
    let report = taut_verify::check_program(&prog);
    assert!(report.ok, "verify failed: {:?}", report.diagnostics);

    // Lower AST directly to SSA MIR (preserving polymorphic `MirInst::MethodCall { method: "rotl" | "rotr" }`).
    let mir = taut_mir::lower_program_to_ssa_mir(&prog, &report.mir.to_mir_hints());

    // Sanity-check MIR operational semantics on narrow rotations, including exact P1 case `UInt8(128).rotl(1) == 1`.
    assert_eq!(
        taut_mir::eval_mir_fn(&mir, "rotl_u8", &[taut_mir::MirValue::Int(128), taut_mir::MirValue::Int(1)]),
        Ok(taut_mir::MirValue::Int(1)),
        "MIR UInt8(128).rotl(1) must wrap at 8 bits to 1 (not 256)"
    );
    assert_eq!(
        taut_mir::eval_mir_fn(&mir, "rotr_u8", &[taut_mir::MirValue::Int(1), taut_mir::MirValue::Int(1)]),
        Ok(taut_mir::MirValue::Int(128)),
        "MIR UInt8(1).rotr(1) must wrap at 8 bits to 128"
    );
    assert_eq!(
        taut_mir::eval_mir_fn(&mir, "rotl_i8", &[taut_mir::MirValue::Int(64), taut_mir::MirValue::Int(1)]),
        Ok(taut_mir::MirValue::Int(-128)),
        "MIR Int8(64).rotl(1) must sign-extend to -128"
    );
    assert_eq!(
        taut_mir::eval_mir_fn(&mir, "rotl_u16", &[taut_mir::MirValue::Int(0x8001), taut_mir::MirValue::Int(1)]),
        Ok(taut_mir::MirValue::Int(3)),
        "MIR UInt16(0x8001).rotl(1) must wrap at 16 bits to 3"
    );

    let kir = emit_kir_from_mir(
        &mir,
        &KirEmitOptions {
            module_name: "kir_tv_narrow_rot".into(),
            checked_overflow: true,
            ..KirEmitOptions::default()
        },
    )
    .expect("emit kir");

    // Narrow `rotl_u8` MUST NOT lower to 64-bit `intrin.rotl.i64`, while `rotl_u64` MUST use `intrin.rotl.i64`.
    let u8_start = kir.kir_text.find("fn @taut_fn_rotl_u8(").expect("rotl_u8");
    let u8_end = u8_start + kir.kir_text[u8_start..].find("\n}\n").unwrap_or(kir.kir_text.len() - u8_start);
    assert!(
        !kir.kir_text[u8_start..u8_end].contains("intrin.rotl.i64"),
        "UInt8.rotl must NOT emit 64-bit intrin.rotl.i64:\n{}",
        &kir.kir_text[u8_start..u8_end]
    );
    let u64_start = kir.kir_text.find("fn @taut_fn_rotl_u64(").expect("rotl_u64");
    let u64_end = u64_start + kir.kir_text[u64_start..].find("\n}\n").unwrap_or(kir.kir_text.len() - u64_start);
    assert!(
        kir.kir_text[u64_start..u64_end].contains("intrin.rotl.i64"),
        "UInt64.rotl must emit hardware intrin.rotl.i64:\n{}",
        &kir.kir_text[u64_start..u64_end]
    );

    // Positive TV proof: all 9 rotation widths/directions proved bit-exact across 2^128 inputs!
    let rep = validate_mir_vs_kir(&mir, &kir.kir_text, &KirTvOptions { checked_overflow: true })
        .expect("validate narrow rotl/rotr");
    assert!(
        rep.ok && rep.proved == 9 && rep.failed == 0 && rep.unknown == 0,
        "expected all 9 narrow+64-bit rotl/rotr functions ProvedEquivalent, got: {:?}",
        rep
    );

    // Negative fault-injection control (P1 regression guard): replace `rotl_u8` body with
    // 64-bit `intrin.rotl.i64` — TV MUST reject it (catches UInt8(128).rotl(1) == 256 != 1)!
    let bad_u8_fn = "fn @taut_fn_rotl_u8(i64, i64) -> (i64) cc(c) {\n  entry(i64 %p0, i64 %p1):\n    %r = intrin.rotl.i64 %p0, %p1\n    ret %r\n}";
    let mut bad_kir = kir.kir_text[..u8_start].to_string();
    bad_kir.push_str(bad_u8_fn);
    bad_kir.push_str(&kir.kir_text[u8_end + 2..]);
    let rep_bad = validate_mir_vs_kir(&mir, &bad_kir, &KirTvOptions { checked_overflow: true })
        .expect("tv bad narrow rotl");
    assert!(
        !rep_bad.ok && rep_bad.failed == 1,
        "TV MUST reject 64-bit intrin.rotl.i64 emitted for UInt8.rotl: {:?}",
        rep_bad
    );
}

#[test]
fn kova_kir_tv_checked_narrowing_cast_trap_positive_and_dropped_trap_fault_injection() {
    let src = r#"
pub pure fn checked_to_u16(x Int) Int {
    (x.as!(UInt16)).as!(Int)
}
"#;
    let (mir, kir_text) = emit_sample_kir(src);
    let rep = validate_mir_to_kir(&mir, &kir_text).expect("tv checked cast");
    assert!(
        rep.ok && rep.proved >= 1 && rep.failed == 0 && rep.skipped == 0,
        "checked narrowing cast with MirInst::Trap must prove equivalent in QF_BV TV: {:?}",
        rep
    );
    // Fault injection: drop KIR `trap 3` (silently return 0 instead of trapping on out-of-range!)
    assert!(
        kir_text.contains("trap 3"),
        "expected KIR to contain `trap 3` for checked narrowing cast:\n{}",
        kir_text
    );
    let bad_kir = kir_text.replacen("trap 3", "ret 0", 1);
    let bad_rep = validate_mir_to_kir(&mir, &bad_kir).expect("tv dropped cast trap");
    assert!(
        !bad_rep.ok && bad_rep.failed >= 1,
        "QF_BV TV MUST catch dropped checked-cast trap in KIR as Mismatch: {:?}",
        bad_rep
    );
}

#[test]
fn kova_kir_tv_header_parser_handles_all_attribute_prefixes_and_skips_extern() {
    // Plain and dotted `fn.<attrs>` + `section "..."` forms emitted by `taut-kova/src/lower.rs`:
    assert_eq!(
        parse_kir_fn_def_header_sym("fn @taut_fn_id(i64) -> (i64) cc(c) {"),
        Some("taut_fn_id")
    );
    assert_eq!(
        parse_kir_fn_def_header_sym("fn.used @taut_fn_used_id(i64) -> (i64) cc(c) {"),
        Some("taut_fn_used_id")
    );
    assert_eq!(
        parse_kir_fn_def_header_sym(
            "fn.naked.used section \".text.boot\" @keel_boot_magic() -> (i64) cc(c) {"
        ),
        Some("keel_boot_magic")
    );
    assert_eq!(
        parse_kir_fn_def_header_sym(
            "fn section \".text@boot\" @quoted_at_sym(i64) -> (i64) cc(c) {"
        ),
        Some("quoted_at_sym")
    );
    // Leading attribute prefixes before `fn` (`used fn`, `section("...") fn`, `local`, `cold`, `inline`, `export`):
    assert_eq!(
        parse_kir_fn_def_header_sym("used fn @prefixed_used(i64) -> (i64) cc(c) {"),
        Some("prefixed_used")
    );
    assert_eq!(
        parse_kir_fn_def_header_sym("section(\".text.boot\") fn @prefixed_sec(i64) -> (i64) cc(c) {"),
        Some("prefixed_sec")
    );
    assert_eq!(
        parse_kir_fn_def_header_sym(
            "used section(\".text.boot\") local cold inline export fn.used @combo_fn(i64) -> (i64) cc(c) {"
        ),
        Some("combo_fn")
    );
    // Must strictly reject `extern fn` declarations, data globals, and comments!
    assert_eq!(
        parse_kir_fn_def_header_sym("extern fn @ext_sym(i64) -> (i64) cc(c)"),
        None
    );
    assert_eq!(
        parse_kir_fn_def_header_sym("extern fn @ext_sym(i64) -> (i64) cc(c) {"),
        None
    );
    assert_eq!(
        parse_kir_fn_def_header_sym("data.used section \".rodata\" @str_0 = \"fn @fake() {\""),
        None
    );
    assert_eq!(
        parse_kir_fn_def_header_sym("; fn @commented(i64) -> (i64) cc(c) {"),
        None
    );
}

#[test]
fn kova_kir_tv_4_variant_codegen_attrs_all_proved_and_fault_injected_refuted() {
    let src = r#"
pub pure fn id_normal(x Int) Int {
    x + 1
}

@codegen.used
pub pure fn id_used(x Int) Int {
    x + 1
}

@codegen.link_section(".text.boot")
pub pure fn id_section(x Int) Int {
    x + 1
}

@codegen.used
@codegen.link_section(".text.boot")
pub pure fn id_both(x Int) Int {
    x + 1
}
"#;
    let mut prog = taut_syntax::parse(src).expect("parse 4-variant attrs");
    taut_syntax::expand_program(&mut prog).expect("expand 4-variant attrs");
    let chk = taut_verify::check_program(&prog);
    assert!(chk.ok, "verify failed: {:?}", chk.diagnostics);
    let mir = prepare_ssa_mir_for_kova(&prog, &chk).expect("mir");
    let meta = crate::extract_program_meta(&prog, "linux");
    let ffi_exports = meta.ffi_exports.clone();
    let kir = emit_kir_from_mir(
        &mir,
        &KirEmitOptions {
            module_name: "tv_4attr_test".to_string(),
            checked_overflow: false,
            meta: Some(meta),
            ..Default::default()
        },
    )
    .expect("emit KIR for 4-variant attrs");

    assert!(
        kir.kir_text.contains("fn.used @taut_fn_id_used(")
            && kir.kir_text.contains("fn section \".text.boot\" @taut_fn_id_section(")
            && kir.kir_text.contains("fn.used section \".text.boot\" @taut_fn_id_both("),
        "expected attributed KIR headers in emitted KIR:\n{}",
        kir.kir_text
    );

    let emitted_set: BTreeSet<String> = kir.emitted_fns.iter().cloned().collect();
    let rep = validate_mir_vs_kir_with_metadata(
        &mir,
        &kir.kir_text,
        &KirTvOptions { checked_overflow: false },
        &ffi_exports,
        Some(&emitted_set),
    )
    .expect("validate 4-variant attrs");
    assert!(
        rep.ok && rep.recognized == 4 && rep.proved == 4 && rep.skipped == 0 && rep.failed == 0 && rep.unknown == 0,
        "ALL 4 attribute variants (normal, @codegen.used, @codegen.link_section, both) MUST be 4/4 PROVED: {:?}",
        rep
    );

    // Negative fault-injection control 1: corrupt body of `@codegen.used` function -> REFUTED!
    let used_pos = kir
        .kir_text
        .find("fn.used @taut_fn_id_used(")
        .expect("id_used header");
    let used_end = kir.kir_text[used_pos..].find("\n}\n").expect("id_used end") + used_pos;
    let mut bad_used = kir.kir_text[..used_pos].to_string();
    bad_used.push_str(&kir.kir_text[used_pos..used_end].replacen("const.i64 1", "const.i64 2", 1));
    bad_used.push_str(&kir.kir_text[used_end..]);
    let rep_bad_used = validate_mir_vs_kir_with_metadata(
        &mir,
        &bad_used,
        &KirTvOptions { checked_overflow: false },
        &ffi_exports,
        Some(&emitted_set),
    )
    .expect("tv bad id_used");
    assert!(
        !rep_bad_used.ok && rep_bad_used.failed == 1 && rep_bad_used.proved == 3,
        "corrupted @codegen.used function MUST be REFUTED (1 failed, 3 proved): {:?}",
        rep_bad_used
    );

    // Negative fault-injection control 2: corrupt body of `@codegen.used + @codegen.link_section` -> REFUTED!
    let both_pos = kir
        .kir_text
        .find("fn.used section \".text.boot\" @taut_fn_id_both(")
        .expect("id_both header");
    let both_end = kir.kir_text[both_pos..].find("\n}").expect("id_both end") + both_pos;
    let mut bad_both = kir.kir_text[..both_pos].to_string();
    bad_both.push_str(&kir.kir_text[both_pos..both_end].replacen("const.i64 1", "const.i64 99", 1));
    bad_both.push_str(&kir.kir_text[both_end..]);
    let rep_bad_both = validate_mir_vs_kir_with_metadata(
        &mir,
        &bad_both,
        &KirTvOptions { checked_overflow: false },
        &ffi_exports,
        Some(&emitted_set),
    )
    .expect("tv bad id_both");
    assert!(
        !rep_bad_both.ok && rep_bad_both.failed == 1 && rep_bad_both.proved == 3,
        "corrupted @codegen.used+@codegen.link_section function MUST be REFUTED: {:?}",
        rep_bad_both
    );

    // Negative control 3: fail-closed if emitted_kir_syms claims a function exists that KIR parser misses!
    let stripped_kir = kir.kir_text.replace("fn.used @taut_fn_id_used(", "unknown_kw @taut_fn_id_used(");
    let rep_missing = validate_mir_vs_kir_with_metadata(
        &mir,
        &stripped_kir,
        &KirTvOptions { checked_overflow: false },
        &ffi_exports,
        Some(&emitted_set),
    )
    .expect("tv unparsed emitted fn");
    assert!(
        !rep_missing.ok && rep_missing.failed == 1,
        "unrecognized emitted KIR function MUST fail closed (never silently skip!): {:?}",
        rep_missing
    );
}

#[test]
fn wave1_p0_replace_words_single_inout_slice_tv_and_adversarial_controls() {
    let src = r#"
pub pure fn replace_words(inout words List[UInt64], place Int, other Int, value UInt64) UInt64
    requires 0 <= place && place < other && other < len(words)
    ensures len(words) == old(len(words))
    ensures result == old(words[place])
    ensures words[other] == value
    ensures forall watch in 0..len(words): watch == other || words[watch] == old(words[watch])
{
    let prev = words[place]
    words[other] = value
    prev
}
"#;
    let (mir, kir_text) = emit_sample_kir(src);
    let rep = validate_mir_to_kir(&mir, &kir_text).expect("validate_mir_to_kir replace_words");
    assert!(
        rep.ok
            && rep.recognized == 1
            && rep.proved == 1
            && rep.skipped == 0
            && rep.failed == 0
            && rep.unknown == 0
            && rep.skip_breakdown.non_scalar_sig == 0,
        "expected replace_words to prove 1/1 via QF_ABV slice TV, got: {:?}\nKIR:\n{}",
        rep,
        kir_text
    );

    let fn_start = kir_text
        .find("fn @taut_fn_replace_words(")
        .expect("taut_fn_replace_words header");
    let fn_end = kir_text[fn_start..].find("\n}\n").expect("fn end") + fn_start;
    let fn_body = &kir_text[fn_start..fn_end];

    let patch_fn = |new_body: String| -> String {
        let mut s = String::with_capacity(kir_text.len() + 128);
        s.push_str(&kir_text[..fn_start]);
        s.push_str(&new_body);
        s.push_str(&kir_text[fn_end..]);
        s
    };

    // Adversarial control 1: tamper KIR to write at `place` (%p1) instead of `other` (%p2).
    let bad_write_idx = patch_fn(fn_body.replacen("shl.i64 %p2,", "shl.i64 %p1,", 1));
    assert_ne!(bad_write_idx, kir_text, "expected `shl.i64 %p2,` in KIR");
    let r1 = validate_mir_to_kir(&mir, &bad_write_idx).expect("tv bad write idx");
    assert!(
        !r1.ok && r1.failed == 1 && r1.proved == 0,
        "tampered write index MUST be refuted with Z3 SAT counterexample: {:?}",
        r1
    );

    // Adversarial control 2: tamper KIR to return `value` (%p3) instead of `prev` (%m2).
    let bad_ret = patch_fn(fn_body.replacen("ret %m2", "ret %p3", 1));
    assert_ne!(bad_ret, kir_text, "expected `ret %m2` in KIR");
    let r2 = validate_mir_to_kir(&mir, &bad_ret).expect("tv bad ret");
    assert!(
        !r2.ok && r2.failed == 1 && r2.proved == 0,
        "tampered return value MUST be refuted with Z3 SAT counterexample: {:?}",
        r2
    );

    // Adversarial control 3: tamper KIR to add an extra overwrite at `place` (%lep_10) violating frame.
    let extra_store = patch_fn(fn_body.replacen(
        "ret %m2",
        "store %lep_10, %p3, align 8\n    ret %m2",
        1,
    ));
    let r3 = validate_mir_to_kir(&mir, &extra_store).expect("tv extra overwrite");
    assert!(
        !r3.ok && r3.failed == 1 && r3.proved == 0,
        "extra overwrite violating untouched frame MUST be refuted by Z3: {:?}",
        r3
    );

    // Adversarial control 4: tamper KIR with an unknown/unmodeled external call -> fail closed!
    let bad_ext_call = patch_fn(fn_body.replacen(
        "ret %m2",
        "call.void @unknown_evil_ext(%p3)\n    ret %m2",
        1,
    ));
    let r4 = validate_mir_to_kir(&mir, &bad_ext_call).expect("tv unknown call");
    assert!(
        r4.proved == 0 && r4.skipped == 1,
        "unmodeled external call MUST fail closed (never claim proved!): {:?}",
        r4
    );

    // Adversarial control 5: omit slow-path CoW slot writeback `store %p0, %ucl_4, align 8` -> refuted!
    let no_writeback = patch_fn(fn_body.replacen("store %p0, %ucl_4, align 8", "", 1));
    if no_writeback != kir_text {
        let r5 = validate_mir_to_kir(&mir, &no_writeback).expect("tv missing CoW writeback");
        assert!(
            !r5.ok && r5.failed == 1 && r5.proved == 0,
            "missing slow-path CoW handle writeback MUST be refuted by Z3: {:?}",
            r5
        );
    }

    // Bonus positive control: unchecked slice read/write (without `requires`) proves BOTH trap + value/mem parity!
    let unchecked_src = r#"
pub fn unchecked_replace(inout words List[Int], i Int, j Int, v Int) Int {
    let old = words[i]
    words[j] = v
    old
}
"#;
    let (umir, ukir) = emit_sample_kir(unchecked_src);
    let urep = validate_mir_to_kir(&umir, &ukir).expect("validate_mir_to_kir unchecked_replace");
    assert!(
        urep.ok && urep.recognized == 1 && urep.proved == 1 && urep.skipped == 0 && urep.failed == 0,
        "unchecked single-inout slice with runtime OOB traps must prove 1/1: {:?}\nKIR:\n{}",
        urep,
        ukir
    );
}
