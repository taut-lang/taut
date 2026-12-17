use taut_syntax::parse;
use taut_verify::{CheckConfig, ProofTier, check_program_with_config};

fn check_user_src(src: &str) -> taut_verify::CheckReport {
    let mut prog = parse(src).expect("parse user bytes program");
    prog.source_files = vec!["codec.taut".to_string()];
    check_program_with_config(
        &prog,
        CheckConfig {
            bypass_fn_cache: true,
            ..CheckConfig::default()
        },
    )
}

fn check_std_src(src: &str) -> taut_verify::CheckReport {
    let mut prog = parse(src).expect("parse std bytes program");
    prog.source_files = vec!["std/encoding/codec_test.taut".to_string()];
    check_program_with_config(
        &prog,
        CheckConfig {
            bypass_fn_cache: true,
            ..CheckConfig::default()
        },
    )
}

#[test]
fn bytes_oop_endian_roundtrip_length_and_disjoint_frame_verify() {
    let src = r#"
pub pure fn oop_roundtrip_u16_const(b_in Bytes, x Int) Int
    requires b_in.len() >= 4
    ensures result == (x & 65535)
{
    var b = b_in
    b.write_u16_le(0, x)
    assert b.len() == b_in.len()
    b.read_u16_le(0).as!(Int)
}

pub pure fn oop_roundtrip_u32_const(b_in Bytes, x Int) Int
    requires b_in.len() >= 8
    ensures result == (x & 4294967295)
{
    var b = b_in
    b.write_u32_le(0, x)
    assert b.len() == b_in.len()
    b.read_u32_le(0).as!(Int)
}

pub pure fn oop_roundtrip_u64_bounded(b_in Bytes, x Int) Int
    requires b_in.len() >= 16
    requires 0 <= x && x <= 9223372036854775807
    ensures result == x
{
    var b = b_in
    b.write_u64_le(8, x)
    assert b.len() == b_in.len()
    b.read_u64_le(8).as!(Int)
}

pub pure fn oop_roundtrip_u32_symbolic_off(b_in Bytes, off Int, x Int) Int
    requires 0 <= off && off + 4 <= b_in.len()
    ensures result == (x & 4294967295)
{
    var b = b_in
    b.write_u32_le(off, x)
    assert b.len() == b_in.len()
    b.read_u32_le(off).as!(Int)
}

pub pure fn oop_disjoint_const_offsets_u32_u16(b_in Bytes, x Int, y Int) Int
    requires b_in.len() >= 8
    ensures result == (x & 4294967295)
{
    var b = b_in
    b.write_u32_le(0, x)
    b.write_u16_le(4, y)
    assert b.read_u16_le(4).as!(Int) == (y & 65535)
    assert b.len() == b_in.len()
    b.read_u32_le(0).as!(Int)
}

pub pure fn oop_disjoint_symbolic_frame_u32(b_in Bytes, off1 Int, off2 Int, x Int) Int
    requires 0 <= off1 && off1 + 4 <= b_in.len()
    requires 0 <= off2 && off2 + 4 <= b_in.len()
    requires off2 + 4 <= off1 || off1 + 4 <= off2
    ensures result == (b_in.read_u32_le(off2).as!(Int))
{
    var b = b_in
    b.write_u32_le(off1, x)
    b.read_u32_le(off2).as!(Int)
}

pub pure fn oop_disjoint_cross_width_u64_u16(b_in Bytes, off1 Int, off2 Int, x Int) Int
    requires 0 <= off1 && off1 + 8 <= b_in.len()
    requires 0 <= off2 && off2 + 2 <= b_in.len()
    requires off2 + 2 <= off1 || off1 + 8 <= off2
    ensures result == (b_in.read_u16_le(off2).as!(Int))
{
    var b = b_in
    b.write_u64_le(off1, x)
    b.read_u16_le(off2).as!(Int)
}

pub pure fn oop_typed_u16_u32_header(b_in Bytes, magic UInt32, flags UInt16) Int
    requires b_in.len() >= 8
    ensures result == (magic.as!(Int))
{
    var b = b_in
    b.write_u32_le(0, magic)
    b.write_u16_le(4, flags)
    assert (b.read_u16_le(4).as!(Int)) == (flags.as!(Int))
    b.read_u32_le(0).as!(Int)
}
"#;
    let rep = check_user_src(src);
    assert!(
        rep.ok,
        "OOP Bytes endian axioms should verify cleanly, got diagnostics: {:?}",
        rep.diagnostics
    );
    // Confirm L0Fast actually discharged local constant/same-offset Bytes roundtrip obligations directly.
    for fn_name in [
        "oop_roundtrip_u16_const",
        "oop_roundtrip_u32_const",
        "oop_roundtrip_u64_bounded",
        "oop_roundtrip_u32_symbolic_off",
        "oop_disjoint_const_offsets_u32_u16",
    ] {
        assert!(
            rep.proofs
                .iter()
                .any(|p| p.tier == ProofTier::L0Fast && p.obligation.contains(fn_name)),
            "expected L0Fast to discharge `{}` directly without Z3; proofs: {:?}",
            fn_name,
            rep.proofs
        );
    }
}

#[test]
fn bytes_builtin_functional_endian_axioms_verify() {
    let src = r#"
pub pure fn fn_roundtrip_u16(b Bytes, off Int, x Int) Int
    requires 0 <= off && off + 2 <= len(b)
    ensures result == (x & 65535)
{
    bytes_read_u16_le(bytes_write_u16_le(b, off, x), off).as!(Int)
}

pub pure fn fn_roundtrip_u32(b Bytes, off Int, x Int) Int
    requires 0 <= off && off + 4 <= bytes_len(b)
    ensures result == (x & 4294967295)
{
    bytes_read_u32_le(bytes_write_u32_le(b, off, x), off).as!(Int)
}

pub pure fn fn_roundtrip_u64_bounded(b Bytes, off Int, x Int) Int
    requires 0 <= off && off + 8 <= len(b)
    requires 0 <= x && x <= 9223372036854775807
    ensures result == x
{
    bytes_read_u64_le(bytes_write_u64_le(b, off, x), off).as!(Int)
}

pub pure fn fn_length_preserved_u16(b Bytes, off Int, x Int) Bytes
    ensures len(result) == len(b)
{
    bytes_write_u16_le(b, off, x)
}

pub pure fn fn_length_preserved_u32(b Bytes, off Int, x Int) Bytes
    ensures bytes_len(result) == bytes_len(b)
{
    bytes_write_u32_le(b, off, x)
}

pub pure fn fn_length_preserved_u64(b Bytes, off Int, x Int) Bytes
    ensures result.len() == b.len()
{
    bytes_write_u64_le(b, off, x)
}

pub pure fn fn_disjoint_let_chain(b Bytes, x Int, y Int) Int
    requires len(b) >= 12
    ensures result == (x & 4294967295)
{
    let b1 = bytes_write_u32_le(b, 0, x)
    let b2 = bytes_write_u64_le(b1, 4, y)
    assert len(b2) == len(b)
    bytes_read_u32_le(b2, 0).as!(Int)
}

pub pure fn fn_disjoint_symbolic_nested(b Bytes, off1 Int, off2 Int, x Int) Int
    requires 0 <= off1 && off1 + 4 <= len(b)
    requires 0 <= off2 && off2 + 4 <= len(b)
    requires off2 + 4 <= off1 || off1 + 4 <= off2
    ensures result == (bytes_read_u32_le(b, off2).as!(Int))
{
    bytes_read_u32_le(bytes_write_u32_le(b, off1, x), off2).as!(Int)
}
"#;
    let rep = check_std_src(src);
    assert!(
        rep.ok,
        "Functional Bytes endian axioms should verify cleanly, got diagnostics: {:?}",
        rep.diagnostics
    );
    for fn_name in [
        "fn_roundtrip_u16",
        "fn_roundtrip_u32",
        "fn_roundtrip_u64_bounded",
        "fn_length_preserved_u16",
        "fn_length_preserved_u32",
        "fn_length_preserved_u64",
        "fn_disjoint_let_chain",
    ] {
        assert!(
            rep.proofs
                .iter()
                .any(|p| p.tier == ProofTier::L0Fast && p.obligation.contains(fn_name)),
            "expected L0Fast to discharge `{}` directly without Z3; proofs: {:?}",
            fn_name,
            rep.proofs
        );
    }
}

#[test]
fn bytes_endian_axioms_negative_controls_fail_closed() {
    // 1. Wrong offset: write at 0, read at 4, claim value equals x & 0xffffffff
    let wrong_offset = r#"
pub pure fn bad_wrong_offset(b_in Bytes, x Int) Int
    requires b_in.len() >= 8
    ensures result == (x & 4294967295)
{
    var b = b_in
    b.write_u32_le(0, x)
    b.read_u32_le(4).as!(Int)
}
"#;
    let rep1 = check_user_src(wrong_offset);
    assert!(
        !rep1.ok,
        "wrong offset read after write MUST fail closed, but passed!"
    );

    // 2. Overlapping write clobbers bytes [2..4) of a u32 written at [0..4)
    let overlap_clobber = r#"
pub pure fn bad_overlap_clobber(b_in Bytes, x Int, y Int) Int
    requires b_in.len() >= 8
    ensures result == (x & 4294967295)
{
    var b = b_in
    b.write_u32_le(0, x)
    b.write_u16_le(2, y)
    b.read_u32_le(0).as!(Int)
}
"#;
    let rep2 = check_user_src(overlap_clobber);
    assert!(
        !rep2.ok,
        "overlapping u16 write at offset 2 clobbering u32 at offset 0 MUST fail closed!"
    );

    // 3. Corrupted mask: write_u32_le preserves 32 bits, NOT 16 bits for arbitrary x
    let corrupted_mask = r#"
pub pure fn bad_corrupted_mask(b_in Bytes, x Int) Int
    requires b_in.len() >= 8
    ensures result == (x & 65535)
{
    var b = b_in
    b.write_u32_le(0, x)
    b.read_u32_le(0).as!(Int)
}
"#;
    let rep3 = check_user_src(corrupted_mask);
    assert!(
        !rep3.ok,
        "corrupted 16-bit mask on u32 write/read MUST fail closed!"
    );

    // 4. Out-of-bounds write is a no-op (does not store x into buffer)
    let oob_write = r#"
pub pure fn bad_oob_write(b_in Bytes, x Int) Int
    requires b_in.len() == 2
    ensures result == (x & 4294967295)
{
    var b = b_in
    b.write_u32_le(0, x)
    b.read_u32_le(0).as!(Int)
}
"#;
    let rep4 = check_user_src(oob_write);
    assert!(
        !rep4.ok,
        "out-of-bounds u32 write on 2-byte buffer MUST fail closed!"
    );

    // 5. Missing disjointness precondition on symbolic offsets
    let missing_disjoint = r#"
pub pure fn bad_missing_disjoint(b_in Bytes, off1 Int, off2 Int, x Int) Int
    requires 0 <= off1 && off1 + 4 <= b_in.len()
    requires 0 <= off2 && off2 + 4 <= b_in.len()
    ensures result == (b_in.read_u32_le(off2).as!(Int))
{
    var b = b_in
    b.write_u32_le(off1, x)
    b.read_u32_le(off2).as!(Int)
}
"#;
    let rep5 = check_user_src(missing_disjoint);
    assert!(
        !rep5.ok,
        "symbolic frame claim without disjointness precondition MUST fail closed!"
    );

    // 6. Endianness mismatch: write little-endian, read big-endian
    let endian_mismatch = r#"
pub pure fn bad_endian_mismatch(b_in Bytes, x Int) Int
    requires b_in.len() >= 8
    ensures result == (x & 4294967295)
{
    var b = b_in
    b.write_u32_le(0, x)
    b.read_u32_be(0).as!(Int)
}
"#;
    let rep6 = check_user_src(endian_mismatch);
    assert!(
        !rep6.ok,
        "write_u32_le followed by read_u32_be MUST fail closed!"
    );

    // 7. Functional builtin wrong offset / corrupted mask negative control
    let fn_bad_mask = r#"
pub pure fn bad_fn_mask(b Bytes, off Int, x Int) Int
    requires 0 <= off && off + 2 <= len(b)
    ensures result == x
{
    bytes_read_u16_le(bytes_write_u16_le(b, off, x), off).as!(Int)
}
"#;
    let rep7 = check_std_src(fn_bad_mask);
    assert!(
        !rep7.ok,
        "unmasked u16 roundtrip for unbounded x MUST fail closed!"
    );
}
