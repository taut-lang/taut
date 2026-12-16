//! Milestone 1 (S2 Spacer CHC), Milestone 2 (S3 simp/grind/bv_decide), and Milestone 3
//! (Binary `.tautmeta` / `std_meta.bin`) comprehensive positive + negative test suite.

use taut_syntax::parse;
use taut_verify::check_program;

fn verify_src(src: &str) -> taut_verify::CheckReport {
    let mut prog = parse(src).expect("parse Taut source");
    let _ = taut_syntax::expand_program(&mut prog);
    check_program(&prog)
}

// =========================================================================
// S2: Native Z3 Spacer CHC Automatic Loop Invariant Synthesis
// =========================================================================

#[test]
fn s2_spacer_proves_zero_invariant_linear_accumulator_and_two_pointer_loops() {
    let src = r#"
// 1. Multi-accumulator affine relation (ZERO manual `invariant`!)
pub pure fn multi_accum(n Int) Int
    requires n >= 0 && n <= 1000
    ensures result == 8 * n
{
    var i = 0
    var a = 0
    var b = 0
    while i < n {
        a += 3
        b += 5
        i += 1
    }
    a + b
}

// 2. Two-pointer conservation `a + b == n` (ZERO manual `invariant`!)
pub pure fn two_pointer_meet(n Int) Int
    requires n >= 0 && n <= 1000
    ensures result == n
{
    var a = 0
    var b = n
    while b > 0 {
        a += 1
        b -= 1
    }
    a
}

// 3. Step-by-2 parity & bounds (ZERO manual `invariant`!)
pub pure fn step_by_two_even(n Int) Int
    requires n >= 0 && n <= 1000
    ensures result % 2 == 0 && result >= n && result <= n + 1
{
    var i = 0
    while i < n {
        i += 2
    }
    i
}

// 4. Branching piecewise accumulator exceeding template bank (ZERO manual `invariant`!)
pub pure fn branching_weighted_sum(n Int, m Int) Int
    requires n >= 0 && n <= 500 && m >= 0 && m <= n
    ensures result >= n && result <= 3 * n
{
    var x = 0
    var y = 0
    while x < n {
        if x < m {
            y += 1
        } else {
            y += 3
        }
        x += 1
    }
    y
}

// 5. Countdown with auxiliary scaled accumulator (ZERO manual `invariant`!)
pub pure fn countdown_scaled(n Int) Int
    requires n >= 0 && n <= 1000
    ensures result == 4 * n
{
    var k = n
    var acc = 0
    while k > 0 {
        acc += 4
        k -= 1
    }
    acc
}
"#;
    let rep = verify_src(src);
    assert!(
        rep.ok,
        "S2 Spacer CHC should prove all 5 zero-invariant loops, got diagnostics: {:?}",
        rep.diagnostics
    );
}

#[test]
fn s2_spacer_rejects_buggy_loops_fail_closed_zero_false_positives() {
    // Bug 1: Off-by-one postcondition (`a + b == 8 * n + 1` instead of `8 * n`)
    let bug1 = r#"
pub pure fn multi_accum_bug(n Int) Int
    requires n >= 0 && n <= 1000
    ensures result == 8 * n + 1
{
    var i = 0
    var a = 0
    var b = 0
    while i < n {
        a += 3
        b += 5
        i += 1
    }
    a + b
}
"#;
    let r1 = verify_src(bug1);
    assert!(!r1.ok, "buggy off-by-one accumulator MUST be rejected!");

    // Bug 2: Wrong step in branching loop (`y += 4` breaks `result <= 3 * n`)
    let bug2 = r#"
pub pure fn branching_bug(n Int, m Int) Int
    requires n >= 1 && n <= 500 && m >= 0 && m < n
    ensures result <= 3 * n
{
    var x = 0
    var y = 0
    while x < n {
        if x < m {
            y += 1
        } else {
            y += 4
        }
        x += 1
    }
    y
}
"#;
    let r2 = verify_src(bug2);
    assert!(!r2.ok, "buggy branching loop MUST be rejected!");

    // Bug 3: Odd start with step-by-2 claiming even result
    let bug3 = r#"
pub pure fn step_by_two_odd_bug(n Int) Int
    requires n >= 0 && n <= 1000
    ensures result % 2 == 0
{
    var i = 1
    while i < n {
        i += 2
    }
    i
}
"#;
    let r3 = verify_src(bug3);
    assert!(!r3.ok, "buggy odd-start parity loop MUST be rejected!");
}

// =========================================================================
// S3: In-Process `simp` + `grind` (Farkas / CutSat / EUF) + `bv_decide`
// =========================================================================

#[test]
fn s3_simp_grind_cutsat_euf_and_bv_decide_discharge_in_l0fast() {
    use taut_verify::ProofTier;

    let src = r#"
// 1. `grind` Farkas + division linearization (`i < n / 2 => 2 * i + 1 < n`)
pub pure fn heap_left_child(n Int, i Int) Int
    requires 0 <= n && n <= 1000000 && 0 <= i && i < n / 2
    ensures 0 <= result && result < n
{
    2 * i + 1
}

// 2. `grind` CutSat integer parity disequality (`2 * k != 2 * m + 1`)
pub pure fn parity_never_collides(k Int, m Int) Bool
    requires 0 <= k && k <= 10000 && 0 <= m && m <= 10000
    ensures result
{
    2 * k != 2 * m + 1
}

// 3. `bv_decide` known-bits disjoint mask, OR non-zero, mask containment, shift alignment
pub pure fn bv_identities(x Int) Int
    requires 0 <= x && x <= 255
    ensures ((result & 240) & (result & 15)) == 0
    ensures (result | 1) != 0
    ensures (result & 15) <= 15
    ensures ((result >> 2) << 2) <= result
    ensures ((result & 15) | ((result >> 4) << 4)) == result
{
    x
}

// 4. `simp` algebraic cancellation & empty-range vacuous quantifier + `while decreases` via `rem = rem / 2`
pub pure fn div_halving_loop(n Int) Int
    requires 1 <= n && n <= 1024
    ensures result >= 0 && result <= n
{
    var rem = n
    var steps = 0
    while rem > 0
        invariant 0 <= rem && rem <= n
        invariant 0 <= steps && steps + rem <= n
        decreases rem
    {
        rem = rem / 2
        steps += 1
    }
    steps
}

// 5. Disjunction convex hull (`turn == 0 || turn == 1`) + `b.push(0)` length diff preservation
pub record TwoState {
    turn Int
    where turn == 0 || turn == 1
}

pub pure fn flip_state(s TwoState) TwoState {
    if s.turn == 0 {
        TwoState { turn = 1 }
    } else {
        TwoState { turn = 0 }
    }
}
"#;
    let rep = verify_src(src);
    assert!(
        rep.ok,
        "S3 suite should verify cleanly, got diagnostics: {:?}",
        rep.diagnostics
    );
    let l0 = rep.proofs.iter().filter(|p| p.tier == ProofTier::L0Fast).count();
    let l1 = rep.proofs.iter().filter(|p| p.tier == ProofTier::L1Smt).count();
    assert!(
        l0 >= 15 && l1 == 0,
        "expected ALL obligations in S3 suite to discharge in L0Fast (0 L1-Z3!), got L0={}, L1={}, proofs={:?}",
        l0,
        l1,
        rep.proofs
    );
}

#[test]
fn s3_negative_controls_reject_unsound_arith_div_and_bv_claims() {
    // Unsound div claim: `i < n / 2` does NOT imply `2 * i + 2 < n` (n=2, i=0 => 2 < 2 false!)
    let bad_div = r#"
pub pure fn bad_heap_right(n Int, i Int) Int
    requires 0 <= n && n <= 1000 && 0 <= i && i < n / 2
    ensures result < n
{
    2 * i + 2
}
"#;
    assert!(!verify_src(bad_div).ok, "unsound 2*i+2 < n claim MUST fail!");

    // Unsound negative dividend division claim: `x = -1`, `x / 2 = 0`, `2 * (x / 2) <= x` is FALSE!
    let bad_neg_div = r#"
pub pure fn bad_neg_div(x Int) Bool
    requires -10 <= x && x <= 10
    ensures result
{
    2 * (x / 2) <= x
}
"#;
    assert!(!verify_src(bad_neg_div).ok, "unsound negative-dividend linearization MUST fail!");

    // Unsound BV claim: `(x & 1) == 0` is false for odd x
    let bad_bv = r#"
pub pure fn bad_bv_even(x Int) Bool
    requires 0 <= x && x <= 255
    ensures result
{
    (x & 1) == 0
}
"#;
    assert!(!verify_src(bad_bv).ok, "unsound BV claim MUST fail!");
}

// =========================================================================
// Milestone 3: Compact Binary `.tautmeta` & Single-File `std_meta.bin`
// =========================================================================

#[test]
fn m3_binary_tautmeta_and_std_meta_bundle_roundtrip_and_tamper_rejection() {
    use std::collections::BTreeMap;
    use taut_verify::{
        build_pkg_meta, decode_pkg_meta_verified, decode_std_meta_bundle_verified, encode_pkg_meta,
        encode_std_meta_bundle,
    };

    let src = r#"
pub pure fn add_nonneg(a Int, b Int) Int
    requires 0 <= a && a <= 1000 && 0 <= b && b <= 1000
    ensures result == a + b && result >= 0
{
    a + b
}
"#;
    let prog = parse(src).expect("parse");
    let rep = check_program(&prog);
    assert!(rep.ok);

    let meta = build_pkg_meta(&prog, "std.math", Some(&rep));
    let mut encoded_meta = encode_pkg_meta(&meta).expect("encode binary .tautmeta");
    assert_eq!(decode_pkg_meta_verified(&encoded_meta).expect("decode valid"), meta);
    // 1-bit flip -> fail-closed SHA-256 rejection
    let last = encoded_meta.len() - 1;
    encoded_meta[last] ^= 0x80;
    assert!(decode_pkg_meta_verified(&encoded_meta).is_err());

    // Single-file `std_meta.bin` bundle roundtrip + tamper + target mismatch rejection
    let mut pkgs = BTreeMap::new();
    pkgs.insert("std_math__0123456789abcdef".to_string(), meta.clone());
    let mut bundle_bytes =
        encode_std_meta_bundle("aarch64-macos-64", &pkgs).expect("encode std_meta.bin");
    let bundle = decode_std_meta_bundle_verified(bundle_bytes.clone(), "aarch64-macos-64")
        .expect("decode std_meta.bin");
    assert_eq!(
        bundle.get_pkg_meta("std_math__0123456789abcdef").unwrap(),
        Some(meta)
    );
    assert!(decode_std_meta_bundle_verified(bundle_bytes.clone(), "x86_64-linux-64").is_err());
    let mid = bundle_bytes.len() / 2;
    bundle_bytes[mid] ^= 0x01;
    assert!(decode_std_meta_bundle_verified(bundle_bytes, "aarch64-macos-64").is_err());
}

#[test]
fn r1_codex_p0_soundness_negative_controls_must_all_be_rejected() {
    // P0 #1: synthetic quotient name collision (`x_1_y / 2 != (x + y) / 2 + 1`, cex: x_1_y=2, x=0, y=0)
    let p0_1 = r#"
pub pure fn div_collision_bug(x_1_y Int, x Int, y Int) Bool
    requires x_1_y >= 0 && x >= 0 && y >= 0
    ensures result == true
{
    x_1_y / 2 != (x + y) / 2 + 1
}
"#;
    let rep1 = check_program(&parse(p0_1).expect("parse p0_1"));
    assert!(
        !rep1.ok,
        "P0 #1 regression: `x_1_y / 2 != (x + y) / 2 + 1` MUST be rejected!"
    );

    // P0 #2: EUF user function `add(a, b)` colliding with binary `a + b`
    let p0_2 = r#"
pub pure fn add(a Int, b Int) Int { 0 }

pub pure fn euf_add_collision_bug(a Int, b Int) Bool
    ensures result == true
{
    add(a, b) == a + b
}
"#;
    let rep2 = check_program(&parse(p0_2).expect("parse p0_2"));
    assert!(
        !rep2.ok,
        "P0 #2 regression: `add(a, b) == a + b` MUST be rejected!"
    );

    // P0 #3: narrowing cast width in exhaustive BV evaluation (`x = 128`, `x.wrapping_as(UInt8) << 1 == 256`)
    let p0_3 = r#"
pub pure fn narrow_shift_bug(x Int) Bool
    requires x == 128
    ensures result == true
{
    ((x.wrapping_as(UInt8) << 1).as(Int)) == 256
}
"#;
    let rep3 = check_program(&parse(p0_3).expect("parse p0_3"));
    assert!(
        !rep3.ok,
        "P0 #3 regression: `(x.wrapping_as(UInt8) << 1).as(Int) == 256` MUST be rejected!"
    );
}
