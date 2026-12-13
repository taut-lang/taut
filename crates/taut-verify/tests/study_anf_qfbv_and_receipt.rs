//! Regression suite for the 2026-12-13 Empirical Study fixes (PR #239):
//! - Part B (§10): Nested opaque/contracted pure call ANF symbolic binding under exact branch guards
//! - Part C (§09): Fixed-width QF_BV bitvector refutation + counterexamples, pure-predicate reuse,
//!   and comptime template macro source-span preservation
//! - Part D (§16): Transparent tiered verification receipts (`module_breakdown`, `function_breakdown`,
//!   `trust_boundaries`, non-conflation across heterogeneous layers)

use taut_syntax::parse;
use taut_verify::{check_program, check_program_strict_overflow};

fn check_src(src: &str) -> taut_verify::CheckReport {
    let mut prog = parse(src).expect("parse fixture");
    taut_syntax::comptime::expand_comptime_and_macros(&mut prog).expect("expand comptime");
    check_program(&prog)
}

fn check_src_strict(src: &str) -> taut_verify::CheckReport {
    let mut prog = parse(src).expect("parse fixture");
    taut_syntax::comptime::expand_comptime_and_macros(&mut prog).expect("expand comptime");
    check_program_strict_overflow(&prog)
}

#[test]
fn part_b_nested_opaque_full_direct_passes_zero_v1004() {
    let src = r#"
import std.verify

@verify.opaque
pub pure fn min(a Int, b Int) Int
    ensures result <= a && result <= b
    ensures result == a || result == b
{ if a <= b { a } else { b } }

@verify.opaque
pub pure fn max(a Int, b Int) Int
    ensures result >= a && result >= b
    ensures result == a || result == b
{ if a >= b { a } else { b } }

pub pure fn batch(load Int, n Int) Int
    requires 0 <= load && load <= 100
    requires 1 <= n && n <= 64
    ensures 1 <= result && result <= 64
    ensures load < 30 => (result <= n && result <= 8 && (result == n || result == 8))
    ensures (30 <= load && load < 80) => (8 <= result && result <= 32)
    ensures (30 <= load && load < 80 && n < 8) => result == 8
    ensures (30 <= load && load < 80 && 8 <= n && n <= 32) => result == n
    ensures (30 <= load && load < 80 && n > 32) => result == 32
    ensures load >= 80 => (result >= n && result >= 32 && (result == n || result == 32))
{
    if load < 30 {
        min(n, 8)
    } else if load < 80 {
        min(max(n, 8), 32)
    } else {
        max(n, 32)
    }
}
"#;
    let rep = check_src(src);
    assert!(
        rep.ok && rep.diagnostics.is_empty(),
        "opaqueFull must pass with 0 diagnostics, got: {:#?}",
        rep.diagnostics
    );
}

#[test]
fn part_b_nested_opaque_split_passes() {
    let src = r#"
import std.verify

@verify.opaque
pub pure fn min(a Int, b Int) Int
    ensures result <= a && result <= b
    ensures result == a || result == b
{ if a <= b { a } else { b } }

@verify.opaque
pub pure fn max(a Int, b Int) Int
    ensures result >= a && result >= b
    ensures result == a || result == b
{ if a >= b { a } else { b } }

pub pure fn batch(load Int, n Int) Int
    requires 0 <= load && load <= 100
    requires 1 <= n && n <= 64
    ensures 1 <= result && result <= 64
    ensures load < 30 => (result <= n && result <= 8 && (result == n || result == 8))
    ensures (30 <= load && load < 80) => (8 <= result && result <= 32)
    ensures (30 <= load && load < 80 && n < 8) => result == 8
    ensures (30 <= load && load < 80 && 8 <= n && n <= 32) => result == n
    ensures (30 <= load && load < 80 && n > 32) => result == 32
    ensures load >= 80 => (result >= n && result >= 32 && (result == n || result == 32))
{
    let lo = min(n, 8)
    let hi = max(n, 32)
    let mid = min(max(n, 8), 32)
    if load < 30 { lo } else if load < 80 { mid } else { hi }
}
"#;
    let rep = check_src(src);
    assert!(
        rep.ok && rep.diagnostics.is_empty(),
        "opaqueFullSplit must pass, got: {:#?}",
        rep.diagnostics
    );
}

#[test]
fn part_b_nested_opaque_bad_threshold_refuted_with_genuine_counterexample() {
    // Both direct nested AND split forms with the `load <= 80` bug MUST be refuted with a genuine
    // counterexample where `load = 80` and `n < 32`, yielding `result = max(n, 8) < 32`!
    for body in [
        "if load < 30 { min(n, 8) } else if load <= 80 { min(max(n, 8), 32) } else { max(n, 32) }",
        "let lo = min(n, 8)\nlet hi = max(n, 32)\nlet mid = min(max(n, 8), 32)\nif load < 30 { lo } else if load <= 80 { mid } else { hi }",
    ] {
        let src = format!(
            r#"
import std.verify

@verify.opaque
pub pure fn min(a Int, b Int) Int
    ensures result <= a && result <= b
    ensures result == a || result == b
{{ if a <= b {{ a }} else {{ b }} }}

@verify.opaque
pub pure fn max(a Int, b Int) Int
    ensures result >= a && result >= b
    ensures result == a || result == b
{{ if a >= b {{ a }} else {{ b }} }}

pub pure fn batch(load Int, n Int) Int
    requires 0 <= load && load <= 100
    requires 1 <= n && n <= 64
    ensures 1 <= result && result <= 64
    ensures load < 30 => (result <= n && result <= 8 && (result == n || result == 8))
    ensures (30 <= load && load < 80) => (8 <= result && result <= 32)
    ensures (30 <= load && load < 80 && n < 8) => result == 8
    ensures (30 <= load && load < 80 && 8 <= n && n <= 32) => result == n
    ensures (30 <= load && load < 80 && n > 32) => result == 32
    ensures load >= 80 => (result >= n && result >= 32 && (result == n || result == 32))
{{
    {}
}}
"#,
            body
        );
        let rep = check_src(&src);
        assert!(!rep.ok, "bad threshold must be refuted for body: {}", body);
        assert_eq!(
            rep.diagnostics.len(),
            1,
            "expected exactly 1 V1004 diagnostic, got: {:#?}",
            rep.diagnostics
        );
        let d = &rep.diagnostics[0];
        assert_eq!(d.code, "V1004", "expected V1004, got: {:#?}", d);
        let load: i64 = d
            .counterexample
            .get("load")
            .expect("counterexample must include `load`")
            .parse()
            .expect("parse load");
        let n: i64 = d
            .counterexample
            .get("n")
            .expect("counterexample must include `n`")
            .parse()
            .expect("parse n");
        let result: i64 = d
            .counterexample
            .get("result")
            .expect("counterexample must include `result`")
            .parse()
            .expect("parse result");
        assert_eq!(load, 80, "counterexample must hit the exact load == 80 bug");
        assert!((1..=64).contains(&n), "n must satisfy precondition");
        let expected_buggy = n.max(8).min(32);
        assert_eq!(
            result, expected_buggy,
            "counterexample result must satisfy callee min/max contracts (load={}, n={}, result={})",
            load, n, result
        );
        assert!(
            result < 32,
            "counterexample must genuinely violate `load >= 80 => result >= 32`"
        );
    }
}

#[test]
fn part_b_branch_guarded_precondition_call_never_hoisted() {
    // `safe_div` has a strict precondition `requires d > 0` and postcondition `ensures result >= 0`.
    // Calling it inside `if d > 0 { safe_div(x, d) } else { 0 }` MUST:
    //   1. Pass (never hoist `safe_div(x, d)` out of `d > 0`), and
    //   2. Catch an unguarded bug `if d >= 0 { safe_div(x, d) } else { 0 }` (fails `requires d > 0`)!
    let ok_src = r#"
import std.verify

@verify.opaque
pub pure fn safe_div(a Int, d Int) Int
    requires a >= 0
    requires d > 0
    ensures result >= 0 && result <= a
{ a / d }

@verify.opaque
pub pure fn bump(x Int) Int
    requires 0 <= x && x <= 1000
    ensures result == x + 1
{ x + 1 }

pub pure fn guarded_nested(x Int, d Int) Int
    requires 0 <= x && x <= 100
    requires -10 <= d && d <= 10
    ensures d > 0 => (result >= 1 && result <= x + 1)
    ensures d <= 0 => result == 0
{
    if d > 0 {
        bump(safe_div(x, d))
    } else {
        0
    }
}
"#;
    let rep_ok = check_src_strict(ok_src);
    assert!(
        rep_ok.ok && rep_ok.diagnostics.is_empty(),
        "branch-guarded nested call with precondition must pass, got: {:#?}",
        rep_ok.diagnostics
    );

    // Negative control: `d >= 0` allows `d == 0`, so `safe_div(x, d)` precondition MUST fail!
    let bad_src = ok_src.replace("if d > 0 {", "if d >= 0 {");
    let rep_bad = check_src_strict(&bad_src);
    assert!(
        !rep_bad.ok
            && rep_bad
                .diagnostics
                .iter()
                .any(|d| d.code == "E0440" || d.code == "E0441"),
        "unguarded d == 0 branch must reject `requires d > 0`, got: {:#?}",
        rep_bad.diagnostics
    );
}

#[test]
fn part_b_short_circuit_and_nested_let_in_branch_preserve_evaluation_order() {
    let src = r#"
import std.verify

@verify.opaque
pub pure fn safe_div(a Int, d Int) Int
    requires a >= 0
    requires d > 0
    ensures result >= 0 && result <= a
{ a / d }

@verify.opaque
pub pure fn min(a Int, b Int) Int
    ensures result <= a && result <= b
    ensures result == a || result == b
{ if a <= b { a } else { b } }

@verify.opaque
pub pure fn max(a Int, b Int) Int
    ensures result >= a && result >= b
    ensures result == a || result == b
{ if a >= b { a } else { b } }

pub pure fn short_circuit_check(x Int, d Int) Bool
    requires 0 <= x && x <= 100
    ensures result => d > 0
{
    d > 0 && safe_div(x, d) >= 0
}

pub pure fn branch_local_let_clamp(load Int, n Int) Int
    requires 0 <= load && load <= 100
    requires 1 <= n && n <= 64
    ensures (30 <= load && load < 80) => (8 <= result && result <= 32)
{
    if load < 30 {
        min(n, 8)
    } else if load < 80 {
        let lower = max(n, 8)
        min(lower, 32)
    } else {
        max(n, 32)
    }
}
"#;
    let rep = check_src(src);
    assert!(
        rep.ok && rep.diagnostics.is_empty(),
        "short-circuit & branch-local let nested opaque calls must pass, got: {:#?}",
        rep.diagnostics
    );
}

#[test]
fn part_c_arm64_encoder_baseline_and_mutations_refuted_with_concrete_qfbv_counterexamples() {
    let baseline = r#"
pub type Reg = Int where 0 <= self && self <= 31

pub pure fn a64_sub_reg(is64 Bool, set_flags Bool, rd Reg, rn Reg, rm Reg) UInt32
    ensures (((result as Int) >> 31) & 1) == (is64 as Int)
    ensures (((result as Int) >> 29) & 1) == (set_flags as Int)
    ensures (((result as Int) >> 16) & 31) == rm
    ensures (((result as Int) >> 5) & 31) == rn
    ensures ((result as Int) & 31) == rd
    ensures ((result as Int) & 0x5FE0FC00) == 0x4B000000
{
    pack_bits[UInt32](
        31: is64,
        30: true,
        29: set_flags,
        28..24: 0x0B,
        23..22: 0,
        21: false,
        20..16: rm,
        15..10: 0,
        9..5: rn,
        4..0: rd,
    )
}
"#;
    let rep_base = check_src_strict(baseline);
    assert!(
        rep_base.ok && rep_base.diagnostics.is_empty(),
        "arm64 baseline must pass, got: {:#?}",
        rep_base.diagnostics
    );

    // 1. Register-swap mutation (`4..0: rn` instead of `4..0: rd`) -> refuted with exact CE!
    let reg_swap = baseline.replace("4..0: rd,", "4..0: rn,");
    let rep_reg = check_src_strict(&reg_swap);
    assert!(!rep_reg.ok, "reg-swap mutation must be refuted");
    let d_reg = rep_reg
        .diagnostics
        .iter()
        .find(|d| d.code == "V1004")
        .expect("reg-swap must emit V1004 (not V1005 unknown)");
    let rd: i64 = d_reg.counterexample.get("rd").expect("CE rd").parse().unwrap();
    let rn: i64 = d_reg.counterexample.get("rn").expect("CE rn").parse().unwrap();
    let res: i64 = d_reg.counterexample.get("result").expect("CE result").parse().unwrap();
    assert!((0..=31).contains(&rd) && (0..=31).contains(&rn));
    assert_ne!(rd, rn, "reg-swap CE must witness rd != rn");
    assert_eq!(res & 31, rn, "mutated result low 5 bits must match rn");
    assert_ne!(res & 31, rd, "mutated result must genuinely violate `result & 31 == rd`");

    // 2. Bool-swap mutation (`31: set_flags` instead of `31: is64`) -> refuted with exact CE!
    let bool_swap = baseline.replace("31: is64,", "31: set_flags,");
    let rep_bool = check_src_strict(&bool_swap);
    assert!(!rep_bool.ok, "bool-swap mutation must be refuted");
    let d_bool = rep_bool
        .diagnostics
        .iter()
        .find(|d| d.code == "V1004")
        .expect("bool-swap must emit V1004 (not V1005 unknown)");
    let is64 = d_bool.counterexample.get("is64").expect("CE is64");
    let set_flags = d_bool.counterexample.get("set_flags").expect("CE set_flags");
    let bres: i64 = d_bool.counterexample.get("result").expect("CE result").parse().unwrap();
    assert_ne!(is64, set_flags, "bool-swap CE must witness is64 != set_flags");
    let bit31 = (bres >> 31) & 1;
    let is64_int = if is64 == "true" { 1 } else { 0 };
    assert_ne!(bit31, is64_int, "mutated result bit 31 must violate `is64` contract");

    // 3. Fixed-bit mutation (`30: false` instead of `30: true`) -> refuted!
    let fixed_bit = baseline.replace("30: true,", "30: false,");
    let rep_fixed = check_src_strict(&fixed_bit);
    assert!(
        !rep_fixed.ok && rep_fixed.diagnostics.iter().any(|d| d.code == "V1004"),
        "fixed-bit mutation must emit V1004, got: {:#?}",
        rep_fixed.diagnostics
    );
}

#[test]
fn part_c_pure_boolean_predicate_helper_verifies_and_refutes_identically_to_inline() {
    let src = r#"
pub type Reg = Int where 0 <= self && self <= 31

pure fn reg_form(w UInt32, wide Bool, flags Bool, rd Reg, rn Reg, rm Reg) Bool {
    (((w as Int) >> 31) & 1) == (wide as Int) &&
    (((w as Int) >> 29) & 1) == (flags as Int) &&
    (((w as Int) >> 16) & 31) == rm &&
    (((w as Int) >> 5) & 31) == rn &&
    ((w as Int) & 31) == rd
}

pub pure fn a64_add_reg(is64 Bool, set_flags Bool, rd Reg, rn Reg, rm Reg) UInt32
    ensures reg_form(result, is64, set_flags, rd, rn, rm)
{
    pack_bits[UInt32](
        31: is64,
        30: false,
        29: set_flags,
        28..24: 0x0B,
        23..22: 0,
        21: false,
        20..16: rm,
        15..10: 0,
        9..5: rn,
        4..0: rd,
    )
}

pub pure fn a64_sub_reg(is64 Bool, set_flags Bool, rd Reg, rn Reg, rm Reg) UInt32
    ensures reg_form(result, is64, set_flags, rd, rn, rm)
{
    pack_bits[UInt32](
        31: is64,
        30: true,
        29: set_flags,
        28..24: 0x0B,
        23..22: 0,
        21: false,
        20..16: rm,
        15..10: 0,
        9..5: rn,
        4..0: rd,
    )
}
"#;
    let rep_ok = check_src_strict(src);
    assert!(
        rep_ok.ok && rep_ok.diagnostics.is_empty(),
        "shared pure predicate helper must verify cleanly, got: {:#?}",
        rep_ok.diagnostics
    );

    // Mutate `a64_add_reg` (`4..0: rn` instead of `4..0: rd`): MUST refute via QF_BV with concrete CE!
    let bad_src = src.replacen("4..0: rd,", "4..0: rn,", 1);
    let rep_bad = check_src_strict(&bad_src);
    assert!(!rep_bad.ok, "mutated pure-predicate caller must be refuted");
    let d = rep_bad
        .diagnostics
        .iter()
        .find(|d| d.code == "V1004")
        .expect("mutated pure-predicate caller must emit V1004 with CE (not V1005 unknown)");
    assert!(
        d.counterexample.contains_key("rd") && d.counterexample.contains_key("rn"),
        "expected concrete rd/rn counterexample, got: {:?}",
        d.counterexample
    );
}

#[test]
fn part_c_comptime_text_macro_preserves_call_site_span_not_line_1() {
    let src = r#"pub type Reg = Int where 0 <= self && self <= 31

comptime fn reg_form(types List[TypeInfo]) Text {
    """
    ((($0 as Int) >> 31) & 1) == ($1 as Int) &&
    ((($0 as Int) >> 30) & 1) == $2 &&
    ((($0 as Int) >> 29) & 1) == ($3 as Int) &&
    ((($0 as Int) >> 21) & 255) == 88 &&
    ((($0 as Int) >> 16) & 31) == $6 &&
    ((($0 as Int) >> 10) & 63) == 0 &&
    ((($0 as Int) >> 5) & 31) == $5 &&
    (($0 as Int) & 31) == $4
    """
}

pub pure fn a64_add_reg(is64 Bool, set_flags Bool, rd Reg, rn Reg, rm Reg) UInt32
    ensures reg_form!(result, is64, 0, set_flags, rd, rn, rm)
{
    pack_bits[UInt32](
        31: is64,
        30: true,
        29: set_flags,
        28..24: 0x0B,
        23..22: 0,
        21: false,
        20..16: rm,
        15..10: 0,
        9..5: rn,
        4..0: rd,
    )
}
"#;
    let rep = check_src_strict(src);
    assert!(!rep.ok, "flipped bit-30 macro contract must fail");
    let d = rep
        .diagnostics
        .iter()
        .find(|d| d.code == "V1004")
        .expect("expected V1004");
    assert_eq!(
        d.span.line, 17,
        "macro diagnostic span MUST point to `ensures reg_form!(...)` at line 17 (never line 1!), got: {:?}",
        d.span
    );
    let snippet = &src[d.span.start..d.span.end];
    assert!(
        snippet.contains("reg_form!"),
        "span slice must point to macro call site, got: {:?}",
        snippet
    );
}

