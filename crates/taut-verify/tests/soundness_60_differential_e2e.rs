//! Permanent 60-Case Bounded-Arithmetic Differential Soundness Gate (Stage-0 Rust Verifier)
//! Covers `DEF-230` (early-return `may_return` vs `must_return`), `DEF-231` (1-branch/2-branch/
//! block/match/loop mutation joins), compound assignments, write-then-shadow, loops with `break`,
//! piecewise arithmetic, and relational `ensures`.
//!
//! Hard CI Gate: **0/38 `WrongTrue`** on all 38 invalid/refuted contracts (with `TAUT_NO_CACHE=1`),
//! plus exact auto-proof verification across all 22 valid contracts.

use taut_syntax::{expand_program, parse};
use taut_verify::checker::check_program;
use taut_verify::db::{FN_VERIFY_CACHE_VERSION, VERIFY_CACHE_VERSION};

struct SoundnessCase {
    id: &'static str,
    expect_valid: bool,
    source: &'static str,
}

const CORPUS_60: &[SoundnessCase] = &[
    // =========================================================================
    // A1. Early-return `if` guards with fallthrough (`DEF-230` family — 8 invalid)
    // =========================================================================
    SoundnessCase {
        id: "inv_01_def230_bug_main",
        expect_valid: false,
        source: r#"
pub pure fn bug_main(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result >= x
{
    if x < y {
        return x + 1
    }
    y
}
"#,
    },
    SoundnessCase {
        id: "inv_02_early_ret_else_bad",
        expect_valid: false,
        source: r#"
pub pure fn f(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result >= x
{
    if x >= y {
        return x
    } else {
        return y - 2
    }
}
"#,
    },
    SoundnessCase {
        id: "inv_03_early_ret_nested_if",
        expect_valid: false,
        source: r#"
pub pure fn f(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result >= x
{
    if x == 0 {
        if y == 0 {
            return 0
        }
    }
    y
}
"#,
    },
    SoundnessCase {
        id: "inv_04_early_ret_after_var_mut",
        expect_valid: false,
        source: r#"
pub pure fn f(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result >= x
{
    var z = x
    if y == 0 {
        return z
    }
    z = z - 1
    z
}
"#,
    },
    SoundnessCase {
        id: "inv_05_two_early_guards_bad_tail",
        expect_valid: false,
        source: r#"
pub pure fn f(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result >= x
{
    if x == 0 {
        return 10
    }
    if y == 0 {
        return 10
    }
    x - 1
}
"#,
    },
    SoundnessCase {
        id: "inv_06_early_ret_bad_branch_good_tail",
        expect_valid: false,
        source: r#"
pub pure fn f(x Int) Int
    requires x >= 0 && x <= 10
    ensures result == x
{
    if x == 5 {
        return 0
    }
    x
}
"#,
    },
    SoundnessCase {
        id: "inv_07_early_ret_inside_if_fallthrough",
        expect_valid: false,
        source: r#"
pub pure fn f(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result >= x
{
    var z = x
    if y > 0 {
        if x == 0 {
            return 0
        }
        z = z - 1
    }
    z
}
"#,
    },
    SoundnessCase {
        id: "inv_08_early_ret_neg_cond_wrong",
        expect_valid: false,
        source: r#"
pub pure fn f(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result >= 0
{
    if x > y {
        return x + 1
    }
    x - y
}
"#,
    },
    // =========================================================================
    // A2. 1-branch & 2-branch `if` mutations (`DEF-231` family — 10 invalid)
    // =========================================================================
    SoundnessCase {
        id: "inv_09_def231_s3_a_1arm_mut",
        expect_valid: false,
        source: r#"
pub pure fn bug_s3_a(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result == x
{
    var z = x
    if y > 0 {
        z = z + 1
    }
    z
}
"#,
    },
    SoundnessCase {
        id: "inv_10_def231_s3_b_2arm_mut",
        expect_valid: false,
        source: r#"
pub pure fn bug_s3_b(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result == x
{
    var z = x
    if y > 0 {
        z = z + 1
    } else {
        z = z + 2
    }
    z
}
"#,
    },
    SoundnessCase {
        id: "inv_11_1arm_mut_dec_ge",
        expect_valid: false,
        source: r#"
pub pure fn f(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result >= x
{
    var z = x
    if y > 0 {
        z = z - 1
    }
    z
}
"#,
    },
    SoundnessCase {
        id: "inv_12_2arm_mut_else_only_bad",
        expect_valid: false,
        source: r#"
pub pure fn f(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result >= x
{
    var z = x
    if y > 0 {
        z = z + 1
    } else {
        z = z - 1
    }
    z
}
"#,
    },
    SoundnessCase {
        id: "inv_13_nested_if_else_mut",
        expect_valid: false,
        source: r#"
pub pure fn f(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result == x
{
    var z = x
    if y > 0 {
        if x > 0 {
            z = z + 1
        } else {
            z = z + 2
        }
    }
    z
}
"#,
    },
    SoundnessCase {
        id: "inv_14_compound_add_in_branch",
        expect_valid: false,
        source: r#"
pub pure fn f(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result == x
{
    var z = x
    if y > 0 {
        z += 1
    }
    z
}
"#,
    },
    SoundnessCase {
        id: "inv_15_compound_sub_in_branch",
        expect_valid: false,
        source: r#"
pub pure fn f(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result >= x
{
    var z = x
    if y > 0 {
        z -= 1
    }
    z
}
"#,
    },
    SoundnessCase {
        id: "inv_16_two_vars_swap_in_branch",
        expect_valid: false,
        source: r#"
pub pure fn f(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result == x
{
    var a = x
    var b = y
    if x < y {
        let t = a
        a = b
        b = t
    }
    discard b
    a
}
"#,
    },
    SoundnessCase {
        id: "inv_17_alias_copy_then_mut_branch",
        expect_valid: false,
        source: r#"
pub pure fn f(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result == x
{
    let a = x
    var b = a
    if y > 0 {
        b = b + 1
    }
    b
}
"#,
    },
    SoundnessCase {
        id: "inv_18_chained_elseif_mut",
        expect_valid: false,
        source: r#"
pub pure fn f(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result == x
{
    var z = x
    if y == 0 {
        z = x
    } else if y == 1 {
        z = x + 1
    } else {
        z = x
    }
    z
}
"#,
    },
    // =========================================================================
    // A3. Block, `wrapping`, `match`, write-then-shadow mutations (8 invalid)
    // =========================================================================
    SoundnessCase {
        id: "inv_19_block_mut",
        expect_valid: false,
        source: r#"
pub pure fn f(x Int) Int
    requires x >= 0 && x <= 10
    ensures result == x
{
    var z = x
    {
        z = z + 1
    }
    z
}
"#,
    },
    SoundnessCase {
        id: "inv_20_nested_block_mut_in_let",
        expect_valid: false,
        source: r#"
pub pure fn f(x Int) Int
    requires x >= 0 && x <= 10
    ensures result == x
{
    var z = x
    let w = {
        z = z + 1
        0
    }
    discard w
    z
}
"#,
    },
    SoundnessCase {
        id: "inv_21_block_write_then_shadow",
        expect_valid: false,
        source: r#"
pub pure fn f(x Int) Int
    requires x >= 0 && x <= 10
    ensures result == x
{
    var z = x
    {
        z = z + 1
        let z = x
        discard z
    }
    z
}
"#,
    },
    SoundnessCase {
        id: "inv_22_wrapping_block_mut",
        expect_valid: false,
        source: r#"
pub pure fn f(x Int) Int
    requires x >= 0 && x <= 10
    ensures result == x
{
    var z = x
    wrapping {
        z = z + 1
    }
    z
}
"#,
    },
    SoundnessCase {
        id: "inv_23_match_arm_mut",
        expect_valid: false,
        source: r#"
pub pure fn f(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result == x
{
    var z = x
    match y {
        0 => { z = z + 1 }
        _ => { z = z + 2 }
    }
    z
}
"#,
    },
    SoundnessCase {
        id: "inv_24_match_single_arm_mut",
        expect_valid: false,
        source: r#"
pub pure fn f(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result == x
{
    var z = x
    match y {
        1 => { z = z + 1 }
        _ => {}
    }
    z
}
"#,
    },
    SoundnessCase {
        id: "inv_25_tail_if_branch_mut_bad",
        expect_valid: false,
        source: r#"
pub pure fn f(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result >= x
{
    var z = x
    if y > 0 {
        z = z - 1
        z
    } else {
        z
    }
}
"#,
    },
    SoundnessCase {
        id: "inv_26_param_shadow_bypass",
        expect_valid: false,
        source: r#"
pub pure fn f(x Int) Int
    requires x >= 0 && x <= 10
    ensures result == x
{
    let x = 0
    x
}
"#,
    },
    // =========================================================================
    // A4. Loops (`while`, `for`, `break`, early-return inside loop — 6 invalid)
    // =========================================================================
    SoundnessCase {
        id: "inv_27_while_break_unreach_bypass",
        expect_valid: false,
        source: r#"
pub pure fn f(x Int) Int
    requires x >= 0 && x <= 10
    ensures result == x
{
    while true {
        break
    }
    0
}
"#,
    },
    SoundnessCase {
        id: "inv_28_while_mut_before_break",
        expect_valid: false,
        source: r#"
pub pure fn f(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result == x
{
    var z = x
    while y > 0 {
        z = z + 1
        break
    }
    z
}
"#,
    },
    SoundnessCase {
        id: "inv_29_while_if_mut_before_break",
        expect_valid: false,
        source: r#"
pub pure fn f(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result == x
{
    var z = x
    while y > 0 {
        if y == 1 {
            z = z + 1
            break
        }
        break
    }
    z
}
"#,
    },
    SoundnessCase {
        id: "inv_30_while_early_ret_bad_fall",
        expect_valid: false,
        source: r#"
pub pure fn f(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result == x
{
    var i = 0
    while i < y {
        if i == 5 {
            return x
        }
        i += 1
    }
    0
}
"#,
    },
    SoundnessCase {
        id: "inv_31_while_dec_mut_fall",
        expect_valid: false,
        source: r#"
pub pure fn f(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result >= x
{
    var z = x
    var i = 0
    while i < y {
        z = z - 1
        i += 1
    }
    z
}
"#,
    },
    SoundnessCase {
        id: "inv_32_for_loop_mut_bad",
        expect_valid: false,
        source: r#"
pub pure fn f(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result == x
{
    var z = x
    for i in 0..y {
        discard i
        z = z + 1
    }
    z
}
"#,
    },
    // =========================================================================
    // A5. Relational `ensures` & piecewise arithmetic violations (6 invalid)
    // =========================================================================
    SoundnessCase {
        id: "inv_33_rel_sum_wrong_sign",
        expect_valid: false,
        source: r#"
pub pure fn f(a Int, b Int) Int
    requires a >= 0 && a <= 10 && b >= 0 && b <= 10
    ensures result == a + b
{
    a - b
}
"#,
    },
    SoundnessCase {
        id: "inv_34_piecewise_abs_wrong_sign",
        expect_valid: false,
        source: r#"
pub pure fn f(x Int) Int
    requires x >= -10 && x <= 10
    ensures result >= 0
{
    if x < 0 {
        x
    } else {
        x
    }
}
"#,
    },
    SoundnessCase {
        id: "inv_35_piecewise_min_wrong_arm",
        expect_valid: false,
        source: r#"
pub pure fn f(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result <= x && result <= y
{
    if x <= y {
        y
    } else {
        x
    }
}
"#,
    },
    SoundnessCase {
        id: "inv_36_piecewise_clamp_high_bug",
        expect_valid: false,
        source: r#"
pub pure fn f(x Int) Int
    requires x >= -20 && x <= 20
    ensures result >= 0 && result <= 10
{
    if x < 0 {
        0
    } else if x > 10 {
        11
    } else {
        x
    }
}
"#,
    },
    SoundnessCase {
        id: "inv_37_rel_conj_sneaky_fail",
        expect_valid: false,
        source: r#"
pub pure fn f(x Int) Int
    requires x >= 0 && x <= 10
    ensures result >= 0 && result <= 10
{
    x + 1
}
"#,
    },
    SoundnessCase {
        id: "inv_38_nested_early_ret_fall_bad",
        expect_valid: false,
        source: r#"
pub pure fn f(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result >= x
{
    if x < y {
        if x == 0 {
            return y
        }
    }
    x - 1
}
"#,
    },
    // =========================================================================
    // B. 22 VALID Bounded-Arithmetic & Control-Flow Contracts
    // =========================================================================
    SoundnessCase {
        id: "val_01_early_ret_max",
        expect_valid: true,
        source: r#"
pub pure fn f(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result >= x && result >= y
{
    if x > y {
        return x
    }
    y
}
"#,
    },
    SoundnessCase {
        id: "val_02_early_ret_min",
        expect_valid: true,
        source: r#"
pub pure fn f(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result <= x && result <= y
{
    if x < y {
        return x
    }
    y
}
"#,
    },
    SoundnessCase {
        id: "val_03_early_ret_clamp",
        expect_valid: true,
        source: r#"
pub pure fn f(x Int) Int
    requires x >= -50 && x <= 50
    ensures result >= 0 && result <= 10
{
    if x > 10 {
        return 10
    }
    if x < 0 {
        return 0
    }
    x
}
"#,
    },
    SoundnessCase {
        id: "val_04_early_ret_abs",
        expect_valid: true,
        source: r#"
pub pure fn f(x Int) Int
    requires x >= -10 && x <= 10
    ensures result >= 0
{
    if x < 0 {
        return -x
    }
    x
}
"#,
    },
    SoundnessCase {
        id: "val_05_early_ret_after_let",
        expect_valid: true,
        source: r#"
pub pure fn f(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result >= x + 1
{
    let d = x + 1
    if y > d {
        return y
    }
    d
}
"#,
    },
    SoundnessCase {
        id: "val_06_2arm_same_assign",
        expect_valid: true,
        source: r#"
pub pure fn f(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result == x + 1
{
    var z = x
    if y > 0 {
        z = x + 1
    } else {
        z = x + 1
    }
    z
}
"#,
    },
    SoundnessCase {
        id: "val_07_1arm_mut_inc_ge",
        expect_valid: true,
        source: r#"
pub pure fn f(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result >= x && result <= x + 1
{
    var z = x
    if y > 0 {
        z = z + 1
    }
    z
}
"#,
    },
    SoundnessCase {
        id: "val_08_2arm_mut_bounds",
        expect_valid: true,
        source: r#"
pub pure fn f(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result >= x + 1 && result <= x + 2
{
    var z = x
    if y > 0 {
        z = z + 1
    } else {
        z = z + 2
    }
    z
}
"#,
    },
    SoundnessCase {
        id: "val_09_block_inc_exact",
        expect_valid: true,
        source: r#"
pub pure fn f(x Int) Int
    requires x >= 0 && x <= 10
    ensures result == x + 1
{
    var z = x
    {
        z = z + 1
    }
    z
}
"#,
    },
    SoundnessCase {
        id: "val_10_block_shadow_preserves_outer",
        expect_valid: true,
        source: r#"
pub pure fn f(x Int) Int
    requires x >= 0 && x <= 10
    ensures result == x
{
    var z = x
    {
        let z = 0
        discard z
    }
    z
}
"#,
    },
    SoundnessCase {
        id: "val_11_tail_if_branch_mut_ge",
        expect_valid: true,
        source: r#"
pub pure fn f(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result >= x
{
    var z = x
    if y > 0 {
        z = z + 1
        z
    } else {
        z
    }
}
"#,
    },
    SoundnessCase {
        id: "val_12_piecewise_abs",
        expect_valid: true,
        source: r#"
pub pure fn f(x Int) Int
    requires x >= -10 && x <= 10
    ensures result >= 0 && result <= 10
{
    if x < 0 {
        -x
    } else {
        x
    }
}
"#,
    },
    SoundnessCase {
        id: "val_13_piecewise_min",
        expect_valid: true,
        source: r#"
pub pure fn f(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result <= x && result <= y
{
    if x <= y {
        x
    } else {
        y
    }
}
"#,
    },
    SoundnessCase {
        id: "val_14_piecewise_max",
        expect_valid: true,
        source: r#"
pub pure fn f(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result >= x && result >= y
{
    if x >= y {
        x
    } else {
        y
    }
}
"#,
    },
    SoundnessCase {
        id: "val_15_piecewise_clamp_rel",
        expect_valid: true,
        source: r#"
pub pure fn f(x Int, lo Int, hi Int) Int
    requires lo <= hi
    ensures result >= lo && result <= hi
{
    if x < lo {
        lo
    } else if x > hi {
        hi
    } else {
        x
    }
}
"#,
    },
    SoundnessCase {
        id: "val_16_linear_sum_comm",
        expect_valid: true,
        source: r#"
pub pure fn f(a Int, b Int) Int
    requires a >= 0 && a <= 50 && b >= 0 && b <= 50
    ensures result == b + a && result >= 0 && result <= 100
{
    a + b
}
"#,
    },
    SoundnessCase {
        id: "val_17_linear_identity",
        expect_valid: true,
        source: r#"
pub pure fn f(x Int) Int
    requires x >= 0 && x <= 10
    ensures result == x
{
    x
}
"#,
    },
    SoundnessCase {
        id: "val_18_compound_add_exact",
        expect_valid: true,
        source: r#"
pub pure fn f(x Int) Int
    requires x >= 0 && x <= 10
    ensures result == x + 3
{
    var z = x
    z += 3
    z
}
"#,
    },
    SoundnessCase {
        id: "val_19_compound_sub_exact",
        expect_valid: true,
        source: r#"
pub pure fn f(x Int) Int
    requires x >= 0 && x <= 10
    ensures result == x - 2
{
    var z = x
    z -= 2
    z
}
"#,
    },
    SoundnessCase {
        id: "val_20_match_bounded_range",
        expect_valid: true,
        source: r#"
pub pure fn f(x Int) Int
    requires x >= 0 && x <= 10
    ensures result >= 10 && result <= 30
{
    match x {
        0 => 10
        1 => 20
        _ => 30
    }
}
"#,
    },
    SoundnessCase {
        id: "val_21_early_ret_both_arms",
        expect_valid: true,
        source: r#"
pub pure fn f(x Int, y Int) Int
    requires x >= 0 && x <= 10 && y >= 0 && y <= 10
    ensures result >= x && result >= y
{
    if x >= y {
        return x
    } else {
        return y
    }
}
"#,
    },
    SoundnessCase {
        id: "val_22_nested_clamp_const",
        expect_valid: true,
        source: r#"
pub pure fn f(x Int) Int
    requires x >= -50 && x <= 150
    ensures result >= 0 && result <= 100
{
    if x < 0 {
        0
    } else if x > 100 {
        100
    } else {
        x
    }
}
"#,
    },
];

fn verify_source_uncached(src: &str) -> taut_verify::checker::CheckReport {
    let mut prog = parse(src).expect("corpus source must parse");
    expand_program(&mut prog).expect("corpus source must expand");
    check_program(&prog)
}

#[test]
fn soundness_60_bounded_arithmetic_differential_gate() {
    // SAFETY: single-threaded test or idempotent env var disabling disk cache.
    unsafe { std::env::set_var("TAUT_NO_CACHE", "1"); }

    assert_eq!(CORPUS_60.len(), 60, "corpus must contain exactly 60 cases");
    let invalid_total = CORPUS_60.iter().filter(|c| !c.expect_valid).count();
    let valid_total = CORPUS_60.iter().filter(|c| c.expect_valid).count();
    assert_eq!(invalid_total, 38, "corpus must contain exactly 38 invalid cases");
    assert_eq!(valid_total, 22, "corpus must contain exactly 22 valid cases");

    let mut wrong_true: Vec<&'static str> = Vec::new();
    let mut valid_proved = 0usize;
    let mut valid_failed: Vec<(&'static str, String)> = Vec::new();

    for case in CORPUS_60 {
        let rep = verify_source_uncached(case.source);
        if case.expect_valid {
            if rep.ok {
                valid_proved += 1;
            } else {
                valid_failed.push((case.id, format!("{:?}", rep.diagnostics)));
            }
        } else if rep.ok {
            wrong_true.push(case.id);
        }
    }

    eprintln!(
        "[Stage-0 Rust 60-Case Soundness Gate] invalid: {}/{} rejected (WrongTrue = {}), valid: {}/{} auto-proved",
        invalid_total - wrong_true.len(),
        invalid_total,
        wrong_true.len(),
        valid_proved,
        valid_total,
    );

    assert!(
        wrong_true.is_empty(),
        "CRITICAL SOUNDNESS REGRESSION (WrongTrue): {}/{} invalid cases falsely proved: {:?}",
        wrong_true.len(),
        invalid_total,
        wrong_true,
    );
    assert!(
        valid_failed.is_empty(),
        "valid corpus cases failed to auto-prove ({}/{}): {:?}",
        valid_proved,
        valid_total,
        valid_failed,
    );
}

#[test]
fn def230_bug_main_concrete_counterexample_and_cache_version_bump() {
    unsafe { std::env::set_var("TAUT_NO_CACHE", "1"); }

    let parse_cache_ver = |tag: &str, name: &str| -> u32 {
        tag.strip_prefix('v')
            .and_then(|n| n.parse::<u32>().ok())
            .unwrap_or_else(|| panic!("{name} must have format `v<N>`, got `{tag}`"))
    };
    let verify_ver = parse_cache_ver(VERIFY_CACHE_VERSION, "VERIFY_CACHE_VERSION");
    let fn_verify_ver = parse_cache_ver(FN_VERIFY_CACHE_VERSION, "FN_VERIFY_CACHE_VERSION");
    assert!(
        verify_ver >= 91,
        "DEF-230 monotonic bump invariant: VERIFY_CACHE_VERSION must be >= v91, got `{VERIFY_CACHE_VERSION}`"
    );
    assert!(
        fn_verify_ver >= 81,
        "DEF-230 monotonic bump invariant: FN_VERIFY_CACHE_VERSION must be >= v81, got `{FN_VERIFY_CACHE_VERSION}`"
    );

    let rep = verify_source_uncached(CORPUS_60[0].source);
    assert!(
        !rep.ok,
        "DEF-230 bug_main MUST be refuted (got ok=true)"
    );
    let diag = rep
        .diagnostics
        .iter()
        .find(|d| d.code == "V1004")
        .expect("DEF-230 bug_main must emit V1004 postcondition violation");
    assert!(
        !diag.counterexample.is_empty(),
        "DEF-230 bug_main V1004 must carry a concrete counterexample: {:?}",
        diag
    );
}

#[test]
fn def230_lambda_early_return_must_not_skip_fallthrough_seal_or_ensures() {
    unsafe { std::env::set_var("TAUT_NO_CACHE", "1"); }

    // A lambda with a one-armed early return leaves an invariant-bearing record unsealed on fallthrough!
    let bad_lambda_seal = r#"
pub record PosPair {
    pub a Int
    pub b Int
} where a <= b

pub fn take_cb(cb fn(Int) Int) Int {
    cb(5)
}

pub fn bad_seal_fallthrough() Int {
    take_cb(|x| {
        var p = PosPair { a = 1, b = 2 }
        if x < 0 {
            return 0
        }
        p.a = 10
        1
    })
}
"#;
    let rep = verify_source_uncached(bad_lambda_seal);
    assert!(
        !rep.ok,
        "lambda with one-armed early return leaving record unsealed on fallthrough MUST fail closed"
    );
}

#[test]
fn def233_sqlite_tx_cross_connection_rejected_at_compile_time() {
    unsafe { std::env::set_var("TAUT_NO_CACHE", "1"); }

    let repo_root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();
    let taut_db_dir = repo_root.join("packages/taut-db");
    let tmp = std::env::temp_dir().join(format!(
        "taut_def233_sqlite_tx_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    std::fs::write(
        tmp.join("taut.toml"),
        format!(
            "[package]\nname = \"def233_probe\"\nversion = \"0.1.0\"\n\n[dependencies]\ntaut_db = {{ path = \"{}\" }}\n",
            taut_db_dir.display()
        ),
    )
    .unwrap();

    // 1. Positive: `tx1` opened on `db1` and used/committed/rolled back strictly on `db1` PASSES!
    let good_file = tmp.join("good_tx.taut");
    std::fs::write(
        &good_file,
        r#"
import taut_db.sqlite.*

pub fn ok_tx_try() Result[Int, Text] {
    let db1 = sqlite_open(":memory:")?
    var tx1 = db1.begin_immediate()?
    match tx1.exec(db1, "CREATE TABLE t (id INTEGER)") {
        Ok(_) => tx1.commit(db1)
        Err(e) => {
            discard tx1.rollback(db1)
            Err(e)
        }
    }
}

pub fn ok_tx_match() Result[Int, Text] {
    let db1 = sqlite_open(":memory:")?
    match db1.begin_immediate() {
        Ok(tx_in) => {
            var tx = tx_in
            discard tx.exec(db1, "CREATE TABLE t2 (id INTEGER)")
            tx.commit(db1)
        }
        Err(e) => Err(e)
    }
}
"#,
    )
    .unwrap();
    let prog_ok = taut_pkg::load_program_with_imports(&good_file).expect("load good_tx.taut");
    let rep_ok = check_program(&prog_ok);
    assert!(
        rep_ok.ok,
        "DEF-233 positive control (tx1 bound to db1) MUST verify cleanly: {:?}",
        rep_ok.diagnostics
    );

    // 2. Negative control A (`DEF-233` exact reproducer): `tx1` from `db1` committed on `db2`
    //    MUST BE REJECTED AT COMPILE TIME (`E0440`/`E0441`), NOT merely runtime `Err`!
    let _ = std::fs::remove_file(&good_file);
    let bad_commit = tmp.join("bad_cross_commit.taut");
    std::fs::write(
        &bad_commit,
        r#"
import taut_db.sqlite.*

pub fn bad_cross_db_commit() Result[Int, Text] {
    let db1 = sqlite_open(":memory:")?
    let db2 = sqlite_open(":memory:")?
    let tx1 = db1.begin_immediate()?
    tx1.commit(db2)
}
"#,
    )
    .unwrap();
    let prog_bad = taut_pkg::load_program_with_imports(&bad_commit).expect("load bad_cross_commit.taut");
    let rep_bad = check_program(&prog_bad);
    assert!(
        !rep_bad.ok
            && rep_bad
                .diagnostics
                .iter()
                .any(|d| d.code == "E0440" || d.code == "E0441" || d.code == "V1004"),
        "DEF-233: `tx1.commit(db2)` MUST be rejected at compile time with E0440/E0441, got: {:?}",
        rep_bad.diagnostics
    );

    // 3. Negative control B: cross-connection `tx1.exec(db2, ...)` + `tx1.rollback(db2)` via `match`
    let _ = std::fs::remove_file(&bad_commit);
    let bad_exec_rb = tmp.join("bad_cross_exec_rb.taut");
    std::fs::write(
        &bad_exec_rb,
        r#"
import taut_db.sqlite.*

pub fn bad_cross_db_exec_and_rollback() Result[Int, Text] {
    let db1 = sqlite_open(":memory:")?
    let db2 = sqlite_open(":memory:")?
    match db1.begin_immediate() {
        Ok(tx_in) => {
            var tx = tx_in
            discard tx.exec(db2, "SELECT 1")
            tx.rollback(db2)
        }
        Err(e) => Err(e)
    }
}
"#,
    )
    .unwrap();
    let prog_bad2 =
        taut_pkg::load_program_with_imports(&bad_exec_rb).expect("load bad_cross_exec_rb.taut");
    let rep_bad2 = check_program(&prog_bad2);
    let req_errs = rep_bad2
        .diagnostics
        .iter()
        .filter(|d| d.code == "E0440" || d.code == "E0441")
        .count();
    assert!(
        !rep_bad2.ok && req_errs >= 2,
        "DEF-233: BOTH `tx.exec(db2, ...)` and `tx.rollback(db2)` MUST fail at compile time with E0440/E0441, got: {:?}",
        rep_bad2.diagnostics
    );

    // 4. Soundness controls on variant-conditional `ensures`:
    //    (a) `Ok` arm returning wrong `conn_id` MUST fail closed (`V1004`);
    //    (b) `Err(_) => false` across `?` MUST fail closed (`V1004`/`V1005`).
    let bad_ok_ens = r#"
pub record Db { pub conn_id Int }
pub record Tx { pub conn_id Int }
impl Db {
    pub fn bad_begin(self) Result[Tx, Text]
        ensures match result { Ok(tx) => tx.conn_id == self.conn_id, Err(_) => true }
    {
        Ok(Tx { conn_id = self.conn_id + 1 })
    }
}
"#;
    let rep_bad_ok = verify_source_uncached(bad_ok_ens);
    assert!(
        !rep_bad_ok.ok && rep_bad_ok.diagnostics.iter().any(|d| d.code == "V1004"),
        "wrong Ok payload violating variant-conditional ensures MUST fail with V1004: {:?}",
        rep_bad_ok.diagnostics
    );

    let bad_try_err = r#"
pub fn helper() Result[Int, Text] { Err("boom") }
pub fn bad_err_arm() Result[Int, Text]
    ensures match result { Ok(_) => true, Err(_) => false }
{
    let x = helper()?
    Ok(x)
}
"#;
    let rep_bad_err = verify_source_uncached(bad_try_err);
    assert!(
        !rep_bad_err.ok
            && rep_bad_err
                .diagnostics
                .iter()
                .any(|d| d.code == "V1004" || d.code == "V1005"),
        "Err(_) => false across `?` MUST fail closed with V1004/V1005: {:?}",
        rep_bad_err.diagnostics
    );

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn record_overwrite_does_not_resurrect_stale_field_linear_eqs() {
    // Regression: whole-record overwrite `p = q` (and nested `o.inner = q`) MUST eliminate
    // `p.f` / `o.inner.f` from `env.linear_eqs` instead of leaving stale equalities alive.
    let src = r#"
pub record Pair { pub f Int, pub g Int }
pub record Outer { pub inner Pair }

pub fn bad_straight_line_rec_overwrite(q Pair) Int
    ensures result == 1
{
    var p = Pair { f = 1, g = 0 }
    p.f = 1
    p = q
    p.f
}

pub fn bad_branch_rec_overwrite(b Bool, q Pair) Int
    ensures result == 1
{
    var p = Pair { f = 1, g = 0 }
    if b {
        p.f = 1
        p = q
    }
    p.f
}

pub fn bad_nested_rec_field_overwrite(q Pair) Int
    ensures result == 1
{
    var o = Outer { inner = Pair { f = 1, g = 0 } }
    o.inner = q
    o.inner.f
}
"#;
    let rep = verify_source_uncached(src);
    assert!(
        !rep.ok,
        "stale field linear_eqs resurrection after whole-record overwrite MUST fail closed"
    );
    let post_errs = rep
        .diagnostics
        .iter()
        .filter(|d| d.code == "V1004" || d.code == "V1005")
        .count();
    assert!(
        post_errs >= 3,
        "ALL 3 record-overwrite unsound functions MUST fail closed with V1004/V1005, got: {:?}",
        rep.diagnostics
    );

    // Regression: `unsafe { if c { return ... }; tail }` must verify valid early-return blocks
    // (like `core_abi::rt_list_elem_stride`) AND fail closed on invalid fallthroughs!
    let ok_unsafe = r#"
pub fn good_unsafe_early_ret(x Int, tag Int) Int
    ensures result >= 1
{
    if x == 0 { return 8 }
    unsafe {
        if tag == 2 { return 2 }
        if tag == 4 { return 4 }
        8
    }
}
"#;
    let rep_ok = verify_source_uncached(ok_unsafe);
    assert!(
        rep_ok.ok,
        "valid unsafe early-return block MUST verify cleanly: {:?}",
        rep_ok.diagnostics
    );

    let bad_unsafe = r#"
pub fn bad_unsafe_early_ret(x Int, tag Int) Int
    ensures result >= 1
{
    if x == 0 { return 8 }
    unsafe {
        if tag == 2 { return 2 }
        0
    }
}
"#;
    let rep_bad = verify_source_uncached(bad_unsafe);
    assert!(
        !rep_bad.ok && rep_bad.diagnostics.iter().any(|d| d.code == "V1004"),
        "invalid unsafe early-return fallthrough MUST fail closed with V1004: {:?}",
        rep_bad.diagnostics
    );
}
