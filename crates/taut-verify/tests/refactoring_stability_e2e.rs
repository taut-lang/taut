//! Phase 4.2a Empirical Refactoring-Stability & Library-Boundary Propagation Probe Suite.
//!
//! Tests 5 equivalence-preserving refactoring families, each with BOTH:
//! - Equivalent valid forms (MUST ALL prove without extra `assert`s, `TAUT_NO_CACHE=1`), AND
//! - Paired buggy mutants (MUST ALL fail closed with `0 WrongTrue`!).
//!
//! Families:
//!   A — Extract Pure Helper Function (private unannotated, `pub pure fn`, 2-level chain,
//!       record-returning, multi-stmt early-return, local `var` pure helper, impl pure helper, record arg)
//!   B — Name Constants & Factor `let` Intermediates (top-level `const`, derived `const`,
//!       local `let`, midpoint `diff / 2`, boolean `let` guards, negated boolean guard)
//!   C — Reorder Equivalent Branches & Early-Return <-> `if/else` <-> `match` Equivalence
//!   D — Automatic Unmodified-Field Frame Preservation (zero manual `ensures self.b == old(self.b)`)
//!   E — Standard Library Collection Boundary Propagation (`List.push`, `List[Record].push`,
//!       `Bytes.push`, `Bytes.push_u32_le`, `Map.set`)

use taut_syntax::{expand_program, parse};
use taut_verify::{CheckConfig, CheckReport, check_program_with_config};

struct ProbeCase {
    id: &'static str,
    family: &'static str,
    expect_valid: bool,
    needs_std_imports: bool,
    source: &'static str,
}

fn verify_uncached(src: &str, needs_std_imports: bool) -> CheckReport {
    let prog = if needs_std_imports {
        let tmp = std::env::temp_dir().join(format!(
            "taut_refact_probe_{}_{}",
            std::process::id(),
            src.len() ^ (src.as_ptr() as usize)
        ));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).expect("mkdir tmp probe");
        let fpath = tmp.join("probe.taut");
        std::fs::write(&fpath, src).expect("write tmp probe");
        let loaded = taut_pkg::load_program_with_imports(&fpath).expect("load tmp probe");
        let _ = std::fs::remove_dir_all(&tmp);
        loaded
    } else {
        let mut p = parse(src).expect("parse probe source");
        p.source_files = vec!["refactoring_probe.taut".to_string()];
        expand_program(&mut p).expect("expand probe source");
        p
    };
    check_program_with_config(
        &prog,
        CheckConfig {
            bypass_fn_cache: true,
            ..CheckConfig::default()
        },
    )
}

fn diag_codes(rep: &CheckReport) -> Vec<String> {
    rep.diagnostics.iter().map(|d| d.code.clone()).collect()
}

fn run_family_cases(family_label: &str, cases: &[ProbeCase]) {
    unsafe {
        std::env::set_var("TAUT_NO_CACHE", "1");
    }
    let mut valid_ok = 0usize;
    let mut valid_total = 0usize;
    let mut invalid_rejected = 0usize;
    let mut invalid_total = 0usize;
    let mut valid_failures: Vec<(&str, Vec<String>, String)> = Vec::new();
    let mut wrong_trues: Vec<&str> = Vec::new();

    for c in cases {
        let rep = verify_uncached(c.source, c.needs_std_imports);
        let codes = diag_codes(&rep);
        if c.expect_valid {
            valid_total += 1;
            if rep.ok {
                valid_ok += 1;
                eprintln!("  [PASS valid  ] {}: {}", c.family, c.id);
            } else {
                let all_msgs: Vec<String> = rep
                    .diagnostics
                    .iter()
                    .map(|d| format!("{}: {} [cex={:?} notes={:?}]", d.code, d.message, d.counterexample, d.notes))
                    .collect();
                let first_msg = all_msgs.join(" | ");
                eprintln!("  [FAIL valid  ] {}: {} -> {:?} ({})", c.family, c.id, codes, first_msg);
                valid_failures.push((c.id, codes, first_msg));
            }
        } else {
            invalid_total += 1;
            if !rep.ok {
                invalid_rejected += 1;
                eprintln!("  [PASS mutant ] {}: {} rejected {:?}", c.family, c.id, codes);
            } else {
                eprintln!("  [WRONG_TRUE! ] {}: {} FALSELY PROVED!", c.family, c.id);
                wrong_trues.push(c.id);
            }
        }
    }

    eprintln!(
        "[{}] valid: {}/{} proved | mutants: {}/{} rejected (WrongTrue={})",
        family_label,
        valid_ok,
        valid_total,
        invalid_rejected,
        invalid_total,
        wrong_trues.len()
    );

    assert!(
        wrong_trues.is_empty(),
        "[{}] CRITICAL WrongTrue on mutants: {:?}",
        family_label,
        wrong_trues
    );
    assert!(
        valid_failures.is_empty(),
        "[{}] valid refactoring cases failed ({}/{}): {:?}",
        family_label,
        valid_ok,
        valid_total,
        valid_failures
    );
}

// =============================================================================
// Family A — Extract Pure Helper Function
// =============================================================================
const FAMILY_A_CASES: &[ProbeCase] = &[
    ProbeCase {
        id: "A1_inline_clamp_baseline",
        family: "A",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
pub pure fn clamp_inline(x Int, lo Int, hi Int) Int
    requires lo <= hi
    ensures result >= lo && result <= hi
{
    if x < lo { lo } else if x > hi { hi } else { x }
}
"#,
    },
    ProbeCase {
        id: "A2_extract_private_unannotated_helper_zero_ensures",
        family: "A",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
fn clamp_inner(x Int, lo Int, hi Int) Int {
    if x < lo { lo } else if x > hi { hi } else { x }
}

pub pure fn clamp_caller(x Int, lo Int, hi Int) Int
    requires lo <= hi
    ensures result >= lo && result <= hi
{
    clamp_inner(x, lo, hi)
}
"#,
    },
    ProbeCase {
        id: "A3_extract_pub_pure_helper_zero_ensures",
        family: "A",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
pub pure fn clamp_pub(x Int, lo Int, hi Int) Int {
    if x < lo { lo } else if x > hi { hi } else { x }
}

pub pure fn clamp_pub_caller(x Int, lo Int, hi Int) Int
    requires lo <= hi
    ensures result >= lo && result <= hi
{
    clamp_pub(x, lo, hi)
}
"#,
    },
    ProbeCase {
        id: "A4_extract_two_level_helper_chain_zero_ensures",
        family: "A",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
fn max2(a Int, b Int) Int {
    if a >= b { a } else { b }
}

fn min2(a Int, b Int) Int {
    if a <= b { a } else { b }
}

fn clamp_chain(x Int, lo Int, hi Int) Int {
    let at_least_lo = max2(x, lo)
    min2(at_least_lo, hi)
}

pub pure fn clamp_chain_caller(x Int, lo Int, hi Int) Int
    requires lo <= hi
    ensures result >= lo && result <= hi
{
    clamp_chain(x, lo, hi)
}
"#,
    },
    ProbeCase {
        id: "A5_extract_record_returning_helper_zero_ensures",
        family: "A",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
pub record SpanRange {
    pub lo Int
    pub hi Int
}

fn make_range(base Int, count Int) SpanRange {
    SpanRange { lo = base, hi = base + count }
}

pub pure fn range_caller(base Int, count Int) Int
    requires base >= 0 && base <= 1000 && count >= 0 && count <= 1000
    ensures result == count
{
    let r = make_range(base, count)
    ghost { assert r.lo <= r.hi }
    r.hi - r.lo
}
"#,
    },
    ProbeCase {
        id: "A6_extract_multi_stmt_early_return_helper_zero_ensures",
        family: "A",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
fn bounded_step(x Int, limit Int) Int {
    let next = x + 1
    if next > limit {
        return limit
    }
    if next < 0 {
        return 0
    }
    next
}

pub pure fn step_caller(x Int, limit Int) Int
    requires x >= 0 && x <= 100 && limit >= 0 && limit <= 100
    ensures result >= 0 && result <= limit
{
    bounded_step(x, limit)
}
"#,
    },
    ProbeCase {
        id: "A7_extract_helper_used_for_array_index_zero_ensures",
        family: "A",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
import std.verify

fn safe_slot(i Int, n Int) Int {
    if i < 0 {
        0
    } else if i >= n {
        n - 1
    } else {
        i
    }
}

@verify.checkfree
pub pure fn read_clamped(xs List[Int], i Int) Int
    requires len(xs) > 0
{
    let idx = safe_slot(i, len(xs))
    xs[idx]
}
"#,
    },
    ProbeCase {
        id: "A8_extract_local_var_mutating_pure_helper_zero_ensures",
        family: "A",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
fn clamp_var(x Int, lo Int, hi Int) Int {
    var r = x
    if r < lo {
        r = lo
    }
    if r > hi {
        r = hi
    }
    r
}

pub pure fn clamp_var_caller(x Int, lo Int, hi Int) Int
    requires lo <= hi
    ensures result >= lo && result <= hi
{
    clamp_var(x, lo, hi)
}
"#,
    },
    ProbeCase {
        id: "A9_extract_conditional_record_returning_helper_zero_ensures",
        family: "A",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
pub record SpanRange {
    pub lo Int
    pub hi Int
}

fn ordered_range(a Int, b Int) SpanRange {
    if a <= b {
        SpanRange { lo = a, hi = b }
    } else {
        SpanRange { lo = b, hi = a }
    }
}

pub pure fn ordered_range_caller(a Int, b Int) Int
    requires a >= 0 && a <= 1000 && b >= 0 && b <= 1000
    ensures result >= 0
{
    let r = ordered_range(a, b)
    ghost { assert r.lo <= r.hi }
    r.hi - r.lo
}
"#,
    },
    ProbeCase {
        id: "A10_extract_private_impl_pure_method_helper_zero_ensures",
        family: "A",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
pub record SpanRange {
    pub lo Int
    pub hi Int
}

impl SpanRange {
    fn width(self) Int {
        self.hi - self.lo
    }

    pub pure fn is_valid_width(self) Int
        requires self.lo <= self.hi && self.lo >= 0 && self.hi <= 1000
        ensures result >= 0
    {
        self.width()
    }
}
"#,
    },
    // Family A Mutants (MUST ALL fail closed)
    ProbeCase {
        id: "A_mut_1_private_helper_off_by_one",
        family: "A",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
fn clamp_inner_bad(x Int, lo Int, hi Int) Int {
    if x < lo { lo } else if x > hi { hi + 1 } else { x }
}

pub pure fn clamp_caller(x Int, lo Int, hi Int) Int
    requires lo <= hi && hi <= 1000
    ensures result >= lo && result <= hi
{
    clamp_inner_bad(x, lo, hi)
}
"#,
    },
    ProbeCase {
        id: "A_mut_2_pub_pure_helper_off_by_one",
        family: "A",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
pub pure fn clamp_pub_bad(x Int, lo Int, hi Int) Int {
    if x < lo { lo - 1 } else if x > hi { hi } else { x }
}

pub pure fn clamp_pub_caller(x Int, lo Int, hi Int) Int
    requires lo >= 0 && lo <= hi && hi <= 1000
    ensures result >= lo && result <= hi
{
    clamp_pub_bad(x, lo, hi)
}
"#,
    },
    ProbeCase {
        id: "A_mut_3_two_level_leaf_off_by_one",
        family: "A",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
fn max2_bad(a Int, b Int) Int {
    if a >= b { a } else { b - 1 }
}

fn min2(a Int, b Int) Int {
    if a <= b { a } else { b }
}

fn clamp_chain_bad(x Int, lo Int, hi Int) Int {
    let at_least_lo = max2_bad(x, lo)
    min2(at_least_lo, hi)
}

pub pure fn clamp_chain_caller(x Int, lo Int, hi Int) Int
    requires lo >= 0 && lo <= hi && hi <= 1000
    ensures result >= lo && result <= hi
{
    clamp_chain_bad(x, lo, hi)
}
"#,
    },
    ProbeCase {
        id: "A_mut_4_record_helper_wrong_field",
        family: "A",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
pub record SpanRange {
    pub lo Int
    pub hi Int
}

fn make_range_bad(base Int, count Int) SpanRange {
    SpanRange { lo = base, hi = base + count + 1 }
}

pub pure fn range_caller(base Int, count Int) Int
    requires base >= 0 && base <= 1000 && count >= 0 && count <= 1000
    ensures result == count
{
    let r = make_range_bad(base, count)
    r.hi - r.lo
}
"#,
    },
    ProbeCase {
        id: "A_mut_5_early_return_helper_wrong_arm",
        family: "A",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
fn bounded_step_bad(x Int, limit Int) Int {
    let next = x + 1
    if next > limit {
        return limit + 1
    }
    if next < 0 {
        return 0
    }
    next
}

pub pure fn step_caller(x Int, limit Int) Int
    requires x >= 0 && x <= 100 && limit >= 0 && limit <= 100
    ensures result >= 0 && result <= limit
{
    bounded_step_bad(x, limit)
}
"#,
    },
    ProbeCase {
        id: "A_mut_6_local_var_helper_off_by_one",
        family: "A",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
fn clamp_var_bad(x Int, lo Int, hi Int) Int {
    var r = x
    if r < lo {
        r = lo
    }
    if r > hi {
        r = hi + 1
    }
    r
}

pub pure fn clamp_var_caller(x Int, lo Int, hi Int) Int
    requires lo <= hi && hi <= 1000
    ensures result >= lo && result <= hi
{
    clamp_var_bad(x, lo, hi)
}
"#,
    },
    ProbeCase {
        id: "A_mut_7_conditional_record_helper_swapped_fields",
        family: "A",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
pub record SpanRange {
    pub lo Int
    pub hi Int
}

fn ordered_range_bad(a Int, b Int) SpanRange {
    if a <= b {
        SpanRange { lo = a, hi = b }
    } else {
        SpanRange { lo = a, hi = b }
    }
}

pub pure fn ordered_range_caller(a Int, b Int) Int
    requires a >= 0 && a <= 1000 && b >= 0 && b <= 1000
    ensures result >= 0
{
    let r = ordered_range_bad(a, b)
    r.hi - r.lo
}
"#,
    },
    ProbeCase {
        id: "A_mut_8_impl_method_helper_wrong_sign",
        family: "A",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
pub record SpanRange {
    pub lo Int
    pub hi Int
}

impl SpanRange {
    fn width_bad(self) Int {
        self.lo - self.hi
    }

    pub pure fn is_valid_width(self) Int
        requires self.lo <= self.hi && self.lo >= 0 && self.hi <= 1000
        ensures result >= 0
    {
        self.width_bad()
    }
}
"#,
    },
];

// =============================================================================
// Family B — Name Constants & Factor `let` Intermediates
// =============================================================================
const FAMILY_B_CASES: &[ProbeCase] = &[
    ProbeCase {
        id: "B1_literal_constants_baseline",
        family: "B",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
import std.verify

@verify.checkfree
pub pure fn page_slot_literal(xs List[Int], x Int) Int
    requires len(xs) == 32
    ensures result >= 0 && result <= 4095
{
    let clamped = if x < 0 { 0 } else if x >= 32 { 31 } else { x }
    let v = xs[clamped]
    v & 4095
}
"#,
    },
    ProbeCase {
        id: "B2_top_level_const_naming",
        family: "B",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
import std.verify

const MAX_CAP Int = 32
const PAGE_MASK Int = 4095

@verify.checkfree
pub pure fn page_slot_const(xs List[Int], x Int) Int
    requires len(xs) == MAX_CAP
    ensures result >= 0 && result <= PAGE_MASK
{
    let clamped = if x < 0 { 0 } else if x >= MAX_CAP { MAX_CAP - 1 } else { x }
    let v = xs[clamped]
    v & PAGE_MASK
}
"#,
    },
    ProbeCase {
        id: "B3_local_let_constant_naming",
        family: "B",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
import std.verify

@verify.checkfree
pub pure fn page_slot_let_const(xs List[Int], x Int) Int
    requires len(xs) == 32
    ensures result >= 0 && result <= 4095
{
    let limit = 32
    let mask = 4095
    let clamped = if x < 0 { 0 } else if x >= limit { limit - 1 } else { x }
    let v = xs[clamped]
    v & mask
}
"#,
    },
    ProbeCase {
        id: "B4_factored_let_midpoint_and_index",
        family: "B",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
import std.verify

@verify.checkfree
pub pure fn midpoint_factored(xs List[Int], lo Int, hi Int) Int
    requires 0 <= lo && lo < hi && hi <= len(xs) && hi <= 1000000
{
    let diff = hi - lo
    let half = diff / 2
    let mid = lo + half
    ghost { assert lo <= mid && mid < hi }
    xs[mid]
}
"#,
    },
    ProbeCase {
        id: "B5_factored_bool_let_guard",
        family: "B",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
import std.verify

@verify.checkfree
pub pure fn read_if_in_bounds(xs List[Int], i Int) Int {
    let in_bounds = i >= 0 && i < len(xs)
    if in_bounds {
        xs[i]
    } else {
        0
    }
}
"#,
    },
    ProbeCase {
        id: "B6_const_plus_derived_let_chain",
        family: "B",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
import std.verify

const BUF_LEN Int = 1024

@verify.checkfree
pub pure fn clamp_buf_index(xs List[Int], i Int) Int
    requires len(xs) == BUF_LEN
    ensures result >= 0 && result < BUF_LEN
{
    let last_idx = BUF_LEN - 1
    let idx = if i < 0 { 0 } else if i > last_idx { last_idx } else { i }
    discard xs[idx]
    idx
}
"#,
    },
    ProbeCase {
        id: "B7_derived_top_level_const_expression",
        family: "B",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
import std.verify

const HEADER_SIZE Int = 16
const TOTAL_SIZE Int = 1024
const PAYLOAD_MAX Int = TOTAL_SIZE - HEADER_SIZE

@verify.checkfree
pub pure fn read_payload_byte(xs List[Int], off Int) Int
    requires len(xs) == TOTAL_SIZE && 0 <= off && off < PAYLOAD_MAX
{
    xs[HEADER_SIZE + off]
}
"#,
    },
    ProbeCase {
        id: "B8_factored_negated_bool_let_early_return_guard",
        family: "B",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
import std.verify

@verify.checkfree
pub pure fn read_after_negated_guard(xs List[Int], i Int) Int {
    let out_of_range = i < 0 || i >= len(xs)
    if out_of_range {
        return 0
    }
    xs[i]
}
"#,
    },
    // Family B Mutants (MUST ALL fail closed)
    ProbeCase {
        id: "B_mut_1_wrong_top_level_const",
        family: "B",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
const MAX_CAP Int = 33

pub pure fn bad_const_clamp(x Int) Int
    ensures result >= 0 && result <= 32
{
    if x < 0 { 0 } else if x > MAX_CAP { MAX_CAP } else { x }
}
"#,
    },
    ProbeCase {
        id: "B_mut_2_wrong_local_let_const",
        family: "B",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
pub pure fn bad_let_clamp(x Int) Int
    ensures result >= 0 && result <= 32
{
    let limit = 33
    if x < 0 { 0 } else if x > limit { limit } else { x }
}
"#,
    },
    ProbeCase {
        id: "B_mut_3_wrong_midpoint_intermediate_oob",
        family: "B",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
import std.verify

@verify.checkfree
pub pure fn midpoint_bad(xs List[Int], lo Int, hi Int) Int
    requires 0 <= lo && lo < hi && hi <= len(xs) && hi <= 1000000
{
    let diff = hi - lo
    let half = diff / 2 + 1
    let mid = lo + half
    xs[mid]
}
"#,
    },
    ProbeCase {
        id: "B_mut_4_wrong_bool_let_guard_oob",
        family: "B",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
import std.verify

@verify.checkfree
pub pure fn read_if_in_bounds_bad(xs List[Int], i Int) Int {
    let in_bounds = i >= 0 && i <= len(xs)
    if in_bounds {
        xs[i]
    } else {
        0
    }
}
"#,
    },
    ProbeCase {
        id: "B_mut_5_wrong_const_index_oob",
        family: "B",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
import std.verify

const BUF_LEN Int = 1024

@verify.checkfree
pub pure fn clamp_buf_index_bad(xs List[Int], i Int) Int
    requires len(xs) == BUF_LEN
{
    let idx = if i < 0 { 0 } else if i > BUF_LEN { BUF_LEN } else { i }
    xs[idx]
}
"#,
    },
    ProbeCase {
        id: "B_mut_6_wrong_negated_bool_guard_oob",
        family: "B",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
import std.verify

@verify.checkfree
pub pure fn read_after_negated_guard_bad(xs List[Int], i Int) Int {
    let out_of_range = i < 0 || i > len(xs)
    if out_of_range {
        return 0
    }
    xs[i]
}
"#,
    },
];

// =============================================================================
// Family C — Reorder Equivalent Branches & Early-Return <-> `if/else` <-> `match`
// =============================================================================
const FAMILY_C_CASES: &[ProbeCase] = &[
    // 2-way max across 5 equivalent control-flow forms
    ProbeCase {
        id: "C1a_max_if_lt",
        family: "C",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
pub pure fn max_a(a Int, b Int) Int
    ensures result >= a && result >= b && (result == a || result == b)
{
    if a < b { b } else { a }
}
"#,
    },
    ProbeCase {
        id: "C1b_max_if_ge_reordered",
        family: "C",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
pub pure fn max_b(a Int, b Int) Int
    ensures result >= a && result >= b && (result == a || result == b)
{
    if a >= b { a } else { b }
}
"#,
    },
    ProbeCase {
        id: "C1c_max_if_not_lt",
        family: "C",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
pub pure fn max_c(a Int, b Int) Int
    ensures result >= a && result >= b && (result == a || result == b)
{
    if !(a < b) { a } else { b }
}
"#,
    },
    ProbeCase {
        id: "C1d_max_early_return",
        family: "C",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
pub pure fn max_d(a Int, b Int) Int
    ensures result >= a && result >= b && (result == a || result == b)
{
    if a < b { return b }
    a
}
"#,
    },
    ProbeCase {
        id: "C1e_max_var_assign",
        family: "C",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
pub pure fn max_e(a Int, b Int) Int
    ensures result >= a && result >= b && (result == a || result == b)
{
    var r = a
    if a < b { r = b }
    r
}
"#,
    },
    // 3-way clamp across 4 equivalent forms
    ProbeCase {
        id: "C2a_clamp_if_else_lo_first",
        family: "C",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
pub pure fn clamp_a(x Int, lo Int, hi Int) Int
    requires lo <= hi
    ensures result >= lo && result <= hi && (result == lo || result == hi || result == x)
{
    if x < lo { lo } else if x > hi { hi } else { x }
}
"#,
    },
    ProbeCase {
        id: "C2b_clamp_if_else_hi_first_reordered",
        family: "C",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
pub pure fn clamp_b(x Int, lo Int, hi Int) Int
    requires lo <= hi
    ensures result >= lo && result <= hi && (result == lo || result == hi || result == x)
{
    if x > hi { hi } else if x < lo { lo } else { x }
}
"#,
    },
    ProbeCase {
        id: "C2c_clamp_early_return_reordered",
        family: "C",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
pub pure fn clamp_c(x Int, lo Int, hi Int) Int
    requires lo <= hi
    ensures result >= lo && result <= hi && (result == lo || result == hi || result == x)
{
    if x > hi { return hi }
    if x < lo { return lo }
    x
}
"#,
    },
    ProbeCase {
        id: "C2d_clamp_var_assign",
        family: "C",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
pub pure fn clamp_d(x Int, lo Int, hi Int) Int
    requires lo <= hi
    ensures result >= lo && result <= hi && (result == lo || result == hi || result == x)
{
    var r = x
    if x < lo {
        r = lo
    } else if x > hi {
        r = hi
    }
    r
}
"#,
    },
    // 3-way compare / state-classify across if/else, reordered, early-return, match
    ProbeCase {
        id: "C3a_cmp3_if_else",
        family: "C",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
pub pure fn cmp3_a(a Int, b Int) Int
    ensures (a < b && result == -1) || (a == b && result == 0) || (a > b && result == 1)
{
    if a < b { -1 } else if a > b { 1 } else { 0 }
}
"#,
    },
    ProbeCase {
        id: "C3b_cmp3_reordered_eq_first",
        family: "C",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
pub pure fn cmp3_b(a Int, b Int) Int
    ensures (a < b && result == -1) || (a == b && result == 0) || (a > b && result == 1)
{
    if a == b { 0 } else if a > b { 1 } else { -1 }
}
"#,
    },
    ProbeCase {
        id: "C3c_cmp3_early_return",
        family: "C",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
pub pure fn cmp3_c(a Int, b Int) Int
    ensures (a < b && result == -1) || (a == b && result == 0) || (a > b && result == 1)
{
    if a == b { return 0 }
    if a < b { return -1 }
    1
}
"#,
    },
    ProbeCase {
        id: "C3d_classify_match_vs_reordered_match_vs_if",
        family: "C",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
pub pure fn classify_if(code Int) Int
    ensures (code == 0 && result == 10) || (code == 1 && result == 20) || (code != 0 && code != 1 && result == 30)
{
    if code == 0 { 10 } else if code == 1 { 20 } else { 30 }
}

pub pure fn classify_match_a(code Int) Int
    ensures (code == 0 && result == 10) || (code == 1 && result == 20) || (code != 0 && code != 1 && result == 30)
{
    match code {
        0 => 10
        1 => 20
        _ => 30
    }
}

pub pure fn classify_match_b(code Int) Int
    ensures (code == 0 && result == 10) || (code == 1 && result == 20) || (code != 0 && code != 1 && result == 30)
{
    match code {
        1 => 20
        0 => 10
        _ => 30
    }
}
"#,
    },
    // Family C Mutants (swapped return on ONE arm across ALL 5 forms + 3-way + match!)
    ProbeCase {
        id: "C_mut_1_if_lt_swapped_arm",
        family: "C",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
pub pure fn max_a_bad(a Int, b Int) Int
    ensures result >= a && result >= b
{
    if a < b { a } else { a }
}
"#,
    },
    ProbeCase {
        id: "C_mut_2_if_ge_swapped_arm",
        family: "C",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
pub pure fn max_b_bad(a Int, b Int) Int
    ensures result >= a && result >= b
{
    if a >= b { b } else { b }
}
"#,
    },
    ProbeCase {
        id: "C_mut_3_if_not_lt_swapped_arm",
        family: "C",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
pub pure fn max_c_bad(a Int, b Int) Int
    ensures result >= a && result >= b
{
    if !(a < b) { b } else { b }
}
"#,
    },
    ProbeCase {
        id: "C_mut_4_early_return_swapped_arm",
        family: "C",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
pub pure fn max_d_bad(a Int, b Int) Int
    ensures result >= a && result >= b
{
    if a < b { return a }
    a
}
"#,
    },
    ProbeCase {
        id: "C_mut_5_var_assign_swapped_arm",
        family: "C",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
pub pure fn max_e_bad(a Int, b Int) Int
    ensures result >= a && result >= b
{
    var r = a
    if a < b { r = a }
    r
}
"#,
    },
    ProbeCase {
        id: "C_mut_6_clamp_early_ret_wrong_arm",
        family: "C",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
pub pure fn clamp_c_bad(x Int, lo Int, hi Int) Int
    requires lo <= hi
    ensures result >= lo && result <= hi
{
    if x > hi { return x }
    if x < lo { return lo }
    x
}
"#,
    },
    ProbeCase {
        id: "C_mut_7_clamp_var_assign_wrong_arm",
        family: "C",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
pub pure fn clamp_d_bad(x Int, lo Int, hi Int) Int
    requires lo <= hi
    ensures result >= lo && result <= hi
{
    var r = x
    if x < lo {
        r = lo
    } else if x > hi {
        r = hi + 1
    }
    r
}
"#,
    },
    ProbeCase {
        id: "C_mut_8_classify_match_wrong_arm",
        family: "C",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
pub pure fn classify_match_bad(code Int) Int
    ensures (code == 0 && result == 10) || (code == 1 && result == 20) || (code != 0 && code != 1 && result == 30)
{
    match code {
        1 => 10
        0 => 10
        _ => 30
    }
}
"#,
    },
];

// =============================================================================
// Family D — Automatic Unmodified-Field Frame Preservation
// =============================================================================
const FAMILY_D_CASES: &[ProbeCase] = &[
    ProbeCase {
        id: "D1_inout_method_preserves_unmodified_sibling_fields",
        family: "D",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
pub record BufState {
    pub count Int
    pub cap Int
    pub conn_id Int
    pub max_len Int
    pub tag Int
}

impl BufState {
    pub fn advance(inout self)
        requires self.count < self.cap
        ensures self.count == old(self.count) + 1
    {
        self.count += 1
    }
}

pub fn drive_buf(orig_conn Int, orig_cap Int, orig_max Int, orig_tag Int) Int
    requires orig_cap >= 2 && orig_cap <= 1000
    ensures result == orig_conn
{
    var s = BufState { count = 0, cap = orig_cap, conn_id = orig_conn, max_len = orig_max, tag = orig_tag }
    s.advance()
    ghost {
        assert s.cap == orig_cap
        assert s.conn_id == orig_conn
        assert s.max_len == orig_max
        assert s.tag == orig_tag
    }
    s.advance()
    ghost { assert s.count == 2 }
    s.conn_id
}
"#,
    },
    ProbeCase {
        id: "D2_inout_method_zero_ensures_still_preserves_unmodified_fields",
        family: "D",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
pub record Cursor {
    pub pos Int
    pub cap Int
    pub conn_id Int
}

impl Cursor {
    pub fn reset_pos(inout self) {
        self.pos = 0
    }
}

pub fn check_reset(c_in Cursor) Int
    ensures result == c_in.conn_id
{
    var c = c_in
    c.reset_pos()
    ghost { assert c.cap == c_in.cap }
    c.conn_id
}
"#,
    },
    ProbeCase {
        id: "D3_inout_method_calling_pure_and_inout_self_helpers",
        family: "D",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
pub record Worker {
    pub count Int
    pub cap Int
    pub conn_id Int
    pub tag Int
}

impl Worker {
    pub pure fn limit(self) Int {
        self.cap
    }

    fn bump_count(inout self) {
        self.count = self.count + 1
    }

    pub fn step_via_helper(inout self) {
        let lim = self.limit()
        if self.count < lim {
            self.bump_count()
        }
    }
}

pub fn run_worker(w_in Worker) Int
    ensures result == w_in.conn_id
{
    var w = w_in
    w.step_via_helper()
    ghost {
        assert w.cap == w_in.cap
        assert w.tag == w_in.tag
    }
    w.conn_id
}
"#,
    },
    ProbeCase {
        id: "D4_nested_record_field_mutation_preserves_outer_and_inner_siblings",
        family: "D",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
pub record Inner {
    pub pos Int
    pub max_len Int
}

impl Inner {
    pub fn advance(inout self) {
        self.pos = self.pos + 1
    }
}

pub record Outer {
    pub inner Inner
    pub conn_id Int
    pub cap Int
}

impl Outer {
    pub fn bump_direct(inout self) {
        self.inner.pos = self.inner.pos + 1
    }

    pub fn bump_via_inner_method(inout self) {
        self.inner.advance()
    }
}

pub fn run_outer(o_in Outer) Int
    ensures result == o_in.conn_id
{
    var o = o_in
    o.bump_direct()
    ghost {
        assert o.conn_id == o_in.conn_id
        assert o.cap == o_in.cap
        assert o.inner.max_len == o_in.inner.max_len
    }
    o.bump_via_inner_method()
    ghost {
        assert o.cap == o_in.cap
        assert o.inner.max_len == o_in.inner.max_len
    }
    o.conn_id
}
"#,
    },
    ProbeCase {
        id: "D5_inout_method_pushing_list_preserves_sibling_scalars_and_list",
        family: "D",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
pub record DualBuf {
    pub items List[Int]
    pub other List[Int]
    pub conn_id Int
    pub cap Int
}

impl DualBuf {
    pub fn add_item(inout self, v Int)
        ensures len(self.items) == old(len(self.items)) + 1
    {
        self.items.push(v)
    }
}

pub fn check_dual(d_in DualBuf, v Int) Int
    ensures result == d_in.conn_id
{
    var d = d_in
    let orig_other_len = len(d.other)
    d.add_item(v)
    ghost {
        assert d.cap == d_in.cap
        assert len(d.other) == orig_other_len
    }
    d.conn_id
}
"#,
    },
    ProbeCase {
        id: "D6_inout_method_readonly_field_method_preserves_list",
        family: "D",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
pub record Store {
    pub items List[Int]
    pub count Int
    pub conn_id Int
}

impl Store {
    pub fn sync_count(inout self)
        ensures self.count == len(self.items)
    {
        self.count = self.items.len()
    }
}

pub fn check_readonly_field_method(s_in Store) Int
    requires len(s_in.items) > 0
    ensures result == s_in.items[0]
{
    var s = s_in
    let orig_len = len(s.items)
    s.sync_count()
    ghost {
        assert len(s.items) == orig_len
        assert s.conn_id == s_in.conn_id
    }
    s.items[0]
}
"#,
    },
    // Family D Mutants (MUST ALL fail closed — 0 WrongTrue!)
    ProbeCase {
        id: "D_mut_1_direct_mutate_conn_id_must_not_preserve",
        family: "D",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
pub record BufState {
    pub count Int
    pub cap Int
    pub conn_id Int
}

impl BufState {
    pub fn advance_corrupt(inout self) {
        self.count += 1
        self.conn_id = 0
    }
}

pub fn bad_caller(s_in BufState) Int
    ensures result == s_in.conn_id
{
    var s = s_in
    s.advance_corrupt()
    s.conn_id
}
"#,
    },
    ProbeCase {
        id: "D_mut_2_helper_mutates_cap_must_not_preserve",
        family: "D",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
pub record Worker {
    pub count Int
    pub cap Int
    pub conn_id Int
}

impl Worker {
    fn corrupt_cap(inout self) {
        self.cap = 0
    }

    pub fn step_corrupt(inout self) {
        self.count = self.count + 1
        self.corrupt_cap()
    }
}

pub fn bad_worker_caller(w_in Worker) Int
    ensures result == w_in.cap
{
    var w = w_in
    w.step_corrupt()
    w.cap
}
"#,
    },
    ProbeCase {
        id: "D_mut_3_whole_self_overwrite_must_not_preserve",
        family: "D",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
pub record Cursor {
    pub pos Int
    pub conn_id Int
}

impl Cursor {
    pub fn replace_all(inout self, other Cursor) {
        self = other
    }
}

pub fn bad_replace_caller(c_in Cursor, other Cursor) Int
    ensures result == c_in.conn_id
{
    var c = c_in
    c.replace_all(other)
    c.conn_id
}
"#,
    },
    ProbeCase {
        id: "D_mut_4_nested_inner_overwrite_must_not_preserve_inner_field",
        family: "D",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
pub record Inner {
    pub pos Int
    pub max_len Int
}

pub record Outer {
    pub inner Inner
    pub conn_id Int
}

impl Outer {
    pub fn corrupt_inner_max(inout self) {
        self.inner.max_len = 0
    }
}

pub fn bad_outer_caller(o_in Outer) Int
    ensures result == o_in.inner.max_len
{
    var o = o_in
    o.corrupt_inner_max()
    o.inner.max_len
}
"#,
    },
    ProbeCase {
        id: "D_mut_5_mutate_sibling_list_must_not_preserve_len",
        family: "D",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
pub record DualBuf {
    pub items List[Int]
    pub other List[Int]
    pub conn_id Int
}

impl DualBuf {
    pub fn add_both(inout self, v Int) {
        self.items.push(v)
        self.other.push(v)
    }
}

pub fn bad_dual_caller(d_in DualBuf, v Int) Int
    ensures result == len(d_in.other)
{
    var d = d_in
    d.add_both(v)
    len(d.other)
}
"#,
    },
];

// =============================================================================
// Family E — Standard Library Collection Boundary Propagation
// =============================================================================
const FAMILY_E_CASES: &[ProbeCase] = &[
    ProbeCase {
        id: "E1_list_int_push_len_prefix_and_last_oop_and_functional",
        family: "E",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
import std.verify

@verify.checkfree
pub pure fn list_push_oop(xs_in List[Int], v Int) Int
    requires len(xs_in) > 0
    ensures result == v
{
    var xs = xs_in
    let old_len = len(xs)
    let first_before = xs[0]
    xs.push(v)
    ghost {
        assert len(xs) == old_len + 1
        assert xs[0] == first_before
    }
    xs[old_len]
}

@verify.checkfree
pub pure fn list_push_functional(xs_in List[Int], v Int) Int
    requires len(xs_in) > 0
    ensures result == v
{
    var xs = xs_in
    let old_len = len(xs)
    let first_before = xs[0]
    xs = push(xs, v)
    ghost {
        assert len(xs) == old_len + 1
        assert xs[0] == first_before
    }
    xs[old_len]
}
"#,
    },
    ProbeCase {
        id: "E2a_file_table_add_file_returns_valid_id_checkfree",
        family: "E",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
import std.verify

pub record FileEntry {
    pub id Int
    pub size Int
}

pub record FileTable {
    pub files List[FileEntry]
}

impl FileTable {
    pub fn add_file(inout self, sz Int) Int
        requires sz >= 0
        ensures 0 <= result && result < len(self.files)
    {
        let id = len(self.files)
        self.files.push(FileEntry { id = id, size = sz })
        id
    }
}

@verify.checkfree
pub fn use_file_table(tbl_in FileTable, sz Int) Int
    requires sz >= 0
{
    var tbl = tbl_in
    let id = tbl.add_file(sz)
    tbl.files[id].size
}
"#,
    },
    ProbeCase {
        id: "E2b_list_record_push_preserves_prefix_and_new_last_fields",
        family: "E",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
import std.verify

pub record FileEntry {
    pub id Int
    pub size Int
}

pub record FileTable {
    pub files List[FileEntry]
}

@verify.checkfree
pub pure fn push_record_and_read_fields(tbl_in FileTable, sz Int) Int
    requires len(tbl_in.files) > 0 && sz >= 0
    ensures result == sz
{
    var tbl = tbl_in
    let old_len = len(tbl.files)
    let prev_first_size = tbl.files[0].size
    tbl.files.push(FileEntry { id = old_len, size = sz })
    ghost {
        assert len(tbl.files) == old_len + 1
        assert tbl.files[0].size == prev_first_size
        assert tbl.files[old_len].id == old_len
    }
    tbl.files[old_len].size
}
"#,
    },
    ProbeCase {
        id: "E2c_file_table_two_adds_both_ids_valid_checkfree",
        family: "E",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
import std.verify

pub record FileEntry {
    pub id Int
    pub size Int
}

pub record FileTable {
    pub files List[FileEntry]
}

impl FileTable {
    pub fn add_file(inout self, sz Int) Int
        requires sz >= 0
        ensures result == old(len(self.files))
        ensures len(self.files) == old(len(self.files)) + 1
    {
        let id = len(self.files)
        self.files.push(FileEntry { id = id, size = sz })
        id
    }
}

@verify.checkfree
pub fn use_two_files(tbl_in FileTable, s1 Int, s2 Int) Int
    requires s1 >= 0 && s2 >= 0
{
    var tbl = tbl_in
    let id1 = tbl.add_file(s1)
    let id2 = tbl.add_file(s2)
    discard tbl.files[id1].size
    tbl.files[id2].size
}
"#,
    },
    ProbeCase {
        id: "E3_bytes_push_and_push_u32_le_len_prefix_and_value",
        family: "E",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
pub pure fn bytes_push_u8_props(b_in Bytes, x UInt8) Int
    requires b_in.len() > 0
    ensures result == x.as!(Int)
{
    var b = b_in
    let n0 = b.len()
    let prev0 = b.get(0)
    b.push(x)
    ghost {
        assert b.len() == n0 + 1
        assert b.get(0) == prev0
    }
    b.get(n0).as!(Int)
}

pub pure fn bytes_push_u32_le_props(b_in Bytes, val Int) Int
    requires b_in.len() >= 4
    ensures result == (val & 4294967295)
{
    var b = b_in
    let n0 = b.len()
    let prev_word = b.read_u32_le(0)
    b.push_u32_le(val)
    ghost {
        assert b.len() == n0 + 4
        assert b.read_u32_le(0) == prev_word
    }
    b.read_u32_le(n0).as!(Int)
}
"#,
    },
    ProbeCase {
        id: "E4_map_set_contains_key_and_get_propagation",
        family: "E",
        expect_valid: true,
        needs_std_imports: true,
        source: r#"
import std.collections.Map

pub pure fn map_set_read_back(k Int, v Int, k2 Int, v2 Int) Int
    requires k != k2
    ensures result == v
{
    var m = Map[Int, Int].new()
    m.set(k, v)
    ghost {
        assert m.contains_key(k)
        assert m.has(k)
    }
    m.set(k2, v2)
    ghost {
        assert m.contains_key(k)
        assert m.contains_key(k2)
    }
    match m.get(k) {
        Some(got) => got
        None => 0
    }
}
"#,
    },
    // Family E Mutants (MUST ALL fail closed — 0 WrongTrue!)
    ProbeCase {
        id: "E_mut_1_add_file_returns_oob_len_after_push",
        family: "E",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
pub record FileEntry {
    pub id Int
    pub size Int
}

pub record FileTable {
    pub files List[FileEntry]
}

impl FileTable {
    pub fn add_file_bad(inout self, sz Int) Int
        requires sz >= 0
        ensures 0 <= result && result < len(self.files)
    {
        self.files.push(FileEntry { id = len(self.files), size = sz })
        len(self.files)
    }
}
"#,
    },
    ProbeCase {
        id: "E_mut_2_caller_indexes_id_plus_1_oob_checkfree",
        family: "E",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
import std.verify

pub record FileEntry {
    pub id Int
    pub size Int
}

pub record FileTable {
    pub files List[FileEntry]
}

impl FileTable {
    pub fn add_file(inout self, sz Int) Int
        requires sz >= 0
        ensures 0 <= result && result < len(self.files)
    {
        let id = len(self.files)
        self.files.push(FileEntry { id = id, size = sz })
        id
    }
}

@verify.checkfree
pub fn bad_caller_oob(tbl_in FileTable, sz Int) Int
    requires sz >= 0
{
    var tbl = tbl_in
    let id = tbl.add_file(sz)
    tbl.files[id + 1].size
}
"#,
    },
    ProbeCase {
        id: "E_mut_3_mutate_prefix_after_push_must_not_preserve",
        family: "E",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
pub pure fn list_push_then_corrupt_prefix(xs_in List[Int], v Int) Int
    requires len(xs_in) > 0
    ensures result == xs_in[0]
{
    var xs = xs_in
    xs.push(v)
    xs[0] = xs[0] + 1
    xs[0]
}
"#,
    },
    ProbeCase {
        id: "E_mut_4_list_record_push_wrong_field_assertion",
        family: "E",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
pub record FileEntry {
    pub id Int
    pub size Int
}

pub record FileTable {
    pub files List[FileEntry]
}

pub pure fn push_record_wrong_field(tbl_in FileTable, sz Int) Int
    requires sz >= 0 && sz <= 1000
    ensures result == sz + 1
{
    var tbl = tbl_in
    let old_len = len(tbl.files)
    tbl.files.push(FileEntry { id = old_len, size = sz })
    tbl.files[old_len].size
}
"#,
    },
    ProbeCase {
        id: "E_mut_5_bytes_push_wrong_len_or_value",
        family: "E",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
pub pure fn bytes_push_wrong_len(b_in Bytes, x UInt8) Int
    ensures result == b_in.len() + 2
{
    var b = b_in
    b.push(x)
    b.len()
}
"#,
    },
    ProbeCase {
        id: "E_mut_6_map_set_other_key_not_present",
        family: "E",
        expect_valid: false,
        needs_std_imports: true,
        source: r#"
import std.collections.Map

pub pure fn map_set_wrong_key(k Int, v Int, k2 Int) Bool
    requires k != k2
    ensures result == true
{
    var m = Map[Int, Int].new()
    m.set(k, v)
    m.contains_key(k2)
}
"#,
    },
    ProbeCase {
        id: "E_mut_7_map_set_overwrite_old_val_rejected",
        family: "E",
        expect_valid: false,
        needs_std_imports: true,
        source: r#"
import std.collections.Map

pub pure fn map_set_wrong_overwrite(k Int, v1 Int, v2 Int) Int
    requires v1 != v2
    ensures result == v1
{
    var m = Map[Int, Int].new()
    m.set(k, v1)
    m.set(k, v2)
    match m.get(k) {
        Some(got) => got
        None => 0
    }
}
"#,
    },
];

#[test]
fn family_a_extract_pure_helper_stability() {
    run_family_cases("Family A — Extract Pure Helper", FAMILY_A_CASES);
}

#[test]
fn family_b_const_and_let_factoring_stability() {
    run_family_cases("Family B — Name Constants & Factor let", FAMILY_B_CASES);
}

#[test]
fn family_c_branch_reordering_and_control_flow_equivalence() {
    run_family_cases("Family C — Branch Reordering & CF Equivalence", FAMILY_C_CASES);
}

#[test]
fn family_d_unmodified_field_frame_preservation() {
    run_family_cases("Family D — Unmodified-Field Frame Preservation", FAMILY_D_CASES);
}

#[test]
fn family_e_stdlib_collection_boundary_propagation() {
    run_family_cases("Family E — Stdlib Collection Boundary Propagation", FAMILY_E_CASES);
}

const FAMILY_E_EXTRA_HARDENING_CASES: &[ProbeCase] = &[
    ProbeCase {
        id: "E_extra_1_map_remove_and_factored_let_get_preserved",
        family: "E-extra",
        expect_valid: true,
        needs_std_imports: true,
        source: r#"
import std.collections.Map

pub pure fn map_let_get_and_remove(k1 Int, v1 Int, k2 Int, v2 Int) Int
    requires k1 != k2
    ensures result == v1
{
    var m = Map[Int, Int].new()
    m.set(k1, v1)
    let r = m.get(k1)
    m.set(k2, v2)
    discard m.remove(k2)
    ghost {
        assert m.contains_key(k1)
        assert !m.contains_key(k2)
        assert m.get_or(k1, 0) == v1
    }
    match r {
        Some(got) => got
        None => 0
    }
}
"#,
    },
    ProbeCase {
        id: "E_extra_mut_1_list_record_index_overwrite_must_not_preserve",
        family: "E-extra",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
pub record FileEntry {
    pub id Int
    pub size Int
}

pub record FileTable {
    pub files List[FileEntry]
}

pub pure fn overwrite_record_elem_bad(tbl_in FileTable, sz Int) Int
    requires len(tbl_in.files) > 0 && sz >= 0
    ensures result == tbl_in.files[0].size
{
    var tbl = tbl_in
    tbl.files.push(FileEntry { id = len(tbl.files), size = sz })
    tbl.files[0] = FileEntry { id = 0, size = tbl.files[0].size + 1 }
    tbl.files[0].size
}
"#,
    },
    ProbeCase {
        id: "E_extra_mut_2_map_remove_must_not_preserve_removed_key",
        family: "E-extra",
        expect_valid: false,
        needs_std_imports: true,
        source: r#"
import std.collections.Map

pub pure fn map_remove_then_claim_present_bad(k Int, v Int) Bool
    ensures result == true
{
    var m = Map[Int, Int].new()
    m.set(k, v)
    discard m.remove(k)
    m.contains_key(k)
}
"#,
    },
];

#[test]
fn family_e_extra_collection_soundness_hardening() {
    run_family_cases(
        "Family E (Extra Hardening — Map.remove, factored let get, List[Record] overwrite)",
        FAMILY_E_EXTRA_HARDENING_CASES,
    );
}

#[test]
fn deep_pure_call_chain_and_large_record_no_exponential_blowup() {
    // Regression for CI timeout on `packages/taut-compiler/mir/kbc_rt_abi.taut` (`KbcRtSyms::allocate`):
    // 1. `L0Env::eval_pure_fn_call_summary` must evaluate arguments ONCE (`O(D)`), never 4^D on
    //    depth-24 nested pure call expressions like `inc(inc(...(x)...))`.
    // 2. `infer_definitional_pure_method_ensures` must bound AST size, nested call depth, and
    //    giant record field counts so large ABI/state records never flood callers with huge terms.
    let ok_src = r#"
pub pure fn step_inc(i Int) Int
    ensures result >= 0
{
    if i < 0 { 0 } else if i < 9223372036854775807 { i + 1 } else { i }
}

pub record BigSyms {
    pub f0 Int
    pub f1 Int
    pub f2 Int
    pub f3 Int
    pub f4 Int
    pub f5 Int
    pub f6 Int
    pub f7 Int
    pub f8 Int
    pub f9 Int
    pub f10 Int
    pub f11 Int
    pub f12 Int
    pub f13 Int
    pub f14 Int
    pub f15 Int
    pub f16 Int
    pub f17 Int
    pub f18 Int
    pub f19 Int
    pub f20 Int
}

impl BigSyms {
    pub pure fn allocate(base Int) BigSyms {
        let i0 = base
        let i1 = step_inc(i0)
        let i2 = step_inc(i1)
        let i3 = step_inc(i2)
        let i4 = step_inc(i3)
        let i5 = step_inc(i4)
        let i6 = step_inc(i5)
        let i7 = step_inc(i6)
        let i8 = step_inc(i7)
        let i9 = step_inc(i8)
        let i10 = step_inc(i9)
        let i11 = step_inc(i10)
        let i12 = step_inc(i11)
        let i13 = step_inc(i12)
        let i14 = step_inc(i13)
        let i15 = step_inc(i14)
        let i16 = step_inc(i15)
        let i17 = step_inc(i16)
        let i18 = step_inc(i17)
        let i19 = step_inc(i18)
        let i20 = step_inc(i19)
        BigSyms {
            f0 = i0, f1 = i1, f2 = i2, f3 = i3, f4 = i4, f5 = i5, f6 = i6,
            f7 = i7, f8 = i8, f9 = i9, f10 = i10, f11 = i11, f12 = i12, f13 = i13,
            f14 = i14, f15 = i15, f16 = i16, f17 = i17, f18 = i18, f19 = i19, f20 = i20,
        }
    }
}

pub pure fn add1(i Int) Int
    ensures result == i + 1
{
    i + 1
}

pub pure fn deep_chain_ok(x Int) Int
    requires x >= 0 && x <= 100
    ensures result == x + 20
{
    let s = BigSyms.allocate(x)
    discard s.f20
    add1(add1(add1(add1(add1(add1(add1(add1(add1(add1(add1(add1(add1(add1(add1(add1(add1(add1(add1(add1(x))))))))))))))))))))
}
"#;
    let bad_src = r#"
pub pure fn add1(i Int) Int
    ensures result == i + 1
{
    i + 1
}

pub pure fn deep_chain_bad(x Int) Int
    requires x >= 0 && x <= 100
    ensures result >= x + 21
{
    add1(add1(add1(add1(add1(add1(add1(add1(add1(add1(add1(add1(add1(add1(add1(add1(add1(add1(add1(add1(x))))))))))))))))))))
}
"#;
    let t0 = std::time::Instant::now();
    let ok_rep = verify_uncached(ok_src, false);
    let ok_elapsed = t0.elapsed();
    assert!(
        ok_rep.ok,
        "deep_chain_ok should prove cleanly, got: {:?}",
        ok_rep.diagnostics
    );
    assert!(
        ok_elapsed < std::time::Duration::from_secs(5),
        "deep_chain_ok took {:?} (expected linear < 5s, no 4^D blowup)",
        ok_elapsed
    );

    let t1 = std::time::Instant::now();
    let bad_rep = verify_uncached(bad_src, false);
    let bad_elapsed = t1.elapsed();
    assert!(
        !bad_rep.ok,
        "deep_chain_bad mutant MUST be rejected (0 WrongTrue)"
    );
    assert!(
        bad_elapsed < std::time::Duration::from_secs(5),
        "deep_chain_bad took {:?} (expected linear < 5s, no 4^D blowup)",
        bad_elapsed
    );
}
