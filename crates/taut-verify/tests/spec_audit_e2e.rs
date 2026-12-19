//! Comprehensive End-to-End Test Suite for Phase 3B.1:
//! Spec Sufficiency Auditor (`--audit-specs`) & `@verify.unique_result`.

use taut_syntax::parse;
use taut_verify::{
    CheckConfig, SpecAuditKind, SpecAuditOptions, check_program_with_config, run_spec_audit,
};

fn check_fresh(src: &str) -> (taut_syntax::Program, taut_verify::CheckReport) {
    let prog = parse(src).expect("parse failed");
    let mut cfg = CheckConfig::default();
    cfg.bypass_fn_cache = true;
    let rep = check_program_with_config(&prog, cfg);
    (prog, rep)
}

fn audit_src(src: &str) -> (taut_verify::CheckReport, taut_verify::SpecAuditReport) {
    let (prog, rep) = check_fresh(src);
    let audit = run_spec_audit(
        &prog,
        Some(&rep),
        &SpecAuditOptions {
            target: "test.taut".into(),
            include_std: false,
            include_tests: false,
            require_unique_or_spec: false,
            probe_degenerate: false,
        },
    );
    (rep, audit)
}

// =========================================================================
// 1. Round-Robin Slot Picker Reproduction (`@verify.unique_result`)
// =========================================================================

#[test]
fn unique_result_catches_underconstrained_round_robin_and_passes_when_pinned() {
    // Under-constrained spec: `0 <= result && result < n` accepts constant body `{ 0 }`,
    // yet `@verify.unique_result` MUST catch it with a concrete 2-output counterexample!
    let weak_src = r#"
import std.verify

@verify.unique_result
pub pure fn pick_slot_weak(start Int, k Int, n Int) Int
    requires start >= 0 && k >= 0 && n > 0
    ensures 0 <= result && result < n
{
    0
}
"#;
    let (rep_weak, audit_weak) = audit_src(weak_src);
    assert!(!rep_weak.ok, "under-constrained `@verify.unique_result` MUST fail normal `taut check`");
    let e461 = rep_weak.diagnostics.iter().find(|d| d.code == "E0461")
        .unwrap_or_else(|| panic!("expected E0461 diagnostic, got: {:?}", rep_weak.diagnostics));
    let ra = e461.counterexample.get("result_a").expect("missing result_a in counterexample");
    let rb = e461.counterexample.get("result_b").expect("missing result_b in counterexample");
    assert_ne!(ra, rb, "counterexample must exhibit distinct outputs: {:?}", e461.counterexample);
    assert!(e461.counterexample.contains_key("n"), "expected input `n` in {:?}", e461.counterexample);

    assert_eq!(audit_weak.summary.non_unique_results, 1, "audit summary: {:?}", audit_weak.summary);
    assert_eq!(audit_weak.summary.unique_result_proved, 0);
    assert!(
        audit_weak.findings.iter().any(|f| {
            f.kind == SpecAuditKind::NonUniqueResult
                && f.code == "E0461"
                && f.counterexample.get("result_a") != f.counterexample.get("result_b")
        }),
        "expected NonUniqueResult finding with distinct result_a/result_b, got {:?}",
        audit_weak.findings
    );

    // Strengthened spec: adding `ensures result == (start + k) % n` uniquely pins `result`!
    let strong_src = r#"
import std.verify
@verify.unique_result
pub pure fn pick_slot_strong(start Int, k Int, n Int) Int
    requires start >= 0 && k >= 0 && n > 0
    ensures 0 <= result && result < n
    ensures result == (start + k) % n
{ (start + k) % n }
"#;
    let (rep_strong, audit_strong) = audit_src(strong_src);
    assert!(rep_strong.ok, "pinned round-robin spec MUST pass: {:?}", rep_strong.diagnostics);
    assert!(rep_strong.proofs.iter().any(|p| p.obligation.contains("@verify.unique_result")));
    assert_eq!(audit_strong.summary.unique_result_proved, 1);
    assert_eq!(audit_strong.summary.non_unique_results, 0);
    assert_eq!(audit_strong.total_issues(), 0, "got: {:?}", audit_strong.findings);
}

#[test]
fn unique_result_supports_records_impl_methods_and_abstract_traits() {
    let src = r#"
import std.verify

pub record Pair {
    pub lo Int
    pub hi Int
}

@verify.unique_result
pub pure fn make_ordered_ok(x Int) Pair
    ensures result.lo == x && result.hi == x + 1
{
    Pair { lo = x, hi = x + 1 }
}

@verify.unique_result
pub pure fn make_ordered_weak(x Int) Pair
    ensures result.lo == x && result.hi >= x
{
    Pair { lo = x, hi = x }
}

pub trait Scheduler {
    @verify.unique_result
    fn next_slot(self, k Int, n Int) Int
        requires k >= 0 && n > 0
        ensures 0 <= result && result < n
}
"#;
    let (rep, audit) = audit_src(src);
    assert!(!rep.ok, "weak record + weak trait unique_result must fail");
    let e461_fns: Vec<&str> = rep
        .diagnostics
        .iter()
        .filter(|d| d.code == "E0461")
        .map(|d| d.message.as_str())
        .collect();
    assert!(
        e461_fns.iter().any(|m| m.contains("make_ordered_weak")),
        "expected E0461 on make_ordered_weak, got {:?}",
        e461_fns
    );
    assert!(
        e461_fns.iter().any(|m| m.contains("Scheduler::next_slot")),
        "expected E0461 on abstract trait method Scheduler::next_slot, got {:?}",
        e461_fns
    );
    assert!(
        !e461_fns.iter().any(|m| m.contains("make_ordered_ok")),
        "make_ordered_ok must pass unique_result"
    );
    assert_eq!(audit.summary.unique_result_proved, 1);
    assert_eq!(audit.summary.non_unique_results, 2);
}

// =========================================================================
// 2. Check 1 — Contradictory `requires` Preconditions
// =========================================================================

#[test]
fn audit_detects_contradictory_requires_preconditions() {
    let src = r#"
pub pure fn uncallable_no_ensures(x Int) Int
    requires x > 10
    requires x < 5
{
    x
}

pub pure fn uncallable_with_ensures(x Int, y Int) Int
    requires x + y > 10 && x < 3 && y < 3
    ensures result == 999
{
    x
}
"#;
    let (rep, audit) = audit_src(src);
    assert!(!rep.ok, "contradictory requires + ensures must fail with E0460");
    assert!(rep.diagnostics.iter().any(|d| d.code == "E0460"));
    assert!(rep.warnings.iter().any(|w| w.code == "W0460"));
    assert_eq!(
        audit.summary.unsat_preconditions, 2,
        "expected both contradictory functions flagged, got {:?}",
        audit.findings
    );
}

// =========================================================================
// 3. Check 3 — Postcondition Realizability (`∀x. P(x) ⇒ ∃y. Q(x, y)`)
// =========================================================================

#[test]
fn audit_detects_unrealizable_postconditions_and_boundary_gaps() {
    let src = r#"
import std.verify

pub pure fn impossible_post(x Int) Int
    requires x >= 0
    ensures result > x && result < x
{
    x
}

@verify.opaque
pub pure fn missing_nonzero_req(n Int) Int
    requires n >= 0
    ensures 0 <= result && result < n
{
    0
}

pub trait GoodSpec {
    fn pick(self, n Int) Int
        requires n > 0
        ensures 0 <= result && result < n
}
"#;
    let (_rep, audit) = audit_src(src);
    assert_eq!(
        audit.summary.unrealizable_postconditions, 2,
        "expected both impossible_post and missing_nonzero_req (n=0) flagged, got {:?}",
        audit.findings
    );
    let boundary = audit
        .findings
        .iter()
        .find(|f| f.fn_name == "missing_nonzero_req" && f.kind == SpecAuditKind::UnrealizablePostcondition)
        .expect("missing boundary realizability finding");
    assert_eq!(
        boundary.counterexample.get("n").map(String::as_str),
        Some("0"),
        "expected witness n = 0 for `requires n >= 0 ensures 0 <= result && result < n`, got {:?}",
        boundary.counterexample
    );
    assert!(
        !audit
            .findings
            .iter()
            .any(|f| f.fn_name == "GoodSpec::pick"),
        "realizable abstract trait spec must have 0 findings, got {:?}",
        audit.findings
    );
}

// =========================================================================
// 4. Check 4 — Redundant `requires` / `ensures` Clauses
// =========================================================================

#[test]
fn audit_flags_redundant_requires_and_ensures_and_honors_allow() {
    let src = r#"
pub pure fn redundant_u8(x UInt8) UInt8
    requires x >= 0
    ensures result >= 0 && result == x
{
    x
}

pub pure fn redundant_chain(x Int) Int
    requires x > 10
    requires x >= 0
    ensures result == x + 1
    ensures result > 10
{
    x + 1
}

@allow(redundant_clause)
pub pure fn silenced_redundant(x UInt8) UInt8
    requires x >= 0
    ensures result >= 0
{
    x
}
"#;
    let (rep, audit) = audit_src(src);
    assert!(rep.ok, "redundant clauses are audit findings, not hard errors: {:?}", rep.diagnostics);
    assert_eq!(
        audit.summary.redundant_clauses, 4,
        "expected 4 redundant clauses (u8 req+ens, chain req+ens; silenced omitted), got {:?}",
        audit.findings
    );
    assert!(
        !audit.findings.iter().any(|f| f.fn_name == "silenced_redundant"),
        "@allow(redundant_clause) must silence W0465"
    );
}

// =========================================================================
// 5. Check 2 — Unreachable `if` / `else` / `match` Branches
// =========================================================================

#[test]
fn audit_detects_unreachable_if_else_match_with_zero_loop_false_positives() {
    let src = r#"
pub pure fn nested_dead_if(x Int) Int {
    if x > 5 {
        if x < 3 {
            return 99
        }
    }
    x
}

pub pure fn dead_else(x Int) Int
    requires x > 10
{
    if x > 0 {
        1
    } else {
        2
    }
}

pub pure fn dead_after_early_return(x Int) Int {
    if x <= 5 {
        return 0
    }
    if x < 3 {
        return 1
    }
    x
}

pub pure fn dead_match_arm(x Int) Int
    requires x > 5
{
    match x {
        0..=3 => 1,
        _ => 2,
    }
}

pub pure fn live_loop_branch(n Int) Int
    requires n >= 0 && n <= 20
{
    var i = 0
    var acc = 0
    while i < n
        invariant i >= 0 && i <= n
    {
        if i > 5 {
            acc = acc + 1
        }
        i = i + 1
    }
    acc
}

@allow(unreachable_branch)
pub pure fn allowed_dead_if(x Int) Int {
    if x > 5 {
        if x < 3 {
            return 1
        }
    }
    0
}
"#;
    let (rep, audit) = audit_src(src);
    assert!(rep.ok, "valid functions must pass default check: {:?}", rep.diagnostics);
    assert_eq!(
        audit.summary.unreachable_branches, 4,
        "expected exactly 4 unreachable branches (nested_dead_if, dead_else, dead_after_early_return, dead_match_arm), got {:?}",
        audit.findings
    );
    assert!(
        !audit.findings.iter().any(|f| f.fn_name == "live_loop_branch"),
        "loop counter branch MUST NOT be falsely flagged unreachable: {:?}",
        audit.findings
    );
    assert!(
        !audit.findings.iter().any(|f| f.fn_name == "allowed_dead_if"),
        "@allow(unreachable_branch) must silence W0463"
    );
}

// =========================================================================
// 6. Relational Spec WITHOUT `@verify.unique_result` -> Zero False Positives
// =========================================================================

#[test]
fn relational_spec_without_unique_result_has_zero_false_positives() {
    let src = r#"
pub pure fn pick_any_slot(start Int, k Int, n Int) Int
    requires start >= 0 && k >= 0 && n > 0
    ensures 0 <= result && result < n
{
    0
}
"#;
    let (rep, audit) = audit_src(src);
    assert!(rep.ok, "relational spec without @verify.unique_result must pass: {:?}", rep.diagnostics);
    assert_eq!(audit.summary.non_unique_results, 0);
    assert_eq!(audit.summary.unknown, 0);
    assert_eq!(
        audit.total_issues(),
        0,
        "relational spec without @verify.unique_result must have 0 audit issues, got {:?}",
        audit.findings
    );
}

// =========================================================================
// 7. Nonlinear / Unsupported `@verify.unique_result` Fails Closed (`Unknown`)
// =========================================================================

#[test]
fn nonlinear_and_unsupported_unique_result_fail_closed_with_unknown() {
    // 7a. Quantified nonlinear modulo relation where Z3 genuinely returns `unknown` (fail-closed!).
    let nonlinear_src = r#"
import std.verify

@verify.unique_result
pub pure fn mod_congruent_slot(n Int, x Int, p Int) Int
    requires n > 1 && p > 2
    ensures result >= 0 && result < p
    ensures forall k in 1..n { (result * k) % p == (x * k) % p }
{
    0
}
"#;
    let (rep_nl, audit_nl) = audit_src(nonlinear_src);
    assert!(
        !rep_nl.ok,
        "nonlinear unknown `@verify.unique_result` MUST fail closed"
    );
    assert!(
        rep_nl.diagnostics.iter().any(|d| d.code == "E0462"),
        "expected fail-closed E0462 on nonlinear unknown, got {:?}",
        rep_nl.diagnostics
    );
    assert!(
        !rep_nl
            .proofs
            .iter()
            .any(|p| p.obligation.contains("@verify.unique_result")),
        "MUST NEVER claim unique_result proved on Z3 unknown!"
    );
    assert_eq!(audit_nl.summary.unique_result_proved, 0);
    assert!(
        audit_nl.summary.unknown >= 1,
        "audit must surface explicit unknown count, got {:?}",
        audit_nl.summary
    );

    // 7b. Unsupported non-SMT return type (`Text`) with `@verify.unique_result` -> fail-closed `E0462`.
    let text_src = r#"
import std.verify

@verify.unique_result
pub pure fn label_of(x Int) Text
    requires x >= 0
{
    "ok"
}
"#;
    let (rep_tx, audit_tx) = audit_src(text_src);
    assert!(!rep_tx.ok, "unsupported Text return type with @verify.unique_result must fail closed");
    assert!(
        rep_tx.diagnostics.iter().any(|d| d.code == "E0462"),
        "expected E0462 on Text return type, got {:?}",
        rep_tx.diagnostics
    );
    assert_eq!(audit_tx.summary.unique_result_proved, 0);
    assert_eq!(audit_tx.summary.unknown, 1);

    // 7c. Table rendering & JSON serialization sanity.
    let table = audit_tx.render_table();
    for key in [
        "unsat_preconditions",
        "unrealizable_postconditions",
        "non_unique_results",
        "redundant_clauses",
        "unreachable_branches",
        "unknown",
    ] {
        assert!(table.contains(key), "render_table missing `{}`:\n{}", key, table);
    }
    let js = serde_json::to_string(&audit_tx).expect("json serialize");
    let decoded: taut_verify::SpecAuditReport = serde_json::from_str(&js).expect("json deserialize");
    assert_eq!(decoded, audit_tx);
}

// =========================================================================
// 8. `inout` Uniqueness, Nominal Type Redundancy, Shadowed Match & Cache Soundness
// =========================================================================

#[test]
fn inout_unique_result_nominal_redundancy_shadowed_match_and_cache_invalidation() {
    // 8a. `inout` parameter uniqueness: pinned post-state passes; unconstrained post-state fails E0461.
    let inout_src = r#"
import std.verify

@verify.unique_result
pub fn inc_and_get_ok(inout x Int) Int
    requires x >= 0
    ensures x == old(x) + 1 && result == x
{
    x = x + 1
    x
}

@verify.unique_result
pub fn inc_and_get_weak(inout x Int) Int
    requires x >= 0
    ensures result == x
{
    x = x + 1
    x
}
"#;
    let (rep_io, audit_io) = audit_src(inout_src);
    assert!(!rep_io.ok, "unconstrained inout post-state must fail @verify.unique_result");
    assert!(
        rep_io
            .diagnostics
            .iter()
            .any(|d| d.code == "E0461" && d.message.contains("inc_and_get_weak")),
        "expected E0461 on inc_and_get_weak, got {:?}",
        rep_io.diagnostics
    );
    assert!(
        !rep_io
            .diagnostics
            .iter()
            .any(|d| d.message.contains("inc_and_get_ok")),
        "inc_and_get_ok must pass: {:?}",
        rep_io.diagnostics
    );
    assert_eq!(audit_io.summary.unique_result_proved, 1);
    assert_eq!(audit_io.summary.non_unique_results, 1);

    // 8b. Nominal `type ... where` redundant requires + shadowed `match` arm.
    let extra_src = r#"
pub type Positive = Int where self > 0

pub pure fn nominal_redundant(p Positive) Int
    requires p.raw() > 0
{
    p.raw()
}

pub pure fn shadowed_match_wildcard(x Int) Int {
    match x {
        n if n >= 0 => 1,
        n if n < 0 => 2,
        _ => 3,
    }
}
"#;
    let (rep_ex, audit_ex) = audit_src(extra_src);
    assert!(rep_ex.ok, "extra_src must pass default check: {:?}", rep_ex.diagnostics);
    assert_eq!(
        audit_ex.summary.redundant_clauses, 1,
        "expected redundant `requires p.raw() > 0` on Positive, got {:?}",
        audit_ex.findings
    );
    assert_eq!(
        audit_ex.summary.unreachable_branches, 1,
        "expected unreachable wildcard arm #3 in shadowed_match_wildcard, got {:?}",
        audit_ex.findings
    );

    // 8c. Incremental/per-fn cache soundness: adding `@verify.unique_result` MUST invalidate cache!
    let without_attr = r#"
import std.verify
pub pure fn slot_cache_test(n Int) Int
    requires n > 0
    ensures 0 <= result && result < n
{
    0
}
"#;
    let with_attr = r#"
import std.verify
@verify.unique_result
pub pure fn slot_cache_test(n Int) Int
    requires n > 0
    ensures 0 <= result && result < n
{
    0
}
"#;
    let p1 = parse(without_attr).expect("parse p1");
    let p2 = parse(with_attr).expect("parse p2");
    assert!(taut_verify::check_program(&p1).ok);
    let r2 = taut_verify::check_program(&p2);
    assert!(
        !r2.ok && r2.diagnostics.iter().any(|d| d.code == "E0461"),
        "adding `@verify.unique_result` MUST invalidate per-fn cache and fail with E0461, got {:?}",
        r2.diagnostics
    );
}

#[test]
fn p1_1_inout_postcondition_redundancy_isolates_pre_and_post_state() {
    let src = r#"
pub fn inc_preserve(inout x Int) Int
    requires x >= 0 && x < 100
    ensures x >= 0
{ x = x + 1; x }

pub fn keep_frame(inout x Int) Int
    requires x >= 0
    ensures x == old(x)
{ x }

pub fn inc_step_then_redundant(inout x Int) Int
    requires x >= 0 && x < 100
    ensures x == old(x) + 1
    ensures x >= 1
{ x = x + 1; x }
"#;
    let (rep, audit) = audit_src(src);
    assert!(rep.ok, "inout functions must verify cleanly: {:?}", rep.diagnostics);
    assert_eq!(audit.summary.unsat_preconditions, 0);
    assert_eq!(audit.summary.unrealizable_postconditions, 0);
    assert_eq!(audit.summary.redundant_clauses, 1, "findings: {:?}", audit.findings);
    assert_eq!(audit.findings[0].fn_name, "inc_step_then_redundant");
    assert_eq!(audit.findings[0].code, "W0465");
}

#[test]
fn p1_2_diverging_and_panicking_bodies_never_certify_unrealizable_postconditions() {
    let src = r#"
fn abort_helper() Int { panic("boom") }

pub fn bad_panic(x Int) Int requires x >= 0 ensures result > x && result < x { panic("boom") }
pub fn bad_unreachable(x Int) Int requires x >= 0 ensures result > x && result < x { unreachable() }
pub fn bad_infinite_loop(x Int) Int requires x >= 0 ensures result > x && result < x { while true {} 0 }
pub fn bad_via_helper(x Int) Int requires x >= 0 ensures result > x && result < x { abort_helper() }
pub fn bad_assert(x Int) Int requires x >= 0 ensures result > x && result < x { assert false; 0 }
"#;
    let (_rep, audit) = audit_src(src);
    assert_eq!(audit.summary.unrealizable_postconditions, 5, "findings: {:?}", audit.findings);
    for name in ["bad_panic", "bad_unreachable", "bad_infinite_loop", "bad_via_helper", "bad_assert"] {
        assert!(
            audit.findings.iter().any(|f| {
                f.fn_name == name && f.kind == SpecAuditKind::UnrealizablePostcondition && f.code == "W0464"
            }),
            "expected W0464 on `{}`: {:?}",
            name,
            audit.findings
        );
    }
}

#[test]
fn p1_3_branch_audit_respects_shadowing_and_block_or_call_mutations() {
    let src = r#"
pub record Wrap { pub x Int }
fn reset_zero(inout v Int) { v = 0 }

pub fn let_record_shadows_param(x Int, w Wrap) Int requires x > 10 {
    let Wrap { x } = w
    if x < 5 { 1 } else { 2 }
}

pub fn block_and_wrapping_mutations_havoc(flag Bool) Int {
    var x = 10
    { x = 0 }
    if x == 0 {
        wrapping { x = 7 }
        if x == 7 { return 1 }
    }
    if flag {
        reset_zero(x)
        if x == 0 { return 2 }
    }
    0
}

pub fn match_payload_and_for_shadow_outer_param(x Int, opt Option[Int], pair (Int, Int), items List[Int]) Int
    requires x > 10
{
    var acc = match opt { Some(x) => if x < 5 { 1 } else { 2 }, None => 0 }
    acc = acc + match pair { (x, _) => if x < 5 { 3 } else { 4 } }
    for x in 0..x { if x < 5 { acc = acc + 1 } }
    for x in items { if x < 5 { acc = acc + 1 } }
    acc
}
"#;
    let (rep, audit) = audit_src(src);
    assert!(rep.ok, "shadowing/mutation fixtures must verify cleanly: {:?}", rep.diagnostics);
    assert_eq!(audit.summary.unreachable_branches, 0, "findings: {:?}", audit.findings);
}

#[test]
fn p1_4_unique_result_supports_generic_records_and_ieee754_float_zero_equality() {
    let src = r#"
import std.verify
pub record Boxed[T] { pub val T }

@verify.unique_result
pub fn box_pinned(x Int) Boxed[Int] ensures result.val == x { Boxed { val = x } }

@verify.unique_result
pub fn box_weak(x Int) Boxed[Int] ensures result.val >= x { Boxed { val = x } }

@verify.unique_result
pub fn zero_f64() Float64 ensures result == 0.0 { 0.0 }

@verify.unique_result
pub fn zero_f64_tuple(k Int) (Float64, Int) ensures result.0 == 0.0 && result.1 == k { (0.0, k) }

@verify.unique_result
pub fn nonneg_f64() Float64 ensures result >= 0.0 { 0.0 }
"#;
    let (rep, audit) = audit_src(src);
    assert!(!rep.ok, "weak generic box and nonneg_f64 must fail default check");
    assert_eq!(audit.summary.unique_result_proved, 3, "findings: {:?}", audit.findings);
    assert_eq!(audit.summary.non_unique_results, 2, "findings: {:?}", audit.findings);
    assert_eq!(audit.summary.unknown, 0, "findings: {:?}", audit.findings);
    for fn_name in ["box_weak", "nonneg_f64"] {
        assert!(
            audit.findings.iter().any(|f| {
                f.fn_name == fn_name && f.kind == SpecAuditKind::NonUniqueResult && f.code == "E0461"
            }),
            "expected E0461 on `{}`: {:?}",
            fn_name,
            audit.findings
        );
    }
}

#[test]
fn phase4_1a_require_unique_or_spec_catches_under_specified_pure_contracts() {
    // Reproduces Pilot 2's under-specified `ring_batch_take` (where `return 1` passes normal check!)
    // alongside a pinned pure function lacking `@verify.unique_result`.
    let src = r#"
pub pure fn weak_batch_take(avail Int) Int
    requires 1 <= avail && avail <= 65536
    ensures result >= 1 && result <= avail
{
    1
}

pub pure fn pinned_double(x Int) Int
    requires x >= 0 && x <= 1000
    ensures result == x * 2
{
    x * 2
}
"#;
    let (prog, rep) = check_fresh(src);
    assert!(rep.ok, "normal check must pass degenerate `return 1`: {:?}", rep.diagnostics);

    // 1. Default `--audit-specs` (`require_unique_or_spec = false`) remains 100% backwards-compatible.
    let default_audit = run_spec_audit(
        &prog,
        Some(&rep),
        &SpecAuditOptions {
            target: "pilot2.taut".into(),
            ..Default::default()
        },
    );
    assert_eq!(default_audit.summary.under_specified_results, 0);
    assert_eq!(default_audit.total_issues(), 0);

    // 2. Strict S-Gate A `--require-unique-or-spec` flags `weak_batch_take` with concrete counterexample
    //    `result_a != result_b` while proving `pinned_double` unique!
    let strict_audit = run_spec_audit(
        &prog,
        Some(&rep),
        &SpecAuditOptions {
            target: "pilot2.taut".into(),
            require_unique_or_spec: true,
            ..Default::default()
        },
    );
    assert_eq!(strict_audit.summary.under_specified_results, 1, "summary: {:?}", strict_audit.summary);
    assert_eq!(strict_audit.summary.unique_result_proved, 1, "summary: {:?}", strict_audit.summary);
    assert!(strict_audit.proved_unique_fns.contains(&"pinned_double".to_string()));
    assert!(!strict_audit.proved_unique_fns.contains(&"weak_batch_take".to_string()));
    let finding = strict_audit
        .findings
        .iter()
        .find(|f| f.fn_name == "weak_batch_take" && f.kind == SpecAuditKind::UnderSpecifiedResult)
        .expect("expected UnderSpecifiedResult finding for weak_batch_take");
    let ra = finding.counterexample.get("result_a").expect("result_a");
    let rb = finding.counterexample.get("result_b").expect("result_b");
    assert_ne!(ra, rb, "counterexample must exhibit distinct outputs: {:?}", finding.counterexample);
    assert!(finding.counterexample.contains_key("avail"));
}

