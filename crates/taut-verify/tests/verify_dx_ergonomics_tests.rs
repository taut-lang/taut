//! Ergonomic Verification DX tests:
//! - A1: Contract-Summary-First Verification (Auto-Opaque + bounded 1-level fallback)
//! - A2: Automatic Quantifier Trigger Inference (Auto-Trigger + anti-loop guard)
//! - A3: Residual Runtime-Trap Report (`collect_residual_traps`)
//! - A4: Lightweight `@verify.model_check` directly on `record` (auto unit-enum events + defaults)

use std::collections::BTreeMap;
use taut_prove::smt::{SmtQuery, auto_summary_stats};
use taut_syntax::parser::parse;
use taut_verify::{
    CheckConfig, FormalCoverageOptions, TrapKind, build_formal_coverage_report, check_program,
    check_program_with_config, collect_residual_traps,
};

fn parse_and_expand(src: &str) -> taut_syntax::Program {
    let mut prog = parse(src).expect("parse fixture");
    taut_syntax::expand_program(&mut prog).expect("expand fixture");
    prog
}

#[test]
fn a1_auto_opaque_discharges_multilayer_contract_stack_in_stage1() {
    let src_smt = r#"
pure fn complex_hash_step(x Int, k Int) Int
    requires x >= 0 && k >= 1
    ensures result >= x + 1 && result <= x + 1000
{
    let t1 = (x * 3 + k * 7) % 500
    let t2 = if t1 < 0 { -t1 } else { t1 }
    let t3 = (t2 * 5 + 13) % 999
    let t4 = if t3 < 0 { -t3 } else { t3 }
    x + 1 + t4
}

fn caller_uses_contract(a Int, b Int) Int
    requires a >= 10 && a <= 1000 && b >= 1 && b <= 1000
    ensures result >= a + b + 2
{
    complex_hash_step(a, b) + complex_hash_step(b, a)
}
"#;
    let prog_smt = parse_and_expand(src_smt);
    let before = auto_summary_stats();
    let rep_smt = check_program_with_config(
        &prog_smt,
        CheckConfig {
            bypass_fn_cache: true,
            ..CheckConfig::default()
        },
    );
    let after = auto_summary_stats();
    assert!(
        rep_smt.ok,
        "SMT contract-summary-first caller must verify cleanly; diags: {:?}",
        rep_smt.diagnostics
    );
    assert!(
        after.0 > before.0,
        "expected Stage-1 contract-summary-first auto-opaque hit (before={:?}, after={:?})",
        before,
        after
    );
}

#[test]
fn a1_auto_opaque_falls_back_to_bounded_unfolding_when_contract_weak() {
    // 1. Direct SmtQuery test proving Stage-2 bounded 1-level unfolding keeps level-2 callees opaque:
    //    `outer_weak(x)` calls `inner_contracted(x)` and adds 1; `outer_weak` only guarantees
    //    `result >= 0` (weak), while `inner_contracted` guarantees `result >= x + 10` (strong).
    //    Stage 1 (both opaque) fails; Stage 2 unfolds `outer_weak` ONLY (keeping `inner_contracted`
    //    as contract summary!) and proves `outer_weak(x) >= x + 11`!
    let src_2lvl = parse(
        r#"
pure fn inner_contracted(x Int) Int
    requires x >= 0
    ensures result >= x + 10
{
    let t1 = (x * 7 + 13) % 97
    let t2 = if t1 < 0 { -t1 } else { t1 }
    x + 10 + t2
}

pure fn outer_weak(x Int) Int
    requires x >= 0
    ensures result >= 0
{
    inner_contracted(x) + 1
}

fn goal_holder(x Int) Int
    requires x >= 0 && x <= 1000
    ensures outer_weak(x) >= x + 11
{
    0
}
"#,
    )
    .expect("parse 2-level auto-opaque test");

    let mut pure_fns = BTreeMap::new();
    let mut req0 = None;
    let mut ens0 = None;
    for item in &src_2lvl.items {
        if let taut_syntax::Item::Fn(fd) = item {
            if fd.name == "inner_contracted" || fd.name == "outer_weak" {
                pure_fns.insert(fd.name.clone(), fd.clone());
            } else if fd.name == "goal_holder" {
                req0 = fd.requires.first().cloned();
                ens0 = fd.ensures.first().cloned();
            }
        }
    }
    let mut q = SmtQuery::new(pure_fns);
    q.declare_int("x");
    let empty = BTreeMap::new();
    q.add_premise_expr(&req0.expect("req"), &empty).expect("add req");
    q.set_goal_expr(&ens0.expect("ens"), &empty).expect("set goal");

    let before = auto_summary_stats();
    let out = q.solve();
    let after = auto_summary_stats();
    assert_eq!(
        out,
        taut_prove::smt::SmtOutcome::Proved,
        "2-level query must discharge via Stage-2 bounded 1-level unfolding"
    );
    assert!(
        after.1 > before.1,
        "expected Stage-2 bounded 1-level unfolding hit (before={:?}, after={:?})",
        before,
        after
    );

    // 2. End-to-end `check_program` verification of the exact same pattern.
    let src_e2e = r#"
pure fn inner_contracted(x Int) Int
    requires x >= 0
    ensures result >= x + 10
{
    let t1 = (x * 7 + 13) % 97
    let t2 = if t1 < 0 { -t1 } else { t1 }
    x + 10 + t2
}

pure fn outer_weak(x Int) Int
    requires x >= 0
    ensures result >= 0
{
    inner_contracted(x) + 1
}

fn caller_needs_body(x Int) Int
    requires x >= 0 && x <= 1000
    ensures result >= x + 11
{
    outer_weak(x)
}
"#;
    let prog = parse_and_expand(src_e2e);
    let rep = check_program_with_config(
        &prog,
        CheckConfig {
            bypass_fn_cache: true,
            ..CheckConfig::default()
        },
    );
    assert!(
        rep.ok,
        "end-to-end caller with non-opaque small/acyclic callee must succeed; diags: {:?}",
        rep.diagnostics
    );
}

#[test]
fn a1_explicit_verify_opaque_never_unfolds_without_reveal() {
    let src_fail = r#"
import std.verify

@verify.opaque
pure fn secret_double(x Int) Int
    requires x >= 0
    ensures result >= 0
{
    x + x
}

fn caller_without_reveal(x Int) Int
    requires x == 5
    ensures result == 10
{
    secret_double(x)
}
"#;
    let prog_fail = parse_and_expand(src_fail);
    let rep_fail = check_program(&prog_fail);
    assert!(
        !rep_fail.ok,
        "explicit `@verify.opaque` callee MUST NOT unfold without `reveal(...)`"
    );

    let src_ok = r#"
import std.verify

@verify.opaque
pure fn secret_double(x Int) Int
    requires x >= 0
    ensures result >= 0
{
    x + x
}

fn caller_with_reveal(x Int) Int
    requires x == 5
    ensures result == 10
{
    assert secret_double(x) == 10 by {
        reveal(secret_double)
    }
    secret_double(x)
}
"#;
    let prog_ok = parse_and_expand(src_ok);
    let rep_ok = check_program(&prog_ok);
    assert!(
        rep_ok.ok,
        "explicit `@verify.opaque` with `reveal(...)` must verify; diags: {:?}",
        rep_ok.diagnostics
    );
}

#[test]
fn a2_auto_trigger_discharges_forall_array_and_fn_without_manual_trigger() {
    // 1. Array / List quantifier property with ZERO `@verify.trigger`
    let src_arr = r#"
fn sorted_first_le_last(xs List[Int], n Int) Int
    requires n >= 2 && xs.len() == n
    requires forall i in 0..n { xs[i] >= 10 }
    ensures result >= 20
{
    xs[0] + xs[n - 1]
}
"#;
    let prog_arr = parse_and_expand(src_arr);
    let rep_arr = check_program(&prog_arr);
    assert!(
        rep_arr.ok,
        "array `forall` without manual `@verify.trigger` must verify; diags: {:?}",
        rep_arr.diagnostics
    );

    // 2. Pure opaque function quantifier property with ZERO `@verify.trigger`
    let src_fn = r#"
import std.verify

@verify.opaque
pure fn score(x Int) Int {
    x + 1
}

fn use_untriggered_fn_forall(a Int, b Int) Int
    requires a >= 0 && b >= 0
    requires forall k Int { k >= 0 => score(k) >= 5 }
    ensures result >= 10
{
    score(a) + score(b)
}
"#;
    let prog_fn = parse_and_expand(src_fn);
    let rep_fn = check_program(&prog_fn);
    assert!(
        rep_fn.ok,
        "pure-fn `forall` without manual `@verify.trigger` must verify; diags: {:?}",
        rep_fn.diagnostics
    );

    // 3. Explicit `@verify.trigger(...)` still works verbatim
    let src_explicit = r#"
import std.verify

@verify.opaque
pure fn weight(x Int) Int {
    x * 2
}

fn use_explicit_trigger(n Int) Int
    requires n >= 0
    requires forall k Int @verify.trigger(weight(k)) { k >= 0 => weight(k) >= 0 }
    ensures result >= 0
{
    weight(n)
}
"#;
    let prog_exp = parse_and_expand(src_explicit);
    let rep_exp = check_program(&prog_exp);
    assert!(
        rep_exp.ok,
        "explicit `@verify.trigger(...)` must remain 100% compatible; diags: {:?}",
        rep_exp.diagnostics
    );
}

#[test]
fn a2_auto_trigger_emits_smt_patterns_and_guards_matching_loops() {
    // Inspect the actual generated SMT-LIB2 to prove:
    // (a) `(select __arr__xs i)` trigger is synthesized when no manual trigger is present
    // (b) `(f x)` trigger is synthesized for non-looping `forall x Int { f(x) >= 0 }`
    // (c) Self-recursive matching loop `forall x Int { f(x) <= f(x + 1) }` does NOT emit `:pattern ((f x))`
    let src_prog = parse(
        r#"
@verify.opaque
pure fn f(x Int) Int { x }
fn dummy(xs List[Int], n Int) Int
    requires forall i in 0..n { xs[i] >= 0 }
    requires forall x Int { x >= 0 => f(x) >= 1 }
    requires forall x Int { f(x) <= f(x + 1) }
{ 0 }
"#,
    )
    .expect("parse trigger probe");

    let mut pure_fns = BTreeMap::new();
    let mut dummy_reqs = Vec::new();
    for item in &src_prog.items {
        if let taut_syntax::Item::Fn(fn_d) = item {
            if fn_d.name == "f" {
                pure_fns.insert("f".into(), fn_d.clone());
            } else if fn_d.name == "dummy" {
                dummy_reqs = fn_d.requires.clone();
            }
        }
    }
    let mut q = SmtQuery::new(pure_fns);
    q.declare_int("n");
    q.declare_int("__len__xs");
    q.declare_int_array("__arr__xs");
    let empty = BTreeMap::new();
    q.add_premise_expr(&dummy_reqs[0], &empty).expect("add array forall premise");
    q.add_premise_expr(&dummy_reqs[1], &empty).expect("add fn forall premise");
    q.set_goal_expr(&dummy_reqs[2], &empty).expect("set looping goal");

    let smt = q.render_smtlib().expect("render smtlib");
    assert!(
        smt.contains(":pattern ((select __arr__xs i))"),
        "expected auto-inferred array select `:pattern` in SMT-LIB2:\n{}",
        smt
    );
    assert!(
        smt.contains(":pattern ((f x))"),
        "expected auto-inferred pure fn `:pattern ((f x))` for non-looping premise:\n{}",
        smt
    );
    // The goal `forall x Int { f(x) <= f(x + 1) }` is asserted negated as `(not (forall ...))`.
    // Ensure the looping goal quantifier itself did NOT get `:pattern ((f x))`!
    let goal_pos = smt.rfind("(assert (not ").expect("goal assertion");
    let goal_smt = &smt[goal_pos..];
    assert!(
        !goal_smt.contains(":pattern"),
        "matching-loop quantifier `f(x) <= f(x + 1)` must NOT get an auto-trigger:\n{}",
        goal_smt
    );
}

#[test]
fn a3_residual_trap_report_identifies_bounds_overflow_div0_and_cast_traps() {
    let src = r#"
fn safe_fn(xs List[Int], i Int) Int
    requires 0 <= i && i < xs.len()
{
    xs[i]
}

fn risky_fn(xs List[Int], i Int, a Int, b Int) Int {
    let v = xs[i]
    let q = a / b
    let s = a + b
    let c = a as UInt8
    v + q + s + (c as Int)
}
"#;
    let prog = parse_and_expand(src);
    let cfg = CheckConfig {
        strict_overflow: true,
        bypass_fn_cache: true,
        ..CheckConfig::default()
    };
    let rep = check_program_with_config(&prog, cfg);
    // Note: risky_fn has verification errors (unproved bounds/div0/overflow), and trap_report
    // still accurately catalogs every eliminated vs residual runtime check site.
    let trap_rep = collect_residual_traps(&prog, &rep, true);

    assert!(
        trap_rep.summary.eliminated_sites >= 1,
        "expected safe_fn's `xs[i]` to count as eliminated; got {:?}",
        trap_rep.summary
    );
    assert!(
        trap_rep
            .residual_traps
            .iter()
            .all(|s| s.function != "safe_fn"),
        "safe_fn must have 0 residual traps; got {:?}",
        trap_rep.residual_traps
    );
    assert!(
        trap_rep
            .residual_traps
            .iter()
            .any(|s| s.function == "risky_fn" && s.kind == TrapKind::BoundsCheck),
        "expected residual BoundsCheck in risky_fn; got {:?}",
        trap_rep.residual_traps
    );
    assert!(
        trap_rep
            .residual_traps
            .iter()
            .any(|s| s.function == "risky_fn" && s.kind == TrapKind::DivByZero),
        "expected residual DivByZero in risky_fn; got {:?}",
        trap_rep.residual_traps
    );
    assert!(
        trap_rep
            .residual_traps
            .iter()
            .any(|s| s.function == "risky_fn" && s.kind == TrapKind::IntOverflow),
        "expected residual IntOverflow in risky_fn; got {:?}",
        trap_rep.residual_traps
    );
    assert!(
        trap_rep
            .residual_traps
            .iter()
            .any(|s| s.function == "risky_fn" && s.kind == TrapKind::NarrowingCast),
        "expected residual NarrowingCast in risky_fn; got {:?}",
        trap_rep.residual_traps
    );
    let rendered = trap_rep.render_text();
    assert!(
        rendered.contains("bounds-check")
            && rendered.contains("div-by-zero")
            && rendered.contains("int-overflow")
            && rendered.contains("narrowing-cast"),
        "rendered text missing trap kinds:\n{}",
        rendered
    );
}

#[test]
fn a4_lightweight_model_check_on_record_auto_events_and_negative_controls() {
    // 1. Bare `@verify.model_check` directly on `record` with unit `enum` events (zero `events()` fn!)
    let src_ok = r#"
import std.verify

enum CounterEv {
    Inc
    Dec
    Reset
}

@verify.model_check
record BoundedCounter {
    count Int
    where count >= 0 && count <= 3
}

impl BoundedCounter {
    pub pure fn init() BoundedCounter {
        BoundedCounter { count = 0 }
    }

    pub pure fn step(self, ev CounterEv) Result[BoundedCounter, Int] {
        match ev {
            CounterEv.Inc => if self.count < 3 { Ok(BoundedCounter { count = self.count + 1 }) } else { Err(1) },
            CounterEv.Dec => if self.count > 0 { Ok(BoundedCounter { count = self.count - 1 }) } else { Err(2) },
            CounterEv.Reset => Ok(BoundedCounter { count = 0 }),
        }
    }
}
"#;
    let prog_ok = parse_and_expand(src_ok);
    let rep_ok = check_program(&prog_ok);
    assert!(
        rep_ok.ok,
        "bare `@verify.model_check` on record with auto unit-enum events must pass; diags: {:?}",
        rep_ok.diagnostics
    );
    assert!(
        rep_ok
            .proofs
            .iter()
            .any(|p| p.obligation.contains("modelcheck(ExhaustiveInModel")
                && p.obligation.contains("BoundedCounter")),
        "expected exhaustive modelcheck proof record for BoundedCounter; got {:?}",
        rep_ok.proofs
    );

    // 2. Negative control: buggy `step` violates `invariant` (`count <= 2` when `count` reaches 3)
    let src_bug = r#"
import std.verify

enum BugEv {
    Bump
}

@verify.model_check
record BuggyCounter {
    count Int
    where count >= 0 && count <= 3
}

impl BuggyCounter {
    pub pure fn init() BuggyCounter {
        BuggyCounter { count = 0 }
    }

    pub pure fn step(self, ev BugEv) Result[BuggyCounter, Int] {
        match ev {
            BugEv.Bump => if self.count < 3 { Ok(BuggyCounter { count = self.count + 1 }) } else { Ok(BuggyCounter { count = 3 }) },
        }
    }

    pub pure fn invariant(self) Bool {
        self.count <= 2
    }
}
"#;
    let prog_bug = parse_and_expand(src_bug);
    let rep_bug = check_program(&prog_bug);
    assert!(
        !rep_bug.ok,
        "buggy record `@verify.model_check` violating `invariant` (`count <= 2` when `count` reaches 3) MUST fail"
    );

    // 3. Truncated `max_depth = 1` on a 3-step machine MUST fail closed (never claim ExhaustiveInModel!)
    let src_trunc = r#"
import std.verify

enum StepEv {
    Next
}

@verify.model_check(max_depth = 1)
record DeepCounter {
    count Int
    where count >= 0 && count <= 5
}

impl DeepCounter {
    pub pure fn init() DeepCounter {
        DeepCounter { count = 0 }
    }

    pub pure fn step(self, ev StepEv) Result[DeepCounter, Int] {
        match ev {
            StepEv.Next => if self.count < 5 { Ok(DeepCounter { count = self.count + 1 }) } else { Err(1) },
        }
    }
}
"#;
    let prog_trunc = parse_and_expand(src_trunc);
    let rep_trunc = check_program(&prog_trunc);
    assert!(
        !rep_trunc.ok,
        "`@verify.model_check(max_depth = 1)` hitting depth cutoff MUST fail closed"
    );
}

// =============================================================================
// Codex R2 Regression Suite — Permanent Fail-Closed Soundness & Correctness
// =============================================================================

#[test]
fn r2_part1_p0_auto_opaque_guards_integer_and_refined_param_domains() {
    // 1. Narrow unsigned parameter (`UInt8`): `ensures x >= 0 && result == 0` MUST NOT allow
    //    Z3 to instantiate the summary axiom at `x = -1` and derive `false` -> `f_u8(1) == 2`!
    let src_u8 = r#"
pure fn f_u8(x UInt8) Int
    ensures x >= 0 && result == 0
{
    0
}

fn bad_u8() Int
    ensures result == 2
{
    f_u8(1 as UInt8)
}
"#;
    let prog_u8 = parse_and_expand(src_u8);
    let rep_u8 = check_program_with_config(
        &prog_u8,
        CheckConfig {
            bypass_fn_cache: true,
            ..CheckConfig::default()
        },
    );
    assert!(
        !rep_u8.ok,
        "P0 soundness (R1-01): UInt8 contract summary MUST NOT become inconsistent on negative SMT Ints!"
    );

    // 1b. Direct SmtQuery check proving Stage-1 auto-opaque guards `UInt8` domain [0, 255]
    //     so `f_u8(1) == 2` is REFUTED (not proved via inconsistent negative instantiation!).
    let mut u8_pure = BTreeMap::new();
    let mut u8_goal = None;
    let probe_u8 = parse(
        r#"
pure fn f_u8(x UInt8) Int
    ensures x >= 0 && result == 0
{ 0 }
fn g() Int
    ensures f_u8(1) == 2
{ 0 }
"#,
    )
    .expect("parse direct u8 probe");
    for item in &probe_u8.items {
        if let taut_syntax::Item::Fn(fd) = item {
            if fd.name == "f_u8" {
                u8_pure.insert("f_u8".into(), fd.clone());
            } else if fd.name == "g" {
                u8_goal = fd.ensures.first().cloned();
            }
        }
    }
    let mut q_u8 = SmtQuery::new(u8_pure);
    q_u8.set_goal_expr(&u8_goal.unwrap(), &BTreeMap::new()).unwrap();
    assert_ne!(
        q_u8.solve(),
        taut_prove::smt::SmtOutcome::Proved,
        "P0 R1-01 direct SmtQuery: `f_u8(1) == 2` MUST NOT be proved via unguarded Stage-1 axiom!"
    );

    // 2. Signed 64-bit `Int` parameter: `L0Fast` proves `x >= i64::MIN` from `Interval::FULL_I64`;
    //    unguarded universal summary would instantiate at `x = i64::MIN - 1` and derive `false`!
    let src_i64 = r#"
pure fn f_i64(x Int) Int
    ensures x >= -9223372036854775808 && result == 0
{
    0
}

fn bad_i64() Int
    ensures result == 2
{
    f_i64(1)
}
"#;
    let prog_i64 = parse_and_expand(src_i64);
    let rep_i64 = check_program_with_config(
        &prog_i64,
        CheckConfig {
            bypass_fn_cache: true,
            ..CheckConfig::default()
        },
    );
    assert!(
        !rep_i64.ok,
        "P0 soundness (R1-01): Int (i64) contract summary MUST guard [i64::MIN, i64::MAX]!"
    );

    // 3. Transitive refined type alias (`Tiny -> Small -> UInt8`):
    //    callee guarantees `x >= 10 && x <= 100 && result == 0`; bogus claim MUST fail,
    //    while valid caller `ensures result == 0` MUST pass!
    let src_alias_bad = r#"
type Small = UInt8 where self <= 100
type Tiny = Small where self >= 10

pure fn f_tiny(x Tiny) Int
    ensures x >= 10 && x <= 100 && result == 0
{
    0
}

fn bad_tiny(v Tiny) Int
    ensures result == 2
{
    f_tiny(v)
}
"#;
    let prog_ab = parse_and_expand(src_alias_bad);
    let rep_ab = check_program_with_config(
        &prog_ab,
        CheckConfig {
            bypass_fn_cache: true,
            ..CheckConfig::default()
        },
    );
    assert!(
        !rep_ab.ok,
        "P0 soundness (R1-01): transitive refined type alias summary MUST NOT prove false claim!"
    );

    let src_alias_ok = r#"
type Small = UInt8 where self <= 100
type Tiny = Small where self >= 10

pure fn f_tiny(x Tiny) Int
    ensures x >= 10 && x <= 100 && result == 0
{
    0
}

fn ok_tiny(v Tiny) Int
    ensures result == 0
{
    f_tiny(v)
}
"#;
    let prog_ao = parse_and_expand(src_alias_ok);
    let rep_ao = check_program_with_config(
        &prog_ao,
        CheckConfig {
            bypass_fn_cache: true,
            ..CheckConfig::default()
        },
    );
    assert!(
        rep_ao.ok,
        "positive control with transitive refined alias must pass; diags: {:?}",
        rep_ao.diagnostics
    );
}

#[test]
fn r2_part1_p0_nested_quantifier_capture_avoiding_and_loop_guards() {
    // 1. P0 R1-02: inner binder `n` shadows outer free variable `n` appearing in outer range `0..n`.
    //    Coalescing into `(forall ((i Int) (n Int)) (=> (and (<= 0 i) (< i n) (<= 0 n) (< n 1)) false))`
    //    was vacuously true! Must fail closed (refuted)!
    let src_capture = r#"
fn bad_nested_capture(n Int) Int
    requires n == 1
    ensures forall i in 0..n { forall n in 0..1 { false } }
{
    0
}
"#;
    let prog_cap = parse_and_expand(src_capture);
    let rep_cap = check_program_with_config(
        &prog_cap,
        CheckConfig {
            bypass_fn_cache: true,
            ..CheckConfig::default()
        },
    );
    assert!(
        !rep_cap.ok,
        "P0 soundness (R1-02): nested shadowed quantifier `forall i in 0..n {{ forall n in 0..1 {{ false }} }}` MUST FAIL!"
    );

    // 2. Positive control: non-capturing nested quantifier still verifies cleanly.
    let src_ok = r#"
fn ok_nested(n Int) Int
    requires n >= 1
    ensures forall i in 0..n { forall j in 0..2 { i >= 0 && j >= 0 } }
{
    0
}
"#;
    let prog_ok = parse_and_expand(src_ok);
    let rep_ok = check_program(&prog_ok);
    assert!(
        rep_ok.ok,
        "valid nested quantifier must still verify; diags: {:?}",
        rep_ok.diagnostics
    );

    // 3. P2 R1-06: bounded expanding array `xs[i] <= xs[i + 1]` and ghost-view loop
    //    `m.get(i) > 0 => m.get(i + 1) > 0` MUST NOT emit auto `:pattern` matching loops!
    let src_loop = parse(
        r#"
fn probe(xs List[Int], n Int) Int
    requires forall i in 0..n { xs[i] <= xs[i + 1] }
{ 0 }
"#,
    )
    .expect("parse bounded array loop probe");
    let req0 = match &src_loop.items[0] {
        taut_syntax::Item::Fn(fd) => fd.requires[0].clone(),
        _ => unreachable!(),
    };
    let mut q = SmtQuery::new(BTreeMap::new());
    q.declare_int("n");
    q.declare_int("__len__xs");
    q.declare_int_array("__arr__xs");
    let empty = BTreeMap::new();
    q.set_goal_expr(&req0, &empty).expect("set bounded loop goal");
    let smt = q.render_smtlib().expect("render smtlib");
    let goal_pos = smt.rfind("(assert (not ").expect("goal assertion");
    assert!(
        !smt[goal_pos..].contains(":pattern"),
        "bounded expanding array quantifier `xs[i] <= xs[i + 1]` must NOT emit `:pattern`:\n{}",
        &smt[goal_pos..]
    );

    // Ghost-view expanding lookup (`m.get(i)` paired with `m.get(i + 1)`)
    let src_ghost = parse(
        r#"
fn probe_ghost(m GhostMap[Int, Int]) Int
    requires forall i Int { m.get(i) > 0 => m.get(i + 1) > 0 }
{ 0 }
"#,
    )
    .expect("parse ghost loop probe");
    let req_g = match &src_ghost.items[0] {
        taut_syntax::Item::Fn(fd) => fd.requires[0].clone(),
        _ => unreachable!(),
    };
    let mut qg = SmtQuery::new(BTreeMap::new());
    qg.declare_int_array("m");
    qg.set_goal_expr(&req_g, &empty).expect("set ghost loop goal");
    let smt_g = qg.render_smtlib().expect("render ghost smtlib");
    let gpos = smt_g.rfind("(assert (not ").expect("ghost goal assertion");
    assert!(
        !smt_g[gpos..].contains(":pattern"),
        "expanding ghost-map quantifier `m.get(i) > 0 => m.get(i + 1) > 0` must NOT emit `:pattern`:\n{}",
        &smt_g[gpos..]
    );
}

#[test]
fn r2_part1_p1_model_check_record_init_events_override_and_coverage() {
    // 1. P1 R1-03: unrelated free `events() List[Int]` MUST NOT shadow unit-enum synthesis on a
    //    buggy `@verify.model_check record`!
    let src_shadow = r#"
import std.verify

pure fn events() List[Int] {
    []
}

enum Ev {
    Boom
}

@verify.model_check
record BuggyWithUnrelatedEvents {
    x Int
    where x >= 0 && x <= 3
}

impl BuggyWithUnrelatedEvents {
    pub pure fn init() BuggyWithUnrelatedEvents {
        BuggyWithUnrelatedEvents { x = 0 }
    }

    pub pure fn step(self, ev Ev) Result[BuggyWithUnrelatedEvents, Int] {
        match ev {
            Ev.Boom => if self.x < 3 { Ok(BuggyWithUnrelatedEvents { x = self.x + 1 }) } else { Ok(BuggyWithUnrelatedEvents { x = 3 }) },
        }
    }

    pub pure fn invariant(self) Bool {
        self.x <= 1
    }
}
"#;
    let prog_shadow = parse_and_expand(src_shadow);
    let rep_shadow = check_program(&prog_shadow);
    assert!(
        !rep_shadow.ok,
        "P1 R1-03: unrelated free `events() List[Int]` MUST NOT hide invariant violation!"
    );

    // 2. P1 R1-03: ambiguous multiple matching associated initializers (`init` + `new`) MUST fail closed!
    let src_ambig = r#"
import std.verify

enum Ev2 {
    Tick
}

@verify.model_check
record AmbigInit {
    x Int
    where x >= 0 && x <= 1
}

impl AmbigInit {
    pub pure fn init() AmbigInit {
        AmbigInit { x = 0 }
    }

    pub pure fn new() AmbigInit {
        AmbigInit { x = 1 }
    }

    pub pure fn step(self, ev Ev2) Result[AmbigInit, Int] {
        match ev {
            Ev2.Tick => Ok(self),
        }
    }
}
"#;
    let prog_ambig = parse_and_expand(src_ambig);
    let rep_ambig = check_program(&prog_ambig);
    assert!(
        !rep_ambig.ok,
        "P1 R1-03: ambiguous `init()` + `new()` on `@verify.model_check record` MUST fail closed!"
    );

    // 3. P1 R1-04: `@verify.model_check(machine = Other)` on `record Foo` MUST fail closed!
    let src_override = r#"
import std.verify

enum Ev3 {
    Step
}

record Other {
    y Int
}

impl Other {
    pub pure fn init() Other { Other { y = 0 } }
    pub pure fn step(self, ev Ev3) Result[Other, Int] { match ev { Ev3.Step => Ok(self) } }
}

@verify.model_check(machine = Other)
record Foo {
    x Int
    where x >= 0
}
"#;
    let prog_ov = parse_and_expand(src_override);
    let rep_ov = check_program(&prog_ov);
    assert!(
        !rep_ov.ok,
        "P1 R1-04: `@verify.model_check(machine = Other)` on `record Foo` MUST fail closed!"
    );

    // 4. P2 R1-07: `@verify.model_check(expect_violation = "inv")` on `record` classifies as
    //    `model_check_negative_controls == 1` and `model_check_safety == 0`!
    let src_neg = r#"
import std.verify

enum NegEv {
    Go
}

@verify.model_check(expect_violation = "ExpectedFailMachine.invariant")
record ExpectedFailMachine {
    x Int
    where x >= 0 && x <= 3
}

impl ExpectedFailMachine {
    pub pure fn init() ExpectedFailMachine {
        ExpectedFailMachine { x = 0 }
    }

    pub pure fn step(self, ev NegEv) Result[ExpectedFailMachine, Int] {
        match ev {
            NegEv.Go => if self.x < 3 { Ok(ExpectedFailMachine { x = self.x + 1 }) } else { Ok(ExpectedFailMachine { x = 3 }) },
        }
    }

    pub pure fn invariant(self) Bool {
        self.x <= 1
    }
}
"#;
    let prog_neg = parse_and_expand(src_neg);
    let rep_neg = check_program(&prog_neg);
    assert!(
        rep_neg.ok,
        "expected-violation negative control record must verify; diags: {:?}",
        rep_neg.diagnostics
    );
    let cov = build_formal_coverage_report(
        &prog_neg,
        &rep_neg,
        &FormalCoverageOptions {
            target: "neg".into(),
            include_std: false,
            include_test_files: true,
        },
    );
    assert_eq!(
        cov.trust_boundary_summary.model_check_negative_controls, 1,
        "P2 R1-07: string-valued `expect_violation` on record must count as negative control: {:?}",
        cov.trust_boundary_summary
    );
    assert_eq!(
        cov.trust_boundary_summary.model_check_safety, 0,
        "P2 R1-07: negative control must NOT be counted as safety proof: {:?}",
        cov.trust_boundary_summary
    );
}

#[test]
fn r2_part1_p2_auto_opaque_stage2_strict_one_level_unfolding() {
    // Caller references BOTH `outer_f(x)` AND `inner_g(x)`, where `outer_f` calls `inner_g`.
    // `outer_f` has weak contract `result >= 0`; `inner_g` has strong contract `result >= x + 5`.
    // Stage 1 fails (`outer_f` weak); Stage 2 unfolds `outer_f` ONLY while keeping `inner_g` opaque!
    let src = parse(
        r#"
pure fn inner_g(x Int) Int
    requires x >= 0 && x <= 1000
    ensures result >= x + 5
{
    let t = (x * 11 + 3) % 41
    let a = if t < 0 { -t } else { t }
    x + 5 + a
}

pure fn outer_f(x Int) Int
    requires x >= 0 && x <= 1000
    ensures result >= 0
{
    inner_g(x) + 1
}

fn holder(x Int) Int
    requires x >= 0 && x <= 1000
    ensures outer_f(x) + inner_g(x) >= x + x + 11
{
    0
}
"#,
    )
    .expect("parse stage2 overlap");
    let mut pure_fns = BTreeMap::new();
    let mut req0 = None;
    let mut ens0 = None;
    for item in &src.items {
        if let taut_syntax::Item::Fn(fd) = item {
            if fd.name == "inner_g" || fd.name == "outer_f" {
                pure_fns.insert(fd.name.clone(), fd.clone());
            } else if fd.name == "holder" {
                req0 = fd.requires.first().cloned();
                ens0 = fd.ensures.first().cloned();
            }
        }
    }
    let mut q = SmtQuery::new(pure_fns);
    q.declare_int("x");
    let empty = BTreeMap::new();
    q.add_premise_expr(&req0.unwrap(), &empty).unwrap();
    q.set_goal_expr(&ens0.unwrap(), &empty).unwrap();

    // Directly verify Stage-2 opacity plan and emitted SMT-LIB2 declarations:
    // `outer_f` is unfolded (`define-fun outer_f`) while `inner_g` remains strictly opaque
    // (`declare-fun inner_g` + contract summary axiom, ZERO `define-fun inner_g`)!
    let (unfold_set, opaque_set) = q
        .stage2_auto_opaque_plan()
        .expect("expected active Stage-2 auto-opaque plan");
    assert!(
        unfold_set.contains("outer_f") && !unfold_set.contains("inner_g"),
        "Stage-2 must unfold ONLY `outer_f`, got unfold={:?} opaque={:?}",
        unfold_set,
        opaque_set
    );
    assert!(
        opaque_set.contains("inner_g") && !opaque_set.contains("outer_f"),
        "Stage-2 must keep `inner_g` strictly opaque, got unfold={:?} opaque={:?}",
        unfold_set,
        opaque_set
    );
    let stage2_smt = q
        .render_stage2_smtlib()
        .expect("stage2 smtlib plan")
        .expect("render stage2 smtlib");
    assert!(
        stage2_smt.contains("(declare-fun inner_g (Int) Int)")
            && !stage2_smt.contains("(define-fun inner_g")
            && stage2_smt.contains("(define-fun outer_f"),
        "Stage-2 SMT-LIB2 must declare `inner_g` uninterpreted and define ONLY `outer_f`:\n{}",
        stage2_smt
    );

    let before = auto_summary_stats();
    let out = q.solve();
    let after = auto_summary_stats();
    assert_eq!(out, taut_prove::smt::SmtOutcome::Proved);
    assert!(
        after.1 > before.1,
        "P2 R1-05: overlapping `outer_f -> inner_g` must discharge in Stage 2 with `inner_g` kept opaque (before={:?}, after={:?})",
        before,
        after
    );
}

#[test]
fn r2_part2_p0_forged_embed_dir_cannot_impersonate_compiler_embed() {
    // Exact Codex Part 2 R1-01 attack: user defines `@distinct type EmbedDir = Int` with a
    // tautological implication `self.raw() == 0 => 7 == 7` on `len(self)`.
    // Verifier MUST NOT seed `FAKE.len() == 7` from syntactic `EmbedDir.from(...)` scraping!
    let src = r#"
@distinct type EmbedDir = Int

impl EmbedDir {
    pub pure fn len(self) Int
        ensures self.raw() == 0 => 7 == 7
    {
        0
    }
}

const FAKE EmbedDir = EmbedDir.from(0)

fn forged_claim() Int
    ensures result == 7
{
    FAKE.len()
}
"#;
    let prog = parse_and_expand(src);
    let rep = check_program(&prog);
    assert!(
        !rep.ok,
        "P0 Part 2 (R1-01): forged user `EmbedDir` with `self.raw() == 0 => 7 == 7` MUST NOT prove `FAKE.len() == 7`!"
    );
}

#[test]
fn r2_part3_trap_report_generics_types_record_update_and_index_mut() {
    let src = r#"
import std.ops

record Pt {
    x Float
    y Float
    count Int
}

record CustomBuf {
    vals List[Int]
}

impl ops.Index for CustomBuf {
    type Key = Int
    type Output = Int
    pure fn index(self, key Int) Int {
        if key >= 0 && key < self.vals.len() { self.vals[key] } else { 0 }
    }
}

impl ops.IndexMut for CustomBuf {
    fn index_set(inout self, key Int, val Int) {
        if key >= 0 && key < self.vals.len() {
            self.vals[key] = val
        }
    }
}

fn narrow_generic[T](x T) UInt8 {
    x as UInt8
}

fn call_generics(a UInt8, b Int) Int {
    let u1 = narrow_generic[UInt8](a)
    let u2 = narrow_generic[Int](b)
    wrapping { (u1 as Int) + (u2 as Int) }
}

fn float_and_field_cast(p Pt) UInt8 {
    let fsum = p.x + p.y
    discard fsum
    p.count as UInt8
}

fn update_with_trap(p Pt, xs List[Int], i Int) Pt {
    Pt { ..p, count = xs[i] }
}

fn builtin_and_custom_assign(inout xs List[Int], inout buf CustomBuf, i Int) {
    xs[i] = 1
    buf[i] = 2
}
"#;
    let prog = parse_and_expand(src);
    let cfg = CheckConfig {
        strict_overflow: true,
        bypass_fn_cache: true,
        ..CheckConfig::default()
    };
    let rep = check_program_with_config(&prog, cfg);
    let trap_rep = collect_residual_traps(&prog, &rep, false);

    // 1. Part 3 #3: generic proof isolation — `narrow_generic[Int]` MUST report residual NarrowingCast,
    //    while `narrow_generic[UInt8]` MUST NOT bleed across instantiations!
    assert!(
        trap_rep.residual_traps.iter().any(|s| {
            s.function.contains("narrow_generic")
                && s.function.contains("Int")
                && s.kind == TrapKind::NarrowingCast
        }),
        "Part 3 #3: expected residual NarrowingCast for `narrow_generic[Int]`, got: {:?}",
        trap_rep.residual_traps
    );
    assert!(
        !trap_rep.residual_traps.iter().any(|s| {
            s.function.contains("narrow_generic")
                && s.function.contains("UInt8")
                && s.kind == TrapKind::NarrowingCast
        }),
        "Part 3 #3: `narrow_generic[UInt8]` should be eliminated (no residual NarrowingCast), got: {:?}",
        trap_rep.residual_traps
    );

    // 2. Part 3 #4: Float fields `p.x + p.y` MUST NOT emit IntOverflow, while `p.count as UInt8`
    //    MUST emit NarrowingCast!
    assert!(
        !trap_rep
            .residual_traps
            .iter()
            .any(|s| s.function == "float_and_field_cast" && s.kind == TrapKind::IntOverflow),
        "Part 3 #4: float addition `p.x + p.y` must NOT report IntOverflow: {:?}",
        trap_rep.residual_traps
    );
    assert!(
        trap_rep
            .residual_traps
            .iter()
            .any(|s| s.function == "float_and_field_cast" && s.kind == TrapKind::NarrowingCast),
        "Part 3 #4: `p.count as UInt8` MUST report residual NarrowingCast: {:?}",
        trap_rep.residual_traps
    );

    // 3. Part 3 #5: `ExprKind::RecordUpdate` MUST visit replacement fields (`xs[i]`)!
    assert!(
        trap_rep
            .residual_traps
            .iter()
            .any(|s| s.function == "update_with_trap" && s.kind == TrapKind::BoundsCheck),
        "Part 3 #5: `RecordUpdate` must report nested `BoundsCheck` on `xs[i]`: {:?}",
        trap_rep.residual_traps
    );

    // 4. Part 3 #6a: builtin `xs[i] = 1` reports BoundsCheck (`index[]=`), while custom `IndexMut`
    //    `buf[i] = 2` does NOT emit a spurious builtin BoundsCheck!
    let assign_bounds: Vec<_> = trap_rep
        .residual_traps
        .iter()
        .filter(|s| s.function == "builtin_and_custom_assign" && s.kind == TrapKind::BoundsCheck)
        .collect();
    assert_eq!(
        assign_bounds.len(),
        1,
        "Part 3 #6a: expected exactly 1 builtin `BoundsCheck` (`xs[i] = 1`) and 0 for custom `IndexMut` `buf[i] = 2`, got: {:?}",
        assign_bounds
    );
    assert_eq!(assign_bounds[0].op, "index[]=");
}

// =============================================================================
// Codex R3 Final Closure Regressions (Parts 1, 2, 3)
// =============================================================================

#[test]
fn r3_part1_explicit_mc_validation_dual_events_nested_range_and_qualified_cov() {
    // 1. Part 1 R2-01: explicit `events = wrong_events` (`List[Int]`) on machine consuming `Ev` MUST fail closed!
    let src_bad_ev = r#"
import std.verify

enum Ev {
    Boom
}

pure fn wrong_events() List[Int] {
    []
}

@verify.model_check(events = wrong_events)
record ExplicitWrongEvents {
    x Int
    where x >= 0 && x <= 3
}

impl ExplicitWrongEvents {
    pub pure fn init() ExplicitWrongEvents { ExplicitWrongEvents { x = 0 } }
    pub pure fn step(self, ev Ev) Result[ExplicitWrongEvents, Int] {
        match ev { Ev.Boom => Ok(ExplicitWrongEvents { x = 3 }) }
    }
    pub pure fn invariant(self) Bool { self.x <= 1 }
}
"#;
    let rep_bad_ev = check_program(&parse_and_expand(src_bad_ev));
    assert!(
        !rep_bad_ev.ok,
        "Part 1 R2-01: explicit `events = wrong_events` returning `List[Int]` MUST fail closed!"
    );

    // 2. Part 1 R2-01: explicit `init = wrong_init` returning `Int` MUST fail closed!
    let src_bad_init = r#"
import std.verify

enum EvI {
    Tick
}

pure fn wrong_init() Int { 0 }

@verify.model_check(init = wrong_init)
record ExplicitWrongInit {
    x Int
}

impl ExplicitWrongInit {
    pub pure fn step(self, ev EvI) Result[ExplicitWrongInit, Int] {
        match ev { EvI.Tick => Ok(self) }
    }
}
"#;
    let rep_bad_init = check_program(&parse_and_expand(src_bad_init));
    assert!(
        !rep_bad_init.ok,
        "Part 1 R2-01: explicit `init = wrong_init` returning `Int` MUST fail closed!"
    );

    // 3. Part 1 R2-02: TWO `@verify.model_check` cases on the SAME record with DIFFERENT unit-enum
    //    event types MUST get distinct synthesized helpers (case 2 must catch `BoomB` violation!).
    let src_dual = r#"
import std.verify

enum EvA {
    SafeA
}

enum EvB {
    BoomB
}

@verify.model_check(name = "case_a", step = DualMachine.step_a)
@verify.model_check(name = "case_b", step = DualMachine.step_b)
record DualMachine {
    x Int
    where x >= 0 && x <= 3
}

impl DualMachine {
    pub pure fn init() DualMachine { DualMachine { x = 0 } }
    pub pure fn step_a(self, ev EvA) Result[DualMachine, Int] {
        match ev { EvA.SafeA => Ok(self) }
    }
    pub pure fn step_b(self, ev EvB) Result[DualMachine, Int] {
        match ev { EvB.BoomB => Ok(DualMachine { x = 3 }) }
    }
    pub pure fn invariant(self) Bool { self.x <= 1 }
}
"#;
    let rep_dual = check_program(&parse_and_expand(src_dual));
    assert!(
        !rep_dual.ok,
        "Part 1 R2-02: second case with `EvB` must NOT reuse `EvA` synthesized helper; must catch `BoomB`!"
    );

    // 4. Part 1 R2-03: Nested quantifier range expression `forall i in 0..n { forall j in 0..xs[i + 1] { xs[i] <= xs[j] } }`
    //    MUST detect `xs[i + 1]` in the range guard and suppress `:pattern`!
    let src_range_loop = parse(
        r#"
fn probe_range_loop(xs List[Int], n Int) Int
    requires forall i in 0..n { forall j in 0..xs[i + 1] { xs[i] <= xs[j] } }
{ 0 }
"#,
    )
    .expect("parse nested range loop");
    let req_rl = match &src_range_loop.items[0] {
        taut_syntax::Item::Fn(fd) => fd.requires[0].clone(),
        _ => unreachable!(),
    };
    let mut q_rl = SmtQuery::new(BTreeMap::new());
    q_rl.declare_int("n");
    q_rl.declare_int("__len__xs");
    q_rl.declare_int_array("__arr__xs");
    q_rl.set_goal_expr(&req_rl, &BTreeMap::new()).unwrap();
    let smt_rl = q_rl.render_smtlib().expect("render smtlib");
    let gpos_rl = smt_rl.rfind("(assert (not ").expect("goal assertion");
    assert!(
        !smt_rl[gpos_rl..].contains(":pattern"),
        "Part 1 R2-03: nested range expression `0..xs[i + 1]` must suppress `:pattern` matching loop:\n{}",
        &smt_rl[gpos_rl..]
    );

    // 5. Part 1 R2-04: Unquoted qualified `expect_violation = ExpectedFailMachine.invariant`
    //    MUST classify as `model_check_negative_controls == 1` and `model_check_safety == 0`!
    let src_qual_neg = r#"
import std.verify

enum QEv {
    Go
}

@verify.model_check(expect_violation = QualNegMachine.invariant)
record QualNegMachine {
    x Int
    where x >= 0 && x <= 3
}

impl QualNegMachine {
    pub pure fn init() QualNegMachine { QualNegMachine { x = 0 } }
    pub pure fn step(self, ev QEv) Result[QualNegMachine, Int] {
        match ev {
            QEv.Go => if self.x < 3 { Ok(QualNegMachine { x = self.x + 1 }) } else { Ok(QualNegMachine { x = 3 }) },
        }
    }
    pub pure fn invariant(self) Bool { self.x <= 1 }
}
"#;
    let prog_qneg = parse_and_expand(src_qual_neg);
    let rep_qneg = check_program(&prog_qneg);
    assert!(
        rep_qneg.ok,
        "qualified negative control must pass; diags: {:?}",
        rep_qneg.diagnostics
    );
    let cov_q = build_formal_coverage_report(
        &prog_qneg,
        &rep_qneg,
        &FormalCoverageOptions {
            target: "qneg".into(),
            include_std: false,
            include_test_files: true,
        },
    );
    assert_eq!(cov_q.trust_boundary_summary.model_check_negative_controls, 1);
    assert_eq!(cov_q.trust_boundary_summary.model_check_safety, 0);
}

#[test]
fn r3_part2_r2_01_mismatched_and_duplicate_embed_dir_meta_never_seeds_facts() {
    // Even if `Program.embedded_dir_consts` contains metadata for `ASSETS`, a forged or
    // mismatched-span declaration MUST NOT inherit trusted `entry_count == 7`!
    let src = r#"
@distinct type EmbedDir = Int

impl EmbedDir {
    pub pure fn len(self) Int { 0 }
}

const ASSETS EmbedDir = EmbedDir.from(42)

fn claim_forged() Int
    ensures result == 7
{
    ASSETS.len()
}
"#;
    let mut prog = parse_and_expand(src);
    prog.embedded_dir_consts.insert(
        "ASSETS".into(),
        taut_syntax::EmbeddedDirConstMeta {
            file_id: 99,
            span_start: 1,
            span_end: 2,
            dir_id: 42,
            entry_count: 7,
        },
    );
    let rep = check_program(&prog);
    assert!(
        !rep.ok,
        "Part 2 R2-01: mismatched declaration span / missing `@embed` attr MUST NOT seed trusted `entry_count == 7`!"
    );
}

#[test]
fn r3_part3_trap_report_transitive_generics_concrete_t_and_match_bindings() {
    let src = r#"
record T {
    v Int
}

fn inner_narrow[X](x X) UInt8 {
    x as UInt8
}

fn outer_wrap[X](x X) UInt8 {
    inner_narrow[X](x)
}

fn use_concrete_t[U](u U, xs List[Int], i Int) Int {
    discard u
    xs[i]
}

fn negate_opt(v Option[Int]) Int {
    match v {
        Some(x) => -x,
        None => 0,
    }
}

fn entry(a Int, xs List[Int], i Int) Int {
    let u = outer_wrap[Int](a)
    let r = use_concrete_t[T](T { v = 1 }, xs, i)
    let n = negate_opt(Some(a))
    wrapping { (u as Int) + r + n }
}
"#;
    let prog = parse_and_expand(src);
    let rep = check_program_with_config(
        &prog,
        CheckConfig {
            strict_overflow: true,
            bypass_fn_cache: true,
            ..CheckConfig::default()
        },
    );
    let trap_rep = collect_residual_traps(&prog, &rep, false);

    // 1. Transitive generic specialization `outer_wrap[Int] -> inner_narrow[Int]` MUST be scanned!
    assert!(
        trap_rep.residual_traps.iter().any(|s| {
            s.function.contains("inner_narrow")
                && s.function.contains("Int")
                && s.kind == TrapKind::NarrowingCast
        }),
        "Part 3 P2: transitive `outer_wrap[Int] -> inner_narrow[Int]` MUST report residual NarrowingCast, got: {:?}",
        trap_rep.residual_traps
    );

    // 2. Concrete nominal type `record T` passed to `use_concrete_t[T]` MUST NOT be rejected as an unbound type param!
    assert!(
        trap_rep.residual_traps.iter().any(|s| {
            s.function.contains("use_concrete_t")
                && s.function.contains("T")
                && s.kind == TrapKind::BoundsCheck
        }),
        "Part 3 P2: concrete `record T` instantiation `use_concrete_t[T]` MUST report residual BoundsCheck, got: {:?}",
        trap_rep.residual_traps
    );

    // 3. Match-bound `Some(x) => -x` MUST resolve `x: Int` and report residual IntOverflow!
    assert!(
        trap_rep
            .residual_traps
            .iter()
            .any(|s| s.function == "negate_opt" && s.kind == TrapKind::IntOverflow),
        "Part 3 P2: match-bound integer negation `Some(x) => -x` MUST report residual IntOverflow, got: {:?}",
        trap_rep.residual_traps
    );
}

#[test]
fn r4_p1_mc_auto_events_collision_plain_aliases_and_tuple_match_traps() {
    // 1. P1 #2: User fn named `__mc_auto_events_ColMachine__ColEv` MUST NOT collide with
    //    synthesized auto-events helper (bumping suffix to `_1` still catches the violation!).
    let src_col = r#"
import std.verify

enum ColEv {
    Boom
}

pure fn __mc_auto_events_ColMachine__ColEv() List[Int] {
    []
}

@verify.model_check
record ColMachine {
    x Int
    where x >= 0 && x <= 3
}

impl ColMachine {
    pub pure fn init() ColMachine { ColMachine { x = 0 } }
    pub pure fn step(self, ev ColEv) Result[ColMachine, Int] {
        match ev { ColEv.Boom => Ok(ColMachine { x = 3 }) }
    }
    pub pure fn invariant(self) Bool { self.x <= 1 }
}
"#;
    let rep_col = check_program(&parse_and_expand(src_col));
    assert!(
        !rep_col.ok,
        "R4 P1 #2: user fn `__mc_auto_events_ColMachine__ColEv` must NOT collide with synthesized helper; must catch violation!"
    );

    // 2. P1 #3: Non-`@distinct` aliases `type State = AliasMachine; type Events = List[AliasEv]`
    //    MUST pass model-check signature validation, while `@distinct type DistinctState = AliasMachine`
    //    MUST fail closed!
    let src_alias_ok = r#"
import std.verify

enum AliasEv {
    Stay
}

record AliasMachine {
    x Int
    where x >= 0 && x <= 1
}

type State = AliasMachine
type Events = List[AliasEv]

pure fn alias_init() State {
    AliasMachine { x = 0 }
}

pure fn alias_events() Events {
    [AliasEv.Stay]
}

@verify.model_check(init = alias_init, events = alias_events)
impl AliasMachine {
    pub pure fn step(self, ev AliasEv) Result[AliasMachine, Int] {
        match ev { AliasEv.Stay => Ok(self) }
    }
}
"#;
    let rep_alias_ok = check_program(&parse_and_expand(src_alias_ok));
    assert!(
        rep_alias_ok.ok,
        "R4 P1 #3: plain type aliases `State` and `Events` must verify cleanly; diags: {:?}",
        rep_alias_ok.diagnostics
    );

    let src_distinct_bad = r#"
import std.verify

enum AliasEv2 {
    Stay
}

record AliasMachine2 {
    x Int
}

@distinct type DistinctState = AliasMachine2

pure fn bad_distinct_init() DistinctState {
    DistinctState.from(AliasMachine2 { x = 0 })
}

@verify.model_check(init = bad_distinct_init)
record AliasMachine2Host {
    x Int
}
"#;
    let rep_distinct_bad = check_program(&parse_and_expand(src_distinct_bad));
    assert!(
        !rep_distinct_bad.ok,
        "R4 P1 #3: `@distinct` alias MUST NOT satisfy non-distinct machine signature check!"
    );

    // 3. P1 #5: `ExprKind::Tuple` scrutinee `match (x, y) { (a, b) => a / b }` AND partial-inference
    //    tuple `match (x, y, [1]) { (a, b, _) => a / b }` MUST infer `(a, b)` as `Int` and report DivByZero!
    let src_tuple = r#"
fn div_tuple(x Int, y Int) Int {
    match (x, y) {
        (a, b) => a / b,
    }
}

fn div_tuple_with_list(x Int, y Int) Int {
    match (x, y, [1]) {
        (a, b, _) => a / b,
    }
}
"#;
    let prog_t = parse_and_expand(src_tuple);
    let rep_t = check_program_with_config(
        &prog_t,
        CheckConfig {
            strict_overflow: true,
            bypass_fn_cache: true,
            ..CheckConfig::default()
        },
    );
    let trap_t = collect_residual_traps(&prog_t, &rep_t, false);
    assert!(
        trap_t
            .residual_traps
            .iter()
            .any(|s| s.function == "div_tuple" && s.kind == TrapKind::DivByZero),
        "R4 P1 #5: `match (x, y) {{ (a, b) => a / b }}` MUST report residual DivByZero, got: {:?}",
        trap_t.residual_traps
    );
    assert!(
        trap_t
            .residual_traps
            .iter()
            .any(|s| s.function == "div_tuple_with_list" && s.kind == TrapKind::DivByZero),
        "R5 P1 #2: `match (x, y, [1]) {{ (a, b, _) => a / b }}` MUST report residual DivByZero, got: {:?}",
        trap_t.residual_traps
    );

    // 4. R5 P1 #1: Explicit `machine = Alias` (plain type alias) normalizes to `Machine` and verifies cleanly!
    let src_machine_alias = r#"
import std.verify

enum MAEv {
    Stay
}

record MAMachine {
    x Int
    where x >= 0 && x <= 1
}

type MAState = MAMachine

impl MAMachine {
    pub pure fn step(self, ev MAEv) Result[MAMachine, Int] {
        match ev { MAEv.Stay => Ok(self) }
    }
}

pure fn ma_make() MAState {
    MAMachine { x = 0 }
}

@verify.model_check(machine = MAState, init = ma_make)
fn ma_harness() Int {
    0
}
"#;
    let rep_ma = check_program(&parse_and_expand(src_machine_alias));
    assert!(
        rep_ma.ok,
        "R5 P1 #1: explicit `machine = MAState` plain alias must normalize to `MAMachine` and pass; diags: {:?}",
        rep_ma.diagnostics
    );

    // 5. R6 P1: Branch merge of partial-`Any` tuples in `if`/`match` + `?` (`Try`) unwrapping:
    //    - `if cond { (r?, 0) } else { (x, 0) }` preserves `a: Int` and reports `-a` IntOverflow!
    //    - `if cond { (f(x), 0) } else { (x, 0) }` merges `(Any, Int)` + `(Int, Int)` -> `(Int, Int)`!
    let src_branch_merge = r#"
fn branch_tuple_try(cond Bool, r Result[Int, Int], x Int) Result[Int, Int] {
    let (a, b) = if cond { (r?, 0) } else { (x, 0) }
    discard b
    Ok(-a)
}

fn branch_tuple_any_merge(cond Bool, x Int) Int {
    let f = |n Int| n
    let (a, b) = if cond { (f(x), 0) } else { (x, 0) }
    discard b
    -a
}

fn branch_option_tuple_any_merge(cond Bool, x Int) Int {
    let f = |n Int| n
    let opt = if cond { Some((f(x), 0)) } else { Some((x, 0)) }
    match opt {
        Some((a, _)) => -a,
        None => 0,
    }
}
"#;
    let prog_bm = parse_and_expand(src_branch_merge);
    let rep_bm = check_program_with_config(
        &prog_bm,
        CheckConfig {
            strict_overflow: true,
            bypass_fn_cache: true,
            ..CheckConfig::default()
        },
    );
    let trap_bm = collect_residual_traps(&prog_bm, &rep_bm, false);
    assert!(
        trap_bm
            .residual_traps
            .iter()
            .any(|s| s.function == "branch_tuple_try" && s.kind == TrapKind::IntOverflow),
        "R6 P1: `let (a, b) = if cond {{ (r?, 0) }} else {{ (x, 0) }}; -a` must report IntOverflow, got: {:?}",
        trap_bm.residual_traps
    );
    assert!(
        trap_bm
            .residual_traps
            .iter()
            .any(|s| s.function == "branch_tuple_any_merge" && s.kind == TrapKind::IntOverflow),
        "R6 P1: merging `(Any, Int)` + `(Int, Int)` in `if` must preserve `a: Int` and report IntOverflow, got: {:?}",
        trap_bm.residual_traps
    );
    assert!(
        trap_bm
            .residual_traps
            .iter()
            .any(|s| s.function == "branch_option_tuple_any_merge" && s.kind == TrapKind::IntOverflow),
        "R7 polish: merging `Option[(Any, Int)]` + `Option[(Int, Int)]` must preserve `a: Int` and report IntOverflow, got: {:?}",
        trap_bm.residual_traps
    );
}

#[test]
fn r8_trap_report_block_let_shadowing_preserves_inner_type() {
    let src = r#"
const SH_X Float = 1.0

fn if_let_shadow_outer_float(flag Bool, x Float, n Int, other Option[Int], divisor Int) Int {
    discard x
    let opt = if flag {
        let x = n
        Some(x)
    } else {
        other
    }
    match opt {
        Some(v) => (-v) / divisor,
        None => 0,
    }
}

fn if_let_unknown_rhs_shadow_outer_float(flag Bool, x Float, n Int, other Option[Int], divisor Int) Int {
    discard x
    let f = |k Int| k
    let opt = if flag {
        let x = f(n)
        Some(x)
    } else {
        other
    }
    match opt {
        Some(v) => (-v) / divisor,
        None => 0,
    }
}

fn if_let_unknown_rhs_shadow_module_const(flag Bool, n Int, other Option[Int], divisor Int) Int {
    let f = |k Int| k
    let opt = if flag {
        let SH_X = f(n)
        Some(SH_X)
    } else {
        other
    }
    match opt {
        Some(v) => (-v) / divisor,
        None => 0,
    }
}

fn block_tuple_shadow_outer_float(flag Bool, x Float, n Int, other Option[Int], divisor Int) Int {
    discard x
    let opt = if flag {
        let (x, y) = (n, 0)
        discard y
        Some(x)
    } else {
        other
    }
    match opt {
        Some(v) => (-v) / divisor,
        None => 0,
    }
}

fn plain_block_let_shadow_outer_float(x Float, n Int, divisor Int) Int {
    discard x
    let opt = {
        let x = n
        Some(x)
    }
    match opt {
        Some(v) => (-v) / divisor,
        None => 0,
    }
}
"#;
    let prog = parse_and_expand(src);
    let rep = check_program_with_config(
        &prog,
        CheckConfig {
            bypass_fn_cache: true,
            ..CheckConfig::default()
        },
    );
    assert!(
        rep.diagnostics.iter().all(|d| d.code == "E0430") && rep.diagnostics.len() == 5,
        "R8 block-shadowing fixture must typecheck with zero type errors (only the 5 unproved E0430 div-by-zero checks); diags: {:?}",
        rep.diagnostics
    );
    let trap = collect_residual_traps(&prog, &rep, false);
    for fname in [
        "if_let_shadow_outer_float",
        "if_let_unknown_rhs_shadow_outer_float",
        "if_let_unknown_rhs_shadow_module_const",
        "block_tuple_shadow_outer_float",
        "plain_block_let_shadow_outer_float",
    ] {
        assert!(
            trap.residual_traps
                .iter()
                .any(|s| s.function == fname && s.kind == TrapKind::DivByZero),
            "R8: `{fname}` must respect inner `let` shadowing and report residual DivByZero, got: {:?}",
            trap.residual_traps
        );
        assert!(
            trap.residual_traps
                .iter()
                .any(|s| s.function == fname && s.kind == TrapKind::IntOverflow),
            "R8: `{fname}` must infer `v: Int` (not outer `Float` or `Any`) and report residual IntOverflow on `-v`, got: {:?}",
            trap.residual_traps
        );
    }
}
