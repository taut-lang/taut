//! Ergonomic Verification DX tests:
//! - A1: Contract-Summary-First Verification (Auto-Opaque + bounded 1-level fallback)
//! - A2: Automatic Quantifier Trigger Inference (Auto-Trigger + anti-loop guard)
//! - A3: Residual Runtime-Trap Report (`collect_residual_traps`)
//! - A4: Lightweight `@verify.model_check` directly on `record` (auto unit-enum events + defaults)

use std::collections::BTreeMap;
use taut_prove::smt::{SmtQuery, auto_summary_stats};
use taut_syntax::parser::parse;
use taut_verify::{
    CheckConfig, TrapKind, check_program, check_program_with_config, collect_residual_traps,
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
    requires a >= 10 && b >= 1
    ensures result >= a + b + 2
{
    assert complex_hash_step(a, b) + complex_hash_step(b, a) >= a + b + 2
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
    requires x >= 0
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
    requires x >= 0
    ensures result >= x + 11
{
    assert outer_weak(x) >= x + 11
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
