//! Slim Formal-First Integration Tests for Phase A + S1 + S5 Native Formal Engines.
//! Follows `formal-testing-governance.md`: 1 positive + 1 fault-injection negative test per rule.

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::Command;
use taut_syntax::parse;
use taut_verify::{
    AutoharnessOptions, CheckConfig, IncrementalDb, ProofTier, TrustReportOptions, check_program,
    check_program_with_config, extract_trust_cone_raw, run_autoharness,
};

fn check_src(src: &str) -> taut_verify::CheckReport {
    let prog = parse(src).expect("parse failed");
    let mut cfg = CheckConfig::default();
    cfg.bypass_fn_cache = true;
    check_program_with_config(&prog, cfg)
}

// =========================================================================
// 1. S1 Automatic `requires` Vacuity Check (`E0460` / `W0460`)
// =========================================================================

#[test]
fn s1_vacuity_allows_satisfiable_and_rejects_contradictory_requires_fail_closed() {
    // Positive: satisfiable preconditions pass cleanly with 0 errors and 0 W0460 warnings.
    let ok_src = r#"
pub pure fn valid_range(x Int) Int
    requires x > 0 && x < 10
    ensures result > 0 && result <= 10
{
    x + 1
}
"#;
    let ok_rep = check_src(ok_src);
    assert!(ok_rep.ok, "valid_range must pass: {:?}", ok_rep.diagnostics);
    assert!(
        !ok_rep.warnings.iter().any(|w| w.code == "W0460"),
        "satisfiable requires must not emit W0460"
    );

    // Fault-injection negative 1 (L0 contradiction): `x > 5 && x < 2` with bogus `ensures result == 999`.
    let vac_l0_src = r#"
pub pure fn vacuous_l0(x Int) Int
    requires x > 5 && x < 2
    ensures result == 999
{
    x
}
"#;
    let vac_l0 = check_src(vac_l0_src);
    assert!(!vac_l0.ok, "vacuous L0 preconditions with ensures MUST fail closed");
    assert!(
        vac_l0.diagnostics.iter().any(|d| d.code == "E0460"),
        "expected E0460 vacuity error, got: {:?}",
        vac_l0.diagnostics
    );
    assert!(
        !vac_l0.proofs.iter().any(|p| p.obligation.contains("ensures on `vacuous_l0`")),
        "must not emit bogus ensures proof on vacuous function"
    );

    // Fault-injection negative 2 (L1 Z3 relational contradiction): `x + y > 10 && x < 3 && y < 3`.
    let vac_z3_src = r#"
pub pure fn vacuous_z3(x Int, y Int) Int
    requires x + y > 10 && x < 3 && y < 3
    ensures result == 42
{
    x + y
}
"#;
    let vac_z3 = check_src(vac_z3_src);
    assert!(!vac_z3.ok, "vacuous Z3 relational preconditions MUST fail closed");
    assert!(
        vac_z3.diagnostics.iter().any(|d| d.code == "E0460"),
        "expected E0460 from Z3 vacuity check, got: {:?}",
        vac_z3.diagnostics
    );

    // Fault-injection negative 3 (without `ensures`): contradictory `requires` emits `W0460`.
    let vac_warn_src = r#"
pub pure fn vacuous_no_ensures(x Int) Int
    requires x > 10 && x < 5
{
    x
}
"#;
    let vac_warn = check_src(vac_warn_src);
    assert!(
        vac_warn.warnings.iter().any(|w| w.code == "W0460"),
        "expected W0460 warning on contradictory requires without ensures, got warnings: {:?}",
        vac_warn.warnings
    );
}

// =========================================================================
// 2. Private Helper Post-Summary Auto-Inference + Sound Cache Invalidation
// =========================================================================

#[test]
fn private_helper_auto_summary_positive_negative_and_cache_invalidation() {
    // Positive: unannotated private helpers with early return & modulo index discharge caller proofs!
    let ok_src = r#"
fn clamp_nonneg(x Int) Int {
    if x < 0 {
        return 0
    }
    x
}

fn wrap_index(i Int, xs List[Int]) Int
    requires i >= 0 && len(xs) > 0
{
    i % len(xs)
}

pub fn read_wrapped(i Int, xs List[Int]) Int
    requires len(xs) > 0
{
    let safe_i = clamp_nonneg(i)
    let idx = wrap_index(safe_i, xs)
    xs[idx]
}
"#;
    let ok_rep = check_src(ok_src);
    assert!(
        ok_rep.ok,
        "private helper auto-summaries should discharge caller bounds/requires: {:?}",
        ok_rep.diagnostics
    );
    assert!(
        !ok_rep.proved_safe_indices.is_empty(),
        "caller `xs[idx]` should be statically proved in-bounds via private helper auto-summary"
    );

    // Fault-injection negative: corrupting private helper `clamp_nonneg` to return `-1` must fail caller!
    let bad_src = r#"
fn clamp_nonneg(x Int) Int {
    if x < 0 {
        return -1
    }
    x
}

fn wrap_index(i Int, xs List[Int]) Int
    requires i >= 0 && len(xs) > 0
{
    i % len(xs)
}

pub fn read_wrapped(i Int, xs List[Int]) Int
    requires len(xs) > 0
{
    let safe_i = clamp_nonneg(i)
    let idx = wrap_index(safe_i, xs)
    xs[idx]
}
"#;
    let bad_rep = check_src(bad_src);
    assert!(
        !bad_rep.ok,
        "corrupted private helper returning -1 MUST fail caller requires check"
    );

    // Cache soundness: editing only the private helper body in IncrementalDb & per-fn cache MUST invalidate caller!
    let db = IncrementalDb::new();
    db.set_file("helper_cache.taut", ok_src);
    let r1 = db.check_file("helper_cache.taut").expect("check r1");
    assert!(r1.ok, "initial cached check should pass: {:?}", r1.diagnostics);
    db.set_file("helper_cache.taut", bad_src);
    let r2 = db.check_file("helper_cache.taut").expect("check r2");
    assert!(
        !r2.ok,
        "IncrementalDb MUST invalidate caller when private helper body changes"
    );
    // Also exercise per-function cache directly (`bypass_fn_cache: false`)
    let p_ok = parse(ok_src).unwrap();
    let p_bad = parse(bad_src).unwrap();
    assert!(check_program(&p_ok).ok);
    assert!(
        !check_program(&p_bad).ok,
        "per-function cache MUST invalidate caller when private helper body changes"
    );
}

// =========================================================================
// 3. `record where` Field-Read Auto-Projection (Sealed vs Unsealed D-65)
// =========================================================================

#[test]
fn record_where_field_read_auto_projection_positive_and_unsealed_negative() {
    // Positive: tuple-embedded record & list-element record auto-project `where` invariants with 0 asserts!
    let ok_src = r#"
pub record SpanRange {
    pub lo Int
    pub hi Int
    where lo >= 0 && lo <= hi
}

pub record Divisor {
    pub d Int
    where d > 0
}

pub pure fn span_width_from_tuple(pair (SpanRange, Int)) Int
    ensures result >= 0
{
    pair.0.hi - pair.0.lo
}

pub pure fn div_by_list_record(xs List[Divisor], i Int) Int
    requires i >= 0 && i < len(xs)
{
    100 / xs[i].d
}
"#;
    let ok_rep = check_src(ok_src);
    assert!(
        ok_rep.ok,
        "sealed record field reads should auto-project `where` invariants: {:?}",
        ok_rep.diagnostics
    );

    // Fault-injection negative (D-65 soundness): unsealed record mid-mutation MUST NOT project broken invariant!
    let bad_src = r#"
pub record Divisor {
    pub d Int
    where d > 0
}

pub fn broken_mid_mutation(inout box_d Divisor) Int {
    box_d.d = 0
    let boom = 100 / box_d.d
    box_d.d = 1
    boom
}
"#;
    let bad_rep = check_src(bad_src);
    assert!(
        !bad_rep.ok,
        "unsealed record with `d = 0` inside mutate MUST NOT auto-project `d > 0`"
    );
    assert!(
        bad_rep.diagnostics.iter().any(|d| d.code == "E0430"),
        "expected E0430 div-by-zero on unsealed mutated field, got: {:?}",
        bad_rep.diagnostics
    );
}

// =========================================================================
// 4. Relational Path Refinement (`if a < b`, `if a == b`, `if a != b`)
// =========================================================================

#[test]
fn relational_path_refinement_proves_in_l0fast_and_rejects_weak_guard() {
    // Positive: `if a < b` refines BOTH `a` and `b`, `if a != b` proves `a - b != 0`, `if a == b` propagates bounds — ALL in L0Fast (0 Z3)!
    let ok_src = r#"
pub pure fn rel_lt_refines_both(a Int, b Int) Int
    requires a >= 0 && b >= 0
    ensures result >= 0
{
    if a < b {
        let next = a + 1
        let q = 100 / b
        next - next + q
    } else {
        a - b
    }
}

pub pure fn rel_ne_div_safe(a Int, b Int) Int {
    if a != b {
        100 / (a - b)
    } else {
        0
    }
}

pub pure fn rel_eq_propagates_positive(a Int, b Int) Int
    requires a > 0
{
    if a == b {
        100 / b
    } else {
        0
    }
}
"#;
    let mut ok_prog = parse(ok_src).expect("parse");
    taut_syntax::assign_node_ids(&mut ok_prog);
    let mut ok_cfg = CheckConfig::default();
    ok_cfg.bypass_fn_cache = true;
    let ok_rep = check_program_with_config(&ok_prog, ok_cfg);
    assert!(
        ok_rep.ok,
        "relational path refinement must pass cleanly: {:?}",
        ok_rep.diagnostics
    );
    let ok_traps = taut_verify::collect_residual_traps(&ok_prog, &ok_rep, false);
    assert!(
        ok_traps.summary.overflow_eliminated >= 3,
        "expected `a + 1`, `next - next`, `a - b` overflow-elided via relational refinement, got {:?}",
        ok_traps.summary
    );
    assert_eq!(
        ok_traps.summary.div_zero_residual, 0,
        "expected all 3 relational divisions proved div-by-zero safe, got {:?}",
        ok_traps
    );
    let l1_count = ok_rep
        .proofs
        .iter()
        .filter(|p| p.tier == ProofTier::L1Smt)
        .count();
    assert_eq!(
        l1_count, 0,
        "all relational path proofs should discharge in L0Fast with 0 Z3 calls, got proofs: {:?}",
        ok_rep.proofs
    );

    // Fault-injection negative: `if a <= b` allows `a == b`, so `100 / (a - b)` MUST be rejected!
    let bad_src = r#"
pub pure fn rel_le_allows_zero(a Int, b Int) Int {
    if a <= b {
        100 / (a - b)
    } else {
        0
    }
}
"#;
    let bad_rep = check_src(bad_src);
    assert!(
        !bad_rep.ok && bad_rep.diagnostics.iter().any(|d| d.code == "E0430"),
        "weak `a <= b` guard must fail div-by-zero check, got: {:?}",
        bad_rep.diagnostics
    );
}

// =========================================================================
// 5. Counterexample Shrinking (Small Human-Readable Z3 Counterexamples)
// =========================================================================

#[test]
fn counterexample_shrinking_minimizes_values_while_preserving_violation() {
    // Positive: unconstrained refutation shrinks `x` and `y` to tiny values (e.g. `|v| <= 2`).
    let src = r#"
pub pure fn bad_sum(x Int, y Int) Int
    requires x >= 0 && y >= 0
    ensures result > 1000
{
    x + y
}
"#;
    let rep = check_src(src);
    assert!(!rep.ok, "bad_sum must fail ensures");
    let diag = rep
        .diagnostics
        .iter()
        .find(|d| d.code == "V1004")
        .expect("expected V1004 postcondition violation");
    assert!(
        !diag.counterexample.is_empty(),
        "expected concrete counterexample, got: {:?}",
        diag
    );
    let x: i128 = diag
        .counterexample
        .get("x")
        .expect("missing x in counterexample")
        .parse()
        .expect("x must parse as int");
    let y: i128 = diag
        .counterexample
        .get("y")
        .expect("missing y in counterexample")
        .parse()
        .expect("y must parse as int");
    assert!(x >= 0 && y >= 0, "shrunk model must satisfy requires: x={x}, y={y}");
    assert!(x + y <= 1000, "shrunk model must still violate ensures: x={x}, y={y}");
    assert!(
        x <= 2 && y <= 2,
        "expected shrunk counterexample values <= 2, got x={x}, y={y}"
    );

    // Constrained boundary check: `x >= 50, y >= 0`, `ensures x + y > 100` -> `y` shrinks to `0`, `x` stays small!
    let src2 = r#"
pub pure fn bad_boundary(x Int, y Int) Int
    requires x >= 50 && y >= 0
    ensures result > 100
{
    x + y
}
"#;
    let rep2 = check_src(src2);
    let diag2 = rep2
        .diagnostics
        .iter()
        .find(|d| d.code == "V1004")
        .expect("expected V1004");
    let x2: i128 = diag2.counterexample["x"].parse().unwrap();
    let y2: i128 = diag2.counterexample["y"].parse().unwrap();
    assert!(x2 >= 50 && y2 >= 0 && x2 + y2 <= 100, "invalid model x={x2}, y={y2}");
    assert_eq!(y2, 0, "expected y to shrink to 0, got y={y2} (x={x2})");
}

// =========================================================================
// 6. Trust-Report, Autoharness & CLI E2E (`--trust-report`, `--spec-mutate`, `--autoharness`)
// =========================================================================

#[test]
fn trust_report_raw_and_autoharness_library_contracts() {
    let src = r#"
pub pure fn clean_inc(x Int) Int
    requires x >= 0 && x < 1000
    ensures result == x + 1
{
    x + 1
}

pub pure fn risky_add(a Int, b Int) Int {
    a + b
}
"#;
    let mut prog = parse(src).expect("parse");
    taut_syntax::assign_node_ids(&mut prog);
    let rep = check_program(&prog);
    assert!(rep.ok, "base check should pass: {:?}", rep.diagnostics);

    // 1. Trust-cone raw metric extraction
    let raw = extract_trust_cone_raw(
        &prog,
        &rep,
        &TrustReportOptions {
            target: "inline.taut".into(),
            include_std: false,
            include_tests: false,
            ..Default::default()
        },
    );
    assert_eq!(raw.total_fns, 2);
    assert_eq!(raw.postcondition_proved_fns, 1, "clean_inc has ensures");
    assert_eq!(raw.precondition_only_fns, 0);
    assert_eq!(raw.safety_only_fns, 1, "risky_add has 0 requires and 0 ensures");
    assert_eq!(raw.domain_theorem_pinned_fns, 0);
    assert_eq!(raw.lean4_certified_contracts, 0);
    assert!(raw.obligation_classes.safety >= 1);
    assert!(raw.obligation_classes.functional_contract >= 1);
    assert_eq!(raw.overflow_eliminated, 1, "clean_inc `x + 1` eliminated");
    assert_eq!(raw.overflow_residual, 1, "risky_add `a + b` residual");
    assert!(raw.l0_fast_count > 0);

    // 2. S5 Autoharness: clean_inc proved_clean, risky_add flagged with shrunk overflow counterexample!
    let ah = run_autoharness(
        &prog,
        &AutoharnessOptions {
            target: "inline.taut".into(),
            include_std: false,
            include_tests: false,
        },
    );
    assert_eq!(ah.total_harnesses, 2);
    assert_eq!(ah.proved_clean, 1);
    assert_eq!(ah.with_residual_traps, 1);
    let clean_res = ah.functions.iter().find(|f| f.fn_name == "clean_inc").unwrap();
    assert!(clean_res.proved_clean);
    let risky_res = ah.functions.iter().find(|f| f.fn_name == "risky_add").unwrap();
    assert!(!risky_res.proved_clean);
    assert!(!risky_res.residual_traps.is_empty());
    assert!(
        !risky_res.residual_traps[0].counterexample.is_empty(),
        "autoharness should synthesize a concrete counterexample for overflowing `a + b`"
    );
    let table = ah.render_table();
    assert!(table.contains("[PROVED_CLEAN]") && table.contains("[RESIDUAL_TRAPS]"));
}

fn find_taut_cli_binary() -> Option<PathBuf> {
    if let Ok(p) = std::env::var("TAUT_BIN") {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return Some(pb);
        }
    }
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let root = manifest_dir.parent()?.parent()?;
    let ext = if cfg!(windows) { ".exe" } else { "" };
    for profile in ["debug", "release"] {
        let cand = root.join("target").join(profile).join(format!("taut{}", ext));
        if cand.is_file() {
            return Some(cand);
        }
    }
    None
}

#[test]
fn cli_e2e_trust_report_spec_mutate_and_autoharness() {
    let Some(taut_bin) = find_taut_cli_binary() else {
        // Only runs when `taut` CLI binary has been built (built by CI & verification step).
        return;
    };
    let tmp_dir = std::env::temp_dir().join(format!("taut_phase_a_e2e_{}", std::process::id()));
    let _ = std::fs::create_dir_all(&tmp_dir);
    let sample_path = tmp_dir.join("sample.taut");
    let json_path = tmp_dir.join("trust.json");

    let sample_src = r#"
pub pure fn strong_inc(x Int) Int
    requires x >= 0 && x < 100
    ensures result == x + 1
{
    x + 1
}

pub pure fn weak_spec(x Int) Int
    requires x >= 0 && x < 100
    ensures true
{
    x + 1
}

pub pure fn unguarded_div(a Int, b Int) Int {
    a + b
}
"#;
    std::fs::write(&sample_path, sample_src).expect("write sample.taut");

    // 1. `--trust-report` + `--trust-report-json` (executed via Pure-Taut `packages/taut-kernel/trust_report.taut`!)
    let out_tr = Command::new(&taut_bin)
        .args([
            "check",
            sample_path.to_str().unwrap(),
            "--trust-report",
            "--trust-report-json",
            json_path.to_str().unwrap(),
        ])
        .output()
        .expect("run taut check --trust-report");
    let stdout_tr = String::from_utf8_lossy(&out_tr.stdout);
    let stderr_tr = String::from_utf8_lossy(&out_tr.stderr);
    assert!(
        out_tr.status.success(),
        "taut check --trust-report failed:\nstdout={}\nstderr={}",
        stdout_tr,
        stderr_tr
    );
    assert!(stdout_tr.contains("3D Trust-Cone Health Receipt"), "stdout={}", stdout_tr);
    assert!(stdout_tr.contains("Residual Trap Density"), "stdout={}", stdout_tr);
    assert!(stdout_tr.contains("Trust-Cone Surface Ratio"), "stdout={}", stdout_tr);
    assert!(stdout_tr.contains("D-53 non-conflating"), "stdout={}", stdout_tr);
    let tr_json = std::fs::read_to_string(&json_path).expect("read trust.json");
    assert!(tr_json.contains("taut-trust-report-v1"), "json={}", tr_json);
    assert!(
        tr_json.contains("\"function_coverage\"")
            && tr_json.contains("\"obligation_classes\"")
            && tr_json.contains("\"precondition_only\"")
            && tr_json.contains("\"postcondition_proved\"")
            && tr_json.contains("\"lean4_certified_contracts\""),
        "expected Phase 3.0 honest coverage + 5-class obligation JSON:\n{}",
        tr_json
    );

    // 2. `--spec-mutate` (Pure-Taut `packages/taut-kernel/spec_mutate.taut`!)
    let out_sm = Command::new(&taut_bin)
        .args(["check", sample_path.to_str().unwrap(), "--spec-mutate"])
        .output()
        .expect("run taut check --spec-mutate");
    let stdout_sm = String::from_utf8_lossy(&out_sm.stdout);
    let stderr_sm = String::from_utf8_lossy(&out_sm.stderr);
    assert!(
        out_sm.status.success(),
        "taut check --spec-mutate failed:\nstdout={}\nstderr={}",
        stdout_sm,
        stderr_sm
    );
    assert!(
        stdout_sm.contains("[STRONG] strong_inc"),
        "strong_inc should kill 100% of mutants:\n{}",
        stdout_sm
    );
    assert!(
        stdout_sm.contains("[WEAK SPEC] weak_spec") && stdout_sm.contains("[SURVIVED]"),
        "weak_spec (`ensures true`) must be flagged as WEAK SPEC with SURVIVED mutants:\n{}",
        stdout_sm
    );

    // 3. `--autoharness` (S5 symbolic harnesses)
    let out_ah = Command::new(&taut_bin)
        .args(["check", sample_path.to_str().unwrap(), "--autoharness"])
        .output()
        .expect("run taut check --autoharness");
    let stdout_ah = String::from_utf8_lossy(&out_ah.stdout);
    let stderr_ah = String::from_utf8_lossy(&out_ah.stderr);
    assert!(
        out_ah.status.success(),
        "taut check --autoharness failed:\nstdout={}\nstderr={}",
        stdout_ah,
        stderr_ah
    );
    assert!(
        stdout_ah.contains("[PROVED_CLEAN]") && stdout_ah.contains("strong_inc"),
        "strong_inc should be proved_clean:\n{}",
        stdout_ah
    );
    assert!(
        stdout_ah.contains("[RESIDUAL_TRAPS]")
            && stdout_ah.contains("unguarded_div")
            && stdout_ah.contains("counterexample:"),
        "unguarded_div should report residual trap + counterexample:\n{}",
        stdout_ah
    );

    let _ = std::fs::remove_dir_all(&tmp_dir);
    let _ = BTreeMap::<String, String>::new();
}

// =========================================================================
// 7. R1 Review Soundness Regression Guards (P0 + P1 Fail-Closed Negative Tests)
// =========================================================================

#[test]
fn r1_soundness_guards_early_return_escaping_let_receiver_and_param_collision() {
    // 1. P0: `let` initializer containing nested early `return 0` MUST NOT normalize to `[1, 1]`!
    let esc_let_src = r#"
fn escaping_let(flag Bool) Int {
    let y = if flag { return 0 } else { 1 }
    return y
}

pub fn div_by_escaping_let(flag Bool) Int {
    100 / escaping_let(flag)
}
"#;
    let esc_rep = check_src(esc_let_src);
    assert!(
        !esc_rep.ok && esc_rep.diagnostics.iter().any(|d| d.code == "E0430"),
        "escaping `return 0` inside `let` initializer must not falsely prove NonZero: {:?}",
        esc_rep.diagnostics
    );

    // 2. P0: user `Factory.filled(n, 0)` returning `[]` MUST NOT infer `len(result) == n`!
    let factory_src = r#"
pub record Factory {
    pub tag Int
}

impl Factory {
    pub pure fn filled(n Int, v Int) List[Int] {
        let empty List[Int] = []
        empty
    }
}

fn make_via_factory(n Int) List[Int] {
    Factory.filled(n, 0)
}

pub fn check_factory_len(n Int) Int
    requires n > 0
    ensures result == n
{
    let xs = make_via_factory(n)
    len(xs)
}
"#;
    let fac_rep = check_src(factory_src);
    assert!(
        !fac_rep.ok && fac_rep.diagnostics.iter().any(|d| d.code == "V1004"),
        "user `Factory.filled(n, 0)` must NOT falsely infer `len(result) == n`: {:?}",
        fac_rep.diagnostics
    );

    // 3. P0: parameter named `__len__xs` colliding with `xs List[Int]` internal length symbol
    //    MUST NOT infer `result >= 0` from `len(xs) >= 0`!
    let collide_src = r#"
fn collide_param(xs List[Int], __len__xs Int) Int {
    if __len__xs > 10 {
        return __len__xs
    }
    __len__xs
}

pub fn call_collide(xs List[Int], k Int) Int
    ensures result >= 0
{
    collide_param(xs, k)
}
"#;
    let col_rep = check_src(collide_src);
    assert!(
        !col_rep.ok && col_rep.diagnostics.iter().any(|d| d.code == "V1004"),
        "colliding `__len__xs` integer param must NOT alias `len(xs) >= 0`: {:?}",
        col_rep.diagnostics
    );
}

#[test]
fn r1_autoharness_fails_closed_when_private_helper_contract_fails() {
    // 4. P1: public caller relying on a broken private helper MUST NOT be marked `[PROVED_CLEAN]`!
    let src = r#"
fn broken_helper() Int
    ensures result > 0
{
    0
}

pub fn pub_caller() Int {
    let d = broken_helper()
    100 / d
}
"#;
    let prog = parse(src).expect("parse");
    let ah = run_autoharness(
        &prog,
        &AutoharnessOptions {
            target: "broken_dep.taut".into(),
            include_std: false,
            include_tests: false,
        },
    );
    assert!(!ah.program_verified_ok, "program verification must fail on broken_helper");
    assert_eq!(ah.proved_clean, 0, "pub_caller must NOT be certified proved_clean");
    assert_eq!(ah.with_unverified_deps, 1, "pub_caller should be flagged unverified_dep");
    let caller = ah.functions.iter().find(|f| f.fn_name == "pub_caller").unwrap();
    assert!(!caller.proved_clean && caller.unverified_dep);
    let table = ah.render_table();
    assert!(
        table.contains("[UNVERIFIED_DEP]") && !table.contains("[PROVED_CLEAN]"),
        "table must fail closed with [UNVERIFIED_DEP]:\n{}",
        table
    );
}
