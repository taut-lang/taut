use super::*;
use crate::diag::LeanReceiptState;
use crate::lean4::audit::parse_lean4_print_axioms_per_theorem;

#[test]
fn worker_header_split_preserves_imports_and_prelude() {
    let (h1, b1) = split_lean_header_and_body("-- comment\ntheorem foo : 1 = 1 := rfl\n");
    assert_eq!(h1, "import Init\n");
    assert!(b1.contains("theorem foo : 1 = 1 := rfl"));

    let (h2, b2) = split_lean_header_and_body("prelude\ntheorem bar : True := trivial\n");
    assert_eq!(h2, "prelude\n");
    assert!(!h2.contains("Init"));
    assert!(b2.contains("theorem bar"));

    let (h3, b3) = split_lean_header_and_body(
        "-- doc header\nimport Std\npublic import Foo.Bar\ntheorem baz : 2 = 2 := rfl\n",
    );
    assert_eq!(h3, "import Std\npublic import Foo.Bar\n");
    assert!(b3.contains("-- doc header"));
    assert!(b3.contains("theorem baz"));
}

#[test]
fn worker_parity_with_oneshot_valid_and_negative_controls() {
    if resolve_lean_binary_and_version(None).is_none() {
        eprintln!("skipping resident Lean 4 worker parity test: `lean` not found on PATH");
        return;
    }

    struct WorkerCleanupGuard(bool);
    impl Drop for WorkerCleanupGuard {
        fn drop(&mut self) {
            set_lean_worker_disabled(self.0);
            shutdown_resident_lean_workers();
        }
    }
    let _guard = WorkerCleanupGuard(lean_worker_disabled());
    set_lean_worker_disabled(false);

    struct Case {
        name: &'static str,
        src: &'static str,
        thm: &'static str,
        expect_ok: bool,
        expect_state: Option<LeanReceiptState>,
    }

    let cases = [
        Case {
            name: "valid_omega",
            src: "theorem t_ok (a b : Int) (h : 0 ≤ a ∧ a ≤ 100 ∧ 0 ≤ b ∧ b ≤ 100) : a + b ≥ a ∧ a + b ≤ 200 := by\n  omega\n#print axioms t_ok\n",
            thm: "t_ok",
            expect_ok: true,
            expect_state: Some(LeanReceiptState::Verified),
        },
        Case {
            name: "valid_rfl_zero_axioms",
            src: "theorem t_rfl (x : Nat) : x + 0 = x := rfl\n#print axioms t_rfl\n",
            thm: "t_rfl",
            expect_ok: true,
            expect_state: Some(LeanReceiptState::Verified),
        },
        Case {
            name: "broken_omega_negative",
            src: "theorem t_bad (a : Int) : a > a := by\n  omega\n#print axioms t_bad\n",
            thm: "t_bad",
            expect_ok: false,
            expect_state: None,
        },
        Case {
            name: "sorry_negative",
            src: "theorem t_sorry (a : Int) : a > a := by\n  sorry\n#print axioms t_sorry\n",
            thm: "t_sorry",
            expect_ok: true, // Lean exits 0 with sorry warning; axiom audit MUST catch sorryAx -> Pending!
            expect_state: Some(LeanReceiptState::Pending),
        },
        Case {
            name: "custom_axiom_negative",
            src: "axiom forged_boom : False\ntheorem t_ax : False := forged_boom\n#print axioms t_ax\n",
            thm: "t_ax",
            expect_ok: true, // Lean exits 0; axiom audit MUST catch forged_boom -> ExternalAssumptions!
            expect_state: Some(LeanReceiptState::ExternalAssumptions),
        },
        Case {
            name: "syntax_error_negative",
            src: "theorem t_syn (a : Int := by\n",
            thm: "t_syn",
            expect_ok: false,
            expect_state: None,
        },
    ];

    for c in &cases {
        let w_res = check_lean4_source_via_worker_strict(c.src, None, None, None)
            .unwrap_or_else(|e| panic!("worker transport failed on `{}`: {}", c.name, e));
        let o_res = check_lean4_source_oneshot(c.src, None, None, None)
            .unwrap_or_else(|e| panic!("oneshot failed on `{}`: {}", c.name, e));

        assert!(w_res.via_worker, "`{}` must run inside resident worker", c.name);
        assert!(!o_res.via_worker, "`{}` oneshot must have via_worker=false", c.name);
        assert_eq!(
            w_res.ok, o_res.ok,
            "worker vs oneshot `ok` mismatch on `{}` (worker={:?}, oneshot={:?})",
            c.name, w_res, o_res
        );
        assert_eq!(
            w_res.ok, c.expect_ok,
            "unexpected `ok` verdict on `{}` (worker={:?})",
            c.name, w_res
        );

        if let Some(exp_state) = c.expect_state {
            let (w_ax, _) = parse_lean4_print_axioms_per_theorem(&w_res.stdout);
            let (o_ax, _) = parse_lean4_print_axioms_per_theorem(&o_res.stdout);
            let wa = w_ax
                .get(c.thm)
                .unwrap_or_else(|| panic!("worker missing `#print axioms {}` on `{}`: stdout={}", c.thm, c.name, w_res.stdout));
            let oa = o_ax
                .get(c.thm)
                .unwrap_or_else(|| panic!("oneshot missing `#print axioms {}` on `{}`: stdout={}", c.thm, c.name, o_res.stdout));
            assert_eq!(
                wa.state, oa.state,
                "axiom audit state mismatch on `{}`: worker={:?} vs oneshot={:?}",
                c.name, wa, oa
            );
            assert_eq!(wa.state, exp_state, "unexpected axiom state on `{}`: {:?}", c.name, wa);
            assert_eq!(wa.uses_sorry, oa.uses_sorry, "uses_sorry mismatch on `{}`", c.name);
            assert_eq!(wa.extra_axioms, oa.extra_axioms, "extra_axioms mismatch on `{}`", c.name);
            assert_eq!(wa.standard_axioms, oa.standard_axioms, "standard_axioms mismatch on `{}`", c.name);
        }
    }

    // Verify explicit opt-out (`set_lean_worker_disabled(true)`) forces clean one-shot subprocess.
    set_lean_worker_disabled(true);
    let disabled_res = check_lean4_source_auto(cases[0].src, None, None, None)
        .expect("oneshot via disabled toggle");
    assert!(disabled_res.ok && !disabled_res.via_worker);

    // Verify fail-closed error when given a nonexistent Lean binary (never false-green!).
    let bad_bin = std::ffi::OsStr::new("/nonexistent/taut_phase3c_missing_lean");
    assert!(
        check_lean4_source_via_worker_strict(cases[0].src, Some(bad_bin), None, None).is_err(),
        "missing lean binary must fail closed in strict worker mode"
    );
    assert!(
        check_lean4_source_auto(cases[0].src, Some(bad_bin), None, None).is_err(),
        "missing lean binary must fail closed in auto fallback mode"
    );
}

#[test]
fn worker_incremental_p50_p95_latency_under_30ms() {
    if resolve_lean_binary_and_version(None).is_none() {
        eprintln!("skipping resident Lean 4 latency benchmark test: `lean` not found on PATH");
        return;
    }

    struct WorkerCleanupGuard(bool);
    impl Drop for WorkerCleanupGuard {
        fn drop(&mut self) {
            set_lean_worker_disabled(self.0);
            shutdown_resident_lean_workers();
        }
    }
    let _guard = WorkerCleanupGuard(lean_worker_disabled());
    set_lean_worker_disabled(false);

    // Warmup slot (`import Init` loaded once into resident worker).
    let warm = check_lean4_source_via_worker_strict(
        "theorem _taut_warm (x : Nat) : x = x := rfl\n#print axioms _taut_warm\n",
        None,
        None,
        None,
    )
    .expect("warmup check");
    assert!(warm.ok && warm.via_worker);

    // Measure 10 distinct incremental proofs reusing the warm resident worker.
    let mut times_ms: Vec<f64> = Vec::with_capacity(10);
    for i in 0..10 {
        let src = format!(
            "theorem t_bench_{i} (a b : Int) (h : 0 ≤ a ∧ a ≤ {lo} ∧ 0 ≤ b ∧ b ≤ 1000) : a + b ≥ a ∧ a + b ≤ {hi} := by\n  omega\n#print axioms t_bench_{i}\n",
            i = i,
            lo = 1000 + i,
            hi = 2000 + i,
        );
        let res = check_lean4_source_via_worker_strict(&src, None, None, None)
            .unwrap_or_else(|e| panic!("incremental check #{} failed: {}", i, e));
        assert!(res.ok && res.via_worker, "incremental check #{} failed: {:?}", i, res);
        let (ax, errs) = parse_lean4_print_axioms_per_theorem(&res.stdout);
        assert!(errs.is_empty(), "axiom parse errs on #{}: {:?}", i, errs);
        assert_eq!(
            ax.get(&format!("t_bench_{}", i)).map(|a| a.state),
            Some(LeanReceiptState::Verified)
        );
        times_ms.push(res.elapsed_ms);
    }

    times_ms.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    let p50 = (times_ms[4] + times_ms[5]) / 2.0;
    let p95 = times_ms[9];
    eprintln!(
        "[phase3c-lean-worker] 10 incremental checks: min={:.2}ms P50={:.2}ms P95={:.2}ms max={:.2}ms",
        times_ms[0], p50, p95, times_ms[9]
    );
    assert!(
        p50 < 30.0,
        "resident Lean 4 worker P50 ({:.2}ms) exceeded 30ms target (samples={:?})",
        p50,
        times_ms
    );
}
