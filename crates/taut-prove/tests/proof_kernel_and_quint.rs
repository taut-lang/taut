use std::fs;
use taut_prove::{
    FarkasLinearLe, KERNEL_PROOF_FORMAT, KernelBvOp, KernelCmp, KernelProofBundle, KernelProofCert,
    KernelRule, ModelCheckVerdict, check_program_protocols, export_kernel_proof_bundle,
    export_program_quint_specs, export_program_tla_specs, export_quint_specs, export_tla_specs,
    render_program_quint_specs, render_program_tla_specs, run_mir_hybrid_pass, verify_kernel_cert,
    verify_kernel_rule, verify_proof_certificates_dir,
};
use taut_syntax::parse;

#[test]
fn minimal_proof_kernel_verifies_valid_rules_and_rejects_tampered_or_unsound_fail_closed() {
    let valid_cert = KernelProofCert::new(
        1,
        "Odd + Odd => Even and bounds/termination".into(),
        "L0-Kernel".into(),
        vec![
            KernelRule::CongruenceAdd {
                modulus: 2,
                r1: 1,
                r2: 1,
                r_out: 0,
                dividend_lo: None,
                dividend_hi: None,
            },
            KernelRule::IntervalContains {
                lo: 1,
                hi: 100,
                req_lo: Some(0),
                req_hi: Some(255),
            },
            KernelRule::IntervalAdd {
                a_lo: 1,
                a_hi: 10,
                b_lo: 2,
                b_hi: 20,
                sum_lo: 3,
                sum_hi: 30,
            },
            KernelRule::LinearCombination {
                coeffs: vec![2, 3],
                lhs_vals: vec![4, 5],
                rhs_bound: 23,
                cmp: KernelCmp::Eq,
            },
            KernelRule::BoundsIndexSafe {
                idx_lo: 0,
                idx_hi: 7,
                len_lo: 8,
            },
            KernelRule::OctagonTriangle {
                xy_hi: 3,
                yz_hi: 4,
                xz_hi: 7,
            },
            KernelRule::InductionTermination {
                base_ok: true,
                measure_init: 10,
                measure_after: 9,
            },
            KernelRule::EqualSubst {
                lhs: "x".into(),
                rhs: "42".into(),
                template: "x + 1".into(),
                substituted: "42 + 1".into(),
            },
        ],
    );
    assert!(
        verify_kernel_cert(&valid_cert, None).is_ok(),
        "valid algebraic proof certificate must pass minimal kernel"
    );

    // Negative 1: tampered SHA-256 -> Fail-Closed
    let mut tampered = valid_cert.clone();
    tampered.obligation = "forged obligation".into();
    assert!(
        verify_kernel_cert(&tampered, None).is_err(),
        "tampered certificate must be rejected fail-closed"
    );

    // Negative 2: unsound congruence (Odd + Even != Even) -> Fail-Closed
    let bad_cong = KernelProofCert::new(
        2,
        "unsound parity".into(),
        "L0-Kernel".into(),
        vec![KernelRule::CongruenceAdd {
            modulus: 2,
            r1: 1,
            r2: 0,
            r_out: 0,
            dividend_lo: None,
            dividend_hi: None,
        }],
    );
    assert!(
        verify_kernel_cert(&bad_cong, None).is_err(),
        "unsound congruence must be rejected fail-closed"
    );

    // Negative 3: out-of-bounds index (idx_hi == len_lo) -> Fail-Closed
    let bad_bounds = KernelProofCert::new(
        3,
        "oob".into(),
        "L0-Kernel".into(),
        vec![KernelRule::BoundsIndexSafe {
            idx_lo: 0,
            idx_hi: 8,
            len_lo: 8,
        }],
    );
    assert!(
        verify_kernel_cert(&bad_bounds, None).is_err(),
        "out-of-bounds index proof must be rejected fail-closed"
    );

    // Negative 4: empty proof steps -> Fail-Closed
    let empty = KernelProofCert::new(4, "empty".into(), "L0-Kernel".into(), vec![]);
    assert!(
        verify_kernel_cert(&empty, None).is_err(),
        "empty proof must be rejected fail-closed"
    );

    // Honest certification check: unbacked `ProofTier::L0Fast` records MUST NOT fabricate fake placeholder certs!
    let dir = std::env::temp_dir().join(format!("taut_kernel_audit_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    let proofs = vec![taut_prove::ProofRecord::new(
        "Odd + Odd => Even (mod 2)",
        taut_prove::ProofTier::L0Fast,
        taut_syntax::Span::default(),
        taut_prove::ObligationKind::Safety,
        taut_prove::ObligationCategory::OtherSafety,
        "<test>",
        0,
    )];
    let count_unbacked = export_kernel_proof_bundle(&dir, &proofs, &[]).expect("export unbacked kernel bundle");
    assert_eq!(
        count_unbacked, 0,
        "unbacked L0Fast records must NEVER synthesize dummy placeholder certificates"
    );
    let unbacked_bundle: KernelProofBundle =
        serde_json::from_str(&fs::read_to_string(dir.join("kernel_proofs.json")).unwrap()).unwrap();
    assert_eq!(unbacked_bundle.total_l0_obligations, 1);
    assert_eq!(unbacked_bundle.certified_l0_obligations, 0);
    assert_eq!(unbacked_bundle.uncertified_l0_obligations, 1);

    // End-to-end directory export with real concrete witness + `--solver kernel` verification
    let real_witnesses = vec![(
        "Odd + Odd => Even (mod 2)".into(),
        KernelRule::CongruenceAdd {
            modulus: 2,
            r1: 1,
            r2: 1,
            r_out: 0,
            dividend_lo: None,
            dividend_hi: None,
        },
    )];
    let count = taut_prove::export_kernel_proof_bundle_with_witnesses(
        &dir,
        &proofs,
        &[],
        &real_witnesses,
    )
    .expect("export kernel bundle with concrete witness");
    assert_eq!(count, 1);

    let audit = verify_proof_certificates_dir(&dir, "kernel").expect("kernel audit");
    assert!(audit.ok, "kernel audit should pass: {:?}", audit);
    assert_eq!(audit.verified, 1);
    assert_eq!(audit.solver, "taut-kernel-v1");

    // Corrupt kernel_proofs.json on disk -> must fail closed!
    let mut bundle: KernelProofBundle =
        serde_json::from_str(&fs::read_to_string(dir.join("kernel_proofs.json")).unwrap()).unwrap();
    assert_eq!(bundle.format, KERNEL_PROOF_FORMAT);
    assert_eq!(bundle.certified_l0_obligations, 1);
    assert_eq!(bundle.uncertified_l0_obligations, 0);
    bundle.certificates[0].obligation = "corrupted".into();
    fs::write(
        dir.join("kernel_proofs.json"),
        serde_json::to_string_pretty(&bundle).unwrap(),
    )
    .unwrap();
    let bad_audit = verify_proof_certificates_dir(&dir, "kernel").expect("tampered audit");
    assert!(!bad_audit.ok, "tampered kernel bundle must fail closed");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn quint_and_tla_builtin_exports_work_while_user_state_machines_fail_closed() {
    let dir = std::env::temp_dir().join(format!("taut_quint_export_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);

    // 1. Built-in hand-authored distributed protocols -> .qnt + .scope.json and .tla + .cfg
    let builtin_files = export_quint_specs(&dir).expect("export builtin quint specs");
    assert_eq!(builtin_files.len(), 6, "expected 3 .qnt + 3 .scope.json files");
    let fenced_qnt = fs::read_to_string(dir.join("FencedExecution.qnt")).unwrap();
    assert!(fenced_qnt.contains("module FencedExecution {"));
    assert!(fenced_qnt.contains("val safety_inv ="));
    assert!(fenced_qnt.contains("temporal liveness ="));
    let fenced_scope: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(dir.join("FencedExecution.scope.json")).unwrap())
            .unwrap();
    assert_eq!(fenced_scope["format"], "taut-quint-scope-v1");
    assert_eq!(fenced_scope["backend"], "quint");
    assert_eq!(fenced_scope["qnt_sha256"].as_str().unwrap().len(), 64);

    let builtin_tla = export_tla_specs(&dir).expect("export builtin tla specs");
    assert_eq!(builtin_tla.len(), 2, "expected FencedExecution.tla + .cfg");
    assert!(dir.join("FencedExecution.tla").is_file());

    // 2. Empty / non-StateMachine program -> Ok(vec![]) and writes zero files
    let empty_prog = parse("pub pure fn inc(x Int) Int { x + 1 }\n").expect("parse non-sm");
    assert_eq!(render_program_quint_specs(&empty_prog).unwrap(), vec![]);
    assert_eq!(render_program_tla_specs(&empty_prog).unwrap(), vec![]);
    let non_sm_dir = dir.join("non_sm_out");
    assert_eq!(
        export_program_quint_specs(&empty_prog, &non_sm_dir).expect("non-sm quint export"),
        Vec::<String>::new()
    );
    assert_eq!(
        export_program_tla_specs(&empty_prog, &non_sm_dir).expect("non-sm tla export"),
        Vec::<String>::new()
    );
    assert!(
        !non_sm_dir.exists(),
        "empty/non-StateMachine export must not create vacuous output files"
    );

    // 3. DEF-198 fail-closed negative control: user `impl StateMachine` MUST error and write ZERO files
    let user_src = r#"
pub record CounterProto {
    count Int
    active Bool
}

impl StateMachine for CounterProto {
    pub fn step_inc(inout self) {
        self.count = self.count + 1
    }
    pub fn step_stop(inout self) {
        self.active = false
    }
}
"#;
    let prog = parse(user_src).expect("parse user state machine");

    let qnt_render_err = render_program_quint_specs(&prog)
        .expect_err("user impl StateMachine Quint render MUST fail closed");
    assert!(
        qnt_render_err.contains("CounterProto") && qnt_render_err.contains("DEF-198"),
        "expected target name & DEF-198 in Quint error, got: {}",
        qnt_render_err
    );
    let tla_render_err = render_program_tla_specs(&prog)
        .expect_err("user impl StateMachine TLA+ render MUST fail closed");
    assert!(
        tla_render_err.contains("CounterProto") && tla_render_err.contains("DEF-198"),
        "expected target name & DEF-198 in TLA+ error, got: {}",
        tla_render_err
    );

    let user_qnt_dir = dir.join("user_qnt_must_not_exist");
    let qnt_err = export_program_quint_specs(&prog, &user_qnt_dir)
        .expect_err("user impl StateMachine Quint export MUST fail closed");
    assert_eq!(qnt_err.kind(), std::io::ErrorKind::Unsupported);
    assert!(
        !user_qnt_dir.exists(),
        "fail-closed Quint export must create ZERO files or directories"
    );

    let user_tla_dir = dir.join("user_tla_must_not_exist");
    let tla_err = export_program_tla_specs(&prog, &user_tla_dir)
        .expect_err("user impl StateMachine TLA+ export MUST fail closed");
    assert_eq!(tla_err.kind(), std::io::ErrorKind::Unsupported);
    assert!(
        !user_tla_dir.exists(),
        "fail-closed TLA+ export must create ZERO files or directories"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn mir_hybrid_summary_reports_exact_coverage_percentage() {
    let synthetic = taut_prove::HybridVerifySummary {
        mir_proved: 3,
        mir_refuted: 1,
        mir_unknown: 0,
        mir_unsupported_fallback: 1,
        ..Default::default()
    };
    assert_eq!(synthetic.total_checked(), 5);
    assert!((synthetic.mir_coverage_pct() - 80.0).abs() < 1e-6);

    let has_z3 = std::process::Command::new("z3")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    if !has_z3 {
        return;
    }

    let src = r#"
pub pure fn double_pos(x Int) Int
    requires x >= 0 && x <= 1000
    ensures result >= 0 && result == x + x
{
    x * 2
}

pub pure fn max2(a Int, b Int) Int
    ensures result >= a && result >= b
{
    if a >= b { a } else { b }
}
"#;
    let prog = parse(src).expect("parse");
    let (diags, summary) = run_mir_hybrid_pass(&prog);
    assert!(diags.is_empty(), "unexpected diagnostics: {:?}", diags);
    assert_eq!(summary.mir_proved, 2);
    assert_eq!(summary.total_checked(), 2);
    assert!((summary.mir_coverage_pct() - 100.0).abs() < 1e-6);
}

#[test]
fn farkas_unsat_kernel_audits_linear_contradictions_fail_closed() {
    // 1. Valid 3-cycle contradiction: (x - y <= 0), (y - z <= 0), (z - x <= -1) with [1, 1, 1] -> 0 <= -1
    let valid_cycle = KernelRule::FarkasUnsat {
        constraints: vec![
            FarkasLinearLe {
                terms: vec![("x".into(), 1), ("y".into(), -1)],
                rhs: 0,
            },
            FarkasLinearLe {
                terms: vec![("y".into(), 1), ("z".into(), -1)],
                rhs: 0,
            },
            FarkasLinearLe {
                terms: vec![("z".into(), 1), ("x".into(), -1)],
                rhs: -1,
            },
        ],
        multipliers: vec![1, 1, 1],
    };
    assert!(
        verify_kernel_rule(&valid_cycle, None).is_ok(),
        "valid 3-cycle Farkas UNSAT proof must pass kernel audit"
    );

    // 2. Valid weighted linear contradiction: (2x + y <= 4), (-x <= -2), (-y <= -1) with [1, 2, 1] -> 0 <= -1
    let valid_weighted = KernelRule::FarkasUnsat {
        constraints: vec![
            FarkasLinearLe {
                terms: vec![("x".into(), 2), ("y".into(), 1)],
                rhs: 4,
            },
            FarkasLinearLe {
                terms: vec![("x".into(), -1)],
                rhs: -2,
            },
            FarkasLinearLe {
                terms: vec![("y".into(), -1)],
                rhs: -1,
            },
        ],
        multipliers: vec![1, 2, 1],
    };
    let cert = KernelProofCert::new(
        1,
        "farkas linear contradiction".into(),
        "L1-SMT".into(),
        vec![valid_weighted],
    );
    let bundle = KernelProofBundle::from_certs(vec![cert]);
    let dir = std::env::temp_dir().join(format!("taut_farkas_kernel_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    fs::write(
        dir.join("kernel_proofs.json"),
        serde_json::to_string_pretty(&bundle).unwrap(),
    )
    .unwrap();
    let audit = verify_proof_certificates_dir(&dir, "kernel").expect("kernel audit");
    assert!(audit.ok, "valid Farkas bundle must audit cleanly: {:?}", audit);

    // 3. Fail-Closed negative controls:
    // (a) Negative multiplier
    let bad_neg_mult = KernelRule::FarkasUnsat {
        constraints: vec![
            FarkasLinearLe {
                terms: vec![("x".into(), 1)],
                rhs: 0,
            },
            FarkasLinearLe {
                terms: vec![("x".into(), 1)],
                rhs: 1,
            },
        ],
        multipliers: vec![1, -1],
    };
    assert!(verify_kernel_rule(&bad_neg_mult, None).is_err());

    // (b) Non-cancelling variable coefficient
    let bad_uncancelled = KernelRule::FarkasUnsat {
        constraints: vec![
            FarkasLinearLe {
                terms: vec![("x".into(), 1), ("y".into(), -1)],
                rhs: -1,
            },
            FarkasLinearLe {
                terms: vec![("y".into(), 1)],
                rhs: 0,
            },
        ],
        multipliers: vec![1, 1],
    };
    assert!(verify_kernel_rule(&bad_uncancelled, None).is_err());

    // (c) Non-negative RHS (0 <= 0 is NOT a contradiction)
    let bad_non_neg_rhs = KernelRule::FarkasUnsat {
        constraints: vec![
            FarkasLinearLe {
                terms: vec![("x".into(), 1)],
                rhs: 5,
            },
            FarkasLinearLe {
                terms: vec![("x".into(), -1)],
                rhs: -5,
            },
        ],
        multipliers: vec![1, 1],
    };
    assert!(verify_kernel_rule(&bad_non_neg_rhs, None).is_err());

    // (d) Mismatched lengths and empty constraints
    let bad_len = KernelRule::FarkasUnsat {
        constraints: vec![FarkasLinearLe {
            terms: vec![],
            rhs: -1,
        }],
        multipliers: vec![1, 2],
    };
    assert!(verify_kernel_rule(&bad_len, None).is_err());
    let bad_empty = KernelRule::FarkasUnsat {
        constraints: vec![],
        multipliers: vec![],
    };
    assert!(verify_kernel_rule(&bad_empty, None).is_err());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn euf_congruence_closure_and_bv_bounds_kernel_audit_fail_closed() {
    // 1. Valid EUF Congruence Closure UNSAT:
    //    a == b, c == e, f(a, c) == d, g(d) == h(b)  |-  g(f(b, e)) == h(a)
    let valid_euf = KernelRule::EufUnsat {
        equalities: vec![
            ("a".into(), "b".into()),
            ("c".into(), "e".into()),
            ("f(a, c)".into(), "d".into()),
            ("g(d)".into(), "h(b)".into()),
        ],
        diseq: ("g(f(b, e))".into(), "h(a)".into()),
    };
    assert!(
        verify_kernel_rule(&valid_euf, None).is_ok(),
        "valid EUF congruence closure proof must verify"
    );

    // Negative EUF: missing `c == e`, malformed term, empty equalities
    let bad_euf_missing = KernelRule::EufUnsat {
        equalities: vec![
            ("a".into(), "b".into()),
            ("f(a, c)".into(), "d".into()),
        ],
        diseq: ("f(b, e)".into(), "d".into()),
    };
    assert!(verify_kernel_rule(&bad_euf_missing, None).is_err());

    let bad_euf_syntax = KernelRule::EufUnsat {
        equalities: vec![("f(a".into(), "b".into())],
        diseq: ("a".into(), "b".into()),
    };
    assert!(verify_kernel_rule(&bad_euf_syntax, None).is_err());

    let bad_euf_empty = KernelRule::EufUnsat {
        equalities: vec![],
        diseq: ("a".into(), "a".into()),
    };
    assert!(verify_kernel_rule(&bad_euf_empty, None).is_err());

    // 2. Valid BitVector Bounds UNSAT certificates (no-wrap Add, wrapping Add, BitAnd mask, BitOr mask, Shl, Shr)
    let bv_nowrap_add = KernelRule::BvBoundsUnsat {
        bits: 8,
        signed: false,
        op: KernelBvOp::Add,
        a_lo: 0,
        a_hi: 100,
        b_lo: 0,
        b_hi: 155,
        out_lo: 0,
        out_hi: 255,
        require_no_wrap: true,
        forbid_lo: None,
        forbid_hi: None,
        a_mask: None,
        b_mask: None,
    };
    assert!(verify_kernel_rule(&bv_nowrap_add, None).is_ok());

    let bv_wrap_add = KernelRule::BvBoundsUnsat {
        bits: 8,
        signed: false,
        op: KernelBvOp::Add,
        a_lo: 200,
        a_hi: 220,
        b_lo: 100,
        b_hi: 120,
        out_lo: 44,
        out_hi: 84,
        require_no_wrap: false,
        forbid_lo: Some(0),
        forbid_hi: Some(43),
        a_mask: None,
        b_mask: None,
    };
    assert!(verify_kernel_rule(&bv_wrap_add, None).is_ok());

    let bv_mask = KernelRule::BvBoundsUnsat {
        bits: 32,
        signed: false,
        op: KernelBvOp::BitAnd,
        a_lo: 0,
        a_hi: 1_000_000,
        b_lo: 0,
        b_hi: 63,
        out_lo: 0,
        out_hi: 63,
        require_no_wrap: true,
        forbid_lo: Some(64),
        forbid_hi: Some(1_000_000),
        a_mask: None,
        b_mask: None,
    };
    assert!(verify_kernel_rule(&bv_mask, None).is_ok());

    // Disjoint AArch64 bitfields: `(0x8b000000 | (rm << 16)) & (rn << 5) == 0` and OR fits UInt32
    let bv_disjoint_and = KernelRule::BvBoundsUnsat {
        bits: 64,
        signed: true,
        op: KernelBvOp::BitAnd,
        a_lo: 0x8b00_0000,
        a_hi: 0x8b1f_0000,
        b_lo: 0,
        b_hi: 0x0000_03e0,
        out_lo: 0,
        out_hi: 0,
        require_no_wrap: true,
        forbid_lo: Some(1),
        forbid_hi: Some(i64::MAX as i128),
        a_mask: Some(0x8b1f_0000),
        b_mask: Some(0x0000_03e0),
    };
    assert!(verify_kernel_rule(&bv_disjoint_and, None).is_ok());

    let bv_disjoint_or_u32 = KernelRule::BvBoundsUnsat {
        bits: 64,
        signed: true,
        op: KernelBvOp::BitOr,
        a_lo: 0x8b00_0000,
        a_hi: 0x8b1f_03e0,
        b_lo: 0,
        b_hi: 31,
        out_lo: 0x8b00_0000,
        out_hi: 0x8b1f_03ff,
        require_no_wrap: true,
        forbid_lo: Some(0x1_0000_0000),
        forbid_hi: Some(i64::MAX as i128),
        a_mask: Some(0x8b1f_03e0),
        b_mask: Some(0x0000_001f),
    };
    assert!(verify_kernel_rule(&bv_disjoint_or_u32, None).is_ok());

    let bv_shl = KernelRule::BvBoundsUnsat {
        bits: 64,
        signed: true,
        op: KernelBvOp::Shl,
        a_lo: 0,
        a_hi: 31,
        b_lo: 16,
        b_hi: 16,
        out_lo: 0,
        out_hi: 31 << 16,
        require_no_wrap: true,
        forbid_lo: Some((31 << 16) + 1),
        forbid_hi: Some(i64::MAX as i128),
        a_mask: None,
        b_mask: None,
    };
    assert!(verify_kernel_rule(&bv_shl, None).is_ok());

    // Negative disjoint check: overlapping bitmasks `0x1f0 & 0x1f = 0x10 != 0` MUST be rejected!
    let bv_bad_disjoint = KernelRule::BvBoundsUnsat {
        bits: 64,
        signed: true,
        op: KernelBvOp::BitAnd,
        a_lo: 0,
        a_hi: 0x1f0,
        b_lo: 0,
        b_hi: 0x1f,
        out_lo: 0,
        out_hi: 0,
        require_no_wrap: true,
        forbid_lo: Some(1),
        forbid_hi: Some(i64::MAX as i128),
        a_mask: Some(0x1f0),
        b_mask: Some(0x1f),
    };
    assert!(verify_kernel_rule(&bv_bad_disjoint, None).is_err());

    let bv_shr = KernelRule::BvBoundsUnsat {
        bits: 16,
        signed: false,
        op: KernelBvOp::Shr,
        a_lo: 0,
        a_hi: 1024,
        b_lo: 4,
        b_hi: 4,
        out_lo: 0,
        out_hi: 64,
        require_no_wrap: true,
        forbid_lo: Some(65),
        forbid_hi: Some(65535),
        a_mask: None,
        b_mask: None,
    };
    assert!(verify_kernel_rule(&bv_shr, None).is_ok());

    // Negative BV: wraparound rejected when `require_no_wrap = true`, overlapping forbid, bad shift
    let bv_bad_wrap = KernelRule::BvBoundsUnsat {
        bits: 8,
        signed: false,
        op: KernelBvOp::Add,
        a_lo: 200,
        a_hi: 220,
        b_lo: 100,
        b_hi: 120,
        out_lo: 0,
        out_hi: 255,
        require_no_wrap: true,
        forbid_lo: None,
        forbid_hi: None,
        a_mask: None,
        b_mask: None,
    };
    assert!(verify_kernel_rule(&bv_bad_wrap, None).is_err());

    let bv_bad_overlap = KernelRule::BvBoundsUnsat {
        bits: 32,
        signed: false,
        op: KernelBvOp::BitAnd,
        a_lo: 0,
        a_hi: 100,
        b_lo: 0,
        b_hi: 63,
        out_lo: 0,
        out_hi: 63,
        require_no_wrap: true,
        forbid_lo: Some(60),
        forbid_hi: Some(100),
        a_mask: None,
        b_mask: None,
    };
    assert!(verify_kernel_rule(&bv_bad_overlap, None).is_err());

    let bv_bad_shift = KernelRule::BvBoundsUnsat {
        bits: 8,
        signed: false,
        op: KernelBvOp::Shr,
        a_lo: 0,
        a_hi: 255,
        b_lo: 8,
        b_hi: 8,
        out_lo: 0,
        out_hi: 0,
        require_no_wrap: true,
        forbid_lo: None,
        forbid_hi: None,
        a_mask: None,
        b_mask: None,
    };
    assert!(verify_kernel_rule(&bv_bad_shift, None).is_err());

    // Wrap both EUF + BV into a signed KernelProofCert & verify tamper detection
    let cert = KernelProofCert::new(
        99,
        "EUF congruence + BV non-wrap".into(),
        "L0-Kernel".into(),
        vec![valid_euf, bv_nowrap_add, bv_mask],
    );
    assert!(verify_kernel_cert(&cert, None).is_ok());
}

#[test]
fn model_checker_reports_telemetry_detects_deadlock_and_truncates_max_depth() {
    let src = r#"
pub record Traffic {
    phase Int
}

pub enum Ev {
    Tick
}

pub pure fn init_ok() Traffic {
    Traffic { phase = 0 }
}

pub pure fn all_evs() List[Ev] {
    [Ev.Tick]
}

pub pure fn inv_phase(s Traffic) Bool {
    s.phase >= 0 && s.phase <= 2
}

pub pure fn step_cycle(s Traffic, ev Ev) Result[Traffic, Text] {
    let nxt = if s.phase < 2 { s.phase + 1 } else { 0 }
    Ok(Traffic { phase = nxt })
}

pub pure fn step_deadlock(s Traffic, ev Ev) Result[Traffic, Text] {
    if s.phase < 2 {
        Ok(Traffic { phase = s.phase + 1 })
    } else {
        Err("stuck")
    }
}

@verify.model_check(
    name = "cycle_deadlock_free",
    init = init_ok,
    events = all_evs,
    step = step_cycle,
    invariants = [inv_phase],
    deadlock_free = true
)
@verify.model_check(
    name = "deadlock_detected",
    init = init_ok,
    events = all_evs,
    step = step_deadlock,
    invariants = [inv_phase],
    deadlock_free = true,
    expect_violation = "DeadlockFree"
)
@verify.model_check(
    name = "depth_capped_unknown",
    init = init_ok,
    events = all_evs,
    step = step_cycle,
    invariants = [inv_phase],
    max_depth = 1
)
pub fn check_anchor() {}
"#;
    let prog = parse(src).expect("parse modelcheck telemetry program");
    let report = check_program_protocols(&prog);
    let c_ok = report
        .cases
        .iter()
        .find(|c| c.case_name == "cycle_deadlock_free")
        .expect("missing cycle_deadlock_free");
    assert!(c_ok.passed, "cycle_deadlock_free failed: {:?}", c_ok);
    assert_eq!(c_ok.verdict, ModelCheckVerdict::ExhaustiveInModel);
    assert_eq!(c_ok.states_explored, 3);
    assert_eq!(c_ok.transitions_explored, 3);
    assert_eq!(c_ok.max_depth_reached, 2);
    assert_eq!(c_ok.dedup_hits, 1);
    assert_eq!(c_ok.deadlock_states, 0);

    let c_dl = report
        .cases
        .iter()
        .find(|c| c.case_name == "deadlock_detected")
        .expect("missing deadlock_detected");
    assert!(c_dl.passed, "deadlock_detected should match expect_violation: {:?}", c_dl);
    assert_eq!(c_dl.verdict, ModelCheckVerdict::CounterexampleFound);
    assert_eq!(c_dl.violated_invariant.as_deref(), Some("DeadlockFree"));
    assert_eq!(c_dl.deadlock_states, 1);
    assert_eq!(c_dl.counterexample_events.len(), 2);

    let c_depth = report
        .cases
        .iter()
        .find(|c| c.case_name == "depth_capped_unknown")
        .expect("missing depth_capped_unknown");
    assert!(!c_depth.passed, "depth-truncated run must fail closed");
    assert_eq!(c_depth.verdict, ModelCheckVerdict::Unknown);
    assert_eq!(c_depth.max_depth_reached, 1);
}

#[test]
fn codex_soundness_p0_01_p0_02_p2_01_l0_and_proof_kernel_regressions() {
    use taut_prove::l0::{AbsInt, Interval, L0Env, L0Result};
    use taut_prove::proof_kernel::build_kernel_proof_bundle_with_witnesses;
    use taut_prove::{ProofRecord, ProofTier};
    use taut_syntax::Span;

    // --- P0-01: Remainder congruence vs exact truncating `%` equality ---
    assert_eq!(AbsInt::top().implies_trunc_rem_eq(1, 1), Some(false));
    assert_eq!(AbsInt::top().implies_trunc_rem_eq(1, 0), Some(true));
    assert_eq!(AbsInt::exact(-1).implies_trunc_rem_eq(2, 1), Some(false));
    assert_eq!(AbsInt::exact(-1).implies_trunc_rem_eq(2, -1), Some(true));
    // Non-constant odd integer without non-negativity bound MUST NOT prove `x % 2 == 1`.
    let odd_any_sign = AbsInt::top().refine_cong(taut_prove::l0::Congruence::new(2, 1));
    assert_eq!(odd_any_sign.implies_trunc_rem_eq(2, 1), None);
    let odd_nonneg = odd_any_sign.refine_interval(Interval { min: 0, max: i64::MAX as i128 });
    assert_eq!(odd_nonneg.implies_trunc_rem_eq(2, 1), Some(true));

    // Proof kernel CongruenceAdd MUST reject out-of-range, wrong-sign, and circular placeholder witnesses (D-11)!
    assert!(
        verify_kernel_rule(
            &KernelRule::CongruenceAdd {
                modulus: 1,
                r1: 0,
                r2: 0,
                r_out: 1,
                dividend_lo: None,
                dividend_hi: None,
            },
            None,
        )
        .is_err(),
        "CongruenceAdd(mod 1, r_out = 1) must be rejected!"
    );
    assert!(
        verify_kernel_rule(
            &KernelRule::CongruenceAdd {
                modulus: 2,
                r1: -1,
                r2: 0,
                r_out: 1,
                dividend_lo: Some(-1),
                dividend_hi: Some(-1),
            },
            None,
        )
        .is_err(),
        "CongruenceAdd(mod 2, -1 != 1 under truncating %) must be rejected!"
    );
    assert!(
        verify_kernel_rule(
            &KernelRule::CongruenceAdd {
                modulus: 2,
                r1: -1,
                r2: 0,
                r_out: -1,
                dividend_lo: None,
                dividend_hi: None,
            },
            None,
        )
        .is_err(),
        "Circular CongruenceAdd(mod 2, -1 + 0 == -1) without concrete dividend bounds MUST be rejected (D-11)!"
    );
    assert!(
        verify_kernel_rule(
            &KernelRule::CongruenceAdd {
                modulus: 3,
                r1: -1,
                r2: -1,
                r_out: -2,
                dividend_lo: None,
                dividend_hi: None,
            },
            None,
        )
        .is_err(),
        "Negative truncating remainder without non-positive dividend_hi <= 0 MUST be rejected!"
    );
    assert!(
        verify_kernel_rule(
            &KernelRule::CongruenceAdd {
                modulus: 2,
                r1: -1,
                r2: 2,
                r_out: -1,
                dividend_lo: Some(-100),
                dividend_hi: Some(-1),
            },
            None,
        )
        .is_err(),
        "Disguised circular witness (r2 == 0 mod 2) without exact dividend MUST be rejected!"
    );
    assert!(
        verify_kernel_rule(
            &KernelRule::CongruenceAdd {
                modulus: 2,
                r1: -1,
                r2: 0,
                r_out: -1,
                dividend_lo: Some(-1),
                dividend_hi: Some(-1),
            },
            None,
        )
        .is_ok(),
        "Exact dividend CongruenceAdd(mod 2, dividend=-1, r_out=-1) must succeed"
    );
    assert!(
        verify_kernel_rule(
            &KernelRule::CongruenceAdd {
                modulus: 3,
                r1: -1,
                r2: -1,
                r_out: -2,
                dividend_lo: Some(-100),
                dividend_hi: Some(-2),
            },
            None,
        )
        .is_ok(),
        "Non-circular additive CongruenceAdd with non-positive dividend bounds must succeed"
    );

    // --- P0-02: No saturating i128 false exact equalities on huge products or `i128::MIN + 1` sub ---
    // Exact Round-2 regression: `v = i128::MIN + 1` (`-i128::MAX`) MUST yield `v - v == [0, 0]`,
    // NEVER `[i128::MAX - 1, +∞]` (which excluded 0 and proved `non_zero = true`)!
    let v_min_p1 = Interval::exact(i128::MIN + 1);
    let sub_self = v_min_p1.sub(v_min_p1);
    assert_eq!(
        sub_self,
        Interval::exact(0),
        "P0-02: Interval::exact(i128::MIN + 1).sub(self) MUST equal [0, 0], got {:?}",
        sub_self
    );
    let sub_from_zero = Interval::exact(0).sub(v_min_p1);
    assert!(
        sub_from_zero.min <= i128::MAX - 1 && sub_from_zero.is_unbounded_max(),
        "P0-02: 0 - (i128::MIN + 1) = i128::MAX MUST be contained in [i128::MAX - 1, +∞], got {:?}",
        sub_from_zero
    );

    // P0-01 Python independent auditor regression: forged circular `congruence_add` MUST be rejected!
    let py_dir = std::env::temp_dir().join(format!(
        "taut_p0_01_py_circular_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&py_dir);
    fs::create_dir_all(&py_dir).unwrap();
    let forged_cert = KernelProofCert::new(
        1,
        "forged circular congruence".into(),
        "L0-CongruenceKernel".into(),
        vec![KernelRule::CongruenceAdd {
            modulus: 2,
            r1: -1,
            r2: 0,
            r_out: -1,
            dividend_lo: None,
            dividend_hi: None,
        }],
    );
    let forged_bundle = KernelProofBundle {
        format: KERNEL_PROOF_FORMAT.to_string(),
        count: 1,
        total_l0_obligations: 1,
        certified_l0_obligations: 1,
        auxiliary_l0_witnesses: 0,
        uncertified_l0_obligations: 0,
        smt_obligations: 0,
        primary_l0_matched: 1,
        primary_l0_unmatched: 0,
        certificates: vec![forged_cert],
    };
    fs::write(
        py_dir.join("kernel_proofs.json"),
        serde_json::to_string_pretty(&forged_bundle).unwrap(),
    )
    .unwrap();
    let py_script = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../scripts/audit_proof_kernel_independent.py");
    if py_script.is_file() {
        let py_out = std::process::Command::new("python3")
            .arg(&py_script)
            .arg(&py_dir)
            .output()
            .expect("invoke independent Python kernel auditor");
        assert!(
            !py_out.status.success(),
            "P0-01: independent Python kernel auditor MUST reject circular CongruenceAdd(-1, 0, -1, 2): stdout={} stderr={}",
            String::from_utf8_lossy(&py_out.stdout),
            String::from_utf8_lossy(&py_out.stderr)
        );
    }
    let _ = fs::remove_dir_all(&py_dir);

    let n_val: i128 = 10_000_000_000_000;
    let n_iv = Interval::exact(n_val);
    let n_cube = n_iv.mul(n_iv).mul(n_iv);
    assert!(
        n_cube.is_unbounded_max() && n_cube.is_exact().is_none(),
        "10^39 > i128::MAX MUST widen to unbounded (+∞), never saturate to a finite exact endpoint: {:?}",
        n_cube
    );
    let prog_cube = parse(
        "pub pure fn check(n Int) Bool { n * n * n == n * n * n * 2 }\n",
    )
    .expect("parse cube");
    let taut_syntax::Item::Fn(f_cube) = &prog_cube.items[0] else {
        panic!("expected fn");
    };
    let eq_expr = f_cube.body.tail.as_ref().expect("tail expr");
    let mut env = L0Env::default();
    env.ints.insert("n".to_string(), AbsInt::exact(n_val));
    assert_ne!(
        env.check_predicate(eq_expr, None),
        L0Result::Proved,
        "P0-02: L0Env MUST NOT prove `n*n*n == n*n*n*2` via saturated i128::MAX!"
    );

    // --- P2-01: Primary 1:1 obligation accounting vs duplicate auxiliary witnesses ---
    let proofs = vec![
        ProofRecord::new(
            "ob_A",
            ProofTier::L0Fast,
            Span::default(),
            taut_prove::ObligationKind::Safety,
            taut_prove::ObligationCategory::OtherSafety,
            "<test>",
            0,
        ),
        ProofRecord::new(
            "ob_B",
            ProofTier::L0Fast,
            Span::default(),
            taut_prove::ObligationKind::Safety,
            taut_prove::ObligationCategory::OtherSafety,
            "<test>",
            1,
        ),
    ];
    let witness_rule = KernelRule::EqualSubst {
        lhs: "x".into(),
        rhs: "x".into(),
        template: "x".into(),
        substituted: "x".into(),
    };
    let witnesses = vec![
        ("ob_A".to_string(), witness_rule.clone()),
        ("ob_A".to_string(), witness_rule),
    ];
    let bundle = build_kernel_proof_bundle_with_witnesses(&proofs, &[], &witnesses);
    assert_eq!(bundle.total_l0_obligations, 2);
    assert_eq!(bundle.primary_l0_matched, 1);
    assert_eq!(bundle.primary_l0_unmatched, 1);
    assert_eq!(bundle.certified_l0_obligations, 1);
    assert_eq!(bundle.uncertified_l0_obligations, 1);
    assert_eq!(bundle.auxiliary_l0_witnesses, 1);
    assert_eq!(bundle.count, 2);
}

#[test]
fn l0_widen_preserves_scalar_kind_and_bounded_range_shl_is_sound() {
    use taut_prove::l0::{AbsInt, Interval, L0Env};
    // 1. `widen_var_and_fields` preserves static `int_kinds` while clearing dynamic facts;
    //    `remove_var_and_fields` clears `int_kinds` so unknown-width stays genuinely unbounded.
    let mut env = L0Env::default();
    env.int_kinds.insert("a".into(), taut_syntax::ScalarKind::I64);
    env.set_int("a", AbsInt::exact(42));
    env.int_kinds.insert("u".into(), taut_syntax::ScalarKind::U64);
    env.set_int("u", AbsInt::exact(7));

    env.widen_var_and_fields("a");
    let a_widened = env.get_int("a").interval;
    assert_eq!(a_widened.min, i64::MIN as i128);
    assert_eq!(a_widened.max, i64::MAX as i128);

    env.widen_var_and_fields("u");
    let u_widened = env.get_int("u").interval;
    assert_eq!(u_widened.min, 0);
    assert_eq!(u_widened.max, u64::MAX as i128);

    // Storing `AbsInt::unbounded()` into a known-kind var still respects its static type domain.
    env.set_int("a", AbsInt::unbounded());
    assert_eq!(env.get_int("a").interval.min, i64::MIN as i128);
    assert_eq!(env.get_int("a").interval.max, i64::MAX as i128);

    // `remove_var_and_fields` (shadowing) removes `int_kinds` so unknown-width stays unbounded.
    env.remove_var_and_fields("u");
    assert!(env.get_int("u").interval.is_unbounded_min());
    assert!(env.get_int("u").interval.is_unbounded_max());

    // 2. Bounded wrap-free range `BinOp::Shl`: `1 << count` for `count in [1, 24]` -> `[2, 16777216]`.
    let parse_tail = |src: &str| {
        let p = parse(src).expect("parse");
        let taut_syntax::Item::Fn(f) = &p.items[0] else {
            panic!("expected fn");
        };
        f.body.tail.clone().expect("tail")
    };
    let shl_expr = parse_tail("pub pure fn f(count Int) Int { 1 << count }\n");
    let mut senv = L0Env::default();
    senv.int_kinds.insert("count".into(), taut_syntax::ScalarKind::I64);
    senv.set_int("count", AbsInt::from_interval(Interval { min: 1, max: 24 }));
    let iv_ok = senv.eval_abs_int(&shl_expr, None).interval;
    assert_eq!(iv_ok, Interval { min: 2, max: 16_777_216 });

    // Negative controls: negative shift bound, signed bit-63 overflow, and narrow Int8 wrap MUST NOT
    // produce a false wrap-free interval — they fall back to the full scalar type range!
    senv.set_int("count", AbsInt::from_interval(Interval { min: -1, max: 24 }));
    assert_eq!(
        senv.eval_abs_int(&shl_expr, None).interval,
        Interval { min: i64::MIN as i128, max: i64::MAX as i128 }
    );

    senv.set_int("count", AbsInt::from_interval(Interval { min: 1, max: 63 }));
    assert_eq!(
        senv.eval_abs_int(&shl_expr, None).interval,
        Interval { min: i64::MIN as i128, max: i64::MAX as i128 }
    );

    let narrow_shl = parse_tail("pub pure fn g(x Int8, k Int) Int8 { x << k }\n");
    let mut nenv = L0Env::default();
    nenv.int_kinds.insert("x".into(), taut_syntax::ScalarKind::I8);
    nenv.set_int("x", AbsInt::exact(64));
    nenv.int_kinds.insert("k".into(), taut_syntax::ScalarKind::I64);
    nenv.set_int("k", AbsInt::from_interval(Interval { min: 0, max: 1 }));
    assert_eq!(
        nenv.eval_abs_int(&narrow_shl, None).interval,
        Interval { min: -128, max: 127 },
        "narrow Int8 `(64 as Int8) << [0, 1]` wraps to -128 and MUST fall back to full Int8 [-128, 127]"
    );
}

#[test]
fn l0_eval_deep_nested_pure_calls_is_linear_no_4_to_d_blowup() {
    use taut_prove::l0::{AbsInt, Interval, L0Env};

    // Mirrors `mir_inc` in `packages/taut-compiler/mir/mir_ir.taut` called at depth 24
    // (previously triggered 4^24 exponential re-evaluation in `eval_abs_int` / `eval_pure_fn_call_summary`).
    let fn_src = r#"
pub pure fn mir_inc(i Int) Int
    ensures result >= 0
{
    if i < 0 { 0 } else if i < 9223372036854775807 { i + 1 } else { i }
}
pub pure fn call_24(x Int) Int {
    mir_inc(mir_inc(mir_inc(mir_inc(mir_inc(mir_inc(mir_inc(mir_inc(mir_inc(mir_inc(mir_inc(mir_inc(mir_inc(mir_inc(mir_inc(mir_inc(mir_inc(mir_inc(mir_inc(mir_inc(mir_inc(mir_inc(mir_inc(mir_inc(x))))))))))))))))))))))))
}
"#;
    let prog = parse(fn_src).expect("parse deep mir_inc");
    let taut_syntax::Item::Fn(inc_fn) = &prog.items[0] else {
        panic!("expected mir_inc fn");
    };
    let taut_syntax::Item::Fn(call_fn) = &prog.items[1] else {
        panic!("expected call_24 fn");
    };
    let mut pfns = std::collections::BTreeMap::new();
    pfns.insert(inc_fn.name.clone(), inc_fn.clone());
    let mut env = L0Env {
        pure_fns: std::sync::Arc::new(pfns),
        ..Default::default()
    };
    env.set_int("x", AbsInt::from_interval(Interval { min: 0, max: 100 }));
    let tail = call_fn.body.tail.as_ref().expect("tail");
    let t0 = std::time::Instant::now();
    let res = env.eval_abs_int(tail, None);
    let elapsed = t0.elapsed();
    assert!(
        elapsed < std::time::Duration::from_millis(500),
        "depth-24 nested pure call eval took {:?} (expected linear < 500ms, no 4^D blowup)",
        elapsed
    );
    assert!(
        res.interval.min >= 0,
        "depth-24 mir_inc result must preserve `ensures result >= 0`, got {:?}",
        res.interval
    );
}
