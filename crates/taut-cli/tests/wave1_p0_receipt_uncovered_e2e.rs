use std::fs;
use std::path::PathBuf;
use std::process::Command;
use taut_verify::{
    AxiomPolicyStatus, CoverageVerdict, LayerCoverageEntry, LeanFormalMetrics, ProofEndpoint,
    VerificationReceipt, verify_receipt_integrity,
};

const UNCOVERED_FLOAT_SLICE_SRC: &str = r#"pub pure fn touch_float_slice(inout xs List[Float64], idx Int, val Float64) Int
    requires 0 <= idx && idx < len(xs)
    ensures len(xs) == old(len(xs))
    ensures result == len(xs)
{
    xs[idx] = val
    len(xs)
}
"#;

const REPLACE_WORDS_SRC: &str = r#"pub pure fn replace_words(inout words List[UInt64], place Int, other Int, value UInt64) UInt64
    requires 0 <= place && place < other && other < len(words)
    ensures len(words) == old(len(words))
    ensures result == old(words[place])
    ensures words[other] == value
    ensures forall watch in 0..len(words): watch == other || words[watch] == old(words[watch])
{
    let prev = words[place]
    words[other] = value
    prev
}
"#;

const MAX_U8_SRC: &str = r#"pub pure fn max_u8(x UInt8, y UInt8) UInt8
    ensures result >= x && result >= y && (result == x || result == y)
{
    if x < y { y } else { x }
}
"#;

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "taut_wave1_p0_receipt_{}_{}",
        tag,
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp test dir");
    dir
}

fn load_receipt(path: &std::path::Path) -> VerificationReceipt {
    let raw = fs::read_to_string(path).expect("read receipt json");
    let receipt: VerificationReceipt = serde_json::from_str(&raw).expect("parse receipt json");
    verify_receipt_integrity(&receipt).expect("receipt SHA-256 integrity must hold");
    receipt
}

#[test]
fn test1_cross_layer_lean4_export_gap_detected_and_replace_words_covered() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let dir = temp_dir("cross_layer_lean4");

    // 1. Genuinely unsupported `inout List[Float64]` slice: exits 0 without `--strict-coverage`,
    //    truthfully records `frontend_smt` Covered and `lean4_export` Uncovered (`0` exported)!
    let unc_path = dir.join("touch_float_slice.taut");
    let unc_lean = dir.join("unc_lean_export");
    let unc_rec = dir.join("unc_receipt.json");
    fs::write(&unc_path, UNCOVERED_FLOAT_SLICE_SRC).expect("write touch_float_slice.taut");

    let out = Command::new(taut_bin)
        .env("TAUT_NO_CACHE", "1")
        .args([
            "check",
            unc_path.to_str().unwrap(),
            "--export-lean4",
            unc_lean.to_str().unwrap(),
            "--receipt-out",
            unc_rec.to_str().unwrap(),
        ])
        .output()
        .expect("run taut check touch_float_slice");
    assert!(
        out.status.success(),
        "default check without --strict-coverage should exit 0:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let receipt = load_receipt(&unc_rec);
    let smt = receipt
        .layer_coverage
        .iter()
        .find(|e| e.layer == "frontend_smt")
        .expect("frontend_smt layer present");
    assert_eq!(smt.verdict, CoverageVerdict::Covered);
    assert_eq!(smt.expected_obligations, 2);
    assert_eq!(smt.verified_obligations, 2);
    assert_eq!(smt.endpoint, ProofEndpoint::Hir);

    let lean = receipt
        .layer_coverage
        .iter()
        .find(|e| e.layer == "lean4_export")
        .expect("lean4_export layer present");
    assert_eq!(lean.verdict, CoverageVerdict::Uncovered);
    assert!(lean.expected_obligations >= 2);
    assert_eq!(lean.generated_obligations, 0);
    assert!(
        lean.skipped
            .iter()
            .any(|s| s.fn_name == "touch_float_slice" && s.reason == "inout_list_not_exported"),
        "expected touch_float_slice skipped with inout_list_not_exported, got: {:?}",
        lean.skipped
    );

    // With `--strict-coverage`: MUST fail closed with explicit UNCOVERED diagnostic!
    let strict_out = Command::new(taut_bin)
        .env("TAUT_NO_CACHE", "1")
        .args([
            "check",
            unc_path.to_str().unwrap(),
            "--export-lean4",
            dir.join("unc_lean_strict").to_str().unwrap(),
            "--strict-coverage",
        ])
        .output()
        .expect("run taut check --strict-coverage");
    assert!(
        !strict_out.status.success(),
        "--strict-coverage MUST fail closed on 0-obligation Lean export"
    );
    let strict_err = String::from_utf8_lossy(&strict_out.stderr);
    assert!(
        strict_err.contains("UNCOVERED")
            && strict_err.contains("lean4_export")
            && strict_err.contains("touch_float_slice"),
        "expected crisp UNCOVERED diagnostic, got:\n{strict_err}"
    );

    // `taut receipt verify --require-covered` MUST fail closed on the saved receipt.
    let verify_out = Command::new(taut_bin)
        .args(["receipt", "verify", unc_rec.to_str().unwrap(), "--require-covered"])
        .output()
        .expect("run taut receipt verify --require-covered");
    assert!(!verify_out.status.success());
    let verify_err = String::from_utf8_lossy(&verify_out.stderr);
    assert!(
        verify_err.contains("UNCOVERED") && verify_err.contains("touch_float_slice"),
        "expected UNCOVERED in receipt verify stderr, got:\n{verify_err}"
    );

    // `taut receipt inspect` surfaces the uncovered layer and skip reason cleanly.
    let inspect_out = Command::new(taut_bin)
        .args(["receipt", "inspect", unc_rec.to_str().unwrap()])
        .output()
        .expect("run taut receipt inspect");
    assert!(inspect_out.status.success());
    let inspect_txt = String::from_utf8_lossy(&inspect_out.stdout);
    assert!(
        inspect_txt.contains("lean4_export")
            && inspect_txt.contains("Uncovered")
            && inspect_txt.contains("inout_list_not_exported"),
        "inspect output missing coverage details:\n{inspect_txt}"
    );

    // 2. Canonical `replace_words` (closed by Phase 4.3 Wave 1 P0-2): ALL 4 Lean obligations
    //    export cleanly and pass `--strict-coverage` with verdict `Covered`!
    let rw_path = dir.join("replace_words.taut");
    let rw_lean = dir.join("rw_lean_export");
    let rw_rec = dir.join("rw_receipt.json");
    fs::write(&rw_path, REPLACE_WORDS_SRC).expect("write replace_words.taut");
    let rw_out = Command::new(taut_bin)
        .env("TAUT_NO_CACHE", "1")
        .args([
            "check",
            rw_path.to_str().unwrap(),
            "--export-lean4",
            rw_lean.to_str().unwrap(),
            "--receipt-out",
            rw_rec.to_str().unwrap(),
            "--strict-coverage",
        ])
        .output()
        .expect("run taut check replace_words --strict-coverage");
    assert!(
        rw_out.status.success(),
        "replace_words must pass --export-lean4 --strict-coverage after P0-2:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&rw_out.stdout),
        String::from_utf8_lossy(&rw_out.stderr)
    );
    let rw_receipt = load_receipt(&rw_rec);
    let rw_lean_cov = rw_receipt
        .layer_coverage
        .iter()
        .find(|e| e.layer == "lean4_export")
        .expect("lean4_export layer present for replace_words");
    assert_eq!(rw_lean_cov.verdict, CoverageVerdict::Covered);
    assert_eq!(rw_lean_cov.expected_obligations, 4);
    assert_eq!(rw_lean_cov.generated_obligations, 4);
    assert!(rw_lean_cov.skipped.is_empty());
}

#[test]
fn test2_scalar_max_u8_lean4_export_passes_strict_coverage_and_endpoint_gate() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let dir = temp_dir("max_u8_lean4");
    let src_path = dir.join("max_u8.taut");
    let lean_dir = dir.join("lean_export");
    let rec_path = dir.join("receipt.json");
    fs::write(&src_path, MAX_U8_SRC).expect("write max_u8.taut");

    let out = Command::new(taut_bin)
        .env("TAUT_NO_CACHE", "1")
        .args([
            "check",
            src_path.to_str().unwrap(),
            "--export-lean4",
            lean_dir.to_str().unwrap(),
            "--receipt-out",
            rec_path.to_str().unwrap(),
            "--strict-coverage",
        ])
        .output()
        .expect("run taut check max_u8 --strict-coverage");
    assert!(
        out.status.success(),
        "scalar max_u8 must pass --strict-coverage:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let receipt = load_receipt(&rec_path);
    let lean = receipt
        .layer_coverage
        .iter()
        .find(|e| e.layer == "lean4_export")
        .expect("lean4_export layer present");
    assert_eq!(lean.verdict, CoverageVerdict::Covered);
    assert_eq!(lean.expected_obligations, 1);
    assert_eq!(lean.generated_obligations, 1);
    assert!(lean.skipped.is_empty());
    assert!(lean.root_id.as_deref().is_some_and(|r| r.contains("max_u8")));
    assert!(lean.artifact_digest.is_some());

    let verify_ok = Command::new(taut_bin)
        .args([
            "receipt",
            "verify",
            rec_path.to_str().unwrap(),
            "--require-covered",
            "--require-endpoint",
            "hir",
        ])
        .output()
        .expect("run taut receipt verify max_u8");
    assert!(
        verify_ok.status.success(),
        "receipt verify --require-covered --require-endpoint hir must succeed:\n{}",
        String::from_utf8_lossy(&verify_ok.stderr)
    );

    // Demanding `kir` endpoint on a frontend-only receipt MUST fail closed!
    let verify_ep_fail = Command::new(taut_bin)
        .args([
            "receipt",
            "verify",
            rec_path.to_str().unwrap(),
            "--require-endpoint",
            "kir",
        ])
        .output()
        .expect("run taut receipt verify --require-endpoint kir");
    assert!(
        !verify_ep_fail.status.success(),
        "requiring kir endpoint on HIR-only receipt MUST fail closed"
    );
}

#[test]
fn test3_kova_validate_lowering_records_non_scalar_skip_and_gates_strict_coverage() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let dir = temp_dir("kova_tv");
    let unc_path = dir.join("touch_float_slice.taut");
    let unc_obj = dir.join("touch_float_slice.o");
    let unc_rec = dir.join("touch_float_slice_tv_receipt.json");
    fs::write(&unc_path, UNCOVERED_FLOAT_SLICE_SRC).expect("write touch_float_slice.taut");
    let rw_path = dir.join("replace_words.taut");
    fs::write(&rw_path, REPLACE_WORDS_SRC).expect("write replace_words.taut");
    let max_path = dir.join("max_u8.taut");
    fs::write(&max_path, MAX_U8_SRC).expect("write max_u8.taut");

    if !taut_kova::is_kova_available() {
        // CI runner without external `kova` binary:
        // 1. Live `--backend llvm --validate-lowering --strict-coverage --require-endpoint mir`
        //    succeeds on scalar `max_u8`.
        let max_ll_rec = dir.join("max_u8_llvm_tv.json");
        let max_out = Command::new(taut_bin)
            .env("TAUT_NO_CACHE", "1")
            .args([
                "build",
                max_path.to_str().unwrap(),
                "--backend",
                "llvm",
                "--lib",
                "obj",
                "--no-runtime",
                "--validate-lowering",
                "--receipt-out",
                max_ll_rec.to_str().unwrap(),
                "--strict-coverage",
                "--require-endpoint",
                "mir",
                "-o",
                dir.join("max_u8_llvm.o").to_str().unwrap(),
            ])
            .output()
            .expect("run taut build max_u8 --backend llvm --validate-lowering");
        assert!(
            max_out.status.success(),
            "scalar max_u8 llvm TV --strict-coverage --require-endpoint mir must pass:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&max_out.stdout),
            String::from_utf8_lossy(&max_out.stderr)
        );
        let max_receipt = load_receipt(&max_ll_rec);
        assert_eq!(max_receipt.achieved_endpoint(), Some(ProofEndpoint::Mir));

        // 2. Non-scalar Kova TV skip sealed into receipt stays `Uncovered`, does NOT inflate
        //    `achieved_endpoint()` to `Kir`, and fails `taut receipt verify --require-covered`.
        let mut unc_receipt = max_receipt.clone();
        let fn_list = vec!["touch_float_slice".to_string()];
        unc_receipt.append_layer_coverage(taut_verify::build_kova_tv_coverage(
            1,
            0,
            1,
            0,
            1,
            0,
            &fn_list,
            &fn_list,
            "touch_float_slice",
            &dir.join("max_u8_llvm.o"),
        ));
        let unc_ktv_path = dir.join("unc_kova_tv_synth.json");
        fs::write(&unc_ktv_path, serde_json::to_string_pretty(&unc_receipt).unwrap()).unwrap();
        assert_eq!(unc_receipt.achieved_endpoint(), Some(ProofEndpoint::Mir));
        let vfail = Command::new(taut_bin)
            .args([
                "receipt",
                "verify",
                unc_ktv_path.to_str().unwrap(),
                "--require-covered",
                "--require-endpoint",
                "kir",
            ])
            .output()
            .expect("run taut receipt verify uncovered kir");
        assert!(!vfail.status.success());
        let verr = String::from_utf8_lossy(&vfail.stderr);
        assert!(verr.contains("UNCOVERED") && verr.contains("non_scalar"), "stderr:\n{verr}");
        return;
    }

    // 1. `touch_float_slice` without `--strict-coverage`: compiles object cleanly (exit 0)
    //    and records `kova_mir_kir_tv` skipped `non_scalar` (`Uncovered`).
    let unc_out = Command::new(taut_bin)
        .env("TAUT_NO_CACHE", "1")
        .args([
            "build",
            unc_path.to_str().unwrap(),
            "--backend",
            "kova",
            "--opt",
            "O3",
            "--lib",
            "obj",
            "--no-runtime",
            "--validate-lowering",
            "--receipt-out",
            unc_rec.to_str().unwrap(),
            "-o",
            unc_obj.to_str().unwrap(),
        ])
        .output()
        .expect("run taut build touch_float_slice --backend kova --validate-lowering");
    assert!(
        unc_out.status.success(),
        "normal kova build without --strict-coverage should exit 0:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&unc_out.stdout),
        String::from_utf8_lossy(&unc_out.stderr)
    );

    let unc_receipt = load_receipt(&unc_rec);
    let ktv = unc_receipt
        .layer_coverage
        .iter()
        .find(|e| e.layer == "kova_mir_kir_tv")
        .expect("kova_mir_kir_tv layer present");
    assert_eq!(ktv.endpoint, ProofEndpoint::Kir);
    assert_eq!(ktv.verdict, CoverageVerdict::Uncovered);
    assert_eq!(ktv.verified_obligations, 0);
    assert!(
        ktv.skipped
            .iter()
            .any(|s| s.fn_name == "touch_float_slice" && s.reason == "non_scalar"),
        "expected touch_float_slice skipped with non_scalar, got: {:?}",
        ktv.skipped
    );
    // Uncovered KIR layer MUST NOT inflate achieved endpoint above HIR!
    assert_eq!(unc_receipt.achieved_endpoint(), Some(ProofEndpoint::Hir));

    // 2. Same Kova build WITH `--strict-coverage`: MUST fail closed!
    let unc_strict = Command::new(taut_bin)
        .env("TAUT_NO_CACHE", "1")
        .args([
            "build",
            unc_path.to_str().unwrap(),
            "--backend",
            "kova",
            "--opt",
            "O3",
            "--lib",
            "obj",
            "--no-runtime",
            "--validate-lowering",
            "--strict-coverage",
            "-o",
            dir.join("touch_float_slice_strict.o").to_str().unwrap(),
        ])
        .output()
        .expect("run taut build touch_float_slice --strict-coverage");
    assert!(
        !unc_strict.status.success(),
        "kova build --validate-lowering --strict-coverage MUST fail closed on non_scalar skip"
    );
    let unc_strict_err = String::from_utf8_lossy(&unc_strict.stderr);
    assert!(
        unc_strict_err.contains("UNCOVERED")
            && unc_strict_err.contains("kova_mir_kir_tv")
            && unc_strict_err.contains("non_scalar"),
        "expected UNCOVERED + non_scalar diagnostic, got:\n{unc_strict_err}"
    );

    // 3. Positive controls: BOTH `replace_words` (P0-2!) AND scalar `max_u8` pass Kova TV
    //    with `--strict-coverage --require-endpoint kir`!
    for (tag, src_p) in [("replace_words", &rw_path), ("max_u8", &max_path)] {
        let obj_p = dir.join(format!("{tag}.o"));
        let rec_p = dir.join(format!("{tag}_tv_receipt.json"));
        let out = Command::new(taut_bin)
            .env("TAUT_NO_CACHE", "1")
            .args([
                "build",
                src_p.to_str().unwrap(),
                "--backend",
                "kova",
                "--opt",
                "O3",
                "--lib",
                "obj",
                "--no-runtime",
                "--validate-lowering",
                "--receipt-out",
                rec_p.to_str().unwrap(),
                "--strict-coverage",
                "--require-endpoint",
                "kir",
                "-o",
                obj_p.to_str().unwrap(),
            ])
            .output()
            .expect("run taut build --backend kova --validate-lowering --strict-coverage");
        assert!(
            out.status.success(),
            "{tag} must pass kova TV --strict-coverage --require-endpoint kir:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );

        let rec = load_receipt(&rec_p);
        let cov = rec
            .layer_coverage
            .iter()
            .find(|e| e.layer == "kova_mir_kir_tv")
            .expect("kova_mir_kir_tv layer present");
        assert_eq!(cov.verdict, CoverageVerdict::Covered);
        assert!(cov.verified_obligations >= 1);
        assert!(cov.skipped.is_empty());
        assert!(cov.artifact_digest.is_some());
        assert_eq!(rec.achieved_endpoint(), Some(ProofEndpoint::Kir));

        let verify_kir = Command::new(taut_bin)
            .args([
                "receipt",
                "verify",
                rec_p.to_str().unwrap(),
                "--require-covered",
                "--require-endpoint",
                "kir",
            ])
            .output()
            .expect("run taut receipt verify kir");
        assert!(verify_kir.status.success());
    }
}

#[test]
fn test4_axiom_policy_budget_exhausted_and_tamper_negative_controls() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let dir = temp_dir("negative_controls");
    let src_path = dir.join("max_u8.taut");
    let base_rec_path = dir.join("base_receipt.json");
    fs::write(&src_path, MAX_U8_SRC).expect("write max_u8.taut");

    let out = Command::new(taut_bin)
        .env("TAUT_NO_CACHE", "1")
        .args([
            "check",
            src_path.to_str().unwrap(),
            "--receipt-out",
            base_rec_path.to_str().unwrap(),
        ])
        .output()
        .expect("generate base receipt");
    assert!(out.status.success());
    let base = load_receipt(&base_rec_path);

    // (a) Disallowed transitive axioms (`Taut.CertifiedOmega` and `GalileiReview.trustedEq`):
    for disallowed_ax in ["Taut.CertifiedOmega", "GalileiReview.trustedEq"] {
        let mut r_ax = base.clone();
        r_ax.append_layer_coverage(LayerCoverageEntry {
            layer: "lean4_replay".into(),
            endpoint: ProofEndpoint::Hir,
            expected_obligations: 1,
            expected_summaries: vec!["max_u8::ensures[0]".into()],
            generated_obligations: 1,
            verified_obligations: 1,
            budget_exhausted: 0,
            failed_obligations: 0,
            skipped: Vec::new(),
            unspec_pub_fns: Vec::new(),
            root_id: Some("Max.taut_obl_max_u8_ensures_0".into()),
            artifact_digest: Some("deadbeef".into()),
            transitive_axioms: vec!["propext".into(), disallowed_ax.into()],
            approved_axiom_policy: vec![
                "propext".into(),
                "Classical.choice".into(),
                "Quot.sound".into(),
            ],
            axiom_policy_status: AxiomPolicyStatus::DisallowedAxiom,
            lean_metrics: Some(LeanFormalMetrics {
                source_tactic_auto_proved: 0,
                source_tactic_open_goals: 4,
                proof_term_replayed_roots: 1,
                proof_term_total_roots: 1,
                axiom_policy_compliance: AxiomPolicyStatus::DisallowedAxiom,
            }),
            verdict: CoverageVerdict::Covered,
        });
        let ax_path = dir.join(format!("ax_{}.json", disallowed_ax.replace('.', "_")));
        fs::write(&ax_path, serde_json::to_string_pretty(&r_ax).unwrap()).unwrap();

        let reject = Command::new(taut_bin)
            .args([
                "receipt",
                "verify",
                ax_path.to_str().unwrap(),
                "--approved-axioms",
                "propext,Classical.choice,Quot.sound",
            ])
            .output()
            .expect("verify receipt with disallowed axiom");
        assert!(
            !reject.status.success(),
            "disallowed axiom `{disallowed_ax}` MUST be rejected"
        );
        let reject_err = String::from_utf8_lossy(&reject.stderr);
        assert!(
            reject_err.contains("AXIOM_POLICY") && reject_err.contains(disallowed_ax),
            "expected AXIOM_POLICY naming `{disallowed_ax}`, got:\n{reject_err}"
        );

        // Explicit policy override authorizing that axiom succeeds.
        let allow_csv = format!("propext,Classical.choice,Quot.sound,{disallowed_ax}");
        let accept = Command::new(taut_bin)
            .args([
                "receipt",
                "verify",
                ax_path.to_str().unwrap(),
                "--approved-axioms",
                &allow_csv,
            ])
            .output()
            .expect("verify receipt with explicit approved axiom");
        assert!(
            accept.status.success(),
            "explicit --approved-axioms including `{disallowed_ax}` should pass:\n{}",
            String::from_utf8_lossy(&accept.stderr)
        );
    }

    // (b) `BudgetExhausted` is distinct from both `Covered` and `Failed`, and rejected by `--require-covered`!
    let mut r_budget = base.clone();
    r_budget.append_layer_coverage(LayerCoverageEntry {
        layer: "lean4_replay".into(),
        endpoint: ProofEndpoint::Hir,
        expected_obligations: 1,
        expected_summaries: vec!["max_u8::ensures[0]".into()],
        generated_obligations: 1,
        verified_obligations: 0,
        budget_exhausted: 1,
        failed_obligations: 0,
        skipped: Vec::new(),
        unspec_pub_fns: Vec::new(),
        root_id: Some("Max.taut_obl_max_u8_ensures_0".into()),
        artifact_digest: None,
        transitive_axioms: Vec::new(),
        approved_axiom_policy: vec![
            "propext".into(),
            "Classical.choice".into(),
            "Quot.sound".into(),
        ],
        axiom_policy_status: AxiomPolicyStatus::Unchecked,
        lean_metrics: None,
        verdict: CoverageVerdict::BudgetExhausted,
    });
    verify_receipt_integrity(&r_budget).expect("honest BudgetExhausted receipt is valid");
    let budget_path = dir.join("budget_exhausted.json");
    fs::write(&budget_path, serde_json::to_string_pretty(&r_budget).unwrap()).unwrap();

    let budget_reject = Command::new(taut_bin)
        .args(["receipt", "verify", budget_path.to_str().unwrap(), "--require-covered"])
        .output()
        .expect("verify BudgetExhausted receipt with --require-covered");
    assert!(
        !budget_reject.status.success(),
        "BudgetExhausted MUST NOT be treated as Covered"
    );
    let budget_err = String::from_utf8_lossy(&budget_reject.stderr);
    assert!(
        budget_err.contains("BUDGET_EXHAUSTED"),
        "expected BUDGET_EXHAUSTED diagnostic, got:\n{budget_err}"
    );

    // Re-sealed anti-theatre forgery: flipping verdict to Covered while budget_exhausted == 1 MUST fail!
    let mut forged_budget = r_budget.clone();
    forged_budget.layer_coverage[1].verdict = CoverageVerdict::Covered;
    forged_budget.reseal();
    assert!(
        verify_receipt_integrity(&forged_budget).is_err(),
        "re-sealed BudgetExhausted forged as Covered MUST fail integrity check"
    );

    // (c) Raw tampering of `verdict`, `endpoint`, and `transitive_axioms` MUST fail SHA-256 check!
    for (tag, mutator) in [
        ("verdict", Box::new(|r: &mut VerificationReceipt| {
            r.layer_coverage[0].verdict = CoverageVerdict::Uncovered;
        }) as Box<dyn FnOnce(&mut VerificationReceipt)>),
        ("endpoint", Box::new(|r: &mut VerificationReceipt| {
            r.layer_coverage[0].endpoint = ProofEndpoint::Process;
        })),
        ("axioms", Box::new(|r: &mut VerificationReceipt| {
            r.layer_coverage[0].transitive_axioms.push("trustedEq".into());
        })),
    ] {
        let mut tampered = base.clone();
        mutator(&mut tampered);
        let t_path = dir.join(format!("tampered_{tag}.json"));
        fs::write(&t_path, serde_json::to_string_pretty(&tampered).unwrap()).unwrap();
        let t_out = Command::new(taut_bin)
            .args(["receipt", "verify", t_path.to_str().unwrap()])
            .output()
            .expect("verify tampered receipt");
        assert!(
            !t_out.status.success(),
            "tampered `{tag}` receipt MUST fail SHA-256 verification"
        );
        let t_err = String::from_utf8_lossy(&t_out.stderr);
        assert!(
            t_err.contains("integrity mismatch"),
            "expected SHA-256 integrity mismatch for `{tag}`, got:\n{t_err}"
        );
    }
}

#[test]
fn test5_zero_obligations_never_covered_and_split_safety_vs_functional_endpoints() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let dir = temp_dir("zero_obl_split_endpoints");

    // 1. Public function with 0 `ensures` (safety-only):
    //    - `frontend_smt.verdict` MUST be `NoObligations` (NEVER `Covered`!)
    //    - `unspec_pub_fns` MUST include `safety_only_pub`
    //    - `safety_lowering_endpoint` == Some(Hir), `functional_spec_endpoint` == None
    //    - `--strict-coverage` and `receipt verify --require-covered` MUST fail closed with `NO_OBLIGATIONS`!
    let unspec_src = r#"pub pure fn safety_only_pub(xs List[Int]) Int
    requires len(xs) > 0
{
    xs[0]
}
"#;
    let unspec_path = dir.join("safety_only_pub.taut");
    let unspec_rec = dir.join("safety_only_pub_receipt.json");
    fs::write(&unspec_path, unspec_src).expect("write safety_only_pub.taut");

    let out = Command::new(taut_bin)
        .env("TAUT_NO_CACHE", "1")
        .args([
            "check",
            unspec_path.to_str().unwrap(),
            "--receipt-out",
            unspec_rec.to_str().unwrap(),
        ])
        .output()
        .expect("run taut check safety_only_pub");
    assert!(
        out.status.success(),
        "default check without --strict-coverage should exit 0:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let rec = load_receipt(&unspec_rec);
    assert_eq!(rec.layer_coverage.len(), 1);
    assert_eq!(rec.layer_coverage[0].verdict, CoverageVerdict::NoObligations);
    assert_eq!(rec.layer_coverage[0].expected_obligations, 0);
    assert_eq!(rec.unspec_pub_fns, vec!["safety_only_pub".to_string()]);
    assert_eq!(
        rec.layer_coverage[0].unspec_pub_fns,
        vec!["safety_only_pub".to_string()]
    );
    assert_eq!(rec.safety_lowering_endpoint(), Some(ProofEndpoint::Hir));
    assert_eq!(rec.functional_spec_endpoint(), None);
    assert_eq!(rec.achieved_endpoint(), None);

    // `--strict-coverage` MUST reject 0/0 `NoObligations` fail-closed!
    let strict_fail = Command::new(taut_bin)
        .env("TAUT_NO_CACHE", "1")
        .args([
            "check",
            unspec_path.to_str().unwrap(),
            "--strict-coverage",
        ])
        .output()
        .expect("run taut check --strict-coverage on 0-ensures fn");
    assert!(
        !strict_fail.status.success(),
        "0-ensures function MUST fail closed under --strict-coverage"
    );
    let strict_err = String::from_utf8_lossy(&strict_fail.stderr);
    assert!(
        strict_err.contains("NO_OBLIGATIONS") && strict_err.contains("safety_only_pub"),
        "expected NO_OBLIGATIONS mentioning safety_only_pub, got:\n{strict_err}"
    );

    // `taut receipt verify --require-covered` MUST fail closed on `NoObligations` receipt!
    let verify_fail = Command::new(taut_bin)
        .args(["receipt", "verify", unspec_rec.to_str().unwrap(), "--require-covered"])
        .output()
        .expect("run taut receipt verify --require-covered on NoObligations");
    assert!(!verify_fail.status.success());
    let verify_err = String::from_utf8_lossy(&verify_fail.stderr);
    assert!(
        verify_err.contains("NO_OBLIGATIONS"),
        "expected NO_OBLIGATIONS in receipt verify stderr, got:\n{verify_err}"
    );

    // `taut receipt inspect` clearly displays both endpoints and `unspec_pub_fns`.
    let inspect = Command::new(taut_bin)
        .args(["receipt", "inspect", unspec_rec.to_str().unwrap()])
        .output()
        .expect("run taut receipt inspect");
    assert!(inspect.status.success());
    let inspect_out = String::from_utf8_lossy(&inspect.stdout);
    assert!(
        inspect_out.contains("safety_lowering_endpoint=hir")
            && inspect_out.contains("functional_spec_endpoint=none")
            && inspect_out.contains("NoObligations")
            && inspect_out.contains("unspec_pub_fns")
            && inspect_out.contains("safety_only_pub"),
        "inspect output must distinguish safety_lowering vs functional_spec endpoints:\n{inspect_out}"
    );

    // 2. Adding a covered Kova lowering TV layer onto a 0-ensures function advances ONLY
    //    `safety_lowering_endpoint` to `Kir`, NEVER `functional_spec_endpoint` (stays `None`)!
    let mut tv_unspec = rec.clone();
    tv_unspec.append_layer_coverage(taut_verify::build_kova_tv_coverage(
        1,
        1,
        0,
        0,
        0,
        0,
        &["safety_only_pub".to_string()],
        &[],
        "safety_only_pub",
        &unspec_path,
    ));
    verify_receipt_integrity(&tv_unspec).expect("honest safety+lowering receipt valid");
    assert_eq!(tv_unspec.safety_lowering_endpoint(), Some(ProofEndpoint::Kir));
    assert_eq!(tv_unspec.functional_spec_endpoint(), None);

    // Forging `functional_spec_endpoint = Some(Kir)` on a 0-ensures receipt MUST fail integrity!
    let mut forged_fs = tv_unspec.clone();
    forged_fs.functional_spec_endpoint = Some(ProofEndpoint::Kir);
    forged_fs.receipt_sha256 = taut_verify::compute_receipt_sha256(&forged_fs);
    assert!(
        verify_receipt_integrity(&forged_fs).is_err(),
        "forged functional_spec_endpoint=Kir on 0-ensures receipt MUST fail integrity check"
    );

    // 3. Function WITH `ensures` + covered lowering TV reports BOTH endpoints accurately
    //    (`functional_spec_endpoint = Hir`, `safety_lowering_endpoint = Kir`), while a skipped
    //    `non_scalar` lowering layer NEVER inflates either endpoint to `Kir`!
    let max_path = dir.join("max_u8.taut");
    let max_rec_path = dir.join("max_u8_receipt.json");
    fs::write(&max_path, MAX_U8_SRC).expect("write max_u8.taut");
    let max_out = Command::new(taut_bin)
        .env("TAUT_NO_CACHE", "1")
        .args([
            "check",
            max_path.to_str().unwrap(),
            "--receipt-out",
            max_rec_path.to_str().unwrap(),
        ])
        .output()
        .expect("run taut check max_u8");
    assert!(max_out.status.success());
    let max_base = load_receipt(&max_rec_path);
    assert!(max_base.unspec_pub_fns.is_empty());
    assert_eq!(max_base.safety_lowering_endpoint(), Some(ProofEndpoint::Hir));
    assert_eq!(max_base.functional_spec_endpoint(), Some(ProofEndpoint::Hir));

    let mut max_with_kir = max_base.clone();
    max_with_kir.append_layer_coverage(taut_verify::build_kova_tv_coverage(
        1,
        1,
        0,
        0,
        0,
        0,
        &["max_u8".to_string()],
        &[],
        "max_u8",
        &max_path,
    ));
    verify_receipt_integrity(&max_with_kir).expect("max_u8 + kova TV valid");
    assert_eq!(max_with_kir.safety_lowering_endpoint(), Some(ProofEndpoint::Kir));
    assert_eq!(max_with_kir.functional_spec_endpoint(), Some(ProofEndpoint::Hir));

    let mut max_with_skip = max_base.clone();
    max_with_skip.append_layer_coverage(taut_verify::build_kova_tv_coverage(
        1,
        0,
        1,
        0,
        1,
        0,
        &["touch_float_slice".to_string()],
        &["touch_float_slice".to_string()],
        "touch_float_slice",
        &max_path,
    ));
    verify_receipt_integrity(&max_with_skip).expect("skipped TV receipt valid");
    assert_eq!(max_with_skip.layer_coverage[1].verdict, CoverageVerdict::Uncovered);
    assert_eq!(max_with_skip.safety_lowering_endpoint(), Some(ProofEndpoint::Hir));
    assert_eq!(max_with_skip.functional_spec_endpoint(), Some(ProofEndpoint::Hir));
}
