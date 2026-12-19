use std::fs;
use std::path::PathBuf;
use std::process::Command;
use taut_verify::{
    AxiomPolicyStatus, CoverageVerdict, LayerCoverageEntry, LeanFormalMetrics, ProofEndpoint,
    VerificationReceipt, verify_receipt_integrity,
};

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
fn test1_replace_words_cross_layer_lean4_export_gap_detected_and_gated() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let dir = temp_dir("replace_words_lean4");
    let src_path = dir.join("replace_words.taut");
    let lean_dir = dir.join("lean_export");
    let rec_path = dir.join("receipt.json");
    fs::write(&src_path, REPLACE_WORDS_SRC).expect("write replace_words.taut");

    // Without `--strict-coverage`: exits 0 (normal dev workflow preserved),
    // yet truthfully records `frontend_smt` Covered (4 ensures) and `lean4_export` Uncovered!
    let out = Command::new(taut_bin)
        .env("TAUT_NO_CACHE", "1")
        .args([
            "check",
            src_path.to_str().unwrap(),
            "--export-lean4",
            lean_dir.to_str().unwrap(),
            "--receipt-out",
            rec_path.to_str().unwrap(),
        ])
        .output()
        .expect("run taut check replace_words");
    assert!(
        out.status.success(),
        "default check without --strict-coverage should exit 0:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let receipt = load_receipt(&rec_path);
    let smt = receipt
        .layer_coverage
        .iter()
        .find(|e| e.layer == "frontend_smt")
        .expect("frontend_smt layer present");
    assert_eq!(smt.verdict, CoverageVerdict::Covered);
    assert_eq!(smt.expected_obligations, 4);
    assert_eq!(smt.verified_obligations, 4);
    assert_eq!(smt.endpoint, ProofEndpoint::Hir);

    let lean = receipt
        .layer_coverage
        .iter()
        .find(|e| e.layer == "lean4_export")
        .expect("lean4_export layer present");
    assert_eq!(lean.verdict, CoverageVerdict::Uncovered);
    assert!(lean.expected_obligations >= 4);
    assert_eq!(lean.generated_obligations, 0);
    assert!(
        lean.skipped
            .iter()
            .any(|s| s.fn_name == "replace_words" && s.reason == "inout_list_not_exported"),
        "expected replace_words skipped with inout_list_not_exported, got: {:?}",
        lean.skipped
    );

    // With `--strict-coverage`: MUST fail closed with explicit UNCOVERED diagnostic!
    let strict_out = Command::new(taut_bin)
        .env("TAUT_NO_CACHE", "1")
        .args([
            "check",
            src_path.to_str().unwrap(),
            "--export-lean4",
            dir.join("lean_export_strict").to_str().unwrap(),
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
            && strict_err.contains("replace_words"),
        "expected crisp UNCOVERED diagnostic, got:\n{strict_err}"
    );

    // `taut receipt verify --require-covered` MUST fail closed on the saved receipt.
    let verify_out = Command::new(taut_bin)
        .args(["receipt", "verify", rec_path.to_str().unwrap(), "--require-covered"])
        .output()
        .expect("run taut receipt verify --require-covered");
    assert!(!verify_out.status.success());
    let verify_err = String::from_utf8_lossy(&verify_out.stderr);
    assert!(
        verify_err.contains("UNCOVERED") && verify_err.contains("replace_words"),
        "expected UNCOVERED in receipt verify stderr, got:\n{verify_err}"
    );

    // `taut receipt inspect` surfaces the uncovered layer and skip reason cleanly.
    let inspect_out = Command::new(taut_bin)
        .args(["receipt", "inspect", rec_path.to_str().unwrap()])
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
    let rw_path = dir.join("replace_words.taut");
    let rw_obj = dir.join("replace_words.o");
    let rw_rec = dir.join("replace_words_tv_receipt.json");
    fs::write(&rw_path, REPLACE_WORDS_SRC).expect("write replace_words.taut");

    if !taut_kova::is_kova_available() {
        // CI runner without external `kova` binary: verify live `--backend llvm --validate-lowering`
        // receipt + strict-coverage gate on `replace_words` (skipped non-scalar -> `Uncovered`) and
        // `max_u8` (`Covered` at `mir`).
        let rw_ll_rec = dir.join("replace_words_llvm_tv.json");
        let rw_out = Command::new(taut_bin)
            .env("TAUT_NO_CACHE", "1")
            .args([
                "build",
                rw_path.to_str().unwrap(),
                "--backend",
                "llvm",
                "--lib",
                "obj",
                "--no-runtime",
                "--validate-lowering",
                "--receipt-out",
                rw_ll_rec.to_str().unwrap(),
                "-o",
                rw_obj.to_str().unwrap(),
            ])
            .output()
            .expect("run taut build replace_words --backend llvm --validate-lowering");
        assert!(
            rw_out.status.success(),
            "normal llvm build without --strict-coverage should exit 0:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&rw_out.stdout),
            String::from_utf8_lossy(&rw_out.stderr)
        );
        let rw_receipt = load_receipt(&rw_ll_rec);
        let ltv = rw_receipt
            .layer_coverage
            .iter()
            .find(|e| e.layer == "llvm_mir_ir_tv")
            .expect("llvm_mir_ir_tv layer present");
        assert_eq!(ltv.endpoint, ProofEndpoint::Mir);
        assert_eq!(ltv.verdict, CoverageVerdict::Uncovered);

        let rw_strict = Command::new(taut_bin)
            .env("TAUT_NO_CACHE", "1")
            .args([
                "build",
                rw_path.to_str().unwrap(),
                "--backend",
                "llvm",
                "--lib",
                "obj",
                "--no-runtime",
                "--validate-lowering",
                "--strict-coverage",
                "-o",
                dir.join("replace_words_strict.o").to_str().unwrap(),
            ])
            .output()
            .expect("run taut build replace_words --backend llvm --strict-coverage");
        assert!(
            !rw_strict.status.success(),
            "llvm build --validate-lowering --strict-coverage MUST fail closed on skipped fn"
        );
        return;
    }

    // 1. `replace_words` without `--strict-coverage`: compiles object cleanly (exit 0)
    //    and records `kova_mir_kir_tv` skipped `non_scalar` (`Uncovered`).
    let rw_out = Command::new(taut_bin)
        .env("TAUT_NO_CACHE", "1")
        .args([
            "build",
            rw_path.to_str().unwrap(),
            "--backend",
            "kova",
            "--opt",
            "O3",
            "--lib",
            "obj",
            "--no-runtime",
            "--validate-lowering",
            "--receipt-out",
            rw_rec.to_str().unwrap(),
            "-o",
            rw_obj.to_str().unwrap(),
        ])
        .output()
        .expect("run taut build replace_words --backend kova --validate-lowering");
    assert!(
        rw_out.status.success(),
        "normal kova build without --strict-coverage should exit 0:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&rw_out.stdout),
        String::from_utf8_lossy(&rw_out.stderr)
    );

    let rw_receipt = load_receipt(&rw_rec);
    let ktv = rw_receipt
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
            .any(|s| s.fn_name == "replace_words" && s.reason == "non_scalar"),
        "expected replace_words skipped with non_scalar, got: {:?}",
        ktv.skipped
    );
    // Uncovered KIR layer MUST NOT inflate achieved endpoint above HIR!
    assert_eq!(rw_receipt.achieved_endpoint(), Some(ProofEndpoint::Hir));

    // 2. Same Kova build WITH `--strict-coverage`: MUST fail closed!
    let rw_strict = Command::new(taut_bin)
        .env("TAUT_NO_CACHE", "1")
        .args([
            "build",
            rw_path.to_str().unwrap(),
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
            dir.join("replace_words_strict.o").to_str().unwrap(),
        ])
        .output()
        .expect("run taut build replace_words --strict-coverage");
    assert!(
        !rw_strict.status.success(),
        "kova build --validate-lowering --strict-coverage MUST fail closed on non_scalar skip"
    );
    let rw_strict_err = String::from_utf8_lossy(&rw_strict.stderr);
    assert!(
        rw_strict_err.contains("UNCOVERED")
            && rw_strict_err.contains("kova_mir_kir_tv")
            && rw_strict_err.contains("non_scalar"),
        "expected UNCOVERED + non_scalar diagnostic, got:\n{rw_strict_err}"
    );

    // 3. Positive control: scalar `max_u8` passes Kova TV with `--strict-coverage --require-endpoint kir`!
    let max_path = dir.join("max_u8.taut");
    let max_obj = dir.join("max_u8.o");
    let max_rec = dir.join("max_u8_tv_receipt.json");
    fs::write(&max_path, MAX_U8_SRC).expect("write max_u8.taut");

    let max_out = Command::new(taut_bin)
        .env("TAUT_NO_CACHE", "1")
        .args([
            "build",
            max_path.to_str().unwrap(),
            "--backend",
            "kova",
            "--opt",
            "O3",
            "--lib",
            "obj",
            "--no-runtime",
            "--validate-lowering",
            "--receipt-out",
            max_rec.to_str().unwrap(),
            "--strict-coverage",
            "--require-endpoint",
            "kir",
            "-o",
            max_obj.to_str().unwrap(),
        ])
        .output()
        .expect("run taut build max_u8 --backend kova --validate-lowering --strict-coverage");
    assert!(
        max_out.status.success(),
        "scalar max_u8 must pass kova TV --strict-coverage --require-endpoint kir:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&max_out.stdout),
        String::from_utf8_lossy(&max_out.stderr)
    );

    let max_receipt = load_receipt(&max_rec);
    let max_ktv = max_receipt
        .layer_coverage
        .iter()
        .find(|e| e.layer == "kova_mir_kir_tv")
        .expect("kova_mir_kir_tv layer present");
    assert_eq!(max_ktv.verdict, CoverageVerdict::Covered);
    assert!(max_ktv.verified_obligations >= 1);
    assert!(max_ktv.skipped.is_empty());
    assert!(max_ktv.artifact_digest.is_some());
    assert_eq!(max_receipt.achieved_endpoint(), Some(ProofEndpoint::Kir));

    let verify_kir = Command::new(taut_bin)
        .args([
            "receipt",
            "verify",
            max_rec.to_str().unwrap(),
            "--require-covered",
            "--require-endpoint",
            "kir",
        ])
        .output()
        .expect("run taut receipt verify max_u8 kir");
    assert!(verify_kir.status.success());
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
