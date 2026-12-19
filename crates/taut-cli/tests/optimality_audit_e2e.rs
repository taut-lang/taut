use std::fs;
use std::path::PathBuf;
use std::process::Command;
use taut_verify::{VerificationReceipt, compute_receipt_sha256};

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "taut_opt_audit_e2e_{}_{}",
        tag,
        std::process::id()
    ));
    fs::create_dir_all(&dir).expect("create temp test dir");
    dir
}

#[test]
fn cli_help_surfaces_optimality_audit_and_receipt_verify() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");

    let check_help = Command::new(taut_bin)
        .args(["check", "--help"])
        .output()
        .expect("run taut check --help");
    assert!(check_help.status.success());
    let check_out = String::from_utf8_lossy(&check_help.stdout);
    for flag in [
        "--require-unique-or-spec",
        "--audit-optimality",
        "--opt-out",
    ] {
        assert!(
            check_out.contains(flag),
            "expected `{flag}` in `taut check --help`, got:\n{check_out}"
        );
    }

    let receipt_help = Command::new(taut_bin)
        .args(["receipt", "--help"])
        .output()
        .expect("run taut receipt --help");
    assert!(receipt_help.status.success());
    let receipt_out = String::from_utf8_lossy(&receipt_help.stdout);
    assert!(
        receipt_out.contains("taut receipt verify"),
        "expected `taut receipt verify` in `taut receipt --help`, got:\n{receipt_out}"
    );
}

#[test]
fn under_specified_fn_flagged_by_require_unique_and_fail_closed_in_audit_optimality() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let dir = temp_dir("under_spec");
    let src_path = dir.join("weak_batch_take.taut");
    let opt_path = dir.join("weak_opt.json");
    let rec_path = dir.join("weak_receipt.json");

    // Degenerate `return 1` passes normal `taut check`, mirroring Pilot 2's `ring_batch_take`!
    fs::write(
        &src_path,
        r#"
pub pure fn weak_batch_take(avail Int) Int
    requires 1 <= avail && avail <= 65536
    ensures result >= 1 && result <= avail
{
    1
}
"#,
    )
    .unwrap();

    // 1. Plain `taut check` passes the under-specified degenerate implementation.
    let plain = Command::new(taut_bin)
        .args(["check", src_path.to_str().unwrap()])
        .output()
        .expect("run plain check");
    assert!(
        plain.status.success(),
        "plain check expected to pass degenerate `return 1`: {}",
        String::from_utf8_lossy(&plain.stderr)
    );

    // 2. Default `--audit-specs` remains 100% backwards-compatible (0 under_specified_results).
    let def_sa = Command::new(taut_bin)
        .args(["check", "--audit-specs", "--json", src_path.to_str().unwrap()])
        .output()
        .expect("run default --audit-specs");
    assert!(def_sa.status.success());
    let def_json: serde_json::Value = serde_json::from_slice(&def_sa.stdout).unwrap();
    assert_eq!(def_json["spec_audit"]["summary"]["under_specified_results"], 0);

    // 3. `--audit-specs --require-unique-or-spec` flags it with a concrete `result_a != result_b` counterexample!
    let strict_sa = Command::new(taut_bin)
        .args([
            "check",
            "--audit-specs",
            "--require-unique-or-spec",
            "--json",
            src_path.to_str().unwrap(),
        ])
        .output()
        .expect("run --audit-specs --require-unique-or-spec");
    assert!(
        strict_sa.status.success(),
        "non-strict --require-unique-or-spec should exit 0 while reporting findings: {}",
        String::from_utf8_lossy(&strict_sa.stderr)
    );
    let sa_json: serde_json::Value = serde_json::from_slice(&strict_sa.stdout).unwrap();
    assert_eq!(sa_json["spec_audit"]["summary"]["under_specified_results"], 1);
    let findings = sa_json["spec_audit"]["findings"]
        .as_array()
        .expect("findings array");
    let f0 = findings
        .iter()
        .find(|f| f["fn_name"] == "weak_batch_take" && f["kind"] == "under_specified_result")
        .expect("expected under_specified_result finding for weak_batch_take");
    let ra = f0["counterexample"]["result_a"]
        .as_str()
        .expect("result_a in counterexample");
    let rb = f0["counterexample"]["result_b"]
        .as_str()
        .expect("result_b in counterexample");
    assert_ne!(ra, rb, "counterexample must exhibit distinct outputs: {}", f0);
    assert!(f0["counterexample"]["avail"].is_string());

    // `--audit-specs --require-unique-or-spec --strict` MUST fail closed (exit non-zero).
    let strict_gate = Command::new(taut_bin)
        .args([
            "check",
            "--audit-specs",
            "--require-unique-or-spec",
            "--strict",
            src_path.to_str().unwrap(),
        ])
        .output()
        .expect("run strict spec gate");
    assert!(
        !strict_gate.status.success(),
        "`--audit-specs --require-unique-or-spec --strict` must exit non-zero on under-specified contract"
    );

    // 4. `--audit-optimality` MUST fail closed to `Unknown("spec_sufficiency_pre_gate_failed")`
    //    and NEVER fake unmeasured machine metrics as `0`!
    let opt_run = Command::new(taut_bin)
        .args([
            "check",
            "--audit-optimality",
            "--opt-out",
            opt_path.to_str().unwrap(),
            "--receipt-out",
            rec_path.to_str().unwrap(),
            src_path.to_str().unwrap(),
        ])
        .output()
        .expect("run --audit-optimality");
    assert!(
        opt_run.status.success(),
        "read-only --audit-optimality failed: stdout={}\nstderr={}",
        String::from_utf8_lossy(&opt_run.stdout),
        String::from_utf8_lossy(&opt_run.stderr)
    );
    let opt_stdout = String::from_utf8_lossy(&opt_run.stdout);
    assert!(
        opt_stdout.contains("=== Read-Only Optimality Audit")
            && opt_stdout.contains("spec_sufficiency_pre_gate_failed"),
        "expected read-only 5-state summary table with spec_sufficiency_pre_gate_failed:\n{opt_stdout}"
    );

    let opt_json: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&opt_path).unwrap()).unwrap();
    assert_eq!(opt_json["schema_version"], 1);
    assert_eq!(opt_json["read_only_audit"], true);
    assert_eq!(opt_json["state_counts"]["unknown"], 1);
    assert_eq!(opt_json["state_counts"]["optimal_within"], 0);
    assert_eq!(opt_json["state_counts"]["proven_improvement"], 0);
    let obl = &opt_json["obligations"][0];
    assert_eq!(obl["symbol"], "weak_batch_take");
    assert_eq!(obl["calibration"]["spec_gate"], "insufficient");
    assert_eq!(obl["state"]["state"], "unknown");
    assert_eq!(obl["state"]["reason"], "spec_sufficiency_pre_gate_failed");
    assert!(obl["lower_bound_l"].is_null());
    // Missing machine-level metrics MUST remain absent/null — NEVER faked as 0!
    assert!(obl["baseline_cost"].get("instructions").is_none());
    assert!(obl["baseline_cost"].get("reg_moves").is_none());
    assert!(obl["baseline_cost"].get("text_bytes").is_none());

    // 5. Sealed receipt carrying the honest `Unknown` obligation passes `taut receipt verify`
    //    AND keeps correctness `verdict == PROVED_CLEAN` (`D-53` non-mixing!).
    let verify_out = Command::new(taut_bin)
        .args(["receipt", "verify", rec_path.to_str().unwrap()])
        .output()
        .expect("run taut receipt verify");
    assert!(
        verify_out.status.success(),
        "valid receipt with Unknown optimality must verify: stderr={}",
        String::from_utf8_lossy(&verify_out.stderr)
    );
    let rec_json: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&rec_path).unwrap()).unwrap();
    assert_eq!(rec_json["verdict"], "PROVED_CLEAN");
    assert_eq!(rec_json["optimality"]["state_counts"]["unknown"], 1);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn unique_result_fn_passes_sgate_seals_receipt_and_rejects_tampered_clamping() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let dir = temp_dir("pinned_and_tamper");
    let src_path = dir.join("pinned_slot.taut");
    let opt_path = dir.join("pinned_opt.json");
    let rec_path = dir.join("pinned_receipt.json");

    fs::write(
        &src_path,
        r#"
import std.verify

@verify.unique_result
pub pure fn pick_slot_pinned(start Int, k Int, n Int) Int
    requires n > 0 && start >= 0 && k >= 0 && start < n && k < n
    ensures result == (start + k) % n
{
    (start + k) % n
}
"#,
    )
    .unwrap();

    // 1. Run `--audit-optimality` with `--opt-out` and `--receipt-out`.
    let out = Command::new(taut_bin)
        .args([
            "check",
            "--audit-optimality",
            "--opt-out",
            opt_path.to_str().unwrap(),
            "--receipt-out",
            rec_path.to_str().unwrap(),
            src_path.to_str().unwrap(),
        ])
        .output()
        .expect("run --audit-optimality on pinned fn");
    assert!(
        out.status.success(),
        "pinned fn --audit-optimality failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let opt_json: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&opt_path).unwrap()).unwrap();
    assert_eq!(opt_json["state_counts"]["optimal_within"], 1);
    assert_eq!(opt_json["state_counts"]["unknown"], 0);
    let obl = &opt_json["obligations"][0];
    assert_eq!(obl["symbol"], "pick_slot_pinned");
    assert_eq!(obl["calibration"]["spec_gate"], "unique_result");
    assert_eq!(obl["state"]["state"], "optimal_within");
    assert_eq!(obl["state"]["epsilon_abs"], 0);
    assert_eq!(obl["baseline_c0"], 0);
    assert_eq!(obl["candidate_u"], 0);
    assert_eq!(obl["lower_bound_l"], 0);
    assert_eq!(obl["baseline_cost"]["heap_alloc_count"], 0);
    assert!(obl["baseline_cost"].get("instructions").is_none());

    // 2. `taut receipt verify` succeeds on the genuine sealed receipt.
    let ok_ver = Command::new(taut_bin)
        .args(["receipt", "verify", rec_path.to_str().unwrap()])
        .output()
        .expect("verify genuine receipt");
    assert!(
        ok_ver.status.success(),
        "genuine receipt failed verify: {}",
        String::from_utf8_lossy(&ok_ver.stderr)
    );
    assert!(
        String::from_utf8_lossy(&ok_ver.stdout).contains("RECEIPT VERIFIED"),
        "stdout={}",
        String::from_utf8_lossy(&ok_ver.stdout)
    );

    // 3a. Raw tampering of `lower_bound_l > candidate_u` WITHOUT re-sealing -> fail-closed!
    let raw_rec = fs::read_to_string(&rec_path).unwrap();
    let mut rec_val: serde_json::Value = serde_json::from_str(&raw_rec).unwrap();
    rec_val["optimality"]["obligations"][0]["lower_bound_l"] = serde_json::json!(99);
    let raw_tamper_path = dir.join("tampered_raw.json");
    fs::write(&raw_tamper_path, serde_json::to_string_pretty(&rec_val).unwrap()).unwrap();
    let fail_raw = Command::new(taut_bin)
        .args(["receipt", "verify", raw_tamper_path.to_str().unwrap()])
        .output()
        .expect("verify raw-tampered receipt");
    assert!(
        !fail_raw.status.success(),
        "raw-tampered receipt MUST fail `taut receipt verify`"
    );

    // 3b. Re-sealed tampering (`lower_bound_l > candidate_u` WITH recomputed valid SHA-256!)
    //     MUST STILL fail closed inside `validate_optimality_section`!
    let mut forged_clamp: VerificationReceipt = serde_json::from_str(&raw_rec).unwrap();
    forged_clamp.optimality.as_mut().unwrap().obligations[0].lower_bound_l = Some(5);
    forged_clamp.receipt_sha256 = compute_receipt_sha256(&forged_clamp);
    let resealed_clamp_path = dir.join("tampered_resealed_clamp.json");
    fs::write(
        &resealed_clamp_path,
        serde_json::to_string_pretty(&forged_clamp).unwrap(),
    )
    .unwrap();
    let fail_clamp = Command::new(taut_bin)
        .args(["receipt", "verify", resealed_clamp_path.to_str().unwrap()])
        .output()
        .expect("verify resealed inverted-clamp receipt");
    assert!(
        !fail_clamp.status.success(),
        "re-sealed lower_bound_l > candidate_u MUST fail closed"
    );
    let err_clamp = String::from_utf8_lossy(&fail_clamp.stderr);
    assert!(
        err_clamp.contains("lower_bound_l (5) > candidate_u (0)"),
        "expected clamping violation error, got:\n{err_clamp}"
    );

    // 3c. Re-sealed `spec_gate = "insufficient"` paired with `OptimalWithin` -> fail-closed!
    let mut forged_gate: VerificationReceipt = serde_json::from_str(&raw_rec).unwrap();
    forged_gate.optimality.as_mut().unwrap().obligations[0]
        .calibration
        .spec_gate = "insufficient".into();
    forged_gate.receipt_sha256 = compute_receipt_sha256(&forged_gate);
    let resealed_gate_path = dir.join("tampered_resealed_gate.json");
    fs::write(
        &resealed_gate_path,
        serde_json::to_string_pretty(&forged_gate).unwrap(),
    )
    .unwrap();
    let fail_gate = Command::new(taut_bin)
        .args(["receipt", "verify", resealed_gate_path.to_str().unwrap()])
        .output()
        .expect("verify resealed insufficient-gate receipt");
    assert!(
        !fail_gate.status.success(),
        "re-sealed insufficient spec_gate with OptimalWithin MUST fail closed"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn async_fn_extracts_real_frame_bytes_and_clamped_liveness_lower_bound() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let dir = temp_dir("async_frame");
    let src_path = dir.join("async_frame_audit.taut");
    let rec_path = dir.join("async_receipt.json");

    fs::write(
        &src_path,
        r#"
pub async fn leaf_val(x Int) Int {
    x + 1
}

pub async fn pipeline(a Int) Int {
    let tmp_before = a + 10
    let first = leaf_val(tmp_before).await
    let tmp_after = first * 2
    tmp_after + 1
}
"#,
    )
    .unwrap();

    let out = Command::new(taut_bin)
        .args([
            "check",
            "--audit-optimality",
            "--json",
            "--receipt-out",
            rec_path.to_str().unwrap(),
            src_path.to_str().unwrap(),
        ])
        .output()
        .expect("run --audit-optimality on async fn");
    assert!(
        out.status.success(),
        "async --audit-optimality failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let parsed: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    let obls = parsed["optimality"]["obligations"]
        .as_array()
        .expect("obligations array");
    let pipe = obls
        .iter()
        .find(|o| o["symbol"] == "pipeline")
        .expect("pipeline async obligation");
    assert_eq!(pipe["primary_metric"], "frame_bytes");
    assert_eq!(
        pipe["calibration"]["search_space"],
        "coro_frame:static_rc_mask_partition"
    );
    let c0 = pipe["baseline_c0"].as_u64().expect("baseline_c0");
    let u = pipe["candidate_u"].as_u64().expect("candidate_u");
    let l = pipe["lower_bound_l"].as_u64().expect("lower_bound_l");
    let max_live = pipe["baseline_cost"]["max_live_state_bytes"]
        .as_u64()
        .expect("max_live_state_bytes");
    assert_eq!(u, c0, "read-only audit must keep U == C0");
    assert_eq!(
        c0, 40,
        "Phase 4.1d must eliminate intra-segment temporaries (`tmp_before`, `first`, `tmp_after`) to 40B (32B header + 8B Entry param `a`), got {c0}"
    );
    assert_eq!(l, 40, "partitioned lower bound L_part must be 40B, got {l}");
    assert_eq!(max_live, 8, "only Entry param `a` (8B payload) is live across state 0, got {max_live}");
    assert_eq!(pipe["state"]["state"], "optimal_within");
    assert_eq!(pipe["state"]["epsilon_abs"], 0);
    assert_eq!(pipe["state"]["epsilon_bps"], 0);
    // Machine metrics strictly absent on frontend async audit.
    assert!(pipe["baseline_cost"].get("instructions").is_none());

    // Sealed receipt verifies cleanly via `taut receipt verify`.
    let ver = Command::new(taut_bin)
        .args(["receipt", "verify", rec_path.to_str().unwrap()])
        .output()
        .expect("verify async receipt");
    assert!(
        ver.status.success(),
        "async optimality receipt failed verify: {}",
        String::from_utf8_lossy(&ver.stderr)
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn allocating_unique_result_fn_emits_bounded_gap_and_verifies_receipt() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let dir = temp_dir("bounded_gap_alloc");
    let src_path = dir.join("bounded_gap_alloc.taut");
    let rec_path = dir.join("bounded_gap_receipt.json");

    // A pinned pure function that allocates a temporary tuple (`heap_alloc_count >= 1`)
    // yields a genuine read-only `BoundedGap` (`L = 0 < C0 = U`).
    fs::write(
        &src_path,
        r#"
import std.verify

@verify.unique_result
pub pure fn pair_sum_alloc(a Int, b Int) Int
    requires a >= 0 && a <= 1000 && b >= 0 && b <= 1000
    ensures result == a + b + 3
{
    let pair = (a + 1, b + 2)
    pair.0 + pair.1
}
"#,
    )
    .unwrap();

    let out = Command::new(taut_bin)
        .args([
            "check",
            "--audit-optimality",
            "--json",
            "--receipt-out",
            rec_path.to_str().unwrap(),
            src_path.to_str().unwrap(),
        ])
        .output()
        .expect("run --audit-optimality on allocating pinned fn");
    assert!(
        out.status.success(),
        "bounded_gap --audit-optimality failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let parsed: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(parsed["optimality"]["state_counts"]["bounded_gap"], 1);
    let obl = parsed["optimality"]["obligations"]
        .as_array()
        .expect("obligations array")
        .iter()
        .find(|o| o["symbol"] == "pair_sum_alloc")
        .expect("pair_sum_alloc obligation");
    let c0 = obl["baseline_c0"].as_u64().expect("baseline_c0");
    let u = obl["candidate_u"].as_u64().expect("candidate_u");
    let l = obl["lower_bound_l"].as_u64().expect("lower_bound_l");
    assert_eq!(u, c0, "read-only audit keeps U == C0");
    assert!(c0 > 0 && l == 0, "expected strict BoundedGap (0 < {c0})");
    assert_eq!(obl["state"]["state"], "bounded_gap");
    assert_eq!(obl["state"]["gap_upper_bound"], c0 - l);

    let ver = Command::new(taut_bin)
        .args(["receipt", "verify", rec_path.to_str().unwrap()])
        .output()
        .expect("verify bounded_gap receipt");
    assert!(
        ver.status.success(),
        "bounded_gap receipt failed verify: {}",
        String::from_utf8_lossy(&ver.stderr)
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn d0_async_optimal_within_and_bounded_gap_emit_full_calibrated_receipt_json() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let dir = temp_dir("d0_async_calibrated");
    let src_path = dir.join("d0_async_suite.taut");
    let opt_path = dir.join("d0_opt.json");
    let rec_path = dir.join("d0_receipt.json");

    fs::write(
        &src_path,
        r#"
pub async fn leaf_step(x Int) Int {
    x + 1
}

pub async fn make_text(s Text) Text {
    discard leaf_step(0).await
    s
}

pub async fn empty_async() Int {
    42
}

pub async fn two_phase_rc_and_scalar(host Text, port Int, timeout_ms Int) Int {
    let ips = make_text(host).await
    let deadline = timeout_ms + 100
    discard leaf_step(port).await
    discard leaf_step(deadline).await
    len(ips) + port
}

pub async fn odd_cycle_c5(seed Int, branch Int) Int {
    let v0 = seed + 1
    let v1 = seed + 2
    let v2 = seed + 3
    let v3 = seed + 4
    let v4 = seed + 5
    if branch == 0 {
        let r = leaf_step(v0).await
        r + v0 + v1
    } else if branch == 1 {
        let r = leaf_step(v1).await
        r + v1 + v2
    } else if branch == 2 {
        let r = leaf_step(v2).await
        r + v2 + v3
    } else if branch == 3 {
        let r = leaf_step(v3).await
        r + v3 + v4
    } else {
        let r = leaf_step(v4).await
        r + v4 + v0
    }
}
"#,
    )
    .unwrap();

    // 1. Run `taut check --audit-optimality --json --opt-out ... --receipt-out ...`.
    let out = Command::new(taut_bin)
        .args([
            "check",
            "--audit-optimality",
            "--json",
            "--opt-out",
            opt_path.to_str().unwrap(),
            "--receipt-out",
            rec_path.to_str().unwrap(),
            src_path.to_str().unwrap(),
        ])
        .output()
        .expect("run D0 async optimality audit");
    assert!(
        out.status.success(),
        "D0 async --audit-optimality failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let parsed: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    let opt_file_json: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&opt_path).unwrap()).unwrap();
    assert_eq!(parsed["optimality"], opt_file_json);

    // Ensure `--opt-out` still deserializes cleanly into `OptimalityAuditSection` and validates.
    let decoded_section: taut_verify::OptimalityAuditSection =
        serde_json::from_value(opt_file_json.clone()).expect("deserialize OptimalityAuditSection");
    taut_verify::validate_optimality_section(&decoded_section)
        .expect("decoded OptimalityAuditSection must validate");

    let obls = opt_file_json["obligations"].as_array().expect("obligations");
    let receipts = opt_file_json["async_frame_receipts"]
        .as_array()
        .expect("async_frame_receipts");
    assert_eq!(receipts.len(), obls.len());

    let find_obl = |name: &str| {
        obls.iter()
            .find(|o| o["symbol"] == name)
            .unwrap_or_else(|| panic!("missing obligation `{name}`"))
    };
    let assert_required_d0_fields = |o: &serde_json::Value| {
        for key in [
            "raw_lower_bound_l",
            "candidate_u",
            "baseline_c0",
            "header_bytes",
            "unit",
            "alignment_bytes",
            "gc_partition_model",
            "search_space",
            "used_fallback",
            "witness_verified",
            "lower_bound_proof_engine",
            "state",
        ] {
            assert!(o.get(key).is_some(), "missing D0 field `{key}` in {o}");
        }
        assert_eq!(o["header_bytes"], 32);
        assert_eq!(o["unit"], "frame_bytes");
        assert_eq!(o["alignment_bytes"], 8);
        assert_eq!(o["gc_partition_model"], "rc_vs_non_rc_disjoint");
        assert_eq!(o["search_space"], "coro_frame:static_rc_mask_partition");
        assert_eq!(o["used_fallback"], false);
        assert_eq!(o["witness_verified"], true);
        assert_eq!(o["feasibility_verified"], true);
        assert_eq!(o["lower_bound_proof_engine"], "l0_kernel");
    };

    // Positive control A: `empty_async` -> U = 32B, L_raw = 32B -> OptimalWithin(0).
    let empty_o = find_obl("empty_async");
    assert_required_d0_fields(empty_o);
    assert_eq!(empty_o["raw_lower_bound_l"], 32);
    assert_eq!(empty_o["candidate_u"], 32);
    assert_eq!(empty_o["baseline_c0"], 32);
    assert_eq!(empty_o["state"]["state"], "optimal_within");
    assert_eq!(empty_o["state"]["epsilon_abs"], 0);

    // Positive control B: `two_phase_rc_and_scalar` -> RC=1, NonRC=2, ptrdata=40B, U=56B, L_raw=56B -> OptimalWithin(0).
    let two_o = find_obl("two_phase_rc_and_scalar");
    assert_required_d0_fields(two_o);
    assert_eq!(two_o["raw_lower_bound_l"], 56);
    assert_eq!(two_o["candidate_u"], 56);
    assert_eq!(two_o["ptrdata_bytes"], 40);
    assert_eq!(two_o["async_frame_evidence"]["rc_slot_count"], 1);
    assert_eq!(two_o["async_frame_evidence"]["nonrc_slot_count"], 2);
    assert!(two_o["naive_baseline_bytes"].as_u64().unwrap() > 56);
    assert_eq!(two_o["state"]["state"], "optimal_within");
    assert_eq!(two_o["state"]["epsilon_abs"], 0);

    // Positive control C: `odd_cycle_c5` -> ω(C5)=2 (L_raw=48B) < χ(C5)=3 (U=56B) -> BoundedGap(8)!
    let c5_o = find_obl("odd_cycle_c5");
    assert_required_d0_fields(c5_o);
    assert_eq!(c5_o["raw_lower_bound_l"], 48);
    assert_eq!(c5_o["lower_bound_l"], 48);
    assert_eq!(c5_o["candidate_u"], 56);
    assert_eq!(c5_o["baseline_c0"], 56);
    assert_eq!(c5_o["async_frame_evidence"]["rc_slot_count"], 0);
    assert_eq!(c5_o["async_frame_evidence"]["nonrc_slot_count"], 3);
    assert_eq!(c5_o["state"]["state"], "bounded_gap");
    assert_eq!(c5_o["state"]["gap_upper_bound"], 8);

    // 2. Human-readable table exposes calibration/witness metadata cleanly.
    let txt_out = Command::new(taut_bin)
        .args(["check", "--audit-optimality", src_path.to_str().unwrap()])
        .output()
        .expect("run text --audit-optimality");
    assert!(txt_out.status.success());
    let txt_stdout = String::from_utf8_lossy(&txt_out.stdout);
    assert!(
        txt_stdout.contains("hdr=32B align=8B") && txt_stdout.contains("witness_verified=true"),
        "expected async calibration metadata in table:\n{txt_stdout}"
    );

    // 3. Sealed receipt verifies cleanly via `taut receipt verify`.
    let ver = Command::new(taut_bin)
        .args(["receipt", "verify", rec_path.to_str().unwrap()])
        .output()
        .expect("verify D0 async receipt");
    assert!(
        ver.status.success(),
        "D0 async receipt failed verify: {}",
        String::from_utf8_lossy(&ver.stderr)
    );

    // 4. Exact `evidence/bound-negative.smt2` negative control on sealed receipt:
    //    Re-sealing `empty_async` (U=32) with contradictory `L_raw=40` MUST fail `taut receipt verify`!
    let raw_rec = fs::read_to_string(&rec_path).unwrap();
    let mut forged: VerificationReceipt = serde_json::from_str(&raw_rec).unwrap();
    let empty_obl = forged
        .optimality
        .as_mut()
        .unwrap()
        .obligations
        .iter_mut()
        .find(|o| o.symbol == "empty_async")
        .expect("empty_async in receipt");
    assert_eq!(empty_obl.candidate_u, 32);
    empty_obl.lower_bound_l = Some(40);
    forged.receipt_sha256 = compute_receipt_sha256(&forged);
    let forged_path = dir.join("forged_l40_u32_receipt.json");
    fs::write(&forged_path, serde_json::to_string_pretty(&forged).unwrap()).unwrap();
    let fail_ver = Command::new(taut_bin)
        .args(["receipt", "verify", forged_path.to_str().unwrap()])
        .output()
        .expect("verify forged L=40 vs U=32 receipt");
    assert!(
        !fail_ver.status.success(),
        "re-sealed L_raw=40 vs U=32 MUST fail closed in `taut receipt verify`"
    );
    let err = String::from_utf8_lossy(&fail_ver.stderr);
    assert!(
        err.contains("lower_bound_l (40) > candidate_u (32)"),
        "expected explicit L=40 > U=32 rejection, got:\n{err}"
    );

    let _ = fs::remove_dir_all(&dir);
}
