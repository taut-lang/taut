use super::*;

#[test]
fn worker_json_request_escaping_and_response_validation() {
    // Strict single-line JSON escaping for paths/sources with quotes, backslashes, newlines, UTF-8.
    let req_src = build_verify_request_line(
        7,
        None,
        Some("theorem t : \"a\\b\" = \"a\\b\" := rfl\n-- ≤ ≥ →\n"),
        false,
        ALLOWED_TAUT_LEAN_AXIOMS,
    )
    .expect("serialize verify source request");
    assert!(req_src.ends_with('\n'));
    assert_eq!(req_src.trim_end().matches('\n').count(), 0, "must be single-line NDJSON");
    let parsed_req: serde_json::Value = serde_json::from_str(req_src.trim()).expect("valid JSON");
    assert_eq!(parsed_req["id"], 7);
    assert_eq!(parsed_req["cmd"], "verify");
    assert_eq!(parsed_req["strict"], false);
    assert!(parsed_req["source"].as_str().unwrap().contains("≤ ≥ →"));

    // Valid ping handshake
    assert!(parse_ping_response_line(r#"{"id": 0, "ok": true, "pong": true}"#, 0).is_ok());
    assert!(parse_ping_response_line(r#"{"id": 1, "ok": true, "pong": true}"#, 0).is_err());
    assert!(parse_ping_response_line(r#"{"id": 0, "ok": false}"#, 0).is_err());
    assert!(parse_ping_response_line("VERIFIED [lean4-native, mode=strict] ...", 0).is_err());

    // Valid verify response (compatible mode with certified omega)
    let ok_line = r#"{"id": 3, "ok": true, "mode": "compatible", "decls": 23, "thms": 4, "defs": 15, "inds": 4, "axioms": 0, "certified": 3, "transitive_axioms": ["Taut.CertifiedOmega"], "elapsed_ms": 2}"#;
    let res = parse_verify_response_line(ok_line, 3, ALLOWED_TAUT_LEAN_AXIOMS, false)
        .expect("valid verify response");
    assert_eq!(res.mode, "compatible");
    assert_eq!(res.decls, 23);
    assert_eq!(res.thms, 4);
    assert_eq!(res.defs, 15);
    assert_eq!(res.inds, 4);
    assert_eq!(res.certified, 3);
    assert_eq!(res.transitive_axioms, vec!["Taut.CertifiedOmega"]);
    assert_eq!(res.elapsed_ms, Some(2));

    // id mismatch -> Protocol error (fail-closed)
    assert!(matches!(
        parse_verify_response_line(ok_line, 4, ALLOWED_TAUT_LEAN_AXIOMS, false),
        Err(WorkerResponseError::Protocol(m)) if m.contains("id mismatch")
    ));

    // ok: false -> Rejected error (fail-closed)
    let fail_line = r#"{"id": 3, "ok": false, "error": "[FrontTacticError] omega failed", "elapsed_ms": 0}"#;
    assert!(matches!(
        parse_verify_response_line(fail_line, 3, ALLOWED_TAUT_LEAN_AXIOMS, false),
        Err(WorkerResponseError::Rejected(m)) if m.contains("FrontTacticError")
    ));

    // Disallowed transitive axiom -> Rejected error (fail-closed)
    let evil_ax = r#"{"id": 3, "ok": true, "mode": "compatible", "decls": 2, "thms": 1, "transitive_axioms": ["Evil.ForgedAxiom"]}"#;
    assert!(matches!(
        parse_verify_response_line(evil_ax, 3, ALLOWED_TAUT_LEAN_AXIOMS, false),
        Err(WorkerResponseError::Rejected(m)) if m.contains("Evil.ForgedAxiom")
    ));

    // Strict zero-axiom mode MUST reject `mode=compatible` and any axiom
    assert!(matches!(
        parse_verify_response_line(ok_line, 3, &[], true),
        Err(WorkerResponseError::Rejected(_))
    ));
    let zero_ok = r#"{"id": 5, "ok": true, "mode": "strict-zero-axiom", "decls": 1, "thms": 1, "transitive_axioms": [], "elapsed_ms": 0}"#;
    assert!(parse_verify_response_line(zero_ok, 5, &[], true).is_ok());

    // Malformed / truncated / missing required fields -> Protocol error (fail-closed)
    assert!(matches!(
        parse_verify_response_line("{truncated", 3, ALLOWED_TAUT_LEAN_AXIOMS, false),
        Err(WorkerResponseError::Protocol(_))
    ));
    assert!(matches!(
        parse_verify_response_line(
            r#"{"id": 3, "ok": true, "mode": "strict", "decls": 1}"#,
            3,
            ALLOWED_TAUT_LEAN_AXIOMS,
            false
        ),
        Err(WorkerResponseError::Protocol(_))
    ));
    // Contradictory ok: true + error -> Protocol error (fail-closed)
    assert!(matches!(
        parse_verify_response_line(
            r#"{"id": 3, "ok": true, "error": "boom", "mode": "strict", "decls": 1, "thms": 1, "transitive_axioms": []}"#,
            3,
            ALLOWED_TAUT_LEAN_AXIOMS,
            false
        ),
        Err(WorkerResponseError::Protocol(_))
    ));
}

#[cfg(not(target_arch = "wasm32"))]
fn worker_test_lock() -> std::sync::MutexGuard<'static, ()> {
    static LOCK: std::sync::OnceLock<std::sync::Mutex<()>> = std::sync::OnceLock::new();
    LOCK.get_or_init(|| std::sync::Mutex::new(()))
        .lock()
        .unwrap_or_else(|e| e.into_inner())
}

#[cfg(unix)]
mod unix_mock_tests {
    use super::*;
    use std::fs;
    use std::os::unix::fs::PermissionsExt;
    use std::path::{Path, PathBuf};
    use std::sync::atomic::{AtomicU64, Ordering};

    static TEST_TMP_SEQ: AtomicU64 = AtomicU64::new(1);

    fn make_tmp(tag: &str) -> PathBuf {
        let seq = TEST_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "taut_lean_worker_test_{}_{}_{}",
            tag,
            std::process::id(),
            seq
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        dir
    }

    fn write_sh(dir: &Path, name: &str, script: &str) -> PathBuf {
        let p = dir.join(name);
        fs::write(&p, format!("#!/bin/sh\n{}\n", script)).expect("write mock sh");
        let mut perms = fs::metadata(&p).unwrap().permissions();
        perms.set_mode(0o755);
        fs::set_permissions(&p, perms).unwrap();
        p
    }

    #[test]
    fn mock_worker_reuses_single_process_and_respects_disable_toggle() {
        let _lock = worker_test_lock();
        shutdown_taut_lean_worker();
        native::clear_unsupported_cache_for_test();

        let tmp = make_tmp("reuse");
        let spawn_log = tmp.join("spawns.log");
        let oneshot_log = tmp.join("oneshot.log");
        let lean_file = tmp.join("Spec.lean");
        fs::write(&lean_file, "theorem t : 1 = 1 := rfl\n").unwrap();

        let mock_bin = write_sh(
            &tmp,
            "mock_taut_lean_worker",
            &format!(
                r#"if [ "$1" = "worker" ]; then
  echo "spawn" >> "{spawn_log}"
  while IFS= read -r line; do
id=$(printf '%s\n' "$line" | sed -n 's/.*"id":\([0-9][0-9]*\).*/\1/p')
case "$line" in
  *'"cmd":"ping"'*)
    printf '{{"id":%s,"ok":true,"pong":true}}\n' "$id"
    ;;
  *'"cmd":"shutdown"'*)
    printf '{{"id":%s,"ok":true,"shutdown":true}}\n' "$id"
    exit 0
    ;;
  *)
    printf '{{"id":%s,"ok":true,"mode":"compatible","decls":4,"thms":1,"defs":2,"inds":1,"axioms":0,"certified":1,"transitive_axioms":["Taut.CertifiedOmega"],"elapsed_ms":1}}\n' "$id"
    ;;
esac
  done
  exit 0
fi
echo "oneshot" >> "{oneshot_log}"
echo "VERIFIED [lean4-native, mode=compatible] decls=4 thms=1 defs=2 inds=1 axioms=0 certified=1 transitive_axioms=['Taut.CertifiedOmega']"
exit 0"#,
                spawn_log = spawn_log.display(),
                oneshot_log = oneshot_log.display()
            ),
        );

        // 5 consecutive verifications MUST reuse a single spawned worker process!
        for _ in 0..5 {
            let res = native::verify_file_direct_worker_for_test(&mock_bin, &lean_file, &[], false)
                .expect("mock worker verify");
            assert_eq!(res.thms, 1);
            assert_eq!(res.transitive_axioms, vec!["Taut.CertifiedOmega"]);
        }
        let spawns = fs::read_to_string(&spawn_log).expect("spawn log");
        assert_eq!(
            spawns.lines().count(),
            1,
            "5 requests must share exactly 1 persistent worker spawn, got:\n{}",
            spawns
        );
        assert!(!oneshot_log.exists(), "worker path must not invoke one-shot");

        // Explicit `--no-lean-worker` bypass MUST run one-shot `verify-file`!
        let res_oneshot = native::verify_file_with_disabled_flag_for_test(
            &mock_bin, &lean_file, &[], false, true,
        )
        .expect("oneshot bypass");
        assert_eq!(res_oneshot.thms, 1);
        let oneshots = fs::read_to_string(&oneshot_log).expect("oneshot log");
        assert_eq!(oneshots.lines().count(), 1);

        shutdown_taut_lean_worker();
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn mock_worker_fail_closed_on_id_mismatch_ok_false_and_bad_axioms() {
        let _lock = worker_test_lock();
        shutdown_taut_lean_worker();
        native::clear_unsupported_cache_for_test();

        let tmp = make_tmp("rejects");
        let lean_file = tmp.join("Spec.lean");
        fs::write(&lean_file, "theorem t : 1 = 1 := rfl\n").unwrap();

        // 1. `id` mismatch MUST fail closed immediately
        let bad_id_bin = write_sh(
            &tmp,
            "mock_bad_id",
            r#"if [ "$1" = "worker" ]; then
  while IFS= read -r line; do
case "$line" in
  *'"cmd":"ping"'*) printf '{"id":0,"ok":true,"pong":true}\n' ;;
  *'"cmd":"shutdown"'*) exit 0 ;;
  *) printf '{"id":999,"ok":true,"mode":"strict","decls":1,"thms":1,"transitive_axioms":[]}\n' ;;
esac
  done
fi"#,
        );
        let err_id = native::verify_file_direct_worker_for_test(&bad_id_bin, &lean_file, &[], false)
            .expect_err("id mismatch must fail closed");
        assert!(err_id.contains("id mismatch"), "unexpected error: {}", err_id);

        // 2. `ok: false` MUST fail closed and keep worker healthy for subsequent requests
        let ok_false_bin = write_sh(
            &tmp,
            "mock_ok_false",
            r#"if [ "$1" = "worker" ]; then
  while IFS= read -r line; do
id=$(printf '%s\n' "$line" | sed -n 's/.*"id":\([0-9][0-9]*\).*/\1/p')
case "$line" in
  *'"cmd":"ping"'*) printf '{"id":0,"ok":true,"pong":true}\n' ;;
  *'"cmd":"shutdown"'*) exit 0 ;;
  *bad_goal*) printf '{"id":%s,"ok":false,"error":"[FrontTacticError] goal is falsifiable"}\n' "$id" ;;
  *) printf '{"id":%s,"ok":true,"mode":"strict-zero-axiom","decls":1,"thms":1,"transitive_axioms":[]}\n' "$id" ;;
esac
  done
fi"#,
        );
        let err_rej = native::verify_source_direct_worker_for_test(
            &ok_false_bin,
            "theorem bad_goal : 1 = 2 := by omega\n",
            &[],
            false,
        )
        .expect_err("ok:false must fail closed");
        assert!(err_rej.contains("FrontTacticError"), "unexpected err: {}", err_rej);
        let ok_after = native::verify_source_direct_worker_for_test(
            &ok_false_bin,
            "theorem good_goal : 1 = 1 := rfl\n",
            &[],
            true,
        )
        .expect("worker must remain usable after clean ok:false rejection");
        assert_eq!(ok_after.thms, 1);

        // 3. Disallowed `transitive_axioms` MUST fail closed
        let evil_ax_bin = write_sh(
            &tmp,
            "mock_evil_ax",
            r#"if [ "$1" = "worker" ]; then
  while IFS= read -r line; do
id=$(printf '%s\n' "$line" | sed -n 's/.*"id":\([0-9][0-9]*\).*/\1/p')
case "$line" in
  *'"cmd":"ping"'*) printf '{"id":0,"ok":true,"pong":true}\n' ;;
  *'"cmd":"shutdown"'*) exit 0 ;;
  *) printf '{"id":%s,"ok":true,"mode":"compatible","decls":1,"thms":1,"transitive_axioms":["Sneaky.CustomAxiom"]}\n' "$id" ;;
esac
  done
fi"#,
        );
        let err_ax = native::verify_file_direct_worker_for_test(&evil_ax_bin, &lean_file, &[], false)
            .expect_err("disallowed axiom must fail closed");
        assert!(
            err_ax.contains("Sneaky.CustomAxiom"),
            "unexpected axiom error: {}",
            err_ax
        );

        shutdown_taut_lean_worker();
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn mock_worker_crash_recovery_respawns_once_and_double_crash_fails_closed() {
        let _lock = worker_test_lock();
        shutdown_taut_lean_worker();
        native::clear_unsupported_cache_for_test();

        let tmp = make_tmp("crash");
        let marker = tmp.join("crashed_once");
        let spawns = tmp.join("spawns.log");
        let lean_file = tmp.join("Spec.lean");
        fs::write(&lean_file, "theorem t : 1 = 1 := rfl\n").unwrap();

        // Crashes on the FIRST verify request after ping; succeeds on respawned worker!
        let crash_once_bin = write_sh(
            &tmp,
            "mock_crash_once",
            &format!(
                r#"if [ "$1" = "worker" ]; then
  echo "spawn" >> "{spawns}"
  while IFS= read -r line; do
id=$(printf '%s\n' "$line" | sed -n 's/.*"id":\([0-9][0-9]*\).*/\1/p')
case "$line" in
  *'"cmd":"ping"'*) printf '{{"id":0,"ok":true,"pong":true}}\n' ;;
  *'"cmd":"shutdown"'*) exit 0 ;;
  *)
    if [ ! -f "{marker}" ]; then
      touch "{marker}"
      exit 137
    fi
    printf '{{"id":%s,"ok":true,"mode":"strict-zero-axiom","decls":1,"thms":1,"transitive_axioms":[]}}\n' "$id"
    ;;
esac
  done
fi"#,
                spawns = spawns.display(),
                marker = marker.display()
            ),
        );
        let recovered =
            native::verify_file_direct_worker_for_test(&crash_once_bin, &lean_file, &[], true)
                .expect("single mid-request crash must respawn once and succeed");
        assert_eq!(recovered.thms, 1);
        assert_eq!(
            fs::read_to_string(&spawns).unwrap().lines().count(),
            2,
            "must have spawned original + 1 respawn"
        );

        // Always crashes after ping -> retry ALSO crashes -> MUST fail closed!
        let always_crash_bin = write_sh(
            &tmp,
            "mock_always_crash",
            r#"if [ "$1" = "worker" ]; then
  while IFS= read -r line; do
case "$line" in
  *'"cmd":"ping"'*) printf '{"id":0,"ok":true,"pong":true}\n' ;;
  *) exit 137 ;;
esac
  done
fi"#,
        );
        let err_crash = native::verify_file_direct_worker_for_test(
            &always_crash_bin,
            &lean_file,
            &[],
            false,
        )
        .expect_err("repeated worker crash must fail closed");
        assert!(
            err_crash.contains("respawn retry") || err_crash.contains("EOF"),
            "unexpected double-crash error: {}",
            err_crash
        );

        // Legacy binary without `worker` subcommand that closes stdin and exits immediately
        // without reading stdin -> must handle `BrokenPipe` cleanly and fall back to `verify-file`!
        let legacy_bin = write_sh(
            &tmp,
            "mock_legacy_no_worker",
            r#"if [ "$1" = "worker" ]; then
  exec <&-
  echo "unknown subcommand: worker" >&2
  exit 2
fi
echo "VERIFIED [lean4-native, mode=strict-zero-axiom] decls=2 thms=1 defs=1 inds=0 axioms=0 certified=0 transitive_axioms=[]"
exit 0"#,
        );
        let fallback_ok =
            native::verify_file_direct_worker_for_test(&legacy_bin, &lean_file, &[], true)
                .expect("legacy binary without worker must fall back cleanly to verify-file");
        assert_eq!(fallback_ok.thms, 1);

        shutdown_taut_lean_worker();
        let _ = fs::remove_dir_all(&tmp);
    }
}

#[cfg(not(target_arch = "wasm32"))]
#[test]
fn live_taut_lean_worker_cross_request_isolation_and_warm_batch_latency() {
    let Some(bin) = super::super::taut_lean::find_taut_lean_bin() else {
        eprintln!("skipping live taut-lean worker test: `taut-lean` not found");
        return;
    };
    let _lock = worker_test_lock();
    shutdown_taut_lean_worker();
    native::clear_unsupported_cache_for_test();

    // 1. Cross-request isolation:
    // Req 1a fails with `axiom evil : False`
    let err_evil = native::verify_source_direct_worker_for_test(
        &bin,
        "axiom evil : False\ntheorem cheat : False := evil\n",
        &[],
        false,
    )
    .expect_err("axiom evil must be rejected");
    assert!(
        err_evil.contains("evil") || err_evil.contains("Axiom"),
        "unexpected evil axiom error: {}",
        err_evil
    );

    // Req 1b defines `theorem leaked_thm : 1 = 1 := rfl`
    let ok_leak = native::verify_source_direct_worker_for_test(
        &bin,
        "theorem leaked_thm : 1 = 1 := rfl\n",
        &[],
        true,
    )
    .expect("leaked_thm defines cleanly in its own CoW snapshot");
    assert_eq!(ok_leak.thms, 1);

    // Req 2a MUST NOT see `leaked_thm` from Req 1b (isolated O(1) CoW snapshot!)
    let err_iso = native::verify_source_direct_worker_for_test(
        &bin,
        "theorem try_use_leaked : 1 = 1 := leaked_thm\n",
        &[],
        true,
    )
    .expect_err("subsequent request must NOT see leaked_thm from previous request");
    assert!(
        err_iso.contains("leaked_thm") || err_iso.contains("unknown"),
        "unexpected isolation error: {}",
        err_iso
    );

    // Req 2b verifies cleanly without seeing `evil` or `leaked_thm`
    let ok_clean = native::verify_source_direct_worker_for_test(
        &bin,
        "theorem clean_after_evil (x : Int) (h : x >= 0) : x + 1 > x := by omega\n",
        &[],
        false,
    )
    .expect("clean request after evil/leaked must verify cleanly");
    assert_eq!(ok_clean.thms, 1);

    // 2. Warm-batch latency: 8 consecutive verifications via persistent worker vs one-shot `verify-file`
    // (and official `lean` when installed).
    let samples: Vec<String> = (0..8)
        .map(|i| {
            format!(
                "theorem batch_thm_{i} (a b : Int) (h : 0 ≤ a ∧ a ≤ {lo} ∧ 0 ≤ b ∧ b ≤ 500) : a + b ≥ a ∧ a + b ≤ {hi} := by\n  omega\n",
                i = i,
                lo = 100 + i,
                hi = 600 + i,
            )
        })
        .collect();

    // Warmup 1 request on worker
    let _ = native::verify_source_direct_worker_for_test(&bin, &samples[0], &[], false)
        .expect("warmup");

    let mut worker_ms: Vec<f64> = Vec::with_capacity(samples.len());
    for s in &samples {
        let t0 = std::time::Instant::now();
        let res = native::verify_source_direct_worker_for_test(&bin, s, &[], false)
            .expect("warm worker verify");
        assert_eq!(res.thms, 1);
        worker_ms.push(t0.elapsed().as_secs_f64() * 1000.0);
    }

    let mut oneshot_ms: Vec<f64> = Vec::with_capacity(samples.len());
    for s in &samples {
        let t0 = std::time::Instant::now();
        let res = run_taut_lean_verify_source_oneshot(&bin, s, &[], false)
            .expect("oneshot verify-file");
        assert_eq!(res.thms, 1);
        oneshot_ms.push(t0.elapsed().as_secs_f64() * 1000.0);
    }

    let avg = |xs: &[f64]| xs.iter().sum::<f64>() / (xs.len().max(1) as f64);
    let w_avg = avg(&worker_ms);
    let o_avg = avg(&oneshot_ms);
    let w_total: f64 = worker_ms.iter().sum();
    let o_total: f64 = oneshot_ms.iter().sum();

    if super::super::worker::resolve_lean_binary_and_version(None).is_some() {
        let mut lean_oneshot_ms: Vec<f64> = Vec::with_capacity(3);
        for s in samples.iter().take(3) {
            let res = super::super::worker::check_lean4_source_oneshot(s, None, None, None)
                .expect("official lean oneshot");
            assert!(res.ok, "official lean failed: {}", res.stderr);
            lean_oneshot_ms.push(res.elapsed_ms);
        }
        let l_avg = avg(&lean_oneshot_ms);
        eprintln!(
            "[M5.2 LIVE BENCH] 8-batch: taut-lean worker avg={:.2}ms (total={:.2}ms) vs cold verify-file avg={:.2}ms (total={:.2}ms, {:.1}x faster) vs official lean oneshot avg={:.2}ms ({:.0}x faster)",
            w_avg,
            w_total,
            o_avg,
            o_total,
            o_avg / w_avg.max(0.01),
            l_avg,
            l_avg / w_avg.max(0.01),
        );
    } else {
        eprintln!(
            "[M5.2 LIVE BENCH] 8-batch: taut-lean worker avg={:.2}ms (total={:.2}ms) vs cold verify-file avg={:.2}ms (total={:.2}ms, {:.1}x faster)",
            w_avg,
            w_total,
            o_avg,
            o_total,
            o_avg / w_avg.max(0.01),
        );
    }

    shutdown_taut_lean_worker();
}

#[test]
fn solve_smt2_json_request_and_fail_closed_response_validation() {
    let req = build_smt2_request_line(
        42,
        "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (< x 0))\n(check-sat)\n",
        10_000,
    )
    .expect("serialize solve_smt2 request");
    assert!(req.ends_with('\n'));
    assert_eq!(req.trim_end().matches('\n').count(), 0);
    let parsed: serde_json::Value = serde_json::from_str(req.trim()).expect("valid JSON");
    assert_eq!(parsed["id"], 42);
    assert_eq!(parsed["cmd"], "solve_smt2");
    assert_eq!(parsed["fuel"], 10_000);

    // Certified UNSAT -> Unsat
    assert_eq!(
        parse_smt2_response_line(
            r#"{"id": 42, "ok": true, "status": "unsat", "certified": true, "cert_kind": "omega", "elapsed_ms": 0}"#,
            42
        ),
        Ok(TautLeanSmtOutcome::Unsat {
            cert_kind: "omega".to_string(),
            elapsed_ms: Some(0),
        })
    );
    // FAIL-CLOSED: `status == "unsat"` with `certified != true` or missing `cert_kind` MUST yield Unknown!
    assert!(matches!(
        parse_smt2_response_line(
            r#"{"id": 42, "ok": true, "status": "unsat", "certified": false, "cert_kind": "omega"}"#,
            42
        ),
        Ok(TautLeanSmtOutcome::Unknown(_))
    ));
    assert!(matches!(
        parse_smt2_response_line(
            r#"{"id": 42, "ok": true, "status": "unsat", "certified": true, "cert_kind": ""}"#,
            42
        ),
        Ok(TautLeanSmtOutcome::Unknown(_))
    ));
    // Model-verified SAT -> Sat
    assert_eq!(
        parse_smt2_response_line(
            r#"{"id": 42, "ok": true, "status": "sat", "certified": false, "model": {"x": "0", "b": "true"}, "elapsed_ms": 1}"#,
            42
        ),
        Ok(TautLeanSmtOutcome::Sat {
            model: BTreeMap::from([
                ("b".to_string(), "true".to_string()),
                ("x".to_string(), "0".to_string()),
            ]),
            elapsed_ms: Some(1),
        })
    );
    // Unknown
    assert_eq!(
        parse_smt2_response_line(
            r#"{"id": 42, "ok": true, "status": "unknown", "certified": false, "reason": "fuel exhausted"}"#,
            42
        ),
        Ok(TautLeanSmtOutcome::Unknown("fuel exhausted".to_string()))
    );
    // SMT-LIB2 parse error -> Unknown (worker still supports solve_smt2!)
    assert!(matches!(
        parse_smt2_response_line(
            r#"{"id": 42, "ok": false, "error": "SMT-LIB2 parse error: unexpected token"}"#,
            42
        ),
        Ok(TautLeanSmtOutcome::Unknown(m)) if m.contains("SMT-LIB2 parse error")
    ));
    // Older pre-M5.3b binary error (`missing source`) -> UnsupportedCmd!
    assert!(matches!(
        parse_smt2_response_line(
            r#"{"id": 42, "ok": false, "error": "request must specify `path` or `source`"}"#,
            42
        ),
        Err(Smt2ResponseError::UnsupportedCmd(_))
    ));
    // `id` mismatch / malformed JSON -> Protocol error!
    assert!(matches!(
        parse_smt2_response_line(
            r#"{"id": 99, "ok": true, "status": "unsat", "certified": true, "cert_kind": "omega"}"#,
            42
        ),
        Err(Smt2ResponseError::Protocol(_))
    ));
    assert!(matches!(
        parse_smt2_response_line("{broken", 42),
        Err(Smt2ResponseError::Protocol(_))
    ));
}

#[cfg(unix)]
#[test]
fn mock_old_taut_lean_caches_smt2_unsupported_without_repeated_pings() {
    use std::os::unix::fs::PermissionsExt;

    let _lock = worker_test_lock();
    shutdown_taut_lean_worker();
    native::clear_unsupported_cache_for_test();

    let tmp = std::env::temp_dir().join(format!("taut_m53c_old_bin_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    let req_log = tmp.join("smt2_reqs.log");
    let mock = tmp.join("old_taut_lean");
    std::fs::write(
        &mock,
        format!(
            "#!/bin/sh\nif [ \"$1\" = \"worker\" ]; then\n  while IFS= read -r line; do\n    id=$(printf '%s\\n' \"$line\" | sed -n 's/.*\"id\":\\([0-9][0-9]*\\).*/\\1/p')\n    case \"$line\" in\n      *'\"cmd\":\"ping\"'*) printf '{{\"id\":%s,\"ok\":true,\"pong\":true}}\\n' \"$id\" ;;\n      *'\"cmd\":\"shutdown\"'*) exit 0 ;;\n      *) echo \"req\" >> \"{log}\"; printf '{{\"id\":%s,\"ok\":false,\"error\":\"missing `source` in inline request\"}}\\n' \"$id\" ;;\n    esac\n  done\nfi\n",
            log = req_log.display()
        ),
    )
    .unwrap();
    let mut perms = std::fs::metadata(&mock).unwrap().permissions();
    perms.set_mode(0o755);
    std::fs::set_permissions(&mock, perms).unwrap();

    let smt2 = "(set-logic QF_LIA)(declare-const x Int)(assert (< x 0))(assert (>= x 0))(check-sat)";
    // Call 5 times; only the 1st call should touch the old binary, calls 2..5 hit the cache!
    for _ in 0..5 {
        assert!(matches!(
            native::solve_smt2_direct_worker_for_test(&mock, smt2, None),
            TautLeanSmtOutcome::Unavailable(_)
        ));
    }
    assert!(is_taut_lean_smt2_unsupported(&mock));
    let count = std::fs::read_to_string(&req_log).unwrap().lines().count();
    assert_eq!(count, 1, "old binary must only be probed once, got {} calls", count);

    shutdown_taut_lean_worker();
    let _ = std::fs::remove_dir_all(&tmp);
}

#[cfg(not(target_arch = "wasm32"))]
#[test]
fn live_taut_lean_worker_solve_smt2_lia_bv_and_sat() {
    let Some(bin) = super::super::taut_lean::find_taut_lean_bin() else {
        return;
    };
    let _lock = worker_test_lock();
    shutdown_taut_lean_worker();
    native::clear_unsupported_cache_for_test();

    let unsat_lia = "(set-logic QF_LIA)(declare-const x Int)(assert (>= x 0))(assert (< x 0))(check-sat)";
    let res_lia = native::solve_smt2_direct_worker_for_test(&bin, unsat_lia, None);
    if matches!(res_lia, TautLeanSmtOutcome::Unavailable(_)) {
        eprintln!("skipping live solve_smt2 test: installed taut-lean predates M5.3b");
        return;
    }
    assert!(
        matches!(res_lia, TautLeanSmtOutcome::Unsat { ref cert_kind, .. } if !cert_kind.is_empty()),
        "expected certified LIA Unsat, got {:?}",
        res_lia
    );

    let unsat_bv = "(set-logic QF_BV)(declare-const a (_ BitVec 64))(assert (not (= (bvand a #x00000000000000ff) (bvand (bvand a #x00000000000000ff) #x00000000000000ff))))(check-sat)";
    let res_bv = native::solve_smt2_direct_worker_for_test(&bin, unsat_bv, None);
    assert!(
        matches!(res_bv, TautLeanSmtOutcome::Unsat { ref cert_kind, .. } if !cert_kind.is_empty()),
        "expected certified BV Unsat, got {:?}",
        res_bv
    );

    let sat_lia = "(set-logic QF_LIA)(declare-const x Int)(assert (>= x 7))(check-sat)";
    let res_sat = native::solve_smt2_direct_worker_for_test(&bin, sat_lia, None);
    assert!(
        matches!(res_sat, TautLeanSmtOutcome::Sat { ref model, .. } if model.get("x").and_then(|s| s.parse::<i64>().ok()).is_some_and(|v| v >= 7)),
        "expected model-verified Sat with x >= 7, got {:?}",
        res_sat
    );

    shutdown_taut_lean_worker();
}
