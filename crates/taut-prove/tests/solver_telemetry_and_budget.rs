//! Phase 4.3 A0 Integration Tests:
//! Structured SMT routing telemetry aggregation, percentile/fallback-rate math,
//! worker timing backwards-compatibility, and adaptive `AutoBudgetTracker` circuit breakers.

use std::collections::BTreeMap;
use taut_prove::smt::budget::{
    AutoBudgetConfig, AutoBudgetTracker, DEFAULT_AUTO_COOLDOWN_QUERIES,
    DEFAULT_AUTO_MAX_FALLBACK_MS, DEFAULT_AUTO_MAX_FALLBACK_RATE_PCT, DEFAULT_AUTO_MAX_MEAN_US,
    DEFAULT_AUTO_SPEC_BUDGET_MS, MAX_AUTO_COOLDOWN_QUERIES,
};
use taut_prove::smt::telemetry::{
    ScriptMetrics, SmtTelemetryRecord, classify_outcome, is_telemetry_enabled, percentile_us,
    split_taut_lean_timing, summarize_records,
};
use taut_prove::smt::{SmtEngineMode, SmtEngineStats, SmtOutcome};

fn make_record(
    id: u64,
    engine: &str,
    prefilter_reason: &str,
    logic: &str,
    kind: &str,
    speculative: bool,
    encode_us: u64,
    ipc_wait_us: u64,
    tl_solve_us: u64,
    tl_cert_us: u64,
    z3_solve_us: u64,
    outcome: &str,
    fallback_reason: Option<&str>,
) -> SmtTelemetryRecord {
    SmtTelemetryRecord {
        obligation_id: id,
        kind: kind.to_string(),
        speculative,
        fetch_model: false,
        logic: logic.to_string(),
        script_bytes: 512,
        decls: 6,
        asserts: 8,
        branches: 2,
        engine_selected: engine.to_string(),
        prefilter_reason: prefilter_reason.to_string(),
        ipc_wait_us,
        encode_us,
        taut_lean_solve_us: tl_solve_us,
        taut_lean_cert_us: tl_cert_us,
        z3_solve_us,
        total_us: encode_us + ipc_wait_us + tl_solve_us + tl_cert_us + z3_solve_us,
        outcome: outcome.to_string(),
        cert_kind: (outcome == "unsat_certified").then(|| "omega".to_string()),
        fallback_reason: fallback_reason.map(str::to_string),
        fuel: if engine == "z3" { None } else { Some(1000) },
    }
}

#[test]
fn telemetry_is_disabled_by_default_without_env_vars() {
    if std::env::var_os("TAUT_SMT_TELEMETRY").is_none()
        && std::env::var_os("TAUT_SMT_TELEMETRY_SUMMARY").is_none()
    {
        assert!(
            !is_telemetry_enabled(),
            "telemetry must stay zero-overhead disabled when env vars are unset"
        );
    }
}

#[test]
fn telemetry_summary_aggregates_percentiles_engines_reasons_and_fallback_causes() {
    let mut records = Vec::new();
    // 16 fast certified taut-lean QF_LIA hits (100us..1600us)
    for i in 1..=16u64 {
        records.push(make_record(
            i,
            "taut_lean",
            "eligible_lia",
            "QF_LIA",
            "single",
            false,
            10,
            20,
            i * 100,
            15,
            0,
            "unsat_certified",
            None,
        ));
    }
    // 4 fallbacks (fallback_rate = 4 / 20 = 20.0%)
    for i in 17..=20u64 {
        records.push(make_record(
            i,
            "taut_lean_fallback_z3",
            "eligible_array",
            "QF_AUFLIA",
            "single",
            true,
            15,
            50,
            25_000,
            0,
            1_200,
            if i % 2 == 0 {
                "fallback_unsat"
            } else {
                "fallback_sat"
            },
            Some("LIA theory solver budget exhausted"),
        ));
    }
    // 5 direct Z3 queries skipped by prefilter / budget
    for i in 21..=25u64 {
        records.push(make_record(
            i,
            "z3",
            if i <= 23 {
                "speculative_weakened_forall"
            } else {
                "budget_exceeded"
            },
            "ALL",
            "single",
            true,
            20,
            30,
            0,
            0,
            3_000,
            "sat",
            None,
        ));
    }

    let summary = summarize_records(&records);
    assert_eq!(summary.total_obligations, 25);
    assert_eq!(summary.tl_direct_hits, 16);
    assert_eq!(summary.tl_certified_unsat, 16);
    assert_eq!(summary.tl_fallbacks, 4);
    assert_eq!(summary.z3_direct, 5);
    assert!((summary.fallback_rate_pct - 20.0).abs() < 1e-6);

    let tl_bucket = &summary.by_engine["taut_lean"];
    assert_eq!(tl_bucket.count, 16);
    assert_eq!(tl_bucket.taut_lean_cert_us, 16 * 15);
    assert_eq!(tl_bucket.z3_solve_us, 0);

    let fb_bucket = &summary.by_engine["taut_lean_fallback_z3"];
    assert_eq!(fb_bucket.count, 4);
    assert_eq!(fb_bucket.taut_lean_solve_us, 4 * 25_000);
    assert_eq!(fb_bucket.z3_solve_us, 4 * 1_200);

    assert_eq!(summary.by_fallback_cause.len(), 1);
    assert_eq!(summary.by_fallback_cause[0].count, 4);
    assert_eq!(
        summary.by_fallback_cause[0].cause,
        "LIA theory solver budget exhausted"
    );

    // JSON round-trip of telemetry record preserves every field cleanly.
    let line = serde_json::to_string(&records[0]).expect("serialize record");
    let decoded: SmtTelemetryRecord = serde_json::from_str(&line).expect("deserialize record");
    assert_eq!(decoded, records[0]);

    let report = summary.format_report();
    assert!(report.contains("obligations=25"));
    assert!(report.contains("cert_unsat=16"));
    assert!(report.contains("fallback_rate=20.0%"));
    assert!(report.contains("speculative_weakened_forall"));
    assert!(report.contains("budget_exceeded"));
}

#[test]
fn percentile_and_script_metrics_and_timing_split_are_exact() {
    assert_eq!(percentile_us(&[], 50.0), 0);
    let data = [10, 20, 30, 40, 50, 60, 70, 80, 90, 100];
    assert_eq!(percentile_us(&data, 50.0), 50);
    assert_eq!(percentile_us(&data, 95.0), 100);
    assert_eq!(percentile_us(&data, 99.0), 100);
    assert_eq!(percentile_us(&data, 10.0), 10);

    let m = ScriptMetrics::from_script(
        "(set-logic QF_AUFLIA)\n(declare-const a (Array Int Int))\n(declare-const i Int)\n(assert (or (> i 0) (= (ite (< i 4) 1 0) 1)))\n(check-sat)\n",
        Some("QF_AUFLIA"),
    );
    assert_eq!(m.logic, "QF_AUFLIA");
    assert_eq!(m.decls, 2);
    assert_eq!(m.asserts, 1);
    assert_eq!(m.branches, 2);

    // Legacy worker with elapsed_ms=0 (sub-ms) vs elapsed_ms=4 vs future solve_us/cert_us JSON.
    assert_eq!(split_taut_lean_timing(420, Some(0), None, None), (0, 420, 0));
    assert_eq!(
        split_taut_lean_timing(4_550, Some(4), None, None),
        (550, 4_000, 0)
    );
    assert_eq!(
        split_taut_lean_timing(1_500, Some(1), Some(900), Some(200)),
        (400, 900, 200)
    );

    assert_eq!(
        classify_outcome("taut_lean", &SmtOutcome::Proved),
        "unsat_certified"
    );
    assert_eq!(
        classify_outcome("taut_lean_fallback_z3", &SmtOutcome::Proved),
        "fallback_unsat"
    );
    assert_eq!(
        classify_outcome("z3", &SmtOutcome::Counterexample(BTreeMap::new())),
        "sat"
    );
}

#[test]
fn auto_budget_defaults_and_circuit_breaker_accounting_stay_bounded() {
    let def = AutoBudgetConfig::default();
    assert_eq!(def.max_wasted_fallback_us, DEFAULT_AUTO_MAX_FALLBACK_MS * 1_000);
    assert_eq!(def.max_spec_total_us, DEFAULT_AUTO_SPEC_BUDGET_MS * 1_000);
    assert_eq!(def.max_fallback_rate_pct, DEFAULT_AUTO_MAX_FALLBACK_RATE_PCT);
    assert_eq!(def.max_rolling_mean_us, DEFAULT_AUTO_MAX_MEAN_US);
    assert_eq!(def.cooldown_queries, DEFAULT_AUTO_COOLDOWN_QUERIES);

    // Verify speculative cumulative cap halts speculative probes while mandatory keeps certifying.
    let cfg = AutoBudgetConfig {
        max_wasted_fallback_us: 100_000,
        max_spec_total_us: 20_000,
        max_fallback_rate_pct: 50,
        max_rolling_mean_us: 50_000,
        slow_spike_us: 250_000,
        window_size: 16,
        min_window_samples: 8,
        cooldown_queries: 4,
    };
    let mut tracker = AutoBudgetTracker::new(cfg);
    for _ in 0..20 {
        assert!(tracker.allow_taut_lean(true).is_ok());
        tracker.record_outcome(true, 1_000, false);
    }
    assert_eq!(tracker.allow_taut_lean(true), Err("budget_exceeded"));
    assert!(
        tracker.allow_taut_lean(false).is_ok(),
        "mandatory proofs must stay allowed after speculative cumulative budget is reached"
    );
    let snap = tracker.snapshot();
    assert_eq!(snap.spec_total_us, 20_000);
    assert_eq!(snap.wasted_fallback_us, 0);
    assert_eq!(snap.budget_skips, 1);

    // Verify exponential cooldown caps cleanly at MAX_AUTO_COOLDOWN_QUERIES.
    let mut backoff = AutoBudgetTracker::new(AutoBudgetConfig {
        max_wasted_fallback_us: 0,
        max_spec_total_us: 0,
        max_fallback_rate_pct: 0,
        max_rolling_mean_us: 0,
        slow_spike_us: 1_000,
        window_size: 4,
        min_window_samples: 4,
        cooldown_queries: 128,
    });
    assert!(backoff.allow_taut_lean(true).is_ok());
    backoff.record_outcome(true, 5_000, true);
    for _ in 0..128 {
        assert_eq!(backoff.allow_taut_lean(true), Err("budget_exceeded"));
    }
    assert!(backoff.allow_taut_lean(true).is_ok());
    backoff.record_outcome(true, 5_000, true);
    for _ in 0..MAX_AUTO_COOLDOWN_QUERIES {
        assert_eq!(backoff.allow_taut_lean(true), Err("budget_exceeded"));
    }
    assert!(backoff.allow_taut_lean(true).is_ok());
}

#[test]
fn engine_mode_parsing_and_stats_delta_remain_backwards_compatible() {
    assert_eq!(SmtEngineMode::parse_env_value("z3"), SmtEngineMode::Z3);
    assert_eq!(
        SmtEngineMode::parse_env_value("taut-lean"),
        SmtEngineMode::TautLean
    );
    assert_eq!(SmtEngineMode::parse_env_value("both"), SmtEngineMode::Both);
    assert_eq!(SmtEngineMode::parse_env_value("auto"), SmtEngineMode::Auto);

    let before = SmtEngineStats {
        taut_lean_proved: 10,
        taut_lean_sat: 5,
        taut_lean_unknown_fallback: 1,
        taut_lean_prefilter_skipped: 20,
        taut_lean_unavailable: 0,
        z3_calls: 30,
        dual_oracle_checked: 0,
        dual_oracle_agreements: 0,
    };
    let after = SmtEngineStats {
        taut_lean_proved: 30,
        taut_lean_sat: 15,
        taut_lean_unknown_fallback: 2,
        taut_lean_prefilter_skipped: 50,
        taut_lean_unavailable: 0,
        z3_calls: 60,
        dual_oracle_checked: 0,
        dual_oracle_agreements: 0,
    };
    let delta = after.delta_since(before);
    assert_eq!(delta.taut_lean_proved, 20);
    assert_eq!(delta.taut_lean_sat, 10);
    assert_eq!(delta.taut_lean_hits(), 30);
    assert_eq!(delta.z3_calls, 30);
    assert!((delta.z3_elimination_pct() - 50.0).abs() < 1e-6);
}
