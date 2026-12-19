//! Per-Obligation Structured SMT Routing Telemetry (`TAUT_SMT_TELEMETRY`, `TAUT_SMT_TELEMETRY_SUMMARY`).
//!
//! Zero-overhead when neither environment variable is set (single `OnceLock` check).
//! When enabled, emits per-obligation JSONL telemetry records and/or computes an aggregate
//! P50/P95/P99 latency and fallback-rate breakdown across `taut_lean`, `z3`, and
//! `taut_lean_fallback_z3` at process exit (or via [`summarize_records`]).

use super::SmtOutcome;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicU64, Ordering};

#[cfg(not(target_arch = "wasm32"))]
use std::fs::{File, OpenOptions};
#[cfg(not(target_arch = "wasm32"))]
use std::io::{BufWriter, Write};
#[cfg(not(target_arch = "wasm32"))]
use std::path::PathBuf;
#[cfg(not(target_arch = "wasm32"))]
use std::sync::atomic::AtomicBool;
#[cfg(not(target_arch = "wasm32"))]
use std::sync::{Mutex, Once, OnceLock};
#[cfg(not(target_arch = "wasm32"))]
use std::time::Instant;

/// Optional high-resolution timer that performs ZERO syscalls when telemetry is disabled.
#[cfg(not(target_arch = "wasm32"))]
pub(super) type MaybeInstant = Option<Instant>;
#[cfg(target_arch = "wasm32")]
pub(super) type MaybeInstant = ();

#[inline]
pub(super) fn start_timer_if_enabled() -> MaybeInstant {
    #[cfg(not(target_arch = "wasm32"))]
    {
        if is_telemetry_enabled() {
            Some(Instant::now())
        } else {
            None
        }
    }
    #[cfg(target_arch = "wasm32")]
    {}
}

#[inline]
pub(super) fn elapsed_us(t: MaybeInstant) -> u64 {
    #[cfg(not(target_arch = "wasm32"))]
    {
        t.map(|i| i.elapsed().as_micros() as u64).unwrap_or(0)
    }
    #[cfg(target_arch = "wasm32")]
    {
        let _ = t;
        0
    }
}

/// Structured per-obligation telemetry record serialized to `TAUT_SMT_TELEMETRY=<path.jsonl>`.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct SmtTelemetryRecord {
    pub obligation_id: u64,
    pub kind: String,
    pub speculative: bool,
    pub fetch_model: bool,
    pub logic: String,
    pub script_bytes: usize,
    pub decls: usize,
    pub asserts: usize,
    pub branches: usize,
    pub engine_selected: String,
    pub prefilter_reason: String,
    pub ipc_wait_us: u64,
    pub encode_us: u64,
    pub taut_lean_solve_us: u64,
    pub taut_lean_cert_us: u64,
    pub z3_solve_us: u64,
    pub total_us: u64,
    pub outcome: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cert_kind: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fallback_reason: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fuel: Option<u32>,
}

/// Compact script size/logic metrics collected ONLY when telemetry is active.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScriptMetrics {
    pub logic: String,
    pub script_bytes: usize,
    pub decls: usize,
    pub asserts: usize,
    pub branches: usize,
}

impl ScriptMetrics {
    pub fn from_script(script: &str, extracted_logic: Option<&str>) -> Self {
        let logic = extracted_logic.unwrap_or("unknown").to_string();
        let decls = script.matches("(declare-").count();
        let asserts = script.matches("(assert ").count();
        let branches = script.matches("(ite ").count() + script.matches("(or ").count();
        Self {
            logic,
            script_bytes: script.len(),
            decls,
            asserts,
            branches,
        }
    }
}

/// Execution context tag for structured telemetry records.
#[derive(Debug, Clone, Copy)]
pub(super) struct TelemetryQueryCtx {
    pub kind: &'static str,
    pub speculative: bool,
    pub fetch_model: bool,
    pub encode_us: u64,
}

impl TelemetryQueryCtx {
    pub const fn new(
        kind: &'static str,
        speculative: bool,
        fetch_model: bool,
        encode_us: u64,
    ) -> Self {
        Self {
            kind,
            speculative,
            fetch_model,
            encode_us,
        }
    }
}

static NEXT_OBLIGATION_ID: AtomicU64 = AtomicU64::new(1);

pub(super) fn next_obligation_id() -> u64 {
    NEXT_OBLIGATION_ID.fetch_add(1, Ordering::Relaxed)
}

/// Splits total `taut-lean worker` roundtrip latency (`roundtrip_us`) into
/// `(ipc_wait_us, taut_lean_solve_us, taut_lean_cert_us)`.
///
/// - When worker JSON provides microsecond sub-phase fields (`worker_solve_us` / `worker_cert_us`),
///   computes exact IPC/queue overhead `roundtrip_us - (solve_us + cert_us)`.
/// - Otherwise, when worker JSON reports positive `elapsed_ms`, splits IPC vs worker solve cleanly
///   using `worker_us = (elapsed_ms * 1000).min(roundtrip_us)`.
/// - When worker only reports `elapsed_ms == Some(0)` or `None` (sub-ms queries without µs fields),
///   attributes `roundtrip_us` to `taut_lean_solve_us` without inventing a synthetic split.
pub fn split_taut_lean_timing(
    roundtrip_us: u64,
    worker_elapsed_ms: Option<u64>,
    worker_solve_us: Option<u64>,
    worker_cert_us: Option<u64>,
) -> (u64, u64, u64) {
    if worker_solve_us.is_some() || worker_cert_us.is_some() {
        let solve = worker_solve_us.unwrap_or(0).min(roundtrip_us);
        let cert = worker_cert_us
            .unwrap_or(0)
            .min(roundtrip_us.saturating_sub(solve));
        let ipc = roundtrip_us.saturating_sub(solve.saturating_add(cert));
        return (ipc, solve, cert);
    }
    if let Some(ms) = worker_elapsed_ms
        && ms > 0
    {
        let worker_us = ms.saturating_mul(1_000).min(roundtrip_us);
        let ipc = roundtrip_us.saturating_sub(worker_us);
        return (ipc, worker_us, 0);
    }
    (0, roundtrip_us, 0)
}

/// Classifies the final telemetry `outcome` string from the engine route and `SmtOutcome`.
pub fn classify_outcome(engine_selected: &str, outcome: &SmtOutcome) -> &'static str {
    let is_fallback = engine_selected == "taut_lean_fallback_z3";
    let is_tl_direct = engine_selected == "taut_lean";
    match outcome {
        SmtOutcome::Proved => {
            if is_fallback {
                "fallback_unsat"
            } else if is_tl_direct {
                "unsat_certified"
            } else {
                "unsat"
            }
        }
        SmtOutcome::Counterexample(_) => {
            if is_fallback {
                "fallback_sat"
            } else {
                "sat"
            }
        }
        SmtOutcome::Unknown(msg) => {
            if is_fallback {
                "fallback_unknown"
            } else {
                let lower = msg.to_ascii_lowercase();
                if lower.contains("timed out") || lower.contains("timeout") {
                    "timeout"
                } else if lower.contains("error") || lower.contains("eof") || lower.contains("failed")
                {
                    "error"
                } else {
                    "unknown"
                }
            }
        }
    }
}

/// Computes nearest-rank percentile on a non-empty ascending-sorted microsecond slice.
pub fn percentile_us(sorted: &[u64], pct: f64) -> u64 {
    if sorted.is_empty() {
        return 0;
    }
    let clamped = pct.clamp(0.0, 100.0);
    let rank = ((clamped / 100.0) * (sorted.len() as f64)).ceil() as usize;
    let idx = rank.saturating_sub(1).min(sorted.len() - 1);
    sorted[idx]
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LatencyBucket {
    pub count: usize,
    pub total_us: u64,
    pub p50_us: u64,
    pub p95_us: u64,
    pub p99_us: u64,
    pub max_us: u64,
    pub encode_us: u64,
    pub ipc_wait_us: u64,
    pub taut_lean_solve_us: u64,
    pub taut_lean_cert_us: u64,
    pub z3_solve_us: u64,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ReasonBreakdown {
    pub reason: String,
    pub count: usize,
    pub fallbacks: usize,
    pub total_us: u64,
    pub p50_us: u64,
    pub p95_us: u64,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LogicBreakdown {
    pub logic: String,
    pub count: usize,
    pub tl_hits: usize,
    pub tl_fallbacks: usize,
    pub z3_direct: usize,
    pub total_us: u64,
    pub p50_us: u64,
    pub p95_us: u64,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct KindBreakdown {
    pub key: String,
    pub count: usize,
    pub tl_hits: usize,
    pub tl_fallbacks: usize,
    pub z3_direct: usize,
    pub total_us: u64,
    pub tl_us: u64,
    pub z3_us: u64,
    pub p95_us: u64,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct FallbackCauseBreakdown {
    pub cause: String,
    pub count: usize,
    pub wasted_tl_us: u64,
    pub z3_us: u64,
}

#[derive(Debug, Clone, Default, PartialEq)]
pub struct SmtTelemetrySummary {
    pub total_obligations: usize,
    pub total_us: u64,
    pub encode_us: u64,
    pub ipc_wait_us: u64,
    pub taut_lean_solve_us: u64,
    pub taut_lean_cert_us: u64,
    pub z3_solve_us: u64,
    pub tl_direct_hits: usize,
    pub tl_certified_unsat: usize,
    pub tl_fallbacks: usize,
    pub z3_direct: usize,
    pub fallback_rate_pct: f64,
    pub p50_us: u64,
    pub p95_us: u64,
    pub p99_us: u64,
    pub by_engine: BTreeMap<String, LatencyBucket>,
    pub by_prefilter_reason: Vec<ReasonBreakdown>,
    pub by_logic: Vec<LogicBreakdown>,
    pub by_kind: Vec<KindBreakdown>,
    pub by_fallback_cause: Vec<FallbackCauseBreakdown>,
    pub by_outcome: BTreeMap<String, usize>,
}

fn finish_bucket(mut totals: Vec<u64>, b: &mut LatencyBucket) {
    totals.sort_unstable();
    b.p50_us = percentile_us(&totals, 50.0);
    b.p95_us = percentile_us(&totals, 95.0);
    b.p99_us = percentile_us(&totals, 99.0);
    b.max_us = totals.last().copied().unwrap_or(0);
}

/// Computes an aggregate P50/P95/P99 & fallback-rate telemetry summary over `records`.
pub fn summarize_records(records: &[SmtTelemetryRecord]) -> SmtTelemetrySummary {
    let mut sum = SmtTelemetrySummary {
        total_obligations: records.len(),
        ..Default::default()
    };
    if records.is_empty() {
        return sum;
    }

    let mut all_us = Vec::with_capacity(records.len());
    let mut eng_acc: BTreeMap<String, (LatencyBucket, Vec<u64>)> = BTreeMap::new();
    let mut reason_acc: BTreeMap<String, (usize, usize, u64, Vec<u64>)> = BTreeMap::new();
    let mut logic_acc: BTreeMap<String, (usize, usize, usize, usize, u64, Vec<u64>)> =
        BTreeMap::new();
    let mut kind_acc: BTreeMap<String, (usize, usize, usize, usize, u64, u64, u64, Vec<u64>)> =
        BTreeMap::new();
    let mut fb_acc: BTreeMap<String, (usize, u64, u64)> = BTreeMap::new();

    for r in records {
        all_us.push(r.total_us);
        sum.total_us = sum.total_us.saturating_add(r.total_us);
        sum.encode_us = sum.encode_us.saturating_add(r.encode_us);
        sum.ipc_wait_us = sum.ipc_wait_us.saturating_add(r.ipc_wait_us);
        sum.taut_lean_solve_us = sum
            .taut_lean_solve_us
            .saturating_add(r.taut_lean_solve_us);
        sum.taut_lean_cert_us = sum.taut_lean_cert_us.saturating_add(r.taut_lean_cert_us);
        sum.z3_solve_us = sum.z3_solve_us.saturating_add(r.z3_solve_us);

        let is_tl_hit = r.engine_selected == "taut_lean";
        let is_tl_fb = r.engine_selected == "taut_lean_fallback_z3";
        let is_z3_dir = r.engine_selected == "z3";
        if is_tl_hit {
            sum.tl_direct_hits += 1;
            if r.outcome == "unsat_certified" {
                sum.tl_certified_unsat += 1;
            }
        } else if is_tl_fb {
            sum.tl_fallbacks += 1;
        } else if is_z3_dir {
            sum.z3_direct += 1;
        }

        *sum.by_outcome.entry(r.outcome.clone()).or_insert(0) += 1;

        let (eb, e_vec) = eng_acc
            .entry(r.engine_selected.clone())
            .or_insert_with(|| (LatencyBucket::default(), Vec::new()));
        eb.count += 1;
        eb.total_us = eb.total_us.saturating_add(r.total_us);
        eb.encode_us = eb.encode_us.saturating_add(r.encode_us);
        eb.ipc_wait_us = eb.ipc_wait_us.saturating_add(r.ipc_wait_us);
        eb.taut_lean_solve_us = eb.taut_lean_solve_us.saturating_add(r.taut_lean_solve_us);
        eb.taut_lean_cert_us = eb.taut_lean_cert_us.saturating_add(r.taut_lean_cert_us);
        eb.z3_solve_us = eb.z3_solve_us.saturating_add(r.z3_solve_us);
        e_vec.push(r.total_us);

        let ra = reason_acc
            .entry(r.prefilter_reason.clone())
            .or_insert_with(|| (0, 0, 0, Vec::new()));
        ra.0 += 1;
        if is_tl_fb {
            ra.1 += 1;
        }
        ra.2 = ra.2.saturating_add(r.total_us);
        ra.3.push(r.total_us);

        let la = logic_acc
            .entry(r.logic.clone())
            .or_insert_with(|| (0, 0, 0, 0, 0, Vec::new()));
        la.0 += 1;
        if is_tl_hit {
            la.1 += 1;
        } else if is_tl_fb {
            la.2 += 1;
        } else if is_z3_dir {
            la.3 += 1;
        }
        la.4 = la.4.saturating_add(r.total_us);
        la.5.push(r.total_us);

        let kind_key = format!(
            "{}/{}",
            r.kind,
            if r.speculative { "spec" } else { "mand" }
        );
        let ka = kind_acc
            .entry(kind_key)
            .or_insert_with(|| (0, 0, 0, 0, 0, 0, 0, Vec::new()));
        ka.0 += 1;
        if is_tl_hit {
            ka.1 += 1;
        } else if is_tl_fb {
            ka.2 += 1;
        } else if is_z3_dir {
            ka.3 += 1;
        }
        ka.4 = ka.4.saturating_add(r.total_us);
        ka.5 = ka
            .5
            .saturating_add(r.taut_lean_solve_us.saturating_add(r.taut_lean_cert_us));
        ka.6 = ka.6.saturating_add(r.z3_solve_us);
        ka.7.push(r.total_us);

        if is_tl_fb {
            let cause = r
                .fallback_reason
                .as_deref()
                .unwrap_or("unknown")
                .chars()
                .take(72)
                .collect::<String>();
            let fc = fb_acc.entry(cause).or_insert((0, 0, 0));
            fc.0 += 1;
            let tl_cost = r
                .taut_lean_solve_us
                .saturating_add(r.taut_lean_cert_us)
                .saturating_add(r.ipc_wait_us);
            fc.1 = fc.1.saturating_add(tl_cost);
            fc.2 = fc.2.saturating_add(r.z3_solve_us);
        }
    }

    all_us.sort_unstable();
    sum.p50_us = percentile_us(&all_us, 50.0);
    sum.p95_us = percentile_us(&all_us, 95.0);
    sum.p99_us = percentile_us(&all_us, 99.0);

    let tl_attempted = sum.tl_direct_hits + sum.tl_fallbacks;
    sum.fallback_rate_pct = if tl_attempted == 0 {
        0.0
    } else {
        (sum.tl_fallbacks as f64) * 100.0 / (tl_attempted as f64)
    };

    for (eng, (mut b, vec)) in eng_acc {
        finish_bucket(vec, &mut b);
        sum.by_engine.insert(eng, b);
    }

    for (reason, (count, fallbacks, total_us, mut vec)) in reason_acc {
        vec.sort_unstable();
        sum.by_prefilter_reason.push(ReasonBreakdown {
            reason,
            count,
            fallbacks,
            total_us,
            p50_us: percentile_us(&vec, 50.0),
            p95_us: percentile_us(&vec, 95.0),
        });
    }
    sum.by_prefilter_reason
        .sort_by(|a, b| b.total_us.cmp(&a.total_us).then_with(|| b.count.cmp(&a.count)));

    for (logic, (count, tl_hits, tl_fallbacks, z3_direct, total_us, mut vec)) in logic_acc {
        vec.sort_unstable();
        sum.by_logic.push(LogicBreakdown {
            logic,
            count,
            tl_hits,
            tl_fallbacks,
            z3_direct,
            total_us,
            p50_us: percentile_us(&vec, 50.0),
            p95_us: percentile_us(&vec, 95.0),
        });
    }
    sum.by_logic
        .sort_by(|a, b| b.total_us.cmp(&a.total_us).then_with(|| b.count.cmp(&a.count)));

    for (key, (count, tl_hits, tl_fallbacks, z3_direct, total_us, tl_us, z3_us, mut vec)) in kind_acc
    {
        vec.sort_unstable();
        sum.by_kind.push(KindBreakdown {
            key,
            count,
            tl_hits,
            tl_fallbacks,
            z3_direct,
            total_us,
            tl_us,
            z3_us,
            p95_us: percentile_us(&vec, 95.0),
        });
    }
    sum.by_kind
        .sort_by(|a, b| b.total_us.cmp(&a.total_us).then_with(|| b.count.cmp(&a.count)));

    for (cause, (count, wasted_tl_us, z3_us)) in fb_acc {
        sum.by_fallback_cause.push(FallbackCauseBreakdown {
            cause,
            count,
            wasted_tl_us,
            z3_us,
        });
    }
    sum.by_fallback_cause.sort_by(|a, b| {
        b.wasted_tl_us
            .cmp(&a.wasted_tl_us)
            .then_with(|| b.count.cmp(&a.count))
    });

    sum
}

impl SmtTelemetrySummary {
    /// Formats a clean multi-section human-readable telemetry report (P50/P95/P99 & fallback rate).
    pub fn format_report(&self) -> String {
        let mut out = String::new();
        let ms = |us: u64| (us as f64) / 1000.0;
        out.push_str(&format!(
            "[taut-smt-telemetry] obligations={} total={:.2}ms (encode={:.2}ms ipc={:.2}ms tl_solve={:.2}ms tl_cert={:.2}ms z3={:.2}ms) p50={}us p95={}us p99={}us | tl_hits={} (cert_unsat={}) tl_fallbacks={} z3_direct={} fallback_rate={:.1}%\n",
            self.total_obligations,
            ms(self.total_us),
            ms(self.encode_us),
            ms(self.ipc_wait_us),
            ms(self.taut_lean_solve_us),
            ms(self.taut_lean_cert_us),
            ms(self.z3_solve_us),
            self.p50_us,
            self.p95_us,
            self.p99_us,
            self.tl_direct_hits,
            self.tl_certified_unsat,
            self.tl_fallbacks,
            self.z3_direct,
            self.fallback_rate_pct,
        ));
        if !self.by_engine.is_empty() {
            out.push_str("  By Engine:\n");
            for (eng, b) in &self.by_engine {
                let pct = if self.total_obligations == 0 {
                    0.0
                } else {
                    (b.count as f64) * 100.0 / (self.total_obligations as f64)
                };
                out.push_str(&format!(
                    "    {:<22} n={:<6} ({:5.1}%) total={:8.2}ms p50={:<6}us p95={:<7}us p99={:<7}us max={:<7}us [enc={:.1}ms ipc={:.1}ms tl={:.1}ms cert={:.1}ms z3={:.1}ms]\n",
                    eng,
                    b.count,
                    pct,
                    ms(b.total_us),
                    b.p50_us,
                    b.p95_us,
                    b.p99_us,
                    b.max_us,
                    ms(b.encode_us),
                    ms(b.ipc_wait_us),
                    ms(b.taut_lean_solve_us),
                    ms(b.taut_lean_cert_us),
                    ms(b.z3_solve_us),
                ));
            }
        }
        if !self.by_prefilter_reason.is_empty() {
            out.push_str("  By Prefilter Reason:\n");
            for r in self.by_prefilter_reason.iter().take(12) {
                out.push_str(&format!(
                    "    {:<26} n={:<6} fb={:<6} total={:8.2}ms p50={:<6}us p95={:<7}us\n",
                    r.reason,
                    r.count,
                    r.fallbacks,
                    ms(r.total_us),
                    r.p50_us,
                    r.p95_us,
                ));
            }
        }
        if !self.by_logic.is_empty() {
            out.push_str("  By Logic:\n");
            for l in self.by_logic.iter().take(10) {
                out.push_str(&format!(
                    "    {:<16} n={:<6} tl_ok={:<6} tl_fb={:<6} z3_dir={:<6} total={:8.2}ms p50={:<6}us p95={:<7}us\n",
                    l.logic,
                    l.count,
                    l.tl_hits,
                    l.tl_fallbacks,
                    l.z3_direct,
                    ms(l.total_us),
                    l.p50_us,
                    l.p95_us,
                ));
            }
        }
        if !self.by_kind.is_empty() {
            out.push_str("  By Kind:\n");
            for k in self.by_kind.iter().take(10) {
                out.push_str(&format!(
                    "    {:<20} n={:<6} tl_ok={:<6} tl_fb={:<6} z3_dir={:<6} total={:8.2}ms (tl={:.1}ms z3={:.1}ms) p95={:<7}us\n",
                    k.key,
                    k.count,
                    k.tl_hits,
                    k.tl_fallbacks,
                    k.z3_direct,
                    ms(k.total_us),
                    ms(k.tl_us),
                    ms(k.z3_us),
                    k.p95_us,
                ));
            }
        }
        if !self.by_fallback_cause.is_empty() {
            out.push_str("  Top Fallback Causes:\n");
            for f in self.by_fallback_cause.iter().take(8) {
                out.push_str(&format!(
                    "    n={:<5} wasted_tl={:8.2}ms z3={:8.2}ms  {}\n",
                    f.count,
                    ms(f.wasted_tl_us),
                    ms(f.z3_us),
                    f.cause,
                ));
            }
        }
        if !self.by_outcome.is_empty() {
            let parts: Vec<String> = self
                .by_outcome
                .iter()
                .map(|(k, v)| format!("{}={}", k, v))
                .collect();
            out.push_str(&format!("  Outcomes: {}\n", parts.join(" ")));
        }
        out
    }
}

#[cfg(not(target_arch = "wasm32"))]
#[derive(Debug, Clone)]
struct TelemetryConfig {
    jsonl_path: Option<PathBuf>,
    print_summary: bool,
}

#[cfg(not(target_arch = "wasm32"))]
static TELEMETRY_CFG: OnceLock<Option<TelemetryConfig>> = OnceLock::new();

#[cfg(not(target_arch = "wasm32"))]
fn telemetry_config() -> Option<&'static TelemetryConfig> {
    TELEMETRY_CFG
        .get_or_init(|| {
            let jsonl_path = std::env::var_os("TAUT_SMT_TELEMETRY")
                .filter(|v| !v.is_empty())
                .map(PathBuf::from);
            let print_summary = std::env::var("TAUT_SMT_TELEMETRY_SUMMARY")
                .ok()
                .is_some_and(|v| {
                    let t = v.trim();
                    t == "1" || t.eq_ignore_ascii_case("true")
                });
            if jsonl_path.is_none() && !print_summary {
                None
            } else {
                Some(TelemetryConfig {
                    jsonl_path,
                    print_summary,
                })
            }
        })
        .as_ref()
}

/// Fast zero-overhead check (`OnceLock`) returning `true` iff `TAUT_SMT_TELEMETRY` or
/// `TAUT_SMT_TELEMETRY_SUMMARY=1` is enabled for this process.
#[inline]
pub fn is_telemetry_enabled() -> bool {
    #[cfg(target_arch = "wasm32")]
    {
        false
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        telemetry_config().is_some()
    }
}

#[cfg(not(target_arch = "wasm32"))]
struct TelemetrySink {
    writer: Option<BufWriter<File>>,
    records: Vec<SmtTelemetryRecord>,
    pending_writes: usize,
    print_summary: bool,
}

#[cfg(not(target_arch = "wasm32"))]
static TELEMETRY_SINK: OnceLock<Mutex<TelemetrySink>> = OnceLock::new();
#[cfg(not(target_arch = "wasm32"))]
static TELEMETRY_ATEXIT_ONCE: Once = Once::new();
#[cfg(not(target_arch = "wasm32"))]
static TELEMETRY_SUMMARY_PRINTED: AtomicBool = AtomicBool::new(false);

#[cfg(not(target_arch = "wasm32"))]
extern "C" fn atexit_flush_smt_telemetry() {
    flush_smt_telemetry();
}

#[cfg(not(target_arch = "wasm32"))]
fn register_telemetry_atexit() {
    TELEMETRY_ATEXIT_ONCE.call_once(|| {
        unsafe extern "C" {
            fn atexit(cb: extern "C" fn()) -> std::ffi::c_int;
        }
        unsafe {
            let _ = atexit(atexit_flush_smt_telemetry);
        }
    });
}

#[cfg(not(target_arch = "wasm32"))]
fn telemetry_sink(cfg: &TelemetryConfig) -> &'static Mutex<TelemetrySink> {
    TELEMETRY_SINK.get_or_init(|| {
        register_telemetry_atexit();
        let writer = cfg.jsonl_path.as_ref().and_then(|p| {
            if let Some(parent) = p.parent()
                && !parent.as_os_str().is_empty()
            {
                let _ = std::fs::create_dir_all(parent);
            }
            OpenOptions::new()
                .create(true)
                .write(true)
                .truncate(true)
                .open(p)
                .ok()
                .map(BufWriter::new)
        });
        Mutex::new(TelemetrySink {
            writer,
            records: Vec::new(),
            pending_writes: 0,
            print_summary: cfg.print_summary,
        })
    })
}

/// Records one obligation telemetry event (no-op when telemetry env vars are unset).
pub(super) fn record_telemetry(rec: SmtTelemetryRecord) {
    #[cfg(target_arch = "wasm32")]
    {
        let _ = rec;
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        let Some(cfg) = telemetry_config() else {
            return;
        };
        let mut guard = telemetry_sink(cfg)
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let sink = &mut *guard;
        if let Some(w) = sink.writer.as_mut()
            && let Ok(line) = serde_json::to_string(&rec)
        {
            let _ = w.write_all(line.as_bytes());
            let _ = w.write_all(b"\n");
            sink.pending_writes += 1;
            if sink.pending_writes >= 64 {
                let _ = w.flush();
                sink.pending_writes = 0;
            }
        }
        if sink.print_summary {
            sink.records.push(rec);
        }
    }
}

/// Flushes any buffered JSONL telemetry records to disk and prints the aggregate summary to
/// `stderr` when `TAUT_SMT_TELEMETRY_SUMMARY=1` is active (idempotent via `atexit`).
pub fn flush_smt_telemetry() {
    #[cfg(not(target_arch = "wasm32"))]
    {
        let Some(sink) = TELEMETRY_SINK.get() else {
            return;
        };
        let summary_opt = {
            let mut guard = sink.lock().unwrap_or_else(|e| e.into_inner());
            if let Some(w) = guard.writer.as_mut() {
                let _ = w.flush();
                guard.pending_writes = 0;
            }
            if guard.print_summary
                && !guard.records.is_empty()
                && !TELEMETRY_SUMMARY_PRINTED.swap(true, Ordering::AcqRel)
            {
                Some(summarize_records(&guard.records))
            } else {
                None
            }
        };
        if let Some(summary) = summary_opt {
            eprint!("{}", summary.format_report());
        }
    }
}

/// Returns a summary snapshot of all telemetry records captured in this process (when
/// `TAUT_SMT_TELEMETRY_SUMMARY=1` is active).
pub fn smt_telemetry_summary() -> Option<SmtTelemetrySummary> {
    #[cfg(target_arch = "wasm32")]
    {
        None
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        let sink = TELEMETRY_SINK.get()?;
        let guard = sink.lock().unwrap_or_else(|e| e.into_inner());
        if guard.records.is_empty() {
            None
        } else {
            Some(summarize_records(&guard.records))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_rec(
        id: u64,
        engine: &str,
        reason: &str,
        logic: &str,
        kind: &str,
        speculative: bool,
        tl_us: u64,
        cert_us: u64,
        ipc_us: u64,
        z3_us: u64,
        outcome: &str,
        fb_reason: Option<&str>,
    ) -> SmtTelemetryRecord {
        SmtTelemetryRecord {
            obligation_id: id,
            kind: kind.to_string(),
            speculative,
            fetch_model: false,
            logic: logic.to_string(),
            script_bytes: 256,
            decls: 4,
            asserts: 6,
            branches: 1,
            engine_selected: engine.to_string(),
            prefilter_reason: reason.to_string(),
            ipc_wait_us: ipc_us,
            encode_us: 10,
            taut_lean_solve_us: tl_us,
            taut_lean_cert_us: cert_us,
            z3_solve_us: z3_us,
            total_us: 10 + ipc_us + tl_us + cert_us + z3_us,
            outcome: outcome.to_string(),
            cert_kind: (outcome == "unsat_certified").then(|| "omega".to_string()),
            fallback_reason: fb_reason.map(str::to_string),
            fuel: Some(2500),
        }
    }

    #[test]
    fn split_taut_lean_timing_handles_subphase_ms_and_sub_ms_cleanly() {
        // Worker emits explicit solve_us + cert_us -> exact IPC remainder
        assert_eq!(
            split_taut_lean_timing(1200, Some(1), Some(700), Some(150)),
            (350, 700, 150)
        );
        // Worker emits positive elapsed_ms only -> splits IPC vs worker_us
        assert_eq!(
            split_taut_lean_timing(3400, Some(3), None, None),
            (400, 3000, 0)
        );
        // Worker emits elapsed_ms = 0 (sub-ms) -> attributes honest roundtrip to solve_us
        assert_eq!(
            split_taut_lean_timing(650, Some(0), None, None),
            (0, 650, 0)
        );
        // Worker elapsed_ms exceeds measured wall time due to rounding -> clamped cleanly
        assert_eq!(split_taut_lean_timing(800, Some(2), None, None), (0, 800, 0));
    }

    #[test]
    fn summarize_records_computes_exact_percentiles_and_fallback_rate() {
        let records = vec![
            mk_rec(1, "taut_lean", "eligible_lia", "QF_LIA", "single", false, 100, 20, 30, 0, "unsat_certified", None),
            mk_rec(2, "taut_lean", "eligible_lia", "QF_LIA", "single", false, 200, 30, 40, 0, "unsat_certified", None),
            mk_rec(3, "taut_lean", "eligible_lia_euf", "QF_UFLIA", "batch_goal", false, 400, 50, 50, 0, "sat", None),
            mk_rec(4, "taut_lean_fallback_z3", "eligible_bv", "QF_BV", "bv_exact", true, 5000, 0, 100, 800, "fallback_unsat", Some("bv fuel exhausted")),
            mk_rec(5, "z3", "array_or_adt", "ALL", "single", false, 0, 0, 20, 600, "unsat", None),
        ];
        let s = summarize_records(&records);
        assert_eq!(s.total_obligations, 5);
        assert_eq!(s.tl_direct_hits, 3);
        assert_eq!(s.tl_certified_unsat, 2);
        assert_eq!(s.tl_fallbacks, 1);
        assert_eq!(s.z3_direct, 1);
        assert!((s.fallback_rate_pct - 25.0).abs() < 1e-6);
        assert_eq!(s.by_engine["taut_lean"].count, 3);
        assert_eq!(s.by_engine["taut_lean_fallback_z3"].count, 1);
        assert_eq!(s.by_engine["z3"].count, 1);
        assert_eq!(s.by_fallback_cause.len(), 1);
        assert_eq!(s.by_fallback_cause[0].cause, "bv fuel exhausted");
        // Totals sorted: [160, 280, 510, 630, 5910] -> P50=510, P95=5910
        assert_eq!(s.p50_us, 510);
        assert_eq!(s.p95_us, 5910);

        let report = s.format_report();
        assert!(report.contains("[taut-smt-telemetry] obligations=5"));
        assert!(report.contains("fallback_rate=25.0%"));
        assert!(report.contains("taut_lean_fallback_z3"));
        assert!(report.contains("bv fuel exhausted"));
    }

    #[test]
    fn classify_outcome_maps_all_engine_and_outcome_variants() {
        assert_eq!(classify_outcome("taut_lean", &SmtOutcome::Proved), "unsat_certified");
        assert_eq!(classify_outcome("z3", &SmtOutcome::Proved), "unsat");
        assert_eq!(
            classify_outcome("taut_lean_fallback_z3", &SmtOutcome::Proved),
            "fallback_unsat"
        );
        assert_eq!(
            classify_outcome("taut_lean_fallback_z3", &SmtOutcome::Counterexample(BTreeMap::new())),
            "fallback_sat"
        );
        assert_eq!(
            classify_outcome("taut_lean_fallback_z3", &SmtOutcome::Unknown("u".into())),
            "fallback_unknown"
        );
        assert_eq!(
            classify_outcome("taut_lean", &SmtOutcome::Unknown("worker timed out".into())),
            "timeout"
        );
        assert_eq!(
            classify_outcome("z3", &SmtOutcome::Unknown("z3 solver error".into())),
            "error"
        );
        assert_eq!(
            classify_outcome("z3", &SmtOutcome::Unknown("z3 returned `unknown`".into())),
            "unknown"
        );
    }
}
