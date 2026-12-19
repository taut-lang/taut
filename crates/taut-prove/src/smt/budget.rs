//! Adaptive Routing Budget & Rolling Fallback-Rate Circuit Breaker for `TAUT_SMT_ENGINE=auto`.
//!
//! Protects default `auto` mode from spending unbounded cumulative time on `taut-lean` probes
//! that repeatedly fall back to Z3 or run significantly slower than Z3, while preserving active
//! `taut-lean` certification for fast eligible `QF_LIA`, `QF_UFLIA`, small `QF_AUFLIA`, and
//! `QF_BV` obligations.
//!
//! NEVER applied in strict `TAUT_SMT_ENGINE=taut-lean`, `z3`, or dual-oracle `both` modes.

#[cfg(not(target_arch = "wasm32"))]
use std::collections::VecDeque;
#[cfg(not(target_arch = "wasm32"))]
use std::sync::{Mutex, OnceLock};

/// Default cumulative wasted-fallback ceiling (3,000 ms) for speculative `auto` queries
/// (mandatory lane uses `4×` this ceiling so noisy speculative checks never silence mandatory
/// certification). Override via `TAUT_SMT_AUTO_MAX_FALLBACK_MS` (`0` = unlimited).
pub const DEFAULT_AUTO_MAX_FALLBACK_MS: u64 = 3_000;

/// Default cumulative `taut-lean` time budget (15,000 ms) for speculative `auto` queries.
/// Override via `TAUT_SMT_AUTO_SPEC_BUDGET_MS` (`0` = unlimited).
pub const DEFAULT_AUTO_SPEC_BUDGET_MS: u64 = 15_000;

/// Default rolling fallback-rate ceiling (%) over the recent sliding window before opening
/// the circuit breaker. Override via `TAUT_SMT_AUTO_MAX_FALLBACK_RATE_PCT` (`0` = disabled).
pub const DEFAULT_AUTO_MAX_FALLBACK_RATE_PCT: u32 = 35;

/// Default rolling mean per-query latency ceiling (µs = 25 ms) over the recent sliding window
/// before opening the circuit breaker. Override via `TAUT_SMT_AUTO_MAX_MEAN_US` (`0` = disabled).
pub const DEFAULT_AUTO_MAX_MEAN_US: u64 = 25_000;

/// Single-query latency spike (µs = 250 ms) that immediately opens a cooldown for the lane
/// when hit by a speculative query or a fallback.
pub const DEFAULT_AUTO_SLOW_SPIKE_US: u64 = 250_000;

/// Sliding window size and minimum sample threshold before rolling-rate/mean tripping.
pub const DEFAULT_AUTO_WINDOW_SIZE: usize = 32;
pub const DEFAULT_AUTO_MIN_WINDOW_SAMPLES: usize = 12;

/// Initial number of queries bypassed while circuit breaker is open before allowing a single
/// half-open probe (exponentially backs off up to `MAX_AUTO_COOLDOWN_QUERIES` on repeated trips).
pub const DEFAULT_AUTO_COOLDOWN_QUERIES: usize = 64;
pub const MAX_AUTO_COOLDOWN_QUERIES: usize = 256;

/// Configuration for [`AutoBudgetTracker`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AutoBudgetConfig {
    pub max_wasted_fallback_us: u64,
    pub max_spec_total_us: u64,
    pub max_fallback_rate_pct: u32,
    pub max_rolling_mean_us: u64,
    pub slow_spike_us: u64,
    pub window_size: usize,
    pub min_window_samples: usize,
    pub cooldown_queries: usize,
}

impl Default for AutoBudgetConfig {
    fn default() -> Self {
        Self {
            max_wasted_fallback_us: DEFAULT_AUTO_MAX_FALLBACK_MS * 1_000,
            max_spec_total_us: DEFAULT_AUTO_SPEC_BUDGET_MS * 1_000,
            max_fallback_rate_pct: DEFAULT_AUTO_MAX_FALLBACK_RATE_PCT,
            max_rolling_mean_us: DEFAULT_AUTO_MAX_MEAN_US,
            slow_spike_us: DEFAULT_AUTO_SLOW_SPIKE_US,
            window_size: DEFAULT_AUTO_WINDOW_SIZE,
            min_window_samples: DEFAULT_AUTO_MIN_WINDOW_SAMPLES,
            cooldown_queries: DEFAULT_AUTO_COOLDOWN_QUERIES,
        }
    }
}

#[cfg(not(target_arch = "wasm32"))]
impl AutoBudgetConfig {
    pub fn from_env() -> Self {
        let mut cfg = Self::default();
        if let Some(ms) = parse_env_u64("TAUT_SMT_AUTO_MAX_FALLBACK_MS") {
            cfg.max_wasted_fallback_us = ms.saturating_mul(1_000);
        }
        if let Some(ms) = parse_env_u64("TAUT_SMT_AUTO_SPEC_BUDGET_MS") {
            cfg.max_spec_total_us = ms.saturating_mul(1_000);
        }
        if let Some(pct) = parse_env_u64("TAUT_SMT_AUTO_MAX_FALLBACK_RATE_PCT") {
            cfg.max_fallback_rate_pct = pct.min(100) as u32;
        }
        if let Some(us) = parse_env_u64("TAUT_SMT_AUTO_MAX_MEAN_US") {
            cfg.max_rolling_mean_us = us;
        }
        if let Some(us) = parse_env_u64("TAUT_SMT_AUTO_SLOW_SPIKE_US") {
            cfg.slow_spike_us = us;
        }
        if let Some(cd) = parse_env_u64("TAUT_SMT_AUTO_COOLDOWN") {
            cfg.cooldown_queries = (cd as usize).min(MAX_AUTO_COOLDOWN_QUERIES);
        }
        cfg
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn parse_env_u64(key: &str) -> Option<u64> {
    std::env::var(key).ok()?.trim().parse::<u64>().ok()
}

/// Snapshot of runtime budget state for diagnostics and unit tests.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct AutoBudgetSnapshot {
    pub wasted_fallback_us: u64,
    pub spec_total_us: u64,
    pub mand_total_us: u64,
    pub spec_circuit_open: bool,
    pub mand_circuit_open: bool,
    pub budget_skips: usize,
}

#[cfg(not(target_arch = "wasm32"))]
#[derive(Debug, Clone)]
struct LaneWindow {
    samples: VecDeque<(u64, bool)>,
    window_us_sum: u64,
    window_fb_count: usize,
    half_open: bool,
    cooldown_remaining: usize,
    current_cooldown: usize,
}

#[cfg(not(target_arch = "wasm32"))]
impl LaneWindow {
    fn new(initial_cooldown: usize) -> Self {
        Self {
            samples: VecDeque::with_capacity(DEFAULT_AUTO_WINDOW_SIZE),
            window_us_sum: 0,
            window_fb_count: 0,
            half_open: false,
            cooldown_remaining: 0,
            current_cooldown: initial_cooldown,
        }
    }

    fn push_sample(&mut self, elapsed_us: u64, fell_back: bool, max_len: usize) {
        if max_len == 0 {
            return;
        }
        if self.samples.len() >= max_len
            && let Some((old_us, old_fb)) = self.samples.pop_front()
        {
            self.window_us_sum = self.window_us_sum.saturating_sub(old_us);
            if old_fb {
                self.window_fb_count = self.window_fb_count.saturating_sub(1);
            }
        }
        self.samples.push_back((elapsed_us, fell_back));
        self.window_us_sum = self.window_us_sum.saturating_add(elapsed_us);
        if fell_back {
            self.window_fb_count += 1;
        }
    }

    fn clear_window(&mut self) {
        self.samples.clear();
        self.window_us_sum = 0;
        self.window_fb_count = 0;
    }

    fn open_circuit(&mut self, base_cooldown: usize) {
        if base_cooldown == 0 {
            return;
        }
        self.half_open = true;
        self.cooldown_remaining = self.current_cooldown.max(1);
    }
}

/// Stateful adaptive budget & circuit-breaker tracker (isolated speculative vs mandatory lanes).
#[cfg(not(target_arch = "wasm32"))]
#[derive(Debug)]
pub struct AutoBudgetTracker {
    cfg: AutoBudgetConfig,
    wasted_fallback_us: u64,
    spec_total_us: u64,
    mand_total_us: u64,
    spec_lane: LaneWindow,
    mand_lane: LaneWindow,
    budget_skips: usize,
}

#[cfg(not(target_arch = "wasm32"))]
impl AutoBudgetTracker {
    pub fn new(cfg: AutoBudgetConfig) -> Self {
        Self {
            spec_lane: LaneWindow::new(cfg.cooldown_queries),
            mand_lane: LaneWindow::new(cfg.cooldown_queries),
            cfg,
            wasted_fallback_us: 0,
            spec_total_us: 0,
            mand_total_us: 0,
            budget_skips: 0,
        }
    }

    /// Checks whether `taut-lean` may be attempted under `Auto` mode for the given lane.
    /// Returns `Ok(())` to proceed or `Err("budget_exceeded")` to route directly to Z3.
    pub fn allow_taut_lean(&mut self, speculative: bool) -> Result<(), &'static str> {
        if self.cfg.max_wasted_fallback_us > 0 {
            let cap = if speculative {
                self.cfg.max_wasted_fallback_us
            } else {
                self.cfg.max_wasted_fallback_us.saturating_mul(4)
            };
            if self.wasted_fallback_us >= cap {
                self.budget_skips += 1;
                return Err("budget_exceeded");
            }
        }
        if speculative
            && self.cfg.max_spec_total_us > 0
            && self.spec_total_us >= self.cfg.max_spec_total_us
        {
            self.budget_skips += 1;
            return Err("budget_exceeded");
        }

        let lane = if speculative {
            &mut self.spec_lane
        } else {
            &mut self.mand_lane
        };
        if lane.cooldown_remaining > 0 {
            lane.cooldown_remaining -= 1;
            self.budget_skips += 1;
            return Err("budget_exceeded");
        }
        if lane.half_open && self.cfg.cooldown_queries > 0 {
            // Reserve the half-open slot against concurrent threads while this single probe runs.
            lane.cooldown_remaining = lane.current_cooldown.max(1);
        }
        Ok(())
    }

    /// Records the observed latency and fallback status of one completed `taut-lean` attempt.
    pub fn record_outcome(&mut self, speculative: bool, elapsed_us: u64, fell_back: bool) {
        if speculative {
            self.spec_total_us = self.spec_total_us.saturating_add(elapsed_us);
        } else {
            self.mand_total_us = self.mand_total_us.saturating_add(elapsed_us);
        }
        if fell_back {
            self.wasted_fallback_us = self.wasted_fallback_us.saturating_add(elapsed_us);
        }

        let cfg = self.cfg;
        let lane = if speculative {
            &mut self.spec_lane
        } else {
            &mut self.mand_lane
        };

        if lane.half_open {
            let probe_fast = !fell_back
                && (cfg.max_rolling_mean_us == 0 || elapsed_us < cfg.max_rolling_mean_us)
                && (cfg.slow_spike_us == 0 || elapsed_us < cfg.slow_spike_us);
            if probe_fast {
                lane.half_open = false;
                lane.cooldown_remaining = 0;
                lane.current_cooldown = cfg.cooldown_queries;
                lane.clear_window();
                lane.push_sample(elapsed_us, false, cfg.window_size);
            } else {
                lane.current_cooldown = lane
                    .current_cooldown
                    .saturating_mul(2)
                    .max(cfg.cooldown_queries)
                    .min(MAX_AUTO_COOLDOWN_QUERIES);
                lane.cooldown_remaining = lane.current_cooldown;
            }
            return;
        }

        lane.push_sample(elapsed_us, fell_back, cfg.window_size);

        if cfg.slow_spike_us > 0 && elapsed_us >= cfg.slow_spike_us && (speculative || fell_back) {
            lane.open_circuit(cfg.cooldown_queries);
            return;
        }

        let n = lane.samples.len();
        if n >= cfg.min_window_samples {
            let fb_tripped = cfg.max_fallback_rate_pct > 0
                && (lane.window_fb_count.saturating_mul(100) / n)
                    >= cfg.max_fallback_rate_pct as usize;
            let mean_us = lane.window_us_sum / (n as u64);
            let mean_tripped =
                cfg.max_rolling_mean_us > 0 && mean_us >= cfg.max_rolling_mean_us;
            if fb_tripped || mean_tripped {
                lane.open_circuit(cfg.cooldown_queries);
            }
        }
    }

    pub fn snapshot(&self) -> AutoBudgetSnapshot {
        AutoBudgetSnapshot {
            wasted_fallback_us: self.wasted_fallback_us,
            spec_total_us: self.spec_total_us,
            mand_total_us: self.mand_total_us,
            spec_circuit_open: self.spec_lane.half_open,
            mand_circuit_open: self.mand_lane.half_open,
            budget_skips: self.budget_skips,
        }
    }
}

#[cfg(not(target_arch = "wasm32"))]
static GLOBAL_AUTO_BUDGET: OnceLock<Mutex<AutoBudgetTracker>> = OnceLock::new();

#[cfg(not(target_arch = "wasm32"))]
fn global_budget() -> &'static Mutex<AutoBudgetTracker> {
    GLOBAL_AUTO_BUDGET.get_or_init(|| Mutex::new(AutoBudgetTracker::new(AutoBudgetConfig::from_env())))
}

/// Checks the process-global `Auto` routing budget guardrail before sending a query to `taut-lean`.
pub(super) fn check_auto_budget_allowed(speculative: bool) -> Result<(), &'static str> {
    #[cfg(target_arch = "wasm32")]
    {
        let _ = speculative;
        Ok(())
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        let mut guard = global_budget()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        guard.allow_taut_lean(speculative)
    }
}

/// Records the completed `taut-lean` latency and fallback status into the process-global `Auto`
/// budget guardrail.
pub(super) fn record_auto_budget_outcome(speculative: bool, elapsed_us: u64, fell_back: bool) {
    #[cfg(target_arch = "wasm32")]
    {
        let _ = (speculative, elapsed_us, fell_back);
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        let mut guard = global_budget()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        guard.record_outcome(speculative, elapsed_us, fell_back);
    }
}

/// Returns a snapshot of the process-global `Auto` routing budget guardrail state.
pub fn auto_budget_snapshot() -> AutoBudgetSnapshot {
    #[cfg(target_arch = "wasm32")]
    {
        AutoBudgetSnapshot::default()
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        let guard = global_budget()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        guard.snapshot()
    }
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use super::*;

    #[test]
    fn rolling_fallback_rate_opens_circuit_and_half_open_probe_recovers() {
        let cfg = AutoBudgetConfig {
            max_wasted_fallback_us: 100_000_000,
            max_spec_total_us: 100_000_000,
            max_fallback_rate_pct: 40,
            max_rolling_mean_us: 50_000,
            slow_spike_us: 500_000,
            window_size: 10,
            min_window_samples: 5,
            cooldown_queries: 3,
        };
        let mut tr = AutoBudgetTracker::new(cfg);

        // 3 fast hits + 2 fallbacks = 40% fallback rate on min_window_samples=5 -> opens circuit!
        for _ in 0..3 {
            assert!(tr.allow_taut_lean(true).is_ok());
            tr.record_outcome(true, 500, false);
        }
        assert!(tr.allow_taut_lean(true).is_ok());
        tr.record_outcome(true, 1_000, true);
        assert!(tr.allow_taut_lean(true).is_ok());
        tr.record_outcome(true, 1_000, true);
        assert!(tr.snapshot().spec_circuit_open);
        // Mandatory lane MUST remain completely unaffected!
        assert!(!tr.snapshot().mand_circuit_open);
        assert!(tr.allow_taut_lean(false).is_ok());

        // Next 3 speculative queries are bypassed during cooldown.
        for _ in 0..3 {
            assert_eq!(tr.allow_taut_lean(true), Err("budget_exceeded"));
        }
        // 4th query is the half-open probe: allowed!
        assert!(tr.allow_taut_lean(true).is_ok());
        // While probe is in-flight, concurrent callers are held back.
        assert_eq!(tr.allow_taut_lean(true), Err("budget_exceeded"));
        // Fast non-fallback probe succeeds -> closes circuit immediately!
        tr.record_outcome(true, 400, false);
        assert!(!tr.snapshot().spec_circuit_open);
        assert!(tr.allow_taut_lean(true).is_ok());
    }

    #[test]
    fn half_open_probe_failure_backs_off_exponentially() {
        let cfg = AutoBudgetConfig {
            max_wasted_fallback_us: 100_000_000,
            max_spec_total_us: 100_000_000,
            max_fallback_rate_pct: 50,
            max_rolling_mean_us: 0,
            slow_spike_us: 10_000,
            window_size: 8,
            min_window_samples: 4,
            cooldown_queries: 2,
        };
        let mut tr = AutoBudgetTracker::new(cfg);
        // Single slow spike immediately trips speculative lane with cooldown=2.
        assert!(tr.allow_taut_lean(true).is_ok());
        tr.record_outcome(true, 15_000, false);
        assert!(tr.snapshot().spec_circuit_open);
        assert_eq!(tr.allow_taut_lean(true), Err("budget_exceeded"));
        assert_eq!(tr.allow_taut_lean(true), Err("budget_exceeded"));
        // Half-open probe fails -> cooldown doubles from 2 to 4!
        assert!(tr.allow_taut_lean(true).is_ok());
        tr.record_outcome(true, 5_000, true);
        assert!(tr.snapshot().spec_circuit_open);
        for _ in 0..4 {
            assert_eq!(tr.allow_taut_lean(true), Err("budget_exceeded"));
        }
        assert!(tr.allow_taut_lean(true).is_ok());
    }

    #[test]
    fn cumulative_wasted_fallback_and_spec_budgets_guard_spec_while_preserving_mandatory() {
        let cfg = AutoBudgetConfig {
            max_wasted_fallback_us: 5_000,
            max_spec_total_us: 10_000,
            max_fallback_rate_pct: 0,
            max_rolling_mean_us: 0,
            slow_spike_us: 0,
            window_size: 16,
            min_window_samples: 16,
            cooldown_queries: 0,
        };
        let mut tr = AutoBudgetTracker::new(cfg);
        // Burning 5_000us of fallback trips speculative lane, but mandatory lane (4x cap = 20_000us) stays open!
        tr.record_outcome(true, 5_000, true);
        assert_eq!(tr.allow_taut_lean(true), Err("budget_exceeded"));
        assert!(tr.allow_taut_lean(false).is_ok());

        // Burning 20_000us total fallback eventually caps mandatory lane too.
        tr.record_outcome(false, 15_000, true);
        assert_eq!(tr.allow_taut_lean(false), Err("budget_exceeded"));
        assert_eq!(tr.snapshot().budget_skips, 2);
    }

    #[test]
    fn rolling_mean_latency_trips_even_when_zero_fallbacks() {
        let cfg = AutoBudgetConfig {
            max_wasted_fallback_us: 0,
            max_spec_total_us: 0,
            max_fallback_rate_pct: 0,
            max_rolling_mean_us: 20_000,
            slow_spike_us: 0,
            window_size: 4,
            min_window_samples: 4,
            cooldown_queries: 2,
        };
        let mut tr = AutoBudgetTracker::new(cfg);
        // 4 non-fallback queries averaging 30ms (> 20ms) open the latency breaker.
        for _ in 0..4 {
            assert!(tr.allow_taut_lean(true).is_ok());
            tr.record_outcome(true, 30_000, false);
        }
        assert!(tr.snapshot().spec_circuit_open);
        assert_eq!(tr.allow_taut_lean(true), Err("budget_exceeded"));
    }
}
