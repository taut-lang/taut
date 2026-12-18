//! Zero-Z3 Certified LIA/BV/UFLIA/AUFLIA SMT Fast-Path via Persistent `taut-lean worker` (`M5.3c`/`M5.3e`).
//!
//! Routes eligible single-`check-sat` SMT-LIB2 scripts (`QF_LIA`, `QF_BV`, `QF_UFLIA`, `QF_AUFLIA`,
//! `QF_ALIA`, `QF_IDL`, `QF_UF`, `QF_UFBV`, or quantifier-/float-/ADT-/unsupported-array-free `ALL`,
//! including `(Array Int Int)` / `(Array Int Bool)` `select`/`store`/`as const`/`ite`, pow2/const
//! `bvudiv`/`bvurem`, `rotate_left`/`rotate_right`, and `abs`) to `taut-lean`'s self-certifying
//! `formal_core` solver BEFORE touching Z3.
//!
//! ## Engine Selection (`TAUT_SMT_ENGINE`)
//! - `auto` (**default**): try persistent `taut-lean worker` `solve_smt2` first when discoverable
//!   and supported; fall back 100% transparently to Z3 on `unknown`, unsupported theories, or
//!   missing/legacy `taut-lean` binaries.
//! - `z3`: pure Z3 baseline (bypasses `taut-lean` completely for A/B benchmarking & CI parity).
//! - `taut-lean`: strict Zero-Z3 mode — never invokes Z3; fails closed to `SmtOutcome::Unknown`
//!   if `taut-lean` cannot discharge or refute the obligation.
//! - `both`: dual-oracle soundness audit mode — runs BOTH `taut-lean` AND Z3 on every eligible
//!   query and panics fail-closed on ANY soundness contradiction (`unsat` vs `sat`).

use super::*;
#[cfg(not(target_arch = "wasm32"))]
use crate::lean4::TautLeanSmtOutcome;
#[cfg(not(target_arch = "wasm32"))]
use std::ffi::OsString;
#[cfg(not(target_arch = "wasm32"))]
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};

/// Active L1 SMT solving engine mode controlled by `TAUT_SMT_ENGINE`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum SmtEngineMode {
    /// Default: `taut-lean` certified fast-path first, transparent Z3 fallback.
    #[default]
    Auto,
    /// Pure Z3 baseline (bypass `taut-lean`).
    Z3,
    /// Strict Zero-Z3 mode: `taut-lean` only, fail closed to `Unknown` (never spawns Z3).
    TautLean,
    /// Dual-oracle soundness audit: run BOTH `taut-lean` and Z3 and assert zero contradictions.
    Both,
}

impl SmtEngineMode {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Auto => "auto",
            Self::Z3 => "z3",
            Self::TautLean => "taut-lean",
            Self::Both => "both",
        }
    }

    pub fn parse_env_value(raw: &str) -> Self {
        match raw.trim().to_ascii_lowercase().as_str() {
            "z3" => Self::Z3,
            "taut-lean" | "taut_lean" => Self::TautLean,
            "both" => Self::Both,
            _ => Self::Auto,
        }
    }
}

/// Returns the active SMT engine mode from `TAUT_SMT_ENGINE` (default: `Auto`).
pub fn active_smt_engine() -> SmtEngineMode {
    #[cfg(target_arch = "wasm32")]
    {
        SmtEngineMode::Auto
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        match std::env::var("TAUT_SMT_ENGINE") {
            Ok(raw) if !raw.trim().is_empty() => SmtEngineMode::parse_env_value(&raw),
            _ => SmtEngineMode::Auto,
        }
    }
}

/// Process-global L1 SMT engine dispatch statistics (`TAUT_SMT_STATS=1` / `--profile-proofs`).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct SmtEngineStats {
    pub taut_lean_proved: usize,
    pub taut_lean_sat: usize,
    pub taut_lean_unknown_fallback: usize,
    pub taut_lean_prefilter_skipped: usize,
    pub taut_lean_unavailable: usize,
    pub z3_calls: usize,
    pub dual_oracle_checked: usize,
    pub dual_oracle_agreements: usize,
}

impl SmtEngineStats {
    pub fn delta_since(self, before: Self) -> Self {
        Self {
            taut_lean_proved: self.taut_lean_proved.saturating_sub(before.taut_lean_proved),
            taut_lean_sat: self.taut_lean_sat.saturating_sub(before.taut_lean_sat),
            taut_lean_unknown_fallback: self
                .taut_lean_unknown_fallback
                .saturating_sub(before.taut_lean_unknown_fallback),
            taut_lean_prefilter_skipped: self
                .taut_lean_prefilter_skipped
                .saturating_sub(before.taut_lean_prefilter_skipped),
            taut_lean_unavailable: self
                .taut_lean_unavailable
                .saturating_sub(before.taut_lean_unavailable),
            z3_calls: self.z3_calls.saturating_sub(before.z3_calls),
            dual_oracle_checked: self
                .dual_oracle_checked
                .saturating_sub(before.dual_oracle_checked),
            dual_oracle_agreements: self
                .dual_oracle_agreements
                .saturating_sub(before.dual_oracle_agreements),
        }
    }

    pub fn taut_lean_hits(self) -> usize {
        self.taut_lean_proved + self.taut_lean_sat
    }

    pub fn z3_elimination_pct(self) -> f64 {
        let hits = self.taut_lean_hits();
        let total = hits + self.z3_calls;
        if total == 0 {
            0.0
        } else {
            (hits as f64) * 100.0 / (total as f64)
        }
    }

    pub fn format_stats_line(self, z3_check_sats: usize, z3_spawns: usize) -> String {
        format!(
            "[taut-smt-stats] engine={} taut_lean_proved={} taut_lean_sat={} taut_lean_fallback={} prefilter_skipped={} opt_prescreen_skipped={} taut_lean_unavailable={} z3_calls={} z3_check_sats={} z3_spawns={} dual_checked={} dual_agreements={} z3_eliminated={:.1}%",
            active_smt_engine().as_str(),
            self.taut_lean_proved,
            self.taut_lean_sat,
            self.taut_lean_unknown_fallback,
            self.taut_lean_prefilter_skipped,
            opt_prescreen_skipped_count(),
            self.taut_lean_unavailable,
            self.z3_calls,
            z3_check_sats,
            z3_spawns,
            self.dual_oracle_checked,
            self.dual_oracle_agreements,
            self.z3_elimination_pct(),
        )
    }

    pub fn format_profile_line(self) -> Option<String> {
        if self.taut_lean_hits() + self.z3_calls == 0 {
            return None;
        }
        Some(format!(
            "  SMT Engine [{}]: taut-lean={} ({} unsat, {} sat), z3={} ({:.1}% Z3 eliminated; fallback={}, skipped={})",
            active_smt_engine().as_str(),
            self.taut_lean_hits(),
            self.taut_lean_proved,
            self.taut_lean_sat,
            self.z3_calls,
            self.z3_elimination_pct(),
            self.taut_lean_unknown_fallback,
            self.taut_lean_prefilter_skipped,
        ))
    }
}

static TL_SMT_PROVED: AtomicUsize = AtomicUsize::new(0);
static TL_SMT_SAT: AtomicUsize = AtomicUsize::new(0);
static TL_SMT_UNKNOWN_FALLBACK: AtomicUsize = AtomicUsize::new(0);
static TL_SMT_PREFILTER_SKIPPED: AtomicUsize = AtomicUsize::new(0);
static TL_SMT_UNAVAILABLE: AtomicUsize = AtomicUsize::new(0);
static Z3_SOLVE_CALLS: AtomicUsize = AtomicUsize::new(0);
static DUAL_ORACLE_CHECKED: AtomicUsize = AtomicUsize::new(0);
static DUAL_ORACLE_AGREEMENTS: AtomicUsize = AtomicUsize::new(0);
static OPT_PRESCREEN_SKIPPED: AtomicUsize = AtomicUsize::new(0);

/// Returns the process-global count of strictly opt-only speculative SMT queries skipped by the
/// sound unconstrained-symbol pre-screen (`T4`).
pub fn opt_prescreen_skipped_count() -> usize {
    OPT_PRESCREEN_SKIPPED.load(Ordering::Relaxed)
}

pub(super) fn record_opt_prescreen_skip() {
    OPT_PRESCREEN_SKIPPED.fetch_add(1, Ordering::Relaxed);
}

/// Returns a snapshot of process-global L1 SMT engine telemetry counters.
pub fn smt_engine_stats() -> SmtEngineStats {
    SmtEngineStats {
        taut_lean_proved: TL_SMT_PROVED.load(Ordering::Relaxed),
        taut_lean_sat: TL_SMT_SAT.load(Ordering::Relaxed),
        taut_lean_unknown_fallback: TL_SMT_UNKNOWN_FALLBACK.load(Ordering::Relaxed),
        taut_lean_prefilter_skipped: TL_SMT_PREFILTER_SKIPPED.load(Ordering::Relaxed),
        taut_lean_unavailable: TL_SMT_UNAVAILABLE.load(Ordering::Relaxed),
        z3_calls: Z3_SOLVE_CALLS.load(Ordering::Relaxed),
        dual_oracle_checked: DUAL_ORACLE_CHECKED.load(Ordering::Relaxed),
        dual_oracle_agreements: DUAL_ORACLE_AGREEMENTS.load(Ordering::Relaxed),
    }
}

pub(super) fn record_z3_call() {
    Z3_SOLVE_CALLS.fetch_add(1, Ordering::Relaxed);
}

/// Extracts the logic identifier from a `(set-logic <LOGIC>)` header when present.
fn extract_set_logic(script: &str) -> Option<&str> {
    let idx = script.find("(set-logic ")?;
    let rest = script[idx + "(set-logic ".len()..].trim_start();
    let end = rest.find(|c: char| c == ')' || c.is_ascii_whitespace())?;
    let logic = &rest[..end];
    (!logic.is_empty()).then_some(logic)
}

fn is_unsupported_logic(logic: &str) -> bool {
    matches!(
        logic,
        "QF_FP"
            | "QF_LRA"
            | "QF_NRA"
            | "QF_NIA"
            | "QF_UFNIA"
            | "QF_AUFNIA"
            | "QF_ABV"
            | "QF_S"
            | "QF_SLIA"
            | "AUFLIA"
            | "AUFNIA"
            | "NIA"
            | "NRA"
            | "LRA"
            | "FP"
            | "HORN"
    )
}

/// Returns `true` if `s` references any `(Array ...)` sort outside `taut-lean`'s certified
/// `(Array Int Int)` and `(Array Int Bool)` fragment (e.g. BV-indexed, Real, or nested arrays).
fn has_unsupported_array_sort(s: &str) -> bool {
    for (idx, _) in s.match_indices("(Array ") {
        let rest = &s[idx..];
        if !rest.starts_with("(Array Int Int)") && !rest.starts_with("(Array Int Bool)") {
            return true;
        }
    }
    false
}

fn has_forall_marker(s: &str) -> bool {
    s.contains("(forall ") || s.contains("(forall(") || s.contains("(forall\n")
}

fn has_exists_marker(s: &str) -> bool {
    s.contains("(exists ") || s.contains("(exists(") || s.contains("(exists\n")
}

fn has_bv_int_conv_marker(s: &str) -> bool {
    s.contains("int2bv") || s.contains("bv2int") || s.contains("bv2nat")
}

/// Sentinel message for an `SmtOutcome::Unknown` returned ONLY when Stage-1 `auto_opaque`
/// (`skip_z3_on_weakened_sat == true`, whose Stage-2 exact body unfolding is strictly stronger
/// and guaranteed to run next) returned `Sat` on a soundly weakened `taut-lean` script.
/// Never cached as a deterministic Z3 unknown, never returned as a `Counterexample`.
const STAGE1_WEAKENED_SAT_SENTINEL: &str =
    "taut-lean stage-1 weakened summary sat (advancing to exact stage-2)";

pub(super) fn is_stage1_weakened_sat_outcome(out: &SmtOutcome) -> bool {
    matches!(out, SmtOutcome::Unknown(msg) if msg == STAGE1_WEAKENED_SAT_SENTINEL)
}

/// Cheap O(n) substring pre-filter rejecting non-quantifier/non-bvconv SMT-LIB2 theories/commands
/// outside `taut-lean`'s certified `QF_LIA`/`QF_BV`/`QF_UFLIA`/`QF_AUFLIA` fragment.
fn has_unsupported_non_quant_markers(s: &str) -> bool {
    s.contains("(declare-datatypes")
        || s.contains("(declare-datatype ")
        || s.contains("FloatingPoint")
        || s.contains(" Float64")
        || s.contains(" Float32")
        || s.contains(" Real)")
        || s.contains("(fp.")
        || s.contains("(fp ")
        || s.contains("to_fp")
        || s.contains("to_real")
        || has_unsupported_array_sort(s)
        || s.contains("(Seq ")
        || s.contains(" String)")
        || s.contains("(str.")
        || s.contains("(seq.")
        || s.contains("(bvsdiv ")
        || s.contains("(bvsrem ")
        || s.contains("(bvsmod ")
        || s.contains("get-unsat-core")
        || s.contains("(push ")
        || s.contains("(push)")
        || s.contains("(pop ")
        || s.contains("(pop)")
        || s.contains("(check-sat-using")
}

/// Returns `true` if a shared SMT-LIB2 preamble (without `(check-sat)`) is eligible for
/// `taut-lean`'s certified LIA/BV/UFLIA/AUFLIA fast-path (including sound `:pattern`-guarded
/// top-level `forall` contract axioms and `int2bv` `define-fun` uninterpreted abstraction).
pub(super) fn is_preamble_eligible_for_taut_lean(preamble: &str) -> bool {
    !extract_set_logic(preamble).is_some_and(is_unsupported_logic)
        && !has_unsupported_non_quant_markers(preamble)
        && !has_exists_marker(preamble)
        && ((!has_forall_marker(preamble) && !has_bv_int_conv_marker(preamble))
            || taut_lean_ground::preamble_supports_sound_weakening(preamble))
}

/// Returns `true` if a single SMT-LIB2 goal formula is eligible for `taut-lean`.
/// Goals are negated in `(assert (not <goal>))`, so goals MUST remain strictly quantifier-free
/// and free of `int2bv`/`bv2int`/`bv2nat`.
pub(super) fn is_goal_eligible_for_taut_lean(goal: &str) -> bool {
    !has_unsupported_non_quant_markers(goal)
        && !has_bv_int_conv_marker(goal)
        && !has_exists_marker(goal)
        && !has_forall_marker(goal)
}

/// Upper bound for automatic fast-path routing under `TAUT_SMT_ENGINE=auto`: calibrated for
/// `taut-lean` M6.5 (`012fc21`) SSA definitional substitution (`smt2_preprocess`) and BV
/// minimization, unlocking large `QF_BV`/`QF_LIA`/`QF_UFLIA`/`QF_AUFLIA` kernels (e.g. `keel`,
/// `wasmvm`) while still routing pathological scripts directly to Z3 (never applied in strict
/// `TAUT_SMT_ENGINE=taut-lean` or dual-oracle `both` mode!).
const AUTO_FASTPATH_MAX_SCRIPT_BYTES: usize = 65_536;
const AUTO_FASTPATH_MAX_DECLS: usize = 384;
const AUTO_FASTPATH_MAX_BV_DECLS: usize = 256;
const AUTO_FASTPATH_MAX_ASSERTS: usize = 1_024;
const AUTO_FASTPATH_MAX_BRANCHES: usize = 96;

/// Fuel caps under `TAUT_SMT_ENGINE=auto` (`T4` / `M5.3e` / `M6.5`), preventing fallback-heavy
/// scripts from burning full `10_000` solver fuel before falling back to Z3 while preserving
/// `taut-lean`'s sub-millisecond fast-path wins and leaving strict `TautLean`, dual-oracle `Both`,
/// and explicit `TAUT_LEAN_SMT_FUEL` overrides uncapped.
#[cfg(any(not(target_arch = "wasm32"), test))]
const AUTO_SPECULATIVE_TAUT_LEAN_FUEL: u32 = 2_000;
#[cfg(any(not(target_arch = "wasm32"), test))]
const AUTO_MANDATORY_TAUT_LEAN_FUEL: u32 = 2_500;

#[cfg(any(not(target_arch = "wasm32"), test))]
fn auto_taut_lean_fuel(
    mode: SmtEngineMode,
    speculative: bool,
    env_fuel_override: bool,
) -> Option<u32> {
    if mode != SmtEngineMode::Auto || env_fuel_override {
        return None;
    }
    if speculative {
        Some(AUTO_SPECULATIVE_TAUT_LEAN_FUEL)
    } else {
        Some(AUTO_MANDATORY_TAUT_LEAN_FUEL)
    }
}

fn within_auto_fastpath_budget(script: &str, _speculative: bool) -> bool {
    if script.len() > AUTO_FASTPATH_MAX_SCRIPT_BYTES {
        return false;
    }
    let decls = script.matches("(declare-").count();
    if decls > AUTO_FASTPATH_MAX_DECLS {
        return false;
    }
    if script.contains("(_ BitVec") && decls > AUTO_FASTPATH_MAX_BV_DECLS {
        return false;
    }
    if script.matches("(assert ").count() > AUTO_FASTPATH_MAX_ASSERTS {
        return false;
    }
    let branches = script.matches("(ite ").count() + script.matches("(or ").count();
    branches <= AUTO_FASTPATH_MAX_BRANCHES
}

/// Prepares `script` for `taut-lean` under `mode`, performing sound `:pattern`-guarded `forall`
/// ground instantiation when applicable and applying the `Auto` fast-path complexity budget.
fn prepare_script_for_mode<'a>(
    script: &'a str,
    mode: SmtEngineMode,
    speculative: bool,
) -> Option<taut_lean_ground::PreparedTautLeanScript<'a>> {
    if script.matches("(check-sat)").count() != 1 {
        return None;
    }
    if extract_set_logic(script).is_some_and(is_unsupported_logic)
        || has_unsupported_non_quant_markers(script)
        || has_exists_marker(script)
    {
        return None;
    }
    let prepared = taut_lean_ground::prepare_script_for_taut_lean(script)?;
    if mode == SmtEngineMode::Auto {
        let eff = match &prepared {
            taut_lean_ground::PreparedTautLeanScript::Exact(s) => *s,
            taut_lean_ground::PreparedTautLeanScript::WeakenedUnsatOnly(s) => s.as_str(),
        };
        if !within_auto_fastpath_budget(eff, speculative) {
            return None;
        }
    }
    Some(prepared)
}

/// Returns `true` if a complete standalone SMT-LIB2 script is a single-`check-sat` query inside
/// `taut-lean`'s certified `QF_LIA`/`QF_BV`/`QF_UFLIA`/`QF_AUFLIA` (or `:pattern`-guarded `forall`)
/// fragment.
#[cfg_attr(not(test), allow(dead_code))]
pub(crate) fn is_script_eligible_for_taut_lean(script: &str) -> bool {
    prepare_script_for_mode(script, SmtEngineMode::TautLean, false).is_some()
}

/// Returns `true` if a script is eligible for `taut-lean` under the given `mode` (applying
/// fast-path complexity bounds only in `Auto` mode so `TautLean` and `Both` never skip eligible queries).
#[cfg_attr(not(test), allow(dead_code))]
pub(super) fn is_script_eligible_for_mode(
    script: &str,
    mode: SmtEngineMode,
    speculative: bool,
) -> bool {
    prepare_script_for_mode(script, mode, speculative).is_some()
}

/// Applies mode-specific VC cache segregation:
/// - `Both`: bypasses cache lookup so dual-oracle mode genuinely cross-checks EVERY query!
/// - `TautLean`: prefixes keys with `"tl:"` so strict Zero-Z3 mode never silently reuses a
///   previously cached Z3-only entry.
/// - `Auto` / `Z3`: uses the canonical `hash` key.
pub(super) fn vc_cache_key_for_mode(base_hash: &str, mode: SmtEngineMode) -> Option<String> {
    match mode {
        SmtEngineMode::Both => None,
        SmtEngineMode::TautLean => Some(format!("tl:{}", base_hash)),
        SmtEngineMode::Auto | SmtEngineMode::Z3 => Some(base_hash.to_string()),
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn discover_taut_lean_smt_bin() -> Option<PathBuf> {
    if crate::lean4::lean_worker_disabled() {
        return None;
    }

    struct CachedDiscovery {
        env_bin: Option<OsString>,
        path_env: Option<OsString>,
        resolved: Option<PathBuf>,
    }

    static DISCOVERY_CACHE: OnceLock<Mutex<Option<CachedDiscovery>>> = OnceLock::new();
    let env_bin = std::env::var_os("TAUT_LEAN_BIN");
    let path_env = std::env::var_os("PATH");

    let bin = {
        let mut guard = DISCOVERY_CACHE
            .get_or_init(|| Mutex::new(None))
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        if let Some(cached) = guard.as_ref()
            && cached.env_bin == env_bin
            && cached.path_env == path_env
        {
            cached.resolved.clone()
        } else {
            let resolved = resolve_taut_lean_bin_respecting_explicit_env(
                env_bin.as_deref(),
                path_env.as_deref(),
            );
            *guard = Some(CachedDiscovery {
                env_bin,
                path_env,
                resolved: resolved.clone(),
            });
            resolved
        }
    }?;

    if crate::lean4::is_taut_lean_smt2_unsupported(&bin) {
        return None;
    }
    Some(bin)
}

#[cfg(not(target_arch = "wasm32"))]
fn resolve_taut_lean_bin_respecting_explicit_env(
    env_bin: Option<&std::ffi::OsStr>,
    path_env: Option<&std::ffi::OsStr>,
) -> Option<PathBuf> {
    if let Some(raw) = env_bin
        && !raw.is_empty()
    {
        let pb = PathBuf::from(raw);
        let is_official_lean = pb
            .file_name()
            .and_then(|s| s.to_str())
            .is_some_and(|n| n.eq_ignore_ascii_case("lean") || n.eq_ignore_ascii_case("lean.exe"));
        if !is_official_lean {
            if pb.is_file() {
                return Some(pb);
            }
            if pb.components().count() == 1
                && let Some(pe) = path_env
                && let Some(name) = pb.to_str()
            {
                for dir in std::env::split_paths(pe) {
                    let cand = dir.join(name);
                    if cand.is_file() {
                        return Some(cand);
                    }
                }
            }
            // Explicit `TAUT_LEAN_BIN` override was set to a nonexistent path: do NOT silently
            // fall through to `PATH` (keeps tests and explicit disables 100% deterministic).
            return None;
        }
    }
    crate::lean4::find_taut_lean_bin()
}

/// Returns `true` when `taut-lean` is discoverable and has not been marked unsupported for `solve_smt2`.
#[cfg(not(target_arch = "wasm32"))]
pub(super) fn taut_lean_smt_available() -> bool {
    discover_taut_lean_smt_bin().is_some()
}

#[cfg(target_arch = "wasm32")]
pub(super) fn taut_lean_smt_available() -> bool {
    false
}

/// Normalizes raw `taut-lean` `Smt2Model` bindings into the exact user-facing `Counterexample`
/// map format produced by `parse_z3_model` (original Taut variable names, internal SSA temp
/// filtering, `__len__* -> len(...)`, `#x.../#b... -> signed i64` decimal for `SmtSort::Int`).
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn format_taut_lean_model(
    raw: &BTreeMap<String, String>,
    vars: &BTreeMap<String, SmtSort>,
) -> BTreeMap<String, String> {
    let mut result = BTreeMap::new();
    for (sym, raw_val) in raw {
        let (orig, sort): (String, SmtSort) =
            if let Some((k, &s)) = vars.iter().find(|(k, _)| smt_ident(k) == *sym) {
                if k.starts_with("__ssa_")
                    || k.starts_with("__up_")
                    || k.starts_with("__uc_")
                    || k.starts_with("__sh_")
                    || k.starts_with("__dec_entry")
                    || k.starts_with("__call_ret_")
                {
                    continue;
                }
                if let Some(rest) = k.strip_prefix("__len__") {
                    (format!("len({})", rest.replace("__", ".")), s)
                } else {
                    (k.clone(), s)
                }
            } else if let Some(rest) = sym.strip_prefix("__len__") {
                (format!("len({})", rest.replace("__", ".")), SmtSort::Int)
            } else {
                continue;
            };

        let trimmed = raw_val.trim();
        let val = if sort == SmtSort::Int
            && let Some(bits) = z3_driver::parse_smt_bitvec_u64(trimmed)
        {
            (bits as i64).to_string()
        } else if let Some(neg) = trimmed
            .strip_prefix("(- ")
            .and_then(|s| s.strip_suffix(')'))
        {
            format!("-{}", neg.trim())
        } else {
            trimmed.to_string()
        };
        result.insert(orig, val);
    }
    result
}

/// Lightweight counterexample shrinking directly on persistent `taut-lean worker` (`~0.1ms`, 0 Z3!):
/// tries `0`, `1`, `-1` for user integer/BV64 variables whose initial counterexample magnitude is `> 1`.
#[cfg(not(target_arch = "wasm32"))]
fn shrink_taut_lean_sat_model(
    bin: &Path,
    script: &str,
    vars: &BTreeMap<String, SmtSort>,
    initial_model: BTreeMap<String, String>,
) -> BTreeMap<String, String> {
    if initial_model.is_empty() {
        return initial_model;
    }
    let Some(check_pos) = script.rfind("(check-sat)") else {
        return initial_model;
    };
    let prefix = &script[..check_pos];
    let suffix = &script[check_pos..];

    let mut targets: Vec<(String, String, bool)> = Vec::new();
    for (k, v_str) in &initial_model {
        if targets.len() >= 8 {
            break;
        }
        if k.starts_with("old__") || k.starts_with("__") {
            continue;
        }
        let Ok(v) = v_str.parse::<i128>() else {
            continue;
        };
        if v == 0 {
            continue;
        }
        let smt_sym = if let Some(inner) = k.strip_prefix("len(").and_then(|s| s.strip_suffix(')')) {
            format!("__len__{}", inner.replace('.', "__"))
        } else if let Some((orig_k, sort)) = vars.iter().find(|(vk, _)| vk.as_str() == k.as_str()) {
            if *sort != SmtSort::Int {
                continue;
            }
            smt_ident(orig_k)
        } else {
            continue;
        };
        let is_bv64 = prefix.contains(&format!("(declare-const {} (_ BitVec 64))", smt_sym));
        let is_int = prefix.contains(&format!("(declare-const {} Int)", smt_sym));
        if !is_bv64 && !is_int {
            continue;
        }
        targets.push((k.clone(), smt_sym, is_bv64));
    }
    if targets.is_empty() {
        return initial_model;
    }

    let mut best = initial_model;
    let mut pinned = String::new();
    let mut probes = 0usize;

    let fmt_eq = |sym: &str, val: i128, is_bv64: bool| -> Option<String> {
        if is_bv64 {
            let v64 = i64::try_from(val).ok()?;
            Some(format!("(assert (= {} #x{:016x}))\n", sym, v64 as u64))
        } else if val < 0 {
            Some(format!("(assert (= {} (- {})))\n", sym, val.unsigned_abs()))
        } else {
            Some(format!("(assert (= {} {}))\n", sym, val))
        }
    };

    for (model_key, smt_sym, is_bv64) in &targets {
        if probes >= 16 {
            break;
        }
        let Some(mut cur) = best.get(model_key).and_then(|s| s.parse::<i128>().ok()) else {
            continue;
        };
        if cur != 0 {
            let mut cands = vec![0i128];
            if cur.unsigned_abs() > 1 {
                cands.push(1);
                cands.push(-1);
            } else if cur == -1 {
                cands.push(1);
            }
            for cand in cands {
                if probes >= 16 {
                    break;
                }
                let Some(eq_assert) = fmt_eq(smt_sym, cand, *is_bv64) else {
                    continue;
                };
                probes += 1;
                let probe_script = format!("{}{}{}{}", prefix, pinned, eq_assert, suffix);
                if let TautLeanSmtOutcome::Sat { model: raw_m, .. } =
                    crate::lean4::run_taut_lean_solve_smt2(bin, &probe_script, None)
                {
                    let fm = format_taut_lean_model(&raw_m, vars);
                    if !fm.is_empty() {
                        best = fm;
                        cur = cand;
                        break;
                    }
                }
            }
        }
        if let Some(pin) = fmt_eq(smt_sym, cur, *is_bv64) {
            pinned.push_str(&pin);
        }
    }

    best
}

#[cfg(not(target_arch = "wasm32"))]
fn assert_no_dual_oracle_contradiction_ex(
    tl: &TautLeanSmtOutcome,
    z3: &SmtOutcome,
    script: &str,
    unsat_only: bool,
) {
    let contradiction = if unsat_only {
        // Weakened ground-instantiated script: `Unsat(ground) => Unsat(orig)`, while `Sat(ground)`
        // is expected whenever finite instances did not suffice (never a soundness contradiction).
        matches!(
            (tl, z3),
            (TautLeanSmtOutcome::Unsat { .. }, SmtOutcome::Counterexample(_))
        )
    } else {
        matches!(
            (tl, z3),
            (TautLeanSmtOutcome::Unsat { .. }, SmtOutcome::Counterexample(_))
                | (TautLeanSmtOutcome::Sat { .. }, SmtOutcome::Proved)
        )
    };
    if contradiction {
        panic!(
            "TAUT_SMT_ENGINE=both SOUNDNESS CONTRADICTION (FAIL-CLOSED): taut-lean returned `{:?}` while Z3 returned `{:?}` (unsat_only={})!\n--- SMT-LIB2 ---\n{}",
            tl, z3, unsat_only, script
        );
    }
}

#[cfg(all(not(target_arch = "wasm32"), test))]
fn assert_no_dual_oracle_contradiction(
    tl: &TautLeanSmtOutcome,
    z3: &SmtOutcome,
    script: &str,
) {
    assert_no_dual_oracle_contradiction_ex(tl, z3, script, false);
}

/// Attempts to discharge/refute a single SMT-LIB2 script via `taut-lean` alone (used by `batch.rs`
/// and `Z3BatchSession` before lazily opening a Z3 daemon).
///
/// Returns `Some(SmtOutcome::Proved | SmtOutcome::Counterexample(_))` when `taut-lean` produced a
/// definitive certified/model-verified answer, or `None` when the caller should fall back to Z3
/// (or fail closed in `SmtEngineMode::TautLean`).
#[cfg(not(target_arch = "wasm32"))]
pub(super) fn try_solve_script_with_taut_lean_only(
    script: &str,
    vars: &BTreeMap<String, SmtSort>,
    fetch_model: bool,
    shrink: bool,
    speculative: bool,
) -> Option<SmtOutcome> {
    try_solve_script_with_taut_lean_only_ex(script, vars, fetch_model, shrink, speculative, false)
}

#[cfg(not(target_arch = "wasm32"))]
fn try_solve_script_with_taut_lean_only_ex(
    script: &str,
    vars: &BTreeMap<String, SmtSort>,
    fetch_model: bool,
    shrink: bool,
    speculative: bool,
    skip_z3_on_weakened_sat: bool,
) -> Option<SmtOutcome> {
    let mode = active_smt_engine();
    let Some(prepared) = prepare_script_for_mode(script, mode, speculative) else {
        TL_SMT_PREFILTER_SKIPPED.fetch_add(1, Ordering::Relaxed);
        return None;
    };
    let (eff_script, unsat_only) = match &prepared {
        taut_lean_ground::PreparedTautLeanScript::Exact(s) => (*s, false),
        taut_lean_ground::PreparedTautLeanScript::WeakenedUnsatOnly(s) => (s.as_str(), true),
    };
    let Some(bin) = discover_taut_lean_smt_bin() else {
        TL_SMT_UNAVAILABLE.fetch_add(1, Ordering::Relaxed);
        return None;
    };
    let fuel = auto_taut_lean_fuel(
        mode,
        speculative,
        std::env::var_os("TAUT_LEAN_SMT_FUEL").is_some(),
    );
    match crate::lean4::run_taut_lean_solve_smt2(&bin, eff_script, fuel) {
        TautLeanSmtOutcome::Unsat { .. } => {
            TL_SMT_PROVED.fetch_add(1, Ordering::Relaxed);
            Some(SmtOutcome::Proved)
        }
        TautLeanSmtOutcome::Sat { model, .. } => {
            if unsat_only {
                // Soundness fail-closed: `Sat` on a weakened script NEVER implies `Sat` of the
                // original query! When Stage-1 `auto_opaque` has an exact strictly-stronger Stage-2
                // body unfolding queued next (`skip_z3_on_weakened_sat`), advance straight to Stage-2
                // without wasting a redundant Z3 call; otherwise fall back cleanly to Z3.
                if skip_z3_on_weakened_sat {
                    return Some(SmtOutcome::Unknown(
                        STAGE1_WEAKENED_SAT_SENTINEL.to_string(),
                    ));
                }
                TL_SMT_UNKNOWN_FALLBACK.fetch_add(1, Ordering::Relaxed);
                return None;
            }
            TL_SMT_SAT.fetch_add(1, Ordering::Relaxed);
            if !fetch_model {
                Some(SmtOutcome::Counterexample(BTreeMap::new()))
            } else {
                let mut formatted = format_taut_lean_model(&model, vars);
                if shrink && !formatted.is_empty() {
                    formatted = shrink_taut_lean_sat_model(&bin, eff_script, vars, formatted);
                }
                Some(SmtOutcome::Counterexample(formatted))
            }
        }
        TautLeanSmtOutcome::Unknown(_) => {
            TL_SMT_UNKNOWN_FALLBACK.fetch_add(1, Ordering::Relaxed);
            None
        }
        TautLeanSmtOutcome::Unavailable(_) => {
            TL_SMT_UNAVAILABLE.fetch_add(1, Ordering::Relaxed);
            None
        }
    }
}

#[cfg(target_arch = "wasm32")]
pub(super) fn try_solve_script_with_taut_lean_only(
    _script: &str,
    _vars: &BTreeMap<String, SmtSort>,
    _fetch_model: bool,
    _shrink: bool,
    _speculative: bool,
) -> Option<SmtOutcome> {
    None
}

/// Dual-oracle cross-check for a single SMT-LIB2 script against an already-computed Z3 outcome
/// (used by `Z3BatchSession::check_goal` under `TAUT_SMT_ENGINE=both`).
#[cfg(not(target_arch = "wasm32"))]
pub(super) fn cross_check_script_with_taut_lean_both(script: &str, z3_outcome: &SmtOutcome) {
    let Some(prepared) = prepare_script_for_mode(script, SmtEngineMode::Both, false) else {
        TL_SMT_PREFILTER_SKIPPED.fetch_add(1, Ordering::Relaxed);
        return;
    };
    let (eff_script, unsat_only) = match &prepared {
        taut_lean_ground::PreparedTautLeanScript::Exact(s) => (*s, false),
        taut_lean_ground::PreparedTautLeanScript::WeakenedUnsatOnly(s) => (s.as_str(), true),
    };
    let Some(bin) = discover_taut_lean_smt_bin() else {
        TL_SMT_UNAVAILABLE.fetch_add(1, Ordering::Relaxed);
        return;
    };
    let tl = crate::lean4::run_taut_lean_solve_smt2(&bin, eff_script, None);
    assert_no_dual_oracle_contradiction_ex(&tl, z3_outcome, eff_script, unsat_only);
    match &tl {
        TautLeanSmtOutcome::Unsat { .. } => {
            TL_SMT_PROVED.fetch_add(1, Ordering::Relaxed);
            DUAL_ORACLE_CHECKED.fetch_add(1, Ordering::Relaxed);
            if *z3_outcome == SmtOutcome::Proved {
                DUAL_ORACLE_AGREEMENTS.fetch_add(1, Ordering::Relaxed);
            }
        }
        TautLeanSmtOutcome::Sat { .. } if unsat_only => {
            TL_SMT_UNKNOWN_FALLBACK.fetch_add(1, Ordering::Relaxed);
        }
        TautLeanSmtOutcome::Sat { .. } => {
            TL_SMT_SAT.fetch_add(1, Ordering::Relaxed);
            DUAL_ORACLE_CHECKED.fetch_add(1, Ordering::Relaxed);
            if matches!(z3_outcome, SmtOutcome::Counterexample(_)) {
                DUAL_ORACLE_AGREEMENTS.fetch_add(1, Ordering::Relaxed);
            }
        }
        TautLeanSmtOutcome::Unknown(_) => {
            TL_SMT_UNKNOWN_FALLBACK.fetch_add(1, Ordering::Relaxed);
        }
        TautLeanSmtOutcome::Unavailable(_) => {
            TL_SMT_UNAVAILABLE.fetch_add(1, Ordering::Relaxed);
        }
    }
}

/// Central L1 SMT-LIB2 solver chokepoint (`M5.3c`):
/// dispatches according to `TAUT_SMT_ENGINE` (`auto` | `z3` | `taut-lean` | `both`).
pub(super) fn solve_smt_script(
    script: &str,
    vars: &BTreeMap<String, SmtSort>,
    fetch_model: bool,
    shrink: bool,
    speculative: bool,
) -> SmtOutcome {
    solve_smt_script_with_opts(script, vars, fetch_model, shrink, speculative, false)
}

pub(super) fn solve_smt_script_with_opts(
    script: &str,
    vars: &BTreeMap<String, SmtSort>,
    fetch_model: bool,
    shrink: bool,
    speculative: bool,
    skip_z3_on_weakened_sat: bool,
) -> SmtOutcome {
    #[cfg(target_arch = "wasm32")]
    {
        let _ = (speculative, skip_z3_on_weakened_sat);
        record_z3_call();
        run_z3_with_options(script, vars, fetch_model, shrink)
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        match active_smt_engine() {
            SmtEngineMode::Z3 => {
                record_z3_call();
                run_z3_with_options(script, vars, fetch_model, shrink)
            }
            SmtEngineMode::Auto => {
                if let Some(out) = try_solve_script_with_taut_lean_only_ex(
                    script,
                    vars,
                    fetch_model,
                    shrink,
                    speculative,
                    skip_z3_on_weakened_sat,
                ) {
                    return out;
                }
                record_z3_call();
                run_z3_with_options(script, vars, fetch_model, shrink)
            }
            SmtEngineMode::TautLean => {
                let Some(prepared) =
                    prepare_script_for_mode(script, SmtEngineMode::TautLean, false)
                else {
                    TL_SMT_PREFILTER_SKIPPED.fetch_add(1, Ordering::Relaxed);
                    return SmtOutcome::Unknown(
                        "query uses theory/feature unsupported by `taut-lean` (`TAUT_SMT_ENGINE=taut-lean`, no Z3 fallback)"
                            .to_string(),
                    );
                };
                let (eff_script, unsat_only) = match &prepared {
                    taut_lean_ground::PreparedTautLeanScript::Exact(s) => (*s, false),
                    taut_lean_ground::PreparedTautLeanScript::WeakenedUnsatOnly(s) => {
                        (s.as_str(), true)
                    }
                };
                let Some(bin) = discover_taut_lean_smt_bin() else {
                    TL_SMT_UNAVAILABLE.fetch_add(1, Ordering::Relaxed);
                    return SmtOutcome::Unknown(
                        "`taut-lean` binary unavailable or lacks `solve_smt2` (`TAUT_SMT_ENGINE=taut-lean`, no Z3 fallback)"
                            .to_string(),
                    );
                };
                match crate::lean4::run_taut_lean_solve_smt2(&bin, eff_script, None) {
                    TautLeanSmtOutcome::Unsat { .. } => {
                        TL_SMT_PROVED.fetch_add(1, Ordering::Relaxed);
                        SmtOutcome::Proved
                    }
                    TautLeanSmtOutcome::Sat { .. } if unsat_only => {
                        if skip_z3_on_weakened_sat {
                            return SmtOutcome::Unknown(
                                STAGE1_WEAKENED_SAT_SENTINEL.to_string(),
                            );
                        }
                        TL_SMT_UNKNOWN_FALLBACK.fetch_add(1, Ordering::Relaxed);
                        SmtOutcome::Unknown(
                            "`taut-lean` returned `sat` on weakened ground-instantiated `forall` (fail-closed, no Z3 fallback)"
                                .to_string(),
                        )
                    }
                    TautLeanSmtOutcome::Sat { model, .. } => {
                        TL_SMT_SAT.fetch_add(1, Ordering::Relaxed);
                        if !fetch_model {
                            SmtOutcome::Counterexample(BTreeMap::new())
                        } else {
                            let mut formatted = format_taut_lean_model(&model, vars);
                            if shrink && !formatted.is_empty() {
                                formatted =
                                    shrink_taut_lean_sat_model(&bin, eff_script, vars, formatted);
                            }
                            SmtOutcome::Counterexample(formatted)
                        }
                    }
                    TautLeanSmtOutcome::Unknown(reason) => {
                        TL_SMT_UNKNOWN_FALLBACK.fetch_add(1, Ordering::Relaxed);
                        SmtOutcome::Unknown(format!(
                            "`taut-lean` returned `unknown` (`TAUT_SMT_ENGINE=taut-lean`, no Z3 fallback): {}",
                            reason
                        ))
                    }
                    TautLeanSmtOutcome::Unavailable(reason) => {
                        TL_SMT_UNAVAILABLE.fetch_add(1, Ordering::Relaxed);
                        SmtOutcome::Unknown(format!(
                            "`taut-lean` unavailable (`TAUT_SMT_ENGINE=taut-lean`, no Z3 fallback): {}",
                            reason
                        ))
                    }
                }
            }
            SmtEngineMode::Both => {
                record_z3_call();
                let z3_out = run_z3_with_options(script, vars, fetch_model, shrink);
                let Some(prepared) = prepare_script_for_mode(script, SmtEngineMode::Both, false)
                else {
                    TL_SMT_PREFILTER_SKIPPED.fetch_add(1, Ordering::Relaxed);
                    return z3_out;
                };
                let (eff_script, unsat_only) = match &prepared {
                    taut_lean_ground::PreparedTautLeanScript::Exact(s) => (*s, false),
                    taut_lean_ground::PreparedTautLeanScript::WeakenedUnsatOnly(s) => {
                        (s.as_str(), true)
                    }
                };
                let Some(bin) = discover_taut_lean_smt_bin() else {
                    TL_SMT_UNAVAILABLE.fetch_add(1, Ordering::Relaxed);
                    return z3_out;
                };
                let tl_out = crate::lean4::run_taut_lean_solve_smt2(&bin, eff_script, None);
                assert_no_dual_oracle_contradiction_ex(&tl_out, &z3_out, eff_script, unsat_only);
                match tl_out {
                    TautLeanSmtOutcome::Unsat { .. } => {
                        TL_SMT_PROVED.fetch_add(1, Ordering::Relaxed);
                        DUAL_ORACLE_CHECKED.fetch_add(1, Ordering::Relaxed);
                        if z3_out == SmtOutcome::Proved {
                            DUAL_ORACLE_AGREEMENTS.fetch_add(1, Ordering::Relaxed);
                        }
                        SmtOutcome::Proved
                    }
                    TautLeanSmtOutcome::Sat { .. } if unsat_only => {
                        TL_SMT_UNKNOWN_FALLBACK.fetch_add(1, Ordering::Relaxed);
                        z3_out
                    }
                    TautLeanSmtOutcome::Sat { model, .. } => {
                        TL_SMT_SAT.fetch_add(1, Ordering::Relaxed);
                        DUAL_ORACLE_CHECKED.fetch_add(1, Ordering::Relaxed);
                        if matches!(z3_out, SmtOutcome::Counterexample(_)) {
                            DUAL_ORACLE_AGREEMENTS.fetch_add(1, Ordering::Relaxed);
                            return z3_out;
                        }
                        if !fetch_model {
                            SmtOutcome::Counterexample(BTreeMap::new())
                        } else {
                            let mut formatted = format_taut_lean_model(&model, vars);
                            if shrink && !formatted.is_empty() {
                                formatted =
                                    shrink_taut_lean_sat_model(&bin, eff_script, vars, formatted);
                            }
                            SmtOutcome::Counterexample(formatted)
                        }
                    }
                    TautLeanSmtOutcome::Unknown(_) => {
                        TL_SMT_UNKNOWN_FALLBACK.fetch_add(1, Ordering::Relaxed);
                        z3_out
                    }
                    TautLeanSmtOutcome::Unavailable(_) => {
                        TL_SMT_UNAVAILABLE.fetch_add(1, Ordering::Relaxed);
                        z3_out
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn prefilter_accepts_lia_bv_uflia_auflia_and_rejects_unsupported_theories() {
        assert!(is_script_eligible_for_taut_lean(
            "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (>= x 0))\n(check-sat)\n"
        ));
        assert!(is_script_eligible_for_taut_lean(
            "(set-logic QF_BV)\n(declare-const a (_ BitVec 64))\n(assert (= a #x0000000000000000))\n(check-sat)\n"
        ));
        assert!(is_script_eligible_for_taut_lean(
            "(set-logic QF_UFLIA)\n(declare-fun f (Int) Int)\n(declare-const x Int)\n(assert (= (f x) 1))\n(check-sat)\n"
        ));
        // M5.3e widened routing: certified (Array Int Int) & (Array Int Bool), select/store/const/ite
        assert!(is_script_eligible_for_taut_lean(
            "(set-logic QF_AUFLIA)\n(declare-const a (Array Int Int))\n(declare-const i Int)\n(assert (= (select (store a i 7) i) 7))\n(check-sat)\n"
        ));
        assert!(is_script_eligible_for_taut_lean(
            "(set-logic QF_ALIA)\n(declare-const s (Array Int Bool))\n(declare-const k Int)\n(assert (select (store s k true) k))\n(check-sat)\n"
        ));
        assert!(is_script_eligible_for_taut_lean(
            "(set-logic ALL)\n(declare-const i Int)\n(assert (= (select ((as const (Array Int Int)) 0) i) 0))\n(check-sat)\n"
        ));
        assert!(is_script_eligible_for_taut_lean(
            "(set-logic ALL)\n(declare-const i Int)\n(assert (not (select ((as const (Array Int Bool)) false) i)))\n(check-sat)\n"
        ));
        // M5.3e widened routing: pow2/const bvudiv/bvurem, rotate_left/rotate_right, abs
        assert!(is_script_eligible_for_taut_lean(
            "(set-logic QF_BV)\n(declare-const x (_ BitVec 64))\n(assert (= (bvudiv x #x0000000000000008) (bvlshr x #x0000000000000003)))\n(assert (= (bvurem x #x0000000000000008) (bvand x #x0000000000000007)))\n(check-sat)\n"
        ));
        assert!(is_script_eligible_for_taut_lean(
            "(set-logic QF_BV)\n(declare-const x (_ BitVec 32))\n(assert (= ((_ rotate_right 5) ((_ rotate_left 5) x)) x))\n(check-sat)\n"
        ));
        assert!(is_script_eligible_for_taut_lean(
            "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (>= (abs x) 0))\n(check-sat)\n"
        ));
        // Pure function named `push_item` must NOT be falsely rejected as `(push)`!
        assert!(is_script_eligible_for_taut_lean(
            "(set-logic QF_LIA)\n(define-fun push_item ((x Int)) Int (+ x 1))\n(declare-const a Int)\n(assert (= (push_item a) 1))\n(check-sat)\n"
        ));
        // Unsupported constructs MUST still route cleanly to Z3 (negative controls)
        assert!(!is_script_eligible_for_taut_lean(
            "(set-logic ALL)\n(assert (forall ((x Int)) (>= x 0)))\n(check-sat)\n"
        ));
        assert!(!is_script_eligible_for_taut_lean(
            "(set-logic ALL)\n(assert (exists ((x Int)) (= x 0)))\n(check-sat)\n"
        ));
        assert!(!is_script_eligible_for_taut_lean(
            "(set-logic QF_FP)\n(declare-const f Float64)\n(check-sat)\n"
        ));
        assert!(!is_script_eligible_for_taut_lean(
            "(set-logic QF_ABV)\n(declare-const m (Array (_ BitVec 32) (_ BitVec 8)))\n(check-sat)\n"
        ));
        assert!(!is_script_eligible_for_taut_lean(
            "(set-logic ALL)\n(declare-const m (Array Int (_ BitVec 64)))\n(check-sat)\n"
        ));
        assert!(!is_script_eligible_for_taut_lean(
            "(set-logic ALL)\n(declare-const m (Array Int Real))\n(check-sat)\n"
        ));
        assert!(!is_script_eligible_for_taut_lean(
            "(set-logic ALL)\n(declare-const m (Array Int (Array Int Int)))\n(check-sat)\n"
        ));
        assert!(!is_script_eligible_for_taut_lean(
            "(set-logic ALL)\n(declare-const s (Array Bool Int))\n(check-sat)\n"
        ));
        assert!(!is_script_eligible_for_taut_lean(
            "(set-logic QF_BV)\n(declare-const a (_ BitVec 64))\n(declare-const b (_ BitVec 64))\n(assert (= (bvsdiv a b) a))\n(check-sat)\n"
        ));
        assert!(!is_script_eligible_for_taut_lean(
            "(set-logic ALL)\n(declare-datatypes ((Opt 0)) (((None) (Some (v Int)))))\n(check-sat)\n"
        ));
        assert!(!is_script_eligible_for_taut_lean(
            "(set-logic ALL)\n(declare-const x Int)\n(assert (= (bv2int ((_ int2bv 64) x)) 0))\n(check-sat)\n"
        ));
        assert!(!is_script_eligible_for_taut_lean(
            "(set-logic QF_LIA)\n(push 1)\n(check-sat)\n(pop 1)\n(check-sat)\n"
        ));
        assert!(!is_script_eligible_for_taut_lean(
            "(set-logic QF_LIA)\n(assert true)\n(check-sat-using (then simplify smt))\n"
        ));
        assert!(!is_script_eligible_for_taut_lean(
            "(set-logic QF_NIA)\n(declare-const x Int)\n(assert (= (* x x) 4))\n(check-sat)\n"
        ));
        assert!(!is_script_eligible_for_taut_lean(
            "(set-logic HORN)\n(assert true)\n(check-sat)\n"
        ));
    }

    #[test]
    fn auto_fastpath_widened_budget_accepts_branched_array_queries_and_caps_oversized() {
        // Multi-branch `(ite ...)` array-bounds query (6 branches) is now eligible in Auto mode.
        let branched_arr = "(set-logic QF_AUFLIA)\n\
            (declare-const a (Array Int Int))\n\
            (declare-const n Int)\n\
            (declare-const i Int)\n\
            (assert (and (>= i 0) (< i n)))\n\
            (assert (or (= (ite (< i n) (select a i) 0) 1) (= (ite (< i n) (select a i) 0) 2)))\n\
            (assert (or (= (ite (>= i 0) (select a i) 0) 1) (= (ite (>= i 0) (select a i) 0) 2)))\n\
            (check-sat)\n";
        assert!(is_script_eligible_for_mode(branched_arr, SmtEngineMode::Auto, false));
        assert!(is_script_eligible_for_mode(branched_arr, SmtEngineMode::Both, false));

        // Oversized branch explosion (> AUTO_FASTPATH_MAX_BRANCHES) still routes to Z3 in Auto,
        // while staying eligible in strict TautLean / dual-oracle Both modes.
        let mut huge = String::from("(set-logic QF_LIA)\n(declare-const x Int)\n");
        for k in 0..=AUTO_FASTPATH_MAX_BRANCHES {
            huge.push_str(&format!("(assert (or (= x {}) (= x {})))\n", k, k + 1));
        }
        huge.push_str("(check-sat)\n");
        assert!(!is_script_eligible_for_mode(&huge, SmtEngineMode::Auto, false));
        assert!(is_script_eligible_for_mode(&huge, SmtEngineMode::TautLean, false));
        assert!(is_script_eligible_for_mode(&huge, SmtEngineMode::Both, false));
    }

    #[test]
    fn speculative_auto_fastpath_caps_fuel_while_preserving_mandatory_and_env_override() {
        assert_eq!(
            auto_taut_lean_fuel(SmtEngineMode::Auto, true, false),
            Some(AUTO_SPECULATIVE_TAUT_LEAN_FUEL)
        );
        assert_eq!(
            auto_taut_lean_fuel(SmtEngineMode::Auto, false, false),
            Some(AUTO_MANDATORY_TAUT_LEAN_FUEL)
        );
        assert_eq!(auto_taut_lean_fuel(SmtEngineMode::TautLean, false, false), None);
        assert_eq!(auto_taut_lean_fuel(SmtEngineMode::Both, false, false), None);
        assert_eq!(auto_taut_lean_fuel(SmtEngineMode::Auto, true, true), None);
        assert_eq!(auto_taut_lean_fuel(SmtEngineMode::Auto, false, true), None);

        // Speculative linear/branched scripts within the Auto budget stay eligible so `taut-lean`
        // keeps its fast-path wins, while scripts exceeding the budget route cleanly to Z3.
        let simple = "(set-logic QF_LIA)\n\
            (declare-const i Int)\n\
            (declare-const n Int)\n\
            (assert (>= i 0))\n\
            (assert (< i n))\n\
            (check-sat)\n";
        assert!(is_script_eligible_for_mode(simple, SmtEngineMode::Auto, true));
        assert!(is_script_eligible_for_mode(simple, SmtEngineMode::TautLean, true));
        assert!(is_script_eligible_for_mode(simple, SmtEngineMode::Both, true));
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn model_formatter_matches_z3_model_conventions_for_int_bv_len_and_temps() {
        let mut vars = BTreeMap::new();
        vars.insert("p.a".to_string(), SmtSort::Int);
        vars.insert("mask".to_string(), SmtSort::Int);
        vars.insert("flag".to_string(), SmtSort::Bool);
        vars.insert("__ssa_tmp_1".to_string(), SmtSort::Int);

        let mut raw = BTreeMap::new();
        raw.insert(smt_ident("p.a"), "-5".to_string());
        raw.insert("mask".to_string(), "#xffffffffffffffff".to_string());
        raw.insert("flag".to_string(), "true".to_string());
        raw.insert("__ssa_tmp_1".to_string(), "99".to_string());
        raw.insert("__len__xs".to_string(), "3".to_string());

        let formatted = format_taut_lean_model(&raw, &vars);
        assert_eq!(formatted.get("p.a").map(String::as_str), Some("-5"));
        assert_eq!(formatted.get("mask").map(String::as_str), Some("-1"));
        assert_eq!(formatted.get("flag").map(String::as_str), Some("true"));
        assert_eq!(formatted.get("len(xs)").map(String::as_str), Some("3"));
        assert!(!formatted.contains_key("__ssa_tmp_1"));
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    #[should_panic(expected = "TAUT_SMT_ENGINE=both SOUNDNESS CONTRADICTION")]
    fn dual_oracle_panics_fail_closed_on_unsat_vs_sat_contradiction() {
        let tl = TautLeanSmtOutcome::Unsat {
            cert_kind: "omega".to_string(),
            elapsed_ms: Some(0),
        };
        let z3 = SmtOutcome::Counterexample(BTreeMap::from([("x".to_string(), "0".to_string())]));
        assert_no_dual_oracle_contradiction(&tl, &z3, "(check-sat)");
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    #[should_panic(expected = "TAUT_SMT_ENGINE=both SOUNDNESS CONTRADICTION")]
    fn dual_oracle_panics_fail_closed_on_sat_vs_unsat_contradiction() {
        let tl = TautLeanSmtOutcome::Sat {
            model: BTreeMap::from([("x".to_string(), "0".to_string())]),
            elapsed_ms: Some(0),
        };
        let z3 = SmtOutcome::Proved;
        assert_no_dual_oracle_contradiction(&tl, &z3, "(check-sat)");
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    #[should_panic(expected = "TAUT_SMT_ENGINE=both SOUNDNESS CONTRADICTION")]
    fn dual_oracle_weakened_ground_still_panics_on_unsat_vs_sat() {
        let tl = TautLeanSmtOutcome::Unsat {
            cert_kind: "smt".to_string(),
            elapsed_ms: Some(0),
        };
        let z3 = SmtOutcome::Counterexample(BTreeMap::from([("x".to_string(), "0".to_string())]));
        assert_no_dual_oracle_contradiction_ex(&tl, &z3, "(check-sat)", true);
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn dual_oracle_weakened_ground_allows_sat_vs_proved_without_false_contradiction() {
        let tl = TautLeanSmtOutcome::Sat {
            model: BTreeMap::from([("x".to_string(), "0".to_string())]),
            elapsed_ms: Some(0),
        };
        let z3 = SmtOutcome::Proved;
        // Finite ground instantiation is a sound logical weakening: `Sat(ground)` while
        // `Unsat(forall)` is expected and MUST NOT panic or be accepted as a counterexample.
        assert_no_dual_oracle_contradiction_ex(&tl, &z3, "(check-sat)", true);
    }

    #[test]
    fn pattern_forall_routing_accepts_summary_axioms_and_keeps_auto_bv_widened() {
        let pat_script = "(set-logic ALL)\n\
            (declare-fun clamp (Int) Int)\n\
            (declare-const x Int)\n\
            (assert (forall ((n Int)) (! (>= (clamp n) 0) :pattern ((clamp n)))))\n\
            (assert (not (>= (clamp x) 0)))\n\
            (check-sat)\n";
        assert!(is_script_eligible_for_taut_lean(pat_script));
        assert!(is_script_eligible_for_mode(
            pat_script,
            SmtEngineMode::Auto,
            false
        ));
        assert!(matches!(
            prepare_script_for_mode(pat_script, SmtEngineMode::Auto, false),
            Some(taut_lean_ground::PreparedTautLeanScript::WeakenedUnsatOnly(_))
        ));

        // Goal containing `forall` is negated and MUST remain ineligible in batch prefilter.
        assert!(!is_goal_eligible_for_taut_lean(
            "(forall ((n Int)) (! (>= (clamp n) 0) :pattern ((clamp n))))"
        ));

        // M6.5 SSA-substituted QF_BV scale (e.g. 200 BV decls, 200 asserts) is now eligible in Auto.
        let mut bv_ssa = String::from("(set-logic QF_BV)\n");
        for i in 0..200 {
            bv_ssa.push_str(&format!("(declare-const v{} (_ BitVec 64))\n", i));
        }
        for i in 1..200 {
            bv_ssa.push_str(&format!(
                "(assert (= v{} (bvadd v{} #x0000000000000001)))\n",
                i,
                i - 1
            ));
        }
        bv_ssa.push_str("(check-sat)\n");
        assert!(is_script_eligible_for_mode(
            &bv_ssa,
            SmtEngineMode::Auto,
            false
        ));
    }
}
