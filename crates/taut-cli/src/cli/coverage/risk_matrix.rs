//! 4-Quadrant Risk Matrix combining Dynamic Test Coverage (Layer A) and Orthogonal Formal
//! Verification Coverage (Layer B, strict `D-53`).

use super::diff::PatchCoverageSummary;
use super::report::{DynamicCoverageReport, paths_match};
use taut_verify::{FormalCoverageReport, FunctionalSpecClass, TrustBoundarySite};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RiskQuadrant {
    /// 🔴 P0: untested AND not functional-spec proved (or untested `unsafe`/FFI or has `unknown`).
    BlindSpot,
    /// 🟡 Executed by tests, but lacks functional spec or has `unknown` / `unsafe` / runtime checks.
    TestedOnly,
    /// 🟢 Safety/spec proved AND executed by tests.
    VerifiedAndTested,
    /// 🔵 Pure function/state machine proved by functional spec or Lean 4 (not yet hit by dynamic test).
    SpecProved,
}

impl RiskQuadrant {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::BlindSpot => "blind_spot",
            Self::TestedOnly => "tested_only",
            Self::VerifiedAndTested => "verified_and_tested",
            Self::SpecProved => "spec_proved",
        }
    }
}

#[derive(Debug, Clone)]
pub struct QuadrantEntry {
    pub symbol: String,
    pub module: String,
    pub file: String,
    pub start_line: usize,
    pub end_line: usize,
    pub is_pub: bool,
    pub dynamic_hits: u64,
    pub spec_class: FunctionalSpecClass,
    pub has_unsafe: bool,
    pub has_extern_call: bool,
    pub has_lean4_proof: bool,
    pub unknown_count: usize,
    pub runtime_checked_count: usize,
    pub quadrant: RiskQuadrant,
    pub reason: String,
}

#[derive(Debug, Clone, Default)]
pub struct QuadrantCounts {
    pub blind_spot: usize,
    pub tested_only: usize,
    pub verified_and_tested: usize,
    pub spec_proved: usize,
}

#[derive(Debug, Clone)]
pub struct UnifiedCoverageReport {
    pub target: String,
    pub dynamic: DynamicCoverageReport,
    pub formal: FormalCoverageReport,
    pub counts: QuadrantCounts,
    pub entries: Vec<QuadrantEntry>,
    pub untested_unsafe_sites: Vec<TrustBoundarySite>,
    pub patch: Option<PatchCoverageSummary>,
}

impl UnifiedCoverageReport {
    pub fn build(
        target: String,
        dynamic: DynamicCoverageReport,
        formal: FormalCoverageReport,
    ) -> Self {
        let mut counts = QuadrantCounts::default();
        let mut entries = Vec::with_capacity(formal.functions.len());

        for ff in &formal.functions {
            let hits = dynamic.fn_hits(&ff.file, &ff.symbol);
            let runtime_checked_count: usize = ff
                .safety_by_category
                .values()
                .map(|c| c.runtime_checked)
                .sum();
            let (quadrant, reason) = classify_function_quadrant(
                hits,
                ff.spec_class,
                ff.has_unsafe,
                ff.has_extern_call,
                ff.has_lean4_proof,
                ff.unknown_count,
                ff.refuted_count,
                runtime_checked_count,
            );
            match quadrant {
                RiskQuadrant::BlindSpot => counts.blind_spot += 1,
                RiskQuadrant::TestedOnly => counts.tested_only += 1,
                RiskQuadrant::VerifiedAndTested => counts.verified_and_tested += 1,
                RiskQuadrant::SpecProved => counts.spec_proved += 1,
            }
            entries.push(QuadrantEntry {
                symbol: ff.symbol.clone(),
                module: ff.module.clone(),
                file: ff.file.clone(),
                start_line: ff.start_line,
                end_line: ff.end_line,
                is_pub: ff.is_pub,
                dynamic_hits: hits,
                spec_class: ff.spec_class,
                has_unsafe: ff.has_unsafe,
                has_extern_call: ff.has_extern_call,
                has_lean4_proof: ff.has_lean4_proof,
                unknown_count: ff.unknown_count,
                runtime_checked_count,
                quadrant,
                reason,
            });
        }

        // Detect untested `unsafe` / `extern` trust boundary sites.
        let mut untested_unsafe_sites = Vec::new();
        for site in &formal.trust_boundaries {
            if !matches!(
                site.kind.as_str(),
                "unsafe_block" | "unsafe_fn" | "extern_call"
            ) {
                continue;
            }
            let line_hit = dynamic
                .files
                .values()
                .find(|fc| paths_match(&fc.file_path, &site.file))
                .and_then(|fc| fc.lines.get(&site.line).copied());
            let fn_hit = dynamic.fn_hits(&site.file, &site.symbol);
            let is_executed = match line_hit {
                Some(h) => h > 0,
                None => fn_hit > 0,
            };
            if !is_executed {
                untested_unsafe_sites.push(site.clone());
            }
        }

        Self {
            target,
            dynamic,
            formal,
            counts,
            entries,
            untested_unsafe_sites,
            patch: None,
        }
    }

    pub fn evaluate_gates(&self, gates: &CoverageGates) -> Vec<String> {
        let mut violations = self
            .dynamic
            .evaluate_gates(gates.min_line, gates.min_branch);
        violations.extend(
            self.formal
                .evaluate_gates(gates.max_unknown, gates.fail_on_unproved_unsafe),
        );
        if let Some(min_patch) = gates.min_patch_line {
            if let Some(ref p) = self.patch {
                if p.patch_line_pct + 1e-9 < min_patch {
                    violations.push(format!(
                        "patch coverage gate failed: patch line coverage {:.1}% ({}/{}) is below --min-patch-line {:.1}%",
                        p.patch_line_pct,
                        p.changed_exec_lines_hit,
                        p.changed_exec_lines_found,
                        min_patch
                    ));
                }
            } else {
                violations.push(
                    "patch coverage gate failed: `--min-patch-line` requires `--diff-base <git-ref>`"
                        .to_string(),
                );
            }
        }
        if gates.fail_on_untested_unsafe && !self.untested_unsafe_sites.is_empty() {
            violations.push(format!(
                "safety gate failed: {} untested `unsafe`/FFI site(s) detected (--fail-on-untested-unsafe)",
                self.untested_unsafe_sites.len()
            ));
        }
        violations
    }
}

#[derive(Debug, Clone, Default)]
pub struct CoverageGates {
    pub min_line: Option<f64>,
    pub min_branch: Option<f64>,
    pub min_patch_line: Option<f64>,
    pub max_unknown: Option<usize>,
    pub fail_on_untested_unsafe: bool,
    pub fail_on_unproved_unsafe: bool,
}

#[allow(clippy::too_many_arguments)]
fn classify_function_quadrant(
    hits: u64,
    spec_class: FunctionalSpecClass,
    has_unsafe: bool,
    has_extern_call: bool,
    has_lean4_proof: bool,
    unknown_count: usize,
    refuted_count: usize,
    runtime_checked_count: usize,
) -> (RiskQuadrant, String) {
    if hits == 0 {
        if has_unsafe || has_extern_call {
            return (
                RiskQuadrant::BlindSpot,
                "untested function containing `unsafe`/FFI boundary".into(),
            );
        }
        if unknown_count > 0 || refuted_count > 0 {
            return (
                RiskQuadrant::BlindSpot,
                format!(
                    "untested function with {} unknown / {} refuted obligation(s)",
                    unknown_count, refuted_count
                ),
            );
        }
        if spec_class == FunctionalSpecClass::FunctionalSpecProved {
            let tag = if has_lean4_proof {
                "proved by Lean 4 functional spec"
            } else {
                "proved by explicit functional spec (`requires`/`ensures`/`where`)"
            };
            return (RiskQuadrant::SpecProved, tag.into());
        }
        return (
            RiskQuadrant::BlindSpot,
            "untested function without functional specification".into(),
        );
    }

    // Executed by dynamic tests (`hits > 0`):
    if unknown_count > 0 || refuted_count > 0 {
        return (
            RiskQuadrant::TestedOnly,
            format!(
                "executed ({}x) but has {} unknown / {} refuted obligation(s)",
                hits, unknown_count, refuted_count
            ),
        );
    }
    if has_unsafe || has_extern_call {
        return (
            RiskQuadrant::TestedOnly,
            format!(
                "executed ({}x) but crosses `unsafe`/FFI trust boundary without functional proof",
                hits
            ),
        );
    }
    if spec_class == FunctionalSpecClass::FunctionalSpecProved {
        return (
            RiskQuadrant::VerifiedAndTested,
            format!("functional spec proved and tested ({}x)", hits),
        );
    }
    if runtime_checked_count > 0 {
        return (
            RiskQuadrant::TestedOnly,
            format!(
                "executed ({}x) without functional spec ({} runtime-checked safety site(s))",
                hits, runtime_checked_count
            ),
        );
    }
    (
        RiskQuadrant::VerifiedAndTested,
        format!("safety proved (0 runtime checks) and tested ({}x)", hits),
    )
}
