//! Unified 4-Layer Test Coverage + Orthogonal Formal Verification Coverage (`taut coverage` and
//! `taut test --coverage`).

pub(crate) mod diff;
pub(crate) mod formatters;
pub(crate) mod report;
pub(crate) mod risk_matrix;

use super::common::verify_program_cached;
use super::run_test::{ExecBackend, discover_target_packages, execute_package_tests};
use diff::{PatchCoverageSummary, PatchDiffMap};
use report::DynamicCoverageReport;
use risk_matrix::{CoverageGates, UnifiedCoverageReport};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use taut_lower::coverage::{InstrumentOptions, instrument_program_for_coverage};
use taut_pkg::load_program_for_test;
use taut_syntax::Item;
use taut_verify::{
    FormalCoverageOptions, FormalCoverageReport, FunctionalSpecSummary, SAFETY_CATEGORIES,
    SafetyCategoryCounts, TrustBoundarySummary, build_formal_coverage_report,
};

fn write_output_file(path: &Path, content: &str, label: &str) -> Result<(), String> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create dir for {} `{}`: {}", label, path.display(), e))?;
    }
    fs::write(path, content)
        .map_err(|e| format!("failed to write {} `{}`: {}", label, path.display(), e))
}

/// Merge multiple per-package [`FormalCoverageReport`]s cleanly without ever summing heterogeneous
/// proof layers (`D-53`).
pub(crate) fn merge_formal_reports(
    target: String,
    reports: Vec<FormalCoverageReport>,
) -> FormalCoverageReport {
    let mut safety = BTreeMap::new();
    for &cat in SAFETY_CATEGORIES {
        safety.insert(cat.to_string(), SafetyCategoryCounts::default());
    }
    let mut fn_sum = FunctionalSpecSummary::default();
    let mut tb_sum = TrustBoundarySummary::default();
    let mut trust_set = BTreeSet::new();
    let mut modules_map = BTreeMap::new();
    let mut functions_map = BTreeMap::new();
    let mut file_line_badges: BTreeMap<String, BTreeMap<usize, BTreeSet<String>>> = BTreeMap::new();
    let mut total_unknown = 0usize;
    let mut unproved_unsafe_count = 0usize;

    for r in reports {
        for f in r.functions {
            let key = (f.file.clone(), f.start_line, f.symbol.clone());
            if functions_map.contains_key(&key) {
                continue;
            }
            for (cat, c) in &f.safety_by_category {
                safety.entry(cat.clone()).or_default().add_assign(c);
            }
            fn_sum.total_functions += 1;
            if f.has_domain_theorem_pin {
                fn_sum.domain_theorem_pinned += 1;
            }
            match f.spec_class {
                taut_verify::FunctionalSpecClass::FunctionalSpecProved => {
                    fn_sum.functional_spec_proved += 1;
                    fn_sum.postcondition_proved += 1;
                }
                taut_verify::FunctionalSpecClass::PreconditionOnly => {
                    fn_sum.precondition_only += 1;
                }
                taut_verify::FunctionalSpecClass::SafetyOnlyProved => {
                    fn_sum.safety_only_proved += 1;
                    fn_sum.safety_only += 1;
                }
                taut_verify::FunctionalSpecClass::Unverified => {
                    fn_sum.unverified += 1;
                }
            }
            total_unknown += f.unknown_count;
            if f.has_unsafe && (!f.has_explicit_spec || f.unknown_count > 0 || f.refuted_count > 0) {
                unproved_unsafe_count += 1;
            }
            let fl = file_line_badges.entry(f.file.clone()).or_default();
            for (ln, bs) in &f.line_badges {
                let s = fl.entry(*ln).or_default();
                for b in bs {
                    s.insert(b.clone());
                }
            }
            functions_map.insert(key, f);
        }
        for m in r.modules {
            modules_map.entry(m.module.clone()).or_insert(m);
        }
        for tb in r.trust_boundaries {
            if trust_set.insert(tb.clone()) {
                match tb.kind.as_str() {
                    "unsafe_block" => tb_sum.unsafe_blocks += 1,
                    "unsafe_fn" => tb_sum.unsafe_fns += 1,
                    "extern_decl" => tb_sum.extern_decls += 1,
                    "extern_call" => tb_sum.extern_calls += 1,
                    "verify_opaque" => tb_sum.verify_opaque += 1,
                    "verify_assume" => tb_sum.verify_assume += 1,
                    "model_check_safety" => tb_sum.model_check_safety += 1,
                    "model_check_negative_control" => tb_sum.model_check_negative_controls += 1,
                    _ => {}
                }
            }
        }
    }

    let file_line_badges_out: BTreeMap<String, BTreeMap<usize, Vec<String>>> = file_line_badges
        .into_iter()
        .map(|(f, lines)| {
            (
                f,
                lines
                    .into_iter()
                    .map(|(ln, set)| (ln, set.into_iter().collect()))
                    .collect(),
            )
        })
        .collect();

    let mut lean4_receipt_states = taut_verify::LeanReceiptStateCounts::default();
    for f in functions_map.values() {
        lean4_receipt_states.increment(f.lean4_receipt_state);
    }

    FormalCoverageReport {
        schema_version: taut_verify::FORMAL_COVERAGE_SCHEMA_VERSION,
        format: taut_verify::FORMAL_COVERAGE_FORMAT.to_string(),
        d53_non_conflating: true,
        target,
        safety_by_category: safety,
        functional_spec_summary: fn_sum,
        lean4_receipt_states,
        trust_boundary_summary: tb_sum,
        trust_boundaries: trust_set.into_iter().collect(),
        modules: modules_map.into_values().collect(),
        functions: functions_map.into_values().collect(),
        total_unknown,
        unproved_unsafe_count,
        file_line_badges: file_line_badges_out,
    }
}

/// Entry point for unified `taut coverage <path> [OPTIONS]`.
pub(crate) fn cmd_coverage(args: &[String]) -> ExitCode {
    let mut targets: Vec<(String, bool)> = Vec::new();
    let mut filter = String::new();
    let mut exact = false;
    let mut recursive = false;
    let mut workspace_mode = false;
    let mut check_leaks = true;
    let mut include_std = false;
    let mut backend = ExecBackend::Auto;

    let mut diff_base: Option<String> = None;
    let mut lcov_out: Option<PathBuf> = None;
    let mut sarif_out: Option<PathBuf> = None;
    let mut md_out: Option<PathBuf> = None;
    let mut html_out: Option<PathBuf> = None;
    let mut json_out: Option<PathBuf> = None;
    let mut badge_out: Option<PathBuf> = None;
    let mut gates = CoverageGates::default();

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "-r" | "--recursive" => {
                recursive = true;
                i += 1;
            }
            "--workspace" => {
                workspace_mode = true;
                i += 1;
            }
            "--exact" => {
                exact = true;
                i += 1;
            }
            "--no-leak-check" => {
                check_leaks = false;
                i += 1;
            }
            "--include-std" => {
                include_std = true;
                i += 1;
            }
            "--fail-on-untested-unsafe" => {
                gates.fail_on_untested_unsafe = true;
                i += 1;
            }
            "--fail-on-unproved-unsafe" => {
                gates.fail_on_unproved_unsafe = true;
                i += 1;
            }
            "--backend" if i + 1 < args.len() => {
                match ExecBackend::parse(&args[i + 1]) {
                    Ok(b) => backend = b,
                    Err(e) => {
                        eprintln!("error: {}", e);
                        return ExitCode::from(2);
                    }
                }
                i += 2;
            }
            s if s.starts_with("--backend=") => {
                match ExecBackend::parse(&s["--backend=".len()..]) {
                    Ok(b) => backend = b,
                    Err(e) => {
                        eprintln!("error: {}", e);
                        return ExitCode::from(2);
                    }
                }
                i += 1;
            }
            "--filter" | "-f" if i + 1 < args.len() => {
                filter = args[i + 1].clone();
                i += 2;
            }
            "--diff-base" if i + 1 < args.len() => {
                diff_base = Some(args[i + 1].clone());
                i += 2;
            }
            "--lcov-out" if i + 1 < args.len() => {
                lcov_out = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--sarif-out" if i + 1 < args.len() => {
                sarif_out = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--md-out" if i + 1 < args.len() => {
                md_out = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--html-out" if i + 1 < args.len() => {
                html_out = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--json-out" if i + 1 < args.len() => {
                json_out = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--badge-out" if i + 1 < args.len() => {
                badge_out = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--min-line" if i + 1 < args.len() => {
                match args[i + 1].parse::<f64>() {
                    Ok(v) if (0.0..=100.0).contains(&v) => gates.min_line = Some(v),
                    _ => {
                        eprintln!("error: `--min-line` expects a percentage in 0..=100");
                        return ExitCode::from(2);
                    }
                }
                i += 2;
            }
            "--min-branch" if i + 1 < args.len() => {
                match args[i + 1].parse::<f64>() {
                    Ok(v) if (0.0..=100.0).contains(&v) => gates.min_branch = Some(v),
                    _ => {
                        eprintln!("error: `--min-branch` expects a percentage in 0..=100");
                        return ExitCode::from(2);
                    }
                }
                i += 2;
            }
            "--min-patch-line" if i + 1 < args.len() => {
                match args[i + 1].parse::<f64>() {
                    Ok(v) if (0.0..=100.0).contains(&v) => gates.min_patch_line = Some(v),
                    _ => {
                        eprintln!("error: `--min-patch-line` expects a percentage in 0..=100");
                        return ExitCode::from(2);
                    }
                }
                i += 2;
            }
            "--max-unknown" if i + 1 < args.len() => {
                match args[i + 1].parse::<usize>() {
                    Ok(n) => gates.max_unknown = Some(n),
                    Err(_) => {
                        eprintln!("error: `--max-unknown` expects a non-negative integer");
                        return ExitCode::from(2);
                    }
                }
                i += 2;
            }
            "./..." => {
                targets.push((".".into(), true));
                i += 1;
            }
            other if !other.starts_with('-') => {
                if let Some(prefix) = other.strip_suffix("/...") {
                    targets.push((
                        if prefix.is_empty() { ".".into() } else { prefix.into() },
                        true,
                    ));
                } else {
                    targets.push((other.to_string(), false));
                }
                i += 1;
            }
            other => {
                eprintln!(
                    "unknown option `{}` for `taut coverage` (run `taut coverage --help`)",
                    other
                );
                return ExitCode::from(2);
            }
        }
    }

    if targets.is_empty() {
        targets.push((".".to_string(), recursive));
    }
    let display_target = targets
        .first()
        .map(|(t, _)| t.clone())
        .unwrap_or_else(|| ".".to_string());

    let packages = match discover_target_packages(&targets, workspace_mode, recursive) {
        Ok(ps) => ps,
        Err(e) => {
            eprintln!("error: {}", e);
            return ExitCode::from(1);
        }
    };

    let patch_diff = if let Some(ref base_ref) = diff_base {
        let probe_path = packages
            .first()
            .map(|p| p.as_path())
            .unwrap_or_else(|| Path::new("."));
        match PatchDiffMap::from_git_diff(probe_path, base_ref) {
            Ok(d) => Some(d),
            Err(e) => {
                eprintln!("error: {}", e);
                return ExitCode::from(1);
            }
        }
    } else {
        None
    };

    let checked_overflow = std::env::var("TAUT_UNCHECKED_OVERFLOW").as_deref() != Ok("1");
    let inst_opts = InstrumentOptions {
        include_std,
        include_test_files: false,
    };
    let mut dynamic_report = DynamicCoverageReport::default();
    let mut formal_reports: Vec<FormalCoverageReport> = Vec::new();
    let mut total_passed = 0usize;
    let mut total_failed = 0usize;
    let mut verify_failed = false;

    for pkg in &packages {
        let prog = match load_program_for_test(pkg) {
            Ok(p) => p,
            Err(e) => {
                eprintln!("FAIL `{}`: {}", pkg.display(), e);
                total_failed += 1;
                verify_failed = true;
                continue;
            }
        };
        let report = verify_program_cached(&prog).0;
        let formal_pkg = build_formal_coverage_report(
            &prog,
            &report,
            &FormalCoverageOptions {
                target: pkg.display().to_string(),
                include_std,
                include_test_files: false,
            },
        );
        formal_reports.push(formal_pkg);

        let (inst_prog, site_map) = instrument_program_for_coverage(&prog, &inst_opts);

        if !report.ok {
            eprintln!("FAIL-CLOSED: verification failed for `{}`.", pkg.display());
            for d in &report.diagnostics {
                let fname = prog
                    .source_files
                    .get(d.span.file_id as usize)
                    .map(|s| s.as_str())
                    .unwrap_or("<input>");
                eprintln!(
                    "  error[{}] {}:{}:{}: {}",
                    d.code, fname, d.span.line, d.span.col, d.message
                );
            }
            verify_failed = true;
            // Still record 0-hit dynamic sites so SARIF/JSON/HTML report unverified/untested areas.
            dynamic_report.merge_package_counts(&site_map, &BTreeMap::new());
            continue;
        }

        let all_tests: Vec<String> = prog
            .items
            .iter()
            .filter_map(|it| match it {
                Item::Fn(f) if f.is_test => Some(f.name.clone()),
                _ => None,
            })
            .collect();
        let selected: Vec<String> = all_tests
            .iter()
            .filter(|n| {
                if filter.is_empty() {
                    true
                } else if exact {
                    n.as_str() == filter.as_str()
                } else {
                    n.contains(&filter)
                }
            })
            .cloned()
            .collect();

        if selected.is_empty() {
            // Preserve 0-hit production functions/lines in the denominator!
            dynamic_report.merge_package_counts(&site_map, &BTreeMap::new());
            continue;
        }

        let raw_counts = execute_package_tests(
            pkg,
            inst_prog,
            &report,
            &selected,
            backend,
            check_leaks,
            checked_overflow,
            true,
            &mut total_passed,
            &mut total_failed,
        )
        .unwrap_or_default();
        dynamic_report.merge_package_counts(&site_map, &raw_counts);
    }

    let merged_formal = merge_formal_reports(display_target.clone(), formal_reports);
    let mut unified = UnifiedCoverageReport::build(display_target.clone(), dynamic_report, merged_formal);
    if let Some(ref diff) = patch_diff {
        unified.patch = Some(PatchCoverageSummary::compute(diff, &unified.dynamic, &unified));
    }

    let gate_violations = unified.evaluate_gates(&gates);

    if let Some(ref p) = lcov_out {
        if let Err(e) = write_output_file(p, &unified.dynamic.render_lcov(&display_target), "LCOV") {
            eprintln!("error: {}", e);
            return ExitCode::from(1);
        }
    }
    if let Some(ref p) = sarif_out {
        if let Err(e) = write_output_file(p, &formatters::render_sarif(&unified), "SARIF") {
            eprintln!("error: {}", e);
            return ExitCode::from(1);
        }
    }
    if let Some(ref p) = md_out {
        if let Err(e) = write_output_file(p, &formatters::render_markdown(&unified), "Markdown") {
            eprintln!("error: {}", e);
            return ExitCode::from(1);
        }
    }
    if let Some(ref p) = html_out {
        if let Err(e) = write_output_file(p, &formatters::render_dual_gutter_html(&unified), "HTML") {
            eprintln!("error: {}", e);
            return ExitCode::from(1);
        }
    }
    if let Some(ref p) = json_out {
        if let Err(e) = write_output_file(
            p,
            &formatters::render_unified_json(&unified, &gate_violations),
            "JSON",
        ) {
            eprintln!("error: {}", e);
            return ExitCode::from(1);
        }
    }
    if let Some(ref p) = badge_out {
        if let Err(e) = write_output_file(p, &formatters::render_shields_badge(&unified), "badge") {
            eprintln!("error: {}", e);
            return ExitCode::from(1);
        }
    }

    print!("{}", formatters::render_terminal_summary(&unified));
    if !gate_violations.is_empty() {
        for v in &gate_violations {
            eprintln!("error: {}", v);
        }
    }

    if !verify_failed && total_failed == 0 && gate_violations.is_empty() {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}
