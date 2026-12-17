use super::common::{
    disk_cache_enabled, emit_comptime_artifacts_to_dir_checked, emit_sarif_report,
    format_rich_diagnostic, format_rich_warning, load_and_parse, modelcheck_program_cached,
};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use taut_syntax::Item;
use taut_verify::{
    ProofTier, export_kernel_proof_bundle_with_witnesses,
    export_program_quint_specs, export_program_tla_specs, export_quint_specs, export_tla_specs,
    run_all_protocol_checks,
};

pub(crate) fn cmd_check(args: &[String]) -> ExitCode {
    let smt_before = taut_verify::smt_engine_stats();
    let (_, z3_cs_before, _, _) = taut_verify::z3_query_stats();
    let (z3_sp_before, _) = taut_verify::z3_pool_stats();
    let mut seen_artifacts: BTreeMap<String, String> = BTreeMap::new();
    let code = cmd_check_with_artifact_tracker(args, &mut seen_artifacts);
    if std::env::var("TAUT_SMT_STATS").as_deref() == Ok("1") {
        let d = taut_verify::smt_engine_stats().delta_since(smt_before);
        let (_, z3_cs_after, _, _) = taut_verify::z3_query_stats();
        let (z3_sp_after, _) = taut_verify::z3_pool_stats();
        eprintln!(
            "{}",
            d.format_stats_line(
                z3_cs_after.saturating_sub(z3_cs_before),
                z3_sp_after.saturating_sub(z3_sp_before),
            )
        );
    }
    code
}

fn cmd_check_with_artifact_tracker(
    args: &[String],
    seen_artifacts: &mut BTreeMap<String, String>,
) -> ExitCode {
    let mut files: Vec<&str> = Vec::new();
    let mut emit_proofs: Option<PathBuf> = None;
    let mut emit_artifacts: Option<PathBuf> = None;
    let mut export_lean4: Option<PathBuf> = None;
    let mut emit_repro_test: Option<PathBuf> = None;
    let mut receipt_out: Option<PathBuf> = None;
    let mut emit_meta: Option<PathBuf> = None;
    let mut prewarm_std_cache: Option<PathBuf> = None;
    let mut target_spec: Option<String> = None;
    let mut formal_coverage = false;
    let mut formal_coverage_format = "summary".to_string();
    let mut formal_coverage_out: Option<PathBuf> = None;
    let mut max_unknown: Option<usize> = None;
    let mut fail_on_unproved_unsafe = false;
    let mut trust_report = false;
    let mut trust_report_json: Option<PathBuf> = None;
    let mut spec_mutate = false;
    let mut spec_mutate_min_score: Option<usize> = None;
    let mut autoharness = false;
    let mut audit_specs = false;
    let mut strict_audit_specs = false;
    let mut format = "text".to_string();
    let as_json = args.iter().any(|a| a == "--json");
    let profile_proofs = args.iter().any(|a| a == "--profile-proofs");
    let profile_compile = args.iter().any(|a| a == "--profile-compile");
    let report_traps = args.iter().any(|a| a == "--report-traps");
    let verbose_std = args.iter().any(|a| a == "--verbose-std");
    let print_dep_graph = args.iter().any(|a| a == "--print-dep-graph");
    let workspace_mode = args.iter().any(|a| a == "--workspace");
    let include_tests = args.iter().any(|a| a == "--tests");
    let mir_verify_mode = args.iter().any(|a| a == "--mir-verify")
        || std::env::var("TAUT_MIR_VERIFY").as_deref() == Ok("1");
    let strict_wired_mode = args.iter().any(|a| a == "--strict-wired")
        || std::env::var("TAUT_STRICT_WIRED").as_deref() == Ok("1");
    let no_meta_cache = args.iter().any(|a| a == "--no-meta-cache")
        || taut_verify::meta_cache_disabled();
    let warn_redundant_checks = args.iter().any(|a| a == "--warn-redundant-checks");
    let paranoid_mode = args.iter().any(|a| a == "--paranoid");
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--emit-proofs" if i + 1 < args.len() => {
                emit_proofs = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--emit-artifacts" if i + 1 < args.len() => {
                emit_artifacts = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            s if s.starts_with("--emit-artifacts=") => {
                emit_artifacts = Some(PathBuf::from(&s["--emit-artifacts=".len()..]));
                i += 1;
            }
            "--export-lean4" if i + 1 < args.len() => {
                export_lean4 = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--emit-repro-test" if i + 1 < args.len() => {
                emit_repro_test = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--receipt-out" if i + 1 < args.len() => {
                receipt_out = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--emit-meta" if i + 1 < args.len() => {
                emit_meta = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--prewarm-std-cache" if i + 1 < args.len() => {
                prewarm_std_cache = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--format" if i + 1 < args.len() => {
                format = args[i + 1].clone();
                i += 2;
            }
            "--target" if i + 1 < args.len() => {
                target_spec = Some(args[i + 1].clone());
                i += 2;
            }
            "--formal-coverage" => {
                formal_coverage = true;
                i += 1;
            }
            "--formal-coverage-format" if i + 1 < args.len() => {
                formal_coverage = true;
                let fmt = args[i + 1].clone();
                if !matches!(fmt.as_str(), "summary" | "json" | "markdown" | "md") {
                    eprintln!(
                        "error: invalid `--formal-coverage-format` `{}` (expected summary|json|markdown)",
                        fmt
                    );
                    return ExitCode::from(2);
                }
                formal_coverage_format = fmt;
                i += 2;
            }
            "--formal-coverage-out" if i + 1 < args.len() => {
                formal_coverage = true;
                formal_coverage_out = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--max-unknown" if i + 1 < args.len() => {
                formal_coverage = true;
                match args[i + 1].parse::<usize>() {
                    Ok(n) => max_unknown = Some(n),
                    Err(_) => {
                        eprintln!("error: `--max-unknown` expects a non-negative integer");
                        return ExitCode::from(2);
                    }
                }
                i += 2;
            }
            "--fail-on-unproved-unsafe" => {
                formal_coverage = true;
                fail_on_unproved_unsafe = true;
                i += 1;
            }
            "--trust-report" => {
                trust_report = true;
                i += 1;
            }
            "--trust-report-json" if i + 1 < args.len() => {
                trust_report = true;
                trust_report_json = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--spec-mutate" => {
                spec_mutate = true;
                i += 1;
            }
            "--spec-mutate-min-score" if i + 1 < args.len() => {
                spec_mutate = true;
                match args[i + 1].parse::<usize>() {
                    Ok(n) if n <= 100 => spec_mutate_min_score = Some(n),
                    _ => {
                        eprintln!("error: `--spec-mutate-min-score` expects an integer in 0..=100");
                        return ExitCode::from(2);
                    }
                }
                i += 2;
            }
            "--autoharness" => {
                autoharness = true;
                i += 1;
            }
            "--audit-specs" => {
                audit_specs = true;
                i += 1;
            }
            "--strict" => {
                strict_audit_specs = true;
                i += 1;
            }
            "--json" | "--profile-proofs" | "--profile-compile" | "--report-traps" | "--verbose-std" | "--print-dep-graph" | "--workspace" | "--tests" | "--mir-verify" | "--strict-wired" | "--no-meta-cache" | "--warn-redundant-checks" | "--paranoid" => i += 1,
            s if !s.starts_with('-') => {
                files.push(s);
                i += 1;
            }
            other => {
                eprintln!("unknown option `{}` for `taut check` (run `taut check --help`)", other);
                return ExitCode::from(2);
            }
        }
    }
    if let Some(out_dir) = prewarm_std_cache {
        return cmd_prewarm_std_cache(&out_dir, target_spec.as_deref());
    }
    if workspace_mode {
        let start = Path::new(files.first().copied().unwrap_or("."));
        let members = match taut_pkg::resolve_workspace_member_dirs(start) {
            Ok(ms) => ms,
            Err(e) => {
                eprintln!("error: {}", e);
                return ExitCode::from(1);
            }
        };
        let mut all_ok = true;
        let forwarded: Vec<String> = args
            .iter()
            .filter(|a| a.as_str() != "--workspace" && !files.contains(&a.as_str()))
            .cloned()
            .collect();
        for m in &members {
            let mut m_args = vec![m.to_string_lossy().to_string()];
            m_args.extend(forwarded.iter().cloned());
            if cmd_check_with_artifact_tracker(&m_args, seen_artifacts) != ExitCode::SUCCESS {
                all_ok = false;
            }
        }
        return if all_ok { ExitCode::SUCCESS } else { ExitCode::from(1) };
    }
    if files.len() > 1 {
        let mut flag_args: Vec<String> = Vec::new();
        let mut j = 0usize;
        while j < args.len() {
            match args[j].as_str() {
                "--emit-proofs" | "--emit-artifacts" | "--export-lean4" | "--emit-repro-test" | "--receipt-out" | "--emit-meta" | "--format" | "--target" | "--formal-coverage-format" | "--formal-coverage-out" | "--max-unknown" | "--trust-report-json" | "--spec-mutate-min-score" if j + 1 < args.len() => {
                    flag_args.push(args[j].clone());
                    flag_args.push(args[j + 1].clone());
                    j += 2;
                }
                s if s.starts_with('-') => {
                    flag_args.push(args[j].clone());
                    j += 1;
                }
                _ => {
                    j += 1;
                }
            }
        }
        let mut all_ok = true;
        for f in &files {
            let mut f_args = vec![(*f).to_string()];
            f_args.extend(flag_args.iter().cloned());
            if cmd_check_with_artifact_tracker(&f_args, seen_artifacts) != ExitCode::SUCCESS {
                all_ok = false;
            }
        }
        return if all_ok { ExitCode::SUCCESS } else { ExitCode::from(1) };
    }
    let Some(file) = files.first().copied() else {
        if Path::new("taut.toml").is_file() {
            if let Ok(members) = taut_pkg::resolve_workspace_member_dirs(Path::new(".")) {
                let mut all_ok = true;
                for m in &members {
                    let mut m_args = vec![m.to_string_lossy().to_string()];
                    m_args.extend(args.iter().cloned());
                    if cmd_check_with_artifact_tracker(&m_args, seen_artifacts) != ExitCode::SUCCESS {
                        all_ok = false;
                    }
                }
                return if all_ok { ExitCode::SUCCESS } else { ExitCode::from(1) };
            }
            let mut cur_args = vec![".".to_string()];
            cur_args.extend(args.iter().cloned());
            return cmd_check_with_artifact_tracker(&cur_args, seen_artifacts);
        }
        eprintln!("usage: taut check [file.taut|pkg_dir]... [--tests] [--workspace] [--json] [--print-dep-graph] [--profile-proofs] [--profile-compile] [--report-traps] [--trust-report] [--trust-report-json <out.json>] [--spec-mutate] [--audit-specs [--strict]] [--autoharness] [--warn-redundant-checks] [--verbose-std] [--no-meta-cache] [--prewarm-std-cache <out_dir>] [--format text|json|sarif] [--emit-proofs <dir>] [--emit-artifacts <dir>] [--export-lean4 <dir>] [--emit-repro-test <out.taut>] [--emit-meta <out.tautmeta>]");
        return ExitCode::from(2);
    };

    let t_total = std::time::Instant::now();
    taut_verify::rss_profile::checkpoint("cli:start");
    let t_load = std::time::Instant::now();
    if let Some(ref ts) = target_spec {
        taut_syntax::set_active_target_cfg(Some(taut_syntax::TargetCfg::from_target_str(ts)));
    }
    let prog = match if include_tests {
        taut_pkg::load_program_for_test(Path::new(file))
    } else {
        load_and_parse(file)
    } {
        Ok(p) => {
            if target_spec.is_some() {
                taut_syntax::set_active_target_cfg(None);
            }
            p
        }
        Err(e) => {
            if target_spec.is_some() {
                taut_syntax::set_active_target_cfg(None);
            }
            eprintln!("error: {}", e);
            return ExitCode::from(1);
        }
    };
    let load_parse_ms = t_load.elapsed().as_secs_f64() * 1000.0;
    taut_pkg::clear_parsed_ast_cache();
    taut_verify::rss_profile::release_allocator_memory();
    taut_verify::rss_profile::checkpoint("cli:after_load_and_parse");
    let target_is_std = taut_verify::canonical_std_rel_path(file).is_some()
        || file == "std"
        || file.ends_with("/std")
        || file.ends_with("\\std");
    let show_std_proofs = verbose_std || target_is_std;

    let dep_graph_opt = if print_dep_graph {
        match taut_pkg::build_program_dep_graph(&prog) {
            Ok(g) => {
                if !as_json && format != "json" && format != "sarif" {
                    print!("{}", g.format_text(show_std_proofs));
                }
                Some(g)
            }
            Err(e) => {
                eprintln!("error: {}", e);
                return ExitCode::from(1);
            }
        }
    } else {
        None
    };

    let use_disk_cache = !mir_verify_mode
        && !strict_wired_mode
        && emit_proofs.is_none()
        && emit_repro_test.is_none()
        && disk_cache_enabled();
    let use_meta_cache = !no_meta_cache
        && !mir_verify_mode
        && !strict_wired_mode
        && emit_proofs.is_none()
        && emit_repro_test.is_none()
        && disk_cache_enabled();
    let summary_only = !profile_proofs
        && !report_traps
        && !as_json
        && format != "json"
        && !formal_coverage
        && !trust_report
        && !spec_mutate
        && !autoharness
        && !audit_specs
        && !paranoid_mode;
    if emit_proofs.is_some() || paranoid_mode {
        taut_verify::begin_proof_recording();
    }
    let (fn_hits_before, fn_misses_before) = taut_verify::db::fn_cache_stats();
    let smt_stats_before = taut_verify::smt_engine_stats();
    let t_start = std::time::Instant::now();
    let mut mir_summary: Option<taut_verify::HybridVerifySummary> = None;
    let (report, disk_cache_hit) = if mir_verify_mode {
        let mut cfg = taut_verify::CheckConfig::default();
        cfg.warn_redundant_checks = warn_redundant_checks;
        let (rep, msum) = taut_verify::verify_program_hybrid_with_config(&prog, cfg);
        mir_summary = Some(msum);
        (rep, false)
    } else if use_meta_cache && summary_only {
        let mut cfg = taut_verify::CheckConfig::for_cli_with_meta(true, true);
        cfg.warn_redundant_checks = warn_redundant_checks;
        let rep = taut_verify::check_program_with_config(&prog, cfg);
        let all_hit = rep.meta_stats.all_packages_hit;
        (rep, all_hit)
    } else if paranoid_mode {
        let mut cfg = taut_verify::CheckConfig::for_cli();
        cfg.bypass_fn_cache = true;
        cfg.warn_redundant_checks = warn_redundant_checks;
        (taut_verify::check_program_with_config(&prog, cfg), false)
    } else if strict_wired_mode {
        let mut cfg = taut_verify::CheckConfig::for_cli();
        cfg.strict_wired = true;
        cfg.warn_redundant_checks = warn_redundant_checks;
        (taut_verify::check_program_with_config(&prog, cfg), false)
    } else if use_disk_cache {
        let vdir = taut_syntax::cache::verify_cache_dir();
        taut_verify::check_program_cached_on_disk_with_warn_opts(
            &prog,
            &vdir,
            summary_only,
            warn_redundant_checks,
        )
    } else {
        let mut cfg = taut_verify::CheckConfig::for_cli();
        cfg.warn_redundant_checks = warn_redundant_checks;
        (taut_verify::check_program_with_config(&prog, cfg), false)
    };
    let (fn_hits_after, fn_misses_after) = taut_verify::db::fn_cache_stats();
    let smt_stats_delta = taut_verify::smt_engine_stats().delta_since(smt_stats_before);
    let fn_cache_hits_delta = fn_hits_after.saturating_sub(fn_hits_before);
    let fn_cache_misses_delta = fn_misses_after.saturating_sub(fn_misses_before);
    let elapsed_ms = t_start.elapsed().as_secs_f64() * 1000.0;
    taut_verify::rss_profile::checkpoint("cli:after_verify");
    let mut paranoid_audit_opt: Option<super::formal_tools::ParanoidAuditSummary> = None;
    let mut paranoid_failed = false;
    if emit_proofs.is_some() || paranoid_mode {
        let certs = taut_verify::end_proof_recording();
        let temp_guard = if emit_proofs.is_none() {
            match super::formal_tools::TempDirGuard::create("paranoid_proofs") {
                Ok(g) => Some(g),
                Err(e) => {
                    eprintln!("error: {}", e);
                    return ExitCode::from(1);
                }
            }
        } else {
            None
        };
        let pdir = emit_proofs
            .as_deref()
            .unwrap_or_else(|| temp_guard.as_ref().unwrap().path());
        if let Err(e) = taut_verify::export_proof_certificates(pdir, &certs) {
            if emit_proofs.is_some() {
                eprintln!("warning: failed to export proof certificates: {}", e);
            } else {
                eprintln!("error: paranoid audit failed to export proof certificates: {}", e);
                paranoid_failed = true;
            }
        } else if emit_proofs.is_some() {
            println!(
                "Exported {} independent SMT-LIB2 proof certificate(s) -> `{}`",
                certs.len(),
                pdir.display()
            );
        }
        match export_kernel_proof_bundle_with_witnesses(
            pdir,
            &report.proofs,
            &certs,
            &report.kernel_witnesses,
        ) {
            Ok(kn) => {
                if emit_proofs.is_some() {
                    println!(
                        "Exported {} minimal-TCB kernel proof certificate(s) -> `{}`",
                        kn,
                        pdir.join("kernel_proofs.json").display()
                    );
                }
            }
            Err(e) => {
                if emit_proofs.is_some() {
                    eprintln!("warning: failed to export kernel proof bundle: {}", e);
                } else {
                    eprintln!("error: paranoid audit failed to export kernel proof bundle: {}", e);
                    paranoid_failed = true;
                }
            }
        }
        if paranoid_mode && report.ok && !paranoid_failed {
            match super::formal_tools::run_paranoid_dual_kernel_audit_dir(pdir) {
                Ok(sum) => paranoid_audit_opt = Some(sum),
                Err(e) => {
                    eprintln!("error: {}", e);
                    paranoid_failed = true;
                }
            }
        }
        drop(temp_guard);
    }
    if let Some(ldir) = export_lean4 {
        let mod_name = Path::new(file)
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("TautModule");
        match taut_verify::write_lean4_export_dir(&ldir, &prog, mod_name) {
            Ok(man) => println!(
                "Exported {} Lean 4 theorem obligation(s) -> `{}` (`lean4_manifest.json`)",
                man.obligations.len(),
                ldir.join(&man.spec_file).display()
            ),
            Err(e) => eprintln!("warning: failed to export Lean 4 spec: {}", e),
        }
    }
    if let Some(rpath) = emit_repro_test {
        let repro = taut_verify::emit_repro_test_from_diagnostics(file, Some(&prog), &report.diagnostics);
        if let Err(e) = fs::write(&rpath, repro) {
            eprintln!("warning: failed to write repro test `{}`: {}", rpath.display(), e);
        } else {
            println!("Emitted counterexample regression test -> `{}`", rpath.display());
        }
    }
    if let Some(ref rec_path) = receipt_out {
        let receipt = taut_verify::build_verification_receipt(
            &prog,
            &report,
            &taut_verify::ReceiptBuildOptions {
                target: file.to_string(),
                compiler_version: env!("CARGO_PKG_VERSION").to_string(),
                disk_cache_hit,
                mir_verify_enabled: mir_verify_mode,
                include_std: verbose_std,
                taint_reasons: Vec::new(),
                ..Default::default()
            },
        );
        if let Some(parent) = rec_path.parent()
            && !parent.as_os_str().is_empty()
        {
            let _ = fs::create_dir_all(parent);
        }
        let tmp_path = rec_path.with_extension("receipt.tmp");
        let json = serde_json::to_string_pretty(&receipt).unwrap_or_default();
        if let Err(e) = fs::write(&tmp_path, &json).and_then(|_| fs::rename(&tmp_path, rec_path)) {
            eprintln!("error: failed to write verification receipt `{}`: {}", rec_path.display(), e);
            return ExitCode::from(1);
        }
    }
    if report.ok
        && (emit_meta.is_some()
            || (!report.meta_stats.enabled && !target_is_std && disk_cache_enabled()))
    {
        let pkg_name = Path::new(file)
            .file_stem()
            .and_then(|s| s.to_str())
            .filter(|s| !s.is_empty() && *s != ".")
            .unwrap_or("main");
        let meta = taut_verify::build_pkg_meta(&prog, pkg_name, Some(&report));
        if !report.meta_stats.enabled && disk_cache_enabled() {
            let meta_dir = taut_verify::pkg_meta_cache_dir();
            let _ = taut_verify::store_pkg_meta_cached(&meta_dir, &meta);
        }
        if let Some(ref mpath) = emit_meta {
            if let Err(e) = taut_verify::write_pkg_meta(mpath, &meta) {
                eprintln!("error: {}", e);
                return ExitCode::from(1);
            }
        }
    }
    if report.ok {
        if let Some(ref art_dir) = emit_artifacts {
            match emit_comptime_artifacts_to_dir_checked(
                &prog.comptime_artifacts,
                art_dir,
                file,
                seen_artifacts,
            ) {
                Ok(n) => {
                    if !as_json && format != "json" && format != "sarif" {
                        println!(
                            "Emitted {} comptime artifact(s) -> `{}`",
                            n,
                            art_dir.display()
                        );
                    }
                }
                Err(e) => {
                    eprintln!("error: {}", e);
                    return ExitCode::from(1);
                }
            }
        }
    }
    let mut formal_cov_gate_failed = false;
    if formal_coverage {
        let fc = taut_verify::build_formal_coverage_report(
            &prog,
            &report,
            &taut_verify::FormalCoverageOptions {
                target: file.to_string(),
                include_std: show_std_proofs,
                include_test_files: include_tests,
            },
        );
        let rendered = match formal_coverage_format.as_str() {
            "json" => fc.to_json_pretty(),
            "markdown" | "md" => fc.render_markdown(),
            _ => fc.render_summary(),
        };
        if let Some(ref out_p) = formal_coverage_out {
            if let Some(parent) = out_p.parent()
                && !parent.as_os_str().is_empty()
            {
                let _ = fs::create_dir_all(parent);
            }
            if let Err(e) = fs::write(out_p, &rendered) {
                eprintln!(
                    "error: failed to write formal coverage report `{}`: {}",
                    out_p.display(),
                    e
                );
                return ExitCode::from(1);
            }
        }
        let violations = fc.evaluate_gates(max_unknown, fail_on_unproved_unsafe);
        if !violations.is_empty() {
            for v in &violations {
                eprintln!("error: {}", v);
            }
            formal_cov_gate_failed = true;
        }
        if formal_coverage_out.is_none()
            && matches!(formal_coverage_format.as_str(), "json" | "markdown" | "md")
            && !as_json
            && format != "json"
            && format != "sarif"
        {
            println!("{}", rendered);
            return if report.ok && !formal_cov_gate_failed {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(1)
            };
        }
        if formal_coverage_out.is_none() && !as_json && format != "json" && format != "sarif" {
            print!("{}", rendered);
        }
    }
    if format == "sarif" {
        println!("{}", emit_sarif_report(file, &prog, &report));
        return if report.ok {
            ExitCode::SUCCESS
        } else {
            ExitCode::from(1)
        };
    }
    let trap_report_opt = if report_traps {
        Some(taut_verify::collect_residual_traps(
            &prog,
            &report,
            show_std_proofs,
        ))
    } else {
        None
    };
    let mut formal_tool_gate_failed = false;
    let trust_report_opt = if trust_report {
        match super::formal_tools::run_trust_report_via_pure_taut(
            &prog,
            &report,
            &taut_verify::TrustReportOptions {
                target: file.to_string(),
                include_std: show_std_proofs,
                include_tests,
                ..Default::default()
            },
        ) {
            Ok(out) => {
                if let Some(ref json_path) = trust_report_json {
                    if let Some(parent) = json_path.parent()
                        && !parent.as_os_str().is_empty()
                    {
                        let _ = fs::create_dir_all(parent);
                    }
                    if let Err(e) = fs::write(json_path, &out.json) {
                        eprintln!(
                            "error: failed to write trust report JSON `{}`: {}",
                            json_path.display(),
                            e
                        );
                        return ExitCode::from(1);
                    }
                }
                Some(out)
            }
            Err(e) => {
                eprintln!("error: {}", e);
                return ExitCode::from(1);
            }
        }
    } else {
        None
    };
    let spec_mutate_opt = if spec_mutate && report.ok {
        match super::formal_tools::run_spec_mutate_via_pure_taut(
            file,
            &prog,
            show_std_proofs,
            include_tests,
        ) {
            Ok(out) => {
                if let Some(min_pct) = spec_mutate_min_score
                    && out.score_pct_tenths < min_pct * 10
                {
                    eprintln!(
                        "error: `--spec-mutate` score {:.1}% is below required threshold {}% ({} killed, {} survived)",
                        (out.score_pct_tenths as f64) / 10.0,
                        min_pct,
                        out.killed,
                        out.survived
                    );
                    formal_tool_gate_failed = true;
                }
                let _ = out.has_weak_specs;
                Some(out)
            }
            Err(e) => {
                eprintln!("error: {}", e);
                return ExitCode::from(1);
            }
        }
    } else {
        None
    };
    let autoharness_opt = if autoharness {
        Some(super::formal_tools::run_autoharness_cli(
            &prog,
            &taut_verify::AutoharnessOptions {
                target: file.to_string(),
                include_std: show_std_proofs,
                include_tests,
            },
        ))
    } else {
        None
    };
    let spec_audit_opt = if audit_specs {
        let sa = taut_verify::run_spec_audit(
            &prog,
            Some(&report),
            &taut_verify::SpecAuditOptions {
                target: file.to_string(),
                include_std: show_std_proofs,
                include_tests,
            },
        );
        if strict_audit_specs && sa.total_issues() > 0 {
            eprintln!(
                "error: `--audit-specs --strict` found {} spec-sufficiency issue(s) (unsat_preconditions={}, unrealizable_postconditions={}, non_unique_results={}, redundant_clauses={}, unreachable_branches={}, unknown={})",
                sa.total_issues(),
                sa.summary.unsat_preconditions,
                sa.summary.unrealizable_postconditions,
                sa.summary.non_unique_results,
                sa.summary.redundant_clauses,
                sa.summary.unreachable_branches,
                sa.summary.unknown
            );
            formal_tool_gate_failed = true;
        }
        Some(sa)
    } else {
        None
    };
    if as_json || format == "json" {
        if dep_graph_opt.is_some()
            || trap_report_opt.is_some()
            || trust_report_opt.is_some()
            || spec_mutate_opt.is_some()
            || autoharness_opt.is_some()
            || spec_audit_opt.is_some()
            || paranoid_audit_opt.is_some()
        {
            let mut obj = serde_json::Map::new();
            if let Some(ref dg) = dep_graph_opt {
                obj.insert("dep_graph".into(), dg.to_json_value(show_std_proofs));
            }
            if let Some(ref tr) = trap_report_opt {
                obj.insert("trap_report".into(), serde_json::to_value(tr).unwrap());
            }
            if let Some(ref trc) = trust_report_opt {
                let v: serde_json::Value =
                    serde_json::from_str(&trc.json).unwrap_or(serde_json::Value::Null);
                obj.insert("trust_report".into(), v);
            }
            if let Some(ref sm) = spec_mutate_opt {
                let v: serde_json::Value =
                    serde_json::from_str(&sm.json).unwrap_or(serde_json::Value::Null);
                obj.insert("spec_mutate".into(), v);
            }
            if let Some(ref ah) = autoharness_opt {
                obj.insert("autoharness".into(), serde_json::to_value(ah).unwrap());
            }
            if let Some(ref sa) = spec_audit_opt {
                obj.insert("spec_audit".into(), serde_json::to_value(sa).unwrap());
            }
            if let Some(ref pa) = paranoid_audit_opt {
                obj.insert("paranoid_audit".into(), pa.to_json_value());
            }
            obj.insert("report".into(), serde_json::to_value(&report).unwrap());
            println!(
                "{}",
                serde_json::to_string_pretty(&serde_json::Value::Object(obj)).unwrap()
            );
        } else {
            println!("{}", serde_json::to_string_pretty(&report).unwrap());
        }
        return if report.ok && !formal_cov_gate_failed && !formal_tool_gate_failed && !paranoid_failed {
            ExitCode::SUCCESS
        } else {
            ExitCode::from(1)
        };
    }

    let l0_count = report
        .proofs
        .iter()
        .filter(|p| p.tier == ProofTier::L0Fast)
        .count();
    let lean4_count = report
        .proofs
        .iter()
        .filter(|p| p.tier == ProofTier::Lean4Verified)
        .count();
    let l1_count = report
        .proofs
        .iter()
        .filter(|p| p.tier == ProofTier::L1Smt)
        .count();

    let meta_suffix = if report.meta_stats.enabled {
        let (mh, mt) = if target_is_std {
            (report.meta_stats.std_pkg_hits, report.meta_stats.std_pkg_total)
        } else {
            (report.meta_stats.user_pkg_hits, report.meta_stats.user_pkg_total)
        };
        let mut s = if mt > 0 {
            format!(", meta={}/{} pkgs", mh, mt)
        } else {
            String::new()
        };
        if !target_is_std && report.meta_stats.std_pkg_hits > 0 {
            s.push_str(&format!(
                ", std_meta={}/{} pkgs",
                report.meta_stats.std_pkg_hits, report.meta_stats.std_pkg_total
            ));
        }
        s
    } else {
        String::new()
    };

    let is_std_fid = |fid: u32| -> bool {
        prog.source_files
            .get(fid as usize)
            .is_some_and(|p| taut_verify::canonical_std_rel_path(p).is_some())
    };
    if report.ok {
        let lean_suffix = if lean4_count > 0 {
            format!(", {} Lean4", lean4_count)
        } else {
            String::new()
        };
        let mir_suffix = match &mir_summary {
            Some(ms) => format!(
                ", mir_cfg={} proved/{} ast_fallback ({:.1}% MIR)",
                ms.mir_proved,
                ms.mir_unsupported_fallback,
                ms.mir_coverage_pct()
            ),
            None => String::new(),
        };
        println!(
            "PASS  {}  (proofs: {} L0-fast, {} L1-Z3{}, {:.1}ms, cache={}{}{})",
            file,
            l0_count,
            l1_count,
            lean_suffix,
            elapsed_ms,
            if disk_cache_hit { "HIT" } else { "MISS" },
            meta_suffix,
            mir_suffix
        );
        for item in &prog.items {
            if let Item::Fn(f) = item {
                if f.attrs.iter().any(|a| a.name == "gpu.kernel") {
                    if !report.proofs.iter().any(|p| p.span == f.span && p.obligation.starts_with("E0843 disjoint-write")) {
                        println!("  E0843 write-disjoint unproved for {} (no bounded dispatch proof)", f.name);
                    }
                }
            }
        }
        if profile_proofs {
            println!("=== Proof Profile (Top Functions by Verification Load) ===");
            println!(
                "  {:<30} {:>6} {:>6} {:>7} {:>7}  {}",
                "Function", "L0", "L1-Z3", "Bounds", "NoOv", "Inferred Summary"
            );
            let mut rows: Vec<(String, usize, usize, usize, usize, String)> = Vec::new();
            for item in &prog.items {
                if let Item::Fn(f) = item {
                    if !show_std_proofs && is_std_fid(f.span.file_id) {
                        continue;
                    }
                    let s = f.span.start;
                    let e = f.body.span.end.max(f.span.end);
                    let fid = f.span.file_id;
                    let mut fl0 = 0usize;
                    let mut fl1 = 0usize;
                    for p in &report.proofs {
                        if p.span.file_id == fid && p.span.start >= s && p.span.start <= e {
                            match p.tier {
                                ProofTier::L0Fast => fl0 += 1,
                                ProofTier::L1Smt | ProofTier::Lean4Verified => fl1 += 1,
                            }
                        }
                    }
                    let fb = report.mir.proved_safe_indices.count_in_span_range(&report.mir.node_spans, fid, s, e);
                    let fo = report.mir.proved_no_overflow.count_in_span_range(&report.mir.node_spans, fid, s, e);
                    let inf = report
                        .mir
                        .fn_summaries
                        .get(&f.name)
                        .and_then(|sm| sm.inferred_ret_interval)
                        .map(|(lo, hi)| format!("[{}..={}]", lo, hi))
                        .unwrap_or_else(|| "-".into());
                    if fl0 + fl1 + fb + fo > 0 || inf != "-" {
                        rows.push((f.name.clone(), fl0, fl1, fb, fo, inf));
                    }
                }
            }
            rows.sort_by(|a, b| (b.2, b.1 + b.2).cmp(&(a.2, a.1 + a.2)));
            for (nm, fl0, fl1, fb, fo, inf) in rows.into_iter().take(20) {
                println!("  {:<30} {:>6} {:>6} {:>7} {:>7}  {}", nm, fl0, fl1, fb, fo, inf);
            }
            if let Some(line) = smt_stats_delta.format_profile_line() {
                println!("{}", line);
            }
            if !report.mir.gpu_graphs.is_empty() {
                println!("=== Verified @gpu.graph Plans ===");
                for g in &report.mir.gpu_graphs {
                    println!(
                        "  {}: {} pass(es), {} fused, {} barrier(s), {} VRAM slot(s)",
                        g.fn_name,
                        g.nodes.len(),
                        g.fusions.len(),
                        g.barriers,
                        g.vram_slots_used
                    );
                }
            }
        } else {
            let mut std_folded = 0usize;
            for p in &report.proofs {
                if !show_std_proofs && is_std_fid(p.span.file_id) {
                    std_folded += 1;
                    continue;
                }
                let tier_label = match p.tier {
                    ProofTier::L0Fast => "L0Fast",
                    ProofTier::L1Smt => "L1Smt",
                    ProofTier::Lean4Verified => "Lean4",
                };
                println!("  [OK:{}] {} (line {})", tier_label, p.obligation, p.span.line);
            }
            if std_folded > 0 {
                println!(
                    "  (+ {} std/ proof(s) verified; pass --verbose-std to list)",
                    std_folded
                );
            }
        }
    } else {
        println!(
            "FAIL  {}  ({} diagnostic(s); {} L0, {} L1 proved)",
            file,
            report.diagnostics.len(),
            l0_count,
            l1_count
        );
        for d in &report.diagnostics {
            eprint!("{}", format_rich_diagnostic(file, &prog, d));
        }
    }
    for w in &report.warnings {
        if !show_std_proofs && is_std_fid(w.span.file_id) {
            continue;
        }
        eprint!("{}", format_rich_warning(file, &prog, w));
    }

    if let Some(ref tr) = trap_report_opt {
        print!("{}", tr.render_text());
    }
    if let Some(ref trc) = trust_report_opt {
        print!("{}", trc.table);
    }
    if let Some(ref sm) = spec_mutate_opt {
        print!("{}", sm.table);
    }
    if let Some(ref ah) = autoharness_opt {
        print!("{}", ah.render_table());
    }
    if let Some(ref sa) = spec_audit_opt {
        print!("{}", sa.render_table());
    }
    if let Some(ref pa) = paranoid_audit_opt {
        println!("{}", pa.render_line());
    }

    if let Some(m) = &report.manifest {
        println!("Derived DistributedAppManifest (Universal SyncKernel):");
        println!("  partitioned entities: {:?}", m.partitioned_entities);
        for s in &m.streams {
            println!(
                "  stream `{}`: durability={}, db_writes={}, slow_consumer={}",
                s.name, s.durability, s.db_writes_per_delta, s.slow_consumer_policy
            );
        }
        for v in &m.views {
            println!(
                "  view `{}` ({}): archetype={:?}, max_items={}, max_payload={}B, max_frame={}B, bounded_reset={}, anti_join={}",
                v.name,
                v.sync_id,
                v.archetype,
                v.max_items,
                v.max_payload_bytes,
                v.max_frame_bytes,
                v.bounded_reset,
                v.uses_anti_join_overlay
            );
        }
        for sub in &m.subscribers {
            let coalesce = sub
                .coalesce_ms
                .map(|v| format!("{}ms", v))
                .unwrap_or_else(|| "-".into());
            let throttle = sub
                .throttle_ms
                .map(|v| format!("{}ms", v))
                .unwrap_or_else(|| "-".into());
            let split = sub
                .split_bytes
                .map(|v| format!("{}B", v))
                .unwrap_or_else(|| "-".into());
            println!(
                "  subscriber `{}` [{} -> {}]: coalesce={}, throttle={}, split={}, dead_stream_eliminated={}",
                sub.name,
                sub.kind,
                sub.bound_view,
                coalesce,
                throttle,
                split,
                sub.dead_stream_eliminated
            );
        }
    }

    if profile_compile {
        let total_ms = t_total.elapsed().as_secs_f64() * 1000.0;
        println!("=== Compile Profile (`{}`) ===", file);
        println!(
            "  load + parse + expand : {:>8.2} ms  ({} file(s), {} item(s))",
            load_parse_ms,
            prog.source_files.len().saturating_sub(1),
            prog.items.len()
        );
        println!(
            "  verify (L0 + L1)      : {:>8.2} ms  (cache={}, fn_cache=HIT:{}/MISS:{}{}, {} L0-fast, {} L1-Z3)",
            elapsed_ms,
            if disk_cache_hit { "HIT" } else { "MISS" },
            fn_cache_hits_delta,
            fn_cache_misses_delta,
            meta_suffix,
            l0_count,
            l1_count
        );
        println!("  total                 : {:>8.2} ms", total_ms);
    }

    if report.ok && !formal_cov_gate_failed && !formal_tool_gate_failed && !paranoid_failed {
        if use_disk_cache {
            taut_syntax::cache::maybe_spawn_async_gc(&taut_syntax::cache::cache_root());
        }
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}


pub(crate) fn cmd_evolve(args: &[String]) -> ExitCode {
    if args.len() < 3 || args[0] != "check" {
        eprintln!("usage: taut evolve check <v1.taut> <v2.taut> [--json] [--lock <evolution.lock>] [--emit-migration <out.sql>]");
        return ExitCode::from(2);
    }
    let v1_path = &args[1];
    let v2_path = &args[2];
    let as_json = args.iter().any(|a| a == "--json");
    let lock_path = args
        .windows(2)
        .find(|w| w[0] == "--lock")
        .map(|w| PathBuf::from(&w[1]));
    let migration_path = args
        .windows(2)
        .find(|w| w[0] == "--emit-migration")
        .map(|w| PathBuf::from(&w[1]));

    let v1 = match load_and_parse(v1_path) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("error: {}", e);
            return ExitCode::from(1);
        }
    };
    let v2 = match load_and_parse(v2_path) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("error: {}", e);
            return ExitCode::from(1);
        }
    };

    let rep = match super::pure_evolve::run_evolve_check(
        &v1,
        &v2,
        v1_path,
        v2_path,
        lock_path.as_deref(),
        migration_path.as_deref(),
    ) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("error: {}", e);
            return ExitCode::from(1);
        }
    };
    let safe_to_release = rep
        .get("safe_to_release")
        .and_then(|v| v.as_bool())
        .unwrap_or(false);

    if let Some(lp) = &lock_path {
        if !as_json {
            println!("Appended evolution receipt -> `{}`", lp.display());
        }
    }
    if let Some(mp) = &migration_path {
        if !as_json {
            println!("Emitted verified Expand-Contract SQL migration -> `{}`", mp.display());
        }
    }
    if as_json {
        println!("{}", serde_json::to_string_pretty(&rep).unwrap());
        return if safe_to_release {
            ExitCode::SUCCESS
        } else {
            ExitCode::from(1)
        };
    }

    let v1_sha = rep.get("v1_receipt_sha256").and_then(|v| v.as_str()).unwrap_or("");
    let v2_sha = rep.get("v2_receipt_sha256").and_then(|v| v.as_str()).unwrap_or("");
    println!("Evolution Compatibility Check: {} -> {}", v1_path, v2_path);
    println!("  v1 receipt sha256: {}", &v1_sha[..v1_sha.len().min(16)]);
    println!("  v2 receipt sha256: {}", &v2_sha[..v2_sha.len().min(16)]);
    if let Some(ents) = rep.get("entities").and_then(|v| v.as_array()) {
        for ent in ents {
            let eid = ent.get("entity_id").and_then(|v| v.as_str()).unwrap_or("");
            let rname = ent.get("record_name").and_then(|v| v.as_str()).unwrap_or("");
            let verdict = ent.get("verdict").and_then(|v| v.as_str()).unwrap_or("Unknown");
            let up_safe = ent.get("upgrade_safe").and_then(|v| v.as_bool()).unwrap_or(false);
            let dn_safe = ent.get("downgrade_safe").and_then(|v| v.as_bool()).unwrap_or(false);
            println!(
                "  entity `{}` ({}): verdict={} upgrade_safe={} downgrade_safe={}",
                eid, rname, verdict, up_safe, dn_safe
            );
            if let Some(cx) = ent.get("counterexample").and_then(|v| v.as_object()) {
                if !cx.is_empty() {
                    println!("    counterexample: {:?}", cx);
                }
            }
            if let Some(issues) = ent.get("issues").and_then(|v| v.as_array()) {
                for iss in issues {
                    let k = iss.get("kind").and_then(|v| v.as_str()).unwrap_or("Issue");
                    let d = iss.get("detail").and_then(|v| v.as_str()).unwrap_or("");
                    println!("    issue [{}]: {}", k, d);
                }
            }
            if let Some(notes) = ent.get("notes").and_then(|v| v.as_array()) {
                for n in notes {
                    if let Some(s) = n.as_str() {
                        println!("    note: {}", s);
                    }
                }
            }
            if let Some(lens) = ent.get("lens_verified").and_then(|v| v.as_object()) {
                let le = lens.get("entity").and_then(|v| v.as_str()).unwrap_or(eid);
                let fv = lens.get("from_ver").and_then(|v| v.as_str()).unwrap_or("v1");
                let tv = lens.get("to_ver").and_then(|v| v.as_str()).unwrap_or("v2");
                let tot = lens.get("totality_proved").and_then(|v| v.as_bool()).unwrap_or(false);
                let rt = lens.get("roundtrip_proved").and_then(|v| v.as_bool()).unwrap_or(false);
                let ret = lens.get("retained_fields").cloned().unwrap_or_else(|| serde_json::json!([]));
                println!(
                    "    evolution lens {} ({} <-> {}): totality={} roundtrip={} retained={}",
                    le, fv, tv, tot, rt, ret
                );
            }
        }
    }
    if let Some(caps) = rep.get("capability_checks").and_then(|v| v.as_array()) {
        for cap in caps {
            let op = cap.get("operation").and_then(|v| v.as_str()).unwrap_or("");
            let req = cap.get("required").cloned().unwrap_or_else(|| serde_json::json!([]));
            let sup = cap.get("supported").cloned().unwrap_or_else(|| serde_json::json!([]));
            let ok = cap.get("compatible").and_then(|v| v.as_bool()).unwrap_or(false);
            println!(
                "  capability `{}`: required={} supported={} compatible={}",
                op, req, sup, ok
            );
        }
    }

    if safe_to_release {
        println!("VERDICT: SAFE TO RELEASE");
        ExitCode::SUCCESS
    } else {
        println!("VERDICT: BLOCKED (breaking schema evolution without verified lens)");
        ExitCode::from(1)
    }
}

fn dir_has_model_check_attr(root: &Path) -> bool {
    let mut stack = vec![root.to_path_buf()];
    while let Some(cur) = stack.pop() {
        let Ok(rd) = fs::read_dir(&cur) else {
            continue;
        };
        for entry in rd.flatten() {
            let p = entry.path();
            let name = entry.file_name();
            let n = name.to_string_lossy();
            if p.is_dir() {
                if !matches!(n.as_ref(), ".git" | "target" | ".taut-cache" | "node_modules") {
                    stack.push(p);
                }
            } else if n.ends_with(".taut") && !n.ends_with("_test.taut") {
                if let Ok(src) = fs::read_to_string(&p)
                    && (src.contains("@verify.model_check")
                        || src.contains("model_check(")
                        || src.contains("impl StateMachine"))
                {
                    return true;
                }
            }
        }
    }
    false
}

pub(crate) fn cmd_modelcheck(args: &[String]) -> ExitCode {
    let as_json = args.iter().any(|a| a == "--json");
    let no_cache = args.iter().any(|a| a == "--no-cache");
    let export_dir = args
        .windows(2)
        .find(|w| w[0] == "--export-tla")
        .map(|w| w[1].as_str());
    let export_quint_dir = args
        .windows(2)
        .find(|w| w[0] == "--export-quint")
        .map(|w| w[1].as_str());
    if args.last().is_some_and(|a| a == "--backend") {
        eprintln!("error: `--backend` requires a value (`rust`)");
        return ExitCode::from(2);
    }
    let backend = args
        .windows(2)
        .find(|w| w[0] == "--backend")
        .map(|w| w[1].as_str())
        .or_else(|| args.iter().find_map(|a| a.strip_prefix("--backend=")))
        .unwrap_or("rust");
    if backend != "rust" {
        eprintln!(
            "error: unsupported `--backend {}` for `taut modelcheck` (DEF-198): \
             external TLC/Quint subprocess verification is not wired and fails closed; \
             use `--backend rust` (the default executable Shared-MIR BFS + Tarjan-SCC checker)",
            backend
        );
        return ExitCode::from(2);
    }
    let replay_trace = args
        .windows(2)
        .find(|w| w[0] == "--replay")
        .map(|w| w[1].as_str());
    let workspace_mode = args.iter().any(|a| a == "--workspace");
    // Collect ALL `.taut` file / package directory arguments (skipping flag values) BEFORE `--replay`
    // so invalid `--workspace` extra positional arguments are always rejected upfront.
    let mut file_args: Vec<String> = Vec::new();
    let mut skip_next = false;
    for a in args {
        if skip_next {
            skip_next = false;
            continue;
        }
        if a == "--export-tla" || a == "--export-quint" || a == "--backend" || a == "--replay" {
            skip_next = true;
            continue;
        }
        if !a.starts_with('-') {
            file_args.push(a.clone());
        }
    }
    if workspace_mode && file_args.len() > 1 {
        eprintln!(
            "error: `taut modelcheck --workspace` accepts at most one workspace directory argument (got {}: {})",
            file_args.len(),
            file_args.join(", ")
        );
        return ExitCode::from(2);
    }
    if let Some(tpath) = replay_trace {
        return match taut_verify::replay_trace_jsonl_file(Path::new(tpath)) {
            Ok(tr) => {
                if as_json {
                    println!("{}", serde_json::to_string_pretty(&tr).unwrap());
                } else {
                    println!(
                        "Taut Trace Refinement Replay (`{}`): {} ({} event(s) checked)",
                        tpath,
                        if tr.ok { "PASS" } else { "FAIL" },
                        tr.events_checked
                    );
                    for v in &tr.violations {
                        println!("  violation: {}", v);
                    }
                }
                if tr.ok { ExitCode::SUCCESS } else { ExitCode::from(1) }
            }
            Err(e) => {
                eprintln!("error: {}", e);
                ExitCode::from(1)
            }
        };
    }

    // Resolve multi-file & `taut.toml` workspace/package auto-discovery (matching `D-20` `taut check`).
    let mut targets: Vec<String> = Vec::new();
    let mut target_label = String::new();
    let mut auto_discovered = false;
    if workspace_mode {
        let start = Path::new(file_args.first().map(|s| s.as_str()).unwrap_or("."));
        let members = match taut_pkg::resolve_workspace_member_dirs(start) {
            Ok(ms) => ms,
            Err(e) => {
                eprintln!("error: {}", e);
                return ExitCode::from(1);
            }
        };
        for m in members {
            targets.push(m.to_string_lossy().to_string());
        }
        target_label = format!("workspace ({} package(s))", targets.len());
    } else if !file_args.is_empty() {
        for raw in &file_args {
            let p = Path::new(raw);
            if p.is_dir() && p.join("taut.toml").is_file() {
                let is_ws_root = taut_pkg::find_enclosing_workspace(p)
                    .ok()
                    .flatten()
                    .is_some_and(|ws| {
                        fs::canonicalize(&ws.root_dir).ok() == fs::canonicalize(p).ok()
                    });
                if is_ws_root {
                    match taut_pkg::resolve_workspace_member_dirs(p) {
                        Ok(ms) => {
                            for m in ms {
                                targets.push(m.to_string_lossy().to_string());
                            }
                            continue;
                        }
                        Err(e) => {
                            eprintln!("error: {}", e);
                            return ExitCode::from(1);
                        }
                    }
                }
            }
            targets.push(raw.clone());
        }
        target_label = if targets.len() == 1 {
            targets[0].clone()
        } else {
            format!("{} target(s): {}", targets.len(), targets.join(", "))
        };
    } else if Path::new("taut.toml").is_file() {
        let is_ws_root = taut_pkg::find_enclosing_workspace(Path::new("."))
            .ok()
            .flatten()
            .is_some_and(|ws| {
                fs::canonicalize(&ws.root_dir).ok() == fs::canonicalize(Path::new(".")).ok()
            });
        let mut discovered: Vec<String> = Vec::new();
        if is_ws_root {
            if let Ok(members) = taut_pkg::resolve_workspace_member_dirs(Path::new(".")) {
                for m in members {
                    if dir_has_model_check_attr(&m) {
                        discovered.push(m.to_string_lossy().to_string());
                    }
                }
            }
        } else if dir_has_model_check_attr(Path::new(".")) {
            discovered.push(".".to_string());
        }
        // Only switch from the built-in core protocol suite (`FencedExecution.qnt`, etc.) to
        // auto-discovered workspace/package targets when at least one local `.taut` source
        // declares `@verify.model_check(...)`.
        if !discovered.is_empty() {
            target_label = if is_ws_root {
                format!("workspace ({} package(s))", discovered.len())
            } else {
                ".".to_string()
            };
            targets = discovered;
            auto_discovered = true;
        }
    }

    let (report, exported, mc_cache_hit) = if !targets.is_empty() {
        let mut all_cases = Vec::new();
        let mut all_ok = true;
        let mut all_exported = Vec::new();
        let mut tla_exported_count = 0usize;
        let mut quint_exported_count = 0usize;
        let mut all_cache_hit = true;
        for path in &targets {
            let prog = match load_and_parse(path) {
                Ok(p) => p,
                Err(e) => {
                    eprintln!("error (`{}`): {}", path, e);
                    return ExitCode::from(1);
                }
            };
            let (mut rep, hit) = modelcheck_program_cached(&prog, no_cache);
            if !rep.ok {
                all_ok = false;
            }
            if !hit {
                all_cache_hit = false;
            }
            all_cases.append(&mut rep.cases);
            if let Some(dir) = export_dir {
                match export_program_tla_specs(&prog, Path::new(dir)) {
                    Ok(files) => {
                        tla_exported_count += files.len();
                        all_exported.extend(files);
                    }
                    Err(e) => {
                        eprintln!("failed to export TLA+ specs for `{}`: {}", path, e);
                        return ExitCode::from(1);
                    }
                }
            }
            if let Some(qdir) = export_quint_dir {
                match export_program_quint_specs(&prog, Path::new(qdir)) {
                    Ok(files) => {
                        quint_exported_count += files.len();
                        all_exported.extend(files);
                    }
                    Err(e) => {
                        eprintln!("failed to export Quint specs for `{}`: {}", path, e);
                        return ExitCode::from(1);
                    }
                }
            }
        }
        // When invoked with no explicit file args / `--workspace` inside a repo whose `taut.toml`
        // auto-discovered `@verify.model_check` packages that don't declare `impl StateMachine`
        // specs (e.g. running `taut modelcheck --export-quint <dir>` at the `taut` repo root),
        // preserve the built-in core protocol export (`FencedExecution.qnt`, etc.).
        if auto_discovered {
            if let Some(dir) = export_dir
                && tla_exported_count == 0
            {
                match export_tla_specs(Path::new(dir)) {
                    Ok(files) => all_exported.extend(files),
                    Err(e) => {
                        eprintln!("failed to export built-in TLA+ specs: {}", e);
                        return ExitCode::from(1);
                    }
                }
            }
            if let Some(qdir) = export_quint_dir
                && quint_exported_count == 0
            {
                match export_quint_specs(Path::new(qdir)) {
                    Ok(files) => all_exported.extend(files),
                    Err(e) => {
                        eprintln!("failed to export built-in Quint specs: {}", e);
                        return ExitCode::from(1);
                    }
                }
            }
        }
        let combined = taut_verify::ModelCheckSuiteReport {
            ok: all_ok && all_cases.iter().all(|c| c.passed),
            cases: all_cases,
        };
        (combined, all_exported, all_cache_hit)
    } else {
        target_label = "built-in core protocols".to_string();
        let rep = run_all_protocol_checks();
        let mut exp = if let Some(dir) = export_dir {
            match export_tla_specs(Path::new(dir)) {
                Ok(files) => files,
                Err(e) => {
                    eprintln!("failed to export TLA+ specs: {}", e);
                    return ExitCode::from(1);
                }
            }
        } else {
            Vec::new()
        };
        if let Some(qdir) = export_quint_dir {
            match export_quint_specs(Path::new(qdir)) {
                Ok(files) => exp.extend(files),
                Err(e) => {
                    eprintln!("failed to export Quint specs: {}", e);
                    return ExitCode::from(1);
                }
            }
        }
        (rep, exp, false)
    };

    if as_json {
        println!("{}", serde_json::to_string_pretty(&report).unwrap());
        return if report.ok {
            ExitCode::SUCCESS
        } else {
            ExitCode::from(1)
        };
    }

    println!(
        "Taut L2-b Protocol Model Checker ({}{}):",
        target_label,
        if mc_cache_hit { ", cache=HIT" } else { "" }
    );
    for c in &report.cases {
        let status = if c.passed { "PASS" } else { "FAIL" };
        let kind = match (c.expect_violation, c.fault_traversed) {
            (true, Some(true)) => "negative-control, fault-traversed",
            (true, Some(false)) => "negative-control, fault-not-traversed",
            (true, None) => "expected-counterexample",
            (false, _) => "safety-proof",
        };
        println!(
            "  [{} | {}] {} :: {} ({}) — {} states explored",
            status,
            c.verdict.as_str(),
            c.protocol,
            c.case_name,
            kind,
            c.states_explored
        );
        if let Some(reason) = &c.reason {
            if !c.passed {
                println!("         reason: {}", reason);
            }
        }
        if let Some(inv) = &c.violated_invariant {
            println!(
                "         {} `{}` via trace: {}",
                if c.passed { "caught" } else { "VIOLATED" },
                inv,
                c.counterexample_trace.join(" -> ")
            );
            if !c.counterexample_events.is_empty() {
                if !c.counterexample_cycle_events.is_empty()
                    || inv.starts_with("eventually::")
                    || inv.starts_with("leads_to::")
                {
                    println!(
                        "         replay stem: [{}]",
                        c.counterexample_events.join(", ")
                    );
                } else {
                    println!(
                        "         replay events: [{}]",
                        c.counterexample_events.join(", ")
                    );
                }
            }
            if !c.counterexample_cycle_events.is_empty() {
                println!(
                    "         replay cycle: [{}]",
                    c.counterexample_cycle_events.join(", ")
                );
            } else if inv.starts_with("eventually::") || inv.starts_with("leads_to::") {
                println!("         replay cycle: <STUTTER>");
            }
        }
    }
    if !exported.is_empty() {
        println!("Exported formal protocol specs (TLA+/Quint):");
        for f in &exported {
            println!("  - {}", f);
        }
    }

    if report.ok {
        println!("ALL {} PROTOCOL CHECKS PASSED", report.cases.len());
        ExitCode::SUCCESS
    } else {
        println!("MODEL CHECK FAILED");
        ExitCode::from(1)
    }
}


pub(crate) fn cmd_verify_proofs(args: &[String]) -> ExitCode {
    let mut dir_arg: Option<&str> = None;
    let mut solver = "auto";
    let mut pins_file: Option<PathBuf> = None;
    let mut root_dir: Option<PathBuf> = None;
    let mut scan_paths: Vec<PathBuf> = Vec::new();
    let mut lean_files: Vec<PathBuf> = Vec::new();
    let mut update_pins = false;
    let mut strict_wired = false;
    let mut require_lean_kernel = false;
    let mut no_lean_worker = false;
    let mut cross_check_lean = false;
    let mut paranoid_mode = false;
    let mut report_json: Option<PathBuf> = None;
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--solver" if i + 1 < args.len() => {
                solver = args[i + 1].as_str();
                i += 2;
            }
            "--pins" if i + 1 < args.len() => {
                pins_file = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--root" if i + 1 < args.len() => {
                root_dir = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--scan" if i + 1 < args.len() => {
                scan_paths.push(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--lean" if i + 1 < args.len() => {
                lean_files.push(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--update-pins" => {
                update_pins = true;
                i += 1;
            }
            "--strict-wired" => {
                strict_wired = true;
                i += 1;
            }
            "--require-lean-kernel" => {
                require_lean_kernel = true;
                i += 1;
            }
            "--no-lean-worker" => {
                no_lean_worker = true;
                i += 1;
            }
            "--cross-check-lean" => {
                cross_check_lean = true;
                i += 1;
            }
            "--paranoid" => {
                paranoid_mode = true;
                i += 1;
            }
            "--report-json" if i + 1 < args.len() => {
                report_json = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            s if !s.starts_with('-') && dir_arg.is_none() => {
                dir_arg = Some(s);
                i += 1;
            }
            other => {
                eprintln!("unknown or incomplete option `{}` for `taut verify-proofs`", other);
                return ExitCode::from(2);
            }
        }
    }
    if dir_arg.is_none() && pins_file.is_none() && lean_files.is_empty() {
        eprintln!(
            "usage: taut verify-proofs [<proof_dir>] [--solver kernel|dep-kernel|taut-lean|lean4|lean4-kernel|z3|cvc5|all|auto] [--cross-check-lean] [--require-lean-kernel] [--no-lean-worker] [--pins <verify/pins.txt>] [--root <dir>] [--scan <path>]... [--update-pins] [--strict-wired] [--lean <file.lean>]... [--report-json <out.json>]"
        );
        return ExitCode::from(2);
    }

    struct LeanWorkerToggleGuard {
        prev: bool,
        active: bool,
    }
    impl Drop for LeanWorkerToggleGuard {
        fn drop(&mut self) {
            if self.active {
                taut_verify::set_lean_worker_disabled(self.prev);
            }
        }
    }
    let _lean_worker_guard = LeanWorkerToggleGuard {
        prev: taut_verify::lean_worker_disabled(),
        active: no_lean_worker,
    };
    if no_lean_worker {
        taut_verify::set_lean_worker_disabled(true);
    }

    let mut all_ok = true;
    let mut cert_report: Option<taut_verify::ProofAuditReport> = None;
    if let Some(dir) = dir_arg {
        let dir_path = Path::new(dir);
        // When `--solver lean4|lean4-kernel` targets a `.taut` source file or package directory
        // (not an `--export-lean4` manifest directory), run the Lean 4 kernel audit & seal
        // `.taut/lean4_receipt.json` directly!
        let is_taut_target = dir_path.is_file()
            && dir_path.extension().and_then(|e| e.to_str()) == Some("taut")
            || (dir_path.is_dir()
                && !dir_path.join("lean4_manifest.json").is_file()
                && (dir_path.join("taut.toml").is_file()
                    || std::fs::read_dir(dir_path)
                        .ok()
                        .into_iter()
                        .flatten()
                        .flatten()
                        .any(|e| e.path().extension().and_then(|s| s.to_str()) == Some("taut"))));
        if matches!(solver, "lean4" | "lean4-kernel" | "taut-lean" | "all") && is_taut_target {
            let sync_engine = if cross_check_lean || solver == "all" {
                taut_verify::LeanSyncEngine::Both
            } else if solver == "taut-lean" {
                taut_verify::LeanSyncEngine::TautLean
            } else {
                taut_verify::LeanSyncEngine::Lean4
            };
            let code = super::lean_sync::run_lean_sync_targets_with_engine(
                &[dir_path.to_path_buf()],
                None,
                &std::collections::BTreeSet::new(),
                false,
                sync_engine,
            );
            if code != ExitCode::SUCCESS {
                all_ok = false;
            }
        } else {
        let effective_solver = if cross_check_lean
            && matches!(solver, "taut-lean" | "lean4" | "lean4-kernel" | "all" | "auto")
        {
            "taut-lean+lean4"
        } else if require_lean_kernel && matches!(solver, "lean4" | "auto") {
            "lean4-kernel"
        } else {
            solver
        };
        let t_audit = std::time::Instant::now();
        match taut_verify::verify_proof_certificates_dir(dir_path, effective_solver) {
            Ok(rep) => {
                let audit_ms = t_audit.elapsed().as_secs_f64() * 1000.0;
                println!(
                    "Taut Independent Proof Auditor (`{}` via `{}`): {} ({}/{} certificates proved unsat, {:.1}ms)",
                    dir,
                    rep.solver,
                    if rep.ok { "PASS" } else { "FAIL" },
                    rep.verified,
                    rep.total,
                    audit_ms
                );
                if rep.solver == "lean4-static-auditor" {
                    eprintln!(
                        "  WARNING: `lean` binary not found on PATH; only static SHA-256/token checks ran (pass `--require-lean-kernel` or `--solver lean4-kernel` to enforce Lean 4 kernel execution)"
                    );
                }
                for f in &rep.failed {
                    eprintln!("  FAILED: {}", f);
                }
                if !rep.ok {
                    all_ok = false;
                }
                cert_report = Some(rep);
            }
            Err(e) => {
                eprintln!("error: {}", e);
                return ExitCode::from(1);
            }
        }
        if paranoid_mode {
            match super::formal_tools::run_paranoid_dual_kernel_audit_dir(dir_path) {
                Ok(sum) => println!("{}", sum.render_line()),
                Err(e) => {
                    eprintln!("error: {}", e);
                    all_ok = false;
                }
            }
        }
        }
    }

    let mut pins_report: Option<taut_verify::pins::PinsAuditReport> = None;
    if pins_file.is_none()
        && !lean_files.is_empty()
        && matches!(solver, "taut-lean" | "taut-lean-strict")
    {
        match super::formal_tools::run_standalone_taut_lean_audit(
            &lean_files,
            solver == "taut-lean-strict",
            cross_check_lean,
            root_dir.as_ref(),
            &scan_paths,
            strict_wired,
        ) {
            Ok((tl_ok, rep)) => {
                if !tl_ok {
                    all_ok = false;
                }
                pins_report = rep;
            }
            Err(e) => {
                eprintln!("error: {}", e);
                return ExitCode::from(1);
            }
        }
    } else if pins_file.is_some() || !lean_files.is_empty() {
        let pfile = pins_file.unwrap_or_else(|| PathBuf::from("verify/pins.txt"));
        let rdir = root_dir.unwrap_or_else(|| {
            std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."))
        });
        let run_lean = matches!(solver, "lean4" | "all" | "auto");
        let opts = taut_verify::pins::PinsAuditOptions {
            pins_file: if pfile.is_absolute() {
                pfile
            } else {
                rdir.join(pfile)
            },
            root_dir: rdir,
            scan_paths,
            update_pins,
            lean_files,
            run_lean,
            strict_wired,
        };
        match taut_verify::pins::run_pins_audit(&opts) {
            Ok(rep) => {
                println!(
                    "Taut Native Pin & Proof Auditor: {} ({}/{} pins verified, {} drifted, {} missing, {} unwired, {} Lean 4 file(s) audited)",
                    if rep.ok { "PASS" } else { "FAIL" },
                    rep.verified,
                    rep.total,
                    rep.drifted,
                    rep.missing,
                    rep.unwired,
                    rep.lean4_audits.len()
                );
                for e in &rep.errors {
                    eprintln!("  {}", e);
                }
                if !rep.ok {
                    all_ok = false;
                }
                pins_report = Some(rep);
            }
            Err(e) => {
                eprintln!("error: {}", e);
                return ExitCode::from(1);
            }
        }
    }

    if let Some(ref out_path) = report_json {
        let json = taut_verify::pins::render_verify_proofs_d53_json(
            pins_report.as_ref(),
            cert_report.as_ref(),
        );
        if let Some(parent) = out_path.parent()
            && !parent.as_os_str().is_empty()
        {
            let _ = std::fs::create_dir_all(parent);
        }
        if let Err(e) = std::fs::write(out_path, json) {
            eprintln!("error: failed to write `{}`: {}", out_path.display(), e);
            return ExitCode::from(1);
        }
    }

    if all_ok { ExitCode::SUCCESS } else { ExitCode::from(1) }
}

pub(crate) fn cmd_audit_completeness(args: &[String]) -> ExitCode {
    let mut as_json = false;
    let mut write_doc: Option<String> = None;
    let mut check_doc: Option<String> = None;
    let mut run_deep = false;
    let mut deep_seed: u64 = 0x7A07_C0DE_2026;
    let mut deep_cases: usize = 32;
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--json" => {
                as_json = true;
                i += 1;
            }
            "--write-doc" if i + 1 < args.len() => {
                write_doc = Some(args[i + 1].clone());
                i += 2;
            }
            "--check-doc" if i + 1 < args.len() => {
                check_doc = Some(args[i + 1].clone());
                i += 2;
            }
            "--deep" => {
                run_deep = true;
                i += 1;
            }
            "--seed" if i + 1 < args.len() => {
                match args[i + 1].parse::<u64>() {
                    Ok(s) => deep_seed = s,
                    Err(_) => {
                        eprintln!("invalid `--seed` value `{}` (expected u64)", args[i + 1]);
                        return ExitCode::from(2);
                    }
                }
                i += 2;
            }
            "--cases" if i + 1 < args.len() => {
                match args[i + 1].parse::<usize>() {
                    Ok(n) if n > 0 => deep_cases = n,
                    _ => {
                        eprintln!("invalid `--cases` value `{}` (expected positive integer)", args[i + 1]);
                        return ExitCode::from(2);
                    }
                }
                i += 2;
            }
            "-h" | "--help" => {
                println!(
                    "usage: taut audit-completeness [--json] [--write-doc <docs/completeness-matrix.md>] [--check-doc <docs/completeness-matrix.md>] [--deep [--seed <u64>] [--cases <N>]]"
                );
                return ExitCode::SUCCESS;
            }
            other => {
                eprintln!("unknown option `{}` for `taut audit-completeness`", other);
                return ExitCode::from(2);
            }
        }
    }
    let report = taut_verify::completeness::build_completeness_report();
    let md = taut_verify::completeness::render_completeness_markdown(&report);
    if let Some(ref p) = write_doc {
        if let Err(e) = std::fs::write(p, &md) {
            eprintln!("error: failed to write `{}`: {}", p, e);
            return ExitCode::from(1);
        }
        println!("Wrote exhaustive completeness matrix to `{}`", p);
    }
    if let Some(ref p) = check_doc {
        match std::fs::read_to_string(p) {
            Ok(existing) if existing == md => {
                println!("PASS  `{}` matches live compiler completeness matrix", p);
            }
            Ok(_) => {
                eprintln!(
                    "FAIL  `{}` is out of sync with live compiler completeness matrix; run `taut audit-completeness --write-doc {}`",
                    p, p
                );
                return ExitCode::from(1);
            }
            Err(e) => {
                eprintln!("error: failed to read `{}`: {}", p, e);
                return ExitCode::from(1);
            }
        }
    }
    if run_deep {
        let t0 = std::time::Instant::now();
        let deep = taut_verify::pairwise::run_deep_differential_audit(deep_seed, deep_cases);
        #[allow(unused_mut)]
        let mut jit_parity_ok = true;
        #[allow(unused_mut)]
        let mut jit_live_objects: i64 = 0;
        #[allow(unused_mut)]
        let mut jit_note = String::from("JIT disabled (--no-default-features)");
        #[cfg(feature = "jit")]
        if deep.failures.is_empty() {
            let mut prog = match taut_syntax::parse(&deep.batched_source) {
                Ok(p) => p,
                Err(e) => {
                    eprintln!("FAIL  --deep batched parse failed: {}", e);
                    return ExitCode::from(1);
                }
            };
            let _ = taut_syntax::expand_program(&mut prog);
            let check = taut_verify::check_program(&prog);
            if !check.ok {
                eprintln!("FAIL  --deep batched check failed: {:?}", check.diagnostics);
                return ExitCode::from(1);
            }
            taut_rt::perceus::reset_stats();
            match taut_codegen::JitProgram::compile_with_hir(
                &prog,
                Some(&check.mir.infallible_casts),
                check.verified_hir(),
            )
                .and_then(|jit| jit.call_0("main"))
            {
                Ok(v) => {
                    jit_live_objects = taut_rt::perceus::snapshot_stats().live_objects as i64;
                    if v != deep.expected_checksum || jit_live_objects != 0 {
                        jit_parity_ok = false;
                        jit_note = format!(
                            "MISMATCH: jit={} vs mir={}, live_objects={}",
                            v, deep.expected_checksum, jit_live_objects
                        );
                    } else {
                        jit_note = format!(
                            "MIR==JIT checksum={} (live_objects=0)",
                            v
                        );
                    }
                }
                Err(e) => {
                    jit_parity_ok = false;
                    jit_note = format!("JIT error: {}", e);
                }
            }
        }
        let elapsed_ms = t0.elapsed().as_millis();
        if as_json {
            let payload = serde_json::json!({
                "seed": deep.seed,
                "cases_requested": deep.cases_requested,
                "cases_passed": deep.cases_passed,
                "metamorphic_pairs_verified": deep.metamorphic_pairs_verified,
                "expected_checksum": deep.expected_checksum,
                "jit_parity_ok": jit_parity_ok,
                "jit_live_objects": jit_live_objects,
                "jit_note": jit_note,
                "elapsed_ms": elapsed_ms,
                "failures": deep.failures,
            });
            println!("{}", serde_json::to_string_pretty(&payload).unwrap_or_default());
        } else {
            println!(
                "Deep Differential & Metamorphic Audit (seed={}, cases={}/{}, metamorphic={}, {}ms): {}",
                deep.seed,
                deep.cases_passed,
                deep.cases_requested,
                deep.metamorphic_pairs_verified,
                elapsed_ms,
                jit_note
            );
            for f in &deep.failures {
                eprintln!("  FAIL: {}", f);
            }
        }
        if !deep.failures.is_empty() || !jit_parity_ok {
            return ExitCode::from(1);
        }
        return ExitCode::SUCCESS;
    }
    if as_json {
        match serde_json::to_string_pretty(&report) {
            Ok(s) => println!("{}", s),
            Err(e) => {
                eprintln!("error serializing completeness report: {}", e);
                return ExitCode::from(1);
            }
        }
    } else if write_doc.is_none() && check_doc.is_none() {
        print!("{}", taut_verify::completeness::render_completeness_terminal(&report));
    }
    ExitCode::SUCCESS
}

/// Verifies every `std/` package for the active target in an isolated scratch cache and exports
/// their deterministic SHA-256-sealed `.tautmeta` files + `std_meta_target.txt` to `out_dir`
/// for read-only bundling (`share/taut/std_meta` / `TAUT_STD_META_DIR`).
fn cmd_prewarm_std_cache(out_dir: &Path, target_spec: Option<&str>) -> ExitCode {
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let Some(std_root) = taut_pkg::discover_std_root(&cwd) else {
        eprintln!(
            "error: could not locate Taut `std/` directory (set `TAUT_STD_DIR` or run from a Taut workspace)"
        );
        return ExitCode::from(1);
    };

    if let Some(ts) = target_spec {
        taut_syntax::set_active_target_cfg(Some(taut_syntax::TargetCfg::from_target_str(ts)));
    }
    let active_target_fp = taut_syntax::active_target_cfg().fingerprint();

    let saved_env: Vec<(&'static str, Option<String>)> = [
        "TAUT_CACHE_DIR",
        "TAUT_NO_CACHE",
        "TAUT_NO_DISK_CACHE",
        "TAUT_NO_META_CACHE",
        "TAUT_STD_META_DIR",
        "TAUT_NO_BUNDLED_STD_META",
    ]
    .into_iter()
    .map(|k| (k, std::env::var(k).ok()))
    .collect();

    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let tmp_cache = std::env::temp_dir().join(format!(
        "taut_prewarm_std_cache_{}_{}",
        std::process::id(),
        nanos
    ));
    if let Err(e) = fs::create_dir_all(&tmp_cache) {
        eprintln!("error: failed to create scratch cache dir `{}`: {}", tmp_cache.display(), e);
        if target_spec.is_some() {
            taut_syntax::set_active_target_cfg(None);
        }
        return ExitCode::from(1);
    }

    unsafe {
        std::env::set_var("TAUT_CACHE_DIR", &tmp_cache);
        std::env::remove_var("TAUT_NO_CACHE");
        std::env::remove_var("TAUT_NO_DISK_CACHE");
        std::env::remove_var("TAUT_NO_META_CACHE");
        std::env::remove_var("TAUT_STD_META_DIR");
        std::env::set_var("TAUT_NO_BUNDLED_STD_META", "1");
    }

    let restore_env = || {
        for (k, v) in &saved_env {
            unsafe {
                match v {
                    Some(val) => std::env::set_var(k, val),
                    None => std::env::remove_var(k),
                }
            }
        }
        if target_spec.is_some() {
            taut_syntax::set_active_target_cfg(None);
        }
        let _ = fs::remove_dir_all(&tmp_cache);
    };

    let targets = super::pkg::collect_std_warmup_targets(&std_root);
    if targets.is_empty() {
        eprintln!("error: no `std/` packages found under `{}`", std_root.display());
        restore_env();
        return ExitCode::from(1);
    }

    let t_start = std::time::Instant::now();
    let probe_path = tmp_cache.join("_taut_prewarm_std_probe.taut");
    let mut failures: Vec<(String, String)> = Vec::new();
    let mut checked = 0usize;

    for (mod_path, is_dir) in &targets {
        let src = format!(
            "import {}\npub pure fn _taut_prewarm_std_probe() Int {{ 0 }}\n",
            mod_path
        );
        let mut overlays = BTreeMap::new();
        overlays.insert(probe_path.clone(), src);
        let prog = match taut_pkg::load_package_with_overlays(
            &probe_path,
            taut_pkg::LoadMode::Production,
            &BTreeMap::new(),
            &overlays,
        ) {
            Ok(p) => p,
            Err(e) => {
                if *is_dir {
                    failures.push((mod_path.clone(), format!("load error: {}", e)));
                }
                continue;
            }
        };
        let mut cfg = taut_verify::CheckConfig::for_cli_with_meta(true, true);
        cfg.warn_redundant_checks = true;
        let rep = taut_verify::check_program_with_config(&prog, cfg);
        if rep.ok {
            checked += 1;
        } else if *is_dir {
            let first = rep
                .diagnostics
                .first()
                .map(|d| format!("[{}] {}", d.code, d.message))
                .unwrap_or_else(|| "verification failed".into());
            failures.push((mod_path.clone(), first));
        }
    }

    if !failures.is_empty() {
        for (m, err) in &failures {
            eprintln!("error: prewarm failed for `{}`: {}", m, err);
        }
        restore_env();
        return ExitCode::from(1);
    }

    if let Err(e) = fs::create_dir_all(out_dir) {
        eprintln!("error: failed to create output dir `{}`: {}", out_dir.display(), e);
        restore_env();
        return ExitCode::from(1);
    }
    if let Ok(rd) = fs::read_dir(out_dir) {
        for ent in rd.flatten() {
            let p = ent.path();
            if p.extension().is_some_and(|e| e == "tautmeta") {
                let _ = fs::remove_file(&p);
            }
        }
    }

    let (pkg_count, fn_count, pkg_bytes, fn_bytes) =
        match taut_verify::pack_std_meta_bundle_from_cache(&tmp_cache, out_dir, &active_target_fp) {
            Ok(res) => res,
            Err(e) => {
                eprintln!("error: {}", e);
                restore_env();
                return ExitCode::from(1);
            }
        };

    let target_file = out_dir.join(taut_verify::STD_META_TARGET_FILE);
    if let Err(e) = fs::write(&target_file, format!("{}\n", active_target_fp)) {
        eprintln!("error: failed to write `{}`: {}", target_file.display(), e);
        restore_env();
        return ExitCode::from(1);
    }

    let elapsed_ms = t_start.elapsed().as_secs_f64() * 1000.0;
    restore_env();
    println!(
        "Prewarmed {} std/ package(s) into `std_meta.bin` ({:.1} KB) + {} fn delta(s) into `std_fn_meta.bin` ({:.1} KB) ({} modules, target={}) -> {} ({:.1}ms)",
        pkg_count,
        (pkg_bytes as f64) / 1024.0,
        fn_count,
        (fn_bytes as f64) / 1024.0,
        checked,
        active_target_fp,
        out_dir.display(),
        elapsed_ms
    );
    ExitCode::SUCCESS
}


