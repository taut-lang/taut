//! Proof Certificate Auditing, Completeness Matrix Auditing & Std Cache Warmup CLI Commands.
//! Split from `cli/check.rs` (`H15`).

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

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
pub(super) fn cmd_prewarm_std_cache(out_dir: &Path, target_spec: Option<&str>) -> ExitCode {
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


