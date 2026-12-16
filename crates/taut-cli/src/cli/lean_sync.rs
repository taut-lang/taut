//! Seamless One-Command Bidirectional Lean 4 Workflow (`taut lean sync` / `taut lean status`).
//!
//! 1. Auto-ensures `<lean_dir>/lean-toolchain` (`leanprover/lean4:v4.36.0`) and `<lean_dir>/lakefile.toml`
//!    (never clobbering custom user `lakefile.toml` files).
//! 2. Exports fresh `<lean_dir>/TautSpecDefs.lean` containing single-source Taut definitions and
//!    `TautObligation.<fn>_ensures` / `taut_obl_<fn>_ensures` propositions.
//! 3. Non-destructively scaffolds missing theorem stubs for `@verify.lean(...)` / `@verify.pin("...lean#...")`
//!    (skipped in `--check` mode, where missing files/theorems fail closed).
//! 4. Executes the real Lean 4 kernel (`lake build` + `lake env lean` / `lean`), verifying exact
//!    kernel type equality (`theorem _taut_audit_check : _root_.TautObligation.<fn>_ensures := @_root_.<thm>`)
//!    and `#print axioms` allowlist (`propext`, `Classical.choice`, `Quot.sound`) with 0 `sorry`.
//! 5. Atomically writes `.taut/lean4_receipt.json` (`"taut-lean4-receipt-v1"`) consumed live by `taut check`.

use super::common::load_and_parse;
use super::prove_lean::discover_default_targets;
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use taut_syntax::{FnDecl, Item};
use taut_verify::{
    LEAN4_RECEIPT_FORMAT, Lean4Receipt, Lean4ReceiptEntry, Lean4ReceiptVerdict, VerifyLeanSpec,
    collect_local_imported_lean_digests, compute_canonical_fn_contract_sha256,
    default_lean4_receipt_path, ensure_lean4_project_files,
    export_verify_lean_bridge_spec, has_lean_verify_pin_attr, has_verify_lean_attr,
    lean4::sha256_hex, lean_version_tag, load_and_validate_lean4_receipt,
    module_ident_for_program_file, parse_verify_lean_attr, parse_verify_pin_lean_spec,
    resolve_lean_proof_path, resolve_project_root_for_file,
    scaffold_external_proof_file_with_import, seal_lean4_receipt,
    verify_external_theorem_with_kernel,
    verify_fn_against_lean4_receipt, verify_fn_with_lean4_bridge, write_file_if_changed,
    write_lean4_receipt_atomic,
};

fn rel_slash(root: &Path, path: &Path) -> String {
    let canon_root = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    let canon_path = fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    canon_path
        .strip_prefix(&canon_root)
        .or_else(|_| path.strip_prefix(root))
        .unwrap_or(path)
        .to_string_lossy()
        .replace('\\', "/")
}

fn collect_lean_target_fns<'a>(
    prog: &'a taut_syntax::Program,
    target_is_std: bool,
    fn_filters: &BTreeSet<String>,
) -> Vec<&'a FnDecl> {
    let is_std_fid = |fid: u32| -> bool {
        prog.source_files
            .get(fid as usize)
            .is_some_and(|p| taut_verify::canonical_std_rel_path(p).is_some())
    };
    let should_include = |f: &FnDecl| -> bool {
        if !(target_is_std || !is_std_fid(f.span.file_id)) {
            return false;
        }
        let annotated = has_verify_lean_attr(f)
            || (has_lean_verify_pin_attr(f) && !f.ensures.is_empty());
        if !annotated {
            return false;
        }
        fn_filters.is_empty() || fn_filters.contains(&f.name)
    };
    let mut out = Vec::new();
    for item in &prog.items {
        match item {
            Item::Fn(f) => {
                if should_include(f) {
                    out.push(f);
                }
            }
            Item::Impl(imp) => {
                for m in &imp.methods {
                    if should_include(m) {
                        out.push(m);
                    }
                }
            }
            _ => {}
        }
    }
    out
}

fn parse_fn_lean_or_pin_spec(f: &FnDecl) -> Result<Option<VerifyLeanSpec>, String> {
    if has_verify_lean_attr(f) {
        parse_verify_lean_attr(f).map_err(|(m, _)| m)
    } else {
        Ok(parse_verify_pin_lean_spec(f))
    }
}

pub(crate) fn cmd_lean(args: &[String]) -> ExitCode {
    let Some(sub) = args.first().map(String::as_str) else {
        eprintln!("usage: taut lean <sync|status> [file.taut|pkg_dir]... [--dir proofs/lean4] [--workspace] [--check] [--fn <name>]");
        return ExitCode::from(2);
    };
    match sub {
        "sync" => cmd_lean_sync(&args[1..]),
        "status" => cmd_lean_status(&args[1..]),
        other => {
            eprintln!("unknown `taut lean` subcommand `{}` (expected `sync` or `status`)", other);
            ExitCode::from(2)
        }
    }
}

pub(crate) fn cmd_lean_sync(args: &[String]) -> ExitCode {
    let mut targets: Vec<String> = Vec::new();
    let mut lean_dir_override: Option<PathBuf> = None;
    let mut fn_filters: BTreeSet<String> = BTreeSet::new();
    let mut workspace_mode = false;
    let mut check_only = false;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--dir" if i + 1 < args.len() => {
                lean_dir_override = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--workspace" => {
                workspace_mode = true;
                i += 1;
            }
            "--check" => {
                check_only = true;
                i += 1;
            }
            "--fn" if i + 1 < args.len() => {
                fn_filters.insert(args[i + 1].clone());
                i += 2;
            }
            s if !s.starts_with('-') => {
                targets.push(s.to_string());
                i += 1;
            }
            other => {
                eprintln!("unknown option `{}` for `taut lean sync` (run `taut lean --help`)", other);
                return ExitCode::from(2);
            }
        }
    }

    let resolved_targets = match discover_default_targets(&targets, workspace_mode) {
        Ok(ts) if !ts.is_empty() => ts,
        Ok(_) => {
            eprintln!(
                "usage: taut lean sync [file.taut|pkg_dir]... [--dir proofs/lean4] [--workspace] [--check] [--fn <name>]"
            );
            eprintln!("hint: run inside a directory containing `taut.toml` or `.taut` files, or pass target paths explicitly.");
            return ExitCode::from(2);
        }
        Err(e) => {
            eprintln!("error: {}", e);
            return ExitCode::from(1);
        }
    };

    run_lean_sync_targets(
        &resolved_targets,
        lean_dir_override.as_deref(),
        &fn_filters,
        check_only,
    )
}

pub(crate) fn run_lean_sync_targets(
    resolved_targets: &[PathBuf],
    lean_dir_override: Option<&Path>,
    fn_filters: &BTreeSet<String>,
    check_only: bool,
) -> ExitCode {
    let mut verified_total = 0usize;
    let mut scaffolded_total = 0usize;
    let mut failed_total = 0usize;
    let mut total_fns = 0usize;

    for target_path in resolved_targets {
        let target_str = target_path.to_string_lossy().to_string();
        let prog = match load_and_parse(&target_str) {
            Ok(p) => p,
            Err(e) => {
                eprintln!("error: failed to load `{}`: {}", target_str, e);
                failed_total += 1;
                continue;
            }
        };

        let target_is_std = taut_verify::canonical_std_rel_path(&target_str).is_some()
            || target_str == "std"
            || target_str.ends_with("/std")
            || target_str.ends_with("\\std");
        let lean_fns = collect_lean_target_fns(&prog, target_is_std, fn_filters);
        if lean_fns.is_empty() {
            println!("  [SKIP]       {} (no `@verify.lean` or Lean `@verify.pin` obligations found)", target_str);
            continue;
        }
        total_fns += lean_fns.len();

        let primary_fid = lean_fns[0].span.file_id;
        let project_root = resolve_project_root_for_file(&prog, primary_fid)
            .or_else(|| std::env::current_dir().ok())
            .unwrap_or_else(|| PathBuf::from("."));
        let lean_dir = match lean_dir_override {
            Some(d) if d.is_absolute() => d.to_path_buf(),
            Some(d) => project_root.join(d),
            None => project_root.join("proofs").join("lean4"),
        };

        // Parse specs up front so we know every referenced `.lean` module inside `lean_dir`.
        let mut parsed_fns: Vec<(&FnDecl, VerifyLeanSpec)> = Vec::new();
        let mut target_fn_names: BTreeSet<String> = BTreeSet::new();
        let mut lib_modules: Vec<String> = Vec::new();
        let mut target_failed = 0usize;
        let mut target_scaffolded = 0usize;

        for f in &lean_fns {
            match parse_fn_lean_or_pin_spec(f) {
                Ok(Some(spec)) => {
                    target_fn_names.insert(f.name.clone());
                    if let VerifyLeanSpec::External { ref proof_path, .. } = spec {
                        let abs_proof = resolve_lean_proof_path(&prog, f.span.file_id, proof_path);
                        let parent_matches = abs_proof.parent().is_some_and(|p| {
                            let cp = fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf());
                            let cl = fs::canonicalize(&lean_dir).unwrap_or_else(|_| lean_dir.clone());
                            cp == cl || p == lean_dir.as_path()
                        });
                        if parent_matches
                            && let Some(stem) = abs_proof.file_stem().and_then(|s| s.to_str())
                        {
                            lib_modules.push(stem.to_string());
                        }
                    }
                    parsed_fns.push((*f, spec));
                }
                Ok(None) => {}
                Err(e) => {
                    eprintln!("  [FAILED]     `{}`: {}", f.name, e);
                    target_failed += 1;
                }
            }
        }

        // 1. Ensure `lean-toolchain` + `lakefile.toml` cleanly (never clobbering custom user `lakefile.toml`).
        match ensure_lean4_project_files(&lean_dir, &lib_modules, check_only) {
            Ok(notes) => {
                for n in notes {
                    println!("  [LAKE]       {}", n);
                }
            }
            Err(e) => {
                eprintln!("  [FAILED]     {}", e);
                failed_total += 1;
                continue;
            }
        }

        // 2. Export fresh `<lean_dir>/TautSpecDefs.lean` covering all Lean-annotated targets.
        let mod_name = module_ident_for_program_file(&prog, primary_fid);
        let full_spec_out =
            export_verify_lean_bridge_spec(&prog, &mod_name, Some(&target_fn_names));
        let spec_defs_path = lean_dir.join("TautSpecDefs.lean");
        let full_defs_content = format!(
            "-- AUTO-GENERATED BY taut lean sync; DO NOT EDIT\n{}",
            full_spec_out.spec_lean
        );
        let spec_defs_sha256 = sha256_hex(&full_defs_content);

        if check_only {
            match fs::read_to_string(&spec_defs_path) {
                Ok(existing) if existing == full_defs_content => {
                    println!("  [SPEC]       {} (up-to-date)", spec_defs_path.display());
                }
                Ok(_) => {
                    eprintln!(
                        "  [FAILED]     `{}` is out of sync with Taut sources (run `taut lean sync`)",
                        spec_defs_path.display()
                    );
                    failed_total += 1;
                    continue;
                }
                Err(_) => {
                    eprintln!(
                        "  [FAILED]     missing `{}` (run `taut lean sync`)",
                        spec_defs_path.display()
                    );
                    failed_total += 1;
                    continue;
                }
            }
        } else {
            match write_file_if_changed(&spec_defs_path, &full_defs_content) {
                Ok(changed) => {
                    println!(
                        "  [SPEC]       {} ({})",
                        spec_defs_path.display(),
                        if changed { "updated" } else { "unchanged" }
                    );
                }
                Err(e) => {
                    eprintln!("  [FAILED]     spec write `{}`: {}", spec_defs_path.display(), e);
                    failed_total += 1;
                    continue;
                }
            }
        }

        // 3 & 4. Scaffold missing external theorems (unless `--check`) & verify via real Lean 4 kernel!
        let mut receipt_entries: Vec<Lean4ReceiptEntry> = Vec::new();

        for (f, spec) in parsed_fns {
            if f.is_unsafe {
                eprintln!(
                    "  [FAILED]     `{}`: cannot certify `unsafe fn` via Lean 4 (fail-closed)",
                    f.name
                );
                target_failed += 1;
                continue;
            }
            if f.params.iter().any(|p| p.is_inout) {
                eprintln!(
                    "  [FAILED]     `{}`: `inout` parameters are not supported in Lean 4 sync",
                    f.name
                );
                target_failed += 1;
                continue;
            }
            if f.ensures.is_empty() {
                eprintln!(
                    "  [FAILED]     `{}`: requires at least one `ensures` contract to certify",
                    f.name
                );
                target_failed += 1;
                continue;
            }

            let fn_mod = module_ident_for_program_file(&prog, f.span.file_id);
            let mut single_fn = BTreeSet::new();
            single_fn.insert(f.name.clone());
            let fn_spec_out = export_verify_lean_bridge_spec(&prog, &fn_mod, Some(&single_fn));
            let Some(info) = fn_spec_out.fn_obligations.get(&f.name) else {
                eprintln!(
                    "  [FAILED]     `{}`: failed to export Lean 4 obligation (fail-closed)",
                    f.name
                );
                target_failed += 1;
                continue;
            };
            if info.has_unsafe_or_extern_dep {
                eprintln!(
                    "  [FAILED]     `{}`: {} (fail-closed safety boundary)",
                    f.name,
                    info.unsafe_reason
                        .as_deref()
                        .unwrap_or("depends on `unsafe` or `extern \"C\"`")
                );
                target_failed += 1;
                continue;
            }
            if !info.emitted_def {
                eprintln!(
                    "  [FAILED]     `{}`: body cannot be modeled purely in Lean 4 (fail-closed)",
                    f.name
                );
                target_failed += 1;
                continue;
            }

            match spec {
                VerifyLeanSpec::Inline { .. } => {
                    match verify_fn_with_lean4_bridge(&prog, f, &spec) {
                        Ok(outcome) => {
                            verified_total += 1;
                            println!(
                                "  [VERIFIED]   {} -> inline (axioms={:?}, 0 sorry)",
                                f.name, outcome.axioms
                            );
                        }
                        Err(e) => {
                            eprintln!("  [FAILED]     {} -> {}", f.name, e);
                            target_failed += 1;
                        }
                    }
                }
                VerifyLeanSpec::External {
                    ref proof_path,
                    ref theorem,
                    ..
                } => {
                    let resolved_proof = resolve_lean_proof_path(&prog, f.span.file_id, proof_path);
                    let thm_name = theorem
                        .as_deref()
                        .unwrap_or(&info.combined_prop_name);

                    if !check_only {
                        match scaffold_external_proof_file_with_import(
                            &resolved_proof,
                            "TautSpecDefs",
                            &full_spec_out.module_name,
                            thm_name,
                            &info.combined_prop_name,
                        ) {
                            Ok(true) => {
                                println!(
                                    "  [SCAFFOLDED] {} -> {}#{} (fill proof, then re-run `taut lean sync`)",
                                    f.name,
                                    resolved_proof.display(),
                                    thm_name
                                );
                                target_scaffolded += 1;
                                continue;
                            }
                            Ok(false) => {}
                            Err(e) => {
                                eprintln!("  [FAILED]     `{}` scaffold error: {}", f.name, e);
                                target_failed += 1;
                                continue;
                            }
                        }
                    } else if !resolved_proof.is_file() {
                        eprintln!(
                            "  [FAILED]     `{}`: missing Lean 4 proof file `{}` (run `taut lean sync`)",
                            f.name,
                            resolved_proof.display()
                        );
                        target_failed += 1;
                        continue;
                    }

                    match verify_external_theorem_with_kernel(
                        &lean_dir,
                        &spec_defs_path,
                        &resolved_proof,
                        &fn_spec_out,
                        info,
                        thm_name,
                    ) {
                        Ok(axioms) => {
                            let lean_src = match fs::read_to_string(&resolved_proof) {
                                Ok(s) => s,
                                Err(e) => {
                                    eprintln!(
                                        "  [FAILED]     `{}`: cannot re-read `{}`: {}",
                                        f.name,
                                        resolved_proof.display(),
                                        e
                                    );
                                    target_failed += 1;
                                    continue;
                                }
                            };
                            let src_rel = prog
                                .source_files
                                .get(f.span.file_id as usize)
                                .map(|s| rel_slash(&project_root, Path::new(s)))
                                .unwrap_or_else(|| target_str.clone());
                            let lean_rel = rel_slash(&project_root, &resolved_proof);
                            let imported_lean_files = match collect_local_imported_lean_digests(
                                &project_root,
                                &lean_dir,
                                &resolved_proof,
                            ) {
                                Ok(deps) => deps,
                                Err(e) => {
                                    eprintln!("  [FAILED]     `{}`: {}", f.name, e);
                                    target_failed += 1;
                                    continue;
                                }
                            };
                            let entry = Lean4ReceiptEntry {
                                fn_name: f.name.clone(),
                                source_file: src_rel,
                                taut_fn_sha256: compute_canonical_fn_contract_sha256(f),
                                obligation_prop: format!(
                                    "TautObligation.{}",
                                    info.combined_prop_name
                                ),
                                obligation_spec_sha256: sha256_hex(&fn_spec_out.spec_lean),
                                lean_file: lean_rel.clone(),
                                lean_file_sha256: sha256_hex(&lean_src),
                                imported_lean_files,
                                theorem: thm_name.to_string(),
                                axioms_used: axioms.clone(),
                                axioms_clean: true,
                                kernel_type_checked: true,
                                entry_sha256: String::new(),
                            };
                            receipt_entries.push(entry);
                            verified_total += 1;
                            println!(
                                "  [VERIFIED]   {} -> {}#{} (axioms={:?}, 0 sorry, kernel type-checked)",
                                f.name, lean_rel, thm_name, axioms
                            );
                        }
                        Err(e) => {
                            eprintln!("  [FAILED]     {} -> {}", f.name, e);
                            target_failed += 1;
                        }
                    }
                }
            }
        }

        scaffolded_total += target_scaffolded;
        failed_total += target_failed;

        // 5. Write or verify `.taut/lean4_receipt.json` atomically!
        let receipt_path = default_lean4_receipt_path(&prog, primary_fid)
            .unwrap_or_else(|| project_root.join(".taut").join("lean4_receipt.json"));

        if !receipt_entries.is_empty() && target_failed == 0 {
            let mut receipt = Lean4Receipt {
                format: LEAN4_RECEIPT_FORMAT.to_string(),
                lean_version: lean_version_tag(),
                spec_defs_path: rel_slash(&project_root, &spec_defs_path),
                spec_defs_sha256: spec_defs_sha256.clone(),
                entries: receipt_entries,
                receipt_sha256: String::new(),
            };
            seal_lean4_receipt(&mut receipt);

            if check_only {
                match load_and_validate_lean4_receipt(&receipt_path) {
                    Ok(existing) if existing == receipt => {
                        println!(
                            "  [RECEIPT]    {} (up-to-date, {} obligation(s) sealed)",
                            receipt_path.display(),
                            receipt.entries.len()
                        );
                    }
                    Ok(_) => {
                        eprintln!(
                            "  [FAILED]     `{}` is stale vs live Lean 4 kernel audit (run `taut lean sync`)",
                            receipt_path.display()
                        );
                        failed_total += 1;
                    }
                    Err(e) => {
                        eprintln!(
                            "  [FAILED]     receipt check `{}` failed: {} (run `taut lean sync`)",
                            receipt_path.display(),
                            e
                        );
                        failed_total += 1;
                    }
                }
            } else {
                match write_lean4_receipt_atomic(&receipt_path, &receipt) {
                    Ok(()) => {
                        println!(
                            "  [RECEIPT]    {} ({} obligation(s) sealed, format={})",
                            receipt_path.display(),
                            receipt.entries.len(),
                            LEAN4_RECEIPT_FORMAT
                        );
                    }
                    Err(e) => {
                        eprintln!("  [FAILED]     failed to write receipt: {}", e);
                        failed_total += 1;
                    }
                }
            }
        }
    }

    println!(
        "taut lean sync{}: {} obligation(s) — {} verified, {} scaffolded, {} failed",
        if check_only { " --check" } else { "" },
        total_fns,
        verified_total,
        scaffolded_total,
        failed_total
    );

    if failed_total > 0 {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}

fn cmd_lean_status(args: &[String]) -> ExitCode {
    let mut targets: Vec<String> = Vec::new();
    let mut workspace_mode = false;
    for a in args {
        match a.as_str() {
            "--workspace" => workspace_mode = true,
            s if !s.starts_with('-') => targets.push(s.to_string()),
            other => {
                eprintln!("unknown option `{}` for `taut lean status`", other);
                return ExitCode::from(2);
            }
        }
    }
    let resolved_targets = match discover_default_targets(&targets, workspace_mode) {
        Ok(ts) if !ts.is_empty() => ts,
        Ok(_) => {
            eprintln!("usage: taut lean status [file.taut|pkg_dir]... [--workspace]");
            return ExitCode::from(2);
        }
        Err(e) => {
            eprintln!("error: {}", e);
            return ExitCode::from(1);
        }
    };

    let empty_filters = BTreeSet::new();
    let mut ok = 0usize;
    let mut stale = 0usize;
    for target_path in &resolved_targets {
        let target_str = target_path.to_string_lossy().to_string();
        let Ok(prog) = load_and_parse(&target_str) else {
            eprintln!("  [ERROR]      failed to load `{}`", target_str);
            stale += 1;
            continue;
        };
        let fns = collect_lean_target_fns(&prog, false, &empty_filters);
        for f in fns {
            let Ok(Some(VerifyLeanSpec::External {
                proof_path,
                theorem,
                ..
            })) = parse_fn_lean_or_pin_spec(f)
            else {
                continue;
            };
            match verify_fn_against_lean4_receipt(&prog, f, &proof_path, theorem.as_deref()) {
                Lean4ReceiptVerdict::Verified { entry, .. } => {
                    ok += 1;
                    println!(
                        "  [OK:Lean4]   {} -> {}#{} (axioms={:?})",
                        f.name, entry.lean_file, entry.theorem, entry.axioms_used
                    );
                }
                Lean4ReceiptVerdict::MissingReceipt { .. } => {
                    stale += 1;
                    println!("  [MISSING]    {} -> {} (run `taut lean sync`)", f.name, proof_path);
                }
                Lean4ReceiptVerdict::UncoveredFn { .. } => {
                    stale += 1;
                    println!("  [UNCOVERED]  {} -> {} (run `taut lean sync`)", f.name, proof_path);
                }
                Lean4ReceiptVerdict::Drifted { reason, .. } => {
                    stale += 1;
                    println!("  [DRIFTED]    {} -> {}", f.name, reason);
                }
            }
        }
    }
    println!("taut lean status: {} verified, {} pending/drifted", ok, stale);
    if stale > 0 {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}
