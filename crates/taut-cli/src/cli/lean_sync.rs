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
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use taut_syntax::{FnDecl, Item};
use taut_verify::{
    LEAN4_RECEIPT_FORMAT, Lean4Receipt, Lean4ReceiptEntry, LeanSyncEngine, TAUT_LEAN_ENGINE_TAG,
    VerifyLeanSpec, collect_local_imported_lean_digests, compute_canonical_fn_contract_sha256,
    default_lean4_receipt_path, ensure_lean4_project_files, export_verify_lean_bridge_spec,
    has_lean_verify_pin_attr, has_verify_lean_attr, lean4::sha256_hex, lean_version_tag,
    load_and_validate_lean4_receipt, module_ident_for_program_file, parse_verify_lean_attr,
    parse_verify_pin_lean_spec, resolve_lean_proof_path, resolve_project_root_for_file,
    scaffold_external_proof_file_with_import, seal_lean4_receipt,
    verify_external_theorem_with_engine, verify_fn_with_lean4_bridge_with_engine,
    write_file_if_changed, write_lean4_receipt_atomic,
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
        let is_pos_lean_domain_pin = f.ensures.is_empty()
            && matches!(
                parse_verify_lean_attr(f),
                Ok(Some(VerifyLeanSpec::External {
                    positional: true,
                    ..
                }))
            );
        let annotated = (has_verify_lean_attr(f) && !is_pos_lean_domain_pin)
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
        eprintln!("usage: taut lean <sync|status> [file.taut|pkg_dir]... [--dir proofs/lean4] [--engine auto|taut-lean|lean4|both] [--workspace] [--check] [--fn <name>]");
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
    let mut engine = LeanSyncEngine::Auto;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--dir" if i + 1 < args.len() => {
                lean_dir_override = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--engine" if i + 1 < args.len() => {
                match LeanSyncEngine::parse_cli(&args[i + 1]) {
                    Ok(e) => engine = e,
                    Err(msg) => {
                        eprintln!("error: {}", msg);
                        return ExitCode::from(2);
                    }
                }
                i += 2;
            }
            s if s.starts_with("--engine=") => {
                match LeanSyncEngine::parse_cli(&s["--engine=".len()..]) {
                    Ok(e) => engine = e,
                    Err(msg) => {
                        eprintln!("error: {}", msg);
                        return ExitCode::from(2);
                    }
                }
                i += 1;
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
                "usage: taut lean sync [file.taut|pkg_dir]... [--dir proofs/lean4] [--engine auto|taut-lean|lean4|both] [--workspace] [--check] [--fn <name>]"
            );
            eprintln!("hint: run inside a directory containing `taut.toml` or `.taut` files, or pass target paths explicitly.");
            return ExitCode::from(2);
        }
        Err(e) => {
            eprintln!("error: {}", e);
            return ExitCode::from(1);
        }
    };

    run_lean_sync_targets_with_engine(
        &resolved_targets,
        lean_dir_override.as_deref(),
        &fn_filters,
        check_only,
        engine,
    )
}

fn canon_path_key(path: &Path) -> PathBuf {
    if let Ok(c) = fs::canonicalize(path) {
        return c;
    }
    let mut missing: Vec<std::ffi::OsString> = Vec::new();
    let mut cur = path;
    while let Some(parent) = cur.parent() {
        if let Some(name) = cur.file_name() {
            missing.push(name.to_os_string());
        }
        if !parent.as_os_str().is_empty()
            && let Ok(mut c) = fs::canonicalize(parent)
        {
            for part in missing.into_iter().rev() {
                c.push(part);
            }
            return c;
        }
        cur = parent;
    }
    path.to_path_buf()
}

struct LoadedSyncTarget {
    target_str: String,
    prog: taut_syntax::Program,
    target_is_std: bool,
    project_root: PathBuf,
    lean_dir_key: PathBuf,
    receipt_key: PathBuf,
    mod_name: String,
    owned_fn_keys: BTreeSet<(String, PathBuf)>,
}

struct LeanDirGroup {
    lean_dir: PathBuf,
    lib_modules: BTreeSet<String>,
    spec_chunks: Vec<String>,
    used_mod_names: BTreeSet<String>,
    seen_fn_keys: BTreeSet<(String, PathBuf)>,
    spec_defs_path: PathBuf,
    spec_defs_sha256: String,
    ready: bool,
}

struct PendingReceiptBatch {
    receipt_path: PathBuf,
    spec_defs_path_rel: String,
    spec_defs_sha256: String,
    entries: Vec<Lean4ReceiptEntry>,
    synced_fn_keys: BTreeSet<(String, String)>,
    full_source_files: BTreeSet<String>,
    any_failed: bool,
    used_taut_lean: bool,
    used_lean4: bool,
    lean4_ver_tag: Option<String>,
}

pub(crate) fn run_lean_sync_targets_with_engine(
    resolved_targets: &[PathBuf],
    lean_dir_override: Option<&Path>,
    fn_filters: &BTreeSet<String>,
    check_only: bool,
    engine: LeanSyncEngine,
) -> ExitCode {
    let mut verified_total = 0usize;
    let mut scaffolded_total = 0usize;
    let mut failed_total = 0usize;
    let mut total_fns = 0usize;

    let empty_filters = BTreeSet::new();
    let mut loaded_targets: Vec<LoadedSyncTarget> = Vec::new();
    let mut lean_dir_groups: BTreeMap<PathBuf, LeanDirGroup> = BTreeMap::new();
    let mut receipt_batches: BTreeMap<PathBuf, PendingReceiptBatch> = BTreeMap::new();

    // Phase 1: Load targets, collect ALL Lean-annotated functions per target for `TautSpecDefs.lean`
    // and `lakefile.toml` (so `--fn` never strips untouched functions from `TautSpecDefs.lean`),
    // and group by canonical `lean_dir` and `receipt_path`.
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
        let all_lean_fns = collect_lean_target_fns(&prog, target_is_std, &empty_filters);
        let selected_lean_fns = collect_lean_target_fns(&prog, target_is_std, fn_filters);
        if all_lean_fns.is_empty() || selected_lean_fns.is_empty() {
            println!(
                "  [SKIP]       {} (no `@verify.lean` or Lean `@verify.pin` obligations found)",
                target_str
            );
            continue;
        }

        let primary_fid = all_lean_fns[0].span.file_id;
        let project_root = resolve_project_root_for_file(&prog, primary_fid)
            .or_else(|| std::env::current_dir().ok())
            .unwrap_or_else(|| PathBuf::from("."));
        let lean_dir = match lean_dir_override {
            Some(d) if d.is_absolute() => d.to_path_buf(),
            Some(d) => project_root.join(d),
            None => project_root.join("proofs").join("lean4"),
        };
        let lean_dir_key = canon_path_key(&lean_dir);
        let receipt_path = default_lean4_receipt_path(&prog, primary_fid)
            .unwrap_or_else(|| project_root.join(".taut").join("lean4_receipt.json"));
        let receipt_key = canon_path_key(&receipt_path);

        let fn_identity = |f: &FnDecl| -> (String, PathBuf) {
            let src_path = prog
                .source_files
                .get(f.span.file_id as usize)
                .map(|s| canon_path_key(Path::new(s)))
                .unwrap_or_else(|| PathBuf::from(&target_str));
            (f.name.clone(), src_path)
        };

        let group = lean_dir_groups
            .entry(lean_dir_key.clone())
            .or_insert_with(|| LeanDirGroup {
                spec_defs_path: lean_dir.join("TautSpecDefs.lean"),
                lean_dir: lean_dir.clone(),
                lib_modules: BTreeSet::new(),
                spec_chunks: Vec::new(),
                used_mod_names: BTreeSet::new(),
                seen_fn_keys: BTreeSet::new(),
                spec_defs_sha256: String::new(),
                ready: false,
            });

        // Deduplicate obligations across targets that resolve to the same package (e.g. passing
        // two `.taut` files from one `taut.toml` package where `load_and_parse` loads the whole pkg).
        let mut owned_fn_keys: BTreeSet<(String, PathBuf)> = BTreeSet::new();
        let mut new_all_fns: Vec<&FnDecl> = Vec::new();
        for f in &all_lean_fns {
            let key = fn_identity(f);
            if group.seen_fn_keys.insert(key.clone()) {
                owned_fn_keys.insert(key);
                new_all_fns.push(*f);
            }
        }
        if new_all_fns.is_empty() {
            continue;
        }
        let has_new_selected = selected_lean_fns
            .iter()
            .any(|f| owned_fn_keys.contains(&fn_identity(f)));
        if !has_new_selected {
            continue;
        }

        let mut all_target_fn_names: BTreeSet<String> = BTreeSet::new();
        let mut target_lib_modules: Vec<String> = Vec::new();
        for f in &new_all_fns {
            if let Ok(Some(spec)) = parse_fn_lean_or_pin_spec(f) {
                all_target_fn_names.insert(f.name.clone());
                if let VerifyLeanSpec::External { ref proof_path, .. } = spec {
                    let abs_proof = resolve_lean_proof_path(&prog, f.span.file_id, proof_path);
                    let parent_matches = abs_proof.parent().is_some_and(|p| {
                        canon_path_key(p) == lean_dir_key || p == lean_dir.as_path()
                    });
                    if parent_matches
                        && let Some(stem) = abs_proof.file_stem().and_then(|s| s.to_str())
                    {
                        target_lib_modules.push(stem.to_string());
                        if abs_proof.is_file()
                            && let Ok(local_deps) = collect_local_imported_lean_digests(
                                &project_root,
                                &lean_dir,
                                &abs_proof,
                            )
                        {
                            for (dep_rel, _) in local_deps {
                                let dep_abs = project_root.join(&dep_rel);
                                if dep_abs
                                    .parent()
                                    .is_some_and(|p| canon_path_key(p) == lean_dir_key)
                                    && let Some(dstem) =
                                        dep_abs.file_stem().and_then(|s| s.to_str())
                                {
                                    target_lib_modules.push(dstem.to_string());
                                }
                            }
                        }
                    }
                }
            }
        }

        for m in target_lib_modules {
            group.lib_modules.insert(m);
        }
        let base_mod = module_ident_for_program_file(&prog, primary_fid);
        let mod_name = if group.used_mod_names.insert(base_mod.clone()) {
            base_mod
        } else {
            let mut idx = 2usize;
            loop {
                let cand = format!("{}_{}", base_mod, idx);
                if group.used_mod_names.insert(cand.clone()) {
                    break cand;
                }
                idx += 1;
            }
        };
        let full_spec_out =
            export_verify_lean_bridge_spec(&prog, &mod_name, Some(&all_target_fn_names));
        group.spec_chunks.push(full_spec_out.spec_lean);

        receipt_batches
            .entry(receipt_key.clone())
            .or_insert_with(|| PendingReceiptBatch {
                receipt_path: receipt_path.clone(),
                spec_defs_path_rel: rel_slash(&project_root, &group.spec_defs_path),
                spec_defs_sha256: String::new(),
                entries: Vec::new(),
                synced_fn_keys: BTreeSet::new(),
                full_source_files: BTreeSet::new(),
                any_failed: false,
                used_taut_lean: false,
                used_lean4: false,
                lean4_ver_tag: None,
            });

        loaded_targets.push(LoadedSyncTarget {
            target_str,
            prog,
            target_is_std,
            project_root,
            lean_dir_key,
            receipt_key,
            mod_name,
            owned_fn_keys,
        });
    }

    // Phase 2: Ensure `lean-toolchain` / `lakefile.toml` and write/check `TautSpecDefs.lean`
    // once per canonical `lean_dir`.
    for group in lean_dir_groups.values_mut() {
        let lib_modules: Vec<String> = group.lib_modules.iter().cloned().collect();
        match ensure_lean4_project_files(&group.lean_dir, &lib_modules, check_only) {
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

        let full_defs_content = if group.spec_chunks.len() == 1 {
            format!(
                "-- AUTO-GENERATED BY taut lean sync; DO NOT EDIT\n{}",
                group.spec_chunks[0]
            )
        } else {
            // Isolate each target's `open TautSpec_<mod>` inside a Lean 4 `section ... end`
            // so shared prelude identifiers (`tautGet`, `TautResult`) never become ambiguous across
            // targets sharing one `TautSpecDefs.lean`!
            let mut joined = String::from("-- AUTO-GENERATED BY taut lean sync; DO NOT EDIT\n");
            for chunk in &group.spec_chunks {
                joined.push_str("section\n");
                joined.push_str(chunk);
                if !chunk.ends_with('\n') {
                    joined.push('\n');
                }
                joined.push_str("end\n\n");
            }
            joined
        };
        group.spec_defs_sha256 = sha256_hex(&full_defs_content);

        if check_only {
            match fs::read_to_string(&group.spec_defs_path) {
                Ok(existing) if existing == full_defs_content => {
                    println!("  [SPEC]       {} (up-to-date)", group.spec_defs_path.display());
                    group.ready = true;
                }
                Ok(_) => {
                    eprintln!(
                        "  [FAILED]     `{}` is out of sync with Taut sources (run `taut lean sync`)",
                        group.spec_defs_path.display()
                    );
                    failed_total += 1;
                }
                Err(_) => {
                    eprintln!(
                        "  [FAILED]     missing `{}` (run `taut lean sync`)",
                        group.spec_defs_path.display()
                    );
                    failed_total += 1;
                }
            }
        } else {
            match write_file_if_changed(&group.spec_defs_path, &full_defs_content) {
                Ok(changed) => {
                    println!(
                        "  [SPEC]       {} ({})",
                        group.spec_defs_path.display(),
                        if changed { "updated" } else { "unchanged" }
                    );
                    group.ready = true;
                }
                Err(e) => {
                    eprintln!(
                        "  [FAILED]     spec write `{}`: {}",
                        group.spec_defs_path.display(),
                        e
                    );
                    failed_total += 1;
                }
            }
        }
    }

    // Phase 3: Scaffold missing external theorems (unless `--check`) & verify via real Lean 4 kernel,
    // accumulating verified entries per canonical `receipt_path`.
    for loaded in &loaded_targets {
        let Some(group) = lean_dir_groups.get(&loaded.lean_dir_key) else {
            continue;
        };
        let Some(batch) = receipt_batches.get_mut(&loaded.receipt_key) else {
            continue;
        };
        if !group.ready {
            batch.any_failed = true;
            continue;
        }
        batch.spec_defs_path_rel = rel_slash(&loaded.project_root, &group.spec_defs_path);
        batch.spec_defs_sha256 = group.spec_defs_sha256.clone();

        let is_owned = |f: &FnDecl| -> bool {
            let src_path = loaded
                .prog
                .source_files
                .get(f.span.file_id as usize)
                .map(|s| canon_path_key(Path::new(s)))
                .unwrap_or_else(|| PathBuf::from(&loaded.target_str));
            loaded.owned_fn_keys.contains(&(f.name.clone(), src_path))
        };

        if fn_filters.is_empty() {
            for f in collect_lean_target_fns(&loaded.prog, loaded.target_is_std, &empty_filters)
                .into_iter()
                .filter(|f| is_owned(f))
            {
                let src_rel = loaded
                    .prog
                    .source_files
                    .get(f.span.file_id as usize)
                    .map(|s| rel_slash(&loaded.project_root, Path::new(s)))
                    .unwrap_or_else(|| loaded.target_str.clone());
                batch.full_source_files.insert(src_rel);
            }
        }

        let lean_fns: Vec<&FnDecl> =
            collect_lean_target_fns(&loaded.prog, loaded.target_is_std, fn_filters)
                .into_iter()
                .filter(|f| is_owned(f))
                .collect();
        total_fns += lean_fns.len();

        let mut target_failed = 0usize;
        let mut target_scaffolded = 0usize;

        for f in lean_fns {
            let spec = match parse_fn_lean_or_pin_spec(f) {
                Ok(Some(s)) => s,
                Ok(None) => continue,
                Err(e) => {
                    eprintln!("  [FAILED]     `{}`: {}", f.name, e);
                    target_failed += 1;
                    continue;
                }
            };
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

            let fn_mod = module_ident_for_program_file(&loaded.prog, f.span.file_id);
            let mut single_fn = BTreeSet::new();
            single_fn.insert(f.name.clone());
            let fn_spec_out =
                export_verify_lean_bridge_spec(&loaded.prog, &fn_mod, Some(&single_fn));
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
                    match verify_fn_with_lean4_bridge_with_engine(&loaded.prog, f, &spec, engine) {
                        Ok((outcome, eng_label)) => {
                            verified_total += 1;
                            println!(
                                "  [VERIFIED]   {} -> inline (engine={}, {:.1}ms, axioms={:?}, 0 sorry)",
                                f.name, eng_label, outcome.elapsed_ms, outcome.axioms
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
                    let resolved_proof =
                        resolve_lean_proof_path(&loaded.prog, f.span.file_id, proof_path);
                    let thm_name = theorem
                        .as_deref()
                        .unwrap_or(&info.combined_prop_name);

                    if !check_only {
                        match scaffold_external_proof_file_with_import(
                            &resolved_proof,
                            "TautSpecDefs",
                            &loaded.mod_name,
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

                    match verify_external_theorem_with_engine(
                        &group.lean_dir,
                        &group.spec_defs_path,
                        &resolved_proof,
                        &fn_spec_out,
                        info,
                        thm_name,
                        engine,
                    ) {
                        Ok(outcome) => {
                            let axioms = outcome.axioms;
                            if outcome.engine_used == "taut-lean" {
                                batch.used_taut_lean = true;
                            } else if outcome.engine_used == "taut-lean+lean4" {
                                batch.used_taut_lean = true;
                                batch.used_lean4 = true;
                                batch.lean4_ver_tag = Some(lean_version_tag());
                            } else {
                                batch.used_lean4 = true;
                                batch.lean4_ver_tag = Some(outcome.lean_version.clone());
                            }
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
                            let src_rel = loaded
                                .prog
                                .source_files
                                .get(f.span.file_id as usize)
                                .map(|s| rel_slash(&loaded.project_root, Path::new(s)))
                                .unwrap_or_else(|| loaded.target_str.clone());
                            let lean_rel = rel_slash(&loaded.project_root, &resolved_proof);
                            let imported_lean_files = match collect_local_imported_lean_digests(
                                &loaded.project_root,
                                &group.lean_dir,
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
                                source_file: src_rel.clone(),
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
                                extra_axioms: Vec::new(),
                                axioms_clean: true,
                                kernel_type_checked: true,
                                state: taut_verify::LeanReceiptState::Verified,
                                entry_sha256: String::new(),
                            };
                            batch.synced_fn_keys.insert((f.name.clone(), src_rel));
                            batch.entries.push(entry);
                            verified_total += 1;
                            println!(
                                "  [VERIFIED]   {} -> {}#{} (engine={}, {:.1}ms, axioms={:?}, 0 sorry, kernel type-checked)",
                                f.name, lean_rel, thm_name, outcome.engine_used, outcome.elapsed_ms, axioms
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
        if target_failed > 0 {
            batch.any_failed = true;
        }
    }

    // Phase 4: Merge, seal, and write/verify `.taut/lean4_receipt.json` once per canonical
    // `receipt_path` (preserving valid untouched entries on `--fn` or partial-target syncs, and
    // never clobbering earlier targets in multi-target `--workspace` runs!).
    for batch in receipt_batches.values() {
        if batch.entries.is_empty() || batch.any_failed {
            continue;
        }
        let mut merged_entries = batch.entries.clone();
        if let Ok(existing) = load_and_validate_lean4_receipt(&batch.receipt_path) {
            for old in existing.entries {
                let replaced_fn = batch
                    .synced_fn_keys
                    .contains(&(old.fn_name.clone(), old.source_file.clone()));
                let replaced_file =
                    fn_filters.is_empty() && batch.full_source_files.contains(&old.source_file);
                if !replaced_fn && !replaced_file {
                    merged_entries.push(old);
                }
            }
        }

        let receipt_lean_version = if batch.used_taut_lean && batch.used_lean4 {
            format!(
                "taut-lean+lean4 ({})",
                batch
                    .lean4_ver_tag
                    .clone()
                    .unwrap_or_else(lean_version_tag)
            )
        } else if batch.used_taut_lean {
            TAUT_LEAN_ENGINE_TAG.to_string()
        } else {
            batch
                .lean4_ver_tag
                .clone()
                .unwrap_or_else(lean_version_tag)
        };
        let mut receipt = Lean4Receipt {
            format: LEAN4_RECEIPT_FORMAT.to_string(),
            lean_version: receipt_lean_version,
            spec_defs_path: batch.spec_defs_path_rel.clone(),
            spec_defs_sha256: batch.spec_defs_sha256.clone(),
            entries: merged_entries,
            theorem_axioms: std::collections::BTreeMap::new(),
            receipt_sha256: String::new(),
        };
        seal_lean4_receipt(&mut receipt);

        if check_only {
            match load_and_validate_lean4_receipt(&batch.receipt_path) {
                Ok(existing) if existing == receipt => {
                    println!(
                        "  [RECEIPT]    {} (up-to-date, {} obligation(s) sealed)",
                        batch.receipt_path.display(),
                        receipt.entries.len()
                    );
                }
                Ok(_) => {
                    eprintln!(
                        "  [FAILED]     `{}` is stale vs live Lean 4 kernel audit (run `taut lean sync`)",
                        batch.receipt_path.display()
                    );
                    failed_total += 1;
                }
                Err(e) => {
                    eprintln!(
                        "  [FAILED]     receipt check `{}` failed: {} (run `taut lean sync`)",
                        batch.receipt_path.display(),
                        e
                    );
                    failed_total += 1;
                }
            }
        } else {
            match write_lean4_receipt_atomic(&batch.receipt_path, &receipt) {
                Ok(()) => {
                    println!(
                        "  [RECEIPT]    {} ({} obligation(s) sealed, format={})",
                        batch.receipt_path.display(),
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

    let mut counts = taut_verify::LeanReceiptStateCounts::default();
    let mut non_verified = 0usize;
    for target_path in &resolved_targets {
        let target_str = target_path.to_string_lossy().to_string();
        let Ok(prog) = load_and_parse(&target_str) else {
            eprintln!("  [ERROR]      failed to load `{}`", target_str);
            non_verified += 1;
            continue;
        };
        let (_prog_counts, statuses) =
            taut_verify::collect_program_lean_receipt_statuses(&prog, None, false, false);
        for st in statuses {
            counts.increment(st.state);
            let target_ref = match (&st.lean_file, &st.theorem) {
                (Some(lf), Some(thm)) => format!("{}#{}", lf, thm),
                (Some(lf), None) => lf.clone(),
                _ => "<inline>".to_string(),
            };
            let detail = st
                .detail
                .as_deref()
                .map(|d| format!(" — {}", d))
                .unwrap_or_default();
            match st.state {
                taut_verify::LeanReceiptState::Verified => {
                    println!(
                        "  [VERIFIED]              {} [{}] -> {} (axioms={:?})",
                        st.fn_name, st.binding_kind, target_ref, st.axioms_used
                    );
                }
                taut_verify::LeanReceiptState::Pending => {
                    non_verified += 1;
                    println!(
                        "  [PENDING]               {} [{}] -> {}{}",
                        st.fn_name, st.binding_kind, target_ref, detail
                    );
                }
                taut_verify::LeanReceiptState::NotGenerated => {
                    non_verified += 1;
                    println!(
                        "  [NOT_GENERATED]         {} [{}] -> {}{}",
                        st.fn_name, st.binding_kind, target_ref, detail
                    );
                }
                taut_verify::LeanReceiptState::Unsupported => {
                    non_verified += 1;
                    println!(
                        "  [UNSUPPORTED]           {} [{}] -> {}{}",
                        st.fn_name, st.binding_kind, target_ref, detail
                    );
                }
                taut_verify::LeanReceiptState::ExternalAssumptions => {
                    non_verified += 1;
                    println!(
                        "  [EXTERNAL_ASSUMPTIONS]  {} [{}] -> {} (extra_axioms={:?}){}",
                        st.fn_name, st.binding_kind, target_ref, st.extra_axioms, detail
                    );
                }
            }
        }
    }
    println!(
        "taut lean status: verified={}, pending={}, not_generated={}, unsupported={}, external_assumptions={}",
        counts.verified,
        counts.pending,
        counts.not_generated,
        counts.unsupported,
        counts.external_assumptions
    );
    if non_verified > 0 {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}
