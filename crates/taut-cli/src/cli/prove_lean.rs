//! Zero-boilerplate Lean 4 scaffolding & incremental proving (`taut prove --lean`).
//!
//! Inherits `taut check` target discovery (explicit files/dirs, `--workspace`, or zero-arg
//! auto-discovery from the current package / workspace `taut.toml`):
//! 1. Discovers all `@verify.lean(...)` functions across target files/packages.
//! 2. Syncs read-only `.taut/lean/<pkg>/TautSpec.lean` containing single-source
//!    `TautObligation.<fn>_ensures*` propositions (zero split-brain).
//! 3. Non-destructively creates or appends missing theorem skeletons in external
//!    `@verify.lean(proof = "...")` files while preserving 100% of existing proofs.
//! 4. Immediately verifies ready proofs incrementally via `<cache_root>/lean_certs/`.

use super::common::load_and_parse;
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use taut_syntax::{FnDecl, Item};
use taut_verify::{
    VerifyLeanSpec, default_taut_lean_spec_path, export_verify_lean_bridge_spec,
    has_verify_lean_attr, module_ident_for_program_file, parse_verify_lean_attr,
    resolve_lean_proof_path, scaffold_external_proof_file, verify_fn_with_lean4_bridge,
    write_file_if_changed,
};

/// Shared target discovery matching `taut check` conventions, plus zero-arg package/workspace
/// auto-discovery so users never have to manually list files on every run.
pub(crate) fn discover_default_targets(
    explicit: &[String],
    workspace_mode: bool,
) -> Result<Vec<PathBuf>, String> {
    if workspace_mode {
        let start = Path::new(explicit.first().map(|s| s.as_str()).unwrap_or("."));
        return taut_pkg::resolve_workspace_member_dirs(start);
    }
    if !explicit.is_empty() {
        return Ok(explicit.iter().map(PathBuf::from).collect());
    }
    let cwd = Path::new(".");
    if cwd.join("taut.toml").is_file() {
        if let Ok(members) = taut_pkg::resolve_workspace_member_dirs(cwd) {
            return Ok(members);
        }
        return Ok(vec![PathBuf::from(".")]);
    }
    let has_taut_files = fs::read_dir(cwd)
        .ok()
        .into_iter()
        .flatten()
        .flatten()
        .any(|e| e.path().extension().and_then(|s| s.to_str()) == Some("taut"));
    if has_taut_files {
        return Ok(vec![PathBuf::from(".")]);
    }
    if let Ok(members) = taut_pkg::resolve_workspace_member_dirs(cwd) {
        return Ok(members);
    }
    Ok(Vec::new())
}

pub(crate) fn cmd_prove(args: &[String]) -> ExitCode {
    let mut targets: Vec<String> = Vec::new();
    let mut fn_filters: BTreeSet<String> = BTreeSet::new();
    let mut workspace_mode = false;
    let mut use_lean = false;
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--lean" | "--lean4" => {
                use_lean = true;
                i += 1;
            }
            "--workspace" => {
                workspace_mode = true;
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
                eprintln!(
                    "unknown option `{}` for `taut prove` (run `taut prove --help`)",
                    other
                );
                return ExitCode::from(2);
            }
        }
    }
    // Default to Lean 4 prover if no other prover backend flag was specified.
    let _ = use_lean;

    let resolved_targets = match discover_default_targets(&targets, workspace_mode) {
        Ok(ts) if !ts.is_empty() => ts,
        Ok(_) => {
            eprintln!(
                "usage: taut prove --lean [file.taut|pkg_dir]... [--workspace [dir]] [--fn <name>]"
            );
            eprintln!("hint: run inside a directory containing `taut.toml` or `.taut` files, or pass target paths explicitly.");
            return ExitCode::from(2);
        }
        Err(e) => {
            eprintln!("error: {}", e);
            return ExitCode::from(1);
        }
    };

    let mut verified_cached = 0usize;
    let mut verified_fresh = 0usize;
    let mut scaffolded = 0usize;
    let mut failed = 0usize;
    let mut total_lean_fns = 0usize;

    for target_path in &resolved_targets {
        let target_str = target_path.to_string_lossy().to_string();
        let prog = match load_and_parse(&target_str) {
            Ok(p) => p,
            Err(e) => {
                eprintln!("error: failed to load `{}`: {}", target_str, e);
                failed += 1;
                continue;
            }
        };

        let target_is_std = taut_verify::canonical_std_rel_path(&target_str).is_some()
            || target_str == "std"
            || target_str.ends_with("/std")
            || target_str.ends_with("\\std");
        let is_std_fid = |fid: u32| -> bool {
            prog.source_files
                .get(fid as usize)
                .is_some_and(|p| taut_verify::canonical_std_rel_path(p).is_some())
        };

        let mut lean_fns: Vec<&FnDecl> = Vec::new();
        for item in &prog.items {
            match item {
                Item::Fn(f) => {
                    if has_verify_lean_attr(f) && (target_is_std || !is_std_fid(f.span.file_id)) {
                        if fn_filters.is_empty() || fn_filters.contains(&f.name) {
                            lean_fns.push(f);
                        }
                    }
                }
                Item::Impl(imp) => {
                    for m in &imp.methods {
                        if has_verify_lean_attr(m) && (target_is_std || !is_std_fid(m.span.file_id))
                        {
                            if fn_filters.is_empty() || fn_filters.contains(&m.name) {
                                lean_fns.push(m);
                            }
                        }
                    }
                }
                _ => {}
            }
        }

        if lean_fns.is_empty() {
            println!("  [SKIP]       {} (no `@verify.lean` functions found)", target_str);
            continue;
        }
        total_lean_fns += lean_fns.len();

        let primary_fid = lean_fns[0].span.file_id;
        let mod_name = module_ident_for_program_file(&prog, primary_fid);
        let spec_out = export_verify_lean_bridge_spec(&prog, &mod_name, None);
        if let Some(spec_path) = default_taut_lean_spec_path(&prog, primary_fid) {
            let full_spec = format!(
                "-- AUTO-GENERATED BY taut prove --lean; DO NOT EDIT\n{}",
                spec_out.spec_lean
            );
            match write_file_if_changed(&spec_path, &full_spec) {
                Ok(changed) => {
                    let tag = if changed { "updated" } else { "unchanged" };
                    println!("  [SPEC]       {} ({})", spec_path.display(), tag);
                }
                Err(e) => {
                    eprintln!("  [FAILED]     spec write `{}`: {}", spec_path.display(), e);
                    failed += 1;
                }
            }
        }

        for f in lean_fns {
            let spec = match parse_verify_lean_attr(f) {
                Ok(Some(s)) => s,
                Ok(None) => continue,
                Err((msg, _)) => {
                    eprintln!("  [FAILED]     `{}`: {}", f.name, msg);
                    failed += 1;
                    continue;
                }
            };

            let Some(info) = spec_out.fn_obligations.get(&f.name) else {
                eprintln!(
                    "  [FAILED]     `{}`: could not export Lean 4 obligation (fail-closed)",
                    f.name
                );
                failed += 1;
                continue;
            };
            if info.has_unsafe_or_extern_dep {
                eprintln!(
                    "  [FAILED]     `{}`: {} (fail-closed safety boundary)",
                    f.name,
                    info.unsafe_reason
                        .as_deref()
                        .unwrap_or("depends on unsafe/extern symbol")
                );
                failed += 1;
                continue;
            }
            if !info.emitted_def {
                eprintln!(
                    "  [FAILED]     `{}`: body cannot be modeled in Lean 4 (fail-closed)",
                    f.name
                );
                failed += 1;
                continue;
            }

            if let VerifyLeanSpec::External {
                ref proof_path,
                ref theorem,
                ..
            } = spec
            {
                let resolved = resolve_lean_proof_path(&prog, f.span.file_id, proof_path);
                let thm_name = theorem
                    .as_deref()
                    .unwrap_or(&info.combined_prop_name);
                match scaffold_external_proof_file(
                    &resolved,
                    &spec_out.module_name,
                    thm_name,
                    &info.combined_prop_name,
                ) {
                    Ok(true) => {
                        println!(
                            "  [SCAFFOLDED] {} -> {}::{} (fill proof, then run `taut check`)",
                            f.name,
                            resolved.display(),
                            thm_name
                        );
                        scaffolded += 1;
                        continue;
                    }
                    Ok(false) => {}
                    Err(e) => {
                        eprintln!("  [FAILED]     `{}` scaffold error: {}", f.name, e);
                        failed += 1;
                        continue;
                    }
                }
            }

            match verify_fn_with_lean4_bridge(&prog, f, &spec) {
                Ok(outcome) => {
                    if outcome.cached {
                        verified_cached += 1;
                        println!(
                            "  [CACHED]     {} -> {} (0.0ms, 0 sorryAx)",
                            f.name, outcome.proof_target
                        );
                    } else {
                        verified_fresh += 1;
                        println!(
                            "  [VERIFIED]   {} -> {} ({:.1}ms, axioms={:?})",
                            f.name, outcome.proof_target, outcome.elapsed_ms, outcome.axioms
                        );
                    }
                }
                Err(e) => {
                    failed += 1;
                    eprintln!("  [FAILED]     {} -> {}", f.name, e);
                }
            }
        }
    }

    println!(
        "taut prove --lean: {} target fn(s) — {} verified ({} cached, {} fresh), {} scaffolded (needs proof), {} failed",
        total_lean_fns,
        verified_cached + verified_fresh,
        verified_cached,
        verified_fresh,
        scaffolded,
        failed
    );

    if failed > 0 {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}
