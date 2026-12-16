//! Pure-Taut CLI Tool Runner (`D-75` Stage 1) — On-demand cached native execution of
//! `packages/taut-{polyglot,evolve,wasm,pkg,pkg/api,gpu/codegen}/`, replacing retired satellite Rust
//! crates with zero CLI or platform regressions.

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};
use taut_syntax::*;

pub(crate) fn sanitize_ident(s: &str) -> String {
    let mut out = String::with_capacity(s.len().max(1));
    if s.as_bytes().first().is_some_and(|b| b.is_ascii_digit()) {
        out.push('_');
    }
    for ch in s.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() {
        "taut_module".into()
    } else {
        out
    }
}

/// Pure path-resolution kernel for `find_pure_tool_entry`, parameterized over env/CWD/exe/manifest
/// inputs so unit tests can verify installed prefix layouts without relying on `CARGO_MANIFEST_DIR`
/// or mutating process-wide environment variables.
fn find_pure_tool_entry_with(
    pkg_name: &str,
    pkgs_dir_env: Option<&str>,
    std_dir_envs: &[&str],
    cwd: Option<&Path>,
    exe: Option<&Path>,
    manifest_dir: Option<&Path>,
) -> Result<PathBuf, String> {
    let mut candidates: Vec<PathBuf> = Vec::new();
    if let Some(pdir) = pkgs_dir_env {
        let trimmed = pdir.trim();
        if !trimmed.is_empty() {
            candidates.push(PathBuf::from(trimmed).join(pkg_name).join("main.taut"));
        }
    }
    for sdir in std_dir_envs {
        let trimmed = sdir.trim();
        if !trimmed.is_empty() {
            let sp = PathBuf::from(trimmed);
            if let Some(parent) = sp.parent() {
                candidates.push(parent.join("packages").join(pkg_name).join("main.taut"));
            }
        }
    }
    if let Some(cwd_path) = cwd {
        let mut cur: Option<&Path> = Some(cwd_path);
        for _ in 0..8 {
            if let Some(dir) = cur {
                candidates.push(dir.join("packages").join(pkg_name).join("main.taut"));
                cur = dir.parent();
            } else {
                break;
            }
        }
    }
    if let Some(exe_path) = exe {
        let mut cur = exe_path.parent();
        for _ in 0..8 {
            if let Some(dir) = cur {
                candidates.push(dir.join("packages").join(pkg_name).join("main.taut"));
                candidates.push(dir.join("share/taut/packages").join(pkg_name).join("main.taut"));
                cur = dir.parent();
            } else {
                break;
            }
        }
    }
    if let Some(mdir) = manifest_dir {
        candidates.push(mdir.join("../../packages").join(pkg_name).join("main.taut"));
    }

    for cand in candidates {
        if cand.is_file() {
            return Ok(cand.canonicalize().unwrap_or(cand));
        }
    }
    Err(format!(
        "unable to locate Pure-Taut tool `packages/{pkg_name}/main.taut` (set `TAUT_PACKAGES_DIR` or run from a Taut checkout)"
    ))
}

/// Locates `packages/<pkg_name>/main.taut` across env overrides, workspace ancestors,
/// installed executable siblings, and compile-time source fallback.
pub(crate) fn find_pure_tool_entry(pkg_name: &str) -> Result<PathBuf, String> {
    let pkgs_dir_env = env::var("TAUT_PACKAGES_DIR").ok();
    let std_dir_owned: Vec<String> = ["TAUT_STD_DIR", "TAUT_STD"]
        .into_iter()
        .filter_map(|k| env::var(k).ok())
        .collect();
    let std_dir_refs: Vec<&str> = std_dir_owned.iter().map(|s| s.as_str()).collect();
    let cwd = env::current_dir().ok();
    let exe = env::current_exe().ok();
    find_pure_tool_entry_with(
        pkg_name,
        pkgs_dir_env.as_deref(),
        &std_dir_refs,
        cwd.as_deref(),
        exe.as_deref(),
        Some(Path::new(env!("CARGO_MANIFEST_DIR"))),
    )
}

#[cfg(test)]
use taut_lower::gpu_bridge::PURE_TOOL_SKIP_DIRS;

/// Deterministic 128-bit content hash over all non-test `.taut` sources recursively under `pkg_dir`
/// (plus sibling `tile/`/`shader/` for `packages/taut-gpu/graph` and `packages/taut-compiler/syntax`
/// for `packages/taut-pkg/api`) plus compiler version, running executable identity, and host OS/arch (`DEF-147`).
fn hash_package_sources_with_exe_id(pkg_dir: &Path, exe_id: &str) -> Result<String, String> {
    let base = taut_lower::gpu_bridge::hash_gpu_tool_sources_with_exe_id(pkg_dir, exe_id)?;
    let norm = pkg_dir.to_string_lossy().replace('\\', "/");
    if norm.ends_with("/taut-pkg/api") || norm.ends_with("taut-pkg/api") {
        if let Some(pkgs_root) = pkg_dir.parent().and_then(|p| p.parent()) {
            let syn_dir = pkgs_root.join("taut-compiler").join("syntax");
            if syn_dir.is_dir() {
                let syn_hash =
                    taut_lower::gpu_bridge::hash_gpu_tool_sources_with_exe_id(&syn_dir, exe_id)?;
                let mut h: u128 = 0x6c62272e07bb0142_62b821756295c58d;
                for b in base.bytes().chain(syn_hash.bytes()) {
                    h ^= b as u128;
                    h = h.wrapping_mul(0x0000000001000000_000000000000013b);
                }
                return Ok(format!("{:032x}", h));
            }
        }
    }
    Ok(base)
}

fn hash_package_sources(pkg_dir: &Path) -> Result<String, String> {
    hash_package_sources_with_exe_id(pkg_dir, &taut_lower::gpu_bridge::current_exe_identity())
}

/// Returns `true` when in-process `libkova` (statically linked or `dlopen`) is ready for fast
/// cold Pure-Taut tool builds (`DEF-147`).
fn has_inproc_libkova() -> bool {
    if env::var("KOVA_NO_FFI").ok().as_deref() == Some("1") {
        return false;
    }
    if taut_kova::check_static_libkova_abi().is_some_and(|r| r.is_ok()) {
        return true;
    }
    let kova_bin = taut_kova::find_kova_binary().ok();
    taut_kova::find_libkova_path(kova_bin.as_deref()).is_some()
}

/// Returns a content-hashed cached native executable compiled from `packages/<pkg_name>/main.taut`.
/// Compiles on first miss via in-process `taut-kova` (`-O2`) when `libkova` is available, with
/// automatic `taut_llvm` (`-O1`) fallback into `cache_root()/pure_tools/` with atomic rename.
pub(crate) fn ensure_pure_tool_bin(pkg_name: &str, env_override: &str) -> Result<PathBuf, String> {
    if let Ok(override_path) = env::var(env_override) {
        let p = PathBuf::from(override_path.trim());
        if p.is_file() {
            return Ok(p);
        }
    }
    let entry = find_pure_tool_entry(pkg_name)?;
    let pkg_dir = entry
        .parent()
        .ok_or_else(|| format!("invalid tool entry path `{}`", entry.display()))?;
    let digest = hash_package_sources(pkg_dir)?;
    let safe_pkg = sanitize_ident(pkg_name);
    let ext = if cfg!(windows) { ".exe" } else { "" };
    let cache_dir = taut_syntax::cache::cache_root().join("pure_tools");
    let cached_bin = cache_dir.join(format!("{}_{}{}", safe_pkg, &digest[..16], ext));
    if cached_bin.is_file() {
        return Ok(cached_bin);
    }

    let prog = taut_pkg::load_package(&entry, taut_pkg::LoadMode::Production)
        .map_err(|e| format!("failed to load Pure-Taut tool `{pkg_name}`: {e}"))?;
    let (report, _) = super::common::verify_program_cached(&prog);
    if !report.ok {
        let mut msg = format!("Pure-Taut tool `{pkg_name}` failed verification:");
        for d in report.diagnostics.iter().take(6) {
            msg.push_str(&format!("\n  [{}] line {}: {}", d.code, d.span.line, d.message));
        }
        return Err(msg);
    }

    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    // Compile into a private temp directory outside `cache_dir` so a concurrent
    // `taut cache gc --background` sweep removing empty cache subdirs during verification
    // cannot delete the linker's output parent directory mid-build.
    struct TempDirCleanup(PathBuf);
    impl Drop for TempDirCleanup {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    let build_dir = make_unique_temp_dir("taut_pure_tool_build")?;
    let _build_dir_guard = TempDirCleanup(build_dir.clone());
    let tmp_bin = build_dir.join(format!(
        "{}_{}_tmp_{}_{}{}",
        safe_pkg,
        &digest[..16],
        std::process::id(),
        nanos,
        ext
    ));

    let compile_with_llvm =
        |prog: &Program, report: &taut_verify::CheckReport| -> Result<(), String> {
            let mut opts = taut_llvm::llvm_aot::BuildOptions::default();
            opts.opt_level = "O1".into();
            opts.apply_verified_mir(&report.mir);
            taut_llvm::llvm_aot::compile_with_options(prog, &tmp_bin, &opts)
                .map_err(|e| format!("failed to compile Pure-Taut tool `{pkg_name}`: {e}"))?;
            Ok(())
        };

    if has_inproc_libkova() {
        let kova_res = taut_kova::prepare_owned_ssa_mir_meta_and_pkgs_for_kova(prog, report, None)
            .and_then(|(kova_mir, kova_meta, kova_pkg_map)| {
                let kova_opts = taut_kova::KovaBuildOptions {
                    module_name: safe_pkg.clone(),
                    opt_level: "O2".into(),
                    checked_overflow: true,
                    output_kind: taut_kova::KovaOutputKind::Executable,
                    build_cache_dir: Some(taut_syntax::cache::build_cache_dir()),
                    meta: Some(kova_meta),
                    pkg_map: Some(kova_pkg_map),
                    ..Default::default()
                };
                taut_kova::compile_owned_mir_with_kova(kova_mir, &tmp_bin, kova_opts)
            });
        if kova_res.is_err() {
            let _ = fs::remove_file(&tmp_bin);
            let fb_prog = taut_pkg::load_package(&entry, taut_pkg::LoadMode::Production)
                .map_err(|e| format!("failed to reload Pure-Taut tool `{pkg_name}`: {e}"))?;
            let (fb_report, _) = super::common::verify_program_cached(&fb_prog);
            compile_with_llvm(&fb_prog, &fb_report)?;
        }
    } else {
        compile_with_llvm(&prog, &report)?;
    }

    // Re-create `cache_dir` right before publishing (in case background GC pruned it while empty)
    // and fall back to copy + same-dir atomic rename on cross-device (`EXDEV`) or race errors.
    let mut publish_err: Option<std::io::Error> = None;
    for attempt in 0..2 {
        fs::create_dir_all(&cache_dir)
            .map_err(|e| format!("failed to create `{}`: {}", cache_dir.display(), e))?;
        if fs::rename(&tmp_bin, &cached_bin).is_ok() || cached_bin.is_file() {
            publish_err = None;
            break;
        }
        let staged = cache_dir.join(format!(
            "{}_{}_stage_{}_{}_{}{}",
            safe_pkg,
            &digest[..16],
            std::process::id(),
            nanos,
            attempt,
            ext
        ));
        match fs::copy(&tmp_bin, &staged) {
            Ok(_) => match fs::rename(&staged, &cached_bin) {
                Ok(()) => {
                    publish_err = None;
                    break;
                }
                Err(e) => {
                    let _ = fs::remove_file(&staged);
                    if cached_bin.is_file() {
                        publish_err = None;
                        break;
                    }
                    publish_err = Some(e);
                }
            },
            Err(e) => {
                let _ = fs::remove_file(&staged);
                if cached_bin.is_file() {
                    publish_err = None;
                    break;
                }
                publish_err = Some(e);
            }
        }
    }
    if let Some(err) = publish_err {
        return Err(format!(
            "failed to finalize Pure-Taut tool `{}`: {}",
            cached_bin.display(),
            err
        ));
    }
    Ok(cached_bin)
}

pub(crate) fn make_unique_temp_dir(prefix: &str) -> Result<PathBuf, String> {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let dir = env::temp_dir().join(format!("{}_{}_{}", prefix, std::process::id(), nanos));
    fs::create_dir_all(&dir)
        .map_err(|e| format!("failed to create temp dir `{}`: {}", dir.display(), e))?;
    Ok(dir)
}

// =========================================================================
// Canonical ABI JSON Extraction (`abi_version = 1`) for `packages/taut-polyglot`
// =========================================================================

fn is_user_source_file(program: &Program, file_id: u32) -> bool {
    if file_id == 0 {
        return true;
    }
    if program.file_packages.get(file_id as usize).copied() == Some(1) {
        return true;
    }
    program
        .source_files
        .get(file_id as usize)
        .is_some_and(|p| !p.contains("/std/") && !p.starts_with("std/"))
}

fn export_symbol_name(f: &FnDecl) -> String {
    for a in &f.attrs {
        if a.name == "ffi.export" {
            if let Some(arg) = a.args.first() {
                if let Some(s) = taut_syntax::ast_helpers::attr_str_lit(&arg.value) {
                    if !s.trim().is_empty() {
                        return s.to_string();
                    }
                }
            }
        }
    }
    f.name.clone()
}

fn collect_aliases(program: &Program) -> BTreeMap<String, TypeExpr> {
    let mut map = BTreeMap::new();
    for item in &program.items {
        if let Item::TypeAlias(ta) = item {
            if ta.type_params.is_empty() {
                map.insert(ta.name.clone(), ta.base.clone());
            }
        }
    }
    map
}

fn resolve_alias_ty<'a>(ty: &'a TypeExpr, aliases: &'a BTreeMap<String, TypeExpr>) -> &'a TypeExpr {
    let mut cur = ty;
    for _ in 0..16 {
        if let TypeExpr::Named { name, args, .. } = cur {
            if args.is_empty() {
                if let Some(next) = aliases.get(name) {
                    cur = next;
                    continue;
                }
            }
        }
        break;
    }
    cur
}

fn resolved_type_display(ty: &TypeExpr, aliases: &BTreeMap<String, TypeExpr>) -> String {
    let cur = resolve_alias_ty(ty, aliases);
    match cur {
        TypeExpr::Named { name, args, .. } => {
            if args.is_empty() {
                name.clone()
            } else {
                let inner: Vec<String> = args.iter().map(|a| resolved_type_display(a, aliases)).collect();
                format!("{}[{}]", name, inner.join(", "))
            }
        }
        _ => cur.display_name(),
    }
}

fn c_scalar_decl(ty: &TypeExpr, aliases: &BTreeMap<String, TypeExpr>) -> &'static str {
    let tn = resolve_alias_ty(ty, aliases).display_name();
    if tn == "Bool" {
        return "bool";
    }
    taut_syntax::ScalarKind::from_name(&tn)
        .map(|sk| sk.c_ty())
        .unwrap_or("int64_t")
}

fn abi_c_type_and_rc(
    ty: &TypeExpr,
    aliases: &BTreeMap<String, TypeExpr>,
    rec_names: &BTreeSet<String>,
    c_struct_names: &BTreeSet<String>,
) -> (String, bool) {
    let cur = resolve_alias_ty(ty, aliases);
    match cur {
        TypeExpr::Named { name, args, .. } => match name.as_str() {
            "Float" | "Float64" => ("double".into(), false),
            "Float32" => ("float".into(), false),
            "Bool" => ("bool".into(), false),
            "CVoid" | "Unit" => ("void".into(), false),
            "Text" | "Bytes" => ("int64_t".into(), true),
            "List" if args.len() == 1 => ("int64_t".into(), true),
            "Option" | "Result" | "Slice" | "Span" => ("int64_t".into(), true),
            "Ptr" => ("const void*".into(), false),
            "MutPtr" => ("void*".into(), false),
            other if rec_names.contains(other) => ("int64_t".into(), true),
            other if c_struct_names.contains(other) => (format!("TnC_{}", sanitize_ident(other)), false),
            _ => ("int64_t".into(), false),
        },
        _ => ("int64_t".into(), false),
    }
}

fn collect_c_structs(program: &Program, aliases: &BTreeMap<String, TypeExpr>) -> Vec<RecordDecl> {
    let mut out = Vec::new();
    for item in &program.items {
        if let Item::Record(r) = item {
            let exported = r.attrs.iter().any(|a| a.name == "ffi.export");
            let is_c = r
                .attrs
                .iter()
                .any(|a| a.name == "ffi.repr" || a.name == "ffi.packed" || a.name == "ffi.align");
            let rt_fields: Vec<FieldDecl> = r.fields.iter().filter(|f| !f.is_ghost).cloned().collect();
            if is_c
                && (exported || (r.is_pub && is_user_source_file(program, r.span.file_id)))
                && r.type_params.is_empty()
                && !rt_fields.is_empty()
                && rt_fields.iter().all(|f| {
                    let tn = resolve_alias_ty(&f.ty, aliases).display_name();
                    taut_syntax::ScalarKind::from_name(&tn).is_some() || tn == "Bool"
                })
            {
                let mut stripped = r.clone();
                stripped.fields = rt_fields;
                out.push(stripped);
            }
        }
    }
    out
}

fn collect_export_records(program: &Program) -> Vec<RecordDecl> {
    let mut out = Vec::new();
    for item in &program.items {
        if let Item::Record(r) = item {
            let exported = r.attrs.iter().any(|a| a.name == "ffi.export");
            let is_c = r.attrs.iter().any(|a| a.name == "ffi.repr");
            let rt_fields: Vec<FieldDecl> = r.fields.iter().filter(|f| !f.is_ghost).cloned().collect();
            if (exported || (r.is_pub && is_user_source_file(program, r.span.file_id)))
                && !is_c
                && r.type_params.is_empty()
                && !rt_fields.is_empty()
            {
                let mut stripped = r.clone();
                stripped.fields = rt_fields;
                out.push(stripped);
            }
        }
    }
    out
}

fn collect_record_methods<'a>(program: &'a Program, rec_name: &str) -> Vec<&'a FnDecl> {
    let mut out = Vec::new();
    for item in &program.items {
        if let Item::Impl(imp) = item {
            if imp.interface.is_none()
                && matches!(&imp.target_ty, TypeExpr::Named { name, .. } if name == rec_name)
            {
                for m in &imp.methods {
                    if m.is_pub && !m.is_ghost && !m.is_test && m.type_params.is_empty() {
                        if let Some(first) = m.params.first() {
                            if first.name == "self" && !first.is_inout {
                                out.push(m);
                            }
                        }
                    }
                }
            }
        }
    }
    out
}

/// Serializes a Taut `Program` into canonical `abi_version = 1` JSON consumed by
/// `packages/taut-polyglot/main.taut` and `--emit-abi-json`.
pub(crate) fn emit_abi_json_from_program(
    program: &Program,
    mod_name: &str,
    include_pub_root_fns: bool,
) -> String {
    let aliases = collect_aliases(program);
    let records = collect_export_records(program);
    let c_structs = collect_c_structs(program, &aliases);
    let rec_names: BTreeSet<String> = records.iter().map(|r| r.name.clone()).collect();
    let c_struct_names: BTreeSet<String> = c_structs.iter().map(|r| r.name.clone()).collect();
    let layout = taut_syntax::LayoutEngine::from_program(program);

    let root_pkg = program.file_packages.get(1).copied();
    let mut seen_syms: HashSet<String> = HashSet::new();
    let mut fn_json: Vec<serde_json::Value> = Vec::new();
    for item in &program.items {
        let Item::Fn(f) = item else { continue };
        if f.is_ghost || f.is_test || !f.type_params.is_empty() {
            continue;
        }
        let has_ffi_export = f.attrs.iter().any(|a| a.name == "ffi.export");
        let include = if include_pub_root_fns {
            let in_root_pkg = match root_pkg {
                Some(rp) => program.file_packages.get(f.span.file_id as usize).copied().unwrap_or(rp) == rp,
                None => is_user_source_file(program, f.span.file_id),
            };
            (f.is_pub && in_root_pkg) || has_ffi_export || f.name == "main"
        } else {
            has_ffi_export
        };
        if !include {
            continue;
        }
        let csym = export_symbol_name(f);
        if !seen_syms.insert(csym.clone()) {
            continue;
        }
        let (ret_c, ret_rc) = f
            .ret_ty
            .as_ref()
            .map(|t| abi_c_type_and_rc(t, &aliases, &rec_names, &c_struct_names))
            .unwrap_or_else(|| ("void".into(), false));
        let params: Vec<serde_json::Value> = f
            .params
            .iter()
            .map(|p| {
                let (ct, rc) = abi_c_type_and_rc(&p.ty, &aliases, &rec_names, &c_struct_names);
                serde_json::json!({
                    "name": p.name,
                    "type": resolved_type_display(&p.ty, &aliases),
                    "c_type": ct,
                    "is_rc": rc,
                    "is_inout": p.is_inout,
                })
            })
            .collect();
        fn_json.push(serde_json::json!({
            "name": f.name,
            "c_symbol": csym,
            "is_async": f.is_async,
            "is_pure": f.is_pure,
            "params": params,
            "return_type": f.ret_ty.as_ref().map(|t| resolved_type_display(t, &aliases)).unwrap_or_else(|| "Unit".into()),
            "return_c_type": ret_c,
            "return_is_rc": ret_rc,
        }));
    }

    let rec_json: Vec<serde_json::Value> = records
        .iter()
        .map(|r| {
            let mut rc_mask: u64 = 0;
            let fields: Vec<serde_json::Value> = r
                .fields
                .iter()
                .enumerate()
                .map(|(idx, f)| {
                    let (ct, rc) = abi_c_type_and_rc(&f.ty, &aliases, &rec_names, &c_struct_names);
                    if idx < 64 && rc {
                        rc_mask |= 1u64 << idx;
                    }
                    serde_json::json!({
                        "index": idx,
                        "name": f.name,
                        "type": resolved_type_display(&f.ty, &aliases),
                        "c_type": ct,
                        "is_rc": rc,
                    })
                })
                .collect();
            let methods: Vec<serde_json::Value> = collect_record_methods(program, &r.name)
                .iter()
                .map(|m| {
                    let mparams: Vec<serde_json::Value> = m
                        .params
                        .iter()
                        .skip(1)
                        .map(|p| {
                            let (ct, rc) = abi_c_type_and_rc(&p.ty, &aliases, &rec_names, &c_struct_names);
                            serde_json::json!({
                                "name": p.name,
                                "type": resolved_type_display(&p.ty, &aliases),
                                "c_type": ct,
                                "is_rc": rc,
                                "is_inout": p.is_inout,
                            })
                        })
                        .collect();
                    serde_json::json!({
                        "name": m.name,
                        "c_symbol": format!("taut_fn___m__{}__{}", sanitize_ident(&r.name), sanitize_ident(&m.name)),
                        "is_async": m.is_async,
                        "is_pure": m.is_pure,
                        "param_count": m.params.len().saturating_sub(1),
                        "params": mparams,
                        "return_type": m.ret_ty.as_ref().map(|t| resolved_type_display(t, &aliases)).unwrap_or_else(|| "Unit".into()),
                    })
                })
                .collect();
            serde_json::json!({
                "name": r.name,
                "rc_mask": rc_mask,
                "fields": fields,
                "methods": methods,
            })
        })
        .collect();

    let c_struct_json: Vec<serde_json::Value> = c_structs
        .iter()
        .map(|cs| {
            let sl = layout.struct_layout(&cs.name);
            let fields: Vec<serde_json::Value> = cs
                .fields
                .iter()
                .enumerate()
                .map(|(idx, f)| {
                    let (off, sz, al) = sl
                        .as_ref()
                        .and_then(|s| s.fields.get(idx))
                        .map(|fl| (fl.byte_offset, fl.byte_size, fl.align))
                        .unwrap_or((idx * 8, 8, 8));
                    serde_json::json!({
                        "name": f.name,
                        "type": resolved_type_display(&f.ty, &aliases),
                        "c_type": c_scalar_decl(&f.ty, &aliases),
                        "byte_offset": off,
                        "byte_size": sz,
                        "align": al,
                    })
                })
                .collect();
            serde_json::json!({
                "name": cs.name,
                "size_bytes": sl.as_ref().map(|s| s.size).unwrap_or(0),
                "align_bytes": sl.as_ref().map(|s| s.align).unwrap_or(1),
                "is_packed": sl.as_ref().is_some_and(|s| s.is_packed),
                "fields": fields,
            })
        })
        .collect();

    let enum_json: Vec<serde_json::Value> = program
        .items
        .iter()
        .filter_map(|item| match item {
            Item::Enum(e)
                if e.is_pub && is_user_source_file(program, e.span.file_id) && e.type_params.is_empty() =>
            {
                let repr = e
                    .attrs
                    .iter()
                    .find(|a| a.name == "ffi.repr")
                    .and_then(|a| a.args.first())
                    .and_then(|arg| taut_syntax::ast_helpers::attr_str_or_ident(&arg.value))
                    .unwrap_or_default();
                let vs: Vec<serde_json::Value> = e
                    .variants
                    .iter()
                    .enumerate()
                    .map(|(tag, v)| {
                        serde_json::json!({
                            "tag": tag,
                            "name": v.name,
                            "payload_types": v.fields.iter().map(|f| resolved_type_display(&f.ty, &aliases)).collect::<Vec<_>>(),
                        })
                    })
                    .collect();
                Some(serde_json::json!({
                    "name": e.name,
                    "repr": repr,
                    "variants": vs,
                }))
            }
            _ => None,
        })
        .collect();

    let manifest = serde_json::json!({
        "abi_version": 1,
        "module": mod_name,
        "functions": fn_json,
        "records": rec_json,
        "c_structs": c_struct_json,
        "enums": enum_json,
    });
    serde_json::to_string_pretty(&manifest).unwrap_or_else(|_| "{}".into())
}

/// Runs Pure-Taut `packages/taut-polyglot` on `program` and returns `(filename -> content)` map.
pub(crate) fn run_polyglot_emit(
    program: &Program,
    mod_name: &str,
    target: &str,
    include_pub_root_fns: bool,
    extra_args: &[(&str, &str)],
) -> Result<BTreeMap<String, String>, String> {
    let bin = ensure_pure_tool_bin("taut-polyglot", "TAUT_POLYGLOT_BIN")?;
    let tmp_dir = make_unique_temp_dir("taut_polyglot_run")?;
    let abi_path = tmp_dir.join("abi.json");
    let out_dir = tmp_dir.join("out");
    let abi_json = emit_abi_json_from_program(program, mod_name, include_pub_root_fns);
    fs::write(&abi_path, &abi_json)
        .map_err(|e| format!("failed to write `{}`: {}", abi_path.display(), e))?;

    let mut cmd = Command::new(&bin);
    cmd.args([
        "--abi",
        abi_path.to_str().unwrap_or(""),
        "--target",
        target,
        "--out",
        out_dir.to_str().unwrap_or(""),
    ]);
    for (k, v) in extra_args {
        if !v.is_empty() {
            cmd.args([*k, *v]);
        }
    }
    let output = cmd.output();
    let res = match output {
        Err(e) => Err(format!("failed to invoke Pure-Taut `taut-polyglot`: {}", e)),
        Ok(o) if !o.status.success() => Err(format!(
            "Pure-Taut `taut-polyglot` failed (exit {:?}):\n{}{}",
            o.status.code(),
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        )),
        Ok(_) => {
            let mut files = BTreeMap::new();
            let rd = fs::read_dir(&out_dir)
                .map_err(|e| format!("failed to read `{}`: {}", out_dir.display(), e));
            match rd {
                Err(e) => Err(e),
                Ok(entries) => {
                    for ent in entries.flatten() {
                        let p = ent.path();
                        if p.is_file() {
                            if let Some(fname) = p.file_name().and_then(|s| s.to_str()) {
                                match fs::read_to_string(&p) {
                                    Ok(content) => {
                                        files.insert(fname.to_string(), content);
                                    }
                                    Err(e) => {
                                        let _ = fs::remove_dir_all(&tmp_dir);
                                        return Err(format!("failed to read `{}`: {}", p.display(), e));
                                    }
                                }
                            }
                        }
                    }
                    Ok(files)
                }
            }
        }
    };
    let _ = fs::remove_dir_all(&tmp_dir);
    res
}

/// Convenience helper returning a single generated file from `packages/taut-polyglot`.
pub(crate) fn run_polyglot_file(
    program: &Program,
    mod_name: &str,
    target: &str,
    include_pub_root_fns: bool,
    extra_args: &[(&str, &str)],
    filename: &str,
) -> Result<String, String> {
    let mut map = run_polyglot_emit(program, mod_name, target, include_pub_root_fns, extra_args)?;
    map.remove(filename).ok_or_else(|| {
        let keys: Vec<&str> = map.keys().map(|s| s.as_str()).collect();
        format!(
            "Pure-Taut `taut-polyglot` target `{}` did not emit expected `{}` (emitted: {:?})",
            target, filename, keys
        )
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hash_package_sources_walks_subdirs_and_skips_ignored_dirs() {
        let root = make_unique_temp_dir("taut_pure_tools_hash_rec").expect("temp dir");
        fs::write(root.join("main.taut"), "pub fn main() Int { 0 }\n").unwrap();
        fs::create_dir_all(root.join("api/nested")).unwrap();
        fs::write(root.join("api/check.taut"), "pub fn ok() Int { 1 }\n").unwrap();
        fs::write(root.join("api/nested/helper.taut"), "pub fn h() Int { 2 }\n").unwrap();
        fs::write(root.join("pkg_test.taut"), "@test fn t() { assert true }\n").unwrap();
        for skip in PURE_TOOL_SKIP_DIRS {
            let sd = root.join(skip);
            fs::create_dir_all(&sd).unwrap();
            fs::write(sd.join("ignored.taut"), "pub fn x() Int { 1 }\n").unwrap();
        }

        let h_base =
            hash_package_sources_with_exe_id(&root, "taut:100:1700000000:0").expect("base hash");
        let h_same =
            hash_package_sources_with_exe_id(&root, "taut:100:1700000000:0").expect("same hash");
        assert_eq!(h_base, h_same, "hash must be deterministic");

        // Modifying a test file or any skipped directory MUST NOT change the hash.
        fs::write(root.join("pkg_test.taut"), "@test fn t() { assert 1 == 1 }\n").unwrap();
        for skip in PURE_TOOL_SKIP_DIRS {
            fs::write(root.join(skip).join("ignored.taut"), "pub fn x() Int { 999 }\n").unwrap();
        }
        let h_after_ignored = hash_package_sources_with_exe_id(&root, "taut:100:1700000000:0")
            .expect("after ignored edits");
        assert_eq!(
            h_base, h_after_ignored,
            "changes in _test.taut or skipped build dirs must not invalidate cache"
        );

        // Editing a deeply nested subdirectory `.taut` file MUST invalidate the hash.
        fs::write(root.join("api/nested/helper.taut"), "pub fn h() Int { 3 }\n").unwrap();
        let h_after_sub_edit = hash_package_sources_with_exe_id(&root, "taut:100:1700000000:0")
            .expect("after subdir edit");
        assert_ne!(
            h_base, h_after_sub_edit,
            "editing nested subdirectory `.taut` must invalidate pure_tools cache"
        );

        // Adding a new `.taut` file inside a new subdirectory MUST invalidate the hash.
        fs::create_dir_all(root.join("codegen")).unwrap();
        fs::write(root.join("codegen/emit.taut"), "pub fn e() Int { 4 }\n").unwrap();
        let h_after_sub_add = hash_package_sources_with_exe_id(&root, "taut:100:1700000000:0")
            .expect("after subdir add");
        assert_ne!(
            h_after_sub_edit, h_after_sub_add,
            "adding subdirectory `.taut` file must invalidate pure_tools cache"
        );

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn hash_package_sources_invalidates_on_exe_identity_change() {
        let root = make_unique_temp_dir("taut_pure_tools_hash_exe").expect("temp dir");
        fs::write(root.join("main.taut"), "pub fn main() Int { 42 }\n").unwrap();

        let h1 = hash_package_sources_with_exe_id(&root, "/bin/taut:47293600:1700000000:111")
            .expect("h1");
        let h2 = hash_package_sources_with_exe_id(&root, "/bin/taut:47293600:1700000001:111")
            .expect("h2");
        let h3 = hash_package_sources_with_exe_id(&root, "/bin/taut:47293999:1700000000:111")
            .expect("h3");
        assert_ne!(h1, h2, "exe mtime change must bust pure_tools cache");
        assert_ne!(h1, h3, "exe byte-length change must bust pure_tools cache");
        assert_ne!(h2, h3, "distinct exe identities must hash distinctly");

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn find_pure_tool_entry_resolves_installed_prefix_via_std_dir_and_exe() {
        // DEF-195: installed archive layout `<prefix>/{bin/taut,share/taut/{std,packages/taut-kernel/main.taut}}`
        // must resolve `taut-kernel` via `TAUT_STD_DIR=<prefix>/share/taut/std` OR `<exe>/../share/taut/packages`
        // without relying on `CARGO_MANIFEST_DIR` or a repo checkout CWD.
        let root = make_unique_temp_dir("taut_def195_pure_tool_prefix").expect("temp dir");
        let prefix = root.join("prefix");
        let std_dir = prefix.join("share/taut/std");
        let kernel_main = prefix.join("share/taut/packages/taut-kernel/main.taut");
        let fake_exe = prefix.join("bin/taut");
        let isolated_cwd = root.join("unrelated_work");
        fs::create_dir_all(&std_dir).unwrap();
        fs::create_dir_all(kernel_main.parent().unwrap()).unwrap();
        fs::create_dir_all(fake_exe.parent().unwrap()).unwrap();
        fs::create_dir_all(&isolated_cwd).unwrap();
        fs::write(&kernel_main, "pub fn main() Int { 0 }\n").unwrap();
        fs::write(&fake_exe, "").unwrap();

        let expected = kernel_main.canonicalize().unwrap_or(kernel_main.clone());

        // 1. Resolution via `TAUT_STD_DIR=<prefix>/share/taut/std` alone (no exe, no manifest fallback).
        let std_str = std_dir.to_string_lossy().to_string();
        let via_std = find_pure_tool_entry_with(
            "taut-kernel",
            None,
            &[std_str.as_str()],
            Some(&isolated_cwd),
            None,
            None,
        )
        .expect("resolve taut-kernel via TAUT_STD_DIR");
        assert_eq!(via_std, expected);

        // 2. Resolution via installed executable sibling `<prefix>/bin/taut` -> `<prefix>/share/taut/packages`.
        let via_exe = find_pure_tool_entry_with(
            "taut-kernel",
            None,
            &[],
            Some(&isolated_cwd),
            Some(&fake_exe),
            None,
        )
        .expect("resolve taut-kernel via installed exe sibling");
        assert_eq!(via_exe, expected);

        // 3. Negative check: missing tool in isolated layout fails closed cleanly.
        let missing = find_pure_tool_entry_with(
            "taut-nonexistent",
            None,
            &[std_str.as_str()],
            Some(&isolated_cwd),
            Some(&fake_exe),
            None,
        );
        assert!(missing.is_err(), "missing tool should fail closed");

        let _ = fs::remove_dir_all(&root);
    }
}
