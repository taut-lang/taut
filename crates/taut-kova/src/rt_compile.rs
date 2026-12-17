//! Native Kova On-Demand Pure-Taut Runtime Compiler & `DEF-124` Isolator (`D-74` Wave 2).
//!
//! Compiles the embedded Pure-Taut runtime `.taut` packages (`core_abi`, `sync_abi`, host `pal_*`)
//! directly through `taut-verify -> taut-mir -> taut-kova (KIR -> KBC) -> libkova / kova` into
//! persistent content-addressed `.o` objects in `TAUT_CACHE_DIR/kova_rt_v2/` — with:
//!   - ZERO dependency on `taut-llvm` or checked-in `.ll` blobs (`H15:crate-dag`, `H17`);
//!   - ZERO `clang` invocations for Pure-Taut runtime objects;
//!   - Strict `DEF-124` symbol isolation: every non-`@ffi.export` function and data/bss/tls
//!     global is forced to `local` (`SYM_LINK_LOCAL` / `STB_LOCAL`) AND prefixed with
//!     `@__taut_rt_priv_kova_<tag>__`, guaranteeing zero symbol clashes with user code.

use std::collections::{HashMap, HashSet};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use sha2::{Digest, Sha256};
use taut_syntax::ast::Item;
use taut_syntax::{TargetCfg, eval_cfg_attrs_checked, expand_program, parse_with_file_id};

use crate::driver::{
    find_kova_binary, invoke_kova_compile_wire, kova_bin_fingerprint, map_target_to_kova,
    prepare_ssa_mir_and_meta_for_kova, unique_temp_path, write_kir_or_kbc_wire_owned,
};
use crate::ffi_bridge::{check_static_libkova_abi, find_libkova_path};
use crate::lower::{KirEmitOptions, emit_kir_from_mir};
use crate::types::max_tailcall_args_for_kova_target;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum KovaPureRtUnit {
    CoreAbi,
    SyncAbi,
    PalHost,
}

impl KovaPureRtUnit {
    pub fn tag(self) -> &'static str {
        match self {
            Self::CoreAbi => "core_abi",
            Self::SyncAbi => "sync_abi",
            Self::PalHost => {
                if cfg!(target_os = "macos") {
                    "pal_darwin"
                } else if cfg!(windows) {
                    "pal_windows"
                } else {
                    "pal_linux"
                }
            }
        }
    }

    pub fn sources(self) -> &'static [(&'static str, &'static str)] {
        match self {
            Self::CoreAbi => taut_rt_src::RT_CORE_ABI_TAUT_SRCS,
            Self::SyncAbi => taut_rt_src::RT_SYNC_ABI_TAUT_SRCS,
            Self::PalHost => taut_rt_src::RT_PAL_TAUT_SRCS,
        }
    }

    pub fn required_exports(self) -> &'static [&'static str] {
        match self {
            Self::CoreAbi => taut_rt_src::RT_CORE_ABI_EXPORTS,
            Self::SyncAbi => taut_rt_src::RT_SYNC_ABI_EXPORTS,
            Self::PalHost => taut_rt_src::RT_PAL_EXPORTS,
        }
    }

    pub fn rename_exports(self) -> &'static [(&'static str, &'static str)] {
        match self {
            Self::CoreAbi => taut_rt_src::RT_CORE_ABI_RENAME_EXPORTS,
            Self::SyncAbi => taut_rt_src::RT_SYNC_ABI_RENAME_EXPORTS,
            Self::PalHost => &[],
        }
    }
}

fn host_taut_target_str() -> &'static str {
    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        "macos-arm64"
    } else if cfg!(all(target_os = "macos", target_arch = "x86_64")) {
        "macos-x86_64"
    } else if cfg!(all(target_os = "windows", target_arch = "aarch64")) {
        "windows-arm64"
    } else if cfg!(target_os = "windows") {
        "windows-x86_64"
    } else if cfg!(target_arch = "aarch64") {
        "linux-arm64"
    } else {
        "linux-x86_64"
    }
}

const KOVA_PURE_RT_CACHE_VERSION: &str = "kova-pure-rt-v11-content-hash-def179a";
const KOVA_PURE_RT_OPT_LEVEL: &str = "O2";

fn current_compiler_exe_fingerprint() -> String {
    env::current_exe()
        .ok()
        .map(|p| {
            let canon = fs::canonicalize(&p).unwrap_or(p);
            if let Ok(m) = fs::metadata(&canon) {
                let len = m.len();
                let (secs, nanos) = m
                    .modified()
                    .ok()
                    .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
                    .map(|d| (d.as_secs(), d.subsec_nanos()))
                    .unwrap_or((0, 0));
                format!("{}:{}:{}.{}", canon.display(), len, secs, nanos)
            } else {
                format!("{}:missing", canon.display())
            }
        })
        .unwrap_or_else(|| "exe:unknown".to_string())
}

#[allow(clippy::too_many_arguments)]
fn compute_unit_obj_cache_digest(
    unit_tag: &str,
    kova_target: &str,
    opt_level: &str,
    kova_fp: &str,
    exe_fp: &str,
    sources: &[(&str, &str)],
    required_exports: &[&str],
    rename_exports: &[(&str, &str)],
) -> String {
    let mut h = Sha256::new();
    h.update(KOVA_PURE_RT_CACHE_VERSION.as_bytes());
    h.update(b"\0");
    h.update(env!("CARGO_PKG_VERSION").as_bytes());
    h.update(b"\0");
    h.update(unit_tag.as_bytes());
    h.update(b"\0");
    h.update(kova_target.as_bytes());
    h.update(b"\0");
    h.update(opt_level.as_bytes());
    h.update(b"\0");
    h.update(kova_fp.as_bytes());
    h.update(b"\0");
    h.update(exe_fp.as_bytes());
    h.update(b"\0");
    h.update((sources.len() as u64).to_le_bytes());
    for (name, body) in sources {
        h.update((name.len() as u64).to_le_bytes());
        h.update(name.as_bytes());
        h.update((body.len() as u64).to_le_bytes());
        h.update(body.as_bytes());
    }
    h.update((required_exports.len() as u64).to_le_bytes());
    for exp in required_exports {
        h.update((exp.len() as u64).to_le_bytes());
        h.update(exp.as_bytes());
    }
    h.update((rename_exports.len() as u64).to_le_bytes());
    for (old_s, new_s) in rename_exports {
        h.update((old_s.len() as u64).to_le_bytes());
        h.update(old_s.as_bytes());
        h.update((new_s.len() as u64).to_le_bytes());
        h.update(new_s.as_bytes());
    }
    let dig = h.finalize();
    dig.iter().map(|b| format!("{:02x}", b)).collect()
}

fn unit_obj_cache_digest(unit: KovaPureRtUnit, kova_target: &str, kova_fp: &str) -> String {
    let exe_fp = current_compiler_exe_fingerprint();
    compute_unit_obj_cache_digest(
        unit.tag(),
        kova_target,
        KOVA_PURE_RT_OPT_LEVEL,
        kova_fp,
        &exe_fp,
        unit.sources(),
        unit.required_exports(),
        unit.rename_exports(),
    )
}

fn obj_cache_path(unit: KovaPureRtUnit, kova_target: &str, digest: &str) -> PathBuf {
    let dir = if taut_syntax::cache::disk_cache_disabled() {
        env::temp_dir().join("taut_kova_rt_v2")
    } else {
        taut_syntax::cache::build_cache_dir().join("kova_rt_v2")
    };
    let _ = fs::create_dir_all(&dir);
    dir.join(format!(
        "kova_rt_{}_{}_{}.o",
        unit.tag(),
        kova_target.replace('-', "_"),
        &digest[..20]
    ))
}

fn has_kova_compiler(kova_bin: Option<&Path>) -> bool {
    let has_static = env::var("KOVA_NO_FFI").ok().as_deref() != Some("1")
        && check_static_libkova_abi().is_some_and(|r| r.is_ok());
    has_static || find_libkova_path(kova_bin).is_some() || kova_bin.is_some()
}

/// Compiles (or hits persistent cache for) all 3 Pure-Taut runtime objects (`core_abi`, `sync_abi`,
/// host `pal_*`) natively through Kova KIR -> KBC -> `.o`. Returns `Ok(None)` when Kova is not
/// available on the host or cannot compile a unit (allowing clean C11 fallback).
pub(crate) fn ensure_kova_pure_taut_rt_objs() -> Result<Option<Vec<PathBuf>>, String> {
    let kova_bin = find_kova_binary().ok();
    if !has_kova_compiler(kova_bin.as_deref()) {
        return Ok(None);
    }
    let dummy_out = PathBuf::from("kova_rt.o");
    let target = match map_target_to_kova(None, &dummy_out) {
        Ok(t) => t,
        Err(_) => return Ok(None),
    };
    let kova_fp = kova_bin_fingerprint(kova_bin.as_deref());

    let mut objs = Vec::with_capacity(3);
    for unit in [
        KovaPureRtUnit::CoreAbi,
        KovaPureRtUnit::SyncAbi,
        KovaPureRtUnit::PalHost,
    ] {
        let digest = unit_obj_cache_digest(unit, target.kova_name, &kova_fp);
        let cache_obj = obj_cache_path(unit, target.kova_name, &digest);
        if cache_obj.is_file() {
            taut_syntax::cache::touch_if_stale(&cache_obj);
            objs.push(cache_obj);
            continue;
        }
        match compile_unit_to_obj(unit, kova_bin.as_deref(), &target, &cache_obj) {
            Ok(path) => objs.push(path),
            Err(err) => {
                if env::var("TAUT_KOVA_RT_STRICT").as_deref() == Ok("1") {
                    return Err(err);
                }
                // Clean fallback to C11 bridge when a host target lacks Kova runtime lowering parity.
                return Ok(None);
            }
        }
    }
    Ok(Some(objs))
}

/// Compiles a single `KovaPureRtUnit` to sanitized, `DEF-124`-isolated Kova KIR text.
pub fn compile_pure_rt_unit_to_kir(unit: KovaPureRtUnit) -> Result<String, String> {
    let target_str = host_taut_target_str();
    let dummy_out = PathBuf::from("kova_rt.o");
    let kova_target = map_target_to_kova(None, &dummy_out)?;
    std::thread::Builder::new()
        .name(format!("taut-kova-rt-{}", unit.tag()))
        .stack_size(16 * 1024 * 1024)
        .spawn(move || compile_unit_kir_inner(unit, target_str, kova_target.kova_name))
        .map_err(|e| format!("failed to spawn Kova RT thread for {}: {e}", unit.tag()))?
        .join()
        .map_err(|_| format!("Kova RT thread panicked for {}", unit.tag()))?
}

fn compile_unit_to_obj(
    unit: KovaPureRtUnit,
    kova_bin: Option<&Path>,
    target: &crate::driver::KovaTarget,
    cache_obj: &Path,
) -> Result<PathBuf, String> {
    let kir_text = compile_pure_rt_unit_to_kir(unit)?;
    let (wire_path, rm_wire) =
        write_kir_or_kbc_wire_owned(kir_text, &format!("kova_rt_{}", unit.tag()), None)?;
    let tmp_obj = unique_temp_path(&format!("kova_rt_{}", unit.tag()), "o");
    let compile_res = invoke_kova_compile_wire(
        kova_bin,
        &wire_path,
        target,
        KOVA_PURE_RT_OPT_LEVEL,
        false,
        None,
        false,
        false,
        &tmp_obj,
    );
    if rm_wire {
        let _ = fs::remove_file(&wire_path);
    }
    compile_res.map_err(|e| format!("Kova compile failed for Pure-Taut RT `{}`: {e}", unit.tag()))?;
    if fs::rename(&tmp_obj, cache_obj).is_ok() && cache_obj.is_file() {
        Ok(cache_obj.to_path_buf())
    } else {
        Ok(tmp_obj)
    }
}

fn compile_unit_kir_inner(
    unit: KovaPureRtUnit,
    target_str: &str,
    kova_target_name: &str,
) -> Result<String, String> {
    taut_syntax::set_active_target_cfg(Some(TargetCfg::from_target_str(target_str)));

    let srcs = unit.sources();
    let mut merged = parse_with_file_id("", 0)
        .map_err(|e| format!("failed to initialize empty Program for {}: {}", unit.tag(), e))?;
    merged.items.clear();
    merged.source_files.clear();
    merged.source_files.reserve(srcs.len());
    let mut seen_externs: HashSet<String> = HashSet::new();

    for (idx, (rel_path, src)) in srcs.iter().enumerate() {
        let fid = idx as u32;
        merged.source_files.push((*rel_path).to_string());
        let mut fprog = parse_with_file_id(src, fid)
            .map_err(|e| format!("failed to parse embedded `{}`: {}", rel_path, e))?;
        eval_cfg_attrs_checked(&mut fprog)
            .map_err(|e| format!("failed @target eval in embedded `{}`: {}", rel_path, e))?;
        for item in fprog.items {
            match item {
                Item::Fn(ref f) if f.is_test => {}
                Item::ExternFn(ref ef) => {
                    if seen_externs.insert(ef.name.clone()) {
                        merged.items.push(item);
                    }
                }
                other => merged.items.push(other),
            }
        }
    }

    taut_syntax::virtual_std::resolve_virtual_std_imports(&mut merged)
        .map_err(|e| format!("failed virtual std resolution for {}: {}", unit.tag(), e))?;
    let pkg_file_count = srcs.len() as u32;
    merged.items.retain(|it| match it {
        Item::AttrDecl(_) => true,
        Item::Fn(f) => f.span.file_id < pkg_file_count,
        Item::ExternFn(ef) => ef.span.file_id < pkg_file_count,
        Item::Record(r) => r.span.file_id < pkg_file_count,
        Item::Enum(e) => e.span.file_id < pkg_file_count,
        Item::Interface(i) => i.span.file_id < pkg_file_count,
        Item::Impl(im) => im.span.file_id < pkg_file_count,
        Item::TypeAlias(ta) => ta.span.file_id < pkg_file_count,
        Item::Const(c) => c.span.file_id < pkg_file_count,
        _ => true,
    });
    merged.file_packages = (0..merged.source_files.len())
        .map(|i| if (i as u32) < pkg_file_count { 1 } else { (i as u32) + 2 })
        .collect();
    expand_program(&mut merged)
        .map_err(|e| format!("failed AST expansion for {}: {}", unit.tag(), e))?;

    let vcfg = taut_verify::CheckConfig {
        use_meta_cache: false,
        ..taut_verify::CheckConfig::default()
    };
    let report = taut_verify::check_program_with_config(&merged, vcfg);
    if !report.ok {
        let errs: Vec<String> = report
            .diagnostics
            .iter()
            .take(8)
            .map(|d| format!("[{}] {}", d.code, d.message))
            .collect();
        taut_syntax::set_active_target_cfg(None);
        return Err(format!(
            "embedded Pure-Taut RT `{}` failed verification:\n{}",
            unit.tag(),
            errs.join("\n")
        ));
    }

    let (ssa_mir, meta) =
        match prepare_ssa_mir_and_meta_for_kova(&merged, &report, Some(target_str)) {
            Ok(v) => v,
            Err(e) => {
                taut_syntax::set_active_target_cfg(None);
                return Err(format!("prepare MIR for Kova RT `{}` failed: {e}", unit.tag()));
            }
        };
    let kir_opts = KirEmitOptions {
        module_name: format!("taut_rt_{}", unit.tag()),
        checked_overflow: false,
        rename_main_for_c_entry: false,
        root_fns: None,
        meta: Some(meta),
        max_tailcall_args: max_tailcall_args_for_kova_target(kova_target_name),
        debug: false,
        target_is_x86_64: kova_target_name.contains("x86_64"),
        target_is_wasm32: kova_target_name == "wasm32",
        no_runtime: true,
        lib_export_mode: true,
    };
    let out = emit_kir_from_mir(&ssa_mir, &kir_opts);
    taut_syntax::set_active_target_cfg(None);
    let kir = out.map_err(|e| format!("failed KIR emit for `{}`: {e}", unit.tag()))?;
    sanitize_kova_pure_rt_kir(unit, &kir.kir_text)
}

fn is_kir_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'$')
}

fn extract_at_ident_after(s: &str, at_pos: usize) -> Option<&str> {
    let bytes = s.as_bytes();
    let start = at_pos + 1;
    let mut end = start;
    while end < bytes.len() && is_kir_ident_byte(bytes[end]) {
        end += 1;
    }
    if end > start {
        Some(&s[start..end])
    } else {
        None
    }
}

fn collect_kir_at_refs(text: &str, out: &mut HashSet<String>) {
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'@' {
            if let Some(sym) = extract_at_ident_after(text, i) {
                out.insert(sym.to_string());
                i += 1 + sym.len();
                continue;
            }
        }
        i += 1;
    }
}

fn replace_kir_at_idents(text: &str, renames: &HashMap<String, String>) -> String {
    if renames.is_empty() {
        return text.to_string();
    }
    let bytes = text.as_bytes();
    let mut out = String::with_capacity(text.len() + 256);
    let mut i = 0;
    let mut last = 0;
    while i < bytes.len() {
        if bytes[i] == b'@' {
            if let Some(sym) = extract_at_ident_after(text, i) {
                let end = i + 1 + sym.len();
                if let Some(new_sym) = renames.get(sym) {
                    out.push_str(&text[last..=i]);
                    out.push_str(new_sym);
                    last = end;
                }
                i = end;
                continue;
            }
        }
        i += 1;
    }
    out.push_str(&text[last..]);
    out
}

fn extract_kir_decl_sym(line: &str) -> Option<&str> {
    let at = line.find('@')?;
    extract_at_ident_after(line, at)
}

fn is_kir_data_line(line: &str) -> bool {
    let t = line.trim_start();
    t.starts_with("data ")
        || t.starts_with("data.used ")
        || t.starts_with("data.mut ")
        || t.starts_with("data.mut.used ")
        || t.starts_with("bss ")
        || t.starts_with("bss.used ")
        || t.starts_with("tls ")
        || t.starts_with("tls.used ")
}

fn is_kir_fn_def_line(line: &str) -> bool {
    let t = line.trim_start();
    !t.starts_with("extern ")
        && t.ends_with('{')
        && (t.starts_with("fn ")
            || t.starts_with("fn.")
            || t.starts_with("local ")
            || t.starts_with("hidden ")
            || t.starts_with("naked ")
            || t.starts_with("used ")
            || t.starts_with("section "))
        && t.contains(" @")
}

/// Sanitizes Kova KIR for a Pure-Taut runtime unit with strict `DEF-124` symbol isolation:
/// - Applies `rename_exports` (`__pure_taut_*` -> `taut_*`);
/// - Prunes unreachable helper functions & unused data blobs from `required_exports`;
/// - Forces `local` (`SYM_LINK_LOCAL`) AND prefixes `@__taut_rt_priv_kova_<tag>__` on EVERY
///   non-export function and EVERY data/bss/tls global!
fn sanitize_kova_pure_rt_kir(unit: KovaPureRtUnit, raw_kir: &str) -> Result<String, String> {
    let tag = unit.tag();
    let required_exports = unit.required_exports();
    let required_set: HashSet<&str> = required_exports.iter().copied().collect();
    let rename_map: HashMap<String, String> = unit
        .rename_exports()
        .iter()
        .map(|(old_s, new_s)| ((*old_s).to_string(), (*new_s).to_string()))
        .collect();

    let lines: Vec<&str> = raw_kir.lines().collect();
    let mut module_hdr = format!("module \"taut_rt_{}\"", tag);
    let mut data_lines: Vec<(String, String)> = Vec::new();
    let mut extern_lines: Vec<(String, String)> = Vec::new();
    let mut fn_blocks: Vec<(String, String)> = Vec::new();

    let mut i = 0;
    while i < lines.len() {
        let ln = lines[i];
        let trimmed = ln.trim();
        if trimmed.is_empty() {
            i += 1;
            continue;
        }
        if trimmed.starts_with("module ") {
            module_hdr = trimmed.to_string();
            i += 1;
            continue;
        }
        if trimmed.starts_with("extern fn ") {
            let renamed = replace_kir_at_idents(trimmed, &rename_map);
            if let Some(sym) = extract_kir_decl_sym(&renamed) {
                extern_lines.push((sym.to_string(), renamed));
            }
            i += 1;
            continue;
        }
        if is_kir_data_line(trimmed) {
            let renamed = replace_kir_at_idents(trimmed, &rename_map);
            if let Some(sym) = extract_kir_decl_sym(&renamed) {
                data_lines.push((sym.to_string(), renamed));
            }
            i += 1;
            continue;
        }
        if is_kir_fn_def_line(trimmed) {
            let mut block = Vec::new();
            block.push(ln.to_string());
            i += 1;
            while i < lines.len() {
                block.push(lines[i].to_string());
                if lines[i].trim() == "}" {
                    break;
                }
                i += 1;
            }
            let raw_sym = extract_kir_decl_sym(trimmed)
                .ok_or_else(|| format!("[kova:{}] malformed KIR fn header: {}", tag, trimmed))?;
            let sym = rename_map
                .get(raw_sym)
                .cloned()
                .unwrap_or_else(|| raw_sym.to_string());
            let joined = replace_kir_at_idents(&block.join("\n"), &rename_map);
            fn_blocks.push((sym, joined));
        }
        i += 1;
    }

    let by_sym: HashMap<&str, &str> = fn_blocks
        .iter()
        .map(|(s, b)| (s.as_str(), b.as_str()))
        .collect();
    let missing: Vec<&str> = required_exports
        .iter()
        .copied()
        .filter(|s| !by_sym.contains_key(s))
        .collect();
    if !missing.is_empty() {
        return Err(format!(
            "[kova:{}] missing required runtime exports: {:?}",
            tag, missing
        ));
    }

    // Reachability pruning from `required_exports`
    let mut kept_fns: HashSet<String> = HashSet::new();
    let mut work: Vec<String> = required_exports.iter().map(|s| (*s).to_string()).collect();
    while let Some(cur) = work.pop() {
        if !kept_fns.insert(cur.clone()) {
            continue;
        }
        if let Some(body) = by_sym.get(cur.as_str()) {
            let mut refs = HashSet::new();
            collect_kir_at_refs(body, &mut refs);
            for r in refs {
                if by_sym.contains_key(r.as_str()) && !kept_fns.contains(&r) {
                    work.push(r);
                }
            }
        }
    }

    let kept_raw_blocks: Vec<(&str, &str)> = fn_blocks
        .iter()
        .filter(|(s, _)| kept_fns.contains(s))
        .map(|(s, b)| (s.as_str(), b.as_str()))
        .collect();

    // Collect referenced data blobs transitively
    let data_by_name: HashMap<&str, &str> = data_lines
        .iter()
        .map(|(n, l)| (n.as_str(), l.as_str()))
        .collect();
    let mut refs_all: HashSet<String> = HashSet::new();
    for (_, b) in &kept_raw_blocks {
        collect_kir_at_refs(b, &mut refs_all);
    }
    let mut dwork: Vec<String> = refs_all
        .iter()
        .filter(|s| data_by_name.contains_key(s.as_str()))
        .cloned()
        .collect();
    let mut kept_data: HashSet<String> = HashSet::new();
    while let Some(d) = dwork.pop() {
        if !kept_data.insert(d.clone()) {
            continue;
        }
        if let Some(dl) = data_by_name.get(d.as_str()) {
            let mut drefs = HashSet::new();
            collect_kir_at_refs(dl, &mut drefs);
            for r in drefs {
                refs_all.insert(r.clone());
                if data_by_name.contains_key(r.as_str()) && !kept_data.contains(&r) {
                    dwork.push(r);
                }
            }
        }
    }

    // DEF-124 strict isolation: prefix + `local` every non-export function and every data blob.
    let priv_prefix = format!("__taut_rt_priv_kova_{}__", tag);
    let mut priv_renames: HashMap<String, String> = HashMap::new();
    for (sym, _) in &kept_raw_blocks {
        if !required_set.contains(sym) {
            priv_renames.insert((*sym).to_string(), format!("{}{}", priv_prefix, sym));
        }
    }
    for (dname, _) in &data_lines {
        if kept_data.contains(dname) && !required_set.contains(dname.as_str()) {
            priv_renames.insert(dname.clone(), format!("{}{}", priv_prefix, dname));
        }
    }

    let mut isolated_data: Vec<String> = Vec::new();
    for (dname, dline) in &data_lines {
        if kept_data.contains(dname) {
            let renamed = replace_kir_at_idents(dline, &priv_renames);
            if renamed.starts_with("local ") {
                isolated_data.push(renamed);
            } else {
                isolated_data.push(format!("local {}", renamed));
            }
        }
    }

    let mut isolated_fns: Vec<String> = Vec::with_capacity(kept_raw_blocks.len());
    for (sym, body) in &kept_raw_blocks {
        let renamed = replace_kir_at_idents(body, &priv_renames);
        if required_set.contains(sym) {
            isolated_fns.push(renamed);
        } else {
            let mut iter = renamed.lines();
            let first = iter.next().unwrap_or("");
            let mut rebuilt = String::with_capacity(renamed.len() + 8);
            if first.trim_start().starts_with("local ") {
                rebuilt.push_str(first);
            } else {
                rebuilt.push_str("local ");
                rebuilt.push_str(first.trim_start());
            }
            for rest_ln in iter {
                rebuilt.push('\n');
                rebuilt.push_str(rest_ln);
            }
            isolated_fns.push(rebuilt);
        }
    }

    let fns_text = isolated_fns.join("\n\n");

    // Fail-closed DEF-124 verification on Kova KIR
    for line in fns_text.lines() {
        if is_kir_fn_def_line(line) {
            let sym = extract_kir_decl_sym(line).unwrap_or("");
            if line.trim_start().starts_with("local ") {
                if !sym.starts_with(&priv_prefix) {
                    return Err(format!(
                        "[kova:{}] FAIL-CLOSED DEF-124: local helper `@{}` missing private prefix",
                        tag, sym
                    ));
                }
            } else if !required_set.contains(sym) {
                return Err(format!(
                    "[kova:{}] FAIL-CLOSED DEF-124: leaked non-export external symbol `@{}`",
                    tag, sym
                ));
            }
        }
    }

    // Prune `extern fn` declarations to only referenced, non-defined symbols
    let mut final_refs: HashSet<String> = HashSet::new();
    collect_kir_at_refs(&fns_text, &mut final_refs);
    for dl in &isolated_data {
        collect_kir_at_refs(dl, &mut final_refs);
    }
    let mut defined_final: HashSet<String> = HashSet::new();
    for (sym, _) in &kept_raw_blocks {
        if let Some(r) = priv_renames.get(*sym) {
            defined_final.insert(r.clone());
        } else {
            defined_final.insert((*sym).to_string());
        }
    }
    let mut seen_ext: HashSet<String> = HashSet::new();
    let mut kept_externs: Vec<String> = Vec::new();
    for (sym, eline) in &extern_lines {
        if final_refs.contains(sym)
            && !defined_final.contains(sym)
            && seen_ext.insert(sym.clone())
        {
            kept_externs.push(eline.clone());
        }
    }

    let mut out = String::with_capacity(fns_text.len() + 2048);
    out.push_str(&module_hdr);
    out.push('\n');
    for dl in &isolated_data {
        out.push_str(dl);
        out.push('\n');
    }
    for el in &kept_externs {
        out.push_str(el);
        out.push('\n');
    }
    out.push('\n');
    out.push_str(&fns_text);
    out.push('\n');
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn def179a_pure_rt_cache_digest_tracks_source_content_target_and_opt() {
        let srcs_a: &[(&str, &str)] = &[
            ("packages/taut-rt/core/rt_core_abi.taut", "pub fn f() Int { 1 }"),
            ("packages/taut-rt/core/bitops_core.taut", "pub fn g() Int { 2 }"),
        ];
        let srcs_b: &[(&str, &str)] = &[
            ("packages/taut-rt/core/rt_core_abi.taut", "pub fn f() Int { 1 }"),
            ("packages/taut-rt/core/bitops_core.taut", "pub fn g() Int { 3 }"),
        ];
        let d_a1 = compute_unit_obj_cache_digest(
            "core_abi",
            "aarch64",
            "O2",
            "kova_fp_1",
            "exe_fp_1",
            srcs_a,
            &["taut_f"],
            &[],
        );
        let d_a2 = compute_unit_obj_cache_digest(
            "core_abi",
            "aarch64",
            "O2",
            "kova_fp_1",
            "exe_fp_1",
            srcs_a,
            &["taut_f"],
            &[],
        );
        let d_b = compute_unit_obj_cache_digest(
            "core_abi",
            "aarch64",
            "O2",
            "kova_fp_1",
            "exe_fp_1",
            srcs_b,
            &["taut_f"],
            &[],
        );
        let d_opt = compute_unit_obj_cache_digest(
            "core_abi",
            "aarch64",
            "O3",
            "kova_fp_1",
            "exe_fp_1",
            srcs_a,
            &["taut_f"],
            &[],
        );
        let d_tgt = compute_unit_obj_cache_digest(
            "core_abi",
            "x86_64-linux",
            "O2",
            "kova_fp_1",
            "exe_fp_1",
            srcs_a,
            &["taut_f"],
            &[],
        );
        let d_exe = compute_unit_obj_cache_digest(
            "core_abi",
            "aarch64",
            "O2",
            "kova_fp_1",
            "exe_fp_2",
            srcs_a,
            &["taut_f"],
            &[],
        );
        assert_eq!(d_a1, d_a2, "identical RT inputs must produce identical digest");
        assert_ne!(d_a1, d_b, "DEF-179a: editing embedded RT source bytes must invalidate cache key");
        assert_ne!(d_a1, d_opt, "DEF-179a: opt_level change must invalidate cache key");
        assert_ne!(d_a1, d_tgt, "DEF-179a: target change must invalidate cache key");
        assert_ne!(d_a1, d_exe, "DEF-179a: compiler binary fingerprint change must invalidate cache key");
    }

    #[test]
    fn def180_const_wrapping_cast_emits_zero_trap_kova_kir() {
        let src = r#"
const NEG_TAG Int = wrapping { (0xFFF8000000000000u64).as!(Int) }
pub fn main() Int { NEG_TAG }
"#;
        let mut prog = taut_syntax::parse(src).expect("parse DEF-180");
        expand_program(&mut prog).expect("expand DEF-180");
        let rep = taut_verify::check_program(&prog);
        assert!(rep.ok, "DEF-180 verify failed: {:?}", rep.diagnostics);
        let (ssa_mir, meta) =
            prepare_ssa_mir_and_meta_for_kova(&prog, &rep, None).expect("prepare Kova MIR");
        let kir = emit_kir_from_mir(
            &ssa_mir,
            &KirEmitOptions {
                module_name: "def180_const_wrap".into(),
                checked_overflow: true,
                rename_main_for_c_entry: true,
                root_fns: Some(vec!["main".into()]),
                meta: Some(meta),
                ..KirEmitOptions::default()
            },
        )
        .expect("emit DEF-180 KIR");
        assert!(
            !kir.kir_text.contains("trap "),
            "DEF-180: inlined `const` with `wrapping {{ (0xFFF8000000000000u64) as Int }}` must not emit trap in Kova KIR:\n{}",
            kir.kir_text
        );
    }

    #[test]
    fn def181_kova_windows_pal_has_zero_checked_cast_traps_in_exec_and_winsock() {
        let kir = std::thread::Builder::new()
            .stack_size(16 * 1024 * 1024)
            .spawn(|| compile_unit_kir_inner(KovaPureRtUnit::PalHost, "windows-x86_64", "x86_64-windows"))
            .expect("spawn windows pal thread")
            .join()
            .expect("join windows pal thread")
            .expect("DEF-181: compile Windows PalHost KIR");
        let mut checked = 0usize;
        for sym in [
            "pal_sys_exec_args",
            "pal_reactor_wait_raw",
            "win_wsa_last_error",
            "pal_net_recv",
            "pal_net_connect",
            "pal_reactor_wait",
            "pal_random_bytes",
        ] {
            let fn_hdr = kir
                .lines()
                .enumerate()
                .find(|(_, l)| {
                    is_kir_fn_def_line(l)
                        && (l.contains(&format!(" @{sym}("))
                            || l.contains(&format!("_{sym}(")))
                });
            let (start_ln, _) = fn_hdr.unwrap_or_else(|| {
                panic!("DEF-181: expected Windows PalHost KIR to define `{sym}`")
            });
            checked += 1;
            let body: Vec<&str> = kir
                .lines()
                .skip(start_ln)
                .take_while(|l| l.trim() != "}")
                .collect();
            let joined = body.join("\n");
            assert!(
                !joined.contains("trap 3"),
                "DEF-181: Windows PalHost `{sym}` must have zero checked-cast traps (`trap 3`):\n{joined}"
            );
        }
        assert_eq!(checked, 7);
    }

    #[test]
    fn kova_pure_taut_rt_units_compile_to_isolated_kir_and_kbc() {
        for unit in [
            KovaPureRtUnit::CoreAbi,
            KovaPureRtUnit::SyncAbi,
            KovaPureRtUnit::PalHost,
        ] {
            let kir = compile_pure_rt_unit_to_kir(unit)
                .unwrap_or_else(|e| panic!("Kova KIR compile failed for {}: {e}", unit.tag()));
            crate::validate_module::validate_module_no_unconditional_self_call(&kir)
                .unwrap_or_else(|e| panic!("DEF-173 self-call check failed for {}: {e}", unit.tag()));
            if unit == KovaPureRtUnit::CoreAbi {
                for (sym, expected_intrin) in [
                    ("taut_rotl64", "intrin.rotl.i64"),
                    ("taut_rotr64", "intrin.rotr.i64"),
                    ("taut_bswap16", "intrin.bswap.i16"),
                    ("taut_bswap32", "intrin.bswap.i32"),
                    ("taut_bswap64", "intrin.bswap.i64"),
                ] {
                    let needle = format!("fn @{}(", sym);
                    let start = kir
                        .find(&needle)
                        .unwrap_or_else(|| panic!("missing `{needle}` in CoreAbi KIR"));
                    let body = &kir[start..];
                    let end = body.find("\n}\n").unwrap_or(body.len());
                    let fn_kir = &body[..end];
                    let has_body_self_call = fn_kir
                        .lines()
                        .skip(1)
                        .any(|l| l.contains(&format!(" @{sym}(")));
                    assert!(
                        fn_kir.contains(expected_intrin) && !has_body_self_call,
                        "DEF-173: CoreAbi `{sym}` must emit `{expected_intrin}` without self-call:\n{fn_kir}"
                    );
                }
            }
            let kbc = crate::kbc::encode_kir_text_to_kbc(&kir)
                .unwrap_or_else(|e| panic!("KBC encode failed for {}: {e}", unit.tag()));
            assert!(
                kbc.len() > 64,
                "expected non-empty KBC for {}, got {} bytes",
                unit.tag(),
                kbc.len()
            );
            // DEF-124: zero external non-local taut_fn_* symbols in KIR!
            let leaked: Vec<&str> = kir
                .lines()
                .filter(|l| {
                    is_kir_fn_def_line(l)
                        && !l.trim_start().starts_with("local ")
                        && l.contains("@taut_fn_")
                })
                .collect();
            assert!(
                leaked.is_empty(),
                "DEF-124: Kova KIR for {} leaked external taut_fn_*: {:?}",
                unit.tag(),
                leaked
            );
        }
    }

    #[test]
    fn kova_pure_taut_rt_units_compile_to_isolated_native_objs() {
        let kova_bin = find_kova_binary().ok();
        if !has_kova_compiler(kova_bin.as_deref()) {
            return;
        }
        let dummy_out = PathBuf::from("kova_rt.o");
        let target = map_target_to_kova(None, &dummy_out).expect("map host Kova target");
        let kova_fp = kova_bin_fingerprint(kova_bin.as_deref());
        for unit in [
            KovaPureRtUnit::CoreAbi,
            KovaPureRtUnit::SyncAbi,
            KovaPureRtUnit::PalHost,
        ] {
            let digest = unit_obj_cache_digest(unit, target.kova_name, &kova_fp);
            let cache_obj = obj_cache_path(unit, target.kova_name, &digest);
            let obj_path = compile_unit_to_obj(unit, kova_bin.as_deref(), &target, &cache_obj)
                .unwrap_or_else(|e| panic!("native Kova compile failed for {}: {e}", unit.tag()));
            let meta = fs::metadata(&obj_path).expect("stat compiled Kova RT .o");
            assert!(meta.len() > 256, "empty Kova RT object for {}", unit.tag());
            #[cfg(unix)]
            {
                let nm = std::process::Command::new("nm")
                    .args(["-gU", obj_path.to_str().unwrap()])
                    .output();
                if let Ok(out) = nm {
                    if out.status.success() {
                        let stdout = String::from_utf8_lossy(&out.stdout);
                        let leaked: Vec<&str> = stdout
                            .lines()
                            .filter(|l| l.contains("taut_fn_") || l.contains("__taut_rt_priv_"))
                            .collect();
                        assert!(
                            leaked.is_empty(),
                            "DEF-124: Kova native .o for {} leaked global/private symbols:\n{:?}",
                            unit.tag(),
                            leaked
                        );
                    }
                }
            }
        }
    }
}
