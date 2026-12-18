//! Whole-Program Pre-MIR Kova `fastbin_cache` (Before SSA MIR Lowering & KIR Emission).
//!
//! Mirrors LLVM's `fastbin_v1` cache directly after `verify_program_cached`, hashing every
//! correctness-affecting input (full program AST/module digest, verification proof sets, target,
//! opt level, overflow/debug/runtime/output flags, `TAUT_SANITIZE`, `KOVA_NO_FFI` / split flags,
//! `taut` + `kova` + `libkova` binary/ABI fingerprints, and companion C source contents + link
//! args) so warm Kova rebuilds skip SSA MIR lowering, KIR emission, Kova codegen, and linking.

use sha2::{Digest, Sha256};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use taut_syntax::{Item, Program};
use taut_verify::CheckReport;

use super::driver::{
    KovaBuildArtifact, KovaBuildOptions, KovaOutputKind, find_kova_binary, kova_bin_fingerprint,
    map_target_to_kova, resolve_kova_inline_leaf_max_insts,
};
use super::ffi_bridge::{
    explicit_kova_lib_override, find_libkova_path, static_libkova_abi_version,
};
use super::prep::current_target_os_tag;

/// Resolved pre-MIR Kova fastbin cache entry path and target display metadata.
#[derive(Debug, Clone)]
pub struct KovaPreMirFastbinEntry {
    pub cache_path: PathBuf,
    pub target_display: String,
    pub wants_exec: bool,
}

fn file_mtime_len_fingerprint(path: &Path) -> String {
    if let Ok(m) = fs::metadata(path) {
        let len = m.len();
        let (secs, nanos) = m
            .modified()
            .ok()
            .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
            .map(|d| (d.as_secs(), d.subsec_nanos()))
            .unwrap_or((0, 0));
        format!("{}:{}:{}.{}", path.display(), len, secs, nanos)
    } else {
        format!("{}:missing", path.display())
    }
}

fn current_exe_fingerprint() -> String {
    super::rt_compile::current_compiler_exe_fingerprint()
}

fn libkova_runtime_fingerprint(kova_bin: Option<&Path>) -> String {
    if env::var("KOVA_NO_FFI").ok().as_deref() != Some("1")
        && let Some(Ok(p)) = explicit_kova_lib_override()
    {
        let canon = fs::canonicalize(&p).unwrap_or(p);
        return format!("explicit:{}", file_mtime_len_fingerprint(&canon));
    }
    let static_ver = static_libkova_abi_version()
        .map(|v| format!("static:{}", v))
        .unwrap_or_else(|| "static:none".to_string());
    let dyn_fp = find_libkova_path(kova_bin)
        .map(|p| {
            let canon = fs::canonicalize(&p).unwrap_or(p);
            file_mtime_len_fingerprint(&canon)
        })
        .unwrap_or_else(|| "dyn:none".to_string());
    format!("{}|{}", static_ver, dyn_fp)
}

fn hash_proof_set(h: &mut Sha256, label: &[u8], ps: &taut_syntax::ProofSet) {
    h.update(label);
    let mut keys: Vec<(u32, &str)> = ps
        .iter()
        .map(|k| (k.node_id.0, k.inst.as_str()))
        .collect();
    keys.sort_unstable();
    h.update((keys.len() as u64).to_le_bytes());
    for (nid, inst) in keys {
        h.update(nid.to_le_bytes());
        h.update(inst.as_bytes());
        h.update(b"\0");
    }
}

/// Computes the whole-program pre-MIR Kova fastbin cache entry path if caching is enabled and no
/// bypass flag (`TAUT_NO_CACHE`, `TAUT_NO_DISK_CACHE`, `TAUT_SAVE_TEMPS`, `--emit-kir`,
/// `--validate-lowering`, `build_cache_dir.is_none()`) is active.
pub fn resolve_pre_mir_fastbin_entry(
    prog: &Program,
    report: &CheckReport,
    opts: &KovaBuildOptions,
    out_path: &Path,
) -> Result<Option<KovaPreMirFastbinEntry>, String> {
    if env::var("TAUT_NO_CACHE").as_deref() == Ok("1")
        || env::var("TAUT_NO_DISK_CACHE").as_deref() == Ok("1")
        || env::var("TAUT_SAVE_TEMPS").as_deref() == Ok("1")
        || opts.emit_kir_path.is_some()
        || opts.validate_lowering
    {
        return Ok(None);
    }
    let Some(cdir) = &opts.build_cache_dir else {
        return Ok(None);
    };
    let target = map_target_to_kova(opts.target_spec.as_deref(), out_path)?;
    let wants_exec = opts.output_kind == KovaOutputKind::Executable && !target.is_wasm;
    let kova_bin = find_kova_binary().ok();
    let kova_fp = kova_bin_fingerprint(kova_bin.as_deref());
    let libkova_fp = libkova_runtime_fingerprint(kova_bin.as_deref());
    let exe_fp = current_exe_fingerprint();
    let sanitize_env = env::var("TAUT_SANITIZE").unwrap_or_default();
    let no_ffi_env = env::var("KOVA_NO_FFI").unwrap_or_default();
    let force_inproc_env = env::var("KOVA_FORCE_INPROC").unwrap_or_default();
    let no_split_env = env::var("TAUT_KOVA_NO_SPLIT").unwrap_or_default();
    let inline_leaf_max = resolve_kova_inline_leaf_max_insts(&opts.opt_level);
    let legacy_pal = env::var("TAUT_RT_LEGACY_C_PAL").unwrap_or_default();
    let force_mt_env = env::var("TAUT_RT_FORCE_MT").unwrap_or_default();
    let min_abi_env = env::var("TAUT_KOVA_MIN_ABI_VERSION").unwrap_or_default();

    let mut h = Sha256::new();
    h.update(b"kova-pre-mir-fastbin-v5-l1-slab\0");
    h.update(crate::driver_bridge::kova_rt_sources_digest().as_bytes());
    h.update(b"\0");
    h.update(taut_verify::program_full_hash(prog).as_bytes());
    h.update(b"\0");
    h.update((report.proofs.len() as u64).to_le_bytes());
    hash_proof_set(&mut h, b"safe:", &report.mir.proved_safe_indices);
    hash_proof_set(&mut h, b"noov:", &report.mir.proved_no_overflow);
    hash_proof_set(&mut h, b"nzdiv:", &report.mir.proved_nonzero_divs);
    hash_proof_set(&mut h, b"cast:", &report.mir.infallible_casts);
    h.update(b"\0");

    let cfg_sig = format!(
        "mod={}|tgt={}|opt={}|ovf={}|dbg={}|nort={}|kind={}|soname={}|pr={}|rs={}|san={}|noffi={}|finp={}|nospl={}|inl={}|pal={}|fmt={}|mabi={}|exe={}|kova={}|libkova={}",
        opts.module_name,
        target.kova_name,
        opts.opt_level,
        opts.checked_overflow as u8,
        opts.debug_info as u8,
        opts.no_runtime as u8,
        opts.output_kind as u8,
        opts.shared_soname.as_deref().unwrap_or(""),
        opts.print_return_value as u8,
        opts.force_run_stats_main as u8,
        sanitize_env,
        no_ffi_env,
        force_inproc_env,
        no_split_env,
        inline_leaf_max,
        legacy_pal,
        force_mt_env,
        min_abi_env,
        exe_fp,
        kova_fp,
        libkova_fp,
    );
    h.update(cfg_sig.as_bytes());
    h.update(b"\0");

    // Hash contents of every `@ffi.c_src` and `--c-src` companion C file plus link directives.
    let os_tag = current_target_os_tag(opts.target_spec.as_deref());
    let mut c_sources: Vec<PathBuf> = Vec::new();
    for item in &prog.items {
        let (attrs_opt, span_fid) = match item {
            Item::ExternFn(e) => (Some(&e.attrs), e.span.file_id),
            Item::Fn(f) => (Some(&f.attrs), f.span.file_id),
            Item::Record(r) => (Some(&r.attrs), r.span.file_id),
            _ => (None, 0),
        };
        if let Some(attrs) = attrs_opt {
            let src_dir = prog
                .source_files
                .get(span_fid as usize)
                .and_then(|sf| Path::new(sf).parent().map(|p| p.to_path_buf()));
            for rel in taut_syntax::layout::extract_c_sources_for_os(attrs, os_tag) {
                let cand = if let Some(dir) = &src_dir {
                    let p = dir.join(&rel);
                    if p.exists() { p } else { PathBuf::from(&rel) }
                } else {
                    PathBuf::from(&rel)
                };
                let canon = fs::canonicalize(&cand).unwrap_or(cand);
                if !c_sources.contains(&canon) {
                    c_sources.push(canon);
                }
            }
            for lib in taut_syntax::layout::extract_link_libs_for_os(attrs, os_tag) {
                h.update(b"lib:");
                h.update(lib.as_bytes());
                h.update(b"\0");
            }
            for fw in taut_syntax::layout::extract_link_frameworks_for_os(attrs, os_tag) {
                h.update(b"fw:");
                h.update(fw.as_bytes());
                h.update(b"\0");
            }
        }
    }
    for p in &opts.extra_c_sources {
        let canon = fs::canonicalize(p).unwrap_or_else(|_| p.clone());
        if !c_sources.contains(&canon) {
            c_sources.push(canon);
        }
    }
    c_sources.sort();
    for p in &c_sources {
        h.update(b"csrc:");
        h.update(p.to_string_lossy().as_bytes());
        h.update(b"\0");
        if let Ok(bytes) = fs::read(p) {
            h.update((bytes.len() as u64).to_le_bytes());
            h.update(&bytes);
        } else {
            h.update(b"missing\0");
        }
    }
    for l in &opts.link_libs {
        h.update(b"clilib:");
        h.update(l.as_bytes());
        h.update(b"\0");
    }
    for d in &opts.link_dirs {
        h.update(b"clidir:");
        h.update(d.as_bytes());
        h.update(b"\0");
    }

    let digest = h.finalize();
    let hex: String = digest.iter().take(16).map(|b| format!("{:02x}", b)).collect();
    let _ = fs::create_dir_all(cdir);
    let bucket: String = opts
        .module_name
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect();
    let cache_path = cdir.join(format!("fastbin_v1_kova_pre_{}__{}.out", bucket, hex));
    Ok(Some(KovaPreMirFastbinEntry {
        cache_path,
        target_display: target.display_name.to_string(),
        wants_exec,
    }))
}

fn meta_path_for(cache_path: &Path) -> PathBuf {
    cache_path.with_extension("meta")
}

/// Attempts a zero-lowering hit in the whole-program pre-MIR Kova fastbin cache.
pub fn try_hit_pre_mir_fastbin(
    entry: &KovaPreMirFastbinEntry,
    out_path: &Path,
) -> Option<KovaBuildArtifact> {
    if !entry.cache_path.is_file() {
        return None;
    }
    let meta_str = fs::read_to_string(meta_path_for(&entry.cache_path)).ok()?;
    let nums: Vec<usize> = meta_str
        .split_whitespace()
        .filter_map(|s| s.parse::<usize>().ok())
        .collect();
    if nums.len() < 6 {
        return None;
    }
    if let Some(parent) = out_path.parent()
        && !parent.as_os_str().is_empty()
    {
        let _ = fs::create_dir_all(parent);
    }
    if fs::copy(&entry.cache_path, out_path).is_err() {
        return None;
    }
    taut_syntax::cache::touch_if_stale(&entry.cache_path);
    #[cfg(unix)]
    if entry.wants_exec {
        use std::os::unix::fs::PermissionsExt;
        if let Ok(m) = fs::metadata(out_path) {
            let mut perms = m.permissions();
            perms.set_mode(0o755);
            let _ = fs::set_permissions(out_path, perms);
        }
    }
    let binary_bytes = fs::metadata(out_path).map(|m| m.len()).unwrap_or(0);
    Some(KovaBuildArtifact {
        output_path: out_path.display().to_string(),
        target_name: entry.target_display.clone(),
        binary_bytes,
        emitted_fns: nums[0],
        kir_bytes: nums[1],
        nsw_ops: nums[2],
        ovf_ops: nums[3],
        tailcalls: nums[4],
        kir_emit_ms: 0.0,
        tv_ms: 0.0,
        tv_recognized: 0,
        tv_proved: 0,
        tv_skipped: 0,
        tv_skip_breakdown: Default::default(),
        kova_compile_ms: 0.0,
        link_ms: 0.0,
        cache_hit: true,
        cache_hits: nums[5],
        cache_total: nums[5],
    })
}

/// Atomically stores a freshly built Kova output artifact and its sidecar metadata in the
/// whole-program pre-MIR fastbin cache.
pub fn store_pre_mir_fastbin(
    entry: &KovaPreMirFastbinEntry,
    out_path: &Path,
    art: &KovaBuildArtifact,
) {
    if let Some(parent) = entry.cache_path.parent() {
        let _ = fs::create_dir_all(parent);
    }
    let pid = std::process::id();
    let tmp_bin = entry.cache_path.with_extension(format!("tmp.{}", pid));
    let meta_p = meta_path_for(&entry.cache_path);
    let tmp_meta = entry.cache_path.with_extension(format!("meta.tmp.{}", pid));
    if fs::copy(out_path, &tmp_bin).is_ok() {
        let _ = fs::rename(&tmp_bin, &entry.cache_path);
        let meta_body = format!(
            "{} {} {} {} {} {}\n",
            art.emitted_fns,
            art.kir_bytes,
            art.nsw_ops,
            art.ovf_ops,
            art.tailcalls,
            art.cache_total.max(1)
        );
        if fs::write(&tmp_meta, meta_body).is_ok() {
            let _ = fs::rename(&tmp_meta, &meta_p);
        }
    } else {
        let _ = fs::remove_file(&tmp_bin);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pre_mir_fastbin_key_isolates_source_edits_opt_and_bypass_flags() {
        struct CacheEnvGuard {
            no_cache: Option<std::ffi::OsString>,
            no_disk: Option<std::ffi::OsString>,
            save_temps: Option<std::ffi::OsString>,
            force_mt: Option<std::ffi::OsString>,
        }
        impl Drop for CacheEnvGuard {
            fn drop(&mut self) {
                unsafe {
                    match &self.no_cache {
                        Some(v) => env::set_var("TAUT_NO_CACHE", v),
                        None => env::remove_var("TAUT_NO_CACHE"),
                    }
                    match &self.no_disk {
                        Some(v) => env::set_var("TAUT_NO_DISK_CACHE", v),
                        None => env::remove_var("TAUT_NO_DISK_CACHE"),
                    }
                    match &self.save_temps {
                        Some(v) => env::set_var("TAUT_SAVE_TEMPS", v),
                        None => env::remove_var("TAUT_SAVE_TEMPS"),
                    }
                    match &self.force_mt {
                        Some(v) => env::set_var("TAUT_RT_FORCE_MT", v),
                        None => env::remove_var("TAUT_RT_FORCE_MT"),
                    }
                }
            }
        }
        let _guard = CacheEnvGuard {
            no_cache: env::var_os("TAUT_NO_CACHE"),
            no_disk: env::var_os("TAUT_NO_DISK_CACHE"),
            save_temps: env::var_os("TAUT_SAVE_TEMPS"),
            force_mt: env::var_os("TAUT_RT_FORCE_MT"),
        };
        unsafe {
            env::remove_var("TAUT_NO_CACHE");
            env::remove_var("TAUT_NO_DISK_CACHE");
            env::remove_var("TAUT_SAVE_TEMPS");
            env::remove_var("TAUT_RT_FORCE_MT");
        }

        let dir = env::temp_dir().join(format!("taut_kova_fastbin_unit_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let _ = fs::create_dir_all(&dir);
        let out_bin = dir.join("app_bin");

        let p1 = taut_syntax::parse("fn main() Int { 10 + 32 }").expect("parse p1");
        let r1 = taut_verify::check_program(&p1);
        assert!(r1.ok);
        let p2 = taut_syntax::parse("fn main() Int { 10 + 33 }").expect("parse p2");
        let r2 = taut_verify::check_program(&p2);
        assert!(r2.ok);

        let mut opts = KovaBuildOptions {
            module_name: "fastbin_unit".to_string(),
            opt_level: "O2".to_string(),
            build_cache_dir: Some(dir.clone()),
            ..KovaBuildOptions::default()
        };
        let e1 = resolve_pre_mir_fastbin_entry(&p1, &r1, &opts, &out_bin)
            .expect("resolve e1")
            .expect("cache enabled");
        let e1_again = resolve_pre_mir_fastbin_entry(&p1, &r1, &opts, &out_bin)
            .expect("resolve e1 again")
            .expect("cache enabled");
        assert_eq!(e1.cache_path, e1_again.cache_path, "identical inputs must hash identically");

        let e2 = resolve_pre_mir_fastbin_entry(&p2, &r2, &opts, &out_bin)
            .expect("resolve e2")
            .expect("cache enabled");
        assert_ne!(e1.cache_path, e2.cache_path, "source edit must invalidate pre-MIR fastbin key");

        opts.opt_level = "O3".to_string();
        let e_o3 = resolve_pre_mir_fastbin_entry(&p1, &r1, &opts, &out_bin)
            .expect("resolve O3")
            .expect("cache enabled");
        assert_ne!(e1.cache_path, e_o3.cache_path, "opt_level change must invalidate key");

        opts.no_runtime = true;
        let e_nort = resolve_pre_mir_fastbin_entry(&p1, &r1, &opts, &out_bin)
            .expect("resolve no_runtime")
            .expect("cache enabled");
        assert_ne!(e_o3.cache_path, e_nort.cache_path, "no_runtime change must invalidate key");

        opts.no_runtime = false;
        unsafe {
            env::set_var("TAUT_RT_FORCE_MT", "1");
        }
        let e_fmt = resolve_pre_mir_fastbin_entry(&p1, &r1, &opts, &out_bin)
            .expect("resolve force_mt")
            .expect("cache enabled");
        unsafe {
            env::remove_var("TAUT_RT_FORCE_MT");
        }
        assert_ne!(
            e_o3.cache_path, e_fmt.cache_path,
            "TAUT_RT_FORCE_MT=1 must invalidate pre-MIR fastbin key fail-closed"
        );

        opts.emit_kir_path = Some(dir.join("dump.kir"));
        assert!(
            resolve_pre_mir_fastbin_entry(&p1, &r1, &opts, &out_bin)
                .expect("resolve emit_kir")
                .is_none(),
            "--emit-kir must bypass pre-MIR fastbin"
        );
        opts.emit_kir_path = None;
        opts.validate_lowering = true;
        assert!(
            resolve_pre_mir_fastbin_entry(&p1, &r1, &opts, &out_bin)
                .expect("resolve validate_lowering")
                .is_none(),
            "--validate-lowering must bypass pre-MIR fastbin"
        );

        let _ = fs::remove_dir_all(&dir);
    }
}
