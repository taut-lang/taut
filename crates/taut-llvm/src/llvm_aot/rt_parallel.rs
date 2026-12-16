//! Parallel Partitioning of Precompiled Pure-Taut Runtime LLVM IR (`rt_parallel.rs`).
//!
//! Splits the 709 KB monolithic `taut_rt_core_abi.ll` into 4 balanced semantic LLVM IR chunks
//! (`core_a` rc/weak/buf/text/atomic/async/gpu, `core_b` list/slice, `core_c` bytes, `core_d`
//! float/int/fmt/bitops) plus an optional 5th `core_simd` chunk (omitted on non-SIMD builds).
//!
//! Soundness & Zero-Perf-Regression Guarantees:
//! - Every `taut_<op>` C-ABI export wrapper stays in the SAME chunk as its `define internal`
//!   `taut_fn_rt_<op>` implementation so LLVM `-O2`/`-O3` inlines helpers identically.
//! - Cross-chunk referenced `internal` definitions and `@taut_static_g_*` globals are promoted
//!   to `hidden` visibility in their owning chunk and declared `external hidden` / `declare hidden`
//!   in referencing chunks — zero symbol leakage, zero duplicate definitions, and full cross-OS
//!   compatibility (Mach-O, ELF, COFF).

use super::rt_compile;
use super::{hash_c_source_tree, sha256_hex_parts};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Condvar, Mutex};
use taut_syntax::{FnDecl, Item, Program};

/// Resolves the `clang` binary for a given target's compiler flags.
///
/// On macOS, `/usr/bin/clang` is Apple Clang, which lacks non-Apple backends such as
/// `riscv64-unknown-none-elf`, ARM Cortex-M `thumb*`, `arm-none*`, `xtensa`, `wasm*`,
/// and bare-metal `*-none-elf`. When `target_args` references any such non-Apple target
/// on macOS, prefer the first installed Homebrew keg-only upstream LLVM `clang`, keeping
/// native Apple builds untouched on `"clang"`.
pub(super) fn resolve_clang_bin_for_target(target_args: &[String]) -> &'static str {
    if cfg!(target_os = "macos") {
        let needs_upstream_llvm = target_args.iter().any(|arg| {
            let lower = arg.to_ascii_lowercase();
            lower.contains("riscv")
                || lower.contains("thumb")
                || lower.contains("arm-none")
                || lower.contains("xtensa")
                || lower.contains("wasm")
                || lower.contains("none-elf")
        });
        if needs_upstream_llvm {
            const HOMEBREW_LLVM_CLANGS: &[&str] = &[
                "/opt/homebrew/opt/llvm/bin/clang",
                "/opt/homebrew/opt/llvm@22/bin/clang",
                "/opt/homebrew/opt/llvm@21/bin/clang",
                "/opt/homebrew/opt/llvm@20/bin/clang",
                "/usr/local/opt/llvm/bin/clang",
                "/usr/local/opt/llvm@22/bin/clang",
                "/usr/local/opt/llvm@21/bin/clang",
                "/usr/local/opt/llvm@20/bin/clang",
            ];
            for &cand in HOMEBREW_LLVM_CLANGS {
                if Path::new(cand).is_file() {
                    return cand;
                }
            }
        }
    }
    "clang"
}

/// Bounded concurrency semaphore for `clang -c` subprocesses so cold multi-package `-O3` builds
/// never launch dozens of simultaneous `clang -O3` workers and spike peak RSS.
pub(super) struct ClangJobPool {
    avail: Mutex<usize>,
    cv: Condvar,
}

pub(super) struct ClangJobPermit<'a> {
    pool: &'a ClangJobPool,
}

impl Drop for ClangJobPermit<'_> {
    fn drop(&mut self) {
        let mut g = self.pool.avail.lock().unwrap_or_else(|e| e.into_inner());
        *g += 1;
        self.pool.cv.notify_one();
    }
}

impl ClangJobPool {
    pub(super) fn worker_count(ir_unit_count: usize) -> usize {
        std::env::var("TAUT_CLANG_JOBS")
            .ok()
            .and_then(|s| s.trim().parse::<usize>().ok())
            .filter(|&n| n >= 1)
            .unwrap_or_else(|| {
                let cpus = std::thread::available_parallelism()
                    .map(|n| n.get())
                    .unwrap_or(4);
                if ir_unit_count > 8 {
                    cpus.min(4).max(1)
                } else {
                    cpus.min(8).max(1)
                }
            })
    }

    #[allow(dead_code)]
    pub(super) fn for_ir_unit_count(ir_unit_count: usize) -> Self {
        let jobs = Self::worker_count(ir_unit_count);
        Self {
            avail: Mutex::new(jobs),
            cv: Condvar::new(),
        }
    }

    pub(super) fn acquire(&self) -> ClangJobPermit<'_> {
        let mut g = self.avail.lock().unwrap_or_else(|e| e.into_inner());
        while *g == 0 {
            g = self.cv.wait(g).unwrap_or_else(|e| e.into_inner());
        }
        *g -= 1;
        ClangJobPermit { pool: self }
    }
}

/// Small post-IR link/cache metadata extracted from `Program` so `Program` can be dropped
/// immediately after LLVM IR generation completes and before `clang` compilation begins.
pub(super) struct ProgramLinkMeta {
    pub(super) link_libs: Vec<String>,
    pub(super) link_frameworks: Vec<String>,
    pub(super) c_sources: Vec<PathBuf>,
    pub(super) pkg_files: BTreeMap<u32, Vec<String>>,
    pub(super) exported_c_symbols: Vec<String>,
}

pub(super) fn extract_program_link_meta(
    program: &Program,
    target_os_tag: &str,
    collect_exports: bool,
) -> ProgramLinkMeta {
    let mut link_libs: Vec<String> = Vec::new();
    let mut link_frameworks: Vec<String> = Vec::new();
    let mut c_sources: Vec<PathBuf> = Vec::new();
    let mut exported_c_symbols: Vec<String> = Vec::new();
    for item in &program.items {
        let (attrs_opt, span_fid) = match item {
            Item::ExternFn(ef) => (Some(&ef.attrs), ef.span.file_id),
            Item::Fn(f) => {
                if collect_exports
                    && f.type_params.is_empty()
                    && let Some(cname) =
                        taut_syntax::layout::extract_export_name(&f.attrs, &f.name)
                    && !exported_c_symbols.contains(&cname)
                {
                    exported_c_symbols.push(cname);
                }
                (Some(&f.attrs), f.span.file_id)
            }
            _ => (None, 0),
        };
        if let Some(attrs) = attrs_opt {
            for lib in taut_syntax::layout::extract_link_libs_for_os(attrs, target_os_tag) {
                if !link_libs.contains(&lib) {
                    link_libs.push(lib);
                }
            }
            for fw in taut_syntax::layout::extract_link_frameworks_for_os(attrs, target_os_tag) {
                if !link_frameworks.contains(&fw) {
                    link_frameworks.push(fw);
                }
            }
            let src_dir = program
                .source_files
                .get(span_fid as usize)
                .and_then(|sf| Path::new(sf).parent().map(|p| p.to_path_buf()));
            for rel in taut_syntax::layout::extract_c_sources_for_os(attrs, target_os_tag) {
                let candidate = if let Some(dir) = &src_dir {
                    let p = dir.join(&rel);
                    if p.exists() { p } else { PathBuf::from(&rel) }
                } else {
                    PathBuf::from(&rel)
                };
                let canon = fs::canonicalize(&candidate).unwrap_or(candidate);
                if !c_sources.contains(&canon) {
                    c_sources.push(canon);
                }
            }
        }
    }
    let mut pkg_files: BTreeMap<u32, Vec<String>> = BTreeMap::new();
    for (fid, sf) in program.source_files.iter().enumerate() {
        let pid_key = program.file_packages.get(fid).copied().unwrap_or(0);
        pkg_files.entry(pid_key).or_default().push(sf.clone());
    }
    ProgramLinkMeta {
        link_libs,
        link_frameworks,
        c_sources,
        pkg_files,
        exported_c_symbols,
    }
}

/// Probes (with in-process `OnceLock` + on-disk cache keyed by `clang_ver_sig`) whether the
/// active host toolchain can safely link multi-TU ThinLTO bitcode. Never invoked on `-O0`/`-O2`.
pub(super) fn host_supports_thin_lto(
    clang_ver_sig: &str,
    linker_override: Option<&str>,
    windows_target: bool,
    cache_dir: Option<&PathBuf>,
) -> bool {
    if cfg!(target_os = "macos") {
        // Never enable ThinLTO with ld64.lld on macOS (known ld64.lld 23.x SIGBUS on Mach-O ThinLTO).
        if linker_override.is_some_and(|l| l.contains("lld")) {
            return false;
        }
        static MACOS_THIN_LTO_OK: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        *MACOS_THIN_LTO_OK.get_or_init(|| {
            let probe_tag = taut_syntax::cache::short_stable_tag(clang_ver_sig);
            let disk_probe = cache_dir.map(|cd| cd.join(format!("macos_thinlto_probe_{}.txt", probe_tag)));
            if let Some(ref dp) = disk_probe
                && let Ok(s) = fs::read_to_string(dp)
            {
                return s.trim() == "1";
            }
            let pid = std::process::id();
            let tc = std::env::temp_dir().join(format!("taut_lto_probe_{}.c", pid));
            let tco = std::env::temp_dir().join(format!("taut_lto_probe_{}_c.o", pid));
            let tll = std::env::temp_dir().join(format!("taut_lto_probe_{}.ll", pid));
            let tlo = std::env::temp_dir().join(format!("taut_lto_probe_{}_ll.o", pid));
            let to = std::env::temp_dir().join(format!("taut_lto_probe_{}.out", pid));
            let ok = fs::write(&tc, "extern long taut_p(void); int main(void){return (int)taut_p();}\n").is_ok()
                && fs::write(&tll, "define i64 @taut_p() { ret i64 0 }\n").is_ok()
                && Command::new("clang")
                    .args(["-O3", "-flto=thin", "-c"])
                    .arg(&tc)
                    .arg("-o")
                    .arg(&tco)
                    .output()
                    .is_ok_and(|o| o.status.success())
                && Command::new("clang")
                    .args(["-O3", "-flto=thin", "-Wno-override-module", "-c"])
                    .arg(&tll)
                    .arg("-o")
                    .arg(&tlo)
                    .output()
                    .is_ok_and(|o| o.status.success())
                && Command::new("clang")
                    .args(["-O3", "-flto=thin"])
                    .arg(&tco)
                    .arg(&tlo)
                    .arg("-o")
                    .arg(&to)
                    .output()
                    .is_ok_and(|o| o.status.success());
            let _ = fs::remove_file(&tc);
            let _ = fs::remove_file(&tco);
            let _ = fs::remove_file(&tll);
            let _ = fs::remove_file(&tlo);
            let _ = fs::remove_file(&to);
            if let Some(ref dp) = disk_probe {
                let _ = fs::write(dp, if ok { "1\n" } else { "0\n" });
            }
            ok
        })
    } else {
        !windows_target
            && Command::new("ld.lld")
                .arg("--version")
                .output()
                .is_ok_and(|o| o.status.success())
    }
}

/// Content-addressed cache path for a compiled pure-Taut runtime LLVM IR chunk.
pub(super) fn pure_taut_rt_chunk_cache_path(
    cd: &Path,
    rt_tag: &str,
    rt_ir: &str,
    flags_sig: &str,
    flags_tag: &str,
) -> PathBuf {
    let pkey = sha256_hex_parts(&[
        b"rtpure-ll-v2",
        rt_tag.as_bytes(),
        rt_ir.as_bytes(),
        flags_sig.as_bytes(),
    ]);
    cd.join(format!("rtpure_{}_{}__{}.o", rt_tag, flags_tag, &pkey[..24]))
}

/// Compiles (or hits disk cache for) one pure-Taut runtime LLVM IR chunk into a `.o` file.
#[allow(clippy::too_many_arguments)]
pub(super) fn compile_pure_taut_rt_chunk_obj(
    rt_tag: &str,
    rt_ir: &str,
    opt_flag: &str,
    use_thin_lto: bool,
    use_gc_sections: bool,
    use_pic: bool,
    target_args: &[String],
    sysroot: Option<&Path>,
    debug_info: bool,
    cache_dir: Option<&PathBuf>,
    flags_sig: &str,
    flags_tag: &str,
    pid: u32,
    seq: u64,
    pool: Option<&ClangJobPool>,
) -> Result<(PathBuf, bool, bool), String> {
    if let Some(cd) = cache_dir {
        let cached_o = pure_taut_rt_chunk_cache_path(cd, rt_tag, rt_ir, flags_sig, flags_tag);
        if cached_o.is_file() {
            taut_syntax::cache::touch_if_stale(&cached_o);
            return Ok((cached_o, true, false));
        }
        let _permit = pool.map(ClangJobPool::acquire);
        let tmp_ll_p = cd.join(format!("rtpure_{}_tmp_{}_{}.ll", rt_tag, pid, seq));
        let tmp_o_p = cd.join(format!("rtpure_{}_tmp_{}_{}.o", rt_tag, pid, seq));
        fs::write(&tmp_ll_p, rt_ir).map_err(|e| e.to_string())?;
        let mut cu = Command::new(resolve_clang_bin_for_target(target_args));
        cu.arg(opt_flag).arg("-c").arg("-Wno-override-module");
        if use_pic {
            cu.arg("-fPIC");
        }
        if use_thin_lto {
            cu.arg("-flto=thin");
        }
        if use_gc_sections {
            cu.args(["-ffunction-sections", "-fdata-sections"]);
        }
        for ta in target_args {
            cu.arg(ta);
        }
        if let Some(sr) = sysroot {
            cu.arg("--sysroot").arg(sr);
        }
        if debug_info {
            cu.arg("-g");
        }
        cu.args([tmp_ll_p.to_str().unwrap(), "-o", tmp_o_p.to_str().unwrap()]);
        let ou = cu
            .output()
            .map_err(|e| format!("failed to invoke LLVM clang -c (rt_{}): {}", rt_tag, e))?;
        let _ = fs::remove_file(&tmp_ll_p);
        if !ou.status.success() {
            let _ = fs::remove_file(&tmp_o_p);
            return Err(format!(
                "LLVM clang -c (pure-Taut RT {}) failed:\n{}",
                rt_tag,
                String::from_utf8_lossy(&ou.stderr)
            ));
        }
        let _ = fs::rename(&tmp_o_p, &cached_o);
        Ok((cached_o, false, false))
    } else {
        let _permit = pool.map(ClangJobPool::acquire);
        let tmp_ll_p =
            std::env::temp_dir().join(format!("taut_rtpure_{}_{}_{}.ll", rt_tag, pid, seq));
        let tmp_o_p =
            std::env::temp_dir().join(format!("taut_rtpure_{}_{}_{}.o", rt_tag, pid, seq));
        fs::write(&tmp_ll_p, rt_ir).map_err(|e| e.to_string())?;
        let mut cu = Command::new(resolve_clang_bin_for_target(target_args));
        cu.arg(opt_flag).arg("-c").arg("-Wno-override-module");
        if use_pic {
            cu.arg("-fPIC");
        }
        if use_thin_lto {
            cu.arg("-flto=thin");
        }
        if use_gc_sections {
            cu.args(["-ffunction-sections", "-fdata-sections"]);
        }
        for ta in target_args {
            cu.arg(ta);
        }
        if let Some(sr) = sysroot {
            cu.arg("--sysroot").arg(sr);
        }
        if debug_info {
            cu.arg("-g");
        }
        cu.args([tmp_ll_p.to_str().unwrap(), "-o", tmp_o_p.to_str().unwrap()]);
        let ou = cu
            .output()
            .map_err(|e| format!("failed to invoke LLVM clang -c (rt_{}): {}", rt_tag, e))?;
        let _ = fs::remove_file(&tmp_ll_p);
        if !ou.status.success() {
            let _ = fs::remove_file(&tmp_o_p);
            return Err(format!(
                "LLVM clang -c (pure-Taut RT {}) failed:\n{}",
                rt_tag,
                String::from_utf8_lossy(&ou.stderr)
            ));
        }
        Ok((tmp_o_p, false, true))
    }
}

const CHUNK_NAMES: [&str; 5] = ["core_a", "core_b", "core_c", "core_d", "core_simd"];

struct FnDef {
    name: String,
    is_internal: bool,
    header_line: String,
    body_text: String,
    chunk_idx: usize,
}

fn extract_at_symbol(line: &str) -> Option<String> {
    let at = line.find('@')?;
    let rest = &line[at + 1..];
    let end = rest
        .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.'))
        .unwrap_or(rest.len());
    if end == 0 {
        None
    } else {
        Some(rest[..end].to_string())
    }
}

fn collect_at_refs(text: &str, out: &mut BTreeSet<String>) {
    let bytes = text.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'@' {
            let start = i + 1;
            let mut end = start;
            while end < bytes.len() {
                let b = bytes[end];
                if b.is_ascii_alphanumeric() || b == b'_' || b == b'.' {
                    end += 1;
                } else {
                    break;
                }
            }
            if end > start {
                out.insert(text[start..end].to_string());
            }
            i = end;
        } else {
            i += 1;
        }
    }
}

fn classify_core_fn_chunk(name: &str) -> usize {
    let name = name
        .strip_prefix("__taut_rt_priv_core_abi__")
        .unwrap_or(name);
    if name.contains("simd") {
        return 4; // core_simd (optional!)
    }
    if name.contains("list") || name.contains("flat_") || name.contains("slice") {
        return 1; // core_b
    }
    if name.contains("bytes") {
        return 2; // core_c
    }
    if name.contains("float")
        || name.contains("f16")
        || name.contains("bf16")
        || name.contains("f32")
        || name.contains("f64")
        || name.contains("parse")
        || name.contains("int_")
        || name.contains("byte_to_text")
        || name.contains("bswap")
        || name.contains("clz")
        || name.contains("ctz")
        || name.contains("popcnt")
        || name.contains("rotl")
        || name.contains("rotr")
    {
        return 3; // core_d
    }
    0 // core_a (rc, weak, buf, text, str, atomic, async, gpu, print, cell, cstruct, helpers)
}

/// Converts a `define ... @name(args) [attrs] {` header line into a clean `declare ... @name(args)`
/// (stripping parameter names if present is unnecessary in LLVM IR, only the trailing `{` and any
/// `internal` linkage need to be adjusted).
fn define_header_to_declare(header: &str, promote_hidden: bool) -> String {
    let trimmed = header.trim_end();
    let without_brace = trimmed.strip_suffix('{').unwrap_or(trimmed).trim_end();
    if let Some(rest) = without_brace.strip_prefix("define internal ") {
        if promote_hidden {
            format!("declare hidden {}", rest)
        } else {
            format!("declare {}", rest)
        }
    } else if let Some(rest) = without_brace.strip_prefix("define ") {
        format!("declare {}", rest)
    } else {
        without_brace.to_string()
    }
}

fn global_def_to_extern_decl(line: &str) -> String {
    // e.g. `@taut_static_g_buf_cache = internal thread_local global i64 0, align 8`
    //   -> `@taut_static_g_buf_cache = external hidden thread_local global i64, align 8`
    let Some((lhs, rhs)) = line.split_once('=') else {
        return line.to_string();
    };
    let mut r = rhs.trim();
    if let Some(rest) = r.strip_prefix("internal ") {
        r = rest;
    } else if let Some(rest) = r.strip_prefix("private ") {
        r = rest;
    }
    // Strip the initializer value between `global <ty>` and `, align` (e.g. `global i64 0, align 8`).
    let stripped = if let Some(gidx) = r.find("global ") {
        let prefix = &r[..gidx + "global ".len()];
        let after_g = &r[gidx + "global ".len()..];
        let mut parts = after_g.splitn(2, ',');
        let ty_and_init = parts.next().unwrap_or("").trim();
        let align_tail = parts.next().map(|s| format!(",{}", s)).unwrap_or_default();
        let ty_only = ty_and_init.split_whitespace().next().unwrap_or("i64");
        format!("{}{}{}", prefix, ty_only, align_tail)
    } else {
        r.to_string()
    };
    format!("{} = external hidden {}", lhs.trim(), stripped)
}

/// Partitions `taut_rt_core_abi.ll` into 4 parallel semantic chunks (+ optional 5th `core_simd`
/// chunk when `include_simd` is true). Falls back cleanly to a single chunk if the IR layout
/// doesn't match expectations.
pub(super) fn split_pure_rt_core_ir(ir: &str, include_simd: bool) -> Vec<(String, String)> {
    let mut header_declares: Vec<String> = Vec::new();
    let mut metadata_lines: Vec<String> = Vec::new();
    let mut global_defs: Vec<(String, String)> = Vec::new();
    let mut fn_defs: Vec<FnDef> = Vec::new();

    let mut in_def = false;
    let mut cur_header = String::new();
    let mut cur_lines: Vec<&str> = Vec::new();

    for line in ir.lines() {
        if !in_def {
            if line.starts_with("define ") {
                in_def = true;
                cur_header = line.to_string();
                cur_lines.clear();
                cur_lines.push(line);
            } else if line.starts_with("@") {
                let Some(gname) = extract_at_symbol(line) else {
                    return vec![("core_abi".to_string(), ir.to_string())];
                };
                global_defs.push((gname, line.to_string()));
            } else if line.starts_with("declare ")
                || line.starts_with("target ")
                || line.starts_with("source_filename")
                || line.starts_with("%")
                || line.starts_with("attributes ")
            {
                header_declares.push(line.to_string());
            } else if line.starts_with('!') {
                metadata_lines.push(line.to_string());
            }
        } else {
            cur_lines.push(line);
            if line == "}" {
                let Some(fname) = extract_at_symbol(&cur_header) else {
                    return vec![("core_abi".to_string(), ir.to_string())];
                };
                let is_internal = cur_header.starts_with("define internal ");
                let chunk_idx = classify_core_fn_chunk(&fname);
                fn_defs.push(FnDef {
                    name: fname,
                    is_internal,
                    header_line: cur_header.clone(),
                    body_text: cur_lines.join("\n"),
                    chunk_idx,
                });
                in_def = false;
            }
        }
    }

    if in_def || fn_defs.len() < 16 {
        return vec![("core_abi".to_string(), ir.to_string())];
    }

    // Index function owners and scan per-chunk symbol references.
    let active_chunks: usize = if include_simd { 5 } else { 4 };
    let mut fn_owner: BTreeMap<String, usize> = BTreeMap::new();
    for (idx, fd) in fn_defs.iter().enumerate() {
        fn_owner.insert(fd.name.clone(), idx);
    }

    let mut chunk_refs: Vec<BTreeSet<String>> = vec![BTreeSet::new(); active_chunks];
    for fd in &fn_defs {
        if fd.chunk_idx < active_chunks {
            collect_at_refs(&fd.body_text, &mut chunk_refs[fd.chunk_idx]);
        }
    }

    // Identify internal functions and globals referenced across chunk boundaries.
    let private_const_globals: BTreeSet<String> = global_defs
        .iter()
        .filter(|(_, gline)| gline.contains("= private ") && gline.contains(" constant "))
        .map(|(n, _)| n.clone())
        .collect();
    let mut cross_chunk_fns: BTreeSet<String> = BTreeSet::new();
    let mut cross_chunk_globals: BTreeSet<String> = BTreeSet::new();
    let global_names: BTreeSet<String> = global_defs.iter().map(|(n, _)| n.clone()).collect();

    for (cidx, refs) in chunk_refs.iter().enumerate() {
        for sym in refs {
            if let Some(&fidx) = fn_owner.get(sym) {
                let owner_c = fn_defs[fidx].chunk_idx;
                if owner_c >= active_chunks {
                    // Fail-closed: active chunk unexpectedly referenced an omitted chunk -> single unit!
                    return vec![("core_abi".to_string(), ir.to_string())];
                }
                if owner_c != cidx {
                    cross_chunk_fns.insert(sym.clone());
                }
            } else if cidx != 0
                && global_names.contains(sym)
                && !private_const_globals.contains(sym)
            {
                cross_chunk_globals.insert(sym.clone());
            }
        }
    }

    let mut out = Vec::with_capacity(active_chunks);
    for cidx in 0..active_chunks {
        let mut buf = String::with_capacity(ir.len() / active_chunks + 4096);
        for h in &header_declares {
            buf.push_str(h);
            buf.push('\n');
        }
        buf.push('\n');

        // Emit globals: immutable `private ... constant` strings are emitted locally per referencing
        // chunk (zero cross-TU GOT relocs); mutable `internal` globals live in chunk 0 and promote
        // to `hidden` / `external hidden` when referenced across chunks.
        if cidx == 0 {
            for (gname, gline) in &global_defs {
                if private_const_globals.contains(gname) {
                    if chunk_refs[cidx].contains(gname) {
                        buf.push_str(gline);
                        buf.push('\n');
                    }
                    continue;
                }
                if cross_chunk_globals.contains(gname) {
                    buf.push_str(&gline.replacen("= internal ", "= hidden ", 1));
                } else {
                    buf.push_str(gline);
                }
                buf.push('\n');
            }
        } else {
            for (gname, gline) in &global_defs {
                if !chunk_refs[cidx].contains(gname) {
                    continue;
                }
                if private_const_globals.contains(gname) {
                    buf.push_str(gline);
                } else {
                    buf.push_str(&global_def_to_extern_decl(gline));
                }
                buf.push('\n');
            }
        }

        // Emit cross-chunk function declarations needed by `cidx`.
        for sym in &chunk_refs[cidx] {
            if let Some(&fidx) = fn_owner.get(sym) {
                let fd = &fn_defs[fidx];
                if fd.chunk_idx != cidx {
                    buf.push_str(&define_header_to_declare(&fd.header_line, fd.is_internal));
                    buf.push('\n');
                }
            }
        }
        buf.push('\n');

        // Emit definitions owned by `cidx`.
        let mut owned_count = 0usize;
        for fd in &fn_defs {
            if fd.chunk_idx != cidx {
                continue;
            }
            owned_count += 1;
            if fd.is_internal && cross_chunk_fns.contains(&fd.name) {
                buf.push_str(&fd.body_text.replacen("define internal ", "define hidden ", 1));
            } else {
                buf.push_str(&fd.body_text);
            }
            buf.push_str("\n\n");
        }

        for m in &metadata_lines {
            buf.push_str(m);
            buf.push('\n');
        }

        if owned_count > 0 {
            out.push((CHUNK_NAMES[cidx].to_string(), buf));
        }
    }

    out
}

const SHARD_UID_FLAG: u32 = 0x1000_0000;
const SHARD_PKG_FN_THRESHOLD: usize = 32;
const MAX_FNS_PER_FILE_SHARD: usize = 64;

fn fnv1a64(s: &str) -> u64 {
    let mut h: u64 = 0xcbf29ce484222325;
    for &b in s.as_bytes() {
        h ^= b as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    h
}

fn encode_cgu_uid(pkg_id: u32, shard_id: u32) -> u32 {
    if shard_id == 0 || pkg_id >= 0xFFFF {
        pkg_id
    } else {
        SHARD_UID_FLAG | ((pkg_id & 0xFFFF) << 12) | (shard_id & 0xFFF)
    }
}

/// Decodes a CGU unit identifier back to `(base_pkg_id, shard_id)`.
pub(super) fn decode_cgu_uid(uid: u32) -> (u32, u32) {
    if uid >= SHARD_UID_FLAG {
        let inner = uid & !SHARD_UID_FLAG;
        (inner >> 12, inner & 0xFFF)
    } else {
        (uid, 0)
    }
}

fn stable_file_shard_key(path: &str) -> String {
    let norm = path.replace('\\', "/");
    let parts: Vec<&str> = norm.split('/').filter(|p| !p.is_empty()).collect();
    if parts.len() >= 2 {
        format!("{}/{}", parts[parts.len() - 2], parts[parts.len() - 1])
    } else {
        norm
    }
}

fn alloc_shard_id(seed: u64, used: &mut BTreeSet<u32>) -> u32 {
    let mut cand = ((seed % 4094) as u32) + 1;
    for _ in 0..4094 {
        if used.insert(cand) {
            return cand;
        }
        cand = (cand % 4094) + 1;
    }
    1
}

/// Deterministically assigns every sync/async function to a CGU (`uid`), sharding oversized
/// packages (`> 32` fns) cleanly by source file (and sub-sharding giant single files `> 64` fns
/// deterministically by function name) so huge packages parallelize across `clang -O3` cores
/// while untouched files/shards hit the `.o` disk cache 100%.
pub(super) fn assign_fn_cgu_uids(
    sync_fns: &[&FnDecl],
    async_fns: &[&FnDecl],
    program: &Program,
    split_by_package: bool,
) -> (Vec<u32>, Vec<u32>, bool, u32) {
    if !split_by_package {
        return (vec![0; sync_fns.len()], vec![0; async_fns.len()], false, 0);
    }
    let pkg_of = |f: &FnDecl| -> u32 {
        program
            .file_packages
            .get(f.span.file_id as usize)
            .copied()
            .unwrap_or(0)
    };
    let mut pkg_fn_counts: BTreeMap<u32, usize> = BTreeMap::new();
    let mut pkg_file_fn_counts: BTreeMap<u32, BTreeMap<u32, usize>> = BTreeMap::new();
    for f in sync_fns.iter().chain(async_fns.iter()) {
        let pid = pkg_of(f);
        *pkg_fn_counts.entry(pid).or_insert(0) += 1;
        *pkg_file_fn_counts
            .entry(pid)
            .or_default()
            .entry(f.span.file_id)
            .or_insert(0) += 1;
    }

    let mut file_shards: BTreeMap<(u32, u32), Vec<u32>> = BTreeMap::new();
    for (&pid, &total) in &pkg_fn_counts {
        if total <= SHARD_PKG_FN_THRESHOLD || pid >= 0xFFFF {
            continue;
        }
        let Some(fmap) = pkg_file_fn_counts.get(&pid) else {
            continue;
        };
        let mut files: Vec<(String, u32, usize)> = fmap
            .iter()
            .map(|(&fid, &cnt)| {
                let raw = program
                    .source_files
                    .get(fid as usize)
                    .map(|s| s.as_str())
                    .unwrap_or("");
                (stable_file_shard_key(raw), fid, cnt)
            })
            .collect();
        files.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
        let mut used_shards: BTreeSet<u32> = BTreeSet::new();
        if files.len() >= 2 {
            for (fkey, fid, cnt) in files {
                let seed = fnv1a64(&fkey);
                if cnt <= MAX_FNS_PER_FILE_SHARD {
                    let s = alloc_shard_id(seed, &mut used_shards);
                    file_shards.insert((pid, fid), vec![s]);
                } else {
                    let n_sub = ((cnt + 47) / 48).clamp(2, 16);
                    let mut subs = Vec::with_capacity(n_sub);
                    for k in 0..n_sub {
                        let s = alloc_shard_id(
                            seed ^ (k as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15),
                            &mut used_shards,
                        );
                        subs.push(s);
                    }
                    file_shards.insert((pid, fid), subs);
                }
            }
        } else if total > 48 {
            if let Some((fkey, fid, _)) = files.first() {
                let seed = fnv1a64(fkey);
                let n_sub = ((total + 47) / 48).clamp(2, 16);
                let mut subs = Vec::with_capacity(n_sub);
                for k in 0..n_sub {
                    let s = alloc_shard_id(
                        seed ^ (k as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15),
                        &mut used_shards,
                    );
                    subs.push(s);
                }
                file_shards.insert((pid, *fid), subs);
            }
        }
    }

    let resolve_uid = |f: &FnDecl| -> u32 {
        let pid = pkg_of(f);
        if let Some(shards) = file_shards.get(&(pid, f.span.file_id)) {
            if shards.len() == 1 {
                encode_cgu_uid(pid, shards[0])
            } else {
                let idx = (fnv1a64(&f.name) as usize) % shards.len();
                encode_cgu_uid(pid, shards[idx])
            }
        } else {
            pid
        }
    };

    let sync_uids: Vec<u32> = sync_fns.iter().map(|f| resolve_uid(f)).collect();
    let async_uids: Vec<u32> = async_fns.iter().map(|f| resolve_uid(f)).collect();
    let mut distinct_uids: BTreeSet<u32> = BTreeSet::new();
    distinct_uids.extend(sync_uids.iter().copied());
    distinct_uids.extend(async_uids.iter().copied());
    if distinct_uids.len() < 2 {
        return (vec![0; sync_fns.len()], vec![0; async_fns.len()], false, 0);
    }
    let root_uid = sync_fns
        .iter()
        .enumerate()
        .find(|(_, f)| f.name == "main")
        .map(|(i, _)| sync_uids[i])
        .or_else(|| distinct_uids.iter().next_back().copied())
        .unwrap_or(0);
    (sync_uids, async_uids, true, root_uid)
}

/// Computes a short deterministic tag of the LLVM function symbol names defined in `unit_ir`.
pub(super) fn unit_def_sym_tag(unit_ir: &str) -> String {
    let mut syms: Vec<&str> = Vec::new();
    for line in unit_ir.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("define ") {
            if let Some(at_pos) = trimmed.find('@') {
                let after = &trimmed[at_pos + 1..];
                if let Some(lparen) = after.find('(') {
                    syms.push(&after[..lparen]);
                }
            }
        }
    }
    syms.sort_unstable();
    taut_syntax::cache::short_stable_tag(&syms.join("\n"))
}

pub(super) struct ParallelObjBuildInput<'a> {
    pub opt_flag: &'a str,
    pub use_thin_lto: bool,
    pub use_gc_sections: bool,
    pub use_pic: bool,
    pub c_vis_hidden: bool,
    pub compile_rt: bool,
    pub use_rt_core_lto: bool,
    pub rt_c: &'a str,
    pub tmp_rt: &'a Path,
    pub rt_feat_mask: u16,
    pub all_c_sources: &'a [PathBuf],
    pub force_compile_c_sources: bool,
    pub direct_link_single_ir: bool,
    pub target_args: &'a [String],
    pub sysroot: Option<&'a Path>,
    pub debug_info: bool,
    pub apple_target: bool,
    pub cache_dir: Option<&'a PathBuf>,
    pub flags_sig: &'a str,
    pub flags_tag: &'a str,
    pub c_flags_sig: &'a str,
    pub c_flags_tag: &'a str,
    pub unit_buckets: &'a [String],
    pub pid: u32,
    pub seq: u64,
}

pub(super) struct ParallelObjBuildOutput {
    pub rt_obj: Option<PathBuf>,
    pub compiled_rt_extra: Vec<PathBuf>,
    pub compiled_ir_inputs: Vec<PathBuf>,
    pub compiled_c_inputs: Vec<PathBuf>,
    pub temp_objs_to_clean: Vec<PathBuf>,
    pub cached_objects: usize,
    pub compiled_objects: usize,
}

/// Compiles all uncached LLVM IR units, runtime units, and companion C/ObjC sources in parallel
/// using LPT (largest-IR-first) bounded worker scheduling, preserving deterministic output order
/// and freeing all IR text buffers before returning.
pub(super) fn compile_all_objects_parallel(
    ir_units: &mut Vec<(u32, String)>,
    pure_taut_rt_irs: &mut Vec<(String, std::borrow::Cow<'static, str>)>,
    cfg: &ParallelObjBuildInput<'_>,
) -> Result<ParallelObjBuildOutput, String> {
    debug_assert!(
        cfg.compile_rt || pure_taut_rt_irs.is_empty(),
        "compile_rt=false (--no-runtime) must never supply pure_taut_rt_irs"
    );

    enum TaskKind {
        RtC { cache_path: Option<PathBuf> },
        RtCore { cache_path: Option<PathBuf> },
        PureRt { idx: usize },
        IrUnit { idx: usize, cache_path: Option<PathBuf> },
        CSrc { idx: usize, cache_path: Option<PathBuf> },
    }
    struct Task {
        weight: usize,
        kind: TaskKind,
    }

    let mut cached_objects = 0usize;
    let mut compiled_objects = 0usize;
    let mut temp_objs_to_clean: Vec<PathBuf> = Vec::new();
    let mut rt_slot: Option<PathBuf> = None;
    let mut rt_core_slot: Option<PathBuf> = None;
    let mut pure_rt_slots: Vec<Option<PathBuf>> = vec![None; pure_taut_rt_irs.len()];
    let mut ir_slots: Vec<Option<PathBuf>> = vec![None; ir_units.len()];
    let mut c_slots: Vec<Option<PathBuf>> = vec![None; cfg.all_c_sources.len()];
    let mut tasks: Vec<Task> = Vec::new();

    // 1. Synchronous O(N) disk-cache probe so warm hits never spawn worker overhead.
    if cfg.compile_rt {
        if let Some(cd) = cfg.cache_dir {
            let rt_key = sha256_hex_parts(&[
                b"rt-v4",
                if cfg.use_rt_core_lto { b"rtcore-lto" } else { b"rtcore-h" },
                cfg.rt_c.as_bytes(),
                cfg.c_flags_sig.as_bytes(),
            ]);
            let rt_cache_obj = cd.join(format!(
                "rt_f{:03x}_{}__{}.o",
                cfg.rt_feat_mask,
                cfg.c_flags_tag,
                &rt_key[..24]
            ));
            if rt_cache_obj.is_file() {
                taut_syntax::cache::touch_if_stale(&rt_cache_obj);
                rt_slot = Some(rt_cache_obj);
                cached_objects += 1;
            } else {
                tasks.push(Task {
                    weight: cfg.rt_c.len().max(65_536),
                    kind: TaskKind::RtC {
                        cache_path: Some(rt_cache_obj),
                    },
                });
            }
        } else {
            tasks.push(Task {
                weight: cfg.rt_c.len().max(65_536),
                kind: TaskKind::RtC { cache_path: None },
            });
        }

        if cfg.use_rt_core_lto {
            let rc_digest = rt_compile::unit_cache_digest(rt_compile::PureRtUnit::RtCore);
            if let Some(cd) = cfg.cache_dir {
                let rckey = sha256_hex_parts(&[
                    b"rtcore-ll-v2",
                    rc_digest.as_bytes(),
                    cfg.flags_sig.as_bytes(),
                ]);
                let cached_o =
                    cd.join(format!("rtcore_{}__{}.o", cfg.flags_tag, &rckey[..24]));
                if cached_o.is_file() {
                    taut_syntax::cache::touch_if_stale(&cached_o);
                    rt_core_slot = Some(cached_o);
                    cached_objects += 1;
                } else {
                    tasks.push(Task {
                        weight: 65_536,
                        kind: TaskKind::RtCore {
                            cache_path: Some(cached_o),
                        },
                    });
                }
            } else {
                tasks.push(Task {
                    weight: 65_536,
                    kind: TaskKind::RtCore { cache_path: None },
                });
            }
        }

        for (idx, (rt_tag, rt_ir)) in pure_taut_rt_irs.iter().enumerate() {
            if let Some(cd) = cfg.cache_dir {
                let cached_o = pure_taut_rt_chunk_cache_path(
                    cd,
                    rt_tag,
                    rt_ir.as_ref(),
                    cfg.flags_sig,
                    cfg.flags_tag,
                );
                if cached_o.is_file() {
                    taut_syntax::cache::touch_if_stale(&cached_o);
                    pure_rt_slots[idx] = Some(cached_o);
                    cached_objects += 1;
                    continue;
                }
            }
            tasks.push(Task {
                weight: rt_ir.len(),
                kind: TaskKind::PureRt { idx },
            });
        }
    }

    for (idx, (_uid, unit_ir)) in ir_units.iter().enumerate() {
        if let Some(cd) = cfg.cache_dir {
            let ukey =
                sha256_hex_parts(&[b"ir-v1", unit_ir.as_bytes(), cfg.flags_sig.as_bytes()]);
            let sym_tag = unit_def_sym_tag(unit_ir);
            let cached_o = cd.join(format!(
                "unit_{}_{}_{}__{}.o",
                cfg.unit_buckets[idx],
                sym_tag,
                cfg.flags_tag,
                &ukey[..24]
            ));
            if cached_o.is_file() {
                taut_syntax::cache::touch_if_stale(&cached_o);
                ir_slots[idx] = Some(cached_o);
                cached_objects += 1;
                continue;
            }
            if cfg.direct_link_single_ir {
                let tmp_u_ll =
                    std::env::temp_dir().join(format!("taut_direct_{}_{}.ll", cfg.pid, cfg.seq));
                fs::write(&tmp_u_ll, unit_ir).map_err(|e| e.to_string())?;
                ir_slots[idx] = Some(tmp_u_ll.clone());
                temp_objs_to_clean.push(tmp_u_ll);
                compiled_objects += 1;
                continue;
            }
            tasks.push(Task {
                weight: unit_ir.len(),
                kind: TaskKind::IrUnit {
                    idx,
                    cache_path: Some(cached_o),
                },
            });
        } else {
            tasks.push(Task {
                weight: unit_ir.len(),
                kind: TaskKind::IrUnit {
                    idx,
                    cache_path: None,
                },
            });
        }
    }

    for (idx, csrc) in cfg.all_c_sources.iter().enumerate() {
        if let Some(cd) = cfg.cache_dir {
            let mut h = Sha256::new();
            h.update(b"csrc-v1\x00");
            h.update(cfg.c_flags_sig.as_bytes());
            h.update(b"\x00");
            let mut visited = BTreeSet::new();
            hash_c_source_tree(csrc, &mut visited, &mut h);
            let ckey = format!("{:x}", h.finalize());
            let cstem = csrc
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or("csrc");
            let cbucket = taut_syntax::cache::bucket_slug(cstem, &csrc.to_string_lossy());
            let cached_co =
                cd.join(format!("csrc_{}_{}__{}.o", cbucket, cfg.c_flags_tag, &ckey[..24]));
            if cached_co.is_file() {
                taut_syntax::cache::touch_if_stale(&cached_co);
                c_slots[idx] = Some(cached_co);
                cached_objects += 1;
            } else {
                tasks.push(Task {
                    weight: 65_536,
                    kind: TaskKind::CSrc {
                        idx,
                        cache_path: Some(cached_co),
                    },
                });
            }
        } else if cfg.force_compile_c_sources {
            tasks.push(Task {
                weight: 65_536,
                kind: TaskKind::CSrc {
                    idx,
                    cache_path: None,
                },
            });
        } else {
            c_slots[idx] = Some(csrc.clone());
            compiled_objects += 1;
        }
    }

    // 2. LPT-sort missed compilation tasks by descending size so giant CGUs start first!
    tasks.sort_by(|a, b| b.weight.cmp(&a.weight));

    // 3. Run missed tasks across a bounded worker pool (`ClangJobPool::worker_count`).
    if !tasks.is_empty() {
        let n_workers = ClangJobPool::worker_count(tasks.len()).min(tasks.len());
        let next_idx = AtomicUsize::new(0);
        let task_results: Vec<Mutex<Option<Result<(PathBuf, bool), String>>>> =
            (0..tasks.len()).map(|_| Mutex::new(None)).collect();
        let tasks_ref = &tasks;
        let results_ref = &task_results;
        let ir_units_ref = ir_units.as_slice();
        let pure_rt_ref = pure_taut_rt_irs.as_slice();
        let rt_opt_flag = if cfg.use_thin_lto && cfg.opt_flag == "-O3" {
            "-O1"
        } else {
            cfg.opt_flag
        };

        std::thread::scope(|s| {
            for _ in 0..n_workers {
                let next_ref = &next_idx;
                s.spawn(move || loop {
                    let ti = next_ref.fetch_add(1, Ordering::Relaxed);
                    if ti >= tasks_ref.len() {
                        break;
                    }
                    let res: Result<(PathBuf, bool), String> = match &tasks_ref[ti].kind {
                        TaskKind::RtC { cache_path } => {
                            let out_obj = if let Some(cd) = cfg.cache_dir {
                                cd.join(format!("rt_tmp_{}_{}.o", cfg.pid, cfg.seq))
                            } else {
                                std::env::temp_dir()
                                    .join(format!("taut_rt_obj_{}_{}.o", cfg.pid, cfg.seq))
                            };
                            let mut crt = Command::new(resolve_clang_bin_for_target(cfg.target_args));
                            crt.arg(rt_opt_flag).arg("-c");
                            if cfg.use_pic {
                                crt.arg("-fPIC");
                            }
                            if cfg.c_vis_hidden {
                                crt.arg("-fvisibility=hidden");
                            }
                            if cfg.use_rt_core_lto {
                                crt.arg("-DTAUT_RT_CORE_USE_LLVM_IR=1");
                            }
                            if cfg.use_gc_sections {
                                crt.args(["-ffunction-sections", "-fdata-sections"]);
                            }
                            if cfg.use_thin_lto {
                                crt.arg("-flto=thin");
                            }
                            for ta in cfg.target_args {
                                crt.arg(ta);
                            }
                            if let Some(sr) = cfg.sysroot {
                                crt.arg("--sysroot").arg(sr);
                            }
                            if cfg.debug_info {
                                crt.arg("-g");
                            }
                            crt.args([cfg.tmp_rt.to_str().unwrap(), "-o", out_obj.to_str().unwrap()]);
                            match crt.output() {
                                Ok(o) if o.status.success() && out_obj.is_file() => {
                                    if let Some(cached) = cache_path {
                                        let _ = fs::rename(&out_obj, cached);
                                        if cached.is_file() {
                                            Ok((cached.clone(), false))
                                        } else {
                                            Ok((out_obj, true))
                                        }
                                    } else {
                                        Ok((out_obj, true))
                                    }
                                }
                                Ok(o) => {
                                    let _ = fs::remove_file(&out_obj);
                                    Err(format!(
                                        "LLVM clang -c (RT) failed:\n{}",
                                        String::from_utf8_lossy(&o.stderr)
                                    ))
                                }
                                Err(e) => Err(format!("failed to invoke LLVM clang -c (RT): {}", e)),
                            }
                        }
                        TaskKind::RtCore { cache_path } => {
                            let (tmp_ll_p, tmp_o_p) = if let Some(cd) = cfg.cache_dir {
                                (
                                    cd.join(format!("rtcore_tmp_{}_{}.ll", cfg.pid, cfg.seq)),
                                    cd.join(format!("rtcore_tmp_{}_{}.o", cfg.pid, cfg.seq)),
                                )
                            } else {
                                (
                                    std::env::temp_dir()
                                        .join(format!("taut_rtcore_{}_{}.ll", cfg.pid, cfg.seq)),
                                    std::env::temp_dir()
                                        .join(format!("taut_rtcore_{}_{}.o", cfg.pid, cfg.seq)),
                                )
                            };
                            rt_compile::get_or_compile_pure_rt_ir(rt_compile::PureRtUnit::RtCore)
                                .and_then(|rc_ir| {
                                    fs::write(&tmp_ll_p, rc_ir.as_str()).map_err(|e| e.to_string())
                                })
                                .and_then(|()| {
                                    let mut cu =
                                        Command::new(resolve_clang_bin_for_target(cfg.target_args));
                                    cu.arg(cfg.opt_flag)
                                        .arg("-c")
                                        .arg("-Wno-override-module")
                                        .arg("-flto=thin");
                                    if cfg.use_pic {
                                        cu.arg("-fPIC");
                                    }
                                    if cfg.use_gc_sections {
                                        cu.args(["-ffunction-sections", "-fdata-sections"]);
                                    }
                                    for ta in cfg.target_args {
                                        cu.arg(ta);
                                    }
                                    if let Some(sr) = cfg.sysroot {
                                        cu.arg("--sysroot").arg(sr);
                                    }
                                    cu.args([
                                        tmp_ll_p.to_str().unwrap(),
                                        "-o",
                                        tmp_o_p.to_str().unwrap(),
                                    ]);
                                    let ou = cu.output().map_err(|e| {
                                        format!("failed to invoke LLVM clang -c (rt_core): {}", e)
                                    })?;
                                    let _ = fs::remove_file(&tmp_ll_p);
                                    if !ou.status.success() {
                                        let _ = fs::remove_file(&tmp_o_p);
                                        return Err(format!(
                                            "LLVM clang -c (verified rt_core.ll) failed:\n{}",
                                            String::from_utf8_lossy(&ou.stderr)
                                        ));
                                    }
                                    if let Some(cached) = cache_path {
                                        let _ = fs::rename(&tmp_o_p, cached);
                                        Ok((cached.clone(), false))
                                    } else {
                                        Ok((tmp_o_p, true))
                                    }
                                })
                        }
                        TaskKind::PureRt { idx } => {
                            let (rt_tag, rt_ir) = &pure_rt_ref[*idx];
                            compile_pure_taut_rt_chunk_obj(
                                rt_tag.as_str(),
                                rt_ir.as_ref(),
                                cfg.opt_flag,
                                cfg.use_thin_lto,
                                cfg.use_gc_sections,
                                cfg.use_pic,
                                cfg.target_args,
                                cfg.sysroot,
                                cfg.debug_info,
                                cfg.cache_dir,
                                cfg.flags_sig,
                                cfg.flags_tag,
                                cfg.pid,
                                cfg.seq,
                                None,
                            )
                            .map(|(p, _cached, is_tmp)| (p, is_tmp))
                        }
                        TaskKind::IrUnit { idx, cache_path } => {
                            let (uid, unit_ir) = &ir_units_ref[*idx];
                            let (tmp_u_ll, tmp_u_o) = if let Some(cd) = cfg.cache_dir {
                                (
                                    cd.join(format!("unit_tmp_{}_{}_{}.ll", cfg.pid, cfg.seq, idx)),
                                    cd.join(format!("unit_tmp_{}_{}_{}.o", cfg.pid, cfg.seq, idx)),
                                )
                            } else {
                                (
                                    std::env::temp_dir().join(format!(
                                        "taut_u_{}_{}_{}.ll",
                                        cfg.pid, cfg.seq, idx
                                    )),
                                    std::env::temp_dir().join(format!(
                                        "taut_u_{}_{}_{}.o",
                                        cfg.pid, cfg.seq, idx
                                    )),
                                )
                            };
                            fs::write(&tmp_u_ll, unit_ir.as_str())
                                .map_err(|e| e.to_string())
                                .and_then(|()| {
                                    let mut cu =
                                        Command::new(resolve_clang_bin_for_target(cfg.target_args));
                                    cu.arg(cfg.opt_flag).arg("-c").arg("-Wno-override-module");
                                    if cfg.use_pic {
                                        cu.arg("-fPIC");
                                    }
                                    if cfg.use_gc_sections {
                                        cu.args(["-ffunction-sections", "-fdata-sections"]);
                                    }
                                    if cfg.use_thin_lto {
                                        cu.arg("-flto=thin");
                                    }
                                    for ta in cfg.target_args {
                                        cu.arg(ta);
                                    }
                                    if let Some(sr) = cfg.sysroot {
                                        cu.arg("--sysroot").arg(sr);
                                    }
                                    if cfg.debug_info {
                                        cu.arg("-g");
                                    }
                                    cu.args([
                                        tmp_u_ll.to_str().unwrap(),
                                        "-o",
                                        tmp_u_o.to_str().unwrap(),
                                    ]);
                                    let ou = cu.output().map_err(|e| {
                                        format!("failed to invoke LLVM clang -c: {}", e)
                                    })?;
                                    let _ = fs::remove_file(&tmp_u_ll);
                                    if !ou.status.success() {
                                        let _ = fs::remove_file(&tmp_u_o);
                                        return Err(format!(
                                            "LLVM clang -c (unit uid={}) failed:\nstdout: {}\nstderr: {}",
                                            uid,
                                            String::from_utf8_lossy(&ou.stdout),
                                            String::from_utf8_lossy(&ou.stderr)
                                        ));
                                    }
                                    if let Some(cached) = cache_path {
                                        let _ = fs::rename(&tmp_u_o, cached);
                                        Ok((cached.clone(), false))
                                    } else {
                                        Ok((tmp_u_o, true))
                                    }
                                })
                        }
                        TaskKind::CSrc { idx, cache_path } => {
                            let csrc = &cfg.all_c_sources[*idx];
                            let tmp_co = if let Some(cd) = cfg.cache_dir {
                                cd.join(format!("csrc_tmp_{}_{}_{}.o", cfg.pid, cfg.seq, idx))
                            } else {
                                std::env::temp_dir().join(format!(
                                    "taut_ex_{}_{}_{}.o",
                                    cfg.pid, cfg.seq, idx
                                ))
                            };
                            let mut cc = Command::new(resolve_clang_bin_for_target(cfg.target_args));
                            cc.arg(cfg.opt_flag).arg("-c");
                            if cfg.use_pic {
                                cc.arg("-fPIC");
                            }
                            if cfg.c_vis_hidden {
                                cc.arg("-fvisibility=hidden");
                            }
                            if cfg.use_gc_sections {
                                cc.args(["-ffunction-sections", "-fdata-sections"]);
                            }
                            for ta in cfg.target_args {
                                cc.arg(ta);
                            }
                            if let Some(sr) = cfg.sysroot {
                                cc.arg("--sysroot").arg(sr);
                            }
                            if cfg.apple_target
                                && csrc
                                    .extension()
                                    .and_then(|e| e.to_str())
                                    .is_some_and(|e| e == "m" || e == "mm")
                            {
                                cc.arg("-fobjc-arc");
                            }
                            if cfg.debug_info {
                                cc.arg("-g");
                            }
                            cc.args([csrc.to_str().unwrap(), "-o", tmp_co.to_str().unwrap()]);
                            match cc.output() {
                                Ok(oc) if oc.status.success() => {
                                    if let Some(cached) = cache_path {
                                        let _ = fs::rename(&tmp_co, cached);
                                        Ok((cached.clone(), false))
                                    } else {
                                        Ok((tmp_co, true))
                                    }
                                }
                                Ok(oc) => {
                                    let _ = fs::remove_file(&tmp_co);
                                    Err(format!(
                                        "LLVM clang -c ({}) failed:\n{}",
                                        csrc.display(),
                                        String::from_utf8_lossy(&oc.stderr)
                                    ))
                                }
                                Err(e) => {
                                    Err(format!("clang -c ({}) failed: {}", csrc.display(), e))
                                }
                            }
                        }
                    };
                    *results_ref[ti].lock().unwrap() = Some(res);
                });
            }
        });

        for (task, slot) in tasks.into_iter().zip(task_results.into_iter()) {
            let (obj_p, is_tmp) = slot
                .into_inner()
                .unwrap()
                .unwrap_or_else(|| Err("clang worker thread panicked".into()))?;
            compiled_objects += 1;
            if is_tmp {
                temp_objs_to_clean.push(obj_p.clone());
            }
            match task.kind {
                TaskKind::RtC { .. } => rt_slot = Some(obj_p),
                TaskKind::RtCore { .. } => rt_core_slot = Some(obj_p),
                TaskKind::PureRt { idx } => pure_rt_slots[idx] = Some(obj_p),
                TaskKind::IrUnit { idx, .. } => ir_slots[idx] = Some(obj_p),
                TaskKind::CSrc { idx, .. } => c_slots[idx] = Some(obj_p),
            }
        }
    }

    // Drop all IR text buffers BEFORE returning to the linker/archiver!
    ir_units.clear();
    ir_units.shrink_to_fit();
    pure_taut_rt_irs.clear();
    pure_taut_rt_irs.shrink_to_fit();

    let mut compiled_rt_extra = Vec::new();
    if let Some(p) = rt_core_slot {
        compiled_rt_extra.push(p);
    }
    for p in pure_rt_slots.into_iter().flatten() {
        compiled_rt_extra.push(p);
    }

    Ok(ParallelObjBuildOutput {
        rt_obj: rt_slot,
        compiled_rt_extra,
        compiled_ir_inputs: ir_slots.into_iter().flatten().collect(),
        compiled_c_inputs: c_slots.into_iter().flatten().collect(),
        temp_objs_to_clean,
        cached_objects,
        compiled_objects,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::process::Command;

    #[test]
    fn split_pure_rt_core_ir_compiles_all_chunks_cleanly_with_clang() {
        let ir = rt_compile::get_or_compile_pure_rt_ir(rt_compile::PureRtUnit::CoreAbi)
            .expect("on-demand compile core_abi IR");
        let chunks_no_simd = split_pure_rt_core_ir(ir.as_str(), false);
        assert_eq!(chunks_no_simd.len(), 4, "expected 4 non-SIMD core chunks");
        assert!(
            chunks_no_simd.iter().all(|(tag, _)| tag != "core_simd"),
            "non-SIMD build must omit core_simd chunk"
        );

        let chunks_full = split_pure_rt_core_ir(ir.as_str(), true);
        assert_eq!(chunks_full.len(), 5, "expected 5 chunks with SIMD enabled");

        let pid = std::process::id();
        for (tag, chunk_ir) in &chunks_full {
            let ll = std::env::temp_dir().join(format!("taut_rt_split_{}_{}.ll", pid, tag));
            let obj = std::env::temp_dir().join(format!("taut_rt_split_{}_{}.o", pid, tag));
            std::fs::write(&ll, chunk_ir).expect("write split chunk .ll");
            let out = Command::new("clang")
                .args([
                    "-O2",
                    "-c",
                    "-Wno-override-module",
                    ll.to_str().unwrap(),
                    "-o",
                    obj.to_str().unwrap(),
                ])
                .output()
                .expect("run clang -c on split chunk");
            let _ = std::fs::remove_file(&ll);
            let _ = std::fs::remove_file(&obj);
            assert!(
                out.status.success(),
                "clang -O2 -c failed on chunk `{}`:\n{}",
                tag,
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }

    #[test]
    fn multi_cgu_sharding_and_shared_static_no_runtime_obj_cache_sharing() {
        // CI runs `cargo nextest` with `TAUT_NO_CACHE=1` and `TAUT_NO_DISK_CACHE=1`; temporarily
        // enable disk caching strictly for this isolated temp directory and restore on drop.
        struct CacheEnvGuard {
            prev_no_cache: Option<std::ffi::OsString>,
            prev_no_disk: Option<std::ffi::OsString>,
        }
        impl Drop for CacheEnvGuard {
            fn drop(&mut self) {
                unsafe {
                    if let Some(v) = self.prev_no_cache.take() {
                        std::env::set_var("TAUT_NO_CACHE", v);
                    } else {
                        std::env::remove_var("TAUT_NO_CACHE");
                    }
                    if let Some(v) = self.prev_no_disk.take() {
                        std::env::set_var("TAUT_NO_DISK_CACHE", v);
                    } else {
                        std::env::remove_var("TAUT_NO_DISK_CACHE");
                    }
                }
            }
        }
        let _cache_guard = CacheEnvGuard {
            prev_no_cache: std::env::var_os("TAUT_NO_CACHE"),
            prev_no_disk: std::env::var_os("TAUT_NO_DISK_CACHE"),
        };
        unsafe {
            std::env::remove_var("TAUT_NO_CACHE");
            std::env::remove_var("TAUT_NO_DISK_CACHE");
        }

        let mut src = String::from("import std.ffi\n\n");
        for i in 0..55 {
            src.push_str(&format!(
                "fn helper_{i}(x Int) Int {{ x + {} }}\n",
                i + 1
            ));
        }
        src.push_str(
            r#"
@ffi.export("taut_cgu_test_entry")
pub fn taut_cgu_test_entry(x Int) Int {
    helper_0(x) + helper_25(x) + helper_54(x)
}
"#,
        );
        let prog = taut_syntax::parse(&src).expect("parse 56-fn module");
        let opts_ir = crate::llvm_aot::BuildOptions {
            output_kind: crate::llvm_aot::OutputKind::SharedLib,
            opt_level: "O2".into(),
            ..Default::default()
        };
        let units = crate::llvm_aot::emit_llvm_ir_units_with_build_options(&prog, &opts_ir, true)
            .expect("emit sharded IR units");
        assert!(
            units.len() >= 2,
            "expected >48-fn single-file module to shard into >=2 CGUs, got {}",
            units.len()
        );

        let uniq = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let tmp = std::env::temp_dir().join(format!(
            "taut_llvm_cgu_lib_test_{}_{}",
            std::process::id(),
            uniq
        ));
        let cache = tmp.join("cache");
        std::fs::create_dir_all(&cache).unwrap();

        let shared_ext = if cfg!(target_os = "macos") {
            "dylib"
        } else if cfg!(target_os = "windows") {
            "dll"
        } else {
            "so"
        };
        let static_ext = if cfg!(target_os = "windows") { "lib" } else { "a" };
        let shared_out = tmp.join(format!("libtaut_cgu.{}", shared_ext));
        let static_out = tmp.join(format!("libtaut_cgu.{}", static_ext));

        let shared_opts = crate::llvm_aot::BuildOptions {
            output_kind: crate::llvm_aot::OutputKind::SharedLib,
            opt_level: "O2".into(),
            build_cache_dir: Some(cache.clone()),
            ..Default::default()
        };
        let shared_art = crate::llvm_aot::compile_with_options(
            &prog,
            &shared_out,
            &shared_opts,
        )
        .expect("build multi-CGU SharedLib");
        assert!(shared_out.is_file(), "shared library must be written");
        assert!(
            shared_art.compiled_objects >= units.len(),
            "cold SharedLib should compile all {} CGUs, got compiled={}",
            units.len(),
            shared_art.compiled_objects
        );

        // Immediately build StaticLib --no-runtime into the same cache:
        // on Unix both share `-fPIC` CGU `.o` files -> 100% cache hits (0 clang compiles)
        // AND zero runtime symbol leakage!
        let static_opts = crate::llvm_aot::BuildOptions {
            output_kind: crate::llvm_aot::OutputKind::StaticLib,
            no_runtime: true,
            opt_level: "O2".into(),
            build_cache_dir: Some(cache.clone()),
            ..Default::default()
        };
        let static_art = crate::llvm_aot::compile_with_options(
            &prog,
            &static_out,
            &static_opts,
        )
        .expect("build multi-CGU StaticLib --no-runtime");
        assert!(static_out.is_file(), "static archive must be written");
        if !cfg!(target_os = "windows") {
            assert_eq!(
                static_art.compiled_objects, 0,
                "StaticLib --no-runtime must reuse all -fPIC CGU .o files from SharedLib cache! art={:?}",
                static_art
            );
            assert!(
                static_art.cached_objects >= units.len(),
                "expected >= {} cached CGUs, got {}",
                units.len(),
                static_art.cached_objects
            );
            let nm_out = Command::new("nm")
                .args(["-g", "--defined-only", static_out.to_str().unwrap()])
                .output()
                .or_else(|_| Command::new("nm").args(["-g", static_out.to_str().unwrap()]).output())
                .expect("run nm on static archive");
            let nm_txt = String::from_utf8_lossy(&nm_out.stdout);
            for line in nm_txt.lines() {
                let has_def = line.contains(" T ") || line.contains(" t ") || line.contains(" D ");
                if has_def {
                    assert!(
                        !line.contains("taut_rc_")
                            && !line.contains("taut_rt_")
                            && !line.contains("taut_assert_fail"),
                        "StaticLib --no-runtime leaked runtime symbol definition: {}",
                        line
                    );
                }
            }
            assert!(
                nm_txt.contains("taut_cgu_test_entry"),
                "expected exported symbol taut_cgu_test_entry in static archive"
            );
        }

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn resolve_clang_bin_for_target_keeps_native_and_prefers_homebrew_llvm_for_embedded() {
        assert_eq!(resolve_clang_bin_for_target(&[]), "clang");
        assert_eq!(
            resolve_clang_bin_for_target(&["--target=arm64-apple-darwin".to_string()]),
            "clang"
        );
        let rv_args = vec![
            "--target=riscv64-unknown-none-elf".to_string(),
            "-ffreestanding".to_string(),
        ];
        let resolved = resolve_clang_bin_for_target(&rv_args);
        if cfg!(target_os = "macos")
            && [
                "/opt/homebrew/opt/llvm/bin/clang",
                "/opt/homebrew/opt/llvm@22/bin/clang",
                "/opt/homebrew/opt/llvm@21/bin/clang",
                "/opt/homebrew/opt/llvm@20/bin/clang",
                "/usr/local/opt/llvm/bin/clang",
                "/usr/local/opt/llvm@22/bin/clang",
                "/usr/local/opt/llvm@21/bin/clang",
                "/usr/local/opt/llvm@20/bin/clang",
            ]
            .iter()
            .any(|p| Path::new(p).is_file())
        {
            assert_ne!(
                resolved, "clang",
                "expected Homebrew upstream LLVM clang for riscv64-unknown-none-elf on macOS"
            );
            assert!(Path::new(resolved).is_file());
        } else {
            assert_eq!(resolved, "clang");
        }
    }
}
