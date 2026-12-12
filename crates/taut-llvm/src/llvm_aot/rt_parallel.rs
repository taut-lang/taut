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

use super::sha256_hex_parts;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Condvar, Mutex};
use taut_syntax::{Item, Program};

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
    pub(super) fn for_ir_unit_count(ir_unit_count: usize) -> Self {
        let jobs = std::env::var("TAUT_CLANG_JOBS")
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
            });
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
        let mut cu = Command::new("clang");
        cu.arg(opt_flag).arg("-c").arg("-Wno-override-module");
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
        let mut cu = Command::new("clang");
        cu.arg(opt_flag).arg("-c").arg("-Wno-override-module");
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
            } else if cidx != 0 && global_names.contains(sym) {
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

        // Emit globals: chunk 0 owns definitions; other chunks emit `external hidden` declarations
        // only for globals they actually reference.
        if cidx == 0 {
            for (gname, gline) in &global_defs {
                if cross_chunk_globals.contains(gname) {
                    buf.push_str(&gline.replacen("= internal ", "= hidden ", 1));
                } else {
                    buf.push_str(gline);
                }
                buf.push('\n');
            }
        } else {
            for (gname, gline) in &global_defs {
                if chunk_refs[cidx].contains(gname) {
                    buf.push_str(&global_def_to_extern_decl(gline));
                    buf.push('\n');
                }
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

#[cfg(test)]
mod tests {
    use super::*;
    use std::process::Command;

    #[test]
    fn split_pure_rt_core_ir_compiles_all_chunks_cleanly_with_clang() {
        let ir = taut_rt_src::RT_CORE_ABI_LLVM_IR_SRC;
        let chunks_no_simd = split_pure_rt_core_ir(ir, false);
        assert_eq!(chunks_no_simd.len(), 4, "expected 4 non-SIMD core chunks");
        assert!(
            chunks_no_simd.iter().all(|(tag, _)| tag != "core_simd"),
            "non-SIMD build must omit core_simd chunk"
        );

        let chunks_full = split_pure_rt_core_ir(ir, true);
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
}
