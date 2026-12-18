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
use std::io::{Read, Seek, SeekFrom};
use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock};
use taut_verify::pure_rt::{
    build_def124_priv_renames, collect_at_refs, compute_pure_rt_contract_digest,
    compute_reachable_ir_globals, compute_reachable_ir_syms, extract_at_ident_after,
    load_and_verify_pure_rt_unit, replace_at_idents,
};

use crate::driver::{
    find_kova_binary, invoke_kova_compile_wire, kova_bin_fingerprint, map_target_to_kova,
    prepare_ssa_mir_and_meta_for_kova, unique_temp_path, write_kir_or_kbc_wire_owned,
};
use crate::driver_split::{KovaSplitExecMode, resolve_kova_split_workers};
use crate::ffi_bridge::{
    MAX_KOVA_KBC_MEM_INPUT_BYTES, can_use_kbc_mem_in_process,
    can_use_kbc_mem_reentrant_in_process, check_static_libkova_abi, explicit_kova_lib_override,
    find_libkova_path, try_compile_kbc_mem_in_process, try_compile_kbc_mem_reentrant_in_process,
};
use crate::kbc::encode_kir_text_to_kbc;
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

const KOVA_PURE_RT_CACHE_VERSION: &str = "kova-pure-rt-v12-buildid-m53e";
const KOVA_PURE_RT_OPT_LEVEL: &str = "O3";

/// Shared persistent cache directory for Kova Pure-Taut & C bridge runtime objects (`kova_rt_v2/`).
/// Shared across projects/worktrees via `TAUT_CACHE_DIR` / OS cache dir, falling back to
/// `<temp_dir>/taut_kova_rt_v2` only when disk caching is explicitly disabled.
pub(crate) fn kova_rt_cache_dir() -> PathBuf {
    let dir = if taut_syntax::cache::disk_cache_disabled() {
        env::temp_dir().join("taut_kova_rt_v2")
    } else {
        taut_syntax::cache::build_cache_dir().join("kova_rt_v2")
    };
    let _ = fs::create_dir_all(&dir);
    dir
}

/// Extracts a 16-byte Mach-O 64-bit `LC_UUID` (0x1b) from the header prefix of a linked macOS
/// executable so identical binaries copied across paths/worktrees share one `kova_rt_v2` cache
/// while ANY rebuild of ANY crate produces a brand-new UUID (fail-closed `DEF-179a`).
fn extract_macho64_uuid(header: &[u8]) -> Option<String> {
    if header.len() < 32 {
        return None;
    }
    let magic = u32::from_le_bytes(header[0..4].try_into().ok()?);
    if magic != 0xfeed_facf {
        return None;
    }
    let ncmds = u32::from_le_bytes(header[16..20].try_into().ok()?) as usize;
    let sizeofcmds = u32::from_le_bytes(header[20..24].try_into().ok()?) as usize;
    let end_limit = 32usize.checked_add(sizeofcmds)?.min(header.len());
    let mut off = 32usize;
    for _ in 0..ncmds.min(4096) {
        if off.checked_add(8)? > end_limit {
            return None;
        }
        let cmd = u32::from_le_bytes(header[off..off + 4].try_into().ok()?);
        let cmdsize = u32::from_le_bytes(header[off + 4..off + 8].try_into().ok()?) as usize;
        if cmdsize < 8 || off.checked_add(cmdsize)? > end_limit {
            return None;
        }
        if cmd == 0x1b && cmdsize == 24 {
            let uuid = &header[off + 8..off + 24];
            let hex: String = uuid.iter().map(|b| format!("{:02x}", b)).collect();
            return Some(hex);
        }
        off += cmdsize;
    }
    None
}

/// Extracts an ELF64 little-endian `.note.gnu.build-id` (`PT_NOTE` + `"GNU\0"` + `NT_GNU_BUILD_ID = 3`).
fn extract_elf64_gnu_build_id(file: &mut fs::File, header: &[u8]) -> Option<String> {
    if header.len() < 64 || &header[0..4] != b"\x7fELF" || header[4] != 2 || header[5] != 1 {
        return None;
    }
    let e_phoff = u64::from_le_bytes(header[32..40].try_into().ok()?);
    let e_phentsize = u16::from_le_bytes(header[54..56].try_into().ok()?) as usize;
    let e_phnum = u16::from_le_bytes(header[56..58].try_into().ok()?) as usize;
    if e_phentsize < 56 || e_phnum == 0 || e_phnum > 128 {
        return None;
    }
    let ph_bytes_len = e_phentsize.checked_mul(e_phnum)?;
    if ph_bytes_len > 65_536 {
        return None;
    }
    let mut ph_buf = vec![0u8; ph_bytes_len];
    file.seek(SeekFrom::Start(e_phoff)).ok()?;
    file.read_exact(&mut ph_buf).ok()?;
    for i in 0..e_phnum {
        let base = i * e_phentsize;
        let p_type = u32::from_le_bytes(ph_buf[base..base + 4].try_into().ok()?);
        if p_type != 4 {
            // PT_NOTE
            continue;
        }
        let p_offset = u64::from_le_bytes(ph_buf[base + 8..base + 16].try_into().ok()?);
        let p_filesz = u64::from_le_bytes(ph_buf[base + 32..base + 40].try_into().ok()?) as usize;
        if p_filesz < 16 || p_filesz > 16_384 {
            continue;
        }
        let mut note = vec![0u8; p_filesz];
        if file.seek(SeekFrom::Start(p_offset)).is_err() || file.read_exact(&mut note).is_err() {
            continue;
        }
        let mut off = 0usize;
        while off.checked_add(12).is_some_and(|e| e <= note.len()) {
            let namesz = u32::from_le_bytes(note[off..off + 4].try_into().ok()?) as usize;
            let descsz = u32::from_le_bytes(note[off + 4..off + 8].try_into().ok()?) as usize;
            let ntype = u32::from_le_bytes(note[off + 8..off + 12].try_into().ok()?) as usize;
            let name_start = off + 12;
            let name_end = name_start.checked_add(namesz)?;
            let desc_start = name_start.checked_add((namesz + 3) & !3)?;
            let desc_end = desc_start.checked_add(descsz)?;
            if desc_end > note.len() {
                break;
            }
            if ntype == 3 && namesz == 4 && &note[name_start..name_end] == b"GNU\0" && (8..=64).contains(&descsz) {
                let hex: String = note[desc_start..desc_end]
                    .iter()
                    .map(|b| format!("{:02x}", b))
                    .collect();
                return Some(hex);
            }
            off = desc_start.checked_add((descsz + 3) & !3)?;
        }
    }
    None
}

fn extract_exe_binary_fingerprint(canon: &Path, len: u64) -> Option<String> {
    let mut f = fs::File::open(canon).ok()?;
    let mut header = vec![0u8; 65_536];
    let n = f.read(&mut header).ok()?;
    header.truncate(n);
    if let Some(uuid) = extract_macho64_uuid(&header) {
        return Some(format!("macho_uuid:{}:{}", uuid, len));
    }
    if let Some(bid) = extract_elf64_gnu_build_id(&mut f, &header) {
        return Some(format!("elf_build_id:{}:{}", bid, len));
    }
    None
}

pub(crate) fn current_compiler_exe_fingerprint() -> String {
    static CACHED: OnceLock<String> = OnceLock::new();
    CACHED
        .get_or_init(|| {
            env::current_exe()
                .ok()
                .map(|p| {
                    let canon = fs::canonicalize(&p).unwrap_or(p);
                    if let Ok(m) = fs::metadata(&canon) {
                        let len = m.len();
                        if let Some(bid) = extract_exe_binary_fingerprint(&canon, len) {
                            return bid;
                        }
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
        })
        .clone()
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
    compute_pure_rt_contract_digest(
        KOVA_PURE_RT_CACHE_VERSION,
        env!("CARGO_PKG_VERSION"),
        &[unit_tag, kova_target, opt_level, kova_fp, exe_fp],
        sources,
        required_exports,
        rename_exports,
    )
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
    let dir = kova_rt_cache_dir();
    dir.join(format!(
        "kova_rt_{}_{}__{}.o",
        unit.tag(),
        kova_target.replace('-', "_"),
        &digest[..20]
    ))
}

fn detect_rt_exec_mode(kova_bin: Option<&Path>) -> KovaSplitExecMode {
    let has_explicit = env::var("KOVA_NO_FFI").ok().as_deref() != Some("1")
        && explicit_kova_lib_override().is_some();
    let has_static = env::var("KOVA_NO_FFI").ok().as_deref() != Some("1")
        && !has_explicit
        && check_static_libkova_abi().is_some_and(|r| r.is_ok());
    let has_inproc = has_explicit || has_static || find_libkova_path(kova_bin).is_some();
    let force_subproc = env::var("TAUT_KOVA_SUBPROC").ok().as_deref() == Some("1");
    if force_subproc || (!has_inproc && kova_bin.is_some()) {
        KovaSplitExecMode::IsolatedSubproc
    } else if has_inproc && can_use_kbc_mem_reentrant_in_process(kova_bin) {
        KovaSplitExecMode::InProcReentrant
    } else if has_static {
        KovaSplitExecMode::InProcStaticLegacy
    } else {
        KovaSplitExecMode::InProcDynamicLegacy
    }
}

fn has_kova_compiler(kova_bin: Option<&Path>) -> bool {
    let has_static = env::var("KOVA_NO_FFI").ok().as_deref() != Some("1")
        && check_static_libkova_abi().is_some_and(|r| r.is_ok());
    has_static || find_libkova_path(kova_bin).is_some() || kova_bin.is_some()
}

/// Compiles (or hits persistent content-addressed cache for) the requested subset of Pure-Taut
/// runtime units (`[CoreAbi]`, `[CoreAbi, PalHost]`, or `[CoreAbi, SyncAbi, PalHost]`) natively
/// through Kova KIR -> KBC -> `.o`. Returns `Ok(None)` when Kova is not available on the host or
/// cannot compile a unit (allowing clean C11 fallback). Missing units compile in parallel when
/// `libkova` supports lock-free reentrant compilation (or isolated subprocesses) and
/// `TAUT_KOVA_JOBS` allows (`FPD-009`).
pub(crate) fn ensure_kova_pure_taut_rt_objs_for_units(
    units: &[KovaPureRtUnit],
) -> Result<Option<Vec<PathBuf>>, String> {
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
    let cache_dir = kova_rt_cache_dir();

    static INPROC_RT_OBJ_CACHE: OnceLock<Mutex<HashMap<(PathBuf, KovaPureRtUnit, String), PathBuf>>> =
        OnceLock::new();
    let mem_cache = INPROC_RT_OBJ_CACHE.get_or_init(|| Mutex::new(HashMap::new()));

    let mut slots: Vec<Option<PathBuf>> = vec![None; units.len()];
    let mut missing: Vec<(usize, KovaPureRtUnit, String, PathBuf)> = Vec::new();
    for (idx, &unit) in units.iter().enumerate() {
        let mem_key = (cache_dir.clone(), unit, format!("{}:{}", target.kova_name, kova_fp));
        if let Some(hit) = mem_cache
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .get(&mem_key)
            .cloned()
            && hit.is_file()
        {
            slots[idx] = Some(hit);
            continue;
        }
        let digest = unit_obj_cache_digest(unit, target.kova_name, &kova_fp);
        let cache_obj = obj_cache_path(unit, target.kova_name, &digest);
        if cache_obj.is_file() {
            taut_syntax::cache::touch_if_stale(&cache_obj);
            mem_cache
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .insert(mem_key, cache_obj.clone());
            slots[idx] = Some(cache_obj);
            continue;
        }
        missing.push((idx, unit, mem_key.2, cache_obj));
    }

    if !missing.is_empty() {
        let exec_mode = detect_rt_exec_mode(kova_bin.as_deref());
        let workers = if matches!(
            exec_mode,
            KovaSplitExecMode::InProcReentrant | KovaSplitExecMode::IsolatedSubproc
        ) {
            resolve_kova_split_workers(exec_mode, missing.len())
        } else {
            1
        };

        let compiled: Vec<(usize, KovaPureRtUnit, String, Result<PathBuf, String>)> = if workers <= 1
            || missing.len() <= 1
        {
            missing
                .into_iter()
                .map(|(idx, unit, key_tail, cache_obj)| {
                    let res = compile_unit_to_obj(unit, kova_bin.as_deref(), &target, &cache_obj);
                    (idx, unit, key_tail, res)
                })
                .collect()
        } else {
            let results: Mutex<Vec<(usize, KovaPureRtUnit, String, Result<PathBuf, String>)>> =
                Mutex::new(Vec::with_capacity(missing.len()));
            std::thread::scope(|s| {
                let target_ref = &target;
                let kova_bin_ref = kova_bin.as_deref();
                let res_ref = &results;
                for (idx, unit, key_tail, cache_obj) in missing {
                    let _ = std::thread::Builder::new()
                        .name(format!("taut-kova-rt-build-{}", unit.tag()))
                        .stack_size(16 * 1024 * 1024)
                        .spawn_scoped(s, move || {
                            let res = compile_unit_to_obj(unit, kova_bin_ref, target_ref, &cache_obj);
                            res_ref
                                .lock()
                                .unwrap_or_else(|e| e.into_inner())
                                .push((idx, unit, key_tail, res));
                        });
                }
            });
            results.into_inner().unwrap_or_else(|e| e.into_inner())
        };

        for (idx, unit, key_tail, res) in compiled {
            match res {
                Ok(path) => {
                    mem_cache
                        .lock()
                        .unwrap_or_else(|e| e.into_inner())
                        .insert((cache_dir.clone(), unit, key_tail), path.clone());
                    slots[idx] = Some(path);
                }
                Err(err) => {
                    if env::var("TAUT_KOVA_RT_STRICT").as_deref() == Ok("1") {
                        return Err(err);
                    }
                    // Clean fallback to C11 bridge when a host target lacks Kova runtime lowering parity.
                    return Ok(None);
                }
            }
        }
    }

    let mut objs = Vec::with_capacity(units.len());
    for slot in slots {
        match slot {
            Some(p) => objs.push(p),
            None => return Ok(None),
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
    let tmp_obj = match cache_obj.parent() {
        Some(parent) => {
            static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
            let n = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            parent.join(format!(
                "kova_rt_{}_tmp_{}_{}.o",
                unit.tag(),
                std::process::id(),
                n
            ))
        }
        None => unique_temp_path(&format!("kova_rt_{}", unit.tag()), "o"),
    };

    let exec_mode = detect_rt_exec_mode(kova_bin);
    let can_inproc_mem = matches!(
        exec_mode,
        KovaSplitExecMode::InProcReentrant
            | KovaSplitExecMode::InProcStaticLegacy
            | KovaSplitExecMode::InProcDynamicLegacy
    ) && (exec_mode == KovaSplitExecMode::InProcReentrant
        || can_use_kbc_mem_in_process(kova_bin));

    let compile_res: Result<(), String> = if can_inproc_mem {
        match encode_kir_text_to_kbc(&kir_text) {
            Ok(kbc_bytes) if kbc_bytes.len() <= MAX_KOVA_KBC_MEM_INPUT_BYTES => {
                drop(kir_text);
                let mem_res = if exec_mode == KovaSplitExecMode::InProcReentrant {
                    try_compile_kbc_mem_reentrant_in_process(
                        kova_bin,
                        &kbc_bytes,
                        target.kova_name,
                        KOVA_PURE_RT_OPT_LEVEL,
                        false,
                        None,
                    )
                } else {
                    try_compile_kbc_mem_in_process(
                        kova_bin,
                        &kbc_bytes,
                        target.kova_name,
                        KOVA_PURE_RT_OPT_LEVEL,
                        false,
                        None,
                    )
                };
                match mem_res {
                    Some(Ok(obj_bytes)) => {
                        drop(kbc_bytes);
                        fs::write(&tmp_obj, &obj_bytes).map_err(|e| {
                            format!("failed to write in-memory Kova RT `{}`: {e}", unit.tag())
                        })
                    }
                    Some(Err(err)) => Err(err),
                    None => {
                        let wp = unique_temp_path(&format!("kova_rt_{}", unit.tag()), "kbc");
                        fs::write(&wp, &kbc_bytes)
                            .map_err(|e| format!("failed to write temp KBC: {e}"))?;
                        drop(kbc_bytes);
                        let r = invoke_kova_compile_wire(
                            kova_bin,
                            &wp,
                            target,
                            KOVA_PURE_RT_OPT_LEVEL,
                            false,
                            None,
                            false,
                            false,
                            &tmp_obj,
                        );
                        let _ = fs::remove_file(&wp);
                        r
                    }
                }
            }
            _ => {
                let (wire_path, rm_wire) =
                    write_kir_or_kbc_wire_owned(kir_text, &format!("kova_rt_{}", unit.tag()), None)?;
                let r = invoke_kova_compile_wire(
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
                r
            }
        }
    } else {
        let (wire_path, rm_wire) =
            write_kir_or_kbc_wire_owned(kir_text, &format!("kova_rt_{}", unit.tag()), None)?;
        let r = invoke_kova_compile_wire(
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
        r
    };

    if let Err(e) = compile_res {
        let _ = fs::remove_file(&tmp_obj);
        return Err(format!("Kova compile failed for Pure-Taut RT `{}`: {e}", unit.tag()));
    }
    if fs::rename(&tmp_obj, cache_obj).is_ok() && cache_obj.is_file() {
        Ok(cache_obj.to_path_buf())
    } else if cache_obj.is_file() {
        let _ = fs::remove_file(&tmp_obj);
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
    let loaded = load_and_verify_pure_rt_unit(unit.tag(), target_str, unit.sources())?;

    let (ssa_mir, meta) =
        prepare_ssa_mir_and_meta_for_kova(&loaded.program, &loaded.report, Some(target_str))
            .map_err(|e| format!("prepare MIR for Kova RT `{}` failed: {e}", unit.tag()))?;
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
    let kir = emit_kir_from_mir(&ssa_mir, &kir_opts)
        .map_err(|e| format!("failed KIR emit for `{}`: {e}", unit.tag()))?;
    drop(loaded);
    sanitize_kova_pure_rt_kir(unit, &kir.kir_text)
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
            let renamed = replace_at_idents(trimmed, &rename_map);
            if let Some(sym) = extract_kir_decl_sym(&renamed) {
                extern_lines.push((sym.to_string(), renamed));
            }
            i += 1;
            continue;
        }
        if is_kir_data_line(trimmed) {
            let renamed = replace_at_idents(trimmed, &rename_map);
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
            let joined = replace_at_idents(&block.join("\n"), &rename_map);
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
    let kept_fns = compute_reachable_ir_syms(&by_sym, required_exports);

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
    let (kept_data, _refs_all) = compute_reachable_ir_globals(&kept_raw_blocks, &data_by_name);

    // DEF-124 strict isolation: prefix + `local` every non-export function and every data blob.
    let priv_prefix = format!("__taut_rt_priv_kova_{}__", tag);
    let priv_renames = build_def124_priv_renames(
        &priv_prefix,
        &required_set,
        &kept_raw_blocks,
        &data_lines,
        &kept_data,
    );

    let mut isolated_data: Vec<String> = Vec::new();
    for (dname, dline) in &data_lines {
        if kept_data.contains(dname) {
            let renamed = replace_at_idents(dline, &priv_renames);
            if renamed.starts_with("local ") {
                isolated_data.push(renamed);
            } else {
                isolated_data.push(format!("local {}", renamed));
            }
        }
    }

    let mut isolated_fns: Vec<String> = Vec::with_capacity(kept_raw_blocks.len());
    for (sym, body) in &kept_raw_blocks {
        let renamed = replace_at_idents(body, &priv_renames);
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
    collect_at_refs(&fns_text, &mut final_refs);
    for dl in &isolated_data {
        collect_at_refs(dl, &mut final_refs);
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
    fn m53e_macho_uuid_extractor_is_deterministic_and_fail_closed() {
        // Synthetic minimal Mach-O 64 header + LC_UUID (cmd=0x1b, cmdsize=24)
        let mut hdr = vec![0u8; 32 + 24];
        hdr[0..4].copy_from_slice(&0xfeed_facfu32.to_le_bytes());
        hdr[16..20].copy_from_slice(&1u32.to_le_bytes()); // ncmds = 1
        hdr[20..24].copy_from_slice(&24u32.to_le_bytes()); // sizeofcmds = 24
        hdr[32..36].copy_from_slice(&0x1bu32.to_le_bytes()); // LC_UUID
        hdr[36..40].copy_from_slice(&24u32.to_le_bytes());
        let uuid_a: [u8; 16] = [0x01, 0x23, 0x45, 0x67, 0x89, 0xab, 0xcd, 0xef, 0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0x80];
        hdr[40..56].copy_from_slice(&uuid_a);
        assert_eq!(
            extract_macho64_uuid(&hdr).as_deref(),
            Some("0123456789abcdef1020304050607080")
        );

        // Mutating 1 byte of UUID must produce a distinct fingerprint!
        let mut hdr_b = hdr.clone();
        hdr_b[55] ^= 0x01;
        assert_ne!(extract_macho64_uuid(&hdr), extract_macho64_uuid(&hdr_b));

        // Truncated or non-Mach-O headers fail closed to None (caller falls back to path:len:mtime).
        assert_eq!(extract_macho64_uuid(&hdr[..16]), None);
        assert_eq!(extract_macho64_uuid(b"NOT_A_MACHO_HEADER_AT_ALL_00000000000000"), None);
    }

    #[test]
    fn m53e_obj_cache_filename_uses_double_underscore_gc_bucket() {
        let p = obj_cache_path(
            KovaPureRtUnit::CoreAbi,
            "aarch64",
            "0123456789abcdef0123456789abcdef",
        );
        let name = p.file_name().unwrap().to_str().unwrap();
        assert!(
            name.starts_with("kova_rt_core_abi_aarch64__") && name.ends_with(".o"),
            "expected double-underscore GC bucket filename, got `{name}`"
        );
    }

    #[test]
    fn def180_const_wrapping_cast_emits_zero_trap_kova_kir() {
        let src = r#"
const NEG_TAG Int = wrapping { (0xFFF8000000000000u64).as!(Int) }
pub fn main() Int { NEG_TAG }
"#;
        let mut prog = taut_syntax::parse(src).expect("parse DEF-180");
        taut_syntax::expand_program(&mut prog).expect("expand DEF-180");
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
