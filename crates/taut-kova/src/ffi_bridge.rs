//! Zero-Subprocess In-Process `libkova` FFI Bridge (`KOVA_LIB` Override -> Static `libkova.a` -> `dlopen` -> CLI Fallback).
//!
//! Resolution priority:
//!   1. **Explicit `KOVA_LIB` override** (when set and non-empty; fail-closed if the path does not
//!      exist or fails to load/validate ABI, taking precedence over statically linked `libkova.a`
//!      so DDC/bootstrap/testing workflows can swap `libkova.{dylib,so}` without relinking `taut`).
//!   2. **Statically linked `libkova.a`** (`#[cfg(has_static_libkova)]`, built via
//!      `taut build libkova/libkova.taut --lib static --no-runtime` and linked directly against
//!      `taut`'s own `taut-rt` C11 runtime — single binary, zero `dlopen`, zero subprocess!).
//!   3. **In-process dynamic `dlopen`** of auto-discovered `libkova.{dylib,so}` (opt-out via `KOVA_NO_FFI=1`).
//!   4. **CLI fallback** to external `kova` binary (`driver.rs`).

use std::path::{Path, PathBuf};
use std::sync::OnceLock;

/// Minimum `kova_abi_version()` supported by this `taut-kova` FFI bridge.
pub const MIN_KOVA_ABI_VERSION: i64 = 700;

/// Minimum `kova_abi_version()` supporting zero-temp-file in-memory `.kbc` -> object
/// compilation (`kova_compile_kbc_mem` + `kova_free_buf`, Kova PR #9+).
pub const KOVA_ABI_MEM_API_VERSION: i64 = 710;

/// Returns `true` when `abi_version` advertises ABI 710+ in-memory `.kbc` compilation support.
pub fn supports_kbc_mem_api(abi_version: i64) -> bool {
    abi_version >= KOVA_ABI_MEM_API_VERSION
}

/// Maximum single in-memory `.kbc`/`.kir` buffer length accepted by `kova_compile_kbc_mem[_reentrant]`
/// (matches `libkova.taut`'s 256 MiB input guard).
pub(crate) const MAX_KOVA_KBC_MEM_INPUT_BYTES: usize = 268_435_456;

type FnCompileKbcMem = unsafe extern "C" fn(
    *const u8,
    i64,
    *const u8,
    i64,
    *mut *mut u8,
    *mut i64,
) -> i64;
type FnCompileKbcMemReentrant = unsafe extern "C" fn(
    *const u8,
    i64,
    *const u8,
    i64,
    *mut i64,
    *mut i64,
    *mut i64,
    *mut i64,
) -> i64;
type FnFreeBuf = unsafe extern "C" fn(*mut u8, i64);
type FnLastError = unsafe extern "C" fn() -> *const u8;

fn invoke_kbc_mem_api(
    compile_fn: FnCompileKbcMem,
    free_fn: FnFreeBuf,
    last_err_fn: Option<FnLastError>,
    kbc_bytes: &[u8],
    target_name: &str,
    opt_level: i64,
    debug: bool,
    cache_dir: Option<&Path>,
) -> Option<Result<Vec<u8>, String>> {
    // ABI 710 `kova_compile_kbc_mem` does not take DWARF or KMIR cache parameters;
    // return `None` so callers transparently fall back to `kova_compile_file_ex`.
    if kbc_bytes.is_empty()
        || kbc_bytes.len() > MAX_KOVA_KBC_MEM_INPUT_BYTES
        || target_name.is_empty()
        || debug
        || cache_dir.is_some()
    {
        return None;
    }
    let c_target = std::ffi::CString::new(target_name).ok()?;
    let mut out_ptr: *mut u8 = std::ptr::null_mut();
    let mut out_len: i64 = 0;
    let rc = unsafe {
        compile_fn(
            kbc_bytes.as_ptr(),
            kbc_bytes.len() as i64,
            c_target.as_ptr() as *const u8,
            opt_level,
            &mut out_ptr,
            &mut out_len,
        )
    };
    if rc == 0 && !out_ptr.is_null() && out_len > 0 {
        let out_vec = unsafe { std::slice::from_raw_parts(out_ptr, out_len as usize).to_vec() };
        unsafe { free_fn(out_ptr, out_len) };
        Some(Ok(out_vec))
    } else {
        if !out_ptr.is_null() {
            unsafe { free_fn(out_ptr, out_len.max(0)) };
        }
        let detail = last_err_fn
            .and_then(|f| {
                let p = unsafe { f() };
                if p.is_null() {
                    None
                } else {
                    let s = unsafe { std::ffi::CStr::from_ptr(p as *const std::ffi::c_char) }
                        .to_string_lossy()
                        .trim()
                        .to_string();
                    if s.is_empty() { None } else { Some(s) }
                }
            })
            .map(|s| format!(": {s}"))
            .unwrap_or_default();
        Some(Err(format!(
            "in-process `libkova::kova_compile_kbc_mem` failed with code {}{}",
            rc, detail
        )))
    }
}

/// Lock-free reentrant in-memory `.kbc`/`.kir` -> object compilation (`kova#38` / `FPD-009`).
///
/// Passes 4 distinct non-aliased stack slots (`out_ptr`, `out_len`, `err_ptr`, `err_len`),
/// touches ZERO module-level mutable globals, and unconditionally frees both output and error
/// buffers via `kova_free_buf` on every success and error path.
fn invoke_kbc_mem_reentrant_api(
    compile_fn: FnCompileKbcMemReentrant,
    free_fn: FnFreeBuf,
    kbc_bytes: &[u8],
    target_name: &str,
    opt_level: i64,
    debug: bool,
    cache_dir: Option<&Path>,
) -> Option<Result<Vec<u8>, String>> {
    if kbc_bytes.is_empty()
        || kbc_bytes.len() > MAX_KOVA_KBC_MEM_INPUT_BYTES
        || target_name.is_empty()
        || debug
        || cache_dir.is_some()
    {
        return None;
    }
    let c_target = std::ffi::CString::new(target_name).ok()?;
    let mut out_ptr_raw: i64 = 0;
    let mut out_len: i64 = 0;
    let mut err_ptr_raw: i64 = 0;
    let mut err_len: i64 = 0;
    let rc = unsafe {
        compile_fn(
            kbc_bytes.as_ptr(),
            kbc_bytes.len() as i64,
            c_target.as_ptr() as *const u8,
            opt_level,
            &mut out_ptr_raw,
            &mut out_len,
            &mut err_ptr_raw,
            &mut err_len,
        )
    };
    // Always extract and free any returned error buffer (even defensively on `rc == 0`) so no
    // heap error buffer can ever leak across repeated/concurrent invocations.
    let err_detail = if err_ptr_raw != 0 {
        let ep = err_ptr_raw as usize as *mut u8;
        let msg = if err_len > 0 {
            let slice = unsafe { std::slice::from_raw_parts(ep, err_len as usize) };
            String::from_utf8_lossy(slice).trim().to_string()
        } else {
            unsafe { std::ffi::CStr::from_ptr(ep as *const std::ffi::c_char) }
                .to_string_lossy()
                .trim()
                .to_string()
        };
        unsafe { free_fn(ep, err_len.max(0)) };
        if msg.is_empty() {
            String::new()
        } else {
            format!(": {msg}")
        }
    } else {
        String::new()
    };

    if rc == 0 && out_ptr_raw != 0 && out_len > 0 {
        let op = out_ptr_raw as usize as *mut u8;
        let out_vec = unsafe { std::slice::from_raw_parts(op, out_len as usize).to_vec() };
        unsafe { free_fn(op, out_len) };
        Some(Ok(out_vec))
    } else {
        if out_ptr_raw != 0 {
            let op = out_ptr_raw as usize as *mut u8;
            unsafe { free_fn(op, out_len.max(0)) };
        }
        Some(Err(format!(
            "in-process `libkova::kova_compile_kbc_mem_reentrant` failed with code {}{}",
            rc, err_detail
        )))
    }
}

/// Effective minimum ABI version (`>= MIN_KOVA_ABI_VERSION`).
/// Honors `TAUT_KOVA_MIN_ABI_VERSION` only when it raises the floor (fail-closed, useful for
/// testing ABI-mismatch fallback without rebuilding `libkova`).
pub fn effective_min_abi_version() -> i64 {
    std::env::var("TAUT_KOVA_MIN_ABI_VERSION")
        .ok()
        .and_then(|s| s.trim().parse::<i64>().ok())
        .map(|v| v.max(MIN_KOVA_ABI_VERSION))
        .unwrap_or(MIN_KOVA_ABI_VERSION)
}

/// Validate a reported `kova_abi_version()` against an explicit minimum required version.
pub fn validate_kova_abi_version_with_min(got: i64, min_required: i64) -> Result<i64, String> {
    if got >= min_required && got > 0 {
        Ok(got)
    } else {
        Err(format!(
            "ABI version {} is incompatible (expected >= {})",
            got, min_required
        ))
    }
}

/// Validate a reported `kova_abi_version()` against `effective_min_abi_version()`.
pub fn validate_kova_abi_version(got: i64) -> Result<i64, String> {
    validate_kova_abi_version_with_min(got, effective_min_abi_version())
}

fn warn_abi_mismatch_once(source: &str, err: &str) {
    static WARNED: OnceLock<()> = OnceLock::new();
    WARNED.get_or_init(|| {
        eprintln!(
            "warning: {} {}; falling back to CLI `kova`",
            source, err
        );
    });
}

/// Returns the raw `kova_abi_version()` reported by statically linked `libkova.a`, if linked.
pub fn static_libkova_abi_version() -> Option<i64> {
    #[cfg(has_static_libkova)]
    {
        Some(static_kova::abi_version())
    }
    #[cfg(not(has_static_libkova))]
    {
        None
    }
}

/// Checks statically linked `libkova.a`'s `kova_abi_version()` at runtime.
/// Returns `None` when not statically linked, `Some(Ok(ver))` on compatible ABI, or
/// `Some(Err(msg))` (emitting a one-time stderr warning) on mismatch so callers fall back cleanly.
pub fn check_static_libkova_abi() -> Option<Result<i64, String>> {
    let got = static_libkova_abi_version()?;
    match validate_kova_abi_version(got) {
        Ok(ver) => Some(Ok(ver)),
        Err(msg) => {
            warn_abi_mismatch_once("statically linked libkova", &msg);
            Some(Err(msg))
        }
    }
}

/// Returns `true` when `libkova.a` was statically linked directly into this binary.
pub fn is_static_libkova_linked() -> bool {
    cfg!(has_static_libkova)
}

/// Pure parser for an explicit `KOVA_LIB` env-var value (`DEF-162.3`).
pub(crate) fn resolve_kova_lib_override(raw: Option<&str>) -> Option<Result<PathBuf, String>> {
    let trimmed = raw?.trim();
    if trimmed.is_empty() {
        return None;
    }
    let p = PathBuf::from(trimmed);
    if p.is_file() {
        Some(Ok(p))
    } else {
        Some(Err(format!(
            "KOVA_LIB points to nonexistent or non-file path `{}`",
            p.display()
        )))
    }
}

/// Checks whether `KOVA_LIB` (or fallback `TAUT_KOVA_LIB` when `KOVA_LIB` is unset) is explicitly set.
///
/// - Returns `None` when unset or empty/whitespace-only (default fast-path).
/// - Returns `Some(Ok(path))` when pointing to an existing regular file.
/// - Returns `Some(Err(msg))` when set to a nonexistent/non-file path (fail-closed).
pub fn explicit_kova_lib_override() -> Option<Result<PathBuf, String>> {
    let raw = match std::env::var("KOVA_LIB") {
        Ok(v) => Some(v),
        Err(std::env::VarError::NotPresent) => std::env::var("TAUT_KOVA_LIB").ok(),
        Err(_) => None,
    };
    resolve_kova_lib_override(raw.as_deref())
}

/// Returns `true` if Kova can compile in-process (explicit `KOVA_LIB`, statically linked with
/// compatible ABI, or auto-discovered `dlopen`/`LoadLibraryA`) or via an installed `kova` CLI binary.
pub fn is_kova_available() -> bool {
    if std::env::var("KOVA_NO_FFI").ok().as_deref() != Some("1") {
        if let Some(ov) = explicit_kova_lib_override() {
            return (cfg!(unix) || cfg!(windows)) && ov.is_ok();
        }
        if check_static_libkova_abi().is_some_and(|r| r.is_ok()) {
            return true;
        }
    }
    if find_libkova_path(None).is_some() {
        return true;
    }
    super::driver::find_kova_binary().is_ok()
}

/// Map Kova target string to `libkova`'s stable C-ABI `target_id`.
pub fn kova_target_name_to_id(name: &str) -> Option<i64> {
    Some(match name {
        "aarch64" => 1,
        "riscv32" => 2,
        "xtensa" => 3,
        "wasm32" => 4,
        "x86_64-linux" => 5,
        "x86_64-windows" => 6,
        "aarch64-linux" => 7,
        "riscv64" => 9,
        _ => return None,
    })
}

/// Map Taut `--opt` string to `libkova`'s `opt_level` integer (`0`=-O0, `2`=-O2, `3`=-Oz, `4`=-O3).
pub fn kova_opt_level_to_id(opt_level: &str) -> i64 {
    match opt_level.trim() {
        "O0" | "-O0" => 0,
        "O3" | "-O3" => 4,
        "Oz" | "-Oz" | "Os" | "-Os" => 3,
        _ => 2,
    }
}

/// Discover dynamic `libkova.{dylib,so,dll}` (opt-out via `KOVA_NO_FFI=1`, explicit override via `KOVA_LIB`).
pub fn find_libkova_path(kova_bin: Option<&Path>) -> Option<PathBuf> {
    if std::env::var("KOVA_NO_FFI").ok().as_deref() == Some("1") {
        return None;
    }
    if let Some(ov) = explicit_kova_lib_override() {
        return ov.ok();
    }
    let lib_names: &[&str] = if cfg!(target_os = "macos") {
        &["libkova.dylib"]
    } else if cfg!(unix) {
        &["libkova.so"]
    } else if cfg!(windows) {
        &["libkova.dll", "kova.dll"]
    } else {
        return None;
    };
    if let Ok(exe) = std::env::current_exe() {
        if let Some(dir) = exe.parent() {
            for lib_name in lib_names {
                for cand in [dir.join("../lib").join(lib_name), dir.join(lib_name)] {
                    if cand.is_file() {
                        return Some(cand);
                    }
                }
            }
        }
    }
    if let Some(bin) = kova_bin {
        if let Some(bin_dir) = bin.parent() {
            for lib_name in lib_names {
                let sibling_lib = bin_dir.join("../lib").join(lib_name);
                if sibling_lib.is_file() {
                    return Some(sibling_lib);
                }
                let same_dir = bin_dir.join(lib_name);
                if same_dir.is_file() {
                    return Some(same_dir);
                }
            }
        }
    }
    if let Ok(home) = std::env::var("HOME") {
        for lib_name in lib_names {
            let local_lib = PathBuf::from(&home).join(".local/lib").join(lib_name);
            if local_lib.is_file() {
                return Some(local_lib);
            }
        }
    }
    #[cfg(windows)]
    if let Ok(profile) = std::env::var("USERPROFILE") {
        for lib_name in lib_names {
            let local_lib = PathBuf::from(&profile).join(".local").join("lib").join(lib_name);
            if local_lib.is_file() {
                return Some(local_lib);
            }
        }
    }
    None
}

#[cfg(has_static_libkova)]
mod static_kova {
    use std::ffi::CString;
    use std::path::Path;

    unsafe extern "C" {
        fn kova_abi_version() -> i64;
        fn kova_compile_file(
            in_path: *const u8,
            target_id: i64,
            opt_level: i64,
            out_path: *const u8,
        ) -> i64;
        fn kova_compile_file_ex(
            in_path: *const u8,
            target_id: i64,
            opt_level: i64,
            debug_flag: i64,
            cache_dir: *const u8,
            out_path: *const u8,
        ) -> i64;
        fn kova_build_exe_from_file(
            in_path: *const u8,
            target_id: i64,
            opt_level: i64,
            entry_cstr: *const u8,
            print_ret: i64,
            out_path: *const u8,
        ) -> i64;
        fn kova_jit_eval_0_i64(in_path: *const u8, fn_name: *const u8) -> i64;
    }

    #[cfg(has_static_libkova_abi710)]
    unsafe extern "C" {
        fn kova_compile_kbc_mem(
            kbc_ptr: *const u8,
            kbc_len: i64,
            target_cstr: *const u8,
            opt_level: i64,
            out_ptr_slot: *mut *mut u8,
            out_len_slot: *mut i64,
        ) -> i64;
        fn kova_free_buf(ptr: *mut u8, len: i64);
    }

    #[cfg(has_static_libkova_reentrant)]
    unsafe extern "C" {
        fn kova_compile_kbc_mem_reentrant(
            kbc_ptr: *const u8,
            kbc_len: i64,
            target_cstr: *const u8,
            opt_level: i64,
            out_ptr_slot: *mut i64,
            out_len_slot: *mut i64,
            out_err_ptr_slot: *mut i64,
            out_err_len_slot: *mut i64,
        ) -> i64;
    }

    #[cfg(all(has_static_libkova_reentrant, not(has_static_libkova_abi710)))]
    unsafe extern "C" {
        fn kova_free_buf(ptr: *mut u8, len: i64);
    }

    #[inline(never)]
    fn keep_taut_rt_linked() {
        // Ensure Cargo retains `taut-rt` symbols required by `--no-runtime` `libkova.a`.
        let _ = taut_rt::perceus::taut_rt_assert_fail as *const () as usize;
        let _ = taut_rt::perceus::taut_rt_overflow_trap as *const () as usize;
        let _ = taut_rt::perceus::taut_trace_pop as *const () as usize;
    }

    pub fn abi_version() -> i64 {
        keep_taut_rt_linked();
        unsafe { kova_abi_version() }
    }

    pub fn compile_file_ex(
        in_path: &Path,
        target_id: i64,
        opt_level: i64,
        debug: bool,
        cache_dir: Option<&Path>,
        out_path: &Path,
    ) -> Option<Result<usize, String>> {
        keep_taut_rt_linked();
        let c_in = CString::new(in_path.to_str()?).ok()?;
        let c_out = CString::new(out_path.to_str()?).ok()?;
        let rc = if !debug && cache_dir.is_none() {
            unsafe {
                kova_compile_file(
                    c_in.as_ptr() as *const u8,
                    target_id,
                    opt_level,
                    c_out.as_ptr() as *const u8,
                )
            }
        } else {
            let c_cache = CString::new(cache_dir.and_then(|p| p.to_str()).unwrap_or("")).ok()?;
            unsafe {
                kova_compile_file_ex(
                    c_in.as_ptr() as *const u8,
                    target_id,
                    opt_level,
                    if debug { 1 } else { 0 },
                    c_cache.as_ptr() as *const u8,
                    c_out.as_ptr() as *const u8,
                )
            }
        };
        if rc > 0 {
            Some(Ok(rc as usize))
        } else {
            Some(Err(format!(
                "static `libkova::kova_compile_file` failed with code {}",
                rc
            )))
        }
    }

    pub fn build_exe_from_file(
        in_path: &Path,
        target_id: i64,
        opt_level: i64,
        entry_fn: &str,
        print_ret: bool,
        out_path: &Path,
    ) -> Option<Result<usize, String>> {
        keep_taut_rt_linked();
        let c_in = CString::new(in_path.to_str()?).ok()?;
        let c_entry = CString::new(entry_fn).ok()?;
        let c_out = CString::new(out_path.to_str()?).ok()?;
        let rc = unsafe {
            kova_build_exe_from_file(
                c_in.as_ptr() as *const u8,
                target_id,
                opt_level,
                c_entry.as_ptr() as *const u8,
                if print_ret { 1 } else { 0 },
                c_out.as_ptr() as *const u8,
            )
        };
        if rc > 0 {
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                if let Ok(meta) = std::fs::metadata(out_path) {
                    let mut perms = meta.permissions();
                    perms.set_mode(0o755);
                    let _ = std::fs::set_permissions(out_path, perms);
                }
            }
            Some(Ok(rc as usize))
        } else {
            Some(Err(format!(
                "static `libkova::kova_build_exe_from_file` failed with code {}",
                rc
            )))
        }
    }

    pub fn jit_eval_0(in_path: &Path, fn_name: &str) -> Option<Result<i64, String>> {
        keep_taut_rt_linked();
        let c_in = CString::new(in_path.to_str()?).ok()?;
        let c_fn = CString::new(fn_name).ok()?;
        let v = unsafe { kova_jit_eval_0_i64(c_in.as_ptr() as *const u8, c_fn.as_ptr() as *const u8) };
        if v == -9223372036854775807 {
            Some(Err(format!("static `libkova::kova_jit_eval_0_i64` failed for `{}`", fn_name)))
        } else {
            Some(Ok(v))
        }
    }

    pub fn supports_kbc_mem_reentrant() -> bool {
        if !super::supports_kbc_mem_api(abi_version()) {
            return false;
        }
        #[cfg(has_static_libkova_reentrant)]
        {
            true
        }
        #[cfg(not(has_static_libkova_reentrant))]
        {
            false
        }
    }

    pub fn try_compile_kbc_mem_reentrant(
        kbc_bytes: &[u8],
        target_name: &str,
        opt_level: i64,
        debug: bool,
        cache_dir: Option<&Path>,
    ) -> Option<Result<Vec<u8>, String>> {
        if debug || cache_dir.is_some() || !super::supports_kbc_mem_api(abi_version()) {
            return None;
        }
        #[cfg(has_static_libkova_reentrant)]
        {
            keep_taut_rt_linked();
            super::invoke_kbc_mem_reentrant_api(
                kova_compile_kbc_mem_reentrant,
                kova_free_buf,
                kbc_bytes,
                target_name,
                opt_level,
                debug,
                cache_dir,
            )
        }
        #[cfg(not(has_static_libkova_reentrant))]
        {
            let _ = (kbc_bytes, target_name, opt_level, debug, cache_dir);
            None
        }
    }

    pub fn try_compile_kbc_mem(
        kbc_bytes: &[u8],
        target_name: &str,
        opt_level: i64,
        debug: bool,
        cache_dir: Option<&Path>,
    ) -> Option<Result<Vec<u8>, String>> {
        if debug || cache_dir.is_some() || !super::supports_kbc_mem_api(abi_version()) {
            return None;
        }
        if let Some(res) =
            try_compile_kbc_mem_reentrant(kbc_bytes, target_name, opt_level, debug, cache_dir)
        {
            return Some(res);
        }
        #[cfg(has_static_libkova_abi710)]
        {
            keep_taut_rt_linked();
            return super::invoke_kbc_mem_api(
                kova_compile_kbc_mem,
                kova_free_buf,
                None,
                kbc_bytes,
                target_name,
                opt_level,
                debug,
                cache_dir,
            );
        }
        #[cfg(all(not(has_static_libkova_abi710), unix))]
        {
            use std::ffi::{CStr, c_char, c_void};
            use std::sync::OnceLock;
            unsafe extern "C" {
                fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
            }
            const RTLD_DEFAULT: *mut c_void = if cfg!(target_os = "macos") {
                -2isize as *mut c_void
            } else {
                std::ptr::null_mut()
            };
            static MEM_API: OnceLock<
                Option<(
                    super::FnCompileKbcMem,
                    super::FnFreeBuf,
                    Option<super::FnLastError>,
                )>,
            > = OnceLock::new();
            let (compile_fn, free_fn, last_err_fn) = (*MEM_API.get_or_init(|| {
                let c_sym = CStr::from_bytes_with_nul(b"kova_compile_kbc_mem\0").ok()?;
                let f_sym = CStr::from_bytes_with_nul(b"kova_free_buf\0").ok()?;
                let e_sym = CStr::from_bytes_with_nul(b"kova_last_error\0").ok()?;
                let c_ptr = unsafe { dlsym(RTLD_DEFAULT, c_sym.as_ptr()) };
                let f_ptr = unsafe { dlsym(RTLD_DEFAULT, f_sym.as_ptr()) };
                let e_ptr = unsafe { dlsym(RTLD_DEFAULT, e_sym.as_ptr()) };
                if c_ptr.is_null() || f_ptr.is_null() {
                    return None;
                }
                let err_fn = if e_ptr.is_null() {
                    None
                } else {
                    Some(unsafe { std::mem::transmute::<*mut c_void, super::FnLastError>(e_ptr) })
                };
                Some((
                    unsafe { std::mem::transmute::<*mut c_void, super::FnCompileKbcMem>(c_ptr) },
                    unsafe { std::mem::transmute::<*mut c_void, super::FnFreeBuf>(f_ptr) },
                    err_fn,
                ))
            }))?;
            keep_taut_rt_linked();
            super::invoke_kbc_mem_api(
                compile_fn,
                free_fn,
                last_err_fn,
                kbc_bytes,
                target_name,
                opt_level,
                debug,
                cache_dir,
            )
        }
        #[cfg(all(not(has_static_libkova_abi710), not(unix)))]
        {
            let _ = (kbc_bytes, target_name, opt_level, debug, cache_dir);
            None
        }
    }
}

#[cfg(any(unix, windows))]
mod dyn_dl {
    use std::ffi::{CStr, CString, c_char, c_void};
    use std::path::Path;
    use std::sync::OnceLock;

    #[cfg(unix)]
    unsafe fn open_library(cpath: &CStr) -> *mut c_void {
        const RTLD_NOW: std::ffi::c_int = 2;
        const RTLD_LOCAL: std::ffi::c_int = if cfg!(target_os = "macos") { 4 } else { 0 };
        unsafe extern "C" {
            fn dlopen(filename: *const c_char, flags: std::ffi::c_int) -> *mut c_void;
        }
        unsafe { dlopen(cpath.as_ptr(), RTLD_NOW | RTLD_LOCAL) }
    }

    #[cfg(unix)]
    unsafe fn lookup_symbol(handle: *mut c_void, sym: &CStr) -> *mut c_void {
        unsafe extern "C" {
            fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
        }
        unsafe { dlsym(handle, sym.as_ptr()) }
    }

    #[cfg(windows)]
    unsafe fn open_library(cpath: &CStr) -> *mut c_void {
        #[link(name = "kernel32")]
        unsafe extern "system" {
            fn LoadLibraryA(lp_lib_file_name: *const c_char) -> *mut c_void;
        }
        unsafe { LoadLibraryA(cpath.as_ptr()) }
    }

    #[cfg(windows)]
    unsafe fn lookup_symbol(handle: *mut c_void, sym: &CStr) -> *mut c_void {
        #[link(name = "kernel32")]
        unsafe extern "system" {
            fn GetProcAddress(h_module: *mut c_void, lp_proc_name: *const c_char) -> *const c_void;
        }
        unsafe { GetProcAddress(handle, sym.as_ptr()) as *mut c_void }
    }

    type FnAbiVersion = unsafe extern "C" fn() -> i64;
    type FnCompileFile = unsafe extern "C" fn(*const u8, i64, i64, *const u8) -> i64;
    type FnCompileFileEx =
        unsafe extern "C" fn(*const u8, i64, i64, i64, *const u8, *const u8) -> i64;
    type FnBuildExeFromFile =
        unsafe extern "C" fn(*const u8, i64, i64, *const u8, i64, *const u8) -> i64;
    type FnJitEval0 = unsafe extern "C" fn(*const u8, *const u8) -> i64;

    struct LoadedLibKova {
        abi_version: i64,
        compile_file: FnCompileFile,
        compile_file_ex: Option<FnCompileFileEx>,
        compile_kbc_mem: Option<(
            super::FnCompileKbcMem,
            super::FnFreeBuf,
            Option<super::FnLastError>,
        )>,
        compile_kbc_mem_reentrant: Option<(super::FnCompileKbcMemReentrant, super::FnFreeBuf)>,
        build_exe_from_file: Option<FnBuildExeFromFile>,
        jit_eval_0: Option<FnJitEval0>,
    }

    // Raw function pointers are immutable process-lifetime code addresses.
    unsafe impl Send for LoadedLibKova {}
    unsafe impl Sync for LoadedLibKova {}

    static LIBKOVA_CACHE: OnceLock<
        std::sync::Mutex<std::collections::BTreeMap<std::path::PathBuf, Option<&'static LoadedLibKova>>>,
    > = OnceLock::new();

    fn load_once(lib_path: &Path) -> Option<&'static LoadedLibKova> {
        let key = std::fs::canonicalize(lib_path).unwrap_or_else(|_| lib_path.to_path_buf());
        let cache = LIBKOVA_CACHE.get_or_init(|| {
            std::sync::Mutex::new(std::collections::BTreeMap::new())
        });
        if let Ok(guard) = cache.lock()
            && let Some(&cached) = guard.get(&key)
        {
            return cached;
        }
        let loaded: Option<&'static LoadedLibKova> = (|| {
                let cpath = CString::new(lib_path.to_str()?).ok()?;
                let handle = unsafe { open_library(&cpath) };
                if handle.is_null() {
                    return None;
                }
                let abi_sym = CStr::from_bytes_with_nul(b"kova_abi_version\0").ok()?;
                let abi_ptr = unsafe { lookup_symbol(handle, abi_sym) };
                if abi_ptr.is_null() {
                    return None;
                }
                let abi_fn: FnAbiVersion = unsafe { std::mem::transmute(abi_ptr) };
                let got_abi = unsafe { abi_fn() };
                if let Err(msg) = super::validate_kova_abi_version(got_abi) {
                    super::warn_abi_mismatch_once(&lib_path.display().to_string(), &msg);
                    return None;
                }
                let comp_sym = CStr::from_bytes_with_nul(b"kova_compile_file\0").ok()?;
                let comp_ptr = unsafe { lookup_symbol(handle, comp_sym) };
                if comp_ptr.is_null() {
                    return None;
                }
                let compile_file: FnCompileFile = unsafe { std::mem::transmute(comp_ptr) };

                let ex_sym = CStr::from_bytes_with_nul(b"kova_compile_file_ex\0").ok()?;
                let ex_ptr = unsafe { lookup_symbol(handle, ex_sym) };
                let compile_file_ex = if ex_ptr.is_null() {
                    None
                } else {
                    Some(unsafe { std::mem::transmute::<*mut c_void, FnCompileFileEx>(ex_ptr) })
                };

                let exe_sym = CStr::from_bytes_with_nul(b"kova_build_exe_from_file\0").ok()?;
                let exe_ptr = unsafe { lookup_symbol(handle, exe_sym) };
                let build_exe_from_file = if exe_ptr.is_null() {
                    None
                } else {
                    Some(unsafe { std::mem::transmute::<*mut c_void, FnBuildExeFromFile>(exe_ptr) })
                };

                let jit0_sym = CStr::from_bytes_with_nul(b"kova_jit_eval_0_i64\0").ok()?;
                let jit0_ptr = unsafe { lookup_symbol(handle, jit0_sym) };
                let jit_eval_0 = if jit0_ptr.is_null() {
                    None
                } else {
                    Some(unsafe { std::mem::transmute::<*mut c_void, FnJitEval0>(jit0_ptr) })
                };

                let (compile_kbc_mem, compile_kbc_mem_reentrant) = if super::supports_kbc_mem_api(got_abi) {
                    let mem_sym = CStr::from_bytes_with_nul(b"kova_compile_kbc_mem\0").ok()?;
                    let re_sym = CStr::from_bytes_with_nul(b"kova_compile_kbc_mem_reentrant\0").ok()?;
                    let free_sym = CStr::from_bytes_with_nul(b"kova_free_buf\0").ok()?;
                    let err_sym = CStr::from_bytes_with_nul(b"kova_last_error\0").ok()?;
                    let mem_ptr = unsafe { lookup_symbol(handle, mem_sym) };
                    let re_ptr = unsafe { lookup_symbol(handle, re_sym) };
                    let free_ptr = unsafe { lookup_symbol(handle, free_sym) };
                    let err_ptr = unsafe { lookup_symbol(handle, err_sym) };
                    let free_fn = if free_ptr.is_null() {
                        None
                    } else {
                        Some(unsafe {
                            std::mem::transmute::<*mut c_void, super::FnFreeBuf>(free_ptr)
                        })
                    };
                    let legacy_mem = match (mem_ptr.is_null(), free_fn) {
                        (false, Some(ff)) => {
                            let err_fn = if err_ptr.is_null() {
                                None
                            } else {
                                Some(unsafe {
                                    std::mem::transmute::<*mut c_void, super::FnLastError>(err_ptr)
                                })
                            };
                            Some((
                                unsafe {
                                    std::mem::transmute::<*mut c_void, super::FnCompileKbcMem>(mem_ptr)
                                },
                                ff,
                                err_fn,
                            ))
                        }
                        _ => None,
                    };
                    let reentrant_mem = match (re_ptr.is_null(), free_fn) {
                        (false, Some(ff)) => Some((
                            unsafe {
                                std::mem::transmute::<*mut c_void, super::FnCompileKbcMemReentrant>(
                                    re_ptr,
                                )
                            },
                            ff,
                        )),
                        _ => None,
                    };
                    (legacy_mem, reentrant_mem)
                } else {
                    (None, None)
                };

                Some(Box::leak(Box::new(LoadedLibKova {
                    abi_version: got_abi,
                    compile_file,
                    compile_file_ex,
                    compile_kbc_mem,
                    compile_kbc_mem_reentrant,
                    build_exe_from_file,
                    jit_eval_0,
                })) as &'static LoadedLibKova)
        })();
        if let Ok(mut guard) = cache.lock() {
            guard.insert(key, loaded);
        }
        loaded
    }

    pub fn try_compile_file_ex(
        lib_path: &Path,
        in_path: &Path,
        target_id: i64,
        opt_level: i64,
        debug: bool,
        cache_dir: Option<&Path>,
        out_path: &Path,
    ) -> Option<Result<usize, String>> {
        let lib = load_once(lib_path)?;
        let c_in = CString::new(in_path.to_str()?).ok()?;
        let c_out = CString::new(out_path.to_str()?).ok()?;
        let rc = if !debug && cache_dir.is_none() {
            unsafe {
                (lib.compile_file)(
                    c_in.as_ptr() as *const u8,
                    target_id,
                    opt_level,
                    c_out.as_ptr() as *const u8,
                )
            }
        } else if let Some(ex_fn) = lib.compile_file_ex {
            let c_cache = CString::new(cache_dir.and_then(|p| p.to_str()).unwrap_or("")).ok()?;
            unsafe {
                ex_fn(
                    c_in.as_ptr() as *const u8,
                    target_id,
                    opt_level,
                    if debug { 1 } else { 0 },
                    c_cache.as_ptr() as *const u8,
                    c_out.as_ptr() as *const u8,
                )
            }
        } else {
            return None;
        };
        if rc > 0 {
            Some(Ok(rc as usize))
        } else {
            Some(Err(format!(
                "in-process `libkova::kova_compile_file` failed with code {}",
                rc
            )))
        }
    }

    pub fn try_build_exe_from_file(
        lib_path: &Path,
        in_path: &Path,
        target_id: i64,
        opt_level: i64,
        entry_fn: &str,
        print_ret: bool,
        out_path: &Path,
    ) -> Option<Result<usize, String>> {
        let lib = load_once(lib_path)?;
        let exe_fn = lib.build_exe_from_file?;
        let c_in = CString::new(in_path.to_str()?).ok()?;
        let c_entry = CString::new(entry_fn).ok()?;
        let c_out = CString::new(out_path.to_str()?).ok()?;
        let rc = unsafe {
            exe_fn(
                c_in.as_ptr() as *const u8,
                target_id,
                opt_level,
                c_entry.as_ptr() as *const u8,
                if print_ret { 1 } else { 0 },
                c_out.as_ptr() as *const u8,
            )
        };
        if rc > 0 {
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                if let Ok(meta) = std::fs::metadata(out_path) {
                    let mut perms = meta.permissions();
                    perms.set_mode(0o755);
                    let _ = std::fs::set_permissions(out_path, perms);
                }
            }
            Some(Ok(rc as usize))
        } else {
            Some(Err(format!(
                "in-process `libkova::kova_build_exe_from_file` failed with code {}",
                rc
            )))
        }
    }

    pub fn try_compile_kbc_mem_reentrant(
        lib_path: &Path,
        kbc_bytes: &[u8],
        target_name: &str,
        opt_level: i64,
        debug: bool,
        cache_dir: Option<&Path>,
    ) -> Option<Result<Vec<u8>, String>> {
        if debug || cache_dir.is_some() {
            return None;
        }
        let lib = load_once(lib_path)?;
        if !super::supports_kbc_mem_api(lib.abi_version) {
            return None;
        }
        let (compile_fn, free_fn) = lib.compile_kbc_mem_reentrant?;
        super::invoke_kbc_mem_reentrant_api(
            compile_fn,
            free_fn,
            kbc_bytes,
            target_name,
            opt_level,
            debug,
            cache_dir,
        )
    }

    pub fn try_compile_kbc_mem(
        lib_path: &Path,
        kbc_bytes: &[u8],
        target_name: &str,
        opt_level: i64,
        debug: bool,
        cache_dir: Option<&Path>,
    ) -> Option<Result<Vec<u8>, String>> {
        if debug || cache_dir.is_some() {
            return None;
        }
        let lib = load_once(lib_path)?;
        if !super::supports_kbc_mem_api(lib.abi_version) {
            return None;
        }
        if let Some((re_fn, free_fn)) = lib.compile_kbc_mem_reentrant {
            return super::invoke_kbc_mem_reentrant_api(
                re_fn,
                free_fn,
                kbc_bytes,
                target_name,
                opt_level,
                debug,
                cache_dir,
            );
        }
        let (compile_fn, free_fn, last_err_fn) = lib.compile_kbc_mem?;
        super::invoke_kbc_mem_api(
            compile_fn,
            free_fn,
            last_err_fn,
            kbc_bytes,
            target_name,
            opt_level,
            debug,
            cache_dir,
        )
    }

    pub fn supports_kbc_mem(lib_path: &Path) -> bool {
        load_once(lib_path).is_some_and(|lib| {
            super::supports_kbc_mem_api(lib.abi_version)
                && (lib.compile_kbc_mem_reentrant.is_some() || lib.compile_kbc_mem.is_some())
        })
    }

    pub fn supports_kbc_mem_reentrant(lib_path: &Path) -> bool {
        load_once(lib_path).is_some_and(|lib| {
            super::supports_kbc_mem_api(lib.abi_version) && lib.compile_kbc_mem_reentrant.is_some()
        })
    }

    pub fn try_jit_eval_0(
        lib_path: &Path,
        in_path: &Path,
        fn_name: &str,
    ) -> Option<Result<i64, String>> {
        let lib = load_once(lib_path)?;
        let jit0 = lib.jit_eval_0?;
        let c_in = CString::new(in_path.to_str()?).ok()?;
        let c_fn = CString::new(fn_name).ok()?;
        let v = unsafe { jit0(c_in.as_ptr() as *const u8, c_fn.as_ptr() as *const u8) };
        if v == -9223372036854775807 {
            Some(Err(format!("in-process `libkova::kova_jit_eval_0_i64` failed for `{}`", fn_name)))
        } else {
            Some(Ok(v))
        }
    }
}

/// Attempt zero-subprocess in-process compilation via statically linked or `dlopen`'d `libkova`.
pub fn try_compile_file_in_process(
    kova_bin: Option<&Path>,
    in_path: &Path,
    target_name: &str,
    opt_level: &str,
    out_path: &Path,
) -> Option<Result<usize, String>> {
    try_compile_file_ex_in_process(kova_bin, in_path, target_name, opt_level, false, None, out_path)
}

/// Extended in-process compilation supporting `-g` DWARF and persistent `KMIR` v1 `--cache-dir`.
pub fn try_compile_file_ex_in_process(
    kova_bin: Option<&Path>,
    in_path: &Path,
    target_name: &str,
    opt_level: &str,
    debug: bool,
    cache_dir: Option<&Path>,
    out_path: &Path,
) -> Option<Result<usize, String>> {
    if std::env::var("KOVA_NO_FFI").ok().as_deref() == Some("1") {
        return None;
    }
    try_compile_file_ex_with_override(
        explicit_kova_lib_override(),
        kova_bin,
        in_path,
        target_name,
        opt_level,
        debug,
        cache_dir,
        out_path,
    )
}

#[allow(clippy::too_many_arguments)]
fn try_compile_file_ex_with_override(
    explicit_override: Option<Result<PathBuf, String>>,
    kova_bin: Option<&Path>,
    in_path: &Path,
    target_name: &str,
    opt_level: &str,
    debug: bool,
    cache_dir: Option<&Path>,
    out_path: &Path,
) -> Option<Result<usize, String>> {
    let tid = kova_target_name_to_id(target_name)?;
    let opt_id = kova_opt_level_to_id(opt_level);
    // DEF-162.3: Explicit `KOVA_LIB` override ALWAYS takes precedence over statically linked
    // `libkova.a` and fails closed if missing or unloadable.
    if let Some(ov) = explicit_override {
        let lib_path = match ov {
            Ok(p) => p,
            Err(e) => return Some(Err(e)),
        };
        #[cfg(any(unix, windows))]
        {
            return Some(
                dyn_dl::try_compile_file_ex(
                    &lib_path, in_path, tid, opt_id, debug, cache_dir, out_path,
                )
                .unwrap_or_else(|| {
                    Err(format!(
                        "explicit KOVA_LIB `{}` failed to load or lacked required ABI symbols",
                        lib_path.display()
                    ))
                }),
            );
        }
        #[cfg(not(any(unix, windows)))]
        {
            return Some(Err(format!(
                "explicit KOVA_LIB `{}` is unsupported on this target",
                lib_path.display()
            )));
        }
    }
    #[cfg(has_static_libkova)]
    {
        if check_static_libkova_abi().is_some_and(|r| r.is_ok()) {
            return static_kova::compile_file_ex(in_path, tid, opt_id, debug, cache_dir, out_path);
        }
    }
    #[cfg(any(unix, windows))]
    {
        let lib_path = find_libkova_path(kova_bin)?;
        dyn_dl::try_compile_file_ex(&lib_path, in_path, tid, opt_id, debug, cache_dir, out_path)
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = (kova_bin, in_path, tid, opt_id, debug, cache_dir, out_path);
        None
    }
}

/// Returns `true` when the active in-process `libkova` is available with ABI 710+ `kova_compile_kbc_mem`.
pub fn can_use_kbc_mem_in_process(kova_bin: Option<&Path>) -> bool {
    if std::env::var("KOVA_NO_FFI").ok().as_deref() == Some("1") {
        return false;
    }
    if let Some(ov) = explicit_kova_lib_override() {
        let Ok(lib_path) = ov else {
            return false;
        };
        #[cfg(any(unix, windows))]
        {
            return dyn_dl::supports_kbc_mem(&lib_path);
        }
        #[cfg(not(any(unix, windows)))]
        {
            let _ = lib_path;
            return false;
        }
    }
    #[cfg(has_static_libkova)]
    {
        if check_static_libkova_abi().is_some_and(|r| r.is_ok()) {
            return check_static_libkova_abi().is_some_and(|r| r.is_ok_and(supports_kbc_mem_api))
                && cfg!(has_static_libkova_abi710);
        }
    }
    #[cfg(any(unix, windows))]
    {
        if let Some(lib_path) = find_libkova_path(kova_bin) {
            return dyn_dl::supports_kbc_mem(&lib_path);
        }
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = kova_bin;
    }
    false
}

/// Returns `true` ONLY when the active in-process `libkova` (explicit `KOVA_LIB`, static `libkova.a`,
/// or auto-discovered `libkova.{dylib,so,dll}`) exports the lock-free zero-mutable-global
/// `kova_compile_kbc_mem_reentrant` + `kova_free_buf` entry points (`kova#38` / `FPD-009`).
///
/// Fail-closed: returns `false` on older `libkova` binaries, missing symbols, `KOVA_NO_FFI=1`, or
/// invalid `KOVA_LIB` overrides so callers MUST stay serialized (`jobs = 1`).
pub fn can_use_kbc_mem_reentrant_in_process(kova_bin: Option<&Path>) -> bool {
    if std::env::var("KOVA_NO_FFI").ok().as_deref() == Some("1") {
        return false;
    }
    if let Some(ov) = explicit_kova_lib_override() {
        let Ok(lib_path) = ov else {
            return false;
        };
        #[cfg(any(unix, windows))]
        {
            return dyn_dl::supports_kbc_mem_reentrant(&lib_path);
        }
        #[cfg(not(any(unix, windows)))]
        {
            let _ = lib_path;
            return false;
        }
    }
    #[cfg(has_static_libkova)]
    {
        if check_static_libkova_abi().is_some_and(|r| r.is_ok()) {
            return static_kova::supports_kbc_mem_reentrant();
        }
    }
    #[cfg(any(unix, windows))]
    {
        if let Some(lib_path) = find_libkova_path(kova_bin) {
            return dyn_dl::supports_kbc_mem_reentrant(&lib_path);
        }
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = kova_bin;
    }
    false
}

/// Lock-free reentrant in-memory `.kbc`/`.kir` -> object compilation (`kova_compile_kbc_mem_reentrant`).
///
/// Safe to invoke concurrently from multiple OS threads without locking. Returns `None` cleanly
/// if the active `libkova` does not export `kova_compile_kbc_mem_reentrant`, if `debug` or
/// `cache_dir` is requested, or if `kbc_bytes` exceeds `MAX_KOVA_KBC_MEM_INPUT_BYTES`.
pub fn try_compile_kbc_mem_reentrant_in_process(
    kova_bin: Option<&Path>,
    kbc_bytes: &[u8],
    target_name: &str,
    opt_level: &str,
    debug: bool,
    cache_dir: Option<&Path>,
) -> Option<Result<Vec<u8>, String>> {
    if std::env::var("KOVA_NO_FFI").ok().as_deref() == Some("1")
        || debug
        || cache_dir.is_some()
        || target_name.is_empty()
    {
        return None;
    }
    let _ = kova_target_name_to_id(target_name)?;
    let opt_id = kova_opt_level_to_id(opt_level);
    if let Some(ov) = explicit_kova_lib_override() {
        let lib_path = match ov {
            Ok(p) => p,
            Err(e) => return Some(Err(e)),
        };
        #[cfg(any(unix, windows))]
        {
            return dyn_dl::try_compile_kbc_mem_reentrant(
                &lib_path, kbc_bytes, target_name, opt_id, debug, cache_dir,
            );
        }
        #[cfg(not(any(unix, windows)))]
        {
            return Some(Err(format!(
                "explicit KOVA_LIB `{}` is unsupported on this target",
                lib_path.display()
            )));
        }
    }
    #[cfg(has_static_libkova)]
    {
        if check_static_libkova_abi().is_some_and(|r| r.is_ok()) {
            return static_kova::try_compile_kbc_mem_reentrant(
                kbc_bytes,
                target_name,
                opt_id,
                debug,
                cache_dir,
            );
        }
    }
    #[cfg(any(unix, windows))]
    {
        let lib_path = find_libkova_path(kova_bin)?;
        dyn_dl::try_compile_kbc_mem_reentrant(
            &lib_path,
            kbc_bytes,
            target_name,
            opt_id,
            debug,
            cache_dir,
        )
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = (kova_bin, kbc_bytes, target_name, opt_id, debug, cache_dir);
        None
    }
}

/// Forward-compatible ABI 710+ zero-temp-file in-memory `.kbc` -> object compilation hook.
/// Prefers `kova_compile_kbc_mem_reentrant` when exported, falling back to `kova_compile_kbc_mem`
/// + `kova_free_buf` ONLY when `kova_abi_version() >= 710` and `!debug && cache_dir.is_none()`;
/// returns `None` cleanly otherwise so callers fall back transparently to `kova_compile_file[_ex]`.
pub fn try_compile_kbc_mem_in_process(
    kova_bin: Option<&Path>,
    kbc_bytes: &[u8],
    target_name: &str,
    opt_level: &str,
    debug: bool,
    cache_dir: Option<&Path>,
) -> Option<Result<Vec<u8>, String>> {
    if std::env::var("KOVA_NO_FFI").ok().as_deref() == Some("1")
        || debug
        || cache_dir.is_some()
        || target_name.is_empty()
    {
        return None;
    }
    let _ = kova_target_name_to_id(target_name)?;
    let opt_id = kova_opt_level_to_id(opt_level);
    if let Some(ov) = explicit_kova_lib_override() {
        let lib_path = match ov {
            Ok(p) => p,
            Err(e) => return Some(Err(e)),
        };
        #[cfg(any(unix, windows))]
        {
            return dyn_dl::try_compile_kbc_mem(
                &lib_path, kbc_bytes, target_name, opt_id, debug, cache_dir,
            );
        }
        #[cfg(not(any(unix, windows)))]
        {
            return Some(Err(format!(
                "explicit KOVA_LIB `{}` is unsupported on this target",
                lib_path.display()
            )));
        }
    }
    #[cfg(has_static_libkova)]
    {
        if check_static_libkova_abi().is_some_and(|r| r.is_ok()) {
            return static_kova::try_compile_kbc_mem(
                kbc_bytes,
                target_name,
                opt_id,
                debug,
                cache_dir,
            );
        }
    }
    #[cfg(any(unix, windows))]
    {
        let lib_path = find_libkova_path(kova_bin)?;
        dyn_dl::try_compile_kbc_mem(&lib_path, kbc_bytes, target_name, opt_id, debug, cache_dir)
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = (kova_bin, kbc_bytes, target_name, opt_id, debug, cache_dir);
        None
    }
}

/// Attempt zero-subprocess direct standalone executable emission via `libkova`.
pub fn try_build_exe_from_file_in_process(
    kova_bin: Option<&Path>,
    in_path: &Path,
    target_name: &str,
    opt_level: &str,
    entry_fn: &str,
    print_ret: bool,
    out_path: &Path,
) -> Option<Result<usize, String>> {
    if std::env::var("KOVA_NO_FFI").ok().as_deref() == Some("1") {
        return None;
    }
    let tid = kova_target_name_to_id(target_name)?;
    if !matches!(tid, 1 | 5 | 6 | 7) {
        return None;
    }
    let opt_id = kova_opt_level_to_id(opt_level);
    if let Some(ov) = explicit_kova_lib_override() {
        let lib_path = match ov {
            Ok(p) => p,
            Err(e) => return Some(Err(e)),
        };
        #[cfg(any(unix, windows))]
        {
            return Some(
                dyn_dl::try_build_exe_from_file(
                    &lib_path, in_path, tid, opt_id, entry_fn, print_ret, out_path,
                )
                .unwrap_or_else(|| {
                    Err(format!(
                        "explicit KOVA_LIB `{}` failed to load or lacked `kova_build_exe_from_file`",
                        lib_path.display()
                    ))
                }),
            );
        }
        #[cfg(not(any(unix, windows)))]
        {
            return Some(Err(format!(
                "explicit KOVA_LIB `{}` is unsupported on this target",
                lib_path.display()
            )));
        }
    }
    #[cfg(has_static_libkova)]
    {
        if check_static_libkova_abi().is_some_and(|r| r.is_ok()) {
            return static_kova::build_exe_from_file(
                in_path, tid, opt_id, entry_fn, print_ret, out_path,
            );
        }
    }
    #[cfg(any(unix, windows))]
    {
        let lib_path = find_libkova_path(kova_bin)?;
        dyn_dl::try_build_exe_from_file(
            &lib_path, in_path, tid, opt_id, entry_fn, print_ret, out_path,
        )
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = (kova_bin, in_path, tid, opt_id, entry_fn, print_ret, out_path);
        None
    }
}

/// Attempt zero-subprocess MAP_JIT execution of a 0-arg KIR/KBC function via `libkova`.
pub fn try_jit_eval_0_in_process(
    kova_bin: Option<&Path>,
    in_path: &Path,
    fn_name: &str,
) -> Option<Result<i64, String>> {
    if std::env::var("KOVA_NO_FFI").ok().as_deref() == Some("1") {
        return None;
    }
    if let Some(ov) = explicit_kova_lib_override() {
        let lib_path = match ov {
            Ok(p) => p,
            Err(e) => return Some(Err(e)),
        };
        #[cfg(any(unix, windows))]
        {
            return Some(
                dyn_dl::try_jit_eval_0(&lib_path, in_path, fn_name).unwrap_or_else(|| {
                    Err(format!(
                        "explicit KOVA_LIB `{}` failed to load or lacked `kova_jit_eval_0_i64`",
                        lib_path.display()
                    ))
                }),
            );
        }
        #[cfg(not(any(unix, windows)))]
        {
            return Some(Err(format!(
                "explicit KOVA_LIB `{}` is unsupported on this target",
                lib_path.display()
            )));
        }
    }
    #[cfg(has_static_libkova)]
    {
        if check_static_libkova_abi().is_some_and(|r| r.is_ok()) {
            return static_kova::jit_eval_0(in_path, fn_name);
        }
    }
    #[cfg(any(unix, windows))]
    {
        let lib_path = find_libkova_path(kova_bin)?;
        dyn_dl::try_jit_eval_0(&lib_path, in_path, fn_name)
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = (kova_bin, in_path, fn_name);
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn kova_abi_version_validation_accepts_compatible_and_rejects_mismatch() {
        assert_eq!(validate_kova_abi_version_with_min(700, MIN_KOVA_ABI_VERSION), Ok(700));
        assert_eq!(validate_kova_abi_version_with_min(720, MIN_KOVA_ABI_VERSION), Ok(720));
        let err_old = validate_kova_abi_version_with_min(699, MIN_KOVA_ABI_VERSION)
            .expect_err("ABI 699 must be rejected");
        assert!(err_old.contains("699") && err_old.contains("700"), "{err_old}");
        let err_zero = validate_kova_abi_version_with_min(0, MIN_KOVA_ABI_VERSION)
            .expect_err("ABI 0 must be rejected");
        assert!(err_zero.contains("0") && err_zero.contains("700"), "{err_zero}");
        let err_neg = validate_kova_abi_version_with_min(-1, MIN_KOVA_ABI_VERSION)
            .expect_err("negative ABI must be rejected");
        assert!(err_neg.contains("-1"), "{err_neg}");

        if let Some(ver) = static_libkova_abi_version() {
            assert!(
                ver >= MIN_KOVA_ABI_VERSION,
                "linked static libkova reported incompatible ABI version {}",
                ver
            );
            assert!(check_static_libkova_abi().is_some_and(|r| r.is_ok()));
        }
    }

    #[test]
    fn kova_abi_710_kbc_mem_hook_gate_and_abi_700_fallback() {
        assert!(!supports_kbc_mem_api(0));
        assert!(!supports_kbc_mem_api(700));
        assert!(!supports_kbc_mem_api(709));
        assert!(supports_kbc_mem_api(KOVA_ABI_MEM_API_VERSION));
        assert!(supports_kbc_mem_api(710));
        assert!(supports_kbc_mem_api(800));

        // Debug or cache_dir builds must transparently return `None` to use `kova_compile_file_ex`.
        assert!(
            try_compile_kbc_mem_in_process(None, b"KBC\0", "aarch64", "O2", true, None).is_none()
        );
        assert!(
            try_compile_kbc_mem_in_process(
                None,
                b"KBC\0",
                "aarch64",
                "O2",
                false,
                Some(Path::new("/tmp"))
            )
            .is_none()
        );

        // Live ABI 710 smoke test whenever an ABI >= 710 `libkova` is discoverable on host.
        let sample_kir = concat!(
            "module \"abi710_smoke\"\n",
            "fn @add_two(%a: i64, %b: i64) -> i64 {\n",
            "  entry:\n",
            "    %r = add.i64 %a, %b\n",
            "    ret %r\n",
            "}\n",
        );
        if let Ok(kbc) = crate::encode_kir_text_to_kbc(sample_kir) {
            let host_target = if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
                "aarch64"
            } else if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
                "x86_64-linux"
            } else if cfg!(all(target_os = "linux", target_arch = "aarch64")) {
                "aarch64-linux"
            } else {
                "x86_64-windows"
            };
            if let Some(res) =
                try_compile_kbc_mem_in_process(None, &kbc, host_target, "O2", false, None)
            {
                let obj = res.expect("ABI 710 kova_compile_kbc_mem must succeed on valid KBC");
                assert!(
                    obj.len() >= 64,
                    "expected non-empty compiled object bytes, got {} bytes",
                    obj.len()
                );
            }
        }
    }

    #[test]
    fn kova_lib_override_precedence_and_fail_closed_on_missing_or_invalid_path() {
        // 1. Unset / empty / whitespace-only -> `None` (keeps static `libkova.a` default fast-path).
        assert!(resolve_kova_lib_override(None).is_none());
        assert!(resolve_kova_lib_override(Some("")).is_none());
        assert!(resolve_kova_lib_override(Some("   \t\n ")).is_none());

        // 2. Nonexistent path -> fail-closed `Some(Err(..))` BEFORE static `libkova.a`!
        let missing = "/nonexistent/path/to/libkova_def162_missing.dylib";
        let missing_ov = resolve_kova_lib_override(Some(missing));
        let err = missing_ov
            .as_ref()
            .expect("missing KOVA_LIB must return Some(Err)")
            .as_ref()
            .expect_err("missing KOVA_LIB must fail closed");
        assert!(
            err.contains("KOVA_LIB") && err.contains(missing),
            "unexpected missing KOVA_LIB error: {err}"
        );
        let res_missing = try_compile_file_ex_with_override(
            missing_ov,
            None,
            Path::new("dummy.kir"),
            "aarch64",
            "O2",
            false,
            None,
            Path::new("dummy.o"),
        );
        let compile_err = res_missing
            .expect("missing KOVA_LIB must return Some(Err), not None fallback")
            .expect_err("missing KOVA_LIB must not fall back to static libkova.a");
        assert!(
            compile_err.contains("KOVA_LIB") && compile_err.contains(missing),
            "unexpected compile error for missing KOVA_LIB: {compile_err}"
        );

        // 3. Existing non-library file -> bypasses static `libkova.a`, tries `dlopen`, fails closed!
        let dummy_lib = std::env::temp_dir().join(format!(
            "taut_kova_dummy_not_a_dylib_{}.dylib",
            std::process::id()
        ));
        std::fs::write(&dummy_lib, b"not a real mach-o or elf dylib").expect("write dummy");
        let dummy_ov = resolve_kova_lib_override(dummy_lib.to_str());
        assert!(
            matches!(&dummy_ov, Some(Ok(p)) if p == &dummy_lib),
            "expected Some(Ok(dummy_lib)), got {:?}",
            dummy_ov
        );
        let res_dummy = try_compile_file_ex_with_override(
            dummy_ov,
            None,
            Path::new("dummy.kir"),
            "aarch64",
            "O2",
            false,
            None,
            Path::new("dummy.o"),
        );
        let _ = std::fs::remove_file(&dummy_lib);
        let dl_err = res_dummy
            .expect("explicit KOVA_LIB must return Some(Err) on dlopen failure")
            .expect_err("explicit KOVA_LIB must override static libkova.a and fail closed");
        assert!(
            dl_err.contains("explicit KOVA_LIB"),
            "expected explicit KOVA_LIB dlopen error, got: {dl_err}"
        );
    }

    #[test]
    fn reentrant_kbc_mem_api_frees_buffers_on_success_and_error_paths() {
        use std::sync::atomic::{AtomicIsize, Ordering};

        static LIVE_BUFS: AtomicIsize = AtomicIsize::new(0);

        unsafe fn alloc_tracked(bytes: &[u8]) -> (*mut u8, i64) {
            let mut v = Vec::with_capacity(bytes.len() + 1);
            v.extend_from_slice(bytes);
            v.push(0);
            let boxed = v.into_boxed_slice();
            let raw = Box::into_raw(boxed) as *mut u8;
            LIVE_BUFS.fetch_add(1, Ordering::SeqCst);
            (raw, bytes.len() as i64)
        }

        unsafe extern "C" fn mock_free_buf(ptr: *mut u8, len: i64) {
            if ptr.is_null() {
                return;
            }
            let slice_ptr =
                std::ptr::slice_from_raw_parts_mut(ptr, (len.max(0) as usize) + 1);
            unsafe {
                drop(Box::from_raw(slice_ptr));
            }
            LIVE_BUFS.fetch_sub(1, Ordering::SeqCst);
        }

        unsafe extern "C" fn mock_compile_ok(
            _kbc_ptr: *const u8,
            _kbc_len: i64,
            _target_cstr: *const u8,
            opt_level: i64,
            out_ptr_slot: *mut i64,
            out_len_slot: *mut i64,
            out_err_ptr_slot: *mut i64,
            out_err_len_slot: *mut i64,
        ) -> i64 {
            let (p, n) = unsafe { alloc_tracked(&[0xCF, 0xFA, 0xED, 0xFE, opt_level as u8]) };
            unsafe {
                *out_ptr_slot = p as usize as i64;
                *out_len_slot = n;
                *out_err_ptr_slot = 0;
                *out_err_len_slot = 0;
            }
            0
        }

        unsafe extern "C" fn mock_compile_err_with_both_slots(
            _kbc_ptr: *const u8,
            _kbc_len: i64,
            _target_cstr: *const u8,
            _opt_level: i64,
            out_ptr_slot: *mut i64,
            out_len_slot: *mut i64,
            out_err_ptr_slot: *mut i64,
            out_err_len_slot: *mut i64,
        ) -> i64 {
            // Defensively populate BOTH output and error buffers on failure to prove neither leaks.
            let (op, on) = unsafe { alloc_tracked(b"stale_out") };
            let (ep, en) = unsafe { alloc_tracked(b"synthetic reentrant verifier error") };
            unsafe {
                *out_ptr_slot = op as usize as i64;
                *out_len_slot = on;
                *out_err_ptr_slot = ep as usize as i64;
                *out_err_len_slot = en;
            }
            -3
        }

        unsafe extern "C" fn mock_compile_ok_with_stray_err(
            _kbc_ptr: *const u8,
            _kbc_len: i64,
            _target_cstr: *const u8,
            _opt_level: i64,
            out_ptr_slot: *mut i64,
            out_len_slot: *mut i64,
            out_err_ptr_slot: *mut i64,
            out_err_len_slot: *mut i64,
        ) -> i64 {
            let (op, on) = unsafe { alloc_tracked(b"OBJ_BYTES") };
            let (ep, en) = unsafe { alloc_tracked(b"warning_ignored") };
            unsafe {
                *out_ptr_slot = op as usize as i64;
                *out_len_slot = on;
                *out_err_ptr_slot = ep as usize as i64;
                *out_err_len_slot = en;
            }
            0
        }

        LIVE_BUFS.store(0, Ordering::SeqCst);

        // 1. Guards return `None` cleanly without calling FFI.
        assert!(invoke_kbc_mem_reentrant_api(
            mock_compile_ok,
            mock_free_buf,
            b"",
            "aarch64",
            4,
            false,
            None
        )
        .is_none());
        assert!(invoke_kbc_mem_reentrant_api(
            mock_compile_ok,
            mock_free_buf,
            b"KBC\0",
            "aarch64",
            4,
            true,
            None
        )
        .is_none());
        assert!(invoke_kbc_mem_reentrant_api(
            mock_compile_ok,
            mock_free_buf,
            b"KBC\0",
            "aarch64",
            4,
            false,
            Some(Path::new("/tmp"))
        )
        .is_none());
        assert_eq!(LIVE_BUFS.load(Ordering::SeqCst), 0);

        // 2. Success path copies output and frees buffer (`LIVE_BUFS == 0`).
        let ok_bytes = invoke_kbc_mem_reentrant_api(
            mock_compile_ok,
            mock_free_buf,
            b"KBC\0",
            "aarch64",
            4,
            false,
            None,
        )
        .expect("should return Some")
        .expect("mock_compile_ok must succeed");
        assert_eq!(ok_bytes, vec![0xCF, 0xFA, 0xED, 0xFE, 4]);
        assert_eq!(LIVE_BUFS.load(Ordering::SeqCst), 0, "output buffer leaked on success");

        // 3. Error path surfaces error detail AND frees both error and any stale output buffer.
        let err_msg = invoke_kbc_mem_reentrant_api(
            mock_compile_err_with_both_slots,
            mock_free_buf,
            b"KBC\0",
            "aarch64",
            4,
            false,
            None,
        )
        .expect("should return Some")
        .expect_err("mock error must fail");
        assert!(
            err_msg.contains("kova_compile_kbc_mem_reentrant")
                && err_msg.contains("-3")
                && err_msg.contains("synthetic reentrant verifier error"),
            "unexpected error detail: {err_msg}"
        );
        assert_eq!(LIVE_BUFS.load(Ordering::SeqCst), 0, "error/output buffer leaked on failure");

        // 4. Defensive cleanup: even if a success call wrote an error buffer, it is freed too.
        let ok2 = invoke_kbc_mem_reentrant_api(
            mock_compile_ok_with_stray_err,
            mock_free_buf,
            b"KBC\0",
            "aarch64",
            2,
            false,
            None,
        )
        .expect("should return Some")
        .expect("must succeed");
        assert_eq!(ok2, b"OBJ_BYTES");
        assert_eq!(LIVE_BUFS.load(Ordering::SeqCst), 0, "stray error buffer leaked on success");
    }

    #[test]
    fn reentrant_kbc_mem_concurrent_8_threads_determinism_and_error_isolation() {
        if !can_use_kbc_mem_reentrant_in_process(None) {
            return;
        }
        let sample_kir = concat!(
            "module \"reentrant_stress\"\n",
            "fn @poly(i64, i64) -> (i64) cc(c) {\n",
            "entry(i64 %a, i64 %b):\n",
            "    %m = mul.nsw.i64 %a, %b\n",
            "    %r = add.nsw.i64 %m, %a\n",
            "    ret %r\n",
            "}\n",
        );
        let kbc = crate::encode_kir_text_to_kbc(sample_kir).expect("encode valid sample KBC");
        let host_target = if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
            "aarch64"
        } else if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
            "x86_64-linux"
        } else if cfg!(all(target_os = "linux", target_arch = "aarch64")) {
            "aarch64-linux"
        } else {
            "x86_64-windows"
        };

        let baseline = try_compile_kbc_mem_reentrant_in_process(
            None,
            &kbc,
            host_target,
            "O3",
            false,
            None,
        )
        .expect("reentrant hook active")
        .expect("baseline compile must succeed");
        assert!(baseline.len() >= 64);

        // Concurrent mixed workload: 8 threads alternating valid KBC and invalid KBC/target.
        let mut results: Vec<Result<Vec<u8>, String>> = Vec::new();
        let results_mu = std::sync::Mutex::new(&mut results);
        std::thread::scope(|s| {
            let kbc_ref = &kbc;
            let res_ref = &results_mu;
            for tid in 0..8usize {
                s.spawn(move || {
                    for iter in 0..3usize {
                        // Error path: invalid KBC payload must fail cleanly with non-empty detail.
                        let bad = try_compile_kbc_mem_reentrant_in_process(
                            None,
                            b"KBC\0\xff\xff\xff\xff",
                            host_target,
                            "O2",
                            false,
                            None,
                        )
                        .expect("reentrant hook active")
                        .expect_err("corrupt KBC must return Err");
                        assert!(
                            bad.contains("kova_compile_kbc_mem_reentrant"),
                            "thread {tid} iter {iter} missing reentrant err prefix: {bad}"
                        );
                        // Valid path: must match baseline byte-for-byte.
                        let ok = try_compile_kbc_mem_reentrant_in_process(
                            None,
                            kbc_ref,
                            host_target,
                            "O3",
                            false,
                            None,
                        )
                        .expect("reentrant hook active");
                        res_ref.lock().unwrap().push(ok);
                    }
                });
            }
        });
        assert_eq!(results.len(), 24);
        for (i, r) in results.into_iter().enumerate() {
            let obj = r.unwrap_or_else(|e| panic!("concurrent valid compile #{i} failed: {e}"));
            assert_eq!(
                obj, baseline,
                "concurrent compile #{i} diverged from single-threaded baseline!"
            );
        }
    }
}
