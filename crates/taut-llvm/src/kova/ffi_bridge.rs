//! Zero-Subprocess In-Process `libkova` FFI Bridge (Static `libkova.a` -> `dlopen` -> CLI Fallback).
//!
//! Resolution priority:
//!   1. **Statically linked `libkova.a`** (`#[cfg(has_static_libkova)]`, built via
//!      `taut build libkova/libkova.taut --lib static --no-runtime` and linked directly against
//!      `taut`'s own `taut-rt` C11 runtime — single binary, zero `dlopen`, zero subprocess!).
//!   2. **In-process dynamic `dlopen`** of `libkova.{dylib,so}` (opt-out via `KOVA_NO_FFI=1`).
//!   3. **CLI fallback** to external `kova` binary (`driver.rs`).

use std::path::{Path, PathBuf};

/// Returns `true` when `libkova.a` was statically linked directly into this binary.
pub fn is_static_libkova_linked() -> bool {
    cfg!(has_static_libkova)
}

/// Returns `true` if Kova can compile in-process (statically linked or via `dlopen`)
/// or via an installed `kova` CLI binary.
pub fn is_kova_available() -> bool {
    if cfg!(has_static_libkova) && std::env::var("KOVA_NO_FFI").ok().as_deref() != Some("1") {
        return true;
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

/// Discover dynamic `libkova.{dylib,so}` (opt-out via `KOVA_NO_FFI=1`, explicit override via `KOVA_LIB`).
pub fn find_libkova_path(kova_bin: Option<&Path>) -> Option<PathBuf> {
    if std::env::var("KOVA_NO_FFI").ok().as_deref() == Some("1") {
        return None;
    }
    if let Ok(explicit) = std::env::var("KOVA_LIB") {
        let p = PathBuf::from(explicit.trim());
        if p.is_file() {
            return Some(p);
        }
    }
    let lib_name = if cfg!(target_os = "macos") {
        "libkova.dylib"
    } else if cfg!(unix) {
        "libkova.so"
    } else {
        return None;
    };
    if let Ok(exe) = std::env::current_exe() {
        if let Some(dir) = exe.parent() {
            for cand in [dir.join("../lib").join(lib_name), dir.join(lib_name)] {
                if cand.is_file() {
                    return Some(cand);
                }
            }
        }
    }
    if let Some(bin) = kova_bin {
        if let Some(bin_dir) = bin.parent() {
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
    if let Ok(home) = std::env::var("HOME") {
        let local_lib = PathBuf::from(home).join(".local/lib").join(lib_name);
        if local_lib.is_file() {
            return Some(local_lib);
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
}

#[cfg(unix)]
mod unix_dl {
    use std::ffi::{CStr, CString, c_char, c_int, c_void};
    use std::path::Path;
    use std::sync::OnceLock;

    const RTLD_NOW: c_int = 2;
    const RTLD_LOCAL: c_int = if cfg!(target_os = "macos") { 4 } else { 0 };

    unsafe extern "C" {
        fn dlopen(filename: *const c_char, flags: c_int) -> *mut c_void;
        fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
    }

    type FnAbiVersion = unsafe extern "C" fn() -> i64;
    type FnCompileFile = unsafe extern "C" fn(*const u8, i64, i64, *const u8) -> i64;
    type FnCompileFileEx =
        unsafe extern "C" fn(*const u8, i64, i64, i64, *const u8, *const u8) -> i64;
    type FnBuildExeFromFile =
        unsafe extern "C" fn(*const u8, i64, i64, *const u8, i64, *const u8) -> i64;
    type FnJitEval0 = unsafe extern "C" fn(*const u8, *const u8) -> i64;

    struct LoadedLibKova {
        compile_file: FnCompileFile,
        compile_file_ex: Option<FnCompileFileEx>,
        build_exe_from_file: Option<FnBuildExeFromFile>,
        jit_eval_0: Option<FnJitEval0>,
    }

    // Raw function pointers are immutable process-lifetime code addresses.
    unsafe impl Send for LoadedLibKova {}
    unsafe impl Sync for LoadedLibKova {}

    static LIBKOVA: OnceLock<Option<LoadedLibKova>> = OnceLock::new();

    fn load_once(lib_path: &Path) -> Option<&'static LoadedLibKova> {
        LIBKOVA
            .get_or_init(|| {
                let cpath = CString::new(lib_path.to_str()?).ok()?;
                let handle = unsafe { dlopen(cpath.as_ptr(), RTLD_NOW | RTLD_LOCAL) };
                if handle.is_null() {
                    return None;
                }
                let abi_sym = CStr::from_bytes_with_nul(b"kova_abi_version\0").ok()?;
                let abi_ptr = unsafe { dlsym(handle, abi_sym.as_ptr()) };
                if abi_ptr.is_null() {
                    return None;
                }
                let abi_fn: FnAbiVersion = unsafe { std::mem::transmute(abi_ptr) };
                if unsafe { abi_fn() } < 700 {
                    return None;
                }
                let comp_sym = CStr::from_bytes_with_nul(b"kova_compile_file\0").ok()?;
                let comp_ptr = unsafe { dlsym(handle, comp_sym.as_ptr()) };
                if comp_ptr.is_null() {
                    return None;
                }
                let compile_file: FnCompileFile = unsafe { std::mem::transmute(comp_ptr) };

                let ex_sym = CStr::from_bytes_with_nul(b"kova_compile_file_ex\0").ok()?;
                let ex_ptr = unsafe { dlsym(handle, ex_sym.as_ptr()) };
                let compile_file_ex = if ex_ptr.is_null() {
                    None
                } else {
                    Some(unsafe { std::mem::transmute::<*mut c_void, FnCompileFileEx>(ex_ptr) })
                };

                let exe_sym = CStr::from_bytes_with_nul(b"kova_build_exe_from_file\0").ok()?;
                let exe_ptr = unsafe { dlsym(handle, exe_sym.as_ptr()) };
                let build_exe_from_file = if exe_ptr.is_null() {
                    None
                } else {
                    Some(unsafe { std::mem::transmute::<*mut c_void, FnBuildExeFromFile>(exe_ptr) })
                };

                let jit0_sym = CStr::from_bytes_with_nul(b"kova_jit_eval_0_i64\0").ok()?;
                let jit0_ptr = unsafe { dlsym(handle, jit0_sym.as_ptr()) };
                let jit_eval_0 = if jit0_ptr.is_null() {
                    None
                } else {
                    Some(unsafe { std::mem::transmute::<*mut c_void, FnJitEval0>(jit0_ptr) })
                };

                Some(LoadedLibKova {
                    compile_file,
                    compile_file_ex,
                    build_exe_from_file,
                    jit_eval_0,
                })
            })
            .as_ref()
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
    let tid = kova_target_name_to_id(target_name)?;
    let opt_id = kova_opt_level_to_id(opt_level);
    #[cfg(has_static_libkova)]
    {
        if static_kova::abi_version() >= 700 {
            return static_kova::compile_file_ex(in_path, tid, opt_id, debug, cache_dir, out_path);
        }
    }
    #[cfg(unix)]
    {
        let lib_path = find_libkova_path(kova_bin)?;
        unix_dl::try_compile_file_ex(&lib_path, in_path, tid, opt_id, debug, cache_dir, out_path)
    }
    #[cfg(not(unix))]
    {
        let _ = (kova_bin, in_path, tid, opt_id, debug, cache_dir, out_path);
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
    #[cfg(has_static_libkova)]
    {
        if static_kova::abi_version() >= 700 {
            return static_kova::build_exe_from_file(
                in_path, tid, opt_id, entry_fn, print_ret, out_path,
            );
        }
    }
    #[cfg(unix)]
    {
        let lib_path = find_libkova_path(kova_bin)?;
        unix_dl::try_build_exe_from_file(
            &lib_path, in_path, tid, opt_id, entry_fn, print_ret, out_path,
        )
    }
    #[cfg(not(unix))]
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
    #[cfg(has_static_libkova)]
    {
        if static_kova::abi_version() >= 700 {
            return static_kova::jit_eval_0(in_path, fn_name);
        }
    }
    #[cfg(unix)]
    {
        let lib_path = find_libkova_path(kova_bin)?;
        unix_dl::try_jit_eval_0(&lib_path, in_path, fn_name)
    }
    #[cfg(not(unix))]
    {
        let _ = (kova_bin, in_path, fn_name);
        None
    }
}
