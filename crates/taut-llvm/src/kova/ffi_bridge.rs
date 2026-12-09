//! Zero-Dependency In-Process `libkova` Dynamic FFI Loader (`dlopen` / `dlsym`).
//!
//! When `libkova.dylib` (macOS) or `libkova.so` (Linux) is installed alongside `kova`
//! (e.g. `~/.local/lib/libkova.dylib` or `KOVA_LIB=...`), `driver.rs` invokes
//! `kova_compile_file` / `kova_build_exe_from_file` directly in-process — eliminating
//! subprocess `fork/exec` overhead while keeping a clean automatic fallback to `kova` CLI.

use std::path::{Path, PathBuf};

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

/// Map Taut `--opt` string to `libkova`'s `opt_level` integer (`0`=-O0, `2`=-O2, `3`=-Oz).
pub fn kova_opt_level_to_id(opt_level: &str) -> i64 {
    match opt_level.trim() {
        "O0" | "-O0" => 0,
        "Oz" | "-Oz" | "Os" | "-Os" => 3,
        _ => 2,
    }
}

/// Discover `libkova.{dylib,so}` (opt-out via `KOVA_NO_FFI=1`, explicit override via `KOVA_LIB`).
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
    type FnBuildExeFromFile =
        unsafe extern "C" fn(*const u8, i64, i64, *const u8, i64, *const u8) -> i64;

    struct LoadedLibKova {
        compile_file: FnCompileFile,
        build_exe_from_file: Option<FnBuildExeFromFile>,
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

                let exe_sym = CStr::from_bytes_with_nul(b"kova_build_exe_from_file\0").ok()?;
                let exe_ptr = unsafe { dlsym(handle, exe_sym.as_ptr()) };
                let build_exe_from_file = if exe_ptr.is_null() {
                    None
                } else {
                    Some(unsafe { std::mem::transmute::<*mut c_void, FnBuildExeFromFile>(exe_ptr) })
                };

                Some(LoadedLibKova {
                    compile_file,
                    build_exe_from_file,
                })
            })
            .as_ref()
    }

    pub fn try_compile_file(
        lib_path: &Path,
        in_path: &Path,
        target_id: i64,
        opt_level: i64,
        out_path: &Path,
    ) -> Option<Result<usize, String>> {
        let lib = load_once(lib_path)?;
        let c_in = CString::new(in_path.to_str()?).ok()?;
        let c_out = CString::new(out_path.to_str()?).ok()?;
        let rc = unsafe {
            (lib.compile_file)(
                c_in.as_ptr() as *const u8,
                target_id,
                opt_level,
                c_out.as_ptr() as *const u8,
            )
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
}

/// Attempt zero-subprocess in-process compilation via `libkova`.
/// Returns `None` if `libkova` is unavailable so the caller can fall back to `kova` CLI.
pub fn try_compile_file_in_process(
    kova_bin: Option<&Path>,
    in_path: &Path,
    target_name: &str,
    opt_level: &str,
    out_path: &Path,
) -> Option<Result<usize, String>> {
    #[cfg(unix)]
    {
        let lib_path = find_libkova_path(kova_bin)?;
        let tid = kova_target_name_to_id(target_name)?;
        let opt_id = kova_opt_level_to_id(opt_level);
        unix_dl::try_compile_file(&lib_path, in_path, tid, opt_id, out_path)
    }
    #[cfg(not(unix))]
    {
        let _ = (kova_bin, in_path, target_name, opt_level, out_path);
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
    #[cfg(unix)]
    {
        let lib_path = find_libkova_path(kova_bin)?;
        let tid = kova_target_name_to_id(target_name)?;
        if !matches!(tid, 1 | 5 | 6 | 7) {
            return None;
        }
        let opt_id = kova_opt_level_to_id(opt_level);
        unix_dl::try_build_exe_from_file(
            &lib_path, in_path, tid, opt_id, entry_fn, print_ret, out_path,
        )
    }
    #[cfg(not(unix))]
    {
        let _ = (kova_bin, in_path, target_name, opt_level, entry_fn, print_ret, out_path);
        None
    }
}
