//! Target-side single-source C11 runtime sources, Perceus ABI tag constants, and static archive
//! packaging helpers (`taut-rt-src`).
//!
//! Zero build scripts, zero host C compilation, and zero host FFI linkage: AOT backends
//! (`taut-llvm`, `taut-kova`) read these target C11 sources and ABI constants directly, while the
//! Cranelift JIT host adapter (`taut-rt`) compiles them for the host process via `cc`.

use std::path::{Path, PathBuf};
use std::process::Command;

/// Shared Perceus `TautObj` runtime tag & `rc_mask` ABI constants.
pub mod abi {
    pub const TAG_ERR: i64 = 0;
    pub const TAG_OK: i64 = 1;
    pub const TAG_NONE: i64 = 2;
    pub const TAG_SOME: i64 = 3;
    pub const TAG_LIST: i64 = 4;
    pub const TAG_TEXT: i64 = 5;
    pub const TAG_ASYNC_FRAME: i64 = 6;
    pub const TAG_DYN: i64 = 7;
    pub const TAG_CLOSURE: i64 = 8;
    pub const TAG_TUPLE: i64 = 9;
    pub const TAG_BYTES: i64 = 10;
    pub const TAG_SLICE: i64 = 11;
    pub const TAG_CSTRUCT: i64 = 12;
    pub const TAG_ATOMIC: i64 = 13;
    pub const TAG_MUTEX: i64 = 14;
    pub const TAG_CHANNEL: i64 = 15;
    pub const TAG_SIMD: i64 = 16;
    pub const TAG_ARRAY: i64 = 17;
    pub const TAG_CELL: i64 = 24;
    pub const TAG_WEAK: i64 = 25;
    pub const TAG_CSTRUCT_ALIGNED: i64 = 26;
    pub const TAG_ENUM_BASE: i64 = 100;
    pub const TAG_RECORD_BASE: i64 = 10_000;
    /// Sentinel `rc_mask` meaning EVERY element in `0..len` is an RC pointer (used for `List[T]` of RC `T`).
    pub const RC_MASK_ALL: u64 = u64::MAX;
    /// Sentinel `rc_mask` meaning `fields[len]` holds a static `*const u64` bitmap pointer for `>64`-field objects.
    pub const RC_MASK_OVERFLOW: u64 = u64::MAX - 1;
}

/// Formally verified (`@mem.no_heap` + `@verify.checkfree` + `@verify.model_check`) Taut runtime
/// microkernel C11 binding header auto-generated from `packages/taut-rt-core/rt_core.taut` (`D-32`).
pub const RT_CORE_GEN_H_SRC: &str = include_str!("../c/taut_rt_core_gen.h");

/// Formally verified target-neutral `alwaysinline` LLVM IR microkernel compiled directly from
/// `packages/taut-rt-core/rt_core.taut` (`D-32`), fused into C11 PAL via ThinLTO with 0-cycle overhead.
pub const RT_CORE_LLVM_IR_SRC: &str = include_str!("../ir/taut_rt_core.ll");

/// Pure-Taut cross-OS runtime PAL LLVM IR (`packages/taut-rt/`, `D-36a`): 52 exported C-ABI runtime
/// symbols mapping directly to OS system libraries (`libSystem` / `libc` / `kernel32+ucrtbase`).
pub const RT_PAL_DARWIN_LLVM_IR_SRC: &str = include_str!("../ir/taut_rt_pal_darwin.ll");
pub const RT_PAL_LINUX_LLVM_IR_SRC: &str = include_str!("../ir/taut_rt_pal_linux.ll");
pub const RT_PAL_WINDOWS_LLVM_IR_SRC: &str = include_str!("../ir/taut_rt_pal_windows.ll");

/// Pure-Taut target-neutral core runtime LLVM IR (`packages/taut-rt/core/`, `D-36b`–`D-44`):
/// 219 exported C-ABI runtime symbols (AtomicInt, Perceus TautObj/Text/CStruct/Cell/Weak/CoW/Drop,
/// Flat POD/Scalar/Generic Lists, Stackless AsyncFrame & poll loop, Bytes/BytesSlice/Text +
/// zero-libc float/int formatters, 26 GPU host stubs, F16/BF16, and 50 SIMD vector primitives)
/// backed by 60 Lean 4 machine-checked math theorems and shared by LLVM AOT & Kova.
pub const RT_CORE_ABI_LLVM_IR_SRC: &str = include_str!("../ir/taut_rt_core_abi.ll");

/// Pure-Taut target-neutral concurrency runtime LLVM IR (`packages/taut-rt/sync/`, `D-44` Phase 8a):
/// 29 exported C-ABI symbols (Mutex, Bounded/Unbounded MPMC Channel, Fair 2-Way & N-Way Select,
/// Condvar with ns timeout, 64-Bucket Sharded Futex wait32/wait64/notify, Lazy AsyncBlockingPool)
/// linked only when `uses_sync == true` (zero binary-size overhead on scalar single-threaded builds).
pub const RT_SYNC_ABI_LLVM_IR_SRC: &str = include_str!("../ir/taut_rt_sync_abi.ll");

/// Authoritative C11 Perceus RC core source shared between JIT (`taut-rt`) and LLVM AOT (`taut-llvm`).
pub const PERCEUS_CORE_C_SRC: &str = include_str!("../c/taut_perceus_core.c");

/// Authoritative zero-libc-capable portable core C source (text, float, TautBuf, bitops, Bytes,
/// BytesSlice, GPU scalar stubs) shared across JIT, Native LLVM AOT, Wasm32, and Freestanding.
pub const PORTABLE_CORE_C_SRC: &str = include_str!("../c/taut_portable_core.c");

/// Authoritative native host systems core C source (raw heap ops, CStr import, libm math/GPU math)
/// shared between Cranelift JIT and Native LLVM AOT.
pub const SYSTEMS_CORE_C_SRC: &str = include_str!("../c/taut_systems_core.c");

/// Authoritative cross-OS I/O, filesystem & process C source shared between Cranelift JIT and Native LLVM AOT.
pub const OS_C_SRC: &str = include_str!("../c/taut_os.c");

/// Authoritative cross-OS non-blocking TCP/UDP/Unix sockets, kqueue/epoll/WSAPoll reactor & clock C source
/// shared between Cranelift JIT and Native LLVM AOT.
pub const NET_C_SRC: &str = include_str!("../c/taut_net.c");

/// Authoritative cross-OS multi-threading, atomics, Mutex, MPMC Channel, select & M:N work-stealing
/// scheduler C source shared between Cranelift JIT and Native LLVM AOT.
pub const SYNC_C_SRC: &str = include_str!("../c/taut_sync.c");

/// Authoritative C11 SIMD, IEEE-754 Float16/BFloat16 & volatile memory runtime source for Cranelift JIT.
pub const SIMD_RT_C_SRC: &str = include_str!("../c/taut_simd_rt.c");

/// Authoritative cross-OS HTTP/SSE line-stream transport C source shared between Cranelift JIT and Native LLVM AOT.
pub const HTTP_C_SRC: &str = include_str!("../c/taut_http.c");

/// Authoritative single-source C11 dynamic test coverage counter runtime shared across JIT, LLVM AOT, and Kova (`H11`).
pub const COV_C_SRC: &str = include_str!("../c/taut_cov.c");

/// Authoritative AOT core C extensions shared between LLVM AOT (`taut-llvm`) and Kova (`taut-kova`).
pub const AOT_CORE_EXT_C_SRC: &str = include_str!("../c/taut_aot_core.c");

/// Composes the complete AOT core C runtime (`RT_CORE_GEN_H` + Perceus core + portable text/float
/// core + AOT core extensions) shared by `taut-llvm` and `taut-kova`.
pub fn taut_aot_runtime_c() -> &'static str {
    static COMBINED: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    COMBINED.get_or_init(|| {
        let mut s = String::with_capacity(
            RT_CORE_GEN_H_SRC.len()
                + PERCEUS_CORE_C_SRC.len()
                + PORTABLE_CORE_C_SRC.len()
                + AOT_CORE_EXT_C_SRC.len()
                + 112,
        );
        s.push_str(RT_CORE_GEN_H_SRC);
        s.push('\n');
        s.push_str(PERCEUS_CORE_C_SRC);
        s.push_str("\n#define TAUT_PORTABLE_TEXT 1\n");
        s.push_str(PORTABLE_CORE_C_SRC);
        s.push_str("\n#undef TAUT_PORTABLE_TEXT\n");
        s.push_str(AOT_CORE_EXT_C_SRC);
        s
    })
}

/// Composes Perceus core + AOT extensions WITHOUT `TAUT_PORTABLE_TEXT` (~635 LOC smaller)
/// for heap/list/record programs that do not call portable text/float-formatting/TautBuf ops.
pub fn taut_aot_runtime_core_only_c() -> &'static str {
    static COMBINED: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    COMBINED.get_or_init(|| {
        let mut s = String::with_capacity(
            RT_CORE_GEN_H_SRC.len() + PERCEUS_CORE_C_SRC.len() + AOT_CORE_EXT_C_SRC.len() + 32,
        );
        s.push_str(RT_CORE_GEN_H_SRC);
        s.push('\n');
        s.push_str(PERCEUS_CORE_C_SRC);
        s.push('\n');
        s.push_str(AOT_CORE_EXT_C_SRC);
        s
    })
}

/// Composes the AOT systems runtime from the unified portable systems core (`TAUT_PORTABLE_SYSTEMS`)
/// plus native host extensions (`SYSTEMS_CORE_C_SRC`), shared by `taut-llvm` and `taut-kova`.
pub fn taut_aot_systems_core_c() -> &'static str {
    static COMBINED: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    COMBINED.get_or_init(|| {
        let mut s = String::with_capacity(PORTABLE_CORE_C_SRC.len() + SYSTEMS_CORE_C_SRC.len() + 96);
        s.push_str("\n#define TAUT_PORTABLE_SYSTEMS 1\n");
        s.push_str(PORTABLE_CORE_C_SRC);
        s.push_str("\n#undef TAUT_PORTABLE_SYSTEMS\n");
        s.push_str(SYSTEMS_CORE_C_SRC);
        s
    })
}

fn find_exe_on_path(exe_name: &str) -> Option<PathBuf> {
    let paths = std::env::var_os("PATH")?;
    for dir in std::env::split_paths(&paths) {
        let cand = dir.join(exe_name);
        if cand.is_file() {
            return Some(cand);
        }
    }
    None
}

/// Package object files into a static library archive across macOS/Linux/Windows (host & cross).
/// Falls back cleanly `ar` -> `llvm-ar` (PATH, clang sibling dir, Homebrew LLVM) -> `lld-link /lib`
/// -> MSVC `lib.exe` so Windows `--lib static` never fails on missing Unix `ar`.
pub fn run_static_archiver(
    output_path: &Path,
    objs: &[&Path],
    is_host_target: bool,
    windows_target: bool,
) -> Result<(), String> {
    if objs.is_empty() {
        return Err(format!(
            "cannot create static archive `{}` with zero input object files",
            output_path.display()
        ));
    }
    let _ = std::fs::remove_file(output_path);
    let mut ar_candidates: Vec<PathBuf> = Vec::new();
    let ar_exe = if cfg!(windows) { "ar.exe" } else { "ar" };
    let llvm_ar_exe = if cfg!(windows) { "llvm-ar.exe" } else { "llvm-ar" };

    if is_host_target && !windows_target && !cfg!(windows) {
        if let Some(p) = find_exe_on_path(ar_exe) {
            ar_candidates.push(p);
        }
    }
    if let Some(p) = find_exe_on_path(llvm_ar_exe) {
        if !ar_candidates.contains(&p) {
            ar_candidates.push(p);
        }
    }
    if let Some(clang_p) = find_exe_on_path(if cfg!(windows) { "clang.exe" } else { "clang" }) {
        if let Some(dir) = clang_p.parent() {
            let sib = dir.join(llvm_ar_exe);
            if sib.is_file() && !ar_candidates.contains(&sib) {
                ar_candidates.push(sib);
            }
        }
    }
    for extra in [
        "/opt/homebrew/opt/llvm/bin/llvm-ar",
        "/opt/homebrew/bin/llvm-ar",
        "/usr/local/opt/llvm/bin/llvm-ar",
    ] {
        let p = PathBuf::from(extra);
        if p.is_file() && !ar_candidates.contains(&p) {
            ar_candidates.push(p);
        }
    }
    if let Some(p) = find_exe_on_path(ar_exe) {
        if !ar_candidates.contains(&p) {
            ar_candidates.push(p);
        }
    }

    let min_expected_bytes: u64 = objs
        .iter()
        .filter_map(|p| std::fs::metadata(p).ok().map(|m| m.len()))
        .sum();
    let verify_archive_non_empty = |tool: &Path| -> Result<(), String> {
        let out_len = std::fs::metadata(output_path).map(|m| m.len()).unwrap_or(0);
        if out_len <= 8 || (min_expected_bytes > 0 && out_len < min_expected_bytes.saturating_add(8)) {
            return Err(format!(
                "static archiver `{}` produced empty/truncated archive `{}` ({} bytes for {} bytes of input objects); install `llvm-ar` for cross-target ELF/COFF archives",
                tool.display(),
                output_path.display(),
                out_len,
                min_expected_bytes
            ));
        }
        Ok(())
    };

    if let Some(ar_bin) = ar_candidates.first() {
        let is_apple_bsd_ar_cross = cfg!(target_os = "macos")
            && !is_host_target
            && ar_bin
                .file_name()
                .and_then(|s| s.to_str())
                .is_some_and(|n| n == "ar");
        let ar_flags = if is_apple_bsd_ar_cross { "rc" } else { "rcs" };
        let mut ar = Command::new(ar_bin);
        ar.arg(ar_flags).arg(output_path);
        for o in objs {
            ar.arg(o);
        }
        let oar = ar
            .output()
            .map_err(|e| format!("{} {} failed: {}", ar_bin.display(), ar_flags, e))?;
        if !oar.status.success() {
            return Err(format!(
                "{} {} failed:\n{}",
                ar_bin.display(),
                ar_flags,
                String::from_utf8_lossy(&oar.stderr)
            ));
        }
        verify_archive_non_empty(ar_bin)?;
        return Ok(());
    }

    if cfg!(windows) || windows_target {
        if let Some(lld) = find_exe_on_path(if cfg!(windows) { "lld-link.exe" } else { "lld-link" }) {
            let mut cmd = Command::new(&lld);
            cmd.arg("/lib").arg(format!("/OUT:{}", output_path.display()));
            for o in objs {
                cmd.arg(o);
            }
            let out = cmd
                .output()
                .map_err(|e| format!("lld-link /lib failed: {}", e))?;
            if !out.status.success() {
                return Err(format!(
                    "lld-link /lib failed:\n{}",
                    String::from_utf8_lossy(&out.stderr)
                ));
            }
            return Ok(());
        }
        if let Some(lib_exe) = find_exe_on_path("lib.exe") {
            let mut cmd = Command::new(&lib_exe);
            cmd.arg("/NOLOGO").arg(format!("/OUT:{}", output_path.display()));
            for o in objs {
                cmd.arg(o);
            }
            let out = cmd
                .output()
                .map_err(|e| format!("lib.exe failed: {}", e))?;
            if !out.status.success() {
                return Err(format!(
                    "lib.exe failed:\n{}",
                    String::from_utf8_lossy(&out.stderr)
                ));
            }
            return Ok(());
        }
    }

    Err("no static archiver found (tried `ar`, `llvm-ar`, `lld-link /lib`, `lib.exe`)".into())
}
