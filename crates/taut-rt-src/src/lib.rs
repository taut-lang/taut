//! Target-side single-source C11 runtime sources & Perceus ABI tag constants (`taut-rt-src`).
//!
//! Zero build scripts, zero host C compilation, and zero host FFI linkage: compilers (`taut-llvm`)
//! read these target C11 sources and ABI constants directly, while the Cranelift JIT host adapter
//! (`taut-rt`) compiles them for the host process via `cc`.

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

/// Pure-Taut target-neutral core runtime LLVM IR (`packages/taut-rt/core/`, `D-36b`–`D-40`):
/// 141 exported C-ABI runtime symbols (100% `AtomicInt`, Perceus `TautObj`/Text/CStruct/Cell/
/// `ensure_unique`/`drop_reuse`/ListDataPtr, Flat POD/Scalar/Generic Lists, Stackless AsyncFrame
/// helpers, 100% `Bytes`/`BytesSlice`/`Text` slice+concat, and all 26 portable GPU host stubs +
/// O(1) F16/FMA codecs) verified by `taut check` (`L0Fast`, 0 Z3) and shared by LLVM AOT & Kova.
pub const RT_CORE_ABI_LLVM_IR_SRC: &str = include_str!("../ir/taut_rt_core_abi.ll");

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
