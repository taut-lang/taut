//! Taut host runtime crate (`taut-rt`).
//!
//! Shares the single C11 Perceus RC core (`c/taut_perceus_core.c`) with LLVM AOT (`taut-llvm`)
//! via [`PERCEUS_CORE_C_SRC`] so Cranelift JIT and LLVM AOT execute the exact same RC,
//! overflow-bitmap, COW, Weak, Text, List, Cell, and AsyncFrame runtime.

/// Authoritative C11 Perceus RC core source shared between JIT (`build.rs`) and LLVM AOT.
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

pub mod perceus;
pub mod syscalls;
pub mod systems;
