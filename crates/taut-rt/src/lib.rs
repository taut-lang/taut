//! Taut Cranelift JIT Host Runtime Adapter (`taut-rt`).
//!
//! Compiles the single-source target C11 runtime from [`taut_rt_src`] for the host process
//! (via `build.rs`) and exposes the host-side JIT adapters (`perceus`, `syscalls`, `systems`).
//! Target-only compilers (`taut-llvm`) depend directly on `taut-rt-src` without compiling or
//! linking this host adapter crate.

pub use taut_rt_src::{
    COV_C_SRC, NET_C_SRC, OS_C_SRC, PERCEUS_CORE_C_SRC, PORTABLE_CORE_C_SRC, SIMD_RT_C_SRC,
    SYNC_C_SRC, SYSTEMS_CORE_C_SRC,
};

pub mod cov;
pub mod perceus;
pub mod syscalls;
pub mod systems;
