//! Standalone Zero-Dependency WebAssembly 1.0 MVP Compiler (`taut-wasm`).
//! Decoupled from `taut-llvm`: depends only on `taut-syntax`, `taut-lower`, and `taut-mir`.

pub mod wasm_general;
pub use wasm_general::*;
