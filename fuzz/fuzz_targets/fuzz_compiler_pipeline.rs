#![no_main]
//! Coverage-guided `cargo-fuzz` / `libFuzzer` target for Taut's front-end & verification pipeline (D-33).
//!
//! Run locally (requires nightly Rust + `cargo install cargo-fuzz`):
//!   cargo +nightly fuzz run fuzz_compiler_pipeline -- -max_len=4096 -max_total_time=60
//!
//! Exercises:
//!   1. `taut_syntax::parse` (lexer + parser + macro/comptime expansion)
//!   2. `taut_verify::check_program_strict_overflow` (type/refinement/linearity/L0/L1 verifier)
//!   3. `taut_verify::verify_program_via_mir` (exact two's-complement MIR CFG verifier)
//!   4. `taut_prove::lean4::export_program_to_lean4` (compiler Lean 4 proof obligation exporter)
//! Asserts ZERO panics and ZERO stack overflows across arbitrary byte streams.

use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if data.len() > 8192 {
        return;
    }
    let Ok(src) = std::str::from_utf8(data) else {
        return;
    };
    if let Ok(prog) = taut_syntax::parse(src) {
        let rep = taut_verify::check_program_strict_overflow(&prog);
        if rep.ok {
            let _ = taut_verify::verify_program_via_mir(&prog);
            let _ = taut_prove::lean4::export_program_to_lean4(&prog, "FuzzSpec");
        }
    }
});
