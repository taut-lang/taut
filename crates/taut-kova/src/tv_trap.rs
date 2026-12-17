//! Thin Kova TV Re-export Adapter over Shared `taut_mir::tv_bv`.
//!
//! All symbolic 64-bit `QF_BV` / `QF_FPBV` AST definitions, simplification, SMT-LIB2
//! formatting, and MIR checked-trap/rotation/saturating semantics live in `taut_mir::tv_bv`.

pub use taut_mir::tv_bv::{
    BvExpr, SymOutcome, bv_and, bv_bool, bv_or, canonical_param_bv, encode_mir_fp_binop,
    encode_mir_pure_int_binop, mir_arith_trap, mir_div_trap, mir_neg_checked, mir_rot_op,
    mir_saturating_op, mir_shift_trap, sadd64_ovf, smul64_ovf, sneg64_ovf, ssub64_ovf,
};

/// Options controlling MIR <-> KIR `QF_BV` translation validation semantics.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KirTvOptions {
    /// Whether the KIR module was emitted with runtime overflow/div-by-zero traps enabled
    /// (matches `KirEmitOptions::checked_overflow` / `KovaBuildOptions::checked_overflow`).
    pub checked_overflow: bool,
}

impl Default for KirTvOptions {
    fn default() -> Self {
        Self {
            checked_overflow: true,
        }
    }
}
