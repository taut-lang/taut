//! Phase C Part 3: Proof-Driven Kova KIR Optimizations (`assume.precond`).
//!
//! Emits verified entry precondition contracts (`FnDecl.requires` and refinement type aliases)
//! as Kova KIR `assume.precond %c` instructions (`OP_ASSUME = 98`, `FLAG_PRECOND = 8192`) in
//! the function entry block so Kova's `ir/abstract.taut`, `opt/vrp.taut`, and `opt/dom_prop.taut`
//! can fold impossible branches, narrow intervals, propagate `proved_nz`, and downgrade `.ovf`
//! arithmetic to `.nsw` with zero runtime instructions (erased by Kova's Legalizer).
//!
//! Soundness invariants (strictly aligned with `DEF-145`):
//! - External/FFI/unsafe/test/entry/`@verify.skip`/`@verify.trusted`/`@verify.assume`/`@codegen.used`
//!   functions are excluded during extraction in `taut_lower::kova_prep`.
//! - In `--lib` export mode (`opts.lib_export_mode`), `pub fn` entry contracts are skipped.
//! - `UInt64`/`USize` parameters only receive signed range assumptions when an explicit upper bound
//!   `0 <= hi <= i64::MAX` proves non-negativity (avoiding signed-comparison UB for `>= 2^63`).

use std::fmt::Write as _;
use taut_mir::MirFunction;

use super::types::{FnSig, KirEmitOptions, KirScalar};

/// Emits verified `assume.precond %c` entry assertions for `f` right after `entry(...):`.
/// Returns the number of `assume.precond` instructions emitted.
pub(crate) fn emit_entry_precond_assumes(
    body_out: &mut String,
    f: &MirFunction,
    sig: &FnSig,
    opts: &KirEmitOptions,
) -> usize {
    if f.is_naked {
        return 0;
    }
    let Some(meta) = opts.meta.as_ref() else {
        return 0;
    };
    if opts.lib_export_mode && meta.pub_fns.contains(&f.name) {
        return 0;
    }
    let mut emitted = 0usize;
    let mut seq = 0usize;
    if let Some(ranges) = meta.fn_entry_param_ranges.get(&f.name) {
        for &(pidx, lo, hi) in ranges {
            if pidx >= sig.params.len()
                || sig.params[pidx] != KirScalar::I64
                || sig.inout_indices.contains(&pidx)
            {
                continue;
            }
            if lo > i64::MIN {
                let c = format!("%__pre_lo_{}", seq);
                let cmp = format!("%__pre_ge_{}", seq);
                seq += 1;
                let _ = writeln!(body_out, "    {} = const.i64 {}", c, lo);
                let _ = writeln!(body_out, "    {} = icmp.sge.i1 %p{}, {}", cmp, pidx, c);
                let _ = writeln!(body_out, "    assume.precond {}", cmp);
                emitted += 1;
            }
            if hi < i64::MAX {
                let c = format!("%__pre_hi_{}", seq);
                let cmp = format!("%__pre_le_{}", seq);
                seq += 1;
                let _ = writeln!(body_out, "    {} = const.i64 {}", c, hi);
                let _ = writeln!(body_out, "    {} = icmp.sle.i1 %p{}, {}", cmp, pidx, c);
                let _ = writeln!(body_out, "    assume.precond {}", cmp);
                emitted += 1;
            }
        }
    }
    if let Some(nonzeros) = meta.fn_entry_param_nonzero.get(&f.name) {
        for &pidx in nonzeros {
            if pidx >= sig.params.len()
                || sig.params[pidx] != KirScalar::I64
                || sig.inout_indices.contains(&pidx)
            {
                continue;
            }
            let z = format!("%__pre_z_{}", seq);
            let cmp = format!("%__pre_ne_{}", seq);
            seq += 1;
            let _ = writeln!(body_out, "    {} = const.i64 0", z);
            let _ = writeln!(body_out, "    {} = icmp.ne.i1 %p{}, {}", cmp, pidx, z);
            let _ = writeln!(body_out, "    assume.precond {}", cmp);
            emitted += 1;
        }
    }
    emitted
}
