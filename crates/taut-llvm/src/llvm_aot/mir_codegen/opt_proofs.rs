//! Proof-Driven LLVM IR Optimization Analysis (`opt_proofs.rs`).
//!
//! Translates statically proved `taut-verify` + SSA `taut-mir` invariants into
//! LLVM 16–22 portable IR attributes, metadata, and guard elisions with strict
//! fail-closed soundness (ZERO UB, ZERO LLVM-19-only syntax, ZERO `ExprKind`/`Stmt` deps):
//!
//! 1. **Double-Locked Pure Function Attributes**:
//!    - Lock 1 (MIR): `f.is_pure`, non-inout/non-RC-return/non-trapping/non-allocating.
//!    - Lock 2 (Post-emission IR scan): verifies EVERY emitted `store` targets a local
//!      `alloca`, ZERO `unreachable`/atomic/volatile/inline-asm/heap-alloc/RC/trap calls,
//!      and classifies `memory(none)` vs `memory(read)` + conservative `willreturn` ONLY
//!      on provably acyclic zero-user-call `memory(none)` functions.
//! 2. **Sound `!range` Metadata & `@llvm.assume` Contract Hints**:
//!    - Proven closed signed ranges `(lo, hi)` from `f.requires` / `f.ensures` (via
//!      `taut_syntax::ast_helpers::extract_int_bounds_for_var`), fixed-width scalar types
//!      (`Bool`, and `Int8..32`/`UInt8..32` when `checked_overflow`), and known enum tag
//!      ranges (including `-1` null sentinel on `@__tn_rc_tag` so null can never trigger UB).
//!    - Strictly skips full-width `[i64::MIN, i64::MAX]` ranges (`hi + 1 == lo` is invalid
//!      LLVM `!range`) and NEVER trusts contracts across untrusted FFI/extern/entry boundaries.
//! 3. **Proved-Safe Shift-Guard Elimination (`0 <= rhs < width`)**:
//!    - Elides `shift_trap` when `proved_no_overflow`, `ConstInt` in `0..bits`, `BitAnd(_, k)`
//!      with `0 <= k < bits`, `UMod`/`Mod` by constant `k` with `1 <= k <= bits`, or immutable
//!      parameter with proved range inside `[0, bits - 1]`.
//! 4. **Proved-Bounds Numeric Loop Vectorization Hints (`!llvm.loop`)**:
//!    - Attaches `!"llvm.loop.vectorize.enable", i1 true` on single-latch natural loops
//!      containing >= 1 indexed access where ALL indexed accesses have `proved_in_bounds == true`
//!      and ZERO heap allocations, RC mutations, traps, or impure calls occur in the loop body.

use super::opt_passes::MirOptPlan;
use super::rc::MirRcPlan;
use super::types::{ListFlatKind, MirFnTypeTable, MirValKind};
use super::*;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use taut_mir::{MirFunction, MirInst, MirTerminator, MirVal};
use taut_syntax::ast_helpers::{IntRangeBounds, extract_int_bounds_for_var};

/// Soundness-verified memory effect classification for a Taut function.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub(super) enum PureMemEffect {
    /// Touches only its own stack `alloca`s and pure no-memory LLVM scalar intrinsics.
    None,
    /// Reads caller-visible memory (e.g., list/bytes/record slots) without mutating or trapping.
    Read,
    /// May mutate memory, allocate, free, trap, sync, or call unverified functions.
    #[default]
    Impure,
}

/// Per-function proof-driven optimization plan derived before IR emission.
#[derive(Debug, Default)]
pub(super) struct ProofOptPlan {
    /// Whether this function is a standalone verified runtime microkernel (`taut_rt_core_*`)
    /// extracted verbatim by `scripts/gen_rt_core.py` (must stay leaf call-free & metadata-free).
    pub(super) is_rt_core_kernel: bool,
    /// Proven closed signed ranges `(lo, hi)` for immutable scalar parameters (used for
    /// `!range` on non-mutated `load i64, ptr %slot` and shift-guard elimination).
    pub(super) param_ranges: BTreeMap<String, (i64, i64)>,
    /// Proven parameter ranges `(param_idx, lo, hi)` explicitly derived from `f.requires`
    /// for entry-block `call void @llvm.assume(i1 ...)` emission.
    pub(super) entry_requires_assumes: Vec<(usize, i64, i64)>,
    /// Proven return value range `(lo, hi)` explicitly derived from `f.ensures` on `result`
    /// for pre-`ret` `call void @llvm.assume(i1 ...)` emission.
    pub(super) ret_ensures_range: Option<(i64, i64)>,
    /// `MirInst::BinOp` (`Shl`/`Shr`/`UShr`) destinations statically proved to have
    /// `0 <= rhs < shift_bits`, allowing safe elimination of the runtime `shift_trap`.
    pub(super) proved_safe_shifts: BTreeSet<MirVal>,
    /// `(latch_bb, header_bb)` backedges of tight single-latch numeric loops whose indexed
    /// accesses are 100% proved in bounds with zero heap/RC/trap/impure side effects.
    pub(super) vectorizable_loop_backedges: BTreeSet<(u32, u32)>,
    /// Lock-1 MIR purity candidate (re-checked against final IR by Lock 2).
    pub(super) mir_pure_candidate: PureMemEffect,
    /// True iff this function is statically proven pure & non-trapping in non-debug mode,
    /// allowing `@taut_trace_push`/`@taut_trace_pop` elision at `-O2` (`DEF-146`).
    pub(super) elide_trace: bool,
    /// True iff the reachable MIR CFG is strictly acyclic (DAG) — required for `willreturn`.
    pub(super) is_acyclic: bool,
}

/// Returns true if `ty` resolves to an unsigned 64-bit scalar (`UInt64` or `USize`) whose
/// values can exceed `i64::MAX` (`>= 2^63`, negative in signed `i64` two's complement).
pub(super) fn is_unsigned_64_scalar_ty(
    ty: &TypeExpr,
    alias_bases: &BTreeMap<String, TypeExpr>,
) -> bool {
    match resolve_alias_ty(ty, alias_bases) {
        TypeExpr::Named { name, args, .. } if args.is_empty() => {
            matches!(name.as_str(), "UInt64" | "USize")
        }
        _ => false,
    }
}

/// Returns true if `ty` resolves to an integer or boolean scalar represented as a signed/unsigned
/// value in an LLVM `i64` register (excluding floats, pointers, and RC heap objects).
pub(super) fn is_integer_or_bool_scalar_ty(
    ty: &TypeExpr,
    alias_bases: &BTreeMap<String, TypeExpr>,
) -> bool {
    match resolve_alias_ty(ty, alias_bases) {
        TypeExpr::Named { name, args, .. } if args.is_empty() => matches!(
            name.as_str(),
            "Int"
                | "Int64"
                | "ISize"
                | "UInt64"
                | "USize"
                | "Int8"
                | "UInt8"
                | "Byte"
                | "Int16"
                | "UInt16"
                | "Int32"
                | "UInt32"
                | "Bool"
        ),
        _ => false,
    }
}

/// Returns the intrinsic closed signed `i64` value range `(lo, hi)` guaranteed by a narrow scalar
/// Taut type (`Bool`, or `Int8..32`/`UInt8..32` when `checked_overflow` is enabled).
/// Never returns a range for full-width 64-bit types (`Int`/`Int64`/`UInt64`), floats, or RC handles.
pub(super) fn scalar_ty_range(
    ty: &TypeExpr,
    alias_bases: &BTreeMap<String, TypeExpr>,
    checked_overflow: bool,
) -> Option<(i64, i64)> {
    match resolve_alias_ty(ty, alias_bases) {
        TypeExpr::Named { name, args, .. } if args.is_empty() => match name.as_str() {
            "Bool" => Some((0, 1)),
            "Int8" if checked_overflow => Some((i8::MIN as i64, i8::MAX as i64)),
            "UInt8" | "Byte" if checked_overflow => Some((0, u8::MAX as i64)),
            "Int16" if checked_overflow => Some((i16::MIN as i64, i16::MAX as i64)),
            "UInt16" if checked_overflow => Some((0, u16::MAX as i64)),
            "Int32" if checked_overflow => Some((i32::MIN as i64, i32::MAX as i64)),
            "UInt32" if checked_overflow => Some((0, u32::MAX as i64)),
            _ => None,
        },
        _ => None,
    }
}

/// Formats a single valid LLVM `!range` metadata tuple `!{i64 lo, i64 hi_plus_1}` for the
/// closed signed interval `[lo, hi]`.
///
/// Fails closed (`None`) on empty (`lo > hi`) or full-64-bit (`[i64::MIN, i64::MAX]`) intervals
/// where `hi.wrapping_add(1) == lo` (which LLVM verifier rejects as an invalid full/empty range).
pub(super) fn format_single_range_md(lo: i64, hi: i64) -> Option<String> {
    if lo > hi || (lo == i64::MIN && hi == i64::MAX) {
        return None;
    }
    let hi_plus_1 = hi.wrapping_add(1);
    if lo == hi_plus_1 {
        return None;
    }
    Some(format!("!{{i64 {}, i64 {}}}", lo, hi_plus_1))
}

/// Computes a sound LLVM `!range` metadata tuple for `@__tn_rc_tag(i64 %enum_val)`.
/// Always includes `-1` (returned by `@__tn_rc_tag(0)` on null) alongside `[min_tag, max_tag]`
/// so even an unverified/OOB null handle can never trigger LLVM range UB, while still letting
/// LLVM fold every impossible enum tag comparison.
pub(super) fn enum_tag_range_md(
    enum_name: &str,
    enum_tags: &BTreeMap<String, i64>,
) -> Option<String> {
    let (min_tag, max_tag) = if enum_name == "Result" {
        (TAG_ERR, TAG_OK)
    } else if enum_name == "Option" {
        (TAG_NONE, TAG_SOME)
    } else if !enum_name.is_empty() {
        let prefix = format!("{}.", enum_name);
        let mut lo = i64::MAX;
        let mut hi = i64::MIN;
        for (k, &v) in enum_tags {
            if k.starts_with(&prefix) {
                lo = lo.min(v);
                hi = hi.max(v);
            }
        }
        if lo > hi || lo < 0 || hi == i64::MAX {
            return None;
        }
        (lo, hi)
    } else {
        return None;
    };
    if min_tag < 0 || max_tag == i64::MAX || min_tag > max_tag {
        return None;
    }
    if min_tag == 0 {
        // Contiguous with `-1`: `[-1, max_tag + 1)`
        Some(format!("!{{i64 -1, i64 {}}}", max_tag + 1))
    } else {
        // Two sorted, non-contiguous half-open intervals: `[-1, 0) U [min_tag, max_tag + 1)`
        Some(format!(
            "!{{i64 -1, i64 0, i64 {}, i64 {}}}",
            min_tag,
            max_tag + 1
        ))
    }
}

/// Checks whether a verified direct Taut callee returns a bounded scalar (`Bool`, or narrow int
/// under `checked_overflow`) eligible for `!range` on `call i64 @taut_fn_<callee>(...)`.
pub(super) fn verified_callee_return_range(
    callee: &str,
    env: &MirCodegenEnv<'_>,
) -> Option<(i64, i64)> {
    if callee.starts_with("__")
        || env.extern_fns.contains_key(callee)
        || env.syscall_map.contains_key(callee)
    {
        return None;
    }
    let meta = env.fn_metas.get(callee)?;
    if meta.returns_rc {
        return None;
    }
    let ret_ty = meta.ret_ty.as_ref()?;
    scalar_ty_range(ret_ty, env.alias_bases, env.checked_overflow)
}

impl ProofOptPlan {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn analyze(
        f: &FnDecl,
        mfn: &MirFunction,
        reachable: &[usize],
        types: &MirFnTypeTable,
        opt: &MirOptPlan,
        rc: &MirRcPlan,
        env: &MirCodegenEnv<'_>,
        is_user_pub_method: bool,
        is_naked: bool,
        is_async_poll: bool,
        is_async_ctor: bool,
        cur_fn_preemptible: bool,
        fn_returns_rc: bool,
        sret_lay: Option<&LlvmRecordLayout>,
        opt_unboxed_ret: bool,
    ) -> Self {
        let mut plan = Self::default();
        let is_rt_core_kernel = f.name.starts_with("taut_rt_core_");
        plan.is_rt_core_kernel = is_rt_core_kernel;
        if mfn.blocks.is_empty() || reachable.is_empty() {
            return plan;
        }

        let has_ffi_export = f.attrs.iter().any(|a| a.name == "ffi.export");
        let has_unverified_attr = f.attrs.iter().any(|a| {
            matches!(
                a.name.as_str(),
                "verify.skip" | "verify.trusted" | "verify.assume"
            )
        });
        let has_used_attr = taut_syntax::has_codegen_used_attr(&f.attrs);
        let has_arena = f.attrs.iter().any(|a| a.name == "mem.arena");
        let has_no_cow = (mfn.is_no_cow || f.attrs.iter().any(|a| a.name == "mem.no_cow"))
            && taut_mir::mir_fn_body_may_cow(mfn);

        // Never trust entry `requires` contracts across external/FFI/unsafe/unverified/entry boundaries!
        let trust_entry_contracts = !is_naked
            && !f.is_unsafe
            && !f.is_test
            && f.name != "main"
            && !is_user_pub_method
            && !has_ffi_export
            && !has_unverified_attr
            && !has_used_attr
            && !(env.lib_export_mode && f.is_pub)
            && !is_async_poll
            && !is_async_ctor
            && !f.name.starts_with("__");

        // 1. Identify mutated local slots so `!range` on `load` only applies to immutable params.
        let mut mutated_slots: BTreeSet<String> = BTreeSet::new();
        for &bi in reachable {
            for inst in &mfn.blocks[bi].insts {
                match inst {
                    MirInst::StoreLocal { name, .. }
                    | MirInst::AddrOfLocal { name, .. }
                    | MirInst::StoreIndex { target: name, .. } => {
                        mutated_slots.insert(name.clone());
                    }
                    MirInst::MethodCall {
                        inout_slot: Some(s),
                        ..
                    } => {
                        mutated_slots.insert(s.clone());
                    }
                    MirInst::MethodCall {
                        inout_field: Some((s, _)),
                        ..
                    } => {
                        mutated_slots.insert(s.clone());
                    }
                    _ => {}
                }
            }
        }
        for wbs in mfn.call_inout_writebacks.values() {
            for (_, s) in wbs {
                mutated_slots.insert(s.clone());
            }
        }

        // 2. Extract parameter ranges from narrow scalar types and explicit `f.requires`.
        if trust_entry_contracts {
            for (idx, p) in f.params.iter().enumerate() {
                if p.is_inout || !is_integer_or_bool_scalar_ty(&p.ty, env.alias_bases) {
                    continue;
                }
                let is_u64 = is_unsigned_64_scalar_ty(&p.ty, env.alias_bases);
                let mut total = IntRangeBounds::default();
                if let Some((tlo, thi)) = scalar_ty_range(&p.ty, env.alias_bases, env.checked_overflow) {
                    total.intersect_min(tlo);
                    total.intersect_max(thi);
                }
                let mut req_bounds = IntRangeBounds::default();
                for req in &f.requires {
                    extract_int_bounds_for_var(req, &p.name, &mut req_bounds);
                }
                // For unsigned 64-bit scalars (`UInt64` / `USize`), values `>= 2^63` have sign bit 1
                // and compare NEGATIVE under signed `icmp sge`/`sle` or signed `!range`. Only derive
                // a signed `[lo, hi]` interval when an explicit upper bound `0 <= hi <= i64::MAX`
                // proves the bit pattern is strictly non-negative!
                let u64_signed_safe = !is_u64 || req_bounds.max.is_some_and(|rhi| rhi >= 0);
                if u64_signed_safe {
                    if is_u64 {
                        total.intersect_min(req_bounds.min.unwrap_or(0).max(0));
                        if let Some(rhi) = req_bounds.max {
                            total.intersect_max(rhi);
                        }
                    } else {
                        if let Some(rlo) = req_bounds.min {
                            total.intersect_min(rlo);
                        }
                        if let Some(rhi) = req_bounds.max {
                            total.intersect_max(rhi);
                        }
                    }
                }
                // Only emit entry `@llvm.assume` for explicit `f.requires` bounds (never for
                // implicit unverified narrow-int params, preserving Post-O2 BV64 TV parity).
                if !is_rt_core_kernel
                    && u64_signed_safe
                    && (req_bounds.min.is_some() || req_bounds.max.is_some())
                {
                    let lo = total.min.unwrap_or(i64::MIN);
                    let hi = total.max.unwrap_or(i64::MAX);
                    if lo <= hi && !(lo == i64::MIN && hi == i64::MAX) {
                        plan.entry_requires_assumes.push((idx, lo, hi));
                    }
                }
                if !mutated_slots.contains(&p.name)
                    && !types.addr_taken_locals.contains_key(&p.name)
                    && u64_signed_safe
                {
                    if total.min.is_some() || total.max.is_some() {
                        let lo = total.min.unwrap_or(i64::MIN);
                        let hi = total.max.unwrap_or(i64::MAX);
                        if lo <= hi && !(lo == i64::MIN && hi == i64::MAX) {
                            plan.param_ranges.insert(p.name.clone(), (lo, hi));
                        }
                    }
                }
            }

            // Extract explicit `f.ensures` return bounds on `result`.
            if !is_rt_core_kernel
                && !fn_returns_rc
                && sret_lay.is_none()
                && !opt_unboxed_ret
                && !f.ensures.is_empty()
                && let Some(ret_ty) = f.ret_ty.as_ref()
                && is_integer_or_bool_scalar_ty(ret_ty, env.alias_bases)
            {
                let ret_is_u64 = is_unsigned_64_scalar_ty(ret_ty, env.alias_bases);
                let mut ens_bounds = IntRangeBounds::default();
                for ens in &f.ensures {
                    extract_int_bounds_for_var(ens, "result", &mut ens_bounds);
                }
                if ret_is_u64 {
                    if let Some(hi) = ens_bounds.max
                        && hi >= 0
                    {
                        let lo = ens_bounds.min.unwrap_or(0).max(0);
                        if lo <= hi {
                            plan.ret_ensures_range = Some((lo, hi));
                        }
                    }
                } else if ens_bounds.min.is_some() || ens_bounds.max.is_some() {
                    let lo = ens_bounds.min.unwrap_or(i64::MIN);
                    let hi = ens_bounds.max.unwrap_or(i64::MAX);
                    if lo <= hi && !(lo == i64::MIN && hi == i64::MAX) {
                        plan.ret_ensures_range = Some((lo, hi));
                    }
                }
            }
        }

        // 3. Forward intra-function integer range map for shift-guard elimination (`0 <= rhs < bits`).
        let mut val_ranges: BTreeMap<MirVal, (i64, i64)> = BTreeMap::new();
        for &bi in reachable {
            for inst in &mfn.blocks[bi].insts {
                match inst {
                    MirInst::ConstInt { dst, val } => {
                        val_ranges.insert(*dst, (*val, *val));
                    }
                    MirInst::ConstBool { dst, val } => {
                        let v = if *val { 1 } else { 0 };
                        val_ranges.insert(*dst, (v, v));
                    }
                    MirInst::LoadLocal { dst, name, .. } => {
                        if let Some(&r) = plan.param_ranges.get(name) {
                            val_ranges.insert(*dst, r);
                        }
                    }
                    MirInst::CastInt {
                        dst, bits, signed, ..
                    } if *bits > 0 && *bits < 64 => {
                        let r = if *signed {
                            (-(1i64 << (*bits - 1)), (1i64 << (*bits - 1)) - 1)
                        } else {
                            (0, (1i64 << *bits) - 1)
                        };
                        val_ranges.insert(*dst, r);
                    }
                    MirInst::BinOp {
                        dst, op, lhs, rhs, ..
                    } if op == "BitAnd" => {
                        // `x & k` with constant `k >= 0` is strictly in `[0, k]`!
                        let mask_k = val_ranges
                            .get(rhs)
                            .and_then(|&(lo, hi)| (lo == hi && lo >= 0).then_some(lo))
                            .or_else(|| {
                                val_ranges
                                    .get(lhs)
                                    .and_then(|&(lo, hi)| (lo == hi && lo >= 0).then_some(lo))
                            });
                        if let Some(k) = mask_k {
                            val_ranges.insert(*dst, (0, k));
                        }
                    }
                    MirInst::BinOp {
                        dst, op, lhs, rhs, ..
                    } if op == "UMod" || op == "Mod" => {
                        if let Some(&(rlo, rhi)) = val_ranges.get(rhs)
                            && rlo == rhi
                            && rlo > 0
                        {
                            let lhs_nonneg = op == "UMod"
                                || val_ranges.get(lhs).is_some_and(|&(llo, _)| llo >= 0);
                            if lhs_nonneg {
                                val_ranges.insert(*dst, (0, rlo - 1));
                            }
                        }
                    }
                    MirInst::UnaryOp {
                        dst, op, operand, ..
                    } if op == "Copy" => {
                        if let Some(&r) = val_ranges.get(operand) {
                            val_ranges.insert(*dst, r);
                        }
                    }
                    _ => {}
                }
            }
        }
        for &bi in reachable {
            for inst in &mfn.blocks[bi].insts {
                if let MirInst::BinOp {
                    dst,
                    op,
                    rhs,
                    proved_no_overflow,
                    ..
                } = inst
                    && matches!(op.as_str(), "Shl" | "Shr" | "UShr")
                {
                    let shift_bits = mfn
                        .val_int_widths
                        .get(dst)
                        .map(|(b, _)| *b as i64)
                        .unwrap_or(64);
                    let rhs_in_bounds = *proved_no_overflow
                        || val_ranges
                            .get(rhs)
                            .is_some_and(|&(lo, hi)| lo >= 0 && hi < shift_bits);
                    if rhs_in_bounds {
                        plan.proved_safe_shifts.insert(*dst);
                    }
                }
            }
        }

        // 4. Reachable CFG acyclicity & proved-bounds numeric loop vectorization detection.
        let id_to_idx: BTreeMap<u32, usize> = reachable
            .iter()
            .map(|&bi| (mfn.blocks[bi].id.0, bi))
            .collect();
        plan.is_acyclic = is_cfg_acyclic(mfn, reachable, &id_to_idx);

        if !is_rt_core_kernel && !cur_fn_preemptible && !is_naked && !f.is_unsafe {
            plan.vectorizable_loop_backedges = find_vectorizable_numeric_loops(
                mfn,
                reachable,
                &id_to_idx,
                types,
                opt,
                rc,
                env.checked_overflow,
                &plan.proved_safe_shifts,
            );
        }

        // 5. Lock-1 MIR purity classification (independently re-verified on emitted IR in Lock 2).
        let skip_trace_attr = is_async_poll
            || is_async_ctor
            || f.name.starts_with("__")
            || f.attrs.iter().any(|a| {
                matches!(
                    a.name.as_str(),
                    "mem.no_heap" | "mem.fip" | "inline" | "codegen.musttail" | "musttail"
                )
            });
        let has_rc_traffic = !rc.retain_on_def.is_empty()
            || !rc.exit_drop_slots.is_empty()
            || !rc.spilled_owned_slots.is_empty()
            || !rc.drops_after_inst.is_empty()
            || !rc.drops_before_term.is_empty()
            || !rc.delayed_slot_drops.is_empty()
            || !rc.drops_after_term_acquire.is_empty()
            || !rc.spilled_frontier_drops.is_empty()
            || rc.slot_ownership.values().any(|o| {
                matches!(
                    o,
                    super::rc::SlotOwnership::OwnedRc {
                        init_from_param: true
                    }
                )
            });
        let eligible_pure_hdr = f.is_pure
            && !f.is_async
            && !f.is_test
            && !f.is_unsafe
            && f.name != "main"
            && !is_naked
            && !is_async_poll
            && !is_async_ctor
            && !cur_fn_preemptible
            && sret_lay.is_none()
            && !opt_unboxed_ret
            && !fn_returns_rc
            && !has_arena
            && !has_no_cow
            && !has_ffi_export
            && !has_rc_traffic
            && f.params.iter().all(|p| !p.is_inout);

        let candidate = if eligible_pure_hdr {
            classify_mir_purity(
                f,
                mfn,
                reachable,
                types,
                opt,
                rc,
                env,
                &plan.proved_safe_shifts,
            )
        } else {
            PureMemEffect::Impure
        };
        // DEF-146: A proven-pure non-trapping function can never panic, trap, or invoke any
        // trapping callee, so `@taut_trace_push`/`@taut_trace_pop` is provably dead in non-debug
        // builds. Eliding it unlocks `memory(none)`/`memory(read)`/`willreturn` at `-O2` while
        // preserving full trace frames on every potentially-trapping function and `--debug` builds.
        let elide_trace_pure = env.debug_sp_id.is_none() && candidate != PureMemEffect::Impure;
        plan.elide_trace = elide_trace_pure;
        let trace_active = env.enable_trace && !skip_trace_attr && !elide_trace_pure;
        if !trace_active {
            plan.mir_pure_candidate = candidate;
        }

        plan
    }
}

fn is_cfg_acyclic(mfn: &MirFunction, reachable: &[usize], id_to_idx: &BTreeMap<u32, usize>) -> bool {
    // 3-color iterative DFS: 0 = unvisited, 1 = on-stack, 2 = done.
    let mut color: BTreeMap<u32, u8> = BTreeMap::new();
    for &start_bi in reachable {
        let start_id = mfn.blocks[start_bi].id.0;
        if color.get(&start_id).copied().unwrap_or(0) != 0 {
            continue;
        }
        let mut stack: Vec<(u32, bool)> = vec![(start_id, false)];
        while let Some((bid, exiting)) = stack.pop() {
            if exiting {
                color.insert(bid, 2);
                continue;
            }
            match color.get(&bid).copied().unwrap_or(0) {
                1 => return false,
                2 => continue,
                _ => {}
            }
            color.insert(bid, 1);
            stack.push((bid, true));
            let Some(&bi) = id_to_idx.get(&bid) else {
                continue;
            };
            match &mfn.blocks[bi].term {
                MirTerminator::Jump { target, .. } => {
                    if color.get(&target.0).copied().unwrap_or(0) == 1 {
                        return false;
                    }
                    if id_to_idx.contains_key(&target.0) {
                        stack.push((target.0, false));
                    }
                }
                MirTerminator::Branch {
                    then_bb, else_bb, ..
                } => {
                    for tgt in [then_bb.0, else_bb.0] {
                        if color.get(&tgt).copied().unwrap_or(0) == 1 {
                            return false;
                        }
                        if id_to_idx.contains_key(&tgt) {
                            stack.push((tgt, false));
                        }
                    }
                }
                MirTerminator::Return(_) | MirTerminator::Unreachable => {}
            }
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn classify_mir_purity(
    f: &FnDecl,
    mfn: &MirFunction,
    reachable: &[usize],
    types: &MirFnTypeTable,
    opt: &MirOptPlan,
    rc: &MirRcPlan,
    env: &MirCodegenEnv<'_>,
    proved_safe_shifts: &BTreeSet<MirVal>,
) -> PureMemEffect {
    let checked_overflow = env.checked_overflow;
    let mut eff = PureMemEffect::None;
    for &bi in reachable {
        let bb = &mfn.blocks[bi];
        if matches!(bb.term, MirTerminator::Unreachable) {
            return PureMemEffect::Impure;
        }
        if bb
            .params
            .iter()
            .any(|bp| types.is_val_rc(bp.val) && !types.mixed_discard_bps.contains(&bp.val))
        {
            return PureMemEffect::Impure;
        }
        for inst in &bb.insts {
            match inst {
                MirInst::ConstInt { .. }
                | MirInst::ConstFloat { .. }
                | MirInst::ConstBool { .. }
                | MirInst::ConstUnit { .. }
                | MirInst::CastInt { .. }
                | MirInst::RcMove { .. } => {}
                MirInst::UnaryOp {
                    dst,
                    op,
                    operand,
                    ty,
                } => {
                    if op == "Neg" {
                        let op_kind = types.val_kinds.get(operand);
                        let is_float = types.val_f16_or_bf16(*operand, env.alias_bases).is_some()
                            || *ty == taut_mir::MirType::Float32
                            || *ty == taut_mir::MirType::Float
                            || matches!(
                                op_kind,
                                Some(
                                    MirValKind::Scalar(taut_mir::MirType::Float32)
                                        | MirValKind::Scalar(taut_mir::MirType::Float)
                                )
                            );
                        if !is_float
                            && checked_overflow
                            && !mfn.proved_no_overflow_vals.contains(dst)
                        {
                            return PureMemEffect::Impure;
                        }
                    }
                }
                MirInst::ConstText { .. } | MirInst::ConstCStr { .. } => {
                    eff = PureMemEffect::Read;
                }
                MirInst::LoadLocal { .. } => {}
                MirInst::StoreLocal { name, .. } => {
                    if rc
                        .slot_ownership
                        .get(name)
                        .is_some_and(|o| o.is_owned_rc_cell())
                        || matches!(types.slot_kinds.get(name), Some(MirValKind::FixedArray(_)))
                    {
                        return PureMemEffect::Impure;
                    }
                }
                MirInst::DropLocal { name } => {
                    if rc
                        .slot_ownership
                        .get(name)
                        .is_some_and(|o| o.drops_on_scope_exit())
                    {
                        return PureMemEffect::Impure;
                    }
                }
                MirInst::BinOp {
                    dst,
                    op,
                    lhs,
                    rhs,
                    proved_no_overflow,
                    proved_nonzero_div,
                    ..
                } => {
                    if op == "Concat" {
                        return PureMemEffect::Impure;
                    }
                    let is_text = mfn.text_cmp_vals.contains(dst)
                        || mfn.unit_enum_eq_vals.contains(dst)
                        || types.val_kinds.get(lhs).is_some_and(MirValKind::is_text)
                        || types.val_kinds.get(rhs).is_some_and(MirValKind::is_text);
                    if is_text {
                        eff = PureMemEffect::Read;
                        continue;
                    }
                    if checked_overflow {
                        match op.as_str() {
                            "Add" | "Sub" | "Mul" if !*proved_no_overflow => {
                                return PureMemEffect::Impure;
                            }
                            "Div" | "Mod" if !(*proved_nonzero_div && *proved_no_overflow) => {
                                return PureMemEffect::Impure;
                            }
                            "UDiv" | "UMod" if !*proved_nonzero_div => {
                                return PureMemEffect::Impure;
                            }
                            "Shl" | "Shr" | "UShr"
                                if !(*proved_no_overflow || proved_safe_shifts.contains(dst)) =>
                            {
                                return PureMemEffect::Impure;
                            }
                            _ => {}
                        }
                    } else if matches!(op.as_str(), "Div" | "Mod")
                        && !(*proved_nonzero_div && *proved_no_overflow)
                    {
                        // Even under `--unchecked-overflow`, division by zero or `MIN / -1` can trap SIGFPE!
                        return PureMemEffect::Impure;
                    } else if matches!(op.as_str(), "UDiv" | "UMod") && !*proved_nonzero_div {
                        return PureMemEffect::Impure;
                    }
                }
                MirInst::LoadIndex {
                    dst,
                    target,
                    proved_in_bounds,
                    ..
                } => {
                    if !*proved_in_bounds || opt.rmw_move_out_loads.contains_key(dst) {
                        return PureMemEffect::Impure;
                    }
                    if matches!(
                        types.val_kinds.get(target),
                        Some(MirValKind::List {
                            flat: ListFlatKind::Pod { .. },
                            ..
                        })
                    ) && !opt.fused_pod_loads.contains_key(dst)
                    {
                        return PureMemEffect::Impure;
                    }
                    eff = PureMemEffect::Read;
                }
                MirInst::FieldLoad { dst, .. } => {
                    if opt.rmw_move_out_loads.contains_key(dst) {
                        return PureMemEffect::Impure;
                    }
                    eff = PureMemEffect::Read;
                }
                MirInst::TupleLoad { .. }
                | MirInst::EnumFieldLoad { .. }
                | MirInst::EnumTagEq { .. } => {
                    eff = PureMemEffect::Read;
                }
                MirInst::MemLoad { volatile, .. } => {
                    if *volatile {
                        return PureMemEffect::Impure;
                    }
                    eff = PureMemEffect::Read;
                }
                MirInst::Call { callee, args, .. } => {
                    // Strict fail-closed whitelist matching Lock 2 (`finalize_pure_llvm_attrs`)
                    // so Lock 1 NEVER elides `@taut_trace_push` on a function that can call a
                    // potentially-trapping callee.
                    let is_self_rec = callee == &f.name
                        && !env.extern_fns.contains_key(callee.as_str())
                        && !env.syscall_map.contains_key(callee.as_str());
                    let is_nomem_builtin = matches!(
                        callee.as_str(),
                        "wrapping_add"
                            | "wrapping_sub"
                            | "wrapping_mul"
                            | "saturating_add"
                            | "saturating_sub"
                            | "saturating_mul"
                            | "clz"
                            | "ctz"
                            | "popcnt"
                            | "bswap16"
                            | "bswap32"
                            | "bswap64"
                            | "rotl64"
                            | "rotr64"
                            | "math_sqrt"
                            | "f32_from_bits"
                            | "f32_to_bits"
                            | "f64_from_bits"
                            | "f64_to_bits"
                            | "__mir_to_int"
                            | "__mir_to_float"
                            | "int_to_float"
                            | "u64_to_f64"
                            | "u64_to_f32"
                            | "int_to_f32"
                            | "__mir_to_f32"
                            | "f32_to_f64"
                            | "float_to_f32"
                            | "float_to_int"
                            | "float_to_uint"
                            | "__mir_f16_to_f64"
                            | "__mir_bf16_to_f64"
                            | "__mir_to_f16"
                            | "__mir_to_bf16"
                            | "null_ptr"
                            | "ptr_is_null"
                            | "__ptr_add"
                    );
                    let is_readonly_builtin = callee.starts_with("__mir_rodata_load::")
                        || callee.starts_with("__mir_rodata_load_chk::")
                        || callee.starts_with("__mir_static_load::")
                        || matches!(
                            callee.as_str(),
                            "list_len"
                                | "bytes_len"
                                | "bytes_get"
                                | "byte_at"
                                | "__rc_tag"
                                | "__mir_bytes_data_ptr"
                                | "__mir_text_cstr_ptr"
                                | "__mir_list_data_ptr"
                        )
                        || (callee == "len"
                            && args.first().is_none_or(|a0| {
                                types
                                    .val_type_strs
                                    .get(a0)
                                    .is_none_or(|n| n != "BytesSlice")
                            }));
                    if is_self_rec || is_nomem_builtin {
                        // Pure no-memory scalar builtin or self-recursion.
                    } else if is_readonly_builtin {
                        eff = PureMemEffect::Read;
                    } else {
                        return PureMemEffect::Impure;
                    }
                }
                MirInst::MethodCall {
                    receiver,
                    method,
                    args,
                    inout_slot: None,
                    inout_field: None,
                    ..
                } if args.len() == 1
                    && !matches!(types.val_kinds.get(receiver), Some(MirValKind::DynBox { .. }))
                    && matches!(
                        method.as_str(),
                        "wrapping_add"
                            | "wrapping_sub"
                            | "wrapping_mul"
                            | "saturating_add"
                            | "saturating_sub"
                            | "saturating_mul"
                            | "rotl"
                            | "rotr"
                    ) => {}
                MirInst::AddrOfLocal { .. }
                | MirInst::StoreIndex { .. }
                | MirInst::FieldStore { .. }
                | MirInst::MemStore { .. }
                | MirInst::AllocRecord { .. }
                | MirInst::AllocEnum { .. }
                | MirInst::AllocTuple { .. }
                | MirInst::AllocList { .. }
                | MirInst::MethodCall { .. }
                | MirInst::Trap { .. }
                | MirInst::Unsupported { .. } => return PureMemEffect::Impure,
            }
        }
    }
    eff
}

#[allow(clippy::too_many_arguments)]
fn find_vectorizable_numeric_loops(
    mfn: &MirFunction,
    reachable: &[usize],
    id_to_idx: &BTreeMap<u32, usize>,
    types: &MirFnTypeTable,
    opt: &MirOptPlan,
    rc: &MirRcPlan,
    checked_overflow: bool,
    proved_safe_shifts: &BTreeSet<MirVal>,
) -> BTreeSet<(u32, u32)> {
    let mut out = BTreeSet::new();
    let mut preds: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    let mut succs: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    for &bi in reachable {
        let bid = mfn.blocks[bi].id.0;
        let mut s = Vec::new();
        match &mfn.blocks[bi].term {
            MirTerminator::Jump { target, .. } => {
                if id_to_idx.contains_key(&target.0) {
                    s.push(target.0);
                    preds.entry(target.0).or_default().push(bid);
                }
            }
            MirTerminator::Branch {
                then_bb, else_bb, ..
            } => {
                for tgt in [then_bb.0, else_bb.0] {
                    if id_to_idx.contains_key(&tgt) {
                        s.push(tgt);
                        preds.entry(tgt).or_default().push(bid);
                    }
                }
            }
            MirTerminator::Return(_) | MirTerminator::Unreachable => {}
        }
        succs.insert(bid, s);
    }

    let flat_pod_headers: BTreeSet<u32> = opt.flat_pod_loops.iter().map(|lp| lp.header_bb).collect();

    for &bi in reachable {
        let bb = &mfn.blocks[bi];
        let latch_id = bb.id.0;
        let MirTerminator::Jump { target, .. } = &bb.term else {
            continue;
        };
        let header_id = target.0;
        if header_id > latch_id || flat_pod_headers.contains(&header_id) {
            continue;
        }
        if !id_to_idx.contains_key(&header_id) {
            continue;
        }
        // Compute natural loop blocks via backward BFS from `latch_id` stopping at `header_id`.
        let mut loop_bbs: BTreeSet<u32> = BTreeSet::new();
        loop_bbs.insert(header_id);
        let mut q = VecDeque::new();
        if loop_bbs.insert(latch_id) {
            q.push_back(latch_id);
        }
        while let Some(cur) = q.pop_front() {
            if let Some(ps) = preds.get(&cur) {
                for &p in ps {
                    if loop_bbs.insert(p) {
                        q.push_back(p);
                    }
                }
            }
        }
        // Verify single-entry natural loop: every non-header block has all preds inside `loop_bbs`,
        // `latch_id` is forward-reachable from `header_id` inside `loop_bbs`, and `header_id` has
        // exactly ONE in-loop backedge (`latch_id`).
        let mut fwd_seen: BTreeSet<u32> = BTreeSet::new();
        let mut fq = VecDeque::new();
        fwd_seen.insert(header_id);
        fq.push_back(header_id);
        while let Some(cur) = fq.pop_front() {
            if let Some(ss) = succs.get(&cur) {
                for &nxt in ss {
                    if loop_bbs.contains(&nxt) && fwd_seen.insert(nxt) {
                        fq.push_back(nxt);
                    }
                }
            }
        }
        if fwd_seen.len() != loop_bbs.len() || !fwd_seen.contains(&latch_id) {
            continue;
        }
        let header_in_loop_preds = preds
            .get(&header_id)
            .map(|ps| ps.iter().filter(|p| loop_bbs.contains(p)).count())
            .unwrap_or(0);
        if header_in_loop_preds != 1 {
            continue;
        }
        let single_entry = loop_bbs.iter().all(|&b| {
            b == header_id
                || preds
                    .get(&b)
                    .is_none_or(|ps| ps.iter().all(|p| loop_bbs.contains(p)))
        });
        if !single_entry {
            continue;
        }

        // Validate every instruction inside `loop_bbs`.
        let mut has_indexed_access = false;
        let mut ok = true;
        'blk: for &b in &loop_bbs {
            let Some(&bidx) = id_to_idx.get(&b) else {
                ok = false;
                break;
            };
            for inst in &mfn.blocks[bidx].insts {
                match inst {
                    MirInst::ConstInt { .. }
                    | MirInst::ConstFloat { .. }
                    | MirInst::ConstBool { .. }
                    | MirInst::ConstUnit { .. }
                    | MirInst::LoadLocal { .. }
                    | MirInst::UnaryOp { .. }
                    | MirInst::CastInt { .. }
                    | MirInst::RcMove { .. } => {}
                    MirInst::StoreLocal { name, .. } => {
                        if rc
                            .slot_ownership
                            .get(name)
                            .is_some_and(|o| o.is_owned_rc_cell())
                        {
                            ok = false;
                            break 'blk;
                        }
                    }
                    MirInst::DropLocal { name } => {
                        if rc
                            .slot_ownership
                            .get(name)
                            .is_some_and(|o| o.drops_on_scope_exit())
                        {
                            ok = false;
                            break 'blk;
                        }
                    }
                    MirInst::LoadIndex {
                        dst,
                        target,
                        proved_in_bounds,
                        ..
                    } => {
                        if !*proved_in_bounds {
                            ok = false;
                            break 'blk;
                        }
                        // Require a zero-alloc numeric flat/primitive list, bytes, or stack array
                        // (reject RC lists and un-fused flat-POD loads that box onto the heap).
                        let numeric_elem = match types.val_kinds.get(target) {
                            Some(MirValKind::List { flat, .. }) => match flat {
                                ListFlatKind::RcPtr => false,
                                ListFlatKind::Pod { .. } => opt.fused_pod_loads.contains_key(dst),
                                _ => true,
                            },
                            Some(MirValKind::Bytes | MirValKind::FixedArray(_)) => true,
                            _ => false,
                        };
                        if !numeric_elem {
                            ok = false;
                            break 'blk;
                        }
                        has_indexed_access = true;
                    }
                    MirInst::StoreIndex {
                        target,
                        proved_in_bounds,
                        ..
                    } => {
                        if !*proved_in_bounds {
                            ok = false;
                            break 'blk;
                        }
                        // Only fixed-size stack arrays emit zero-COW, zero-RC direct stores.
                        if !matches!(types.slot_kinds.get(target), Some(MirValKind::FixedArray(_))) {
                            ok = false;
                            break 'blk;
                        }
                        has_indexed_access = true;
                    }
                    MirInst::BinOp {
                        dst,
                        op,
                        proved_no_overflow,
                        proved_nonzero_div,
                        ..
                    } => {
                        if checked_overflow {
                            match op.as_str() {
                                "Add" | "Sub" | "Mul" if !*proved_no_overflow => {
                                    ok = false;
                                    break 'blk;
                                }
                                "Div" | "Mod" if !(*proved_nonzero_div && *proved_no_overflow) => {
                                    ok = false;
                                    break 'blk;
                                }
                                "UDiv" | "UMod" if !*proved_nonzero_div => {
                                    ok = false;
                                    break 'blk;
                                }
                                "Shl" | "Shr" | "UShr"
                                    if !(*proved_no_overflow || proved_safe_shifts.contains(dst)) =>
                                {
                                    ok = false;
                                    break 'blk;
                                }
                                _ => {}
                            }
                        }
                    }
                    MirInst::Call { callee, .. } => {
                        if !matches!(
                            callee.as_str(),
                            "len"
                                | "list_len"
                                | "bytes_len"
                                | "bytes_get"
                                | "abs"
                                | "min"
                                | "max"
                                | "sqrt"
                                | "fma"
                                | "wrapping_add"
                                | "wrapping_sub"
                                | "wrapping_mul"
                                | "saturating_add"
                                | "saturating_sub"
                                | "saturating_mul"
                                | "rotl"
                                | "rotr"
                                | "clz"
                                | "ctz"
                                | "popcount"
                                | "bswap"
                        ) {
                            ok = false;
                            break 'blk;
                        }
                    }
                    MirInst::MethodCall {
                        method,
                        inout_slot: None,
                        inout_field: None,
                        ..
                    } if matches!(
                        method.as_str(),
                        "len"
                            | "wrapping_add"
                            | "wrapping_sub"
                            | "wrapping_mul"
                            | "saturating_add"
                            | "saturating_sub"
                            | "saturating_mul"
                            | "rotl"
                            | "rotr"
                    ) => {}
                    _ => {
                        ok = false;
                        break 'blk;
                    }
                }
            }
        }
        if ok && has_indexed_access {
            out.insert((latch_id, header_id));
        }
    }
    out
}

fn is_pure_nomem_llvm_intrinsic(sym: &str) -> bool {
    sym == "llvm.assume"
        || sym.starts_with("llvm.ctlz.")
        || sym.starts_with("llvm.cttz.")
        || sym.starts_with("llvm.ctpop.")
        || sym.starts_with("llvm.bswap.")
        || sym.starts_with("llvm.bitreverse.")
        || sym.starts_with("llvm.fshl.")
        || sym.starts_with("llvm.fshr.")
        || sym.starts_with("llvm.sqrt.")
        || sym.starts_with("llvm.fma.")
        || sym.starts_with("llvm.fmuladd.")
        || sym.starts_with("llvm.fabs.")
        || sym.starts_with("llvm.minnum.")
        || sym.starts_with("llvm.maxnum.")
        || sym.starts_with("llvm.smin.")
        || sym.starts_with("llvm.smax.")
        || sym.starts_with("llvm.umin.")
        || sym.starts_with("llvm.umax.")
        || sym.starts_with("llvm.abs.")
        || sym.starts_with("llvm.sadd.sat.")
        || sym.starts_with("llvm.uadd.sat.")
        || sym.starts_with("llvm.ssub.sat.")
        || sym.starts_with("llvm.usub.sat.")
        || sym.starts_with("llvm.vector.reduce.")
}

fn is_pure_readonly_rt_helper(sym: &str) -> bool {
    matches!(
        sym,
        "__tn_rc_len"
            | "__tn_rc_tag"
            | "__tn_slot_get"
            | "__tn_list_get"
            | "__tn_list_get_nonnull"
            | "__tn_list_get_unchecked"
            | "__tn_bytes_len"
            | "__tn_bytes_get"
            | "__tn_byte_at"
            | "__tn_text_eq"
            | "__tn_cstruct_data_ptr"
            | "taut_text_cmp"
            | "taut_rc_get_len"
            | "taut_rc_get_tag"
            | "taut_rc_get_field"
    )
}

fn extract_ptr_operand(line: &str) -> Option<&str> {
    let idx = line.find(", ptr ")?;
    let after = &line[idx + 6..];
    let tok = after
        .split(|c: char| c == ',' || c.is_whitespace())
        .next()?;
    if tok.is_empty() { None } else { Some(tok) }
}

fn extract_direct_call_sym(line: &str) -> Option<&str> {
    let at = line.find('@')?;
    let rest = &line[at + 1..];
    let lp = rest.find('(')?;
    let sym = rest[..lp].trim();
    if sym.is_empty() || sym.contains(char::is_whitespace) {
        None
    } else {
        Some(sym)
    }
}

/// Lock 2 (Post-Emission IR Verification): scans the actual emitted LLVM IR body `full_body`
/// to confirm zero caller-visible stores, zero trapping/allocating/RC/impure calls, and
/// produces the final LLVM 16–22 portable function attribute suffix.
pub(super) fn finalize_pure_llvm_attrs(
    plan: &ProofOptPlan,
    fn_sym: &str,
    full_body: &str,
    checked_overflow: bool,
    no_runtime: bool,
) -> &'static str {
    let mut eff = plan.mir_pure_candidate;
    if eff == PureMemEffect::Impure {
        return "";
    }

    let mut local_allocas: BTreeSet<&str> = BTreeSet::new();
    for raw in full_body.lines() {
        let t = raw.trim();
        if let Some((lhs, rhs)) = t.split_once(" = ")
            && rhs.starts_with("alloca ")
        {
            local_allocas.insert(lhs.trim());
        }
    }

    let mut has_user_call = false;
    for raw in full_body.lines() {
        let t = raw.trim();
        if t.is_empty() || t.starts_with(';') || t.ends_with(':') {
            continue;
        }
        // Reject traps, inline assembly, atomics, volatiles, EH, and indirect branches.
        if t == "unreachable"
            || t.contains(" asm ")
            || t.starts_with("atomicrmw ")
            || t.starts_with("cmpxchg ")
            || t.starts_with("fence ")
            || t.contains("load atomic ")
            || t.contains("store atomic ")
            || t.contains("load volatile ")
            || t.contains("store volatile ")
            || t.starts_with("invoke ")
            || t.starts_with("resume ")
            || t.starts_with("landingpad ")
            || t.starts_with("indirectbr ")
        {
            return "";
        }
        // Every `store` must target a local `alloca` slot (never an `inttoptr` / heap / global!).
        if t.starts_with("store ") {
            let Some(dst) = extract_ptr_operand(t) else {
                return "";
            };
            if !local_allocas.contains(dst) {
                return "";
            }
            continue;
        }
        // Non-alloca loads or `inttoptr` downgrade `memory(none)` to `memory(read)`.
        if let Some((_, rhs)) = t.split_once(" = ") {
            if rhs.starts_with("load ") {
                match extract_ptr_operand(rhs) {
                    Some(src) if local_allocas.contains(src) => {}
                    _ => eff = PureMemEffect::Read,
                }
            } else if rhs.starts_with("inttoptr ") {
                eff = PureMemEffect::Read;
            }
        }
        // Inspect every `call` / `tail call` / `musttail call`.
        let call_part = if let Some((_, rhs)) = t.split_once(" = ") {
            rhs
        } else {
            t
        };
        if call_part.starts_with("call ")
            || call_part.starts_with("tail call ")
            || call_part.starts_with("musttail call ")
        {
            let Some(sym) = extract_direct_call_sym(call_part) else {
                // Indirect call -> fail closed!
                return "";
            };
            if is_pure_nomem_llvm_intrinsic(sym) {
                continue;
            }
            if sym == fn_sym {
                // Exact self-recursion preserves memory effect, but disables `willreturn`.
                has_user_call = true;
                continue;
            }
            if is_pure_readonly_rt_helper(sym) {
                eff = PureMemEffect::Read;
                continue;
            }
            // Any other call (RC, alloc, trap, external, unverified callee) -> fail closed!
            return "";
        }
    }

    // Omit `nounwind` under `--unchecked-overflow` / `--no-runtime` so `scripts/gen_rt_pal.py`
    // (which appends `nounwind` on live PAL `.ll` outputs) never creates duplicate `nounwind`.
    let include_nounwind = checked_overflow && !no_runtime;
    match (eff, plan.is_acyclic && !has_user_call, include_nounwind) {
        (PureMemEffect::None, true, true) => " memory(none) nofree nosync nounwind willreturn",
        (PureMemEffect::None, true, false) => " memory(none) nofree nosync willreturn",
        (PureMemEffect::None, false, true) => " memory(none) nofree nosync nounwind",
        (PureMemEffect::None, false, false) => " memory(none) nofree nosync",
        (PureMemEffect::Read, _, true) => " memory(read) nofree nosync nounwind",
        (PureMemEffect::Read, _, false) => " memory(read) nofree nosync",
        (PureMemEffect::Impure, _, _) => "",
    }
}
