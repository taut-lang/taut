//! Zero-Heap Caller-Allocated Stack `sret` for Small POD Records, `Option[Pod]`,
//! `Result[Pod, ScalarErr]`, Non-Escaping In-Place `inout` POD Parameters, and
//! Stack-Promoted `MutPtr.of(pod)` / `Ptr.of(pod)` Locals.
//!
//! All transformations here are strictly fail-closed and cross-target ABI-safe
//! (including 2-GPR-ret targets like `x86_64`, `aarch64`, `riscv64`, `wasm32`):
//! 1. `compute_non_escaping_inplace_inout_params`: identifies `inout` POD record
//!    parameters that are only read / mutated in place via `FieldStore` (never
//!    escaped or reassigned to a fresh allocation), allowing callers to keep the
//!    local POD record on the stack (`stack_slot.ptr<as0>`) with 0 heap allocs/frees.
//! 2. `compute_pod_sret_fns`: identifies internal direct-call functions returning a
//!    small flat POD record `R` (`1..=4` scalar/raw-ptr fields, no custom `Drop`,
//!    no RC fields), `Option[R]`, or `Result[R, ScalarErr]` whose callers never let
//!    the returned value (or unwrapped payload) escape or alias across loop iterations.
//!    Passes a caller-allocated stack out-buffer `%sret_out` as a hidden final
//!    `noalias ptr<as0>` parameter and returns `void` — emitting 0 `@kova_taut_alloc_words`,
//!    0 `@kova_taut_libc_free`, 0 `@kova_taut_free_words`, and 0 `@__kova_drop_*`.
//! 3. `compute_stack_promoted_ptr_of_pod_locals`: keeps local flat POD records whose
//!    address is taken via `Ptr.of`/`MutPtr.of` on the stack (`stack_slot.ptr<as0>`,
//!    without `.noescape`) whenever neither the record nor the derived pointer escapes
//!    the function frame or aliases across loop iterations.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use taut_mir::rc_analysis::{compute_reachable_block_ids, visit_inst_uses, visit_term_uses};
use taut_mir::{BasicBlock, BlockId, MirFunction, MirInst, MirTerminator, MirVal};

use super::analysis::flat_rec_key_of_list_ty;
use super::prep::KovaProgramMeta;
use super::types::*;

/// Returns the set of reachable `BlockId`s that lie on at least one cycle (loop) in `f`.
pub(crate) fn compute_loop_blocks_for_fn(
    f: &MirFunction,
    reachable: &BTreeSet<BlockId>,
) -> BTreeSet<BlockId> {
    let mut succs: BTreeMap<BlockId, Vec<BlockId>> = BTreeMap::new();
    for bb in &f.blocks {
        if !reachable.contains(&bb.id) {
            continue;
        }
        let ss = match &bb.term {
            MirTerminator::Jump { target, .. } => vec![*target],
            MirTerminator::Branch {
                then_bb, else_bb, ..
            } => vec![*then_bb, *else_bb],
            _ => Vec::new(),
        };
        succs.insert(bb.id, ss);
    }
    let mut loop_blocks = BTreeSet::new();
    for &bid in reachable {
        let mut seen = BTreeSet::new();
        let mut stack = succs.get(&bid).cloned().unwrap_or_default();
        while let Some(cur) = stack.pop() {
            if cur == bid {
                loop_blocks.insert(bid);
                break;
            }
            if seen.insert(cur)
                && let Some(ns) = succs.get(&cur)
            {
                stack.extend(ns.iter().copied());
            }
        }
    }
    loop_blocks
}

/// Maximum field count (64-bit slots) for zero-heap `PodSret` stack out-buffer return.
pub(crate) const POD_SRET_MAX_WORDS: usize = 4;

/// Zero-heap caller-allocated stack `sret` representation for an internal function return.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum PodSretKind {
    /// Direct small flat POD record `R` (`1..=4` fields).
    PodRecord {
        rec_name: String,
        field_scalars: Vec<KirScalar>,
    },
    /// `Option[R]` where `R` is a small flat POD record (`1..=4` fields).
    OptionPod {
        rec_name: String,
        field_scalars: Vec<KirScalar>,
        some_tag: i64,
        none_tag: i64,
    },
    /// `Result[R, E]` where `R` is a small flat POD record (`1..=4` fields) and `E` is a
    /// pure scalar, raw pointer, or fieldless unit enum with no custom `Drop`.
    ResultPodScalarErr {
        rec_name: String,
        field_scalars: Vec<KirScalar>,
        ok_tag: i64,
        err_tag: i64,
        err_scalar: KirScalar,
    },
}

impl PodSretKind {
    #[inline]
    pub(crate) fn nwords(&self) -> usize {
        match self {
            Self::PodRecord { field_scalars, .. }
            | Self::OptionPod { field_scalars, .. }
            | Self::ResultPodScalarErr { field_scalars, .. } => field_scalars.len(),
        }
    }

    /// Byte offset from the caller-supplied `%sret_out` pointer (`enum_ptr`) to the embedded
    /// record body sub-slot (`rec_ptr`). For `PodRecord`, `%sret_out` IS `rec_ptr` (offset 0).
    #[inline]
    pub(crate) fn rec_offset_from_sret(&self, uses_taut_rt: bool) -> usize {
        match self {
            Self::PodRecord { .. } => 0,
            Self::OptionPod { .. } | Self::ResultPodScalarErr { .. } => {
                if uses_taut_rt {
                    24
                } else {
                    16
                }
            }
        }
    }

    /// Total stack slot size in bytes (including `hdr = 0` pre-header guard words when
    /// `uses_taut_rt == true` so any defensive drop helper treats the slot as a no-op).
    #[inline]
    pub(crate) fn slot_total_bytes(&self, uses_taut_rt: bool) -> usize {
        let nw = self.nwords().max(1);
        match self {
            Self::PodRecord { .. } => (if uses_taut_rt { 1 } else { 0 } + nw) * 8,
            Self::OptionPod { .. } | Self::ResultPodScalarErr { .. } => {
                (if uses_taut_rt { 4 } else { 2 } + nw) * 8
            }
        }
    }
}

/// True iff `fty` is a pure non-RC scalar primitive, raw pointer, or nominal scalar/`@ffi.repr`
/// unit-enum type (zero heap allocation, zero drop glue).
pub(crate) fn is_pod_scalar_or_raw_ptr_field(
    fty: &str,
    layouts: &LayoutTables,
    meta: Option<&KovaProgramMeta>,
) -> bool {
    let t = fty.trim();
    if t.is_empty() {
        return false;
    }
    let head = strip_type_generics(t);
    let short = head.rsplit('.').next().unwrap_or(head.as_str());
    if matches!(
        short,
        "Int"
            | "Int8"
            | "Int16"
            | "Int32"
            | "Int64"
            | "UInt8"
            | "UInt16"
            | "UInt32"
            | "UInt64"
            | "ISize"
            | "USize"
            | "Bool"
            | "Float"
            | "Float32"
            | "Float64"
            | "Char"
            | "Byte"
            | "CChar"
            | "CSChar"
            | "CUChar"
            | "CShort"
            | "CUShort"
            | "CInt"
            | "CUInt"
            | "CLong"
            | "CULong"
            | "CLongLong"
            | "CULongLong"
            | "CSize"
            | "CSSize"
            | "CFloat"
            | "CDouble"
            | "Ptr"
            | "MutPtr"
            | "ConstPtr"
            | "RawPtr"
            | "MutRawPtr"
            | "CVoidPtr"
            | "Unit"
    ) {
        return true;
    }
    if layouts.int_scalar_types.contains(t)
        || layouts.int_scalar_types.contains(&head)
        || layouts.int_scalar_types.contains(short)
    {
        return true;
    }
    if let Some(m) = meta {
        if m.int_scalar_types.contains(t)
            || m.int_scalar_types.contains(&head)
            || m.int_scalar_types.contains(short)
        {
            return true;
        }
    }
    false
}

/// True iff `ty_name` is a pure scalar, raw pointer, or fieldless unit enum with no custom `Drop`
/// (safe to copy as a single 1-word `Err` payload in `Result[Pod, Err]`).
fn is_pod_scalar_or_unit_enum_err(
    ty_name: &str,
    layouts: &LayoutTables,
    meta: Option<&KovaProgramMeta>,
) -> Option<KirScalar> {
    let t = ty_name.trim();
    if t.is_empty() || super::moving_enum::ty_has_custom_drop(Some(t), meta) {
        return None;
    }
    if is_pod_scalar_or_raw_ptr_field(t, layouts, meta) {
        return Some(layouts.scalar_for_type_name(t));
    }
    // Pure fieldless unit enum (`enum MyErr { A, B }`): represented as `.rodata` `ptr<as0>`.
    if !t.contains('[') && !t.starts_with('(') {
        if let Some(m) = meta {
            let short = t.rsplit('.').next().unwrap_or(t);
            let mut found = false;
            let mut all_unit = true;
            for ((ename, _), vfields) in &m.enum_variant_fields {
                let eshort = ename.rsplit('.').next().unwrap_or(ename.as_str());
                if ename == t || eshort == short {
                    found = true;
                    if !vfields.is_empty() {
                        all_unit = false;
                        break;
                    }
                }
            }
            if found && all_unit {
                return Some(KirScalar::Ptr);
            }
        }
    }
    None
}

/// Classify `ty_name` as a flat POD record (all fields pure scalars/raw-ptrs, no custom `Drop`,
/// no RC fields), optionally enforcing `fields.len() <= max_words`.
pub(crate) fn classify_flat_pod_record(
    ty_name: &str,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    max_words: Option<usize>,
) -> Option<(String, Vec<KirScalar>)> {
    let trimmed = ty_name.trim();
    if trimmed.is_empty() || trimmed.contains('[') || trimmed.starts_with('(') {
        return None;
    }
    let clean = strip_type_generics(trimmed);
    let short = clean.rsplit('.').next().unwrap_or(clean.as_str());
    if is_pod_scalar_or_raw_ptr_field(trimmed, layouts, meta)
        || unboxed_scalar_records.contains(trimmed)
        || unboxed_scalar_records.contains(&clean)
        || unboxed_scalar_records.contains(short)
        || layouts.boxed_enum_names.contains(&clean)
        || layouts.boxed_enum_names.contains(short)
        || super::moving_enum::ty_has_custom_drop(Some(trimmed), meta)
        || super::moving_enum::ty_has_custom_drop(Some(&clean), meta)
    {
        return None;
    }
    let (key, fields) = if let Some(fs) = layouts.record_fields.get(trimmed) {
        (trimmed.to_string(), fs)
    } else if let Some(fs) = layouts.record_fields.get(&clean) {
        (clean.clone(), fs)
    } else if let Some(fs) = layouts.record_fields.get(short) {
        (short.to_string(), fs)
    } else {
        return None;
    };
    if fields.is_empty() {
        return None;
    }
    if let Some(lim) = max_words
        && fields.len() > lim
    {
        return None;
    }
    let mut field_scalars = Vec::with_capacity(fields.len());
    for (_, fty) in fields {
        if !is_pod_scalar_or_raw_ptr_field(fty, layouts, meta) {
            return None;
        }
        field_scalars.push(layouts.scalar_for_type_name(fty));
    }
    Some((key, field_scalars))
}

/// Classify a function's return type name into a `PodSretKind`, if eligible.
pub(crate) fn classify_pod_sret_return_ty(
    ret_ty_name: &str,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
) -> Option<PodSretKind> {
    let trimmed = ret_ty_name.trim();
    if trimmed.is_empty() {
        return None;
    }
    if let Some(inner) = extract_generic_arg(trimmed, "Option", 0) {
        let (rec_name, field_scalars) = classify_flat_pod_record(
            &inner,
            layouts,
            unboxed_scalar_records,
            meta,
            Some(POD_SRET_MAX_WORDS),
        )?;
        let some_tag = layouts
            .variant_tag
            .get("Some")
            .or_else(|| layouts.variant_tag.get("Option.Some"))
            .copied()
            .unwrap_or(1);
        let none_tag = layouts
            .variant_tag
            .get("None")
            .or_else(|| layouts.variant_tag.get("Option.None"))
            .copied()
            .unwrap_or(0);
        if some_tag == none_tag {
            return None;
        }
        return Some(PodSretKind::OptionPod {
            rec_name,
            field_scalars,
            some_tag,
            none_tag,
        });
    }
    if let (Some(ok_ty), Some(err_ty)) = (
        extract_generic_arg(trimmed, "Result", 0),
        extract_generic_arg(trimmed, "Result", 1),
    ) {
        let (rec_name, field_scalars) = classify_flat_pod_record(
            &ok_ty,
            layouts,
            unboxed_scalar_records,
            meta,
            Some(POD_SRET_MAX_WORDS),
        )?;
        let err_scalar = is_pod_scalar_or_unit_enum_err(&err_ty, layouts, meta)?;
        let ok_tag_a = layouts.variant_tag.get("Ok").copied();
        let ok_tag_b = layouts.variant_tag.get("Result.Ok").copied();
        let err_tag_a = layouts.variant_tag.get("Err").copied();
        let err_tag_b = layouts.variant_tag.get("Result.Err").copied();
        if let (Some(a), Some(b)) = (ok_tag_a, ok_tag_b)
            && a != b
        {
            return None;
        }
        if let (Some(a), Some(b)) = (err_tag_a, err_tag_b)
            && a != b
        {
            return None;
        }
        let ok_tag = ok_tag_a.or(ok_tag_b)?;
        let err_tag = err_tag_a.or(err_tag_b)?;
        if ok_tag == err_tag {
            return None;
        }
        return Some(PodSretKind::ResultPodScalarErr {
            rec_name,
            field_scalars,
            ok_tag,
            err_tag,
            err_scalar,
        });
    }
    let (rec_name, field_scalars) = classify_flat_pod_record(
        trimmed,
        layouts,
        unboxed_scalar_records,
        meta,
        Some(POD_SRET_MAX_WORDS),
    )?;
    Some(PodSretKind::PodRecord {
        rec_name,
        field_scalars,
    })
}

/// Resolve a `MirInst::MethodCall` to its canonical `sigs` key (if known).
pub(crate) fn resolve_method_sig_name(
    sigs: &BTreeMap<String, FnSig>,
    recv_ty: Option<&str>,
    method: &str,
) -> Option<String> {
    if let Some(rt) = recv_ty {
        let clean = strip_type_generics(rt);
        for cand in [
            format!("__m__{}__{}", clean, method),
            format!("{}__{}", clean, method),
            format!("{}.{}", clean, method),
        ] {
            if sigs.contains_key(&cand) {
                return Some(cand);
            }
        }
    }
    let suffix = format!("__{}", method);
    let mut matched: Option<String> = None;
    for k in sigs.keys() {
        if k.starts_with("__m__") && k.ends_with(&suffix) {
            if matched.is_some() {
                return None;
            }
            matched = Some(k.clone());
        }
    }
    matched
}

/// Interprocedural fixpoint computing `FnSig::non_escaping_inplace_inout_param_mask`:
/// bit `pi` is set iff `inout` parameter `pi` is a flat POD record whose pointer NEVER escapes
/// and NEVER gets reassigned to a different allocation (only in-place `FieldLoad`/`FieldStore`
/// or forwarded to another non-escaping RO / in-place `inout` callee param).
pub(crate) fn compute_non_escaping_inplace_inout_params(
    funcs: &[&MirFunction],
    inferred_funcs: &[(
        BTreeMap<MirVal, KirScalar>,
        BTreeMap<String, KirScalar>,
        BTreeMap<MirVal, String>,
        BTreeMap<String, String>,
    )],
    sigs: &mut BTreeMap<String, FnSig>,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
) {
    for f in funcs {
        if let Some(sig) = sigs.get_mut(&f.name) {
            let mut mask = 0u64;
            for &pi in &sig.inout_indices {
                if pi < 64
                    && let Some(ptn) = sig.param_ty_names.get(pi)
                    && classify_flat_pod_record(ptn, layouts, unboxed_scalar_records, meta, None)
                        .is_some()
                {
                    mask |= 1u64 << pi;
                }
            }
            sig.non_escaping_inplace_inout_param_mask = mask;
        }
    }

    let mut changed = true;
    while changed {
        changed = false;
        for (fi, f) in funcs.iter().enumerate() {
            let Some(cur_mask) = sigs.get(&f.name).map(|s| s.non_escaping_inplace_inout_param_mask)
            else {
                continue;
            };
            if cur_mask == 0 {
                continue;
            }
            let (_, _, val_ty_names, _) = &inferred_funcs[fi];
            let mut clear_mask = 0u64;

            for pi in 0..f.params.len().min(64) {
                if ((cur_mask >> pi) & 1) == 0 {
                    continue;
                }
                let pname = f.params[pi].0.as_str();
                // Collect SSA values derived from `pname` (`LoadLocal(pname)` + `FieldStore` chain).
                let mut pvals: BTreeSet<MirVal> = BTreeSet::new();
                let mut vchanged = true;
                while vchanged {
                    vchanged = false;
                    for bb in &f.blocks {
                        for inst in &bb.insts {
                            match inst {
                                MirInst::LoadLocal { dst, name, .. } if name == pname => {
                                    if pvals.insert(*dst) {
                                        vchanged = true;
                                    }
                                }
                                MirInst::FieldStore { dst, target, .. }
                                    if pvals.contains(target) =>
                                {
                                    if pvals.insert(*dst) {
                                        vchanged = true;
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }

                let mut bad = false;
                'scan: for bb in &f.blocks {
                    for inst in &bb.insts {
                        match inst {
                            MirInst::LoadLocal { name, .. } if name == pname => {}
                            MirInst::StoreLocal { name, val } => {
                                if name == pname {
                                    // Must ONLY write back the exact same record pointer after in-place FieldStore!
                                    if !pvals.contains(val) {
                                        bad = true;
                                        break 'scan;
                                    }
                                } else if pvals.contains(val) {
                                    bad = true;
                                    break 'scan;
                                }
                            }
                            MirInst::AddrOfLocal { name, .. } if name == pname => {
                                bad = true;
                                break 'scan;
                            }
                            MirInst::FieldLoad { target, .. } if pvals.contains(target) => {}
                            MirInst::FieldStore { target, val, .. } => {
                                if pvals.contains(val) {
                                    bad = true;
                                    break 'scan;
                                }
                                let _ = target;
                            }
                            MirInst::Call { dst, callee, args, .. } => {
                                let wb = f.call_inout_writebacks.get(dst);
                                let csig = sigs.get(callee);
                                for (ai, a) in args.iter().enumerate() {
                                    let is_wb_pname = wb.is_some_and(|pairs| {
                                        pairs.iter().any(|(idx, sn)| *idx == ai && sn == pname)
                                    });
                                    if is_wb_pname {
                                        if !csig.is_some_and(|s| {
                                            s.param_is_non_escaping_inplace_inout(ai)
                                        }) {
                                            bad = true;
                                            break 'scan;
                                        }
                                    } else if pvals.contains(a) {
                                        if !csig.is_some_and(|s| s.param_is_non_escaping_ro(ai)) {
                                            bad = true;
                                            break 'scan;
                                        }
                                    }
                                }
                            }
                            MirInst::MethodCall {
                                dst,
                                receiver,
                                method,
                                args,
                                inout_slot,
                                inout_field,
                                ..
                            } => {
                                let msig = resolve_method_sig(
                                    sigs,
                                    val_ty_names.get(receiver).map(String::as_str),
                                    method,
                                );
                                if inout_field.as_ref().is_some_and(|(sn, _)| sn == pname) {
                                    bad = true;
                                    break 'scan;
                                }
                                if inout_slot.as_deref() == Some(pname) {
                                    if !msig.is_some_and(|s| {
                                        s.param_is_non_escaping_inplace_inout(0)
                                    }) {
                                        bad = true;
                                        break 'scan;
                                    }
                                } else if pvals.contains(receiver)
                                    && !msig.is_some_and(|s| s.param_is_non_escaping_ro(0))
                                {
                                    bad = true;
                                    break 'scan;
                                }
                                let wb = f.call_inout_writebacks.get(dst);
                                for (ai, a) in args.iter().enumerate() {
                                    let pidx = 1 + ai;
                                    let is_wb_pname = wb.is_some_and(|pairs| {
                                        pairs.iter().any(|(idx, sn)| *idx == pidx && sn == pname)
                                    });
                                    if is_wb_pname {
                                        if !msig.is_some_and(|s| {
                                            s.param_is_non_escaping_inplace_inout(pidx)
                                        }) {
                                            bad = true;
                                            break 'scan;
                                        }
                                    } else if pvals.contains(a)
                                        && !msig.is_some_and(|s| s.param_is_non_escaping_ro(pidx))
                                    {
                                        bad = true;
                                        break 'scan;
                                    }
                                }
                            }
                            MirInst::RcMove { .. } | MirInst::DropLocal { .. } => {}
                            other => {
                                let mut uses_p = false;
                                visit_inst_uses(other, |v| {
                                    if pvals.contains(&v) {
                                        uses_p = true;
                                    }
                                });
                                if uses_p {
                                    bad = true;
                                    break 'scan;
                                }
                            }
                        }
                    }
                    let mut term_uses_p = false;
                    visit_term_uses(&bb.term, |v| {
                        if pvals.contains(&v) {
                            term_uses_p = true;
                        }
                    });
                    if term_uses_p {
                        bad = true;
                        break 'scan;
                    }
                }
                if bad {
                    clear_mask |= 1u64 << pi;
                }
            }
            if clear_mask != 0 {
                if let Some(sig) = sigs.get_mut(&f.name) {
                    sig.non_escaping_inplace_inout_param_mask &= !clear_mask;
                }
                changed = true;
            }
        }
    }
}

/// Returns `true` iff local `lname` may observe a value stored BEFORE a re-execution of
/// `call_bb` (i.e., `lname` is live across a loop back-edge passing through `call_bb`).
///
/// Exact CFG reachability test: starting immediately BEFORE every `LoadLocal(lname)` (or
/// `inout` use of `lname`), walk backwards through instructions/predecessors, stopping
/// whenever we hit a `StoreLocal(lname)` (which overwrites `lname` on that path).
/// If we can walk backwards from a read of `lname` to `call_bb` (across `call_idx`) AFTER
/// having already passed through `call_bb` once — i.e., if a read of `lname` is reachable
/// from a SECOND execution of `call_bb` without an intervening `StoreLocal(lname)` — then
/// reusing the single `%sret` slot at `(call_bb, call_idx)` would corrupt `lname`!
fn local_may_alias_across_loop_call(
    f: &MirFunction,
    call_bb: BlockId,
    call_idx: usize,
    lname: &str,
) -> bool {
    let blk_by_id: BTreeMap<BlockId, &BasicBlock> = f.blocks.iter().map(|b| (b.id, b)).collect();
    let mut succs: BTreeMap<BlockId, Vec<BlockId>> = BTreeMap::new();
    for bb in &f.blocks {
        let ss = match &bb.term {
            MirTerminator::Jump { target, .. } => vec![*target],
            MirTerminator::Branch {
                then_bb, else_bb, ..
            } => vec![*then_bb, *else_bb],
            _ => Vec::new(),
        };
        succs.insert(bb.id, ss);
    }

    // Forward trace from EVERY `StoreLocal { name: lname, .. }` (value is stored into `lname`):
    // Can execution reach `(call_bb, call_idx)` (overwriting `%sret`) AND THEN reach a
    // `LoadLocal { name: lname, .. }` without an intervening `StoreLocal { name: lname, .. }`?
    //
    // State = `(bid, saw_clobber: bool)`:
    // - Start right after every `StoreLocal(lname)` with `saw_clobber = false`.
    // - When crossing `(call_bb, call_idx)`, set `saw_clobber = true`.
    // - When hitting a `StoreLocal(lname)`, stop exploring along that path (freshly overwritten).
    // - When hitting a `LoadLocal(lname)` while `saw_clobber == true` -> ALIAS HAZARD (`true`)!
    let mut visited: BTreeSet<(BlockId, bool)> = BTreeSet::new();
    let mut queue: Vec<(BlockId, usize, bool)> = Vec::new();

    for bb in &f.blocks {
        for (ii, inst) in bb.insts.iter().enumerate() {
            if let MirInst::StoreLocal { name, .. } = inst
                && name == lname
            {
                queue.push((bb.id, ii + 1, false));
            }
        }
    }

    while let Some((bid, start_ii, mut clobbered)) = queue.pop() {
        let Some(bb) = blk_by_id.get(&bid) else {
            continue;
        };
        let mut overwritten = false;
        for ii in start_ii..bb.insts.len() {
            if bid == call_bb && ii == call_idx {
                clobbered = true;
            }
            match &bb.insts[ii] {
                MirInst::LoadLocal { name, .. } if name == lname => {
                    if clobbered {
                        return true;
                    }
                }
                MirInst::StoreLocal { name, .. } if name == lname => {
                    overwritten = true;
                    break;
                }
                _ => {}
            }
        }
        if !overwritten {
            if let Some(ss) = succs.get(&bid) {
                for &nxt in ss {
                    if visited.insert((nxt, clobbered)) {
                        queue.push((nxt, 0, clobbered));
                    }
                }
            }
        }
    }
    false
}

/// Module-wide fail-closed fixpoint deciding which internal direct-call functions use
/// zero-heap caller-allocated stack `sret` (`FnSig::pod_sret`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_pod_sret_fns(
    funcs: &[&MirFunction],
    inferred_funcs: &[(
        BTreeMap<MirVal, KirScalar>,
        BTreeMap<String, KirScalar>,
        BTreeMap<MirVal, String>,
        BTreeMap<String, String>,
    )],
    sigs: &mut BTreeMap<String, FnSig>,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    indirect_or_exported_fns: &BTreeSet<String>,
    dead_return_fns: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
) {
    let mut cands: BTreeMap<String, PodSretKind> = BTreeMap::new();
    for f in funcs {
        if f.name == "main"
            || f.is_naked
            || f.blocks.is_empty()
            || indirect_or_exported_fns.contains(&f.name)
            || dead_return_fns.contains(&f.name)
            || meta.is_some_and(|m| m.ffi_exports.contains_key(&f.name))
        {
            continue;
        }
        let Some(sig) = sigs.get(&f.name) else {
            continue;
        };
        if sig.ret != KirRet::Scalar(KirScalar::Ptr) || sig.params.len() >= 64 {
            continue;
        }
        // Require every Return terminator to carry a value.
        if f.blocks
            .iter()
            .any(|bb| matches!(bb.term, MirTerminator::Return(None)))
        {
            continue;
        }
        if let Some(kind) =
            classify_pod_sret_return_ty(&sig.ret_ty_name, layouts, unboxed_scalar_records, meta)
        {
            cands.insert(f.name.clone(), kind);
        }
    }
    if cands.is_empty() {
        return;
    }

    // Precompute per-function loop blocks, addr-taken locals, and inout param names.
    let mut fn_loop_blocks: Vec<BTreeSet<BlockId>> = Vec::with_capacity(funcs.len());
    let mut fn_addr_taken: Vec<BTreeSet<String>> = Vec::with_capacity(funcs.len());
    let mut fn_inout_names: Vec<BTreeSet<String>> = Vec::with_capacity(funcs.len());
    for f in funcs {
        let reachable = compute_reachable_block_ids(f);
        fn_loop_blocks.push(compute_loop_blocks_for_fn(f, &reachable));
        let mut val_loc: BTreeMap<MirVal, String> = BTreeMap::new();
        for bb in &f.blocks {
            for inst in &bb.insts {
                if let MirInst::LoadLocal { dst, name, .. } = inst {
                    val_loc.insert(*dst, name.clone());
                }
            }
        }
        let mut at = BTreeSet::new();
        for bb in &f.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::AddrOfLocal { name, .. } => {
                        at.insert(name.clone());
                    }
                    MirInst::Call { callee, args, .. }
                        if matches!(callee.as_str(), "ptr_of" | "mut_ptr_of")
                            && args.len() == 1 =>
                    {
                        if let Some(ln) = val_loc.get(&args[0]) {
                            at.insert(ln.clone());
                        }
                    }
                    _ => {}
                }
            }
        }
        fn_addr_taken.push(at);
        let inouts: BTreeSet<String> = f
            .inout_params
            .iter()
            .filter_map(|&pi| f.params.get(pi).map(|(n, _)| n.clone()))
            .collect();
        fn_inout_names.push(inouts);
    }

    // Fail-closed fixpoint over all call sites across the module.
    let mut changed = true;
    while changed && !cands.is_empty() {
        changed = false;
        let mut to_remove: BTreeSet<String> = BTreeSet::new();

        for (fi, caller) in funcs.iter().enumerate() {
            let (val_tys, _, val_ty_names, local_ty_names) = &inferred_funcs[fi];
            let loop_blocks = &fn_loop_blocks[fi];
            let addr_taken = &fn_addr_taken[fi];
            let inout_names = &fn_inout_names[fi];
            let caller_is_sret = cands.contains_key(&caller.name);

            let is_flat_list_val = |v: &MirVal| -> bool {
                val_ty_names
                    .get(v)
                    .and_then(|tn| flat_rec_key_of_list_ty(tn, flat_pod_enabled))
                    .is_some()
            };
            let is_flat_list_local = |name: &str| -> bool {
                local_ty_names
                    .get(name)
                    .and_then(|tn| flat_rec_key_of_list_ty(tn, flat_pod_enabled))
                    .is_some()
            };

            for bb in &caller.blocks {
                for (call_ii, inst) in bb.insts.iter().enumerate() {
                    let (call_dst, target_fn) = match inst {
                        MirInst::Call { dst, callee, .. } if cands.contains_key(callee) => {
                            (*dst, callee.clone())
                        }
                        MirInst::MethodCall {
                            dst,
                            receiver,
                            method,
                            ..
                        } => {
                            let Some(mname) = resolve_method_sig_name(
                                sigs,
                                val_ty_names.get(receiver).map(String::as_str),
                                method,
                            ) else {
                                continue;
                            };
                            if !cands.contains_key(&mname) {
                                continue;
                            }
                            (*dst, mname)
                        }
                        _ => continue,
                    };
                    if to_remove.contains(&target_fn) {
                        continue;
                    }

                    // Propagate all SSA values & locals that may hold a pointer into
                    // `%sret_{call_dst}` (the returned enum/record shell or its embedded POD record).
                    let mut tainted_vals: BTreeSet<MirVal> = BTreeSet::new();
                    let mut tainted_locals: BTreeSet<String> = BTreeSet::new();
                    tainted_vals.insert(call_dst);

                    let mut tchanged = true;
                    let mut bad = false;
                    while tchanged && !bad {
                        tchanged = false;
                        for b2 in &caller.blocks {
                            for i2 in &b2.insts {
                                match i2 {
                                    MirInst::EnumFieldLoad { dst, target, .. }
                                        if tainted_vals.contains(target) =>
                                    {
                                        if val_tys.get(dst) == Some(&KirScalar::Ptr)
                                            && tainted_vals.insert(*dst)
                                        {
                                            tchanged = true;
                                        }
                                    }
                                    MirInst::FieldStore { dst, target, .. }
                                        if tainted_vals.contains(target) =>
                                    {
                                        if tainted_vals.insert(*dst) {
                                            tchanged = true;
                                        }
                                    }
                                    MirInst::StoreLocal { name, val }
                                        if tainted_vals.contains(val) =>
                                    {
                                        if inout_names.contains(name)
                                            || addr_taken.contains(name)
                                        {
                                            bad = true;
                                            break;
                                        }
                                        if tainted_locals.insert(name.clone()) {
                                            tchanged = true;
                                        }
                                    }
                                    MirInst::LoadLocal { dst, name, .. }
                                        if tainted_locals.contains(name) =>
                                    {
                                        if tainted_vals.insert(*dst) {
                                            tchanged = true;
                                        }
                                    }
                                    MirInst::AllocEnum { dst, fields, .. }
                                        if fields.iter().any(|fv| tainted_vals.contains(fv)) =>
                                    {
                                        // Wrapping a `PodSret` record in `Some(sb)` / `Ok(sb)` is
                                        // safe iff the enclosing enum ONLY flows into a `PodSret`
                                        // caller's own `Return` (or non-escaping local reads)!
                                        if tainted_vals.insert(*dst) {
                                            tchanged = true;
                                        }
                                    }
                                    _ => {}
                                }
                            }
                            if bad {
                                break;
                            }
                        }
                    }
                    if bad {
                        to_remove.insert(target_fn);
                        continue;
                    }

                    // If the call is inside a loop, verify no tainted local can survive across
                    // a loop back-edge past this call site (prevents overwriting live stack slot!).
                    if loop_blocks.contains(&bb.id) {
                        for tl in &tainted_locals {
                            if local_may_alias_across_loop_call(caller, bb.id, call_ii, tl) {
                                bad = true;
                                break;
                            }
                        }
                    }
                    if bad {
                        to_remove.insert(target_fn);
                        continue;
                    }

                    // Verify EVERY use of every tainted value & tainted local is strictly safe.
                    'verify_uses: for b2 in &caller.blocks {
                        for i2 in &b2.insts {
                            match i2 {
                                MirInst::EnumTagEq { target, .. }
                                | MirInst::EnumFieldLoad { target, .. }
                                | MirInst::FieldLoad { target, .. }
                                    if tainted_vals.contains(target) => {}
                                MirInst::FieldStore { target, val, .. } => {
                                    if tainted_vals.contains(val) {
                                        bad = true;
                                        break 'verify_uses;
                                    }
                                    let _ = target;
                                }
                                MirInst::StoreLocal { val, .. } if tainted_vals.contains(val) => {}
                                MirInst::LoadLocal { .. } => {}
                                MirInst::AllocEnum { fields, .. }
                                    if fields.iter().any(|fv| tainted_vals.contains(fv)) => {}
                                MirInst::AllocList { dst, elems }
                                    if elems.iter().any(|ev| tainted_vals.contains(ev)) =>
                                {
                                    if !is_flat_list_val(dst) {
                                        bad = true;
                                        break 'verify_uses;
                                    }
                                }
                                MirInst::StoreIndex { target, val, .. }
                                    if tainted_vals.contains(val) =>
                                {
                                    if !is_flat_list_local(target) {
                                        bad = true;
                                        break 'verify_uses;
                                    }
                                }
                                MirInst::Call {
                                    dst: c2_dst,
                                    callee: c2,
                                    args: c2_args,
                                    ..
                                } => {
                                    let is_flat_push = c2 == "push"
                                        && c2_args.len() == 2
                                        && is_flat_list_val(&c2_args[0]);
                                    let c2_sig = sigs.get(c2);
                                    let wb = caller.call_inout_writebacks.get(c2_dst);
                                    for (ai, a) in c2_args.iter().enumerate() {
                                        if is_flat_push && ai == 1 {
                                            continue;
                                        }
                                        let wb_tainted = wb.is_some_and(|pairs| {
                                            pairs.iter().any(|(idx, sn)| {
                                                *idx == ai && tainted_locals.contains(sn)
                                            })
                                        });
                                        if wb_tainted {
                                            if !c2_sig.is_some_and(|s| {
                                                s.param_is_non_escaping_inplace_inout(ai)
                                            }) {
                                                bad = true;
                                                break 'verify_uses;
                                            }
                                        } else if tainted_vals.contains(a)
                                            && !c2_sig.is_some_and(|s| s.param_is_non_escaping_ro(ai))
                                        {
                                            bad = true;
                                            break 'verify_uses;
                                        }
                                    }
                                }
                                MirInst::MethodCall {
                                    dst: m2_dst,
                                    receiver: m2_recv,
                                    method: m2_meth,
                                    args: m2_args,
                                    inout_slot,
                                    inout_field,
                                    ..
                                } => {
                                    let m2_sig = resolve_method_sig(
                                        sigs,
                                        val_ty_names.get(m2_recv).map(String::as_str),
                                        m2_meth,
                                    );
                                    if inout_field
                                        .as_ref()
                                        .is_some_and(|(sn, _)| tainted_locals.contains(sn))
                                    {
                                        bad = true;
                                        break 'verify_uses;
                                    }
                                    if let Some(sn) = inout_slot
                                        && tainted_locals.contains(sn)
                                    {
                                        if !m2_sig.is_some_and(|s| {
                                            s.param_is_non_escaping_inplace_inout(0)
                                        }) {
                                            bad = true;
                                            break 'verify_uses;
                                        }
                                    } else if tainted_vals.contains(m2_recv)
                                        && !m2_sig.is_some_and(|s| s.param_is_non_escaping_ro(0))
                                    {
                                        bad = true;
                                        break 'verify_uses;
                                    }
                                    let is_flat_push = m2_meth == "push"
                                        && m2_args.len() == 1
                                        && is_flat_list_val(m2_recv);
                                    let wb = caller.call_inout_writebacks.get(m2_dst);
                                    for (ai, a) in m2_args.iter().enumerate() {
                                        if is_flat_push && ai == 0 {
                                            continue;
                                        }
                                        let pidx = 1 + ai;
                                        let wb_tainted = wb.is_some_and(|pairs| {
                                            pairs.iter().any(|(idx, sn)| {
                                                *idx == pidx && tainted_locals.contains(sn)
                                            })
                                        });
                                        if wb_tainted {
                                            if !m2_sig.is_some_and(|s| {
                                                s.param_is_non_escaping_inplace_inout(pidx)
                                            }) {
                                                bad = true;
                                                break 'verify_uses;
                                            }
                                        } else if tainted_vals.contains(a)
                                            && !m2_sig
                                                .is_some_and(|s| s.param_is_non_escaping_ro(pidx))
                                        {
                                            bad = true;
                                            break 'verify_uses;
                                        }
                                    }
                                }
                                MirInst::RcMove { .. } | MirInst::DropLocal { .. } => {}
                                other => {
                                    let mut uses_t = false;
                                    visit_inst_uses(other, |v| {
                                        if tainted_vals.contains(&v) {
                                            uses_t = true;
                                        }
                                    });
                                    if uses_t {
                                        bad = true;
                                        break 'verify_uses;
                                    }
                                }
                            }
                        }
                        match &b2.term {
                            MirTerminator::Return(Some(rv)) if tainted_vals.contains(rv) => {
                                if !caller_is_sret {
                                    bad = true;
                                    break 'verify_uses;
                                }
                            }
                            other => {
                                let mut uses_t = false;
                                visit_term_uses(other, |v| {
                                    if tainted_vals.contains(&v) {
                                        uses_t = true;
                                    }
                                });
                                if uses_t {
                                    bad = true;
                                    break 'verify_uses;
                                }
                            }
                        }
                    }

                    if bad {
                        to_remove.insert(target_fn);
                    }
                }
            }
        }

        if !to_remove.is_empty() {
            for r in to_remove {
                cands.remove(&r);
            }
            changed = true;
        }
    }

    for (fname, kind) in cands {
        if let Some(sig) = sigs.get_mut(&fname) {
            sig.pod_sret = Some(kind);
        }
    }
}

/// Identifies address-taken locals (`Ptr.of(sb)` / `MutPtr.of(sb)`) of flat POD record type
/// whose backing `AllocRecord` can safely live on the stack (`stack_slot.ptr<as0>`, without
/// `.noescape`) instead of calling `@kova_taut_alloc_words` + `@__kova_drop_flat_shell`.
pub(crate) fn compute_stack_promoted_ptr_of_pod_locals(
    f: &MirFunction,
    local_ty_names: &BTreeMap<String, String>,
    escaping_locals: &BTreeSet<String>,
    inout_param_map: &BTreeMap<String, usize>,
    loop_blocks: &BTreeSet<BlockId>,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
) -> BTreeSet<String> {
    let mut res: BTreeSet<String> = BTreeSet::new();
    if escaping_locals.is_empty() {
        return res;
    }
    let mut val_loc: BTreeMap<MirVal, String> = BTreeMap::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::LoadLocal { dst, name, .. } = inst {
                val_loc.insert(*dst, name.clone());
            }
        }
    }

    for lname in escaping_locals {
        if inout_param_map.contains_key(lname) {
            continue;
        }
        let Some(ltn) = local_ty_names.get(lname) else {
            continue;
        };
        if classify_flat_pod_record(ltn, layouts, unboxed_scalar_records, meta, None).is_none() {
            continue;
        }
        // Fail closed if `lname` is ever assigned inside a loop (avoids cross-iteration pointer aliasing).
        let assigned_in_loop = f.blocks.iter().any(|bb| {
            loop_blocks.contains(&bb.id)
                && bb.insts.iter().any(|inst| {
                    matches!(inst, MirInst::StoreLocal { name, .. } if name == lname)
                })
        });
        if assigned_in_loop {
            continue;
        }
        // Collect every pointer value produced by `ptr_of(lname)` / `mut_ptr_of(lname)` / `AddrOfLocal(lname)`.
        let mut ptr_vals: BTreeSet<MirVal> = BTreeSet::new();
        let mut ptr_locals: BTreeSet<String> = BTreeSet::new();
        for bb in &f.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::AddrOfLocal { dst, name, .. } if name == lname => {
                        ptr_vals.insert(*dst);
                    }
                    MirInst::Call {
                        dst, callee, args, ..
                    } if matches!(callee.as_str(), "ptr_of" | "mut_ptr_of")
                        && args.len() == 1
                        && val_loc.get(&args[0]).is_some_and(|n| n == lname) =>
                    {
                        ptr_vals.insert(*dst);
                    }
                    _ => {}
                }
            }
        }
        if ptr_vals.is_empty() {
            continue;
        }
        // Propagate derived pointer values through locals & pointer arithmetic.
        let mut pchanged = true;
        while pchanged {
            pchanged = false;
            for bb in &f.blocks {
                for inst in &bb.insts {
                    match inst {
                        MirInst::StoreLocal { name, val } if ptr_vals.contains(val) => {
                            if ptr_locals.insert(name.clone()) {
                                pchanged = true;
                            }
                        }
                        MirInst::LoadLocal { dst, name, .. } if ptr_locals.contains(name) => {
                            if ptr_vals.insert(*dst) {
                                pchanged = true;
                            }
                        }
                        MirInst::BinOp {
                            dst,
                            op,
                            lhs,
                            rhs,
                            ..
                        } if matches!(op.as_str(), "Add" | "Sub")
                            && (ptr_vals.contains(lhs) || ptr_vals.contains(rhs)) =>
                        {
                            if ptr_vals.insert(*dst) {
                                pchanged = true;
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        // Reject if any derived pointer escapes the function via Return, MemStore, FieldStore,
        // AllocRecord/AllocEnum/AllocTuple/AllocList, StoreIndex, or inout param store!
        let mut ptr_escapes_frame = false;
        'chk: for bb in &f.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::StoreLocal { name, val }
                        if ptr_vals.contains(val) && inout_param_map.contains_key(name) =>
                    {
                        ptr_escapes_frame = true;
                        break 'chk;
                    }
                    MirInst::MemStore { val, .. }
                    | MirInst::FieldStore { val, .. }
                    | MirInst::StoreIndex { val, .. }
                        if ptr_vals.contains(val) =>
                    {
                        ptr_escapes_frame = true;
                        break 'chk;
                    }
                    MirInst::AllocRecord { fields, .. }
                        if fields.iter().any(|(_, fv)| ptr_vals.contains(fv)) =>
                    {
                        ptr_escapes_frame = true;
                        break 'chk;
                    }
                    MirInst::AllocTuple { elems, .. } | MirInst::AllocList { elems, .. }
                        if elems.iter().any(|ev| ptr_vals.contains(ev)) =>
                    {
                        ptr_escapes_frame = true;
                        break 'chk;
                    }
                    MirInst::AllocEnum { fields, .. }
                        if fields.iter().any(|fv| ptr_vals.contains(fv)) =>
                    {
                        ptr_escapes_frame = true;
                        break 'chk;
                    }
                    _ => {}
                }
            }
            if let MirTerminator::Return(Some(rv)) = &bb.term
                && ptr_vals.contains(rv)
            {
                ptr_escapes_frame = true;
                break 'chk;
            }
        }
        if !ptr_escapes_frame {
            res.insert(lname.clone());
        }
    }
    res
}

/// Emit entry-block stack out-buffers (`%sret_{dst}`) for every `PodSret` `Call`/`MethodCall`
/// inside `f`, returning `dst -> sret_reg_name`.
pub(crate) fn emit_pod_sret_call_slots(
    emitted_blocks: &[&BasicBlock],
    sigs: &BTreeMap<String, FnSig>,
    val_ty_names: &BTreeMap<MirVal, String>,
    uses_taut_rt: bool,
    out: &mut String,
) -> BTreeMap<MirVal, String> {
    let mut slots: BTreeMap<MirVal, String> = BTreeMap::new();
    for &bb in emitted_blocks {
        for inst in &bb.insts {
            let (dst, kind) = match inst {
                MirInst::Call { dst, callee, .. } => {
                    let Some(k) = sigs.get(callee).and_then(|s| s.pod_sret.as_ref()) else {
                        continue;
                    };
                    (*dst, k)
                }
                MirInst::MethodCall {
                    dst,
                    receiver,
                    method,
                    ..
                } => {
                    let Some(msig) = resolve_method_sig(
                        sigs,
                        val_ty_names.get(receiver).map(String::as_str),
                        method,
                    ) else {
                        continue;
                    };
                    let Some(k) = msig.pod_sret.as_ref() else {
                        continue;
                    };
                    (*dst, k)
                }
                _ => continue,
            };
            let id = dst.0;
            let total_bytes = kind.slot_total_bytes(uses_taut_rt);
            let sret_reg = format!("%sret_{}", id);
            if uses_taut_rt {
                let raw = format!("%sretraw_{}", id);
                let z = format!("%sretz_{}", id);
                let c8 = format!("%sret8_{}", id);
                let _ = writeln!(
                    out,
                    "    {} = stack_slot.ptr<as0> {}, align 8",
                    raw, total_bytes
                );
                let _ = writeln!(out, "    {} = const.i64 0", z);
                let _ = writeln!(out, "    store {}, {}, align 8", raw, z);
                if matches!(
                    kind,
                    PodSretKind::OptionPod { .. } | PodSretKind::ResultPodScalarErr { .. }
                ) {
                    let c24 = format!("%sret24_{}", id);
                    let rhp = format!("%sretrh_{}", id);
                    let _ = writeln!(out, "    {} = const.i64 24", c24);
                    let _ = writeln!(out, "    {} = ptr_add.ptr<as0> {}, {}", rhp, raw, c24);
                    let _ = writeln!(out, "    store {}, {}, align 8", rhp, z);
                }
                let _ = writeln!(out, "    {} = const.i64 8", c8);
                let _ = writeln!(out, "    {} = ptr_add.ptr<as0> {}, {}", sret_reg, raw, c8);
            } else {
                let _ = writeln!(
                    out,
                    "    {} = stack_slot.ptr<as0> {}, align 8",
                    sret_reg, total_bytes
                );
            }
            slots.insert(dst, sret_reg);
        }
    }
    slots
}

/// Emit the copy-out sequence into `%sret_out` inside a `PodSret` callee right before
/// `emit_before_term_drops` / `emit_exit_frees` / `ret`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_pod_sret_copy_out(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    split_counter: &mut usize,
    tail_blk_id: u32,
    kind: &PodSretKind,
    rco: &str,
    uses_taut_rt: bool,
) {
    let copy_fields = |out: &mut String,
                       nt: &mut dyn FnMut(&str) -> String,
                       src_ptr: &str,
                       dst_ptr: &str,
                       field_scalars: &[KirScalar]| {
        for (fi, &fsc) in field_scalars.iter().enumerate() {
            let off = nt("sro");
            let sp = nt("srp");
            let sv = nt("srv");
            let dp = nt("swp");
            let _ = writeln!(out, "    {} = const.i64 {}", off, fi * 8);
            let _ = writeln!(out, "    {} = ptr_add.ptr<as0> {}, {}", sp, src_ptr, off);
            let _ = writeln!(
                out,
                "    {} = load.{} {}, align {}",
                sv,
                fsc.kir_name(),
                sp,
                fsc.align()
            );
            let _ = writeln!(out, "    {} = ptr_add.ptr<as0> {}, {}", dp, dst_ptr, off);
            let _ = writeln!(out, "    store {}, {}, align {}", dp, sv, fsc.align());
        }
    };

    match kind {
        PodSretKind::PodRecord { field_scalars, .. } => {
            copy_fields(body_out, next_tmp, rco, "%sret_out", field_scalars);
        }
        PodSretKind::OptionPod {
            field_scalars,
            some_tag,
            ..
        } => {
            let sid = *split_counter;
            *split_counter += 1;
            let some_lbl = format!("sret_some_{}_{}", tail_blk_id, sid);
            let none_lbl = format!("sret_none_{}_{}", tail_blk_id, sid);
            let done_lbl = format!("sret_done_{}_{}", tail_blk_id, sid);
            let stag = next_tmp("stag");
            let swant = next_tmp("swant");
            let sis = next_tmp("sis");
            let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", stag, rco);
            let _ = writeln!(body_out, "    store %sret_out, {}, align 8", stag);
            let _ = writeln!(body_out, "    {} = const.i64 {}", swant, some_tag);
            let _ = writeln!(body_out, "    {} = icmp.eq.i1 {}, {}", sis, stag, swant);
            let _ = writeln!(
                body_out,
                "    br {}, {}(), {}()",
                sis, some_lbl, none_lbl
            );
            let _ = writeln!(body_out, "{}():", some_lbl);
            let sc8 = next_tmp("sc8");
            let ssp = next_tmp("ssp");
            let ssrc = next_tmp("ssrc");
            let sroff = next_tmp("sroff");
            let sdst = next_tmp("sdst");
            let sdp = next_tmp("sdp");
            let _ = writeln!(body_out, "    {} = const.i64 8", sc8);
            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", ssp, rco, sc8);
            let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", ssrc, ssp);
            let _ = writeln!(
                body_out,
                "    {} = const.i64 {}",
                sroff,
                kind.rec_offset_from_sret(uses_taut_rt)
            );
            let _ = writeln!(
                body_out,
                "    {} = ptr_add.ptr<as0> %sret_out, {}",
                sdst, sroff
            );
            copy_fields(body_out, next_tmp, &ssrc, &sdst, field_scalars);
            let _ = writeln!(
                body_out,
                "    {} = ptr_add.ptr<as0> %sret_out, {}",
                sdp, sc8
            );
            let _ = writeln!(body_out, "    store {}, {}, align 8", sdp, sdst);
            let _ = writeln!(body_out, "    jmp {}()", done_lbl);
            let _ = writeln!(body_out, "{}():", none_lbl);
            let sn8 = next_tmp("sn8");
            let snp = next_tmp("snp");
            let snz = next_tmp("snz");
            let _ = writeln!(body_out, "    {} = const.i64 8", sn8);
            let _ = writeln!(
                body_out,
                "    {} = ptr_add.ptr<as0> %sret_out, {}",
                snp, sn8
            );
            let _ = writeln!(body_out, "    {} = const.i64 0", snz);
            let _ = writeln!(body_out, "    store {}, {}, align 8", snp, snz);
            let _ = writeln!(body_out, "    jmp {}()", done_lbl);
            let _ = writeln!(body_out, "{}():", done_lbl);
        }
        PodSretKind::ResultPodScalarErr {
            field_scalars,
            ok_tag,
            err_scalar,
            ..
        } => {
            let sid = *split_counter;
            *split_counter += 1;
            let ok_lbl = format!("sret_ok_{}_{}", tail_blk_id, sid);
            let err_lbl = format!("sret_err_{}_{}", tail_blk_id, sid);
            let done_lbl = format!("sret_done_{}_{}", tail_blk_id, sid);
            let stag = next_tmp("stag");
            let swant = next_tmp("swant");
            let sis = next_tmp("sis");
            let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", stag, rco);
            let _ = writeln!(body_out, "    store %sret_out, {}, align 8", stag);
            let _ = writeln!(body_out, "    {} = const.i64 {}", swant, ok_tag);
            let _ = writeln!(body_out, "    {} = icmp.eq.i1 {}, {}", sis, stag, swant);
            let _ = writeln!(body_out, "    br {}, {}(), {}()", sis, ok_lbl, err_lbl);
            let _ = writeln!(body_out, "{}():", ok_lbl);
            let sc8 = next_tmp("sc8");
            let ssp = next_tmp("ssp");
            let ssrc = next_tmp("ssrc");
            let sroff = next_tmp("sroff");
            let sdst = next_tmp("sdst");
            let sdp = next_tmp("sdp");
            let _ = writeln!(body_out, "    {} = const.i64 8", sc8);
            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", ssp, rco, sc8);
            let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", ssrc, ssp);
            let _ = writeln!(
                body_out,
                "    {} = const.i64 {}",
                sroff,
                kind.rec_offset_from_sret(uses_taut_rt)
            );
            let _ = writeln!(
                body_out,
                "    {} = ptr_add.ptr<as0> %sret_out, {}",
                sdst, sroff
            );
            copy_fields(body_out, next_tmp, &ssrc, &sdst, field_scalars);
            let _ = writeln!(
                body_out,
                "    {} = ptr_add.ptr<as0> %sret_out, {}",
                sdp, sc8
            );
            let _ = writeln!(body_out, "    store {}, {}, align 8", sdp, sdst);
            let _ = writeln!(body_out, "    jmp {}()", done_lbl);
            let _ = writeln!(body_out, "{}():", err_lbl);
            let se8 = next_tmp("se8");
            let sesp = next_tmp("sesp");
            let sev = next_tmp("sev");
            let sedp = next_tmp("sedp");
            let _ = writeln!(body_out, "    {} = const.i64 8", se8);
            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", sesp, rco, se8);
            let _ = writeln!(
                body_out,
                "    {} = load.{} {}, align {}",
                sev,
                err_scalar.kir_name(),
                sesp,
                err_scalar.align()
            );
            let _ = writeln!(
                body_out,
                "    {} = ptr_add.ptr<as0> %sret_out, {}",
                sedp, se8
            );
            let _ = writeln!(
                body_out,
                "    store {}, {}, align {}",
                sedp,
                sev,
                err_scalar.align()
            );
            let _ = writeln!(body_out, "    jmp {}()", done_lbl);
            let _ = writeln!(body_out, "{}():", done_lbl);
        }
    }
}

/// Extend `stack_only_flat_vals` with all `PodSret` call results, stack-only flat-POD
/// `AllocEnum`s, and their transitively unwrapped `EnumFieldLoad`s / stack-only locals /
/// `FieldStore`s so `drop_ir` and `rec_rc` emit ZERO `@__kova_drop_flat_shell`, ZERO
/// `@__kova_drop_enum_*`, and ZERO `@kova_taut_rec_rc_inc`.
///
/// Soundness invariant: EVERY `MirVal` placed in `stack_only_flat_vals` MUST be guaranteed
/// stack-allocated or static `.rodata` with ZERO heap allocation, ZERO custom `Drop`, and
/// ZERO RC-managed children — so `rec_rc` never skips `rc_inc` / `drop` on a heap-allocated
/// or RC-bearing enum/record (e.g., `Option[MatchAlt]` where `MatchAlt` holds `List[PatId]`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn extend_stack_only_flat_vals_with_pod_sret(
    f: &MirFunction,
    sigs: &BTreeMap<String, FnSig>,
    val_tys: &BTreeMap<MirVal, KirScalar>,
    val_ty_names: &BTreeMap<MirVal, String>,
    escaped_vals: &BTreeSet<MirVal>,
    disallowed_loop_agg_slots: &BTreeSet<MirVal>,
    dead_return_enum_allocs: &BTreeSet<MirVal>,
    record_drop_graph: &super::drop_ir::RecordDropGraph,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    stack_only_flat_vals: &mut BTreeSet<MirVal>,
) {
    // 1. Seed all `PodSret` Call / MethodCall results.
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::Call { dst, callee, .. }
                    if sigs.get(callee).is_some_and(|s| s.pod_sret.is_some()) =>
                {
                    stack_only_flat_vals.insert(*dst);
                }
                MirInst::MethodCall {
                    dst,
                    receiver,
                    method,
                    ..
                } if resolve_method_sig(
                    sigs,
                    val_ty_names.get(receiver).map(String::as_str),
                    method,
                )
                .is_some_and(|s| s.pod_sret.is_some()) =>
                {
                    stack_only_flat_vals.insert(*dst);
                }
                _ => {}
            }
        }
    }

    // 2. Propagate through stack-only flat-POD `AllocEnum`, `EnumFieldLoad`, `FieldStore`, and
    //    locals that ONLY receive `stack_only_flat_vals` (and are not non-inplace-inout params).
    let param_names: BTreeSet<&str> = f.params.iter().map(|(n, _)| n.as_str()).collect();
    let mut changed = true;
    while changed {
        changed = false;
        // Identify locals whose EVERY `StoreLocal` (and inout writeback) is strictly stack-only.
        let mut local_stores: BTreeMap<&str, Vec<MirVal>> = BTreeMap::new();
        let mut local_bad: BTreeSet<&str> = param_names.clone();
        for bb in &f.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::StoreLocal { name, val } => {
                        local_stores.entry(name.as_str()).or_default().push(*val);
                    }
                    MirInst::Call { dst, callee, .. } => {
                        if let Some(pairs) = f.call_inout_writebacks.get(dst) {
                            let csig = sigs.get(callee);
                            for (ai, sn) in pairs {
                                if !csig.is_some_and(|s| {
                                    s.param_is_non_escaping_inplace_inout(*ai)
                                }) {
                                    local_bad.insert(sn.as_str());
                                }
                            }
                        }
                    }
                    MirInst::MethodCall {
                        dst,
                        receiver,
                        method,
                        inout_slot,
                        inout_field,
                        ..
                    } => {
                        let msig = resolve_method_sig(
                            sigs,
                            val_ty_names.get(receiver).map(String::as_str),
                            method,
                        );
                        if let Some(sn) = inout_slot
                            && !msig.is_some_and(|s| s.param_is_non_escaping_inplace_inout(0))
                        {
                            local_bad.insert(sn.as_str());
                        }
                        if let Some((sn, _)) = inout_field {
                            local_bad.insert(sn.as_str());
                        }
                        if let Some(pairs) = f.call_inout_writebacks.get(dst) {
                            for (ai, sn) in pairs {
                                if !msig.is_some_and(|s| {
                                    s.param_is_non_escaping_inplace_inout(*ai)
                                }) {
                                    local_bad.insert(sn.as_str());
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        let stack_only_locals: BTreeSet<&str> = local_stores
            .iter()
            .filter(|(lname, vals)| {
                !local_bad.contains(*lname)
                    && !vals.is_empty()
                    && vals.iter().all(|v| stack_only_flat_vals.contains(v))
            })
            .map(|(lname, _)| *lname)
            .collect();

        for bb in &f.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::AllocEnum { dst, fields, .. }
                        if !fields.is_empty()
                            && !escaped_vals.contains(dst)
                            && !disallowed_loop_agg_slots.contains(dst)
                            && !dead_return_enum_allocs.contains(dst) =>
                    {
                        let tn = val_ty_names.get(dst).map(String::as_str);
                        let is_flat_enum = !super::moving_enum::ty_has_custom_drop(tn, meta)
                            && record_drop_graph
                                .enum_drop_key_for(tn)
                                .is_none_or(|ek| record_drop_graph.enum_is_flat_pod_only(&ek));
                        let all_fields_stack_only = fields.iter().all(|fv| {
                            val_tys.get(fv) != Some(&KirScalar::Ptr)
                                || stack_only_flat_vals.contains(fv)
                        });
                        if is_flat_enum
                            && all_fields_stack_only
                            && stack_only_flat_vals.insert(*dst)
                        {
                            changed = true;
                        }
                    }
                    MirInst::EnumFieldLoad { dst, target, .. }
                        if stack_only_flat_vals.contains(target)
                            && val_tys.get(dst) == Some(&KirScalar::Ptr) =>
                    {
                        // Defense-in-depth: NEVER mark an RC-managed payload (CoW List/Text/Map,
                        // droppable record with RC fields, droppable enum, or custom-Drop type)
                        // as stack-only/immortal even if `target` was only ever assigned `None`.
                        let dst_tn = val_ty_names.get(dst).map(String::as_str);
                        let payload_is_non_rc = dst_tn.is_some()
                            && !super::record_cow::is_cow_rc_ty(dst_tn, flat_pod_enabled, meta)
                            && record_drop_graph.descriptor_for(dst_tn).is_none()
                            && record_drop_graph.enum_drop_key_for(dst_tn).is_none()
                            && !super::moving_enum::ty_has_custom_drop(dst_tn, meta);
                        if payload_is_non_rc && stack_only_flat_vals.insert(*dst) {
                            changed = true;
                        }
                    }
                    MirInst::FieldStore { dst, target, .. }
                        if stack_only_flat_vals.contains(target) =>
                    {
                        if stack_only_flat_vals.insert(*dst) {
                            changed = true;
                        }
                    }
                    MirInst::LoadLocal { dst, name, .. }
                        if stack_only_locals.contains(name.as_str()) =>
                    {
                        if stack_only_flat_vals.insert(*dst) {
                            changed = true;
                        }
                    }
                    _ => {}
                }
            }
        }
    }
}
