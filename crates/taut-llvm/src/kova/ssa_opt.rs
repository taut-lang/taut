//! High-Leverage SSA, Diamond If-Conversion, Scalar Unboxing & Memory-Hygiene Analyses
//! for the Taut -> Kova KIR v0.1 Lowering Pipeline.
//!
//! All analyses in this module are strictly fail-closed and preserve Taut's exact value,
//! MVS copy-on-write, and checked-overflow semantics:
//! 1. `compute_unboxed_scalar_records`: unboxes single-word `Int` POD records (e.g. `Rng`)
//!    into pure `i64` scalars with zero heap allocations.
//! 2. `compute_dead_return_fns`: identifies internal functions whose boxed return values
//!    (e.g. `Map.remove -> Option[V]`) are unused at every reachable callsite.
//! 3. `compute_field_store_reclaim_sites`: detects fresh-buffer overwrites on `inout` record
//!    fields (e.g. `Map.rehash` replacing `self.ctrl`/`self.buckets`) for safe `rc_dec`.
//! 4. `compute_inline_pod_allocs`: eliminates temporary stack slots on `AllocRecord`s flowing
//!    solely into `flat_pod_push` or uniquely owned flat-POD `StoreIndex` (plus dead self-copy
//!    field elision when writing back unchanged fields from a borrowed flat-POD load).
//! 5. `build_block_chains`: absorbs pure non-trapping `if`/`if-else` diamonds into branchless
//!    KIR `select` instructions and chains single-predecessor linear continuations.
//! 6. `compute_ssa_locals`: promotes read-only params, arm-private temps, single-chain locals,
//!    and textually-ordered dominated single-store locals directly to KIR SSA registers
//!    (avoiding redundant `stack_slot`s in large functions).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use taut_mir::{BasicBlock, BlockId, MirFunction, MirInst, MirTerminator, MirVal};

use super::analysis::flat_pod_list_words_if_enabled;
use super::prep::KovaProgramMeta;
use super::types::*;
use super::validate::is_non_escaping_readonly_sig;

/// One step in a fused linear emission chain produced by `build_block_chains`.
#[derive(Debug, Clone)]
pub(crate) enum ChainStep {
    /// Emit all instructions of original MIR basic block `bid`.
    Block(BlockId),
    /// Absorb a pure, non-trapping diamond (`if cond { then_bb } [else { else_bb }]`)
    /// directly into KIR `select` instructions updating `live_written`.
    SelectDiamond {
        cond: MirVal,
        invert_cond: bool,
        then_bb: BlockId,
        else_bb: Option<BlockId>,
        live_written: Vec<String>,
        /// Subset of `live_written` that MUST load/read their prior value before the diamond
        /// (either read inside an arm before being written, or only written in one arm).
        needs_old_val: BTreeSet<String>,
    },
}

/// Fused linear basic-block chain rooted at `head_bb`.
#[derive(Debug, Clone)]
pub(crate) struct BlockChain {
    pub(crate) head_bb: BlockId,
    pub(crate) steps: Vec<ChainStep>,
    /// Last `MirBlock` in `steps` whose terminator provides the chain's outgoing edges,
    /// unless `override_jump` is set (when the chain ended in a `SelectDiamond` whose
    /// `join_bb` had external predecessors and could not be absorbed).
    pub(crate) tail_block: BlockId,
    pub(crate) override_jump: Option<BlockId>,
}

/// Complete block-chain plan for a single MIR function.
#[derive(Debug, Default)]
pub(crate) struct BlockChainPlan {
    /// Ordered list of fused chains in emission order.
    pub(crate) chains: Vec<BlockChain>,
    /// All original MIR blocks absorbed into some chain (as non-head continuation or diamond arm).
    pub(crate) absorbed_blocks: BTreeSet<BlockId>,
    /// Map from `head_bb` -> index in `chains`.
    pub(crate) head_to_chain: BTreeMap<BlockId, usize>,
}

/// SSA promotion mode for a non-escaping, non-`inout` local variable.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum SsaLocalMode {
    /// Never read or written outside absorbed diamond arms (e.g. swap temp `let t = a`).
    DeadOrArmPrivate,
    /// Non-`inout` function parameter never reassigned in reachable code (`%p{pi}`).
    ReadOnlyParam(usize),
    /// All reads and writes occur inside a single fused chain, starting with a write.
    SingleChain(usize),
    /// Written exactly once (in a `ChainStep::Block` of `def_chain`), every read in `def_chain`
    /// appears after that write, and every other reading chain is strictly dominated by AND
    /// emitted textually after `def_chain`.
    DominatedSingleStore(usize),
}

/// Plan for zero-slot inline flat-POD `AllocRecord` emission (`push` and `StoreIndex`).
#[derive(Debug, Default)]
pub(crate) struct InlinePodPlan {
    /// `AllocRecord.dst` -> ordered field `MirVal`s (`slot 0..nwords`) for records whose ONLY use
    /// is a flat-POD `push` (when `nwords <= 6`) or a uniquely owned flat-POD `StoreIndex`.
    pub(crate) inline_alloc_fields: BTreeMap<MirVal, Vec<MirVal>>,
    /// For a uniquely owned flat-POD `StoreIndex` writing an inline `AllocRecord`, records the
    /// field slot indices (`0..nwords`) that copy `xs[j].field_w` back into the exact same
    /// `xs[j].field_w` without any intervening mutation (provable dead self-copy no-op!).
    pub(crate) store_index_skip_words: BTreeMap<(BlockId, usize), BTreeSet<usize>>,
    /// `FieldLoad.dst`s whose ONLY use in the entire function was a skipped dead self-copy word
    /// in `store_index_skip_words` (safe to omit emitting the dead `load` entirely!).
    pub(crate) dead_field_loads: BTreeSet<MirVal>,
}

/// Returns `true` if `ty_name` names a record in `unboxed_scalar_records`.
pub(crate) fn is_unboxed_scalar_rec(ty_name: &str, unboxed: &BTreeSet<String>) -> bool {
    let trimmed = ty_name.trim();
    if trimmed.is_empty() {
        return false;
    }
    let clean = strip_type_generics(trimmed);
    unboxed.contains(trimmed) || unboxed.contains(&clean)
}

/// Module-wide fail-closed analysis deciding which single-word `i64` scalar POD records `R`
/// (e.g., `record Rng { state Int }`) can be unboxed directly to `i64` with ZERO heap allocation.
pub(crate) fn compute_unboxed_scalar_records(
    funcs: &[&MirFunction],
    inferred_funcs: &[(
        BTreeMap<MirVal, KirScalar>,
        BTreeMap<String, KirScalar>,
        BTreeMap<MirVal, String>,
        BTreeMap<String, String>,
    )],
    sigs: &BTreeMap<String, FnSig>,
    layouts: &LayoutTables,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
) -> BTreeSet<String> {
    let mut enabled: BTreeSet<String> = BTreeSet::new();
    if !uses_taut_rt {
        return enabled;
    }
    let Some(m) = meta else {
        return enabled;
    };

    for (rname, &nwords) in &m.flat_pod_records {
        if nwords != 1 {
            continue;
        }
        let clean = strip_type_generics(rname);
        if m.c_repr_records.contains(rname)
            || m.c_repr_records.contains(&clean)
            || flat_pod_enabled.contains(rname)
            || flat_pod_enabled.contains(&clean)
            || layouts.int_scalar_types.contains(&clean)
        {
            continue;
        }
        let Some(fields) = layouts.record_fields.get(&clean) else {
            continue;
        };
        if fields.len() != 1 || fields[0].1.is_empty() {
            continue;
        }
        if layouts.scalar_for_type_name(&fields[0].1) == KirScalar::I64 {
            enabled.insert(clean);
        }
    }
    if enabled.is_empty() {
        return enabled;
    }

    let match_rec = |tn: &str, en: &BTreeSet<String>| -> Option<String> {
        let clean = strip_type_generics(tn);
        if en.contains(&clean) {
            Some(clean)
        } else {
            None
        }
    };

    // Never unbox records crossing `extern "C"`, `@ffi.export`, or `main` boundaries.
    for (eparams, eret) in m.extern_fns.values() {
        for p in eparams {
            if let Some(r) = match_rec(p, &enabled) {
                enabled.remove(&r);
            }
            if let Some(inner) = p
                .trim()
                .strip_prefix("Ptr[")
                .or_else(|| p.trim().strip_prefix("MutPtr["))
                .and_then(|s| s.strip_suffix(']'))
            {
                if let Some(r) = match_rec(inner, &enabled) {
                    enabled.remove(&r);
                }
            }
        }
        if let Some(rt) = eret {
            if let Some(r) = match_rec(rt, &enabled) {
                enabled.remove(&r);
            }
        }
    }
    for f in funcs {
        if f.name == "main" || m.ffi_exports.contains_key(&f.name) {
            for (_, ptn) in &f.params {
                if let Some(r) = match_rec(ptn, &enabled) {
                    enabled.remove(&r);
                }
            }
            if let Some(r) = match_rec(&f.ret_ty, &enabled) {
                enabled.remove(&r);
            }
        }
    }

    let mut changed = true;
    while changed && !enabled.is_empty() {
        changed = false;
        let mut to_remove: Vec<String> = Vec::new();
        for (fi, f) in funcs.iter().enumerate() {
            let (_, _, val_ty_names, local_ty_names) = &inferred_funcs[fi];
            let val_rec = |v: &MirVal, en: &BTreeSet<String>| -> Option<String> {
                val_ty_names.get(v).and_then(|tn| match_rec(tn, en))
            };
            // Reject any record inside a generic wrapper like `List[R]`, `Option[R]`, `Tuple[..., R]`, `Ptr[R]`.
            for tn in val_ty_names.values().chain(local_ty_names.values()) {
                if tn.contains('[') || tn.starts_with('(') {
                    for r in &enabled {
                        if tn.contains(r.as_str()) {
                            to_remove.push(r.clone());
                        }
                    }
                }
            }
            let mut val_local_origin: BTreeMap<MirVal, String> = BTreeMap::new();
            let mut val_use_counts: BTreeMap<MirVal, usize> = BTreeMap::new();
            for bb in &f.blocks {
                for inst in &bb.insts {
                    if let MirInst::LoadLocal { dst, name, .. } = inst {
                        val_local_origin.insert(*dst, name.clone());
                    }
                    visit_inst_uses(inst, |v| {
                        *val_use_counts.entry(v).or_insert(0) += 1;
                    });
                }
                visit_term_uses(&bb.term, |v| {
                    *val_use_counts.entry(v).or_insert(0) += 1;
                });
            }

            for bb in &f.blocks {
                for (ii, inst) in bb.insts.iter().enumerate() {
                    match inst {
                        MirInst::AllocRecord { record, fields, .. } => {
                            if let Some(r) = match_rec(record, &enabled) {
                                if fields.len() != 1 {
                                    to_remove.push(r);
                                }
                            }
                            for (_, fv) in fields {
                                if let Some(r) = val_rec(fv, &enabled) {
                                    to_remove.push(r);
                                }
                            }
                        }
                        MirInst::AllocTuple { elems, .. } | MirInst::AllocList { elems, .. } => {
                            for e in elems {
                                if let Some(r) = val_rec(e, &enabled) {
                                    to_remove.push(r);
                                }
                            }
                        }
                        MirInst::AllocEnum { fields, .. } => {
                            for fv in fields {
                                if let Some(r) = val_rec(fv, &enabled) {
                                    to_remove.push(r);
                                }
                            }
                        }
                        MirInst::FieldStore { dst, target, val, .. } => {
                            if let Some(r) = val_rec(val, &enabled) {
                                to_remove.push(r);
                            }
                            if let Some(r) = val_rec(target, &enabled) {
                                // Value semantics check: `target` must only be used by this `FieldStore`,
                                // and `dst` must immediately be written back via `StoreLocal` (or not rely
                                // on in-place pointer aliasing through `target`).
                                let target_uses = val_use_counts.get(target).copied().unwrap_or(0);
                                let next_writes_back = matches!(
                                    bb.insts.get(ii + 1),
                                    Some(MirInst::StoreLocal { val: sv, .. }) if sv == dst
                                );
                                if target_uses > 1 || !next_writes_back {
                                    to_remove.push(r);
                                }
                            }
                        }
                        MirInst::FieldLoad { target, field, .. } => {
                            if let Some(r) = val_rec(target, &enabled) {
                                let ok = layouts
                                    .record_fields
                                    .get(&r)
                                    .is_some_and(|fs| fs.len() == 1 && fs[0].0 == *field);
                                if !ok {
                                    to_remove.push(r);
                                }
                            }
                        }
                        MirInst::AddrOfLocal { name, .. } => {
                            if let Some(tn) = local_ty_names.get(name) {
                                if let Some(r) = match_rec(tn, &enabled) {
                                    to_remove.push(r);
                                }
                            }
                        }
                        MirInst::StoreLocal { name, val } => {
                            let lrec = local_ty_names.get(name).and_then(|tn| match_rec(tn, &enabled));
                            let vrec = val_rec(val, &enabled);
                            if lrec != vrec {
                                if let Some(r) = lrec {
                                    to_remove.push(r);
                                }
                                if let Some(r) = vrec {
                                    to_remove.push(r);
                                }
                            }
                        }
                        MirInst::LoadIndex { dst, target, .. } => {
                            if let Some(r) = val_rec(dst, &enabled) {
                                to_remove.push(r);
                            }
                            if let Some(r) = val_rec(target, &enabled) {
                                to_remove.push(r);
                            }
                        }
                        MirInst::StoreIndex { val, .. } => {
                            if let Some(r) = val_rec(val, &enabled) {
                                to_remove.push(r);
                            }
                        }
                        MirInst::BinOp { lhs, rhs, .. } => {
                            if let Some(r) = val_rec(lhs, &enabled) {
                                to_remove.push(r);
                            }
                            if let Some(r) = val_rec(rhs, &enabled) {
                                to_remove.push(r);
                            }
                        }
                        MirInst::MemLoad { dst, ptr, .. } => {
                            if let Some(r) = val_rec(dst, &enabled) {
                                to_remove.push(r);
                            }
                            if let Some(r) = val_rec(ptr, &enabled) {
                                to_remove.push(r);
                            }
                        }
                        MirInst::MemStore { ptr, val, .. } => {
                            if let Some(r) = val_rec(ptr, &enabled) {
                                to_remove.push(r);
                            }
                            if let Some(r) = val_rec(val, &enabled) {
                                to_remove.push(r);
                            }
                        }
                        MirInst::Call { dst, callee, args, .. } => {
                            if let Some(csig) = sigs.get(callee) {
                                for (ai, a) in args.iter().enumerate() {
                                    if let Some(r) = val_rec(a, &enabled) {
                                        let p_ok = csig
                                            .param_ty_names
                                            .get(ai)
                                            .and_then(|ptn| match_rec(ptn, &enabled))
                                            .as_deref()
                                            == Some(r.as_str());
                                        if !p_ok {
                                            to_remove.push(r);
                                        }
                                    }
                                }
                                if let Some(r) = val_rec(dst, &enabled) {
                                    let r_ok = match_rec(&csig.ret_ty_name, &enabled).as_deref()
                                        == Some(r.as_str());
                                    if !r_ok {
                                        to_remove.push(r);
                                    }
                                }
                            } else {
                                for a in args {
                                    if let Some(r) = val_rec(a, &enabled) {
                                        to_remove.push(r);
                                    }
                                }
                                if let Some(r) = val_rec(dst, &enabled) {
                                    to_remove.push(r);
                                }
                            }
                        }
                        MirInst::MethodCall {
                            dst,
                            receiver,
                            method,
                            args,
                            inout_slot,
                            ..
                        } => {
                            let recv_tn = val_ty_names.get(receiver).map(String::as_str);
                            if let Some(r) = val_rec(receiver, &enabled) {
                                let msig_opt = resolve_method_sig(sigs, recv_tn, method);
                                let ok = msig_opt.is_some_and(|msig| {
                                    let p0_ok = msig
                                        .param_ty_names
                                        .first()
                                        .and_then(|ptn| match_rec(ptn, &enabled))
                                        .as_deref()
                                        == Some(r.as_str());
                                    let inout_ok = !msig.inout_indices.contains(&0)
                                        || inout_slot.is_some();
                                    p0_ok && inout_ok
                                });
                                if !ok {
                                    to_remove.push(r);
                                }
                            }
                            for a in args {
                                if let Some(r) = val_rec(a, &enabled) {
                                    to_remove.push(r);
                                }
                            }
                            if let Some(r) = val_rec(dst, &enabled) {
                                let msig_opt = resolve_method_sig(sigs, recv_tn, method);
                                let r_ok = msig_opt.is_some_and(|msig| {
                                    match_rec(&msig.ret_ty_name, &enabled).as_deref()
                                        == Some(r.as_str())
                                });
                                if !r_ok {
                                    to_remove.push(r);
                                }
                            }
                        }
                        _ => {}
                    }
                }
                // Disqualify if passed through block params or mismatched return signature
                match &bb.term {
                    MirTerminator::Return(Some(rv)) => {
                        let vrec = val_rec(rv, &enabled);
                        let rrec = sigs
                            .get(&f.name)
                            .and_then(|s| match_rec(&s.ret_ty_name, &enabled));
                        if vrec != rrec {
                            if let Some(r) = vrec {
                                to_remove.push(r);
                            }
                            if let Some(r) = rrec {
                                to_remove.push(r);
                            }
                        }
                    }
                    MirTerminator::Jump { args, .. } => {
                        for a in args {
                            if let Some(r) = val_rec(a, &enabled) {
                                to_remove.push(r);
                            }
                        }
                    }
                    MirTerminator::Branch {
                        then_args,
                        else_args,
                        ..
                    } => {
                        for a in then_args.iter().chain(else_args.iter()) {
                            if let Some(r) = val_rec(a, &enabled) {
                                to_remove.push(r);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        for r in to_remove {
            if enabled.remove(&r) {
                changed = true;
            }
        }
    }
    enabled
}

/// Interprocedural fail-closed analysis identifying internal pointer-returning functions
/// whose return value is NEVER used at any reachable callsite (e.g., `Map.remove` when all
/// callers discard `Option[V]`), allowing direct-return `AllocEnum`s to skip heap allocation.
pub(crate) fn compute_dead_return_fns(
    funcs: &[&MirFunction],
    inferred_funcs: &[(
        BTreeMap<MirVal, KirScalar>,
        BTreeMap<String, KirScalar>,
        BTreeMap<MirVal, String>,
        BTreeMap<String, String>,
    )],
    sigs: &BTreeMap<String, FnSig>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
) -> BTreeSet<String> {
    let mut candidates: BTreeSet<String> = BTreeSet::new();
    if !uses_taut_rt {
        return candidates;
    }
    for f in funcs {
        if f.name == "main" {
            continue;
        }
        if meta.is_some_and(|m| m.ffi_exports.contains_key(&f.name)) {
            continue;
        }
        if sigs.get(&f.name).is_some_and(|s| s.ret == KirRet::Scalar(KirScalar::Ptr)) {
            candidates.insert(f.name.clone());
        }
    }
    if candidates.is_empty() {
        return candidates;
    }

    let mut called_at_least_once: BTreeSet<String> = BTreeSet::new();
    for (fi, f) in funcs.iter().enumerate() {
        let (_, _, val_ty_names, _) = &inferred_funcs[fi];
        let mut const_texts: BTreeMap<MirVal, String> = BTreeMap::new();
        let mut used_vals: BTreeSet<MirVal> = BTreeSet::new();
        for bb in &f.blocks {
            for inst in &bb.insts {
                if let MirInst::ConstText { dst, val } = inst {
                    const_texts.insert(*dst, val.clone());
                }
                visit_inst_uses(inst, |v| {
                    used_vals.insert(v);
                });
            }
            visit_term_uses(&bb.term, |v| {
                used_vals.insert(v);
            });
        }
        for bb in &f.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::Call { dst, callee, args, .. } => {
                        if matches!(callee.as_str(), "__make_closure" | "__kova_fn_ptr") {
                            if let Some(a0) = args.first()
                                && let Some(sym) = const_texts.get(a0)
                            {
                                candidates.remove(sym);
                            }
                        } else if candidates.contains(callee) {
                            called_at_least_once.insert(callee.clone());
                            if used_vals.contains(dst) {
                                candidates.remove(callee);
                            }
                        }
                    }
                    MirInst::MethodCall {
                        dst,
                        receiver,
                        method,
                        ..
                    } => {
                        let recv_tn = val_ty_names.get(receiver).map(String::as_str);
                        if let Some(msig) = resolve_method_sig(sigs, recv_tn, method) {
                            // Map `kir_name` back to the original MIR function name
                            if let Some((orig_name, _)) =
                                sigs.iter().find(|(_, s)| s.kir_name == msig.kir_name)
                            {
                                if candidates.contains(orig_name) {
                                    called_at_least_once.insert(orig_name.clone());
                                    if used_vals.contains(dst) {
                                        candidates.remove(orig_name);
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    candidates.retain(|n| called_at_least_once.contains(n));
    candidates
}

/// Collect `AllocEnum` `dst`s inside a `dead_return_fns` function whose ONLY use is
/// `MirTerminator::Return(Some(dst))`.
pub(crate) fn compute_dead_return_enum_allocs(
    f: &MirFunction,
    is_dead_return_fn: bool,
) -> BTreeSet<MirVal> {
    let mut out = BTreeSet::new();
    if !is_dead_return_fn {
        return out;
    }
    let mut non_return_uses: BTreeSet<MirVal> = BTreeSet::new();
    let mut return_uses: BTreeSet<MirVal> = BTreeSet::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            visit_inst_uses(inst, |v| {
                non_return_uses.insert(v);
            });
        }
        match &bb.term {
            MirTerminator::Return(Some(v)) => {
                return_uses.insert(*v);
            }
            other => {
                visit_term_uses(other, |v| {
                    non_return_uses.insert(v);
                });
            }
        }
    }
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::AllocEnum { dst, fields, .. } = inst
                && !fields.is_empty()
                && return_uses.contains(dst)
                && !non_return_uses.contains(dst)
            {
                out.insert(*dst);
            }
        }
    }
    out
}

/// Fail-closed per-site analysis identifying `FieldStore` instructions that overwrite a
/// `List` / `Bytes` record field where no un-`rc_inc`'d `FieldLoad` of that field can remain
/// live across the `FieldStore` (and the store is not an RMW writeback that already consumed
/// the old buffer). Safe to emit `kova_taut_rc_dec_if_rec_unique(orig_rec, oldf, new_val)`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_field_store_reclaim_sites(
    f: &MirFunction,
    layouts: &LayoutTables,
    sigs: &BTreeMap<String, FnSig>,
    val_ty_names: &BTreeMap<MirVal, String>,
    local_ty_names: &BTreeMap<String, String>,
    val_local_origin: &BTreeMap<MirVal, String>,
    field_rmw_call_dsts: &BTreeSet<MirVal>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
) -> BTreeSet<MirVal> {
    let mut out = BTreeSet::new();
    if !uses_taut_rt {
        return out;
    }
    let is_rc_buf = |tn: Option<&str>| -> bool {
        is_known_list_ty_name(tn)
            || flat_pod_list_words_if_enabled(tn, flat_pod_enabled, meta).is_some()
            || tn.is_some_and(|t| strip_type_generics(t) == "Bytes")
    };

    // 1. Collect every `FieldLoad` def site and every `__mir_rmw_*` local's live block/index span.
    let mut fl_defs: BTreeMap<MirVal, (BlockId, usize, String)> = BTreeMap::new();
    let mut rmw_spans: BTreeMap<String, (Option<BlockId>, usize, usize)> = BTreeMap::new();
    let mut record_rmw = |nm: &str, bid: BlockId, ii: usize| {
        if !nm.starts_with("__mir_rmw_") {
            return;
        }
        rmw_spans
            .entry(nm.to_string())
            .and_modify(|(bopt, lo, hi)| {
                if *bopt != Some(bid) {
                    *bopt = None;
                }
                *lo = (*lo).min(ii);
                *hi = (*hi).max(ii);
            })
            .or_insert((Some(bid), ii, ii));
    };
    for bb in &f.blocks {
        for (ii, inst) in bb.insts.iter().enumerate() {
            match inst {
                MirInst::FieldLoad { dst, field, .. } => {
                    fl_defs.insert(*dst, (bb.id, ii, field.clone()));
                }
                MirInst::StoreLocal { name, .. }
                | MirInst::LoadLocal { name, .. }
                | MirInst::StoreIndex { target: name, .. } => record_rmw(name, bb.id, ii),
                MirInst::MethodCall { inout_slot: Some(name), .. } => record_rmw(name, bb.id, ii),
                _ => {}
            }
        }
    }

    // 2. Classify each `FieldLoad` into:
    //    - always safe (exclusively consumed by non-`__mir_rmw_` RC-buf `StoreLocal`, which
    //      guaranteed `kova_taut_rc_inc` since `f` contains `FieldStore` -> `fn_has_mutation`),
    //    - block-locally unsafe on `(def_bb, field)` over `(def_ii, max_use_ii]` (strictly
    //      block-local read-only uses or block-local `__mir_rmw_*` update), or
    //    - globally unsafe for `field` across `f` (fail-closed fallback).
    let mut globally_unsafe_fields: BTreeSet<String> = BTreeSet::new();
    let mut block_unsafe_spans: BTreeMap<(BlockId, String), Vec<(usize, usize)>> = BTreeMap::new();
    // Per-FieldLoad tracking: (any_non_rc_store, block_local_ok, max_use_ii)
    let mut fl_state: BTreeMap<MirVal, (bool, bool, usize)> = BTreeMap::new();
    for (&fl, &(_, def_ii, _)) in &fl_defs {
        fl_state.insert(fl, (false, true, def_ii));
    }

    let mut note_fl_use = |v: MirVal, use_bb: BlockId, use_ii: usize, ro_ok: bool, rc_store_ok: bool, rmw_end: Option<usize>| {
        let Some(&(def_bb, _, _)) = fl_defs.get(&v) else {
            return;
        };
        let st = fl_state.get_mut(&v).unwrap();
        if rc_store_ok {
            return;
        }
        st.0 = true;
        if use_bb != def_bb || (!ro_ok && rmw_end.is_none()) {
            st.1 = false;
        } else {
            let end_i = rmw_end.unwrap_or(use_ii);
            st.2 = st.2.max(end_i);
        }
    };

    for bb in &f.blocks {
        for (ii, inst) in bb.insts.iter().enumerate() {
            match inst {
                MirInst::StoreLocal { name, val } => {
                    if fl_defs.contains_key(val) {
                        let tn = local_ty_names
                            .get(name)
                            .or_else(|| val_ty_names.get(val))
                            .map(String::as_str);
                        if !name.starts_with("__mir_rmw_") && is_rc_buf(tn) {
                            note_fl_use(*val, bb.id, ii, false, true, None);
                        } else if name.starts_with("__mir_rmw_") {
                            let rmw_end = rmw_spans.get(name).and_then(|&(bopt, _, hi)| {
                                if bopt == Some(bb.id) { Some(hi) } else { None }
                            });
                            note_fl_use(*val, bb.id, ii, false, false, rmw_end);
                        } else {
                            note_fl_use(*val, bb.id, ii, false, false, None);
                        }
                    }
                }
                MirInst::LoadIndex { target, index, .. } => {
                    note_fl_use(*target, bb.id, ii, true, false, None);
                    note_fl_use(*index, bb.id, ii, true, false, None);
                }
                MirInst::FieldLoad { target, .. }
                | MirInst::TupleLoad { target, .. }
                | MirInst::EnumFieldLoad { target, .. }
                | MirInst::EnumTagEq { target, .. } => {
                    note_fl_use(*target, bb.id, ii, true, false, None);
                }
                MirInst::BinOp { lhs, rhs, .. } => {
                    note_fl_use(*lhs, bb.id, ii, true, false, None);
                    note_fl_use(*rhs, bb.id, ii, true, false, None);
                }
                MirInst::UnaryOp { operand, .. } | MirInst::CastInt { operand, .. } => {
                    note_fl_use(*operand, bb.id, ii, true, false, None);
                }
                MirInst::Call { callee, args, .. } => {
                    let ro = is_readonly_builtin_name(callee)
                        || sigs.get(callee).is_some_and(is_non_escaping_readonly_sig);
                    for a in args {
                        note_fl_use(*a, bb.id, ii, ro, false, None);
                    }
                }
                MirInst::MethodCall { receiver, method, args, inout_slot, inout_field, .. } => {
                    let ro = inout_slot.is_none()
                        && inout_field.is_none()
                        && is_readonly_method_name(method);
                    note_fl_use(*receiver, bb.id, ii, ro, false, None);
                    for a in args {
                        note_fl_use(*a, bb.id, ii, ro, false, None);
                    }
                }
                _ => {
                    visit_inst_uses(inst, |v| note_fl_use(v, bb.id, ii, false, false, None));
                }
            }
        }
        visit_term_uses(&bb.term, |v| note_fl_use(v, bb.id, bb.insts.len(), false, false, None));
    }

    for (fl, &(non_rc_store, block_local_ok, max_use_ii)) in &fl_state {
        if !non_rc_store {
            continue;
        }
        let (def_bb, def_ii, ref field) = fl_defs[fl];
        if block_local_ok {
            block_unsafe_spans
                .entry((def_bb, field.clone()))
                .or_default()
                .push((def_ii, max_use_ii));
        } else {
            globally_unsafe_fields.insert(field.clone());
        }
    }

    // 3. Authorize every non-RMW `FieldStore` on a known RC COW field that has no live raw alias.
    for bb in &f.blocks {
        for (ii, inst) in bb.insts.iter().enumerate() {
            if let MirInst::FieldStore { dst, target, field, val } = inst {
                if globally_unsafe_fields.contains(field) {
                    continue;
                }
                if block_unsafe_spans
                    .get(&(bb.id, field.clone()))
                    .is_some_and(|spans| spans.iter().any(|&(d, u)| d < ii && ii <= u))
                {
                    continue;
                }
                if val_local_origin.get(val).is_some_and(|s| s.starts_with("__mir_rmw_"))
                    || field_rmw_call_dsts.contains(val)
                {
                    continue;
                }
                let rec_tn = val_ty_names.get(target).map(String::as_str);
                let field_tn = layouts.field_type_name(rec_tn, field);
                let val_tn = val_ty_names
                    .get(val)
                    .or_else(|| val_local_origin.get(val).and_then(|ln| local_ty_names.get(ln)))
                    .map(String::as_str);
                if is_rc_buf(field_tn.as_deref()) || (field_tn.is_none() && is_rc_buf(val_tn)) {
                    out.insert(*dst);
                }
            }
        }
    }
    out
}

/// Identify single-use non-escaping `AllocRecord`s whose ONLY consumer is a flat-POD `push`
/// (with `1 <= nwords <= 6`) or a uniquely owned flat-POD `StoreIndex` in the SAME basic block,
/// plus dead self-copy field indices on `StoreIndex` writing back unchanged fields from a
/// borrowed flat-POD `LoadIndex` of the exact same `(list_local, index_local)`.
pub(crate) fn compute_inline_pod_allocs(
    f: &MirFunction,
    val_ty_names: &BTreeMap<MirVal, String>,
    local_ty_names: &BTreeMap<String, String>,
    val_local_origin: &BTreeMap<MirVal, String>,
    escaped_vals: &BTreeSet<MirVal>,
    borrowed_flat_loads: &BTreeSet<MirVal>,
    unique_local_lists: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    unboxed_scalar_records: &BTreeSet<String>,
    layouts: &mut LayoutTables,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
) -> InlinePodPlan {
    let mut plan = InlinePodPlan::default();
    if !uses_taut_rt || flat_pod_enabled.is_empty() {
        return plan;
    }

    let mut total_uses: BTreeMap<MirVal, usize> = BTreeMap::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            visit_inst_uses(inst, |v| {
                *total_uses.entry(v).or_insert(0) += 1;
            });
        }
        visit_term_uses(&bb.term, |v| {
            *total_uses.entry(v).or_insert(0) += 1;
        });
    }

    for bb in &f.blocks {
        // Track intra-block borrowed flat loads (`o = xs[j]`) and FieldLoads from them
        // so we can detect provable dead self-copies (`xs[j] = Order { id = o.id, ... }`).
        // Keyed by `MirVal` -> `(list_local, idx_local)`.
        let mut borrowed_src_of_val: BTreeMap<MirVal, (String, String)> = BTreeMap::new();
        let mut borrowed_src_of_local: BTreeMap<String, (String, String)> = BTreeMap::new();
        // `FieldLoad.dst` -> `(list_local, idx_local, field_slot)`
        let mut field_load_origin: BTreeMap<MirVal, (String, String, usize)> = BTreeMap::new();
        // Candidate `AllocRecord`s defined in this block: `dst -> (nwords, ordered_fields)`
        let mut block_allocs: BTreeMap<MirVal, (usize, Vec<MirVal>)> = BTreeMap::new();

        for (ii, inst) in bb.insts.iter().enumerate() {
            match inst {
                MirInst::LoadIndex { dst, target, index, .. } => {
                    if borrowed_flat_loads.contains(dst)
                        && let Some(list_ln) = val_local_origin.get(target)
                        && let Some(idx_ln) = val_local_origin.get(index)
                    {
                        borrowed_src_of_val.insert(*dst, (list_ln.clone(), idx_ln.clone()));
                    }
                }
                MirInst::StoreLocal { name, val } => {
                    // Invalidate any borrowed origins whose list or index local just changed.
                    borrowed_src_of_val.retain(|_, (l, i)| l != name && i != name);
                    borrowed_src_of_local.retain(|k, (l, i)| k != name && l != name && i != name);
                    field_load_origin.retain(|_, (l, i, _)| l != name && i != name);
                    if let Some(src) = borrowed_src_of_val.get(val).cloned() {
                        borrowed_src_of_local.insert(name.clone(), src);
                    }
                }
                MirInst::LoadLocal { dst, name, .. } => {
                    if let Some(src) = borrowed_src_of_local.get(name).cloned() {
                        borrowed_src_of_val.insert(*dst, src);
                    }
                }
                MirInst::FieldLoad { dst, target, field, .. } => {
                    if let Some((l, idx)) = borrowed_src_of_val.get(target).cloned() {
                        let rec_tn = val_ty_names.get(target).map(String::as_str);
                        if let Ok(slot) = layouts.field_slot_checked(&f.name, rec_tn, field) {
                            field_load_origin.insert(*dst, (l, idx, slot));
                        }
                    }
                }
                MirInst::AllocRecord { dst, record, fields, .. } => {
                    if !escaped_vals.contains(dst)
                        && !is_unboxed_scalar_rec(record, unboxed_scalar_records)
                        && total_uses.get(dst).copied().unwrap_or(0) == 1
                    {
                        let nwords = layouts.record_word_count(record, fields);
                        if nwords >= 1 && nwords <= 6 && fields.len() == nwords {
                            let mut ordered: Vec<Option<MirVal>> = vec![None; nwords];
                            let mut ok = true;
                            for (fname, fv) in fields {
                                let slot = layouts.field_slot_for(Some(record), fname);
                                if slot < nwords && ordered[slot].is_none() {
                                    ordered[slot] = Some(*fv);
                                } else {
                                    ok = false;
                                    break;
                                }
                            }
                            if ok && ordered.iter().all(Option::is_some) {
                                block_allocs.insert(
                                    *dst,
                                    (nwords, ordered.into_iter().map(Option::unwrap).collect()),
                                );
                            }
                        }
                    }
                }
                MirInst::Call { callee, args, .. } if callee == "push" && args.len() == 2 => {
                    let list_tn = val_ty_names.get(&args[0]).map(String::as_str);
                    if let Some(nw) = flat_pod_list_words_if_enabled(list_tn, flat_pod_enabled, meta)
                        && let Some((anw, ordered)) = block_allocs.get(&args[1])
                        && *anw == nw
                    {
                        plan.inline_alloc_fields.insert(args[1], ordered.clone());
                    }
                    // Conservative invalidation of borrowed tracking on mutating calls
                    borrowed_src_of_val.clear();
                    borrowed_src_of_local.clear();
                    field_load_origin.clear();
                }
                MirInst::MethodCall {
                    receiver,
                    method,
                    args,
                    ..
                } if method == "push" && args.len() == 1 => {
                    let recv_tn = val_ty_names.get(receiver).map(String::as_str);
                    if let Some(nw) = flat_pod_list_words_if_enabled(recv_tn, flat_pod_enabled, meta)
                        && let Some((anw, ordered)) = block_allocs.get(&args[0])
                        && *anw == nw
                    {
                        plan.inline_alloc_fields.insert(args[0], ordered.clone());
                    }
                    borrowed_src_of_val.clear();
                    borrowed_src_of_local.clear();
                    field_load_origin.clear();
                }
                MirInst::StoreIndex { target, index, val, .. } => {
                    let target_tn = local_ty_names.get(target).map(String::as_str);
                    if unique_local_lists.contains(target)
                        && let Some(nw) =
                            flat_pod_list_words_if_enabled(target_tn, flat_pod_enabled, meta)
                        && let Some((anw, ordered)) = block_allocs.get(val)
                        && *anw == nw
                    {
                        plan.inline_alloc_fields.insert(*val, ordered.clone());
                        if let Some(idx_ln) = val_local_origin.get(index) {
                            let mut skip = BTreeSet::new();
                            for (w, fv) in ordered.iter().enumerate() {
                                if let Some((fl_list, fl_idx, fl_slot)) = field_load_origin.get(fv)
                                    && fl_list == target
                                    && fl_idx == idx_ln
                                    && *fl_slot == w
                                {
                                    skip.insert(w);
                                    if total_uses.get(fv).copied().unwrap_or(0) == 1 {
                                        plan.dead_field_loads.insert(*fv);
                                    }
                                }
                            }
                            if !skip.is_empty() {
                                plan.store_index_skip_words.insert((bb.id, ii), skip);
                            }
                        }
                    }
                    borrowed_src_of_val.retain(|_, (l, _)| l != target);
                    borrowed_src_of_local.retain(|_, (l, _)| l != target);
                    field_load_origin.retain(|_, (l, _, _)| l != target);
                }
                MirInst::Call { .. }
                | MirInst::MethodCall { .. }
                | MirInst::MemStore { .. }
                | MirInst::FieldStore { .. } => {
                    borrowed_src_of_val.clear();
                    borrowed_src_of_local.clear();
                    field_load_origin.clear();
                }
                _ => {}
            }
        }
    }
    plan
}

/// Checks whether a MIR block is strictly pure, non-trapping, small, and safe to speculate
/// inline as one arm of a KIR `select` diamond.
fn is_pure_diamond_arm(
    bb: &BasicBlock,
    val_tys: &BTreeMap<MirVal, KirScalar>,
    local_tys: &BTreeMap<String, KirScalar>,
    local_ty_names: &BTreeMap<String, String>,
    escaping_locals: &BTreeSet<String>,
    inout_param_map: &BTreeMap<String, usize>,
    checked_overflow: bool,
    uses_taut_rt: bool,
    val_use_blocks: &BTreeMap<MirVal, BTreeSet<BlockId>>,
) -> bool {
    if !bb.params.is_empty() || bb.insts.len() > 14 {
        return false;
    }
    for inst in &bb.insts {
        // No value defined inside an absorbed diamond arm may be referenced outside this block.
        if let Some(d) = inst_dst(inst)
            && val_use_blocks
                .get(&d)
                .is_some_and(|bs| bs.iter().any(|&b| b != bb.id))
        {
            return false;
        }
        match inst {
            MirInst::ConstInt { .. }
            | MirInst::ConstBool { .. }
            | MirInst::ConstFloat { .. }
            | MirInst::ConstUnit { .. }
            | MirInst::RcMove { .. } => {}
            MirInst::LoadLocal { name, .. } => {
                if escaping_locals.contains(name) || inout_param_map.contains_key(name) {
                    return false;
                }
            }
            MirInst::StoreLocal { name, .. } => {
                if escaping_locals.contains(name) || inout_param_map.contains_key(name) {
                    return false;
                }
                // Keep MVS CoW RC-increment paths strictly untouched by diamond speculation.
                let lty = local_tys.get(name).copied().unwrap_or(KirScalar::I64);
                if uses_taut_rt && lty == KirScalar::Ptr {
                    let tn = local_ty_names.get(name).map(String::as_str);
                    if is_known_list_ty_name(tn)
                        || tn.is_some_and(|t| strip_type_generics(t) == "Bytes")
                    {
                        return false;
                    }
                }
            }
            MirInst::UnaryOp { dst, op, operand, .. } => {
                if op == "Neg"
                    && val_tys.get(dst) != Some(&KirScalar::F64)
                    && val_tys.get(operand) != Some(&KirScalar::F64)
                    && checked_overflow
                {
                    return false;
                }
            }
            MirInst::BinOp {
                op,
                lhs,
                rhs,
                proved_no_overflow,
                ..
            } => {
                let lt = val_tys.get(lhs).copied().unwrap_or(KirScalar::I64);
                let rt = val_tys.get(rhs).copied().unwrap_or(KirScalar::I64);
                let is_fp = lt == KirScalar::F64 || rt == KirScalar::F64;
                match op.as_str() {
                    "Add" | "Sub" | "Mul" => {
                        if !is_fp && checked_overflow && !*proved_no_overflow {
                            return false;
                        }
                    }
                    "BitAnd" | "BitOr" | "BitXor" | "And" | "Or" | "Implies" | "Lt" | "Le"
                    | "Gt" | "Ge" | "ULt" | "ULe" | "UGt" | "UGe" => {}
                    "Eq" | "Ne" => {
                        if uses_taut_rt && lt == KirScalar::Ptr && rt == KirScalar::Ptr {
                            return false;
                        }
                    }
                    _ => return false,
                }
            }
            MirInst::CastInt { .. } => {}
            _ => return false,
        }
    }
    true
}

/// Build fused linear block chains by absorbing pure non-trapping `if`/`if-else` diamonds into
/// `ChainStep::SelectDiamond` and chaining single-predecessor continuations (e.g., sorting
/// networks in `insertion_sort_range` and branchless inner loops in `pdq_partition_block`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn build_block_chains(
    f: &MirFunction,
    reachable: &BTreeSet<BlockId>,
    switch_plans: &BTreeMap<BlockId, SwitchPlan>,
    switch_absorbed: &BTreeSet<BlockId>,
    val_tys: &BTreeMap<MirVal, KirScalar>,
    local_tys: &BTreeMap<String, KirScalar>,
    local_ty_names: &BTreeMap<String, String>,
    escaping_locals: &BTreeSet<String>,
    inout_param_map: &BTreeMap<String, usize>,
    checked_overflow: bool,
    uses_taut_rt: bool,
) -> BlockChainPlan {
    let mut plan = BlockChainPlan::default();
    let Some(first_bb) = f.blocks.first() else {
        return plan;
    };
    let blk_by_id: BTreeMap<BlockId, &BasicBlock> = f.blocks.iter().map(|b| (b.id, b)).collect();

    // Compute reachable CFG predecessors (respecting switch plans).
    let mut preds: BTreeMap<BlockId, BTreeSet<BlockId>> = BTreeMap::new();
    let mut val_use_blocks: BTreeMap<MirVal, BTreeSet<BlockId>> = BTreeMap::new();
    let mut local_ref_blocks: BTreeMap<String, BTreeSet<BlockId>> = BTreeMap::new();
    for bb in &f.blocks {
        if !reachable.contains(&bb.id) || switch_absorbed.contains(&bb.id) {
            continue;
        }
        for inst in &bb.insts {
            visit_inst_uses(inst, |v| {
                val_use_blocks.entry(v).or_default().insert(bb.id);
            });
            match inst {
                MirInst::LoadLocal { name, .. }
                | MirInst::StoreLocal { name, .. }
                | MirInst::AddrOfLocal { name, .. } => {
                    local_ref_blocks.entry(name.clone()).or_default().insert(bb.id);
                }
                MirInst::StoreIndex { target, .. } => {
                    local_ref_blocks.entry(target.clone()).or_default().insert(bb.id);
                }
                MirInst::MethodCall {
                    inout_slot,
                    inout_field,
                    ..
                } => {
                    if let Some(s) = inout_slot {
                        local_ref_blocks.entry(s.clone()).or_default().insert(bb.id);
                    }
                    if let Some((s, _)) = inout_field {
                        local_ref_blocks.entry(s.clone()).or_default().insert(bb.id);
                    }
                }
                _ => {}
            }
        }
        visit_term_uses(&bb.term, |v| {
            val_use_blocks.entry(v).or_default().insert(bb.id);
        });
        if let Some(sp) = switch_plans.get(&bb.id) {
            preds.entry(sp.default_bb).or_default().insert(bb.id);
            for (_, tb) in &sp.cases {
                preds.entry(*tb).or_default().insert(bb.id);
            }
        } else {
            match &bb.term {
                MirTerminator::Jump { target, .. } => {
                    preds.entry(*target).or_default().insert(bb.id);
                }
                MirTerminator::Branch {
                    then_bb, else_bb, ..
                } => {
                    preds.entry(*then_bb).or_default().insert(bb.id);
                    preds.entry(*else_bb).or_default().insert(bb.id);
                }
                _ => {}
            }
        }
    }

    // Also include `call_inout_writebacks` as external references to those locals.
    let mut external_pinned_locals: BTreeSet<String> = BTreeSet::new();
    for pairs in f.call_inout_writebacks.values() {
        for (_, ln) in pairs {
            external_pinned_locals.insert(ln.clone());
        }
    }

    let try_match_diamond = |cur_bb: BlockId,
                             already_absorbed: &BTreeSet<BlockId>,
                             already_heads: &BTreeSet<BlockId>|
     -> Option<(ChainStep, BlockId, Vec<BlockId>)> {
        if switch_plans.contains_key(&cur_bb) {
            return None;
        }
        let bb = blk_by_id.get(&cur_bb)?;
        let MirTerminator::Branch {
            cond,
            then_bb,
            then_args,
            else_bb,
            else_args,
        } = &bb.term
        else {
            return None;
        };
        if !then_args.is_empty()
            || !else_args.is_empty()
            || then_bb == else_bb
            || *then_bb == cur_bb
            || *else_bb == cur_bb
        {
            return None;
        }
        let t_ok_cand = !switch_plans.contains_key(then_bb)
            && !switch_absorbed.contains(then_bb)
            && !already_absorbed.contains(then_bb)
            && !already_heads.contains(then_bb)
            && *then_bb != first_bb.id
            && preds.get(then_bb).is_some_and(|ps| ps.len() == 1 && ps.contains(&cur_bb));
        let e_ok_cand = !switch_plans.contains_key(else_bb)
            && !switch_absorbed.contains(else_bb)
            && !already_absorbed.contains(else_bb)
            && !already_heads.contains(else_bb)
            && *else_bb != first_bb.id
            && preds.get(else_bb).is_some_and(|ps| ps.len() == 1 && ps.contains(&cur_bb));

        let t_blk = blk_by_id.get(then_bb)?;
        let e_blk = blk_by_id.get(else_bb)?;

        // Match 2-arm diamond (`then -> join`, `else -> join`), 1-arm `then -> else`, or symmetric `else -> then`.
        let (arm_t, arm_e, join_bb, invert_cond): (BlockId, Option<BlockId>, BlockId, bool) =
            if t_ok_cand
                && e_ok_cand
                && let MirTerminator::Jump { target: tj, args: ta } = &t_blk.term
                && let MirTerminator::Jump { target: ej, args: ea } = &e_blk.term
                && ta.is_empty()
                && ea.is_empty()
                && tj == ej
                && *tj != cur_bb
                && *tj != *then_bb
                && *tj != *else_bb
            {
                (*then_bb, Some(*else_bb), *tj, false)
            } else if t_ok_cand
                && let MirTerminator::Jump { target: tj, args: ta } = &t_blk.term
                && ta.is_empty()
                && *tj == *else_bb
            {
                (*then_bb, None, *else_bb, false)
            } else if e_ok_cand
                && let MirTerminator::Jump { target: ej, args: ea } = &e_blk.term
                && ea.is_empty()
                && *ej == *then_bb
            {
                (*else_bb, None, *then_bb, true)
            } else {
                return None;
            };

        let at_blk = blk_by_id[&arm_t];
        if !is_pure_diamond_arm(
            at_blk,
            val_tys,
            local_tys,
            local_ty_names,
            escaping_locals,
            inout_param_map,
            checked_overflow,
            uses_taut_rt,
            &val_use_blocks,
        ) {
            return None;
        }
        if let Some(ae) = arm_e {
            let ae_blk = blk_by_id[&ae];
            if at_blk.insts.len() + ae_blk.insts.len() > 16
                || !is_pure_diamond_arm(
                    ae_blk,
                    val_tys,
                    local_tys,
                    local_ty_names,
                    escaping_locals,
                    inout_param_map,
                    checked_overflow,
                    uses_taut_rt,
                    &val_use_blocks,
                )
            {
                return None;
            }
        }

        let mut arm_set: BTreeSet<BlockId> = BTreeSet::new();
        arm_set.insert(arm_t);
        if let Some(ae) = arm_e {
            arm_set.insert(ae);
        }

        // Collect locals written in either arm, plus whether each arm reads before writing.
        let scan_arm = |blk: &BasicBlock| -> (BTreeSet<String>, BTreeSet<String>) {
            let mut written = BTreeSet::new();
            let mut read_before_write = BTreeSet::new();
            for inst in &blk.insts {
                match inst {
                    MirInst::LoadLocal { name, .. } => {
                        if !written.contains(name) {
                            read_before_write.insert(name.clone());
                        }
                    }
                    MirInst::StoreLocal { name, .. } => {
                        written.insert(name.clone());
                    }
                    _ => {}
                }
            }
            (written, read_before_write)
        };
        let (t_written, t_rbw) = scan_arm(at_blk);
        let (e_written, e_rbw) = arm_e
            .map(|ae| scan_arm(blk_by_id[&ae]))
            .unwrap_or_default();

        let all_written: BTreeSet<String> = t_written.union(&e_written).cloned().collect();
        let mut live_written: Vec<String> = Vec::new();
        let mut needs_old_val: BTreeSet<String> = BTreeSet::new();
        for ln in all_written {
            let used_outside = external_pinned_locals.contains(&ln)
                || local_ref_blocks
                    .get(&ln)
                    .is_some_and(|bs| bs.iter().any(|b| !arm_set.contains(b)));
            if used_outside {
                live_written.push(ln.clone());
                let written_both = t_written.contains(&ln) && e_written.contains(&ln);
                if !written_both || t_rbw.contains(&ln) || e_rbw.contains(&ln) {
                    needs_old_val.insert(ln);
                }
            }
        }

        let mut absorbed_arms = vec![arm_t];
        if let Some(ae) = arm_e {
            absorbed_arms.push(ae);
        }
        Some((
            ChainStep::SelectDiamond {
                cond: *cond,
                invert_cond,
                then_bb: arm_t,
                else_bb: arm_e,
                live_written,
                needs_old_val,
            },
            join_bb,
            absorbed_arms,
        ))
    };

    let mut head_set: BTreeSet<BlockId> = BTreeSet::new();
    for bb in &f.blocks {
        if !reachable.contains(&bb.id)
            || switch_absorbed.contains(&bb.id)
            || plan.absorbed_blocks.contains(&bb.id)
        {
            continue;
        }
        head_set.insert(bb.id);
        let mut steps = vec![ChainStep::Block(bb.id)];
        let mut cur_tail = bb.id;
        let mut override_jump: Option<BlockId> = None;

        loop {
            // 1. Try absorbing a pure SelectDiamond from `cur_tail`.
            if let Some((dstep, join_bb, arms)) =
                try_match_diamond(cur_tail, &plan.absorbed_blocks, &head_set)
            {
                for a in &arms {
                    plan.absorbed_blocks.insert(*a);
                }
                steps.push(dstep);

                // Can we immediately chain `join_bb` into this same block?
                let mut valid_join_preds: BTreeSet<BlockId> = BTreeSet::new();
                valid_join_preds.insert(cur_tail);
                for a in &arms {
                    valid_join_preds.insert(*a);
                }
                let join_can_chain = !switch_absorbed.contains(&join_bb)
                    && !plan.absorbed_blocks.contains(&join_bb)
                    && !head_set.contains(&join_bb)
                    && join_bb != first_bb.id
                    && blk_by_id
                        .get(&join_bb)
                        .is_some_and(|jb| jb.params.is_empty())
                    && preds
                        .get(&join_bb)
                        .is_some_and(|ps| !ps.is_empty() && ps.iter().all(|p| valid_join_preds.contains(p)));
                if join_can_chain {
                    plan.absorbed_blocks.insert(join_bb);
                    steps.push(ChainStep::Block(join_bb));
                    cur_tail = join_bb;
                    continue;
                } else {
                    override_jump = Some(join_bb);
                    break;
                }
            }

            // 2. Try linear continuation chaining on unconditional empty-arg `Jump`
            // (eliminates MIR empty trampoline blocks like `bb6: jmp bb7()`).
            if !switch_plans.contains_key(&cur_tail)
                && let MirTerminator::Jump { target: next_bb, args } = &blk_by_id[&cur_tail].term
                && args.is_empty()
                && *next_bb != cur_tail
                && *next_bb != first_bb.id
                && !switch_absorbed.contains(next_bb)
                && !plan.absorbed_blocks.contains(next_bb)
                && !head_set.contains(next_bb)
                && blk_by_id
                    .get(next_bb)
                    .is_some_and(|nb| nb.params.is_empty())
                && preds
                    .get(next_bb)
                    .is_some_and(|ps| ps.len() == 1 && ps.contains(&cur_tail))
            {
                plan.absorbed_blocks.insert(*next_bb);
                steps.push(ChainStep::Block(*next_bb));
                cur_tail = *next_bb;
                continue;
            }
            break;
        }

        let ci = plan.chains.len();
        plan.head_to_chain.insert(bb.id, ci);
        plan.chains.push(BlockChain {
            head_bb: bb.id,
            steps,
            tail_block: cur_tail,
            override_jump,
        });
    }

    plan
}

/// Compute fail-closed pure-SSA local variable promotions over the fused `BlockChainPlan`.
/// Eliminates redundant `stack_slot.noescape` declarations for read-only params, arm-private
/// swap temporaries, single-chain locals, and textually-ordered dominated single-store locals.
#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_ssa_locals(
    f: &MirFunction,
    plan: &BlockChainPlan,
    switch_plans: &BTreeMap<BlockId, SwitchPlan>,
    local_tys: &BTreeMap<String, KirScalar>,
    escaping_locals: &BTreeSet<String>,
    inout_param_map: &BTreeMap<String, usize>,
    exit_free_lists: &BTreeSet<String>,
    sigs: &BTreeMap<String, FnSig>,
) -> BTreeMap<String, SsaLocalMode> {
    let mut result: BTreeMap<String, SsaLocalMode> = BTreeMap::new();
    let n_chains = plan.chains.len();
    if n_chains == 0 {
        return result;
    }
    let blk_by_id: BTreeMap<BlockId, &BasicBlock> = f.blocks.iter().map(|b| (b.id, b)).collect();

    // 1. Disqualify locals that structurally require a stack slot address.
    let mut disqualified: BTreeSet<String> = escaping_locals.clone();
    for pname in inout_param_map.keys() {
        disqualified.insert(pname.clone());
    }
    for lname in exit_free_lists {
        disqualified.insert(lname.clone());
    }
    for pairs in f.call_inout_writebacks.values() {
        for (_, ln) in pairs {
            disqualified.insert(ln.clone());
        }
    }
    for chain in &plan.chains {
        for step in &chain.steps {
            if let ChainStep::Block(bid) = step {
                for inst in &blk_by_id[bid].insts {
                    match inst {
                        MirInst::StoreIndex { target, .. } => {
                            disqualified.insert(target.clone());
                        }
                        MirInst::MethodCall {
                            inout_slot,
                            inout_field,
                            ..
                        } => {
                            if let Some(s) = inout_slot {
                                disqualified.insert(s.clone());
                            }
                            if let Some((s, _)) = inout_field {
                                disqualified.insert(s.clone());
                            }
                        }
                        MirInst::Call { callee, .. } => {
                            // Indirect call via local function-pointer slot (`calls.rs:649`).
                            if local_tys.contains_key(callee) && !sigs.contains_key(callee) {
                                disqualified.insert(callee.clone());
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
    }

    // 2. Compute exact dominator sets on the fused chain CFG (`0..n_chains`).
    let mut chain_preds: Vec<Vec<usize>> = vec![Vec::new(); n_chains];
    for (ci, chain) in plan.chains.iter().enumerate() {
        let mut add_edge = |tgt: BlockId| {
            if let Some(&ti) = plan.head_to_chain.get(&tgt) {
                chain_preds[ti].push(ci);
            }
        };
        if let Some(ov) = chain.override_jump {
            add_edge(ov);
        } else if let Some(sp) = switch_plans.get(&chain.tail_block) {
            add_edge(sp.default_bb);
            for (_, tb) in &sp.cases {
                add_edge(*tb);
            }
        } else {
            match &blk_by_id[&chain.tail_block].term {
                MirTerminator::Jump { target, .. } => add_edge(*target),
                MirTerminator::Branch {
                    then_bb, else_bb, ..
                } => {
                    add_edge(*then_bb);
                    add_edge(*else_bb);
                }
                _ => {}
            }
        }
    }
    let dom = compute_chain_dominators(n_chains, &chain_preds);

    // 3. Record per-local read/write events across all fused chains.
    #[derive(Default)]
    struct LocalUsage {
        chains_touched: BTreeSet<usize>,
        read_chains: BTreeSet<usize>,
        /// `(chain_idx, step_idx, is_block_store)` for every write
        writes: Vec<(usize, usize, bool)>,
        /// For each chain, whether the FIRST access in that chain was a read (before any write).
        first_is_read: BTreeMap<usize, bool>,
        /// For a single block-write in `def_chain`, did any read in `def_chain` occur BEFORE it?
        read_before_write_in_chain: BTreeSet<usize>,
    }
    let mut usage: BTreeMap<String, LocalUsage> = BTreeMap::new();

    for (ci, chain) in plan.chains.iter().enumerate() {
        let mut written_in_chain: BTreeSet<String> = BTreeSet::new();
        for (si, step) in chain.steps.iter().enumerate() {
            match step {
                ChainStep::Block(bid) => {
                    for inst in &blk_by_id[bid].insts {
                        match inst {
                            MirInst::LoadLocal { name, .. } => {
                                let u = usage.entry(name.clone()).or_default();
                                u.chains_touched.insert(ci);
                                u.read_chains.insert(ci);
                                u.first_is_read.entry(ci).or_insert(true);
                                if !written_in_chain.contains(name) {
                                    u.read_before_write_in_chain.insert(ci);
                                }
                            }
                            MirInst::StoreLocal { name, .. } => {
                                let u = usage.entry(name.clone()).or_default();
                                u.chains_touched.insert(ci);
                                u.first_is_read.entry(ci).or_insert(false);
                                u.writes.push((ci, si, true));
                                written_in_chain.insert(name.clone());
                            }
                            _ => {}
                        }
                    }
                }
                ChainStep::SelectDiamond {
                    then_bb,
                    else_bb,
                    live_written,
                    needs_old_val,
                    ..
                } => {
                    let live_set: BTreeSet<&str> = live_written.iter().map(String::as_str).collect();
                    // Read-only captures inside diamond arms (not in `live_written`, read before any write in arm)
                    for arm_bid in std::iter::once(*then_bb).chain(*else_bb) {
                        let mut arm_written: BTreeSet<&str> = BTreeSet::new();
                        for inst in &blk_by_id[&arm_bid].insts {
                            match inst {
                                MirInst::LoadLocal { name, .. } => {
                                    if !arm_written.contains(name.as_str())
                                        && !live_set.contains(name.as_str())
                                    {
                                        let u = usage.entry(name.clone()).or_default();
                                        u.chains_touched.insert(ci);
                                        u.read_chains.insert(ci);
                                        u.first_is_read.entry(ci).or_insert(true);
                                        if !written_in_chain.contains(name) {
                                            u.read_before_write_in_chain.insert(ci);
                                        }
                                    }
                                }
                                MirInst::StoreLocal { name, .. } => {
                                    arm_written.insert(name.as_str());
                                }
                                _ => {}
                            }
                        }
                    }
                    // Old-value reads for `needs_old_val` BEFORE writing the `select` outputs
                    for ln in needs_old_val {
                        let u = usage.entry(ln.clone()).or_default();
                        u.chains_touched.insert(ci);
                        u.read_chains.insert(ci);
                        u.first_is_read.entry(ci).or_insert(true);
                        if !written_in_chain.contains(ln) {
                            u.read_before_write_in_chain.insert(ci);
                        }
                    }
                    // Select writebacks for `live_written`
                    for ln in live_written {
                        let u = usage.entry(ln.clone()).or_default();
                        u.chains_touched.insert(ci);
                        u.first_is_read.entry(ci).or_insert(false);
                        u.writes.push((ci, si, false));
                        written_in_chain.insert(ln.clone());
                    }
                }
            }
        }
    }

    let param_idx_map: BTreeMap<String, usize> = f
        .params
        .iter()
        .enumerate()
        .filter(|(pi, _)| !inout_param_map.values().any(|v| v == pi))
        .map(|(pi, (pn, _))| (pn.clone(), pi))
        .collect();

    for lname in local_tys.keys() {
        if disqualified.contains(lname) {
            continue;
        }
        let u = usage.get(lname);
        if let Some(&pi) = param_idx_map.get(lname) {
            if u.is_none_or(|x| x.writes.is_empty()) {
                result.insert(lname.clone(), SsaLocalMode::ReadOnlyParam(pi));
            }
            continue;
        }
        let Some(u) = u else {
            result.insert(lname.clone(), SsaLocalMode::DeadOrArmPrivate);
            continue;
        };
        if u.chains_touched.is_empty() {
            result.insert(lname.clone(), SsaLocalMode::DeadOrArmPrivate);
            continue;
        }
        if u.chains_touched.len() == 1 {
            let ci = *u.chains_touched.iter().next().unwrap();
            if u.first_is_read.get(&ci) == Some(&false) {
                result.insert(lname.clone(), SsaLocalMode::SingleChain(ci));
                continue;
            }
        }
        if u.writes.len() == 1 {
            let (def_ci, _, is_block_store) = u.writes[0];
            if is_block_store && !u.read_before_write_in_chain.contains(&def_ci) {
                let all_dom_and_ordered = u.read_chains.iter().all(|&use_ci| {
                    use_ci == def_ci || (def_ci < use_ci && dom[use_ci].contains(&def_ci))
                });
                if all_dom_and_ordered {
                    result.insert(lname.clone(), SsaLocalMode::DominatedSingleStore(def_ci));
                }
            }
        }
    }

    result
}

/// Iterative bitset/BTreeSet dominator computation on chain indices `0..n`.
fn compute_chain_dominators(n: usize, preds: &[Vec<usize>]) -> Vec<BTreeSet<usize>> {
    let all: BTreeSet<usize> = (0..n).collect();
    let mut dom: Vec<BTreeSet<usize>> = (0..n)
        .map(|i| {
            if i == 0 {
                let mut s = BTreeSet::new();
                s.insert(0);
                s
            } else {
                all.clone()
            }
        })
        .collect();
    let mut changed = true;
    while changed {
        changed = false;
        for i in 1..n {
            if preds[i].is_empty() {
                continue;
            }
            let mut inter = dom[preds[i][0]].clone();
            for &p in &preds[i][1..] {
                inter.retain(|x| dom[p].contains(x));
            }
            inter.insert(i);
            if inter != dom[i] {
                dom[i] = inter;
                changed = true;
            }
        }
    }
    dom
}

fn inst_dst(inst: &MirInst) -> Option<MirVal> {
    match inst {
        MirInst::ConstInt { dst, .. }
        | MirInst::ConstFloat { dst, .. }
        | MirInst::ConstBool { dst, .. }
        | MirInst::ConstText { dst, .. }
        | MirInst::ConstUnit { dst }
        | MirInst::LoadLocal { dst, .. }
        | MirInst::AllocTuple { dst, .. }
        | MirInst::TupleLoad { dst, .. }
        | MirInst::AllocRecord { dst, .. }
        | MirInst::FieldLoad { dst, .. }
        | MirInst::FieldStore { dst, .. }
        | MirInst::AllocEnum { dst, .. }
        | MirInst::AllocList { dst, .. }
        | MirInst::LoadIndex { dst, .. }
        | MirInst::EnumTagEq { dst, .. }
        | MirInst::EnumFieldLoad { dst, .. }
        | MirInst::UnaryOp { dst, .. }
        | MirInst::BinOp { dst, .. }
        | MirInst::CastInt { dst, .. }
        | MirInst::AddrOfLocal { dst, .. }
        | MirInst::MemLoad { dst, .. }
        | MirInst::Call { dst, .. }
        | MirInst::MethodCall { dst, .. } => Some(*dst),
        MirInst::StoreLocal { .. }
        | MirInst::StoreIndex { .. }
        | MirInst::MemStore { .. }
        | MirInst::RcMove { .. }
        | MirInst::Trap { .. }
        | MirInst::Unsupported { .. } => None,
    }
}

pub(crate) fn visit_inst_uses(inst: &MirInst, mut f: impl FnMut(MirVal)) {
    match inst {
        MirInst::StoreLocal { val, .. } => f(*val),
        MirInst::AllocTuple { elems, .. } | MirInst::AllocList { elems, .. } => {
            for e in elems {
                f(*e);
            }
        }
        MirInst::TupleLoad { target, .. }
        | MirInst::FieldLoad { target, .. }
        | MirInst::EnumTagEq { target, .. }
        | MirInst::EnumFieldLoad { target, .. } => f(*target),
        MirInst::AllocRecord { fields, .. } => {
            for (_, v) in fields {
                f(*v);
            }
        }
        MirInst::FieldStore { target, val, .. } => {
            f(*target);
            f(*val);
        }
        MirInst::AllocEnum { fields, .. } => {
            for v in fields {
                f(*v);
            }
        }
        MirInst::LoadIndex { target, index, .. } => {
            f(*target);
            f(*index);
        }
        MirInst::StoreIndex { index, val, .. } => {
            f(*index);
            f(*val);
        }
        MirInst::UnaryOp { operand, .. } | MirInst::CastInt { operand, .. } => f(*operand),
        MirInst::BinOp { lhs, rhs, .. } => {
            f(*lhs);
            f(*rhs);
        }
        MirInst::MemLoad { ptr, .. } => f(*ptr),
        MirInst::MemStore { ptr, val, .. } => {
            f(*ptr);
            f(*val);
        }
        MirInst::Call { args, .. } => {
            for a in args {
                f(*a);
            }
        }
        MirInst::MethodCall { receiver, args, .. } => {
            f(*receiver);
            for a in args {
                f(*a);
            }
        }
        _ => {}
    }
}

pub(crate) fn visit_term_uses(term: &MirTerminator, mut f: impl FnMut(MirVal)) {
    match term {
        MirTerminator::Jump { args, .. } => {
            for a in args {
                f(*a);
            }
        }
        MirTerminator::Branch {
            cond,
            then_args,
            else_args,
            ..
        } => {
            f(*cond);
            for a in then_args.iter().chain(else_args.iter()) {
                f(*a);
            }
        }
        MirTerminator::Return(Some(v)) => f(*v),
        _ => {}
    }
}

/// Emit a pure, non-trapping `SelectDiamond` inline inside the current KIR basic block,
/// converting `if cond { then_bb } [else { else_bb }]` into branchless KIR `select.<ty>`
/// instructions with ZERO temporary stack slots for arm-private variables!
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_select_diamond(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    blk_by_id: &BTreeMap<BlockId, &BasicBlock>,
    val_tys: &BTreeMap<MirVal, KirScalar>,
    local_tys: &BTreeMap<String, KirScalar>,
    emitted_tys: &mut BTreeMap<MirVal, KirScalar>,
    slot_regs: &BTreeMap<String, (String, KirScalar)>,
    ssa_local_vals: &mut BTreeMap<String, (String, KirScalar)>,
    ssa_locals: &BTreeMap<String, SsaLocalMode>,
    local_cmp_origin: &mut BTreeMap<String, (MirVal, MirVal)>,
    nsw_ops: &mut usize,
    cond: MirVal,
    invert_cond: bool,
    then_bb: BlockId,
    else_bb: Option<BlockId>,
    live_written: &[String],
    needs_old_val: &BTreeSet<String>,
) -> Result<(), String> {
    let mut creg = coerce_reg(
        body_out,
        &mut |p| next_tmp(p),
        used_bcast,
        reg_name(cond),
        emitted_tys.get(&cond).copied().unwrap_or(KirScalar::I1),
        KirScalar::I1,
    );
    if invert_cond {
        let one = next_tmp("done");
        let inv = next_tmp("dinv");
        let _ = writeln!(body_out, "    {} = const.i1 1", one);
        let _ = writeln!(body_out, "    {} = xor.i1 {}, {}", inv, creg, one);
        creg = inv;
    }

    // Helper: read current value of a local variable BEFORE/OUTSIDE arm overlay.
    let read_outer = |name: &str,
                      out: &mut String,
                      nt: &mut dyn FnMut(&str) -> String,
                      ssa_vals: &BTreeMap<String, (String, KirScalar)>|
     -> Result<(String, KirScalar), String> {
        if let Some((r, ty)) = ssa_vals.get(name) {
            return Ok((r.clone(), *ty));
        }
        if let Some((sreg, lty)) = slot_regs.get(name) {
            let lv = nt("dold");
            let _ = writeln!(out, "    {} = load.{} {}, align {}", lv, lty.kir_name(), sreg, lty.align());
            return Ok((lv, *lty));
        }
        Err(format!("Kova backend: diamond read of unknown local `{}`", name))
    };

    // 1. Capture pre-diamond values for every live-written local that needs its old value.
    let mut old_vals: BTreeMap<String, (String, KirScalar)> = BTreeMap::new();
    for ln in live_written {
        if needs_old_val.contains(ln) {
            let ov = read_outer(ln, body_out, next_tmp, ssa_local_vals)?;
            old_vals.insert(ln.clone(), ov);
        }
    }

    // 2. Emit pure instructions of one arm with an isolated `arm_env` local overlay.
    let emit_arm = |arm_bid: BlockId,
                        out: &mut String,
                        nt: &mut dyn FnMut(&str) -> String,
                        ub: &mut bool,
                        em_tys: &mut BTreeMap<MirVal, KirScalar>,
                        ssa_vals: &BTreeMap<String, (String, KirScalar)>,
                        nsw: &mut usize|
     -> Result<BTreeMap<String, (String, KirScalar)>, String> {
        let mut arm_env: BTreeMap<String, (String, KirScalar)> = old_vals.clone();
        for inst in &blk_by_id[&arm_bid].insts {
            match inst {
                MirInst::ConstInt { dst, val } => {
                    let _ = writeln!(out, "    {} = const.i64 {}", reg_name(*dst), val);
                    em_tys.insert(*dst, KirScalar::I64);
                }
                MirInst::ConstFloat { dst, val } => {
                    let _ = writeln!(out, "    {} = const.f64 {}", reg_name(*dst), val.to_bits() as i64);
                    em_tys.insert(*dst, KirScalar::F64);
                }
                MirInst::ConstBool { dst, val } => {
                    let _ = writeln!(out, "    {} = const.i1 {}", reg_name(*dst), if *val { 1 } else { 0 });
                    em_tys.insert(*dst, KirScalar::I1);
                }
                MirInst::ConstUnit { dst } => {
                    let _ = writeln!(out, "    {} = const.i64 0", reg_name(*dst));
                    em_tys.insert(*dst, KirScalar::I64);
                }
                MirInst::LoadLocal { dst, name, .. } => {
                    let (src_reg, src_ty) = if let Some(pair) = arm_env.get(name) {
                        pair.clone()
                    } else {
                        read_outer(name, out, nt, ssa_vals)?
                    };
                    let dty = val_tys.get(dst).copied().unwrap_or(src_ty);
                    let co = coerce_reg(out, &mut |p| nt(p), ub, src_reg, src_ty, dty);
                    let _ = writeln!(out, "    {} = freeze.{} {}", reg_name(*dst), dty.kir_name(), co);
                    em_tys.insert(*dst, dty);
                }
                MirInst::StoreLocal { name, val } => {
                    let lty = local_tys
                        .get(name)
                        .copied()
                        .or_else(|| em_tys.get(val).copied())
                        .unwrap_or(KirScalar::I64);
                    let have = em_tys.get(val).copied().unwrap_or(lty);
                    let vreg = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*val), have, lty);
                    arm_env.insert(name.clone(), (vreg, lty));
                }
                MirInst::UnaryOp { dst, op, operand, .. } => match op.as_str() {
                    "Neg" => {
                        let is_fp = val_tys.get(dst) == Some(&KirScalar::F64)
                            || em_tys.get(operand) == Some(&KirScalar::F64);
                        if is_fp {
                            let oreg = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*operand), em_tys.get(operand).copied().unwrap_or(KirScalar::F64), KirScalar::F64);
                            let _ = writeln!(out, "    {} = fneg.f64 {}", reg_name(*dst), oreg);
                            em_tys.insert(*dst, KirScalar::F64);
                        } else {
                            let oreg = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*operand), em_tys.get(operand).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                            *nsw += 1;
                            let _ = writeln!(out, "    {} = neg.nsw.i64 {}", reg_name(*dst), oreg);
                            em_tys.insert(*dst, KirScalar::I64);
                        }
                    }
                    "Not" => {
                        let oreg = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*operand), em_tys.get(operand).copied().unwrap_or(KirScalar::I1), KirScalar::I1);
                        let one = nt("one");
                        let _ = writeln!(out, "    {} = const.i1 1", one);
                        let _ = writeln!(out, "    {} = xor.i1 {}, {}", reg_name(*dst), oreg, one);
                        em_tys.insert(*dst, KirScalar::I1);
                    }
                    "BitNot" => {
                        let oreg = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*operand), em_tys.get(operand).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                        let m1 = nt("m1");
                        let _ = writeln!(out, "    {} = const.i64 -1", m1);
                        let _ = writeln!(out, "    {} = xor.i64 {}, {}", reg_name(*dst), oreg, m1);
                        em_tys.insert(*dst, KirScalar::I64);
                    }
                    other => return Err(format!("Kova backend: unsupported diamond unary op `{}`", other)),
                },
                MirInst::BinOp { dst, op, lhs, rhs, .. } => {
                    let lt = em_tys.get(lhs).copied().unwrap_or(KirScalar::I64);
                    let rt = em_tys.get(rhs).copied().unwrap_or(KirScalar::I64);
                    let is_fp = lt == KirScalar::F64 || rt == KirScalar::F64;
                    let dreg = reg_name(*dst);
                    match op.as_str() {
                        "Add" | "Sub" | "Mul" if is_fp => {
                            let m = match op.as_str() { "Add" => "fadd", "Sub" => "fsub", _ => "fmul" };
                            let lc = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*lhs), lt, KirScalar::F64);
                            let rc = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*rhs), rt, KirScalar::F64);
                            let _ = writeln!(out, "    {} = {}.f64 {}, {}", dreg, m, lc, rc);
                            em_tys.insert(*dst, KirScalar::F64);
                        }
                        "Add" | "Sub" | "Mul" => {
                            let m = match op.as_str() { "Add" => "add", "Sub" => "sub", _ => "mul" };
                            *nsw += 1;
                            let lc = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*lhs), lt, KirScalar::I64);
                            let rc = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*rhs), rt, KirScalar::I64);
                            let _ = writeln!(out, "    {} = {}.nsw.i64 {}, {}", dreg, m, lc, rc);
                            em_tys.insert(*dst, KirScalar::I64);
                        }
                        "BitAnd" | "BitOr" | "BitXor" => {
                            let m = match op.as_str() { "BitAnd" => "and", "BitOr" => "or", _ => "xor" };
                            let bty = if lt == KirScalar::I1 && rt == KirScalar::I1 { KirScalar::I1 } else { KirScalar::I64 };
                            let lc = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*lhs), lt, bty);
                            let rc = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*rhs), rt, bty);
                            let _ = writeln!(out, "    {} = {}.{} {}, {}", dreg, m, bty.kir_name(), lc, rc);
                            em_tys.insert(*dst, bty);
                        }
                        "And" | "Or" => {
                            let m = if op == "And" { "and" } else { "or" };
                            let lc = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*lhs), lt, KirScalar::I1);
                            let rc = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*rhs), rt, KirScalar::I1);
                            let _ = writeln!(out, "    {} = {}.i1 {}, {}", dreg, m, lc, rc);
                            em_tys.insert(*dst, KirScalar::I1);
                        }
                        "Implies" => {
                            let lc = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*lhs), lt, KirScalar::I1);
                            let rc = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*rhs), rt, KirScalar::I1);
                            let one = nt("one");
                            let nl = nt("notl");
                            let _ = writeln!(out, "    {} = const.i1 1", one);
                            let _ = writeln!(out, "    {} = xor.i1 {}, {}", nl, lc, one);
                            let _ = writeln!(out, "    {} = or.i1 {}, {}", dreg, nl, rc);
                            em_tys.insert(*dst, KirScalar::I1);
                        }
                        "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" if is_fp => {
                            let p = match op.as_str() { "Eq" => "oeq", "Ne" => "one", "Lt" => "olt", "Le" => "ole", "Gt" => "ogt", _ => "oge" };
                            let lc = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*lhs), lt, KirScalar::F64);
                            let rc = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*rhs), rt, KirScalar::F64);
                            let _ = writeln!(out, "    {} = fcmp.{}.i1 {}, {}", dreg, p, lc, rc);
                            em_tys.insert(*dst, KirScalar::I1);
                        }
                        "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" | "ULt" | "ULe" | "UGt" | "UGe" => {
                            let p = match op.as_str() {
                                "Eq" => "eq", "Ne" => "ne", "Lt" => "slt", "Le" => "sle", "Gt" => "sgt",
                                "Ge" => "sge", "ULt" => "ult", "ULe" => "ule", "UGt" => "ugt", _ => "uge",
                            };
                            let cty = if lt == KirScalar::I1 && rt == KirScalar::I1 && matches!(op.as_str(), "Eq" | "Ne") {
                                KirScalar::I1
                            } else {
                                KirScalar::I64
                            };
                            let lc = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*lhs), lt, cty);
                            let rc = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*rhs), rt, cty);
                            let _ = writeln!(out, "    {} = icmp.{}.i1 {}, {}", dreg, p, lc, rc);
                            em_tys.insert(*dst, KirScalar::I1);
                        }
                        other => return Err(format!("Kova backend: unsupported diamond binop `{}`", other)),
                    }
                }
                MirInst::CastInt { dst, operand, bits, signed } => {
                    let oty = em_tys.get(operand).copied().unwrap_or(KirScalar::I64);
                    if oty == KirScalar::F64 {
                        let _ = writeln!(out, "    {} = fptosi.i64 {}", reg_name(*dst), reg_name(*operand));
                    } else {
                        let oreg = coerce_reg(out, &mut |p| nt(p), ub, reg_name(*operand), oty, KirScalar::I64);
                        match *bits {
                            64 => {
                                let _ = writeln!(out, "    {} = freeze.i64 {}", reg_name(*dst), oreg);
                            }
                            8 | 16 | 32 => {
                                let tr = nt("tr");
                                let ext_op = if *signed { "sext" } else { "zext" };
                                let _ = writeln!(out, "    {} = trunc.i{} {}", tr, bits, oreg);
                                let _ = writeln!(out, "    {} = {}.i64 {}", reg_name(*dst), ext_op, tr);
                            }
                            other => return Err(format!("Kova backend: unsupported diamond CastInt bits {}", other)),
                        }
                    }
                    em_tys.insert(*dst, KirScalar::I64);
                }
                MirInst::RcMove { .. } => {}
                other => return Err(format!("Kova backend: unexpected inst in diamond arm: {:?}", other)),
            }
        }
        Ok(arm_env)
    };

    let then_env = emit_arm(then_bb, body_out, next_tmp, used_bcast, emitted_tys, ssa_local_vals, nsw_ops)?;
    let else_env = if let Some(eb) = else_bb {
        emit_arm(eb, body_out, next_tmp, used_bcast, emitted_tys, ssa_local_vals, nsw_ops)?
    } else {
        old_vals.clone()
    };

    // 3. Merge every live-written local with a single branchless `select.<ty>`.
    for ln in live_written {
        let lty = local_tys.get(ln).copied().unwrap_or(KirScalar::I64);
        let (tr, tty) = then_env
            .get(ln)
            .or_else(|| old_vals.get(ln))
            .cloned()
            .ok_or_else(|| format!("Kova backend: diamond missing then val for `{}`", ln))?;
        let (er, ety) = else_env
            .get(ln)
            .or_else(|| old_vals.get(ln))
            .cloned()
            .ok_or_else(|| format!("Kova backend: diamond missing else val for `{}`", ln))?;
        let tco = coerce_reg(body_out, &mut |p| next_tmp(p), used_bcast, tr, tty, lty);
        let eco = coerce_reg(body_out, &mut |p| next_tmp(p), used_bcast, er, ety, lty);
        let sel = next_tmp("dsel");
        let _ = writeln!(
            body_out,
            "    {} = select.{} {}, {}, {}",
            sel,
            lty.kir_name(),
            creg,
            tco,
            eco
        );
        if ssa_locals.contains_key(ln) {
            ssa_local_vals.insert(ln.clone(), (sel, lty));
        } else if let Some((sreg, _)) = slot_regs.get(ln) {
            let _ = writeln!(body_out, "    store {}, {}, align {}", sreg, sel, lty.align());
        }
        local_cmp_origin.remove(ln);
    }

    Ok(())
}

/// Lower D-37 width-typed `MirInst::MemLoad` to native KIR `load[.volatile].<ty>`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_mem_load_kir(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    emitted_tys: &mut BTreeMap<MirVal, KirScalar>,
    dst: MirVal,
    ptr: MirVal,
    width_bytes: u8,
    signed: bool,
    is_float: bool,
    is_bool: bool,
    volatile: bool,
) {
    let preg = coerce_reg(
        body_out,
        &mut |p| next_tmp(p),
        used_bcast,
        reg_name(ptr),
        emitted_tys.get(&ptr).copied().unwrap_or(KirScalar::Ptr),
        KirScalar::Ptr,
    );
    let vflag = if volatile { ".volatile" } else { "" };
    if is_float && width_bytes == 4 {
        let raw_f = next_tmp("mlf32");
        let _ = writeln!(body_out, "    {} = load{}.f32 {}, align 4", raw_f, vflag, preg);
        let _ = writeln!(body_out, "    {} = fext.f64 {}", reg_name(dst), raw_f);
        emitted_tys.insert(dst, KirScalar::F64);
    } else if is_float {
        let _ = writeln!(body_out, "    {} = load{}.f64 {}, align 8", reg_name(dst), vflag, preg);
        emitted_tys.insert(dst, KirScalar::F64);
    } else if is_bool {
        let b = next_tmp("mlb");
        let bi = next_tmp("mlbi");
        let z = next_tmp("mlz");
        let _ = writeln!(body_out, "    {} = load{}.i8 {}, align 1", b, vflag, preg);
        let _ = writeln!(body_out, "    {} = zext.i64 {}", bi, b);
        let _ = writeln!(body_out, "    {} = const.i64 0", z);
        let _ = writeln!(body_out, "    {} = icmp.ne.i1 {}, {}", reg_name(dst), bi, z);
        emitted_tys.insert(dst, KirScalar::I1);
    } else if matches!(width_bytes, 1 | 2 | 4) {
        let bits = (width_bytes as usize) * 8;
        let ext_op = if signed { "sext" } else { "zext" };
        let raw_i = next_tmp("mli");
        let _ = writeln!(body_out, "    {} = load{}.i{} {}, align {}", raw_i, vflag, bits, preg, width_bytes);
        let _ = writeln!(body_out, "    {} = {}.i64 {}", reg_name(dst), ext_op, raw_i);
        emitted_tys.insert(dst, KirScalar::I64);
    } else {
        let _ = writeln!(body_out, "    {} = load{}.i64 {}, align 8", reg_name(dst), vflag, preg);
        emitted_tys.insert(dst, KirScalar::I64);
    }
}

/// Lower D-37 width-typed `MirInst::MemStore` to native KIR `store[.volatile]`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_mem_store_kir(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    emitted_tys: &BTreeMap<MirVal, KirScalar>,
    ptr: MirVal,
    val: MirVal,
    width_bytes: u8,
    is_float: bool,
    volatile: bool,
) {
    let preg = coerce_reg(
        body_out,
        &mut |p| next_tmp(p),
        used_bcast,
        reg_name(ptr),
        emitted_tys.get(&ptr).copied().unwrap_or(KirScalar::Ptr),
        KirScalar::Ptr,
    );
    let vty = emitted_tys.get(&val).copied().unwrap_or(KirScalar::I64);
    let vflag = if volatile { ".volatile" } else { "" };
    if is_float && width_bytes == 4 {
        let fv = coerce_reg(body_out, &mut |p| next_tmp(p), used_bcast, reg_name(val), vty, KirScalar::F64);
        let f32_v = next_tmp("msf32");
        let _ = writeln!(body_out, "    {} = ftrunc.f32 {}", f32_v, fv);
        let _ = writeln!(body_out, "    store{} {}, {}, align 4", vflag, preg, f32_v);
    } else if is_float {
        let fv = coerce_reg(body_out, &mut |p| next_tmp(p), used_bcast, reg_name(val), vty, KirScalar::F64);
        let _ = writeln!(body_out, "    store{} {}, {}, align 8", vflag, preg, fv);
    } else if matches!(width_bytes, 1 | 2 | 4) {
        let bits = (width_bytes as usize) * 8;
        let iv = coerce_reg(body_out, &mut |p| next_tmp(p), used_bcast, reg_name(val), vty, KirScalar::I64);
        let tr = next_tmp("mstr");
        let _ = writeln!(body_out, "    {} = trunc.i{} {}", tr, bits, iv);
        let _ = writeln!(body_out, "    store{} {}, {}, align {}", vflag, preg, tr, width_bytes);
    } else {
        let iv = coerce_reg(body_out, &mut |p| next_tmp(p), used_bcast, reg_name(val), vty, KirScalar::I64);
        let _ = writeln!(body_out, "    store{} {}, {}, align 8", vflag, preg, iv);
    }
}

/// Eliminate pure SSA identity copy instructions (`%dst = freeze.<ty> %src`) within a single
/// emitted KIR function body by substituting `%dst -> %src` in all subsequent instructions.
///
/// Soundness: every `freeze` emitted by the Taut -> Kova lowering has identical source/dest
/// KIR scalar type and follows strict textual def-before-use SSA order. Eliminating them removes
/// redundant AArch64 `mov` instructions and preserves Kova shrink-wrapping, CSE, and LSR.
pub(crate) fn eliminate_kir_freezes(fn_text: &str) -> String {
    let mut aliases: BTreeMap<String, String> = BTreeMap::new();
    let mut out = String::with_capacity(fn_text.len());
    for line in fn_text.split_inclusive('\n') {
        let trimmed = line.trim();
        if let Some((lhs_raw, rhs_raw)) = trimmed.split_once(" = ") {
            let lhs = lhs_raw.trim();
            if lhs.starts_with('%') && rhs_raw.starts_with("freeze.") {
                let mut parts = rhs_raw.split_whitespace();
                let _op = parts.next();
                if let (Some(src), None) = (parts.next(), parts.next())
                    && src.starts_with('%')
                {
                    let root = aliases.get(src).cloned().unwrap_or_else(|| src.to_string());
                    aliases.insert(lhs.to_string(), root);
                    continue;
                }
            }
            if !aliases.is_empty() {
                // Only rewrite `%reg` tokens on the RHS of `lhs = rhs`
                if let Some(eq_idx) = line.find(" = ") {
                    out.push_str(&line[..eq_idx + 3]);
                    rewrite_kir_regs(&line[eq_idx + 3..], &aliases, &mut out);
                    continue;
                }
            }
            out.push_str(line);
        } else if !aliases.is_empty()
            && !trimmed.starts_with("fn @")
            && !trimmed.ends_with(':')
            && trimmed != "}"
        {
            rewrite_kir_regs(line, &aliases, &mut out);
        } else {
            out.push_str(line);
        }
    }
    out
}

fn rewrite_kir_regs(s: &str, aliases: &BTreeMap<String, String>, out: &mut String) {
    let bytes = s.as_bytes();
    let mut i = 0usize;
    let mut last = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'%' {
            let start = i;
            i += 1;
            while i < bytes.len()
                && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'.')
            {
                i += 1;
            }
            let tok = &s[start..i];
            if let Some(rep) = aliases.get(tok) {
                out.push_str(&s[last..start]);
                out.push_str(rep);
                last = i;
            }
        } else {
            i += 1;
        }
    }
    out.push_str(&s[last..]);
}
