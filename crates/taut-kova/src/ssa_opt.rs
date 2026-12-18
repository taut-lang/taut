//! High-Leverage SSA, Diamond If-Conversion, Scalar Unboxing & Memory-Hygiene Analyses
//! for the Taut -> Kova KIR v0.1 Lowering Pipeline.
//!
//! All analyses in this module are strictly fail-closed and preserve Taut's exact value,
//! MVS copy-on-write, and checked-overflow semantics:
//! 1. `compute_unboxed_scalar_records`: unboxes single-word `Int` POD records (e.g. `Rng`)
//!    into pure `i64` scalars with zero heap allocations.
//! 2. `compute_dead_return_fns`: identifies internal functions whose boxed return values
//!    (e.g. `Map.remove -> Option[V]`) are unused at every reachable callsite.
//! 3. `compute_inline_pod_allocs`: eliminates temporary stack slots on `AllocRecord`s flowing
//!    solely into `flat_pod_push` or uniquely owned flat-POD `StoreIndex` (plus dead self-copy
//!    field elision when writing back unchanged fields from a borrowed flat-POD load).
//! 4. `build_block_chains`: absorbs pure non-trapping `if`/`if-else` diamonds into branchless
//!    KIR `select` instructions and chains single-predecessor linear continuations.
//! 5. `compute_ssa_locals`: promotes read-only params, arm-private temps, single-chain locals,
//!    and textually-ordered dominated single-store locals directly to KIR SSA registers
//!    (avoiding redundant `stack_slot`s in large functions).

use std::collections::{BTreeMap, BTreeSet};
use taut_mir::{BasicBlock, BlockId, MirFunction, MirInst, MirTerminator, MirVal};

use super::analysis::flat_pod_list_words_if_enabled;
use super::prep::KovaProgramMeta;
use super::types::*;
pub(crate) use super::ssa_promote::*;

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
            || super::moving_enum::ty_has_custom_drop(Some(rname), meta)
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
    for (fi, f) in funcs.iter().enumerate() {
        if f.name == "main" {
            continue;
        }
        if meta.is_some_and(|m| m.ffi_exports.contains_key(&f.name)) {
            continue;
        }
        if sigs.get(&f.name).is_some_and(|s| s.ret == KirRet::Scalar(KirScalar::Ptr)) {
            // Do NOT elide `AllocEnum` when any variant carries a heap/pointer payload (e.g.
            // `Result[Payload, Text]`, `Option[Bytes]`): skipping the enum shell without dropping
            // the payload would leak its owned COW/Record fields, whereas routing it through
            // `fresh_enum_return_fns` + `emit_drop_discarded_fresh_enum` reclaims BOTH payload
            // and enum shell. Scalar-only enums (e.g. `Option[Int]` from `Map.remove`) still
            // skip allocation cleanly.
            let (ref val_tys, _, ref val_ty_names, _) = inferred_funcs[fi];
            let ret_has_custom_drop = !f.ret_ty.is_empty()
                && super::moving_enum::ty_has_custom_drop(Some(f.ret_ty.as_str()), meta);
            let has_ptr_or_drop_enum = ret_has_custom_drop
                || f.blocks.iter().any(|bb| {
                    bb.insts.iter().any(|inst| {
                        if let MirInst::AllocEnum { dst, fields, .. } = inst {
                            fields.iter().any(|fv| val_tys.get(fv).copied() == Some(KirScalar::Ptr))
                                || super::moving_enum::ty_has_custom_drop(
                                    val_ty_names.get(dst).map(String::as_str),
                                    meta,
                                )
                        } else {
                            false
                        }
                    })
                });
            if !has_ptr_or_drop_enum {
                candidates.insert(f.name.clone());
            }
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
    layouts: &LayoutTables,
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
                        if let Ok(slot) = layouts.field_slot_checked_ro(&f.name, rec_tn, field) {
                            field_load_origin.insert(*dst, (l, idx, slot));
                        }
                    }
                }
                MirInst::AllocRecord { dst, record, fields, .. } => {
                    if !escaped_vals.contains(dst)
                        && !is_unboxed_scalar_rec(record, unboxed_scalar_records)
                        && total_uses.get(dst).copied().unwrap_or(0) == 1
                    {
                        let nwords = layouts.record_word_count_ro(record, fields);
                        if nwords >= 1 && nwords <= 6 && fields.len() == nwords {
                            let mut ordered: Vec<Option<MirVal>> = vec![None; nwords];
                            let mut ok = true;
                            for (fname, fv) in fields {
                                let slot = layouts.field_slot_for_ro(Some(record), fname);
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
    _local_ty_names: &BTreeMap<String, String>,
    escaping_locals: &BTreeSet<String>,
    inout_param_map: &BTreeMap<String, usize>,
    checked_overflow: bool,
    uses_taut_rt: bool,
    text_cmp_vals: &BTreeSet<MirVal>,
    unit_enum_eq_vals: &BTreeSet<MirVal>,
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
            | MirInst::RcMove { .. }
            | MirInst::DropLocal { .. } => {}
            MirInst::LoadLocal { name, .. } => {
                if escaping_locals.contains(name) || inout_param_map.contains_key(name) {
                    return false;
                }
            }
            MirInst::StoreLocal { name, .. } => {
                if escaping_locals.contains(name) || inout_param_map.contains_key(name) {
                    return false;
                }
                // Keep all Perceus / MVS RC-managed pointer locals (List, Bytes, Text, Record,
                // Enum, Map, Set, Channel, Tuple, opaque handles) strictly untouched by diamond
                // speculation: raw `select.ptr<as0>` skips both retain and old-slot drop.
                let lty = local_tys.get(name).copied().unwrap_or(KirScalar::I64);
                if uses_taut_rt && lty == KirScalar::Ptr {
                    return false;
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
                dst,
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
                    "BitAnd" | "BitOr" | "BitXor" | "And" | "Or" | "Implies" | "ULt" | "ULe"
                    | "UGt" | "UGe" => {}
                    "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" => {
                        if text_cmp_vals.contains(dst)
                            || unit_enum_eq_vals.contains(dst)
                            || (uses_taut_rt && lt == KirScalar::Ptr && rt == KirScalar::Ptr)
                        {
                            return false;
                        }
                    }
                    _ => return false,
                }
            }
            MirInst::CastInt { operand, .. } => {
                if val_tys.get(operand) == Some(&KirScalar::F64) {
                    return false;
                }
            }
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
            &f.text_cmp_vals,
            &f.unit_enum_eq_vals,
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
                    &f.text_cmp_vals,
                    &f.unit_enum_eq_vals,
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

