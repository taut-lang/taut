//! MVS Copy-on-Write Analysis & Compile-Time KIR Soundness Translation Validator.
//!
//! Provides two independent lines of defense for Kova backend soundness:
//!   1. **Exact CFG MVS CoW Analysis** (`compute_live_local_copies`, `compute_mvs_cow_info`):
//!      - Backward local-variable liveness + single-use same-block move detection.
//!      - Fixpoint propagation of borrowed container extractions (`LoadIndex`, `FieldLoad`,
//!        `TupleLoad`, `EnumFieldLoad`) and live-local copies across ALL `if`/`match`/`??`/loop
//!        `BlockParam` (Phi) and `SelectDiamond` merge edges.
//!   2. **Fail-Closed KIR Translation Validator** (`validate_fn_kir_soundness`):
//!      - Independently audits the *actual emitted KIR text* of every lowered function:
//!        * Check 1 (MVS/RC Conservation): every aliased/borrowed COW container (`List`/`Bytes`)
//!          flowing into a mutable/escaping slot, aggregate, non-readonly/Ptr-returning call,
//!          or `ret` MUST be covered by an emitted `call.void @kova_taut_rc_inc(...)`.
//!        * Check 2 (`load.invariant` Aliasing): no `load.invariant` may alias a post-init
//!          `store` or mutable `call` argument on the same base pointer & offset.

use std::collections::{BTreeMap, BTreeSet};
use taut_mir::{BasicBlock, BlockId, MirFunction, MirInst, MirTerminator, MirVal};

use super::ssa_opt::is_unboxed_scalar_rec;
use super::prep::KovaProgramMeta;
use super::types::*;

/// Per-function MVS Copy-on-Write aliasing metadata & dead-value tracking.
#[derive(Debug, Default)]
pub(crate) struct MvsCowInfo {
    /// Values extracted out of an owning container/aggregate (`LoadIndex`, `FieldLoad`,
    /// `TupleLoad`, `EnumFieldLoad`) OR merged from any aliased/borrowed value across
    /// `Jump`/`Branch` `BlockParam` (Phi) / `SelectDiamond` edges.
    pub(crate) val_borrowed_extract: BTreeSet<MirVal>,
    /// Locals that may be mutated, passed `inout`, passed to non-readonly or Ptr-returning calls,
    /// copied to another local/aggregate, passed through block params, or returned.
    pub(crate) may_mutate_or_escape_locals: BTreeSet<String>,
    /// `Call` `dst`s (`push`/`bytes_set`/`list_pop_shrink`/`list_clear`/`bytes_append`)
    /// whose `args[0]` is a `FieldLoad(target, field)` immediately written back to the
    /// exact same `(target, field)` via `FieldStore` in the same block (in-place RMW!).
    pub(crate) field_rmw_call_dsts: BTreeSet<MirVal>,
    /// Same-block field RMW calls on non-static-unique records: maps call `dst` -> parent record
    /// `MirVal` so `calls.rs` guards `rc_inc` with `@kova_taut_rc_inc_if_rec_shared(parent, field)`
    /// (zero CoW/leak when `parent` is unique at runtime, full CoW when `parent` is shared).
    pub(crate) field_rmw_guarded_parent: BTreeMap<MirVal, MirVal>,
    /// All `MirVal`s read by at least one instruction or terminator in the function.
    pub(crate) used_vals: BTreeSet<MirVal>,
    /// True if the function performs any container/field/memory mutation or non-readonly call.
    pub(crate) fn_has_mutation: bool,
    /// `EnumFieldLoad` `dst` values performing a moving unwrap out of a single-use fresh enum.
    pub(crate) moving_enum_unwraps: BTreeSet<MirVal>,
    /// `TupleLoad` `dst` values performing a moving single-slot unpack out of a dying fresh tuple.
    pub(crate) moving_tuple_unwraps: BTreeSet<MirVal>,
    /// Borrowed COW `FieldLoad` values promoted to owned `+1` temps (retained at `FieldLoad`,
    /// removed from `val_borrowed_extract`, released via `FreshCowTempPlan`) because they stay
    /// live across a conflicting non-RMW `FieldStore` or parent-local mutation/overwrite.
    pub(crate) promoted_cow_field_loads: BTreeSet<MirVal>,
    /// `__mir_rmw_*` temp list slots whose sole `StoreLocal` comes from `FieldLoad(parent, _)`
    /// in the same block, mapped to that `parent` record `MirVal` (guarded by `parent[-8] == 1`).
    pub(crate) rmw_list_parent_val: BTreeMap<String, MirVal>,
    /// Full enclosing `FieldLoad` ancestor record chain `[direct_parent, grandparent, ...]` for each
    /// `__mir_rmw_*` temp list slot so nested `a.b.list[i] = v` guards EVERY ancestor record.
    pub(crate) rmw_list_ancestors: BTreeMap<String, Vec<MirVal>>,
    /// Leaf `FieldLoad`/`LoadIndex` `MirVal`s (from `MirFunction::inout_move_out_loads` or
    /// `taut-lower`'s `__io_val_*`/`__rmw_val_*` RMW temporaries) lowered with Kova's zero-CoW
    /// unique move-out (mapped to their ordered ancestor container `MirVal`s above `target`).
    pub(crate) kova_move_out_loads: BTreeMap<MirVal, Vec<MirVal>>,
    /// `__mir_rmw_*` slots whose every `StoreLocal` value is already guarded by
    /// `kova_move_out_loads` (`mo_uniq` / `mo_sh`), so `emit_rmw_parent_cow_guard` must not
    /// emit a duplicate `rc_inc`.
    pub(crate) rmw_move_out_slots: BTreeSet<String>,
    /// `(BlockId, inst_idx)` of `StoreIndex` / `FieldStore` sites across which ZERO raw
    /// un-`rc_inc`'d borrowed COW `FieldLoad`/`LoadIndex` SSA values remain live in registers.
    pub(crate) safe_cow_overwrite_sites: BTreeSet<(BlockId, usize)>,
    /// Single-def read-only record borrow locals (e.g. `RecordUpdate` base temp) whose uses all
    /// occur in the same block with zero intervening mutations/calls (never need `mark_record_shared`).
    pub(crate) dead_ro_rec_locals: BTreeSet<String>,
    /// Non-escaping read-only cursor locals whose every `StoreLocal` is a field/index projection
    /// rooted solely in immutable non-`inout` parameters (zero `rc_inc` and zero overwrite/exit `rc_dec`).
    pub(crate) param_borrowed_ro_locals: BTreeSet<String>,
    /// Per-block `Jump` incoming aliased heap-record arguments that must emit `mark_rec_shared`
    /// on that specific incoming edge so a mixed-ownership non-loop record `BlockParam` preserves
    /// unique ownership (`hdr = 1`) along its fresh incoming arm(s).
    pub(crate) edge_mark_rec_shared: BTreeMap<BlockId, Vec<MirVal>>,
}

/// Exact backward local-variable liveness + single-use same-block check for MVS CoW.
/// A `LoadLocal { dst, name, .. }` is omitted from `val_live_local_copy` (treated as a
/// zero-refcount last-use move) ONLY when ALL four hold:
///   1. `name` is not address-taken (`!escaping_locals.contains(name)`),
///   2. `name` is dead immediately after this `LoadLocal` on all CFG paths (with all
///      `inout` parameters treated as live-out at `Return`),
///   3. `dst` has at most one syntactic use (`use_count <= 1`), AND
///   4. that single use (if any) resides in the SAME basic block as the `LoadLocal`.
pub(crate) fn compute_live_local_copies(
    f: &MirFunction,
    escaping_locals: &BTreeSet<String>,
    fsig: Option<&FnSig>,
    val_tys: Option<&BTreeMap<MirVal, KirScalar>>,
    sigs: Option<&BTreeMap<String, FnSig>>,
    val_ty_names: Option<&BTreeMap<MirVal, String>>,
) -> BTreeSet<MirVal> {
    let n = f.blocks.len();
    let mut bb_idx_map: BTreeMap<BlockId, usize> = BTreeMap::new();
    for (i, bb) in f.blocks.iter().enumerate() {
        bb_idx_map.insert(bb.id, i);
    }
    let live_out_param_names: BTreeSet<&str> = f
        .params
        .iter()
        .enumerate()
        .filter(|(pi, _)| {
            if f.inout_params.contains(pi) {
                return true;
            }
            let Some(sig) = fsig else {
                return false;
            };
            sig.uses_borrowed_cow_params
                || is_non_escaping_readonly_sig(sig)
                || sig.inout_indices.contains(pi)
                || sig.param_is_non_escaping_ro(*pi)
                || sig.param_returns_raw_ptr(*pi)
                || sig.param_escapes_raw_ptr(*pi)
        })
        .map(|(_, (nm, _))| nm.as_str())
        .collect();
    fn for_each_inst_val_use(inst: &MirInst, mut cb: impl FnMut(MirVal)) {
        match inst {
        MirInst::StoreLocal { val, .. } => cb(*val),
        MirInst::UnaryOp { operand, .. } | MirInst::CastInt { operand, .. } => cb(*operand),
        MirInst::BinOp { lhs, rhs, .. } => {
            cb(*lhs);
            cb(*rhs);
        }
        MirInst::LoadIndex { target, index, .. } => {
            cb(*target);
            cb(*index);
        }
        MirInst::StoreIndex { index, val, .. } => {
            cb(*index);
            cb(*val);
        }
        MirInst::AllocRecord { fields, .. } => {
            for (_, fv) in fields {
                cb(*fv);
            }
        }
        MirInst::AllocEnum { fields, .. } => {
            for fv in fields {
                cb(*fv);
            }
        }
        MirInst::EnumTagEq { target, .. }
        | MirInst::EnumFieldLoad { target, .. }
        | MirInst::TupleLoad { target, .. }
        | MirInst::FieldLoad { target, .. } => cb(*target),
        MirInst::AllocTuple { elems, .. } | MirInst::AllocList { elems, .. } => {
            for e in elems {
                cb(*e);
            }
        }
        MirInst::FieldStore { target, val, .. } => {
            cb(*target);
            cb(*val);
        }
        MirInst::Call { args, .. } => {
            for a in args {
                cb(*a);
            }
        }
        MirInst::MethodCall { receiver, args, .. } => {
            cb(*receiver);
            for a in args {
                cb(*a);
            }
        }
        MirInst::MemLoad { ptr, .. } => cb(*ptr),
        MirInst::MemStore { ptr, val, .. } => {
            cb(*ptr);
            cb(*val);
        }
        _ => {}
        }
    }
    fn for_each_term_val_use(term: &MirTerminator, mut cb: impl FnMut(MirVal)) {
        match term {
        MirTerminator::Return(Some(rv)) => cb(*rv),
        MirTerminator::Jump { args, .. } => {
            for a in args {
                cb(*a);
            }
        }
        MirTerminator::Branch {
            cond,
            then_args,
            else_args,
            ..
        } => {
            cb(*cond);
            for a in then_args.iter().chain(else_args.iter()) {
                cb(*a);
            }
        }
        _ => {}
        }
    }
    let mut val_uses: BTreeMap<MirVal, (usize, BlockId)> = BTreeMap::new();
    let mut add_use = |v: MirVal, bid: BlockId| {
        val_uses
            .entry(v)
            .and_modify(|(c, b)| {
                *c += 1;
                *b = bid;
            })
            .or_insert((1, bid));
    };
    let is_ptr_val = |v: MirVal| -> bool {
        val_tys.is_none_or(|vt| vt.get(&v).copied().unwrap_or(KirScalar::Ptr) == KirScalar::Ptr)
    };
    let mut load_local_name: BTreeMap<MirVal, &str> = BTreeMap::new();
    let mut origin_loads: BTreeMap<MirVal, Vec<MirVal>> = BTreeMap::new();
    for bb in &f.blocks {
        let bid = bb.id;
        for inst in &bb.insts {
            if let MirInst::LoadLocal { dst, name, .. } = inst
                && is_ptr_val(*dst)
            {
                load_local_name.insert(*dst, name.as_str());
                origin_loads.insert(*dst, vec![*dst]);
            }
            for_each_inst_val_use(inst, |v| add_use(v, bid));
        }
        for_each_term_val_use(&bb.term, |v| add_use(v, bid));
    }
    // Propagate borrowed `LoadLocal` origins through the shared borrowing classifier
    // (`FieldLoad`/`LoadIndex`/`TupleLoad`/`EnumFieldLoad`, raw data pointer intrinsics like
    // `bytes_ptr`/`list_data_ptr`/`text_cstr_ptr`/`__kova_*`, pointer arithmetic `wrapping_add`/
    // `Add`/`Sub`/`__ptr_add`, casts `CastInt`, `BlockParam`s, and raw-pointer local aliases)
    // so a heap local is NEVER last-use-moved while a sibling borrowed pointer from it is live!
    let mut raw_ptr_derived: BTreeSet<MirVal> = BTreeSet::new();
    let mut raw_ptr_local_vals: BTreeMap<String, Vec<MirVal>> = BTreeMap::new();
    let merge_origins_raw =
        |map: &mut BTreeMap<MirVal, Vec<MirVal>>, src: MirVal, dst: MirVal| -> bool {
            let Some(src_list) = map.get(&src).cloned() else {
                return false;
            };
            let entry = map.entry(dst).or_default();
            let before = entry.len();
            for ol in src_list {
                if !entry.contains(&ol) {
                    entry.push(ol);
                }
            }
            entry.len() != before
        };
    let mut orig_changed = true;
    while orig_changed {
        orig_changed = false;
        for bb in &f.blocks {
            for inst in &bb.insts {
                if let MirInst::StoreLocal { name, val } = inst
                    && raw_ptr_derived.contains(val)
                {
                    let e = raw_ptr_local_vals.entry(name.clone()).or_default();
                    if !e.contains(val) {
                        e.push(*val);
                        orig_changed = true;
                    }
                } else if let MirInst::LoadLocal { dst, name, .. } = inst
                    && let Some(vs) = raw_ptr_local_vals.get(name).cloned()
                {
                    if raw_ptr_derived.insert(*dst) {
                        orig_changed = true;
                    }
                    for sv in vs {
                        if merge_origins_raw(&mut origin_loads, sv, *dst) {
                            orig_changed = true;
                        }
                    }
                } else if let (Some(sigs_m), Some(vtn_m)) = (sigs, val_ty_names)
                    && let Some((dst, ps)) = super::borrow_release::raw_ptr_return_parents(inst, sigs_m, vtn_m)
                {
                    for p in ps {
                        if raw_ptr_derived.contains(&p) || origin_loads.contains_key(&p) {
                            if raw_ptr_derived.insert(dst) { orig_changed = true; }
                            if merge_origins_raw(&mut origin_loads, p, dst) { orig_changed = true; }
                        }
                    }
                } else if let Some(bk) = super::borrow_release::classify_borrow_inst(inst) {
                    match bk {
                        super::borrow_release::BorrowInstKind::PtrProjection { dst, parent } => {
                            if is_ptr_val(dst)
                                && merge_origins_raw(&mut origin_loads, parent, dst)
                            {
                                orig_changed = true;
                            }
                        }
                        super::borrow_release::BorrowInstKind::RawPtrDerive { dst, parent } => {
                            if raw_ptr_derived.insert(dst) {
                                orig_changed = true;
                            }
                            if merge_origins_raw(&mut origin_loads, parent, dst) {
                                orig_changed = true;
                            }
                        }
                        super::borrow_release::BorrowInstKind::PtrArithOrCast {
                            dst,
                            srcs,
                            is_explicit_ptr_op,
                        } => {
                            for src in srcs.into_iter().flatten() {
                                let src_is_raw = raw_ptr_derived.contains(&src);
                                let propagate = src_is_raw
                                    || (is_explicit_ptr_op
                                        && (is_ptr_val(src) || origin_loads.contains_key(&src)))
                                    || (is_ptr_val(dst) && origin_loads.contains_key(&src));
                                if propagate {
                                    if (src_is_raw || is_explicit_ptr_op)
                                        && raw_ptr_derived.insert(dst)
                                    {
                                        orig_changed = true;
                                    }
                                    if merge_origins_raw(&mut origin_loads, src, dst) {
                                        orig_changed = true;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            match &bb.term {
                MirTerminator::Jump { target, args } => {
                    if let Some(&ti) = bb_idx_map.get(target) {
                        for (a, bp) in args.iter().zip(f.blocks[ti].params.iter()) {
                            let is_raw = raw_ptr_derived.contains(a);
                            if is_raw && raw_ptr_derived.insert(bp.val) {
                                orig_changed = true;
                            }
                            if (is_raw || is_ptr_val(bp.val))
                                && merge_origins_raw(&mut origin_loads, *a, bp.val)
                            {
                                orig_changed = true;
                            }
                        }
                    }
                }
                MirTerminator::Branch {
                    then_bb,
                    then_args,
                    else_bb,
                    else_args,
                    ..
                } => {
                    for (tgt, a_list) in [(*then_bb, then_args), (*else_bb, else_args)] {
                        if let Some(&ti) = bb_idx_map.get(&tgt) {
                            for (a, bp) in a_list.iter().zip(f.blocks[ti].params.iter()) {
                                let is_raw = raw_ptr_derived.contains(a);
                                if is_raw && raw_ptr_derived.insert(bp.val) {
                                    orig_changed = true;
                                }
                                if (is_raw || is_ptr_val(bp.val))
                                    && merge_origins_raw(&mut origin_loads, *a, bp.val)
                                {
                                    orig_changed = true;
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
    let mut local_raw_ptr_parents: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (lname, vs) in &raw_ptr_local_vals {
        for v in vs {
            if let Some(ols) = origin_loads.get(v) {
                for ol in ols {
                    if let Some(&root_ln) = load_local_name.get(ol)
                        && root_ln != lname.as_str()
                    {
                        local_raw_ptr_parents
                            .entry(lname.clone())
                            .or_default()
                            .insert(root_ln.to_string());
                    }
                }
            }
        }
    }
    let step_back_vals = |inst: &MirInst, live_vals: &mut BTreeSet<MirVal>| {
        if let Some(d) = super::ssa_promote::inst_dst(inst) {
            live_vals.remove(&d);
        }
        for_each_inst_val_use(inst, |v| {
            if origin_loads.contains_key(&v) {
                live_vals.insert(v);
            }
        });
    };
    let step_back = |inst: &MirInst, live: &mut BTreeSet<String>| match inst {
        MirInst::StoreLocal { name, .. } => {
            live.remove(name);
        }
        MirInst::LoadLocal { name, .. } | MirInst::AddrOfLocal { name, .. } => {
            live.insert(name.clone());
        }
        MirInst::StoreIndex { target, .. } => {
            live.insert(target.clone());
        }
        MirInst::AllocRecord {
            reuse_from: Some(rn),
            ..
        } => {
            live.insert(rn.clone());
        }
        MirInst::Call { dst, .. } => {
            if let Some(ps) = f.call_inout_writebacks.get(dst) {
                for (_, ln) in ps {
                    live.insert(ln.clone());
                }
            }
        }
        MirInst::MethodCall {
            dst,
            inout_slot,
            inout_field,
            ..
        } => {
            if let Some(s) = inout_slot {
                live.insert(s.clone());
            }
            if let Some((s, _)) = inout_field {
                live.insert(s.clone());
            }
            if let Some(ps) = f.call_inout_writebacks.get(dst) {
                for (_, ln) in ps {
                    live.insert(ln.clone());
                }
            }
        }
        _ => {}
    };
    let mut live_in: Vec<BTreeSet<String>> = vec![BTreeSet::new(); n];
    let mut live_out: Vec<BTreeSet<String>> = vec![BTreeSet::new(); n];
    let mut live_vals_in: Vec<BTreeSet<MirVal>> = vec![BTreeSet::new(); n];
    let mut live_vals_out: Vec<BTreeSet<MirVal>> = vec![BTreeSet::new(); n];
    let mut changed = true;
    while changed {
        changed = false;
        for i in (0..n).rev() {
            let mut out = BTreeSet::new();
            let mut out_vals = BTreeSet::new();
            match &f.blocks[i].term {
                MirTerminator::Jump { target, .. } => {
                    if let Some(&si) = bb_idx_map.get(target) {
                        out.extend(live_in[si].iter().cloned());
                        out_vals.extend(live_vals_in[si].iter().copied());
                    }
                }
                MirTerminator::Branch {
                    then_bb, else_bb, ..
                } => {
                    if let Some(&si) = bb_idx_map.get(then_bb) {
                        out.extend(live_in[si].iter().cloned());
                        out_vals.extend(live_vals_in[si].iter().copied());
                    }
                    if let Some(&si) = bb_idx_map.get(else_bb) {
                        out.extend(live_in[si].iter().cloned());
                        out_vals.extend(live_vals_in[si].iter().copied());
                    }
                }
                MirTerminator::Return(_) => {
                    for &nm in &live_out_param_names {
                        out.insert(nm.to_string());
                    }
                }
                MirTerminator::Unreachable => {}
            }
            for_each_term_val_use(&f.blocks[i].term, |v| {
                if origin_loads.contains_key(&v) {
                    out_vals.insert(v);
                }
            });
            let mut inn = out.clone();
            let mut inn_vals = out_vals.clone();
            for inst in f.blocks[i].insts.iter().rev() {
                step_back(inst, &mut inn);
                step_back_vals(inst, &mut inn_vals);
            }
            for bp in &f.blocks[i].params {
                inn_vals.remove(&bp.val);
            }
            if out != live_out[i]
                || inn != live_in[i]
                || out_vals != live_vals_out[i]
                || inn_vals != live_vals_in[i]
            {
                live_out[i] = out;
                live_in[i] = inn;
                live_vals_out[i] = out_vals;
                live_vals_in[i] = inn_vals;
                changed = true;
            }
        }
    }
    let mut live_copies = BTreeSet::new();
    for (i, bb) in f.blocks.iter().enumerate() {
        let mut live = live_out[i].clone();
        let mut live_vals = live_vals_out[i].clone();
        for inst in bb.insts.iter().rev() {
            if let MirInst::LoadLocal { dst, name, .. } = inst {
                let has_live_sibling_borrow = live_vals.iter().any(|v| {
                    origin_loads.get(v).is_some_and(|ols| {
                        ols.iter().any(|ol| {
                            *ol != *dst && load_local_name.get(ol).copied() == Some(name.as_str())
                        })
                    })
                }) || live.iter().any(|ln| {
                    local_raw_ptr_parents
                        .get(ln)
                        .is_some_and(|ps| ps.contains(name.as_str()))
                });
                let is_dead_move = !escaping_locals.contains(name)
                    && !live.contains(name)
                    && !has_live_sibling_borrow
                    && match val_uses.get(dst) {
                        None => true,
                        Some(&(cnt, use_bb)) => cnt <= 1 && use_bb == bb.id,
                    };
                if !is_dead_move {
                    live_copies.insert(*dst);
                }
            }
            step_back(inst, &mut live);
            step_back_vals(inst, &mut live_vals);
        }
    }
    live_copies
}

/// True if `csig` has zero `inout` params and every pointer parameter is provably non-escaping RO.
#[inline]
pub(crate) fn is_non_escaping_readonly_sig(csig: &FnSig) -> bool {
    (csig.inout_indices.is_empty()
        && csig.raw_ptr_escape_param_mask == 0
        && csig.params.iter().enumerate().all(|(i, p)| *p != KirScalar::Ptr || csig.param_is_non_escaping_ro(i)))
        || (csig.is_pure_readonly
            && csig.ret != KirRet::Scalar(KirScalar::Ptr)
            && csig.raw_ptr_return_param_mask == 0
            && csig.raw_ptr_escape_param_mask == 0)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_mvs_cow_info(
    f: &MirFunction,
    sigs: &BTreeMap<String, FnSig>,
    val_ty_names: &BTreeMap<MirVal, String>,
    val_local_origin: &BTreeMap<MirVal, String>,
    val_field_origin: &BTreeMap<MirVal, (MirVal, String)>,
    escaping_locals: &BTreeSet<String>,
    val_live_local_copy: &BTreeSet<MirVal>,
    unique_local_records: &BTreeSet<String>,
    freeable_enum_load_sites: &BTreeSet<(BlockId, usize)>,
    moving_tuple_unwraps: BTreeSet<MirVal>,
    flat_pod_enabled: &BTreeSet<String>,
    flat_enums: &super::flat_enum::FlatEnumRegistry,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
) -> MvsCowInfo {
    let mut info = MvsCowInfo {
        moving_tuple_unwraps,
        ..MvsCowInfo::default()
    };
    let mut may_me: BTreeSet<String> = escaping_locals.clone();

    for &pi in &f.inout_params {
        if let Some((pname, _)) = f.params.get(pi) {
            may_me.insert(pname.clone());
        }
    }
    for pairs in f.call_inout_writebacks.values() {
        for (_, ln) in pairs {
            may_me.insert(ln.clone());
        }
    }

    let mark_local_if_val = |v: &MirVal, set: &mut BTreeSet<String>| {
        if let Some(ln) = val_local_origin.get(v) {
            set.insert(ln.clone());
        }
    };

    // Identify proven shell-free moving enum unwraps, `__mir_rmw_` parent records, and overwrite safety.
    let mut freeable_unwrap_cands: Vec<(BlockId, MirVal, MirVal)> = Vec::new();
    let mut target_enum_loads_in_bb: BTreeMap<(BlockId, MirVal), usize> = BTreeMap::new();
    let mut val_use_counts: BTreeMap<MirVal, usize> = BTreeMap::new();
    let mut rmw_slot_parent: BTreeMap<String, Option<(BlockId, MirVal)>> = BTreeMap::new();
    let mut fl_defs: BTreeMap<MirVal, (BlockId, usize)> = BTreeMap::new();
    let mut fl_raw_uses: BTreeMap<MirVal, Vec<(BlockId, usize)>> = BTreeMap::new();
    let mut local_stores: BTreeMap<String, Vec<(BlockId, usize)>> = BTreeMap::new();
    let mut local_loads: BTreeMap<String, Vec<(BlockId, usize)>> = BTreeMap::new();
    let mut mut_indices: BTreeMap<BlockId, Vec<usize>> = BTreeMap::new();
    for bb in &f.blocks {
        for (ii, inst) in bb.insts.iter().enumerate() {
            match inst {
                MirInst::FieldLoad { dst, .. } | MirInst::LoadIndex { dst, .. } => {
                    fl_defs.insert(*dst, (bb.id, ii));
                }
                MirInst::LoadLocal { name, .. } => {
                    local_loads.entry(name.clone()).or_default().push((bb.id, ii));
                }
                _ => {}
            }
            let is_mut_barrier = match inst {
                MirInst::StoreIndex { .. } | MirInst::FieldStore { .. } | MirInst::MemStore { .. } => true,
                MirInst::Call { callee, .. } => {
                    let is_ro = matches!(callee.as_str(), "Bytes.new" | "bytes_new")
                        || is_readonly_builtin_name(callee)
                        || sigs.get(callee).is_some_and(|s| s.is_pure_readonly);
                    !is_ro
                }
                MirInst::MethodCall { method, .. } => !is_readonly_method_name(method),
                _ => false,
            };
            if is_mut_barrier {
                mut_indices.entry(bb.id).or_default().push(ii);
            }
            if let MirInst::StoreLocal { name, val } = inst {
                local_stores.entry(name.clone()).or_default().push((bb.id, ii));
                if name.starts_with("__mir_rmw_") {
                    let parent = val_field_origin.get(val).map(|(p, _)| (bb.id, *p));
                    rmw_slot_parent
                        .entry(name.clone())
                        .and_modify(|cur| {
                            if *cur != parent {
                                *cur = None;
                            }
                        })
                        .or_insert(parent);
                }
            }
            let mut note_use = |v: MirVal, raw: bool| {
                *val_use_counts.entry(v).or_insert(0) += 1;
                if raw {
                    fl_raw_uses.entry(v).or_default().push((bb.id, ii));
                }
            };
            match inst {
                MirInst::EnumTagEq { target, .. } => {
                    *val_use_counts.entry(*target).or_insert(0) += 1;
                    fl_raw_uses.entry(*target).or_default().push((bb.id, ii));
                }
                MirInst::EnumFieldLoad { dst, target, .. } => {
                    *val_use_counts.entry(*target).or_insert(0) += 1;
                    fl_raw_uses.entry(*target).or_default().push((bb.id, ii));
                    *target_enum_loads_in_bb.entry((bb.id, *target)).or_insert(0) += 1;
                    if freeable_enum_load_sites.contains(&(bb.id, ii)) {
                        freeable_unwrap_cands.push((bb.id, *target, *dst));
                    }
                }
                // `StoreLocal` (non-`__mir_rmw_`) and `AllocRecord` already `rc_inc` borrowed COW fields!
                MirInst::StoreLocal { name, val } => note_use(*val, name.starts_with("__mir_rmw_")),
                MirInst::AllocRecord { fields, .. } => { for (_, v) in fields { note_use(*v, false); } }
                MirInst::MemLoad { ptr: v, .. }
                | MirInst::FieldLoad { target: v, .. }
                | MirInst::TupleLoad { target: v, .. }
                | MirInst::UnaryOp { operand: v, .. }
                | MirInst::CastInt { operand: v, .. } => note_use(*v, true),
                MirInst::LoadIndex { target: a, index: b, .. }
                | MirInst::FieldStore { target: a, val: b, .. }
                | MirInst::StoreIndex { index: a, val: b, .. }
                | MirInst::BinOp { lhs: a, rhs: b, .. }
                | MirInst::MemStore { ptr: a, val: b, .. } => { note_use(*a, true); note_use(*b, true); }
                MirInst::AllocTuple { elems: vs, .. }
                | MirInst::AllocList { elems: vs, .. }
                | MirInst::AllocEnum { fields: vs, .. }
                | MirInst::Call { args: vs, .. } => { for v in vs { note_use(*v, true); } }
                MirInst::MethodCall { receiver, args, .. } => {
                    note_use(*receiver, true);
                    for a in args { note_use(*a, true); }
                }
                _ => {}
            }
        }
        let tidx = bb.insts.len();
        match &bb.term {
            MirTerminator::Return(Some(rv)) => {
                *val_use_counts.entry(*rv).or_insert(0) += 1;
                fl_raw_uses.entry(*rv).or_default().push((bb.id, tidx));
            }
            MirTerminator::Jump { args, .. } => for a in args { *val_use_counts.entry(*a).or_insert(0) += 1; fl_raw_uses.entry(*a).or_default().push((bb.id, tidx)); },
            MirTerminator::Branch { cond, then_args, else_args, .. } => {
                for a in std::iter::once(cond).chain(then_args).chain(else_args) {
                    *val_use_counts.entry(*a).or_insert(0) += 1;
                    fl_raw_uses.entry(*a).or_default().push((bb.id, tidx));
                }
            }
            _ => {}
        }
    }
    // Only mark an `EnumFieldLoad` as a moving unwrap when `FreeableEnumPlan` actually owns and
    // shell-frees `target` at this exact site, `dst` has <= 1 use, `bb` performs only one payload
    // load on `target`, and every variant of `target`'s enum has <= 1 payload field (preventing
    // UAF across `?` error returns and preventing leaks of unextracted sibling payload fields!).
    let enum_has_at_most_one_field = |tn_opt: Option<&str>| -> bool {
        let Some(tn) = tn_opt else {
            return false;
        };
        let base = strip_type_generics(tn);
        if matches!(base.as_str(), "Option" | "Result") {
            return true;
        }
        let Some(m) = meta else {
            return false;
        };
        let mut saw_any = false;
        for ((ename, _), flds) in &m.enum_variant_fields {
            if *ename == base || strip_type_generics(ename) == base {
                saw_any = true;
                if flds.len() > 1 {
                    return false;
                }
            }
        }
        saw_any
    };
    for (bid, target, dst) in freeable_unwrap_cands {
        if val_use_counts.get(&dst).copied().unwrap_or(0) <= 1
            && target_enum_loads_in_bb.get(&(bid, target)).copied().unwrap_or(0) == 1
            && enum_has_at_most_one_field(val_ty_names.get(&target).map(String::as_str))
        {
            info.moving_enum_unwraps.insert(dst);
        }
    }
    for (slot, p_opt) in rmw_slot_parent {
        if let Some((def_bb, parent_v)) = p_opt {
            let same_bb_only = local_loads
                .get(&slot)
                .is_none_or(|ls| ls.iter().all(|&(b, _)| b == def_bb));
            if same_bb_only {
                let mut chain = vec![parent_v];
                let mut cur = parent_v;
                while let Some((grand_p, _)) = val_field_origin.get(&cur) {
                    if chain.contains(grand_p) || chain.len() >= 16 {
                        break;
                    }
                    chain.push(*grand_p);
                    cur = *grand_p;
                }
                info.rmw_list_parent_val.insert(slot.clone(), parent_v);
                info.rmw_list_ancestors.insert(slot, chain);
            }
        }
    }
    let mut cross_bb_raw_fl: BTreeSet<BlockId> = BTreeSet::new();
    let mut same_bb_spans: BTreeMap<BlockId, Vec<(usize, usize)>> = BTreeMap::new();
    for (v, &(def_bb, def_ii)) in &fl_defs {
        if let Some(uses) = fl_raw_uses.get(v) {
            let mut max_ii = def_ii;
            for &(u_bb, u_ii) in uses {
                if u_bb != def_bb {
                    cross_bb_raw_fl.insert(u_bb);
                    cross_bb_raw_fl.insert(def_bb);
                } else if u_ii > max_ii {
                    max_ii = u_ii;
                }
            }
            if max_ii > def_ii {
                same_bb_spans.entry(def_bb).or_default().push((def_ii, max_ii));
            }
        }
    }
    for bb in &f.blocks {
        let spans = same_bb_spans.get(&bb.id);
        for (ii, inst) in bb.insts.iter().enumerate() {
            if matches!(inst, MirInst::StoreIndex { .. } | MirInst::FieldStore { .. })
                && !cross_bb_raw_fl.contains(&bb.id)
                && !spans.is_some_and(|list| list.iter().any(|&(d, u)| d < ii && u > ii))
            {
                info.safe_cow_overwrite_sites.insert((bb.id, ii));
            }
        }
    }

    for bb in &f.blocks {
        let mut field_stores_in_bb: Vec<(MirVal, &str, MirVal)> = Vec::new();
        for inst in &bb.insts {
            if let MirInst::FieldStore {
                target, field, val, ..
            } = inst
            {
                field_stores_in_bb.push((*target, field.as_str(), *val));
            }
        }

        for (ii, inst) in bb.insts.iter().enumerate() {
            match inst {
                MirInst::StoreLocal { val, .. } => {
                    info.used_vals.insert(*val);
                }
                MirInst::AllocTuple { elems, .. } | MirInst::AllocList { elems, .. } => {
                    for e in elems {
                        info.used_vals.insert(*e);
                    }
                }
                MirInst::AllocRecord { fields, .. } => {
                    for (_, fv) in fields {
                        info.used_vals.insert(*fv);
                    }
                }
                MirInst::AllocEnum { fields, .. } => {
                    for fv in fields {
                        info.used_vals.insert(*fv);
                    }
                }
                MirInst::FieldLoad { dst, target, .. } => {
                    info.val_borrowed_extract.insert(*dst);
                    info.used_vals.insert(*target);
                }
                MirInst::TupleLoad { dst, target, .. } => {
                    if !info.moving_tuple_unwraps.contains(dst) {
                        info.val_borrowed_extract.insert(*dst);
                    }
                    info.used_vals.insert(*target);
                }
                MirInst::EnumFieldLoad { dst, target, .. } => {
                    if !info.moving_enum_unwraps.contains(dst) {
                        info.val_borrowed_extract.insert(*dst);
                    }
                    info.used_vals.insert(*target);
                }
                MirInst::LoadIndex {
                    dst, target, index, ..
                } => {
                    info.val_borrowed_extract.insert(*dst);
                    info.used_vals.insert(*target);
                    info.used_vals.insert(*index);
                }
                MirInst::FieldStore { target, val, .. } => {
                    info.used_vals.insert(*target);
                    info.used_vals.insert(*val);
                }
                MirInst::StoreIndex { index, val, .. } => {
                    info.used_vals.insert(*index);
                    info.used_vals.insert(*val);
                }
                MirInst::EnumTagEq { target, .. } => {
                    info.used_vals.insert(*target);
                }
                MirInst::BinOp { lhs, rhs, .. } => {
                    info.used_vals.insert(*lhs);
                    info.used_vals.insert(*rhs);
                }
                MirInst::UnaryOp { operand, .. } | MirInst::CastInt { operand, .. } => {
                    info.used_vals.insert(*operand);
                }
                MirInst::MemLoad { ptr, .. } => {
                    info.used_vals.insert(*ptr);
                }
                MirInst::MemStore { ptr, val, .. } => {
                    info.used_vals.insert(*ptr);
                    info.used_vals.insert(*val);
                }
                MirInst::Call { dst, callee, args, .. } => {
                    if matches!(callee.as_str(), "__cell_get" | "cell_get" | "__closure_get") {
                        info.val_borrowed_extract.insert(*dst);
                    }
                    for a in args {
                        info.used_vals.insert(*a);
                    }
                }
                MirInst::MethodCall { receiver, args, .. } => {
                    info.used_vals.insert(*receiver);
                    for a in args {
                        info.used_vals.insert(*a);
                    }
                }
                _ => {}
            }

            match inst {
                MirInst::StoreIndex { target, val, .. } => {
                    info.fn_has_mutation = true;
                    may_me.insert(target.clone());
                    mark_local_if_val(val, &mut may_me);
                }
                MirInst::FieldStore { target, val, .. } => {
                    info.fn_has_mutation = true;
                    mark_local_if_val(target, &mut may_me);
                    mark_local_if_val(val, &mut may_me);
                }
                MirInst::StoreLocal { name, val } => {
                    if let Some(src) = val_local_origin.get(val) {
                        if src != name {
                            may_me.insert(src.clone());
                        }
                    }
                }
                MirInst::AllocList { elems, .. } | MirInst::AllocTuple { elems, .. } => {
                    for e in elems {
                        mark_local_if_val(e, &mut may_me);
                    }
                }
                MirInst::AllocRecord { fields, .. } => {
                    for (_, fv) in fields {
                        mark_local_if_val(fv, &mut may_me);
                    }
                }
                MirInst::AllocEnum { fields, .. } => {
                    for fv in fields {
                        mark_local_if_val(fv, &mut may_me);
                    }
                }
                MirInst::MemStore { val, .. } => {
                    info.fn_has_mutation = true;
                    mark_local_if_val(val, &mut may_me);
                }
                MirInst::Call {
                    dst, callee, args, ..
                } => {
                    if matches!(
                        callee.as_str(),
                        "push"
                            | "bytes_set"
                            | "bytes_push"
                            | "bytes_push_text"
                            | "bytes_append"
                            | "bytes_append_range"
                            | "bytes_clear"
                            | "list_pop_shrink"
                            | "list_clear"
                    ) && !args.is_empty()
                    {
                        if let Some((ftarget, ffield)) = val_field_origin.get(&args[0]) {
                            let same_origin = |a: MirVal, b: MirVal| -> bool {
                                a == b
                                    || (val_local_origin.get(&a).is_some()
                                        && val_local_origin.get(&a) == val_local_origin.get(&b))
                            };
                            let target_is_unique_rec = val_local_origin
                                .get(ftarget)
                                .is_some_and(|ln| unique_local_records.contains(ln));
                            let no_intervening_mut = super::field_borrow_promote::root_local_origin(
                                *ftarget,
                                val_local_origin,
                                val_field_origin,
                            )
                            .is_some_and(|ln| {
                                fl_defs.get(&args[0]).is_some_and(|&(fl_bb, fl_ii)| {
                                    !super::field_borrow_promote::local_mutated_between_cfg(
                                        f, ln, fl_bb, fl_ii, bb.id, ii, val_local_origin,
                                        val_field_origin,
                                    )
                                })
                            });
                            if no_intervening_mut
                                && field_stores_in_bb.iter().any(|(st, sf, sv)| {
                                    *sv == *dst
                                        && *sf == ffield.as_str()
                                        && same_origin(*st, *ftarget)
                                })
                            {
                                if target_is_unique_rec {
                                    info.field_rmw_call_dsts.insert(*dst);
                                } else if val_use_counts.get(&args[0]).copied().unwrap_or(0) == 1 {
                                    info.field_rmw_guarded_parent.insert(*dst, *ftarget);
                                }
                            }
                        }
                    }
                    let is_builtin_ro = is_readonly_builtin_name(callee);
                    let csig = sigs.get(callee);
                    let is_ro_mut = is_builtin_ro
                        || csig.is_some_and(|s| s.is_pure_readonly);
                    let is_ro_non_esc = is_builtin_ro
                        || csig.is_some_and(is_non_escaping_readonly_sig);
                    if !is_ro_mut {
                        info.fn_has_mutation = true;
                    }
                    if !is_ro_non_esc {
                        let wb_map: BTreeMap<usize, String> = f
                            .call_inout_writebacks
                            .get(dst)
                            .map(|ps| ps.iter().cloned().collect())
                            .unwrap_or_default();
                        for (ai, a) in args.iter().enumerate() {
                            let arg_ro = csig.is_some_and(|s| {
                                super::reclaim::call_arg_is_non_escaping_ro(
                                    s, ai, *a, args, Some(&wb_map), val_local_origin, val_field_origin,
                                )
                            }) || super::reclaim::builtin_arg_is_non_escaping_ro(callee, ai);
                            if !arg_ro {
                                mark_local_if_val(a, &mut may_me);
                            }
                        }
                    }
                }
                MirInst::MethodCall {
                    dst,
                    inout_slot,
                    inout_field,
                    receiver,
                    method,
                    args,
                    ..
                } => {
                    if let Some(s) = inout_slot {
                        may_me.insert(s.clone());
                    }
                    if let Some((s, _)) = inout_field {
                        may_me.insert(s.clone());
                    }
                    let mut wb_map: BTreeMap<usize, String> = BTreeMap::new();
                    if let Some(ps) = f.call_inout_writebacks.get(dst) {
                        for &(pidx, ref ln) in ps {
                            may_me.insert(ln.clone());
                            wb_map.insert(pidx, ln.clone());
                        }
                    }
                    let is_ro = is_readonly_method_name(method);
                    if !is_ro {
                        info.fn_has_mutation = true;
                        let msig = resolve_method_sig(
                            sigs,
                            val_ty_names.get(receiver).map(String::as_str),
                            method,
                        );
                        let io_f = inout_field.as_ref().map(|(s, f)| (s.as_str(), f.as_str()));
                        let recv_ro = inout_slot.is_none()
                            && inout_field.is_none()
                            && msig.is_some_and(|s| {
                                super::reclaim::method_arg_is_non_escaping_ro(
                                    s, 0, *receiver, *receiver, args, inout_slot.as_deref(), io_f,
                                    &wb_map, val_local_origin, val_field_origin,
                                )
                            });
                        if !recv_ro {
                            mark_local_if_val(receiver, &mut may_me);
                        }
                        for (ai, a) in args.iter().enumerate() {
                            let arg_ro = msig.is_some_and(|s| {
                                super::reclaim::method_arg_is_non_escaping_ro(
                                    s, 1 + ai, *a, *receiver, args, inout_slot.as_deref(), io_f,
                                    &wb_map, val_local_origin, val_field_origin,
                                )
                            });
                            if !arg_ro {
                                mark_local_if_val(a, &mut may_me);
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        match &bb.term {
            MirTerminator::Return(Some(rv)) => {
                info.used_vals.insert(*rv);
                mark_local_if_val(rv, &mut may_me);
            }
            MirTerminator::Jump { args, .. } => {
                for a in args {
                    info.used_vals.insert(*a);
                    mark_local_if_val(a, &mut may_me);
                }
            }
            MirTerminator::Branch {
                cond,
                then_args,
                else_args,
                ..
            } => {
                info.used_vals.insert(*cond);
                for a in then_args.iter().chain(else_args.iter()) {
                    info.used_vals.insert(*a);
                    mark_local_if_val(a, &mut may_me);
                }
            }
            _ => {}
        }
    }

    // Fixpoint propagate aliased/borrowed COW values across ALL `if`/`match`/`??`/loop
    // `BlockParam` (Phi) and `SelectDiamond` merge edges so merged values NEVER drop `rc_inc`!
    // For non-loop Jump-only heap-record `BlockParam`s with mixed fresh + aliased arms (e.g.
    // `let dense = match ... { Ok(c) => c, Err(_) => c1 }`), keep the `BlockParam` owned (`hdr=1`
    // along fresh arms) and emit `mark_rec_shared` solely on the aliased incoming `Jump` edge(s).
    let mut block_params_by_id: BTreeMap<BlockId, Vec<MirVal>> = BTreeMap::new();
    let mut succs_by_id: BTreeMap<BlockId, Vec<BlockId>> = BTreeMap::new();
    let mut incoming_jump_args: BTreeMap<(BlockId, usize), Vec<(BlockId, MirVal)>> = BTreeMap::new();
    let mut has_branch_arg: BTreeSet<(BlockId, usize)> = BTreeSet::new();
    for bb in &f.blocks {
        if !bb.params.is_empty() {
            block_params_by_id.insert(bb.id, bb.params.iter().map(|p| p.val).collect());
        }
        match &bb.term {
            MirTerminator::Jump { target, args } => {
                succs_by_id.insert(bb.id, vec![*target]);
                for (k, &a) in args.iter().enumerate() {
                    incoming_jump_args.entry((*target, k)).or_default().push((bb.id, a));
                }
            }
            MirTerminator::Branch {
                then_bb,
                then_args,
                else_bb,
                else_args,
                ..
            } => {
                succs_by_id.insert(bb.id, vec![*then_bb, *else_bb]);
                for k in 0..then_args.len() {
                    has_branch_arg.insert((*then_bb, k));
                }
                for k in 0..else_args.len() {
                    has_branch_arg.insert((*else_bb, k));
                }
            }
            _ => {
                succs_by_id.insert(bb.id, Vec::new());
            }
        }
    }
    let mut mixed_rec_param_cands: BTreeSet<(BlockId, usize, MirVal)> = BTreeSet::new();
    for (&bid, params) in &block_params_by_id {
        let mut visited: BTreeSet<BlockId> = BTreeSet::new();
        let mut stack: Vec<BlockId> = succs_by_id.get(&bid).cloned().unwrap_or_default();
        let mut in_cycle = false;
        while let Some(cur) = stack.pop() {
            if cur == bid {
                in_cycle = true;
                break;
            }
            if visited.insert(cur)
                && let Some(ns) = succs_by_id.get(&cur)
            {
                stack.extend(ns.iter().copied());
            }
        }
        if in_cycle {
            continue;
        }
        for (k, &pv) in params.iter().enumerate() {
            if has_branch_arg.contains(&(bid, k)) {
                continue;
            }
            let ptn = val_ty_names.get(&pv).map(String::as_str);
            if layouts.is_known_heap_record(ptn, unboxed_scalar_records)
                && !is_cow_rc_ty(ptn, flat_pod_enabled, meta)
                && incoming_jump_args.get(&(bid, k)).is_some_and(|v| v.len() >= 2)
            {
                mixed_rec_param_cands.insert((bid, k, pv));
            }
        }
    }
    let mixed_pv_set: BTreeSet<MirVal> = mixed_rec_param_cands.iter().map(|&(_, _, pv)| pv).collect();
    let mut changed = true;
    while changed {
        changed = false;
        for bb in &f.blocks {
            let mut propagate = |target: BlockId, args: &[MirVal]| {
                if let Some(params) = block_params_by_id.get(&target) {
                    for (a, &pv) in args.iter().zip(params.iter()) {
                        if mixed_pv_set.contains(&pv) {
                            continue;
                        }
                        if (info.val_borrowed_extract.contains(a) || val_live_local_copy.contains(a))
                            && info.val_borrowed_extract.insert(pv)
                        {
                            changed = true;
                        }
                    }
                }
            };
            match &bb.term {
                MirTerminator::Jump { target, args } => propagate(*target, args),
                MirTerminator::Branch {
                    then_bb,
                    then_args,
                    else_bb,
                    else_args,
                    ..
                } => {
                    propagate(*then_bb, then_args);
                    propagate(*else_bb, else_args);
                }
                _ => {}
            }
        }
        for &(bid, k, pv) in &mixed_rec_param_cands {
            if info.val_borrowed_extract.contains(&pv) {
                continue;
            }
            if let Some(in_edges) = incoming_jump_args.get(&(bid, k))
                && in_edges.iter().all(|(_, a)| {
                    info.val_borrowed_extract.contains(a) || val_live_local_copy.contains(a)
                })
                && info.val_borrowed_extract.insert(pv)
            {
                changed = true;
            }
        }
    }
    for &(bid, k, pv) in &mixed_rec_param_cands {
        if info.val_borrowed_extract.contains(&pv) {
            continue;
        }
        if let Some(in_edges) = incoming_jump_args.get(&(bid, k)) {
            for &(pred_bb, a) in in_edges {
                if info.val_borrowed_extract.contains(&a) || val_live_local_copy.contains(&a) {
                    let entry = info.edge_mark_rec_shared.entry(pred_bb).or_default();
                    if !entry.contains(&a) {
                        entry.push(a);
                    }
                }
            }
        }
    }

    for (lname, stores) in &local_stores {
        if stores.len() == 1 && !may_me.contains(lname) {
            let (def_bb, def_ii) = stores[0];
            if let Some(loads) = local_loads.get(lname)
                && !loads.is_empty()
                && loads.iter().all(|&(b, u)| b == def_bb && u > def_ii)
            {
                let max_u = loads.iter().map(|&(_, u)| u).max().unwrap_or(def_ii);
                let has_barrier = mut_indices
                    .get(&def_bb)
                    .is_some_and(|ms| ms.iter().any(|&m| m > def_ii && m < max_u));
                if !has_barrier {
                    info.dead_ro_rec_locals.insert(lname.clone());
                }
            }
        }
    }

    info.param_borrowed_ro_locals = super::reclaim::compute_param_borrowed_ro_locals(
        f,
        escaping_locals,
        &may_me,
        val_ty_names,
        flat_pod_enabled,
        flat_enums,
        meta,
    );
    info.param_borrowed_ro_locals
        .extend(super::borrow_release::compute_ro_local_aliases(
            f,
            escaping_locals,
            &may_me,
            val_local_origin,
            val_live_local_copy,
            sigs,
            val_ty_names,
        ));
    info.may_mutate_or_escape_locals = may_me;
    info
}

pub(crate) use super::record_cow::*;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum PtrOff {
    Exact(i64),
    Min(i64),
    Any,
}

fn offsets_may_alias(a: PtrOff, b: PtrOff) -> bool {
    match (a, b) {
        (PtrOff::Exact(x), PtrOff::Exact(y)) => x == y,
        (PtrOff::Exact(x), PtrOff::Min(m)) | (PtrOff::Min(m), PtrOff::Exact(x)) => x >= m,
        _ => true,
    }
}

/// Compile-time Fail-Closed Translation Validator on the *actual emitted KIR* of function `f`.
///
/// 1. **MVS CoW `rc_inc` Conservation**: verifies every reachable MIR sink consuming an
///    aliased/borrowed COW value (`List`/`Bytes`) has an actual `call.void @kova_taut_rc_inc`
///    covering its KIR SSA register (or `freeze`/`bitcast`/`select` alias) in `fn_kir`.
/// 2. **`load.invariant` Aliasing Soundness**: verifies no emitted `load.invariant` aliases
///    any post-init `store` or mutable `call` argument on the same base pointer & offset.
/// 3. **Record MVS Mutation Conservation**: verifies every reachable non-unique heap
///    `MirInst::FieldStore` clones into a fresh `@kova_taut_alloc_words` buffer rather than
///    mutating a shared/borrowed record in-place.
#[allow(clippy::too_many_arguments)]
pub(crate) fn validate_fn_kir_soundness(
    fn_kir: &str,
    f: &MirFunction,
    emitted_blocks: &[&BasicBlock],
    sigs: &BTreeMap<String, FnSig>,
    val_ty_names: &BTreeMap<MirVal, String>,
    local_ty_names: &BTreeMap<String, String>,
    val_local_origin: &BTreeMap<MirVal, String>,
    val_live_local_copy: &BTreeSet<MirVal>,
    mvs_cow: &MvsCowInfo,
    unique_local_lists: &BTreeSet<String>, unique_local_records: &BTreeSet<String>,
    unboxed_scalar_records: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    dead_return_enum_allocs: &BTreeSet<MirVal>,
    inline_pod_allocs: &BTreeMap<MirVal, Vec<MirVal>>,
    stack_array_locals: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
    first_bb_is_targeted: bool,
) -> Result<(), String> {
    // Check 4 (IEEE-754 float `!=` semantic invariant): bare `fcmp.one` returns `false` on NaN,
    // violating IEEE-754 `NaN != x == true`. Reject fail-closed even for pure scalar functions!
    if fn_kir.contains("= fcmp.one.") {
        return Err(format!(
            "Kova KIR IEEE-754 validation failed in `{}`: bare `fcmp.one` emitted (must lower `!=` via `!(fcmp.oeq)`)",
            f.name
        ));
    }
    // Check 4b (`DEF-28` C-ABI narrow-integer return sign/zero-extension): every call to an
    // `extern "C"` function returning a sub-64-bit integer (`Int8`/`UInt8`/`Int16`/`UInt16`/
    // `Int32`/`UInt32`/`Bool` and C aliases) MUST immediately emit `trunc.i{bits}` + `sext.i64`/
    // `zext.i64` (and `icmp.ne.i1` for `Bool`) on the raw `call.i64` result so undefined upper
    // bits of `rax`/`x0`/`a0` cannot corrupt 64-bit comparisons or arithmetic.
    if let Some(m) = meta
        && !m.extern_fns.is_empty()
    {
        let mut narrow_externs: BTreeMap<String, NarrowCRet> = BTreeMap::new();
        for (ename, (_, eret)) in &m.extern_fns {
            if let Some(nr) = narrow_c_abi_ret_spec(eret.as_deref()) {
                let link_sym = m
                    .extern_fn_link_symbols
                    .get(ename)
                    .map(String::as_str)
                    .unwrap_or(ename.as_str());
                narrow_externs.insert(sanitize_kir_ident(link_sym), nr);
            }
        }
        if !narrow_externs.is_empty() {
            let lines: Vec<&str> = fn_kir
                .lines()
                .map(str::trim)
                .filter(|l| !l.is_empty())
                .collect();
            for (idx, line) in lines.iter().enumerate() {
                let Some((lhs, rhs)) = line.split_once(" = ") else {
                    continue;
                };
                let Some(after_call) = rhs
                    .strip_prefix("call.readonly.")
                    .or_else(|| rhs.strip_prefix("call."))
                else {
                    continue;
                };
                let Some((ret_ty, rest)) = after_call.split_once(" @") else {
                    continue;
                };
                let Some((sym, _)) = rest.split_once('(') else {
                    continue;
                };
                let Some(&nr) = narrow_externs.get(sym) else {
                    continue;
                };
                let raw_reg = lhs.trim();
                if ret_ty.trim() != "i64" {
                    return Err(format!(
                        "Kova KIR C-ABI narrow-return validation failed (DEF-28) in `{}`: `@{}` must be called with `.i64` before narrow extension, found `.{}`",
                        f.name,
                        sym,
                        ret_ty.trim()
                    ));
                }
                let want_trunc = match nr {
                    NarrowCRet::Int { bits, .. } => format!("trunc.i{} {}", bits, raw_reg),
                    NarrowCRet::Bool => format!("trunc.i8 {}", raw_reg),
                };
                let tr_reg = lines
                    .get(idx + 1)
                    .and_then(|l| l.split_once(" = "))
                    .and_then(|(dl, dr)| (dr.trim() == want_trunc).then_some(dl.trim()));
                let Some(tr_reg) = tr_reg else {
                    return Err(format!(
                        "Kova KIR C-ABI narrow-return validation failed (DEF-28) in `{}`: call to `@{}` missing immediate `{}` after `{}`",
                        f.name, sym, want_trunc, raw_reg
                    ));
                };
                match nr {
                    NarrowCRet::Int { signed, .. } => {
                        let want_ext = format!(
                            "{} {}",
                            if signed { "sext.i64" } else { "zext.i64" },
                            tr_reg
                        );
                        let ok = lines
                            .get(idx + 2)
                            .and_then(|l| l.split_once(" = "))
                            .is_some_and(|(_, dr)| dr.trim() == want_ext);
                        if !ok {
                            return Err(format!(
                                "Kova KIR C-ABI narrow-return validation failed (DEF-28) in `{}`: call to `@{}` missing immediate `{}`",
                                f.name, sym, want_ext
                            ));
                        }
                    }
                    NarrowCRet::Bool => {
                        let want_zext = format!("zext.i64 {}", tr_reg);
                        let u8_reg = lines
                            .get(idx + 2)
                            .and_then(|l| l.split_once(" = "))
                            .and_then(|(dl, dr)| (dr.trim() == want_zext).then_some(dl.trim()));
                        let z_reg = lines
                            .get(idx + 3)
                            .and_then(|l| l.split_once(" = "))
                            .and_then(|(dl, dr)| (dr.trim() == "const.i64 0").then_some(dl.trim()));
                        let cmp_ok = match (u8_reg, z_reg) {
                            (Some(u8r), Some(zr)) => {
                                let want_cmp = format!("icmp.ne.i1 {}, {}", u8r, zr);
                                lines
                                    .get(idx + 4)
                                    .and_then(|l| l.split_once(" = "))
                                    .is_some_and(|(_, dr)| dr.trim() == want_cmp)
                            }
                            _ => false,
                        };
                        if !cmp_ok {
                            return Err(format!(
                                "Kova KIR C-ABI narrow-return validation failed (DEF-28) in `{}`: Bool call to `@{}` missing `zext.i64` + `icmp.ne.i1 ..., 0`",
                                f.name, sym
                            ));
                        }
                    }
                }
            }
        }
    }
    // Check 5 (Perceus RC conservation): reject spurious `@kova_taut_rc_inc(%r)` immediately
    // preceding a scalar-returning `call.readonly` on `%r` (permanent unpaired retain / leak).
    if uses_taut_rt {
        let lines: Vec<&str> = fn_kir.lines().map(str::trim).filter(|l| !l.is_empty()).collect();
        for pair in lines.windows(2) {
            if let Some(rest) = pair[0].strip_prefix("call.void @kova_taut_rc_inc(")
                && let Some(reg) = rest.strip_suffix(')')
                && let Some((_, rhs)) = pair[1].split_once(" = call.readonly.")
                && !rhs.starts_with("ptr<")
                && rhs.contains(reg.trim())
            {
                return Err(format!(
                    "Kova KIR RC-conservation validation failed in `{}`: spurious `@kova_taut_rc_inc({})` immediately before scalar-returning `call.readonly`",
                    f.name,
                    reg.trim()
                ));
            }
        }
    }
    // ── Parse actual emitted KIR once for BOTH checks ────────────────────────────────────────
    let mut inced_regs: BTreeSet<String> = BTreeSet::new();
    let mut ptr_aliases: Vec<(String, String)> = Vec::new();
    let mut select_merges: Vec<(String, String, String)> = Vec::new();
    let mut consts: BTreeMap<String, i64> = BTreeMap::new();
    let mut ptr_origins: BTreeMap<String, (String, PtrOff)> = BTreeMap::new();
    let mut fresh_heap_bases: BTreeSet<String> = BTreeSet::new();
    let mut rclone_done_params: BTreeMap<String, String> = BTreeMap::new();
    let mut rclone_slow_jumps: Vec<(String, String)> = Vec::new();
    // Check 6 (Tracked-Borrow Record Header State Machine & Nested FieldStore Non-Poisoning)
    let mut borrowed_slot_recs: Vec<(usize, String, String)> = Vec::new();
    let mut borrow_release_calls: Vec<(usize, String, String)> = Vec::new();
    let mut rec_drop_calls: Vec<(usize, String, String)> = Vec::new();
    let mut slot_stores: Vec<(usize, String, String, String)> = Vec::new();
    let mut slot_loads: BTreeMap<String, String> = BTreeMap::new();
    let mut rclone_slow_slots: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut rclone_slow_cloned: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut rclone_slow_releases: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut raw_poison_regs: Vec<(usize, String)> = Vec::new();
    let mut mark_slot_owned_calls: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    let mut mark_slot_owned_field_vals: BTreeSet<String> = BTreeSet::new();
    let mut blk_start_line: BTreeMap<String, usize> = BTreeMap::new();
    let mut loop_spans: Vec<(usize, usize)> = Vec::new();
    let mut inv_loads: Vec<(usize, String, PtrOff)> = Vec::new();
    // (line_idx, in_entry_blk, is_store, root_base, off)
    let mut mut_sites: Vec<(usize, bool, bool, String, PtrOff)> = Vec::new();
    let mut store_counts: BTreeMap<(String, Option<i64>), usize> = BTreeMap::new();
    let mut in_entry = true;
    let mut cur_blk_lbl = String::new();

    for (line_idx, raw) in fn_kir.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with("fn @") || line == "}" {
            continue;
        }
        if line.ends_with(':') {
            let lbl = line.split('(').next().unwrap_or("").trim().to_string();
            cur_blk_lbl = lbl.clone();
            blk_start_line.insert(lbl.clone(), line_idx);
            in_entry = line.starts_with("entry(")
                || line.starts_with("eu_slow_")
                || line.starts_with("rclone_slow_");
            if lbl.starts_with("rclone_done_")
                && let Some(lp) = line.find('(')
                && let Some(rp) = line.rfind(')')
            {
                let ptext = line[lp + 1..rp].trim();
                if let Some(pname) = ptext.split_whitespace().last() {
                    rclone_done_params.insert(lbl, pname.to_string());
                }
            }
            continue;
        }
        if line.starts_with("jmp ") || line.starts_with("br ") || line.starts_with("br.cold ") {
            if cur_blk_lbl.starts_with("rclone_slow_")
                && let Some(rest) = line.strip_prefix("jmp ")
                && let Some(lp) = rest.find('(')
                && let Some(rp) = rest.rfind(')')
            {
                let tgt = rest[..lp].trim().to_string();
                let arg = rest[lp + 1..rp].trim().to_string();
                rclone_slow_jumps.push((tgt, arg));
            }
            for tok in line.split(|c: char| !c.is_alphanumeric() && c != '_') {
                if let Some(&target_line) = blk_start_line.get(tok)
                    && target_line <= line_idx
                {
                    loop_spans.push((target_line, line_idx));
                }
            }
            continue;
        }
        if let Some(rest) = line.strip_prefix("call.void @kova_taut_rc_inc(")
            && let Some(arg) = rest.strip_suffix(')')
        {
            inced_regs.insert(arg.trim().to_string());
            continue;
        }
        if let Some(rest) = line.strip_prefix("call.void @kova_taut_rc_inc_if_rec_shared(")
            .or_else(|| line.strip_prefix("call.void @kova_taut_rc_inc_and_share_list_if_rec_shared("))
            && let Some(inner) = rest.strip_suffix(')')
            && let Some((_, arg)) = inner.split_once(',')
        {
            inced_regs.insert(arg.trim().to_string());
            continue;
        }
        if let Some(rest) = line.strip_prefix("call.void @kova_taut_rc_inc_if_any_rec_shared(")
            && let Some(inner) = rest.strip_suffix(')')
        {
            let parts: Vec<&str> = inner.split(',').map(str::trim).collect();
            if parts.len() >= 2 {
                inced_regs.insert(parts[1].to_string());
            }
            continue;
        }
        if let Some(rest) = line.strip_prefix("call.void @kova_taut_mark_rec_shared(")
            && let Some(arg) = rest.strip_suffix(')')
        {
            raw_poison_regs.push((line_idx, arg.trim().to_string()));
            continue;
        }
        if let Some(rest) = line.strip_prefix("call.void @kova_taut_borrow_slot_rec(")
            && let Some(arg) = rest.strip_suffix(')')
        {
            borrowed_slot_recs.push((line_idx, cur_blk_lbl.clone(), arg.trim().to_string()));
            continue;
        }
        if let Some(rest) = line.strip_prefix("call.void @kova_taut_release_rec_borrow(")
            && let Some(arg) = rest.strip_suffix(')')
        {
            let a = arg.trim().to_string();
            borrow_release_calls.push((line_idx, cur_blk_lbl.clone(), a.clone()));
            if cur_blk_lbl.starts_with("rclone_slow_") {
                rclone_slow_releases
                    .entry(cur_blk_lbl.clone())
                    .or_default()
                    .push(a);
            }
            continue;
        }
        if let Some(rest) = line.strip_prefix("call.void @kova_taut_mark_rec_slot_owned(")
            && let Some(arg) = rest.strip_suffix(')')
        {
            mark_slot_owned_calls
                .entry(arg.trim().to_string())
                .or_default()
                .push(line_idx);
            continue;
        }
        if let Some(rest) = line.strip_prefix("call.void @kova_taut_mark_rec_slot_owned_field(")
            && let Some(inner) = rest.strip_suffix(')')
        {
            let parts: Vec<&str> = inner.split(',').map(str::trim).collect();
            if let Some(last) = parts.get(3) {
                mark_slot_owned_field_vals.insert((*last).to_string());
            }
            continue;
        }
        if let Some(rest) = line
            .strip_prefix("call.void @__kova_drop_rec_")
            .or_else(|| line.strip_prefix("call.void @__kova_drop_enum_"))
            .or_else(|| line.strip_prefix("call.void @__kova_drop_flat_shell"))
            && let Some(lp) = rest.find('(')
            && let Some(inner) = rest[lp + 1..].strip_suffix(')')
            && let Some(first) = inner.split(',').next()
        {
            rec_drop_calls.push((line_idx, cur_blk_lbl.clone(), first.trim().to_string()));
            continue;
        }
        if let Some(rest) = line.strip_prefix("call.void @kova_taut_drop_exclusive_rec_cows(")
            && let Some(inner) = rest.strip_suffix(')')
            && let Some(first) = inner.split(',').next()
        {
            rec_drop_calls.push((line_idx, cur_blk_lbl.clone(), first.trim().to_string()));
            continue;
        }
        if let Some(rest) = line.strip_prefix("call.void @kova_taut_drop_parent_rec_cows(")
            && let Some(inner) = rest.strip_suffix(')')
        {
            let mut it = inner.split(',').map(str::trim);
            let _parent = it.next();
            if let Some(old_arg) = it.next() {
                rec_drop_calls.push((line_idx, cur_blk_lbl.clone(), old_arg.to_string()));
            }
            continue;
        }
        if let Some((lhs, rhs)) = line.split_once(" = ") {
            let dst = lhs.trim();
            let rhs = rhs.trim();
            if rhs.contains("@kova_taut_alloc_words(") {
                fresh_heap_bases.insert(dst.to_string());
                if cur_blk_lbl.starts_with("rclone_slow_") {
                    rclone_slow_cloned
                        .entry(cur_blk_lbl.clone())
                        .or_default()
                        .insert(dst.to_string());
                }
            }
            if let Some(rest) = rhs.strip_prefix("load.ptr<as0> ") {
                let src_slot = rest.split(',').next().unwrap_or("").trim();
                if src_slot.starts_with('%') {
                    slot_loads.insert(dst.to_string(), src_slot.to_string());
                }
            }
            if let Some(val_s) = rhs.strip_prefix("const.i64 ") {
                if let Ok(k) = val_s.trim().parse::<i64>() {
                    consts.insert(dst.to_string(), k);
                }
            } else if let Some(rest) = rhs.strip_prefix("freeze.ptr<as0> ") {
                let src = rest.trim().to_string();
                ptr_aliases.push((dst.to_string(), src.clone()));
                let orig = ptr_origins
                    .get(&src)
                    .cloned()
                    .unwrap_or((src, PtrOff::Exact(0)));
                ptr_origins.insert(dst.to_string(), orig);
            } else if let Some(rest) = rhs.strip_prefix("bitcast.ptr<as0> ") {
                let src = rest.trim().to_string();
                ptr_aliases.push((dst.to_string(), src));
            } else if let Some(rest) = rhs.strip_prefix("select.ptr<as0> ") {
                let parts: Vec<&str> = rest.split(',').map(str::trim).collect();
                if parts.len() == 3 {
                    select_merges.push((
                        dst.to_string(),
                        parts[1].to_string(),
                        parts[2].to_string(),
                    ));
                }
            } else if let Some(rest) = rhs.strip_prefix("ptr_add.ptr<as0> ") {
                if let Some((base_s, off_s)) = rest.split_once(',') {
                    let base = base_s.trim();
                    let off_reg = off_s.trim();
                    let (root, base_off) = ptr_origins
                        .get(base)
                        .cloned()
                        .unwrap_or_else(|| (base.to_string(), PtrOff::Exact(0)));
                    let next_off = if let Some(&k) = consts.get(off_reg) {
                        match base_off {
                            PtrOff::Exact(o) => PtrOff::Exact(o.saturating_add(k)),
                            PtrOff::Min(m) if k >= 0 => PtrOff::Min(m.saturating_add(k)),
                            _ => PtrOff::Any,
                        }
                    } else {
                        match base_off {
                            PtrOff::Exact(o) if o >= 40 => PtrOff::Min(o),
                            PtrOff::Min(m) if m >= 40 => PtrOff::Min(m),
                            _ => PtrOff::Any,
                        }
                    };
                    ptr_origins.insert(dst.to_string(), (root, next_off));
                }
            } else if rhs.starts_with("load.invariant.") {
                if let Some(after_op) = rhs.split_once(' ').map(|(_, r)| r) {
                    let ptr_s = after_op.split(',').next().unwrap_or("").trim();
                    let (root, off) = ptr_origins
                        .get(ptr_s)
                        .cloned()
                        .unwrap_or_else(|| (ptr_s.to_string(), PtrOff::Exact(0)));
                    inv_loads.push((line_idx, root, off));
                }
            } else if rhs.starts_with("call.") && !rhs.starts_with("call.readonly.") {
                record_mut_call_args(rhs, line_idx, in_entry, &ptr_origins, &mut mut_sites);
            }
        } else if let Some(rest) = line.strip_prefix("store ") {
            let parts: Vec<&str> = rest.split(',').map(str::trim).collect();
            let ptr_s = parts.first().copied().unwrap_or("");
            let val_s = parts.get(1).copied().unwrap_or("");
            if ptr_s.starts_with('%') && val_s.starts_with('%') {
                slot_stores.push((
                    line_idx,
                    cur_blk_lbl.clone(),
                    ptr_s.to_string(),
                    val_s.to_string(),
                ));
                if cur_blk_lbl.starts_with("rclone_slow_") {
                    rclone_slow_slots
                        .entry(cur_blk_lbl.clone())
                        .or_default()
                        .push(ptr_s.to_string());
                }
            }
            let (root, off) = ptr_origins
                .get(ptr_s)
                .cloned()
                .unwrap_or_else(|| (ptr_s.to_string(), PtrOff::Exact(0)));
            if off == PtrOff::Exact(-8) && consts.get(val_s) == Some(&2) {
                raw_poison_regs.push((line_idx, root.clone()));
            }
            let off_key = match off {
                PtrOff::Exact(k) => Some(k),
                _ => None,
            };
            *store_counts.entry((root.clone(), off_key)).or_insert(0) += 1;
            mut_sites.push((line_idx, in_entry, true, root, off));
        } else if line.starts_with("call.") && !line.starts_with("call.readonly.") {
            record_mut_call_args(line, line_idx, in_entry, &ptr_origins, &mut mut_sites);
        }
    }

    // ── Check 2: KIR `load.invariant` aliasing soundness ─────────────────────────────────────
    let in_any_loop = |ln: usize| -> bool {
        loop_spans.iter().any(|&(s, e)| ln >= s && ln <= e)
    };
    for (inv_line, inv_root, inv_off) in &inv_loads {
        for (mut_line, mut_in_entry, is_store, mut_root, mut_off) in &mut_sites {
            if mut_root != inv_root || !offsets_may_alias(*inv_off, *mut_off) {
                continue;
            }
            // Allow one-time initialization stores strictly before `load.invariant`:
            //   - fresh heap allocation (`@kova_taut_alloc_words`) initialized once, OR
            //   - single initialization store outside any loop (entry or straight-line post-loop block).
            let off_key = match mut_off {
                PtrOff::Exact(k) => Some(*k),
                _ => None,
            };
            let single_init_store = *is_store
                && mut_line < inv_line
                && store_counts.get(&(mut_root.clone(), off_key)).copied().unwrap_or(0) == 1
                && (fresh_heap_bases.contains(mut_root)
                    || (*mut_in_entry && !first_bb_is_targeted)
                    || !in_any_loop(*mut_line));
            if single_init_store {
                continue;
            }
            return Err(format!(
                "Kova KIR `load.invariant` soundness violation in `{}`: base `{}` ({:?}) read as invariant at line {} aliases {} at line {} ({:?})",
                f.name,
                inv_root,
                inv_off,
                inv_line,
                if *is_store { "store" } else { "mutable call arg" },
                mut_line,
                mut_off
            ));
        }
    }

    // ── Check 3: Record MVS mutation conservation (non-unique FieldStore MUST clone/guard) ───
    let mut fresh_cloned_regs = fresh_heap_bases.clone();
    let mut fc_changed = true;
    while fc_changed {
        fc_changed = false;
        for (tgt_lbl, arg) in &rclone_slow_jumps {
            if fresh_cloned_regs.contains(arg)
                && let Some(param) = rclone_done_params.get(tgt_lbl)
                && fresh_cloned_regs.insert(param.clone())
            {
                fc_changed = true;
            }
        }
        for (dst, src) in &ptr_aliases {
            if fresh_cloned_regs.contains(src) && fresh_cloned_regs.insert(dst.clone()) {
                fc_changed = true;
            }
        }
    }
    let mut local_alloc_recs: BTreeSet<MirVal> = BTreeSet::new();
    for &bb in emitted_blocks {
        for inst in &bb.insts {
            if let MirInst::AllocRecord { dst, .. } = inst {
                local_alloc_recs.insert(*dst);
            }
        }
    }
    for &bb in emitted_blocks {
        for inst in &bb.insts {
            if let MirInst::FieldStore { dst, target, field, .. } = inst {
                let rec_tn = val_ty_names.get(target).map(String::as_str);
                if rec_tn.is_some_and(|tn| is_unboxed_scalar_rec(tn, unboxed_scalar_records)) {
                    continue;
                }
                let target_unique = local_alloc_recs.contains(target)
                    || val_local_origin
                        .get(target)
                        .is_some_and(|ln| unique_local_records.contains(ln));
                if !target_unique {
                    let dr = reg_name(*dst);
                    if !fresh_cloned_regs.contains(&dr) {
                        return Err(format!(
                            "Kova KIR Record MVS validation failed in `{}`: aliased FieldStore `.{}` (`{}` from `{}`) mutated shared record in-place without cloning",
                            f.name,
                            field,
                            dr,
                            reg_name(*target)
                        ));
                    }
                }
            }
        }
    }

    // ── Check 6: Tracked-Borrow Record Header State Machine & Nested FieldStore Non-Poisoning
    if !borrowed_slot_recs.is_empty() || !borrow_release_calls.is_empty() {
        // 6a. Reject duplicate `@kova_taut_borrow_slot_rec(%v)` on the exact same SSA value in a block.
        let mut seen_borrows_in_blk: BTreeSet<(String, String)> = BTreeSet::new();
        for (ln, blk, reg) in &borrowed_slot_recs {
            if !seen_borrows_in_blk.insert((blk.clone(), reg.clone())) {
                return Err(format!(
                    "Kova KIR Tracked-Borrow validation failed in `{}`: duplicate `@kova_taut_borrow_slot_rec({})` in block `{}` at line {}",
                    f.name, reg, blk, ln
                ));
            }
        }

        // Compute alias closure for every borrowed register & map borrowed values -> destination slots.
        let reg_alias_closure = |seed: &str| -> BTreeSet<String> {
            let mut set = BTreeSet::new();
            set.insert(seed.to_string());
            let mut ch = true;
            while ch {
                ch = false;
                for (dst, src) in &ptr_aliases {
                    if set.contains(src) && set.insert(dst.clone()) {
                        ch = true;
                    }
                    if set.contains(dst) && set.insert(src.clone()) {
                        ch = true;
                    }
                }
            }
            set
        };

        let all_release_args: Vec<&str> = borrow_release_calls
            .iter()
            .chain(rec_drop_calls.iter())
            .map(|(_, _, a)| a.as_str())
            .collect();
        let mut released_slots: BTreeSet<String> = BTreeSet::new();
        for &arg in &all_release_args {
            if let Some(slot) = slot_loads.get(arg) {
                released_slots.insert(slot.clone());
            }
            for alias in reg_alias_closure(arg) {
                if let Some(slot) = slot_loads.get(&alias) {
                    released_slots.insert(slot.clone());
                }
            }
        }

        // 6b. Every `@kova_taut_borrow_slot_rec(%v)` MUST be balanced by a release/drop transition
        //     (`@kova_taut_release_rec_borrow`, `@__kova_drop_rec_*`, or `@kova_taut_drop_*_rec_cows`)
        //     and must NEVER be poisoned directly with raw `ptr[-8] = 2`.
        let mut tracked_borrow_slots: BTreeSet<String> = BTreeSet::new();
        for (ln, _blk, breg) in &borrowed_slot_recs {
            let aliases = reg_alias_closure(breg);
            for (pln, preg) in &raw_poison_regs {
                if aliases.contains(preg) {
                    return Err(format!(
                        "Kova KIR Tracked-Borrow validation failed in `{}`: borrowed record `{}` (line {}) poisoned to raw `2` at line {}",
                        f.name, breg, ln, pln
                    ));
                }
            }
            let direct_released = all_release_args
                .iter()
                .any(|a| aliases.contains(*a));
            let mut stored_slots: Vec<String> = Vec::new();
            for (_, _, dst_slot, val_reg) in &slot_stores {
                if aliases.contains(val_reg) {
                    stored_slots.push(dst_slot.clone());
                    tracked_borrow_slots.insert(dst_slot.clone());
                }
            }
            let slot_released = stored_slots
                .iter()
                .any(|s| released_slots.contains(s));
            if all_release_args.is_empty() || (!direct_released && !stored_slots.is_empty() && !slot_released) {
                return Err(format!(
                    "Kova KIR Tracked-Borrow validation failed in `{}`: `@kova_taut_borrow_slot_rec({})` at line {} has no balancing `@kova_taut_release_rec_borrow` / `@__kova_drop_rec_*` / `@kova_taut_drop_exclusive_rec_cows` release",
                    f.name, breg, ln
                ));
            }
        }

        // 6c. Inside `rclone_slow_*`, releasing a freshly cloned buffer instead of `src_ptr` or
        //     overwriting a tracked-borrow slot without calling `@kova_taut_release_rec_borrow` fails closed.
        for (slow_lbl, rel_args) in &rclone_slow_releases {
            if let Some(cloned_set) = rclone_slow_cloned.get(slow_lbl) {
                for rarg in rel_args {
                    if cloned_set.contains(rarg) {
                        return Err(format!(
                            "Kova KIR Tracked-Borrow validation failed in `{}`: `{}` passed freshly cloned `{}` to `@kova_taut_release_rec_borrow` instead of original borrowed record",
                            f.name, slow_lbl, rarg
                        ));
                    }
                }
            }
        }
        for (slow_lbl, updated_slots) in &rclone_slow_slots {
            for s in updated_slots {
                if tracked_borrow_slots.contains(s)
                    && rclone_slow_releases
                        .get(slow_lbl)
                        .is_none_or(|v| v.is_empty())
                {
                    return Err(format!(
                        "Kova KIR Tracked-Borrow validation failed in `{}`: `{}` overwrote tracked-borrow slot `{}` without calling `@kova_taut_release_rec_borrow`",
                        f.name, slow_lbl, s
                    ));
                }
            }
        }
    }

    // Check 6d superseded by True Perceus RC (`ptr[-8] = rc`, `rec_rc.rs`).
    let _ = (
        &mark_slot_owned_field_vals,
        &mark_slot_owned_calls,
        &inline_pod_allocs,
    );

    // ── Check 1: MVS CoW `rc_inc` conservation across all reachable MIR sinks ────────────────
    if !uses_taut_rt {
        return Ok(());
    }
    let mut changed = true;
    while changed {
        changed = false;
        for (dst, src) in &ptr_aliases {
            if inced_regs.contains(src) && inced_regs.insert(dst.clone()) {
                changed = true;
            }
            if inced_regs.contains(dst) && inced_regs.insert(src.clone()) {
                changed = true;
            }
        }
        for (dst, a, b) in &select_merges {
            if inced_regs.contains(a) && inced_regs.contains(b) && inced_regs.insert(dst.clone()) {
                changed = true;
            }
        }
    }

    let is_cow_val = |v: &MirVal, extra_tn: Option<&str>| -> bool {
        let tn = extra_tn.or_else(|| val_ty_names.get(v).map(String::as_str));
        is_cow_rc_ty(tn, flat_pod_enabled, meta)
    };
    let is_aliased = |v: &MirVal| -> bool {
        val_live_local_copy.contains(v) || mvs_cow.val_borrowed_extract.contains(v)
    };
    let require_inc = |v: MirVal, ctx_desc: &str| -> Result<(), String> {
        let r = reg_name(v);
        if !inced_regs.contains(&r) {
            return Err(format!(
                "Kova KIR MVS/RC validation failed in `{}`: aliased COW value `{}` (ty={:?}) reaches {} without `@kova_taut_rc_inc`",
                f.name,
                r,
                val_ty_names.get(&v),
                ctx_desc
            ));
        }
        Ok(())
    };

    for &bb in emitted_blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::StoreLocal { name, val } => {
                    if stack_array_locals.contains(name) {
                        // Value-semantics stack-allocated `[T; N]`: copied word-by-word on stack,
                        // never shares a heap Perceus COW buffer.
                        continue;
                    }
                    let needs = !mvs_cow.param_borrowed_ro_locals.contains(name)
                        && ((val_live_local_copy.contains(val)
                            && val_local_origin.get(val).is_some_and(|src| src != name))
                            || (mvs_cow.val_borrowed_extract.contains(val)
                                && !name.starts_with("__mir_rmw_")
                                && (mvs_cow.may_mutate_or_escape_locals.contains(name)
                                    || mvs_cow.fn_has_mutation)));
                    let tn = local_ty_names
                        .get(name)
                        .or_else(|| val_ty_names.get(val))
                        .map(String::as_str);
                    if needs && is_cow_rc_ty(tn, flat_pod_enabled, meta) {
                        require_inc(*val, &format!("StoreLocal(`{}`)", name))?;
                    }
                }
                MirInst::AllocList { elems, .. } | MirInst::AllocTuple { elems, .. } => {
                    for e in elems {
                        if is_aliased(e) && is_cow_val(e, None) {
                            require_inc(*e, "AllocList/AllocTuple")?;
                        }
                    }
                }
                MirInst::AllocRecord { dst, fields, .. } => {
                    if !inline_pod_allocs.contains_key(dst) {
                        for (_, fv) in fields {
                            if is_aliased(fv) && is_cow_val(fv, None) {
                                require_inc(*fv, "AllocRecord")?;
                            }
                        }
                    }
                }
                MirInst::AllocEnum { dst, fields, .. } => {
                    if !dead_return_enum_allocs.contains(dst) {
                        for fv in fields {
                            if is_aliased(fv) && is_cow_val(fv, None) {
                                require_inc(*fv, "AllocEnum")?;
                            }
                        }
                    }
                }
                MirInst::FieldStore { val, .. } => {
                    if !val_local_origin
                        .get(val)
                        .is_some_and(|s| s.starts_with("__mir_rmw_"))
                        && is_aliased(val)
                        && is_cow_val(val, None)
                    {
                        require_inc(*val, "FieldStore")?;
                    }
                }
                MirInst::StoreIndex { target, val, .. } => {
                    if !val_local_origin
                        .get(val)
                        .is_some_and(|s| s.starts_with("__mir_rmw_"))
                        && is_aliased(val)
                        && is_cow_val(val, None)
                    {
                        require_inc(*val, "StoreIndex")?;
                    }
                    // Fail-closed rule (Bug 1 prevention): mutating a `__mir_rmw_*` COW container
                    // via `StoreIndex` MUST guard its handle with `@kova_taut_rc_inc[_if_rec_shared |
                    // _and_share_list_if_rec_shared | _if_any_rec_shared]` so shared parent records
                    // never share an `rc == 1` container across old and CoW-cloned parents (UAF)!
                    let target_tn = local_ty_names.get(target).map(String::as_str);
                    if target.starts_with("__mir_rmw_")
                        && !stack_array_locals.contains(target)
                        && is_cow_rc_ty(target_tn, flat_pod_enabled, meta)
                    {
                        let mut stored_vals: Vec<String> = Vec::new();
                        for &b2 in emitted_blocks {
                            for i2 in &b2.insts {
                                if let MirInst::StoreLocal { name, val: sv } = i2
                                    && name == target
                                {
                                    stored_vals.push(reg_name(*sv));
                                }
                            }
                        }
                        let mut guarded = stored_vals.iter().any(|r| inced_regs.contains(r));
                        if !guarded {
                            let mut rmw_slots: BTreeSet<&str> = BTreeSet::new();
                            for (_, _, slot, sval) in &slot_stores {
                                if stored_vals.iter().any(|r| r == sval) {
                                    rmw_slots.insert(slot.as_str());
                                }
                            }
                            for (ld_reg, src_slot) in &slot_loads {
                                if rmw_slots.contains(src_slot.as_str())
                                    && inced_regs.contains(ld_reg)
                                {
                                    guarded = true;
                                    break;
                                }
                            }
                        }
                        if !guarded {
                            return Err(format!(
                                "Kova KIR MVS/RC validation failed in `{}`: StoreIndex on `__mir_rmw_*` COW container `{}` (ty={:?}) missing shared-parent `@kova_taut_rc_inc*` guard",
                                f.name, target, target_tn
                            ));
                        }
                    }
                }
                MirInst::Call {
                    dst, callee, args, ..
                } => {
                    if let Some(csig) = sigs.get(callee) {
                        if !is_non_escaping_readonly_sig(csig) {
                            for (ai, a) in args.iter().enumerate() {
                                if !csig.inout_indices.contains(&ai)
                                    && !(csig.uses_borrowed_cow_params && !csig.param_unsafe_raw_ptr(ai))
                                    && !csig.param_is_non_escaping_ro(ai)
                                    && !csig.param_pure_returns_raw_ptr(ai)
                                    && is_aliased(a)
                                    && is_cow_val(a, None)
                                {
                                    require_inc(*a, &format!("Call(`{}` arg #{})", callee, ai))?;
                                }
                            }
                        }
                    } else if matches!(
                        callee.as_str(),
                        "push" | "bytes_set" | "bytes_push" | "bytes_append" | "bytes_append_range"
                            | "bytes_clear" | "bytes_write_u16_le" | "bytes_write_u32_le"
                            | "bytes_write_u64_le" | "list_pop_shrink" | "list_clear" | "list_extend"
                    ) && !args.is_empty()
                        && !mvs_cow.field_rmw_call_dsts.contains(dst)
                        && is_aliased(&args[0])
                        && is_cow_val(&args[0], callee.starts_with("bytes_").then_some("Bytes"))
                    {
                        let is_uniq_push = callee == "push"
                            && val_local_origin.get(&args[0]).is_some_and(|ln| unique_local_lists.contains(ln));
                        if is_uniq_push {
                            if inced_regs.contains(&reg_name(args[0])) {
                                return Err(format!(
                                    "Kova KIR MVS/RC validation failed in `{}`: unique_local_lists `push` receiver `{}` must not pair `@kova_taut_rc_inc` with `*_uniq`",
                                    f.name, reg_name(args[0])
                                ));
                            }
                        } else {
                            require_inc(args[0], &format!("Call(`{}`)", callee))?;
                        }
                    }
                }
                _ => {}
            }
        }
        if let MirTerminator::Return(Some(rv)) = &bb.term {
            if is_aliased(rv) && is_cow_val(rv, None) {
                require_inc(*rv, "Return")?;
            }
        }
    }
    Ok(())
}

fn record_mut_call_args(
    call_expr: &str,
    line_idx: usize,
    in_entry: bool,
    ptr_origins: &BTreeMap<String, (String, PtrOff)>,
    mut_sites: &mut Vec<(usize, bool, bool, String, PtrOff)>,
) {
    let Some(at_pos) = call_expr.find('@') else {
        return;
    };
    let after_at = &call_expr[at_pos + 1..];
    let Some(lparen) = after_at.find('(') else {
        return;
    };
    let callee = &after_at[..lparen];
    if matches!(
        callee,
        "kova_taut_rc_inc"
            | "kova_taut_rc_inc_if_rec_shared"
            | "kova_taut_rc_inc_and_share_list_if_rec_shared"
            | "kova_taut_rc_inc_if_any_rec_shared"
            | "kova_taut_rc_is_unique"
            | "kova_taut_rc_freeze_immortal"
            | "kova_taut_rc_is_immortal"
            | "kova_taut_rec_is_immortal"
            | "kova_taut_no_cow_enter"
            | "kova_taut_no_cow_exit"
            | "kova_taut_arena_enter"
            | "kova_taut_arena_exit"
            | "kova_taut_mark_rec_shared"
            | "kova_taut_rec_rc_inc"
            | "kova_taut_rec_rc_dec_shared"
            | "kova_taut_mark_rec_shared_if_slot_owned"
            | "kova_taut_rc_dec"
            | "kova_taut_free_words"
            | "kova_taut_libc_free"
            | "kova_taut_rc_dec_if_rec_unique"
            | "kova_taut_drop_exclusive_rec_cows"
            | "kova_taut_drop_parent_rec_cows"
            | "kova_taut_mark_list_records_shared"
            | "kova_taut_mark_list_records_shared_if_shared"
            | "kova_taut_mark_list_cows_shared"
            | "kova_taut_mark_list_cows_shared_if_shared"
            | "kova_taut_mark_rec_slot_owned"
            | "kova_taut_mark_rec_slot_owned_rmw"
            | "kova_taut_mark_rec_slot_owned_field"
            | "kova_taut_mark_rec_slot_owned_list"
            | "kova_taut_mark_rec_shared_if_container_shared"
            | "kova_taut_borrow_slot_rec"
            | "kova_taut_release_rec_borrow"
            | "kova_taut_promote_rec_to_local"
            | "kova_taut_ensure_unique"
            | "kova_taut_flat_enum_load"
            | "kova_taut_print_i64"
            | "kova_taut_println_i64"
            | "kova_taut_print_f64"
            | "kova_taut_println_f64"
            | "kova_taut_print_bool"
            | "kova_taut_println_bool"
            | "kova_taut_print_text"
            | "kova_taut_println_text"
            | "kova_taut_eprint_text"
            | "kova_taut_eprintln_text"
    ) || callee.starts_with("__kova_mk_len")
        || callee.starts_with("__kova_mk_simd_cmpeq_mask16")
        || callee.starts_with("__kova_drop_")
        || callee.starts_with("__kova_freeze_")
    {
        return;
    }
    let args_s = after_at[lparen + 1..].trim_end_matches(')');
    for raw_arg in args_s.split(',') {
        let arg = raw_arg.trim();
        if !arg.starts_with('%') {
            continue;
        }
        let (root, off) = ptr_origins
            .get(arg)
            .cloned()
            .unwrap_or_else(|| (arg.to_string(), PtrOff::Exact(0)));
        mut_sites.push((line_idx, in_entry, false, root, off));
    }
}

pub(crate) use super::validate_module::validate_module_extern_call_sigs;
#[cfg(test)]
use super::validate_module::validate_module_no_stack_slot_tailcall;

#[cfg(test)]
#[path = "validate_tests.rs"]
mod tests;
