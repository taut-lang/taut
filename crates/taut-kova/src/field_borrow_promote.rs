//! Perceus Borrow-to-Owned Promotion for Conflicting COW `FieldLoad`s and
//! Fail-Closed Suppressed-Reclaim `FieldStore` Guards.
//! Extracted from `record_cow.rs` to keep modules concise (`H15`).

use std::collections::{BTreeMap, BTreeSet};
use taut_mir::{BlockId, MirFunction, MirInst, MirTerminator, MirVal};

use super::prep::KovaProgramMeta;
use super::rc_cleanup::is_fresh_cow_method;
use super::record_cow::is_cow_rc_ty;
use super::ssa_promote::{visit_inst_uses, visit_term_uses};
use super::types::*;
use super::validate::is_non_escaping_readonly_sig;

/// Returns `true` when an in-place `FieldStore` overwrites a non-RMW managed COW/erased `Ptr`
/// field whose inline old-field reclamation was suppressed (`!field_store_reclaim_sites.contains`).
/// Consuming the parent slot in-place at such a site (either via Step 5b or `dead_move_zero_sites`)
/// would skip both the inline old-field drop and the parent `StoreLocal` overwrite drop, leaking
/// the overwritten COW field!
#[allow(clippy::too_many_arguments)]
pub(crate) fn field_store_cow_reclaim_suppressed(
    fs_dst: MirVal,
    rec_tn: Option<&str>,
    field: &str,
    fs_val: MirVal,
    val_local_origin: &BTreeMap<MirVal, String>,
    mvs_cow: &super::validate::MvsCowInfo,
    val_tys: &BTreeMap<MirVal, KirScalar>,
    val_ty_names: &BTreeMap<MirVal, String>,
    field_store_reclaim_sites: &BTreeSet<MirVal>,
    layouts: &LayoutTables,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
) -> bool {
    if val_tys.get(&fs_val) != Some(&KirScalar::Ptr) {
        return false;
    }
    // Match `reclaim.rs::compute_field_store_reclaim_sites`: RMW writebacks (`push`, `pop`,
    // `StoreIndex`, `inout` field calls) already consumed/reused the old COW buffer in-place,
    // so they intentionally omit inline `oldf` drop and MUST NOT be treated as suppressed!
    if val_local_origin.get(&fs_val).is_some_and(|s| {
        s.starts_with("__mir_rmw_")
            || s.starts_with("__io_val_")
            || s.starts_with("__rmw_val_")
    }) || mvs_cow.field_rmw_call_dsts.contains(&fs_val)
        || mvs_cow.field_rmw_guarded_parent.contains_key(&fs_val)
    {
        return false;
    }
    let field_tn_owned = layouts
        .field_type_name(rec_tn, field)
        .or_else(|| val_ty_names.get(&fs_val).cloned());
    let field_tn = field_tn_owned.as_deref();
    let needs_cow_reclaim = is_cow_rc_ty(field_tn, flat_pod_enabled, meta)
        || field_tn.is_none()
        || field_tn == Some("Any");
    needs_cow_reclaim && !field_store_reclaim_sites.contains(&fs_dst)
}

/// Remove any `LoadLocal` from `dead_move_zero_sites` that feeds a `FieldStore` (directly or
/// through a `FieldStore` chain) whose old managed COW field reclamation was suppressed by
/// `field_store_reclaim_sites`, ensuring the parent record clones + drops its old shell instead
/// of leaking the overwritten COW field.
#[allow(clippy::too_many_arguments)]
pub(crate) fn prune_unreclaimed_cow_field_store_moves(
    f: &MirFunction,
    dead_move_zero_sites: &mut BTreeSet<MirVal>,
    val_local_origin: &BTreeMap<MirVal, String>,
    mvs_cow: &super::validate::MvsCowInfo,
    local_ty_names: &BTreeMap<String, String>,
    val_tys: &BTreeMap<MirVal, KirScalar>,
    val_ty_names: &BTreeMap<MirVal, String>,
    field_store_reclaim_sites: &BTreeSet<MirVal>,
    layouts: &LayoutTables,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
) {
    if !uses_taut_rt || dead_move_zero_sites.is_empty() {
        return;
    }
    let mut fs_parent: BTreeMap<MirVal, MirVal> = BTreeMap::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::FieldStore { dst, target, .. } = inst {
                fs_parent.insert(*dst, *target);
            }
        }
    }
    for bb in &f.blocks {
        for inst in &bb.insts {
            let MirInst::FieldStore {
                dst,
                target,
                field,
                val,
            } = inst
            else {
                continue;
            };
            let mut root = *target;
            while let Some(&p) = fs_parent.get(&root) {
                if p == root {
                    break;
                }
                root = p;
            }
            if !dead_move_zero_sites.contains(&root) {
                continue;
            }
            let rec_tn = val_local_origin
                .get(&root)
                .and_then(|ln| local_ty_names.get(ln))
                .or_else(|| val_ty_names.get(target))
                .map(String::as_str);
            if field_store_cow_reclaim_suppressed(
                *dst,
                rec_tn,
                field,
                *val,
                val_local_origin,
                mvs_cow,
                val_tys,
                val_ty_names,
                field_store_reclaim_sites,
                layouts,
                flat_pod_enabled,
                meta,
            ) {
                dead_move_zero_sites.remove(&root);
            }
        }
    }
}

/// Perceus Borrow-to-Owned Promotion for Conflicting COW `FieldLoad`s.
///
/// Promotes a borrowed COW `FieldLoad` (`Text`/`Bytes`/`List`/`Channel`/etc.) to an owned `+1`
/// temp (retained via `emit_cow_rc_inc` at the `FieldLoad`, removed from `val_borrowed_extract`,
/// and released cleanly by `FreshCowTempPlan`) whenever that `FieldLoad` (or any derived value)
/// stays live across:
/// 1. A non-RMW COW `FieldStore` on a matching `(rec_base, field)` (so ordinary `FieldStore`s
///    always reclaim their overwritten COW field inline without leaking on chained `FieldStore`s
///    or `inout` params AND without dangling same-parent borrows like `join(r.tag, { r.tag = r.spare })`!),
/// 2. A full parent-local overwrite (`StoreLocal(lname, new_rec)`) or `inout` call/method on the
///    parent record local `lname` (protecting `join(r.tag, { r = make_r(99) })` and
///    `mutate_and_read(r, r.tag)`!).
///
/// Hot read-only `FieldLoad`s that die before any conflicting mutation are NEVER promoted (0 overhead).
#[allow(clippy::too_many_arguments)]
pub(crate) fn promote_conflicting_cow_field_loads(
    f: &MirFunction,
    layouts: &LayoutTables,
    sigs: &BTreeMap<String, FnSig>,
    val_tys: &BTreeMap<MirVal, KirScalar>,
    val_ty_names: &BTreeMap<MirVal, String>,
    local_ty_names: &BTreeMap<String, String>,
    val_local_origin: &BTreeMap<MirVal, String>,
    val_live_local_copy: &BTreeSet<MirVal>,
    borrowed_flat_loads: &BTreeSet<MirVal>,
    escaping_locals: &BTreeSet<String>,
    inout_param_map: &BTreeMap<String, usize>,
    mvs_cow: &mut super::validate::MvsCowInfo,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
) {
    if !uses_taut_rt || f.blocks.is_empty() {
        return;
    }
    let reachable = super::borrow_release::compute_reachable_block_ids(f);
    let doms = super::borrow_release::compute_exact_dominators(f, &reachable);
    let n_blks = f.blocks.len();
    let bid_to_idx: BTreeMap<BlockId, usize> = f
        .blocks
        .iter()
        .enumerate()
        .map(|(i, bb)| (bb.id, i))
        .collect();
    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); n_blks];
    let mut loop_headers: BTreeSet<BlockId> = BTreeSet::new();
    for (bi, bb) in f.blocks.iter().enumerate() {
        if !reachable.contains(&bb.id) {
            continue;
        }
        let mut add_edge = |tgt: BlockId| {
            if let Some(&ti) = bid_to_idx.get(&tgt)
                && !succs[bi].contains(&ti)
            {
                succs[bi].push(ti);
            }
            if doms.get(&bb.id).is_some_and(|ds| ds.contains(&tgt)) {
                loop_headers.insert(tgt);
            }
        };
        match &bb.term {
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

    let is_rc_buf = |tn: Option<&str>| is_cow_rc_ty(tn, flat_pod_enabled, meta);
    let is_rc_store_ok = |name: &str, val: MirVal| -> bool {
        if name.starts_with("__mir_rmw_")
            || mvs_cow.param_borrowed_ro_locals.contains(name)
            || !mvs_cow.val_borrowed_extract.contains(&val)
        {
            return false;
        }
        let tn = local_ty_names
            .get(name)
            .or_else(|| val_ty_names.get(&val))
            .map(String::as_str);
        is_rc_buf(tn)
    };

    // Propagate root owning local across chained projections (`outer.inner.tag`) so parent-local
    // overwrites (`outer = new_outer` or `outer.inner = new_inner`) also promote nested COW loads.
    let mut root_local_of: BTreeMap<MirVal, String> = val_local_origin.clone();
    loop {
        let mut rchanged = false;
        for bb in &f.blocks {
            if !reachable.contains(&bb.id) {
                continue;
            }
            for inst in &bb.insts {
                match inst {
                    MirInst::FieldLoad { dst, target, .. }
                    | MirInst::TupleLoad { dst, target, .. }
                    | MirInst::EnumFieldLoad { dst, target, .. }
                    | MirInst::LoadIndex { dst, target, .. } => {
                        if !root_local_of.contains_key(dst)
                            && let Some(ln) = root_local_of.get(target).cloned()
                        {
                            root_local_of.insert(*dst, ln);
                            rchanged = true;
                        }
                    }
                    _ => {}
                }
            }
        }
        if !rchanged {
            break;
        }
    }
    let first_bb_is_targeted = f
        .blocks
        .first()
        .is_some_and(|b0| loop_headers.contains(&b0.id));

    // Collect per-val use counts, non-RO uses, promotion disqualifiers, and FieldLoad metadata.
    let mut total_uses: BTreeMap<MirVal, usize> = BTreeMap::new();
    let mut non_ro_uses: BTreeSet<MirVal> = BTreeSet::new();
    let mut non_rc_store_used: BTreeSet<MirVal> = BTreeSet::new();
    let mut disqualified: BTreeSet<MirVal> = BTreeSet::new();
    for (&leaf, ancs) in f
        .inout_move_out_loads
        .iter()
        .chain(mvs_cow.kova_move_out_loads.iter())
    {
        disqualified.insert(leaf);
        disqualified.extend(ancs.iter().copied());
    }
    let mut stores_of_val: BTreeMap<MirVal, Vec<String>> = BTreeMap::new();
    let mut field_load_meta: BTreeMap<MirVal, (Option<String>, String, Option<String>)> =
        BTreeMap::new();
    let mut fs_dst_to_local: BTreeMap<MirVal, String> = BTreeMap::new();
    let mut fs_overwrites_ptr_child: BTreeSet<MirVal> = BTreeSet::new();

    for bb in &f.blocks {
        if !reachable.contains(&bb.id) {
            continue;
        }
        for inst in &bb.insts {
            visit_inst_uses(inst, |v| {
                *total_uses.entry(v).or_insert(0) += 1;
            });
            match inst {
                MirInst::FieldLoad {
                    dst, target, field, ..
                } => {
                    let rec_tn = val_ty_names.get(target).map(String::as_str);
                    let ftn = layouts
                        .field_type_name(rec_tn, field)
                        .or_else(|| val_ty_names.get(dst).cloned());
                    field_load_meta.insert(
                        *dst,
                        (
                            ftn,
                            field.clone(),
                            root_local_of.get(target).cloned(),
                        ),
                    );
                    non_rc_store_used.insert(*target);
                }
                MirInst::FieldStore {
                    dst, target, val, ..
                } => {
                    if let Some(ln) = val_local_origin
                        .get(target)
                        .cloned()
                        .or_else(|| fs_dst_to_local.get(target).cloned())
                    {
                        fs_dst_to_local.insert(*dst, ln);
                    }
                    if val_tys.get(val) == Some(&KirScalar::Ptr)
                        || fs_overwrites_ptr_child.contains(target)
                    {
                        fs_overwrites_ptr_child.insert(*dst);
                    }
                    non_ro_uses.insert(*target);
                    non_ro_uses.insert(*val);
                    non_rc_store_used.insert(*target);
                    non_rc_store_used.insert(*val);
                }
                MirInst::StoreLocal { name, val } => {
                    non_ro_uses.insert(*val);
                    stores_of_val.entry(*val).or_default().push(name.clone());
                    if name.starts_with("__mir_rmw_")
                        || name.starts_with("__mir_inout")
                        || name.starts_with("__io_val_")
                        || name.starts_with("__rmw_val_")
                        || escaping_locals.contains(name)
                        || inout_param_map.contains_key(name)
                        || first_bb_is_targeted
                    {
                        disqualified.insert(*val);
                    }
                    if !is_rc_store_ok(name, *val) {
                        non_rc_store_used.insert(*val);
                    }
                }
                MirInst::Call {
                    dst, callee, args, ..
                } => {
                    let wb_idxs: BTreeSet<usize> = f
                        .call_inout_writebacks
                        .get(dst)
                        .map(|ps| ps.iter().map(|(i, _)| *i).collect())
                        .unwrap_or_default();
                    let csig = sigs.get(callee);
                    for (ai, a) in args.iter().enumerate() {
                        non_rc_store_used.insert(*a);
                        let is_inout_a = wb_idxs.contains(&ai)
                            || csig.is_some_and(|s| s.inout_indices.contains(&ai));
                        if is_inout_a {
                            disqualified.insert(*a);
                            non_ro_uses.insert(*a);
                        } else {
                            let ro = !csig.is_some_and(|s| s.param_unsafe_raw_ptr(ai))
                                && (csig.is_none()
                                    && super::reclaim::builtin_arg_is_non_escaping_ro(callee, ai)
                                    || csig.is_some_and(|s| {
                                        s.uses_borrowed_cow_params
                                            || is_non_escaping_readonly_sig(s)
                                            || s.param_is_non_escaping_ro(ai)
                                            || s.param_pure_returns_raw_ptr(ai)
                                    }));
                            if !ro {
                                non_ro_uses.insert(*a);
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
                    let wb_idxs: BTreeSet<usize> = f
                        .call_inout_writebacks
                        .get(dst)
                        .map(|ps| ps.iter().map(|(i, _)| *i).collect())
                        .unwrap_or_default();
                    let msig = resolve_method_sig(
                        sigs,
                        val_ty_names.get(receiver).map(String::as_str),
                        method,
                    );
                    non_rc_store_used.insert(*receiver);
                    if inout_slot.is_some()
                        || inout_field.is_some()
                        || wb_idxs.contains(&0)
                        || msig.is_some_and(|s| s.inout_indices.contains(&0))
                    {
                        disqualified.insert(*receiver);
                        non_ro_uses.insert(*receiver);
                    } else {
                        let recv_ro = !msig.is_some_and(|s| s.param_unsafe_raw_ptr(0))
                            && (is_readonly_method_name(method)
                                || is_fresh_cow_method(method)
                                || (msig.is_none()
                                    && super::reclaim::builtin_method_arg_is_non_escaping_ro(
                                        method, 0,
                                    ))
                                || msig.is_some_and(|s| {
                                    s.uses_borrowed_cow_params
                                        || is_non_escaping_readonly_sig(s)
                                        || s.param_is_non_escaping_ro(0)
                                        || s.param_pure_returns_raw_ptr(0)
                                }));
                        if !recv_ro {
                            non_ro_uses.insert(*receiver);
                        }
                    }
                    for (ai, a) in args.iter().enumerate() {
                        non_rc_store_used.insert(*a);
                        let pidx = 1 + ai;
                        if wb_idxs.contains(&pidx)
                            || msig.is_some_and(|s| s.inout_indices.contains(&pidx))
                        {
                            disqualified.insert(*a);
                            non_ro_uses.insert(*a);
                        } else {
                            let ro = !msig.is_some_and(|s| s.param_unsafe_raw_ptr(pidx))
                                && ((msig.is_none()
                                    && super::reclaim::builtin_method_arg_is_non_escaping_ro(
                                        method, pidx,
                                    ))
                                    || msig.is_some_and(|s| {
                                        s.uses_borrowed_cow_params
                                            || is_non_escaping_readonly_sig(s)
                                            || s.param_is_non_escaping_ro(pidx)
                                            || s.param_pure_returns_raw_ptr(pidx)
                                    }));
                            if !ro {
                                non_ro_uses.insert(*a);
                            }
                        }
                    }
                }
                MirInst::BinOp { op, lhs, rhs, .. } => {
                    non_rc_store_used.insert(*lhs);
                    non_rc_store_used.insert(*rhs);
                    if !matches!(
                        op.as_str(),
                        "Concat" | "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge"
                    ) {
                        non_ro_uses.insert(*lhs);
                        non_ro_uses.insert(*rhs);
                    }
                }
                MirInst::LoadIndex { target, index, .. } => {
                    non_rc_store_used.insert(*target);
                    non_rc_store_used.insert(*index);
                }
                _ => {
                    visit_inst_uses(inst, |v| {
                        non_rc_store_used.insert(v);
                        non_ro_uses.insert(v);
                    });
                }
            }
        }
        visit_term_uses(&bb.term, |v| {
            *total_uses.entry(v).or_insert(0) += 1;
            non_rc_store_used.insert(v);
        });
        match &bb.term {
            MirTerminator::Return(Some(v)) => {
                non_ro_uses.insert(*v);
            }
            MirTerminator::Jump { target, args } => {
                for a in args {
                    non_ro_uses.insert(*a);
                    if loop_headers.contains(target) {
                        disqualified.insert(*a);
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
                for a in then_args {
                    non_ro_uses.insert(*a);
                    if loop_headers.contains(then_bb) {
                        disqualified.insert(*a);
                    }
                }
                for a in else_args {
                    non_ro_uses.insert(*a);
                    if loop_headers.contains(else_bb) {
                        disqualified.insert(*a);
                    }
                }
            }
            _ => {}
        }
    }

    let is_ptr_like =
        |v: MirVal| val_tys.get(&v).copied().unwrap_or(KirScalar::Ptr) == KirScalar::Ptr;

    // Helper: propagate `val_origins` / `loc_origins`, run backward CFG liveness, and collect
    // root `FieldLoad`s live across `hazards` (`(bi, ii, include_at_inst)`).
    let collect_live_roots = |seeds: &[(MirVal, MirVal)],
                              hazards: &[(usize, usize, bool)],
                              out_roots: &mut BTreeSet<MirVal>| {
        if seeds.is_empty() || hazards.is_empty() {
            return;
        }
        let mut val_origins: BTreeMap<MirVal, BTreeSet<MirVal>> = BTreeMap::new();
        let mut loc_origins: BTreeMap<String, BTreeSet<MirVal>> = BTreeMap::new();
        let mut raw_ptr_vals: BTreeSet<MirVal> = BTreeSet::new();
        let mut raw_ptr_locals: BTreeSet<String> = BTreeSet::new();
        for &(v, root) in seeds {
            val_origins.entry(v).or_default().insert(root);
        }
        let merge_v = |map: &mut BTreeMap<MirVal, BTreeSet<MirVal>>,
                       dst: MirVal,
                       srcs: &BTreeSet<MirVal>|
         -> bool {
            let e = map.entry(dst).or_default();
            let before = e.len();
            e.extend(srcs.iter().copied());
            e.len() > before
        };
        let mut pchanged = true;
        while pchanged {
            pchanged = false;
            for bb in &f.blocks {
                if !reachable.contains(&bb.id) {
                    continue;
                }
                for inst in &bb.insts {
                    if let Some((dst, ps)) =
                        super::borrow_release::raw_ptr_return_parents(inst, sigs, val_ty_names)
                    {
                        for p in ps {
                            if let Some(roots) = val_origins.get(&p).cloned() {
                                if merge_v(&mut val_origins, dst, &roots) {
                                    pchanged = true;
                                }
                                if raw_ptr_vals.insert(dst) {
                                    pchanged = true;
                                }
                            }
                        }
                        continue;
                    }
                    match super::borrow_release::classify_borrow_inst(inst) {
                        Some(super::borrow_release::BorrowInstKind::PtrProjection {
                            dst,
                            parent,
                        }) => {
                            if is_ptr_like(dst)
                                && !f.inout_move_out_loads.contains_key(&dst)
                                && !mvs_cow.kova_move_out_loads.contains_key(&dst)
                                && let Some(roots) = val_origins.get(&parent).cloned()
                                && merge_v(&mut val_origins, dst, &roots)
                            {
                                pchanged = true;
                            }
                            continue;
                        }
                        Some(super::borrow_release::BorrowInstKind::RawPtrDerive {
                            dst,
                            parent,
                        }) if !super::borrow_release::is_resolved_user_fn_call(
                            inst,
                            sigs,
                            val_ty_names,
                        ) => {
                            if let Some(roots) = val_origins.get(&parent).cloned() {
                                if merge_v(&mut val_origins, dst, &roots) {
                                    pchanged = true;
                                }
                                if raw_ptr_vals.insert(dst) {
                                    pchanged = true;
                                }
                            }
                            continue;
                        }
                        Some(super::borrow_release::BorrowInstKind::PtrArithOrCast {
                            dst,
                            srcs,
                            is_explicit_ptr_op,
                        }) => {
                            for s in srcs.into_iter().flatten() {
                                if (raw_ptr_vals.contains(&s) || is_explicit_ptr_op)
                                    && let Some(roots) = val_origins.get(&s).cloned()
                                {
                                    if merge_v(&mut val_origins, dst, &roots) {
                                        pchanged = true;
                                    }
                                    if raw_ptr_vals.insert(dst) {
                                        pchanged = true;
                                    }
                                }
                            }
                            continue;
                        }
                        Some(super::borrow_release::BorrowInstKind::RawPtrDerive { .. })
                        | None => {}
                    }
                    match inst {
                        MirInst::StoreLocal { name, val } => {
                            let is_raw = raw_ptr_vals.contains(val);
                            if let Some(roots) = val_origins.get(val).cloned()
                                && (is_raw || !is_rc_store_ok(name, *val))
                            {
                                let e = loc_origins.entry(name.clone()).or_default();
                                let before = e.len();
                                e.extend(roots);
                                if e.len() > before {
                                    pchanged = true;
                                }
                            }
                            if is_raw && raw_ptr_locals.insert(name.clone()) {
                                pchanged = true;
                            }
                        }
                        MirInst::LoadLocal { dst, name, .. } => {
                            if let Some(roots) = loc_origins.get(name).cloned()
                                && merge_v(&mut val_origins, *dst, &roots)
                            {
                                pchanged = true;
                            }
                            if raw_ptr_locals.contains(name) && raw_ptr_vals.insert(*dst) {
                                pchanged = true;
                            }
                        }
                        MirInst::Call {
                            dst, callee, args, ..
                        } => {
                            if !sigs.contains_key(callee)
                                && !is_readonly_builtin_name(callee)
                                && is_ptr_like(*dst)
                            {
                                for a in args {
                                    if let Some(roots) = val_origins.get(a).cloned()
                                        && merge_v(&mut val_origins, *dst, &roots)
                                    {
                                        pchanged = true;
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
                let mut prop_edge = |tgt: BlockId, args: &[MirVal]| {
                    if let Some(&ti) = bid_to_idx.get(&tgt) {
                        for (a, p) in args.iter().zip(f.blocks[ti].params.iter()) {
                            if let Some(roots) = val_origins.get(a).cloned() {
                                if merge_v(&mut val_origins, p.val, &roots) {
                                    pchanged = true;
                                }
                                if raw_ptr_vals.contains(a) && raw_ptr_vals.insert(p.val) {
                                    pchanged = true;
                                }
                            }
                        }
                    }
                };
                match &bb.term {
                    MirTerminator::Jump { target, args } => prop_edge(*target, args),
                    MirTerminator::Branch {
                        then_bb,
                        then_args,
                        else_bb,
                        else_args,
                        ..
                    } => {
                        prop_edge(*then_bb, then_args);
                        prop_edge(*else_bb, else_args);
                    }
                    _ => {}
                }
            }
        }

        let mut val_bit: BTreeMap<MirVal, usize> = BTreeMap::new();
        let mut loc_bit: BTreeMap<&str, usize> = BTreeMap::new();
        let mut bit_roots: Vec<&BTreeSet<MirVal>> = Vec::new();
        for (&v, roots) in &val_origins {
            let id = bit_roots.len();
            val_bit.insert(v, id);
            bit_roots.push(roots);
        }
        for (ln, roots) in &loc_origins {
            let id = bit_roots.len();
            loc_bit.insert(ln.as_str(), id);
            bit_roots.push(roots);
        }
        let n_words = bit_roots.len().div_ceil(64).max(1);
        let step_inst_bwd = |inst: &MirInst, live: &mut [u64]| {
            if let Some(d) = super::ssa_promote::inst_dst(inst)
                && let Some(&b) = val_bit.get(&d)
            {
                live[b >> 6] &= !(1u64 << (b & 63));
            }
            if let MirInst::StoreLocal { name, .. } = inst
                && let Some(&b) = loc_bit.get(name.as_str())
            {
                live[b >> 6] &= !(1u64 << (b & 63));
            }
            if let MirInst::LoadLocal { name, .. } = inst
                && let Some(&b) = loc_bit.get(name.as_str())
            {
                live[b >> 6] |= 1u64 << (b & 63);
            }
            visit_inst_uses(inst, |v| {
                if let Some(&b) = val_bit.get(&v) {
                    live[b >> 6] |= 1u64 << (b & 63);
                }
            });
        };
        let mut live_in: Vec<Vec<u64>> = vec![vec![0u64; n_words]; n_blks];
        let mut live_out: Vec<Vec<u64>> = vec![vec![0u64; n_words]; n_blks];
        let mut cur: Vec<u64> = vec![0u64; n_words];
        let mut df_changed = true;
        while df_changed {
            df_changed = false;
            for bi in (0..n_blks).rev() {
                cur.fill(0);
                for &si in &succs[bi] {
                    for w in 0..n_words {
                        cur[w] |= live_in[si][w];
                    }
                }
                live_out[bi].copy_from_slice(&cur);
                visit_term_uses(&f.blocks[bi].term, |v| {
                    if let Some(&b) = val_bit.get(&v) {
                        cur[b >> 6] |= 1u64 << (b & 63);
                    }
                });
                for inst in f.blocks[bi].insts.iter().rev() {
                    step_inst_bwd(inst, &mut cur);
                }
                for p in &f.blocks[bi].params {
                    if let Some(&b) = val_bit.get(&p.val) {
                        cur[b >> 6] &= !(1u64 << (b & 63));
                    }
                }
                if cur != live_in[bi] {
                    live_in[bi].copy_from_slice(&cur);
                    df_changed = true;
                }
            }
        }
        let mut haz_by_blk: BTreeMap<usize, BTreeMap<usize, bool>> = BTreeMap::new();
        for &(bi, ii, inc_at) in hazards {
            let e = haz_by_blk.entry(bi).or_default().entry(ii).or_insert(false);
            *e |= inc_at;
        }
        for (bi, idx_map) in haz_by_blk {
            cur.copy_from_slice(&live_out[bi]);
            visit_term_uses(&f.blocks[bi].term, |v| {
                if let Some(&b) = val_bit.get(&v) {
                    cur[b >> 6] |= 1u64 << (b & 63);
                }
            });
            for (ii, inst) in f.blocks[bi].insts.iter().enumerate().rev() {
                let inc_at = idx_map.get(&ii).copied();
                if inc_at == Some(false) {
                    for (w_idx, &word) in cur.iter().enumerate() {
                        let mut m = word;
                        while m != 0 {
                            let tz = m.trailing_zeros() as usize;
                            out_roots.extend(bit_roots[(w_idx << 6) + tz].iter().copied());
                            m &= m - 1;
                        }
                    }
                }
                step_inst_bwd(inst, &mut cur);
                if inc_at == Some(true) {
                    for (w_idx, &word) in cur.iter().enumerate() {
                        let mut m = word;
                        while m != 0 {
                            let tz = m.trailing_zeros() as usize;
                            out_roots.extend(bit_roots[(w_idx << 6) + tz].iter().copied());
                            m &= m - 1;
                        }
                    }
                }
            }
        }
    };

    let mut conflicting_fls: BTreeSet<MirVal> = BTreeSet::new();

    // Conflict Class A: non-RMW COW `FieldStore` grouped by `(rec_base, field)`.
    let mut cands_by_field: BTreeMap<(Option<String>, String), Vec<(usize, usize, bool)>> =
        BTreeMap::new();
    for (bi, bb) in f.blocks.iter().enumerate() {
        if !reachable.contains(&bb.id) {
            continue;
        }
        for (ii, inst) in bb.insts.iter().enumerate() {
            if let MirInst::FieldStore {
                target, field, val, ..
            } = inst
            {
                if val_local_origin.get(val).is_some_and(|s| {
                    s.starts_with("__mir_rmw_")
                        || s.starts_with("__io_val_")
                        || s.starts_with("__rmw_val_")
                }) || mvs_cow.field_rmw_call_dsts.contains(val)
                    || mvs_cow.field_rmw_guarded_parent.contains_key(val)
                {
                    continue;
                }
                let rec_tn = val_ty_names.get(target).map(String::as_str);
                let rec_base = rec_tn.map(strip_type_generics);
                let field_tn = layouts.field_type_name(rec_tn, field);
                let val_tn = val_ty_names
                    .get(val)
                    .or_else(|| val_local_origin.get(val).and_then(|ln| local_ty_names.get(ln)))
                    .map(String::as_str);
                if is_rc_buf(field_tn.as_deref()) || (field_tn.is_none() && is_rc_buf(val_tn)) {
                    cands_by_field
                        .entry((rec_base, field.clone()))
                        .or_default()
                        .push((bi, ii, false));
                }
            }
        }
    }
    for ((rec_base, field), hazards) in &cands_by_field {
        let mut seeds: Vec<(MirVal, MirVal)> = Vec::new();
        for bb in &f.blocks {
            if !reachable.contains(&bb.id) {
                continue;
            }
            for inst in &bb.insts {
                if let MirInst::FieldLoad {
                    dst,
                    target,
                    field: fl_f,
                    ..
                } = inst
                    && fl_f == field
                    && mvs_cow.val_borrowed_extract.contains(dst)
                    && non_rc_store_used.contains(dst)
                {
                    let fl_rec_base = val_ty_names.get(target).map(|s| strip_type_generics(s));
                    if rec_base.is_none()
                        || fl_rec_base.is_none()
                        || fl_rec_base.as_deref() == rec_base.as_deref()
                    {
                        seeds.push((*dst, *dst));
                    }
                }
            }
        }
        collect_live_roots(&seeds, hazards, &mut conflicting_fls);
    }

    // Conflict Class B: full parent-local overwrite (`StoreLocal(lname, new_rec)`) or `inout`
    // call/method writeback on `lname` while a borrowed COW `FieldLoad` from `lname` is live.
    let mut parent_seeds: BTreeMap<String, Vec<(MirVal, MirVal)>> = BTreeMap::new();
    for (&fl, (ftn, _, parent_ln)) in &field_load_meta {
        if let Some(ln) = parent_ln
            && mvs_cow.val_borrowed_extract.contains(&fl)
            && non_rc_store_used.contains(&fl)
            && is_rc_buf(ftn.as_deref())
        {
            parent_seeds.entry(ln.clone()).or_default().push((fl, fl));
        }
    }
    if !parent_seeds.is_empty() {
        // Map MIR nested `inout` temporary slots (`__mir_inout*`, `__mir_rmw_*`, `__io_val_*`)
        // back to their root owning local (e.g. `o` for `o.inner`, `rows` for `rows[0]`) so
        // mutations through nested `inout` calls are flagged at the call site itself.
        let mut slot_root_owners: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for bb in &f.blocks {
            if !reachable.contains(&bb.id) {
                continue;
            }
            for inst in &bb.insts {
                if let MirInst::StoreLocal { name, val } = inst
                    && (name.starts_with("__mir_inout")
                        || name.starts_with("__mir_rmw_")
                        || name.starts_with("__io_val_")
                        || name.starts_with("__rmw_val_"))
                    && let Some(ow) = root_local_of.get(val)
                {
                    slot_root_owners
                        .entry(name.clone())
                        .or_default()
                        .insert(ow.clone());
                }
            }
        }
        let mut parent_hazards: BTreeMap<String, Vec<(usize, usize, bool)>> = BTreeMap::new();
        let note_owner = |hazards: &mut BTreeMap<String, Vec<(usize, usize, bool)>>,
                          sn: &str,
                          bi: usize,
                          ii: usize,
                          inc_at: bool| {
            let mut visited: BTreeSet<&str> = BTreeSet::new();
            let mut stk: Vec<&str> = vec![sn];
            while let Some(cur) = stk.pop() {
                if !visited.insert(cur) {
                    continue;
                }
                if parent_seeds.contains_key(cur) {
                    hazards
                        .entry(cur.to_string())
                        .or_default()
                        .push((bi, ii, inc_at));
                }
                if let Some(ows) = slot_root_owners.get(cur) {
                    for ow in ows {
                        if !visited.contains(ow.as_str()) {
                            stk.push(ow.as_str());
                        }
                    }
                }
            }
        };
        for (bi, bb) in f.blocks.iter().enumerate() {
            if !reachable.contains(&bb.id) {
                continue;
            }
            for (ii, inst) in bb.insts.iter().enumerate() {
                match inst {
                    MirInst::StoreLocal { name, val }
                        if parent_seeds.contains_key(name)
                            && (fs_dst_to_local.get(val).map(String::as_str)
                                != Some(name.as_str())
                                || fs_overwrites_ptr_child.contains(val)) =>
                    {
                        note_owner(&mut parent_hazards, name, bi, ii, false);
                    }
                    MirInst::StoreIndex { target, .. } => {
                        note_owner(&mut parent_hazards, target, bi, ii, false);
                    }
                    MirInst::FieldStore { target, val, .. }
                        if val_tys.get(val) == Some(&KirScalar::Ptr)
                            && !val_local_origin.get(val).is_some_and(|s| {
                                s.starts_with("__mir_rmw_")
                                    || s.starts_with("__io_val_")
                                    || s.starts_with("__rmw_val_")
                            })
                            && !mvs_cow.field_rmw_call_dsts.contains(val)
                            && !mvs_cow.field_rmw_guarded_parent.contains_key(val) =>
                    {
                        if let Some(ln) = root_local_of
                            .get(target)
                            .or_else(|| fs_dst_to_local.get(target))
                        {
                            note_owner(&mut parent_hazards, ln, bi, ii, false);
                        }
                    }
                    MirInst::Call {
                        dst, callee, args, ..
                    } => {
                        let csig = sigs.get(callee);
                        if let Some(ps) = f.call_inout_writebacks.get(dst) {
                            for (ai, sn) in ps {
                                note_owner(&mut parent_hazards, sn, bi, ii, true);
                                if let Some(a) = args.get(*ai)
                                    && let Some(ow) = root_local_of.get(a)
                                {
                                    note_owner(&mut parent_hazards, ow, bi, ii, true);
                                }
                            }
                        }
                        if let Some(s) = csig {
                            for &ai in &s.inout_indices {
                                if let Some(a) = args.get(ai)
                                    && let Some(ow) = root_local_of.get(a)
                                {
                                    note_owner(&mut parent_hazards, ow, bi, ii, true);
                                }
                            }
                        }
                        if matches!(
                            callee.as_str(),
                            "list_set"
                                | "list_clear"
                                | "list_pop"
                                | "list_pop_shrink"
                                | "list_remove"
                                | "list_swap_remove"
                                | "map_remove"
                                | "map_clear"
                                | "map_insert"
                        ) && let Some(a0) = args.first()
                            && let Some(ow) = root_local_of.get(a0)
                        {
                            note_owner(&mut parent_hazards, ow, bi, ii, true);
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
                        if let Some(sn) = inout_slot {
                            note_owner(&mut parent_hazards, sn, bi, ii, true);
                        }
                        if let Some((owner, _)) = inout_field {
                            note_owner(&mut parent_hazards, owner, bi, ii, true);
                        }
                        if let Some(ps) = f.call_inout_writebacks.get(dst) {
                            for (ai, sn) in ps {
                                note_owner(&mut parent_hazards, sn, bi, ii, true);
                                let arg_v = if *ai == 0 {
                                    Some(*receiver)
                                } else {
                                    args.get(*ai - 1).copied()
                                };
                                if let Some(av) = arg_v
                                    && let Some(ow) = root_local_of.get(&av)
                                {
                                    note_owner(&mut parent_hazards, ow, bi, ii, true);
                                }
                            }
                        }
                        let msig = resolve_method_sig(
                            sigs,
                            val_ty_names.get(receiver).map(String::as_str),
                            method,
                        );
                        if let Some(s) = msig {
                            for &pidx in &s.inout_indices {
                                let arg_v = if pidx == 0 {
                                    Some(*receiver)
                                } else {
                                    args.get(pidx - 1).copied()
                                };
                                if let Some(av) = arg_v
                                    && let Some(ow) = root_local_of.get(&av)
                                {
                                    note_owner(&mut parent_hazards, ow, bi, ii, true);
                                }
                            }
                        }
                        if matches!(
                            method.as_str(),
                            "set"
                                | "clear"
                                | "pop"
                                | "remove"
                                | "swap_remove"
                                | "truncate"
                                | "retain"
                                | "resize"
                                | "drain"
                                | "delete"
                                | "insert"
                        ) && let Some(ow) = root_local_of.get(receiver)
                        {
                            note_owner(&mut parent_hazards, ow, bi, ii, true);
                        }
                    }
                    _ => {}
                }
            }
        }
        for (ln, hazards) in &parent_hazards {
            if let Some(seeds) = parent_seeds.get(ln) {
                collect_live_roots(seeds, hazards, &mut conflicting_fls);
            }
        }
    }

    for fl in conflicting_fls {
        let Some((ftn, _, _)) = field_load_meta.get(&fl) else {
            continue;
        };
        if val_tys.get(&fl) != Some(&KirScalar::Ptr)
            || !mvs_cow.val_borrowed_extract.contains(&fl)
            || !is_rc_buf(ftn.as_deref())
            || disqualified.contains(&fl)
            || f.inout_move_out_loads.contains_key(&fl)
            || mvs_cow.kova_move_out_loads.contains_key(&fl)
            || borrowed_flat_loads.contains(&fl)
            || val_live_local_copy.contains(&fl)
        {
            continue;
        }
        let uses = total_uses.get(&fl).copied().unwrap_or(0);
        if uses == 1 || !non_ro_uses.contains(&fl) {
            mvs_cow.promoted_cow_field_loads.insert(fl);
            mvs_cow.val_borrowed_extract.remove(&fl);
            if let Some(lns) = stores_of_val.get(&fl) {
                for ln in lns {
                    mvs_cow.param_borrowed_ro_locals.remove(ln);
                }
            }
        }
    }
}

/// Trace `v` through nested `val_field_origin` chains (up to 16 hops) to its root local name.
pub(crate) fn root_local_origin<'a>(
    v: MirVal,
    val_local_origin: &'a BTreeMap<MirVal, String>,
    val_field_origin: &BTreeMap<MirVal, (MirVal, String)>,
) -> Option<&'a str> {
    let mut cur = v;
    for _ in 0..16 {
        if let Some(ln) = val_local_origin.get(&cur) {
            return Some(ln.as_str());
        }
        if let Some((parent, _)) = val_field_origin.get(&cur) {
            cur = *parent;
        } else {
            break;
        }
    }
    None
}

/// True iff argument `a` may alias an `inout` parameter of a direct `Call` (`DEF-175` P0-2).
/// When `fail_closed_untraced` is true and the call has `inout` parameters, values whose root
/// local cannot be traced (e.g. `LoadIndex` `xs[0]` passed alongside `inout xs`) conservatively
/// return `true` so raw-ptr-returning calls never drop an aliased element prematurely.
#[allow(clippy::too_many_arguments)]
pub(crate) fn call_arg_aliases_call_inout(
    csig: &super::types::FnSig,
    a: MirVal,
    args: &[MirVal],
    wb_map: Option<&BTreeMap<usize, String>>,
    val_local_origin: &BTreeMap<MirVal, String>,
    val_field_origin: &BTreeMap<MirVal, (MirVal, String)>,
    fail_closed_untraced: bool,
) -> bool {
    if csig.inout_indices.is_empty() {
        return false;
    }
    let mut inout_locals: Vec<&str> = Vec::new();
    for &ii_idx in &csig.inout_indices {
        if let Some(sn) = wb_map.and_then(|m| m.get(&ii_idx)) {
            inout_locals.push(sn.as_str());
        } else if let Some(av) = args.get(ii_idx)
            && let Some(ln) = root_local_origin(*av, val_local_origin, val_field_origin)
        {
            inout_locals.push(ln);
        } else if fail_closed_untraced {
            return true;
        }
    }
    match root_local_origin(a, val_local_origin, val_field_origin) {
        Some(ln) => inout_locals.contains(&ln),
        None => fail_closed_untraced,
    }
}

/// True iff argument `a` (receiver or explicit arg) may alias an `inout` parameter of a
/// `MethodCall` (`DEF-175` P0-2 / R3 P0-3).
#[allow(clippy::too_many_arguments)]
pub(crate) fn method_arg_aliases_call_inout(
    msig: &super::types::FnSig,
    a: MirVal,
    receiver: MirVal,
    args: &[MirVal],
    inout_slot: Option<&str>,
    inout_field: Option<(&str, &str)>,
    wb_map: &BTreeMap<usize, String>,
    val_local_origin: &BTreeMap<MirVal, String>,
    val_field_origin: &BTreeMap<MirVal, (MirVal, String)>,
    fail_closed_untraced: bool,
) -> bool {
    if msig.inout_indices.is_empty() {
        return false;
    }
    let mut inout_locals: Vec<&str> = Vec::new();
    if msig.inout_indices.contains(&0) {
        if let Some(sn) = inout_slot {
            inout_locals.push(sn);
        } else if let Some((sn, _)) = inout_field {
            inout_locals.push(sn);
        } else if let Some(ln) = root_local_origin(receiver, val_local_origin, val_field_origin) {
            inout_locals.push(ln);
        } else if fail_closed_untraced {
            return true;
        }
    }
    for &ii_idx in &msig.inout_indices {
        if ii_idx == 0 {
            continue;
        }
        if let Some(sn) = wb_map.get(&ii_idx) {
            inout_locals.push(sn.as_str());
        } else if let Some(av) = args.get(ii_idx - 1)
            && let Some(ln) = root_local_origin(*av, val_local_origin, val_field_origin)
        {
            inout_locals.push(ln);
        } else if fail_closed_untraced {
            return true;
        }
    }
    match root_local_origin(a, val_local_origin, val_field_origin) {
        Some(ln) => inout_locals.contains(&ln),
        None => fail_closed_untraced,
    }
}

/// Returns `true` iff local `lname` may be mutated or address-taken on any CFG path strictly
/// between `(start_bb, start_ii)` and `(end_bb, end_ii)` — OR if `lname` has its address taken
/// anywhere in `f` (`AddrOfLocal`) and an intervening call or pointer write occurs (`DEF-176` P1-3).
pub(crate) fn local_mutated_between_cfg(
    f: &MirFunction,
    lname: &str,
    start_bb: BlockId,
    start_ii: usize,
    end_bb: BlockId,
    end_ii: usize,
    val_local_origin: &BTreeMap<MirVal, String>,
    val_field_origin: &BTreeMap<MirVal, (MirVal, String)>,
) -> bool {
    let local_addr_taken = f.blocks.iter().any(|bb| {
        bb.insts.iter().any(|i| match i {
            MirInst::AddrOfLocal { name, .. } => name == lname,
            MirInst::Call { callee, args, .. }
                if matches!(callee.as_str(), "ptr_of" | "mut_ptr_of") =>
            {
                args.iter()
                    .any(|a| root_local_origin(*a, val_local_origin, val_field_origin) == Some(lname))
            }
            _ => false,
        })
    });
    let inst_mutates = |inst: &MirInst| -> bool {
        match inst {
            MirInst::StoreLocal { name, .. }
            | MirInst::AddrOfLocal { name, .. }
            | MirInst::StoreIndex { target: name, .. } => name == lname,
            MirInst::MemStore { .. } => local_addr_taken,
            MirInst::MethodCall {
                dst,
                inout_slot,
                inout_field,
                ..
            } => {
                local_addr_taken
                    || inout_slot.as_deref() == Some(lname)
                    || inout_field.as_ref().is_some_and(|(s, _)| s == lname)
                    || f.call_inout_writebacks
                        .get(dst)
                        .is_some_and(|ps| ps.iter().any(|(_, s)| s == lname))
            }
            MirInst::Call { dst, .. } => {
                local_addr_taken
                    || f.call_inout_writebacks
                        .get(dst)
                        .is_some_and(|ps| ps.iter().any(|(_, s)| s == lname))
            }
            _ => false,
        }
    };
    let bb_by_id: BTreeMap<BlockId, &taut_mir::BasicBlock> =
        f.blocks.iter().map(|b| (b.id, b)).collect();
    if start_bb == end_bb {
        let Some(bb) = bb_by_id.get(&start_bb) else {
            return true;
        };
        return start_ii >= end_ii
            || bb.insts[(start_ii + 1)..end_ii].iter().any(inst_mutates);
    }
    let (Some(sbb), Some(ebb)) = (bb_by_id.get(&start_bb), bb_by_id.get(&end_bb)) else {
        return true;
    };
    if sbb.insts[(start_ii + 1)..].iter().any(inst_mutates)
        || ebb.insts[..end_ii].iter().any(inst_mutates)
    {
        return true;
    }
    // Collect CFG interval: blocks forward-reachable from `start_bb` (not traversing past `end_bb`)
    // AND backward-reachable from `end_bb` (not traversing past `start_bb`).
    let mut succs: BTreeMap<BlockId, Vec<BlockId>> = BTreeMap::new();
    let mut preds: BTreeMap<BlockId, Vec<BlockId>> = BTreeMap::new();
    for bb in &f.blocks {
        let ss = match &bb.term {
            MirTerminator::Jump { target, .. } => vec![*target],
            MirTerminator::Branch {
                then_bb, else_bb, ..
            } => vec![*then_bb, *else_bb],
            _ => Vec::new(),
        };
        for &s in &ss {
            preds.entry(s).or_default().push(bb.id);
        }
        succs.insert(bb.id, ss);
    }
    let mut fwd: BTreeSet<BlockId> = BTreeSet::new();
    let mut stk: Vec<BlockId> = succs.get(&start_bb).cloned().unwrap_or_default();
    while let Some(b) = stk.pop() {
        if b == end_bb || !fwd.insert(b) {
            continue;
        }
        if let Some(ns) = succs.get(&b) {
            stk.extend(ns.iter().copied());
        }
    }
    let mut bwd: BTreeSet<BlockId> = BTreeSet::new();
    let mut bstk: Vec<BlockId> = preds.get(&end_bb).cloned().unwrap_or_default();
    while let Some(b) = bstk.pop() {
        if b == start_bb || !bwd.insert(b) {
            continue;
        }
        if let Some(ps) = preds.get(&b) {
            bstk.extend(ps.iter().copied());
        }
    }
    for b in fwd.intersection(&bwd) {
        if bb_by_id
            .get(b)
            .is_some_and(|bb| bb.insts.iter().any(inst_mutates))
        {
            return true;
        }
    }
    false
}

/// DEF-176 soundness gate: field RMW optimizations (`field_rmw_call_dsts`,
/// `field_rmw_guarded_parent`, `rmw_list_ancestors` / `rmw_list_parent_val`) skip or guard
/// `rc_inc` on a loaded COW container field by assuming the matching writeback `FieldStore`
/// mutates its parent record(s) in-place whenever `parent.rc == 1` (never cloning & dropping
/// the old parent still pointing at the mutated/freed field!).
///
/// Whenever `RecRcPlan` refuses in-place mutation (`lower_aggr.rs` emits `emit_rec_rc_inc` +
/// forced CoW clone + `StoreLocal` drops the old parent including its old field slot), prune
/// the RMW guard so `calls.rs` / `emit_rmw_parent_cow_guard` emit an unconditional
/// `emit_cow_rc_inc` — guaranteeing BOTH zero UAF/double-free AND `live=0` (because the
/// dropped old parent releases the untouched pre-CoW field).
pub(crate) fn prune_forced_clone_field_rmw_guards(
    f: &MirFunction,
    mvs_cow: &mut super::validate::MvsCowInfo,
    rec_rc: &super::rec_rc::RecRcPlan,
    local_alloc_recs: &BTreeSet<MirVal>,
    uses_taut_rt: bool,
) {
    if !uses_taut_rt
        || (mvs_cow.field_rmw_call_dsts.is_empty()
            && mvs_cow.field_rmw_guarded_parent.is_empty()
            && mvs_cow.rmw_list_ancestors.is_empty())
    {
        return;
    }

    let mut in_place_fs: BTreeSet<(BlockId, usize)> = BTreeSet::new();
    let mut fs_by_val: BTreeMap<MirVal, Vec<(BlockId, usize, MirVal)>> = BTreeMap::new();
    let mut slot_loads: BTreeMap<&str, Vec<MirVal>> = BTreeMap::new();
    for bb in &f.blocks {
        for (ii, inst) in bb.insts.iter().enumerate() {
            match inst {
                MirInst::FieldStore {
                    dst, target, val, ..
                } => {
                    let in_place = !rec_rc.suppressed_field_store_sites.contains(&(bb.id, ii))
                        && !rec_rc.immortal_vals.contains(target)
                        && (local_alloc_recs.contains(target)
                            || rec_rc.is_owned_move(target)
                            || rec_rc.inplace_unmanaged_field_stores.contains(&(bb.id, ii)));
                    if in_place {
                        in_place_fs.insert((bb.id, ii));
                    }
                    fs_by_val.entry(*val).or_default().push((bb.id, ii, *dst));
                }
                MirInst::LoadLocal { dst, name, .. }
                    if mvs_cow.rmw_list_ancestors.contains_key(name) =>
                {
                    slot_loads.entry(name.as_str()).or_default().push(*dst);
                }
                _ => {}
            }
        }
    }

    // 1. Prune `field_rmw_call_dsts` and `field_rmw_guarded_parent` whenever any matching
    //    writeback `FieldStore` forces a record clone + old-parent drop.
    let mut prune_calls: Vec<MirVal> = Vec::new();
    for &dst in mvs_cow
        .field_rmw_call_dsts
        .iter()
        .chain(mvs_cow.field_rmw_guarded_parent.keys())
    {
        let ok = fs_by_val.get(&dst).is_some_and(|sites| {
            !sites.is_empty()
                && sites
                    .iter()
                    .all(|&(fs_bb, fs_ii, _)| in_place_fs.contains(&(fs_bb, fs_ii)))
        });
        if !ok {
            prune_calls.push(dst);
        }
    }
    for dst in prune_calls {
        mvs_cow.field_rmw_call_dsts.remove(&dst);
        mvs_cow.field_rmw_guarded_parent.remove(&dst);
    }

    // 2. Prune `rmw_list_ancestors` / `rmw_list_parent_val` whenever any ancestor `FieldStore`
    //    in the `__mir_rmw_*` writeback chain forces a record clone + old-parent drop.
    let mut prune_slots: Vec<String> = Vec::new();
    for (slot, ancs) in &mvs_cow.rmw_list_ancestors {
        let mut slot_ok = false;
        if let Some(lds) = slot_loads.get(slot.as_str())
            && lds.len() == 1
        {
            let mut cur = lds[0];
            let mut step_ok = true;
            for _ in ancs {
                let Some(sites) = fs_by_val.get(&cur) else {
                    step_ok = false;
                    break;
                };
                if sites.len() != 1 || !in_place_fs.contains(&(sites[0].0, sites[0].1)) {
                    step_ok = false;
                    break;
                }
                cur = sites[0].2;
            }
            slot_ok = step_ok;
        }
        if !slot_ok {
            prune_slots.push(slot.clone());
        }
    }
    for slot in prune_slots {
        mvs_cow.rmw_list_ancestors.remove(&slot);
        mvs_cow.rmw_list_parent_val.remove(&slot);
    }
}

