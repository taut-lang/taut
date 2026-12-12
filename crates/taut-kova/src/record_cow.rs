//! Record MVS Copy-on-Write Emitters & Uniqueness/Fresh-Return Analyses.
//! Extracted from `validate.rs` to keep modules concise (`H15`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use taut_mir::{MirFunction, MirInst, MirTerminator, MirVal};

use super::analysis::flat_pod_list_words_if_enabled;
use super::prep::KovaProgramMeta;
use super::types::*;
use super::validate::is_non_escaping_readonly_sig;

/// Returns `true` when `tn_opt` is a Perceus refcounted COW/immutable heap value
/// (`List[...]`, `Bytes`, `Array`, or `Text`).
pub(crate) fn is_cow_rc_ty(
    tn_opt: Option<&str>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
) -> bool {
    is_known_list_ty_name(tn_opt)
        || flat_pod_list_words_if_enabled(tn_opt, flat_pod_enabled, meta).is_some()
        || tn_opt.is_some_and(|t| matches!(strip_type_generics(t).as_str(), "Bytes" | "Array" | "Text"))
}

pub(crate) use super::containers::{
    emit_drop_exclusive_rec_cows, emit_mark_list_records_shared_if_needed,
    emit_mark_record_slot_owned, emit_mark_record_slot_owned_field,
    emit_promote_record_slot_to_local, record_cow_mask_from_meta,
};

/// Emit `call.void @kova_taut_rc_inc(vreg)` if `vreg` holds a COW container (`List`/`Bytes`),
/// and mark any COW-bearing heap records inside a `List[Rec]` as shared (`ptr[-8] = 2`).
pub(crate) fn emit_cow_rc_inc(
    body_out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    vreg: &str,
    tn_opt: Option<&str>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
) {
    if is_cow_rc_ty(tn_opt, flat_pod_enabled, meta) {
        extern_decls.insert(
            "kova_taut_rc_inc".to_string(),
            "extern fn @kova_taut_rc_inc(ptr<as0>) -> () cc(c)".to_string(),
        );
        let _ = writeln!(body_out, "    call.void @kova_taut_rc_inc({})", vreg);
        emit_mark_list_records_shared_if_needed(
            body_out,
            extern_decls,
            vreg,
            tn_opt,
            flat_pod_enabled,
            meta,
        );
    }
}

/// Mark a heap record pointer's 1-word pre-header (`ptr[-8]`) as shared (`2`), so any subsequent
/// non-unique mutation clones ONCE (`O(1)` amortized) while read-only accesses pay 0 allocations.
pub(crate) fn emit_mark_record_shared(
    body_out: &mut String,
    next_tmp: &mut impl FnMut(&str) -> String,
    vreg: &str,
    tn_opt: Option<&str>,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    uses_taut_rt: bool,
) {
    if !uses_taut_rt || !layouts.is_known_heap_record(tn_opt, unboxed_scalar_records) {
        return;
    }
    let m8 = next_tmp("rm8");
    let hp = next_tmp("rhp");
    let c2 = next_tmp("rc2");
    let _ = writeln!(body_out, "    {} = const.i64 -8", m8);
    let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", hp, vreg, m8);
    let _ = writeln!(body_out, "    {} = const.i64 2", c2);
    let _ = writeln!(body_out, "    store {}, {}, align 8", hp, c2);
}

/// Emit a fresh heap clone of a record (`@kova_taut_alloc_words(nwords)` with header `[-8] == 1`),
/// copying every non-`skip_slot` word, emitting `@kova_taut_rc_inc` on every copied COW
/// `List`/`Bytes` field, and marking every copied nested heap-record field as shared (`[-8] = 2`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_clone_record(
    body_out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    next_tmp: &mut impl FnMut(&str) -> String,
    src_ptr: &str,
    nwords: usize,
    field_tys: &[String],
    skip_slot: Option<usize>,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
) -> String {
    extern_decls.insert(
        "kova_taut_alloc_words".to_string(),
        "extern fn @kova_taut_alloc_words(i64) -> (ptr<as0>) cc(c)".to_string(),
    );
    let nw = next_tmp("cnw");
    let cloned = next_tmp("rcl");
    let _ = writeln!(body_out, "    {} = const.i64 {}", nw, nwords.max(1));
    let _ = writeln!(
        body_out,
        "    {} = call.ptr<as0> @kova_taut_alloc_words({})",
        cloned, nw
    );
    for w in 0..nwords.max(1) {
        if skip_slot == Some(w) {
            continue;
        }
        let coff = next_tmp("coff");
        let sptr = next_tmp("csptr");
        let dptr = next_tmp("cdptr");
        let cval = next_tmp("cw");
        let _ = writeln!(body_out, "    {} = const.i64 {}", coff, w * 8);
        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", sptr, src_ptr, coff);
        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", dptr, cloned, coff);
        let fty_opt = field_tys
            .get(w)
            .map(|s| s.as_str())
            .filter(|s| !s.is_empty());
        let is_cow = uses_taut_rt && is_cow_rc_ty(fty_opt, flat_pod_enabled, meta);
        let is_nested_rec =
            uses_taut_rt && !is_cow && layouts.is_known_heap_record(fty_opt, unboxed_scalar_records);
        if is_cow {
            let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", cval, sptr);
            emit_cow_rc_inc(
                body_out,
                extern_decls,
                &cval,
                fty_opt,
                flat_pod_enabled,
                meta,
            );
            let _ = writeln!(body_out, "    store {}, {}, align 8", dptr, cval);
        } else if is_nested_rec {
            let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", cval, sptr);
            emit_mark_record_shared(
                body_out,
                next_tmp,
                &cval,
                fty_opt,
                layouts,
                unboxed_scalar_records,
                uses_taut_rt,
            );
            let _ = writeln!(body_out, "    store {}, {}, align 8", dptr, cval);
        } else {
            let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", cval, sptr);
            let _ = writeln!(body_out, "    store {}, {}, align 8", dptr, cval);
        }
    }
    cloned
}

/// Runtime MVS uniqueness check + cold-path one-time CoW clone for a non-unique heap record.
///
/// Fast path (`src_ptr[-8] == 1`): 0 allocations, 0 `rc_inc`s, direct fallthrough (`O(1)`).
/// Cold path (`src_ptr[-8] != 1`): clones once via `emit_clone_record` (`cloned[-8] == 1`),
/// optionally updates `update_slot` (`store sreg, %cloned`), and merges via `rclone_done_K`.
/// Eliminates `O(N^2)` cloning/CoW blowups when an aliased record is mutated inside a loop!
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_ensure_unique_record(
    body_out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    next_tmp: &mut impl FnMut(&str) -> String,
    split_counter: &mut usize,
    bb_id: u32,
    src_ptr: &str,
    nwords: usize,
    field_tys: &[String],
    skip_slot: Option<usize>,
    update_slot: Option<&str>,
    release_borrow_on_clone: bool,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
) -> String {
    let sid = *split_counter;
    *split_counter += 1;
    let slow_lbl = format!("rclone_slow_{}_{}", bb_id, sid);
    let done_lbl = format!("rclone_done_{}_{}", bb_id, sid);
    let m8 = next_tmp("rm8");
    let hp = next_tmp("rhp");
    let rc = next_tmp("rrc");
    let c1 = next_tmp("rc1");
    let rbit = next_tmp("rbit");
    let c0 = next_tmp("rc0");
    let shared = next_tmp("rsh");
    let uniq = next_tmp("runiq");
    let _ = writeln!(body_out, "    {} = const.i64 -8", m8);
    let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", hp, src_ptr, m8);
    let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", rc, hp);
    let _ = writeln!(body_out, "    {} = const.i64 1", c1);
    let _ = writeln!(body_out, "    {} = and.i64 {}, {}", rbit, rc, c1);
    let _ = writeln!(body_out, "    {} = const.i64 0", c0);
    let _ = writeln!(body_out, "    {} = icmp.eq.i1 {}, {}", shared, rbit, c0);
    let _ = writeln!(
        body_out,
        "    br.cold {}, {}(), {}({})",
        shared, slow_lbl, done_lbl, src_ptr
    );
    let _ = writeln!(body_out, "{}():", slow_lbl);
    let cloned = emit_clone_record(
        body_out,
        extern_decls,
        next_tmp,
        src_ptr,
        nwords,
        field_tys,
        skip_slot,
        layouts,
        unboxed_scalar_records,
        flat_pod_enabled,
        meta,
        uses_taut_rt,
    );
    if let Some(sreg) = update_slot {
        let _ = writeln!(body_out, "    store {}, {}, align 8", sreg, cloned);
    }
    if release_borrow_on_clone && uses_taut_rt {
        extern_decls.insert(
            "kova_taut_release_rec_borrow".to_string(),
            "extern fn @kova_taut_release_rec_borrow(ptr<as0>) -> () cc(c)".to_string(),
        );
        let _ = writeln!(body_out, "    call.void @kova_taut_release_rec_borrow({})", src_ptr);
    }
    let _ = writeln!(body_out, "    jmp {}({})", done_lbl, cloned);
    let _ = writeln!(body_out, "{}(ptr<as0> {}):", done_lbl, uniq);
    uniq
}

/// Fail-closed uniqueness analysis for locally owned (and uniquely-owned `inout`) heap records.
///
/// A local `L` is in `unique_local_records` iff:
/// - `L` is NOT a by-value parameter and NOT address-taken (`escaping_locals`).
/// - Every `StoreLocal(L, val)` stores ONLY a fresh single-use `AllocRecord`, a self-updating
///   `FieldStore` on `L`, or a fresh single-use return from `fresh_record_return_fns`.
/// - `L` NEVER escapes into another local, container/aggregate, `BlockParam`, or escaping call
///   (and if `L` is an `inout` param, `L` is never returned either).
/// - Under the Unique-Inout Record Invariant (callers clone non-unique records before passing
///   them as `inout`), an `inout` param satisfying these rules is guaranteed uniquely owned!
#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_unique_local_records(
    f: &MirFunction,
    sigs: &BTreeMap<String, FnSig>,
    val_ty_names: &BTreeMap<MirVal, String>,
    local_ty_names: &BTreeMap<String, String>,
    val_local_origin: &BTreeMap<MirVal, String>,
    escaping_locals: &BTreeSet<String>,
    inout_param_map: &BTreeMap<String, usize>,
    fresh_record_return_fns: &BTreeSet<String>,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
) -> BTreeSet<String> {
    let mut unique = BTreeSet::new();
    let by_val_params: BTreeSet<&str> = f
        .params
        .iter()
        .enumerate()
        .filter(|(pi, _)| !f.inout_params.contains(pi))
        .map(|(_, (n, _))| n.as_str())
        .collect();

    let mut candidates: BTreeSet<String> = BTreeSet::new();
    for (lname, tn) in local_ty_names {
        if by_val_params.contains(lname.as_str()) || escaping_locals.contains(lname) {
            continue;
        }
        if layouts.is_known_heap_record(Some(tn.as_str()), unboxed_scalar_records) {
            candidates.insert(lname.clone());
        }
    }
    // Also consider non-by-val locals mutated via `FieldStore` when local type name was erased to `Any`.
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::FieldStore { target, .. } = inst
                && let Some(ln) = val_local_origin.get(target)
                && !by_val_params.contains(ln.as_str())
                && !escaping_locals.contains(ln)
            {
                let tn = local_ty_names.get(ln).map(String::as_str);
                if tn.is_none()
                    || tn == Some("Any")
                    || layouts.is_known_heap_record(tn, unboxed_scalar_records)
                {
                    candidates.insert(ln.clone());
                }
            }
        }
    }
    if candidates.is_empty() {
        return unique;
    }

    // Count uses of each SSA value so fresh `AllocRecord` / fresh-return values cannot be
    // simultaneously stored into two locals or an aggregate AND a candidate local.
    let mut val_uses: BTreeMap<MirVal, usize> = BTreeMap::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::StoreLocal { val, .. } => *val_uses.entry(*val).or_insert(0) += 1,
                MirInst::FieldLoad { target, .. }
                | MirInst::TupleLoad { target, .. }
                | MirInst::EnumFieldLoad { target, .. }
                | MirInst::EnumTagEq { target, .. } => *val_uses.entry(*target).or_insert(0) += 1,
                MirInst::FieldStore { target, val, .. } => {
                    *val_uses.entry(*target).or_insert(0) += 1;
                    *val_uses.entry(*val).or_insert(0) += 1;
                }
                MirInst::LoadIndex { target, index, .. } => {
                    *val_uses.entry(*target).or_insert(0) += 1;
                    *val_uses.entry(*index).or_insert(0) += 1;
                }
                MirInst::StoreIndex { index, val, .. } => {
                    *val_uses.entry(*index).or_insert(0) += 1;
                    *val_uses.entry(*val).or_insert(0) += 1;
                }
                MirInst::AllocList { elems, .. } | MirInst::AllocTuple { elems, .. } => {
                    for e in elems {
                        *val_uses.entry(*e).or_insert(0) += 1;
                    }
                }
                MirInst::AllocRecord { fields, .. } => {
                    for (_, fv) in fields {
                        *val_uses.entry(*fv).or_insert(0) += 1;
                    }
                }
                MirInst::AllocEnum { fields, .. } => {
                    for fv in fields {
                        *val_uses.entry(*fv).or_insert(0) += 1;
                    }
                }
                MirInst::Call { args, .. } => {
                    for a in args {
                        *val_uses.entry(*a).or_insert(0) += 1;
                    }
                }
                MirInst::MethodCall { receiver, args, .. } => {
                    *val_uses.entry(*receiver).or_insert(0) += 1;
                    for a in args {
                        *val_uses.entry(*a).or_insert(0) += 1;
                    }
                }
                MirInst::BinOp { lhs, rhs, .. } => {
                    *val_uses.entry(*lhs).or_insert(0) += 1;
                    *val_uses.entry(*rhs).or_insert(0) += 1;
                }
                MirInst::UnaryOp { operand, .. } | MirInst::CastInt { operand, .. } => {
                    *val_uses.entry(*operand).or_insert(0) += 1;
                }
                MirInst::MemLoad { ptr, .. } => *val_uses.entry(*ptr).or_insert(0) += 1,
                MirInst::MemStore { ptr, val, .. } => {
                    *val_uses.entry(*ptr).or_insert(0) += 1;
                    *val_uses.entry(*val).or_insert(0) += 1;
                }
                _ => {}
            }
        }
        match &bb.term {
            MirTerminator::Return(Some(v)) => *val_uses.entry(*v).or_insert(0) += 1,
            MirTerminator::Jump { args, .. } => {
                for a in args {
                    *val_uses.entry(*a).or_insert(0) += 1;
                }
            }
            MirTerminator::Branch {
                cond,
                then_args,
                else_args,
                ..
            } => {
                *val_uses.entry(*cond).or_insert(0) += 1;
                for a in then_args.iter().chain(else_args.iter()) {
                    *val_uses.entry(*a).or_insert(0) += 1;
                }
            }
            _ => {}
        }
    }

    enum RecSrc {
        FreshSingle,
        SelfFieldStore(String),
    }
    let mut val_rec_src: BTreeMap<MirVal, RecSrc> = BTreeMap::new();
    let mut fs_dst_to_local: BTreeMap<MirVal, String> = BTreeMap::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::AllocRecord { dst, .. } => {
                    if val_uses.get(dst).copied().unwrap_or(0) <= 1 {
                        val_rec_src.insert(*dst, RecSrc::FreshSingle);
                    }
                }
                MirInst::FieldStore { dst, target, .. } => {
                    if let Some(ln) = val_local_origin.get(target) {
                        val_rec_src.insert(*dst, RecSrc::SelfFieldStore(ln.clone()));
                        fs_dst_to_local.insert(*dst, ln.clone());
                    }
                }
                MirInst::Call { dst, callee, .. } => {
                    if fresh_record_return_fns.contains(callee)
                        && val_uses.get(dst).copied().unwrap_or(0) <= 1
                    {
                        val_rec_src.insert(*dst, RecSrc::FreshSingle);
                    }
                }
                MirInst::MethodCall {
                    dst,
                    receiver,
                    method,
                    ..
                } => {
                    let recv_tn = val_ty_names.get(receiver).map(String::as_str);
                    if let Some(msig) = resolve_method_sig(sigs, recv_tn, method)
                        && sigs
                            .iter()
                            .find(|(_, s)| s.kir_name == msig.kir_name)
                            .is_some_and(|(orig, _)| fresh_record_return_fns.contains(orig))
                        && val_uses.get(dst).copied().unwrap_or(0) <= 1
                    {
                        val_rec_src.insert(*dst, RecSrc::FreshSingle);
                    }
                }
                _ => {}
            }
        }
    }

    let mut disqualified: BTreeSet<String> = BTreeSet::new();
    let mut initialized: BTreeSet<String> = BTreeSet::new();
    for pname in inout_param_map.keys() {
        if candidates.contains(pname) {
            initialized.insert(pname.clone());
        }
    }
    // Disqualify any local passed TWICE as inout to the exact same call (`foo(r, r)`).
    for pairs in f.call_inout_writebacks.values() {
        let mut seen: BTreeSet<&str> = BTreeSet::new();
        for (_, ln) in pairs {
            if !seen.insert(ln.as_str()) {
                disqualified.insert(ln.clone());
            }
        }
    }
    let disq_val = |v: &MirVal, disq: &mut BTreeSet<String>| {
        if let Some(ln) = val_local_origin.get(v) {
            disq.insert(ln.clone());
        }
        if let Some(ln) = fs_dst_to_local.get(v) {
            disq.insert(ln.clone());
        }
    };

    let mut fs_stored_to_self: BTreeSet<MirVal> = BTreeSet::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::StoreLocal { name, val } => {
                    if candidates.contains(name) {
                        match val_rec_src.get(val) {
                            Some(RecSrc::FreshSingle) => {
                                initialized.insert(name.clone());
                            }
                            Some(RecSrc::SelfFieldStore(src_ln)) if src_ln == name => {
                                fs_stored_to_self.insert(*val);
                            }
                            _ => {
                                disqualified.insert(name.clone());
                                disq_val(val, &mut disqualified);
                            }
                        }
                    } else {
                        disq_val(val, &mut disqualified);
                    }
                }
                MirInst::FieldLoad { .. } => {}
                MirInst::FieldStore { dst: _, target: _, val, .. } => {
                    disq_val(val, &mut disqualified);
                }
                MirInst::TupleLoad { target, .. }
                | MirInst::EnumFieldLoad { target, .. }
                | MirInst::EnumTagEq { target, .. } => {
                    disq_val(target, &mut disqualified);
                }
                MirInst::LoadIndex { target, index, .. } => {
                    disq_val(target, &mut disqualified);
                    disq_val(index, &mut disqualified);
                }
                MirInst::StoreIndex { index, val, .. } => {
                    disq_val(index, &mut disqualified);
                    disq_val(val, &mut disqualified);
                }
                MirInst::AllocList { elems, .. } | MirInst::AllocTuple { elems, .. } => {
                    for e in elems {
                        disq_val(e, &mut disqualified);
                    }
                }
                MirInst::AllocRecord { fields, .. } => {
                    for (_, fv) in fields {
                        disq_val(fv, &mut disqualified);
                    }
                }
                MirInst::AllocEnum { fields, .. } => {
                    for fv in fields {
                        disq_val(fv, &mut disqualified);
                    }
                }
                MirInst::MemLoad { ptr, .. } => disq_val(ptr, &mut disqualified),
                MirInst::MemStore { ptr, val, .. } => {
                    disq_val(ptr, &mut disqualified);
                    disq_val(val, &mut disqualified);
                }
                MirInst::BinOp { lhs, rhs, .. } => {
                    disq_val(lhs, &mut disqualified);
                    disq_val(rhs, &mut disqualified);
                }
                MirInst::UnaryOp { operand, .. } | MirInst::CastInt { operand, .. } => {
                    disq_val(operand, &mut disqualified);
                }
                MirInst::Call { dst, callee, args, .. } => {
                    let wb_map: BTreeMap<usize, String> = f
                        .call_inout_writebacks
                        .get(dst)
                        .map(|ps| ps.iter().cloned().collect())
                        .unwrap_or_default();
                    let is_ro_non_esc = sigs
                        .get(callee)
                        .is_some_and(is_non_escaping_readonly_sig);
                    let inout_indices = sigs.get(callee).map(|s| &s.inout_indices);
                    for (ai, a) in args.iter().enumerate() {
                        let is_inout_slot = inout_indices.is_some_and(|s| s.contains(&ai))
                            && wb_map.get(&ai).is_some_and(|sn| {
                                val_local_origin.get(a).is_some_and(|ln| ln == sn)
                            });
                        if !is_inout_slot && !is_ro_non_esc {
                            disq_val(a, &mut disqualified);
                        }
                    }
                }
                MirInst::MethodCall {
                    receiver,
                    method,
                    args,
                    inout_slot,
                    ..
                } => {
                    let recv_tn = val_ty_names.get(receiver).map(String::as_str);
                    let msig = resolve_method_sig(sigs, recv_tn, method);
                    let is_ro_non_esc = msig.is_some_and(is_non_escaping_readonly_sig);
                    let recv_is_inout_slot = msig.is_some_and(|s| s.inout_indices.contains(&0))
                        && inout_slot.as_ref().is_some_and(|sn| {
                            val_local_origin.get(receiver).is_some_and(|ln| ln == sn)
                        });
                    if !recv_is_inout_slot && !is_ro_non_esc {
                        disq_val(receiver, &mut disqualified);
                    }
                    if !is_ro_non_esc {
                        for a in args {
                            disq_val(a, &mut disqualified);
                        }
                    }
                }
                _ => {}
            }
        }
        match &bb.term {
            MirTerminator::Return(Some(v)) => {
                // Returning a non-inout unique local at exit is safe (no post-return mutations),
                // but returning an `inout` parameter would alias the caller's slot!
                if let Some(ln) = val_local_origin.get(v)
                    && inout_param_map.contains_key(ln)
                {
                    disqualified.insert(ln.clone());
                }
                if let Some(ln) = fs_dst_to_local.get(v) {
                    disqualified.insert(ln.clone());
                }
            }
            MirTerminator::Jump { args, .. } => {
                for a in args {
                    disq_val(a, &mut disqualified);
                }
            }
            MirTerminator::Branch {
                cond,
                then_args,
                else_args,
                ..
            } => {
                disq_val(cond, &mut disqualified);
                for a in then_args.iter().chain(else_args.iter()) {
                    disq_val(a, &mut disqualified);
                }
            }
            _ => {}
        }
    }
    // Any `FieldStore` on a candidate local whose result was NOT stored back into that same local
    // (e.g. stored into another local or used elsewhere) disqualifies the local.
    for (fs_dst, ln) in &fs_dst_to_local {
        if !fs_stored_to_self.contains(fs_dst) {
            disqualified.insert(ln.clone());
        }
    }

    for ln in candidates {
        if initialized.contains(&ln) && !disqualified.contains(&ln) {
            unique.insert(ln);
        }
    }
    unique
}

/// Module-wide fixed-point identifying functions whose EVERY `Return(Some(rv))` returns a
/// freshly allocated, unaliased heap record (e.g. `Map.new`, `State.new`, builders).
pub(crate) fn compute_fresh_record_return_fns(
    funcs: &[&MirFunction],
    inferred_funcs: &[(
        BTreeMap<MirVal, KirScalar>,
        BTreeMap<String, KirScalar>,
        BTreeMap<MirVal, String>,
        BTreeMap<String, String>,
    )],
    sigs: &BTreeMap<String, FnSig>,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
) -> BTreeSet<String> {
    let mut fresh_fns: BTreeSet<String> = BTreeSet::new();
    let mut per_fn_info: Vec<(
        BTreeMap<MirVal, String>,
        BTreeSet<String>,
        BTreeMap<String, usize>,
        BTreeSet<MirVal>,
        BTreeMap<MirVal, String>,
    )> = Vec::with_capacity(funcs.len());

    for (idx, f) in funcs.iter().enumerate() {
        let (_, _, val_ty_names, _) = &inferred_funcs[idx];
        let mut val_local_origin: BTreeMap<MirVal, String> = BTreeMap::new();
        let mut escaping: BTreeSet<String> = BTreeSet::new();
        let mut alloc_vals: BTreeSet<MirVal> = BTreeSet::new();
        let mut call_callee: BTreeMap<MirVal, String> = BTreeMap::new();
        for bb in &f.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::LoadLocal { dst, name, .. } => {
                        val_local_origin.insert(*dst, name.clone());
                    }
                    MirInst::AllocRecord { dst, .. } => {
                        alloc_vals.insert(*dst);
                    }
                    MirInst::Call { dst, callee, args, .. } => {
                        if matches!(callee.as_str(), "ptr_of" | "mut_ptr_of")
                            && !args.is_empty()
                            && let Some(ln) = val_local_origin.get(&args[0])
                        {
                            escaping.insert(ln.clone());
                        }
                        call_callee.insert(*dst, callee.clone());
                    }
                    MirInst::MethodCall {
                        dst,
                        receiver,
                        method,
                        ..
                    } => {
                        let recv_tn = val_ty_names.get(receiver).map(String::as_str);
                        if let Some(msig) = resolve_method_sig(sigs, recv_tn, method)
                            && let Some((orig, _)) =
                                sigs.iter().find(|(_, s)| s.kir_name == msig.kir_name)
                        {
                            call_callee.insert(*dst, orig.clone());
                        }
                    }
                    _ => {}
                }
            }
        }
        let mut inout_map = BTreeMap::new();
        for &pi in &f.inout_params {
            if let Some((pn, _)) = f.params.get(pi) {
                inout_map.insert(pn.clone(), pi);
            }
        }
        per_fn_info.push((val_local_origin, escaping, inout_map, alloc_vals, call_callee));
    }

    loop {
        let before = fresh_fns.len();
        for (idx, f) in funcs.iter().enumerate() {
            if fresh_fns.contains(&f.name) {
                continue;
            }
            let sig = &sigs[&f.name];
            if sig.ret != KirRet::Scalar(KirScalar::Ptr) {
                continue;
            }
            let (_, _, val_ty_names, local_ty_names) = &inferred_funcs[idx];
            let (val_local_origin, escaping, inout_map, alloc_vals, call_callee) = &per_fn_info[idx];
            let uniq_recs = compute_unique_local_records(
                f,
                sigs,
                val_ty_names,
                local_ty_names,
                val_local_origin,
                escaping,
                inout_map,
                &fresh_fns,
                layouts,
                unboxed_scalar_records,
            );
            let reachable = super::reclaim::compute_reachable_block_ids(f);
            let mut saw_ret = false;
            let mut all_fresh = true;
            for bb in &f.blocks {
                if !reachable.contains(&bb.id) || super::reclaim::block_always_traps(bb) {
                    continue;
                }
                if let MirTerminator::Return(Some(rv)) = &bb.term {
                    saw_ret = true;
                    let is_ok = alloc_vals.contains(rv)
                        || call_callee
                            .get(rv)
                            .is_some_and(|c| fresh_fns.contains(c))
                        || val_local_origin.get(rv).is_some_and(|ln| {
                            uniq_recs.contains(ln) && !inout_map.contains_key(ln)
                        });
                    if !is_ok {
                        all_fresh = false;
                        break;
                    }
                }
            }
            if saw_ret && all_fresh {
                fresh_fns.insert(f.name.clone());
            }
        }
        if fresh_fns.len() == before {
            break;
        }
    }
    fresh_fns
}

