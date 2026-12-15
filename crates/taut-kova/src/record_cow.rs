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
        || tn_opt.is_some_and(|t| {
            matches!(
                strip_type_generics(t).as_str(),
                "Bytes"
                    | "Array"
                    | "Text"
                    | "Mutex"
                    | "Channel"
                    | "AtomicInt"
                    | "Weak"
                    | "RwLock"
                    | "CondVar"
                    | "Arena"
                    | "BytesSlice"
                    | "StringBuf"
            )
        })
}

pub(crate) use super::containers::{
    emit_drop_exclusive_rec_cows, emit_mark_list_extend_shared_if_needed,
    emit_mark_list_records_shared_if_needed, emit_mark_list_records_shared_if_rc_shared,
};

/// Emit `call.void @kova_taut_rc_inc(vreg)` if `vreg` holds a COW container (`List`/`Bytes`/`Text`).
/// Note: `List[BoxedRec]` elements remain `hdr = 3` across read-only shares (`@__kova_drop_list_*`
/// drops them once at `rc == 1`) and are marked shared lazily iff a CoW-cloning mutation sees `rc != 1`.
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
    }
}

/// Increment a heap record or boxed enum's Perceus reference count (`ptr[-8] += 1` iff `> 0`),
/// ignoring static `.rodata` (`0`), immortal (`-4`), and stack `agg_slots` (`-2`) headers.
pub(crate) fn emit_rec_rc_inc(
    body_out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    vreg: &str,
    tn_opt: Option<&str>,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    uses_taut_rt: bool,
) {
    if !uses_taut_rt || !layouts.is_known_heap_record_or_enum(tn_opt, unboxed_scalar_records) {
        return;
    }
    extern_decls.insert(
        "kova_taut_rec_rc_inc".to_string(),
        "extern fn @kova_taut_rec_rc_inc(ptr<as0>) -> () cc(c)".to_string(),
    );
    let _ = writeln!(body_out, "    call.void @kova_taut_rec_rc_inc({})", vreg);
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
        let is_nested_rec = uses_taut_rt
            && !is_cow
            && layouts.is_known_heap_record_or_enum(fty_opt, unboxed_scalar_records);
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
            emit_rec_rc_inc(
                body_out,
                extern_decls,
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
    let cm2 = next_tmp("rcm2");
    let n1 = next_tmp("rn1");
    let nm2 = next_tmp("rnm2");
    let shared = next_tmp("rsh");
    let uniq = next_tmp("runiq");
    let _ = writeln!(body_out, "    {} = const.i64 -8", m8);
    let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", hp, src_ptr, m8);
    let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", rc, hp);
    let _ = writeln!(body_out, "    {} = const.i64 1", c1);
    let _ = writeln!(body_out, "    {} = icmp.ne.i1 {}, {}", n1, rc, c1);
    let _ = writeln!(body_out, "    {} = const.i64 -2", cm2);
    let _ = writeln!(body_out, "    {} = icmp.ne.i1 {}, {}", nm2, rc, cm2);
    let _ = writeln!(body_out, "    {} = and.i1 {}, {}", shared, n1, nm2);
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
    if uses_taut_rt {
        let _ = release_borrow_on_clone;
        extern_decls.insert(
            "kova_taut_rec_rc_dec_shared".to_string(),
            "extern fn @kova_taut_rec_rc_dec_shared(ptr<as0>) -> () cc(c)".to_string(),
        );
        let _ = writeln!(
            body_out,
            "    call.void @kova_taut_rec_rc_dec_shared({})",
            src_ptr
        );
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
                    // Any `inout` writeback callee can reassign the slot to an aliased/shared
                    // record (e.g. `fn replace(inout dst R, src R) { dst = src }`), so never
                    // preserve static uniqueness across an `inout` call!
                    if let Some(ps) = f.call_inout_writebacks.get(dst) {
                        for (_, sn) in ps {
                            disqualified.insert(sn.clone());
                        }
                    }
                    let is_ro_non_esc = sigs
                        .get(callee)
                        .is_some_and(is_non_escaping_readonly_sig);
                    if !is_ro_non_esc {
                        for a in args {
                            disq_val(a, &mut disqualified);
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
                    if let Some(sn) = inout_slot {
                        disqualified.insert(sn.clone());
                    }
                    if let Some(ps) = f.call_inout_writebacks.get(dst) {
                        for (_, sn) in ps {
                            disqualified.insert(sn.clone());
                        }
                    }
                    let recv_tn = val_ty_names.get(receiver).map(String::as_str);
                    let msig = resolve_method_sig(sigs, recv_tn, method);
                    let is_ro_non_esc = msig.is_some_and(is_non_escaping_readonly_sig);
                    if !is_ro_non_esc {
                        disq_val(receiver, &mut disqualified);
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

/// Count every SSA operand use of each `MirVal` across all blocks and terminators of `f`.
fn count_mir_val_uses(f: &MirFunction) -> BTreeMap<MirVal, usize> {
    let mut uses: BTreeMap<MirVal, usize> = BTreeMap::new();
    let mut add = |v: MirVal| *uses.entry(v).or_insert(0) += 1;
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::StoreLocal { val, .. } => add(*val),
                MirInst::FieldLoad { target, .. }
                | MirInst::TupleLoad { target, .. }
                | MirInst::EnumFieldLoad { target, .. }
                | MirInst::EnumTagEq { target, .. } => add(*target),
                MirInst::FieldStore { target, val, .. } => {
                    add(*target);
                    add(*val);
                }
                MirInst::LoadIndex { target, index, .. } => {
                    add(*target);
                    add(*index);
                }
                MirInst::StoreIndex { index, val, .. } => {
                    add(*index);
                    add(*val);
                }
                MirInst::AllocList { elems, .. } | MirInst::AllocTuple { elems, .. } => {
                    for e in elems {
                        add(*e);
                    }
                }
                MirInst::AllocRecord { fields, .. } => {
                    for (_, fv) in fields {
                        add(*fv);
                    }
                }
                MirInst::AllocEnum { fields, .. } => {
                    for fv in fields {
                        add(*fv);
                    }
                }
                MirInst::Call { args, .. } => {
                    for a in args {
                        add(*a);
                    }
                }
                MirInst::MethodCall { receiver, args, .. } => {
                    add(*receiver);
                    for a in args {
                        add(*a);
                    }
                }
                MirInst::BinOp { lhs, rhs, .. } => {
                    add(*lhs);
                    add(*rhs);
                }
                MirInst::UnaryOp { operand, .. } | MirInst::CastInt { operand, .. } => {
                    add(*operand);
                }
                MirInst::MemLoad { ptr, .. } => add(*ptr),
                MirInst::MemStore { ptr, val, .. } => {
                    add(*ptr);
                    add(*val);
                }
                _ => {}
            }
        }
        match &bb.term {
            MirTerminator::Return(Some(v)) => add(*v),
            MirTerminator::Jump { args, .. } => {
                for a in args {
                    add(*a);
                }
            }
            MirTerminator::Branch {
                cond,
                then_args,
                else_args,
                ..
            } => {
                add(*cond);
                for a in then_args {
                    add(*a);
                }
                for a in else_args {
                    add(*a);
                }
            }
            MirTerminator::Return(None) | MirTerminator::Unreachable => {}
        }
    }
    uses
}

/// Identifies leaf `FieldLoad`/`LoadIndex` instructions eligible for Kova zero-CoW unique
/// move-out from BOTH:
/// 1. `MirFunction::inout_move_out_loads` (direct AST -> MIR nested `inout` places), AND
/// 2. `taut-lower`'s lowered RMW temporaries (`StoreLocal { name: "__io_val_*" | "__rmw_val_*" }`),
///    subject to the Same-Block Zero-Hole-Observation Invariant (no intervening reads/escapes of
///    `root_local` between move-out and matching writeback, except disjoint depth-1 fields in
///    multi-arg `__io_val_*` batches such as `swap(vp.left, vp.right)`).
///
/// Populates `mvs_cow.kova_move_out_loads` (`dst -> ordered ancestors above target`) and removes
/// moved-out leaves from `mvs_cow.val_borrowed_extract`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn apply_kova_move_out_loads(
    mvs_cow: &mut super::validate::MvsCowInfo,
    f: &MirFunction,
    val_tys: &BTreeMap<MirVal, KirScalar>,
    val_ty_names: &BTreeMap<MirVal, String>,
    val_local_origin: &BTreeMap<MirVal, String>,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    flat_i32_enabled: &BTreeSet<String>,
    flat_enums: &super::flat_enum::FlatEnumRegistry,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
) {
    if !uses_taut_rt {
        return;
    }
    let anc_supported = |a: &MirVal| -> bool {
        let tn = val_ty_names.get(a).map(String::as_str);
        layouts.is_known_heap_record(tn, unboxed_scalar_records)
            || is_cow_rc_ty(tn, flat_pod_enabled, meta)
    };
    let leaf_supported = |inst: &MirInst, ancs: &[MirVal]| -> Option<MirVal> {
        if !ancs.iter().all(anc_supported) {
            return None;
        }
        match inst {
            MirInst::FieldLoad {
                dst, target, field, ..
            } => {
                let ttn = val_ty_names.get(target).map(String::as_str);
                if !layouts.is_known_heap_record(ttn, unboxed_scalar_records)
                    || val_tys.get(dst).copied() != Some(KirScalar::Ptr)
                {
                    return None;
                }
                let dtn = layouts
                    .field_type_name(ttn, field)
                    .or_else(|| val_ty_names.get(dst).cloned());
                let is_cow = is_cow_rc_ty(dtn.as_deref(), flat_pod_enabled, meta);
                let is_rec = !is_cow
                    && layouts.is_known_heap_record(dtn.as_deref(), unboxed_scalar_records);
                (is_cow || is_rec).then_some(*dst)
            }
            MirInst::LoadIndex { dst, target, .. } => {
                let ttn = val_ty_names.get(target).map(String::as_str);
                let is_boxed_list = is_known_list_ty_name(ttn)
                    && super::analysis::flat_pod_list_words_if_enabled(
                        ttn,
                        flat_pod_enabled,
                        meta,
                    )
                    .is_none()
                    && !flat_enums.is_flat_enum_list(ttn)
                    && flat_scalar_list_if_enabled(ttn, flat_i32_enabled).is_none();
                if !is_boxed_list || val_tys.get(dst).copied() != Some(KirScalar::Ptr) {
                    return None;
                }
                let dtn = val_ty_names
                    .get(dst)
                    .cloned()
                    .or_else(|| ttn.and_then(|t| extract_generic_arg(t, "List", 0)));
                let is_cow = is_cow_rc_ty(dtn.as_deref(), flat_pod_enabled, meta);
                let is_rec = !is_cow
                    && layouts.is_known_heap_record(dtn.as_deref(), unboxed_scalar_records);
                (is_cow || is_rec).then_some(*dst)
            }
            _ => None,
        }
    };

    // Pass A: Explicit `MirFunction::inout_move_out_loads` (direct AST -> MIR).
    if !f.inout_move_out_loads.is_empty() {
        for bb in &f.blocks {
            let load_idx_count = bb
                .insts
                .iter()
                .filter(|inst| {
                    matches!(inst, MirInst::LoadIndex { dst, .. } if f.inout_move_out_loads.contains_key(dst))
                })
                .count();
            let mut field_seen: BTreeSet<(MirVal, String)> = BTreeSet::new();
            let mut field_dup: BTreeSet<(MirVal, String)> = BTreeSet::new();
            for inst in &bb.insts {
                if let MirInst::FieldLoad {
                    dst, target, field, ..
                } = inst
                    && f.inout_move_out_loads.contains_key(dst)
                    && !field_seen.insert((*target, field.clone()))
                {
                    field_dup.insert((*target, field.clone()));
                }
            }
            for inst in &bb.insts {
                let Some(dst) = (match inst {
                    MirInst::FieldLoad {
                        dst, target, field, ..
                    } if f.inout_move_out_loads.contains_key(dst)
                        && !field_dup.contains(&(*target, field.clone())) =>
                    {
                        Some(*dst)
                    }
                    MirInst::LoadIndex { dst, .. }
                        if f.inout_move_out_loads.contains_key(dst) && load_idx_count <= 1 =>
                    {
                        Some(*dst)
                    }
                    _ => None,
                }) else {
                    continue;
                };
                let ancs = &f.inout_move_out_loads[&dst];
                if leaf_supported(inst, ancs).is_some() {
                    mvs_cow.kova_move_out_loads.insert(dst, ancs.clone());
                    mvs_cow.val_borrowed_extract.remove(&dst);
                }
            }
        }
    }

    // Pass B: Lowered-AST RMW temporaries (`__io_val_*` and `__rmw_val_*`).
    let has_rmw_tmp = f.blocks.iter().any(|bb| {
        bb.insts.iter().any(|inst| {
            matches!(inst, MirInst::StoreLocal { name, .. }
                if name.starts_with("__io_val_") || name.starts_with("__rmw_val_"))
        })
    });
    if has_rmw_tmp {
    let val_uses = count_mir_val_uses(f);

    #[derive(Clone)]
    enum LeafKind {
        Field(String),
        Index(MirVal),
    }
    struct Cand {
        leaf_val: MirVal,
        tmp_name: String,
        root_local: String,
        ancestors: Vec<MirVal>,
        leaf_kind: LeafKind,
        i_store: usize,
        i_wb_root: usize,
        i_wb: usize,
    }

    for bb in &f.blocks {
        let mut def_idx: BTreeMap<MirVal, usize> = BTreeMap::new();
        for (ii, inst) in bb.insts.iter().enumerate() {
            let d_opt = match inst {
                MirInst::ConstInt { dst, .. }
                | MirInst::LoadLocal { dst, .. }
                | MirInst::FieldLoad { dst, .. }
                | MirInst::LoadIndex { dst, .. }
                | MirInst::FieldStore { dst, .. } => Some(*dst),
                _ => None,
            };
            if let Some(d) = d_opt {
                def_idx.insert(d, ii);
            }
        }
        let same_idx = |a: MirVal, b: MirVal| -> bool {
            if a == b {
                return true;
            }
            match (
                def_idx.get(&a).map(|&i| &bb.insts[i]),
                def_idx.get(&b).map(|&i| &bb.insts[i]),
            ) {
                (Some(MirInst::ConstInt { val: x, .. }), Some(MirInst::ConstInt { val: y, .. })) => {
                    x == y
                }
                (Some(MirInst::LoadLocal { name: x, .. }), Some(MirInst::LoadLocal { name: y, .. }))
                    if x == y && (x.starts_with("__io_idx_") || x.starts_with("__rmw_idx_")) =>
                {
                    true
                }
                _ => false,
            }
        };

        let mut seen_tmp: BTreeSet<String> = BTreeSet::new();
        let mut cands: Vec<Cand> = Vec::new();

        for (i_store, inst) in bb.insts.iter().enumerate() {
            let MirInst::StoreLocal { name, val } = inst else {
                continue;
            };
            if !(name.starts_with("__io_val_") || name.starts_with("__rmw_val_")) {
                continue;
            }
            if !seen_tmp.insert(name.clone()) {
                continue;
            }
            if mvs_cow.kova_move_out_loads.contains_key(val) || val_uses.get(val) != Some(&1) {
                continue;
            }
            let Some(&i_load) = def_idx.get(val) else {
                continue;
            };
            if i_load >= i_store {
                continue;
            }
            let leaf_inst = &bb.insts[i_load];
            let (target, leaf_kind) = match leaf_inst {
                MirInst::FieldLoad { target, field, .. } => (*target, LeafKind::Field(field.clone())),
                MirInst::LoadIndex { target, index, .. } => (*target, LeafKind::Index(*index)),
                _ => continue,
            };

            // Walk backward from `target` inside `bb` to collect `[root, ..., parent]` -> ancestors.
            let mut rev_chain: Vec<MirVal> = Vec::new();
            let mut cur = target;
            let mut root_local_opt: Option<String> = None;
            let mut hops = 0usize;
            while hops < 16 {
                hops += 1;
                let Some(&ci) = def_idx.get(&cur) else {
                    break;
                };
                if ci >= i_load {
                    break;
                }
                match &bb.insts[ci] {
                    MirInst::LoadLocal { name: ln, .. } => {
                        rev_chain.push(cur);
                        root_local_opt = Some(ln.clone());
                        break;
                    }
                    MirInst::FieldLoad { target: t, .. } | MirInst::LoadIndex { target: t, .. } => {
                        rev_chain.push(cur);
                        cur = *t;
                    }
                    _ => break,
                }
            }
            let Some(root_local) = root_local_opt else {
                continue;
            };
            if root_local == *name {
                continue;
            }
            rev_chain.reverse();
            rev_chain.pop(); // exclude `target` itself (checked directly by FieldLoad/LoadIndex)
            let ancestors = rev_chain;
            if leaf_supported(leaf_inst, &ancestors).is_none() {
                continue;
            }

            // Locate the matching writeback `i_wb > i_store` in `bb` that stores `LoadLocal(name)`
            // back to the same field/index and trace its target chain back to `LoadLocal(root_local)`.
            let mut found_wb: Option<(usize, usize)> = None;
            for (i_wb, winst) in bb.insts.iter().enumerate().skip(i_store + 1) {
                let wb_root_opt = match (&leaf_kind, winst) {
                    (
                        LeafKind::Field(lf),
                        MirInst::FieldStore {
                            target: wb_t,
                            field: wf,
                            val: wb_v,
                            ..
                        },
                    ) if wf == lf => {
                        let v_is_tmp = def_idx.get(wb_v).is_some_and(|&vi| {
                            vi > i_store
                                && vi < i_wb
                                && matches!(&bb.insts[vi], MirInst::LoadLocal { name: ln, .. } if ln == name)
                        });
                        if !v_is_tmp {
                            None
                        } else {
                            // Trace `wb_t` back through `FieldLoad`/`LoadIndex`/`__mir_rmw_*` to `root_local`.
                            let mut c = *wb_t;
                            let mut ridx: Option<usize> = None;
                            let mut whops = 0usize;
                            while whops < 16 {
                                whops += 1;
                                let Some(&ci) = def_idx.get(&c) else {
                                    break;
                                };
                                if ci <= i_store || ci >= i_wb {
                                    break;
                                }
                                match &bb.insts[ci] {
                                    MirInst::LoadLocal { name: ln, .. } if ln == &root_local => {
                                        ridx = Some(ci);
                                        break;
                                    }
                                    MirInst::LoadLocal { name: ln, .. }
                                        if ln.starts_with("__mir_rmw_")
                                            || ln.starts_with("__rmw_val_")
                                            || ln.starts_with("__rmw_cur_") =>
                                    {
                                        // Follow single StoreLocal to `__mir_rmw_*` in `(i_store..ci)`.
                                        let init_v = bb.insts[i_store + 1..ci]
                                            .iter()
                                            .rev()
                                            .find_map(|si| match si {
                                                MirInst::StoreLocal { name: sn, val: sv }
                                                    if sn == ln =>
                                                {
                                                    Some(*sv)
                                                }
                                                _ => None,
                                            });
                                        if let Some(iv) = init_v {
                                            c = iv;
                                        } else {
                                            break;
                                        }
                                    }
                                    MirInst::FieldLoad { target: t, .. }
                                    | MirInst::LoadIndex { target: t, .. } => {
                                        c = *t;
                                    }
                                    _ => break,
                                }
                            }
                            ridx
                        }
                    }
                    (
                        LeafKind::Index(lidx),
                        MirInst::StoreIndex {
                            target: wb_slot,
                            index: widx,
                            val: wb_v,
                            ..
                        },
                    ) if same_idx(*widx, *lidx) => {
                        let v_is_tmp = def_idx.get(wb_v).is_some_and(|&vi| {
                            vi > i_store
                                && vi < i_wb
                                && matches!(&bb.insts[vi], MirInst::LoadLocal { name: ln, .. } if ln == name)
                        });
                        if !v_is_tmp {
                            None
                        } else if wb_slot == &root_local {
                            Some(i_wb)
                        } else if wb_slot.starts_with("__mir_rmw_") {
                            let init_v = bb.insts[i_store + 1..i_wb].iter().rev().find_map(|si| {
                                match si {
                                    MirInst::StoreLocal { name: sn, val: sv } if sn == wb_slot => {
                                        Some(*sv)
                                    }
                                    _ => None,
                                }
                            });
                            if let Some(mut c) = init_v {
                                let mut ridx: Option<usize> = None;
                                let mut whops = 0usize;
                                while whops < 16 {
                                    whops += 1;
                                    let Some(&ci) = def_idx.get(&c) else {
                                        break;
                                    };
                                    if ci <= i_store || ci >= i_wb {
                                        break;
                                    }
                                    match &bb.insts[ci] {
                                        MirInst::LoadLocal { name: ln, .. } if ln == &root_local => {
                                            ridx = Some(ci);
                                            break;
                                        }
                                        MirInst::FieldLoad { target: t, .. }
                                        | MirInst::LoadIndex { target: t, .. } => {
                                            c = *t;
                                        }
                                        _ => break,
                                    }
                                }
                                ridx
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                if let Some(i_wb_root) = wb_root_opt {
                    let has_call_in_wb = bb.insts[i_wb_root..i_wb].iter().any(|si| {
                        matches!(si, MirInst::Call { .. } | MirInst::MethodCall { .. })
                    });
                    if !has_call_in_wb {
                        found_wb = Some((i_wb_root, i_wb));
                    }
                    break;
                }
            }
            let Some((i_wb_root, i_wb)) = found_wb else {
                continue;
            };

            cands.push(Cand {
                leaf_val: *val,
                tmp_name: name.clone(),
                root_local,
                ancestors,
                leaf_kind,
                i_store,
                i_wb_root,
                i_wb,
            });
        }

        // Validate Zero-Hole-Observation Invariant & multi-arg `__io_val_*` disjointness.
        for (ci, c) in cands.iter().enumerate() {
            // Check overlapping `__io_val_*` on the same `root_local`: only disjoint depth-1
            // `FieldLoad`s are allowed to overlap (rejects e.g. `swap(xs[i], xs[j])`).
            let mut overlap_ok = true;
            if c.tmp_name.starts_with("__io_val_") {
                for (cj, o) in cands.iter().enumerate() {
                    if ci == cj
                        || !o.tmp_name.starts_with("__io_val_")
                        || o.root_local != c.root_local
                    {
                        continue;
                    }
                    let overlaps = c.i_store < o.i_wb && o.i_store < c.i_wb;
                    if !overlaps {
                        continue;
                    }
                    match (&c.leaf_kind, &o.leaf_kind) {
                        (LeafKind::Field(f1), LeafKind::Field(f2))
                            if c.ancestors.is_empty() && o.ancestors.is_empty() && f1 != f2 => {}
                        _ => {
                            overlap_ok = false;
                            break;
                        }
                    }
                }
            }
            if !overlap_ok {
                continue;
            }

            let allow_disjoint_field = match &c.leaf_kind {
                LeafKind::Field(lf) if c.ancestors.is_empty() => Some(lf.as_str()),
                _ => None,
            };

            let mut hole_safe = true;
            for k in (c.i_store + 1)..c.i_wb_root {
                match &bb.insts[k] {
                    MirInst::Call { dst, args, .. } => {
                        if f.call_inout_writebacks
                            .get(dst)
                            .is_some_and(|ps| ps.iter().any(|(_, s)| s == &c.root_local))
                            || args.iter().any(|a| {
                                val_local_origin.get(a).map(String::as_str)
                                    == Some(c.root_local.as_str())
                            })
                        {
                            hole_safe = false;
                            break;
                        }
                    }
                    MirInst::MethodCall {
                        dst,
                        receiver,
                        args,
                        inout_slot,
                        inout_field,
                        ..
                    } => {
                        if inout_slot.as_deref() == Some(c.root_local.as_str())
                            || inout_field.as_ref().is_some_and(|(s, _)| s == &c.root_local)
                            || f.call_inout_writebacks
                                .get(dst)
                                .is_some_and(|ps| ps.iter().any(|(_, s)| s == &c.root_local))
                            || val_local_origin.get(receiver).map(String::as_str)
                                == Some(c.root_local.as_str())
                            || args.iter().any(|a| {
                                val_local_origin.get(a).map(String::as_str)
                                    == Some(c.root_local.as_str())
                            })
                        {
                            hole_safe = false;
                            break;
                        }
                    }
                    MirInst::LoadLocal { dst: ld, name: ln, .. } if ln == &c.root_local => {
                        let Some(lf) = allow_disjoint_field else {
                            hole_safe = false;
                            break;
                        };
                        let ok_use = val_uses.get(ld) == Some(&1)
                            && bb.insts[k + 1..c.i_wb_root].iter().any(|ui| match ui {
                                MirInst::FieldLoad { target: t, field: f2, .. }
                                | MirInst::FieldStore { target: t, field: f2, .. } => {
                                    t == ld && f2 != lf
                                }
                                _ => false,
                            });
                        if !ok_use {
                            hole_safe = false;
                            break;
                        }
                    }
                    MirInst::StoreLocal { name: ln, val: sv } if ln == &c.root_local => {
                        let Some(lf) = allow_disjoint_field else {
                            hole_safe = false;
                            break;
                        };
                        let ok_store = def_idx.get(sv).is_some_and(|&si| {
                            si > c.i_store
                                && si < k
                                && matches!(&bb.insts[si], MirInst::FieldStore { field: f2, .. } if f2 != lf)
                        });
                        if !ok_store {
                            hole_safe = false;
                            break;
                        }
                    }
                    MirInst::StoreIndex { target: slot, .. } if slot == &c.root_local => {
                        hole_safe = false;
                        break;
                    }
                    _ => {}
                }
            }
            if hole_safe {
                mvs_cow
                    .kova_move_out_loads
                    .insert(c.leaf_val, c.ancestors.clone());
                mvs_cow.val_borrowed_extract.remove(&c.leaf_val);
            }
        }
    }
    }

    // Any `__mir_rmw_*` slot whose every `StoreLocal` value is already handled by
    // `kova_move_out_loads` already emits its own uniqueness-gated `mo_uniq` (zero parent slot)
    // / `mo_sh` (`kova_taut_rc_inc`) guard on the load. Record it in `rmw_move_out_slots` so
    // `emit_rmw_parent_cow_guard` does NOT emit a second `rc_inc` (permanent +1 Perceus leak!).
    if !mvs_cow.kova_move_out_loads.is_empty() {
        let mut rmw_all_move_out: BTreeMap<String, bool> = BTreeMap::new();
        for bb in &f.blocks {
            for inst in &bb.insts {
                if let MirInst::StoreLocal { name, val } = inst
                    && name.starts_with("__mir_rmw_")
                {
                    let is_mo = mvs_cow.kova_move_out_loads.contains_key(val);
                    rmw_all_move_out
                        .entry(name.clone())
                        .and_modify(|ok| *ok = *ok && is_mo)
                        .or_insert(is_mo);
                }
            }
        }
        for (slot, all_mo) in rmw_all_move_out {
            if all_mo {
                mvs_cow.rmw_move_out_slots.insert(slot.clone());
                mvs_cow.rmw_list_ancestors.remove(&slot);
                mvs_cow.rmw_list_parent_val.remove(&slot);
            }
        }
    }
}

/// Emits a combined `i1` uniqueness predicate across `ancestors` (`(hdr & 1) != 0` for Kova heap
/// records; `@kova_taut_rc_is_unique(a) != 0` for Perceus `TautObj*` containers).
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_ancestors_unique_i1(
    body_out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    next_tmp: &mut impl FnMut(&str) -> String,
    ancestors: &[MirVal],
    val_ty_names: &BTreeMap<MirVal, String>,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
) -> String {
    let mut acc: Option<String> = None;
    for a in ancestors {
        let tn = val_ty_names.get(a).map(String::as_str);
        let cur_u = if layouts.is_known_heap_record(tn, unboxed_scalar_records) {
            let m8 = next_tmp("am8");
            let hp = next_tmp("ahp");
            let h = next_tmp("ah");
            let c1 = next_tmp("ac1");
            let cm2 = next_tmp("acm2");
            let u1 = next_tmp("au1");
            let u2 = next_tmp("au2");
            let u = next_tmp("au");
            let _ = writeln!(body_out, "    {} = const.i64 -8", m8);
            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", hp, reg_name(*a), m8);
            let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", h, hp);
            let _ = writeln!(body_out, "    {} = const.i64 1", c1);
            let _ = writeln!(body_out, "    {} = icmp.eq.i1 {}, {}", u1, h, c1);
            let _ = writeln!(body_out, "    {} = const.i64 -2", cm2);
            let _ = writeln!(body_out, "    {} = icmp.eq.i1 {}, {}", u2, h, cm2);
            let _ = writeln!(body_out, "    {} = or.i1 {}, {}", u, u1, u2);
            u
        } else {
            extern_decls.insert(
                "kova_taut_rc_is_unique".to_string(),
                "extern fn @kova_taut_rc_is_unique(ptr<as0>) -> (i64) cc(c)".to_string(),
            );
            let r = next_tmp("aru");
            let z = next_tmp("arz");
            let u = next_tmp("au");
            let _ = writeln!(
                body_out,
                "    {} = call.i64 @kova_taut_rc_is_unique({})",
                r,
                reg_name(*a)
            );
            let _ = writeln!(body_out, "    {} = const.i64 0", z);
            let _ = writeln!(body_out, "    {} = icmp.ne.i1 {}, {}", u, r, z);
            u
        };
        acc = Some(match acc {
            None => cur_u,
            Some(prev) => {
                let both = next_tmp("auand");
                let _ = writeln!(body_out, "    {} = and.i1 {}, {}", both, prev, cur_u);
                both
            }
        });
    }
    match acc {
        Some(r) => r,
        None => {
            let t = next_tmp("au1");
            let _ = writeln!(body_out, "    {} = const.i1 1", t);
            t
        }
    }
}

/// Emits the shared-parent MVS/RC guard for a `__mir_rmw_*` COW container handle before in-place
/// mutation (`StoreIndex` or `MethodCall`), ensuring shared parent records trigger CoW cloning
/// instead of sharing an `rc == 1` container across old and newly cloned parents (Bug 1 fix!).
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_rmw_parent_cow_guard(
    body_out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    next_tmp: &mut impl FnMut(&str) -> String,
    target_slot: &str,
    cur_p: &str,
    target_tn: Option<&str>,
    mvs_cow: &super::validate::MvsCowInfo,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
) {
    if !uses_taut_rt
        || !target_slot.starts_with("__mir_rmw_")
        || mvs_cow.rmw_move_out_slots.contains(target_slot)
        || !is_cow_rc_ty(target_tn, flat_pod_enabled, meta)
    {
        return;
    }
    if let Some(ancs) = mvs_cow.rmw_list_ancestors.get(target_slot)
        && !ancs.is_empty()
    {
        if ancs.len() == 1 {
            // Note: `StoreIndex`/`push`/`pop`/`clear` lazily increments `List[Rec]`/`List[Enum]`
            // element refcounts iff `list.rc != 1`, so only bump the outer list refcount here.
            let rcfn = "kova_taut_rc_inc_if_rec_shared";
            extern_decls.insert(
                rcfn.to_string(),
                format!("extern fn @{}(ptr<as0>, ptr<as0>) -> () cc(c)", rcfn),
            );
            let _ = writeln!(
                body_out,
                "    call.void @{}({}, {})",
                rcfn,
                reg_name(ancs[0]),
                cur_p
            );
        } else {
            // Multiple enclosing record ancestors (`a.b.list[i] = v`): OR their shared flags so
            // `taut_rc_inc` executes AT MOST ONCE when one or more ancestors are shared!
            let mut any_sh: Option<String> = None;
            for a in ancs {
                let m8 = next_tmp("rm8");
                let hp = next_tmp("rhp");
                let h = next_tmp("rh");
                let c1 = next_tmp("rc1");
                let cm2 = next_tmp("rcm2");
                let n1 = next_tmp("rn1");
                let nm2 = next_tmp("rnm2");
                let sh = next_tmp("rsh");
                let _ = writeln!(body_out, "    {} = const.i64 -8", m8);
                let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", hp, reg_name(*a), m8);
                let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", h, hp);
                let _ = writeln!(body_out, "    {} = const.i64 1", c1);
                let _ = writeln!(body_out, "    {} = icmp.ne.i1 {}, {}", n1, h, c1);
                let _ = writeln!(body_out, "    {} = const.i64 -2", cm2);
                let _ = writeln!(body_out, "    {} = icmp.ne.i1 {}, {}", nm2, h, cm2);
                let _ = writeln!(body_out, "    {} = and.i1 {}, {}", sh, n1, nm2);
                any_sh = Some(match any_sh {
                    None => sh,
                    Some(prev) => {
                        let o = next_tmp("rshor");
                        let _ = writeln!(body_out, "    {} = or.i1 {}, {}", o, prev, sh);
                        o
                    }
                });
            }
            let flag_i64 = next_tmp("rshf");
            let lr_i64 = next_tmp("rshlr");
            let _ = writeln!(body_out, "    {} = zext.i64 {}", flag_i64, any_sh.unwrap());
            let _ = writeln!(body_out, "    {} = const.i64 0", lr_i64);
            extern_decls.insert(
                "kova_taut_rc_inc_if_any_rec_shared".to_string(),
                "extern fn @kova_taut_rc_inc_if_any_rec_shared(i64, ptr<as0>, i64) -> () cc(c)"
                    .to_string(),
            );
            let _ = writeln!(
                body_out,
                "    call.void @kova_taut_rc_inc_if_any_rec_shared({}, {}, {})",
                flag_i64, cur_p, lr_i64
            );
        }
    } else {
        // Fail closed when `__mir_rmw_*` came from `LoadIndex` (2D list `xs[i][j] = v`) or
        // cross-block stores without a known single parent record.
        emit_cow_rc_inc(body_out, extern_decls, cur_p, target_tn, flat_pod_enabled, meta);
    }
}

/// Computes exact per-`MirVal` syntactic use counts across all instructions and terminators.
pub(crate) fn compute_val_use_counts(f: &MirFunction) -> BTreeMap<MirVal, usize> {
    let mut counts: BTreeMap<MirVal, usize> = BTreeMap::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            super::ssa_opt::visit_inst_uses(inst, |v| {
                *counts.entry(v).or_insert(0) += 1;
            });
        }
        super::ssa_opt::visit_term_uses(&bb.term, |v| {
            *counts.entry(v).or_insert(0) += 1;
        });
    }
    counts
}

/// Identifies fresh single-use temporary `MirVal`s that are NEVER stored into a local slot and
/// can be safely reclaimed immediately after a read-only call or flat-POD value-copy push:
/// - `fresh_temp_recs`: `AllocRecord` (not stack-slotted) or `Call`/`MethodCall` returning a
///   boxed heap record (whose runtime `ptr[-8] & 3 == 1` guard fails closed if ever shared).
/// - `fresh_temp_lists`: `AllocList` (not stack-array) guaranteed to hold `rc == 1`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_fresh_temp_vals(
    f: &MirFunction,
    val_ty_names: &BTreeMap<MirVal, String>,
    val_local_origin: &BTreeMap<MirVal, String>,
    val_use_counts: &BTreeMap<MirVal, usize>,
    val_live_local_copy: &BTreeSet<MirVal>,
    mvs_cow: &crate::validate::MvsCowInfo,
    borrowed_flat_loads: &BTreeSet<MirVal>,
    flat_pod_boxed_loads: &BTreeSet<MirVal>,
    inline_pod_fields: &BTreeMap<MirVal, Vec<MirVal>>,
    agg_slots: &BTreeMap<MirVal, String>,
    stack_arrays: &super::containers::StackArrayPlan,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    uses_taut_rt: bool,
) -> (BTreeSet<MirVal>, BTreeSet<MirVal>, BTreeSet<MirVal>) {
    let mut recs = BTreeSet::new();
    let mut lists = BTreeSet::new();
    let mut enums = BTreeSet::new();
    if !uses_taut_rt {
        return (recs, lists, enums);
    }
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::AllocRecord { dst, .. }
                | MirInst::Call { dst, .. }
                | MirInst::MethodCall { dst, .. }
                | MirInst::LoadIndex { dst, .. } => {
                    let is_flat_box = matches!(inst, MirInst::LoadIndex { .. });
                    if (!is_flat_box || flat_pod_boxed_loads.contains(dst))
                        && val_use_counts.get(dst).copied().unwrap_or(0) == 1
                        && !val_local_origin.contains_key(dst)
                        && !val_live_local_copy.contains(dst)
                        && (is_flat_box || !mvs_cow.val_borrowed_extract.contains(dst))
                        && !borrowed_flat_loads.contains(dst)
                        && !inline_pod_fields.contains_key(dst)
                        && !agg_slots.contains_key(dst)
                    {
                        let tn = val_ty_names.get(dst).map(String::as_str);
                        if layouts.is_known_heap_record(tn, unboxed_scalar_records) {
                            recs.insert(*dst);
                        }
                    }
                }
                MirInst::AllocEnum { dst, fields, .. } if !fields.is_empty() => {
                    if val_use_counts.get(dst).copied().unwrap_or(0) == 1
                        && !val_local_origin.contains_key(dst)
                        && !val_live_local_copy.contains(dst)
                        && !mvs_cow.val_borrowed_extract.contains(dst)
                        && !agg_slots.contains_key(dst)
                    {
                        enums.insert(*dst);
                    }
                }
                MirInst::AllocList { dst, .. } => {
                    if val_use_counts.get(dst).copied().unwrap_or(0) == 1
                        && !val_local_origin.contains_key(dst)
                        && !val_live_local_copy.contains(dst)
                        && !mvs_cow.val_borrowed_extract.contains(dst)
                        && !stack_arrays.init_allocs.contains_key(dst)
                    {
                        lists.insert(*dst);
                    }
                }
                _ => {}
            }
        }
    }
    (recs, lists, enums)
}

/// Identifies unused (`!used_vals.contains(param.val)`) pointer `BlockParam`s (such as the
/// discarded `?` unwrap merge value in `discard pop_expect(...)?`) whose EVERY incoming edge
/// transfers exclusive ownership (`dead_move_zero_sites` or `fresh_temp_recs`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_unused_owned_block_params(
    f: &MirFunction,
    val_tys: &BTreeMap<MirVal, KirScalar>,
    val_ty_names: &BTreeMap<MirVal, String>,
    val_live_local_copy: &BTreeSet<MirVal>,
    mvs_cow: &crate::validate::MvsCowInfo,
    perceus_plan: &taut_mir::perceus::MirPerceusPlan,
    fresh_temp_recs: &BTreeSet<MirVal>,
    record_drop_graph: &super::drop_ir::RecordDropGraph,
    flat_pod_enabled: &BTreeSet<String>,
    uses_taut_rt: bool,
) -> BTreeMap<taut_mir::BlockId, Vec<(MirVal, String)>> {
    let mut res: BTreeMap<taut_mir::BlockId, Vec<(MirVal, String)>> = BTreeMap::new();
    if !uses_taut_rt || f.blocks.len() <= 1 {
        return res;
    }
    let mut incoming: BTreeMap<(taut_mir::BlockId, usize), Vec<MirVal>> = BTreeMap::new();
    for bb in &f.blocks {
        match &bb.term {
            taut_mir::MirTerminator::Jump { target, args } => {
                for (pi, a) in args.iter().enumerate() {
                    incoming.entry((*target, pi)).or_default().push(*a);
                }
            }
            taut_mir::MirTerminator::Branch {
                then_bb,
                then_args,
                else_bb,
                else_args,
                ..
            } => {
                for (pi, a) in then_args.iter().enumerate() {
                    incoming.entry((*then_bb, pi)).or_default().push(*a);
                }
                for (pi, a) in else_args.iter().enumerate() {
                    incoming.entry((*else_bb, pi)).or_default().push(*a);
                }
            }
            _ => {}
        }
    }
    for bb in f.blocks.iter().skip(1) {
        for (pi, p) in bb.params.iter().enumerate() {
            if mvs_cow.used_vals.contains(&p.val)
                || val_tys.get(&p.val).copied() != Some(KirScalar::Ptr)
            {
                continue;
            }
            let Some(args) = incoming.get(&(bb.id, pi)) else {
                continue;
            };
            if args.is_empty() {
                continue;
            }
            let all_moved_owned = args.iter().all(|a| {
                !val_live_local_copy.contains(a)
                    && !mvs_cow.val_borrowed_extract.contains(a)
                    && (perceus_plan.dead_move_zero_sites.contains(a)
                        || fresh_temp_recs.contains(a))
            });
            if !all_moved_owned {
                continue;
            }
            let tn = val_ty_names.get(&p.val).map(String::as_str);
            let drop_key = if let Some(ek) = record_drop_graph.list_elem_rec_key(tn, flat_pod_enabled) {
                Some(super::drop_ir::RecordDropGraph::list_drop_root_key(&ek))
            } else if let Some(ck) = record_drop_graph.chan_elem_drop_key(tn, flat_pod_enabled) {
                Some(super::drop_ir::RecordDropGraph::chan_drop_root_key(&ck))
            } else if let Some(desc) = record_drop_graph.descriptor_for(tn) {
                Some(desc.canonical_name.clone())
            } else if record_drop_graph.is_flat_shell_record(tn) {
                Some(super::drop_ir::FLAT_SHELL_DROP_KEY.to_string())
            } else {
                None
            };
            if let Some(dk) = drop_key {
                res.entry(bb.id).or_default().push((p.val, dk));
            }
        }
    }
    res
}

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

