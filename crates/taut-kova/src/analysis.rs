//! Static Purity, Flat-POD Soundness, Mutation & Escape Analyses for Kova KIR Lowering.
//!
//! All analyses in this module are strictly fail-closed: any unrecognized instruction,
//! generic container boundary, or aliasing edge conservatively falls back to safe boxed
//! heap representations and unflagged calls.

use super::prep::KovaProgramMeta;
use super::types::*;
pub(crate) use super::analysis_emit::*;
pub(crate) use super::validate::{
    MvsCowInfo, compute_live_local_copies, compute_mvs_cow_info, emit_cow_rc_inc,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use taut_mir::{BlockId, MirFunction, MirInst, MirTerminator, MirVal};

/// Compute `FnSig::is_pure_readonly` via a fail-closed fixpoint over reachable MIR functions.
///
/// A function is marked `is_pure_readonly` iff:
/// 1. It is verified `pure fn` in AST metadata (`meta.pure_fns`) and has no `inout` params, AND
/// 2. Either all of its parameters are non-pointer scalars (so it cannot mutate any caller memory),
///    OR it contains zero heap/memory writes and invokes only `is_pure_readonly` functions or
///    read-only intrinsics.
pub(crate) fn compute_pure_readonly_sigs(
    funcs: &[&MirFunction],
    sigs: &mut BTreeMap<String, FnSig>,
    meta: Option<&KovaProgramMeta>,
) {
    let Some(m) = meta else {
        return;
    };
    for f in funcs {
        if let Some(sig) = sigs.get_mut(&f.name) {
            if m.pure_fns.contains(&f.name) && sig.inout_indices.is_empty() {
                sig.is_pure_readonly = true;
            }
        }
    }

    let mut changed = true;
    while changed {
        changed = false;
        for f in funcs {
            let Some(sig) = sigs.get(&f.name) else {
                continue;
            };
            if !sig.is_pure_readonly {
                continue;
            }
            // Pure functions taking only value scalars (`Int`/`Bool`/`Float`) can never mutate
            // caller-observable memory (even if they allocate fresh return values).
            if sig.params.iter().all(|p| *p != KirScalar::Ptr) {
                continue;
            }
            let mut safe = true;
            'check_fn: for bb in &f.blocks {
                for inst in &bb.insts {
                    match inst {
                        MirInst::StoreIndex { .. }
                        | MirInst::FieldStore { .. }
                        | MirInst::MemStore { .. } => {
                            safe = false;
                            break 'check_fn;
                        }
                        MirInst::MethodCall { inout_slot: Some(_), .. } => {
                            safe = false;
                            break 'check_fn;
                        }
                        MirInst::Call { callee, .. } => {
                            if let Some(csig) = sigs.get(callee) {
                                if !csig.is_pure_readonly {
                                    safe = false;
                                    break 'check_fn;
                                }
                            } else if !is_readonly_builtin_name(callee) {
                                safe = false;
                                break 'check_fn;
                            }
                        }
                        MirInst::MethodCall { method, .. } => {
                            if !is_readonly_method_name(method) {
                                safe = false;
                                break 'check_fn;
                            }
                        }
                        _ => {}
                    }
                }
            }
            if !safe {
                if let Some(sig_mut) = sigs.get_mut(&f.name) {
                    sig_mut.is_pure_readonly = false;
                    changed = true;
                }
            }
        }
    }
}

/// Returns `Some(nwords)` when `list_ty_name` is `List[PodRec]` and `PodRec` passed the
/// module-wide fail-closed flat-POD eligibility check.
pub(crate) fn flat_pod_list_words_if_enabled(
    list_ty_name: Option<&str>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
) -> Option<usize> {
    let tn = list_ty_name?;
    let elem = extract_generic_arg(tn, "List", 0)?;
    let short = strip_type_generics(&elem);
    if !flat_pod_enabled.contains(&elem) && !flat_pod_enabled.contains(&short) {
        return None;
    }
    flat_pod_list_words(Some(tn), meta)
}

pub(crate) fn flat_rec_key_of_list_ty(tn: &str, enabled: &BTreeSet<String>) -> Option<String> {
    let elem = extract_generic_arg(tn, "List", 0)?;
    if enabled.contains(&elem) {
        return Some(elem);
    }
    let short = strip_type_generics(&elem);
    if enabled.contains(&short) {
        return Some(short);
    }
    None
}

/// Module-wide fail-closed analysis deciding which all-scalar POD records `R` can safely store
/// `List[R]` in contiguous unboxed `TAG_LIST_FLAT_POD` (`tag = 21`) memory.
pub(crate) fn compute_flat_pod_enabled(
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
    let mut enabled: BTreeSet<String> = BTreeSet::new();
    if !uses_taut_rt {
        return enabled;
    }
    let Some(m) = meta else {
        return enabled;
    };
    if m.flat_pod_records.is_empty() {
        return enabled;
    }

    // Seed only records actually appearing in some `List[R]` type in the reachable module.
    let all_pod: BTreeSet<String> = m.flat_pod_records.keys().cloned().collect();
    for (_, _, val_ty_names, local_ty_names) in inferred_funcs {
        for tn in val_ty_names.values().chain(local_ty_names.values()) {
            if let Some(rec) = flat_rec_key_of_list_ty(tn, &all_pod) {
                enabled.insert(rec);
            }
        }
    }
    if enabled.is_empty() {
        return enabled;
    }

    let list_of_flat_rec = |tn: &str, en: &BTreeSet<String>| -> Option<String> {
        extract_generic_arg(tn, "List", 0).and_then(|inner| flat_rec_key_of_list_ty(&inner, en))
    };
    let enum_slot_flat_rec = |enum_tn: &str, variant: &str, fi: usize, en: &BTreeSet<String>| -> Option<String> {
        let base = strip_type_generics(enum_tn);
        let slot_ty = if base == "Option" && variant == "Some" && fi == 0 {
            extract_generic_arg(enum_tn, "Option", 0)
        } else if base == "Result" && variant == "Ok" && fi == 0 {
            extract_generic_arg(enum_tn, "Result", 0)
        } else if base == "Result" && variant == "Err" && fi == 0 {
            extract_generic_arg(enum_tn, "Result", 1)
        } else {
            m.enum_variant_fields
                .get(&(base, variant.to_string()))
                .and_then(|fs| fs.get(fi))
                .cloned()
        };
        slot_ty.and_then(|t| flat_rec_key_of_list_ty(&t, en))
    };
    let mut changed = true;
    while changed && !enabled.is_empty() {
        changed = false;
        let mut to_remove: Vec<String> = Vec::new();
        for (fi, f) in funcs.iter().enumerate() {
            let (val_tys, _, val_ty_names, local_ty_names) = &inferred_funcs[fi];
            let val_flat_rec = |v: &MirVal, en: &BTreeSet<String>| -> Option<String> {
                val_ty_names
                    .get(v)
                    .and_then(|tn| flat_rec_key_of_list_ty(tn, en))
            };
            let val_list_of_flat_rec = |v: &MirVal, en: &BTreeSet<String>| -> Option<String> {
                val_ty_names
                    .get(v)
                    .and_then(|tn| list_of_flat_rec(tn, en))
            };
            for bb in &f.blocks {
                for inst in &bb.insts {
                    match inst {
                        MirInst::AllocList { dst, elems } => {
                            let dst_nested = val_list_of_flat_rec(dst, &enabled);
                            for ev in elems {
                                if let Some(r) = val_flat_rec(ev, &enabled)
                                    && dst_nested.as_deref() != Some(r.as_str())
                                {
                                    to_remove.push(r);
                                }
                            }
                            if let Some(r) = val_flat_rec(dst, &enabled) {
                                for ev in elems {
                                    if val_tys.get(ev).copied() != Some(KirScalar::Ptr) {
                                        to_remove.push(r.clone());
                                    }
                                }
                            }
                        }
                        MirInst::StoreLocal { name, val } => {
                            if let Some(lr) = local_ty_names
                                .get(name)
                                .and_then(|tn| flat_rec_key_of_list_ty(tn, &enabled))
                            {
                                if val_flat_rec(val, &enabled).as_deref() != Some(lr.as_str()) {
                                    to_remove.push(lr);
                                }
                            } else if let Some(vr) = val_flat_rec(val, &enabled) {
                                to_remove.push(vr);
                            }
                        }
                        MirInst::LoadIndex { dst, target, .. } => {
                            if let Some(r) = val_flat_rec(target, &enabled) {
                                if val_tys.get(dst).copied() != Some(KirScalar::Ptr) {
                                    to_remove.push(r);
                                }
                            } else if let Some(r) = val_list_of_flat_rec(target, &enabled)
                                && val_flat_rec(dst, &enabled).as_deref() != Some(r.as_str())
                            {
                                to_remove.push(r);
                            }
                        }
                        MirInst::StoreIndex { target, val, .. } => {
                            if let Some(r) = local_ty_names
                                .get(target)
                                .and_then(|tn| flat_rec_key_of_list_ty(tn, &enabled))
                            {
                                if val_tys.get(val).copied() != Some(KirScalar::Ptr) {
                                    to_remove.push(r);
                                }
                            } else if let Some(r) = local_ty_names
                                .get(target)
                                .and_then(|tn| list_of_flat_rec(tn, &enabled))
                                && val_flat_rec(val, &enabled).as_deref() != Some(r.as_str())
                            {
                                to_remove.push(r);
                            } else if let Some(r) = val_flat_rec(val, &enabled)
                                && local_ty_names
                                    .get(target)
                                    .and_then(|tn| list_of_flat_rec(tn, &enabled))
                                    .as_deref()
                                    != Some(r.as_str())
                            {
                                to_remove.push(r);
                            }
                        }
                        MirInst::AllocTuple { elems, .. } => {
                            for ev in elems {
                                if let Some(r) = val_flat_rec(ev, &enabled) {
                                    to_remove.push(r);
                                }
                            }
                        }
                        MirInst::AllocRecord { record, fields, .. } => {
                            for (fname, fv) in fields {
                                let exp = super::reclaim::flat_pod_record_field_key(m, record, fname, &enabled);
                                let got = val_flat_rec(fv, &enabled);
                                if exp != got {
                                    if let Some(r) = exp { to_remove.push(r); }
                                    if let Some(r) = got { to_remove.push(r); }
                                }
                            }
                        }
                        MirInst::AllocEnum { dst, variant, fields, .. } => {
                            let dst_tn = val_ty_names.get(dst).map(String::as_str);
                            for (fi, fv) in fields.iter().enumerate() {
                                let exp = dst_tn.and_then(|tn| enum_slot_flat_rec(tn, variant, fi, &enabled));
                                let got = val_flat_rec(fv, &enabled);
                                if exp != got {
                                    if let Some(r) = exp { to_remove.push(r); }
                                    if let Some(r) = got { to_remove.push(r); }
                                }
                            }
                        }
                        MirInst::EnumFieldLoad { dst, target, index, .. } => {
                            if let Some(ttn) = val_ty_names.get(target) {
                                let base = strip_type_generics(ttn);
                                if base == "Option" && *index == 0 {
                                    if let Some(r) = extract_generic_arg(ttn, "Option", 0)
                                        .and_then(|t| flat_rec_key_of_list_ty(&t, &enabled))
                                        && val_flat_rec(dst, &enabled).as_deref() != Some(r.as_str())
                                    {
                                        to_remove.push(r);
                                    }
                                } else if base == "Result" && *index == 0 {
                                    let ok_r = extract_generic_arg(ttn, "Result", 0)
                                        .and_then(|t| flat_rec_key_of_list_ty(&t, &enabled));
                                    let err_r = extract_generic_arg(ttn, "Result", 1)
                                        .and_then(|t| flat_rec_key_of_list_ty(&t, &enabled));
                                    if ok_r.is_some() || err_r.is_some() {
                                        let dtn = val_ty_names.get(dst).map(String::as_str);
                                        if dtn.is_none() || dtn.is_some_and(|t| strip_type_generics(t) == "List") {
                                            let got = val_flat_rec(dst, &enabled);
                                            if got != ok_r && got != err_r {
                                                if let Some(r) = ok_r { to_remove.push(r); }
                                                if let Some(r) = err_r { to_remove.push(r); }
                                            }
                                        }
                                    }
                                } else {
                                    for ((eb, _), fs) in &m.enum_variant_fields {
                                        if eb == &base
                                            && let Some(ft) = fs.get(*index)
                                            && let Some(r) = flat_rec_key_of_list_ty(ft, &enabled)
                                            && val_flat_rec(dst, &enabled).as_deref() != Some(r.as_str())
                                        {
                                            to_remove.push(r);
                                        }
                                    }
                                }
                            }
                        }
                        MirInst::FieldStore { target, field, val, .. } => {
                            let exp = val_ty_names
                                .get(target)
                                .and_then(|tn| super::reclaim::flat_pod_record_field_key(m, tn, field, &enabled));
                            let got = val_flat_rec(val, &enabled);
                            if exp != got {
                                if let Some(r) = exp { to_remove.push(r); }
                                if let Some(r) = got { to_remove.push(r); }
                            }
                        }
                        MirInst::FieldLoad { dst, target, field, .. } => {
                            if let Some(r) = val_ty_names
                                .get(target)
                                .and_then(|tn| super::reclaim::flat_pod_record_field_key(m, tn, field, &enabled))
                                && val_flat_rec(dst, &enabled).as_deref() != Some(r.as_str())
                            {
                                to_remove.push(r);
                            }
                        }
                        MirInst::MemStore { val, .. } => {
                            if let Some(r) = val_flat_rec(val, &enabled) {
                                to_remove.push(r);
                            }
                        }
                        MirInst::BinOp { lhs, rhs, .. } => {
                            if let Some(r) = val_flat_rec(lhs, &enabled) {
                                to_remove.push(r);
                            }
                            if let Some(r) = val_flat_rec(rhs, &enabled) {
                                to_remove.push(r);
                            }
                        }
                        MirInst::Call { dst, callee, args, .. } => {
                            let is_builtin_ok =
                                matches!(callee.as_str(), "len" | "is_empty" | "list_pop_shrink" | "list_clear") && args.len() == 1
                                    || (callee == "push" && args.len() == 2);
                            if is_builtin_ok {
                                if callee == "push" {
                                    if let Some(r) = val_flat_rec(&args[0], &enabled) {
                                        if val_tys.get(&args[1]).copied() != Some(KirScalar::Ptr) {
                                            to_remove.push(r);
                                        }
                                    }
                                    if let Some(r) = val_flat_rec(&args[1], &enabled)
                                        && val_list_of_flat_rec(&args[0], &enabled).as_deref()
                                            != Some(r.as_str())
                                    {
                                        to_remove.push(r);
                                    }
                                }
                            } else if let Some(csig) = sigs.get(callee) {
                                for (ai, a) in args.iter().enumerate() {
                                    if let Some(r) = val_flat_rec(a, &enabled) {
                                        let p_ok = csig
                                            .param_ty_names
                                            .get(ai)
                                            .and_then(|ptn| flat_rec_key_of_list_ty(ptn, &enabled))
                                            .as_deref()
                                            == Some(r.as_str());
                                        if !p_ok {
                                            to_remove.push(r);
                                        }
                                    }
                                }
                                if let Some(r) = val_flat_rec(dst, &enabled) {
                                    let ret_ok = flat_rec_key_of_list_ty(&csig.ret_ty_name, &enabled)
                                        .as_deref()
                                        == Some(r.as_str());
                                    if !ret_ok {
                                        to_remove.push(r);
                                    }
                                }
                            } else {
                                // `List.filled`, `__mir_slice`, `extern "C"`, closures, etc.: fail closed!
                                for a in args {
                                    if let Some(r) = val_flat_rec(a, &enabled) {
                                        to_remove.push(r);
                                    }
                                }
                                if let Some(r) = val_flat_rec(dst, &enabled) {
                                    to_remove.push(r);
                                }
                            }
                        }
                        MirInst::MethodCall {
                            dst,
                            receiver,
                            method,
                            args,
                            ..
                        } => {
                            let recv_r = val_flat_rec(receiver, &enabled);
                            if let Some(r) = &recv_r {
                                let ok = matches!(method.as_str(), "len" | "is_empty" | "clear")
                                    || (method == "push"
                                        && args.len() == 1
                                        && val_tys.get(&args[0]).copied() == Some(KirScalar::Ptr));
                                if !ok {
                                    to_remove.push(r.clone());
                                }
                            }
                            for (ai, a) in args.iter().enumerate() {
                                if let Some(r) = val_flat_rec(a, &enabled) {
                                    let ok_nested_push = method == "push"
                                        && ai == 0
                                        && val_list_of_flat_rec(receiver, &enabled).as_deref()
                                            == Some(r.as_str());
                                    if !ok_nested_push {
                                        to_remove.push(r);
                                    }
                                }
                            }
                            if recv_r.is_none() {
                                if let Some(r) = val_flat_rec(dst, &enabled) {
                                    to_remove.push(r);
                                }
                            }
                        }
                        _ => {}
                    }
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

/// True iff `MirInst::Call` to `callee` is guaranteed to emit either no call (inline/rodata)
/// or a `call.readonly.*` instruction in KIR (never a mutable call arg in `validate.rs` / Kova 6c).
fn is_guaranteed_kir_readonly_call(callee: &str, sigs: &BTreeMap<String, FnSig>) -> bool {
    matches!(
        callee,
        "len"
            | "is_empty"
            | "byte_at"
            | "simd_bytes_cmpeq_mask16"
            | "ctz"
            | "clz"
            | "popcnt"
            | "bswap16"
            | "bswap32"
            | "bswap64"
            | "rotl64"
            | "rotr64"
            | "wrapping_add"
            | "wrapping_sub"
            | "wrapping_mul"
            | "saturating_add"
            | "saturating_sub"
            | "saturating_mul"
    ) || taut_mir::parse_rodata_load_callee(callee).is_some()
        || sigs
            .get(callee)
            .is_some_and(|s| {
                s.is_pure_readonly
                    && !matches!(s.ret, KirRet::Void | KirRet::Scalar(KirScalar::Ptr))
            })
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum PtrAliasNode {
    Val(MirVal),
    Local(String),
}

/// Builds an undirected alias graph connecting SSA values and locals that may share the same
/// underlying KIR base pointer (`LoadLocal`, `StoreLocal`, `Copy`, `__ptr_add`, and block params).
fn build_ptr_alias_graph(f: &MirFunction) -> BTreeMap<PtrAliasNode, Vec<PtrAliasNode>> {
    let mut adj: BTreeMap<PtrAliasNode, Vec<PtrAliasNode>> = BTreeMap::new();
    let mut link = |a: PtrAliasNode, b: PtrAliasNode| {
        adj.entry(a.clone()).or_default().push(b.clone());
        adj.entry(b).or_default().push(a);
    };
    let blk_by_id: BTreeMap<taut_mir::BlockId, &taut_mir::BasicBlock> =
        f.blocks.iter().map(|b| (b.id, b)).collect();
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::LoadLocal { dst, name, .. } => {
                    link(PtrAliasNode::Val(*dst), PtrAliasNode::Local(name.clone()));
                }
                MirInst::StoreLocal { name, val } => {
                    link(PtrAliasNode::Val(*val), PtrAliasNode::Local(name.clone()));
                }
                MirInst::UnaryOp {
                    dst, op, operand, ..
                } if op == "Copy" => {
                    link(PtrAliasNode::Val(*dst), PtrAliasNode::Val(*operand));
                }
                MirInst::Call {
                    dst, callee, args, ..
                } if matches!(callee.as_str(), "__ptr_add" | "ptr_add" | "__mir_ptr_add")
                    && !args.is_empty() =>
                {
                    link(PtrAliasNode::Val(*dst), PtrAliasNode::Val(args[0]));
                }
                _ => {}
            }
        }
        let mut link_edge = |tgt: taut_mir::BlockId, args: &[MirVal]| {
            if let Some(tbb) = blk_by_id.get(&tgt) {
                for (bp, arg) in tbb.params.iter().zip(args.iter()) {
                    link(PtrAliasNode::Val(bp.val), PtrAliasNode::Val(*arg));
                }
            }
        };
        match &bb.term {
            MirTerminator::Jump { target, args } => link_edge(*target, args),
            MirTerminator::Branch {
                then_bb,
                then_args,
                else_bb,
                else_args,
                ..
            } => {
                link_edge(*then_bb, then_args);
                link_edge(*else_bb, else_args);
            }
            _ => {}
        }
    }
    adj
}

fn flood_ptr_aliases(
    adj: &BTreeMap<PtrAliasNode, Vec<PtrAliasNode>>,
    seeds: BTreeSet<PtrAliasNode>,
) -> BTreeSet<PtrAliasNode> {
    let mut visited = seeds;
    let mut work: Vec<PtrAliasNode> = visited.iter().cloned().collect();
    while let Some(cur) = work.pop() {
        if let Some(nbrs) = adj.get(&cur) {
            for nb in nbrs {
                if visited.insert(nb.clone()) {
                    work.push(nb.clone());
                }
            }
        }
    }
    visited
}

/// Fail-closed set of SSA `MirVal`s that MUST NOT be dereferenced with `load.invariant.*` (`DEF-135`).
///
/// Matches both `validate.rs` Check 2 and Kova's Class 6c `load.invariant` verifier: any value
/// (or any `LoadLocal`/`StoreLocal`/`Copy`/block-param alias of it) that backs a stack-promoted
/// aggregate slot, is written via store/field-store/index-store, or is passed to any non-`readonly`
/// call/method-call/flat-enum helper is marked non-invariant.
pub(crate) fn collect_non_invariant_ptr_vals(
    f: &MirFunction,
    sigs: &BTreeMap<String, FnSig>,
    agg_slots: &BTreeMap<MirVal, String>,
    flat_load_slots: &BTreeMap<MirVal, (String, usize)>,
    escaping_locals: &BTreeSet<String>,
    stack_array_locals: &BTreeSet<String>,
) -> BTreeSet<MirVal> {
    let mut seeds: BTreeSet<PtrAliasNode> = BTreeSet::new();
    for &v in agg_slots.keys() {
        seeds.insert(PtrAliasNode::Val(v));
    }
    for &v in flat_load_slots.keys() {
        seeds.insert(PtrAliasNode::Val(v));
    }
    for ln in escaping_locals {
        seeds.insert(PtrAliasNode::Local(ln.clone()));
    }
    for ln in stack_array_locals {
        seeds.insert(PtrAliasNode::Local(ln.clone()));
    }
    for &pi in &f.inout_params {
        if let Some((pname, _)) = f.params.get(pi) {
            seeds.insert(PtrAliasNode::Local(pname.clone()));
        }
    }
    for pairs in f.call_inout_writebacks.values() {
        for (_, ln) in pairs {
            seeds.insert(PtrAliasNode::Local(ln.clone()));
        }
    }

    let entry_id = f.blocks.first().map(|b| b.id);
    let entry_targeted = entry_id.is_some_and(|eid| {
        f.blocks.iter().any(|b| match &b.term {
            MirTerminator::Jump { target, .. } => *target == eid,
            MirTerminator::Branch {
                then_bb, else_bb, ..
            } => *then_bb == eid || *else_bb == eid,
            _ => false,
        })
    });
    let mut store_counts: BTreeMap<String, usize> = BTreeMap::new();
    for bb in &f.blocks {
        let is_one_shot_entry = Some(bb.id) == entry_id && !entry_targeted;
        for inst in &bb.insts {
            match inst {
                MirInst::StoreLocal { name, .. } => {
                    let c = store_counts.entry(name.clone()).or_insert(0);
                    *c += 1;
                    if *c >= 2 || !is_one_shot_entry {
                        seeds.insert(PtrAliasNode::Local(name.clone()));
                    }
                }
                MirInst::FieldStore { target, .. } => {
                    seeds.insert(PtrAliasNode::Val(*target));
                }
                MirInst::MemStore { ptr, .. } => {
                    seeds.insert(PtrAliasNode::Val(*ptr));
                }
                MirInst::AddrOfLocal { dst, name, .. } => {
                    seeds.insert(PtrAliasNode::Val(*dst));
                    seeds.insert(PtrAliasNode::Local(name.clone()));
                }
                MirInst::StoreIndex { target, val, .. } => {
                    seeds.insert(PtrAliasNode::Local(target.clone()));
                    // Flat-enum `StoreIndex` passes `val` to non-readonly `@kova_taut_flat_enum_set`.
                    seeds.insert(PtrAliasNode::Val(*val));
                }
                MirInst::AllocList { elems, .. } => {
                    // Flat-enum `AllocList` passes elements to non-readonly `@kova_taut_flat_enum_push`.
                    for ev in elems {
                        seeds.insert(PtrAliasNode::Val(*ev));
                    }
                }
                MirInst::Call { callee, args, .. } => {
                    if !is_guaranteed_kir_readonly_call(callee, sigs) {
                        for a in args {
                            seeds.insert(PtrAliasNode::Val(*a));
                        }
                    }
                }
                MirInst::MethodCall {
                    receiver,
                    method,
                    args,
                    inout_slot,
                    inout_field,
                    ..
                } => {
                    if let Some(s) = inout_slot {
                        seeds.insert(PtrAliasNode::Local(s.clone()));
                    }
                    if let Some((s, _)) = inout_field {
                        seeds.insert(PtrAliasNode::Local(s.clone()));
                    }
                    if !matches!(
                        method.as_str(),
                        "len"
                            | "is_empty"
                            | "byte_at"
                            | "wrapping_add"
                            | "wrapping_sub"
                            | "wrapping_mul"
                    ) {
                        seeds.insert(PtrAliasNode::Val(*receiver));
                        for a in args {
                            seeds.insert(PtrAliasNode::Val(*a));
                        }
                    }
                }
                _ => {}
            }
        }
    }

    if seeds.is_empty() {
        return BTreeSet::new();
    }
    let adj = build_ptr_alias_graph(f);
    flood_ptr_aliases(&adj, seeds)
        .into_iter()
        .filter_map(|n| match n {
            PtrAliasNode::Val(v) => Some(v),
            PtrAliasNode::Local(_) => None,
        })
        .collect()
}

/// Returns `(mutated_locals, len_mutated_locals)`:
/// - `len_mutated_locals`: locals whose container length (`[p + 16]`) could change during the function.
///   Note that `StoreIndex` (`xs[i] = v`) NEVER changes `xs.len` (even on COW clone!), so locals only
///   mutated via `StoreIndex` stay out of `len_mutated_locals` and allow `load.invariant.i64` on `len`!
/// - `mutated_locals`: locals whose contents or binding may change.
pub(crate) fn collect_mutated_locals(
    f: &MirFunction,
    sigs: &BTreeMap<String, FnSig>,
    val_local_origin: &BTreeMap<MirVal, String>,
    escaping_locals: &BTreeSet<String>,
) -> (BTreeSet<String>, BTreeSet<String>) {
    let mut store_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut len_seeds: BTreeSet<PtrAliasNode> = escaping_locals
        .iter()
        .cloned()
        .map(PtrAliasNode::Local)
        .collect();
    let mut mut_seeds: BTreeSet<PtrAliasNode> = len_seeds.clone();

    for &pi in &f.inout_params {
        if let Some((pname, _)) = f.params.get(pi) {
            len_seeds.insert(PtrAliasNode::Local(pname.clone()));
            mut_seeds.insert(PtrAliasNode::Local(pname.clone()));
        }
    }
    for pairs in f.call_inout_writebacks.values() {
        for (_, lname) in pairs {
            len_seeds.insert(PtrAliasNode::Local(lname.clone()));
            mut_seeds.insert(PtrAliasNode::Local(lname.clone()));
        }
    }

    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::StoreLocal { name, .. } => {
                    let c = store_counts.entry(name.clone()).or_insert(0);
                    *c += 1;
                    if *c >= 2 {
                        len_seeds.insert(PtrAliasNode::Local(name.clone()));
                        mut_seeds.insert(PtrAliasNode::Local(name.clone()));
                    }
                }
                MirInst::StoreIndex { target, .. } => {
                    mut_seeds.insert(PtrAliasNode::Local(target.clone()));
                }
                MirInst::MethodCall {
                    inout_slot,
                    inout_field,
                    receiver,
                    method,
                    args,
                    ..
                } => {
                    if let Some(s) = inout_slot {
                        len_seeds.insert(PtrAliasNode::Local(s.clone()));
                        mut_seeds.insert(PtrAliasNode::Local(s.clone()));
                    }
                    if let Some((s, _)) = inout_field {
                        len_seeds.insert(PtrAliasNode::Local(s.clone()));
                        mut_seeds.insert(PtrAliasNode::Local(s.clone()));
                    }
                    let is_ro = matches!(
                        method.as_str(),
                        "len"
                            | "is_empty"
                            | "byte_at"
                            | "wrapping_add"
                            | "wrapping_sub"
                            | "wrapping_mul"
                    );
                    if !is_ro {
                        len_seeds.insert(PtrAliasNode::Val(*receiver));
                        mut_seeds.insert(PtrAliasNode::Val(*receiver));
                        if let Some(ln) = val_local_origin.get(receiver) {
                            len_seeds.insert(PtrAliasNode::Local(ln.clone()));
                            mut_seeds.insert(PtrAliasNode::Local(ln.clone()));
                        }
                        for a in args {
                            len_seeds.insert(PtrAliasNode::Val(*a));
                            mut_seeds.insert(PtrAliasNode::Val(*a));
                            if let Some(ln) = val_local_origin.get(a) {
                                len_seeds.insert(PtrAliasNode::Local(ln.clone()));
                                mut_seeds.insert(PtrAliasNode::Local(ln.clone()));
                            }
                        }
                    }
                }
                MirInst::Call { callee, args, .. } => {
                    if !is_guaranteed_kir_readonly_call(callee, sigs) {
                        for a in args {
                            len_seeds.insert(PtrAliasNode::Val(*a));
                            mut_seeds.insert(PtrAliasNode::Val(*a));
                            if let Some(ln) = val_local_origin.get(a) {
                                len_seeds.insert(PtrAliasNode::Local(ln.clone()));
                                mut_seeds.insert(PtrAliasNode::Local(ln.clone()));
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    let adj = build_ptr_alias_graph(f);
    let len_mutated: BTreeSet<String> = flood_ptr_aliases(&adj, len_seeds)
        .into_iter()
        .filter_map(|n| match n {
            PtrAliasNode::Local(s) => Some(s),
            PtrAliasNode::Val(_) => None,
        })
        .collect();
    let mutated: BTreeSet<String> = flood_ptr_aliases(&adj, mut_seeds)
        .into_iter()
        .filter_map(|n| match n {
            PtrAliasNode::Local(s) => Some(s),
            PtrAliasNode::Val(_) => None,
        })
        .collect();
    (mutated, len_mutated)
}

/// Fail-closed intra-procedural escape analysis for stack-promoting non-escaping `AllocRecord`s
/// and flat-POD `LoadIndex` temporaries even when `uses_taut_rt == true`.
///
/// Guarantees a stack slot is NEVER returned, stored into a heap aggregate/boxed container,
/// passed to an external/user call, or aliased into a second local variable across iterations.
#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_escaped_vals(
    f: &MirFunction,
    sigs: &BTreeMap<String, FnSig>,
    val_ty_names: &BTreeMap<MirVal, String>,
    local_ty_names: &BTreeMap<String, String>,
    flat_pod_enabled: &BTreeSet<String>,
    escaping_locals: &BTreeSet<String>,
    inout_param_map: &BTreeMap<String, usize>,
    fn_is_pod_sret: bool,
    stack_promoted_ptr_of_pod_locals: &BTreeSet<String>,
) -> (BTreeSet<MirVal>, BTreeSet<MirVal>) {
    let mut escaped_vals: BTreeSet<MirVal> = BTreeSet::new();
    let mut call_passed_vals: BTreeSet<MirVal> = BTreeSet::new();
    let mut call_passed_locals: BTreeSet<String> = BTreeSet::new();
    let mut escaped_locals: BTreeSet<String> = BTreeSet::new();
    for ln in escaping_locals {
        if stack_promoted_ptr_of_pod_locals.contains(ln) {
            call_passed_locals.insert(ln.clone());
        } else {
            escaped_locals.insert(ln.clone());
        }
    }
    for lname in inout_param_map.keys() {
        escaped_locals.insert(lname.clone());
    }
    let mut val_local_origin: BTreeMap<MirVal, String> = BTreeMap::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::LoadLocal { dst, name, .. } = inst {
                val_local_origin.insert(*dst, name.clone());
            }
        }
    }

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

    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::AllocTuple { elems, .. } => {
                    for ev in elems {
                        escaped_vals.insert(*ev);
                    }
                }
                MirInst::AllocRecord { fields, .. } => {
                    for (_, fv) in fields {
                        escaped_vals.insert(*fv);
                    }
                }
                MirInst::AllocEnum { .. } => {
                    // Propagate `AllocEnum` payload escape precisely in the fixpoint below
                    // (only when the enum itself or an `EnumFieldLoad` of it escapes!).
                }
                MirInst::AllocList { dst, elems } => {
                    if !is_flat_list_val(dst) {
                        for ev in elems {
                            escaped_vals.insert(*ev);
                        }
                    }
                }
                MirInst::StoreIndex { target, val, .. } => {
                    if !is_flat_list_local(target) {
                        escaped_vals.insert(*val);
                    }
                }
                MirInst::FieldStore { val, .. } | MirInst::MemStore { val, .. } => {
                    escaped_vals.insert(*val);
                }
                MirInst::StoreLocal { name, val } => {
                    // Forbid copying a stack-promoted record pointer into a DIFFERENT local variable
                    // (prevents loop-carried aliasing like `prev = cur; cur = xs[i]`).
                    if let Some(src_name) = val_local_origin.get(val) {
                        if src_name != name {
                            escaped_vals.insert(*val);
                        }
                    }
                }
                MirInst::Call {
                    dst, callee, args, ..
                } => {
                    if matches!(callee.as_str(), "ptr_of" | "mut_ptr_of")
                        && args.len() == 1
                        && val_local_origin
                            .get(&args[0])
                            .is_some_and(|ln| stack_promoted_ptr_of_pod_locals.contains(ln))
                    {
                        call_passed_vals.insert(args[0]);
                    } else if callee == "push" && args.len() == 2 && is_flat_list_val(&args[0]) {
                        escaped_vals.insert(args[0]);
                    } else {
                        let csig = sigs.get(callee);
                        let wb = f.call_inout_writebacks.get(dst);
                        for (ai, a) in args.iter().enumerate() {
                            let is_inplace_inout = wb.is_some_and(|pairs| {
                                pairs.iter().any(|(idx, _)| *idx == ai)
                            }) && csig.is_some_and(|s| {
                                s.param_is_non_escaping_inplace_inout(ai)
                            });
                            if csig.is_some_and(|s| s.param_is_non_escaping_ro(ai))
                                || is_inplace_inout
                            {
                                call_passed_vals.insert(*a);
                            } else {
                                escaped_vals.insert(*a);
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
                    ..
                } => {
                    let msig = resolve_method_sig(
                        sigs,
                        val_ty_names.get(receiver).map(String::as_str),
                        method,
                    );
                    let recv_inplace_inout = inout_slot.is_some()
                        && msig.is_some_and(|m| m.param_is_non_escaping_inplace_inout(0));
                    if msig.is_some_and(|m| m.param_is_non_escaping_ro(0)) || recv_inplace_inout {
                        call_passed_vals.insert(*receiver);
                    } else {
                        escaped_vals.insert(*receiver);
                    }
                    let wb = f.call_inout_writebacks.get(dst);
                    if !(method == "push" && args.len() == 1 && is_flat_list_val(receiver)) {
                        for (ai, a) in args.iter().enumerate() {
                            let pidx = 1 + ai;
                            let is_inplace_inout = wb.is_some_and(|pairs| {
                                pairs.iter().any(|(idx, _)| *idx == pidx)
                            }) && msig.is_some_and(|m| {
                                m.param_is_non_escaping_inplace_inout(pidx)
                            });
                            if msig.is_some_and(|m| m.param_is_non_escaping_ro(pidx))
                                || is_inplace_inout
                            {
                                call_passed_vals.insert(*a);
                            } else {
                                escaped_vals.insert(*a);
                            }
                        }
                    }
                }
                MirInst::BinOp { dst, op, lhs, rhs, .. }
                    if matches!(op.as_str(), "Eq" | "Ne" | "Concat")
                        && !f.unit_enum_eq_vals.contains(dst) =>
                {
                    escaped_vals.insert(*lhs);
                    escaped_vals.insert(*rhs);
                }
                MirInst::CastInt { operand, .. } => {
                    escaped_vals.insert(*operand);
                }
                _ => {}
            }
        }
        match &bb.term {
            MirTerminator::Return(Some(rv)) => {
                // Inside a `PodSret` callee, `Return` copies words into `%sret_out` without
                // returning a pointer to any local stack slot!
                if !fn_is_pod_sret {
                    escaped_vals.insert(*rv);
                }
            }
            MirTerminator::Jump { args, .. } => {
                for a in args {
                    escaped_vals.insert(*a);
                }
            }
            MirTerminator::Branch {
                then_args,
                else_args,
                ..
            } => {
                for a in then_args.iter().chain(else_args.iter()) {
                    escaped_vals.insert(*a);
                }
            }
            _ => {}
        }
    }

    let mut enum_payload_escaped_vals: BTreeSet<MirVal> = BTreeSet::new();
    let mut enum_payload_escaped_locals: BTreeSet<String> = BTreeSet::new();
    let mut enum_payload_call_passed_vals: BTreeSet<MirVal> = BTreeSet::new();
    let mut enum_payload_call_passed_locals: BTreeSet<String> = BTreeSet::new();
    let mut changed = true;
    while changed {
        changed = false;
        for bb in &f.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::LoadLocal { dst, name, .. } => {
                        if escaped_vals.contains(dst) && escaped_locals.insert(name.clone()) {
                            changed = true;
                        }
                        if call_passed_vals.contains(dst) && call_passed_locals.insert(name.clone()) {
                            changed = true;
                        }
                        if enum_payload_escaped_vals.contains(dst)
                            && enum_payload_escaped_locals.insert(name.clone())
                        {
                            changed = true;
                        }
                        if enum_payload_call_passed_vals.contains(dst)
                            && enum_payload_call_passed_locals.insert(name.clone())
                        {
                            changed = true;
                        }
                    }
                    MirInst::StoreLocal { name, val } => {
                        if escaped_locals.contains(name) && escaped_vals.insert(*val) {
                            changed = true;
                        }
                        if call_passed_locals.contains(name) && call_passed_vals.insert(*val) {
                            changed = true;
                        }
                        if enum_payload_escaped_locals.contains(name)
                            && enum_payload_escaped_vals.insert(*val)
                        {
                            changed = true;
                        }
                        if enum_payload_call_passed_locals.contains(name)
                            && enum_payload_call_passed_vals.insert(*val)
                        {
                            changed = true;
                        }
                    }
                    MirInst::FieldStore { dst, target, .. } => {
                        if escaped_vals.contains(dst) && escaped_vals.insert(*target) {
                            changed = true;
                        }
                        if call_passed_vals.contains(dst) && call_passed_vals.insert(*target) {
                            changed = true;
                        }
                    }
                    MirInst::EnumFieldLoad { dst, target, .. } => {
                        if escaped_vals.contains(dst)
                            && enum_payload_escaped_vals.insert(*target)
                        {
                            changed = true;
                        }
                        if call_passed_vals.contains(dst)
                            && enum_payload_call_passed_vals.insert(*target)
                        {
                            changed = true;
                        }
                    }
                    MirInst::AllocEnum { dst, fields, .. } => {
                        if escaped_vals.contains(dst) || enum_payload_escaped_vals.contains(dst) {
                            for fv in fields {
                                if escaped_vals.insert(*fv) {
                                    changed = true;
                                }
                            }
                        } else if call_passed_vals.contains(dst)
                            || enum_payload_call_passed_vals.contains(dst)
                        {
                            for fv in fields {
                                if call_passed_vals.insert(*fv) {
                                    changed = true;
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    (escaped_vals, call_passed_vals)
}

/// Compute element address `base + 64 + idx * (nwords * 8)` using a loop-hoistable `ptr_add(base, 64)`
/// followed by a power-of-2 shift (when possible) so Kova LICM & addressing-mode fusion kick in.
pub(crate) fn emit_flat_pod_elem_addr(
    out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    base_reg: &str,
    idx_reg: &str,
    nwords: usize,
) -> String {
    let c64 = next_tmp("c64");
    let data = next_tmp("fpdata");
    let boff = next_tmp("fpboff");
    let ep = next_tmp("fpep");
    let _ = writeln!(out, "    {} = const.i64 64", c64);
    let _ = writeln!(out, "    {} = ptr_add.ptr<as0> {}, {}", data, base_reg, c64);
    let elem_bytes = nwords * 8;
    if elem_bytes.is_power_of_two() {
        let sh = next_tmp("fpsh");
        let _ = writeln!(out, "    {} = const.i64 {}", sh, elem_bytes.trailing_zeros());
        let _ = writeln!(out, "    {} = shl.i64 {}, {}", boff, idx_reg, sh);
    } else {
        let eb = next_tmp("fpeb");
        let _ = writeln!(out, "    {} = const.i64 {}", eb, elem_bytes);
        let _ = writeln!(out, "    {} = mul.nsw.i64 {}, {}", boff, idx_reg, eb);
    }
    let _ = writeln!(out, "    {} = ptr_add.ptr<as0> {}, {}", ep, data, boff);
    ep
}

/// Emit `nwords` contiguous 8-byte word copies from `src_reg` to `dst_reg`.
pub(crate) fn emit_copy_words(
    out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    src_reg: &str,
    dst_reg: &str,
    nwords: usize,
) {
    for w in 0..nwords {
        if w == 0 {
            let v = next_tmp("cpv");
            let _ = writeln!(out, "    {} = load.i64 {}, align 8", v, src_reg);
            let _ = writeln!(out, "    store {}, {}, align 8", dst_reg, v);
        } else {
            let off = next_tmp("cpo");
            let sp = next_tmp("cps");
            let dp = next_tmp("cpd");
            let v = next_tmp("cpv");
            let _ = writeln!(out, "    {} = const.i64 {}", off, w * 8);
            let _ = writeln!(out, "    {} = ptr_add.ptr<as0> {}, {}", sp, src_reg, off);
            let _ = writeln!(out, "    {} = ptr_add.ptr<as0> {}, {}", dp, dst_reg, off);
            let _ = writeln!(out, "    {} = load.i64 {}, align 8", v, sp);
            let _ = writeln!(out, "    store {}, {}, align 8", dp, v);
        }
    }
}

/// Returns `true` when `f` is Taut's standard `impl Ord for Int { fn cmp(self Int, other Int) Int }`
/// (`if self < other { -1 } else if self > other { 1 } else { 0 }`), enabling branchless inline
/// lowering `(zext(a > b) - zext(a < b))` and direct `cmp(a, b) < 0` -> `icmp.slt a, b` fusion.
pub(crate) fn is_standard_int_ord_cmp(f: &MirFunction) -> bool {
    f.name == "__i__Int__Ord__cmp"
        && f.param_types.len() == 2
        && f.param_types[0] == taut_mir::MirType::Int
        && f.param_types[1] == taut_mir::MirType::Int
        && f.ret_mir_ty == taut_mir::MirType::Int
        && f.inout_params.is_empty()
}

/// Returns `true` when `f` is a 1-block pure scalar `Eq` helper (`fn(i64, i64) -> i1` returning
/// `p0 == p1`, such as derived `Eq` for `@ffi.repr(<IntTy>)` unit enums or nominal scalar types),
/// enabling direct inline `icmp.eq.i1` emission at call sites (`a.eq(b)`, `Record.eq`, generics).
pub(crate) fn is_trivial_scalar_eq_fn(f: &MirFunction, sig: Option<&FnSig>) -> bool {
    if f.params.len() != 2
        || !f.inout_params.is_empty()
        || f.blocks.len() != 1
        || f.is_arena
        || taut_mir::mir_fn_needs_runtime_no_cow_guard(f)
    {
        return false;
    }
    let Some(s) = sig else {
        return false;
    };
    if s.params.len() != 2
        || s.params[0] != KirScalar::I64
        || s.params[1] != KirScalar::I64
        || s.ret != KirRet::Scalar(KirScalar::I1)
    {
        return false;
    }
    let bb = &f.blocks[0];
    let MirTerminator::Return(Some(ret_v)) = bb.term else {
        return false;
    };
    let p0 = f.params[0].0.as_str();
    let p1 = f.params[1].0.as_str();
    let mut p0_vals: BTreeSet<MirVal> = BTreeSet::new();
    let mut p1_vals: BTreeSet<MirVal> = BTreeSet::new();
    let mut matched_ret = false;
    for inst in &bb.insts {
        match inst {
            MirInst::LoadLocal { dst, name, .. } if name == p0 => {
                p0_vals.insert(*dst);
            }
            MirInst::LoadLocal { dst, name, .. } if name == p1 => {
                p1_vals.insert(*dst);
            }
            MirInst::BinOp {
                dst,
                op,
                lhs,
                rhs,
                ..
            } if *dst == ret_v
                && op == "Eq"
                && !f.text_cmp_vals.contains(dst)
                && !f.unit_enum_eq_vals.contains(dst)
                && ((p0_vals.contains(lhs) && p1_vals.contains(rhs))
                    || (p0_vals.contains(rhs) && p1_vals.contains(lhs))) =>
            {
                matched_ret = true;
            }
            MirInst::RcMove { .. } | MirInst::DropLocal { .. } => {}
            _ => return false,
        }
    }
    matched_ret
}

/// Returns `true` when `f` is a 1-block pure unit-enum `Eq` helper (`fn(ptr, ptr) -> i1`
/// comparing tag words via `unit_enum_eq_vals`), enabling direct inline 3-instruction tag compare.
pub(crate) fn is_trivial_unit_enum_ptr_eq_fn(f: &MirFunction, sig: Option<&FnSig>) -> bool {
    if f.params.len() != 2
        || !f.inout_params.is_empty()
        || f.blocks.len() != 1
        || f.is_arena
        || taut_mir::mir_fn_needs_runtime_no_cow_guard(f)
    {
        return false;
    }
    let Some(s) = sig else {
        return false;
    };
    if s.params.len() != 2
        || s.params[0] != KirScalar::Ptr
        || s.params[1] != KirScalar::Ptr
        || s.ret != KirRet::Scalar(KirScalar::I1)
    {
        return false;
    }
    let bb = &f.blocks[0];
    let MirTerminator::Return(Some(ret_v)) = bb.term else {
        return false;
    };
    let p0 = f.params[0].0.as_str();
    let p1 = f.params[1].0.as_str();
    let mut p0_vals: BTreeSet<MirVal> = BTreeSet::new();
    let mut p1_vals: BTreeSet<MirVal> = BTreeSet::new();
    let mut matched_ret = false;
    for inst in &bb.insts {
        match inst {
            MirInst::LoadLocal { dst, name, .. } if name == p0 => {
                p0_vals.insert(*dst);
            }
            MirInst::LoadLocal { dst, name, .. } if name == p1 => {
                p1_vals.insert(*dst);
            }
            MirInst::BinOp {
                dst,
                op,
                lhs,
                rhs,
                ..
            } if *dst == ret_v
                && op == "Eq"
                && f.unit_enum_eq_vals.contains(dst)
                && ((p0_vals.contains(lhs) && p1_vals.contains(rhs))
                    || (p0_vals.contains(rhs) && p1_vals.contains(lhs))) =>
            {
                matched_ret = true;
            }
            MirInst::RcMove { .. } | MirInst::DropLocal { .. } => {}
            _ => return false,
        }
    }
    matched_ret
}

/// Fail-closed uniqueness & scope-exit reclamation analysis for locally owned `List` variables.
///
/// Returns `(unique_local_lists, exit_free_lists)`:
/// - `unique_local_lists`: locals guaranteed to hold a uniquely owned (`rc == 1`) `List` for
///   their entire lifetime (allocated locally, never aliased to another local, never returned,
///   never passed to any call other than `len`/`is_empty`/self-updating `push`). Allows eliding
///   the runtime `rc == 1` check and COW slow branch on `StoreIndex`!
/// - `exit_free_lists`: subset of `unique_local_lists` guaranteed initialized in `f.blocks[0]`
///   (`bb0`, dominating every `Return`) with zero non-self reassignments, so `@kova_taut_rc_dec`
///   can safely reclaim the buffer on every `Return` (eliminating multi-MB OS page-fault overhead!).
pub(crate) fn compute_unique_local_lists(
    f: &MirFunction,
    local_ty_names: &BTreeMap<String, String>,
    val_local_origin: &BTreeMap<MirVal, String>,
    val_live_local_copy: &BTreeSet<MirVal>,
    val_borrowed_extract: &BTreeSet<MirVal>,
    flat_pod_enabled: &BTreeSet<String>,
    escaping_locals: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
) -> (BTreeSet<String>, BTreeSet<String>) {
    let mut unique = BTreeSet::new();
    let mut exit_free = BTreeSet::new();
    if !uses_taut_rt {
        return (unique, exit_free);
    }

    let param_names: BTreeSet<&str> = f.params.iter().map(|(n, _)| n.as_str()).collect();
    let mut candidates: BTreeSet<String> = BTreeSet::new();
    for (lname, tn) in local_ty_names {
        if param_names.contains(lname.as_str()) || escaping_locals.contains(lname) {
            continue;
        }
        let is_list = is_known_list_ty_name(Some(tn.as_str()))
            || flat_pod_list_words_if_enabled(Some(tn.as_str()), flat_pod_enabled, meta).is_some();
        if is_list {
            candidates.insert(lname.clone());
        }
    }
    if candidates.is_empty() {
        return (unique, exit_free);
    }

    // Track defining instructions for values stored into candidate locals
    enum ListSrc {
        FreshAlloc,
        SelfPush(String),
    }
    let mut val_list_src: BTreeMap<MirVal, ListSrc> = BTreeMap::new();
    let mut push_dst_to_recv_local: BTreeMap<MirVal, String> = BTreeMap::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::AllocList { dst, .. } => {
                    val_list_src.insert(*dst, ListSrc::FreshAlloc);
                }
                MirInst::Call { dst, callee, args, .. } => {
                    if matches!(callee.as_str(), "List.filled" | "list_filled") && args.len() == 2 {
                        val_list_src.insert(*dst, ListSrc::FreshAlloc);
                    } else if callee == "push" && args.len() == 2 {
                        if let Some(ln) = val_local_origin.get(&args[0]) {
                            val_list_src.insert(*dst, ListSrc::SelfPush(ln.clone()));
                            push_dst_to_recv_local.insert(*dst, ln.clone());
                        }
                    }
                }
                MirInst::MethodCall {
                    dst,
                    receiver,
                    method,
                    args,
                    ..
                } => {
                    if method == "push" && args.len() == 1 {
                        if let Some(ln) = val_local_origin.get(receiver) {
                            val_list_src.insert(*dst, ListSrc::SelfPush(ln.clone()));
                            push_dst_to_recv_local.insert(*dst, ln.clone());
                        }
                    }
                }
                _ => {}
            }
        }
    }

    // Map every `MirVal` that is a `LoadLocal` or self-`push` result of a candidate local
    let mut disqualified: BTreeSet<String> = BTreeSet::new();
    let mut fresh_stores_in_entry: BTreeMap<String, usize> = BTreeMap::new();
    let mut total_fresh_stores: BTreeMap<String, usize> = BTreeMap::new();
    let mut push_dst_stored_to_self: BTreeSet<MirVal> = BTreeSet::new();
    let mut val_def_loc: BTreeMap<MirVal, (BlockId, usize)> = BTreeMap::new();
    let mut val_use_counts: BTreeMap<MirVal, usize> = BTreeMap::new();
    let mut live_copy_push_sites: Vec<(String, MirVal, MirVal, BlockId, usize, bool)> = Vec::new();
    let entry_bb_id = f.blocks.first().map(|b| b.id);
    let entry_targeted = entry_bb_id.is_some_and(|eid| {
        f.blocks.iter().any(|b| match &b.term {
            MirTerminator::Jump { target, .. } => *target == eid,
            MirTerminator::Branch { then_bb, else_bb, .. } => *then_bb == eid || *else_bb == eid,
            _ => false,
        })
    });

    for pairs in f.call_inout_writebacks.values() {
        for (_, ln) in pairs {
            disqualified.insert(ln.clone());
        }
    }

    let check_disqualify_val = |v: &MirVal, disq: &mut BTreeSet<String>| {
        if let Some(ln) = val_local_origin.get(v) {
            disq.insert(ln.clone());
        }
        if let Some(ln) = push_dst_to_recv_local.get(v) {
            disq.insert(ln.clone());
        }
    };

    for bb in &f.blocks {
        for (ii, inst) in bb.insts.iter().enumerate() {
            match inst {
                MirInst::LoadLocal { dst, name, .. } => {
                    if candidates.contains(name) {
                        val_def_loc.insert(*dst, (bb.id, ii));
                    }
                }
                MirInst::StoreLocal { name, val } => {
                    *val_use_counts.entry(*val).or_insert(0) += 1;
                    if candidates.contains(name) {
                        match val_list_src.get(val) {
                            Some(ListSrc::FreshAlloc) => {
                                *total_fresh_stores.entry(name.clone()).or_insert(0) += 1;
                                if Some(bb.id) == entry_bb_id {
                                    *fresh_stores_in_entry.entry(name.clone()).or_insert(0) += 1;
                                }
                            }
                            Some(ListSrc::SelfPush(src_ln)) if src_ln == name => {
                                push_dst_stored_to_self.insert(*val);
                            }
                            _ => {
                                disqualified.insert(name.clone());
                                check_disqualify_val(val, &mut disqualified);
                            }
                        }
                    } else {
                        check_disqualify_val(val, &mut disqualified);
                    }
                }
                MirInst::LoadIndex { target, index, .. } => {
                    *val_use_counts.entry(*target).or_insert(0) += 1;
                    check_disqualify_val(index, &mut disqualified);
                }
                MirInst::StoreIndex { target: _, index, val, .. } => {
                    check_disqualify_val(index, &mut disqualified);
                    check_disqualify_val(val, &mut disqualified);
                }
                MirInst::AllocTuple { elems, .. } | MirInst::AllocList { elems, .. } => {
                    for e in elems {
                        check_disqualify_val(e, &mut disqualified);
                    }
                }
                MirInst::AllocRecord { fields, .. } => {
                    for (_, fv) in fields {
                        check_disqualify_val(fv, &mut disqualified);
                    }
                }
                MirInst::AllocEnum { fields, .. } => {
                    for fv in fields {
                        check_disqualify_val(fv, &mut disqualified);
                    }
                }
                MirInst::FieldLoad { target, .. }
                | MirInst::TupleLoad { target, .. }
                | MirInst::EnumTagEq { target, .. }
                | MirInst::EnumFieldLoad { target, .. } => {
                    check_disqualify_val(target, &mut disqualified);
                }
                MirInst::FieldStore { target, val, .. } => {
                    check_disqualify_val(target, &mut disqualified);
                    check_disqualify_val(val, &mut disqualified);
                }
                MirInst::MemLoad { ptr, .. } => {
                    check_disqualify_val(ptr, &mut disqualified);
                }
                MirInst::MemStore { ptr, val, .. } => {
                    check_disqualify_val(ptr, &mut disqualified);
                    check_disqualify_val(val, &mut disqualified);
                }
                MirInst::UnaryOp { operand, .. } | MirInst::CastInt { operand, .. } => {
                    check_disqualify_val(operand, &mut disqualified);
                }
                MirInst::BinOp { lhs, rhs, .. } => {
                    check_disqualify_val(lhs, &mut disqualified);
                    check_disqualify_val(rhs, &mut disqualified);
                }
                MirInst::Call { dst, callee, args, .. } => {
                    if matches!(callee.as_str(), "len" | "is_empty") && args.len() == 1 {
                        // Read-only length query does not alias or share the list!
                        *val_use_counts.entry(args[0]).or_insert(0) += 1;
                    } else if callee == "push" && args.len() == 2 {
                        // `args[0]` allowed only if its result is stored back into the SAME local;
                        // checked after the loop via `push_dst_stored_to_self`!
                        *val_use_counts.entry(args[0]).or_insert(0) += 1;
                        if let Some(ln) = val_local_origin.get(&args[0]) {
                            if val_borrowed_extract.contains(&args[0]) {
                                disqualified.insert(ln.clone());
                            } else if val_live_local_copy.contains(&args[0]) {
                                live_copy_push_sites.push((
                                    ln.clone(),
                                    args[0],
                                    *dst,
                                    bb.id,
                                    ii,
                                    false,
                                ));
                            }
                        }
                        check_disqualify_val(&args[1], &mut disqualified);
                    } else {
                        for a in args {
                            check_disqualify_val(a, &mut disqualified);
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
                    if let Some(s) = inout_slot {
                        if method != "push" {
                            disqualified.insert(s.clone());
                        }
                    }
                    if matches!(method.as_str(), "len" | "is_empty") && args.is_empty() {
                        // Read-only length query!
                        *val_use_counts.entry(*receiver).or_insert(0) += 1;
                    } else if method == "push" && args.len() == 1 {
                        *val_use_counts.entry(*receiver).or_insert(0) += 1;
                        if let Some(ln) = val_local_origin.get(receiver) {
                            if val_borrowed_extract.contains(receiver) {
                                disqualified.insert(ln.clone());
                            } else if val_live_local_copy.contains(receiver) {
                                live_copy_push_sites.push((
                                    ln.clone(),
                                    *receiver,
                                    *dst,
                                    bb.id,
                                    ii,
                                    true,
                                ));
                            }
                        }
                        check_disqualify_val(&args[0], &mut disqualified);
                    } else {
                        check_disqualify_val(receiver, &mut disqualified);
                        for a in args {
                            check_disqualify_val(a, &mut disqualified);
                        }
                    }
                }
                _ => {}
            }
        }
        match &bb.term {
            MirTerminator::Return(Some(rv)) => check_disqualify_val(rv, &mut disqualified),
            MirTerminator::Jump { args, .. } => {
                for a in args {
                    check_disqualify_val(a, &mut disqualified);
                }
            }
            MirTerminator::Branch {
                cond,
                then_args,
                else_args,
                ..
            } => {
                check_disqualify_val(cond, &mut disqualified);
                for a in then_args.iter().chain(else_args.iter()) {
                    check_disqualify_val(a, &mut disqualified);
                }
            }
            _ => {}
        }
    }

    // Any `push` whose result wasn't stored back into the same local disqualifies that local!
    for (pdst, recv_ln) in &push_dst_to_recv_local {
        if !push_dst_stored_to_self.contains(pdst) {
            disqualified.insert(recv_ln.clone());
        }
    }

    // Cross-block `push` soundness: if a candidate local's `push` receiver is in
    // `val_live_local_copy` (e.g. `xs.push(if cond { a } else { b })`), omitting `rc_inc` +
    // emitting `*_uniq` is ONLY sound when (a) `ln` qualifies for `exit_free_lists` (excluded
    // from `overwrite_drop_locals` so `StoreLocal` never double-frees a `realloc`'d buffer),
    // (b) `recv` is single-use, (c) for `Call("push")`, `push_dst` is single-use and stored
    // back into `ln` in the same block with no intervening touch of `ln`, and (d) NO path from
    // `def_site(recv)` to `push` mutates `ln` (e.g. rejects `xs.push({ xs.push(1); 2 })`).
    if !live_copy_push_sites.is_empty() {
        let mut blk_by_id: BTreeMap<BlockId, &taut_mir::BasicBlock> = BTreeMap::new();
        let mut preds: BTreeMap<BlockId, Vec<BlockId>> = BTreeMap::new();
        for bb in &f.blocks {
            blk_by_id.insert(bb.id, bb);
            match &bb.term {
                MirTerminator::Jump { target, .. } => {
                    preds.entry(*target).or_default().push(bb.id);
                }
                MirTerminator::Branch { then_bb, else_bb, .. } => {
                    preds.entry(*then_bb).or_default().push(bb.id);
                    if *else_bb != *then_bb {
                        preds.entry(*else_bb).or_default().push(bb.id);
                    }
                }
                _ => {}
            }
        }
        let inst_mutates_local = |inst: &MirInst, ln: &str| -> bool {
            match inst {
                MirInst::StoreLocal { name, .. } => name == ln,
                MirInst::StoreIndex { target, .. } => target == ln,
                MirInst::Call { callee, args, .. } => {
                    callee == "push"
                        && args
                            .first()
                            .and_then(|v| val_local_origin.get(v))
                            .is_some_and(|l| l == ln)
                }
                MirInst::MethodCall {
                    inout_slot,
                    receiver,
                    method,
                    ..
                } => {
                    inout_slot.as_deref() == Some(ln)
                        || (method == "push"
                            && val_local_origin.get(receiver).is_some_and(|l| l == ln))
                }
                _ => false,
            }
        };
        for (recv_ln, recv_val, push_dst, use_bb, use_idx, is_method_call) in &live_copy_push_sites {
            if disqualified.contains(recv_ln) {
                continue;
            }
            let will_be_exit_free = !entry_targeted
                && total_fresh_stores.get(recv_ln).copied().unwrap_or(0) == 1
                && fresh_stores_in_entry.get(recv_ln).copied().unwrap_or(0) == 1;
            if !will_be_exit_free || val_use_counts.get(recv_val).copied().unwrap_or(0) != 1 {
                disqualified.insert(recv_ln.clone());
                continue;
            }
            let Some(&(def_bb, def_idx)) = val_def_loc.get(recv_val) else {
                disqualified.insert(recv_ln.clone());
                continue;
            };
            let Some(ubb) = blk_by_id.get(use_bb) else {
                disqualified.insert(recv_ln.clone());
                continue;
            };
            if !is_method_call {
                if val_use_counts.get(push_dst).copied().unwrap_or(0) != 1 {
                    disqualified.insert(recv_ln.clone());
                    continue;
                }
                let mut found_store = false;
                for post in &ubb.insts[(*use_idx + 1)..] {
                    match post {
                        MirInst::StoreLocal { name, val } if name == recv_ln && val == push_dst => {
                            found_store = true;
                            break;
                        }
                        MirInst::LoadLocal { name, .. } if name == recv_ln => break,
                        MirInst::Call { .. }
                        | MirInst::MethodCall { .. }
                        | MirInst::Trap { .. }
                        | MirInst::Unsupported { .. } => break,
                        other if inst_mutates_local(other, recv_ln) => break,
                        _ => {}
                    }
                }
                if !found_store {
                    disqualified.insert(recv_ln.clone());
                    continue;
                }
            }
            let mut safe_between = true;
            if def_bb == *use_bb {
                if def_idx >= *use_idx
                    || ubb.insts[(def_idx + 1)..*use_idx]
                        .iter()
                        .any(|i| inst_mutates_local(i, recv_ln))
                {
                    safe_between = false;
                }
            } else {
                if ubb.insts[..*use_idx]
                    .iter()
                    .any(|i| inst_mutates_local(i, recv_ln))
                {
                    safe_between = false;
                }
                if safe_between
                    && blk_by_id
                        .get(&def_bb)
                        .is_none_or(|dbb| {
                            dbb.insts[(def_idx + 1)..]
                                .iter()
                                .any(|i| inst_mutates_local(i, recv_ln))
                        })
                {
                    safe_between = false;
                }
                if safe_between {
                    let mut visited: BTreeSet<BlockId> = BTreeSet::new();
                    let mut stack: Vec<BlockId> =
                        preds.get(use_bb).cloned().unwrap_or_default();
                    if stack.is_empty() {
                        safe_between = false;
                    }
                    while safe_between && let Some(cur) = stack.pop() {
                        if cur == def_bb {
                            continue;
                        }
                        if cur == *use_bb || Some(cur) == entry_bb_id {
                            safe_between = false;
                            break;
                        }
                        if !visited.insert(cur) {
                            continue;
                        }
                        if blk_by_id
                            .get(&cur)
                            .is_none_or(|mbb| mbb.insts.iter().any(|i| inst_mutates_local(i, recv_ln)))
                        {
                            safe_between = false;
                            break;
                        }
                        match preds.get(&cur) {
                            Some(ps) if !ps.is_empty() => stack.extend(ps.iter().copied()),
                            _ => safe_between = false,
                        }
                    }
                }
            }
            if !safe_between {
                disqualified.insert(recv_ln.clone());
            }
        }
    }

    for ln in candidates {
        if disqualified.contains(&ln) {
            continue;
        }
        let n_fresh = total_fresh_stores.get(&ln).copied().unwrap_or(0);
        if n_fresh == 0 {
            continue;
        }
        unique.insert(ln.clone());
        // Safe to free at every `Return` iff initialized ONCE in `bb0` (dominates all returns)
        // and never overwritten by a second fresh allocation.
        if !entry_targeted && n_fresh == 1 && fresh_stores_in_entry.get(&ln).copied().unwrap_or(0) == 1 {
            exit_free.insert(ln);
        }
    }

    (unique, exit_free)
}

/// Collect locals (including non-`inout` params) holding records whose fields are NEVER mutated
/// inside `f`, allowing `FieldLoad` from them to carry `load.invariant.<ty>` for Kova LICM.
pub(crate) fn collect_immutable_record_locals(
    f: &MirFunction,
    val_local_origin: &BTreeMap<MirVal, String>,
    val_field_origin: &BTreeMap<MirVal, (MirVal, String)>,
    escaping_locals: &BTreeSet<String>,
    sigs: &BTreeMap<String, FnSig>,
) -> BTreeSet<String> {
    let mut mutated: BTreeSet<String> = escaping_locals.clone();
    let mut store_counts: BTreeMap<String, usize> = BTreeMap::new();
    for &pi in &f.inout_params {
        if let Some((pname, _)) = f.params.get(pi) {
            mutated.insert(pname.clone());
        }
    }
    for pairs in f.call_inout_writebacks.values() {
        for (_, ln) in pairs {
            mutated.insert(ln.clone());
        }
    }
    let mark_mut_val = |v: &MirVal, m: &mut BTreeSet<String>| {
        if let Some(ln) = val_local_origin.get(v) { m.insert(ln.clone()); }
        let mut cur = *v;
        while let Some((ft, _)) = val_field_origin.get(&cur) {
            if let Some(ln) = val_local_origin.get(ft) { m.insert(ln.clone()); }
            cur = *ft;
        }
    };
    let entry_id = f.blocks.first().map(|b| b.id);
    let entry_targeted = entry_id.is_some_and(|eid| {
        f.blocks.iter().any(|b| match &b.term {
            MirTerminator::Jump { target, .. } => *target == eid,
            MirTerminator::Branch { then_bb, else_bb, .. } => *then_bb == eid || *else_bb == eid,
            _ => false,
        })
    });
    let mut field_loaded: BTreeSet<String> = BTreeSet::new();
    for bb in &f.blocks {
        let is_one_shot_entry = Some(bb.id) == entry_id && !entry_targeted;
        for inst in &bb.insts {
            match inst {
                MirInst::StoreLocal { name, .. } => {
                    let c = store_counts.entry(name.clone()).or_insert(0);
                    *c += 1;
                    if *c >= 2 || !is_one_shot_entry {
                        mutated.insert(name.clone());
                    }
                }
                MirInst::FieldLoad { target, .. } => {
                    if let Some(ln) = val_local_origin.get(target) { field_loaded.insert(ln.clone()); }
                }
                MirInst::FieldStore { target, .. } => mark_mut_val(target, &mut mutated),
                MirInst::Call { callee, args, .. } => {
                    if !is_guaranteed_kir_readonly_call(callee, sigs) {
                        for a in args { mark_mut_val(a, &mut mutated); }
                    }
                }
                MirInst::MethodCall { receiver, method, args, inout_slot, inout_field, .. } => {
                    if let Some(s) = inout_slot { mutated.insert(s.clone()); }
                    if let Some((s, _)) = inout_field { mutated.insert(s.clone()); }
                    if !matches!(method.as_str(), "len" | "is_empty" | "byte_at") {
                        mark_mut_val(receiver, &mut mutated);
                        for a in args { mark_mut_val(a, &mut mutated); }
                    }
                }
                _ => {}
            }
        }
    }
    field_loaded
        .into_iter()
        .filter(|ln| !mutated.contains(ln))
        .collect()
}

/// Fail-closed analysis identifying `inout` `List` parameters that are exclusively indexed
/// (`LoadIndex` / `StoreIndex` / `len` / `is_empty`) inside `f` without ever being reassigned,
/// resized (`push`/`pop`/`clear`), aliased, or passed to another function.
///
/// For these parameters (e.g., `pdq_partition_block`, `insertion_sort_range`, `heapsort_sift_down`),
/// calling `@kova_taut_ensure_unique` ONCE at function entry guarantees `rc == 1` and a fixed
/// buffer pointer for the entire function body — eliminating every per-iteration `rc == 1` check,
/// COW slow branch, and `inout` slot reload!
pub(crate) fn compute_entry_unique_inout_lists(
    f: &MirFunction,
    local_ty_names: &BTreeMap<String, String>,
    val_local_origin: &BTreeMap<MirVal, String>,
    flat_pod_enabled: &BTreeSet<String>,
    escaping_locals: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    if !uses_taut_rt {
        return out;
    }
    let mut candidates: BTreeSet<String> = BTreeSet::new();
    for &pi in &f.inout_params {
        if let Some((pname, _)) = f.params.get(pi) {
            if escaping_locals.contains(pname) {
                continue;
            }
            if let Some(tn) = local_ty_names.get(pname) {
                let is_list = is_known_list_ty_name(Some(tn.as_str()))
                    || flat_pod_list_words_if_enabled(Some(tn.as_str()), flat_pod_enabled, meta)
                        .is_some();
                if is_list {
                    candidates.insert(pname.clone());
                }
            }
        }
    }
    if candidates.is_empty() {
        return out;
    }

    let mut disqualified: BTreeSet<String> = BTreeSet::new();
    let mut has_store_index: BTreeSet<String> = BTreeSet::new();
    for pairs in f.call_inout_writebacks.values() {
        for (_, ln) in pairs {
            disqualified.insert(ln.clone());
        }
    }
    let check_disq = |v: &MirVal, disq: &mut BTreeSet<String>| {
        if let Some(ln) = val_local_origin.get(v) {
            disq.insert(ln.clone());
        }
    };

    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::StoreLocal { name, val } => {
                    disqualified.insert(name.clone());
                    check_disq(val, &mut disqualified);
                }
                MirInst::StoreIndex { target, index, val, .. } => {
                    if candidates.contains(target) {
                        has_store_index.insert(target.clone());
                    }
                    check_disq(index, &mut disqualified);
                    check_disq(val, &mut disqualified);
                }
                MirInst::LoadIndex { target: _, index, .. } => {
                    check_disq(index, &mut disqualified);
                }
                MirInst::AllocTuple { elems, .. } | MirInst::AllocList { elems, .. } => {
                    for e in elems {
                        check_disq(e, &mut disqualified);
                    }
                }
                MirInst::AllocRecord { fields, .. } => {
                    for (_, fv) in fields {
                        check_disq(fv, &mut disqualified);
                    }
                }
                MirInst::AllocEnum { fields, .. } => {
                    for fv in fields {
                        check_disq(fv, &mut disqualified);
                    }
                }
                MirInst::FieldLoad { target, .. }
                | MirInst::TupleLoad { target, .. }
                | MirInst::EnumTagEq { target, .. }
                | MirInst::EnumFieldLoad { target, .. } => {
                    check_disq(target, &mut disqualified);
                }
                MirInst::FieldStore { target, val, .. } => {
                    check_disq(target, &mut disqualified);
                    check_disq(val, &mut disqualified);
                }
                MirInst::MemLoad { ptr, .. } => check_disq(ptr, &mut disqualified),
                MirInst::MemStore { ptr, val, .. } => {
                    check_disq(ptr, &mut disqualified);
                    check_disq(val, &mut disqualified);
                }
                MirInst::UnaryOp { operand, .. } | MirInst::CastInt { operand, .. } => {
                    check_disq(operand, &mut disqualified);
                }
                MirInst::BinOp { lhs, rhs, .. } => {
                    check_disq(lhs, &mut disqualified);
                    check_disq(rhs, &mut disqualified);
                }
                MirInst::Call { callee, args, .. } => {
                    if !(matches!(callee.as_str(), "len" | "is_empty") && args.len() == 1) {
                        for a in args {
                            check_disq(a, &mut disqualified);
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
                    if let Some(s) = inout_slot {
                        disqualified.insert(s.clone());
                    }
                    if !(matches!(method.as_str(), "len" | "is_empty") && args.is_empty()) {
                        check_disq(receiver, &mut disqualified);
                        for a in args {
                            check_disq(a, &mut disqualified);
                        }
                    }
                }
                _ => {}
            }
        }
        match &bb.term {
            MirTerminator::Return(Some(rv)) => check_disq(rv, &mut disqualified),
            MirTerminator::Jump { args, .. } => {
                for a in args {
                    check_disq(a, &mut disqualified);
                }
            }
            MirTerminator::Branch {
                cond,
                then_args,
                else_args,
                ..
            } => {
                check_disq(cond, &mut disqualified);
                for a in then_args.iter().chain(else_args.iter()) {
                    check_disq(a, &mut disqualified);
                }
            }
            _ => {}
        }
    }

    for ln in candidates {
        if has_store_index.contains(&ln) && !disqualified.contains(&ln) {
            out.insert(ln);
        }
    }
    out
}

