//! Static Purity, Flat-POD Soundness, Mutation & Escape Analyses for Kova KIR Lowering.
//!
//! All analyses in this module are strictly fail-closed: any unrecognized instruction,
//! generic container boundary, or aliasing edge conservatively falls back to safe boxed
//! heap representations and unflagged calls.

use super::prep::KovaProgramMeta;
use super::types::*;
pub(crate) use super::validate::{
    MvsCowInfo, compute_live_local_copies, compute_mvs_cow_info, emit_cow_rc_inc,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use taut_mir::{MirFunction, MirInst, MirTerminator, MirVal};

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

fn flat_rec_key_of_list_ty(tn: &str, enabled: &BTreeSet<String>) -> Option<String> {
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
            for bb in &f.blocks {
                for inst in &bb.insts {
                    match inst {
                        MirInst::AllocList { dst, elems } => {
                            for ev in elems {
                                if let Some(r) = val_flat_rec(ev, &enabled) {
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
                        MirInst::AllocEnum { fields, .. } => {
                            for fv in fields {
                                if let Some(r) = val_flat_rec(fv, &enabled) {
                                    to_remove.push(r);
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
                                    if let Some(r) = val_flat_rec(&args[1], &enabled) {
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
                            for a in args {
                                if let Some(r) = val_flat_rec(a, &enabled) {
                                    to_remove.push(r);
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
    let mut len_mutated: BTreeSet<String> = escaping_locals.clone();
    let mut mutated: BTreeSet<String> = escaping_locals.clone();

    for &pi in &f.inout_params {
        if let Some((pname, _)) = f.params.get(pi) {
            len_mutated.insert(pname.clone());
            mutated.insert(pname.clone());
        }
    }
    for pairs in f.call_inout_writebacks.values() {
        for (_, lname) in pairs {
            len_mutated.insert(lname.clone());
            mutated.insert(lname.clone());
        }
    }

    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::StoreLocal { name, .. } => {
                    let c = store_counts.entry(name.clone()).or_insert(0);
                    *c += 1;
                    if *c >= 2 {
                        len_mutated.insert(name.clone());
                        mutated.insert(name.clone());
                    }
                }
                MirInst::StoreIndex { target, .. } => {
                    mutated.insert(target.clone());
                }
                MirInst::MethodCall {
                    inout_slot,
                    receiver,
                    method,
                    args,
                    ..
                } => {
                    if let Some(s) = inout_slot {
                        len_mutated.insert(s.clone());
                        mutated.insert(s.clone());
                    }
                    let is_ro = matches!(
                        method.as_str(),
                        "len" | "is_empty" | "byte_at" | "wrapping_add" | "wrapping_sub" | "wrapping_mul"
                    );
                    if !is_ro {
                        if let Some(ln) = val_local_origin.get(receiver) {
                            len_mutated.insert(ln.clone());
                            mutated.insert(ln.clone());
                        }
                        for a in args {
                            if let Some(ln) = val_local_origin.get(a) {
                                len_mutated.insert(ln.clone());
                                mutated.insert(ln.clone());
                            }
                        }
                    }
                }
                MirInst::Call { callee, args, .. } => {
                    let is_ro = matches!(callee.as_str(), "len" | "is_empty" | "byte_at")
                        || sigs.get(callee).is_some_and(|s| s.is_pure_readonly)
                        || is_readonly_rt_sym(callee);
                    if !is_ro {
                        for a in args {
                            if let Some(ln) = val_local_origin.get(a) {
                                len_mutated.insert(ln.clone());
                                mutated.insert(ln.clone());
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    (mutated, len_mutated)
}

/// Fail-closed intra-procedural escape analysis for stack-promoting non-escaping `AllocRecord`s
/// and flat-POD `LoadIndex` temporaries even when `uses_taut_rt == true`.
///
/// Guarantees a stack slot is NEVER returned, stored into a heap aggregate/boxed container,
/// passed to an external/user call, or aliased into a second local variable across iterations.
pub(crate) fn compute_escaped_vals(
    f: &MirFunction,
    val_ty_names: &BTreeMap<MirVal, String>,
    local_ty_names: &BTreeMap<String, String>,
    flat_pod_enabled: &BTreeSet<String>,
    escaping_locals: &BTreeSet<String>,
    inout_param_map: &BTreeMap<String, usize>,
) -> BTreeSet<MirVal> {
    let mut escaped_vals: BTreeSet<MirVal> = BTreeSet::new();
    let mut escaped_locals: BTreeSet<String> = escaping_locals.clone();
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
                MirInst::AllocEnum { fields, .. } => {
                    for fv in fields {
                        escaped_vals.insert(*fv);
                    }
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
                MirInst::Call { callee, args, .. } => {
                    if callee == "push" && args.len() == 2 && is_flat_list_val(&args[0]) {
                        escaped_vals.insert(args[0]);
                    } else {
                        for a in args {
                            escaped_vals.insert(*a);
                        }
                    }
                }
                MirInst::MethodCall {
                    receiver,
                    method,
                    args,
                    ..
                } => {
                    escaped_vals.insert(*receiver);
                    if !(method == "push" && args.len() == 1 && is_flat_list_val(receiver)) {
                        for a in args {
                            escaped_vals.insert(*a);
                        }
                    }
                }
                MirInst::BinOp { op, lhs, rhs, .. }
                    if matches!(op.as_str(), "Eq" | "Ne" | "Concat") =>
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
                escaped_vals.insert(*rv);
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
                    }
                    MirInst::StoreLocal { name, val } => {
                        if escaped_locals.contains(name) && escaped_vals.insert(*val) {
                            changed = true;
                        }
                    }
                    MirInst::FieldStore { dst, target, .. } => {
                        if escaped_vals.contains(dst) && escaped_vals.insert(*target) {
                            changed = true;
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    escaped_vals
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
    let entry_bb_id = f.blocks.first().map(|b| b.id);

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
        for inst in &bb.insts {
            match inst {
                MirInst::StoreLocal { name, val } => {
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
                MirInst::LoadIndex { target: _, index, .. } => {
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
                MirInst::Call { callee, args, .. } => {
                    if matches!(callee.as_str(), "len" | "is_empty") && args.len() == 1 {
                        // Read-only length query does not alias or share the list!
                    } else if callee == "push" && args.len() == 2 {
                        // `args[0]` allowed only if its result is stored back into the SAME local;
                        // checked after the loop via `push_dst_stored_to_self`!
                        check_disqualify_val(&args[1], &mut disqualified);
                    } else {
                        for a in args {
                            check_disqualify_val(a, &mut disqualified);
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
                        if method != "push" {
                            disqualified.insert(s.clone());
                        }
                    }
                    if matches!(method.as_str(), "len" | "is_empty") && args.is_empty() {
                        // Read-only length query!
                    } else if method == "push" && args.len() == 1 {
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
        if n_fresh == 1 && fresh_stores_in_entry.get(&ln).copied().unwrap_or(0) == 1 {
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
                    let is_ro = sigs.get(callee).is_some_and(|s| s.is_pure_readonly)
                        || is_readonly_rt_sym(callee)
                        || matches!(
                            callee.as_str(),
                            "len"
                                | "is_empty"
                                | "byte_at"
                                | "simd_bytes_cmpeq_mask16"
                                | "ctz"
                                | "clz"
                        );
                    if !is_ro {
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

/// Identify flat-POD `LoadIndex` instructions (`let o = xs[j]`) whose fields are ONLY read via
/// `FieldLoad` within the SAME basic block strictly before any mutation to `xs` or any side-effecting
/// call — allowing zero-copy direct pointer borrowing (`&xs[j]`) with ZERO stack slot or dead stores!
pub(crate) fn compute_borrowed_flat_loads(
    f: &MirFunction,
    val_ty_names: &BTreeMap<MirVal, String>,
    flat_pod_enabled: &BTreeSet<String>,
    escaped_vals: &BTreeSet<MirVal>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
) -> BTreeSet<MirVal> {
    let mut borrowed = BTreeSet::new();
    if !uses_taut_rt || flat_pod_enabled.is_empty() {
        return borrowed;
    }

    // Count across ALL blocks which blocks touch each local variable and each MirVal
    let mut local_blocks: BTreeMap<String, BTreeSet<taut_mir::BlockId>> = BTreeMap::new();
    let mut val_blocks: BTreeMap<MirVal, BTreeSet<taut_mir::BlockId>> = BTreeMap::new();
    let mut mark_val = |v: MirVal, bid: taut_mir::BlockId| {
        val_blocks.entry(v).or_default().insert(bid);
    };
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::LoadLocal { name, .. } | MirInst::AddrOfLocal { name, .. } => {
                    local_blocks.entry(name.clone()).or_default().insert(bb.id);
                }
                MirInst::StoreLocal { name, val } => {
                    local_blocks.entry(name.clone()).or_default().insert(bb.id);
                    mark_val(*val, bb.id);
                }
                MirInst::FieldLoad { target, .. }
                | MirInst::TupleLoad { target, .. }
                | MirInst::EnumTagEq { target, .. }
                | MirInst::EnumFieldLoad { target, .. } => mark_val(*target, bb.id),
                MirInst::FieldStore { target, val, .. } => {
                    mark_val(*target, bb.id);
                    mark_val(*val, bb.id);
                }
                MirInst::LoadIndex { target, index, .. } => {
                    mark_val(*target, bb.id);
                    mark_val(*index, bb.id);
                }
                MirInst::StoreIndex { target, index, val, .. } => {
                    local_blocks.entry(target.clone()).or_default().insert(bb.id);
                    mark_val(*index, bb.id);
                    mark_val(*val, bb.id);
                }
                MirInst::AllocTuple { elems, .. } | MirInst::AllocList { elems, .. } => {
                    for e in elems {
                        mark_val(*e, bb.id);
                    }
                }
                MirInst::AllocRecord { fields, .. } => {
                    for (_, fv) in fields {
                        mark_val(*fv, bb.id);
                    }
                }
                MirInst::AllocEnum { fields, .. } => {
                    for fv in fields {
                        mark_val(*fv, bb.id);
                    }
                }
                MirInst::MemLoad { ptr, .. } => mark_val(*ptr, bb.id),
                MirInst::MemStore { ptr, val, .. } => {
                    mark_val(*ptr, bb.id);
                    mark_val(*val, bb.id);
                }
                MirInst::UnaryOp { operand, .. } | MirInst::CastInt { operand, .. } => {
                    mark_val(*operand, bb.id);
                }
                MirInst::BinOp { lhs, rhs, .. } => {
                    mark_val(*lhs, bb.id);
                    mark_val(*rhs, bb.id);
                }
                MirInst::Call { args, .. } => {
                    for a in args {
                        mark_val(*a, bb.id);
                    }
                }
                MirInst::MethodCall { receiver, args, .. } => {
                    mark_val(*receiver, bb.id);
                    for a in args {
                        mark_val(*a, bb.id);
                    }
                }
                _ => {}
            }
        }
        match &bb.term {
            MirTerminator::Return(Some(v)) => mark_val(*v, bb.id),
            MirTerminator::Jump { args, .. } => {
                for a in args {
                    mark_val(*a, bb.id);
                }
            }
            MirTerminator::Branch {
                cond,
                then_args,
                else_args,
                ..
            } => {
                mark_val(*cond, bb.id);
                for a in then_args.iter().chain(else_args.iter()) {
                    mark_val(*a, bb.id);
                }
            }
            _ => {}
        }
    }

    for bb in &f.blocks {
        for (ii, inst) in bb.insts.iter().enumerate() {
            let MirInst::LoadIndex { dst, target, .. } = inst else {
                continue;
            };
            if escaped_vals.contains(dst) {
                continue;
            }
            let ttn = val_ty_names.get(target).map(String::as_str);
            if flat_pod_list_words_if_enabled(ttn, flat_pod_enabled, meta).is_none() {
                continue;
            }
            // Must only be referenced inside this single basic block
            if val_blocks
                .get(dst)
                .is_some_and(|bs| bs.iter().any(|&b| b != bb.id))
            {
                continue;
            }
            let mut alias_local: Option<String> = None;
            let mut loaded_aliases: BTreeSet<MirVal> = BTreeSet::new();
            let mut last_use_idx = ii;
            let mut ok = true;
            let mut saw_mutation = false;

            for (k, later) in bb.insts.iter().enumerate().skip(ii + 1) {
                match later {
                    MirInst::StoreLocal { name, val } if val == dst => {
                        if alias_local.is_some() || saw_mutation {
                            ok = false;
                            break;
                        }
                        // Ensure this local isn't used in any other block or overwritten later before use
                        if local_blocks
                            .get(name)
                            .is_some_and(|bs| bs.iter().any(|&b| b != bb.id))
                        {
                            ok = false;
                            break;
                        }
                        alias_local = Some(name.clone());
                        last_use_idx = k;
                    }
                    MirInst::LoadLocal { dst: ldst, name, .. }
                        if alias_local.as_deref() == Some(name.as_str()) =>
                    {
                        if saw_mutation {
                            ok = false;
                            break;
                        }
                        loaded_aliases.insert(*ldst);
                        last_use_idx = k;
                    }
                    MirInst::FieldLoad { target: ft, .. }
                        if ft == dst || loaded_aliases.contains(ft) =>
                    {
                        if saw_mutation {
                            ok = false;
                            break;
                        }
                        last_use_idx = k;
                    }
                    MirInst::StoreLocal { name, .. }
                        if alias_local.as_deref() == Some(name.as_str()) =>
                    {
                        // Reassigned; stop tracking `alias_local` after this point
                        alias_local = None;
                    }
                    MirInst::StoreIndex { .. } | MirInst::MemStore { .. } => {
                        saw_mutation = true;
                    }
                    MirInst::Call { callee, args, .. } => {
                        if args.iter().any(|a| a == dst || loaded_aliases.contains(a)) {
                            ok = false;
                            break;
                        }
                        if !matches!(
                            callee.as_str(),
                            "len"
                                | "is_empty"
                                | "wrapping_add"
                                | "wrapping_sub"
                                | "wrapping_mul"
                                | "__i__Int__Ord__cmp"
                        ) {
                            saw_mutation = true;
                        }
                    }
                    MirInst::MethodCall {
                        receiver,
                        method,
                        args,
                        ..
                    } => {
                        if receiver == dst
                            || loaded_aliases.contains(receiver)
                            || args.iter().any(|a| a == dst || loaded_aliases.contains(a))
                        {
                            ok = false;
                            break;
                        }
                        if !matches!(
                            method.as_str(),
                            "len"
                                | "is_empty"
                                | "wrapping_add"
                                | "wrapping_sub"
                                | "wrapping_mul"
                        ) {
                            saw_mutation = true;
                        }
                    }
                    _ => {}
                }
            }
            // Verify no alias local load leaked into terminator or another block
            if ok && last_use_idx >= ii {
                let mut leaked = false;
                for la in &loaded_aliases {
                    if val_blocks
                        .get(la)
                        .is_some_and(|bs| bs.iter().any(|&b| b != bb.id))
                    {
                        leaked = true;
                        break;
                    }
                }
                if !leaked {
                    borrowed.insert(*dst);
                }
            }
        }
    }
    borrowed
}

/// Module-wide fail-closed analysis deciding which compact scalar element types
/// (`Int8`/`UInt8` -> 1B `TAG_BYTES=10`, `Int16`/`UInt16` -> 2B `TAG_LIST_FLAT_2=20`,
/// `Int32`/`UInt32` -> 4B `TAG_LIST_FLAT_4=19`) can safely use contiguous packed storage.
pub(crate) fn compute_flat_i32_enabled(
    funcs: &[&MirFunction],
    inferred_funcs: &[(
        BTreeMap<MirVal, KirScalar>,
        BTreeMap<String, KirScalar>,
        BTreeMap<MirVal, String>,
        BTreeMap<String, String>,
    )],
    sigs: &BTreeMap<String, FnSig>,
    uses_taut_rt: bool,
) -> BTreeSet<String> {
    let mut enabled: BTreeSet<String> = BTreeSet::new();
    if !uses_taut_rt {
        return enabled;
    }
    let elem_key = |tn: &str, en: &BTreeSet<String>| -> Option<String> {
        let elem = extract_generic_arg(tn, "List", 0)?;
        if en.contains(&elem) { Some(elem) } else { None }
    };
    let all_compact: BTreeSet<String> = [
        "Int8".to_string(),
        "UInt8".to_string(),
        "Int16".to_string(),
        "UInt16".to_string(),
        "Int32".to_string(),
        "UInt32".to_string(),
    ]
    .into_iter()
    .collect();
    for (_, _, val_ty_names, local_ty_names) in inferred_funcs {
        for tn in val_ty_names.values().chain(local_ty_names.values()) {
            if let Some(k) = elem_key(tn, &all_compact) {
                enabled.insert(k);
            }
        }
    }
    if enabled.is_empty() {
        return enabled;
    }

    let mut changed = true;
    while changed && !enabled.is_empty() {
        changed = false;
        let mut to_remove: Vec<String> = Vec::new();
        for (fi, f) in funcs.iter().enumerate() {
            let (val_tys, _, val_ty_names, local_ty_names) = &inferred_funcs[fi];
            let val_k = |v: &MirVal, en: &BTreeSet<String>| -> Option<String> {
                val_ty_names.get(v).and_then(|tn| elem_key(tn, en))
            };
            for bb in &f.blocks {
                for inst in &bb.insts {
                    match inst {
                        MirInst::StoreLocal { name, val } => {
                            if let Some(lk) = local_ty_names.get(name).and_then(|tn| elem_key(tn, &enabled)) {
                                if val_k(val, &enabled).as_deref() != Some(lk.as_str()) {
                                    to_remove.push(lk);
                                }
                            } else if let Some(vk) = val_k(val, &enabled) {
                                // Flowing a `List[Int32]` into an untyped local disqualifies!
                                to_remove.push(vk);
                            }
                        }
                        MirInst::LoadIndex { dst, target, .. } => {
                            if let Some(k) = val_k(target, &enabled) {
                                if val_tys.get(dst).copied() != Some(KirScalar::I64) {
                                    to_remove.push(k);
                                }
                            }
                        }
                        MirInst::StoreIndex { target, val, .. } => {
                            if let Some(k) = local_ty_names.get(target).and_then(|tn| elem_key(tn, &enabled)) {
                                if val_tys.get(val).copied() != Some(KirScalar::I64) {
                                    to_remove.push(k);
                                }
                            }
                        }
                        MirInst::BinOp { lhs, rhs, .. } => {
                            if let Some(k) = val_k(lhs, &enabled) { to_remove.push(k); }
                            if let Some(k) = val_k(rhs, &enabled) { to_remove.push(k); }
                        }
                        MirInst::Call { dst, callee, args, .. } => {
                            let is_builtin_ok =
                                matches!(callee.as_str(), "len" | "is_empty" | "list_pop_shrink" | "list_clear")
                                    && args.len() == 1
                                || (callee == "push" && args.len() == 2)
                                || (matches!(callee.as_str(), "list_filled" | "List.filled") && args.len() == 2);
                            if is_builtin_ok {
                                if callee == "push" {
                                    if let Some(k) = val_k(&args[1], &enabled) {
                                        to_remove.push(k);
                                    }
                                    if let Some(k) = val_k(&args[0], &enabled) {
                                        if val_tys.get(&args[1]).copied() != Some(KirScalar::I64) {
                                            to_remove.push(k);
                                        }
                                    }
                                } else if matches!(callee.as_str(), "list_filled" | "List.filled") {
                                    if let Some(k) = val_k(&args[1], &enabled) {
                                        to_remove.push(k);
                                    }
                                }
                            } else if let Some(csig) = sigs.get(callee) {
                                for (ai, a) in args.iter().enumerate() {
                                    if let Some(k) = val_k(a, &enabled) {
                                        let p_ok = csig
                                            .param_ty_names
                                            .get(ai)
                                            .and_then(|ptn| elem_key(ptn, &enabled))
                                            .as_deref()
                                            == Some(k.as_str());
                                        if !p_ok {
                                            to_remove.push(k);
                                        }
                                    }
                                }
                                if let Some(k) = val_k(dst, &enabled) {
                                    let ret_ok = elem_key(&csig.ret_ty_name, &enabled).as_deref()
                                        == Some(k.as_str());
                                    if !ret_ok {
                                        to_remove.push(k);
                                    }
                                }
                            } else {
                                // `list_data_ptr`, `list_elem_stride`, `__mir_slice`, extern "C", etc.: fail closed!
                                for a in args {
                                    if let Some(k) = val_k(a, &enabled) {
                                        to_remove.push(k);
                                    }
                                }
                                if let Some(k) = val_k(dst, &enabled) {
                                    to_remove.push(k);
                                }
                            }
                        }
                        MirInst::MethodCall { dst, receiver, method, args, .. } => {
                            let recv_k = val_k(receiver, &enabled);
                            if let Some(k) = &recv_k {
                                let ok = matches!(method.as_str(), "len" | "is_empty" | "pop" | "clear")
                                    || (method == "push"
                                        && args.len() == 1
                                        && val_tys.get(&args[0]).copied() == Some(KirScalar::I64));
                                if !ok {
                                    // Check if a typed monomorphized method signature matches `List[Int32]`/`List[UInt32]`
                                    let recv_tn = val_ty_names.get(receiver).map(String::as_str);
                                    let resolved_ok = resolve_method_sig(sigs, recv_tn, method).is_some_and(|msig| {
                                        msig.param_ty_names
                                            .first()
                                            .and_then(|ptn| elem_key(ptn, &enabled))
                                            .as_deref()
                                            == Some(k.as_str())
                                    });
                                    if !resolved_ok {
                                        to_remove.push(k.clone());
                                    }
                                }
                            }
                            for a in args {
                                if let Some(k) = val_k(a, &enabled) {
                                    to_remove.push(k);
                                }
                            }
                            if recv_k.is_none() {
                                if let Some(k) = val_k(dst, &enabled) {
                                    to_remove.push(k);
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        for k in to_remove {
            if enabled.remove(&k) {
                changed = true;
            }
        }
    }
    enabled
}

/// Emit `LoadIndex` for a 1-, 2-, or 4-byte packed scalar list (`Int8`/`UInt8`, `Int16`/`UInt16`, `Int32`/`UInt32`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_flat_scalar_load_index(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    split_counter: &mut usize,
    bb_id: u32,
    dst: MirVal,
    treg: &str,
    ireg: &str,
    spec: FlatScalarSpec,
    proved_in_bounds: bool,
    len_is_inv: bool,
) {
    if !proved_in_bounds {
        let sid = *split_counter;
        *split_counter += 1;
        let c16 = next_tmp("c16");
        let lp = next_tmp("lp");
        let ln = next_tmp("ln");
        let oob = next_tmp("oob");
        let ok_lbl = format!("fsg_ok_{}_{}", bb_id, sid);
        let oob_lbl = format!("fsg_oob_{}_{}", bb_id, sid);
        let ld_op = if len_is_inv { "load.invariant.i64" } else { "load.i64" };
        let _ = writeln!(body_out, "    {} = const.i64 16", c16);
        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", lp, treg, c16);
        let _ = writeln!(body_out, "    {} = {} {}, align 8", ln, ld_op, lp);
        let _ = writeln!(body_out, "    {} = icmp.uge.i1 {}, {}", oob, ireg, ln);
        let _ = writeln!(body_out, "    br.cold {}, {}(), {}()", oob, oob_lbl, ok_lbl);
        let _ = writeln!(body_out, "{}():", oob_lbl);
        let _ = writeln!(body_out, "    trap 2");
        let _ = writeln!(body_out, "{}():", ok_lbl);
    }
    let c40 = next_tmp("c40");
    let data = next_tmp("fsd");
    let ep = next_tmp("fsp");
    let raw = next_tmp("fsv");
    let ext_op = if spec.is_signed { "sext" } else { "zext" };
    let _ = writeln!(body_out, "    {} = const.i64 40", c40);
    let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", data, treg, c40);
    if spec.shift == 0 {
        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", ep, data, ireg);
    } else {
        let cs = next_tmp("fcs");
        let sh = next_tmp("fsh");
        let _ = writeln!(body_out, "    {} = const.i64 {}", cs, spec.shift);
        let _ = writeln!(body_out, "    {} = shl.i64 {}, {}", sh, ireg, cs);
        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", ep, data, sh);
    }
    let _ = writeln!(
        body_out,
        "    {} = load.{} {}, align {}",
        raw, spec.kir_ty, ep, spec.align
    );
    let _ = writeln!(body_out, "    {} = {}.i64 {}", reg_name(dst), ext_op, raw);
}

/// Emit `StoreIndex` for a 1-, 2-, or 4-byte packed scalar list (`Int8`/`UInt8`, `Int16`/`UInt16`, `Int32`/`UInt32`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_flat_scalar_store_index(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    microkernels: &mut super::microkernel::MicrokernelSet,
    split_counter: &mut usize,
    bb_id: u32,
    sreg: &str,
    cur_p: &str,
    ireg: &str,
    val_reg: &str,
    spec: FlatScalarSpec,
    proved_in_bounds: bool,
    len_is_inv: bool,
    is_unique_owned: bool,
) {
    let emit_store_elem = |out: &mut String, nt: &mut dyn FnMut(&str) -> String| {
        let c40 = nt("c40");
        let data = nt("fsd");
        let ep = nt("fsp");
        let vt = nt("fsv");
        let _ = writeln!(out, "    {} = const.i64 40", c40);
        let _ = writeln!(out, "    {} = ptr_add.ptr<as0> {}, {}", data, cur_p, c40);
        if spec.shift == 0 {
            let _ = writeln!(out, "    {} = ptr_add.ptr<as0> {}, {}", ep, data, ireg);
        } else {
            let cs = nt("fcs");
            let sh = nt("fsh");
            let _ = writeln!(out, "    {} = const.i64 {}", cs, spec.shift);
            let _ = writeln!(out, "    {} = shl.i64 {}, {}", sh, ireg, cs);
            let _ = writeln!(out, "    {} = ptr_add.ptr<as0> {}, {}", ep, data, sh);
        }
        let _ = writeln!(out, "    {} = trunc.{} {}", vt, spec.kir_ty, val_reg);
        let _ = writeln!(out, "    store {}, {}, align {}", ep, vt, spec.align);
    };
    if is_unique_owned {
        if !proved_in_bounds {
            let sid = *split_counter;
            *split_counter += 1;
            let ok_lbl = format!("fss_ok_{}_{}", bb_id, sid);
            let oob_lbl = format!("fss_oob_{}_{}", bb_id, sid);
            let c16 = next_tmp("c16");
            let lp = next_tmp("lp");
            let ln = next_tmp("ln");
            let oob = next_tmp("oob");
            let ld_op = if len_is_inv { "load.invariant.i64" } else { "load.i64" };
            let _ = writeln!(body_out, "    {} = const.i64 16", c16);
            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", lp, cur_p, c16);
            let _ = writeln!(body_out, "    {} = {} {}, align 8", ln, ld_op, lp);
            let _ = writeln!(body_out, "    {} = icmp.uge.i1 {}, {}", oob, ireg, ln);
            let _ = writeln!(body_out, "    br.cold {}, {}(), {}()", oob, oob_lbl, ok_lbl);
            let _ = writeln!(body_out, "{}():", oob_lbl);
            let _ = writeln!(body_out, "    trap 2");
            let _ = writeln!(body_out, "{}():", ok_lbl);
        }
        emit_store_elem(body_out, next_tmp);
    } else {
        let cold_sym = microkernels.require(spec.cold_set());
        let sid = *split_counter;
        *split_counter += 1;
        let fast_lbl = format!("fss_fast_{}_{}", bb_id, sid);
        let slow_lbl = format!("fss_slow_{}_{}", bb_id, sid);
        let done_lbl = format!("fss_done_{}_{}", bb_id, sid);
        let rc = next_tmp("rc");
        let c1 = next_tmp("c_uniq");
        let not_u = next_tmp("notu");
        let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", rc, cur_p);
        let _ = writeln!(body_out, "    {} = const.i64 4294967297", c1);
        let _ = writeln!(body_out, "    {} = icmp.ne.i1 {}, {}", not_u, rc, c1);
        if proved_in_bounds {
            let _ = writeln!(body_out, "    br.cold {}, {}(), {}()", not_u, slow_lbl, fast_lbl);
        } else {
            let c16 = next_tmp("c16");
            let lp = next_tmp("lp");
            let ln = next_tmp("ln");
            let oob = next_tmp("oob");
            let need_slow = next_tmp("nslow");
            let ld_op = if len_is_inv { "load.invariant.i64" } else { "load.i64" };
            let _ = writeln!(body_out, "    {} = const.i64 16", c16);
            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", lp, cur_p, c16);
            let _ = writeln!(body_out, "    {} = {} {}, align 8", ln, ld_op, lp);
            let _ = writeln!(body_out, "    {} = icmp.uge.i1 {}, {}", oob, ireg, ln);
            let _ = writeln!(body_out, "    {} = or.i1 {}, {}", need_slow, not_u, oob);
            let _ = writeln!(body_out, "    br.cold {}, {}(), {}()", need_slow, slow_lbl, fast_lbl);
        }
        let _ = writeln!(body_out, "{}():", fast_lbl);
        emit_store_elem(body_out, next_tmp);
        let _ = writeln!(body_out, "    jmp {}()", done_lbl);
        let _ = writeln!(body_out, "{}():", slow_lbl);
        let upd_p = next_tmp("updp");
        let _ = writeln!(
            body_out,
            "    {} = call.ptr<as0> @{}({}, {}, {})",
            upd_p, cold_sym, cur_p, ireg, val_reg
        );
        let _ = writeln!(body_out, "    store {}, {}, align 8", sreg, upd_p);
        let _ = writeln!(body_out, "    jmp {}()", done_lbl);
        let _ = writeln!(body_out, "{}():", done_lbl);
    }
}

/// Emit `StoreIndex` for a standard 8-byte `List[T]` (`TAG_LIST = 4`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_std_list_store_index(
    body_out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    next_tmp: &mut dyn FnMut(&str) -> String,
    microkernels: &mut super::microkernel::MicrokernelSet,
    split_counter: &mut usize,
    bb_id: u32,
    sreg: &str,
    cur_p: &str,
    ireg: &str,
    val: MirVal,
    vty: KirScalar,
    proved_in_bounds: bool,
    len_is_inv: bool,
    is_unique_owned: bool,
    drop_rec_cow: Option<(Option<String>, u64)>,
) {
    let (cold_name, val_coerced) = match vty {
        KirScalar::Ptr => ("__kova_cold_index_set_ptr", reg_name(val)),
        KirScalar::F64 => ("__kova_cold_index_set_f64", reg_name(val)),
        KirScalar::I1 => {
            let z = next_tmp("bz");
            let _ = writeln!(body_out, "    {} = zext.i64 {}", z, reg_name(val));
            ("__kova_cold_index_set_i64", z)
        }
        KirScalar::I64 => ("__kova_cold_index_set_i64", reg_name(val)),
    };
    if is_unique_owned {
        if !proved_in_bounds {
            let sid = *split_counter;
            *split_counter += 1;
            let ok_lbl = format!("lset_ok_{}_{}", bb_id, sid);
            let oob_lbl = format!("lset_oob_{}_{}", bb_id, sid);
            let c16 = next_tmp("c16");
            let lp = next_tmp("lp");
            let ln = next_tmp("ln");
            let oob = next_tmp("oob");
            let ld_op = if len_is_inv { "load.invariant.i64" } else { "load.i64" };
            let _ = writeln!(body_out, "    {} = const.i64 16", c16);
            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", lp, cur_p, c16);
            let _ = writeln!(body_out, "    {} = {} {}, align 8", ln, ld_op, lp);
            let _ = writeln!(body_out, "    {} = icmp.uge.i1 {}, {}", oob, ireg, ln);
            let _ = writeln!(body_out, "    br.cold {}, {}(), {}()", oob, oob_lbl, ok_lbl);
            let _ = writeln!(body_out, "{}():", oob_lbl);
            let _ = writeln!(body_out, "    trap 2");
            let _ = writeln!(body_out, "{}():", ok_lbl);
        }
        let c40 = next_tmp("c40");
        let data = next_tmp("ldata");
        let c3 = next_tmp("c3");
        let sh = next_tmp("lsh");
        let ep = next_tmp("lep");
        let _ = writeln!(body_out, "    {} = const.i64 40", c40);
        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", data, cur_p, c40);
        let _ = writeln!(body_out, "    {} = const.i64 3", c3);
        let _ = writeln!(body_out, "    {} = shl.i64 {}, {}", sh, ireg, c3);
        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", ep, data, sh);
        if let Some((ref parent_rec, mask)) = drop_rec_cow {
            super::validate::emit_drop_exclusive_rec_cows(
                body_out,
                extern_decls,
                next_tmp,
                parent_rec.as_deref(),
                &ep,
                &val_coerced,
                mask,
            );
        }
        let _ = writeln!(body_out, "    store {}, {}, align 8", ep, val_coerced);
    } else {
        let cold_sym = microkernels.require(cold_name);
        let sid = *split_counter;
        *split_counter += 1;
        let fast_lbl = format!("lset_fast_{}_{}", bb_id, sid);
        let slow_lbl = format!("lset_slow_{}_{}", bb_id, sid);
        let done_lbl = format!("lset_done_{}_{}", bb_id, sid);
        let rc = next_tmp("rc");
        let c1 = next_tmp("c_uniq");
        let not_u = next_tmp("notu");
        let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", rc, cur_p);
        let _ = writeln!(body_out, "    {} = const.i64 4294967297", c1);
        let _ = writeln!(body_out, "    {} = icmp.ne.i1 {}, {}", not_u, rc, c1);
        if proved_in_bounds {
            let _ = writeln!(body_out, "    br.cold {}, {}(), {}()", not_u, slow_lbl, fast_lbl);
        } else {
            let c16 = next_tmp("c16");
            let lp = next_tmp("lp");
            let ln = next_tmp("ln");
            let oob = next_tmp("oob");
            let need_slow = next_tmp("nslow");
            let ld_op = if len_is_inv { "load.invariant.i64" } else { "load.i64" };
            let _ = writeln!(body_out, "    {} = const.i64 16", c16);
            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", lp, cur_p, c16);
            let _ = writeln!(body_out, "    {} = {} {}, align 8", ln, ld_op, lp);
            let _ = writeln!(body_out, "    {} = icmp.uge.i1 {}, {}", oob, ireg, ln);
            let _ = writeln!(body_out, "    {} = or.i1 {}, {}", need_slow, not_u, oob);
            let _ = writeln!(body_out, "    br.cold {}, {}(), {}()", need_slow, slow_lbl, fast_lbl);
        }
        let _ = writeln!(body_out, "{}():", fast_lbl);
        let c40 = next_tmp("c40");
        let data = next_tmp("ldata");
        let c3 = next_tmp("c3");
        let sh = next_tmp("lsh");
        let ep = next_tmp("lep");
        let _ = writeln!(body_out, "    {} = const.i64 40", c40);
        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", data, cur_p, c40);
        let _ = writeln!(body_out, "    {} = const.i64 3", c3);
        let _ = writeln!(body_out, "    {} = shl.i64 {}, {}", sh, ireg, c3);
        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", ep, data, sh);
        if let Some((ref parent_rec, mask)) = drop_rec_cow {
            super::validate::emit_drop_exclusive_rec_cows(
                body_out,
                extern_decls,
                next_tmp,
                parent_rec.as_deref(),
                &ep,
                &val_coerced,
                mask,
            );
        }
        let _ = writeln!(body_out, "    store {}, {}, align 8", ep, val_coerced);
        let _ = writeln!(body_out, "    jmp {}()", done_lbl);
        let _ = writeln!(body_out, "{}():", slow_lbl);
        let upd_p = next_tmp("updp");
        let _ = writeln!(
            body_out,
            "    {} = call.ptr<as0> @{}({}, {}, {})",
            upd_p, cold_sym, cur_p, ireg, val_coerced
        );
        let _ = writeln!(body_out, "    store {}, {}, align 8", sreg, upd_p);
        let _ = writeln!(body_out, "    jmp {}()", done_lbl);
        let _ = writeln!(body_out, "{}():", done_lbl);
    }
}

/// Emit the outgoing KIR terminator for a fused `BlockChain` (override jump, jump-table `switch`,
/// `jmp`, `br`, `ret` with scope-exit frees, or `unreachable`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_chain_terminator(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    extern_decls: &mut BTreeMap<String, String>,
    switches: &mut usize,
    chain: &super::ssa_opt::BlockChain,
    switch_plans: &BTreeMap<taut_mir::BlockId, SwitchPlan>,
    blk_by_id: &BTreeMap<taut_mir::BlockId, &taut_mir::BasicBlock>,
    val_tys: &BTreeMap<MirVal, KirScalar>,
    val_ty_names: &BTreeMap<MirVal, String>,
    emitted_tys: &BTreeMap<MirVal, KirScalar>,
    slot_regs: &BTreeMap<String, (String, KirScalar)>,
    exit_drops: &BTreeMap<String, taut_mir::perceus::MirOwnKind>,
    exit_drop_liveness: &super::drop_ir::ExitDropLiveness,
    record_drop_graph: &super::drop_ir::RecordDropGraph,
    needed_rec_drop_helpers: &mut BTreeSet<String>,
    val_live_local_copy: &BTreeSet<MirVal>,
    mvs_cow: &MvsCowInfo,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
    sig_ret: KirRet,
    push_loops: &super::containers::UniquePushLoopPlan,
    promoted_push_cur: &BTreeMap<(taut_mir::BlockId, usize), (String, String, String)>,
) {
    let tail_blk = blk_by_id[&chain.tail_block];
    if let Some(ov_target) = chain.override_jump {
        let mut extra_args: Vec<String> = Vec::new();
        if let Some(ploop) = push_loops.by_hdr.get(&ov_target) {
            if push_loops.body_tail_to_hdr.get(&chain.tail_block) == Some(&ov_target) {
                for li in 0..ploop.lists.len() {
                    let (p, l, c) = promoted_push_cur
                        .get(&(ov_target, li))
                        .cloned()
                        .unwrap_or_else(|| {
                            let pl = &ploop.lists[li];
                            (pl.p_param.clone(), pl.len_param.clone(), pl.cap_param.clone())
                        });
                    extra_args.push(p);
                    extra_args.push(l);
                    extra_args.push(c);
                }
            } else {
                extra_args = super::containers::emit_promoted_loop_entry_loads(
                    body_out, next_tmp, ploop, slot_regs,
                );
            }
        }
        let _ = writeln!(body_out, "    jmp {}({})", blk_label(ov_target), extra_args.join(", "));
    } else if let Some(sp) = switch_plans.get(&chain.tail_block) {
        let sreg = coerce_reg(
            body_out,
            &mut |p| next_tmp(p),
            used_bcast,
            reg_name(sp.scrut),
            emitted_tys.get(&sp.scrut).copied().unwrap_or(KirScalar::I64),
            KirScalar::I64,
        );
        let case_parts: Vec<String> = sp
            .cases
            .iter()
            .map(|(cv, tb)| format!("{} => {}()", cv, blk_label(*tb)))
            .collect();
        let _ = writeln!(
            body_out,
            "    switch {}, {}(), [{}]",
            sreg,
            blk_label(sp.default_bb),
            case_parts.join(", ")
        );
        *switches += 1;
    } else {
        match &tail_blk.term {
            MirTerminator::Jump { target, args } => {
                let tparams = blk_by_id.get(target).map(|b| &b.params);
                let mut a = Vec::with_capacity(args.len());
                for (ai, v) in args.iter().enumerate() {
                    let have = emitted_tys.get(v).copied().unwrap_or(KirScalar::I64);
                    let want = tparams
                        .and_then(|ps| ps.get(ai))
                        .and_then(|p| val_tys.get(&p.val).copied())
                        .unwrap_or(have);
                    a.push(coerce_reg(
                        body_out,
                        &mut |p| next_tmp(p),
                        used_bcast,
                        reg_name(*v),
                        have,
                        want,
                    ));
                }
                if let Some(ploop) = push_loops.by_hdr.get(target) {
                    if push_loops.body_tail_to_hdr.get(&chain.tail_block) == Some(target) {
                        for li in 0..ploop.lists.len() {
                            let (p, l, c) = promoted_push_cur
                                .get(&(*target, li))
                                .cloned()
                                .unwrap_or_else(|| {
                                    let pl = &ploop.lists[li];
                                    (pl.p_param.clone(), pl.len_param.clone(), pl.cap_param.clone())
                                });
                            a.push(p);
                            a.push(l);
                            a.push(c);
                        }
                    } else {
                        let extra = super::containers::emit_promoted_loop_entry_loads(
                            body_out, next_tmp, ploop, slot_regs,
                        );
                        a.extend(extra);
                    }
                }
                let _ = writeln!(body_out, "    jmp {}({})", blk_label(*target), a.join(", "));
            }
            MirTerminator::Branch {
                cond,
                then_bb,
                then_args,
                else_bb,
                else_args,
            } => {
                let creg = coerce_reg(
                    body_out,
                    &mut |p| next_tmp(p),
                    used_bcast,
                    reg_name(*cond),
                    emitted_tys.get(cond).copied().unwrap_or(KirScalar::I1),
                    KirScalar::I1,
                );
                let tparams = blk_by_id.get(then_bb).map(|b| &b.params);
                let mut ta = Vec::with_capacity(then_args.len());
                for (ai, v) in then_args.iter().enumerate() {
                    let have = emitted_tys.get(v).copied().unwrap_or(KirScalar::I64);
                    let want = tparams
                        .and_then(|ps| ps.get(ai))
                        .and_then(|p| val_tys.get(&p.val).copied())
                        .unwrap_or(have);
                    ta.push(coerce_reg(
                        body_out,
                        &mut |p| next_tmp(p),
                        used_bcast,
                        reg_name(*v),
                        have,
                        want,
                    ));
                }
                let eparams = blk_by_id.get(else_bb).map(|b| &b.params);
                let mut ea = Vec::with_capacity(else_args.len());
                for (ai, v) in else_args.iter().enumerate() {
                    let have = emitted_tys.get(v).copied().unwrap_or(KirScalar::I64);
                    let want = eparams
                        .and_then(|ps| ps.get(ai))
                        .and_then(|p| val_tys.get(&p.val).copied())
                        .unwrap_or(have);
                    ea.push(coerce_reg(
                        body_out,
                        &mut |p| next_tmp(p),
                        used_bcast,
                        reg_name(*v),
                        have,
                        want,
                    ));
                }
                if let Some(ploop) = push_loops.by_hdr.get(&chain.head_bb) {
                    if *then_bb == ploop.exit_bb {
                        let _ = writeln!(
                            body_out,
                            "    br {}, {}(), {}({})",
                            creg,
                            ploop.exit_flush_lbl,
                            blk_label(*else_bb),
                            ea.join(", ")
                        );
                        super::containers::emit_promoted_loop_exit_flush(
                            body_out, next_tmp, ploop, &ta,
                        );
                    } else if *else_bb == ploop.exit_bb {
                        let _ = writeln!(
                            body_out,
                            "    br {}, {}({}), {}()",
                            creg,
                            blk_label(*then_bb),
                            ta.join(", "),
                            ploop.exit_flush_lbl
                        );
                        super::containers::emit_promoted_loop_exit_flush(
                            body_out, next_tmp, ploop, &ea,
                        );
                    } else {
                        let _ = writeln!(
                            body_out,
                            "    br {}, {}({}), {}({})",
                            creg,
                            blk_label(*then_bb),
                            ta.join(", "),
                            blk_label(*else_bb),
                            ea.join(", ")
                        );
                    }
                } else {
                    let _ = writeln!(
                        body_out,
                        "    br {}, {}({}), {}({})",
                        creg,
                        blk_label(*then_bb),
                        ta.join(", "),
                        blk_label(*else_bb),
                        ea.join(", ")
                    );
                }
            }
            MirTerminator::Return(opt_val) => {
                let emit_exit_frees = |out: &mut String,
                                       nt: &mut dyn FnMut(&str) -> String,
                                       ub: &mut bool,
                                       ext: &mut BTreeMap<String, String>,
                                       needed_drops: &mut BTreeSet<String>,
                                       keep_reg: Option<&str>| {
                    for (lname, kind) in exit_drops {
                        if exit_drop_liveness.is_live_at(tail_blk.id, lname)
                            && let Some((sreg, _)) = slot_regs.get(lname)
                        {
                            super::drop_ir::emit_drop_managed_slot(
                                out,
                                nt,
                                ub,
                                ext,
                                needed_drops,
                                record_drop_graph,
                                sreg,
                                kind,
                                keep_reg,
                            );
                        }
                    }
                };
                match sig_ret {
                    KirRet::Void => {
                        emit_exit_frees(
                            body_out,
                            next_tmp,
                            used_bcast,
                            extern_decls,
                            needed_rec_drop_helpers,
                            None,
                        );
                        let _ = writeln!(body_out, "    ret");
                    }
                    KirRet::Scalar(want_s) => {
                        if let Some(rv) = opt_val {
                            let have = emitted_tys.get(rv).copied().unwrap_or(want_s);
                            let rco = coerce_reg(
                                body_out,
                                &mut |p| next_tmp(p),
                                used_bcast,
                                reg_name(*rv),
                                have,
                                want_s,
                            );
                            // MVS CoW soundness: returning a borrowed container extracted out of a
                            // still-live record/list/tuple/enum (`return rec.items` / `return envs[0]`)
                            // or live local must bump refcount so caller mutations never alias!
                            if uses_taut_rt
                                && want_s == KirScalar::Ptr
                                && (mvs_cow.val_borrowed_extract.contains(rv)
                                    || val_live_local_copy.contains(rv))
                            {
                                emit_cow_rc_inc(
                                    body_out,
                                    extern_decls,
                                    &rco,
                                    val_ty_names.get(rv).map(String::as_str),
                                    flat_pod_enabled,
                                    meta,
                                );
                            }
                            let keep = (want_s == KirScalar::Ptr).then_some(rco.as_str());
                            emit_exit_frees(
                                body_out,
                                next_tmp,
                                used_bcast,
                                extern_decls,
                                needed_rec_drop_helpers,
                                keep,
                            );
                            let _ = writeln!(body_out, "    ret {}", rco);
                        } else {
                            let _ = writeln!(body_out, "    trap 2");
                        }
                    }
                }
            }
            MirTerminator::Unreachable => {
                let _ = writeln!(body_out, "    unreachable");
            }
        }
    }
}
