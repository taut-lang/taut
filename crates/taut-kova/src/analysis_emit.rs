//! Borrowed Flat-POD Loads, Flat Scalar List Lowering & Chain Terminator Emission.
//! Extracted from `analysis.rs` to keep modules concise (`H15`).

use super::analysis::flat_pod_list_words_if_enabled;
use super::prep::KovaProgramMeta;
use super::ssa_promote::{visit_inst_uses, visit_term_uses};
use super::types::*;
use super::validate::{MvsCowInfo, emit_cow_rc_inc};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use taut_mir::{MirFunction, MirInst, MirTerminator, MirVal};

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
) -> (BTreeSet<MirVal>, BTreeSet<MirVal>) {
    let mut borrowed = BTreeSet::new();
    let mut field_targets = BTreeSet::new();
    if !uses_taut_rt || flat_pod_enabled.is_empty() {
        return (borrowed, field_targets);
    }

    // Count across ALL blocks which blocks touch each local variable and each MirVal
    let mut local_blocks: BTreeMap<String, BTreeSet<taut_mir::BlockId>> = BTreeMap::new();
    let mut addr_taken_locals: BTreeSet<String> = BTreeSet::new();
    let mut val_blocks: BTreeMap<MirVal, BTreeSet<taut_mir::BlockId>> = BTreeMap::new();
    let mut mark_val = |v: MirVal, bid: taut_mir::BlockId| {
        val_blocks.entry(v).or_default().insert(bid);
    };
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::LoadLocal { name, .. } => {
                    local_blocks.entry(name.clone()).or_default().insert(bb.id);
                }
                MirInst::AddrOfLocal { name, .. } => {
                    local_blocks.entry(name.clone()).or_default().insert(bb.id);
                    addr_taken_locals.insert(name.clone());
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
                        if alias_local.is_some()
                            || saw_mutation
                            || addr_taken_locals.contains(name)
                        {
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
                    MirInst::StoreLocal { name, val }
                        if alias_local.as_deref() == Some(name.as_str()) =>
                    {
                        if loaded_aliases.contains(val) {
                            ok = false;
                            break;
                        }
                        // Reassigned; stop tracking `alias_local` after this point
                        alias_local = None;
                    }
                    // DEF-90 fail-closed: a borrowed flat-POD pointer points directly at a packed
                    // `stride_bytes` element (`&xs[j]`). ANY non-`FieldLoad` consumer — including
                    // `StoreIndex` (`xs[i] = xs[j]`), `FieldStore`, `MemStore`, `AllocList`/`Record`/
                    // `Enum`/`Tuple`, `Call`, `MethodCall`, `StoreLocal` to another local, or
                    // `bb.term` — expects an unpacked `nwords * 8`-byte record and MUST disqualify
                    // zero-copy borrowing so `LoadIndex` unpacks into a stack slot first!
                    MirInst::StoreIndex { index, val, .. } => {
                        if val == dst
                            || loaded_aliases.contains(val)
                            || index == dst
                            || loaded_aliases.contains(index)
                        {
                            ok = false;
                            break;
                        }
                        saw_mutation = true;
                    }
                    MirInst::FieldStore { target: ft, val, .. } => {
                        if ft == dst
                            || loaded_aliases.contains(ft)
                            || val == dst
                            || loaded_aliases.contains(val)
                        {
                            ok = false;
                            break;
                        }
                        saw_mutation = true;
                    }
                    MirInst::MemStore { ptr, val, .. } => {
                        if ptr == dst
                            || loaded_aliases.contains(ptr)
                            || val == dst
                            || loaded_aliases.contains(val)
                        {
                            ok = false;
                            break;
                        }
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
                        ) && taut_mir::parse_rodata_load_callee(callee).is_none() {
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
                    other => {
                        let mut uses_borrowed = false;
                        visit_inst_uses(other, |v| {
                            if v == *dst || loaded_aliases.contains(&v) {
                                uses_borrowed = true;
                            }
                        });
                        if uses_borrowed {
                            ok = false;
                            break;
                        }
                    }
                }
            }
            // Verify neither `dst` nor any `loaded_aliases` escapes via `bb.term` or another block.
            if ok && last_use_idx >= ii {
                let mut leaked = false;
                visit_term_uses(&bb.term, |v| {
                    if v == *dst || loaded_aliases.contains(&v) {
                        leaked = true;
                    }
                });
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
                    field_targets.insert(*dst);
                    field_targets.extend(loaded_aliases.iter().copied());
                }
            }
        }
    }
    (borrowed, field_targets)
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
    used_bcast: &mut bool,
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
    drop_rec_helper: Option<String>,
    slow_cow_drop_rec_helper: Option<String>,
    drop_old_cow: bool,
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
        let old_rec_u = if drop_rec_helper.is_some() {
            let oldr = next_tmp("oldr");
            let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", oldr, ep);
            Some(oldr)
        } else {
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
            None
        };
        let old_cow_u = if drop_old_cow {
            let oc = next_tmp("oldc");
            let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", oc, ep);
            Some(oc)
        } else {
            None
        };
        let _ = writeln!(body_out, "    store {}, {}, align 8", ep, val_coerced);
        if let (Some(helper), Some(oldr)) = (&drop_rec_helper, old_rec_u) {
            emit_list_elem_drop_call(body_out, next_tmp, used_bcast, helper, &oldr);
        }
        if let Some(oc) = old_cow_u {
            extern_decls.insert(
                "kova_taut_rc_dec".to_string(),
                "extern fn @kova_taut_rc_dec(ptr<as0>) -> () cc(c)".to_string(),
            );
            let _ = writeln!(body_out, "    call.void @kova_taut_rc_dec({})", oc);
        }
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
        let oob_reg = if proved_in_bounds {
            let _ = writeln!(body_out, "    br.cold {}, {}(), {}()", not_u, slow_lbl, fast_lbl);
            None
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
            Some(oob)
        };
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
        let old_rec_f = if drop_rec_helper.is_some() {
            let oldr = next_tmp("oldr");
            let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", oldr, ep);
            Some(oldr)
        } else {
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
            None
        };
        let old_cow_f = if drop_old_cow {
            let oc = next_tmp("oldc");
            let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", oc, ep);
            Some(oc)
        } else {
            None
        };
        let _ = writeln!(body_out, "    store {}, {}, align 8", ep, val_coerced);
        if let (Some(helper), Some(oldr)) = (&drop_rec_helper, old_rec_f) {
            emit_list_elem_drop_call(body_out, next_tmp, used_bcast, helper, &oldr);
        }
        if let Some(oc) = old_cow_f {
            extern_decls.insert(
                "kova_taut_rc_dec".to_string(),
                "extern fn @kova_taut_rc_dec(ptr<as0>) -> () cc(c)".to_string(),
            );
            let _ = writeln!(body_out, "    call.void @kova_taut_rc_dec({})", oc);
        }
        let _ = writeln!(body_out, "    jmp {}()", done_lbl);
        let _ = writeln!(body_out, "{}():", slow_lbl);
        // Load the pre-overwrite element BEFORE `cold_sym`: on worker threads (`owner_tid >= 2`)
        // or formerly-shared lists (`tid == 0, rc == 1`), `rc != 4294967297` enters `slow_lbl`
        // and mutates `cur_p->fields[ireg]` in-place (`updp == cur_p`), where `taut_rc_set_field`
        // does not drop `List[Rec]`/`List[Enum]`/`List[Tuple]` (`rc_mask == 0`).
        let old_slow = if slow_cow_drop_rec_helper.is_some() {
            if let Some(ref oob) = oob_reg {
                let soob_lbl = format!("lset_soob_{}_{}", bb_id, sid);
                let sib_lbl = format!("lset_sib_{}_{}", bb_id, sid);
                let _ = writeln!(body_out, "    br.cold {}, {}(), {}()", oob, soob_lbl, sib_lbl);
                let _ = writeln!(body_out, "{}():", soob_lbl);
                let _ = writeln!(body_out, "    trap 2");
                let _ = writeln!(body_out, "{}():", sib_lbl);
            }
            let sc40 = next_tmp("sc40");
            let sdata = next_tmp("sdata");
            let sc3 = next_tmp("sc3");
            let ssh = next_tmp("ssh");
            let sep = next_tmp("sep");
            let olds = next_tmp("olds");
            let _ = writeln!(body_out, "    {} = const.i64 40", sc40);
            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", sdata, cur_p, sc40);
            let _ = writeln!(body_out, "    {} = const.i64 3", sc3);
            let _ = writeln!(body_out, "    {} = shl.i64 {}, {}", ssh, ireg, sc3);
            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", sep, sdata, ssh);
            let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", olds, sep);
            Some(olds)
        } else {
            None
        };
        let upd_p = next_tmp("updp");
        let _ = writeln!(
            body_out,
            "    {} = call.ptr<as0> @{}({}, {}, {})",
            upd_p, cold_sym, cur_p, ireg, val_coerced
        );
        let _ = writeln!(body_out, "    store {}, {}, align 8", sreg, upd_p);
        if let (Some(helper), Some(olds)) = (&slow_cow_drop_rec_helper, old_slow) {
            if drop_rec_helper.is_some() {
                // Both paths require dropping `olds` once: COW clone (`updp != cur_p`) balances
                // `emit_mark_list_records_shared_if_rc_shared`'s `+1`, while unique in-place
                // mutation (`updp == cur_p`, worker thread or `tid == 0`) drops the overwritten slot.
                emit_list_elem_drop_call(body_out, next_tmp, used_bcast, helper, &olds);
            } else {
                let drop_s_lbl = format!("lset_sdrop_{}_{}", bb_id, sid);
                let neq = next_tmp("lneq");
                let _ = writeln!(body_out, "    {} = icmp.ne.i1 {}, {}", neq, upd_p, cur_p);
                let _ = writeln!(body_out, "    br {}, {}(), {}()", neq, drop_s_lbl, done_lbl);
                let _ = writeln!(body_out, "{}():", drop_s_lbl);
                emit_list_elem_drop_call(body_out, next_tmp, used_bcast, helper, &olds);
            }
        }
        let _ = writeln!(body_out, "    jmp {}()", done_lbl);
        let _ = writeln!(body_out, "{}():", done_lbl);
    }
}

fn emit_list_elem_drop_call(
    body_out: &mut String,
    _next_tmp: &mut dyn FnMut(&str) -> String,
    _used_bcast: &mut bool,
    helper: &str,
    reg: &str,
) {
    let _ = writeln!(body_out, "    call.void @{}({})", helper, reg);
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
    local_ty_names: &BTreeMap<String, String>,
    emitted_tys: &BTreeMap<MirVal, KirScalar>,
    slot_regs: &BTreeMap<String, (String, KirScalar)>,
    exit_drops: &BTreeMap<String, taut_mir::perceus::MirOwnKind>,
    exit_drop_liveness: &super::drop_ir::ExitDropLiveness,
    record_drop_graph: &super::drop_ir::RecordDropGraph,
    rec_rc: &super::rec_rc::RecRcPlan,
    fresh_cow_temp_plan: &super::rc_cleanup::FreshCowTempPlan,
    freeable_enum_plan: &super::reclaim::FreeableEnumPlan,
    agg_slots: &BTreeMap<MirVal, String>,
    split_counter: &mut usize,
    needed_rec_drop_helpers: &mut BTreeSet<String>,
    val_live_local_copy: &BTreeSet<MirVal>,
    mvs_cow: &MvsCowInfo,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    borrowed_flat_loads: &BTreeSet<MirVal>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
    sig_ret: KirRet,
    sig_pod_sret: Option<&super::pod_sret::PodSretKind>,
    sig_ret_ty_name: Option<&str>,
    push_loops: &super::containers::UniquePushLoopPlan,
    promoted_push_cur: &BTreeMap<(taut_mir::BlockId, usize), (String, String, String)>,
    is_no_cow: bool,
    arena_mark_slot: Option<&str>,
) {
    let tail_blk = blk_by_id[&chain.tail_block];
    let emit_before_term_drops = |out: &mut String,
                                  nt: &mut dyn FnMut(&str) -> String,
                                  ub: &mut bool,
                                  ext: &mut BTreeMap<String, String>,
                                  needed_drops: &mut BTreeSet<String>| {
        if let Some(dvs) = rec_rc.before_term_drops.get(&tail_blk.id) {
            for &dv in dvs {
                let dreg = coerce_reg(
                    out,
                    &mut |p| nt(p),
                    ub,
                    reg_name(dv),
                    emitted_tys.get(&dv).copied().unwrap_or(KirScalar::Ptr),
                    KirScalar::Ptr,
                );
                super::rec_rc::emit_drop_rec_or_enum_reg(
                    out,
                    needed_drops,
                    record_drop_graph,
                    layouts,
                    unboxed_scalar_records,
                    &dreg,
                    val_ty_names.get(&dv).map(String::as_str),
                    agg_slots.contains_key(&dv),
                );
            }
        }
        if uses_taut_rt
            && let Some(cdvs) = fresh_cow_temp_plan.before_term_cow_drops.get(&tail_blk.id)
        {
            for &cv in cdvs {
                super::rc_cleanup::emit_drop_fresh_cow_val(
                    out,
                    nt,
                    ub,
                    ext,
                    needed_drops,
                    record_drop_graph,
                    flat_pod_enabled,
                    emitted_tys,
                    cv,
                    val_ty_names.get(&cv).map(String::as_str),
                    fresh_cow_temp_plan.carrier_slots.contains(&cv),
                );
            }
        }
    };
    if let Some(ov_target) = chain.override_jump {
        emit_before_term_drops(
            body_out,
            next_tmp,
            used_bcast,
            extern_decls,
            needed_rec_drop_helpers,
        );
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
        emit_before_term_drops(
            body_out,
            next_tmp,
            used_bcast,
            extern_decls,
            needed_rec_drop_helpers,
        );
        #[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Default)]
        struct SwDropBundle {
            cows: Vec<MirVal>,
            recs: Vec<MirVal>,
            enums: Vec<MirVal>,
        }
        impl SwDropBundle {
            fn is_empty(&self) -> bool {
                self.cows.is_empty() && self.recs.is_empty() && self.enums.is_empty()
            }
            fn push_uniq(dst: &mut Vec<MirVal>, vals: &[MirVal]) {
                for &v in vals {
                    if !dst.contains(&v) {
                        dst.push(v);
                    }
                }
            }
        }
        // Walk the original comparison chain `[tail_block, ab_1, ..., ab_k]` so every absorbed
        // block's sole-predecessor `on_branch_entry` drops AND `branch_edge_cow_drops` propagate
        // accurately onto every subsequent case arm & `default_bb`!
        let mut case_bundles: Vec<SwDropBundle> = vec![SwDropBundle::default(); sp.cases.len()];
        let mut default_bundle = SwDropBundle::default();
        if uses_taut_rt {
            let mut acc = SwDropBundle::default();
            let mut cur = chain.tail_block;
            let mut idx = 0usize;
            let mut visited: BTreeSet<taut_mir::BlockId> = BTreeSet::new();
            while visited.insert(cur)
                && let Some(sblk) = blk_by_id.get(&cur)
                && let MirTerminator::Branch { else_bb, .. } = &sblk.term
            {
                let mut arm_b = acc.clone();
                if let Some((td, _)) = fresh_cow_temp_plan.branch_edge_cow_drops.get(&cur) {
                    SwDropBundle::push_uniq(&mut arm_b.cows, td);
                }
                if let Some((td, _)) = rec_rc.branch_edge_rec_drops.get(&cur) {
                    SwDropBundle::push_uniq(&mut arm_b.recs, td);
                }
                if idx < case_bundles.len() {
                    case_bundles[idx] = arm_b;
                }
                if let Some((_, ed)) = fresh_cow_temp_plan.branch_edge_cow_drops.get(&cur) {
                    SwDropBundle::push_uniq(&mut acc.cows, ed);
                }
                if let Some((_, ed)) = rec_rc.branch_edge_rec_drops.get(&cur) {
                    SwDropBundle::push_uniq(&mut acc.recs, ed);
                }
                if sp.absorbed_blocks.contains(else_bb) {
                    if let Some(cs) = fresh_cow_temp_plan.on_branch_entry.get(else_bb) {
                        SwDropBundle::push_uniq(&mut acc.cows, cs);
                    }
                    if let Some(rs) = rec_rc.on_branch_entry.get(else_bb) {
                        SwDropBundle::push_uniq(&mut acc.recs, rs);
                    }
                    if let Some(es) = freeable_enum_plan.on_branch_entry.get(else_bb) {
                        SwDropBundle::push_uniq(&mut acc.enums, es);
                    }
                    cur = *else_bb;
                    idx += 1;
                } else {
                    default_bundle = acc;
                    break;
                }
            }
        }
        let sreg = coerce_reg(
            body_out,
            &mut |p| next_tmp(p),
            used_bcast,
            reg_name(sp.scrut),
            emitted_tys.get(&sp.scrut).copied().unwrap_or(KirScalar::I64),
            KirScalar::I64,
        );
        let mut sw_tramps: Vec<(String, taut_mir::BlockId, SwDropBundle)> = Vec::new();
        let mut tramp_for_key: BTreeMap<(taut_mir::BlockId, SwDropBundle), String> = BTreeMap::new();
        let mut resolve_sw_lbl = |tb: taut_mir::BlockId, bundle: SwDropBundle| -> String {
            if !bundle.is_empty() {
                let key = (tb, bundle.clone());
                if let Some(lbl) = tramp_for_key.get(&key) {
                    return lbl.clone();
                }
                let sid = *split_counter;
                *split_counter += 1;
                let lbl = format!("sw_cdrop_{}_{}", chain.tail_block.0, sid);
                tramp_for_key.insert(key, lbl.clone());
                sw_tramps.push((lbl.clone(), tb, bundle));
                lbl
            } else {
                blk_label(tb)
            }
        };
        let def_lbl = resolve_sw_lbl(sp.default_bb, default_bundle);
        let case_parts: Vec<String> = sp
            .cases
            .iter()
            .enumerate()
            .map(|(ci, (cv, tb))| {
                let bundle = case_bundles.get(ci).cloned().unwrap_or_default();
                format!("{} => {}()", cv, resolve_sw_lbl(*tb, bundle))
            })
            .collect();
        let _ = writeln!(
            body_out,
            "    switch {}, {}(), [{}]",
            sreg,
            def_lbl,
            case_parts.join(", ")
        );
        for (tlbl, tb, bundle) in sw_tramps {
            let _ = writeln!(body_out, "{}():", tlbl);
            for dv in bundle.recs {
                let dreg = coerce_reg(
                    body_out,
                    &mut |p| next_tmp(p),
                    used_bcast,
                    reg_name(dv),
                    emitted_tys.get(&dv).copied().unwrap_or(KirScalar::Ptr),
                    KirScalar::Ptr,
                );
                super::rec_rc::emit_drop_rec_or_enum_reg(
                    body_out,
                    needed_rec_drop_helpers,
                    record_drop_graph,
                    layouts,
                    unboxed_scalar_records,
                    &dreg,
                    val_ty_names.get(&dv).map(String::as_str),
                    agg_slots.contains_key(&dv),
                );
            }
            for ev in bundle.enums {
                let ereg = coerce_reg(
                    body_out,
                    &mut |p| next_tmp(p),
                    used_bcast,
                    reg_name(ev),
                    emitted_tys.get(&ev).copied().unwrap_or(KirScalar::Ptr),
                    KirScalar::Ptr,
                );
                super::rec_rc::emit_drop_enum_reg(
                    body_out,
                    next_tmp,
                    used_bcast,
                    extern_decls,
                    needed_rec_drop_helpers,
                    &record_drop_graph.enum_descriptors,
                    &ereg,
                    val_ty_names.get(&ev).map(String::as_str),
                    agg_slots.contains_key(&ev),
                );
            }
            for dv in bundle.cows {
                super::rc_cleanup::emit_drop_fresh_cow_val(
                    body_out,
                    next_tmp,
                    used_bcast,
                    extern_decls,
                    needed_rec_drop_helpers,
                    record_drop_graph,
                    flat_pod_enabled,
                    emitted_tys,
                    dv,
                    val_ty_names.get(&dv).map(String::as_str),
                    fresh_cow_temp_plan.carrier_slots.contains(&dv),
                );
            }
            let _ = writeln!(body_out, "    jmp {}()", blk_label(tb));
        }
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
                if uses_taut_rt
                    && let Some(inc_vals) = rec_rc.jump_edge_rec_rc_inc.get(&tail_blk.id)
                {
                    for &sv in inc_vals {
                        let have = emitted_tys.get(&sv).copied().unwrap_or(KirScalar::Ptr);
                        let preg = coerce_reg(
                            body_out,
                            &mut |p| next_tmp(p),
                            used_bcast,
                            reg_name(sv),
                            have,
                            KirScalar::Ptr,
                        );
                        super::record_cow::emit_rec_rc_inc(
                            body_out,
                            extern_decls,
                            &preg,
                            val_ty_names.get(&sv).map(String::as_str),
                            layouts,
                            unboxed_scalar_records,
                            uses_taut_rt,
                        );
                    }
                }
                if uses_taut_rt
                    && let Some(cow_incs) = fresh_cow_temp_plan.jump_edge_cow_rc_inc.get(&tail_blk.id)
                {
                    for &cv in cow_incs {
                        let have = emitted_tys.get(&cv).copied().unwrap_or(KirScalar::Ptr);
                        let preg = coerce_reg(
                            body_out,
                            &mut |p| next_tmp(p),
                            used_bcast,
                            reg_name(cv),
                            have,
                            KirScalar::Ptr,
                        );
                        emit_cow_rc_inc(
                            body_out,
                            extern_decls,
                            &preg,
                            val_ty_names.get(&cv).map(String::as_str),
                            flat_pod_enabled,
                            meta,
                        );
                    }
                }
                emit_before_term_drops(
                    body_out,
                    next_tmp,
                    used_bcast,
                    extern_decls,
                    needed_rec_drop_helpers,
                );
                if uses_taut_rt
                    && let Some(rec_drops) = rec_rc.jump_edge_rec_drops.get(&tail_blk.id)
                {
                    for &dv in rec_drops {
                        let dreg = coerce_reg(
                            body_out,
                            &mut |p| next_tmp(p),
                            used_bcast,
                            reg_name(dv),
                            emitted_tys.get(&dv).copied().unwrap_or(KirScalar::Ptr),
                            KirScalar::Ptr,
                        );
                        super::rec_rc::emit_drop_rec_or_enum_reg(
                            body_out,
                            needed_rec_drop_helpers,
                            record_drop_graph,
                            layouts,
                            unboxed_scalar_records,
                            &dreg,
                            val_ty_names.get(&dv).map(String::as_str),
                            agg_slots.contains_key(&dv),
                        );
                    }
                }
                if uses_taut_rt
                    && let Some(cow_drops) = fresh_cow_temp_plan.jump_edge_cow_drops.get(&tail_blk.id)
                {
                    for &cv in cow_drops {
                        super::rc_cleanup::emit_drop_fresh_cow_val(
                            body_out,
                            next_tmp,
                            used_bcast,
                            extern_decls,
                            needed_rec_drop_helpers,
                            record_drop_graph,
                            flat_pod_enabled,
                            emitted_tys,
                            cv,
                            val_ty_names.get(&cv).map(String::as_str),
                            fresh_cow_temp_plan.carrier_slots.contains(&cv),
                        );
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
                let branch_edge_incs = if uses_taut_rt {
                    rec_rc.branch_edge_rec_rc_inc.get(&tail_blk.id)
                } else {
                    None
                };
                let branch_cow_incs = if uses_taut_rt {
                    fresh_cow_temp_plan.branch_edge_cow_rc_inc.get(&tail_blk.id)
                } else {
                    None
                };
                let branch_cow_drops = if uses_taut_rt {
                    fresh_cow_temp_plan.branch_edge_cow_drops.get(&tail_blk.id)
                } else {
                    None
                };
                let branch_rec_drops = if uses_taut_rt {
                    rec_rc.branch_edge_rec_drops.get(&tail_blk.id)
                } else {
                    None
                };
                let empty_slice: &[MirVal] = &[];
                let t_rec_incs = branch_edge_incs.map(|(t, _)| t.as_slice()).unwrap_or(empty_slice);
                let e_rec_incs = branch_edge_incs.map(|(_, e)| e.as_slice()).unwrap_or(empty_slice);
                let t_cow_incs = branch_cow_incs.map(|(t, _)| t.as_slice()).unwrap_or(empty_slice);
                let e_cow_incs = branch_cow_incs.map(|(_, e)| e.as_slice()).unwrap_or(empty_slice);
                let t_cow_drops = branch_cow_drops.map(|(t, _)| t.as_slice()).unwrap_or(empty_slice);
                let e_cow_drops = branch_cow_drops.map(|(_, e)| e.as_slice()).unwrap_or(empty_slice);
                let t_rec_drops = branch_rec_drops.map(|(t, _)| t.as_slice()).unwrap_or(empty_slice);
                let e_rec_drops = branch_rec_drops.map(|(_, e)| e.as_slice()).unwrap_or(empty_slice);
                let has_branch_incs = !t_rec_incs.is_empty()
                    || !e_rec_incs.is_empty()
                    || !t_cow_incs.is_empty()
                    || !e_cow_incs.is_empty()
                    || !t_cow_drops.is_empty()
                    || !e_cow_drops.is_empty()
                    || !t_rec_drops.is_empty()
                    || !e_rec_drops.is_empty();
                let emit_rec_edge_drops = |out: &mut String,
                                           nt: &mut dyn FnMut(&str) -> String,
                                           ub: &mut bool,
                                           needed_drops: &mut BTreeSet<String>,
                                           dvs: &[MirVal]| {
                    for &dv in dvs {
                        let dreg = coerce_reg(
                            out,
                            &mut |p| nt(p),
                            ub,
                            reg_name(dv),
                            emitted_tys.get(&dv).copied().unwrap_or(KirScalar::Ptr),
                            KirScalar::Ptr,
                        );
                        super::rec_rc::emit_drop_rec_or_enum_reg(
                            out,
                            needed_drops,
                            record_drop_graph,
                            layouts,
                            unboxed_scalar_records,
                            &dreg,
                            val_ty_names.get(&dv).map(String::as_str),
                            agg_slots.contains_key(&dv),
                        );
                    }
                };
                if !has_branch_incs {
                    emit_before_term_drops(
                        body_out,
                        next_tmp,
                        used_bcast,
                        extern_decls,
                        needed_rec_drop_helpers,
                    );
                }
                if let Some(ploop) = push_loops.by_hdr.get(&chain.head_bb) {
                    if has_branch_incs {
                        emit_before_term_drops(
                            body_out,
                            next_tmp,
                            used_bcast,
                            extern_decls,
                            needed_rec_drop_helpers,
                        );
                    }
                    if *then_bb == ploop.exit_bb {
                        let need_t_exit_drop = !t_cow_drops.is_empty() || !t_rec_drops.is_empty();
                        let t_dest = if need_t_exit_drop {
                            let sid = *split_counter;
                            *split_counter += 1;
                            format!("br_pld_{}_{}", tail_blk.id.0, sid)
                        } else {
                            ploop.exit_flush_lbl.clone()
                        };
                        let _ = writeln!(
                            body_out,
                            "    br {}, {}(), {}({})",
                            creg,
                            t_dest,
                            blk_label(*else_bb),
                            ea.join(", ")
                        );
                        if need_t_exit_drop {
                            let _ = writeln!(body_out, "{}():", t_dest);
                            emit_rec_edge_drops(
                                body_out,
                                next_tmp,
                                used_bcast,
                                needed_rec_drop_helpers,
                                t_rec_drops,
                            );
                            for &cv in t_cow_drops {
                                super::rc_cleanup::emit_drop_fresh_cow_val(
                                    body_out, next_tmp, used_bcast, extern_decls,
                                    needed_rec_drop_helpers, record_drop_graph,
                                    flat_pod_enabled, emitted_tys, cv,
                                    val_ty_names.get(&cv).map(String::as_str),
                                    fresh_cow_temp_plan.carrier_slots.contains(&cv),
                                );
                            }
                            let _ = writeln!(body_out, "    jmp {}()", ploop.exit_flush_lbl);
                        }
                        super::containers::emit_promoted_loop_exit_flush(
                            body_out, next_tmp, ploop, &ta,
                        );
                    } else if *else_bb == ploop.exit_bb {
                        let need_e_exit_drop = !e_cow_drops.is_empty() || !e_rec_drops.is_empty();
                        let e_dest = if need_e_exit_drop {
                            let sid = *split_counter;
                            *split_counter += 1;
                            format!("br_pld_{}_{}", tail_blk.id.0, sid)
                        } else {
                            ploop.exit_flush_lbl.clone()
                        };
                        let _ = writeln!(
                            body_out,
                            "    br {}, {}({}), {}()",
                            creg,
                            blk_label(*then_bb),
                            ta.join(", "),
                            e_dest
                        );
                        if need_e_exit_drop {
                            let _ = writeln!(body_out, "{}():", e_dest);
                            emit_rec_edge_drops(
                                body_out,
                                next_tmp,
                                used_bcast,
                                needed_rec_drop_helpers,
                                e_rec_drops,
                            );
                            for &cv in e_cow_drops {
                                super::rc_cleanup::emit_drop_fresh_cow_val(
                                    body_out, next_tmp, used_bcast, extern_decls,
                                    needed_rec_drop_helpers, record_drop_graph,
                                    flat_pod_enabled, emitted_tys, cv,
                                    val_ty_names.get(&cv).map(String::as_str),
                                    fresh_cow_temp_plan.carrier_slots.contains(&cv),
                                );
                            }
                            let _ = writeln!(body_out, "    jmp {}()", ploop.exit_flush_lbl);
                        }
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
                } else if has_branch_incs {
                    let has_term_drops = rec_rc.before_term_drops.contains_key(&tail_blk.id)
                        || (uses_taut_rt
                            && fresh_cow_temp_plan.before_term_cow_drops.contains_key(&tail_blk.id));
                    let need_t_tramp = !t_rec_incs.is_empty()
                        || !t_cow_incs.is_empty()
                        || !t_cow_drops.is_empty()
                        || !t_rec_drops.is_empty()
                        || has_term_drops;
                    let need_e_tramp = !e_rec_incs.is_empty()
                        || !e_cow_incs.is_empty()
                        || !e_cow_drops.is_empty()
                        || !e_rec_drops.is_empty()
                        || has_term_drops;
                    let sid = *split_counter;
                    *split_counter += 1;
                    let t_tramp = format!("br_rct_{}_{}", tail_blk.id.0, sid);
                    let e_tramp = format!("br_rce_{}_{}", tail_blk.id.0, sid);
                    let t_dest = if need_t_tramp {
                        format!("{}()", t_tramp)
                    } else {
                        format!("{}({})", blk_label(*then_bb), ta.join(", "))
                    };
                    let e_dest = if need_e_tramp {
                        format!("{}()", e_tramp)
                    } else {
                        format!("{}({})", blk_label(*else_bb), ea.join(", "))
                    };
                    let _ = writeln!(body_out, "    br {}, {}, {}", creg, t_dest, e_dest);
                    if need_t_tramp {
                        let _ = writeln!(body_out, "{}():", t_tramp);
                        for &sv in t_rec_incs {
                            let have = emitted_tys.get(&sv).copied().unwrap_or(KirScalar::Ptr);
                            let preg = coerce_reg(
                                body_out,
                                &mut |p| next_tmp(p),
                                used_bcast,
                                reg_name(sv),
                                have,
                                KirScalar::Ptr,
                            );
                            super::record_cow::emit_rec_rc_inc(
                                body_out,
                                extern_decls,
                                &preg,
                                val_ty_names.get(&sv).map(String::as_str),
                                layouts,
                                unboxed_scalar_records,
                                uses_taut_rt,
                            );
                        }
                        for &cv in t_cow_incs {
                            let have = emitted_tys.get(&cv).copied().unwrap_or(KirScalar::Ptr);
                            let preg = coerce_reg(
                                body_out,
                                &mut |p| next_tmp(p),
                                used_bcast,
                                reg_name(cv),
                                have,
                                KirScalar::Ptr,
                            );
                            emit_cow_rc_inc(
                                body_out,
                                extern_decls,
                                &preg,
                                val_ty_names.get(&cv).map(String::as_str),
                                flat_pod_enabled,
                                meta,
                            );
                        }
                        emit_before_term_drops(
                            body_out,
                            next_tmp,
                            used_bcast,
                            extern_decls,
                            needed_rec_drop_helpers,
                        );
                        emit_rec_edge_drops(
                            body_out,
                            next_tmp,
                            used_bcast,
                            needed_rec_drop_helpers,
                            t_rec_drops,
                        );
                        for &cv in t_cow_drops {
                            super::rc_cleanup::emit_drop_fresh_cow_val(
                                body_out,
                                next_tmp,
                                used_bcast,
                                extern_decls,
                                needed_rec_drop_helpers,
                                record_drop_graph,
                                flat_pod_enabled,
                                emitted_tys,
                                cv,
                                val_ty_names.get(&cv).map(String::as_str),
                                fresh_cow_temp_plan.carrier_slots.contains(&cv),
                            );
                        }
                        let _ = writeln!(
                            body_out,
                            "    jmp {}({})",
                            blk_label(*then_bb),
                            ta.join(", ")
                        );
                    }
                    if need_e_tramp {
                        let _ = writeln!(body_out, "{}():", e_tramp);
                        for &sv in e_rec_incs {
                            let have = emitted_tys.get(&sv).copied().unwrap_or(KirScalar::Ptr);
                            let preg = coerce_reg(
                                body_out,
                                &mut |p| next_tmp(p),
                                used_bcast,
                                reg_name(sv),
                                have,
                                KirScalar::Ptr,
                            );
                            super::record_cow::emit_rec_rc_inc(
                                body_out,
                                extern_decls,
                                &preg,
                                val_ty_names.get(&sv).map(String::as_str),
                                layouts,
                                unboxed_scalar_records,
                                uses_taut_rt,
                            );
                        }
                        for &cv in e_cow_incs {
                            let have = emitted_tys.get(&cv).copied().unwrap_or(KirScalar::Ptr);
                            let preg = coerce_reg(
                                body_out,
                                &mut |p| next_tmp(p),
                                used_bcast,
                                reg_name(cv),
                                have,
                                KirScalar::Ptr,
                            );
                            emit_cow_rc_inc(
                                body_out,
                                extern_decls,
                                &preg,
                                val_ty_names.get(&cv).map(String::as_str),
                                flat_pod_enabled,
                                meta,
                            );
                        }
                        emit_before_term_drops(
                            body_out,
                            next_tmp,
                            used_bcast,
                            extern_decls,
                            needed_rec_drop_helpers,
                        );
                        emit_rec_edge_drops(
                            body_out,
                            next_tmp,
                            used_bcast,
                            needed_rec_drop_helpers,
                            e_rec_drops,
                        );
                        for &cv in e_cow_drops {
                            super::rc_cleanup::emit_drop_fresh_cow_val(
                                body_out,
                                next_tmp,
                                used_bcast,
                                extern_decls,
                                needed_rec_drop_helpers,
                                record_drop_graph,
                                flat_pod_enabled,
                                emitted_tys,
                                cv,
                                val_ty_names.get(&cv).map(String::as_str),
                                fresh_cow_temp_plan.carrier_slots.contains(&cv),
                            );
                        }
                        let _ = writeln!(
                            body_out,
                            "    jmp {}({})",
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
                                       sc: &mut usize,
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
                                sc,
                                tail_blk.id.0,
                                false,
                                ext,
                                needed_drops,
                                record_drop_graph,
                                sreg,
                                local_ty_names.get(lname).map(String::as_str),
                                flat_pod_enabled,
                                kind,
                                keep_reg,
                            );
                        }
                    }
                    if uses_taut_rt && is_no_cow {
                        ext.insert(
                            "kova_taut_no_cow_exit".to_string(),
                            "extern fn @kova_taut_no_cow_exit() -> () cc(c)".to_string(),
                        );
                        let _ = writeln!(out, "    call.void @kova_taut_no_cow_exit()");
                    }
                    if let Some(ams) = arena_mark_slot {
                        ext.insert(
                            "kova_taut_arena_exit".to_string(),
                            "extern fn @kova_taut_arena_exit(i64) -> () cc(c)".to_string(),
                        );
                        let mv = nt("amk");
                        let _ = writeln!(out, "    {} = load.i64 {}, align 8", mv, ams);
                        let _ = writeln!(out, "    call.void @kova_taut_arena_exit({})", mv);
                    }
                };
                if let Some(sret_kind) = sig_pod_sret {
                    if let Some(rv) = opt_val {
                        let have = emitted_tys.get(rv).copied().unwrap_or(KirScalar::Ptr);
                        let rco = coerce_reg(
                            body_out,
                            &mut |p| next_tmp(p),
                            used_bcast,
                            reg_name(*rv),
                            have,
                            KirScalar::Ptr,
                        );
                        super::pod_sret::emit_pod_sret_copy_out(
                            body_out,
                            next_tmp,
                            split_counter,
                            tail_blk.id.0,
                            sret_kind,
                            &rco,
                            uses_taut_rt,
                        );
                        emit_before_term_drops(
                            body_out,
                            next_tmp,
                            used_bcast,
                            extern_decls,
                            needed_rec_drop_helpers,
                        );
                        emit_exit_frees(
                            body_out,
                            next_tmp,
                            used_bcast,
                            split_counter,
                            extern_decls,
                            needed_rec_drop_helpers,
                            None,
                        );
                        let _ = writeln!(body_out, "    ret");
                    } else {
                        let _ = writeln!(body_out, "    trap 2");
                    }
                } else {
                match sig_ret {
                    KirRet::Void => {
                        emit_before_term_drops(
                            body_out,
                            next_tmp,
                            used_bcast,
                            extern_decls,
                            needed_rec_drop_helpers,
                        );
                        emit_exit_frees(
                            body_out,
                            next_tmp,
                            used_bcast,
                            split_counter,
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
                            if uses_taut_rt && want_s == KirScalar::Ptr {
                                let rtn = val_ty_names
                                    .get(rv)
                                    .map(String::as_str)
                                    .or(sig_ret_ty_name);
                                // MVS CoW soundness for COW `TautObj` containers (`List`/`Bytes`/`Text`).
                                if mvs_cow.val_borrowed_extract.contains(rv)
                                    || val_live_local_copy.contains(rv)
                                {
                                    emit_cow_rc_inc(
                                        body_out,
                                        extern_decls,
                                        &rco,
                                        rtn,
                                        flat_pod_enabled,
                                        meta,
                                    );
                                }
                                // True Perceus RC for heap records & boxed enums: every returned
                                // value carries `+1` ownership, so any non-moved/borrowed return
                                // emits `rec_rc_inc` BEFORE `before_term_drops` & `emit_exit_frees`.
                                if !rec_rc.is_owned_move(rv) && !borrowed_flat_loads.contains(rv) {
                                    super::record_cow::emit_rec_rc_inc(
                                        body_out,
                                        extern_decls,
                                        &rco,
                                        rtn,
                                        layouts,
                                        unboxed_scalar_records,
                                        uses_taut_rt,
                                    );
                                }
                            }
                            emit_before_term_drops(
                                body_out,
                                next_tmp,
                                used_bcast,
                                extern_decls,
                                needed_rec_drop_helpers,
                            );
                            let keep = (want_s == KirScalar::Ptr).then_some(rco.as_str());
                            emit_exit_frees(
                                body_out,
                                next_tmp,
                                used_bcast,
                                split_counter,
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
            }
            MirTerminator::Unreachable => {
                let _ = writeln!(body_out, "    unreachable");
            }
        }
    }
}
