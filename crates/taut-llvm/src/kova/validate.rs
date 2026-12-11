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
use std::fmt::Write as _;
use taut_mir::{BasicBlock, BlockId, MirFunction, MirInst, MirTerminator, MirVal};

use super::analysis::flat_pod_list_words_if_enabled;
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
    /// All `MirVal`s read by at least one instruction or terminator in the function.
    pub(crate) used_vals: BTreeSet<MirVal>,
    /// True if the function performs any container/field/memory mutation or non-readonly call.
    pub(crate) fn_has_mutation: bool,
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
) -> BTreeSet<MirVal> {
    let n = f.blocks.len();
    let mut bb_idx_map: BTreeMap<BlockId, usize> = BTreeMap::new();
    for (i, bb) in f.blocks.iter().enumerate() {
        bb_idx_map.insert(bb.id, i);
    }
    let inout_names: BTreeSet<&str> = f
        .inout_params
        .iter()
        .filter_map(|&pi| f.params.get(pi).map(|(nm, _)| nm.as_str()))
        .collect();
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
    for bb in &f.blocks {
        let bid = bb.id;
        for inst in &bb.insts {
            match inst {
                MirInst::StoreLocal { val, .. } => add_use(*val, bid),
                MirInst::UnaryOp { operand, .. } | MirInst::CastInt { operand, .. } => {
                    add_use(*operand, bid)
                }
                MirInst::BinOp { lhs, rhs, .. } => {
                    add_use(*lhs, bid);
                    add_use(*rhs, bid);
                }
                MirInst::LoadIndex { target, index, .. } => {
                    add_use(*target, bid);
                    add_use(*index, bid);
                }
                MirInst::StoreIndex { index, val, .. } => {
                    add_use(*index, bid);
                    add_use(*val, bid);
                }
                MirInst::AllocRecord { fields, .. } => {
                    for (_, fv) in fields {
                        add_use(*fv, bid);
                    }
                }
                MirInst::AllocEnum { fields, .. } => {
                    for fv in fields {
                        add_use(*fv, bid);
                    }
                }
                MirInst::EnumTagEq { target, .. }
                | MirInst::EnumFieldLoad { target, .. }
                | MirInst::TupleLoad { target, .. }
                | MirInst::FieldLoad { target, .. } => add_use(*target, bid),
                MirInst::AllocTuple { elems, .. } | MirInst::AllocList { elems, .. } => {
                    for e in elems {
                        add_use(*e, bid);
                    }
                }
                MirInst::FieldStore { target, val, .. } => {
                    add_use(*target, bid);
                    add_use(*val, bid);
                }
                MirInst::Call { args, .. } => {
                    for a in args {
                        add_use(*a, bid);
                    }
                }
                MirInst::MethodCall { receiver, args, .. } => {
                    add_use(*receiver, bid);
                    for a in args {
                        add_use(*a, bid);
                    }
                }
                MirInst::MemLoad { ptr, .. } => add_use(*ptr, bid),
                MirInst::MemStore { ptr, val, .. } => {
                    add_use(*ptr, bid);
                    add_use(*val, bid);
                }
                _ => {}
            }
        }
        match &bb.term {
            MirTerminator::Return(Some(rv)) => add_use(*rv, bid),
            MirTerminator::Jump { args, .. } => {
                for a in args {
                    add_use(*a, bid);
                }
            }
            MirTerminator::Branch {
                cond,
                then_args,
                else_args,
                ..
            } => {
                add_use(*cond, bid);
                for a in then_args.iter().chain(else_args.iter()) {
                    add_use(*a, bid);
                }
            }
            _ => {}
        }
    }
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
        }
        _ => {}
    };
    let mut live_in: Vec<BTreeSet<String>> = vec![BTreeSet::new(); n];
    let mut live_out: Vec<BTreeSet<String>> = vec![BTreeSet::new(); n];
    let mut changed = true;
    while changed {
        changed = false;
        for i in (0..n).rev() {
            let mut out = BTreeSet::new();
            match &f.blocks[i].term {
                MirTerminator::Jump { target, .. } => {
                    if let Some(&si) = bb_idx_map.get(target) {
                        out.extend(live_in[si].iter().cloned());
                    }
                }
                MirTerminator::Branch {
                    then_bb, else_bb, ..
                } => {
                    if let Some(&si) = bb_idx_map.get(then_bb) {
                        out.extend(live_in[si].iter().cloned());
                    }
                    if let Some(&si) = bb_idx_map.get(else_bb) {
                        out.extend(live_in[si].iter().cloned());
                    }
                }
                MirTerminator::Return(_) => {
                    for &nm in &inout_names {
                        out.insert(nm.to_string());
                    }
                }
                MirTerminator::Unreachable => {}
            }
            let mut inn = out.clone();
            for inst in f.blocks[i].insts.iter().rev() {
                step_back(inst, &mut inn);
            }
            if out != live_out[i] || inn != live_in[i] {
                live_out[i] = out;
                live_in[i] = inn;
                changed = true;
            }
        }
    }
    let mut live_copies = BTreeSet::new();
    for (i, bb) in f.blocks.iter().enumerate() {
        let mut live = live_out[i].clone();
        for inst in bb.insts.iter().rev() {
            if let MirInst::LoadLocal { dst, name, .. } = inst {
                let is_dead_move = !escaping_locals.contains(name)
                    && !live.contains(name)
                    && match val_uses.get(dst) {
                        None => true,
                        Some(&(cnt, use_bb)) => cnt <= 1 && use_bb == bb.id,
                    };
                if !is_dead_move {
                    live_copies.insert(*dst);
                }
            }
            step_back(inst, &mut live);
        }
    }
    live_copies
}

/// True if `csig` is guaranteed neither to mutate nor to return/escape any passed COW pointer.
#[inline]
pub(crate) fn is_non_escaping_readonly_sig(csig: &FnSig) -> bool {
    csig.is_pure_readonly && csig.ret != KirRet::Scalar(KirScalar::Ptr)
}

pub(crate) fn compute_mvs_cow_info(
    f: &MirFunction,
    sigs: &BTreeMap<String, FnSig>,
    val_local_origin: &BTreeMap<MirVal, String>,
    val_field_origin: &BTreeMap<MirVal, (MirVal, String)>,
    escaping_locals: &BTreeSet<String>,
    val_live_local_copy: &BTreeSet<MirVal>,
) -> MvsCowInfo {
    let mut info = MvsCowInfo::default();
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

        for inst in &bb.insts {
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
                MirInst::TupleLoad { dst, target, .. }
                | MirInst::EnumFieldLoad { dst, target, .. } => {
                    info.val_borrowed_extract.insert(*dst);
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
                MirInst::Call { args, .. } => {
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
                        "push" | "bytes_set" | "list_pop_shrink" | "list_clear" | "bytes_append"
                    ) && !args.is_empty()
                    {
                        if let Some((ftarget, ffield)) = val_field_origin.get(&args[0]) {
                            let same_origin = |a: MirVal, b: MirVal| -> bool {
                                a == b
                                    || (val_local_origin.get(&a).is_some()
                                        && val_local_origin.get(&a) == val_local_origin.get(&b))
                            };
                            if field_stores_in_bb.iter().any(|(st, sf, sv)| {
                                *sv == *dst
                                    && *sf == ffield.as_str()
                                    && same_origin(*st, *ftarget)
                            }) {
                                info.field_rmw_call_dsts.insert(*dst);
                            }
                        }
                    }
                    let is_builtin_ro = matches!(
                        callee.as_str(),
                        "len"
                            | "is_empty"
                            | "byte_at"
                            | "simd_bytes_cmpeq_mask16"
                            | "ctz"
                            | "clz"
                    ) || is_readonly_rt_sym(callee);
                    let is_ro_mut = is_builtin_ro
                        || sigs.get(callee).is_some_and(|s| s.is_pure_readonly);
                    let is_ro_non_esc = is_builtin_ro
                        || sigs.get(callee).is_some_and(is_non_escaping_readonly_sig);
                    if !is_ro_mut {
                        info.fn_has_mutation = true;
                    }
                    if !is_ro_non_esc {
                        for a in args {
                            mark_local_if_val(a, &mut may_me);
                        }
                    }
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
                        may_me.insert(s.clone());
                    }
                    if let Some((s, _)) = inout_field {
                        may_me.insert(s.clone());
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
                        info.fn_has_mutation = true;
                        mark_local_if_val(receiver, &mut may_me);
                        for a in args {
                            mark_local_if_val(a, &mut may_me);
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
    let mut block_params_by_id: BTreeMap<BlockId, Vec<MirVal>> = BTreeMap::new();
    for bb in &f.blocks {
        if !bb.params.is_empty() {
            block_params_by_id.insert(bb.id, bb.params.iter().map(|p| p.val).collect());
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        for bb in &f.blocks {
            let mut propagate = |target: BlockId, args: &[MirVal]| {
                if let Some(params) = block_params_by_id.get(&target) {
                    for (a, &pv) in args.iter().zip(params.iter()) {
                        if info.val_borrowed_extract.contains(a) || val_live_local_copy.contains(a)
                        {
                            if info.val_borrowed_extract.insert(pv) {
                                changed = true;
                            }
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
    }

    info.may_mutate_or_escape_locals = may_me;
    info
}

/// Returns `true` when `tn_opt` is a Perceus refcounted COW container (`List[...]` or `Bytes`).
pub(crate) fn is_cow_rc_ty(
    tn_opt: Option<&str>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
) -> bool {
    is_known_list_ty_name(tn_opt)
        || flat_pod_list_words_if_enabled(tn_opt, flat_pod_enabled, meta).is_some()
        || tn_opt.is_some_and(|t| matches!(strip_type_generics(t).as_str(), "Bytes" | "Array"))
}

/// Emit `call.void @kova_taut_rc_inc(vreg)` if `vreg` holds a COW container (`List`/`Bytes`).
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
    flat_pod_enabled: &BTreeSet<String>,
    dead_return_enum_allocs: &BTreeSet<MirVal>,
    inline_pod_allocs: &BTreeMap<MirVal, Vec<MirVal>>,
    stack_array_locals: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
    first_bb_is_targeted: bool,
) -> Result<(), String> {
    // ── Parse actual emitted KIR once for BOTH checks ────────────────────────────────────────
    let mut inced_regs: BTreeSet<String> = BTreeSet::new();
    let mut ptr_aliases: Vec<(String, String)> = Vec::new();
    let mut select_merges: Vec<(String, String, String)> = Vec::new();
    let mut consts: BTreeMap<String, i64> = BTreeMap::new();
    let mut ptr_origins: BTreeMap<String, (String, PtrOff)> = BTreeMap::new();
    let mut fresh_heap_bases: BTreeSet<String> = BTreeSet::new();
    let mut blk_start_line: BTreeMap<String, usize> = BTreeMap::new();
    let mut loop_spans: Vec<(usize, usize)> = Vec::new();
    let mut inv_loads: Vec<(usize, String, PtrOff)> = Vec::new();
    // (line_idx, in_entry_blk, is_store, root_base, off)
    let mut mut_sites: Vec<(usize, bool, bool, String, PtrOff)> = Vec::new();
    let mut store_counts: BTreeMap<(String, Option<i64>), usize> = BTreeMap::new();
    let mut in_entry = true;

    for (line_idx, raw) in fn_kir.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with("fn @") || line == "}" {
            continue;
        }
        if line.ends_with(':') {
            let lbl = line.split('(').next().unwrap_or("").trim().to_string();
            blk_start_line.insert(lbl, line_idx);
            in_entry = line.starts_with("entry(") || line.starts_with("eu_slow_");
            continue;
        }
        if line.starts_with("jmp ") || line.starts_with("br ") {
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
        if let Some((lhs, rhs)) = line.split_once(" = ") {
            let dst = lhs.trim();
            let rhs = rhs.trim();
            if rhs.contains("@kova_taut_alloc_words(") {
                fresh_heap_bases.insert(dst.to_string());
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
            let ptr_s = rest.split(',').next().unwrap_or("").trim();
            let (root, off) = ptr_origins
                .get(ptr_s)
                .cloned()
                .unwrap_or_else(|| (ptr_s.to_string(), PtrOff::Exact(0)));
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
                    let needs = (val_live_local_copy.contains(val)
                        && val_local_origin.get(val).is_some_and(|src| src != name))
                        || (mvs_cow.val_borrowed_extract.contains(val)
                            && !name.starts_with("__mir_rmw_")
                            && (mvs_cow.may_mutate_or_escape_locals.contains(name)
                                || mvs_cow.fn_has_mutation));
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
                MirInst::FieldStore { val, .. } | MirInst::StoreIndex { val, .. } => {
                    if !val_local_origin
                        .get(val)
                        .is_some_and(|s| s.starts_with("__mir_rmw_"))
                        && is_aliased(val)
                        && is_cow_val(val, None)
                    {
                        require_inc(*val, "FieldStore/StoreIndex")?;
                    }
                }
                MirInst::Call {
                    dst, callee, args, ..
                } => {
                    if let Some(csig) = sigs.get(callee) {
                        if !is_non_escaping_readonly_sig(csig) {
                            for (ai, a) in args.iter().enumerate() {
                                if !csig.inout_indices.contains(&ai)
                                    && is_aliased(a)
                                    && is_cow_val(a, None)
                                {
                                    require_inc(*a, &format!("Call(`{}` arg #{})", callee, ai))?;
                                }
                            }
                        }
                    } else if matches!(callee.as_str(), "push" | "bytes_set" | "list_pop_shrink")
                        && !args.is_empty()
                        && !mvs_cow.field_rmw_call_dsts.contains(dst)
                        && is_aliased(&args[0])
                        && is_cow_val(
                            &args[0],
                            if callee == "bytes_set" {
                                Some("Bytes")
                            } else {
                                None
                            },
                        )
                    {
                        require_inc(args[0], &format!("Call(`{}`)", callee))?;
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
            | "kova_taut_rc_dec"
            | "kova_taut_ensure_unique"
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

#[cfg(test)]
mod tests {
    use super::*;
    use taut_mir::{BasicBlock, BlockId, BlockParam, MirType};

    fn test_mir_fn(name: &str, params: Vec<(String, String)>, blocks: Vec<BasicBlock>) -> MirFunction {
        let param_types = vec![MirType::Any; params.len()];
        MirFunction {
            name: name.to_string(),
            params,
            param_types,
            inout_params: vec![],
            call_inout_writebacks: BTreeMap::new(),
            ret_ty: "Int".to_string(),
            ret_mir_ty: MirType::Int,
            is_arena: false,
            is_fip: false,
            is_no_heap_alloc: false,
            is_checkfree: false,
            blocks,
            loops: vec![],
            val_types: BTreeMap::new(),
            val_int_widths: BTreeMap::new(),
            val_lines: BTreeMap::new(),
            val_spans: BTreeMap::new(),
            inst_spans: BTreeMap::new(),
            term_spans: BTreeMap::new(),
            val_origins: BTreeMap::new(),
            proved_no_overflow_vals: BTreeSet::new(),
            local_types: BTreeMap::new(),
            local_type_names: BTreeMap::new(),
            last_use_move_nodes: BTreeSet::new(),
            stack_promoted_locals: BTreeSet::new(),
            fbip_reuse_pairs: BTreeMap::new(),
            folded_constants: 0,
            dce_removed: 0,
        }
    }

    #[test]
    fn validator_rejects_missing_rc_inc_after_block_param_merge() {
        let f = test_mir_fn(
            "test_phi_cow",
            vec![("envs".to_string(), "List[List[Box]]".to_string())],
            vec![
                BasicBlock {
                    id: BlockId(0),
                    label: "bb0".to_string(),
                    params: vec![],
                    insts: vec![
                        MirInst::LoadLocal {
                            dst: MirVal(0),
                            name: "envs".to_string(),
                            ty: MirType::Any,
                            is_last_use_move: false,
                            node_id: taut_syntax::NodeId(0),
                        },
                        MirInst::ConstInt { dst: MirVal(1), val: 0 },
                        MirInst::LoadIndex {
                            dst: MirVal(2),
                            target: MirVal(0),
                            index: MirVal(1),
                            proved_in_bounds: true,
                        },
                    ],
                    term: MirTerminator::Jump {
                        target: BlockId(1),
                        args: vec![MirVal(2)],
                    },
                },
                BasicBlock {
                    id: BlockId(1),
                    label: "bb1".to_string(),
                    params: vec![BlockParam {
                        val: MirVal(3),
                        ty: MirType::Any,
                    }],
                    insts: vec![
                        MirInst::StoreLocal {
                            name: "e1".to_string(),
                            val: MirVal(3),
                        },
                        MirInst::StoreIndex {
                            target: "e1".to_string(),
                            index: MirVal(1),
                            val: MirVal(1),
                            proved_in_bounds: true,
                        },
                    ],
                    term: MirTerminator::Return(Some(MirVal(1))),
                },
            ],
        );
        let emitted: Vec<&BasicBlock> = f.blocks.iter().collect();
        let sigs = BTreeMap::new();
        let mut val_ty_names = BTreeMap::new();
        val_ty_names.insert(MirVal(2), "List[Box]".to_string());
        val_ty_names.insert(MirVal(3), "List[Box]".to_string());
        let mut local_ty_names = BTreeMap::new();
        local_ty_names.insert("e1".to_string(), "List[Box]".to_string());
        let mut val_local_origin = BTreeMap::new();
        val_local_origin.insert(MirVal(0), "envs".to_string());
        let val_field_origin = BTreeMap::new();
        let escaping = BTreeSet::new();
        let live_copies = compute_live_local_copies(&f, &escaping);
        let mvs_cow = compute_mvs_cow_info(
            &f,
            &sigs,
            &val_local_origin,
            &val_field_origin,
            &escaping,
            &live_copies,
        );
        assert!(
            mvs_cow.val_borrowed_extract.contains(&MirVal(3)),
            "BlockParam %m3 must inherit borrowed COW taint from LoadIndex %m2"
        );

        let bad_kir = "fn @test_phi_cow(ptr<as0>) -> (i64) cc(c) {\n\
            entry(ptr<as0> %p0):\n\
                jmp bb1(%m2)\n\
            bb1(ptr<as0> %m3):\n\
                store %slot0, %m3, align 8\n\
                ret %m1\n\
            }\n";
        let err = validate_fn_kir_soundness(
            bad_kir,
            &f,
            &emitted,
            &sigs,
            &val_ty_names,
            &local_ty_names,
            &val_local_origin,
            &live_copies,
            &mvs_cow,
            &BTreeSet::new(),
            &BTreeSet::new(),
            &BTreeMap::new(),
            &BTreeSet::new(),
            None,
            true,
            false,
        )
        .expect_err("validator MUST fail closed when BlockParam COW sink lacks rc_inc");
        assert!(err.contains("MVS/RC validation failed"), "unexpected err: {}", err);

        let good_kir = "fn @test_phi_cow(ptr<as0>) -> (i64) cc(c) {\n\
            entry(ptr<as0> %p0):\n\
                jmp bb1(%m2)\n\
            bb1(ptr<as0> %m3):\n\
                call.void @kova_taut_rc_inc(%m3)\n\
                store %slot0, %m3, align 8\n\
                ret %m1\n\
            }\n";
        validate_fn_kir_soundness(
            good_kir,
            &f,
            &emitted,
            &sigs,
            &val_ty_names,
            &local_ty_names,
            &val_local_origin,
            &live_copies,
            &mvs_cow,
            &BTreeSet::new(),
            &BTreeSet::new(),
            &BTreeMap::new(),
            &BTreeSet::new(),
            None,
            true,
            false,
        )
        .expect("validator should accept properly rc_inc'd BlockParam");
    }

    #[test]
    fn validator_rejects_load_invariant_aliased_with_mutable_call_arg() {
        let f = test_mir_fn("test_inv_alias", vec![], vec![]);
        let bad_kir = "fn @test_inv_alias() -> (i64) cc(c) {\n\
            entry():\n\
                %m8 = stack_slot.noescape.ptr<as0> 16, align 8\n\
                %c0 = const.i64 0\n\
                %p0 = ptr_add.ptr<as0> %m8, %c0\n\
                store %p0, %v0, align 8\n\
                %x = load.invariant.ptr<as0> %p0, align 8\n\
                call.void @taut_fn_bump_cow_box(%p0, %c0)\n\
                ret %c0\n\
            }\n";
        let err = validate_fn_kir_soundness(
            bad_kir,
            &f,
            &[],
            &BTreeMap::new(),
            &BTreeMap::new(),
            &BTreeMap::new(),
            &BTreeMap::new(),
            &BTreeSet::new(),
            &MvsCowInfo::default(),
            &BTreeSet::new(),
            &BTreeSet::new(),
            &BTreeMap::new(),
            &BTreeSet::new(),
            None,
            false,
            false,
        )
        .expect_err("validator MUST reject load.invariant aliased with mutable call arg");
        assert!(err.contains("load.invariant"), "unexpected err: {}", err);
    }
}
