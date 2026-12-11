//! Fail-Closed Heap Reclamation & Ownership Analyses for the Taut -> Kova KIR Backend.
//!
//! All passes here strictly preserve Taut's MVS copy-on-write and zero-UAF invariants:
//! 1. `compute_fresh_enum_return_fns`: interprocedural fixpoint identifying functions that
//!    exclusively return freshly heap-allocated enums (`AllocEnum` / forwarding calls).
//! 2. `compute_freeable_enum_load_sites`: per-`EnumFieldLoad` CFG forward-deadness check
//!    authorizing immediate `@kova_taut_free_words` on non-escaping single-unwrap `Result`/`Option`.
//! 3. `compute_field_store_reclaim_sites`: per-site `FieldStore` analysis authorizing safe
//!    `rc_dec` of overwritten COW `List`/`Bytes` record fields when no raw alias remains live.
//! 4. `compute_reclaim_overwrite_locals`: local/`inout` COW slot ownership analysis authorizing
//!    `StoreLocal` `rc_dec` of overwritten owned handles paired with dead-move slot zeroing.

use std::collections::{BTreeMap, BTreeSet};
use taut_mir::{BlockId, MirFunction, MirInst, MirTerminator, MirVal};

use super::analysis::flat_pod_list_words_if_enabled;
use super::containers::StackArrayPlan;
use super::prep::KovaProgramMeta;
use super::ssa_opt::{BlockChainPlan, ChainStep, SsaLocalMode, visit_inst_uses, visit_term_uses};
use super::types::*;
use super::validate::{MvsCowInfo, is_non_escaping_readonly_sig};

/// True if builtin `callee` neither mutates nor escapes argument `arg_idx` (read-only borrow,
/// e.g. `src` in `bytes_append_range(dst, src, start, count)` or `bytes_push_text(dst, s)`).
fn builtin_arg_is_non_escaping_ro(callee: &str, arg_idx: usize) -> bool {
    if is_readonly_builtin_name(callee) {
        return true;
    }
    match callee {
        "bytes_append_range" | "bytes_append" | "bytes_push_text" | "bytes_write_text" => arg_idx == 1,
        "str_concat" | "text_concat" | "__mir_str_concat" | "bytes_eq_range" => arg_idx <= 1,
        "bytes_from_text" | "text_to_bytes" | "bytes_to_text" | "bytes_to_hex"
        | "bytes_copy_slice" | "print" | "println" | "__mir_format_str" => arg_idx == 0,
        _ => false,
    }
}

/// Fail-closed per-parameter fixpoint computing `FnSig::non_escaping_ro_param_mask`:
/// bit `pi` is set iff non-`inout` pointer parameter `pi` (and every pointer transitively loaded
/// from it) is NEVER mutated, NEVER stored into any heap/container/`inout` slot, NEVER passed to
/// an escaping/mutating callee parameter, and NEVER returned.
///
/// Works for BOTH read-only functions (`LinearMemory.check_range -> Result[Int, WasmError]`) AND
/// `inout` methods with read-only source arguments (`Bytes.append_range(inout self, src, ...)`,
/// `AsyncByteStream.write_chunk(inout self, data)`, `LinearMemory.write_bytes_at(inout self, ..., src)`),
/// eliminating spurious `rc_inc` leaks and `self[-8] = 2` CoW poisoning across all callers!
pub(crate) fn compute_params_non_escaping_ro(
    funcs: &[&MirFunction],
    inferred_funcs: &[(
        BTreeMap<MirVal, KirScalar>,
        BTreeMap<String, KirScalar>,
        BTreeMap<MirVal, String>,
        BTreeMap<String, String>,
    )],
    sigs: &mut BTreeMap<String, FnSig>,
) {
    for f in funcs {
        if let Some(sig) = sigs.get_mut(&f.name) {
            let mut mask = 0u64;
            for (pi, pty) in sig.params.iter().enumerate() {
                if pi < 64 && *pty == KirScalar::Ptr && !sig.inout_indices.contains(&pi) {
                    mask |= 1u64 << pi;
                }
            }
            sig.non_escaping_ro_param_mask = mask;
        }
    }

    let mut changed = true;
    while changed {
        changed = false;
        for (fi, f) in funcs.iter().enumerate() {
            let Some(sig) = sigs.get(&f.name) else {
                continue;
            };
            let cur_mask = sig.non_escaping_ro_param_mask;
            if cur_mask == 0 {
                continue;
            }
            let (val_tys, _, val_ty_names, _) = &inferred_funcs[fi];
            let inout_names: BTreeSet<&str> = f
                .params
                .iter()
                .enumerate()
                .filter(|(pi, _)| sig.inout_indices.contains(pi))
                .map(|(_, (n, _))| n.as_str())
                .collect();
            let is_ptr_like =
                |v: MirVal| val_tys.get(&v).copied().unwrap_or(KirScalar::Ptr) == KirScalar::Ptr;

            let mut clear_mask = 0u64;
            for pi in 0..f.params.len().min(64) {
                if ((cur_mask >> pi) & 1) == 0 {
                    continue;
                }
                let mut tainted_locals: BTreeSet<String> = BTreeSet::new();
                let mut tainted_vals: BTreeSet<MirVal> = BTreeSet::new();
                tainted_locals.insert(f.params[pi].0.clone());

                let mut safe = true;
                let mut tchanged = true;
                while tchanged && safe {
                    tchanged = false;
                    'scan: for bb in &f.blocks {
                        for inst in &bb.insts {
                            match inst {
                                MirInst::LoadLocal { dst, name, .. } => {
                                    if tainted_locals.contains(name)
                                        && is_ptr_like(*dst)
                                        && tainted_vals.insert(*dst)
                                    {
                                        tchanged = true;
                                    }
                                }
                                MirInst::StoreLocal { name, val } => {
                                    if tainted_vals.contains(val) {
                                        if inout_names.contains(name.as_str()) {
                                            safe = false;
                                            break 'scan;
                                        }
                                        if tainted_locals.insert(name.clone()) {
                                            tchanged = true;
                                        }
                                    }
                                }
                                MirInst::FieldLoad { dst, target, .. }
                                | MirInst::TupleLoad { dst, target, .. }
                                | MirInst::EnumFieldLoad { dst, target, .. }
                                | MirInst::LoadIndex { dst, target, .. } => {
                                    if tainted_vals.contains(target)
                                        && is_ptr_like(*dst)
                                        && tainted_vals.insert(*dst)
                                    {
                                        tchanged = true;
                                    }
                                }
                                MirInst::StoreIndex { target, val, .. } => {
                                    if tainted_locals.contains(target) || tainted_vals.contains(val) {
                                        safe = false;
                                        break 'scan;
                                    }
                                }
                                MirInst::FieldStore { target, val, .. } => {
                                    if tainted_vals.contains(target) || tainted_vals.contains(val) {
                                        safe = false;
                                        break 'scan;
                                    }
                                }
                                MirInst::MemStore { ptr, val, .. } => {
                                    if tainted_vals.contains(ptr) || tainted_vals.contains(val) {
                                        safe = false;
                                        break 'scan;
                                    }
                                }
                                MirInst::AllocRecord { dst, fields, .. } => {
                                    if fields.iter().any(|(_, fv)| tainted_vals.contains(fv))
                                        && tainted_vals.insert(*dst)
                                    {
                                        tchanged = true;
                                    }
                                }
                                MirInst::AllocEnum { dst, fields, .. } => {
                                    if fields.iter().any(|fv| tainted_vals.contains(fv))
                                        && tainted_vals.insert(*dst)
                                    {
                                        tchanged = true;
                                    }
                                }
                                MirInst::AllocList { dst, elems, .. }
                                | MirInst::AllocTuple { dst, elems, .. } => {
                                    if elems.iter().any(|ev| tainted_vals.contains(ev))
                                        && tainted_vals.insert(*dst)
                                    {
                                        tchanged = true;
                                    }
                                }
                                MirInst::Call { dst, callee, args, .. } => {
                                    let tainted_idxs: Vec<usize> = args
                                        .iter()
                                        .enumerate()
                                        .filter(|(_, a)| tainted_vals.contains(a))
                                        .map(|(ai, _)| ai)
                                        .collect();
                                    if tainted_idxs.is_empty() {
                                        continue;
                                    }
                                    if let Some(csig) = sigs.get(callee) {
                                        if tainted_idxs.iter().all(|&ai| csig.param_is_non_escaping_ro(ai)) {
                                            // Callee never mutates or escapes these argument positions.
                                        } else if csig.is_pure_readonly && csig.inout_indices.is_empty() {
                                            if is_ptr_like(*dst) && tainted_vals.insert(*dst) {
                                                tchanged = true;
                                            }
                                        } else {
                                            safe = false;
                                            break 'scan;
                                        }
                                    } else if tainted_idxs
                                        .iter()
                                        .all(|&ai| builtin_arg_is_non_escaping_ro(callee, ai))
                                    {
                                        // Read-only non-escaping builtin arg position.
                                    } else {
                                        safe = false;
                                        break 'scan;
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
                                    if inout_slot.as_ref().is_some_and(|s| tainted_locals.contains(s))
                                        || inout_field
                                            .as_ref()
                                            .is_some_and(|(s, _)| tainted_locals.contains(s))
                                    {
                                        safe = false;
                                        break 'scan;
                                    }
                                    let recv_t = tainted_vals.contains(receiver);
                                    let arg_ts: Vec<usize> = args
                                        .iter()
                                        .enumerate()
                                        .filter(|(_, a)| tainted_vals.contains(a))
                                        .map(|(ai, _)| ai)
                                        .collect();
                                    if !recv_t && arg_ts.is_empty() {
                                        continue;
                                    }
                                    if is_readonly_method_name(method) {
                                        // Built-in pure read-only scalar method (`len`/`get`/`read_u*`).
                                    } else if let Some(msig) = resolve_method_sig(
                                        sigs,
                                        val_ty_names.get(receiver).map(String::as_str),
                                        method,
                                    ) {
                                        let recv_ok = !recv_t || msig.param_is_non_escaping_ro(0);
                                        let args_ok =
                                            arg_ts.iter().all(|&ai| msig.param_is_non_escaping_ro(1 + ai));
                                        if recv_ok && args_ok {
                                            // Callee never mutates or escapes any tainted position.
                                        } else if msig.is_pure_readonly && msig.inout_indices.is_empty() {
                                            if is_ptr_like(*dst) && tainted_vals.insert(*dst) {
                                                tchanged = true;
                                            }
                                        } else {
                                            safe = false;
                                            break 'scan;
                                        }
                                    } else {
                                        safe = false;
                                        break 'scan;
                                    }
                                }
                                MirInst::AddrOfLocal { name, .. } => {
                                    if tainted_locals.contains(name) {
                                        safe = false;
                                        break 'scan;
                                    }
                                }
                                _ => {}
                            }
                        }
                        match &bb.term {
                            MirTerminator::Return(Some(rv)) => {
                                if tainted_vals.contains(rv) {
                                    safe = false;
                                    break 'scan;
                                }
                            }
                            MirTerminator::Jump { target, args } => {
                                if let Some(tbb) = f.blocks.iter().find(|b| b.id == *target) {
                                    for (a, p) in args.iter().zip(tbb.params.iter()) {
                                        if tainted_vals.contains(a)
                                            && is_ptr_like(p.val)
                                            && tainted_vals.insert(p.val)
                                        {
                                            tchanged = true;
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
                                    if let Some(tbb) = f.blocks.iter().find(|b| b.id == tgt) {
                                        for (a, p) in a_list.iter().zip(tbb.params.iter()) {
                                            if tainted_vals.contains(a)
                                                && is_ptr_like(p.val)
                                                && tainted_vals.insert(p.val)
                                            {
                                                tchanged = true;
                                            }
                                        }
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                }
                if !safe {
                    clear_mask |= 1u64 << pi;
                }
            }
            if clear_mask != 0 {
                if let Some(sig_mut) = sigs.get_mut(&f.name) {
                    sig_mut.non_escaping_ro_param_mask &= !clear_mask;
                    changed = true;
                }
            }
        }
    }
}

/// True if non-`inout` argument `a` at parameter index `param_idx` of `csig` can safely omit
/// `rc_inc` and `mark_record_shared` (never mutated, never escapes, and never aliases an `inout`
/// argument of the same call).
#[allow(clippy::too_many_arguments)]
pub(crate) fn call_arg_is_non_escaping_ro(
    csig: &FnSig,
    param_idx: usize,
    a: MirVal,
    args: &[MirVal],
    val_local_origin: &BTreeMap<MirVal, String>,
    val_field_origin: &BTreeMap<MirVal, (MirVal, String)>,
) -> bool {
    if is_non_escaping_readonly_sig(csig) {
        return true;
    }
    if !csig.param_is_non_escaping_ro(param_idx) {
        return false;
    }
    let mut inout_locals: Vec<&str> = Vec::new();
    for &ii_idx in &csig.inout_indices {
        if let Some(av) = args.get(ii_idx) {
            if let Some(ln) = val_local_origin.get(av) {
                inout_locals.push(ln.as_str());
            } else if let Some((ft, _)) = val_field_origin.get(av)
                && let Some(ln) = val_local_origin.get(ft)
            {
                inout_locals.push(ln.as_str());
            }
        }
    }
    !call_arg_aliases_inout(a, &inout_locals, val_local_origin, val_field_origin)
}

/// True if argument `a` at parameter index `param_idx` of `msig` (`MethodCall`) can safely omit
/// `rc_inc` and `mark_record_shared`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn method_arg_is_non_escaping_ro(
    msig: &FnSig,
    param_idx: usize,
    a: MirVal,
    receiver: MirVal,
    inout_slot: Option<&str>,
    inout_field: Option<(&str, &str)>,
    val_local_origin: &BTreeMap<MirVal, String>,
    val_field_origin: &BTreeMap<MirVal, (MirVal, String)>,
) -> bool {
    if is_non_escaping_readonly_sig(msig) {
        return true;
    }
    if !msig.param_is_non_escaping_ro(param_idx) {
        return false;
    }
    let mut inout_locals: Vec<&str> = Vec::new();
    if msig.inout_indices.contains(&0) {
        if let Some(sn) = inout_slot {
            inout_locals.push(sn);
        } else if let Some((sn, _)) = inout_field {
            inout_locals.push(sn);
        } else if let Some(ln) = val_local_origin.get(&receiver) {
            inout_locals.push(ln.as_str());
        } else if let Some((ft, _)) = val_field_origin.get(&receiver)
            && let Some(ln) = val_local_origin.get(ft)
        {
            inout_locals.push(ln.as_str());
        }
    }
    !call_arg_aliases_inout(a, &inout_locals, val_local_origin, val_field_origin)
}

/// True if argument `a` may alias an `inout` receiver/argument of the same call.
pub(crate) fn call_arg_aliases_inout(
    a: MirVal,
    inout_locals: &[&str],
    val_local_origin: &BTreeMap<MirVal, String>,
    val_field_origin: &BTreeMap<MirVal, (MirVal, String)>,
) -> bool {
    if inout_locals.is_empty() {
        return false;
    }
    if let Some(ln) = val_local_origin.get(&a)
        && inout_locals.contains(&ln.as_str())
    {
        return true;
    }
    if let Some((parent, _)) = val_field_origin.get(&a)
        && let Some(pln) = val_local_origin.get(parent)
        && inout_locals.contains(&pln.as_str())
    {
        return true;
    }
    false
}

/// For `taut-lower` indexed-`inout` RMW cells (`__rmw_cell_*`) whose sole `StoreLocal` loads a
/// record from `list_v[idx]` (optionally `parent_v.field[idx]`), returns:
/// - `store_origins`: `(BlockId, inst_idx)` -> `(Option<parent_rec_val>, list_val)` so `StoreLocal`
///   only marks the element record shared when `parent_rec` or `list` is actually shared at runtime.
/// - `rmw_cell_locals`: verified `__rmw_cell_*` local names safe for `mark_rec_slot_owned_rmw` on
///   their dead writeback `StoreIndex` (preserving `hdr == 3` across in-place mutations).
pub(crate) fn compute_rmw_cell_origins(
    f: &MirFunction,
    val_local_origin: &BTreeMap<MirVal, String>,
    val_field_origin: &BTreeMap<MirVal, (MirVal, String)>,
    uses_taut_rt: bool,
) -> (BTreeMap<(BlockId, usize), (Option<MirVal>, MirVal)>, BTreeSet<String>) {
    let mut store_origins: BTreeMap<(BlockId, usize), (Option<MirVal>, MirVal)> = BTreeMap::new();
    let mut rmw_cell_locals: BTreeSet<String> = BTreeSet::new();
    if !uses_taut_rt {
        return (store_origins, rmw_cell_locals);
    }
    let is_rmw_val = |n: &str| n.starts_with("__rmw_val_") || n.starts_with("__rmw_cell_");
    let mut store_count: BTreeMap<String, usize> = BTreeMap::new();
    let mut load_index_target: BTreeMap<(BlockId, MirVal), MirVal> = BTreeMap::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::LoadIndex { dst, target, .. } => {
                    load_index_target.insert((bb.id, *dst), *target);
                }
                MirInst::StoreLocal { name, .. } if is_rmw_val(name) => {
                    *store_count.entry(name.clone()).or_insert(0) += 1;
                }
                _ => {}
            }
        }
    }
    for bb in &f.blocks {
        for (ii, inst) in bb.insts.iter().enumerate() {
            if let MirInst::StoreLocal { name, val } = inst
                && is_rmw_val(name)
                && store_count.get(name) == Some(&1)
                && let Some(&list_v) = load_index_target.get(&(bb.id, *val))
            {
                if let Some(&(parent_v, _)) = val_field_origin.get(&list_v) {
                    if val_local_origin.contains_key(&parent_v) {
                        store_origins.insert((bb.id, ii), (Some(parent_v), list_v));
                        rmw_cell_locals.insert(name.clone());
                    }
                } else if val_local_origin.contains_key(&list_v) {
                    store_origins.insert((bb.id, ii), (None, list_v));
                    rmw_cell_locals.insert(name.clone());
                }
            }
        }
    }
    (store_origins, rmw_cell_locals)
}

/// Emit either the runtime container-guarded share check (for verified `__rmw_cell_*` slots)
/// or unconditional `emit_mark_record_shared` on a `StoreLocal` of an aliased heap record.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_store_local_record_share_guard(
    body_out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    next_tmp: &mut impl FnMut(&str) -> String,
    used_bcast: &mut bool,
    rmw_origin: Option<(Option<MirVal>, MirVal)>,
    vreg: &str,
    tn_opt: Option<&str>,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    uses_taut_rt: bool,
) {
    use std::fmt::Write as _;
    if let Some((parent_opt, list_v)) = rmw_origin
        && layouts.is_known_heap_record(tn_opt, unboxed_scalar_records)
    {
        extern_decls.insert(
            "kova_taut_mark_rec_shared_if_container_shared".to_string(),
            "extern fn @kova_taut_mark_rec_shared_if_container_shared(ptr<as0>, ptr<as0>, ptr<as0>) -> () cc(c)".to_string(),
        );
        let preg = if let Some(pv) = parent_opt {
            reg_name(pv)
        } else {
            let z = next_tmp("rcz");
            let zp = next_tmp("rczp");
            let _ = writeln!(body_out, "    {} = const.i64 0\n    store %bcast, {}, align 8\n    {} = load.ptr<as0> %bcast, align 8", z, z, zp);
            *used_bcast = true;
            zp
        };
        let _ = writeln!(body_out, "    call.void @kova_taut_mark_rec_shared_if_container_shared({}, {}, {})", preg, reg_name(list_v), vreg);
    } else {
        super::validate::emit_mark_record_shared(body_out, next_tmp, vreg, tn_opt, layouts, unboxed_scalar_records, uses_taut_rt);
    }
}

/// Fail-closed fixpoint identifying Taut functions whose every `Return(Some(rv))` returns a
/// freshly heap-allocated enum (`MirInst::AllocEnum` or forwarding call to another function in
/// this set, with zero aliasing escapes). Safe for callers to `kova_taut_free_words` after a
/// single moving `EnumFieldLoad` unwrap (or on discarded `Result` returns).
pub(crate) fn compute_fresh_enum_return_fns(
    funcs: &[&MirFunction],
    sigs: &BTreeMap<String, FnSig>,
    dead_return_fns: &BTreeSet<String>,
) -> BTreeSet<String> {
    let mut fresh_fns: BTreeSet<String> = funcs
        .iter()
        .filter(|f| {
            sigs.get(&f.name).is_some_and(|s| s.ret == KirRet::Scalar(KirScalar::Ptr))
                && !dead_return_fns.contains(&f.name)
        })
        .map(|f| f.name.clone())
        .collect();
    let mut changed = true;
    while changed {
        changed = false;
        let mut drop_fns: Vec<String> = Vec::new();
        for f in funcs {
            if !fresh_fns.contains(&f.name) {
                continue;
            }
            let mut local_fresh: BTreeSet<MirVal> = BTreeSet::new();
            let mut escaped: BTreeSet<MirVal> = BTreeSet::new();
            let mut has_ret = false;
            for bb in &f.blocks {
                for inst in &bb.insts {
                    match inst {
                        MirInst::AllocEnum { dst, .. } => {
                            local_fresh.insert(*dst);
                        }
                        MirInst::Call { dst, callee, .. } if fresh_fns.contains(callee) => {
                            local_fresh.insert(*dst);
                        }
                        _ => {
                            visit_inst_uses(inst, |v| {
                                escaped.insert(v);
                            });
                        }
                    }
                }
            }
            let mut ok = true;
            for bb in &f.blocks {
                if let MirTerminator::Return(opt) = &bb.term {
                    has_ret = true;
                    if !matches!(opt, Some(rv) if local_fresh.contains(rv) && !escaped.contains(rv)) {
                        ok = false;
                        break;
                    }
                }
            }
            if !has_ret || !ok {
                drop_fns.push(f.name.clone());
            }
        }
        for df in drop_fns {
            if fresh_fns.remove(&df) {
                changed = true;
            }
        }
    }
    fresh_fns
}

/// Compute exact `(BlockId, inst_idx)` `EnumFieldLoad` sites where a freshly heap-allocated enum
/// (`AllocEnum` or call to `fresh_enum_return_fns`) has zero escaping uses and is provably dead on
/// every forward path not passing through its defining block `def_bb`. Safe to emit
/// `call.void @kova_taut_free_words(target)` immediately after the `EnumFieldLoad`.
pub(crate) fn compute_freeable_enum_load_sites(
    f: &MirFunction,
    val_ty_names: &BTreeMap<MirVal, String>,
    dead_return_enum_allocs: &BTreeSet<MirVal>,
    fresh_enum_return_fns: &BTreeSet<String>,
    uses_taut_rt: bool,
) -> BTreeSet<(BlockId, usize)> {
    let mut sites = BTreeSet::new();
    if !uses_taut_rt {
        return sites;
    }
    let mut def_bb_of: BTreeMap<MirVal, BlockId> = BTreeMap::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::AllocEnum { dst, fields, .. }
                    if !fields.is_empty() && !dead_return_enum_allocs.contains(dst) =>
                {
                    def_bb_of.insert(*dst, bb.id);
                }
                MirInst::Call { dst, callee, .. } if fresh_enum_return_fns.contains(callee) => {
                    def_bb_of.insert(*dst, bb.id);
                }
                MirInst::MethodCall { dst, receiver, method, .. } => {
                    if let Some(rname) = val_ty_names.get(receiver).map(|s| strip_type_generics(s)) {
                        if fresh_enum_return_fns.contains(&format!("__m__{}__{}", rname, method)) {
                            def_bb_of.insert(*dst, bb.id);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    if def_bb_of.is_empty() {
        return sites;
    }

    // Track only candidates whose EVERY use is `EnumTagEq` or `EnumFieldLoad` (zero escapes!).
    let mut bad: BTreeSet<MirVal> = BTreeSet::new();
    let mut use_blocks: BTreeMap<MirVal, BTreeSet<BlockId>> = BTreeMap::new();
    let mut last_use_in_bb: BTreeMap<(MirVal, BlockId), usize> = BTreeMap::new();
    for bb in &f.blocks {
        for (ii, inst) in bb.insts.iter().enumerate() {
            match inst {
                MirInst::EnumTagEq { target, .. } | MirInst::EnumFieldLoad { target, .. } => {
                    if def_bb_of.contains_key(target) {
                        use_blocks.entry(*target).or_default().insert(bb.id);
                        last_use_in_bb.insert((*target, bb.id), ii);
                    }
                }
                _ => {
                    visit_inst_uses(inst, |v| {
                        if def_bb_of.contains_key(&v) {
                            bad.insert(v);
                        }
                    });
                }
            }
        }
        visit_term_uses(&bb.term, |v| {
            if def_bb_of.contains_key(&v) {
                bad.insert(v);
            }
        });
    }

    let succs: BTreeMap<BlockId, Vec<BlockId>> = f
        .blocks
        .iter()
        .map(|b| {
            let ss = match &b.term {
                MirTerminator::Jump { target, .. } => vec![*target],
                MirTerminator::Branch { then_bb, else_bb, .. } => vec![*then_bb, *else_bb],
                _ => Vec::new(),
            };
            (b.id, ss)
        })
        .collect();

    for bb in &f.blocks {
        for (ii, inst) in bb.insts.iter().enumerate() {
            if let MirInst::EnumFieldLoad { target, .. } = inst
                && let Some(&def_bb) = def_bb_of.get(target)
                && !bad.contains(target)
                && last_use_in_bb.get(&(*target, bb.id)) == Some(&ii)
            {
                // Verify no block reachable from `bb`'s successors (without passing through `def_bb`,
                // which redefines `target` on loop back-edges) contains any use of `target`.
                let ubs = &use_blocks[target];
                let mut visited: BTreeSet<BlockId> = BTreeSet::new();
                let mut stack: Vec<BlockId> = succs.get(&bb.id).cloned().unwrap_or_default();
                let mut live_after = false;
                while let Some(cur) = stack.pop() {
                    if cur == def_bb || !visited.insert(cur) {
                        continue;
                    }
                    if ubs.contains(&cur) {
                        live_after = true;
                        break;
                    }
                    if let Some(ns) = succs.get(&cur) {
                        stack.extend(ns.iter().copied());
                    }
                }
                if !live_after {
                    sites.insert((bb.id, ii));
                }
            }
        }
    }
    sites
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
    field_rmw_guarded_parent: &BTreeMap<MirVal, MirVal>,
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

    // 2. Classify each `FieldLoad` into always-safe, block-locally unsafe, or globally unsafe.
    let mut globally_unsafe_fields: BTreeSet<String> = BTreeSet::new();
    let mut block_unsafe_spans: BTreeMap<(BlockId, String), Vec<(usize, usize)>> = BTreeMap::new();
    // Per-FieldLoad tracking: (any_non_rc_store, block_local_ok, max_use_ii)
    let mut fl_state: BTreeMap<MirVal, (bool, bool, usize)> = BTreeMap::new();
    for (&fl, &(_, def_ii, _)) in &fl_defs {
        fl_state.insert(fl, (false, true, def_ii));
    }

    let mut note_fl_use = |v: MirVal,
                           use_bb: BlockId,
                           use_ii: usize,
                           ro_ok: bool,
                           rc_store_ok: bool,
                           rmw_end: Option<usize>| {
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
                    || field_rmw_guarded_parent.contains_key(val)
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

/// Plan for safely reclaiming overwritten COW `List`/`Bytes` slots (`StoreLocal` `rc_dec` of the
/// previous owned buffer, paired with null-zeroing the slot on ownership-transferring dead moves).
#[derive(Debug, Default)]
pub(crate) struct OverwriteReclaimPlan {
    pub(crate) locals: BTreeSet<String>,
    pub(crate) readonly_only_loads: BTreeSet<MirVal>,
}

/// Identify local / `inout` COW `List`/`Bytes` slots that are reassigned and satisfy the strict
/// slot-ownership invariant (slot always holds either `NULL` or a +1 owned Perceus handle).
#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_reclaim_overwrite_locals(
    f: &MirFunction,
    sigs: &BTreeMap<String, FnSig>,
    chain_plan: &BlockChainPlan,
    local_tys: &BTreeMap<String, KirScalar>,
    local_ty_names: &BTreeMap<String, String>,
    ssa_locals: &BTreeMap<String, SsaLocalMode>,
    stack_arrays: &StackArrayPlan,
    escaping_locals: &BTreeSet<String>,
    inout_param_map: &BTreeMap<String, usize>,
    unique_local_lists: &BTreeSet<String>,
    entry_unique_inout_lists: &BTreeSet<String>,
    val_live_local_copy: &BTreeSet<MirVal>,
    mvs_cow: &MvsCowInfo,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
) -> OverwriteReclaimPlan {
    let mut plan = OverwriteReclaimPlan::default();
    if !uses_taut_rt {
        return plan;
    }
    let is_rc_buf = |tn: Option<&str>| -> bool {
        is_known_list_ty_name(tn)
            || flat_pod_list_words_if_enabled(tn, flat_pod_enabled, meta).is_some()
            || tn.is_some_and(|t| strip_type_generics(t) == "Bytes")
    };
    let param_names: BTreeSet<&str> = f.params.iter().map(|(n, _)| n.as_str()).collect();
    let entry_bid = f.blocks.first().map(|b| b.id);
    let mut diamond_written: BTreeSet<String> = BTreeSet::new();
    for ch in &chain_plan.chains {
        for step in &ch.steps {
            if let ChainStep::SelectDiamond { live_written, .. } = step {
                diamond_written.extend(live_written.iter().cloned());
            }
        }
    }
    let mut block_param_vals: BTreeSet<MirVal> = BTreeSet::new();
    let mut unowned_borrowed_loads: BTreeSet<MirVal> = BTreeSet::new();
    for bb in &f.blocks {
        for bp in &bb.params {
            block_param_vals.insert(bp.val);
        }
        for inst in &bb.insts {
            if let MirInst::LoadLocal { dst, name, .. } = inst
                && !val_live_local_copy.contains(dst)
                && ((param_names.contains(name.as_str()) && !inout_param_map.contains_key(name))
                    || unique_local_lists.contains(name))
            {
                unowned_borrowed_loads.insert(*dst);
            }
        }
    }
    let mut store_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut has_non_entry_store: BTreeSet<String> = BTreeSet::new();
    let mut unsafe_store_locals: BTreeSet<String> = BTreeSet::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::StoreLocal { name, val } = inst {
                *store_counts.entry(name.clone()).or_insert(0) += 1;
                if Some(bb.id) != entry_bid {
                    has_non_entry_store.insert(name.clone());
                }
                if unowned_borrowed_loads.contains(val)
                    || (block_param_vals.contains(val) && !mvs_cow.val_borrowed_extract.contains(val))
                {
                    unsafe_store_locals.insert(name.clone());
                }
            }
        }
    }
    for (name, &lty) in local_tys {
        if lty != KirScalar::Ptr
            || name.starts_with("__mir_rmw_")
            || ssa_locals.contains_key(name)
            || stack_arrays.locals.contains_key(name)
            || escaping_locals.contains(name)
            || unique_local_lists.contains(name)
            || entry_unique_inout_lists.contains(name)
            || diamond_written.contains(name)
            || unsafe_store_locals.contains(name)
        {
            continue;
        }
        if !is_rc_buf(local_ty_names.get(name).map(String::as_str)) {
            continue;
        }
        let is_inout = inout_param_map.contains_key(name);
        if !is_inout && param_names.contains(name.as_str()) {
            continue;
        }
        let sc = store_counts.get(name).copied().unwrap_or(0);
        if is_inout {
            if sc == 0 {
                continue;
            }
        } else if sc < 2 && !has_non_entry_store.contains(name) {
            continue;
        }
        if !mvs_cow.fn_has_mutation && !mvs_cow.may_mutate_or_escape_locals.contains(name) {
            continue;
        }
        plan.locals.insert(name.clone());
    }
    if plan.locals.is_empty() {
        return plan;
    }

    // Track dead-move `LoadLocal`s on `plan.locals` that are ONLY read (never move ownership).
    let mut cand_loads: BTreeSet<MirVal> = BTreeSet::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::LoadLocal { dst, name, .. } = inst
                && plan.locals.contains(name)
                && !val_live_local_copy.contains(dst)
            {
                cand_loads.insert(*dst);
            }
        }
    }
    let mut non_ro: BTreeSet<MirVal> = BTreeSet::new();
    let mut used_any: BTreeSet<MirVal> = BTreeSet::new();
    let mut note = |v: MirVal, ro: bool| {
        if cand_loads.contains(&v) {
            used_any.insert(v);
            if !ro {
                non_ro.insert(v);
            }
        }
    };
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::LoadIndex { target, index, .. } => {
                    note(*target, true);
                    note(*index, true);
                }
                MirInst::BinOp { lhs, rhs, .. } => {
                    note(*lhs, true);
                    note(*rhs, true);
                }
                MirInst::UnaryOp { operand, .. } | MirInst::CastInt { operand, .. } => {
                    note(*operand, true);
                }
                MirInst::Call { callee, args, .. } => {
                    let ro = is_readonly_builtin_name(callee)
                        || sigs.get(callee).is_some_and(is_non_escaping_readonly_sig);
                    for a in args {
                        note(*a, ro);
                    }
                }
                MirInst::MethodCall { receiver, method, args, inout_slot, inout_field, .. } => {
                    let ro = inout_slot.is_none()
                        && inout_field.is_none()
                        && is_readonly_method_name(method);
                    note(*receiver, ro);
                    for a in args {
                        note(*a, ro);
                    }
                }
                _ => {
                    visit_inst_uses(inst, &mut |v| note(v, false));
                }
            }
        }
        visit_term_uses(&bb.term, &mut |v| note(v, false));
    }
    for v in cand_loads {
        if used_any.contains(&v) && !non_ro.contains(&v) {
            plan.readonly_only_loads.insert(v);
        }
    }
    plan
}
