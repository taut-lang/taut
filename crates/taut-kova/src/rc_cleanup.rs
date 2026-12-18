//! Perceus RC Cleanup for Fresh COW Temporaries, `List[CowRc]` Element RC & Non-POD Enums (DEF-149).
//!
//! Complements `drop_ir.rs` and `reclaim.rs` with three sound, fail-closed reclamation passes:
//!   1. **`List[CowRc]` element-RC classification** (`list_elem_is_taut_obj_cow_rc`): distinguishes
//!      `TautObj`-backed elements (`Text`, `Bytes`, `List[...]`) from boxed heap records (which
//!      carry `ptr[-8]` pre-headers and use `@__kova_drop_list_<Rec>` instead of `rc_mask = -1`).
//!   2. **Interprocedural fresh COW return analysis & SSA temp reclamation**
//!      (`compute_fresh_cow_return_fns`, `compute_fresh_cow_temp_plan`): tracks functions and
//!      builtins guaranteed to return fresh owned `rc == 1` (or immortal `rc < 0`) `TautObj`
//!      handles, and reclaims both `0`-use discarded results (`let _x = make_text(99)`) and
//!      read-only-only fresh SSA COW temporaries (`"hello_" ++ k.to_s()`, `let b = a ++ "_world"`).
//!   3. **Type-directed non-POD enum drop helpers** (`EnumDropDescriptor`, `build_enum_drop_map`,
//!      `emit_enum_drop_helper`): generates pure-KIR `@__kova_drop_enum_<Enum>` helpers switching
//!      on variant tags to drop owned `Text`/`Bytes`/`List`/record/nested-enum payloads while
//!      respecting `hdr == 0` (`.rodata` singletons), `hdr == 5` (stack `agg_slots`, never freed),
//!      `hdr == 1` (heap unique), and `hdr == 3` (child slot-owned).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use taut_mir::{BlockId, MirFunction, MirInst, MirTerminator, MirVal};

use super::drop_ir::{
    FLAT_SHELL_DROP_KEY, RecordDropDescriptor, RecordDropGraph,
    canonical_tuple_drop_key, extract_tuple_elem_types, normalize_drop_ty_name,
};
use super::prep::KovaProgramMeta;
use super::reclaim::{
    FreeableEnumPlan, block_always_traps, compute_reachable_block_ids,
};
use super::ssa_opt::{visit_inst_uses, visit_term_uses};
use super::types::*;
use super::validate::{MvsCowInfo, is_cow_rc_ty};

pub(crate) const ENUM_DROP_KEY_PREFIX: &str = "__enum__";

/// True iff `list_tn` is `List[Elem]` where `Elem` is a pure `TautObj`-headered COW RC value
/// (`Text`, `Bytes`, `Channel[Scalar]`, or `List[...]` NOT requiring custom `@__kova_drop_list_*`
/// destruction) — strictly unified with `RecordDropGraph::list_elem_rec_key` so allocation
/// (`rc_mask`), slice/extend retention, and destruction 100% agree for every element type.
pub(crate) fn list_elem_is_taut_obj_cow_rc(
    list_tn: Option<&str>,
    flat_pod_enabled: &BTreeSet<String>,
    record_drop_graph: &RecordDropGraph,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
) -> bool {
    let Some(tn) = list_tn.map(str::trim) else {
        return false;
    };
    let Some(elem) = extract_generic_arg(tn, "List", 0) else {
        return false;
    };
    if record_drop_graph
        .list_elem_rec_key(Some(tn), flat_pod_enabled)
        .is_some()
    {
        return false;
    }
    let e = elem.trim();
    let ebase = strip_type_generics(e);
    let enorm = normalize_drop_ty_name(e);
    let enorm_base = strip_type_generics(&enorm);
    if layouts.is_known_heap_record_or_enum(Some(e), unboxed_scalar_records)
        || layouts.is_known_heap_record_or_enum(Some(&enorm), unboxed_scalar_records)
    {
        return false;
    }
    matches!(ebase.as_str(), "Text" | "String" | "Bytes")
        || matches!(enorm_base.as_str(), "Text" | "String" | "Bytes")
        || is_cow_rc_ty(Some(e), flat_pod_enabled, meta)
}

/// Builtins guaranteed to allocate a fresh `rc == 1` (or immortal `rc < 0`) `TautObj` COW handle
/// without ever returning an un-`rc_inc`'d borrowed argument. Routes through the single
/// authoritative `taut_mir::rc_analysis::classify_common_builtin_rc_return` + `CORE_SYSCALLS`
/// (`taut_lower::common::lookup_core_syscall`) plus Kova-specific constructor aliases.
pub(crate) fn is_fresh_cow_builtin(callee: &str) -> bool {
    if let Some(cls) = taut_mir::rc_analysis::classify_common_builtin_rc_return(callee) {
        return matches!(cls, taut_mir::rc_analysis::BuiltinRcReturn::FreshOwned)
            && !taut_mir::rc_analysis::is_consuming_cow_builtin(callee)
            && !matches!(
                callee,
                "rc_freeze_immortal" | "chan_recv" | "chan_try_recv" | "weak_upgrade"
            );
    }
    if let Some(spec) = taut_lower::common::lookup_core_syscall(callee) {
        return spec.returns_rc
            && !taut_mir::rc_analysis::is_consuming_cow_builtin(callee)
            && !matches!(
                callee,
                "rc_freeze_immortal" | "chan_recv" | "chan_try_recv" | "weak_upgrade"
            )
            && !callee.starts_with("simd_")
            && !callee.starts_with("gpu_shared_");
    }
    matches!(
        callee,
        "Bytes.new"
            | "Bytes.with_capacity"
            | "Bytes.filled"
            | "Bytes.zeroed"
            | "__m__Bytes__new"
            | "__m__Bytes__with_capacity"
            | "__m__Bytes__filled"
            | "__m__Bytes__zeroed"
            | "bytes_new_cap"
            | "bytes_with_capacity"
            | "bytes_zeroed"
            | "bytes_from_text"
            | "bytes_copy_slice"
            | "bytes_to_hex"
            | "bytes_clone"
            | "Text.from_int"
            | "Text.from_float"
            | "Text.from_byte"
            | "Text.from_cstr"
            | "text_slice"
            | "str_replace_all"
            | "text_replace_all"
            | "str_trim"
            | "str_to_lower"
            | "str_to_upper"
            | "text_from_cstr"
            | "text_from_bytes"
            | "text_clone"
            | "List.filled"
            | "list_filled"
            | "list_clone"
            | "taut_mutex_new"
            | "taut_chan_new"
            | "taut_chan_bounded"
            | "taut_atomic_new"
            | "taut_weak_new"
            | "__make_closure"
            | "__cell_new"
    )
}

/// Builtin container methods guaranteed to return a fresh `rc == 1` `TautObj` COW handle
/// (consuming the receiver read-only).
pub(crate) fn is_fresh_cow_method(method: &str) -> bool {
    matches!(method, "to_bytes" | "to_text")
}

/// True iff instruction `inst` directly produces a fresh owned (or immortal `.rodata`) COW handle.
pub(crate) fn inst_produces_fresh_cow(
    inst: &MirInst,
    val_ty_names: &BTreeMap<MirVal, String>,
    fresh_cow_return_fns: &BTreeSet<String>,
    stack_array_init_allocs: &BTreeSet<MirVal>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
) -> Option<MirVal> {
    match inst {
        MirInst::AllocList { dst, .. } if !stack_array_init_allocs.contains(dst) => Some(*dst),
        MirInst::BinOp { dst, op, .. } if op == "Concat" => Some(*dst),
        MirInst::Call { dst, callee, .. }
            if is_fresh_cow_builtin(callee)
                || fresh_cow_return_fns.contains(callee)
                || (callee == "__call_closure"
                    && is_cow_rc_ty(
                        val_ty_names.get(dst).map(String::as_str),
                        flat_pod_enabled,
                        meta,
                    )) =>
        {
            Some(*dst)
        }
        MirInst::MethodCall {
            dst,
            receiver,
            method,
            inout_slot,
            inout_field,
            ..
        } => {
            if inout_slot.is_none() && inout_field.is_none() && is_fresh_cow_method(method) {
                return Some(*dst);
            }
            if let Some(rname) = val_ty_names.get(receiver).map(|s| strip_type_generics(s)) {
                let mkey = format!("__m__{}__{}", rname, method);
                if fresh_cow_return_fns.contains(&mkey) {
                    return Some(*dst);
                }
            }
            None
        }
        _ => None,
    }
}

/// Collects functions that may be invoked externally or indirectly (C FFI exports, `main`,
/// closures/lambdas, `dyn trait` vtable methods, or any function whose name appears in a
/// `ConstText` used by `__make_closure` / `fn_addr`). Direct-only functions outside this set
/// follow Kova's owned-transfer convention for non-RO `CowRc` parameters.
pub(crate) fn compute_indirect_or_exported_fns(
    funcs: &[&MirFunction],
    meta: Option<&KovaProgramMeta>,
) -> BTreeSet<String> {
    let mut out: BTreeSet<String> = BTreeSet::new();
    let fn_names: BTreeSet<&str> = funcs.iter().map(|f| f.name.as_str()).collect();
    for f in funcs {
        if f.name == "main"
            || f.is_used
            || f.name.starts_with("__closure_")
            || f.name.starts_with("__lambda_")
            || f.name.starts_with("__dyn_")
            || f.name.starts_with("__vtable_")
            || f.name.starts_with("__i__")
            || f.name.starts_with("__test_")
            || f.name.starts_with("__taut_test_")
            || meta.is_some_and(|m| m.ffi_exports.contains_key(&f.name))
        {
            out.insert(f.name.clone());
        }
        for bb in &f.blocks {
            for inst in &bb.insts {
                if let MirInst::ConstText { val, .. } = inst
                    && fn_names.contains(val.as_str())
                {
                    out.insert(val.clone());
                }
            }
        }
    }
    out
}

/// Fail-closed interprocedural fixpoint identifying Taut functions whose every reachable
/// `Return(Some(rv))` returns a fresh owned `rc == 1` (or immortal `.rodata` `rc == -1`)
/// `TautObj` COW handle (`Text` / `Bytes` / `List[...]`).
///
/// Crucially excludes identity/projection functions that return an un-`rc_inc`'d borrowed
/// parameter (`fn id(s Text) Text { s }`), preventing any caller double-free!
#[allow(clippy::type_complexity)]
pub(crate) fn compute_fresh_cow_return_fns(
    funcs: &[&MirFunction],
    inferred_funcs: &[(
        BTreeMap<MirVal, KirScalar>,
        BTreeMap<String, KirScalar>,
        BTreeMap<MirVal, String>,
        BTreeMap<String, String>,
    )],
    sigs: &BTreeMap<String, FnSig>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
) -> BTreeSet<String> {
    let mut fresh_fns: BTreeSet<String> = funcs
        .iter()
        .filter(|f| {
            sigs.get(&f.name).is_some_and(|s| {
                s.ret == KirRet::Scalar(KirScalar::Ptr)
                    && is_cow_rc_ty(Some(s.ret_ty_name.as_str()), flat_pod_enabled, meta)
            })
        })
        .map(|f| f.name.clone())
        .collect();
    if fresh_fns.is_empty() {
        return fresh_fns;
    }
    let reachable_per_fn: Vec<BTreeSet<BlockId>> =
        funcs.iter().map(|f| compute_reachable_block_ids(f)).collect();

    let mut changed = true;
    while changed {
        changed = false;
        let mut drop_fns: Vec<String> = Vec::new();
        for (fi, f) in funcs.iter().enumerate() {
            if !fresh_fns.contains(&f.name) {
                continue;
            }
            let reachable = &reachable_per_fn[fi];
            let (_, _, ref val_ty_names, _) = inferred_funcs[fi];
            let fsig_opt = sigs.get(&f.name);
            let param_idx_by_name: BTreeMap<&str, usize> = f
                .params
                .iter()
                .enumerate()
                .map(|(pi, (n, _))| (n.as_str(), pi))
                .collect();
            let mut local_fresh: BTreeSet<MirVal> = BTreeSet::new();
            let mut bad_locals: BTreeSet<String> = BTreeSet::new();
            let mut local_stores: BTreeMap<String, Vec<MirVal>> = BTreeMap::new();
            let mut local_loads: BTreeMap<MirVal, String> = BTreeMap::new();
            for bb in &f.blocks {
                if !reachable.contains(&bb.id) {
                    continue;
                }
                for inst in &bb.insts {
                    match inst {
                        MirInst::ConstText { dst, .. }
                        | MirInst::AllocList { dst, .. }
                        | MirInst::TupleLoad { dst, .. }
                        | MirInst::EnumFieldLoad { dst, .. }
                        | MirInst::FieldLoad { dst, .. }
                        | MirInst::LoadIndex { dst, .. } => {
                            // `ConstText` (immortal), `AllocList` (+1), and extract loads (moving
                            // unwraps are +1; borrowed extracts emit `rc_inc` at `StoreLocal` and
                            // `Return` via `val_borrowed_extract`) all yield `+1` on return!
                            local_fresh.insert(*dst);
                        }
                        MirInst::BinOp { dst, op, .. } if op == "Concat" => {
                            local_fresh.insert(*dst);
                        }
                        MirInst::Call { dst, callee, .. }
                            if is_fresh_cow_builtin(callee)
                                || fresh_fns.contains(callee)
                                || (callee == "__call_closure"
                                    && is_cow_rc_ty(
                                        val_ty_names.get(dst).map(String::as_str),
                                        flat_pod_enabled,
                                        meta,
                                    )) =>
                        {
                            local_fresh.insert(*dst);
                        }
                        MirInst::MethodCall {
                            dst,
                            receiver,
                            method,
                            inout_slot,
                            inout_field,
                            ..
                        } => {
                            if inout_slot.is_none()
                                && inout_field.is_none()
                                && is_fresh_cow_method(method)
                            {
                                local_fresh.insert(*dst);
                            } else if let Some(rname) =
                                val_ty_names.get(receiver).map(|s| strip_type_generics(s))
                            {
                                let mkey = format!("__m__{}__{}", rname, method);
                                if fresh_fns.contains(&mkey) {
                                    local_fresh.insert(*dst);
                                }
                            } else {
                                let suffix = format!("__{}", method);
                                let mut any = false;
                                let mut all_fresh = true;
                                for sname in sigs.keys() {
                                    if sname.starts_with("__m__") && sname.ends_with(&suffix) {
                                        any = true;
                                        if !fresh_fns.contains(sname) {
                                            all_fresh = false;
                                            break;
                                        }
                                    }
                                }
                                if any && all_fresh {
                                    local_fresh.insert(*dst);
                                }
                            }
                        }
                        MirInst::LoadLocal { dst, name, .. } => {
                            if let Some(&pi) = param_idx_by_name.get(name.as_str()) {
                                // Every non-RO `CowContainer` param is either transferred `+1`
                                // (`owned_value_params`) or `rc_inc`'d on `Return` via
                                // `val_live_local_copy` (`preserve_all_params_live_out` / `inout`).
                                if fsig_opt.is_none_or(|s| !s.param_is_non_escaping_ro(pi)) {
                                    local_fresh.insert(*dst);
                                } else {
                                    bad_locals.insert(name.clone());
                                }
                            } else {
                                local_loads.insert(*dst, name.clone());
                            }
                        }
                        MirInst::StoreLocal { name, val } => {
                            if param_idx_by_name.contains_key(name.as_str()) {
                                bad_locals.insert(name.clone());
                            } else {
                                local_stores.entry(name.clone()).or_default().push(*val);
                            }
                        }
                        MirInst::AddrOfLocal { name, .. } => {
                            bad_locals.insert(name.clone());
                        }
                        _ => {}
                    }
                }
            }

            // Build incoming CFG edges for `BlockParam` merge propagation.
            let mut incoming: BTreeMap<(BlockId, usize), Vec<MirVal>> = BTreeMap::new();
            for bb in &f.blocks {
                if !reachable.contains(&bb.id) || block_always_traps(bb) {
                    continue;
                }
                match &bb.term {
                    MirTerminator::Jump { target, args } => {
                        for (k, a) in args.iter().enumerate() {
                            incoming.entry((*target, k)).or_default().push(*a);
                        }
                    }
                    MirTerminator::Branch {
                        then_bb,
                        then_args,
                        else_bb,
                        else_args,
                        ..
                    } => {
                        for (k, a) in then_args.iter().enumerate() {
                            incoming.entry((*then_bb, k)).or_default().push(*a);
                        }
                        for (k, a) in else_args.iter().enumerate() {
                            incoming.entry((*else_bb, k)).or_default().push(*a);
                        }
                    }
                    _ => {}
                }
            }

            // Greatest-fixpoint propagation across non-param locals and `BlockParam`s so
            // self-mutating COW builders (`var out = bytes_new(64); out = bytes_push_u64_be(out, h); return out`,
            // `while ... { s = s ++ ch }`, `var w = []; w = list_push(w, x)`) don't deadlock on
            // circular `LoadLocal -> mutating_op -> StoreLocal` dependencies!
            let base_fresh = local_fresh.clone();
            let mut fresh_locals: BTreeSet<String> = local_stores
                .iter()
                .filter(|(lname, stores)| !bad_locals.contains(*lname) && !stores.is_empty())
                .map(|(lname, _)| lname.clone())
                .collect();
            let mut fresh_bparams: BTreeSet<(BlockId, usize)> = incoming
                .iter()
                .filter(|(_, in_args)| !in_args.is_empty())
                .map(|(k, _)| *k)
                .collect();
            let bparam_val_by_key: BTreeMap<(BlockId, usize), MirVal> = f
                .blocks
                .iter()
                .filter(|bb| reachable.contains(&bb.id))
                .flat_map(|bb| {
                    bb.params
                        .iter()
                        .enumerate()
                        .map(move |(k, p)| ((bb.id, k), p.val))
                })
                .collect();
            let is_cow_mut_preserving_call = |callee: &str| -> bool {
                matches!(
                    callee,
                    "push"
                        | "list_push"
                        | "list_pop_shrink"
                        | "list_clear"
                        | "list_extend"
                        | "bytes_push"
                        | "bytes_set"
                        | "bytes_clear"
                        | "bytes_append"
                        | "bytes_append_range"
                        | "bytes_push_text"
                        | "bytes_write_text"
                        | "bytes_push_u16_le"
                        | "bytes_push_u16_be"
                        | "bytes_push_u32_le"
                        | "bytes_push_u32_be"
                        | "bytes_push_u64_le"
                        | "bytes_push_u64_be"
                        | "bytes_write_u16_le"
                        | "bytes_write_u16_be"
                        | "bytes_write_u32_le"
                        | "bytes_write_u32_be"
                        | "bytes_write_u64_le"
                        | "bytes_write_u64_be"
                )
            };
            let compute_derived_fresh =
                |flocs: &BTreeSet<String>, fbps: &BTreeSet<(BlockId, usize)>| -> BTreeSet<MirVal> {
                    let mut vals = base_fresh.clone();
                    for (ld_val, lname) in &local_loads {
                        if flocs.contains(lname) {
                            vals.insert(*ld_val);
                        }
                    }
                    for key in fbps {
                        if let Some(&pv) = bparam_val_by_key.get(key) {
                            vals.insert(pv);
                        }
                    }
                    let mut dchanged = true;
                    while dchanged {
                        dchanged = false;
                        for bb in &f.blocks {
                            if !reachable.contains(&bb.id) {
                                continue;
                            }
                            for inst in &bb.insts {
                                if let MirInst::Call {
                                    dst, callee, args, ..
                                } = inst
                                    && !vals.contains(dst)
                                    && !args.is_empty()
                                    && is_cow_mut_preserving_call(callee.as_str())
                                    && vals.contains(&args[0])
                                {
                                    vals.insert(*dst);
                                    dchanged = true;
                                }
                            }
                        }
                    }
                    vals
                };
            loop {
                let derived = compute_derived_fresh(&fresh_locals, &fresh_bparams);
                let mut shrunk = false;
                fresh_locals.retain(|lname| {
                    let ok = local_stores
                        .get(lname)
                        .is_some_and(|stores| stores.iter().all(|v| derived.contains(v)));
                    if !ok {
                        shrunk = true;
                    }
                    ok
                });
                fresh_bparams.retain(|key| {
                    let ok = incoming
                        .get(key)
                        .is_some_and(|in_args| in_args.iter().all(|a| derived.contains(a)));
                    if !ok {
                        shrunk = true;
                    }
                    ok
                });
                if !shrunk {
                    // Groundness check: ensure every surviving local / block param is reachable
                    // from at least one `base_fresh` producer (rejecting pure dead self-cycles).
                    let mut grounded_vals = base_fresh.clone();
                    let mut grounded_locals: BTreeSet<String> = BTreeSet::new();
                    let mut grounded_bparams: BTreeSet<(BlockId, usize)> = BTreeSet::new();
                    let mut gchanged = true;
                    while gchanged {
                        gchanged = false;
                        for bb in &f.blocks {
                            if !reachable.contains(&bb.id) {
                                continue;
                            }
                            for inst in &bb.insts {
                                if let MirInst::Call {
                                    dst, callee, args, ..
                                } = inst
                                    && !grounded_vals.contains(dst)
                                    && !args.is_empty()
                                    && is_cow_mut_preserving_call(callee.as_str())
                                    && grounded_vals.contains(&args[0])
                                {
                                    grounded_vals.insert(*dst);
                                    gchanged = true;
                                }
                            }
                        }
                        for lname in &fresh_locals {
                            if !grounded_locals.contains(lname)
                                && local_stores
                                    .get(lname)
                                    .is_some_and(|st| st.iter().any(|v| grounded_vals.contains(v)))
                            {
                                grounded_locals.insert(lname.clone());
                                for (ld_val, ln) in &local_loads {
                                    if ln == lname {
                                        grounded_vals.insert(*ld_val);
                                    }
                                }
                                gchanged = true;
                            }
                        }
                        for key in &fresh_bparams {
                            if !grounded_bparams.contains(key)
                                && incoming
                                    .get(key)
                                    .is_some_and(|ins| ins.iter().any(|a| grounded_vals.contains(a)))
                            {
                                grounded_bparams.insert(*key);
                                if let Some(&pv) = bparam_val_by_key.get(key) {
                                    grounded_vals.insert(pv);
                                }
                                gchanged = true;
                            }
                        }
                    }
                    local_fresh = compute_derived_fresh(&grounded_locals, &grounded_bparams);
                    break;
                }
            }

            let mut has_ret = false;
            let mut ok = true;
            for bb in &f.blocks {
                if !reachable.contains(&bb.id) || block_always_traps(bb) {
                    continue;
                }
                if let MirTerminator::Return(opt) = &bb.term {
                    has_ret = true;
                    if !matches!(opt, Some(rv) if local_fresh.contains(rv)) {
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

/// Fail-closed reclamation plan for unstored fresh SSA COW temporaries (`Text`, `Bytes`, `List`)
/// and unstored fresh RO-only non-POD enums (`JStr(raw).stringify()`, `Ok(v) => v.as_str()`):
/// - `after_def_discard`: `0`-use discarded COW results (`let _x = make_text(99)`).
/// - `after_inst`: RO-only fresh SSA COW temps dropped right after their last reachable use.
/// - `on_branch_entry`: sole-predecessor dead-branch COW drops & unused fresh COW `BlockParam`s.
/// - `after_inst_enums` / `on_branch_entry_enums`: RO-only fresh non-POD enums (outside `FreeableEnumPlan`).
#[derive(Debug, Default)]
pub(crate) struct FreshCowTempPlan {
    pub(crate) after_def_discard: BTreeMap<(BlockId, usize), MirVal>,
    pub(crate) after_inst: BTreeMap<(BlockId, usize), Vec<MirVal>>,
    pub(crate) on_branch_entry: BTreeMap<BlockId, Vec<MirVal>>,
    pub(crate) after_inst_enums: BTreeMap<(BlockId, usize), Vec<MirVal>>,
    pub(crate) on_branch_entry_enums: BTreeMap<BlockId, Vec<MirVal>>,
    /// Borrowed `CowContainer` args passed on `Jump` edges into mixed fresh+borrowed non-loop
    /// `BlockParam`s (`let rest = if cond { s[2..] } else { s }`) — emit `kova_taut_rc_inc` on
    /// the borrowed edge so the merged `BlockParam` is uniformly `+1` owned.
    pub(crate) jump_edge_cow_rc_inc: BTreeMap<BlockId, Vec<MirVal>>,
    /// Borrowed `CowContainer` args passed on `Branch` (`then`, `else`) edges into mixed
    /// fresh+borrowed non-loop `BlockParam`s.
    pub(crate) branch_edge_cow_rc_inc: BTreeMap<BlockId, (Vec<MirVal>, Vec<MirVal>)>,
    /// Fresh COW temps dropped right before block terminator (AFTER `Return`/`Jump`/`Branch`
    /// borrowed-child `rc_inc`s!).
    pub(crate) before_term_cow_drops: BTreeMap<BlockId, Vec<MirVal>>,
    /// Edge-specific drops on `Jump` edges into multi-predecessor join blocks.
    pub(crate) jump_edge_cow_drops: BTreeMap<BlockId, Vec<MirVal>>,
    /// Edge-specific drops on `Branch` (`then`, `else`) edges into multi-predecessor join blocks.
    pub(crate) branch_edge_cow_drops: BTreeMap<BlockId, (Vec<MirVal>, Vec<MirVal>)>,
    /// Non-loop COW `BlockParam`s promoted to `+1` owned (via `pre_promoted` or
    /// `compute_fresh_cow_temp_plan`); excluded from `rec_rc` borrow propagation so branch-local
    /// records supplying retained children to promoted COW joins do not leak.
    pub(crate) owned_block_params: BTreeSet<MirVal>,
    /// Branch-local fresh COW temps whose derived raw pointers cross a non-dominating join;
    /// backed by a zero-initialized entry slot `%cow_own_<val>` and dropped+zeroed post-join.
    pub(crate) carrier_slots: BTreeSet<MirVal>,
    /// Store freshly-defined carrier-backed COW value into `%cow_own_<val>` right after `(bb, ii)`.
    pub(crate) carrier_store_after_inst: BTreeMap<(BlockId, usize), MirVal>,
    /// Store carrier-backed `BlockParam` COW value into `%cow_own_<val>` at entry of `bb`.
    pub(crate) carrier_store_on_entry: BTreeMap<BlockId, Vec<MirVal>>,
}

/// Build `(val_def_bb, proj_parent, local_store_bbs)` to detect borrowed projections (`LoadIndex`,
/// `FieldLoad`, `TupleLoad`, `EnumFieldLoad`) whose owning parent is defined in a block that does
/// NOT dominate a join block `join_bb` (e.g. `if c { make_list()[0] } else { fallback }`).
#[allow(clippy::type_complexity)]
fn build_branch_borrowed_info(
    f: &MirFunction,
) -> (
    BTreeMap<MirVal, BlockId>,
    BTreeMap<MirVal, MirVal>,
    BTreeMap<String, Vec<BlockId>>,
) {
    let mut val_def_bb: BTreeMap<MirVal, BlockId> = BTreeMap::new();
    let mut proj_parent: BTreeMap<MirVal, MirVal> = BTreeMap::new();
    let mut local_store_bbs: BTreeMap<String, Vec<BlockId>> = BTreeMap::new();
    for bb in &f.blocks {
        for bp in &bb.params {
            val_def_bb.insert(bp.val, bb.id);
        }
        for inst in &bb.insts {
            if let Some(d) = super::ssa_promote::inst_dst(inst) {
                val_def_bb.insert(d, bb.id);
            }
            match inst {
                MirInst::FieldLoad { dst, target, .. }
                | MirInst::TupleLoad { dst, target, .. }
                | MirInst::EnumFieldLoad { dst, target, .. }
                | MirInst::LoadIndex { dst, target, .. } => {
                    proj_parent.insert(*dst, *target);
                }
                MirInst::StoreLocal { name, .. } => {
                    local_store_bbs.entry(name.clone()).or_default().push(bb.id);
                }
                _ => {}
            }
        }
    }
    (val_def_bb, proj_parent, local_store_bbs)
}

fn borrowed_child_escapes_dom(
    start: MirVal,
    join_bb: BlockId,
    doms: &BTreeMap<BlockId, BTreeSet<BlockId>>,
    val_def_bb: &BTreeMap<MirVal, BlockId>,
    proj_parent: &BTreeMap<MirVal, MirVal>,
    load_local_of: &BTreeMap<MirVal, String>,
    local_store_bbs: &BTreeMap<String, Vec<BlockId>>,
) -> bool {
    let join_dom = doms.get(&join_bb);
    let mut cur = start;
    let mut seen: BTreeSet<MirVal> = BTreeSet::new();
    while let Some(&p) = proj_parent.get(&cur) {
        if !seen.insert(p) {
            break;
        }
        if let Some(ln) = load_local_of.get(&p) {
            if let Some(sbbs) = local_store_bbs.get(ln)
                && !sbbs.is_empty()
                && sbbs
                    .iter()
                    .all(|sb| join_dom.is_none_or(|d| !d.contains(sb)))
            {
                return true;
            }
        } else if let Some(&pdb) = val_def_bb.get(&p)
            && join_dom.is_none_or(|d| !d.contains(&pdb))
        {
            return true;
        }
        cur = p;
    }
    false
}

#[derive(Debug, Default)]
pub(crate) struct PrePromotedCowBlockParams {
    pub(crate) promoted_bparams: BTreeMap<MirVal, BlockId>,
    pub(crate) jump_edge_cow_rc_inc: BTreeMap<BlockId, Vec<MirVal>>,
    pub(crate) branch_edge_cow_rc_inc: BTreeMap<BlockId, (Vec<MirVal>, Vec<MirVal>)>,
}

/// Pre-Perceus promotion of non-loop mixed fresh+borrowed `CowContainer` `BlockParam`s
/// (e.g. `let kbuf = if key.len() > 64 { sha256(key) } else { key }`,
/// `let rest = if s.starts_with("_Z") { s[2..] } else { s }`).
///
/// Running this BEFORE `build_kova_perceus_plan` & `compute_ssa_locals` ensures that when
/// the promoted `+1` `BlockParam` is stored into a local (`kbuf`, `eff_salt`, `rest`),
/// `perceus_plan` immediately sees it as an owned local (adding exit/overwrite drops and
/// preventing `ssa_locals` from stripping its stack slot across loops/tailcalls!).
#[allow(clippy::too_many_arguments)]
pub(crate) fn promote_mixed_cow_block_params(
    f: &MirFunction,
    fsig: &FnSig,
    val_tys: &BTreeMap<MirVal, KirScalar>,
    val_ty_names: &BTreeMap<MirVal, String>,
    val_live_local_copy: &BTreeSet<MirVal>,
    mvs_cow: &mut MvsCowInfo,
    fresh_cow_return_fns: &BTreeSet<String>,
    stack_array_init_allocs: &BTreeSet<MirVal>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
) -> PrePromotedCowBlockParams {
    let mut out = PrePromotedCowBlockParams::default();
    if !uses_taut_rt {
        return out;
    }
    let reachable = compute_reachable_block_ids(f);
    let mut total_uses: BTreeMap<MirVal, usize> = BTreeMap::new();
    let mut load_local_of: BTreeMap<MirVal, String> = BTreeMap::new();
    let mut stores_of_val: BTreeMap<MirVal, Vec<String>> = BTreeMap::new();
    let mut immortal_vals: BTreeSet<MirVal> = BTreeSet::new();
    let mut owned_vals: BTreeSet<MirVal> = BTreeSet::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            visit_inst_uses(inst, |v| {
                *total_uses.entry(v).or_insert(0) += 1;
            });
            match inst {
                MirInst::ConstText { dst, .. } => {
                    immortal_vals.insert(*dst);
                }
                MirInst::LoadLocal { dst, name, .. } => {
                    load_local_of.insert(*dst, name.clone());
                }
                MirInst::StoreLocal { name, val } => {
                    stores_of_val.entry(*val).or_default().push(name.clone());
                }
                _ => {}
            }
            if let Some(dst) = inst_produces_fresh_cow(
                inst,
                val_ty_names,
                fresh_cow_return_fns,
                stack_array_init_allocs,
                flat_pod_enabled,
                meta,
            ) {
                owned_vals.insert(dst);
            } else if let MirInst::EnumFieldLoad { dst, .. } | MirInst::TupleLoad { dst, .. } =
                inst
                && (mvs_cow.moving_enum_unwraps.contains(dst)
                    || mvs_cow.moving_tuple_unwraps.contains(dst))
                && val_tys.get(dst) == Some(&KirScalar::Ptr)
                && is_cow_rc_ty(
                    val_ty_names.get(dst).map(String::as_str),
                    flat_pod_enabled,
                    meta,
                )
            {
                owned_vals.insert(*dst);
            } else if let MirInst::FieldLoad { dst, .. } = inst
                && mvs_cow.promoted_cow_field_loads.contains(dst)
            {
                owned_vals.insert(*dst);
            }
        }
        visit_term_uses(&bb.term, |v| {
            *total_uses.entry(v).or_insert(0) += 1;
        });
    }
    let borrowed_param_names: BTreeSet<&str> = f
        .params
        .iter()
        .enumerate()
        .filter(|(pi, _)| !fsig.callee_owns_cow_param(*pi))
        .map(|(_, (nm, _))| nm.as_str())
        .collect();
    let mut succs_all: BTreeMap<BlockId, Vec<BlockId>> = BTreeMap::new();
    let mut preds_all: BTreeMap<BlockId, Vec<BlockId>> = BTreeMap::new();
    let mut incoming: BTreeMap<(BlockId, usize), Vec<(BlockId, u8, MirVal)>> = BTreeMap::new();
    for bb in &f.blocks {
        if !reachable.contains(&bb.id) || block_always_traps(bb) {
            continue;
        }
        let ss = match &bb.term {
            MirTerminator::Jump { target, args } => {
                for (k, a) in args.iter().enumerate() {
                    incoming.entry((*target, k)).or_default().push((bb.id, 0, *a));
                }
                vec![*target]
            }
            MirTerminator::Branch {
                then_bb,
                then_args,
                else_bb,
                else_args,
                ..
            } => {
                for (k, a) in then_args.iter().enumerate() {
                    incoming.entry((*then_bb, k)).or_default().push((bb.id, 1, *a));
                }
                for (k, a) in else_args.iter().enumerate() {
                    incoming.entry((*else_bb, k)).or_default().push((bb.id, 2, *a));
                }
                vec![*then_bb, *else_bb]
            }
            _ => Vec::new(),
        };
        for &s in &ss {
            preds_all.entry(s).or_default().push(bb.id);
        }
        succs_all.insert(bb.id, ss);
    }
    let entry_bb = f.blocks.first().map(|b| b.id);
    let is_loop_header = |hdr: BlockId| -> bool {
        let Some(preds) = preds_all.get(&hdr) else {
            return false;
        };
        if preds.contains(&hdr) {
            return true;
        }
        let Some(entry) = entry_bb else {
            return false;
        };
        if hdr == entry {
            return !preds.is_empty();
        }
        let mut without_hdr: BTreeSet<BlockId> = BTreeSet::new();
        let mut stk = vec![entry];
        while let Some(c) = stk.pop() {
            if c == hdr || !without_hdr.insert(c) {
                continue;
            }
            if let Some(ns) = succs_all.get(&c) {
                stk.extend(ns.iter().copied());
            }
        }
        preds.iter().any(|p| !without_hdr.contains(p))
    };
    let all_block_params: BTreeSet<MirVal> = f
        .blocks
        .iter()
        .flat_map(|b| b.params.iter().map(|p| p.val))
        .collect();
    let dead_bparams = taut_mir::perceus::compute_dead_block_params(f);
    let doms = super::borrow_release::compute_exact_dominators(f, &reachable);
    let (val_def_bb, proj_parent, local_store_bbs) = build_branch_borrowed_info(f);
    let mut changed = true;
    while changed {
        changed = false;
        for bb in &f.blocks {
            if !reachable.contains(&bb.id) || is_loop_header(bb.id) {
                continue;
            }
            for (k, bp) in bb.params.iter().enumerate() {
                if dead_bparams.contains(&bp.val)
                    || owned_vals.contains(&bp.val)
                    || immortal_vals.contains(&bp.val)
                {
                    continue;
                }
                if val_tys.get(&bp.val) != Some(&KirScalar::Ptr)
                    || !is_cow_rc_ty(
                        val_ty_names.get(&bp.val).map(String::as_str),
                        flat_pod_enabled,
                        meta,
                    )
                {
                    continue;
                }
                let Some(in_edges) = incoming.get(&(bb.id, k)) else {
                    continue;
                };
                if in_edges.is_empty() {
                    continue;
                }
                let mut any_fresh = false;
                let mut all_ok = true;
                let mut borrowed_edges: Vec<(BlockId, u8, MirVal)> = Vec::new();
                for &(pbb, ekind, a) in in_edges {
                    if a == bp.val {
                        all_ok = false;
                        break;
                    }
                    if immortal_vals.contains(&a) {
                        continue;
                    }
                    if owned_vals.contains(&a) && total_uses.get(&a).copied().unwrap_or(0) == 1 {
                        any_fresh = true;
                    } else if !owned_vals.contains(&a)
                        && !all_block_params.contains(&a)
                        && (mvs_cow.val_borrowed_extract.contains(&a)
                            || val_live_local_copy.contains(&a)
                            || load_local_of
                                .get(&a)
                                .is_some_and(|ln| borrowed_param_names.contains(ln.as_str())))
                    {
                        // Guaranteed never in `dead_move_zero_sites`: safe to emit edge `rc_inc`!
                        borrowed_edges.push((pbb, ekind, a));
                    } else {
                        all_ok = false;
                        break;
                    }
                }
                let any_branch_borrowed = borrowed_edges.iter().any(|&(_, _, a)| {
                    borrowed_child_escapes_dom(
                        a,
                        bb.id,
                        &doms,
                        &val_def_bb,
                        &proj_parent,
                        &load_local_of,
                        &local_store_bbs,
                    )
                });
                if all_ok && (any_fresh || any_branch_borrowed) {
                    for (pbb, ekind, a) in borrowed_edges {
                        match ekind {
                            0 => {
                                let ent = out.jump_edge_cow_rc_inc.entry(pbb).or_default();
                                if !ent.contains(&a) {
                                    ent.push(a);
                                }
                            }
                            1 => {
                                let ent = out.branch_edge_cow_rc_inc.entry(pbb).or_default();
                                if !ent.0.contains(&a) {
                                    ent.0.push(a);
                                }
                            }
                            _ => {
                                let ent = out.branch_edge_cow_rc_inc.entry(pbb).or_default();
                                if !ent.1.contains(&a) {
                                    ent.1.push(a);
                                }
                            }
                        }
                    }
                    mvs_cow.val_borrowed_extract.remove(&bp.val);
                    if let Some(lns) = stores_of_val.get(&bp.val) {
                        for ln in lns {
                            mvs_cow.param_borrowed_ro_locals.remove(ln);
                        }
                    }
                    owned_vals.insert(bp.val);
                    out.promoted_bparams.insert(bp.val, bb.id);
                    changed = true;
                } else if all_ok && !any_fresh && borrowed_edges.is_empty() {
                    immortal_vals.insert(bp.val);
                    changed = true;
                }
            }
        }
    }
    out
}

/// Compute exact reclamation points for every unstored fresh SSA COW temporary & RO-only fresh
/// non-POD enum in `f`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_fresh_cow_temp_plan(
    f: &MirFunction,
    sigs: &BTreeMap<String, FnSig>,
    val_tys: &BTreeMap<MirVal, KirScalar>,
    val_ty_names: &BTreeMap<MirVal, String>,
    mvs_cow: &mut MvsCowInfo,
    pre_promoted: &PrePromotedCowBlockParams,
    dead_move_zero_sites: &BTreeSet<MirVal>,
    fresh_cow_return_fns: &BTreeSet<String>,
    fresh_enum_return_fns: &BTreeSet<String>,
    freeable_enum_plan: &FreeableEnumPlan,
    fresh_temp_lists: &BTreeSet<MirVal>,
    stack_array_init_allocs: &BTreeSet<MirVal>,
    escaping_locals: &BTreeSet<String>,
    record_drop_graph: &RecordDropGraph,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
) -> FreshCowTempPlan {
    let mut plan = FreshCowTempPlan::default();
    if !uses_taut_rt {
        return plan;
    }
    plan.jump_edge_cow_rc_inc = pre_promoted.jump_edge_cow_rc_inc.clone();
    plan.branch_edge_cow_rc_inc = pre_promoted.branch_edge_cow_rc_inc.clone();

    // Enum reclamation is handled uniformly by `RecRcPlan` + `FreeableEnumPlan`; keep
    // `FreshCowTempPlan` strictly for `TautObj` COW temporaries (`Text`/`Bytes`/`List`/`Channel`).
    let _ = (fresh_enum_return_fns, freeable_enum_plan, record_drop_graph);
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

    let mut immortal_vals: BTreeSet<MirVal> = BTreeSet::new();
    let mut cow_def_site: BTreeMap<MirVal, (BlockId, Option<usize>)> = BTreeMap::new();
    let mut load_local_of: BTreeMap<MirVal, String> = BTreeMap::new();
    for (&bp, &bid) in &pre_promoted.promoted_bparams {
        cow_def_site.insert(bp, (bid, None));
        plan.owned_block_params.insert(bp);
    }
    for bb in &f.blocks {
        for (ii, inst) in bb.insts.iter().enumerate() {
            if let MirInst::LoadLocal { dst, name, .. } = inst {
                load_local_of.insert(*dst, name.clone());
            }
            if let MirInst::ConstText { dst, .. } = inst {
                immortal_vals.insert(*dst);
                continue;
            }
            if let Some(dst) = inst_produces_fresh_cow(
                inst,
                val_ty_names,
                fresh_cow_return_fns,
                stack_array_init_allocs,
                flat_pod_enabled,
                meta,
            ) {
                let _ = fresh_temp_lists;
                cow_def_site.insert(dst, (bb.id, Some(ii)));
                continue;
            }
            if let MirInst::EnumFieldLoad { dst, .. } | MirInst::TupleLoad { dst, .. } = inst
                && (mvs_cow.moving_enum_unwraps.contains(dst)
                    || mvs_cow.moving_tuple_unwraps.contains(dst))
                && val_tys.get(dst) == Some(&KirScalar::Ptr)
            {
                let dtn = val_ty_names.get(dst).map(String::as_str);
                if is_cow_rc_ty(dtn, flat_pod_enabled, meta) {
                    cow_def_site.insert(*dst, (bb.id, Some(ii)));
                    continue;
                }
            }
            if let MirInst::FieldLoad { dst, .. } = inst
                && mvs_cow.promoted_cow_field_loads.contains(dst)
            {
                cow_def_site.insert(*dst, (bb.id, Some(ii)));
                continue;
            }
        }
    }

    // Propagate fresh COW ownership through non-loop `BlockParam`s:
    // - All-immortal edges -> `immortal_vals`.
    // - All incoming edges are immortal or single-use fresh/dead-move -> `cow_def_site`.
    // - Mixed fresh + borrowed edges (e.g. `if cond { s[2..] } else { s }`) on a non-loop join
    //   block -> emit `kova_taut_rc_inc` on the borrowed incoming edge(s), remove `bp.val` from
    //   `mvs_cow.val_borrowed_extract`, and promote `bp.val` to `+1` owned in `cow_def_site`!
    let reachable = compute_reachable_block_ids(f);
    let mut succs_all: BTreeMap<BlockId, Vec<BlockId>> = BTreeMap::new();
    let mut preds_all: BTreeMap<BlockId, Vec<BlockId>> = BTreeMap::new();
    for bb in &f.blocks {
        if !reachable.contains(&bb.id) || block_always_traps(bb) {
            continue;
        }
        let ss = match &bb.term {
            MirTerminator::Jump { target, .. } => vec![*target],
            MirTerminator::Branch {
                then_bb, else_bb, ..
            } => vec![*then_bb, *else_bb],
            _ => Vec::new(),
        };
        for &s in &ss {
            preds_all.entry(s).or_default().push(bb.id);
        }
        succs_all.insert(bb.id, ss);
    }
    let entry_bb = f.blocks.first().map(|b| b.id);
    let is_loop_header = |hdr: BlockId| -> bool {
        let Some(preds) = preds_all.get(&hdr) else {
            return false;
        };
        if preds.contains(&hdr) {
            return true;
        }
        let Some(entry) = entry_bb else {
            return false;
        };
        if hdr == entry {
            return !preds.is_empty();
        }
        let mut without_hdr: BTreeSet<BlockId> = BTreeSet::new();
        let mut stk = vec![entry];
        while let Some(c) = stk.pop() {
            if c == hdr || !without_hdr.insert(c) {
                continue;
            }
            if let Some(ns) = succs_all.get(&c) {
                stk.extend(ns.iter().copied());
            }
        }
        preds.iter().any(|p| !without_hdr.contains(p))
    };

    // `(target, param_idx)` -> list of `(pred_bb, edge_kind: 0=Jump/1=Then/2=Else, arg_val)`.
    let mut incoming: BTreeMap<(BlockId, usize), Vec<(BlockId, u8, MirVal)>> = BTreeMap::new();
    for bb in &f.blocks {
        if !reachable.contains(&bb.id) || block_always_traps(bb) {
            continue;
        }
        match &bb.term {
            MirTerminator::Jump { target, args } => {
                for (k, a) in args.iter().enumerate() {
                    incoming.entry((*target, k)).or_default().push((bb.id, 0, *a));
                }
            }
            MirTerminator::Branch {
                then_bb,
                then_args,
                else_bb,
                else_args,
                ..
            } => {
                for (k, a) in then_args.iter().enumerate() {
                    incoming.entry((*then_bb, k)).or_default().push((bb.id, 1, *a));
                }
                for (k, a) in else_args.iter().enumerate() {
                    incoming.entry((*else_bb, k)).or_default().push((bb.id, 2, *a));
                }
            }
            _ => {}
        }
    }
    let all_block_params: BTreeSet<MirVal> = f
        .blocks
        .iter()
        .flat_map(|b| b.params.iter().map(|p| p.val))
        .collect();
    let dead_bparams = taut_mir::perceus::compute_dead_block_params(f);
    let doms = super::borrow_release::compute_exact_dominators(f, &reachable);
    let (val_def_bb, proj_parent, local_store_bbs) = build_branch_borrowed_info(f);
    // 3-phase stratified fixpoint (independent of `f.blocks` order):
    // - phase 0: promote purely-owned/immortal joins (0 borrowed edges) first, so nested inner
    //   match/if joins (higher BlockId) promote BEFORE outer joins (lower BlockId) visit them.
    // - phase 1: promote mixed joins whose borrowed edges contain no un-promoted BlockParams.
    // - phase 2: promote any remaining mixed joins whose un-promoted BlockParam edges are truly borrowed.
    for phase in 0..3u8 {
        let mut bp_changed = true;
        while bp_changed {
            bp_changed = false;
            for bb in &f.blocks {
                if !reachable.contains(&bb.id) || is_loop_header(bb.id) {
                    continue;
                }
                for (k, bp) in bb.params.iter().enumerate() {
                    if dead_bparams.contains(&bp.val)
                        || cow_def_site.contains_key(&bp.val)
                        || immortal_vals.contains(&bp.val)
                    {
                        continue;
                    }
                    if val_tys.get(&bp.val) != Some(&KirScalar::Ptr)
                        || !is_cow_rc_ty(
                            val_ty_names.get(&bp.val).map(String::as_str),
                            flat_pod_enabled,
                            meta,
                        )
                    {
                        continue;
                    }
                    let Some(in_edges) = incoming.get(&(bb.id, k)) else {
                        continue;
                    };
                    if in_edges.is_empty() {
                        continue;
                    }
                    let mut any_fresh = false;
                    let mut all_ok = true;
                    let mut borrowed_edges: Vec<(BlockId, u8, MirVal)> = Vec::new();
                    for &(pbb, ekind, a) in in_edges {
                        if a == bp.val {
                            all_ok = false;
                            break;
                        }
                        if immortal_vals.contains(&a) {
                            continue;
                        }
                        if (cow_def_site.contains_key(&a) || dead_move_zero_sites.contains(&a))
                            && total_uses.get(&a).copied().unwrap_or(0) == 1
                        {
                            any_fresh = true;
                        } else if phase > 0
                            && !cow_def_site.contains_key(&a)
                            && !dead_move_zero_sites.contains(&a)
                            && (phase >= 2 || !all_block_params.contains(&a))
                        {
                            // Borrowed `CowContainer` edge (`LoadLocal` of param/live local,
                            // `FieldLoad`, `LoadIndex`, etc.) -> will emit `kova_taut_rc_inc` on edge.
                            borrowed_edges.push((pbb, ekind, a));
                        } else {
                            // Multi-use fresh temp or deferred inner BlockParam.
                            all_ok = false;
                            break;
                        }
                    }
                    let any_branch_borrowed = borrowed_edges.iter().any(|&(_, _, a)| {
                        borrowed_child_escapes_dom(
                            a,
                            bb.id,
                            &doms,
                            &val_def_bb,
                            &proj_parent,
                            &load_local_of,
                            &local_store_bbs,
                        )
                    });
                    if all_ok && (any_fresh || any_branch_borrowed) {
                        for (pbb, ekind, a) in borrowed_edges {
                            match ekind {
                                0 => {
                                    let ent = plan.jump_edge_cow_rc_inc.entry(pbb).or_default();
                                    if !ent.contains(&a) {
                                        ent.push(a);
                                    }
                                }
                                1 => {
                                    let ent = plan.branch_edge_cow_rc_inc.entry(pbb).or_default();
                                    if !ent.0.contains(&a) {
                                        ent.0.push(a);
                                    }
                                }
                                _ => {
                                    let ent = plan.branch_edge_cow_rc_inc.entry(pbb).or_default();
                                    if !ent.1.contains(&a) {
                                        ent.1.push(a);
                                    }
                                }
                            }
                        }
                        mvs_cow.val_borrowed_extract.remove(&bp.val);
                        cow_def_site.insert(bp.val, (bb.id, None));
                        plan.owned_block_params.insert(bp.val);
                        bp_changed = true;
                    } else if all_ok && !any_fresh && borrowed_edges.is_empty() {
                        immortal_vals.insert(bp.val);
                        bp_changed = true;
                    }
                }
            }
        }
    }

    super::borrow_release::plan_fresh_cow_drops(
        f,
        sigs,
        val_ty_names,
        &cow_def_site,
        escaping_locals,
        meta,
        &mut plan,
    );

    plan
}

/// Emit a drop call for a fresh SSA COW value (`@__kova_drop_list_<Rec>` for `List[BoxedRec]`,
/// `@__kova_drop_chan_<Elem>` for `Channel[Managed]`, otherwise `@kova_taut_rc_dec`).
/// When `is_carrier_slot` is true, loads & zeroes `%cow_own_<val>` instead of referencing `val`'s
/// SSA register directly (allowing post-join reclamation across non-dominating CFG diamonds).
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_drop_fresh_cow_val(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    extern_decls: &mut BTreeMap<String, String>,
    needed_rec_drop_helpers: &mut BTreeSet<String>,
    record_drop_graph: &RecordDropGraph,
    flat_pod_enabled: &BTreeSet<String>,
    emitted_tys: &BTreeMap<MirVal, KirScalar>,
    val: MirVal,
    val_tn: Option<&str>,
    is_carrier_slot: bool,
) {
    let preg = if is_carrier_slot {
        let sp = format!("%cow_own_{}", val.0);
        let lp = next_tmp("cslp");
        let zr = next_tmp("cslz");
        let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", lp, sp);
        let _ = writeln!(body_out, "    {} = const.i64 0", zr);
        let _ = writeln!(body_out, "    store {}, {}, align 8", sp, zr);
        lp
    } else {
        coerce_reg(
            body_out,
            &mut |p| next_tmp(p),
            used_bcast,
            reg_name(val),
            emitted_tys.get(&val).copied().unwrap_or(KirScalar::Ptr),
            KirScalar::Ptr,
        )
    };
    if let Some(ek) = record_drop_graph.list_elem_rec_key(val_tn, flat_pod_enabled) {
        needed_rec_drop_helpers.insert(RecordDropGraph::list_drop_root_key(&ek));
        let lhelper = RecordDropGraph::list_drop_helper_name(&ek);
        let _ = writeln!(body_out, "    call.void @{}({})", lhelper, preg);
    } else if let Some(ck) = record_drop_graph.chan_elem_drop_key(val_tn, flat_pod_enabled) {
        needed_rec_drop_helpers.insert(RecordDropGraph::chan_drop_root_key(&ck));
        let chelper = RecordDropGraph::chan_drop_helper_name(&ck);
        let _ = writeln!(body_out, "    call.void @{}({})", chelper, preg);
    } else {
        extern_decls.insert(
            "kova_taut_rc_dec".to_string(),
            "extern fn @kova_taut_rc_dec(ptr<as0>) -> () cc(c)".to_string(),
        );
        let _ = writeln!(body_out, "    call.void @kova_taut_rc_dec({})", preg);
    }
}

/// Payload drop kind for a single field slot inside an enum variant (`offset = (slot + 1) * 8`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum EnumPayloadDropKind {
    Cow,
    ListRec(String),
    Chan(String),
    Rec(String),
    Enum(String),
}

/// Drop descriptor for an enum type (`Option[T]`, `Result[T, E]`, or user enum) that has at least
/// one variant carrying an owned COW / `List[Rec]` / heap-record / nested-enum payload.
#[derive(Debug, Clone)]
pub(crate) struct EnumDropDescriptor {
    pub(crate) _key: String,
    pub(crate) helper_name: String,
    /// `(variant_tag, [(payload_field_index, drop_kind)])` for every droppable variant.
    pub(crate) variant_arms: Vec<(i64, Vec<(usize, EnumPayloadDropKind)>)>,
    /// Optional user `impl ops.Drop` destructor invoked before payload drops & heap free.
    pub(crate) custom_drop: Option<super::rec_rc::CustomDropCall>,
}

fn sanitize_ident(raw: &str) -> String {
    raw.chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect()
}

pub(crate) fn enum_drop_key(canonical_ty: &str) -> String {
    let norm = super::drop_ir::normalize_drop_ty_name(canonical_ty);
    format!("{}{}", ENUM_DROP_KEY_PREFIX, norm)
}

pub(crate) fn enum_drop_helper_name(canonical_ty: &str) -> String {
    let norm = super::drop_ir::normalize_drop_ty_name(canonical_ty);
    format!("__kova_drop_enum_{}", sanitize_ident(&norm))
}

/// Populate `graph.enum_descriptors` and wire `enum_slots` on every heap record carrying
/// droppable enum fields (promoting previously flat-shell records like `CheckResult` out of
/// `flat_shell_records` and re-linking any parent records/enums referencing them).
#[allow(clippy::type_complexity)]
pub(crate) fn populate_graph_enum_descriptors(
    graph: &mut RecordDropGraph,
    inferred_funcs: &[(
        BTreeMap<MirVal, KirScalar>,
        BTreeMap<String, KirScalar>,
        BTreeMap<MirVal, String>,
        BTreeMap<String, String>,
    )],
    sigs: &BTreeMap<String, FnSig>,
    layouts: &LayoutTables,
    flat_pod_enabled: &BTreeSet<String>,
    unboxed_scalar_records: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
) {
    let mut enum_cands: BTreeSet<String> = BTreeSet::new();
    let mut push_cand_with_lists = |raw: &str| {
        let mut stack = vec![raw.trim().to_string()];
        while let Some(cur) = stack.pop() {
            if cur.is_empty() || !enum_cands.insert(cur.clone()) {
                continue;
            }
            if let Some(elem) = extract_generic_arg(&cur, "List", 0) {
                stack.push(elem.trim().to_string());
            } else if let Some(elem) = extract_generic_arg(&cur, "Channel", 0) {
                stack.push(elem.trim().to_string());
            } else if let Some(elem) = extract_generic_arg(&cur, "Cell", 0) {
                stack.push(elem.trim().to_string());
            } else if let Some(elems) = extract_tuple_elem_types(&cur) {
                for et in elems {
                    stack.push(et);
                }
            }
        }
    };
    if let Some(m) = meta {
        for ds in m.drop_impls.values() {
            if ds.is_enum {
                push_cand_with_lists(&ds.target_type);
            }
        }
        for (ename, _) in m.enum_variant_fields.keys() {
            push_cand_with_lists(ename);
        }
        for fields in m.record_fields.values() {
            for (_, fty) in fields {
                push_cand_with_lists(fty);
            }
        }
        for rt in m.fn_ret_tys.values() {
            push_cand_with_lists(rt);
        }
        for lmap in m.fn_local_tys.values() {
            for lt in lmap.values() {
                push_cand_with_lists(lt);
            }
        }
    }
    for s in sigs.values() {
        if !s.ret_ty_name.is_empty() {
            push_cand_with_lists(&s.ret_ty_name);
        }
    }
    for (_, _, vnames, lnames) in inferred_funcs {
        for t in vnames.values().chain(lnames.values()) {
            if !t.is_empty() {
                push_cand_with_lists(t);
            }
        }
    }
    let mut enum_descs = std::mem::take(&mut graph.enum_descriptors);
    let mut tuple_descs: BTreeMap<String, RecordDropDescriptor> = BTreeMap::new();
    for tn in &enum_cands {
        resolve_or_insert_tuple_drop_descriptor(
            &mut enum_descs,
            &mut tuple_descs,
            tn,
            graph,
            layouts,
            flat_pod_enabled,
            meta,
        );
        resolve_or_insert_enum_drop_descriptor(
            &mut enum_descs,
            &mut tuple_descs,
            tn,
            graph,
            layouts,
            flat_pod_enabled,
            meta,
        );
    }
    graph.enum_descriptors = enum_descs;
    graph.descriptors.extend(tuple_descs);

    // Attach `enum_slots` and `List[...[BoxedEnum]]` (`list_rec_slots`) onto heap records,
    // promoting flat-shell records like `CheckResult` into `graph.descriptors` and transitively
    // relinking parent records & enums.
    if let Some(m) = meta {
        let mut promoted: BTreeSet<String> = BTreeSet::new();
        for (rname, fields) in &m.record_fields {
            if !layouts.is_known_heap_record(Some(rname.as_str()), unboxed_scalar_records) {
                continue;
            }
            let mut eslots: Vec<(usize, String)> = Vec::new();
            let mut list_enum_slots: Vec<(usize, String)> = Vec::new();
            let mut chan_slots: Vec<(usize, String)> = Vec::new();
            let mut tuple_slots: Vec<(usize, String)> = Vec::new();
            for (slot, (_, fty)) in fields.iter().enumerate() {
                let ft = fty.trim();
                if let Some(ekey) = graph.enum_drop_key_for(Some(ft)) {
                    eslots.push((slot, ekey));
                } else if graph.is_flat_shell_boxed_enum(Some(ft)) {
                    tuple_slots.push((slot, FLAT_SHELL_DROP_KEY.to_string()));
                } else if let Some(tkey) = canonical_tuple_drop_key(ft) {
                    if graph.descriptors.contains_key(&tkey) {
                        tuple_slots.push((slot, tkey));
                    } else {
                        tuple_slots.push((slot, FLAT_SHELL_DROP_KEY.to_string()));
                    }
                } else if is_cow_rc_ty(Some(ft), flat_pod_enabled, Some(m)) {
                    if let Some(lkey) = graph.list_elem_rec_key(Some(ft), flat_pod_enabled) {
                        list_enum_slots.push((slot, lkey));
                    } else if let Some(ckey) = graph.chan_elem_drop_key(Some(ft), flat_pod_enabled) {
                        chan_slots.push((slot, ckey));
                    }
                }
            }
            if eslots.is_empty()
                && list_enum_slots.is_empty()
                && chan_slots.is_empty()
                && tuple_slots.is_empty()
            {
                continue;
            }
            if let Some(desc) = graph.descriptors.get_mut(rname) {
                desc.enum_slots = eslots;
                for (slot, lkey) in list_enum_slots {
                    desc.cow_slots.retain(|&s| s != slot);
                    if !desc.list_rec_slots.iter().any(|(s, _)| *s == slot) {
                        desc.list_rec_slots.push((slot, lkey));
                    }
                }
                for (slot, ckey) in chan_slots {
                    desc.cow_slots.retain(|&s| s != slot);
                    if !desc.chan_slots.iter().any(|(s, _)| *s == slot) {
                        desc.chan_slots.push((slot, ckey));
                    }
                }
                for (slot, tkey) in tuple_slots {
                    if !desc.nested_rec_slots.iter().any(|(s, _)| *s == slot) {
                        desc.nested_rec_slots.push((slot, tkey));
                    }
                }
            } else {
                graph.flat_shell_records.remove(rname);
                let helper_name = format!("__kova_drop_rec_{}", sanitize_ident(rname));
                graph.descriptors.insert(
                    rname.clone(),
                    RecordDropDescriptor {
                        canonical_name: rname.clone(),
                        helper_name,
                        cow_slots: Vec::new(),
                        list_rec_slots: list_enum_slots,
                        chan_slots,
                        nested_rec_slots: tuple_slots,
                        enum_slots: eslots,
                        custom_drop: None,
                    },
                );
                promoted.insert(rname.clone());
            }
        }
        // Transitively promote any previously flat-shell parent record containing a promoted child.
        let mut promo_changed = !promoted.is_empty();
        while promo_changed {
            promo_changed = false;
            let flat_cands: Vec<String> = graph.flat_shell_records.iter().cloned().collect();
            for rname in flat_cands {
                let Some(fields) = m.record_fields.get(&rname) else {
                    continue;
                };
                let mut nslots: Vec<(usize, String)> = Vec::new();
                for (slot, (_, fty)) in fields.iter().enumerate() {
                    let ft = fty.trim();
                    let fb = strip_type_generics(ft);
                    let fnorm = normalize_drop_ty_name(ft);
                    let fnorm_b = strip_type_generics(&fnorm);
                    for cand in [ft, fb.as_str(), fnorm.as_str(), fnorm_b.as_str()] {
                        if promoted.contains(cand) {
                            nslots.push((slot, cand.to_string()));
                            break;
                        }
                    }
                }
                if !nslots.is_empty() {
                    graph.flat_shell_records.remove(&rname);
                    let helper_name = format!("__kova_drop_rec_{}", sanitize_ident(&rname));
                    graph.descriptors.insert(
                        rname.clone(),
                        RecordDropDescriptor {
                            canonical_name: rname.clone(),
                            helper_name,
                            cow_slots: Vec::new(),
                            list_rec_slots: Vec::new(),
                            chan_slots: Vec::new(),
                            nested_rec_slots: nslots,
                            enum_slots: Vec::new(),
                            custom_drop: None,
                        },
                    );
                    promoted.insert(rname);
                    promo_changed = true;
                }
            }
        }
        if !promoted.is_empty() {
            // Re-link any parent record's `nested_rec_slots` that previously pointed at
            // `FLAT_SHELL_DROP_KEY` for a newly promoted record.
            let desc_keys: Vec<String> = graph
                .descriptors
                .keys()
                .filter(|k| k.as_str() != FLAT_SHELL_DROP_KEY)
                .cloned()
                .collect();
            for rname in desc_keys {
                let Some(fields) = m.record_fields.get(&rname) else {
                    continue;
                };
                if let Some(desc) = graph.descriptors.get_mut(&rname) {
                    for (slot, target) in &mut desc.nested_rec_slots {
                        if target == FLAT_SHELL_DROP_KEY
                            && let Some((_, fty)) = fields.get(*slot)
                        {
                            let ft = fty.trim();
                            let fb = strip_type_generics(ft);
                            let fnorm = normalize_drop_ty_name(ft);
                            let fnorm_b = strip_type_generics(&fnorm);
                            for cand in [ft, fb.as_str(), fnorm.as_str(), fnorm_b.as_str()] {
                                if promoted.contains(cand) {
                                    *target = cand.to_string();
                                    break;
                                }
                            }
                        }
                    }
                }
            }
            // Re-resolve tuple & enum descriptors so aggregates carrying promoted records
            // (`Option[CheckResult]`) invoke `@__kova_drop_rec_*` instead of flat shell drop.
            let mut enum_descs2: BTreeMap<String, EnumDropDescriptor> = BTreeMap::new();
            let mut tuple_descs2: BTreeMap<String, RecordDropDescriptor> = BTreeMap::new();
            for tn in &enum_cands {
                resolve_or_insert_tuple_drop_descriptor(
                    &mut enum_descs2,
                    &mut tuple_descs2,
                    tn,
                    graph,
                    layouts,
                    flat_pod_enabled,
                    meta,
                );
                resolve_or_insert_enum_drop_descriptor(
                    &mut enum_descs2,
                    &mut tuple_descs2,
                    tn,
                    graph,
                    layouts,
                    flat_pod_enabled,
                    meta,
                );
            }
            graph.enum_descriptors = enum_descs2;
            graph.descriptors.extend(tuple_descs2);
        }
    }
}

/// Recursively resolve a custom element drop key for `List[raw_elem]`, ensuring pending tuple
/// and enum drop descriptors are resolved BEFORE falling back to `FLAT_SHELL_DROP_KEY`.
#[allow(clippy::too_many_arguments)]
fn resolve_list_elem_drop_key(
    raw_elem: &str,
    enum_descs: &mut BTreeMap<String, EnumDropDescriptor>,
    tuple_descs: &mut BTreeMap<String, RecordDropDescriptor>,
    record_drop_graph: &RecordDropGraph,
    layouts: &LayoutTables,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
) -> Option<String> {
    let e = raw_elem.trim();
    let base = strip_type_generics(e);
    let norm = normalize_drop_ty_name(e);
    let norm_base = strip_type_generics(&norm);
    if flat_pod_enabled.contains(e)
        || flat_pod_enabled.contains(&base)
        || flat_pod_enabled.contains(&norm)
        || flat_pod_enabled.contains(&norm_base)
    {
        return None;
    }
    if let Some(desc) = record_drop_graph.descriptor_for(Some(e)) {
        return Some(desc.canonical_name.clone());
    }
    if record_drop_graph.is_flat_shell_record(Some(e)) {
        for cand in [e, base.as_str(), norm.as_str(), norm_base.as_str()] {
            if record_drop_graph.flat_shell_records.contains(cand) {
                return Some(cand.to_string());
            }
        }
    }
    if let Some(tkey) = resolve_or_insert_tuple_drop_descriptor(
        enum_descs, tuple_descs, e, record_drop_graph, layouts, flat_pod_enabled, meta,
    ) {
        return Some(tkey);
    }
    if canonical_tuple_drop_key(e).is_some() {
        return Some(FLAT_SHELL_DROP_KEY.to_string());
    }
    if let Some(inner_le) = extract_generic_arg(e, "List", 0) {
        return resolve_list_elem_drop_key(
            &inner_le, enum_descs, tuple_descs, record_drop_graph, layouts, flat_pod_enabled, meta,
        )
        .map(|ik| RecordDropGraph::list_drop_root_key(&ik));
    }
    if let Some(inner_ce) = extract_generic_arg(e, "Channel", 0) {
        return resolve_chan_elem_drop_key(
            &inner_ce, enum_descs, tuple_descs, record_drop_graph, layouts, flat_pod_enabled, meta,
        )
        .map(|ck| RecordDropGraph::chan_drop_root_key(&ck));
    }
    if let Some(ekey) = resolve_or_insert_enum_drop_descriptor(
        enum_descs, tuple_descs, e, record_drop_graph, layouts, flat_pod_enabled, meta,
    ) {
        return Some(ekey);
    }
    if record_drop_graph.is_flat_shell_boxed_enum(Some(e)) {
        return Some(FLAT_SHELL_DROP_KEY.to_string());
    }
    None
}

/// Recursively resolve a custom element drop key for `Channel[raw_elem]`, ensuring pending tuple
/// and enum drop descriptors are resolved BEFORE falling back to `FLAT_SHELL_DROP_KEY`.
#[allow(clippy::too_many_arguments)]
fn resolve_chan_elem_drop_key(
    raw_elem: &str,
    enum_descs: &mut BTreeMap<String, EnumDropDescriptor>,
    tuple_descs: &mut BTreeMap<String, RecordDropDescriptor>,
    record_drop_graph: &RecordDropGraph,
    layouts: &LayoutTables,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
) -> Option<String> {
    let e = raw_elem.trim();
    if let Some(inner_le) = extract_generic_arg(e, "List", 0) {
        if let Some(lek) = resolve_list_elem_drop_key(
            &inner_le, enum_descs, tuple_descs, record_drop_graph, layouts, flat_pod_enabled, meta,
        ) {
            return Some(RecordDropGraph::list_drop_root_key(&lek));
        }
        return Some(super::drop_ir::COW_ELEM_DROP_KEY.to_string());
    }
    if let Some(inner_ce) = extract_generic_arg(e, "Channel", 0) {
        if let Some(cek) = resolve_chan_elem_drop_key(
            &inner_ce, enum_descs, tuple_descs, record_drop_graph, layouts, flat_pod_enabled, meta,
        ) {
            return Some(RecordDropGraph::chan_drop_root_key(&cek));
        }
        return Some(super::drop_ir::COW_ELEM_DROP_KEY.to_string());
    }
    if is_cow_rc_ty(Some(e), flat_pod_enabled, meta) {
        return Some(super::drop_ir::COW_ELEM_DROP_KEY.to_string());
    }
    if let Some(desc) = record_drop_graph.descriptor_for(Some(e)) {
        return Some(desc.canonical_name.clone());
    }
    if record_drop_graph.is_flat_shell_record(Some(e)) {
        let base = strip_type_generics(e);
        let norm = normalize_drop_ty_name(e);
        let norm_base = strip_type_generics(&norm);
        for cand in [e, base.as_str(), norm.as_str(), norm_base.as_str()] {
            if record_drop_graph.flat_shell_records.contains(cand) {
                return Some(cand.to_string());
            }
        }
    }
    if let Some(tkey) = resolve_or_insert_tuple_drop_descriptor(
        enum_descs, tuple_descs, e, record_drop_graph, layouts, flat_pod_enabled, meta,
    ) {
        return Some(tkey);
    }
    if canonical_tuple_drop_key(e).is_some() {
        return Some(FLAT_SHELL_DROP_KEY.to_string());
    }
    if let Some(ekey) = resolve_or_insert_enum_drop_descriptor(
        enum_descs, tuple_descs, e, record_drop_graph, layouts, flat_pod_enabled, meta,
    ) {
        return Some(ekey);
    }
    if record_drop_graph.is_flat_shell_boxed_enum(Some(e)) {
        return Some(FLAT_SHELL_DROP_KEY.to_string());
    }
    None
}

/// Resolve the drop kind for a COW-typed (`Text`, `Bytes`, `List[...]`, `Channel[...]`) field
/// inside a tuple or enum descriptor.
#[allow(clippy::too_many_arguments)]
fn resolve_cow_field_drop_kind(
    fts: &str,
    enum_descs: &mut BTreeMap<String, EnumDropDescriptor>,
    tuple_descs: &mut BTreeMap<String, RecordDropDescriptor>,
    record_drop_graph: &RecordDropGraph,
    layouts: &LayoutTables,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
) -> EnumPayloadDropKind {
    if let Some(le) = extract_generic_arg(fts, "List", 0) {
        if let Some(ek) = resolve_list_elem_drop_key(
            &le, enum_descs, tuple_descs, record_drop_graph, layouts, flat_pod_enabled, meta,
        ) {
            return EnumPayloadDropKind::ListRec(ek);
        }
    } else if let Some(ce) = extract_generic_arg(fts, "Channel", 0)
        && let Some(ck) = resolve_chan_elem_drop_key(
            &ce, enum_descs, tuple_descs, record_drop_graph, layouts, flat_pod_enabled, meta,
        )
    {
        return EnumPayloadDropKind::Chan(ck);
    }
    EnumPayloadDropKind::Cow
}

/// Synthesize a `RecordDropDescriptor` for a heap tuple carrying any droppable elements
/// (same word-slot layout `[elem0, elem1, ...]` with `ptr[-8]` pre-header as heap records).
fn resolve_or_insert_tuple_drop_descriptor(
    enum_descs: &mut BTreeMap<String, EnumDropDescriptor>,
    tuple_descs: &mut BTreeMap<String, RecordDropDescriptor>,
    raw_ty: &str,
    record_drop_graph: &RecordDropGraph,
    layouts: &LayoutTables,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
) -> Option<String> {
    let tn = super::drop_ir::normalize_drop_ty_name(raw_ty);
    let elems = extract_tuple_elem_types(&tn)?;
    let canon_tup = format!("({})", elems.join(", "));
    let tkey = format!("__tuple__{}", canon_tup);
    if record_drop_graph.descriptors.contains_key(&tkey) || tuple_descs.contains_key(&tkey) {
        return Some(tkey);
    }
    let mut cows = Vec::new();
    let mut list_recs = Vec::new();
    let mut chans = Vec::new();
    let mut nested = Vec::new();
    let mut eslots = Vec::new();
    for (slot, ety) in elems.iter().enumerate() {
        let ets = ety.trim();
        if is_cow_rc_ty(Some(ets), flat_pod_enabled, meta) {
            match resolve_cow_field_drop_kind(
                ets, enum_descs, tuple_descs, record_drop_graph, layouts, flat_pod_enabled, meta,
            ) {
                EnumPayloadDropKind::ListRec(ek) => list_recs.push((slot, ek)),
                EnumPayloadDropKind::Chan(ck) => chans.push((slot, ck)),
                _ => cows.push(slot),
            }
        } else if let Some(desc) = record_drop_graph.descriptor_for(Some(ets)) {
            nested.push((slot, desc.canonical_name.clone()));
        } else if let Some(tkey) = resolve_or_insert_tuple_drop_descriptor(
            enum_descs,
            tuple_descs,
            ets,
            record_drop_graph,
            layouts,
            flat_pod_enabled,
            meta,
        ) {
            nested.push((slot, tkey));
        } else if canonical_tuple_drop_key(ets).is_some() {
            nested.push((slot, FLAT_SHELL_DROP_KEY.to_string()));
        } else if record_drop_graph.is_flat_shell_record(Some(ets)) {
            nested.push((slot, FLAT_SHELL_DROP_KEY.to_string()));
        } else if let Some(ekey) = resolve_or_insert_enum_drop_descriptor(
            enum_descs,
            tuple_descs,
            ets,
            record_drop_graph,
            layouts,
            flat_pod_enabled,
            meta,
        ) {
            eslots.push((slot, ekey));
        } else if record_drop_graph.is_flat_shell_boxed_enum(Some(ets)) {
            nested.push((slot, FLAT_SHELL_DROP_KEY.to_string()));
        }
    }
    if cows.is_empty() && list_recs.is_empty() && chans.is_empty() && nested.is_empty() && eslots.is_empty() {
        return None;
    }
    let helper_name = format!("__kova_drop_tuple_{}", sanitize_ident(&canon_tup));
    tuple_descs.insert(
        tkey.clone(),
        RecordDropDescriptor {
            canonical_name: tkey.clone(),
            helper_name,
            cow_slots: cows,
            list_rec_slots: list_recs,
            chan_slots: chans,
            nested_rec_slots: nested,
            enum_slots: eslots,
            custom_drop: None,
        },
    );
    Some(tkey)
}

/// Look up or synthesize an `EnumDropDescriptor` for a concrete enum type name `raw_ty`
/// (e.g. `Option[Text]`, `Result[Text, Text]`, `MaybeText`, `JsonValue`), returning `None` if
/// every variant payload is pure scalar / non-droppable.
pub(crate) fn resolve_or_insert_enum_drop_descriptor(
    enum_descs: &mut BTreeMap<String, EnumDropDescriptor>,
    tuple_descs: &mut BTreeMap<String, RecordDropDescriptor>,
    raw_ty: &str,
    record_drop_graph: &RecordDropGraph,
    layouts: &LayoutTables,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
) -> Option<String> {
    let tn = super::drop_ir::normalize_drop_ty_name(raw_ty);
    if tn.is_empty() {
        return None;
    }
    let key = enum_drop_key(&tn);
    if enum_descs.contains_key(&key) {
        return Some(key);
    }

    let base = strip_type_generics(&tn);
    let mut raw_variants: Vec<(i64, Vec<String>)> = Vec::new();
    if base == "Result" {
        if let (Some(&ok_t), Some(t_ty)) = (
            layouts.variant_tag.get("Ok"),
            extract_generic_arg(&tn, "Result", 0),
        ) {
            raw_variants.push((ok_t, vec![t_ty]));
        }
        if let (Some(&err_t), Some(e_ty)) = (
            layouts.variant_tag.get("Err"),
            extract_generic_arg(&tn, "Result", 1),
        ) {
            raw_variants.push((err_t, vec![e_ty]));
        }
    } else if base == "Option" {
        if let (Some(&some_t), Some(t_ty)) = (
            layouts.variant_tag.get("Some"),
            extract_generic_arg(&tn, "Option", 0),
        ) {
            raw_variants.push((some_t, vec![t_ty]));
        }
    } else if let Some(m) = meta {
        let short_base = base.rsplit('.').next().unwrap_or(&base);
        for ((ename, vname), flds) in &m.enum_variant_fields {
            if flds.is_empty() {
                continue;
            }
            let eshort = ename.rsplit('.').next().unwrap_or(ename.as_str());
            if ename != &base && eshort != short_base {
                continue;
            }
            let vtag_opt = layouts
                .variant_tag
                .get(vname.as_str())
                .or_else(|| layouts.variant_tag.get(&format!("{}.{}", ename, vname)))
                .or_else(|| layouts.variant_tag.get(&format!("{}.{}", short_base, vname)))
                .copied();
            if let Some(vtag) = vtag_opt {
                raw_variants.push((vtag, flds.clone()));
            }
        }
    }

    let custom_drop = record_drop_graph
        .custom_drop_for(&tn)
        .or_else(|| record_drop_graph.custom_drop_for(&base))
        .cloned();
    if raw_variants.is_empty() && custom_drop.is_none() {
        return None;
    }

    // Reserve a placeholder to guard against recursive enums (e.g. `JsonValue`, `AstExpr`).
    let helper_name = enum_drop_helper_name(&tn);
    enum_descs.insert(
        key.clone(),
        EnumDropDescriptor {
            _key: key.clone(),
            helper_name: helper_name.clone(),
            variant_arms: Vec::new(),
            custom_drop: custom_drop.clone(),
        },
    );

    let mut variant_arms: Vec<(i64, Vec<(usize, EnumPayloadDropKind)>)> = Vec::new();
    for (vtag, flds) in raw_variants {
        let mut drops: Vec<(usize, EnumPayloadDropKind)> = Vec::new();
        for (fi, fty) in flds.iter().enumerate() {
            let fts = fty.trim();
            if is_cow_rc_ty(Some(fts), flat_pod_enabled, meta) {
                drops.push((
                    fi,
                    resolve_cow_field_drop_kind(
                        fts, enum_descs, tuple_descs, record_drop_graph, layouts, flat_pod_enabled,
                        meta,
                    ),
                ));
            } else if let Some(desc) = record_drop_graph.descriptor_for(Some(fts)) {
                drops.push((fi, EnumPayloadDropKind::Rec(desc.canonical_name.clone())));
            } else if let Some(tkey) = resolve_or_insert_tuple_drop_descriptor(
                enum_descs,
                tuple_descs,
                fts,
                record_drop_graph,
                layouts,
                flat_pod_enabled,
                meta,
            ) {
                drops.push((fi, EnumPayloadDropKind::Rec(tkey)));
            } else if record_drop_graph.is_flat_shell_record(Some(fts)) {
                drops.push((fi, EnumPayloadDropKind::Rec(FLAT_SHELL_DROP_KEY.to_string())));
            } else if let Some(ekey) = resolve_or_insert_enum_drop_descriptor(
                enum_descs,
                tuple_descs,
                fts,
                record_drop_graph,
                layouts,
                flat_pod_enabled,
                meta,
            ) {
                drops.push((fi, EnumPayloadDropKind::Enum(ekey)));
            } else if record_drop_graph.is_flat_shell_boxed_enum(Some(fts)) {
                drops.push((fi, EnumPayloadDropKind::Rec(FLAT_SHELL_DROP_KEY.to_string())));
            }
        }
        if !drops.is_empty() {
            variant_arms.push((vtag, drops));
        }
    }

    if variant_arms.is_empty() && custom_drop.is_none() {
        enum_descs.remove(&key);
        return None;
    }

    if let Some(d) = enum_descs.get_mut(&key) {
        d.variant_arms = variant_arms;
    }
    Some(key)
}

/// Emit pure-KIR definition for a single 1-arg `@__kova_drop_enum_<Key>(ptr<as0> %p)` using
/// true Perceus RC (`h == 1` drops & frees, `h > 1` decrements `h -= 1`, `h == -2` drops stack
/// `agg_slots` children without freeing, `0`/`-4` are static/immortal no-ops).
pub(crate) fn emit_enum_drop_helper(
    desc: &EnumDropDescriptor,
    record_drop_graph: &RecordDropGraph,
    enum_descs: &BTreeMap<String, EnumDropDescriptor>,
    extern_decls: &mut BTreeMap<String, String>,
    out: &mut String,
) {
    let _ = writeln!(out, "\nfn @{}(ptr<as0>) -> () cc(c) {{", desc.helper_name);
    out.push_str(
        "entry(ptr<as0> %p):\n\
         \x20   %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
         \x20   store %b, %p, align 8\n\
         \x20   %pi = load.i64 %b, align 8\n\
         \x20   %z = const.i64 0\n\
         \x20   %isn = icmp.eq.i1 %pi, %z\n\
         \x20   br %isn, done(), chk_hdr()\n\
         chk_hdr():\n\
         \x20   %m8 = const.i64 -8\n\
         \x20   %hp = ptr_add.ptr<as0> %p, %m8\n\
         \x20   %hdr = load.i64 %hp, align 8\n\
         \x20   %c1 = const.i64 1\n\
         \x20   %is1 = icmp.eq.i1 %hdr, %c1\n\
         \x20   br %is1, do_drop(), chk_shared()\n\
         chk_shared():\n\
         \x20   %gt1 = icmp.sgt.i1 %hdr, %c1\n\
         \x20   br %gt1, dec_only(), chk_stack()\n\
         dec_only():\n\
         \x20   %nh = sub.i64 %hdr, %c1\n\
         \x20   store %hp, %nh, align 8\n\
         \x20   jmp done()\n\
         chk_stack():\n\
         \x20   %cm2 = const.i64 -2\n\
         \x20   %is_stk = icmp.eq.i1 %hdr, %cm2\n\
         \x20   br %is_stk, do_drop(), done()\n\
         do_drop():\n",
    );
    if let Some(cd) = &desc.custom_drop {
        super::rec_rc::emit_custom_drop_hook(cd, &desc.helper_name, extern_decls, out);
    } else {
        out.push_str("    store %hp, %z, align 8\n");
    }
    if desc.variant_arms.is_empty() {
        out.push_str("    jmp after_arms()\n");
    } else {
        out.push_str("    %tag = load.i64 %p, align 8\n");
    }

    for (ai, (vtag, drops)) in desc.variant_arms.iter().enumerate() {
        let hit_lbl = format!("arm_hit_{}", ai);
        let next_lbl = if ai + 1 == desc.variant_arms.len() {
            "after_arms".to_string()
        } else {
            format!("arm_chk_{}", ai + 1)
        };
        if ai > 0 {
            let _ = writeln!(out, "arm_chk_{}():", ai);
        }
        let _ = writeln!(
            out,
            "    %wt_{} = const.i64 {}\n    %eq_{} = icmp.eq.i1 %tag, %wt_{}\n    br %eq_{}, {}(), {}()",
            ai, vtag, ai, ai, ai, hit_lbl, next_lbl
        );
        let _ = writeln!(out, "{}():", hit_lbl);
        for (di, (fi, kind)) in drops.iter().enumerate() {
            let off_bytes = (*fi + 1) * 8;
            let _ = writeln!(
                out,
                "    %eo_{}_{} = const.i64 {}\n    %ep_{}_{} = ptr_add.ptr<as0> %p, %eo_{}_{}\n    %ev_{}_{} = load.ptr<as0> %ep_{}_{}, align 8",
                ai, di, off_bytes, ai, di, ai, di, ai, di, ai, di
            );
            match kind {
                EnumPayloadDropKind::Cow => {
                    let _ = writeln!(out, "    call.void @kova_taut_rc_dec(%ev_{}_{})", ai, di);
                }
                EnumPayloadDropKind::ListRec(ek) => {
                    let lhelper = RecordDropGraph::list_drop_helper_name(ek);
                    let _ = writeln!(
                        out,
                        "    call.void @{}(%ev_{}_{})",
                        lhelper, ai, di
                    );
                }
                EnumPayloadDropKind::Chan(ck) => {
                    let chelper = RecordDropGraph::chan_drop_helper_name(ck);
                    let _ = writeln!(
                        out,
                        "    call.void @{}(%ev_{}_{})",
                        chelper, ai, di
                    );
                }
                EnumPayloadDropKind::Rec(rk) => {
                    if let Some(rdesc) = record_drop_graph.descriptors.get(rk) {
                        let _ = writeln!(
                            out,
                            "    call.void @{}(%ev_{}_{})",
                            rdesc.helper_name, ai, di
                        );
                    }
                }
                EnumPayloadDropKind::Enum(ek) => {
                    if let Some(edesc) = enum_descs.get(ek) {
                        let _ = writeln!(
                            out,
                            "    call.void @{}(%ev_{}_{})",
                            edesc.helper_name, ai, di
                        );
                    }
                }
            }
        }
        out.push_str("    jmp after_arms()\n");
    }

    out.push_str(
        "after_arms():\n\
         \x20   br %is1, do_free(), done()\n\
         do_free():\n\
         \x20   call.void @kova_taut_libc_free(%hp)\n\
         \x20   jmp done()\n\
         done():\n\
         \x20   ret\n\
         }\n",
    );
}
