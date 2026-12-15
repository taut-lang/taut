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
    FreeableEnumPlan, block_always_traps, builtin_arg_is_non_escaping_ro,
    compute_reachable_block_ids,
};
use super::ssa_opt::{visit_inst_uses, visit_term_uses};
use super::types::*;
use super::validate::{MvsCowInfo, is_cow_rc_ty, is_non_escaping_readonly_sig};

pub(crate) const ENUM_DROP_KEY_PREFIX: &str = "__enum__";

/// True iff `list_tn` (`List[Elem]`) requires a custom `@__kova_drop_list_*` helper because its
/// elements (or nested list elements) are boxed heap records, boxed enums, or boxed tuples
/// (NOT flat-POD or pure `TautObj`/scalar trees handled directly by `kova_taut_rc_dec`).
fn list_needs_custom_elem_drop(
    list_tn: &str,
    flat_pod_enabled: &BTreeSet<String>,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
) -> bool {
    let Some(elem) = extract_generic_arg(list_tn.trim(), "List", 0) else {
        return false;
    };
    let e = elem.trim();
    let ebase = strip_type_generics(e);
    let enorm = normalize_drop_ty_name(e);
    let enorm_base = strip_type_generics(&enorm);
    if flat_pod_enabled.contains(e)
        || flat_pod_enabled.contains(&ebase)
        || flat_pod_enabled.contains(&enorm)
        || flat_pod_enabled.contains(&enorm_base)
    {
        return false;
    }
    if ebase == "List" || enorm_base == "List" {
        return list_needs_custom_elem_drop(e, flat_pod_enabled, layouts, unboxed_scalar_records);
    }
    layouts.is_known_heap_record_or_enum(Some(e), unboxed_scalar_records)
        || layouts.is_known_heap_record_or_enum(Some(&enorm), unboxed_scalar_records)
        || e.starts_with("Tuple[")
        || e.starts_with('(')
}

/// True iff `list_tn` is `List[Elem]` where `Elem` is a pure `TautObj`-headered COW RC value
/// (`Text`, `Bytes`, or `List[...]` not needing custom element drop) — EXCLUDING boxed heap
/// records/enums/tuples and nested `List[List[BoxedRec/Enum]]` (which use `@__kova_drop_list_*`,
/// so their outer list MUST keep `rc_mask == 0`).
pub(crate) fn list_elem_is_taut_obj_cow_rc(
    list_tn: Option<&str>,
    flat_pod_enabled: &BTreeSet<String>,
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
    let e = elem.trim();
    let ebase = strip_type_generics(e);
    let enorm = normalize_drop_ty_name(e);
    let enorm_base = strip_type_generics(&enorm);
    if layouts.is_known_heap_record_or_enum(Some(e), unboxed_scalar_records)
        || layouts.is_known_heap_record_or_enum(Some(&enorm), unboxed_scalar_records)
    {
        return false;
    }
    if matches!(ebase.as_str(), "Text" | "String" | "Bytes")
        || matches!(enorm_base.as_str(), "Text" | "String" | "Bytes")
    {
        return true;
    }
    if ebase == "List" || enorm_base == "List" {
        return !list_needs_custom_elem_drop(e, flat_pod_enabled, layouts, unboxed_scalar_records);
    }
    is_cow_rc_ty(Some(e), flat_pod_enabled, meta)
        && !layouts.is_known_heap_record_or_enum(Some(ebase.as_str()), unboxed_scalar_records)
}

/// Builtins guaranteed to allocate a fresh `rc == 1` (or immortal `rc < 0`) `TautObj` COW handle
/// without ever returning an un-`rc_inc`'d borrowed argument.
pub(crate) fn is_fresh_cow_builtin(callee: &str) -> bool {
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
            | "bytes_new"
            | "bytes_new_cap"
            | "bytes_with_capacity"
            | "bytes_filled"
            | "bytes_zeroed"
            | "bytes_from_text"
            | "text_to_bytes"
            | "bytes_to_text"
            | "bytes_slice"
            | "bytes_slice_to_text"
            | "str_concat"
            | "text_concat"
            | "__mir_str_concat"
            | "int_to_text"
            | "int_fmt_radix"
            | "Text.from_int"
            | "Text.from_float"
            | "Text.from_byte"
            | "Text.from_cstr"
            | "float_to_text"
            | "f32_to_text"
            | "float_fmt_fixed"
            | "byte_to_text"
            | "str_slice"
            | "text_slice"
            | "str_replace_all"
            | "text_replace_all"
            | "str_trim"
            | "str_to_lower"
            | "str_to_upper"
            | "text_from_cstr"
            | "text_from_bytes"
            | "cstr_to_text"
            | "bytes_copy_slice"
            | "bytes_to_hex"
            | "__mir_slice"
            | "__mir_format_str"
            | "buf_finish"
            | "sys_read_line"
            | "sys_env"
            | "sys_cwd"
            | "sys_read_file"
            | "sys_exec"
            | "sys_exec_args"
            | "sys_exec_stderr"
            | "sys_fs_read_bytes"
            | "sys_fs_read_file_bytes"
            | "sys_fs_read_fd"
            | "sys_fs_readlinkat"
            | "sys_random_bytes"
            | "net_read"
            | "net_read_text"
            | "net_udp_recv_from"
            | "net_udp_last_peer"
            | "List.filled"
            | "list_filled"
            | "list_slice"
            | "list_clone"
            | "bytes_clone"
            | "text_clone"
            | "mutex_new"
            | "taut_mutex_new"
            | "chan_new"
            | "chan_new_bounded"
            | "taut_chan_new"
            | "atomic_new"
            | "taut_atomic_new"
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
) -> Option<MirVal> {
    match inst {
        MirInst::AllocList { dst, .. } if !stack_array_init_allocs.contains(dst) => Some(*dst),
        MirInst::BinOp { dst, op, .. } if op == "Concat" => Some(*dst),
        MirInst::Call { dst, callee, .. }
            if is_fresh_cow_builtin(callee) || fresh_cow_return_fns.contains(callee) =>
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
                            if is_fresh_cow_builtin(callee) || fresh_fns.contains(callee) =>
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
        .filter(|(pi, _)| {
            fsig.uses_borrowed_cow_params
                || fsig.inout_indices.contains(pi)
                || fsig.param_is_non_escaping_ro(*pi)
        })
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
    let mut changed = true;
    while changed {
        changed = false;
        for bb in &f.blocks {
            if !reachable.contains(&bb.id) || is_loop_header(bb.id) {
                continue;
            }
            for (k, bp) in bb.params.iter().enumerate() {
                if owned_vals.contains(&bp.val) || immortal_vals.contains(&bp.val) {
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
                if all_ok && any_fresh {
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
    // `FreshCowTempPlan` strictly for `TautObj` COW temporaries (`Text`/`Bytes`/`List`).
    let _ = (fresh_enum_return_fns, freeable_enum_plan, record_drop_graph);
    let enum_def_site: BTreeMap<MirVal, BlockId> = BTreeMap::new();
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
    for (&bp, &bid) in &pre_promoted.promoted_bparams {
        cow_def_site.insert(bp, (bid, None));
    }
    for bb in &f.blocks {
        for (ii, inst) in bb.insts.iter().enumerate() {
            if let MirInst::ConstText { dst, .. } = inst {
                immortal_vals.insert(*dst);
                continue;
            }
            if let Some(dst) = inst_produces_fresh_cow(
                inst,
                val_ty_names,
                fresh_cow_return_fns,
                stack_array_init_allocs,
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
                    if cow_def_site.contains_key(&bp.val) || immortal_vals.contains(&bp.val) {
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
                    if all_ok && any_fresh {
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
                        bp_changed = true;
                    } else if all_ok && !any_fresh && borrowed_edges.is_empty() {
                        immortal_vals.insert(bp.val);
                        bp_changed = true;
                    }
                }
            }
        }
    }

    if cow_def_site.is_empty() && enum_def_site.is_empty() {
        return plan;
    }

    let mut bad: BTreeSet<MirVal> = BTreeSet::new();
    let mut use_blocks: BTreeMap<MirVal, BTreeSet<BlockId>> = BTreeMap::new();
    let mut all_use_blocks: BTreeMap<MirVal, BTreeSet<BlockId>> = BTreeMap::new();
    let mut non_ro_use_blocks: BTreeMap<MirVal, BTreeSet<BlockId>> = BTreeMap::new();
    let mut last_use_in_bb: BTreeMap<(MirVal, BlockId), usize> = BTreeMap::new();
    let mut used_any: BTreeSet<MirVal> = BTreeSet::new();
    let mut note_use = |v: MirVal, bid: BlockId, ii: usize, ro: bool| {
        if !cow_def_site.contains_key(&v) && !enum_def_site.contains_key(&v) {
            return;
        }
        used_any.insert(v);
        all_use_blocks.entry(v).or_default().insert(bid);
        if !ro {
            bad.insert(v);
            non_ro_use_blocks.entry(v).or_default().insert(bid);
        } else {
            use_blocks.entry(v).or_default().insert(bid);
            last_use_in_bb.insert((v, bid), ii);
        }
    };

    for bb in &f.blocks {
        for (ii, inst) in bb.insts.iter().enumerate() {
            match inst {
                MirInst::BinOp { op, lhs, rhs, .. } => {
                    let ro = matches!(
                        op.as_str(),
                        "Concat" | "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge"
                    );
                    note_use(*lhs, bb.id, ii, ro);
                    note_use(*rhs, bb.id, ii, ro);
                }
                MirInst::LoadIndex {
                    dst, target, index, ..
                } => {
                    // DEF-134: only scalar element loads are safe (loading a borrowed Ptr
                    // child could outlive dropping `target`!).
                    let scalar_elem = val_tys.get(dst).copied().unwrap_or(KirScalar::I64)
                        != KirScalar::Ptr;
                    note_use(*target, bb.id, ii, scalar_elem);
                    note_use(*index, bb.id, ii, true);
                }
                MirInst::Call {
                    dst, callee, args, ..
                } => {
                    let wb_idxs: BTreeSet<usize> = f
                        .call_inout_writebacks
                        .get(dst)
                        .map(|ps| ps.iter().map(|(i, _)| *i).collect())
                        .unwrap_or_default();
                    let csig_opt = sigs.get(callee);
                    for (ai, a) in args.iter().enumerate() {
                        let shell_ro_enum = enum_def_site.contains_key(a)
                            && record_drop_graph
                                .enum_is_shell_ro_safe(val_ty_names.get(a).map(String::as_str))
                            && csig_opt.is_some_and(|csig| {
                                !csig.inout_indices.contains(&ai)
                                    && csig.param_is_shell_non_escaping_ro(ai)
                            });
                        let ro = !wb_idxs.contains(&ai)
                            && (builtin_arg_is_non_escaping_ro(callee, ai)
                                || shell_ro_enum
                                || csig_opt.is_some_and(|csig| {
                                    !csig.inout_indices.contains(&ai)
                                        && (csig.uses_borrowed_cow_params
                                            || is_non_escaping_readonly_sig(csig)
                                            || csig.param_is_non_escaping_ro(ai))
                                }));
                        note_use(*a, bb.id, ii, ro);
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
                    let recv_shell_ro_enum = enum_def_site.contains_key(receiver)
                        && record_drop_graph
                            .enum_is_shell_ro_safe(val_ty_names.get(receiver).map(String::as_str))
                        && msig.is_some_and(|s| {
                            !s.inout_indices.contains(&0) && s.param_is_shell_non_escaping_ro(0)
                        });
                    let recv_ro = inout_slot.is_none()
                        && inout_field.is_none()
                        && !wb_idxs.contains(&0)
                        && (is_readonly_method_name(method)
                            || is_fresh_cow_method(method)
                            || (msig.is_none()
                                && super::reclaim::builtin_method_arg_is_non_escaping_ro(
                                    method, 0,
                                ))
                            || recv_shell_ro_enum
                            || msig.is_some_and(|s| {
                                !s.inout_indices.contains(&0)
                                    && (s.uses_borrowed_cow_params
                                        || is_non_escaping_readonly_sig(s)
                                        || s.param_is_non_escaping_ro(0))
                            }));
                    note_use(*receiver, bb.id, ii, recv_ro);
                    for (ai, a) in args.iter().enumerate() {
                        let arg_ro_builtin = msig.is_none()
                            && super::reclaim::builtin_method_arg_is_non_escaping_ro(
                                method,
                                1 + ai,
                            );
                        let arg_shell_ro_enum = enum_def_site.contains_key(a)
                            && record_drop_graph
                                .enum_is_shell_ro_safe(val_ty_names.get(a).map(String::as_str))
                            && msig.is_some_and(|s| {
                                !s.inout_indices.contains(&(1 + ai))
                                    && s.param_is_shell_non_escaping_ro(1 + ai)
                            });
                        let aro = !wb_idxs.contains(&(1 + ai))
                            && (is_readonly_method_name(method)
                                || arg_ro_builtin
                                || arg_shell_ro_enum
                                || msig.is_some_and(|s| {
                                    !s.inout_indices.contains(&(1 + ai))
                                        && (s.uses_borrowed_cow_params
                                            || is_non_escaping_readonly_sig(s)
                                            || s.param_is_non_escaping_ro(1 + ai))
                                }));
                        note_use(*a, bb.id, ii, aro);
                    }
                }
                _ => {
                    visit_inst_uses(inst, |v| note_use(v, bb.id, ii, false));
                }
            }
        }
        visit_term_uses(&bb.term, |v| note_use(v, bb.id, 0, false));
    }

    // 1. `0`-use discarded fresh COW values -> drop immediately after def (or block entry for BlockParam).
    for (&v, &(dbid, dii_opt)) in &cow_def_site {
        if !used_any.contains(&v) {
            if let Some(dii) = dii_opt {
                plan.after_def_discard.insert((dbid, dii), v);
            } else {
                let entry = plan.on_branch_entry.entry(dbid).or_default();
                if !entry.contains(&v) {
                    entry.push(v);
                }
            }
        }
    }

    // 2. RO-only used fresh COW values & non-POD enums -> drop at last use + dead-branch entries.
    let mut pred_count: BTreeMap<BlockId, usize> = BTreeMap::new();
    let succs: BTreeMap<BlockId, Vec<BlockId>> = f
        .blocks
        .iter()
        .map(|b| {
            let ss = match &b.term {
                MirTerminator::Jump { target, .. } => vec![*target],
                MirTerminator::Branch {
                    then_bb, else_bb, ..
                } => vec![*then_bb, *else_bb],
                _ => Vec::new(),
            };
            for &s in &ss {
                *pred_count.entry(s).or_insert(0) += 1;
            }
            (b.id, ss)
        })
        .collect();

    let is_live_from = |starts: &[BlockId], def_bb: BlockId, ubs: &BTreeSet<BlockId>| -> bool {
        let mut visited: BTreeSet<BlockId> = BTreeSet::new();
        let mut stack: Vec<BlockId> = starts.to_vec();
        while let Some(cur) = stack.pop() {
            if cur == def_bb || !visited.insert(cur) {
                continue;
            }
            if ubs.contains(&cur) {
                return true;
            }
            if let Some(ns) = succs.get(&cur) {
                stack.extend(ns.iter().copied());
            }
        }
        false
    };

    for bb in &f.blocks {
        let mut dropped_in_bb: BTreeSet<MirVal> = BTreeSet::new();
        for (&(v, ub), &last_ii) in &last_use_in_bb {
            if ub != bb.id || bad.contains(&v) {
                continue;
            }
            let (def_bb, is_enum) = if let Some(&(db, _)) = cow_def_site.get(&v) {
                (db, false)
            } else if let Some(&db) = enum_def_site.get(&v) {
                (db, true)
            } else {
                continue;
            };
            let ss = succs.get(&bb.id).map(Vec::as_slice).unwrap_or(&[]);
            if !is_live_from(ss, def_bb, &use_blocks[&v]) {
                let target_map = if is_enum {
                    &mut plan.after_inst_enums
                } else {
                    &mut plan.after_inst
                };
                let entry = target_map.entry((bb.id, last_ii)).or_default();
                if !entry.contains(&v) {
                    entry.push(v);
                }
                dropped_in_bb.insert(v);
            }
        }
        if let MirTerminator::Branch {
            then_bb, else_bb, ..
        } = &bb.term
            && then_bb != else_bb
        {
            for (&(v, ub), _) in &last_use_in_bb {
                if ub != bb.id || bad.contains(&v) || dropped_in_bb.contains(&v) {
                    continue;
                }
                let (def_bb, is_enum) = if let Some(&(db, _)) = cow_def_site.get(&v) {
                    (db, false)
                } else if let Some(&db) = enum_def_site.get(&v) {
                    (db, true)
                } else {
                    continue;
                };
                let ubs = &use_blocks[&v];
                let then_live = is_live_from(&[*then_bb], def_bb, ubs);
                let else_live = is_live_from(&[*else_bb], def_bb, ubs);
                let target_map = if is_enum {
                    &mut plan.on_branch_entry_enums
                } else {
                    &mut plan.on_branch_entry
                };
                if then_live && !else_live && pred_count.get(else_bb) == Some(&1) {
                    let entry = target_map.entry(*else_bb).or_default();
                    if !entry.contains(&v) {
                        entry.push(v);
                    }
                } else if else_live && !then_live && pred_count.get(then_bb) == Some(&1) {
                    let entry = target_map.entry(*then_bb).or_default();
                    if !entry.contains(&v) {
                        entry.push(v);
                    }
                }
            }
        }
    }

    // 3. Owning-consumed fresh COW temps (`bad`) that die on an early-exit branch before
    //    reaching their consumer (e.g. `Rec { name = "a" ++ "b", xs = [1, 2], n = may_fail()? }`):
    //    walk single-pred unconsumed blocks from `def_bb` and drop on dead branch entries.
    let bb_by_id: BTreeMap<BlockId, &taut_mir::BasicBlock> =
        f.blocks.iter().map(|b| (b.id, b)).collect();
    for (&v, &(def_bb, _)) in &cow_def_site {
        if !bad.contains(&v) {
            continue;
        }
        let Some(all_ubs) = all_use_blocks.get(&v) else {
            continue;
        };
        let non_ro_ubs = non_ro_use_blocks.get(&v);
        if non_ro_ubs.is_some_and(|s| s.contains(&def_bb)) {
            continue;
        }
        let mut work = vec![def_bb];
        let mut visited: BTreeSet<BlockId> = BTreeSet::new();
        while let Some(cur) = work.pop() {
            if !visited.insert(cur) {
                continue;
            }
            if cur != def_bb {
                if pred_count.get(&cur) != Some(&1)
                    || non_ro_ubs.is_some_and(|s| s.contains(&cur))
                {
                    continue;
                }
            }
            let Some(cur_blk) = bb_by_id.get(&cur) else {
                continue;
            };
            match &cur_blk.term {
                MirTerminator::Jump { target, .. } => {
                    if *target != def_bb {
                        work.push(*target);
                    }
                }
                MirTerminator::Branch {
                    then_bb, else_bb, ..
                } if then_bb != else_bb => {
                    let then_live = is_live_from(&[*then_bb], def_bb, all_ubs);
                    let else_live = is_live_from(&[*else_bb], def_bb, all_ubs);
                    if then_live && !else_live && pred_count.get(else_bb) == Some(&1) {
                        let entry = plan.on_branch_entry.entry(*else_bb).or_default();
                        if !entry.contains(&v) {
                            entry.push(v);
                        }
                        if *then_bb != def_bb {
                            work.push(*then_bb);
                        }
                    } else if else_live && !then_live && pred_count.get(then_bb) == Some(&1) {
                        let entry = plan.on_branch_entry.entry(*then_bb).or_default();
                        if !entry.contains(&v) {
                            entry.push(v);
                        }
                        if *else_bb != def_bb {
                            work.push(*else_bb);
                        }
                    } else if then_live && else_live {
                        if *then_bb != def_bb {
                            work.push(*then_bb);
                        }
                        if *else_bb != def_bb {
                            work.push(*else_bb);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    plan
}

/// Emit a drop call for a fresh SSA COW value (`@__kova_drop_list_<Rec>` for `List[BoxedRec]`,
/// otherwise `@kova_taut_rc_dec`).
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
) {
    let preg = coerce_reg(
        body_out,
        &mut |p| next_tmp(p),
        used_bcast,
        reg_name(val),
        emitted_tys.get(&val).copied().unwrap_or(KirScalar::Ptr),
        KirScalar::Ptr,
    );
    if let Some(ek) = record_drop_graph.list_elem_rec_key(val_tn, flat_pod_enabled) {
        needed_rec_drop_helpers.insert(RecordDropGraph::list_drop_root_key(&ek));
        *used_bcast = true;
        let z = next_tmp("fcz");
        let np = next_tmp("fcnp");
        let lhelper = RecordDropGraph::list_drop_helper_name(&ek);
        let _ = writeln!(
            body_out,
            "    {} = const.i64 0\n    store %bcast, {}, align 8\n    {} = load.ptr<as0> %bcast, align 8\n    call.void @{}({}, {})",
            z, z, np, lhelper, preg, np
        );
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
            } else if let Some(elems) = extract_tuple_elem_types(&cur) {
                for et in elems {
                    stack.push(et);
                }
            }
        }
    };
    if let Some(m) = meta {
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
            let mut tuple_slots: Vec<(usize, String)> = Vec::new();
            for (slot, (_, fty)) in fields.iter().enumerate() {
                let ft = fty.trim();
                if let Some(ekey) = graph.enum_drop_key_for(Some(ft)) {
                    eslots.push((slot, ekey));
                } else if let Some(tkey) = canonical_tuple_drop_key(ft) {
                    if graph.descriptors.contains_key(&tkey) {
                        tuple_slots.push((slot, tkey));
                    } else {
                        tuple_slots.push((slot, FLAT_SHELL_DROP_KEY.to_string()));
                    }
                } else if is_cow_rc_ty(Some(ft), flat_pod_enabled, Some(m))
                    && let Some(lkey) = graph.list_elem_rec_key(Some(ft), flat_pod_enabled)
                {
                    list_enum_slots.push((slot, lkey));
                }
            }
            if eslots.is_empty() && list_enum_slots.is_empty() && tuple_slots.is_empty() {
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
                        nested_rec_slots: tuple_slots,
                        enum_slots: eslots,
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
                            nested_rec_slots: nslots,
                            enum_slots: Vec::new(),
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
    let mut nested = Vec::new();
    let mut eslots = Vec::new();
    for (slot, ety) in elems.iter().enumerate() {
        let ets = ety.trim();
        if is_cow_rc_ty(Some(ets), flat_pod_enabled, meta) {
            if let Some(ek) = record_drop_graph.list_elem_rec_key(Some(ets), flat_pod_enabled) {
                list_recs.push((slot, ek));
            } else if let Some(le) = extract_generic_arg(ets, "List", 0)
                && let Some(ekey) = resolve_or_insert_enum_drop_descriptor(
                    enum_descs,
                    tuple_descs,
                    le.trim(),
                    record_drop_graph,
                    layouts,
                    flat_pod_enabled,
                    meta,
                )
            {
                list_recs.push((slot, ekey));
            } else {
                cows.push(slot);
            }
        } else if let Some(desc) = record_drop_graph.descriptor_for(Some(ets)) {
            nested.push((slot, desc.canonical_name.clone()));
        } else if record_drop_graph.is_flat_shell_record(Some(ets)) {
            nested.push((slot, FLAT_SHELL_DROP_KEY.to_string()));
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
        }
    }
    if cows.is_empty() && list_recs.is_empty() && nested.is_empty() && eslots.is_empty() {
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
            nested_rec_slots: nested,
            enum_slots: eslots,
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

    if raw_variants.is_empty() {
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
        },
    );

    let mut variant_arms: Vec<(i64, Vec<(usize, EnumPayloadDropKind)>)> = Vec::new();
    for (vtag, flds) in raw_variants {
        let mut drops: Vec<(usize, EnumPayloadDropKind)> = Vec::new();
        for (fi, fty) in flds.iter().enumerate() {
            let fts = fty.trim();
            if is_cow_rc_ty(Some(fts), flat_pod_enabled, meta) {
                if let Some(ek) = record_drop_graph.list_elem_rec_key(Some(fts), flat_pod_enabled) {
                    drops.push((fi, EnumPayloadDropKind::ListRec(ek)));
                } else if let Some(elem) = extract_generic_arg(fts, "List", 0)
                    && let Some(ekey) = resolve_or_insert_enum_drop_descriptor(
                        enum_descs,
                        tuple_descs,
                        elem.trim(),
                        record_drop_graph,
                        layouts,
                        flat_pod_enabled,
                        meta,
                    )
                {
                    drops.push((fi, EnumPayloadDropKind::ListRec(ekey)));
                } else {
                    drops.push((fi, EnumPayloadDropKind::Cow));
                }
            } else if let Some(desc) = record_drop_graph.descriptor_for(Some(fts)) {
                drops.push((fi, EnumPayloadDropKind::Rec(desc.canonical_name.clone())));
            } else if record_drop_graph.is_flat_shell_record(Some(fts)) {
                drops.push((fi, EnumPayloadDropKind::Rec(FLAT_SHELL_DROP_KEY.to_string())));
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
            }
        }
        if !drops.is_empty() {
            variant_arms.push((vtag, drops));
        }
    }

    if variant_arms.is_empty() {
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
         do_drop():\n\
         \x20   store %hp, %z, align 8\n\
         \x20   %tag = load.i64 %p, align 8\n",
    );

    let needs_null_keep = desc.variant_arms.iter().any(|(_, ds)| {
        ds.iter()
            .any(|(_, k)| matches!(k, EnumPayloadDropKind::ListRec(_)))
    });
    if needs_null_keep {
        out.push_str("    store %b, %z, align 8\n    %lnp = load.ptr<as0> %b, align 8\n");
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
                        "    call.void @{}(%ev_{}_{}, %lnp)",
                        lhelper, ai, di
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
