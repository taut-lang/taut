//! Principled Perceus RC Ownership, Consuming Move-Out, and Lexical Scope Drop Planner
//! for Single-Source `taut-mir` -> Cranelift JIT Codegen.
//!
//! Core Soundness Invariants:
//! 1. **Uniform Owned Block-Params**: Every incoming edge to an RC `BlockParam` transfers an
//!    OWNED (+1) handle (`rc_inc` if borrowed, move if fresh-owned). Every RC `BlockParam` is
//!    uniformly `ValOwnership::FreshOwned`, structurally eliminating mixed owned/borrowed phi
//!    double-frees (`DEF-113`).
//! 2. **Exact Lexical RAII Drops**: `MirInst::DropLocal { name }` drops `OwnedRc` slots via
//!    `load -> store 0 -> taut_rc_dec(old)` in reverse declaration order at block exit, `return`,
//!    `?`, `break`, `continue`, and `match`-arm exit.
//! 3. **Zero-COW Consuming Move-Outs**: `xs = push(xs, v)` / `FieldStore` / nested `inout`
//!    (`taut_rc_take_slot`) zero the owning slot right at consumption so `xs` enters with `rc == 1`.
//! 4. **Zero-Leak Cross-Block Temporaries**: Cross-block `FreshOwned` SSA values spill into
//!    synthetic owned slots `__mir_own_<v>` with exact first-dead frontier drops and exit cleanup.

use super::super::*;
use super::compile::jit_c_struct_layout_of_ty;
use super::types::{MirFnTypeTable, MirValKind};
use std::collections::{BTreeMap, BTreeSet};
use taut_mir::{MirFunction, MirInst, MirTerminator, MirVal};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum SlotOwnership {
    Scalar,
    StackArray,
    /// Borrowed non-`inout` RC parameter (never mutated -> zero `rc_inc`, zero `rc_dec`).
    BorrowedParamRc,
    /// Owned RC local slot (initialized to `0` on entry, or `rc_inc`'d from param if mutated param).
    OwnedRc {
        init_from_param: bool,
    },
    /// Caller-owned `inout` parameter slot passed by pointer.
    InoutParam {
        is_rc: bool,
    },
    /// Async state-machine frame-owned local (`%frame` owns its RC via frame `rc_mask`).
    AsyncFrameVar {
        is_rc: bool,
    },
}

impl SlotOwnership {
    #[inline]
    pub(super) fn is_owned_rc_cell(self) -> bool {
        matches!(
            self,
            SlotOwnership::OwnedRc { .. }
                | SlotOwnership::InoutParam { is_rc: true }
                | SlotOwnership::AsyncFrameVar { is_rc: true }
        )
    }

    #[inline]
    pub(super) fn drops_on_scope_exit(self) -> bool {
        matches!(self, SlotOwnership::OwnedRc { .. })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum ValOwnership {
    NonRc,
    /// Immortal static singleton (`rc == -1`, e.g. `ConstText`, non-Drop unit `AllocEnum`, `None`).
    Immortal,
    /// SSA value holding a live +1 reference that must be moved into ONE sink or dropped.
    FreshOwned,
    /// SSA value borrowing a +0 reference from a live slot/container (must `rc_inc` to store/return).
    Borrowed,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum ConsumeSite {
    Inst(u32, usize, u8),
    TermEdge(u32, u8, usize),
    TermReturn(u32),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum DropLocalAction {
    /// Ownership transferred directly to a same-block `LoadLocal` SSA value (zero var only).
    ZeroOnlyTransfer(MirVal),
    /// Deferred to `delayed_slot_drops`, `drops_after_term_acquire`, or `exit_drop_slots`.
    Skip,
}

pub(super) struct MirRcPlan {
    pub(super) slot_ownership: BTreeMap<String, SlotOwnership>,
    pub(super) val_ownership: BTreeMap<MirVal, ValOwnership>,
    pub(super) spilled_owned_slots: BTreeMap<MirVal, String>,
    pub(super) move_sites: BTreeSet<(ConsumeSite, MirVal)>,
    pub(super) drops_after_inst: BTreeMap<(u32, usize), Vec<MirVal>>,
    pub(super) drops_before_term: BTreeMap<u32, Vec<MirVal>>,
    pub(super) slot_move_outs: BTreeMap<(ConsumeSite, MirVal), String>,
    pub(super) exit_drop_slots: Vec<String>,
    pub(super) drop_local_actions: BTreeMap<(u32, usize), DropLocalAction>,
    pub(super) delayed_slot_drops: BTreeMap<(u32, usize), Vec<String>>,
    pub(super) drops_after_term_acquire: BTreeMap<u32, Vec<String>>,
    pub(super) spilled_frontier_drops: BTreeMap<u32, Vec<String>>,
    pub(super) rmw_move_out_loads: BTreeMap<MirVal, Vec<MirVal>>,
    /// `Borrowed` SSA values derived from a local slot that remain live across a mutation of that
    /// slot (e.g. `b.xs = push(b.xs, mutate_b(b))`): retained (`rc_inc`) right at definition and
    /// managed as `FreshOwned` so the mutation cannot free the live borrowed reference.
    pub(super) retain_on_def: BTreeSet<MirVal>,
    /// `LoadLocal` SSA values whose `+1` ownership is transferred at a later `DropLocal`
    /// (`ZeroOnlyTransfer`), so they must not be tracked as owned until that `DropLocal` executes.
    pub(super) zero_only_transfer_vals: BTreeSet<MirVal>,
}

/// True if `callee` consumes its `args[0]` by ownership in Cranelift JIT (`taut-rt`).
/// Note: `task_spawn` / `task_spawn_async` in `taut-rt` (`taut_sched_spawn*`) BORROW `args[0]`
/// (they `taut_rc_inc` internally), so they are intentionally NOT listed here.
pub(super) fn is_consuming_first_arg_call(callee: &str) -> bool {
    is_consuming_cow_builtin(callee)
        || matches!(
            callee,
            "push" | "list_push" | "list_pop_shrink" | "block_on" | "async_task"
        )
}

pub(super) fn call_returns_fresh_rc(
    callee: &str,
    fn_metas: &BTreeMap<String, FnMeta>,
    extern_fns: &BTreeMap<String, ExternFnDecl>,
    alias_bases: &BTreeMap<String, TypeExpr>,
    layout_engine: &LayoutEngine,
    val_kind: Option<&MirValKind>,
) -> bool {
    if matches!(val_kind, Some(MirValKind::FixedArray(_))) {
        return false;
    }
    // DEF-148: A Taut function defined in this program ALWAYS determines RC
    // return ownership from its verified return type (`meta.returns_rc`), NEVER
    // from builtin name/prefix heuristics (e.g. `atomic_*`, `wrapping_*`, `simd_*`).
    if let Some(meta) = fn_metas.get(callee)
        && meta.is_defined_taut_fn
    {
        return meta.returns_rc;
    }
    if is_consuming_cow_builtin(callee)
        || matches!(
            callee,
            "push"
                | "list_push"
                | "list_filled"
                | "list_pop_shrink"
                | "str_concat"
                | "buf_finish"
                | "text_slice"
                | "int_to_text"
                | "float_to_text"
                | "bool_to_text"
                | "int_to_str"
                | "float_to_str"
                | "bytes_new"
                | "bytes_zeroed"
                | "bytes_with_capacity"
                | "bytes_from_text"
                | "text_to_bytes"
                | "bytes_to_text"
                | "bytes_to_hex"
                | "bytes_slice"
                | "bytes_copy_slice"
                | "__mir_slice"
                | "__make_closure"
                | "__box_dyn"
                | "__taut_async_alloc"
                | "__taut_async_take_owned"
                | "yield_val"
                | "async_task"
                | "c_call_ptr_pair"
                | "weak_new"
                | "weak_upgrade"
                | "Weak.new"
        )
    {
        return true;
    }
    if callee == "rc_freeze_immortal" {
        return false;
    }
    if matches!(
        callee,
        "__closure_get"
            | "__taut_async_slot_get"
            | "__taut_async_slot_set"
            | "__taut_async_slot_set_owned"
            | "__taut_async_poll_frame"
            | "__taut_async_rc_dec"
            | "__taut_async_preempt_check"
            | "__mir_bytes_data_ptr"
            | "__mir_text_cstr_ptr"
            | "__mir_list_data_ptr"
            | "__mir_c_fn_ptr"
            | "__mir_assert"
            | "len"
            | "text_eq"
            | "text_cmp"
            | "byte_at"
            | "buf_new"
            | "buf_push_str"
            | "buf_push_byte"
            | "buf_push_slice"
            | "buf_len"
            | "buf_clear"
            | "future_poll"
            | "future_wait_hint"
            | "rc_is_immortal"
            | "weak_is_alive"
            | "wrapping_add"
            | "wrapping_sub"
            | "wrapping_mul"
            | "saturating_add"
            | "saturating_sub"
            | "saturating_mul"
            | "atomic_load"
            | "atomic_store"
            | "atomic_fetch_add"
            | "atomic_fetch_sub"
            | "atomic_cas"
            | "atomic_swap"
            | "atomic_load_raw"
            | "atomic_store_raw"
            | "atomic_xchg_raw"
            | "atomic_fetch_add_raw"
            | "atomic_fetch_sub_raw"
            | "atomic_cas_raw"
            | "atomic_cas_val_raw"
            | "atomic_fence"
    ) || callee.starts_with("__print_")
        || callee.starts_with("__mir_static_")
        || callee.starts_with("__mir_rodata_load_")
        || callee.starts_with("__mir_to_")
    {
        return false;
    }
    if matches!(
        callee,
        "__call_closure" | "<indirect>" | "mutex_get" | "__cell_get" | "block_on" | "future_result"
    ) {
        return val_kind.is_some_and(MirValKind::is_rc);
    }
    if matches!(callee, "ptr_read" | "volatile_read") {
        return matches!(val_kind, Some(MirValKind::Record { is_c_struct: true, .. }));
    }
    if let Some(meta) = fn_metas.get(callee) {
        return meta.returns_rc;
    }
    if let Some(ef) = extern_fns.get(callee) {
        return ef
            .ret_ty
            .as_ref()
            .is_some_and(|rt| jit_c_struct_layout_of_ty(rt, alias_bases, layout_engine).is_some());
    }
    if let Some(spec) = CORE_SYSCALLS.iter().find(|s| s.taut_name == callee) {
        return spec.returns_rc;
    }
    val_kind.is_some_and(MirValKind::is_rc)
}

fn resolve_enum_tag_static(enum_tags: &BTreeMap<String, i64>, enum_name: &str, variant: &str) -> i64 {
    let qk = format!("{}.{}", enum_name, variant);
    if let Some(&t) = enum_tags.get(&qk) {
        return t;
    }
    if let Some(&t) = enum_tags.get(variant) {
        return t;
    }
    match variant {
        "Err" => TAG_ERR,
        "Ok" => TAG_OK,
        "None" => TAG_NONE,
        "Some" => TAG_SOME,
        other => {
            let mut h: u64 = 1469598103934665603;
            for b in other.as_bytes() {
                h ^= *b as u64;
                h = h.wrapping_mul(1099511628211);
            }
            (h & 0x7FFF_FFFF) as i64
        }
    }
}

impl MirRcPlan {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn analyze(
        f: &FnDecl,
        mfn: &MirFunction,
        reachable: &[usize],
        types: &MirFnTypeTable,
        alias_bases: &BTreeMap<String, TypeExpr>,
        records: &BTreeMap<String, RecordLayout>,
        record_names: &BTreeSet<String>,
        enum_names: &BTreeSet<String>,
        enum_tags: &BTreeMap<String, i64>,
        unit_enum_data_ids: &BTreeMap<i64, DataId>,
        layout_engine: &LayoutEngine,
        fn_metas: &BTreeMap<String, FnMeta>,
        extern_fns: &BTreeMap<String, ExternFnDecl>,
    ) -> Self {
        let fn_returns_rc = f
            .ret_ty
            .as_ref()
            .is_some_and(|t| is_rc_type_expr(t, alias_bases, record_names, enum_names))
            || f.attrs.iter().any(|a| a.name == "__taut_async_ctor");

        // 0. Compute zero-CoW nested `inout`/RMW move-out loads (`taut_rc_take_slot`).
        let rmw_move_out_loads =
            super::rc_passes::find_rmw_move_out_loads(mfn, reachable, types);

        // 1. Collect all local slots & detect mutated params / address-taken slots.
        let mut all_locals: BTreeSet<String> = mfn.local_types.keys().cloned().collect();
        let mut param_names: BTreeSet<String> = BTreeSet::new();
        let mut inout_param_names: BTreeSet<String> = BTreeSet::new();
        for p in &f.params {
            all_locals.insert(p.name.clone());
            param_names.insert(p.name.clone());
            if p.is_inout {
                inout_param_names.insert(p.name.clone());
            }
        }
        let mut mutated_slots: BTreeSet<String> = BTreeSet::new();
        let mut addr_taken_slots: BTreeSet<String> = BTreeSet::new();
        for &bi in reachable {
            for inst in &mfn.blocks[bi].insts {
                match inst {
                    MirInst::LoadLocal { name, .. } | MirInst::DropLocal { name } => {
                        all_locals.insert(name.clone());
                    }
                    MirInst::StoreLocal { name, .. } => {
                        all_locals.insert(name.clone());
                        mutated_slots.insert(name.clone());
                    }
                    MirInst::StoreIndex { target, .. } => {
                        all_locals.insert(target.clone());
                        mutated_slots.insert(target.clone());
                    }
                    MirInst::AddrOfLocal { name, .. } => {
                        all_locals.insert(name.clone());
                        addr_taken_slots.insert(name.clone());
                    }
                    MirInst::MethodCall {
                        inout_slot,
                        inout_field,
                        ..
                    } => {
                        if let Some(s) = inout_slot {
                            all_locals.insert(s.clone());
                            mutated_slots.insert(s.clone());
                        }
                        if let Some((s, _)) = inout_field {
                            all_locals.insert(s.clone());
                            mutated_slots.insert(s.clone());
                        }
                    }
                    _ => {}
                }
            }
        }
        for (_, wbs) in &mfn.call_inout_writebacks {
            for (_, s) in wbs {
                all_locals.insert(s.clone());
                mutated_slots.insert(s.clone());
            }
        }

        // 2. Classify every local slot.
        let mut slot_ownership: BTreeMap<String, SlotOwnership> = BTreeMap::new();
        let mut exit_drop_slots: Vec<String> = Vec::new();
        for sname in &all_locals {
            let is_rc = types.is_slot_rc(sname);
            let is_stack_arr = matches!(types.slot_kinds.get(sname), Some(MirValKind::FixedArray(_)));
            let own = if inout_param_names.contains(sname) {
                SlotOwnership::InoutParam { is_rc }
            } else if is_stack_arr {
                SlotOwnership::StackArray
            } else if mfn.async_frame_vars.contains(sname) {
                SlotOwnership::AsyncFrameVar { is_rc }
            } else if !is_rc {
                SlotOwnership::Scalar
            } else if param_names.contains(sname) {
                if mutated_slots.contains(sname) {
                    exit_drop_slots.push(sname.clone());
                    SlotOwnership::OwnedRc {
                        init_from_param: true,
                    }
                } else {
                    SlotOwnership::BorrowedParamRc
                }
            } else {
                exit_drop_slots.push(sname.clone());
                SlotOwnership::OwnedRc {
                    init_from_param: false,
                }
            };
            slot_ownership.insert(sname.clone(), own);
        }

        // 3. Classify every SSA `MirVal` ownership and defining position.
        let mut val_ownership: BTreeMap<MirVal, ValOwnership> = BTreeMap::new();
        let mut val_def_pos: BTreeMap<MirVal, (u32, Option<usize>)> = BTreeMap::new();
        for &bi in reachable {
            let bb = &mfn.blocks[bi];
            for bp in &bb.params {
                let own = if types.is_val_rc(bp.val) {
                    ValOwnership::FreshOwned
                } else {
                    ValOwnership::NonRc
                };
                val_ownership.insert(bp.val, own);
                val_def_pos.insert(bp.val, (bb.id.0, None));
            }
            for (ii, inst) in bb.insts.iter().enumerate() {
                if let Some((dst, _)) = taut_mir::verify::inst_def(inst) {
                    val_def_pos.insert(dst, (bb.id.0, Some(ii)));
                    let own = match inst {
                        MirInst::ConstText { .. } => ValOwnership::Immortal,
                        MirInst::ConstInt { .. }
                        | MirInst::ConstFloat { .. }
                        | MirInst::ConstBool { .. }
                        | MirInst::ConstCStr { .. }
                        | MirInst::ConstUnit { .. }
                        | MirInst::EnumTagEq { .. }
                        | MirInst::CastInt { .. }
                        | MirInst::AddrOfLocal { .. }
                        | MirInst::MemLoad { .. } => ValOwnership::NonRc,
                        MirInst::AllocEnum {
                            enum_name,
                            variant,
                            fields,
                            ..
                        } => {
                            if fields.is_empty()
                                && unit_enum_data_ids.contains_key(&resolve_enum_tag_static(
                                    enum_tags, enum_name, variant,
                                ))
                            {
                                ValOwnership::Immortal
                            } else {
                                ValOwnership::FreshOwned
                            }
                        }
                        MirInst::AllocList { dst: ldst, .. } => {
                            if matches!(types.val_kinds.get(ldst), Some(MirValKind::FixedArray(_)))
                            {
                                ValOwnership::Immortal
                            } else {
                                ValOwnership::FreshOwned
                            }
                        }
                        MirInst::AllocRecord { .. }
                        | MirInst::AllocTuple { .. }
                        | MirInst::FieldStore { .. } => ValOwnership::FreshOwned,
                        MirInst::BinOp { op, .. } => {
                            if op == "Concat" {
                                ValOwnership::FreshOwned
                            } else {
                                ValOwnership::NonRc
                            }
                        }
                        MirInst::UnaryOp { op, .. } => {
                            if op == "Copy" && types.is_val_rc(dst) {
                                ValOwnership::Borrowed
                            } else if types.is_val_rc(dst) {
                                ValOwnership::FreshOwned
                            } else {
                                ValOwnership::NonRc
                            }
                        }
                        MirInst::LoadLocal { .. } => {
                            if types.is_val_rc(dst) {
                                ValOwnership::Borrowed
                            } else {
                                ValOwnership::NonRc
                            }
                        }
                        MirInst::FieldLoad { target, .. } => {
                            if rmw_move_out_loads.contains_key(&dst) && types.is_val_rc(dst) {
                                ValOwnership::FreshOwned
                            } else if matches!(
                                types.val_kinds.get(target),
                                Some(MirValKind::Record {
                                    is_c_struct: true,
                                    ..
                                })
                            ) && matches!(
                                types.val_kinds.get(&dst),
                                Some(MirValKind::Record {
                                    is_c_struct: true,
                                    ..
                                })
                            ) {
                                // Loading a nested `@ffi.repr(C)` struct field allocates a fresh
                                // heap C-struct copy via `call_cstruct_alloc`!
                                ValOwnership::FreshOwned
                            } else if types.is_val_rc(dst) {
                                ValOwnership::Borrowed
                            } else {
                                ValOwnership::NonRc
                            }
                        }
                        MirInst::LoadIndex { target, index, .. } => {
                            let is_range_slice = match types.val_kinds.get(index) {
                                Some(MirValKind::Tuple { .. }) => true,
                                Some(MirValKind::Record { name, .. }) if name == "Range" => true,
                                _ => false,
                            };
                            if is_range_slice {
                                ValOwnership::FreshOwned
                            } else if rmw_move_out_loads.contains_key(&dst) && types.is_val_rc(dst) {
                                ValOwnership::FreshOwned
                            } else if matches!(
                                types.val_kinds.get(target),
                                Some(MirValKind::FixedArray(_))
                            ) && types.is_val_rc(dst)
                            {
                                ValOwnership::FreshOwned
                            } else if types.is_val_rc(dst) {
                                ValOwnership::Borrowed
                            } else {
                                ValOwnership::NonRc
                            }
                        }
                        MirInst::TupleLoad { .. } | MirInst::EnumFieldLoad { .. } => {
                            if types.is_val_rc(dst) {
                                ValOwnership::Borrowed
                            } else {
                                ValOwnership::NonRc
                            }
                        }
                        MirInst::Call { callee, .. } => {
                            if callee == "rc_freeze_immortal" {
                                if types.is_val_rc(dst) {
                                    ValOwnership::Immortal
                                } else {
                                    ValOwnership::NonRc
                                }
                            } else if call_returns_fresh_rc(
                                callee,
                                fn_metas,
                                extern_fns,
                                alias_bases,
                                layout_engine,
                                types.val_kinds.get(&dst),
                            ) {
                                ValOwnership::FreshOwned
                            } else if callee == "__closure_get" || callee == "__taut_async_slot_get"
                            {
                                if types.is_val_rc(dst) {
                                    ValOwnership::Borrowed
                                } else {
                                    ValOwnership::NonRc
                                }
                            } else {
                                ValOwnership::NonRc
                            }
                        }
                        MirInst::MethodCall { .. } => {
                            if types.is_val_rc(dst) {
                                ValOwnership::FreshOwned
                            } else {
                                ValOwnership::NonRc
                            }
                        }
                        _ => ValOwnership::NonRc,
                    };
                    val_ownership.insert(dst, own);
                }
            }
        }

        // Fail-closed invariant: any value stored into an owned RC cell that was still `NonRc`
        // MUST be treated as `Borrowed` so `rc_inc` balances the slot's later `rc_dec`!
        for &bi in reachable {
            for inst in &mfn.blocks[bi].insts {
                if let MirInst::StoreLocal { name, val } = inst
                    && slot_ownership
                        .get(name)
                        .is_some_and(|o| o.is_owned_rc_cell())
                    && !matches!(types.val_kinds.get(val), Some(MirValKind::FixedArray(_)))
                    && val_ownership.get(val).copied().unwrap_or(ValOwnership::NonRc)
                        == ValOwnership::NonRc
                {
                    val_ownership.insert(*val, ValOwnership::Borrowed);
                }
            }
        }

        let id_to_bb: BTreeMap<u32, usize> = mfn
            .blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.id.0, i))
            .collect();

        // 4. Collect ALL uses & owning sink sites for every `MirVal`.
        let mut all_uses: BTreeMap<MirVal, Vec<(u32, Option<usize>)>> = BTreeMap::new();
        let mut owning_sinks: BTreeMap<MirVal, Vec<(u32, Option<usize>, ConsumeSite)>> =
            BTreeMap::new();

        for &bi in reachable {
            let bb = &mfn.blocks[bi];
            let bid = bb.id.0;
            for (ii, inst) in bb.insts.iter().enumerate() {
                match inst {
                    MirInst::Call {
                        dst, callee, args, ..
                    } if mfn.call_inout_writebacks.contains_key(dst) => {
                        let wbs = &mfn.call_inout_writebacks[dst];
                        let meta = fn_metas.get(callee);
                        for (ai, &u) in args.iter().enumerate() {
                            let is_slot_backed_inout = meta
                                .and_then(|m| m.params_inout.get(ai).copied())
                                .unwrap_or(false)
                                && wbs.iter().any(|(pi, _)| *pi == ai);
                            if !is_slot_backed_inout {
                                all_uses.entry(u).or_default().push((bid, Some(ii)));
                            }
                        }
                    }
                    MirInst::MethodCall {
                        dst,
                        receiver,
                        args,
                        ..
                    } if mfn.call_inout_writebacks.contains_key(dst) => {
                        all_uses.entry(*receiver).or_default().push((bid, Some(ii)));
                        let wbs = &mfn.call_inout_writebacks[dst];
                        for (ai, &u) in args.iter().enumerate() {
                            let is_slot_backed_inout = wbs.iter().any(|(pi, _)| *pi == ai + 1);
                            if !is_slot_backed_inout {
                                all_uses.entry(u).or_default().push((bid, Some(ii)));
                            }
                        }
                    }
                    _ => {
                        for u in taut_mir::verify::inst_uses(inst) {
                            all_uses.entry(u).or_default().push((bid, Some(ii)));
                        }
                    }
                }
                match inst {
                    MirInst::StoreLocal { name, val } => {
                        if slot_ownership
                            .get(name)
                            .is_some_and(|o| o.is_owned_rc_cell())
                            && types.is_val_rc(*val)
                        {
                            owning_sinks.entry(*val).or_default().push((
                                bid,
                                Some(ii),
                                ConsumeSite::Inst(bid, ii, 0),
                            ));
                        }
                    }
                    MirInst::AllocRecord { record, fields, .. } => {
                        if let Some(lay) = records.get(record)
                            && lay.c_layout.is_none()
                        {
                            for (fi, (fname, fv)) in fields.iter().enumerate() {
                                let is_rc = lay
                                    .fields
                                    .iter()
                                    .find(|fl| fl.name == *fname)
                                    .is_some_and(|fl| fl.is_rc);
                                if is_rc {
                                    owning_sinks.entry(*fv).or_default().push((
                                        bid,
                                        Some(ii),
                                        ConsumeSite::Inst(bid, ii, fi as u8),
                                    ));
                                }
                            }
                        }
                    }
                    MirInst::AllocTuple { elems, .. } => {
                        for (ei, ev) in elems.iter().enumerate() {
                            if types.is_val_rc(*ev) {
                                owning_sinks.entry(*ev).or_default().push((
                                    bid,
                                    Some(ii),
                                    ConsumeSite::Inst(bid, ii, ei as u8),
                                ));
                            }
                        }
                    }
                    MirInst::AllocEnum { fields, .. } => {
                        for (ei, fv) in fields.iter().enumerate() {
                            if types.is_val_rc(*fv) {
                                owning_sinks.entry(*fv).or_default().push((
                                    bid,
                                    Some(ii),
                                    ConsumeSite::Inst(bid, ii, ei as u8),
                                ));
                            }
                        }
                    }
                    MirInst::AllocList { dst, elems } => {
                        let is_fixed_arr =
                            matches!(types.val_kinds.get(dst), Some(MirValKind::FixedArray(_)));
                        let elem_rc = !is_fixed_arr
                            && (matches!(
                                types.val_kinds.get(dst),
                                Some(MirValKind::List { elem_is_rc: true, .. })
                            ) || elems.iter().any(|e| types.is_val_rc(*e)));
                        if elem_rc {
                            for (ei, ev) in elems.iter().enumerate() {
                                if types.is_val_rc(*ev)
                                    || matches!(
                                        types.val_kinds.get(dst),
                                        Some(MirValKind::List { elem_is_rc: true, .. })
                                    )
                                {
                                    owning_sinks.entry(*ev).or_default().push((
                                        bid,
                                        Some(ii),
                                        ConsumeSite::Inst(bid, ii, ei as u8),
                                    ));
                                }
                            }
                        }
                    }
                    MirInst::FieldStore {
                        target,
                        field,
                        val,
                        ..
                    } => {
                        if types.is_val_rc(*target) {
                            owning_sinks.entry(*target).or_default().push((
                                bid,
                                Some(ii),
                                ConsumeSite::Inst(bid, ii, 0),
                            ));
                        }
                        let val_is_rc = match types.val_kinds.get(target) {
                            Some(MirValKind::Record {
                                name,
                                is_c_struct: false,
                            }) => records
                                .get(name)
                                .and_then(|lay| lay.fields.iter().find(|fl| fl.name == *field))
                                .is_some_and(|fl| fl.is_rc),
                            _ => false,
                        };
                        if val_is_rc {
                            owning_sinks.entry(*val).or_default().push((
                                bid,
                                Some(ii),
                                ConsumeSite::Inst(bid, ii, 1),
                            ));
                        }
                    }
                    MirInst::StoreIndex { target, val, .. } => {
                        let is_fixed_or_bytes = matches!(
                            types.slot_kinds.get(target),
                            Some(MirValKind::FixedArray(_) | MirValKind::Bytes)
                        );
                        if !is_fixed_or_bytes
                            && (matches!(
                                types.slot_kinds.get(target),
                                Some(MirValKind::List { elem_is_rc: true, .. })
                            ) || types.is_val_rc(*val))
                        {
                            owning_sinks.entry(*val).or_default().push((
                                bid,
                                Some(ii),
                                ConsumeSite::Inst(bid, ii, 1),
                            ));
                        }
                    }
                    MirInst::Call { callee, args, .. } => {
                        if is_consuming_first_arg_call(callee) && !args.is_empty() {
                            owning_sinks.entry(args[0]).or_default().push((
                                bid,
                                Some(ii),
                                ConsumeSite::Inst(bid, ii, 0),
                            ));
                        }
                        if matches!(callee.as_str(), "push" | "list_push") && args.len() == 2 {
                            let elem_rc = matches!(
                                types.val_kinds.get(&args[0]),
                                Some(MirValKind::List { elem_is_rc: true, .. })
                            ) || types.is_val_rc(args[1]);
                            if elem_rc {
                                owning_sinks.entry(args[1]).or_default().push((
                                    bid,
                                    Some(ii),
                                    ConsumeSite::Inst(bid, ii, 1),
                                ));
                            }
                        } else if callee == "__box_dyn" && args.len() == 3 {
                            if types.const_ints.get(&args[2]).copied().unwrap_or(0) != 0 {
                                owning_sinks.entry(args[0]).or_default().push((
                                    bid,
                                    Some(ii),
                                    ConsumeSite::Inst(bid, ii, 0),
                                ));
                            }
                        } else if callee == "__make_closure" && args.len() >= 2 {
                            let rc_mask = types.const_ints.get(&args[1]).copied().unwrap_or(0);
                            for (k, cap) in args[2..].iter().enumerate() {
                                let bit = 1i64.checked_shl((k + 1) as u32).unwrap_or(0);
                                if (rc_mask & bit) != 0 {
                                    owning_sinks.entry(*cap).or_default().push((
                                        bid,
                                        Some(ii),
                                        ConsumeSite::Inst(bid, ii, (k + 2) as u8),
                                    ));
                                }
                            }
                        } else if callee == "__taut_async_slot_set_owned" && args.len() == 3 {
                            owning_sinks.entry(args[2]).or_default().push((
                                bid,
                                Some(ii),
                                ConsumeSite::Inst(bid, ii, 2),
                            ));
                        }
                    }
                    _ => {}
                }
            }
            match &bb.term {
                MirTerminator::Return(Some(v)) => {
                    all_uses.entry(*v).or_default().push((bid, None));
                    if fn_returns_rc {
                        owning_sinks.entry(*v).or_default().push((
                            bid,
                            None,
                            ConsumeSite::TermReturn(bid),
                        ));
                    }
                }
                MirTerminator::Jump { target, args } => {
                    if let Some(&tidx) = id_to_bb.get(&target.0) {
                        for (pi, (bp, arg)) in
                            mfn.blocks[tidx].params.iter().zip(args.iter()).enumerate()
                        {
                            if types.mixed_discard_bps.contains(&bp.val) {
                                continue;
                            }
                            all_uses.entry(*arg).or_default().push((bid, None));
                            if types.is_val_rc(bp.val) {
                                owning_sinks.entry(*arg).or_default().push((
                                    bid,
                                    None,
                                    ConsumeSite::TermEdge(bid, 0, pi),
                                ));
                            }
                        }
                    }
                }
                MirTerminator::Branch {
                    cond,
                    then_bb,
                    then_args,
                    else_bb,
                    else_args,
                } => {
                    all_uses.entry(*cond).or_default().push((bid, None));
                    for (edge_idx, (tgt, args)) in
                        [(0u8, (then_bb, then_args)), (1u8, (else_bb, else_args))]
                    {
                        if let Some(&tidx) = id_to_bb.get(&tgt.0) {
                            for (pi, (bp, arg)) in
                                mfn.blocks[tidx].params.iter().zip(args.iter()).enumerate()
                            {
                                if types.mixed_discard_bps.contains(&bp.val) {
                                    continue;
                                }
                                all_uses.entry(*arg).or_default().push((bid, None));
                                if types.is_val_rc(bp.val) {
                                    owning_sinks.entry(*arg).or_default().push((
                                        bid,
                                        None,
                                        ConsumeSite::TermEdge(bid, edge_idx, pi),
                                    ));
                                }
                            }
                        }
                    }
                }
                MirTerminator::Return(None) | MirTerminator::Unreachable => {}
            }
        }

        // 4a. Promote any `Borrowed` SSA value derived from a slot that stays live across a
        //     mutation of that slot (`StoreLocal`, `StoreIndex`, `Call`/`MethodCall` inout,
        //     or `FieldStore` on a load of that slot) to `FreshOwned` via `retain_on_def`.
        let retain_on_def = super::rc_passes::promote_borrows_live_across_slot_mutation(
            mfn,
            reachable,
            &id_to_bb,
            types,
            &slot_ownership,
            &mut val_ownership,
            &val_def_pos,
            &all_uses,
        );

        // 4b. Audit `DropLocal` against live `Borrowed` SSA values derived from that slot.
        let (
            can_reach,
            drop_local_actions,
            delayed_slot_drops,
            drops_after_term_acquire,
            zero_only_transfer_vals,
        ) = super::rc_passes::audit_drop_locals(
            mfn,
            reachable,
            &id_to_bb,
            types,
            &slot_ownership,
            &mut val_ownership,
            &val_def_pos,
            &all_uses,
        );

        // 5. Decide exact move / drop / spill strategy for every `FreshOwned` SSA value.
        //    CRITICAL (`DEF-134`): Build transitive `borrowed_children` AFTER Steps 4a & 4b so
        //    every `FreshOwned` owner accounts for ALL uses of any un-retained borrowed projection
        //    (`FieldLoad`, `LoadIndex`, `TupleLoad`, `EnumFieldLoad`, `Copy`, or raw pointer borrow)
        //    derived from it — NEVER dropping the parent while a borrowed child is still live in
        //    the same block, in a terminator (e.g. `foo().field`), or in a successor block!
        let borrowed_children =
            super::rc_passes::build_borrowed_children_map(mfn, reachable, &val_ownership);

        let mut spilled_owned_slots: BTreeMap<MirVal, String> = BTreeMap::new();
        let mut move_sites: BTreeSet<(ConsumeSite, MirVal)> = BTreeSet::new();
        let mut drops_after_inst: BTreeMap<(u32, usize), Vec<MirVal>> = BTreeMap::new();
        let mut drops_before_term: BTreeMap<u32, Vec<MirVal>> = BTreeMap::new();

        for (&v, &own) in &val_ownership {
            if own != ValOwnership::FreshOwned {
                continue;
            }
            let Some(&(def_bb, def_inst_idx)) = val_def_pos.get(&v) else {
                continue;
            };
            let (eff_uses, child_uses) =
                super::rc_passes::collect_effective_uses(v, &all_uses, &borrowed_children);
            let all_same_bb = eff_uses.iter().all(|&(ubb, _)| ubb == def_bb);
            if !all_same_bb {
                let sname = format!("__mir_own_{}", v.0);
                spilled_owned_slots.insert(v, sname.clone());
                exit_drop_slots.push(sname);
                continue;
            }
            let sinks = owning_sinks.get(&v).map(Vec::as_slice).unwrap_or(&[]);
            let max_use_pos: Option<usize> = if eff_uses.iter().any(|&(_, ui)| ui.is_none()) {
                None
            } else {
                eff_uses.iter().filter_map(|&(_, ui)| ui).max()
            };
            let branch_edge_sinks = sinks
                .iter()
                .filter(|(_, _, s)| matches!(s, ConsumeSite::TermEdge(_, _, _)))
                .count();
            if branch_edge_sinks > 1 {
                let sname = format!("__mir_own_{}", v.0);
                spilled_owned_slots.insert(v, sname.clone());
                exit_drop_slots.push(sname);
                continue;
            }
            if let Some(&(_, sink_ii, sink_site)) = sinks.last() {
                let sink_is_last_use = match (sink_ii, max_use_pos) {
                    (None, None) | (None, Some(_)) => true,
                    (Some(si), Some(mu)) => si >= mu,
                    (Some(_), None) => false,
                };
                let child_used_at_or_after_sink = child_uses.iter().any(|&(_, cui)| {
                    match (sink_ii, cui) {
                        (None, None) => true,
                        (Some(si), Some(ci)) => ci >= si,
                        (Some(_), None) => true,
                        (None, Some(_)) => false,
                    }
                });
                if sink_is_last_use && !child_used_at_or_after_sink {
                    move_sites.insert((sink_site, v));
                    continue;
                }
            }
            if eff_uses.is_empty() {
                if let Some(di) = def_inst_idx {
                    drops_after_inst.entry((def_bb, di)).or_default().push(v);
                } else {
                    drops_before_term.entry(def_bb).or_default().push(v);
                }
            } else if let Some(last_i) = max_use_pos {
                drops_after_inst.entry((def_bb, last_i)).or_default().push(v);
            } else {
                // Used in terminator (e.g. borrowed child `foo().field` returned or passed on a
                // Jump/Branch edge): spill into `__mir_own_<v>` so the terminator retains the
                // borrowed child BEFORE exit cleanup / frontier drops release `v`!
                let sname = format!("__mir_own_{}", v.0);
                spilled_owned_slots.insert(v, sname.clone());
                exit_drop_slots.push(sname);
            }
        }

        let (slot_move_outs, spilled_frontier_drops) =
            super::rc_passes::compute_slot_move_outs_and_frontier_drops(
                mfn,
                reachable,
                &id_to_bb,
                types,
                &slot_ownership,
                &val_ownership,
                &val_def_pos,
                &all_uses,
                &can_reach,
                &addr_taken_slots,
                &spilled_owned_slots,
                &borrowed_children,
            );

        let mut seen_exit = BTreeSet::new();
        exit_drop_slots.retain(|s| seen_exit.insert(s.clone()));
        exit_drop_slots.reverse();

        Self {
            slot_ownership,
            val_ownership,
            spilled_owned_slots,
            move_sites,
            drops_after_inst,
            drops_before_term,
            slot_move_outs,
            exit_drop_slots,
            drop_local_actions,
            delayed_slot_drops,
            drops_after_term_acquire,
            spilled_frontier_drops,
            rmw_move_out_loads,
            retain_on_def,
            zero_only_transfer_vals,
        }
    }
}
