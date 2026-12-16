//! Principled Perceus RC Ownership, Consuming Move-Out, and Lexical Scope Drop Planner
//! for Single-Source `taut-mir` -> LLVM AOT Codegen.
//!
//! Core Soundness Invariants:
//! 1. **Uniform Owned Block-Params**: Every incoming edge to an RC `BlockParam` transfers an
//!    OWNED (+1) handle (`rc_inc` if borrowed, move if fresh-owned). Every RC `BlockParam` is
//!    therefore uniformly `ValOwnership::FreshOwned`, structurally eliminating mixed owned/borrowed
//!    phi double-frees (`DEF-113`).
//! 2. **Exact Lexical RAII Drops**: `MirInst::DropLocal { name }` drops `OwnedRc` slots via
//!    `load -> store 0 -> @__tn_rc_dec(old)` in reverse declaration order at block exit, `return`,
//!    `?`, `break`, `continue`, and `match`-arm exit.
//! 3. **Zero-COW Consuming Move-Outs**: `xs = push(xs, v)` / `FieldStore` / last-use returns
//!    zero `%slot` right at consumption so `xs` enters with `rc == 1` (zero COW clone).
//! 4. **Zero-Leak Cross-Block Temporaries**: Any `FreshOwned` SSA value used across basic-block
//!    boundaries (e.g. `match alloc() { ... }` or `alloc()?`) is spilled into a synthetic owned
//!    slot `%__mir_own_<v>` that frees any prior iteration value on re-definition (O(1) loop RSS)
//!    and releases cleanly on every function exit.

use super::super::*;
use super::opt_passes::MirOptPlan;
use super::types::{ListFlatKind, MirFnTypeTable, MirValKind};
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
    /// Immortal static singleton (`rc == -1`, e.g. `ConstText`, unit `AllocEnum`, `None`).
    Immortal,
    /// SSA value holding a live +1 reference that must be moved into ONE sink or dropped.
    FreshOwned,
    /// SSA value borrowing a +0 reference from a live slot/container (must `rc_inc` to store/return).
    Borrowed,
}

/// Identifies a specific instruction or terminator operand site where ownership transfers.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum ConsumeSite {
    Inst(u32, usize, u8),
    TermEdge(u32, u8, usize),
    TermReturn(u32),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum DropLocalAction {
    /// Ownership transferred directly to a same-block `LoadLocal` SSA value (`store i64 0` only).
    ZeroOnlyTransfer,
    /// Deferred to `delayed_slot_drops`, `drops_after_term_acquire`, or `exit_drop_slots`.
    Skip,
}

pub(super) struct MirRcPlan {
    pub(super) slot_ownership: BTreeMap<String, SlotOwnership>,
    pub(super) val_ownership: BTreeMap<MirVal, ValOwnership>,
    /// FreshOwned SSA values used across blocks (or multiple non-trivial paths) -> synthetic owned slot.
    pub(super) spilled_owned_slots: BTreeMap<MirVal, String>,
    /// Exact `(site, val)` where a `FreshOwned` SSA value transfers its +1 ownership by MOVE (no `rc_inc`).
    pub(super) move_sites: BTreeSet<(ConsumeSite, MirVal)>,
    /// Exact `(bb_id, inst_idx)` -> `FreshOwned` SSA values whose last use was at `inst_idx` and must be
    /// dropped via `@__tn_rc_dec` immediately AFTER `inst_idx`.
    pub(super) drops_after_inst: BTreeMap<(u32, usize), Vec<MirVal>>,
    /// Exact `bb_id` -> `FreshOwned` SSA values defined in `bb_id` that were never used (drop right after def)
    /// or used only in terminator (drop right before terminator).
    pub(super) drops_before_term: BTreeMap<u32, Vec<MirVal>>,
    /// Consuming move-out of an `OwnedRc` / `InoutParam` / `AsyncFrameVar` local slot right at a
    /// `ConsumeSite` (zeros `%slot` so the loaded handle enters with `rc == 1`, zero COW!).
    pub(super) slot_move_outs: BTreeMap<(ConsumeSite, MirVal), String>,
    /// Owned RC slots that must be released on function `Return` (mutated params + spilled temps + safety net).
    pub(super) exit_drop_slots: Vec<String>,
    /// Non-escaping scalar-only tuples/enums eligible for stack-pinned `alloca [5 + N x i64]` (`rc = -2`).
    pub(super) stack_promoted_vals: BTreeSet<MirVal>,
    /// Overrides for `MirInst::DropLocal` at `(bb_id, inst_idx)` when a borrowed value derived from
    /// that slot is still live after the `DropLocal` (closes UAF on tail-returns and field-borrow exits!).
    pub(super) drop_local_actions: BTreeMap<(u32, usize), DropLocalAction>,
    /// Deferred `DropLocal` slot names to release immediately AFTER `(bb_id, inst_idx)`.
    pub(super) delayed_slot_drops: BTreeMap<(u32, usize), Vec<String>>,
    /// Deferred `DropLocal` slot names to release on `Jump`/`Branch` edges AFTER `emit_edge_args`.
    pub(super) drops_after_term_acquire: BTreeMap<u32, Vec<String>>,
    /// First-dead frontier drops for cross-block spilled `__mir_own_*` slots (e.g. `match` scrutinees
    /// released immediately upon entering `gmatch_merge`, preserving lexical RAII `Drop` timing!).
    pub(super) spilled_frontier_drops: BTreeMap<u32, Vec<String>>,
    /// `Borrowed` SSA values derived from an owned/inout RC slot that remain live across a mutation
    /// of that slot: retained (`@__tn_rc_inc`) right at definition and managed as `FreshOwned` so
    /// the slot mutation cannot free a still-live borrowed handle or raw pointer.
    pub(super) retain_on_def: BTreeSet<MirVal>,
}

/// True if `callee` consumes its `args[0]` by ownership (takes +1; either frees internally or
/// returns an owned +1 handle after in-place/COW mutation).
pub(super) fn is_consuming_first_arg_call(callee: &str) -> bool {
    is_consuming_cow_builtin(callee)
        || matches!(
            callee,
            "push"
                | "list_push"
                | "list_pop_shrink"
                | "bytes_push_u8"
                | "bytes_set_u8"
                | "bytes_write_text"
                | "bytes_resize"
                | "block_on"
                | "async_task"
                | "task_spawn"
        )
}

/// True if `callee` returns a freshly owned (+1) RC object.
pub(super) fn call_returns_fresh_rc(
    callee: &str,
    args_len: usize,
    fn_metas: &BTreeMap<String, LlvmFnMeta>,
    extern_fns: &BTreeMap<String, ExternFnDecl>,
    alias_bases: &BTreeMap<String, TypeExpr>,
    records: &BTreeMap<String, LlvmRecordLayout>,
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
                | "bytes_push_u8"
                | "bytes_set_u8"
                | "bytes_write_text"
                | "bytes_from_text"
                | "text_to_bytes"
                | "bytes_to_text"
                | "bytes_to_hex"
                | "bytes_slice"
                | "bytes_copy_slice"
                | "bytes_resize"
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
    if callee == "rc_freeze_immortal" || callee == "task_spawn" {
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
    if callee.starts_with("simd_") {
        return val_kind.is_some_and(|k| matches!(k, MirValKind::Simd { .. }));
    }
    if let Some(meta) = fn_metas.get(callee) {
        return meta.returns_rc;
    }
    if let Some(ef) = extern_fns.get(callee) {
        return ef
            .ret_ty
            .as_ref()
            .is_some_and(|rt| c_struct_layout_of_ty(rt, alias_bases, records).is_some());
    }
    if let Some(spec) = CORE_SYSCALLS.iter().find(|s| s.taut_name == callee) {
        return spec.returns_rc;
    }
    let _ = args_len;
    val_kind.is_some_and(MirValKind::is_rc)
}

impl MirRcPlan {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn analyze(
        f: &FnDecl,
        mfn: &MirFunction,
        reachable: &[usize],
        types: &MirFnTypeTable,
        opt: &MirOptPlan,
        alias_bases: &BTreeMap<String, TypeExpr>,
        records: &BTreeMap<String, LlvmRecordLayout>,
        record_names: &BTreeSet<String>,
        enum_names: &BTreeSet<String>,
        fn_metas: &BTreeMap<String, LlvmFnMeta>,
        pure_scalar_fns: &BTreeSet<String>,
        extern_fns: &BTreeMap<String, ExternFnDecl>,
        stack_promotable_vars: Option<&BTreeSet<String>>,
        is_sret_fn: bool,
    ) -> Self {
        let fn_returns_rc = f
            .ret_ty
            .as_ref()
            .is_some_and(|t| is_rc_type_expr(t, alias_bases, record_names, enum_names))
            || f.attrs.iter().any(|a| a.name == "__taut_async_ctor");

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
            } else if opt.is_stack_promoted_local(sname) {
                SlotOwnership::Scalar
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
                // Local owned RC slot: dropped on `DropLocal`, plus exit safety net for any
                // non-scoped synthetic slot (e.g. `for` iter slots / `match` bindings).
                exit_drop_slots.push(sname.clone());
                SlotOwnership::OwnedRc {
                    init_from_param: false,
                }
            };
            slot_ownership.insert(sname.clone(), own);
        }

        // 3. Classify every SSA `MirVal` ownership (`NonRc`, `Immortal`, `FreshOwned`, `Borrowed`)
        //    and record defining block + instruction index.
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
                    let own = if opt.is_elided_heap_val(dst) {
                        ValOwnership::NonRc
                    } else {
                        match inst {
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
                        MirInst::AllocEnum { fields, .. } => {
                            if fields.is_empty() {
                                ValOwnership::Immortal
                            } else {
                                ValOwnership::FreshOwned
                            }
                        }
                        MirInst::AllocList { dst: ldst, elems } => {
                            if types.is_const_rodata_list(*ldst, elems)
                                || matches!(types.val_kinds.get(ldst), Some(MirValKind::FixedArray(_)))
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
                        MirInst::LoadLocal { name, .. } => {
                            if opt.is_stack_promoted_local(name) {
                                ValOwnership::NonRc
                            } else if types.is_val_rc(dst) {
                                ValOwnership::Borrowed
                            } else {
                                ValOwnership::NonRc
                            }
                        }
                        MirInst::FieldLoad { target, .. } => {
                            if opt.rmw_move_out_loads.contains_key(&dst) && types.is_val_rc(dst) {
                                // Wave 5 zero-copy move-out via `@taut_rc_take_slot` produces +1 owned!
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
                                // heap C-struct copy via `emit_cstruct_alloc`!
                                ValOwnership::FreshOwned
                            } else if types.is_val_rc(dst) {
                                ValOwnership::Borrowed
                            } else {
                                ValOwnership::NonRc
                            }
                        }
                        MirInst::LoadIndex { target, .. } => {
                            if opt.rmw_move_out_loads.contains_key(&dst) && types.is_val_rc(dst) {
                                ValOwnership::FreshOwned
                            } else if matches!(
                                types.val_kinds.get(target),
                                Some(MirValKind::List {
                                    flat: ListFlatKind::Pod { .. } | ListFlatKind::Simd { .. },
                                    ..
                                })
                            ) || (matches!(
                                types.val_kinds.get(target),
                                Some(MirValKind::FixedArray(_))
                            ) && types.is_val_rc(dst))
                            {
                                // Unpacking a flat POD/SIMD list element or composite FixedArray
                                // C-struct element allocates a fresh heap object!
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
                        MirInst::Call { callee, args, .. } => {
                            if callee == "rc_freeze_immortal" {
                                if types.is_val_rc(dst) {
                                    ValOwnership::Immortal
                                } else {
                                    ValOwnership::NonRc
                                }
                            } else if call_returns_fresh_rc(
                                callee,
                                args.len(),
                                fn_metas,
                                extern_fns,
                                alias_bases,
                                records,
                                types.val_kinds.get(&dst),
                            ) {
                                ValOwnership::FreshOwned
                            } else if callee == "__closure_get" || callee == "__taut_async_slot_get" {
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
                    }
                    };
                    val_ownership.insert(dst, own);
                }
            }
        }

        // Fail-closed invariant: any value stored into an owned RC cell that wasn't already
        // classified `FreshOwned`/`Immortal`/`Borrowed` MUST be retained (`Borrowed`) so an
        // untyped load (e.g. `__closure_get`, generic `FieldLoad`/`LoadIndex`) can NEVER be stored
        // into a slot that later calls `@__tn_rc_dec` without a matching `@__tn_rc_inc`!
        for &bi in reachable {
            for inst in &mfn.blocks[bi].insts {
                if let MirInst::StoreLocal { name, val } = inst
                    && slot_ownership
                        .get(name)
                        .is_some_and(|o| o.is_owned_rc_cell())
                    && !matches!(
                        types.val_kinds.get(val),
                        Some(MirValKind::FixedArray(_))
                    )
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
        let stack_promoted_vals = super::rc_passes::compute_stack_promoted_and_immortal_slots(
            mfn,
            reachable,
            &id_to_bb,
            types,
            opt,
            records,
            pure_scalar_fns,
            stack_promotable_vars,
            &addr_taken_slots,
            &mut slot_ownership,
            &mut val_ownership,
            &mut exit_drop_slots,
            is_sret_fn,
        );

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
                        if matches!(
                            types.val_kinds.get(dst),
                            Some(MirValKind::List {
                                flat: ListFlatKind::RcPtr,
                                ..
                            })
                        ) {
                            for (ei, ev) in elems.iter().enumerate() {
                                owning_sinks.entry(*ev).or_default().push((
                                    bid,
                                    Some(ii),
                                    ConsumeSite::Inst(bid, ii, ei as u8),
                                ));
                            }
                        }
                    }
                    MirInst::FieldStore {
                        dst,
                        target,
                        field,
                        val,
                    } => {
                        if opt.cstruct_fstore_local.contains_key(dst) {
                            continue;
                        }
                        // Target is consumed by `@__tn_rc_ensure_unique`!
                        if types.is_val_rc(*target) {
                            owning_sinks.entry(*target).or_default().push((
                                bid,
                                Some(ii),
                                ConsumeSite::Inst(bid, ii, 0),
                            ));
                        }
                        let val_is_rc = match types.val_kinds.get(target) {
                            Some(MirValKind::Record { name, is_c_struct: false }) => records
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
                        if matches!(
                            types.slot_kinds.get(target),
                            Some(MirValKind::List {
                                flat: ListFlatKind::RcPtr,
                                ..
                            })
                        ) {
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
                            let elem_rc = match types.val_kinds.get(&args[0]) {
                                Some(MirValKind::List {
                                    flat: ListFlatKind::RcPtr,
                                    ..
                                }) => true,
                                Some(MirValKind::List {
                                    flat:
                                        ListFlatKind::Pod { .. }
                                        | ListFlatKind::Simd { .. }
                                        | ListFlatKind::Scalar2 { .. }
                                        | ListFlatKind::Scalar4 { .. },
                                    ..
                                }) => false,
                                _ => types.is_val_rc(args[1]),
                            };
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

        // 4a. Promote any `Borrowed` SSA value derived from an owned/inout RC slot that remains
        //     live across a mutation of that slot (`StoreLocal`, `StoreIndex`, `FieldStore`,
        //     consuming call, or `Call`/`MethodCall` inout writeback) into `FreshOwned` via
        //     `retain_on_def` (`@__tn_rc_inc` at definition) so the mutation cannot UAF it!
        let retain_on_def = super::rc_passes::promote_borrows_live_across_slot_mutation(
            mfn,
            reachable,
            &id_to_bb,
            types,
            opt,
            &slot_ownership,
            &mut val_ownership,
            &val_def_pos,
            &all_uses,
        );

        // 4b. Audit `MirInst::DropLocal { name }` against live `Borrowed` SSA values (and raw
        //     pointer / fused-POD borrows!) loaded or projected from `name` (e.g. `return s`,
        //     `return r.label`, `if c { let r = ...; r.label }`).
        //     - Single direct same-block `LoadLocal(name)` live after `DropLocal` -> transfer `+1`
        //       ownership directly to that SSA value (`ZeroOnlyTransfer`, 0 `rc_inc`, 0 `rc_dec`!).
        //     - Any derived borrow (`r.label`, `xs[0]`, `t.0`, etc.) or cross-block borrow live after
        //       `DropLocal` -> defer the slot drop until AFTER the borrow is consumed/retained!
        let mut derived_slot: BTreeMap<MirVal, String> = BTreeMap::new();
        for &bi in reachable {
            for inst in &mfn.blocks[bi].insts {
                if let MirInst::LoadLocal { dst, name, .. } = inst
                    && matches!(slot_ownership.get(name), Some(SlotOwnership::OwnedRc { .. }))
                    && val_ownership.get(dst) == Some(&ValOwnership::Borrowed)
                {
                    derived_slot.insert(*dst, name.clone());
                }
            }
        }
        for _ in 0..8 {
            let mut ch = false;
            for &bi in reachable {
                for inst in &mfn.blocks[bi].insts {
                    if let Some((dst, src)) =
                        super::rc_passes::borrowed_projection_source(inst, opt, &val_ownership)
                        && !derived_slot.contains_key(&dst)
                        && let Some(sname) = derived_slot.get(&src).cloned()
                    {
                        derived_slot.insert(dst, sname);
                        ch = true;
                    }
                }
            }
            if !ch {
                break;
            }
        }

        // Precompute strict successor reachability `can_reach[from_bid]` (blocks reachable via
        // >= 1 CFG edge from `from_bid`) so `DropLocal` liveness only counts uses that can
        // actually execute AFTER the `DropLocal` (never dead uses in earlier blocks!).
        let mut can_reach: BTreeMap<u32, BTreeSet<u32>> = BTreeMap::new();
        for &bi in reachable {
            let start_bid = mfn.blocks[bi].id.0;
            let mut visited: BTreeSet<u32> = BTreeSet::new();
            let mut stack: Vec<u32> = taut_mir::verify::terminator_edges(&mfn.blocks[bi].term)
                .into_iter()
                .map(|(t, _)| t.0)
                .collect();
            while let Some(cur) = stack.pop() {
                if visited.insert(cur)
                    && let Some(&cidx) = id_to_bb.get(&cur)
                {
                    for (nxt, _) in taut_mir::verify::terminator_edges(&mfn.blocks[cidx].term) {
                        if !visited.contains(&nxt.0) {
                            stack.push(nxt.0);
                        }
                    }
                }
            }
            can_reach.insert(start_bid, visited);
        }

        let mut drop_local_actions: BTreeMap<(u32, usize), DropLocalAction> = BTreeMap::new();
        let mut delayed_slot_drops: BTreeMap<(u32, usize), Vec<String>> = BTreeMap::new();
        let mut drops_after_term_acquire: BTreeMap<u32, Vec<String>> = BTreeMap::new();

        for &bi in reachable {
            let bb = &mfn.blocks[bi];
            let bid = bb.id.0;
            for (ii, inst) in bb.insts.iter().enumerate() {
                let MirInst::DropLocal { name } = inst else {
                    continue;
                };
                if !matches!(slot_ownership.get(name), Some(SlotOwnership::OwnedRc { .. })) {
                    continue;
                }
                let mut live_after: Vec<MirVal> = Vec::new();
                let mut max_same_bb_inst_use: Option<usize> = None;
                let mut used_in_term = false;
                let mut used_in_other_bb = false;
                for (&v, sname) in &derived_slot {
                    if sname != name {
                        continue;
                    }
                    let Some(&(def_bb, def_ii_opt)) = val_def_pos.get(&v) else {
                        continue;
                    };
                    if def_bb == bid {
                        if def_ii_opt.is_some_and(|dii| dii >= ii) {
                            continue;
                        }
                        // If `name` was overwritten between `v`'s def and `ii` in `bid`, `v` is not from the current slot value.
                        if let Some(dii) = def_ii_opt
                            && bb.insts[dii + 1..ii].iter().any(|mid| {
                                matches!(mid, MirInst::StoreLocal { name: sn, .. } if sn == name)
                            })
                        {
                            continue;
                        }
                    } else if !can_reach.get(&def_bb).is_some_and(|rs| rs.contains(&bid)) {
                        continue;
                    }
                    let uses = all_uses.get(&v).map(Vec::as_slice).unwrap_or(&[]);
                    let mut v_is_live = false;
                    for &(ubb, uii) in uses {
                        if ubb != bid {
                            // A use in `ubb` can execute AFTER `(bid, ii)` using the pre-drop value
                            // of `v` ONLY if `ubb` is reachable from `bid` WITHOUT re-entering
                            // `def_bb` (re-entering `def_bb` around a loop backedge redefines `v`!).
                            if ubb != def_bb
                                && can_reach_avoiding(bid, ubb, def_bb, mfn, &id_to_bb)
                            {
                                v_is_live = true;
                                used_in_other_bb = true;
                            }
                        } else if let Some(k) = uii {
                            if k > ii {
                                v_is_live = true;
                                max_same_bb_inst_use = Some(
                                    max_same_bb_inst_use.map_or(k, |prev| prev.max(k)),
                                );
                            } else if def_bb != bid
                                && can_reach_avoiding(bid, bid, def_bb, mfn, &id_to_bb)
                            {
                                v_is_live = true;
                                used_in_other_bb = true;
                            }
                        } else {
                            v_is_live = true;
                            used_in_term = true;
                        }
                    }
                    if v_is_live {
                        live_after.push(v);
                    }
                }
                if live_after.is_empty() {
                    continue;
                }
                // Case 1: Single direct same-block `LoadLocal(name)` -> zero-cost ownership transfer!
                if live_after.len() == 1 {
                    let v = live_after[0];
                    if val_ownership.get(&v) == Some(&ValOwnership::Borrowed)
                        && types.load_local_names.get(&v) == Some(name)
                        && let Some(&(def_bb, Some(def_ii))) = val_def_pos.get(&v)
                        && def_bb == bid
                        && def_ii < ii
                        && !used_in_other_bb
                        && !bb.insts[def_ii + 1..ii].iter().any(|mid| {
                            matches!(mid, MirInst::DropLocal { name: sn } if sn == name)
                        })
                    {
                        val_ownership.insert(v, ValOwnership::FreshOwned);
                        drop_local_actions.insert((bid, ii), DropLocalAction::ZeroOnlyTransfer);
                        continue;
                    }
                }
                // Case 2: Derived borrow (e.g. `r.label`) or multiple/cross-block borrows -> defer drop!
                drop_local_actions.insert((bid, ii), DropLocalAction::Skip);
                if !used_in_other_bb && !used_in_term {
                    if let Some(last_jj) = max_same_bb_inst_use
                        && !bb.insts[ii + 1..=last_jj].iter().any(|mid| {
                            matches!(mid, MirInst::StoreLocal { name: sn, .. } if sn == name)
                        })
                    {
                        delayed_slot_drops
                            .entry((bid, last_jj))
                            .or_default()
                            .push(name.clone());
                    }
                } else if !used_in_other_bb && used_in_term {
                    if !matches!(bb.term, MirTerminator::Return(_)) {
                        drops_after_term_acquire
                            .entry(bid)
                            .or_default()
                            .push(name.clone());
                    }
                }
            }
        }

        // 5. Decide exact move / drop / spill strategy for every `FreshOwned` SSA value!
        //    CRITICAL (`DEF-134`): Build transitive `borrowed_children` AFTER Steps 4a & 4b so
        //    every `FreshOwned` owner accounts for ALL uses of any un-retained borrowed projection
        //    (`FieldLoad`, `LoadIndex`, `TupleLoad`, `EnumFieldLoad`, `Copy`, raw pointer borrow,
        //    or fused flat-POD view) derived from it — NEVER dropping the parent while a borrowed
        //    child is still live in the same block, in a terminator (e.g. `foo().field`), or in
        //    a successor block!
        let borrowed_children =
            super::rc_passes::build_borrowed_children_map(mfn, reachable, opt, &val_ownership);

        let single_trap_pred = super::opt_passes::compute_single_trap_preds(mfn, reachable);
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
                // If `v` has a single consuming sink reached strictly through a pure
                // single-predecessor trap-guard chain from `def_bb` (e.g. checked narrowing cast
                // splitting `self.back = push(self.back, target as Int32)`), every non-aborting
                // execution leaving `def_bb` executes `sink_site` exactly once -> move directly
                // with 0 `rc_inc` and 0 spill slot!
                let sinks = owning_sinks.get(&v).map(Vec::as_slice).unwrap_or(&[]);
                if child_uses.is_empty()
                    && eff_uses.len() == 1
                    && sinks.len() == 1
                    && let (sink_bb, sink_ii, sink_site) = sinks[0]
                    && eff_uses[0] == (sink_bb, sink_ii)
                    && sink_bb != def_bb
                    && (matches!(
                        sink_site,
                        ConsumeSite::Inst(_, _, _) | ConsumeSite::TermReturn(_)
                    ) || (matches!(sink_site, ConsumeSite::TermEdge(_, _, _))
                        && id_to_bb.get(&sink_bb).is_some_and(|&sbi| {
                            matches!(mfn.blocks[sbi].term, MirTerminator::Jump { .. })
                        })))
                    && super::opt_passes::single_trap_chain(&single_trap_pred, def_bb, sink_bb)
                        .is_some()
                {
                    move_sites.insert((sink_site, v));
                    continue;
                }
                // Cross-block FreshOwned SSA value (or borrowed child used cross-block): spill!
                let sname = format!("__mir_own_{}", v.0);
                spilled_owned_slots.insert(v, sname.clone());
                exit_drop_slots.push(sname);
                continue;
            }
            let sinks = owning_sinks.get(&v).map(Vec::as_slice).unwrap_or(&[]);
            let max_use_pos: Option<usize> = if eff_uses.iter().any(|&(_, ui)| ui.is_none()) {
                None // Used (directly or via borrowed child) in terminator
            } else {
                eff_uses.iter().filter_map(|&(_, ui)| ui).max()
            };
            // Can we transfer ownership directly to the LAST owning sink in `def_bb`?
            // Safe iff the last sink is at or after EVERY effective use of `v` in `def_bb`,
            // no borrowed child is used at or after `sink_ii`, and only one branch edge consumes `v`.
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
                    (None, None) => true,
                    (Some(si), Some(mu)) => si >= mu,
                    (None, Some(_)) => true,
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
                // Also ensure no TWO distinct owning sinks occur at the SAME instruction for the same `v`
                // (e.g. `Tuple(v, v)` -> only the second operand moves `v`, first operand `rc_inc`s!).
                if sink_is_last_use && !child_used_at_or_after_sink {
                    move_sites.insert((sink_site, v));
                    continue;
                }
            }
            // Otherwise: not moved into any sink -> drop cleanly right after last effective use in `def_bb`!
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

        // Deduplicate `exit_drop_slots` while preserving reverse-declaration order!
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
            stack_promoted_vals,
            drop_local_actions,
            delayed_slot_drops,
            drops_after_term_acquire,
            spilled_frontier_drops,
            retain_on_def,
        }
    }
}

/// True iff `target_bid` is reachable from `start_bid` via `>= 1` CFG edges WITHOUT ever entering
/// `forbidden_bid` (used to distinguish true forward liveness from loop-backedge re-definitions).
pub(super) fn can_reach_avoiding(
    start_bid: u32,
    target_bid: u32,
    forbidden_bid: u32,
    mfn: &MirFunction,
    id_to_bb: &BTreeMap<u32, usize>,
) -> bool {
    if target_bid == forbidden_bid {
        return false;
    }
    let Some(&start_idx) = id_to_bb.get(&start_bid) else {
        return false;
    };
    let mut visited: BTreeSet<u32> = BTreeSet::new();
    let mut stack: Vec<u32> = taut_mir::verify::terminator_edges(&mfn.blocks[start_idx].term)
        .into_iter()
        .map(|(t, _)| t.0)
        .filter(|&b| b != forbidden_bid)
        .collect();
    while let Some(cur) = stack.pop() {
        if cur == target_bid {
            return true;
        }
        if visited.insert(cur)
            && let Some(&cidx) = id_to_bb.get(&cur)
        {
            for (nxt, _) in taut_mir::verify::terminator_edges(&mfn.blocks[cidx].term) {
                if nxt.0 != forbidden_bid && !visited.contains(&nxt.0) {
                    stack.push(nxt.0);
                }
            }
        }
    }
    false
}
