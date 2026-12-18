//! Shared Backend-Agnostic Perceus RC, CoW Move-Out, Borrow-Across-Mutation,
//! Lexical `DropLocal`, and CFG Analysis Engine (`taut-mir::rc_analysis`).
//!
//! Single canonical source of truth consumed by:
//! - `taut-llvm` (LLVM AOT MIR codegen)
//! - `taut-codegen` (Cranelift JIT MIR codegen)
//! - `taut-kova` (Kova KIR RMW move-out, Cooper–Harvey–Kennedy dominators, CFG utilities)
//! - `taut-mir::verify` (structural MIR verifier + `verify_mir_rc_plan` invariant checker)

pub mod borrow_passes;
pub mod cfg;
pub mod plan_builder;
pub mod move_and_drop;
pub mod plan_verify;
pub mod rmw_move_out;
pub mod rmw_pass_c;
pub mod stack_promote;

pub use borrow_passes::{
    DropLocalAuditResult, audit_drop_locals, borrowed_projection_source,
    build_borrowed_children_map, collect_effective_uses, promote_borrows_live_across_slot_mutation,
};
pub use cfg::{
    block_always_traps, can_reach_avoiding, can_reach_avoiding_by_succs, compute_can_reach,
    compute_dom_region_by_succs, compute_exact_dominators, compute_exact_dominators_indexed,
    compute_reachable_bfs_and_preds, compute_reachable_block_ids,
    compute_reachable_block_ids_trap_pruned, compute_reachable_rpo, compute_single_trap_preds,
    compute_strictly_dominated_by_succs, compute_val_use_counts,
    compute_val_use_counts_in_blocks, is_loop_header_by_succs, single_trap_chain,
    visit_inst_uses, visit_term_uses,
};
pub use move_and_drop::{
    FreshOwnedSchedule, compute_slot_move_outs_and_frontier_drops,
    schedule_fresh_owned_moves_and_drops,
};
pub use plan_builder::analyze_mir_rc_plan;
pub use plan_verify::verify_mir_rc_plan;
pub use rmw_move_out::{RmwMoveOutPolicy, find_rmw_move_out_loads};
pub use rmw_pass_c::compute_local_alias_vals;
pub use stack_promote::compute_stack_promoted_and_immortal_slots;

use crate::type_analysis::MirValKind;
use crate::MirVal;
use std::collections::{BTreeMap, BTreeSet};

/// Builtins that consume their `args[0]` COW container handle and return a freshly owned (`+1`) handle.
pub fn is_consuming_cow_builtin(name: &str) -> bool {
    matches!(
        name,
        "bytes_set" | "bytes_push" | "bytes_write_u16_le" | "bytes_write_u16_be"
        | "bytes_write_u32_le" | "bytes_write_u32_be" | "bytes_write_u64_le" | "bytes_write_u64_be"
        | "bytes_push_u16_le" | "bytes_push_u16_be" | "bytes_push_u32_le" | "bytes_push_u32_be"
        | "bytes_push_u64_le" | "bytes_push_u64_be" | "bytes_copy_range" | "bytes_append"
        | "bytes_push_text" | "bytes_append_range" | "bytes_clear" | "list_clear" | "list_extend"
        | "simd_u8x16_set_lane"
    )
}

/// Builtins that consume their `args[0]` COW container (`List`/`Bytes`) handle and return a
/// freshly owned (`+1`) handle (shared across LLVM AOT, Cranelift JIT, and Kova KIR).
pub fn is_consuming_cow_container_call(callee: &str) -> bool {
    is_consuming_cow_builtin(callee)
        || matches!(callee, "push" | "list_push" | "list_pop_shrink")
}

/// Canonical fail-closed custom-`Drop` type predicate shared across LLVM AOT, Cranelift JIT,
/// and Kova KIR. Returns `false` when `drop_types` is empty; fails closed (`true`) when
/// `ty_name` is `None` while `drop_types` is non-empty.
#[inline]
pub fn type_has_custom_drop(ty_name: Option<&str>, drop_types: &BTreeSet<String>) -> bool {
    if drop_types.is_empty() {
        return false;
    }
    let Some(tn) = ty_name else {
        return true;
    };
    taut_syntax::type_name_matches_drop_set(tn, drop_types)
}

/// Canonical fail-closed custom-`Drop` enum value predicate over `MirValKind` shared across
/// LLVM AOT and Cranelift JIT `MirRcHooks::enum_val_has_custom_drop`.
#[inline]
pub fn enum_val_has_custom_drop_in_kinds(
    val_kind: Option<&MirValKind>,
    drop_enum_types: &BTreeSet<String>,
) -> bool {
    if drop_enum_types.is_empty() {
        return false;
    }
    match val_kind {
        Some(MirValKind::Enum { name }) => {
            taut_syntax::type_name_matches_drop_set(name, drop_enum_types)
        }
        // Fail closed if enum concrete type is unresolved while any enum Drop exists.
        _ => true,
    }
}

/// Target ABI nuances for RC call ownership queries shared between LLVM AOT, Cranelift JIT, and Kova.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CallRcAbi {
    pub bytes_mut_consumes_and_returns_rc: bool,
    pub task_spawn_consumes_arg0: bool,
    pub simd_returns_rc_when_simd_val: bool,
}

impl CallRcAbi {
    pub const LLVM_AOT: Self = Self {
        bytes_mut_consumes_and_returns_rc: true,
        task_spawn_consumes_arg0: true,
        simd_returns_rc_when_simd_val: true,
    };
    pub const CRANELIFT_JIT: Self = Self {
        bytes_mut_consumes_and_returns_rc: false,
        task_spawn_consumes_arg0: false,
        simd_returns_rc_when_simd_val: false,
    };
    pub const KOVA: Self = Self {
        bytes_mut_consumes_and_returns_rc: false,
        task_spawn_consumes_arg0: false,
        simd_returns_rc_when_simd_val: false,
    };
}

/// True if `callee` consumes its `args[0]` by ownership (`+1`) under `abi`.
pub fn is_consuming_first_arg_call(callee: &str, abi: CallRcAbi) -> bool {
    is_consuming_cow_container_call(callee)
        || matches!(callee, "block_on" | "async_task")
        || (abi.bytes_mut_consumes_and_returns_rc
            && matches!(callee, "bytes_push_u8" | "bytes_set_u8" | "bytes_write_text" | "bytes_resize"))
        || (abi.task_spawn_consumes_arg0 && callee == "task_spawn")
}

/// True if `callee` returns a freshly owned (`+1`) RC object under `abi`.
pub fn call_returns_fresh_rc(
    callee: &str,
    abi: CallRcAbi,
    fn_meta: Option<(bool, bool)>,
    extern_returns_c_struct: Option<bool>,
    syscall_returns_rc: Option<bool>,
    val_kind: Option<&MirValKind>,
) -> bool {
    if matches!(val_kind, Some(MirValKind::FixedArray(_))) {
        return false;
    }
    // DEF-148: A defined Taut fn always determines RC ownership from its verified return type.
    if let Some((true, returns_rc)) = fn_meta {
        return returns_rc;
    }
    if is_consuming_cow_builtin(callee)
        || (abi.bytes_mut_consumes_and_returns_rc
            && matches!(callee, "bytes_push_u8" | "bytes_set_u8" | "bytes_write_text" | "bytes_resize"))
    {
        return true;
    }
    if abi.task_spawn_consumes_arg0 && callee == "task_spawn" {
        return false;
    }
    if let Some(kind) = classify_common_builtin_rc_return(callee) {
        return match kind {
            BuiltinRcReturn::FreshOwned => true,
            BuiltinRcReturn::NonRc => false,
            BuiltinRcReturn::FollowsValKindRc => val_kind.is_some_and(MirValKind::is_rc),
            BuiltinRcReturn::CstructPtrRead => {
                matches!(val_kind, Some(MirValKind::Record { is_c_struct: true, .. }))
            }
        };
    }
    if abi.simd_returns_rc_when_simd_val && callee.starts_with("simd_") {
        return matches!(val_kind, Some(MirValKind::Simd(_)));
    }
    fn_meta
        .map(|(_, rc)| rc)
        .or(extern_returns_c_struct)
        .or(syscall_returns_rc)
        .unwrap_or_else(|| val_kind.is_some_and(MirValKind::is_rc))
}

/// Ownership classification for well-known compiler/stdlib builtin call returns.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BuiltinRcReturn {
    /// Returns a freshly owned (`+1`) RC object.
    FreshOwned,
    /// Returns a non-RC scalar or raw pointer (never owned).
    NonRc,
    /// Returns a freshly owned (`+1`) RC object iff the call's inferred value kind is RC.
    FollowsValKindRc,
    /// Returns a freshly allocated heap C-struct copy iff reading a `@ffi.repr(C)` struct.
    CstructPtrRead,
}

/// Classifies the canonical Perceus RC return ownership of well-known Taut runtime/MIR builtins
/// shared across LLVM AOT and Cranelift JIT (after checking `is_defined_taut_fn` & target overrides).
pub fn classify_common_builtin_rc_return(callee: &str) -> Option<BuiltinRcReturn> {
    if matches!(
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
    ) {
        return Some(BuiltinRcReturn::FreshOwned);
    }
    if callee == "rc_freeze_immortal" {
        return Some(BuiltinRcReturn::NonRc);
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
        return Some(BuiltinRcReturn::NonRc);
    }
    if matches!(
        callee,
        "__call_closure" | "<indirect>" | "mutex_get" | "__cell_get" | "block_on" | "future_result"
    ) {
        return Some(BuiltinRcReturn::FollowsValKindRc);
    }
    if matches!(callee, "ptr_read" | "volatile_read") {
        return Some(BuiltinRcReturn::CstructPtrRead);
    }
    None
}

/// Ownership discipline for a local / parameter / frame variable slot in `MirRcPlan`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SlotOwnership {
    Scalar,
    StackArray,
    /// Borrowed non-`inout` RC parameter (never mutated -> zero `rc_inc`, zero `rc_dec`).
    BorrowedParamRc,
    /// Owned RC local slot (zero-initialized on entry, or `rc_inc`'d from param if mutated param).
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
    pub fn is_owned_rc_cell(self) -> bool {
        matches!(
            self,
            SlotOwnership::OwnedRc { .. }
                | SlotOwnership::InoutParam { is_rc: true }
                | SlotOwnership::AsyncFrameVar { is_rc: true }
        )
    }

    #[inline]
    pub fn drops_on_scope_exit(self) -> bool {
        matches!(self, SlotOwnership::OwnedRc { .. })
    }
}

/// Ownership classification of an SSA `MirVal`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ValOwnership {
    NonRc,
    /// Immortal static singleton or stack-pinned POD (`rc < 0`, e.g. `ConstText`, unit enum, `None`).
    Immortal,
    /// SSA value holding a live `+1` reference that must be moved into ONE sink, spilled, or dropped.
    FreshOwned,
    /// SSA value borrowing a `+0` reference from a live slot/container (must `rc_inc` to store/return).
    Borrowed,
}

/// Identifies a specific instruction or terminator operand site where ownership transfers.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ConsumeSite {
    Inst(u32, usize, u8),
    TermEdge(u32, u8, usize),
    TermReturn(u32),
}

/// Override action for a `MirInst::DropLocal` site when a borrowed value derived from that slot
/// remains live after the `DropLocal`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DropLocalAction {
    /// Ownership transferred directly to a same-block `LoadLocal` SSA value (zero slot only).
    ZeroOnlyTransfer(MirVal),
    /// Deferred to `delayed_slot_drops`, `drops_after_term_acquire`, or `exit_drop_slots`.
    Skip,
}

/// Complete canonical Perceus RC ownership, consuming move-out, and lexical drop plan for one
/// `MirFunction`, consumed directly by both LLVM AOT and Cranelift JIT.
#[derive(Debug, Default, Clone)]
pub struct MirRcPlan {
    pub slot_ownership: BTreeMap<String, SlotOwnership>,
    pub val_ownership: BTreeMap<MirVal, ValOwnership>,
    /// Cross-block `FreshOwned` SSA values -> synthetic owned slot `__mir_own_<v>`.
    pub spilled_owned_slots: BTreeMap<MirVal, String>,
    /// Exact `(site, val)` where a `FreshOwned` SSA value transfers its `+1` ownership by MOVE.
    pub move_sites: BTreeSet<(ConsumeSite, MirVal)>,
    /// Exact `(bb_id, inst_idx)` -> `FreshOwned` SSA values dropped immediately AFTER `inst_idx`.
    pub drops_after_inst: BTreeMap<(u32, usize), Vec<MirVal>>,
    /// Exact `bb_id` -> `FreshOwned` SSA values dropped right before block terminator.
    pub drops_before_term: BTreeMap<u32, Vec<MirVal>>,
    /// Zero-COW consuming move-out of an owned RC slot right at `ConsumeSite` (zeros `%slot`).
    pub slot_move_outs: BTreeMap<(ConsumeSite, MirVal), String>,
    /// Owned RC slots released on function `Return` in reverse declaration order.
    pub exit_drop_slots: Vec<String>,
    /// Non-escaping scalar-only tuples/enums/POD records eligible for stack-pinned `rc = -2`.
    pub stack_promoted_vals: BTreeSet<MirVal>,
    /// Overrides for `MirInst::DropLocal` at `(bb_id, inst_idx)` when borrows remain live.
    pub drop_local_actions: BTreeMap<(u32, usize), DropLocalAction>,
    /// Deferred `DropLocal` slot names released immediately AFTER `(bb_id, inst_idx)`.
    pub delayed_slot_drops: BTreeMap<(u32, usize), Vec<String>>,
    /// Deferred `DropLocal` slot names released on `Jump`/`Branch` edges AFTER acquiring edge args.
    pub drops_after_term_acquire: BTreeMap<u32, Vec<String>>,
    /// First-dead frontier drops for cross-block spilled `__mir_own_*` slots.
    pub spilled_frontier_drops: BTreeMap<u32, Vec<String>>,
    /// Zero-CoW nested `inout`/RMW move-out loads (`dst -> ordered ancestor handles`).
    pub rmw_move_out_loads: BTreeMap<MirVal, Vec<MirVal>>,
    /// Zero-CoW moving `TupleLoad` `dst`s unpacking a dying `FreshOwned` tuple via
    /// `taut_rc_take_slot(target, index, 1)` (zeroing moved slots so the tuple drop skips them
    /// while dropping any unmoved `_` slots immediately, and falling back to `rc_inc` if shared).
    pub moving_tuple_loads: BTreeSet<MirVal>,
    /// Zero-CoW moving `EnumFieldLoad` `dst`s unpacking a non-escaping dying `FreshOwned` or
    /// dead-local enum scrutinee via `taut_rc_take_slot(target, index, 1)` (zeroing the moved
    /// payload slot when `RC == 1` so unextracted sibling fields still drop cleanly while
    /// preserving `RC == 1` on the extracted payload, and falling back to `rc_inc` if shared).
    pub moving_enum_loads: BTreeSet<MirVal>,
    /// Enum scrutinee `MirVal`s whose type has a custom user `impl Drop` destructor (or could not
    /// be proven drop-free when the program defines enum `Drop` impls); audited by Invariant 9.
    pub custom_drop_enum_vals: BTreeSet<MirVal>,
    /// `Borrowed` SSA values live across a mutation of their owning slot (retained at def -> `FreshOwned`).
    pub retain_on_def: BTreeSet<MirVal>,
    /// `LoadLocal` SSA values whose `+1` ownership transfers at a later `DropLocal` (`ZeroOnlyTransfer`).
    pub zero_only_transfer_vals: BTreeSet<MirVal>,
}

/// Configuration knobs selecting optional optimizations & target ABI nuances for `analyze_mir_rc_plan`.
#[derive(Debug, Clone, Default)]
pub struct MirRcConfig<'a> {
    /// Allow direct cross-block moves & slot move-outs across 1..=8-hop pure trap-guard chains
    /// (`true` for LLVM AOT; `false` for JIT whose unspilled temp trap cleanup is block-scoped).
    pub enable_single_trap_chains: bool,
    /// Conservatively treat intervening `Call`/`MethodCall` as clobbering `InoutParam`/`AsyncFrameVar`
    /// slots during `slot_move_outs` analysis (`true` for LLVM AOT).
    pub conservative_inout_call_clobber: bool,
    /// Enable stack-pinned POD promotion & immortal-only slot downgrade (`true` for LLVM AOT).
    pub enable_stack_promotion: bool,
    /// True when the function returns via caller-supplied `sret` pointer (allows stack promotion of
    /// returned POD structs).
    pub is_sret_fn: bool,
    /// Optional verifier-proved loop-safe stack-promotable local names.
    pub stack_promotable_vars: Option<&'a BTreeSet<String>>,
    /// Declared function parameters `(name, is_inout)` in parameter order.
    pub params: Vec<(String, bool)>,
    /// Optional precomputed `rmw_move_out_loads` attached to the returned `MirRcPlan`.
    pub rmw_move_out_loads: BTreeMap<MirVal, Vec<MirVal>>,
}

/// Backend-supplied type/layout/ABI queries consumed by `analyze_mir_rc_plan`.
pub trait MirRcHooks {
    fn fn_returns_rc(&self) -> bool;
    fn is_slot_rc(&self, slot: &str) -> bool;
    fn is_slot_fixed_array(&self, slot: &str) -> bool;
    fn is_stack_promoted_local(&self, _slot: &str) -> bool {
        false
    }
    fn is_val_rc(&self, v: MirVal) -> bool;
    fn is_val_fixed_array(&self, v: MirVal) -> bool;
    fn is_elided_heap_val(&self, _v: MirVal) -> bool {
        false
    }
    fn is_mixed_discard_bp(&self, v: MirVal) -> bool;
    fn load_local_name(&self, v: MirVal) -> Option<&str>;
    fn load_local_names(&self) -> &BTreeMap<MirVal, String>;
    fn const_int_val(&self, v: MirVal) -> Option<i64>;
    fn is_extra_borrowed_load_index(&self, _dst: MirVal) -> bool {
        false
    }
    fn is_immortal_unit_enum(&self, _enum_name: &str, _variant: &str) -> bool {
        true
    }
    fn is_const_rodata_list(&self, _dst: MirVal, _elems: &[MirVal]) -> bool {
        false
    }
    fn is_rmw_move_out_load(&self, dst: MirVal) -> bool;
    fn is_fresh_field_load(&self, dst: MirVal, target: MirVal) -> bool;
    fn is_fresh_index_load(&self, dst: MirVal, target: MirVal, index: MirVal) -> bool;
    fn call_returns_fresh_rc(&self, callee: &str, args_len: usize, dst: MirVal) -> bool;
    fn is_consuming_first_arg_call(&self, callee: &str) -> bool;
    fn call_arg_is_slot_backed_inout(&self, callee: &str, arg_idx: usize) -> bool;
    fn alloc_record_field_is_rc(&self, record: &str, field: &str) -> bool;
    fn alloc_list_elem_is_rc(&self, list_dst: MirVal, elems: &[MirVal], elem_val: MirVal) -> bool;
    fn is_elided_field_store(&self, _dst: MirVal) -> bool {
        false
    }
    fn field_store_val_is_rc(&self, target: MirVal, field: &str) -> bool;
    fn store_index_takes_owned_elem(&self, target_slot: &str, val: MirVal) -> bool;
    fn store_index_slot_allows_move_out(&self, target_slot: &str) -> bool;
    fn push_elem_is_rc(&self, list_val: MirVal, elem_val: MirVal) -> bool;
    fn stack_promote_pod_record_ok(&self, _record: &str) -> bool {
        false
    }
    fn is_pure_scalar_fn(&self, _callee: &str) -> bool {
        false
    }
    /// True if `enum_val` may have a custom user `impl Drop` destructor (fail-closed when its
    /// enum type is unknown and the program defines any enum `Drop` impl). Moving-match payload
    /// slot-zeroing MUST NEVER zero payload slots of such enums because `Drop::drop(self)` runs
    /// before the shell is freed and legitimately reads `self`'s payload fields.
    fn enum_val_has_custom_drop(&self, _enum_val: MirVal) -> bool {
        false
    }
}

#[cfg(test)]
mod tests;
