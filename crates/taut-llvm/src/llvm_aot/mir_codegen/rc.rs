//! Thin LLVM AOT Adapter over Shared `taut_mir::rc_analysis::MirRcPlan`.
//!
//! Supplies LLVM-specific type/layout/ABI hooks (`LlvmRcHooks`) to the canonical
//! backend-agnostic Perceus RC, CoW move-out, borrow-across-mutation, lexical `DropLocal`,
//! and stack-promotion passes in `taut-mir::rc_analysis`.

use super::super::*;
use super::opt_passes::MirOptPlan;
use super::types::{ListFlatKind, MirFnTypeTable, MirValKind};
use std::collections::{BTreeMap, BTreeSet};
use taut_mir::rc_analysis::{MirRcConfig, MirRcHooks, analyze_mir_rc_plan};
use taut_mir::{MirFunction, MirVal};

pub(super) use taut_mir::rc_analysis::{
    ConsumeSite, DropLocalAction, MirRcPlan, SlotOwnership, ValOwnership,
};

/// True if `callee` consumes its `args[0]` by ownership in LLVM AOT (takes +1; either frees
/// internally or returns an owned +1 handle after in-place/COW mutation).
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

/// True if `callee` returns a freshly owned (+1) RC object in LLVM AOT.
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
            "bytes_push_u8" | "bytes_set_u8" | "bytes_write_text" | "bytes_resize"
        )
    {
        return true;
    }
    if callee == "task_spawn" {
        return false;
    }
    if let Some(kind) = taut_mir::rc_analysis::classify_common_builtin_rc_return(callee) {
        return match kind {
            taut_mir::rc_analysis::BuiltinRcReturn::FreshOwned => true,
            taut_mir::rc_analysis::BuiltinRcReturn::NonRc => false,
            taut_mir::rc_analysis::BuiltinRcReturn::FollowsValKindRc => {
                val_kind.is_some_and(MirValKind::is_rc)
            }
            taut_mir::rc_analysis::BuiltinRcReturn::CstructPtrRead => {
                matches!(val_kind, Some(MirValKind::Record { is_c_struct: true, .. }))
            }
        };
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

struct LlvmRcHooks<'a> {
    fn_returns_rc: bool,
    types: &'a MirFnTypeTable,
    opt: &'a MirOptPlan,
    alias_bases: &'a BTreeMap<String, TypeExpr>,
    records: &'a BTreeMap<String, LlvmRecordLayout>,
    fn_metas: &'a BTreeMap<String, LlvmFnMeta>,
    pure_scalar_fns: &'a BTreeSet<String>,
    extern_fns: &'a BTreeMap<String, ExternFnDecl>,
}

impl MirRcHooks for LlvmRcHooks<'_> {
    fn fn_returns_rc(&self) -> bool {
        self.fn_returns_rc
    }
    fn is_slot_rc(&self, slot: &str) -> bool {
        self.types.is_slot_rc(slot)
    }
    fn is_slot_fixed_array(&self, slot: &str) -> bool {
        matches!(self.types.slot_kinds.get(slot), Some(MirValKind::FixedArray(_)))
    }
    fn is_stack_promoted_local(&self, slot: &str) -> bool {
        self.opt.is_stack_promoted_local(slot)
    }
    fn is_val_rc(&self, v: MirVal) -> bool {
        self.types.is_val_rc(v)
    }
    fn is_val_fixed_array(&self, v: MirVal) -> bool {
        matches!(self.types.val_kinds.get(&v), Some(MirValKind::FixedArray(_)))
    }
    fn is_elided_heap_val(&self, v: MirVal) -> bool {
        self.opt.is_elided_heap_val(v)
    }
    fn is_mixed_discard_bp(&self, v: MirVal) -> bool {
        self.types.mixed_discard_bps.contains(&v)
    }
    fn load_local_name(&self, v: MirVal) -> Option<&str> {
        self.types.load_local_names.get(&v).map(String::as_str)
    }
    fn load_local_names(&self) -> &BTreeMap<MirVal, String> {
        &self.types.load_local_names
    }
    fn const_int_val(&self, v: MirVal) -> Option<i64> {
        self.types.const_ints.get(&v).copied()
    }
    fn is_extra_borrowed_load_index(&self, dst: MirVal) -> bool {
        self.opt.fused_pod_loads.contains_key(&dst)
    }
    fn is_const_rodata_list(&self, dst: MirVal, elems: &[MirVal]) -> bool {
        self.types.is_const_rodata_list(dst, elems)
    }
    fn is_rmw_move_out_load(&self, dst: MirVal) -> bool {
        self.opt.rmw_move_out_loads.contains_key(&dst)
    }
    fn is_fresh_field_load(&self, dst: MirVal, target: MirVal) -> bool {
        matches!(
            self.types.val_kinds.get(&target),
            Some(MirValKind::Record {
                is_c_struct: true,
                ..
            })
        ) && matches!(
            self.types.val_kinds.get(&dst),
            Some(MirValKind::Record {
                is_c_struct: true,
                ..
            })
        )
    }
    fn is_fresh_index_load(&self, dst: MirVal, target: MirVal, _index: MirVal) -> bool {
        matches!(
            self.types.val_kinds.get(&target),
            Some(MirValKind::List {
                flat: ListFlatKind::Pod { .. } | ListFlatKind::Simd { .. },
                ..
            })
        ) || (matches!(
            self.types.val_kinds.get(&target),
            Some(MirValKind::FixedArray(_))
        ) && self.types.is_val_rc(dst))
    }
    fn call_returns_fresh_rc(&self, callee: &str, args_len: usize, dst: MirVal) -> bool {
        call_returns_fresh_rc(
            callee,
            args_len,
            self.fn_metas,
            self.extern_fns,
            self.alias_bases,
            self.records,
            self.types.val_kinds.get(&dst),
        )
    }
    fn is_consuming_first_arg_call(&self, callee: &str) -> bool {
        is_consuming_first_arg_call(callee)
    }
    fn call_arg_is_slot_backed_inout(&self, callee: &str, arg_idx: usize) -> bool {
        self.fn_metas
            .get(callee)
            .and_then(|m| m.params_inout.get(arg_idx).copied())
            .unwrap_or(false)
    }
    fn alloc_record_field_is_rc(&self, record: &str, field: &str) -> bool {
        self.records.get(record).is_some_and(|lay| {
            lay.c_layout.is_none()
                && lay
                    .fields
                    .iter()
                    .find(|fl| fl.name == field)
                    .is_some_and(|fl| fl.is_rc)
        })
    }
    fn alloc_list_elem_is_rc(&self, list_dst: MirVal, _elems: &[MirVal], _elem_val: MirVal) -> bool {
        matches!(
            self.types.val_kinds.get(&list_dst),
            Some(MirValKind::List {
                flat: ListFlatKind::RcPtr,
                ..
            })
        )
    }
    fn is_elided_field_store(&self, dst: MirVal) -> bool {
        self.opt.cstruct_fstore_local.contains_key(&dst)
    }
    fn field_store_val_is_rc(&self, target: MirVal, field: &str) -> bool {
        match self.types.val_kinds.get(&target) {
            Some(MirValKind::Record {
                name,
                is_c_struct: false,
            }) => self
                .records
                .get(name)
                .and_then(|lay| lay.fields.iter().find(|fl| fl.name == field))
                .is_some_and(|fl| fl.is_rc),
            _ => false,
        }
    }
    fn store_index_takes_owned_elem(&self, target_slot: &str, _val: MirVal) -> bool {
        matches!(
            self.types.slot_kinds.get(target_slot),
            Some(MirValKind::List {
                flat: ListFlatKind::RcPtr,
                ..
            })
        )
    }
    fn store_index_slot_allows_move_out(&self, target_slot: &str) -> bool {
        self.store_index_takes_owned_elem(target_slot, MirVal(0))
    }
    fn push_elem_is_rc(&self, list_val: MirVal, elem_val: MirVal) -> bool {
        match self.types.val_kinds.get(&list_val) {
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
            _ => self.types.is_val_rc(elem_val),
        }
    }
    fn stack_promote_pod_record_ok(&self, record: &str) -> bool {
        self.records.get(record).is_some_and(|lay| {
            lay.c_layout.is_none() && lay.rc_mask == 0 && !lay.has_drop
        })
    }
    fn is_pure_scalar_fn(&self, callee: &str) -> bool {
        self.pure_scalar_fns.contains(callee)
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn analyze_llvm_rc_plan(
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
) -> MirRcPlan {
    let fn_returns_rc = f
        .ret_ty
        .as_ref()
        .is_some_and(|t| is_rc_type_expr(t, alias_bases, record_names, enum_names))
        || f.attrs.iter().any(|a| a.name == "__taut_async_ctor");
    let hooks = LlvmRcHooks {
        fn_returns_rc,
        types,
        opt,
        alias_bases,
        records,
        fn_metas,
        pure_scalar_fns,
        extern_fns,
    };
    let config = MirRcConfig {
        enable_single_trap_chains: true,
        conservative_inout_call_clobber: true,
        enable_stack_promotion: true,
        is_sret_fn,
        stack_promotable_vars,
        params: f.params.iter().map(|p| (p.name.clone(), p.is_inout)).collect(),
        rmw_move_out_loads: BTreeMap::new(),
    };
    analyze_mir_rc_plan(mfn, reachable, &hooks, config)
}
