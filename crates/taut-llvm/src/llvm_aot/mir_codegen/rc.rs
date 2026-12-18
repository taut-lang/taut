//! Thin LLVM AOT Adapter over Shared `taut_mir::rc_analysis::MirRcPlan`.
//!
//! Supplies LLVM-specific type/layout/ABI hooks (`LlvmRcHooks`) to the canonical
//! backend-agnostic Perceus RC, CoW move-out, borrow-across-mutation, lexical `DropLocal`,
//! and stack-promotion passes in `taut-mir::rc_analysis`.

use super::super::*;
use super::opt_passes::MirOptPlan;
use super::types::{ListFlatKind, MirFnTypeTable, MirValKind};
use std::collections::{BTreeMap, BTreeSet};
use taut_mir::rc_analysis::{CallRcAbi, MirRcConfig, MirRcHooks, analyze_mir_rc_plan};
use taut_mir::{MirFunction, MirVal};

pub(super) use taut_mir::rc_analysis::{
    ConsumeSite, DropLocalAction, MirRcPlan, SlotOwnership, ValOwnership,
};

/// True if `callee` consumes its `args[0]` by ownership in LLVM AOT (takes +1; either frees
/// internally or returns an owned +1 handle after in-place/COW mutation).
pub(super) fn is_consuming_first_arg_call(callee: &str) -> bool {
    taut_mir::rc_analysis::is_consuming_first_arg_call(callee, CallRcAbi::LLVM_AOT)
}

/// True if `callee` returns a freshly owned (+1) RC object in LLVM AOT.
pub(super) fn call_returns_fresh_rc(
    callee: &str,
    _args_len: usize,
    fn_metas: &BTreeMap<String, LlvmFnMeta>,
    extern_fns: &BTreeMap<String, ExternFnDecl>,
    alias_bases: &BTreeMap<String, TypeExpr>,
    records: &BTreeMap<String, LlvmRecordLayout>,
    val_kind: Option<&MirValKind>,
) -> bool {
    let fn_meta = fn_metas
        .get(callee)
        .map(|m| (m.is_defined_taut_fn, m.returns_rc));
    let extern_c_struct = extern_fns.get(callee).map(|ef| {
        ef.ret_ty
            .as_ref()
            .is_some_and(|rt| c_struct_layout_of_ty(rt, alias_bases, records).is_some())
    });
    let syscall_rc = CORE_SYSCALLS
        .iter()
        .find(|s| s.taut_name == callee)
        .map(|s| s.returns_rc);
    taut_mir::rc_analysis::call_returns_fresh_rc(
        callee,
        CallRcAbi::LLVM_AOT,
        fn_meta,
        extern_c_struct,
        syscall_rc,
        val_kind,
    )
}

struct LlvmRcHooks<'a> {
    fn_returns_rc: bool,
    types: &'a MirFnTypeTable,
    opt: &'a MirOptPlan,
    alias_bases: &'a BTreeMap<String, TypeExpr>,
    records: &'a BTreeMap<String, LlvmRecordLayout>,
    enum_tags: &'a BTreeMap<String, i64>,
    drop_tags: &'a BTreeSet<i64>,
    drop_enum_types: &'a BTreeSet<String>,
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
    fn is_immortal_unit_enum(&self, enum_name: &str, variant: &str) -> bool {
        let tag = self
            .enum_tags
            .get(&format!("{enum_name}.{variant}"))
            .or_else(|| self.enum_tags.get(variant))
            .copied();
        if let Some(t) = tag
            && self.drop_tags.contains(&t)
        {
            return false;
        }
        !taut_mir::rc_analysis::type_has_custom_drop(
            (!enum_name.is_empty()).then_some(enum_name),
            self.drop_enum_types,
        )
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
                flat: ListFlatKind::Pod { .. } | ListFlatKind::Simd(_),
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
                    | ListFlatKind::Simd(_)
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
    fn enum_val_has_custom_drop(&self, enum_val: MirVal) -> bool {
        taut_mir::rc_analysis::enum_val_has_custom_drop_in_kinds(
            self.types.val_kinds.get(&enum_val),
            self.drop_enum_types,
        )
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
    enum_tags: &BTreeMap<String, i64>,
    drop_tags: &BTreeSet<i64>,
    drop_enum_types: &BTreeSet<String>,
    fn_metas: &BTreeMap<String, LlvmFnMeta>,
    pure_scalar_fns: &BTreeSet<String>,
    extern_fns: &BTreeMap<String, ExternFnDecl>,
    stack_promotable_vars: Option<&BTreeSet<String>>,
    is_sret_fn: bool,
) -> Result<MirRcPlan, String> {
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
        enum_tags,
        drop_tags,
        drop_enum_types,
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
    analyze_mir_rc_plan(mfn, reachable, &hooks, config).map_err(|errs| {
        let msgs: Vec<String> = errs
            .iter()
            .map(|e| format!("bb{}: {}", e.block.0, e.message))
            .collect();
        format!(
            "MIR Perceus RC plan verification failed in `{}`: {}",
            mfn.name,
            msgs.join("; ")
        )
    })
}
