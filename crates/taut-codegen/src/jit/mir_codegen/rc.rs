//! Thin Cranelift JIT Adapter over Shared `taut_mir::rc_analysis::MirRcPlan`.
//!
//! Supplies Cranelift JIT (`taut-rt`) type/layout/ABI hooks (`JitRcHooks`) to the canonical
//! backend-agnostic Perceus RC, CoW RMW move-out, borrow-across-mutation, lexical `DropLocal`,
//! and frontier-drop passes in `taut-mir::rc_analysis`.

use super::super::*;
use super::compile::jit_c_struct_layout_of_ty;
use super::types::{MirFnTypeTable, MirValKind};
use std::collections::{BTreeMap, BTreeSet};
use taut_mir::rc_analysis::{
    MirRcConfig, MirRcHooks, RmwMoveOutPolicy, analyze_mir_rc_plan, find_rmw_move_out_loads,
};
use taut_mir::{MirFunction, MirInst, MirVal};

pub(super) use taut_mir::rc_analysis::{
    ConsumeSite, DropLocalAction, MirRcPlan, SlotOwnership, ValOwnership,
};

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
    if is_consuming_cow_builtin(callee) {
        return true;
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

struct JitRcHooks<'a> {
    fn_returns_rc: bool,
    types: &'a MirFnTypeTable,
    rmw_move_out_loads: &'a BTreeMap<MirVal, Vec<MirVal>>,
    alias_bases: &'a BTreeMap<String, TypeExpr>,
    records: &'a BTreeMap<String, RecordLayout>,
    enum_tags: &'a BTreeMap<String, i64>,
    unit_enum_data_ids: &'a BTreeMap<i64, DataId>,
    layout_engine: &'a LayoutEngine,
    fn_metas: &'a BTreeMap<String, FnMeta>,
    extern_fns: &'a BTreeMap<String, ExternFnDecl>,
}

impl MirRcHooks for JitRcHooks<'_> {
    fn fn_returns_rc(&self) -> bool {
        self.fn_returns_rc
    }
    fn is_slot_rc(&self, slot: &str) -> bool {
        self.types.is_slot_rc(slot)
    }
    fn is_slot_fixed_array(&self, slot: &str) -> bool {
        matches!(self.types.slot_kinds.get(slot), Some(MirValKind::FixedArray(_)))
    }
    fn is_val_rc(&self, v: MirVal) -> bool {
        self.types.is_val_rc(v)
    }
    fn is_val_fixed_array(&self, v: MirVal) -> bool {
        matches!(self.types.val_kinds.get(&v), Some(MirValKind::FixedArray(_)))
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
    fn is_immortal_unit_enum(&self, enum_name: &str, variant: &str) -> bool {
        self.unit_enum_data_ids
            .contains_key(&resolve_enum_tag_static(self.enum_tags, enum_name, variant))
    }
    fn is_rmw_move_out_load(&self, dst: MirVal) -> bool {
        self.rmw_move_out_loads.contains_key(&dst)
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
    fn is_fresh_index_load(&self, dst: MirVal, target: MirVal, index: MirVal) -> bool {
        let is_range_slice = match self.types.val_kinds.get(&index) {
            Some(MirValKind::Tuple { .. }) => true,
            Some(MirValKind::Record { name, .. }) if name == "Range" => true,
            _ => false,
        };
        is_range_slice
            || (matches!(
                self.types.val_kinds.get(&target),
                Some(MirValKind::FixedArray(_))
            ) && self.types.is_val_rc(dst))
    }
    fn call_returns_fresh_rc(&self, callee: &str, _args_len: usize, dst: MirVal) -> bool {
        call_returns_fresh_rc(
            callee,
            self.fn_metas,
            self.extern_fns,
            self.alias_bases,
            self.layout_engine,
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
    fn alloc_list_elem_is_rc(&self, list_dst: MirVal, elems: &[MirVal], elem_val: MirVal) -> bool {
        let is_fixed_arr = matches!(
            self.types.val_kinds.get(&list_dst),
            Some(MirValKind::FixedArray(_))
        );
        if is_fixed_arr {
            return false;
        }
        let list_elem_rc = matches!(
            self.types.val_kinds.get(&list_dst),
            Some(MirValKind::List {
                elem_is_rc: true,
                ..
            })
        );
        let any_elem_rc = list_elem_rc || elems.iter().any(|e| self.types.is_val_rc(*e));
        any_elem_rc && (self.types.is_val_rc(elem_val) || list_elem_rc)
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
    fn store_index_takes_owned_elem(&self, target_slot: &str, val: MirVal) -> bool {
        let is_fixed_or_bytes = matches!(
            self.types.slot_kinds.get(target_slot),
            Some(MirValKind::FixedArray(_) | MirValKind::Bytes)
        );
        !is_fixed_or_bytes
            && (matches!(
                self.types.slot_kinds.get(target_slot),
                Some(MirValKind::List {
                    elem_is_rc: true,
                    ..
                })
            ) || self.types.is_val_rc(val))
    }
    fn store_index_slot_allows_move_out(&self, target_slot: &str) -> bool {
        matches!(
            self.types.slot_kinds.get(target_slot),
            Some(MirValKind::List {
                elem_is_rc: true,
                ..
            })
        )
    }
    fn push_elem_is_rc(&self, list_val: MirVal, elem_val: MirVal) -> bool {
        matches!(
            self.types.val_kinds.get(&list_val),
            Some(MirValKind::List {
                elem_is_rc: true,
                ..
            })
        ) || self.types.is_val_rc(elem_val)
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn analyze_jit_rc_plan(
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
) -> MirRcPlan {
    let fn_returns_rc = f
        .ret_ty
        .as_ref()
        .is_some_and(|t| is_rc_type_expr(t, alias_bases, record_names, enum_names))
        || f.attrs.iter().any(|a| a.name == "__taut_async_ctor");

    let leaf_supported = |inst: &MirInst, _ancs: &[MirVal]| -> bool {
        match inst {
            MirInst::FieldLoad { dst, target, .. } => {
                types.is_val_rc(*dst)
                    && !matches!(
                        types.val_kinds.get(target),
                        Some(MirValKind::Record {
                            is_c_struct: true,
                            ..
                        })
                    )
            }
            MirInst::LoadIndex { dst, target, .. } => {
                types.is_val_rc(*dst)
                    && matches!(
                        types.val_kinds.get(target),
                        Some(MirValKind::List {
                            elem_is_rc: true,
                            ..
                        })
                    )
            }
            _ => false,
        }
    };
    let rmw_policy = RmwMoveOutPolicy {
        leaf_supported: &leaf_supported,
        is_consuming_first_arg: &is_consuming_first_arg_call,
        is_val_rc: &|v| types.is_val_rc(v),
        override_val_local_origin: None,
        precomputed_use_counts: None,
        dedup_pass_a_per_block: false,
        enable_pass_c: true,
        enable_single_trap_chains: false,
    };
    let rmw_move_out_loads = find_rmw_move_out_loads(mfn, reachable, &rmw_policy);

    let hooks = JitRcHooks {
        fn_returns_rc,
        types,
        rmw_move_out_loads: &rmw_move_out_loads,
        alias_bases,
        records,
        enum_tags,
        unit_enum_data_ids,
        layout_engine,
        fn_metas,
        extern_fns,
    };
    let config = MirRcConfig {
        enable_single_trap_chains: false,
        conservative_inout_call_clobber: false,
        enable_stack_promotion: false,
        is_sret_fn: false,
        stack_promotable_vars: None,
        params: f.params.iter().map(|p| (p.name.clone(), p.is_inout)).collect(),
        rmw_move_out_loads: BTreeMap::new(),
    };
    let mut plan = analyze_mir_rc_plan(mfn, reachable, &hooks, config);
    plan.rmw_move_out_loads = rmw_move_out_loads;
    plan
}
