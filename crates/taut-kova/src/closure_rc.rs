//! Perceus RC & Custom-Drop Lifecycle for Closures (`TAG_CLOSURE = 11` / custom tags)
//! and Mutable Capture Cells (`TAG_CELL = 24` / custom tags) (`DEF-175` P1-2).
//!
//! Ordinary `TautObj*` captures at slots `1..62` use `TautObj.rc_mask` directly (zero
//! registration overhead). Captures requiring Kova `@__kova_drop_*` helpers (`List[BoxedRec]`,
//! `Channel[Managed]`, boxed `Record`/`Tuple`/`Enum`, flat-shell records/enums) OR `TautObj*`
//! captures at slots `>= 63` allocate with a deterministic custom tag `>= 50_000` and register
//! a pure-KIR destructor `@__kova_drop_{clo,cell}_<id>(i64) -> (i64)` via `taut_rc_register_drop`,
//! so generic `taut_rc_dec` anywhere (including indirect calls, `List[fn(...)]`, `Cell`, and
//! `thread_spawn`) drops every captured element cleanly with `live=0`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use taut_mir::{MirFunction, MirInst, MirVal};

use super::drop_ir::{FLAT_SHELL_DROP_KEY, RecordDropGraph, canonical_tuple_drop_key};
use super::prep::KovaProgramMeta;
use super::rec_rc::RecRcPlan;
use super::record_cow::{emit_cow_rc_inc, emit_rec_rc_inc};
use super::types::{KirScalar, LayoutTables, coerce_reg, extract_generic_arg, reg_name};
use super::validate::{MvsCowInfo, is_cow_rc_ty};

const CUSTOM_TAUT_OBJ_TAG_BASE: i64 = 50_000;

/// Collect every `MirVal` (transitively back through `LoadLocal`/`StoreLocal`) captured into a
/// heap closure (`__make_closure`) or mutable capture cell (`__cell_new`/`__cell_set`).
/// Records flowing into closures/cells MUST NOT be stack-promoted (`agg_slots` with `hdr = -2`),
/// since `@kova_taut_rec_rc_inc` is a no-op on `-2` and escaping closures would stack-UAF!
pub(crate) fn compute_closure_or_cell_captured_vals(f: &MirFunction) -> BTreeSet<MirVal> {
    let mut vals: BTreeSet<MirVal> = BTreeSet::new();
    let mut locals: BTreeSet<String> = BTreeSet::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::Call { callee, args, .. } = inst {
                if callee == "__make_closure" && args.len() > 2 {
                    vals.extend(args[2..].iter().copied());
                } else if callee == "__cell_new" && !args.is_empty() {
                    vals.insert(args[0]);
                } else if callee == "__cell_set" && args.len() == 2 {
                    vals.insert(args[1]);
                }
            }
        }
    }
    if vals.is_empty() {
        return vals;
    }
    let mut changed = true;
    while changed {
        changed = false;
        for bb in &f.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::LoadLocal { dst, name, .. } if vals.contains(dst) => {
                        if locals.insert(name.clone()) {
                            changed = true;
                        }
                    }
                    MirInst::StoreLocal { name, val } if locals.contains(name) => {
                        if vals.insert(*val) {
                            changed = true;
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    vals
}

/// How a single captured closure slot or `Cell[T]` payload must be destroyed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum CapturedDropAction {
    /// Non-managed scalar / primitive / raw pointer.
    None,
    /// Self-contained `TautObj*` (`Text`, `Bytes`, `List[Scalar/Text/Bytes/FlatPod]`,
    /// `Closure`, `Cell`, etc.) destroyed via `taut_rc_dec` / `rc_mask`.
    StandardTautObj,
    /// Kova-managed container/aggregate requiring a generated 1-arg void `@__kova_drop_*` helper:
    /// `(needed_root_key, helper_fn_name, is_cow_taut_obj)`.
    CustomHelper(String, String, bool),
}

/// Deduplicated registry of module-level `@__kova_drop_{clo,cell}_<id>` destructors registered
/// with `taut_rc_register_drop(tag, fn_ptr, 0)`.
#[derive(Debug, Default)]
pub(crate) struct CustomTautObjDropRegistry {
    /// `(is_cell, [(field_slot, helper_fn_name)]) -> (custom_tag, destructor_sym)`
    entries: BTreeMap<(bool, Vec<(usize, String)>), (i64, String)>,
    ordered: Vec<(bool, Vec<(usize, String)>, i64, String)>,
}

impl CustomTautObjDropRegistry {
    pub(crate) fn register_cell(&mut self, helper_fn_name: String) -> (i64, String) {
        self.register_impl(true, vec![(0, helper_fn_name)])
    }

    pub(crate) fn register_closure(&mut self, slot_helpers: Vec<(usize, String)>) -> (i64, String) {
        self.register_impl(false, slot_helpers)
    }

    fn register_impl(
        &mut self,
        is_cell: bool,
        slot_helpers: Vec<(usize, String)>,
    ) -> (i64, String) {
        let key = (is_cell, slot_helpers);
        if let Some(existing) = self.entries.get(&key) {
            return existing.clone();
        }
        let id = self.ordered.len();
        let tag = CUSTOM_TAUT_OBJ_TAG_BASE + id as i64;
        let sym = if is_cell {
            format!("__kova_drop_cell_{}", id)
        } else {
            format!("__kova_drop_clo_{}", id)
        };
        self.ordered.push((key.0, key.1.clone(), tag, sym.clone()));
        self.entries.insert(key, (tag, sym.clone()));
        (tag, sym)
    }

    pub(crate) fn emit_definitions(
        &self,
        extern_decls: &mut BTreeMap<String, String>,
        out: &mut String,
    ) {
        for (_, slot_helpers, _, sym) in &self.ordered {
            let _ = writeln!(out, "\nfn @{}(i64) -> (i64) cc(c) {{", sym);
            out.push_str(
                "entry(i64 %raw):\n\
                 \x20   %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                 \x20   store %b, %raw, align 8\n\
                 \x20   %p = load.ptr<as0> %b, align 8\n",
            );
            for (di, (slot, helper)) in slot_helpers.iter().enumerate() {
                if helper == "kova_taut_rc_dec" {
                    extern_decls.insert(
                        "kova_taut_rc_dec".to_string(),
                        "extern fn @kova_taut_rc_dec(ptr<as0>) -> () cc(c)".to_string(),
                    );
                }
                let off_bytes = 40 + slot * 8;
                let _ = writeln!(
                    out,
                    "    %o_{di} = const.i64 {off_bytes}\n\
                     \x20   %fp_{di} = ptr_add.ptr<as0> %p, %o_{di}\n\
                     \x20   %fv_{di} = load.ptr<as0> %fp_{di}, align 8\n\
                     \x20   call.void @{helper}(%fv_{di})"
                );
            }
            out.push_str("    %z = const.i64 0\n    ret %z\n}\n");
        }
    }
}

/// Classify how a value of `(scalar, ty_name)` captured in a closure or stored in a `Cell[T]`
/// should be dropped.
#[allow(clippy::too_many_arguments)]
pub(crate) fn classify_captured_drop_action(
    ty_scalar: KirScalar,
    ty_name: Option<&str>,
    record_drop_graph: &RecordDropGraph,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
) -> CapturedDropAction {
    if !uses_taut_rt || ty_scalar != KirScalar::Ptr {
        return CapturedDropAction::None;
    }
    if is_cow_rc_ty(ty_name, flat_pod_enabled, meta) {
        if let Some(ek) = record_drop_graph.list_elem_rec_key(ty_name, flat_pod_enabled) {
            return CapturedDropAction::CustomHelper(
                RecordDropGraph::list_drop_root_key(&ek),
                RecordDropGraph::list_drop_helper_name(&ek),
                true,
            );
        }
        if let Some(ck) = record_drop_graph.chan_elem_drop_key(ty_name, flat_pod_enabled) {
            return CapturedDropAction::CustomHelper(
                RecordDropGraph::chan_drop_root_key(&ck),
                RecordDropGraph::chan_drop_helper_name(&ck),
                true,
            );
        }
        return CapturedDropAction::StandardTautObj;
    }
    if let Some(desc) = record_drop_graph.descriptor_for(ty_name) {
        return CapturedDropAction::CustomHelper(
            desc.canonical_name.clone(),
            desc.helper_name.clone(),
            false,
        );
    }
    if let Some(tkey) = ty_name.and_then(canonical_tuple_drop_key) {
        if let Some(desc) = record_drop_graph.descriptors.get(&tkey) {
            return CapturedDropAction::CustomHelper(tkey, desc.helper_name.clone(), false);
        }
        return CapturedDropAction::CustomHelper(
            FLAT_SHELL_DROP_KEY.to_string(),
            "__kova_drop_flat_shell".to_string(),
            false,
        );
    }
    if let Some(ekey) = record_drop_graph.enum_drop_key_for(ty_name)
        && let Some(edesc) = record_drop_graph.enum_descriptors.get(&ekey)
    {
        return CapturedDropAction::CustomHelper(ekey, edesc.helper_name.clone(), false);
    }
    if record_drop_graph.is_flat_shell_record(ty_name)
        || record_drop_graph.is_flat_shell_boxed_enum(ty_name)
    {
        return CapturedDropAction::CustomHelper(
            FLAT_SHELL_DROP_KEY.to_string(),
            "__kova_drop_flat_shell".to_string(),
            false,
        );
    }
    CapturedDropAction::None
}

/// Emit `__make_closure` with full Perceus RC + custom-drop support for `List[BoxedRec]`,
/// `Channel[Managed]`, boxed `Record`/`Tuple`/`Enum`, and `>= 63` captures.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_make_closure(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    extern_decls: &mut BTreeMap<String, String>,
    emitted_tys: &mut BTreeMap<MirVal, KirScalar>,
    needed_rec_drop_helpers: &mut BTreeSet<String>,
    custom_taut_drops: &mut CustomTautObjDropRegistry,
    record_drop_graph: &RecordDropGraph,
    rec_rc: &RecRcPlan,
    layouts: &LayoutTables,
    val_ty_names: &BTreeMap<MirVal, String>,
    val_live_local_copy: &BTreeSet<MirVal>,
    mvs_cow: &MvsCowInfo,
    unboxed_scalar_records: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
    dst: MirVal,
    kir_sym: &str,
    caps: &[MirVal],
) {
    let mut clo_rc_mask: u64 = 0;
    let mut custom_slot_helpers: Vec<(usize, String)> = Vec::new();
    for (ki, cap) in caps.iter().enumerate() {
        let slot = ki + 1;
        let cty = emitted_tys.get(cap).copied().unwrap_or(KirScalar::I64);
        let ctn = val_ty_names.get(cap).map(String::as_str);
        match classify_captured_drop_action(
            cty,
            ctn,
            record_drop_graph,
            flat_pod_enabled,
            meta,
            uses_taut_rt,
        ) {
            CapturedDropAction::None => {}
            CapturedDropAction::StandardTautObj => {
                if slot < 63 {
                    clo_rc_mask |= 1u64 << slot;
                } else {
                    custom_slot_helpers.push((slot, "kova_taut_rc_dec".to_string()));
                }
            }
            CapturedDropAction::CustomHelper(root_key, helper_name, _) => {
                needed_rec_drop_helpers.insert(root_key);
                custom_slot_helpers.push((slot, helper_name));
            }
        }
    }

    extern_decls.insert(
        "kova_taut_closure_set".to_string(),
        "extern fn @kova_taut_closure_set(ptr<as0>, i64, i64) -> () cc(c)".to_string(),
    );
    let nw = next_tmp("cnw");
    let clo = next_tmp("clo");
    let _ = writeln!(body_out, "    {} = const.i64 {}", nw, 1 + caps.len());
    if custom_slot_helpers.is_empty() {
        extern_decls.insert(
            "kova_taut_closure_alloc".to_string(),
            "extern fn @kova_taut_closure_alloc(i64) -> (ptr<as0>) cc(c)".to_string(),
        );
        let _ = writeln!(
            body_out,
            "    {} = call.ptr<as0> @kova_taut_closure_alloc({})",
            clo, nw
        );
    } else {
        let (ctag, drop_sym) = custom_taut_drops.register_closure(custom_slot_helpers);
        extern_decls.insert(
            "kova_taut_closure_alloc_tagged".to_string(),
            "extern fn @kova_taut_closure_alloc_tagged(i64, i64, i64) -> (ptr<as0>) cc(c)"
                .to_string(),
        );
        let tag_r = next_tmp("ctag");
        let dfp = next_tmp("cdfp");
        let _ = writeln!(body_out, "    {} = const.i64 {}", tag_r, ctag);
        let _ = writeln!(body_out, "    {} = sym_addr.ptr<as0> @{}", dfp, drop_sym);
        let dfp_i64 = coerce_reg(
            body_out,
            &mut |p| next_tmp(p),
            used_bcast,
            dfp,
            KirScalar::Ptr,
            KirScalar::I64,
        );
        let _ = writeln!(
            body_out,
            "    {} = call.ptr<as0> @kova_taut_closure_alloc_tagged({}, {}, {})",
            clo, tag_r, nw, dfp_i64
        );
    }

    let fp = next_tmp("cfp");
    let z0 = next_tmp("cz0");
    let _ = writeln!(body_out, "    {} = sym_addr.ptr<as0> @{}", fp, kir_sym);
    let fp_i64 = coerce_reg(
        body_out,
        &mut |p| next_tmp(p),
        used_bcast,
        fp,
        KirScalar::Ptr,
        KirScalar::I64,
    );
    let _ = writeln!(body_out, "    {} = const.i64 0", z0);
    let _ = writeln!(
        body_out,
        "    call.void @kova_taut_closure_set({}, {}, {})",
        clo, z0, fp_i64
    );

    for (ki, cap) in caps.iter().enumerate() {
        let ci_r = next_tmp("cidx");
        let cty = emitted_tys.get(cap).copied().unwrap_or(KirScalar::I64);
        let ctn = val_ty_names.get(cap).map(String::as_str);
        if uses_taut_rt
            && cty == KirScalar::Ptr
            && (val_live_local_copy.contains(cap) || mvs_cow.val_borrowed_extract.contains(cap))
        {
            emit_cow_rc_inc(
                body_out,
                extern_decls,
                &reg_name(*cap),
                ctn,
                flat_pod_enabled,
                meta,
            );
        }
        if cty == KirScalar::Ptr && !rec_rc.is_owned_move(cap) {
            emit_rec_rc_inc(
                body_out,
                extern_decls,
                &reg_name(*cap),
                ctn,
                layouts,
                unboxed_scalar_records,
                uses_taut_rt,
            );
        }
        let cv_i64 = coerce_reg(
            body_out,
            &mut |p| next_tmp(p),
            used_bcast,
            reg_name(*cap),
            cty,
            KirScalar::I64,
        );
        let _ = writeln!(body_out, "    {} = const.i64 {}", ci_r, ki + 1);
        let _ = writeln!(
            body_out,
            "    call.void @kova_taut_closure_set({}, {}, {})",
            clo, ci_r, cv_i64
        );
    }

    if clo_rc_mask != 0 {
        let moff = next_tmp("cmo");
        let mptr = next_tmp("cmp");
        let mval = next_tmp("cmv");
        let _ = writeln!(body_out, "    {} = const.i64 32", moff);
        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", mptr, clo, moff);
        let _ = writeln!(body_out, "    {} = const.i64 {}", mval, clo_rc_mask as i64);
        let _ = writeln!(body_out, "    store {}, {}, align 8", mptr, mval);
    }
    let _ = writeln!(body_out, "    {} = freeze.ptr<as0> {}", reg_name(dst), clo);
    emitted_tys.insert(dst, KirScalar::Ptr);
}

/// Emit `__cell_new` with full Perceus RC + custom-drop support for `Cell[List[BoxedRec]]`,
/// `Cell[Channel[Managed]]`, and `Cell[BoxedRec/Tuple/Enum]`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_cell_new(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    extern_decls: &mut BTreeMap<String, String>,
    emitted_tys: &mut BTreeMap<MirVal, KirScalar>,
    needed_rec_drop_helpers: &mut BTreeSet<String>,
    custom_taut_drops: &mut CustomTautObjDropRegistry,
    record_drop_graph: &RecordDropGraph,
    rec_rc: &RecRcPlan,
    layouts: &LayoutTables,
    val_ty_names: &BTreeMap<MirVal, String>,
    val_live_local_copy: &BTreeSet<MirVal>,
    mvs_cow: &MvsCowInfo,
    unboxed_scalar_records: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
    dst: MirVal,
    init_val: MirVal,
) {
    let vty = emitted_tys.get(&init_val).copied().unwrap_or(KirScalar::I64);
    let cell_inner_tn = val_ty_names
        .get(&dst)
        .and_then(|t| extract_generic_arg(t, "Cell", 0));
    let val_tn = val_ty_names.get(&init_val).map(String::as_str);
    let action_val = classify_captured_drop_action(
        vty,
        val_tn,
        record_drop_graph,
        flat_pod_enabled,
        meta,
        uses_taut_rt,
    );
    let action = match (&action_val, cell_inner_tn.as_deref()) {
        (CapturedDropAction::CustomHelper(..), _) => action_val,
        (_, Some(itn)) => {
            let act_inner = classify_captured_drop_action(
                vty,
                Some(itn),
                record_drop_graph,
                flat_pod_enabled,
                meta,
                uses_taut_rt,
            );
            if matches!(act_inner, CapturedDropAction::CustomHelper(..)) {
                act_inner
            } else {
                action_val
            }
        }
        _ => action_val,
    };
    let eff_tn = cell_inner_tn.as_deref().or(val_tn);

    if uses_taut_rt
        && vty == KirScalar::Ptr
        && (val_live_local_copy.contains(&init_val) || mvs_cow.val_borrowed_extract.contains(&init_val))
    {
        emit_cow_rc_inc(
            body_out,
            extern_decls,
            &reg_name(init_val),
            eff_tn,
            flat_pod_enabled,
            meta,
        );
    }
    if vty == KirScalar::Ptr && !rec_rc.is_owned_move(&init_val) {
        emit_rec_rc_inc(
            body_out,
            extern_decls,
            &reg_name(init_val),
            eff_tn,
            layouts,
            unboxed_scalar_records,
            uses_taut_rt,
        );
    }
    let stored = coerce_reg(
        body_out,
        &mut |p| next_tmp(p),
        used_bcast,
        reg_name(init_val),
        vty,
        KirScalar::I64,
    );
    let cell = next_tmp("cell");
    match action {
        CapturedDropAction::CustomHelper(root_key, helper_name, _) => {
            needed_rec_drop_helpers.insert(root_key);
            let (ctag, drop_sym) = custom_taut_drops.register_cell(helper_name);
            extern_decls.insert(
                "kova_taut_cell_alloc_tagged".to_string(),
                "extern fn @kova_taut_cell_alloc_tagged(i64, i64, i64) -> (ptr<as0>) cc(c)"
                    .to_string(),
            );
            let tag_r = next_tmp("ctag");
            let dfp = next_tmp("cdfp");
            let _ = writeln!(body_out, "    {} = const.i64 {}", tag_r, ctag);
            let _ = writeln!(body_out, "    {} = sym_addr.ptr<as0> @{}", dfp, drop_sym);
            let dfp_i64 = coerce_reg(
                body_out,
                &mut |p| next_tmp(p),
                used_bcast,
                dfp,
                KirScalar::Ptr,
                KirScalar::I64,
            );
            let _ = writeln!(
                body_out,
                "    {} = call.ptr<as0> @kova_taut_cell_alloc_tagged({}, {}, {})",
                cell, tag_r, dfp_i64, stored
            );
        }
        CapturedDropAction::StandardTautObj | CapturedDropAction::None => {
            extern_decls.insert(
                "kova_taut_cell_alloc".to_string(),
                "extern fn @kova_taut_cell_alloc(i64, i64) -> (ptr<as0>) cc(c)".to_string(),
            );
            let rc_f = next_tmp("crc");
            let is_std = matches!(action, CapturedDropAction::StandardTautObj);
            let _ = writeln!(body_out, "    {} = const.i64 {}", rc_f, if is_std { 1 } else { 0 });
            let _ = writeln!(
                body_out,
                "    {} = call.ptr<as0> @kova_taut_cell_alloc({}, {})",
                cell, rc_f, stored
            );
        }
    }
    let _ = writeln!(body_out, "    {} = freeze.ptr<as0> {}", reg_name(dst), cell);
    emitted_tys.insert(dst, KirScalar::Ptr);
}

/// Emit `__cell_set` with full Perceus RC + custom-drop old-value destruction.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_cell_set(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    extern_decls: &mut BTreeMap<String, String>,
    emitted_tys: &mut BTreeMap<MirVal, KirScalar>,
    needed_rec_drop_helpers: &mut BTreeSet<String>,
    record_drop_graph: &RecordDropGraph,
    rec_rc: &RecRcPlan,
    layouts: &LayoutTables,
    val_ty_names: &BTreeMap<MirVal, String>,
    val_live_local_copy: &BTreeSet<MirVal>,
    mvs_cow: &MvsCowInfo,
    unboxed_scalar_records: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
    dst: MirVal,
    cell_val: MirVal,
    new_val: MirVal,
) {
    let cp = coerce_reg(
        body_out,
        &mut |p| next_tmp(p),
        used_bcast,
        reg_name(cell_val),
        emitted_tys.get(&cell_val).copied().unwrap_or(KirScalar::Ptr),
        KirScalar::Ptr,
    );
    let vty = emitted_tys.get(&new_val).copied().unwrap_or(KirScalar::I64);
    let cell_inner_tn = val_ty_names
        .get(&cell_val)
        .and_then(|t| extract_generic_arg(t, "Cell", 0));
    let val_tn = val_ty_names.get(&new_val).map(String::as_str);
    let act_inner = cell_inner_tn.as_deref().map(|itn| {
        classify_captured_drop_action(
            vty,
            Some(itn),
            record_drop_graph,
            flat_pod_enabled,
            meta,
            uses_taut_rt,
        )
    });
    let action = match act_inner {
        Some(a @ CapturedDropAction::CustomHelper(..)) => a,
        _ => classify_captured_drop_action(
            vty,
            val_tn,
            record_drop_graph,
            flat_pod_enabled,
            meta,
            uses_taut_rt,
        ),
    };
    let eff_tn = cell_inner_tn.as_deref().or(val_tn);

    if uses_taut_rt
        && vty == KirScalar::Ptr
        && (val_live_local_copy.contains(&new_val) || mvs_cow.val_borrowed_extract.contains(&new_val))
    {
        emit_cow_rc_inc(
            body_out,
            extern_decls,
            &reg_name(new_val),
            eff_tn,
            flat_pod_enabled,
            meta,
        );
    }
    if vty == KirScalar::Ptr && !rec_rc.is_owned_move(&new_val) {
        emit_rec_rc_inc(
            body_out,
            extern_decls,
            &reg_name(new_val),
            eff_tn,
            layouts,
            unboxed_scalar_records,
            uses_taut_rt,
        );
    }
    let stored = coerce_reg(
        body_out,
        &mut |p| next_tmp(p),
        used_bcast,
        reg_name(new_val),
        vty,
        KirScalar::I64,
    );
    if let CapturedDropAction::CustomHelper(root_key, helper_name, _) = action {
        needed_rec_drop_helpers.insert(root_key);
        let c40 = next_tmp("c40");
        let fp = next_tmp("cfp");
        let oldp = next_tmp("cold");
        let _ = writeln!(body_out, "    {} = const.i64 40", c40);
        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", fp, cp, c40);
        let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", oldp, fp);
        let _ = writeln!(body_out, "    store {}, {}, align 8", fp, stored);
        let _ = writeln!(body_out, "    call.void @{}({})", helper_name, oldp);
    } else {
        extern_decls.insert(
            "kova_taut_cell_set_val".to_string(),
            "extern fn @kova_taut_cell_set_val(ptr<as0>, i64) -> () cc(c)".to_string(),
        );
        let _ = writeln!(
            body_out,
            "    call.void @kova_taut_cell_set_val({}, {})",
            cp, stored
        );
    }
    let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(dst));
    emitted_tys.insert(dst, KirScalar::I64);
}
