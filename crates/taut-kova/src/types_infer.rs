//! Nominal & Scalar Type Inference for Kova KIR Lowering (`infer_func_types`).
//! Split from `types.rs` (`H15`) for clean modularity.
//!
//! Consumes authoritative MIR explicit types (`f.val_types`, `f.val_type_names`,
//! `f.local_types`, `f.local_type_names` populated from `VerifiedHir`) plus the
//! single-source `CORE_SYSCALLS` and `taut_syntax::BUILTIN_DECLS` registries,
//! performing only Kova-specific fixpoint propagation (closures, cells, `Float32`,
//! narrow pointer element types, and CFG block-parameter edges).

use std::collections::BTreeMap;
use taut_mir::{BasicBlock, BlockId, MirFunction, MirInst, MirTerminator, MirType, MirVal};

use super::prep::KovaProgramMeta;
use super::types::*;
use super::val_map::MirValMap;

#[inline]
fn scalar_ty_label(s: KirScalar) -> &'static str {
    match s {
        KirScalar::F64 => "Float",
        KirScalar::I1 => "Bool",
        KirScalar::Ptr => "Any",
        KirScalar::I64 => "Int",
    }
}

/// True iff `tn` has an unambiguous Kova `KirScalar` determined directly by `layouts.scalar_for_type_name`
/// (excluding raw `Ptr`/`MutPtr`/`Future`/`Any` whose KIR representation depends on the producing intrinsic).
fn is_unambiguous_kir_scalar_ty_name(tn: &str) -> bool {
    let base = strip_type_generics(tn);
    !base.is_empty()
        && !matches!(base.as_str(), "Any" | "Unknown" | "Ptr" | "MutPtr" | "Future" | "CStr")
}

#[inline]
fn finish_projected_load(
    dst: MirVal,
    ty: MirType,
    inferred_tn: Option<String>,
    layouts: &LayoutTables,
    val_tys: &mut MirValMap<KirScalar>,
    val_ty_names: &mut MirValMap<String>,
) {
    if let Some(ftn) = inferred_tn
        && !ftn.is_empty()
    {
        merge_ty_name(val_ty_names, dst, &ftn);
        if ty == MirType::Any && is_unambiguous_kir_scalar_ty_name(&ftn) {
            val_tys.entry(dst).or_insert(layouts.scalar_for_type_name(&ftn));
        }
    }
    if ty != MirType::Any {
        val_tys.insert(dst, mir_ty_to_kir_scalar(ty));
    }
}

/// Propagates `KirScalar` and nominal type names bidirectionally along one CFG edge.
fn propagate_edge_args(
    blk_by_id: &[Option<&BasicBlock>],
    target: BlockId,
    args: &[MirVal],
    val_tys: &mut MirValMap<KirScalar>,
    val_ty_names: &mut MirValMap<String>,
) {
    let Some(tbb) = blk_by_id.get(target.0 as usize).copied().flatten() else {
        return;
    };
    for (a, p) in args.iter().zip(tbb.params.iter()) {
        if let Some(&at) = val_tys.get(a) {
            val_tys.entry(p.val).or_insert(at);
        } else if let Some(&pt) = val_tys.get(&p.val) {
            val_tys.entry(*a).or_insert(pt);
        }
        if let Some(tn) = val_ty_names.get(a).cloned() {
            merge_ty_name(val_ty_names, p.val, &tn);
        }
        if let Some(tn) = val_ty_names.get(&p.val).cloned() {
            merge_ty_name(val_ty_names, *a, &tn);
        }
    }
}

/// Propagates nominal container/closure/cell/pointer element types for `MirInst::Call`.
fn propagate_call_nominal_types(
    dst: MirVal,
    callee: &str,
    args: &[MirVal],
    sigs: &BTreeMap<String, FnSig>,
    layouts: &LayoutTables,
    const_texts: &MirValMap<String>,
    val_tys: &mut MirValMap<KirScalar>,
    val_ty_names: &mut MirValMap<String>,
) {
    match callee {
        "push" | "__tn_bi_List_push" if args.len() == 2 => {
            if let Some(ltn) = val_ty_names.get(&args[0]).cloned() {
                merge_ty_name(val_ty_names, dst, &ltn);
            }
            if let Some(etn) = val_ty_names.get(&args[1]).filter(|t| ty_specificity(t) >= 2).cloned() {
                let lt = format!("List[{}]", etn);
                merge_ty_name(val_ty_names, args[0], &lt);
                merge_ty_name(val_ty_names, dst, &lt);
            } else if !val_ty_names.get(&args[0]).is_some_and(|t| is_known_byte_seq_ty_name(Some(t)))
                && let Some(&et) = val_tys.get(&args[1])
            {
                let lt = format!("List[{}]", scalar_ty_label(et));
                merge_ty_name(val_ty_names, args[0], &lt);
                merge_ty_name(val_ty_names, dst, &lt);
            }
        }
        "list_filled" | "List.filled" if args.len() == 2 => {
            let elem = val_ty_names
                .get(&args[1])
                .cloned()
                .unwrap_or_else(|| val_tys.get(&args[1]).copied().map(scalar_ty_label).unwrap_or("Int").to_string());
            merge_ty_name(val_ty_names, dst, &format!("List[{}]", elem));
        }
        "list_pop_shrink" | "__mir_slice" | "__ptr_add" | "ptr_add" if !args.is_empty() => {
            if let Some(tn) = val_ty_names.get(&args[0]).cloned() {
                merge_ty_name(val_ty_names, dst, &tn);
            }
        }
        "mutex_get" if !args.is_empty() => {
            if let Some(inner) = val_ty_names.get(&args[0]).and_then(|tn| extract_generic_arg(tn, "Mutex", 0)) {
                merge_ty_name(val_ty_names, dst, &inner);
            }
        }
        "__make_closure" if !args.is_empty() => {
            if let Some(csym) = const_texts.get(&args[0]) {
                merge_ty_name(val_ty_names, dst, &format!("Closure[{}]", csym));
            }
        }
        "__call_closure" if !args.is_empty() => {
            if let Some(tn) = val_ty_names.get(&args[0]).cloned() {
                if let Some(csym) = extract_generic_arg(&tn, "Closure", 0)
                    && let Some(sig) = sigs.get(&csym)
                {
                    if let KirRet::Scalar(rs) = sig.ret {
                        val_tys.insert(dst, rs);
                    }
                    if !sig.ret_ty_name.is_empty() {
                        merge_ty_name(val_ty_names, dst, &sig.ret_ty_name);
                    } else if sig.ret == KirRet::Void {
                        merge_ty_name(val_ty_names, dst, "Unit");
                    }
                } else if let Some((_, ret_tn)) = extract_fn_sig_ty_names(&tn) {
                    merge_ty_name(val_ty_names, dst, &ret_tn);
                    if !matches!(ret_tn.as_str(), "Unit" | "Any" | "Unknown") {
                        val_tys.insert(dst, layouts.scalar_for_type_name(&ret_tn));
                    }
                }
            }
        }
        "__cell_new" if !args.is_empty() => {
            if let Some(etn) = val_ty_names.get(&args[0]).cloned() {
                merge_ty_name(val_ty_names, dst, &format!("Cell[{}]", etn));
            } else if let Some(&et) = val_tys.get(&args[0]) {
                merge_ty_name(val_ty_names, dst, &format!("Cell[{}]", scalar_ty_label(et)));
            }
            if let Some(inner) = val_ty_names.get(&dst).and_then(|c| extract_generic_arg(c, "Cell", 0)).filter(|i| i != "Any") {
                merge_ty_name(val_ty_names, args[0], &inner);
            }
        }
        "cell_get" | "__cell_get" if !args.is_empty() => {
            if let Some(inner) = val_ty_names.get(&args[0]).and_then(|tn| extract_generic_arg(tn, "Cell", 0)) {
                merge_ty_name(val_ty_names, dst, &inner);
                if inner != "Any" {
                    val_tys.insert(dst, layouts.scalar_for_type_name(&inner));
                }
            }
        }
        "cell_set" | "__cell_set" if args.len() == 2 => {
            if let Some(vtn) = val_ty_names.get(&args[1]).filter(|t| ty_specificity(t) >= 2).cloned() {
                merge_ty_name(val_ty_names, args[0], &format!("Cell[{}]", vtn));
            }
            if let Some(inner) = val_ty_names.get(&args[0]).and_then(|c| extract_generic_arg(c, "Cell", 0)).filter(|i| i != "Any") {
                merge_ty_name(val_ty_names, args[1], &inner);
            }
        }
        "ptr_of" | "mut_ptr_of" if args.len() == 1 => {
            if let Some(etn) = val_ty_names.get(&args[0]).cloned() {
                let pfx = if callee == "mut_ptr_of" { "MutPtr" } else { "Ptr" };
                merge_ty_name(val_ty_names, dst, &format!("{}[{}]", pfx, etn));
            }
        }
        "chan_recv" | "chan_try_recv" if !args.is_empty() => {
            if let Some(inner) = val_ty_names.get(&args[0]).and_then(|tn| extract_generic_arg(tn, "Channel", 0)) {
                merge_ty_name(val_ty_names, dst, &format!("Option[{}]", inner));
            }
        }
        _ => {}
    }
}

/// Static Kova-only override table for intrinsics whose KIR scalar differs from `CORE_SYSCALLS`
/// (e.g. raw buffer pointers lowered as `ptr<as0>`) or that are MIR/Kova-internal / OOP aliases.
fn kova_builtin_ret_override(callee: &str) -> Option<(KirScalar, Option<&'static str>)> {
    use KirScalar::{F64, I1, I64, Ptr};
    let hit = match callee {
        "c_call_ptr_pair" => (Ptr, Some("Tuple[Int, Int]")),
        "bytes_ptr" | "__kova_bytes_data_ptr" | "text_cstr_ptr" | "__kova_text_cstr_ptr" => (Ptr, Some("Ptr[UInt8]")),
        "Bytes.new" | "Bytes.filled" => (Ptr, Some("Bytes")),
        "Text.from_int" | "Text.from_float" | "Text.from_byte" | "Text.from_cstr" => (Ptr, Some("Text")),
        "list_data_ptr" | "__kova_list_data_ptr" | "__kova_fn_ptr" | "__make_closure"
        | "__kova_box_dyn" | "__cell_new" | "__mir_slice" | "List.filled" => (Ptr, None),
        "__mir_to_f32" | "int_to_f32" | "u64_to_f32" | "float_to_f32" | "Float32.from_bits" => (F64, Some("Float32")),
        "u64_to_f64" | "f32_to_f64" | "Float.from_bits" => (F64, Some("Float")),
        "__mir_to_float" | "__mir_f16_to_f64" | "__mir_bf16_to_f64" | "__kova_ptr_read_f32"
        | "__kova_ptr_read_f64" | "__kova_volatile_read_f32" | "__kova_volatile_read_f64" => (F64, None),
        "__kova_ptr_read_bool" | "__kova_volatile_read_bool" => (I1, None),
        "c_call_ptr" | "__mir_assert" | "__mir_to_int" | "__kova_dyn_data" | "__kova_dyn_vtid"
        | "__kova_dyn_set_data" | "__cell_set" | "__ptr_add" | "c_fn_ptr" | "float_to_uint"
        | "saturating_mul" | "yield_val" | "block_on" | "future_result" | "println"
        | "Console.print" | "Console.println" | "Console.eprint" | "Console.eprintln" => (I64, None),
        _ if callee.starts_with("__kova_ptr_read_")
            || callee.starts_with("__kova_volatile_read_")
            || callee.starts_with("__kova_ptr_write_")
            || callee.starts_with("__kova_volatile_write_")
            || callee.starts_with("__print_") => (I64, None),
        _ => return None,
    };
    Some(hit)
}

/// Resolves `KirScalar` and optional nominal return type for non-user/non-extern `MirInst::Call`
/// targets via Kova overrides first, then single-source `CORE_SYSCALLS` and `taut_syntax::BUILTIN_DECLS`.
fn resolve_builtin_call_ret(
    dst: MirVal,
    callee: &str,
    args: &[MirVal],
    ty: MirType,
    val_tys: &mut MirValMap<KirScalar>,
    val_ty_names: &mut MirValMap<String>,
) {
    match callee {
        "ptr_read" | "volatile_read" if args.len() == 1 => {
            let kt = match val_ty_names.get(&args[0]).and_then(|tn| ptr_pointee_read_suffix(tn)) {
                Some("f32" | "f64") => KirScalar::F64,
                Some("bool") => KirScalar::I1,
                _ => KirScalar::I64,
            };
            val_tys.insert(dst, kt);
            return;
        }
        "__cell_get" | "cell_get" | "__closure_get" | "__call_closure" => {
            if let Some(tn) = val_ty_names.get(&dst)
                && tn != "Any"
            {
                val_tys.insert(dst, ty_name_to_kir_scalar(tn));
            } else if ty != MirType::Any {
                val_tys.entry(dst).or_insert(mir_ty_to_kir_scalar(ty));
            }
            return;
        }
        "rc_freeze_immortal" if args.len() == 1 => {
            if let Some(&at) = val_tys.get(&args[0]) {
                val_tys.insert(dst, at);
            } else if ty != MirType::Any {
                val_tys.entry(dst).or_insert(mir_ty_to_kir_scalar(ty));
            }
            if let Some(tn) = val_ty_names.get(&args[0]).cloned() {
                merge_ty_name(val_ty_names, dst, &tn);
            }
            return;
        }
        _ => {}
    }
    if let Some((kt, tn)) = kova_builtin_ret_override(callee) {
        val_tys.insert(dst, kt);
        if let Some(name) = tn {
            merge_ty_name(val_ty_names, dst, name);
        }
        return;
    }
    if let Some(spec) = taut_lower::common::CORE_SYSCALLS.iter().find(|s| s.taut_name == callee) {
        let kt = if spec.returns_rc || spec.returns_text {
            KirScalar::Ptr
        } else if spec.returns_float {
            KirScalar::F64
        } else if spec.ret_ty == "Bool" {
            KirScalar::I1
        } else {
            KirScalar::I64
        };
        val_tys.insert(dst, kt);
        if spec.returns_text {
            merge_ty_name(val_ty_names, dst, "Text");
        } else if spec.returns_float && matches!(spec.ret_ty, "Float" | "Float32") {
            merge_ty_name(val_ty_names, dst, spec.ret_ty);
        } else if spec.ret_ty == "Bool" {
            merge_ty_name(val_ty_names, dst, "Bool");
        } else if spec.returns_rc && !spec.ret_ty.is_empty() && !spec.ret_ty.contains("Any") {
            merge_ty_name(val_ty_names, dst, spec.ret_ty);
        }
        return;
    }
    if let Some(decl) = taut_syntax::lookup_builtin_decl(callee)
        && decl.ret_type != "Any"
    {
        let kt = match decl.ret_type {
            "Bool" => KirScalar::I1,
            "Float" | "Float32" | "Float64" => KirScalar::F64,
            "Text" | "Bytes" | "BytesSlice" => KirScalar::Ptr,
            rt if rt.starts_with("List[") || rt.starts_with("Option[") || rt.starts_with("Result[") => KirScalar::Ptr,
            _ => KirScalar::I64,
        };
        val_tys.insert(dst, kt);
        return;
    }
    val_tys.insert(dst, mir_ty_to_kir_scalar(ty));
}

/// Infer concrete `KirScalar` AND nominal type names (for per-record layouts & exact method dispatch)
/// for every `MirVal` and local variable slot in `f`.
pub(crate) fn infer_func_types(
    f: &MirFunction,
    sigs: &BTreeMap<String, FnSig>,
    layouts: &LayoutTables,
    meta: Option<&KovaProgramMeta>,
) -> (
    BTreeMap<MirVal, KirScalar>,
    BTreeMap<String, KirScalar>,
    BTreeMap<MirVal, String>,
    BTreeMap<String, String>,
) {
    let mut local_tys: BTreeMap<String, KirScalar> = BTreeMap::new();
    let mut local_ty_names: BTreeMap<String, String> = BTreeMap::new();
    // Seed exact per-slot alpha-renamed MIR types FIRST (`ev` vs `ev$0` never collide).
    for (lname, tname) in &f.local_type_names {
        merge_ty_name(&mut local_ty_names, lname.clone(), tname);
    }
    if let Some(m_locals) = meta.and_then(|m| m.fn_local_tys.get(&f.name)) {
        for (lname, tname) in m_locals {
            merge_ty_name(&mut local_ty_names, lname.clone(), tname);
        }
    }
    for ((pname, pty_name), pty) in f.params.iter().zip(f.param_types.iter()) {
        let clean = pty_name.trim();
        let init_scalar = if *pty == MirType::Any && !clean.is_empty() {
            layouts.scalar_for_type_name(clean)
        } else {
            mir_ty_to_kir_scalar(*pty)
        };
        local_tys.insert(pname.clone(), init_scalar);
        if !clean.is_empty() {
            merge_ty_name(&mut local_ty_names, pname.clone(), clean);
        }
    }
    for (lname, lty) in &f.local_types {
        if *lty != MirType::Any {
            local_tys.entry(lname.clone()).or_insert(mir_ty_to_kir_scalar(*lty));
        }
    }

    // Track per-block enum variant narrowing (`EnumTagEq { dst: cond, target, variant }` + `Branch`).
    let mut bb_variant: BTreeMap<(BlockId, MirVal), String> = BTreeMap::new();
    let mut tag_eq_map: MirValMap<(MirVal, String)> = MirValMap::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::EnumTagEq { dst, target, variant } = inst {
                tag_eq_map.insert(*dst, (*target, variant.clone()));
            }
        }
    }
    for bb in &f.blocks {
        if let MirTerminator::Branch { cond, then_bb, .. } = &bb.term
            && let Some((target, variant)) = tag_eq_map.get(cond)
        {
            bb_variant.insert((*then_bb, *target), variant.clone());
        }
    }

    let max_blk_id = f.blocks.iter().map(|b| b.id.0 as usize).max().unwrap_or(0);
    let mut blk_by_id: Vec<Option<&BasicBlock>> = vec![None; max_blk_id.saturating_add(1)];
    for bb in &f.blocks {
        if let Some(slot) = blk_by_id.get_mut(bb.id.0 as usize) {
            *slot = Some(bb);
        }
    }

    let mut val_tys: MirValMap<KirScalar> = MirValMap::with_capacity(f.val_types.len().max(16));
    let mut val_ty_names: MirValMap<String> = MirValMap::with_capacity(f.val_type_names.len().max(16));
    let mut const_texts: MirValMap<String> = MirValMap::new();
    for (v, tname) in &f.val_type_names {
        merge_ty_name(&mut val_ty_names, *v, tname);
    }
    for (v, ty) in &f.val_types {
        if *ty != MirType::Any {
            val_tys.insert(*v, mir_ty_to_kir_scalar(*ty));
        }
    }

    let mut prev_local_tys: BTreeMap<String, KirScalar> = BTreeMap::new();
    let mut prev_local_ty_names_specs: usize = 0;
    for iter_idx in 0..10 {
        let prev_vt_edits = val_tys.edit_count();
        let prev_vtn_edits = val_ty_names.edit_count();
        if iter_idx > 0 {
            prev_local_tys.clone_from(&local_tys);
            prev_local_ty_names_specs = local_ty_names.values().map(|s| ty_specificity(s) as usize).sum();
        }
        for bb in &f.blocks {
            for bp in &bb.params {
                if bp.ty != MirType::Any {
                    val_tys.insert(bp.val, mir_ty_to_kir_scalar(bp.ty));
                }
            }
            for inst in &bb.insts {
                match inst {
                    MirInst::ConstInt { dst, .. } | MirInst::ConstUnit { dst } => {
                        val_tys.insert(*dst, KirScalar::I64);
                    }
                    MirInst::ConstFloat { dst, .. } => {
                        val_tys.insert(*dst, KirScalar::F64);
                    }
                    MirInst::ConstBool { dst, .. } | MirInst::EnumTagEq { dst, .. } => {
                        val_tys.insert(*dst, KirScalar::I1);
                    }
                    MirInst::ConstText { dst, val } => {
                        val_tys.insert(*dst, KirScalar::Ptr);
                        merge_ty_name(&mut val_ty_names, *dst, "Text");
                        const_texts.insert(*dst, val.clone());
                    }
                    MirInst::ConstCStr { dst, .. } => {
                        val_tys.insert(*dst, KirScalar::Ptr);
                        merge_ty_name(&mut val_ty_names, *dst, "Ptr[UInt8]");
                    }
                    MirInst::AllocRecord { dst, record, fields, .. } => {
                        let rclean = record.trim();
                        val_tys.insert(*dst, layouts.scalar_for_type_name(rclean));
                        merge_ty_name(&mut val_ty_names, *dst, rclean);
                        for (fname, fv) in fields {
                            if let Some(ftn) = layouts.field_type_name(Some(rclean), fname)
                                && !ftn.is_empty()
                            {
                                merge_ty_name(&mut val_ty_names, *fv, &ftn);
                            }
                        }
                    }
                    MirInst::AllocEnum { dst, enum_name, .. } => {
                        val_tys.insert(*dst, KirScalar::Ptr);
                        merge_ty_name(&mut val_ty_names, *dst, enum_name.trim());
                    }
                    MirInst::AllocList { dst, elems, .. } => {
                        val_tys.insert(*dst, KirScalar::Ptr);
                        if let Some(etn) = elems.iter().find_map(|ev| val_ty_names.get(ev).filter(|tn| ty_specificity(tn) >= 2).cloned()) {
                            merge_ty_name(&mut val_ty_names, *dst, &format!("List[{}]", etn));
                        } else {
                            merge_ty_name(&mut val_ty_names, *dst, "List");
                        }
                    }
                    MirInst::AllocTuple { dst, elems, .. } => {
                        val_tys.insert(*dst, KirScalar::Ptr);
                        if elems.is_empty() {
                            merge_ty_name(&mut val_ty_names, *dst, "Tuple");
                        } else {
                            let parts: Vec<String> = elems
                                .iter()
                                .map(|ev| {
                                    val_ty_names.get(ev).cloned().unwrap_or_else(|| {
                                        val_tys.get(ev).copied().map(scalar_ty_label).unwrap_or("Any").to_string()
                                    })
                                })
                                .collect();
                            merge_ty_name(&mut val_ty_names, *dst, &format!("Tuple[{}]", parts.join(", ")));
                        }
                    }
                    MirInst::FieldStore { dst, target, field, val } => {
                        let rec_tn_owned = val_ty_names.get(target).cloned();
                        let rec_sc = rec_tn_owned.as_deref().map(|tn| layouts.scalar_for_type_name(tn)).unwrap_or(KirScalar::Ptr);
                        val_tys.insert(*dst, rec_sc);
                        val_tys.entry(*target).or_insert(rec_sc);
                        if let Some(tn) = rec_tn_owned {
                            if let Some(ftn) = layouts.field_type_name(Some(tn.as_str()), field)
                                && !ftn.is_empty()
                            {
                                merge_ty_name(&mut val_ty_names, *val, &ftn);
                            }
                            merge_ty_name(&mut val_ty_names, *dst, &tn);
                        }
                    }
                    MirInst::LoadIndex { dst, target, index, .. } => {
                        val_tys.entry(*target).or_insert(KirScalar::Ptr);
                        val_tys.entry(*index).or_insert(KirScalar::I64);
                        if let Some(tn) = val_ty_names.get(target).cloned() {
                            let base = strip_type_generics(&tn);
                            if base == "Bytes" || base == "Text" {
                                val_tys.insert(*dst, KirScalar::I64);
                            } else if let Some(elem_tn) = extract_generic_arg(&tn, "List", 0) {
                                merge_ty_name(&mut val_ty_names, *dst, &elem_tn);
                                val_tys.insert(*dst, layouts.scalar_for_type_name(&elem_tn));
                            }
                        }
                    }
                    MirInst::StoreIndex { target, index, val, .. } => {
                        local_tys.entry(target.clone()).or_insert(KirScalar::Ptr);
                        val_tys.entry(*index).or_insert(KirScalar::I64);
                        if let Some(etn) = val_ty_names.get(val).cloned()
                            && ty_specificity(&etn) >= 2
                        {
                            merge_ty_name(&mut local_ty_names, target.clone(), &format!("List[{}]", etn));
                        }
                    }
                    MirInst::MethodCall { dst, receiver, method, args, ty, .. } => {
                        if method == "push"
                            && args.len() == 1
                            && let Some(etn) = val_ty_names.get(&args[0]).cloned()
                            && ty_specificity(&etn) >= 2
                        {
                            merge_ty_name(&mut val_ty_names, *receiver, &format!("List[{}]", etn));
                        }
                        let recv_tn = val_ty_names.get(receiver).cloned();
                        if !matches!(method.as_str(), "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "to_bits") {
                            let recv_sc = recv_tn.as_deref().map(|tn| layouts.scalar_for_type_name(tn)).unwrap_or(KirScalar::Ptr);
                            val_tys.entry(*receiver).or_insert(recv_sc);
                        }
                        let kt = match method.as_str() {
                            "len" | "byte_at" | "read_u16_le" | "read_u32_le" | "read_u64_le"
                            | "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "to_bits" => KirScalar::I64,
                            "is_empty" | "is_ok" | "is_some" | "is_null" | "starts_with" | "ends_with" => KirScalar::I1,
                            "to_bytes" => {
                                merge_ty_name(&mut val_ty_names, *dst, "Bytes");
                                KirScalar::Ptr
                            }
                            "to_text" | "display" | "trim" | "finish" | "message" => {
                                merge_ty_name(&mut val_ty_names, *dst, "Text");
                                KirScalar::Ptr
                            }
                            "get" | "pop" | "last" => {
                                if let Some(etn) = recv_tn.as_deref().and_then(|t| extract_generic_arg(t, "List", 0)) {
                                    merge_ty_name(&mut val_ty_names, *dst, &format!("Option[{}]", etn));
                                }
                                KirScalar::Ptr
                            }
                            _ => match resolve_method_sig(sigs, recv_tn.as_deref(), method) {
                                Some(sig) => {
                                    if !sig.ret_ty_name.is_empty() {
                                        merge_ty_name(&mut val_ty_names, *dst, &sig.ret_ty_name);
                                    }
                                    match sig.ret {
                                        KirRet::Void => KirScalar::I64,
                                        KirRet::Scalar(s) => s,
                                    }
                                }
                                None => mir_ty_to_kir_scalar(*ty),
                            },
                        };
                        val_tys.insert(*dst, kt);
                    }
                    MirInst::CastInt { dst, bits, signed, .. } => {
                        val_tys.insert(*dst, KirScalar::I64);
                        if let Some(t) = match (*bits, *signed) {
                            (8, true) => Some("Int8"),
                            (8, false) => Some("UInt8"),
                            (16, true) => Some("Int16"),
                            (16, false) => Some("UInt16"),
                            (32, true) => Some("Int32"),
                            (32, false) => Some("UInt32"),
                            _ => None,
                        } {
                            merge_ty_name(&mut val_ty_names, *dst, t);
                        }
                    }
                    MirInst::AddrOfLocal { dst, name, is_float, width_bytes, signed, .. } => {
                        val_tys.insert(*dst, KirScalar::Ptr);
                        local_tys.entry(name.clone()).or_insert(if *is_float { KirScalar::F64 } else { KirScalar::I64 });
                        let pty = match (*is_float, *width_bytes, *signed) {
                            (true, 4, _) => "Ptr[Float32]",
                            (true, _, _) => "Ptr[Float64]",
                            (false, 1, true) => "Ptr[Int8]",
                            (false, 1, false) => "Ptr[UInt8]",
                            (false, 2, true) => "Ptr[Int16]",
                            (false, 2, false) => "Ptr[UInt16]",
                            (false, 4, true) => "Ptr[Int32]",
                            (false, 4, false) => "Ptr[UInt32]",
                            _ => "Ptr[Int64]",
                        };
                        merge_ty_name(&mut val_ty_names, *dst, pty);
                    }
                    MirInst::MemLoad { dst, ptr, is_float, is_bool, .. } => {
                        val_tys.entry(*ptr).or_insert(KirScalar::Ptr);
                        val_tys.insert(*dst, if *is_float { KirScalar::F64 } else if *is_bool { KirScalar::I1 } else { KirScalar::I64 });
                    }
                    MirInst::MemStore { ptr, val, is_float, .. } => {
                        val_tys.entry(*ptr).or_insert(KirScalar::Ptr);
                        val_tys.entry(*val).or_insert(if *is_float { KirScalar::F64 } else { KirScalar::I64 });
                    }
                    MirInst::FieldLoad { dst, target, field, ty, .. } => {
                        let target_tn = val_ty_names.get(target).map(String::as_str);
                        let rec_sc = target_tn.map(|tn| layouts.scalar_for_type_name(tn)).unwrap_or(KirScalar::Ptr);
                        val_tys.entry(*target).or_insert(rec_sc);
                        let ftn = layouts.field_type_name(target_tn, field);
                        finish_projected_load(*dst, *ty, ftn, layouts, &mut val_tys, &mut val_ty_names);
                    }
                    MirInst::TupleLoad { dst, target, index, ty } => {
                        val_tys.entry(*target).or_insert(KirScalar::Ptr);
                        let etn = val_ty_names.get(target).and_then(|tn| extract_tuple_elem(tn, *index));
                        finish_projected_load(*dst, *ty, etn, layouts, &mut val_tys, &mut val_ty_names);
                    }
                    MirInst::EnumFieldLoad { dst, target, index, ty } => {
                        val_tys.entry(*target).or_insert(KirScalar::Ptr);
                        let ftn = val_ty_names.get(target).and_then(|tn| {
                            let base = strip_type_generics(tn);
                            let vname = bb_variant.get(&(bb.id, *target)).map(String::as_str);
                            if base == "Option" {
                                extract_generic_arg(tn, "Option", 0)
                            } else if base == "Result" {
                                extract_generic_arg(tn, "Result", usize::from(vname == Some("Err")))
                            } else {
                                vname.and_then(|vn| meta?.enum_variant_fields.get(&(base, vn.to_string()))?.get(*index).cloned())
                            }
                        });
                        finish_projected_load(*dst, *ty, ftn, layouts, &mut val_tys, &mut val_ty_names);
                    }
                    MirInst::UnaryOp { dst, op, operand, ty } => {
                        let kt = if op == "Not" {
                            KirScalar::I1
                        } else if ty.is_float_like() || val_tys.get(operand) == Some(&KirScalar::F64) {
                            KirScalar::F64
                        } else {
                            KirScalar::I64
                        };
                        val_tys.insert(*dst, kt);
                        if op == "Neg" && val_ty_names.get(operand).is_some_and(|t| t == "Float32") {
                            merge_ty_name(&mut val_ty_names, *dst, "Float32");
                        }
                    }
                    MirInst::BinOp { dst, op, lhs, rhs, ty, .. } => {
                        if op == "Concat" {
                            val_tys.insert(*dst, KirScalar::Ptr);
                            val_tys.entry(*lhs).or_insert(KirScalar::Ptr);
                            val_tys.entry(*rhs).or_insert(KirScalar::Ptr);
                            let dst_tn = val_ty_names
                                .get(lhs)
                                .filter(|t| t.starts_with("List["))
                                .or_else(|| val_ty_names.get(rhs).filter(|t| t.starts_with("List[")))
                                .cloned()
                                .unwrap_or_else(|| "Text".to_string());
                            merge_ty_name(&mut val_ty_names, *dst, &dst_tn);
                        } else {
                            let is_fp = ty.is_float_like()
                                || val_tys.get(lhs) == Some(&KirScalar::F64)
                                || val_tys.get(rhs) == Some(&KirScalar::F64);
                            let is_logic = matches!(op.as_str(), "And" | "Or" | "Implies");
                            let kt = match op.as_str() {
                                "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" | "ULt" | "ULe" | "UGt"
                                | "UGe" | "And" | "Or" | "Implies" => KirScalar::I1,
                                _ if is_fp => KirScalar::F64,
                                _ => KirScalar::I64,
                            };
                            val_tys.insert(*dst, kt);
                            if is_logic {
                                val_tys.entry(*lhs).or_insert(KirScalar::I1);
                                val_tys.entry(*rhs).or_insert(KirScalar::I1);
                            } else if is_fp {
                                val_tys.entry(*lhs).or_insert(KirScalar::F64);
                                val_tys.entry(*rhs).or_insert(KirScalar::F64);
                                if kt == KirScalar::F64 {
                                    let is_f32 = |v| val_ty_names.get(v).is_some_and(|t| t == "Float32");
                                    let is_f64 = |v| val_ty_names.get(v).is_some_and(|t| matches!(t.as_str(), "Float" | "Float64"));
                                    if (is_f32(lhs) && !is_f64(rhs)) || (is_f32(rhs) && !is_f64(lhs)) {
                                        merge_ty_name(&mut val_ty_names, *dst, "Float32");
                                    }
                                }
                            } else if !matches!(op.as_str(), "Eq" | "Ne") {
                                val_tys.entry(*lhs).or_insert(KirScalar::I64);
                                val_tys.entry(*rhs).or_insert(KirScalar::I64);
                            } else if let Some(&lt) = val_tys.get(lhs) {
                                val_tys.entry(*rhs).or_insert(lt);
                            } else if let Some(&rt) = val_tys.get(rhs) {
                                val_tys.entry(*lhs).or_insert(rt);
                            }
                        }
                    }
                    MirInst::StoreLocal { name, val } => {
                        if let Some(&vt) = val_tys.get(val) {
                            local_tys.entry(name.clone()).or_insert(vt);
                        } else if let Some(&lt) = local_tys.get(name) {
                            val_tys.entry(*val).or_insert(lt);
                        }
                        if let Some(tn) = val_ty_names.get(val).cloned() {
                            merge_ty_name(&mut local_ty_names, name.clone(), &tn);
                        }
                        if let Some(tn) = local_ty_names.get(name).cloned() {
                            merge_ty_name(&mut val_ty_names, *val, &tn);
                        }
                    }
                    MirInst::LoadLocal { dst, name, ty, .. } => {
                        if let Some(&lt) = local_tys.get(name) {
                            val_tys.insert(*dst, lt);
                        } else if let Some(&dt) = val_tys.get(dst) {
                            local_tys.insert(name.clone(), dt);
                        } else if *ty != MirType::Any {
                            let kt = mir_ty_to_kir_scalar(*ty);
                            local_tys.insert(name.clone(), kt);
                            val_tys.insert(*dst, kt);
                        }
                        if let Some(tn) = local_ty_names.get(name).cloned() {
                            merge_ty_name(&mut val_ty_names, *dst, &tn);
                        }
                        if let Some(tn) = val_ty_names.get(dst).cloned() {
                            merge_ty_name(&mut local_ty_names, name.clone(), &tn);
                        }
                    }
                    MirInst::Call { dst, callee, args, ty } => {
                        propagate_call_nominal_types(*dst, callee, args, sigs, layouts, &const_texts, &mut val_tys, &mut val_ty_names);
                        if let Some(sig) = sigs.get(callee) {
                            for (ai, a) in args.iter().enumerate() {
                                if !sig.inout_indices.contains(&ai) {
                                    if let Some(&pt) = sig.params.get(ai) {
                                        val_tys.entry(*a).or_insert(pt);
                                    }
                                    if let Some(ptn) = sig.param_ty_names.get(ai)
                                        && !ptn.is_empty()
                                    {
                                        merge_ty_name(&mut val_ty_names, *a, ptn);
                                    }
                                }
                            }
                            if !sig.ret_ty_name.is_empty() {
                                merge_ty_name(&mut val_ty_names, *dst, &sig.ret_ty_name);
                            }
                            val_tys.insert(*dst, match sig.ret { KirRet::Void => KirScalar::I64, KirRet::Scalar(s) => s });
                        } else if let Some((_, ret_opt)) = meta.and_then(|m| m.extern_fns.get(callee)) {
                            if let Some(rtn) = ret_opt {
                                merge_ty_name(&mut val_ty_names, *dst, rtn);
                            }
                            val_tys.insert(*dst, match ty_name_to_kir_ret(ret_opt.as_deref()) { KirRet::Void => KirScalar::I64, KirRet::Scalar(s) => s });
                        } else {
                            resolve_builtin_call_ret(*dst, callee, args, *ty, &mut val_tys, &mut val_ty_names);
                        }
                    }
                    _ => {}
                }
            }
            // Propagate argument types & nominal type names BOTH forward & backward across CFG edges.
            match &bb.term {
                MirTerminator::Jump { target, args } => {
                    propagate_edge_args(&blk_by_id, *target, args, &mut val_tys, &mut val_ty_names);
                }
                MirTerminator::Branch { cond, then_bb, then_args, else_bb, else_args } => {
                    val_tys.entry(*cond).or_insert(KirScalar::I1);
                    propagate_edge_args(&blk_by_id, *then_bb, then_args, &mut val_tys, &mut val_ty_names);
                    propagate_edge_args(&blk_by_id, *else_bb, else_args, &mut val_tys, &mut val_ty_names);
                }
                MirTerminator::Return(Some(rv)) => {
                    if let Some(fsig) = sigs.get(&f.name) {
                        if let KirRet::Scalar(rs) = fsig.ret {
                            val_tys.entry(*rv).or_insert(rs);
                        }
                        if !fsig.ret_ty_name.is_empty() {
                            merge_ty_name(&mut val_ty_names, *rv, &fsig.ret_ty_name);
                        }
                    }
                }
                _ => {}
            }
        }
        if iter_idx > 0
            && val_tys.edit_count() == prev_vt_edits
            && val_ty_names.edit_count() == prev_vtn_edits
            && local_tys == prev_local_tys
            && local_ty_names.values().map(|s| ty_specificity(s) as usize).sum::<usize>() == prev_local_ty_names_specs
        {
            break;
        }
    }

    // Guarantee every referenced local slot has a concrete KIR type.
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::LoadLocal { name, .. }
            | MirInst::StoreLocal { name, .. }
            | MirInst::AddrOfLocal { name, .. } = inst
            {
                local_tys.entry(name.clone()).or_insert(KirScalar::I64);
            }
        }
    }

    (val_tys.into_btree_map(), local_tys, val_ty_names.into_btree_map(), local_ty_names)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;
    use taut_mir::{BasicBlock, MirInst, MirTerminator};
    use taut_syntax::NodeId;

    #[test]
    fn types_infer_consumes_mir_val_type_names_and_single_source_registries() {
        let f = MirFunction {
            name: "test_chan_and_registries".to_string(),
            params: vec![("ch1".to_string(), "Channel[Text]".to_string())],
            param_types: vec![MirType::Any],
            inout_params: vec![],
            call_inout_writebacks: BTreeMap::new(),
            inout_move_out_loads: BTreeMap::new(),
            ret_ty: "Option[Text]".to_string(),
            ret_mir_ty: MirType::Any,
            is_arena: false,
            is_no_cow: false,
            is_fip: false,
            is_no_heap_alloc: false,
            is_checkfree: false,
            link_section: None,
            is_naked: false,
            is_used: false,
            blocks: vec![BasicBlock {
                id: BlockId(0),
                label: "entry".to_string(),
                params: vec![],
                insts: vec![
                    MirInst::LoadLocal { dst: MirVal(0), name: "ch1".into(), ty: MirType::Any, is_last_use_move: false, node_id: NodeId::DUMMY },
                    MirInst::StoreLocal { name: "c1_rx".into(), val: MirVal(0) },
                    MirInst::LoadLocal { dst: MirVal(1), name: "c1_rx".into(), ty: MirType::Any, is_last_use_move: false, node_id: NodeId::DUMMY },
                    MirInst::Call { dst: MirVal(2), callee: "chan_recv".into(), args: vec![MirVal(1)], ty: MirType::Any },
                    MirInst::ConstInt { dst: MirVal(3), val: 8 },
                    MirInst::Call { dst: MirVal(4), callee: "bytes_new".into(), args: vec![MirVal(3)], ty: MirType::Any },
                    MirInst::Call { dst: MirVal(5), callee: "bytes_ptr".into(), args: vec![MirVal(4)], ty: MirType::Any },
                    MirInst::Call { dst: MirVal(6), callee: "f32_from_bits".into(), args: vec![MirVal(3)], ty: MirType::Any },
                    MirInst::Call { dst: MirVal(7), callee: "ptr_is_null".into(), args: vec![MirVal(5)], ty: MirType::Any },
                ],
                term: MirTerminator::Return(Some(MirVal(2))),
            }],
            loops: vec![],
            val_types: BTreeMap::new(),
            val_int_widths: BTreeMap::new(),
            val_lines: BTreeMap::new(),
            val_spans: BTreeMap::new(),
            inst_spans: BTreeMap::new(),
            term_spans: BTreeMap::new(),
            val_origins: BTreeMap::new(),
            proved_no_overflow_vals: BTreeSet::new(),
            text_cmp_vals: BTreeSet::new(),
            unit_enum_eq_vals: BTreeSet::new(),
            local_types: BTreeMap::new(),
            local_type_names: BTreeMap::from([("ch1".into(), "Channel[Text]".into())]),
            val_type_names: BTreeMap::new(),
            local_stack_arrays: BTreeMap::new(),
            val_stack_arrays: BTreeMap::new(),
            last_use_move_nodes: BTreeSet::new(),
            stack_promoted_locals: BTreeSet::new(),
            fbip_reuse_pairs: BTreeMap::new(),
            async_frame_vars: BTreeSet::new(),
            folded_constants: 0,
            dce_removed: 0,
        };
        let sigs = BTreeMap::new();
        let layouts = LayoutTables::default();
        let (val_tys, _local_tys, val_ty_names, local_ty_names) =
            infer_func_types(&f, &sigs, &layouts, None);
        assert_eq!(local_ty_names.get("c1_rx").map(String::as_str), Some("Channel[Text]"));
        assert_eq!(val_ty_names.get(&MirVal(2)).map(String::as_str), Some("Option[Text]"));
        assert_eq!(val_tys.get(&MirVal(2)), Some(&KirScalar::Ptr));
        // CORE_SYSCALLS single-source resolution:
        assert_eq!(val_tys.get(&MirVal(4)), Some(&KirScalar::Ptr));
        assert_eq!(val_ty_names.get(&MirVal(4)).map(String::as_str), Some("Bytes"));
        assert_eq!(val_tys.get(&MirVal(6)), Some(&KirScalar::F64));
        assert_eq!(val_ty_names.get(&MirVal(6)).map(String::as_str), Some("Float32"));
        // Kova ptr<as0> override for bytes_ptr:
        assert_eq!(val_tys.get(&MirVal(5)), Some(&KirScalar::Ptr));
        assert_eq!(val_ty_names.get(&MirVal(5)).map(String::as_str), Some("Ptr[UInt8]"));
        // BUILTIN_DECLS single-source resolution:
        assert_eq!(val_tys.get(&MirVal(7)), Some(&KirScalar::I1));
    }
}
