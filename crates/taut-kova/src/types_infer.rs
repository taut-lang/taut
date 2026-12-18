//! Nominal & Scalar Type Inference for Kova KIR Lowering (`infer_func_types`).
//! Split from `types.rs` (`H15`) for clean modularity.

use std::collections::BTreeMap;
use taut_mir::{BlockId, MirFunction, MirInst, MirTerminator, MirType, MirVal};

use super::prep::KovaProgramMeta;
use super::types::*;
use super::val_map::MirValMap;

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
        let clean = pty_name.trim().to_string();
        let init_scalar = if *pty == MirType::Any && !clean.is_empty() {
            layouts.scalar_for_type_name(&clean)
        } else {
            mir_ty_to_kir_scalar(*pty)
        };
        local_tys.insert(pname.clone(), init_scalar);
        if !clean.is_empty() {
            merge_ty_name(&mut local_ty_names, pname.clone(), &clean);
        }
    }
    for (lname, lty) in &f.local_types {
        if *lty != MirType::Any {
            local_tys.entry(lname.clone()).or_insert(mir_ty_to_kir_scalar(*lty));
        }
    }

    // Track per-block enum variant narrowing (`EnumTagEq { dst: cond, target, variant }` + `Branch`)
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
        if let MirTerminator::Branch { cond, then_bb, .. } = &bb.term {
            if let Some((target, variant)) = tag_eq_map.get(cond) {
                bb_variant.insert((*then_bb, *target), variant.clone());
            }
        }
    }

    let max_blk_id = f.blocks.iter().map(|b| b.id.0 as usize).max().unwrap_or(0);
    let mut blk_by_id: Vec<Option<&taut_mir::BasicBlock>> = vec![None; max_blk_id.saturating_add(1)];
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
            prev_local_ty_names_specs = local_ty_names
                .values()
                .map(|s| ty_specificity(s) as usize)
                .sum();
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
                            if let Some(ftn) = layouts.field_type_name(Some(rclean), fname) {
                                if !ftn.is_empty() {
                                    merge_ty_name(&mut val_ty_names, *fv, &ftn);
                                }
                            }
                        }
                    }
                    MirInst::AllocEnum { dst, enum_name, .. } => {
                        val_tys.insert(*dst, KirScalar::Ptr);
                        merge_ty_name(&mut val_ty_names, *dst, enum_name.trim());
                    }
                    MirInst::AllocList { dst, elems, .. } => {
                        val_tys.insert(*dst, KirScalar::Ptr);
                        let mut inferred = false;
                        for ev in elems {
                            if let Some(etn) = val_ty_names.get(ev).cloned() {
                                if ty_specificity(&etn) >= 2 {
                                    merge_ty_name(&mut val_ty_names, *dst, &format!("List[{}]", etn));
                                    inferred = true;
                                    break;
                                }
                            }
                        }
                        if !inferred {
                            merge_ty_name(&mut val_ty_names, *dst, "List");
                        }
                    }
                    MirInst::AllocTuple { dst, elems, .. } => {
                        val_tys.insert(*dst, KirScalar::Ptr);
                        if !elems.is_empty() {
                            let parts: Vec<String> = elems
                                .iter()
                                .map(|ev| {
                                    if let Some(etn) = val_ty_names.get(ev) {
                                        etn.clone()
                                    } else {
                                        match val_tys.get(ev).copied() {
                                            Some(KirScalar::I1) => "Bool".to_string(),
                                            Some(KirScalar::F64) => "Float".to_string(),
                                            Some(KirScalar::I64) => "Int".to_string(),
                                            _ => "Any".to_string(),
                                        }
                                    }
                                })
                                .collect();
                            merge_ty_name(&mut val_ty_names, *dst, &format!("Tuple[{}]", parts.join(", ")));
                        } else {
                            merge_ty_name(&mut val_ty_names, *dst, "Tuple");
                        }
                    }
                    MirInst::FieldStore { dst, target, field, val } => {
                        let rec_tn_owned = val_ty_names.get(target).cloned();
                        let rec_sc = rec_tn_owned
                            .as_deref()
                            .map(|tn| layouts.scalar_for_type_name(tn))
                            .unwrap_or(KirScalar::Ptr);
                        val_tys.insert(*dst, rec_sc);
                        val_tys.entry(*target).or_insert(rec_sc);
                        if let Some(tn) = rec_tn_owned {
                            if let Some(ftn) = layouts.field_type_name(Some(tn.as_str()), field) {
                                if !ftn.is_empty() {
                                    merge_ty_name(&mut val_ty_names, *val, &ftn);
                                }
                            }
                            merge_ty_name(&mut val_ty_names, *dst, &tn);
                        }
                    }
                    MirInst::LoadIndex { dst, target, index, .. } => {
                        val_tys.entry(*target).or_insert(KirScalar::Ptr);
                        val_tys.entry(*index).or_insert(KirScalar::I64);
                        if let Some(tn) = val_ty_names.get(target).cloned() {
                            if strip_type_generics(&tn) == "Bytes" || strip_type_generics(&tn) == "Text" {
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
                        if let Some(etn) = val_ty_names.get(val).cloned() {
                            if ty_specificity(&etn) >= 2 {
                                merge_ty_name(&mut local_ty_names, target.clone(), &format!("List[{}]", etn));
                            }
                        }
                    }
                    MirInst::MethodCall {
                        dst,
                        receiver,
                        method,
                        args,
                        ty,
                        ..
                    } => {
                        if method == "push" && args.len() == 1 {
                            if let Some(etn) = val_ty_names.get(&args[0]).cloned() {
                                if ty_specificity(&etn) >= 2 {
                                    merge_ty_name(&mut val_ty_names, *receiver, &format!("List[{}]", etn));
                                }
                            }
                        }
                        let recv_tn = val_ty_names.get(receiver).cloned();
                        if !matches!(method.as_str(), "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "to_bits") {
                            let recv_sc = recv_tn
                                .as_deref()
                                .map(|tn| layouts.scalar_for_type_name(tn))
                                .unwrap_or(KirScalar::Ptr);
                            val_tys.entry(*receiver).or_insert(recv_sc);
                        }
                        let kt = match method.as_str() {
                            "len" | "byte_at" | "read_u16_le" | "read_u32_le" | "read_u64_le"
                            | "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "to_bits" => {
                                KirScalar::I64
                            }
                            "is_empty" | "is_ok" | "is_some" | "is_null" | "starts_with"
                            | "ends_with" => KirScalar::I1,
                            "to_bytes" => {
                                merge_ty_name(&mut val_ty_names, *dst, "Bytes");
                                KirScalar::Ptr
                            }
                            "to_text" | "display" | "trim" | "finish" | "message" => {
                                merge_ty_name(&mut val_ty_names, *dst, "Text");
                                KirScalar::Ptr
                            }
                            "get" | "pop" | "last" => {
                                if let Some(etn) = recv_tn
                                    .as_deref()
                                    .and_then(|t| extract_generic_arg(t, "List", 0))
                                {
                                    merge_ty_name(&mut val_ty_names, *dst, &format!("Option[{}]", etn));
                                }
                                KirScalar::Ptr
                            }
                            _ => {
                                if let Some(sig) = resolve_method_sig(sigs, recv_tn.as_deref(), method) {
                                    if !sig.ret_ty_name.is_empty() {
                                        merge_ty_name(&mut val_ty_names, *dst, &sig.ret_ty_name);
                                    }
                                    match sig.ret {
                                        KirRet::Void => KirScalar::I64,
                                        KirRet::Scalar(s) => s,
                                    }
                                } else {
                                    mir_ty_to_kir_scalar(*ty)
                                }
                            }
                        };
                        val_tys.insert(*dst, kt);
                    }
                    MirInst::CastInt { dst, bits, signed, .. } => {
                        val_tys.insert(*dst, KirScalar::I64);
                        let tn = match (*bits, *signed) {
                            (8, true) => Some("Int8"),
                            (8, false) => Some("UInt8"),
                            (16, true) => Some("Int16"),
                            (16, false) => Some("UInt16"),
                            (32, true) => Some("Int32"),
                            (32, false) => Some("UInt32"),
                            _ => None,
                        };
                        if let Some(t) = tn {
                            merge_ty_name(&mut val_ty_names, *dst, t);
                        }
                    }
                    MirInst::AddrOfLocal { dst, name, is_float, width_bytes, signed, .. } => {
                        val_tys.insert(*dst, KirScalar::Ptr);
                        let slot_scalar = if *is_float { KirScalar::F64 } else { KirScalar::I64 };
                        local_tys.entry(name.clone()).or_insert(slot_scalar);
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
                        let kt = if *is_float {
                            KirScalar::F64
                        } else if *is_bool {
                            KirScalar::I1
                        } else {
                            KirScalar::I64
                        };
                        val_tys.insert(*dst, kt);
                    }
                    MirInst::MemStore { ptr, val, is_float, .. } => {
                        val_tys.entry(*ptr).or_insert(KirScalar::Ptr);
                        val_tys
                            .entry(*val)
                            .or_insert(if *is_float { KirScalar::F64 } else { KirScalar::I64 });
                    }
                    MirInst::FieldLoad { dst, target, field, ty, .. } => {
                        let target_tn = val_ty_names.get(target).map(|s| s.as_str());
                        let rec_sc = target_tn
                            .map(|tn| layouts.scalar_for_type_name(tn))
                            .unwrap_or(KirScalar::Ptr);
                        val_tys.entry(*target).or_insert(rec_sc);
                        if let Some(ftn) = layouts.field_type_name(target_tn, field) {
                            if !ftn.is_empty() {
                                merge_ty_name(&mut val_ty_names, *dst, &ftn);
                                if *ty == MirType::Any {
                                    val_tys.entry(*dst).or_insert(layouts.scalar_for_type_name(&ftn));
                                }
                            }
                        }
                        if *ty != MirType::Any {
                            val_tys.insert(*dst, mir_ty_to_kir_scalar(*ty));
                        }
                    }
                    MirInst::TupleLoad { dst, target, index, ty } => {
                        val_tys.entry(*target).or_insert(KirScalar::Ptr);
                        if let Some(tn) = val_ty_names.get(target).cloned() {
                            if let Some(etn) = extract_tuple_elem(&tn, *index) {
                                merge_ty_name(&mut val_ty_names, *dst, &etn);
                                if *ty == MirType::Any {
                                    val_tys.entry(*dst).or_insert(layouts.scalar_for_type_name(&etn));
                                }
                            }
                        }
                        if *ty != MirType::Any {
                            val_tys.insert(*dst, mir_ty_to_kir_scalar(*ty));
                        }
                    }
                    MirInst::EnumFieldLoad { dst, target, index, ty } => {
                        val_tys.entry(*target).or_insert(KirScalar::Ptr);
                        if let Some(tn) = val_ty_names.get(target).cloned() {
                            let base = strip_type_generics(&tn);
                            let vname = bb_variant.get(&(bb.id, *target)).map(|s| s.as_str());
                            let inferred = if base == "Option" {
                                extract_generic_arg(&tn, "Option", 0)
                            } else if base == "Result" {
                                match vname {
                                    Some("Err") => extract_generic_arg(&tn, "Result", 1),
                                    _ => extract_generic_arg(&tn, "Result", 0),
                                }
                            } else if let Some(vn) = vname {
                                meta.and_then(|m| {
                                    m.enum_variant_fields
                                        .get(&(base.clone(), vn.to_string()))
                                        .and_then(|fs| fs.get(*index))
                                        .map(|s| s.clone())
                                })
                            } else {
                                None
                            };
                            if let Some(ftn) = inferred {
                                merge_ty_name(&mut val_ty_names, *dst, &ftn);
                                if *ty == MirType::Any {
                                    val_tys.entry(*dst).or_insert(layouts.scalar_for_type_name(&ftn));
                                }
                            }
                        }
                        if *ty != MirType::Any {
                            val_tys.insert(*dst, mir_ty_to_kir_scalar(*ty));
                        }
                    }
                    MirInst::UnaryOp { dst, op, operand, ty } => {
                        let kt = if op == "Not" {
                            KirScalar::I1
                        } else if ty.is_float_like()
                            || val_tys.get(operand) == Some(&KirScalar::F64)
                        {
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
                            if let Some(ltn) = val_ty_names.get(lhs).cloned().filter(|t| t.starts_with("List[")) {
                                merge_ty_name(&mut val_ty_names, *dst, &ltn);
                            } else if let Some(rtn) = val_ty_names.get(rhs).cloned().filter(|t| t.starts_with("List[")) {
                                merge_ty_name(&mut val_ty_names, *dst, &rtn);
                            } else {
                                merge_ty_name(&mut val_ty_names, *dst, "Text");
                            }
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
                                    let l_f32 = val_ty_names.get(lhs).is_some_and(|t| t == "Float32");
                                    let r_f32 = val_ty_names.get(rhs).is_some_and(|t| t == "Float32");
                                    let l_f64 = val_ty_names
                                        .get(lhs)
                                        .is_some_and(|t| matches!(t.as_str(), "Float" | "Float64"));
                                    let r_f64 = val_ty_names
                                        .get(rhs)
                                        .is_some_and(|t| matches!(t.as_str(), "Float" | "Float64"));
                                    if (l_f32 && !r_f64) || (r_f32 && !l_f64) {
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
                        if matches!(callee.as_str(), "push" | "__tn_bi_List_push") && args.len() == 2 {
                            if let Some(ltn) = val_ty_names.get(&args[0]).cloned() {
                                merge_ty_name(&mut val_ty_names, *dst, &ltn);
                            }
                            if let Some(etn) = val_ty_names.get(&args[1]).cloned() {
                                if ty_specificity(&etn) >= 2 {
                                    let lt = format!("List[{}]", etn);
                                    merge_ty_name(&mut val_ty_names, args[0], &lt);
                                    merge_ty_name(&mut val_ty_names, *dst, &lt);
                                }
                            } else if !val_ty_names.get(&args[0]).is_some_and(|t| is_known_byte_seq_ty_name(Some(t))) {
                                if let Some(&et) = val_tys.get(&args[1]) {
                                    let lt = match et {
                                        KirScalar::F64 => "List[Float]",
                                        KirScalar::I1 => "List[Bool]",
                                        KirScalar::Ptr => "List[Any]",
                                        KirScalar::I64 => "List[Int]",
                                    };
                                    merge_ty_name(&mut val_ty_names, args[0], lt);
                                    merge_ty_name(&mut val_ty_names, *dst, lt);
                                }
                            }
                        } else if matches!(callee.as_str(), "list_filled" | "List.filled") && args.len() == 2 {
                            if let Some(etn) = val_ty_names.get(&args[1]).cloned() {
                                merge_ty_name(&mut val_ty_names, *dst, &format!("List[{}]", etn));
                            } else if let Some(&et) = val_tys.get(&args[1]) {
                                let lt = match et {
                                    KirScalar::F64 => "List[Float]",
                                    KirScalar::I1 => "List[Bool]",
                                    KirScalar::Ptr => "List[Any]",
                                    KirScalar::I64 => "List[Int]",
                                };
                                merge_ty_name(&mut val_ty_names, *dst, lt);
                            } else {
                                merge_ty_name(&mut val_ty_names, *dst, "List[Int]");
                            }
                        } else if matches!(callee.as_str(), "list_pop_shrink" | "__mir_slice") && !args.is_empty() {
                            if let Some(tn) = val_ty_names.get(&args[0]).cloned() {
                                merge_ty_name(&mut val_ty_names, *dst, &tn);
                            }
                        } else if callee == "mutex_get" && !args.is_empty() {
                            if let Some(tn) = val_ty_names.get(&args[0]).cloned() {
                                if let Some(inner) = extract_generic_arg(&tn, "Mutex", 0) {
                                    merge_ty_name(&mut val_ty_names, *dst, &inner);
                                }
                            }
                        } else if callee == "__make_closure" && !args.is_empty() {
                            if let Some(csym) = const_texts.get(&args[0]) {
                                merge_ty_name(&mut val_ty_names, *dst, &format!("Closure[{}]", csym));
                            }
                        } else if callee == "__call_closure" && !args.is_empty() {
                            if let Some(tn) = val_ty_names.get(&args[0]).cloned() {
                                if let Some(csym) = extract_generic_arg(&tn, "Closure", 0)
                                    && let Some(sig) = sigs.get(&csym)
                                {
                                    if let KirRet::Scalar(rs) = sig.ret {
                                        val_tys.insert(*dst, rs);
                                    }
                                    if !sig.ret_ty_name.is_empty() {
                                        merge_ty_name(&mut val_ty_names, *dst, &sig.ret_ty_name);
                                    } else if sig.ret == KirRet::Void {
                                        merge_ty_name(&mut val_ty_names, *dst, "Unit");
                                    }
                                } else if let Some((_, ret_tn)) = extract_fn_sig_ty_names(&tn) {
                                    merge_ty_name(&mut val_ty_names, *dst, &ret_tn);
                                    if !matches!(ret_tn.as_str(), "Unit" | "Any" | "Unknown") {
                                        val_tys.insert(*dst, layouts.scalar_for_type_name(&ret_tn));
                                    }
                                }
                            }
                        } else if callee == "__cell_new" && !args.is_empty() {
                            if let Some(etn) = val_ty_names.get(&args[0]).cloned() {
                                merge_ty_name(&mut val_ty_names, *dst, &format!("Cell[{}]", etn));
                            } else if let Some(&et) = val_tys.get(&args[0]) {
                                let ct = match et {
                                    KirScalar::F64 => "Cell[Float]",
                                    KirScalar::I1 => "Cell[Bool]",
                                    KirScalar::Ptr => "Cell[Any]",
                                    KirScalar::I64 => "Cell[Int]",
                                };
                                merge_ty_name(&mut val_ty_names, *dst, ct);
                            }
                            if let Some(ctn) = val_ty_names.get(dst).cloned()
                                && let Some(inner) = extract_generic_arg(&ctn, "Cell", 0)
                                && inner != "Any"
                            {
                                merge_ty_name(&mut val_ty_names, args[0], &inner);
                            }
                        } else if matches!(callee.as_str(), "cell_get" | "__cell_get") && !args.is_empty() {
                            if let Some(tn) = val_ty_names.get(&args[0]).cloned() {
                                if let Some(inner) = extract_generic_arg(&tn, "Cell", 0) {
                                    merge_ty_name(&mut val_ty_names, *dst, &inner);
                                    if inner != "Any" {
                                        val_tys.insert(*dst, layouts.scalar_for_type_name(&inner));
                                    }
                                }
                            }
                        } else if matches!(callee.as_str(), "cell_set" | "__cell_set") && args.len() == 2 {
                            if let Some(vtn) = val_ty_names.get(&args[1]).cloned()
                                && ty_specificity(&vtn) >= 2
                            {
                                merge_ty_name(&mut val_ty_names, args[0], &format!("Cell[{}]", vtn));
                            }
                            if let Some(ctn) = val_ty_names.get(&args[0]).cloned()
                                && let Some(inner) = extract_generic_arg(&ctn, "Cell", 0)
                                && inner != "Any"
                            {
                                merge_ty_name(&mut val_ty_names, args[1], &inner);
                            }
                        } else if matches!(callee.as_str(), "ptr_of" | "mut_ptr_of") && args.len() == 1 {
                            if let Some(etn) = val_ty_names.get(&args[0]).cloned() {
                                let pfx = if callee == "mut_ptr_of" { "MutPtr" } else { "Ptr" };
                                merge_ty_name(&mut val_ty_names, *dst, &format!("{}[{}]", pfx, etn));
                            }
                        } else if matches!(callee.as_str(), "__ptr_add" | "ptr_add") && !args.is_empty() {
                            if let Some(ptn) = val_ty_names.get(&args[0]).cloned() {
                                merge_ty_name(&mut val_ty_names, *dst, &ptn);
                            }
                        } else if matches!(callee.as_str(), "chan_recv" | "chan_try_recv") && !args.is_empty() {
                            if let Some(tn) = val_ty_names.get(&args[0]).cloned() {
                                if let Some(inner) = extract_generic_arg(&tn, "Channel", 0) {
                                    merge_ty_name(&mut val_ty_names, *dst, &format!("Option[{}]", inner));
                                }
                            }
                        }
                        if let Some(sig) = sigs.get(callee) {
                            for (ai, a) in args.iter().enumerate() {
                                if !sig.inout_indices.contains(&ai) {
                                    if let Some(&pt) = sig.params.get(ai) {
                                        val_tys.entry(*a).or_insert(pt);
                                    }
                                    if let Some(ptn) = sig.param_ty_names.get(ai) {
                                        if !ptn.is_empty() {
                                            merge_ty_name(&mut val_ty_names, *a, ptn);
                                        }
                                    }
                                }
                            }
                            if !sig.ret_ty_name.is_empty() {
                                merge_ty_name(&mut val_ty_names, *dst, &sig.ret_ty_name);
                            }
                            let kt = match sig.ret {
                                KirRet::Void => KirScalar::I64,
                                KirRet::Scalar(s) => s,
                            };
                            val_tys.insert(*dst, kt);
                        } else if let Some((_, ret_opt)) =
                            meta.and_then(|m| m.extern_fns.get(callee))
                        {
                            if let Some(rtn) = ret_opt {
                                merge_ty_name(&mut val_ty_names, *dst, rtn);
                            }
                            let kt = match ty_name_to_kir_ret(ret_opt.as_deref()) {
                                KirRet::Void => KirScalar::I64,
                                KirRet::Scalar(s) => s,
                            };
                            val_tys.insert(*dst, kt);
                        } else if callee == "c_call_ptr_pair" {
                            val_tys.insert(*dst, KirScalar::Ptr);
                            merge_ty_name(&mut val_ty_names, *dst, "Tuple[Int, Int]");
                        } else if callee == "c_call_ptr" {
                            val_tys.insert(*dst, KirScalar::I64);
                        } else if matches!(
                            callee.as_str(),
                            "__kova_ptr_read_f32"
                                | "__kova_ptr_read_f64"
                                | "__kova_volatile_read_f32"
                                | "__kova_volatile_read_f64"
                        ) {
                            val_tys.insert(*dst, KirScalar::F64);
                        } else if matches!(
                            callee.as_str(),
                            "__kova_ptr_read_bool" | "__kova_volatile_read_bool"
                        ) {
                            val_tys.insert(*dst, KirScalar::I1);
                        } else if callee.starts_with("__kova_ptr_read_")
                            || callee.starts_with("__kova_volatile_read_")
                            || callee.starts_with("__kova_ptr_write_")
                            || callee.starts_with("__kova_volatile_write_")
                        {
                            val_tys.insert(*dst, KirScalar::I64);
                        } else if matches!(callee.as_str(), "ptr_read" | "volatile_read") && args.len() == 1 {
                            let suf = val_ty_names
                                .get(&args[0])
                                .and_then(|tn| ptr_pointee_read_suffix(tn));
                            match suf {
                                Some("f32" | "f64") => {
                                    val_tys.insert(*dst, KirScalar::F64);
                                }
                                Some("bool") => {
                                    val_tys.insert(*dst, KirScalar::I1);
                                }
                                _ => {
                                    val_tys.insert(*dst, KirScalar::I64);
                                }
                            }
                        } else if matches!(
                            callee.as_str(),
                            "__mir_to_float"
                                | "int_to_float"
                                | "int_to_f32"
                                | "__mir_to_f32"
                                | "u64_to_f32"
                                | "u64_to_f64"
                                | "__mir_f16_to_f64"
                                | "__mir_bf16_to_f64"
                                | "float_to_f32"
                                | "f32_to_f64"
                                | "Float.from_bits"
                                | "f64_from_bits"
                                | "Float32.from_bits"
                                | "f32_from_bits"
                                | "parse_float"
                                | "parse_f32"
                        ) {
                            val_tys.insert(*dst, KirScalar::F64);
                            if matches!(
                                callee.as_str(),
                                "int_to_f32"
                                    | "__mir_to_f32"
                                    | "u64_to_f32"
                                    | "float_to_f32"
                                    | "Float32.from_bits"
                                    | "f32_from_bits"
                                    | "parse_f32"
                            ) {
                                merge_ty_name(&mut val_ty_names, *dst, "Float32");
                            } else if matches!(
                                callee.as_str(),
                                "int_to_float"
                                    | "u64_to_f64"
                                    | "f32_to_f64"
                                    | "Float.from_bits"
                                    | "f64_from_bits"
                                    | "parse_float"
                            ) {
                                merge_ty_name(&mut val_ty_names, *dst, "Float");
                            }
                        } else if matches!(callee.as_str(), "float_is_nan" | "is_finite" | "ptr_is_null" | "future_poll") {
                            val_tys.insert(*dst, KirScalar::I1);
                        } else if matches!(
                            callee.as_str(),
                            "push"
                                | "list_filled"
                                | "List.filled"
                                | "list_pop_shrink"
                                | "Bytes.new"
                                | "Bytes.filled"
                                | "bytes_new"
                                | "bytes_filled"
                                | "bytes_set"
                                | "bytes_push"
                                | "bytes_append"
                                | "bytes_ptr"
                                | "text_cstr_ptr"
                                | "list_data_ptr"
                                | "bytes_push_u32_be"
                                | "bytes_push_u64_be"
                                | "text_to_bytes"
                                | "bytes_to_text"
                                | "Text.from_int"
                                | "Text.from_float"
                                | "Text.from_byte"
                                | "Text.from_cstr"
                                | "int_to_text"
                                | "float_to_text"
                                | "f32_to_text"
                                | "float_fmt_fixed"
                                | "byte_to_text"
                                | "int_fmt_radix"
                                | "__mir_slice"
                                | "__kova_bytes_data_ptr"
                                | "__kova_text_cstr_ptr"
                                | "__kova_list_data_ptr"
                                | "__kova_fn_ptr"
                                | "__make_closure"
                                | "__kova_box_dyn"
                                | "__cell_new"
                        ) {
                            val_tys.insert(*dst, KirScalar::Ptr);
                            if matches!(
                                callee.as_str(),
                                "Bytes.new"
                                    | "Bytes.filled"
                                    | "bytes_new"
                                    | "bytes_filled"
                                    | "__m__Bytes__new"
                                    | "__m__Bytes__with_capacity"
                                    | "__m__Bytes__filled"
                                    | "__m__Bytes__zeroed"
                                    | "text_to_bytes"
                            ) {
                                merge_ty_name(&mut val_ty_names, *dst, "Bytes");
                            } else if matches!(callee.as_str(), "bytes_to_text" | "Text.from_int" | "Text.from_float" | "Text.from_byte" | "Text.from_cstr" | "int_to_text" | "float_to_text" | "f32_to_text" | "float_fmt_fixed" | "byte_to_text" | "int_fmt_radix") {
                                merge_ty_name(&mut val_ty_names, *dst, "Text");
                            } else if matches!(callee.as_str(), "bytes_ptr" | "__kova_bytes_data_ptr" | "text_cstr_ptr" | "__kova_text_cstr_ptr") {
                                merge_ty_name(&mut val_ty_names, *dst, "Ptr[UInt8]");
                            }
                        } else if matches!(
                            callee.as_str(),
                            "__mir_assert"
                                | "__print_int"
                                | "__print_bool"
                                | "__print_float"
                                | "__print_text"
                                | "__print_int_part"
                                | "__print_bool_part"
                                | "__print_text_part"
                                | "print"
                                | "println"
                                | "Console.print"
                                | "Console.println"
                                | "Console.eprint"
                                | "Console.eprintln"
                                | "wrapping_add"
                                | "wrapping_sub"
                                | "wrapping_mul"
                                | "saturating_add"
                                | "saturating_sub"
                                | "saturating_mul"
                                | "null_ptr"
                                | "ptr_read"
                                | "volatile_read"
                                | "ptr_write"
                                | "volatile_write"
                                | "__ptr_add"
                                | "ptr_of"
                                | "mut_ptr_of"
                                | "c_fn_ptr"
                                | "__kova_dyn_data"
                                | "__kova_dyn_vtid"
                                | "__kova_dyn_set_data"
                                | "yield_val"
                                | "block_on"
                                | "async_task"
                                | "future_result"
                                | "__mir_to_int"
                                | "float_to_int"
                                | "float_to_uint"
                                | "f32_to_bits"
                                | "f64_to_bits"
                                | "float_bits"
                                | "ctz"
                                | "clz"
                                | "popcnt"
                                | "bswap16"
                                | "bswap32"
                                | "bswap64"
                                | "rotl64"
                                | "rotr64"
                                | "len"
                                | "list_elem_stride"
                                | "byte_at"
                                | "bytes_get"
                                | "bytes_read_u32_be"
                                | "__cell_set"
                        ) {
                            val_tys.insert(*dst, KirScalar::I64);
                        } else if matches!(
                            callee.as_str(),
                            "__cell_get" | "cell_get" | "__closure_get" | "__call_closure"
                        ) {
                            if let Some(tn) = val_ty_names.get(dst)
                                && tn != "Any"
                            {
                                val_tys.insert(*dst, ty_name_to_kir_scalar(tn));
                            } else if *ty != MirType::Any {
                                val_tys.entry(*dst).or_insert(mir_ty_to_kir_scalar(*ty));
                            }
                        } else if callee == "rc_freeze_immortal" && args.len() == 1 {
                            if let Some(&at) = val_tys.get(&args[0]) {
                                val_tys.insert(*dst, at);
                            } else if *ty != MirType::Any {
                                val_tys.entry(*dst).or_insert(mir_ty_to_kir_scalar(*ty));
                            }
                            if let Some(tn) = val_ty_names.get(&args[0]).cloned() {
                                merge_ty_name(&mut val_ty_names, *dst, &tn);
                            }
                        } else if callee == "rc_is_immortal" && args.len() == 1 {
                            val_tys.insert(*dst, KirScalar::I1);
                            merge_ty_name(&mut val_ty_names, *dst, "Bool");
                        } else if let Some(spec) = taut_lower::common::CORE_SYSCALLS
                            .iter()
                            .find(|s| s.taut_name == callee.as_str() && !s.c_symbol.is_empty())
                        {
                            let kt = if spec.returns_rc || spec.returns_text {
                                KirScalar::Ptr
                            } else if spec.returns_float {
                                KirScalar::F64
                            } else if spec.ret_ty == "Bool" {
                                KirScalar::I1
                            } else {
                                KirScalar::I64
                            };
                            val_tys.insert(*dst, kt);
                            if spec.returns_text {
                                merge_ty_name(&mut val_ty_names, *dst, "Text");
                            } else if spec.returns_rc
                                && !spec.ret_ty.is_empty()
                                && spec.ret_ty != "Any"
                                && !spec.ret_ty.contains("Any")
                            {
                                merge_ty_name(&mut val_ty_names, *dst, spec.ret_ty);
                            }
                        } else {
                            val_tys.insert(*dst, mir_ty_to_kir_scalar(*ty));
                        }
                    }
                    _ => {}
                }
            }
            // Propagate argument types & nominal type names BOTH forward & backward across CFG edges!
            match &bb.term {
                MirTerminator::Jump { target, args } => {
                    if let Some(tbb) = blk_by_id.get(target.0 as usize).copied().flatten() {
                        for (a, p) in args.iter().zip(tbb.params.iter()) {
                            if let Some(&at) = val_tys.get(a) {
                                val_tys.entry(p.val).or_insert(at);
                            } else if let Some(&pt) = val_tys.get(&p.val) {
                                val_tys.entry(*a).or_insert(pt);
                            }
                            if let Some(tn) = val_ty_names.get(a).cloned() {
                                merge_ty_name(&mut val_ty_names, p.val, &tn);
                            }
                            if let Some(tn) = val_ty_names.get(&p.val).cloned() {
                                merge_ty_name(&mut val_ty_names, *a, &tn);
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
                    val_tys.entry(*cond).or_insert(KirScalar::I1);
                    if let Some(tbb) = blk_by_id.get(then_bb.0 as usize).copied().flatten() {
                        for (a, p) in then_args.iter().zip(tbb.params.iter()) {
                            if let Some(&at) = val_tys.get(a) {
                                val_tys.entry(p.val).or_insert(at);
                            } else if let Some(&pt) = val_tys.get(&p.val) {
                                val_tys.entry(*a).or_insert(pt);
                            }
                            if let Some(tn) = val_ty_names.get(a).cloned() {
                                merge_ty_name(&mut val_ty_names, p.val, &tn);
                            }
                            if let Some(tn) = val_ty_names.get(&p.val).cloned() {
                                merge_ty_name(&mut val_ty_names, *a, &tn);
                            }
                        }
                    }
                    if let Some(ebb) = blk_by_id.get(else_bb.0 as usize).copied().flatten() {
                        for (a, p) in else_args.iter().zip(ebb.params.iter()) {
                            if let Some(&at) = val_tys.get(a) {
                                val_tys.entry(p.val).or_insert(at);
                            } else if let Some(&pt) = val_tys.get(&p.val) {
                                val_tys.entry(*a).or_insert(pt);
                            }
                            if let Some(tn) = val_ty_names.get(a).cloned() {
                                merge_ty_name(&mut val_ty_names, p.val, &tn);
                            }
                            if let Some(tn) = val_ty_names.get(&p.val).cloned() {
                                merge_ty_name(&mut val_ty_names, *a, &tn);
                            }
                        }
                    }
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
            && local_ty_names
                .values()
                .map(|s| ty_specificity(s) as usize)
                .sum::<usize>()
                == prev_local_ty_names_specs
        {
            break;
        }
    }

    // Guarantee every referenced local slot has a concrete KIR type
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::LoadLocal { name, .. }
                | MirInst::StoreLocal { name, .. }
                | MirInst::AddrOfLocal { name, .. } => {
                    local_tys.entry(name.clone()).or_insert(KirScalar::I64);
                }
                _ => {}
            }
        }
    }

    (
        val_tys.into_btree_map(),
        local_tys,
        val_ty_names.into_btree_map(),
        local_ty_names,
    )
}

