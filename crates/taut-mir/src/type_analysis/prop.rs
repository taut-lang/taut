//! Fixed-Point MIR Instruction Type Propagation (`MirFnTypeTable::propagate_inst`).

use super::{
    MirFnTypeTable, MirListFlatKind, MirTypeEnv, MirValKind, classify_list_elem_str,
    classify_type_name_str, flat_kind_from_val_kind, mir_type_to_kind,
    resolve_type_name_with_env, split_top_level_type_args,
};
use crate::{MirInst, MirType, MirVal};
use std::collections::BTreeMap;

impl MirFnTypeTable {
    fn backprop_field_val(&mut self, fval: MirVal, fdn: &str, allow_fixed_arr: bool, env: &dyn MirTypeEnv) -> bool {
        if resolve_type_name_with_env(fdn, env) == "Float32" {
            return self.coerce_const_float_to_f32(fval);
        }
        let Some(k) = classify_type_name_str(fdn, env) else { return false };
        match k {
            MirValKind::FixedArray(meta)
                if allow_fixed_arr
                    && matches!(self.val_kinds.get(&fval), None | Some(MirValKind::List { .. }) | Some(MirValKind::AnyRc)) =>
            {
                self.upgrade_val_kind(fval, MirValKind::FixedArray(meta))
            }
            MirValKind::List { elem_ty_name: Some(et), flat }
                if matches!(
                    self.val_kinds.get(&fval),
                    None | Some(MirValKind::List { elem_ty_name: None, .. }) | Some(MirValKind::AnyRc)
                ) =>
            {
                self.upgrade_val_kind(fval, MirValKind::List { elem_ty_name: Some(et), flat })
            }
            _ => false,
        }
    }

    pub(super) fn propagate_inst(
        &mut self,
        bb_id: u32,
        inst: &MirInst,
        block_enum_variant: &BTreeMap<(u32, MirVal), String>,
        block_local_enum_variant: &BTreeMap<(u32, String), String>,
        env: &dyn MirTypeEnv,
    ) -> bool {
        let mut ch = false;
        match inst {
            MirInst::LoadLocal { dst, name, ty, .. } => {
                if let Some(sk) = self.slot_kinds.get(name).cloned() {
                    ch |= self.upgrade_val_kind(*dst, sk);
                } else if *ty != MirType::Any {
                    ch |= self.upgrade_val_kind(*dst, mir_type_to_kind(*ty));
                }
                if let Some(ts) = self.slot_type_strs.get(name).cloned() {
                    ch |= self.set_val_ty_str(*dst, ts);
                }
            }
            MirInst::StoreLocal { name, val } => {
                if matches!(self.slot_kinds.get(name), Some(MirValKind::Scalar(MirType::Float32))) {
                    ch |= self.coerce_const_float_to_f32(*val);
                }
                if let Some(vk) = self.val_kinds.get(val).cloned() {
                    ch |= self.upgrade_slot_kind(name, vk);
                }
                if let Some(ts) = self.val_type_strs.get(val).cloned() && !self.slot_type_strs.contains_key(name) {
                    self.slot_type_strs.insert(name.clone(), ts);
                    ch = true;
                }
                if let Some(sk) = self.slot_kinds.get(name).cloned() {
                    if let (MirValKind::FixedArray(sm), Some(MirValKind::FixedArray(vm))) = (&sk, self.val_kinds.get(val))
                        && sm != vm
                    {
                        self.val_kinds.insert(*val, sk.clone());
                        ch = true;
                    }
                    let should_backprop = match (&sk, self.val_kinds.get(val)) {
                        (MirValKind::FixedArray(_), None | Some(MirValKind::List { .. }) | Some(MirValKind::AnyRc)) => true,
                        (MirValKind::List { elem_ty_name: Some(_), .. }, None | Some(MirValKind::List { elem_ty_name: None, .. }) | Some(MirValKind::AnyRc)) => true,
                        (_, None | Some(MirValKind::Scalar(MirType::Any)) | Some(MirValKind::AnyRc)) if sk.is_rc() => true,
                        _ => false,
                    };
                    if should_backprop {
                        ch |= self.upgrade_val_kind(*val, sk);
                    }
                }
            }
            MirInst::StoreIndex { target, val, .. } => {
                let elem_is_f32 = match self.slot_kinds.get(target) {
                    Some(MirValKind::List { elem_ty_name: Some(et), .. }) => resolve_type_name_with_env(et, env) == "Float32",
                    Some(MirValKind::FixedArray(meta)) => meta.elem_mir_ty == MirType::Float32,
                    _ => false,
                };
                if elem_is_f32 {
                    ch |= self.coerce_const_float_to_f32(*val);
                }
            }
            MirInst::AllocRecord { dst, record, fields, .. } => {
                for (fname, fval) in fields {
                    if let Some(fty) = env.record_field_ty(record, fname) {
                        ch |= self.backprop_field_val(*fval, &fty.display_name(), true, env);
                    }
                }
                ch |= self.set_val_ty_str(*dst, record.clone());
                ch |= self.upgrade_val_kind(
                    *dst,
                    MirValKind::Record { name: record.clone(), is_c_struct: env.c_record_size(record).is_some() },
                );
            }
            MirInst::FieldStore { dst, target, field, val } => {
                if let Some(MirValKind::Record { name, .. }) = self.val_kinds.get(target).cloned()
                    && let Some(fty) = env.record_field_ty(&name, field)
                {
                    ch |= self.backprop_field_val(*val, &fty.display_name(), false, env);
                }
                if let Some(tk) = self.val_kinds.get(target).cloned() {
                    ch |= self.upgrade_val_kind(*dst, tk);
                }
            }
            MirInst::FieldLoad { dst, target, field, ty } => {
                if let Some(MirValKind::Record { name, .. }) = self.val_kinds.get(target).cloned()
                    && let Some(fty) = env.record_field_ty(&name, field)
                {
                    ch |= self.set_val_ty_and_kind(*dst, fty.display_name(), env);
                } else if *ty != MirType::Any {
                    ch |= self.upgrade_val_kind(*dst, mir_type_to_kind(*ty));
                }
            }
            MirInst::AllocEnum { dst, enum_name, variant, fields, .. } => {
                if !self.val_type_strs.contains_key(dst)
                    && let Some(a0) = fields.first()
                    && let Some(ts) = self.val_type_strs.get(a0).cloned()
                {
                    let wrapped = match (enum_name.as_str(), variant.as_str(), fields.len()) {
                        ("Option", "Some", _) => Some(format!("Option[{}]", ts)),
                        ("Result", "Ok", 1) => Some(format!("Result[{}, Any]", ts)),
                        ("Result", "Err", 1) => Some(format!("Result[Any, {}]", ts)),
                        _ => None,
                    };
                    if let Some(w) = wrapped {
                        ch |= self.set_val_ty_str(*dst, w);
                    }
                }
                ch |= self.upgrade_val_kind(*dst, MirValKind::Enum { name: enum_name.clone() });
            }
            MirInst::EnumTagEq { dst, target, .. } => {
                if !self.val_kinds.contains_key(target) {
                    ch |= self.upgrade_val_kind(*target, MirValKind::AnyRc);
                }
                ch |= self.upgrade_val_kind(*dst, MirValKind::Scalar(MirType::Bool));
            }
            MirInst::EnumFieldLoad { dst, target, index, ty } => {
                let matched_variant = block_enum_variant
                    .get(&(bb_id, *target))
                    .or_else(|| self.load_local_names.get(target).and_then(|ln| block_local_enum_variant.get(&(bb_id, ln.clone()))))
                    .map(String::as_str);

                let mut payload_ty_str: Option<String> = None;
                if let Some(ts) = self.val_type_strs.get(target).cloned() {
                    let resolved = resolve_type_name_with_env(&ts, env);
                    if let Some((head, rest)) = resolved.split_once('[') && let Some(inner) = rest.strip_suffix(']') {
                        let args = split_top_level_type_args(inner);
                        if head == "Option" && *index == 0 {
                            payload_ty_str = args.first().cloned();
                        } else if head == "Result" && *index == 0 {
                            payload_ty_str = match matched_variant {
                                Some("Err") => args.get(1).cloned(),
                                Some("Ok") => args.first().cloned(),
                                _ if args.len() >= 2 && args[0] == args[1] => args.first().cloned(),
                                _ => None,
                            };
                        }
                    }
                }
                if payload_ty_str.is_none() {
                    let enum_name_opt = match self.val_kinds.get(target) {
                        Some(MirValKind::Enum { name }) if !name.is_empty() => Some(name.clone()),
                        _ => self.val_type_strs.get(target).map(|ts| {
                            let r = resolve_type_name_with_env(ts, env);
                            r.split('[').next().unwrap_or(&r).to_string()
                        }),
                    };
                    if let Some(vname) = matched_variant {
                        payload_ty_str = env
                            .enum_variant_payload_ty(enum_name_opt.as_deref(), vname, *index)
                            .map(|pt| pt.display_name());
                    } else if let Some(en) = enum_name_opt.as_deref() {
                        payload_ty_str = env.unique_enum_payload_ty_name(en, *index);
                    }
                }
                if let Some(pt) = payload_ty_str {
                    ch |= self.set_val_ty_and_kind(*dst, pt, env);
                } else if *ty != MirType::Any {
                    ch |= self.upgrade_val_kind(*dst, mir_type_to_kind(*ty));
                }
            }
            MirInst::AllocTuple { dst, elems } => {
                let elem_is_rc: Vec<bool> = elems.iter().map(|el| self.is_val_rc(*el)).collect();
                let elem_strs: Vec<String> = elems
                    .iter()
                    .map(|el| {
                        if let Some(ts) = self.val_type_strs.get(el) && !ts.is_empty() && ts != "Any" {
                            return ts.clone();
                        }
                        match self.val_kinds.get(el) {
                            Some(MirValKind::Text) => "Text".into(),
                            Some(MirValKind::Bytes) => "Bytes".into(),
                            Some(MirValKind::Record { name, .. }) if !name.is_empty() => name.clone(),
                            Some(MirValKind::Enum { name }) if !name.is_empty() => name.clone(),
                            Some(MirValKind::List { elem_ty_name: Some(et), .. }) => format!("List[{}]", et),
                            Some(MirValKind::Scalar(mt)) => match mt {
                                MirType::Int => "Int", MirType::Int8 => "Int8", MirType::Int16 => "Int16",
                                MirType::Int32 => "Int32", MirType::UInt8 => "UInt8", MirType::UInt16 => "UInt16",
                                MirType::UInt32 => "UInt32", MirType::UInt64 => "UInt64", MirType::Float => "Float",
                                MirType::Float32 => "Float32", MirType::Bool => "Bool", _ => "Any",
                            }.into(),
                            _ => "Any".into(),
                        }
                    })
                    .collect();
                if elem_strs.iter().any(|s| s != "Any") {
                    let new_ts = format!("({})", elem_strs.join(", "));
                    let new_anys = elem_strs.iter().filter(|s| s.as_str() == "Any").count();
                    let cur_anys = self.val_type_strs.get(dst).map(|cur| {
                        if cur == &new_ts {
                            return 0;
                        }
                        cur.strip_prefix('(').and_then(|x| x.strip_suffix(')'))
                            .map(|inner| split_top_level_type_args(inner).iter().filter(|s| s.as_str() == "Any").count())
                            .unwrap_or(usize::MAX)
                    }).unwrap_or(usize::MAX);
                    if new_anys < cur_anys {
                        self.val_type_strs.insert(*dst, new_ts);
                        ch = true;
                    }
                }
                let new_kind = MirValKind::Tuple { elem_is_rc };
                match self.val_kinds.get(dst) {
                    Some(MirValKind::Tuple { elem_is_rc: cur }) => {
                        if let MirValKind::Tuple { elem_is_rc: ref nxt } = new_kind
                            && cur != nxt
                            && nxt.iter().filter(|&&b| b).count() > cur.iter().filter(|&&b| b).count()
                        {
                            self.val_kinds.insert(*dst, new_kind);
                            ch = true;
                        }
                    }
                    _ => ch |= self.upgrade_val_kind(*dst, new_kind),
                }
            }
            MirInst::TupleLoad { dst, target, index, ty } => {
                if let Some(ts) = self.val_type_strs.get(target).cloned() {
                    let resolved = resolve_type_name_with_env(&ts, env);
                    if let Some(inner) = resolved.strip_prefix('(').and_then(|x| x.strip_suffix(')'))
                        && let Some(et) = split_top_level_type_args(inner).get(*index).cloned()
                        && et != "Any"
                    {
                        if !self.val_type_strs.get(dst).is_some_and(|s| !s.is_empty() && s != "Any") {
                            self.val_type_strs.insert(*dst, et.clone());
                            ch = true;
                        }
                        if let Some(k) = classify_type_name_str(&et, env) {
                            ch |= self.upgrade_val_kind(*dst, k);
                        }
                    }
                }
                if let Some(MirValKind::Tuple { elem_is_rc }) = self.val_kinds.get(target).cloned()
                    && elem_is_rc.get(*index).copied().unwrap_or(false)
                {
                    ch |= self.upgrade_val_kind(*dst, MirValKind::AnyRc);
                }
                if *ty != MirType::Any {
                    ch |= self.upgrade_val_kind(*dst, mir_type_to_kind(*ty));
                }
            }
            MirInst::AllocList { dst, elems } => {
                let dst_is_f32 = match self.val_kinds.get(dst) {
                    Some(MirValKind::List { elem_ty_name: Some(et), .. }) => resolve_type_name_with_env(et, env) == "Float32",
                    Some(MirValKind::FixedArray(meta)) => meta.elem_mir_ty == MirType::Float32,
                    _ => false,
                };
                if dst_is_f32 {
                    for el in elems {
                        ch |= self.coerce_const_float_to_f32(*el);
                    }
                }
                if !matches!(self.val_kinds.get(dst), Some(MirValKind::List { elem_ty_name: Some(_), .. } | MirValKind::FixedArray(_))) {
                    let (elem_ty_name, flat) = if let Some(first) = elems.first() {
                        if let Some(ets) = self.val_type_strs.get(first).cloned() {
                            let flat = classify_list_elem_str(&ets, env);
                            (Some(ets), flat)
                        } else if let Some(fk) = self.val_kinds.get(first).cloned() {
                            (None, flat_kind_from_val_kind(&fk, env))
                        } else {
                            (None, MirListFlatKind::Prim64)
                        }
                    } else {
                        (None, MirListFlatKind::Prim64)
                    };
                    ch |= self.upgrade_val_kind(*dst, MirValKind::List { elem_ty_name, flat });
                }
            }
            MirInst::LoadIndex { dst, target, index, .. } => {
                let is_range_slice = matches!(
                    self.val_kinds.get(index),
                    Some(MirValKind::Tuple { .. })
                ) || matches!(self.val_kinds.get(index), Some(MirValKind::Record { name, .. }) if name == "Range");
                if is_range_slice {
                    if matches!(self.val_kinds.get(target), Some(MirValKind::Bytes)) {
                        ch |= self.set_val_ty_str(*dst, "BytesSlice".into());
                        ch |= self.upgrade_val_kind(*dst, MirValKind::OpaqueRc);
                    } else {
                        if let Some(ts) = self.val_type_strs.get(target).cloned() {
                            ch |= self.set_val_ty_str(*dst, ts);
                        }
                        let tk = self.val_kinds.get(target).cloned().unwrap_or(MirValKind::AnyRc);
                        ch |= self.upgrade_val_kind(*dst, tk);
                    }
                } else {
                    match self.val_kinds.get(target).cloned() {
                        Some(MirValKind::Bytes | MirValKind::Text) => {
                            ch |= self.upgrade_val_kind(*dst, MirValKind::Scalar(MirType::UInt8));
                        }
                        Some(MirValKind::OpaqueRc) if self.val_type_strs.get(target).is_some_and(|n| n == "BytesSlice") => {
                            ch |= self.upgrade_val_kind(*dst, MirValKind::Scalar(MirType::UInt8));
                        }
                        Some(MirValKind::FixedArray(meta)) => {
                            ch |= self.set_val_ty_str(*dst, meta.elem_ty_name.clone());
                            let k = classify_type_name_str(&meta.elem_ty_name, env)
                                .unwrap_or(MirValKind::Scalar(meta.elem_mir_ty));
                            ch |= self.upgrade_val_kind(*dst, k);
                        }
                        Some(MirValKind::List { elem_ty_name, flat }) => {
                            if let Some(et) = elem_ty_name {
                                ch |= self.set_val_ty_and_kind(*dst, et, env);
                            } else {
                                let k = match flat {
                                    MirListFlatKind::Simd(sk) => MirValKind::Simd(sk),
                                    MirListFlatKind::Pod { record_name } => MirValKind::Record { name: record_name, is_c_struct: false },
                                    MirListFlatKind::Scalar2 { is_signed } => MirValKind::Scalar(if is_signed { MirType::Int16 } else { MirType::UInt16 }),
                                    MirListFlatKind::Scalar4 { is_signed } => MirValKind::Scalar(if is_signed { MirType::Int32 } else { MirType::UInt32 }),
                                    MirListFlatKind::RcPtr => MirValKind::AnyRc,
                                    MirListFlatKind::Prim64 => MirValKind::Scalar(MirType::Int),
                                };
                                ch |= self.upgrade_val_kind(*dst, k);
                            }
                        }
                        _ => {
                            if matches!(self.val_kinds.get(target), None | Some(MirValKind::Scalar(MirType::Any))) {
                                ch |= self.upgrade_val_kind(*target, MirValKind::AnyRc);
                            }
                        }
                    }
                }
            }
            MirInst::UnaryOp { dst, op, operand, ty } => {
                if *ty == MirType::Float32 || matches!(self.val_kinds.get(dst), Some(MirValKind::Scalar(MirType::Float32))) {
                    ch |= self.coerce_const_float_to_f32(*operand);
                }
                if op != "Not" && let Some(ts) = self.val_type_strs.get(operand).cloned() {
                    ch |= self.set_val_ty_str(*dst, ts);
                }
                let k = if op == "Not" {
                    MirValKind::Scalar(MirType::Bool)
                } else {
                    self.val_kinds.get(operand).cloned().unwrap_or(MirValKind::Scalar(*ty))
                };
                ch |= self.upgrade_val_kind(*dst, k);
            }
            MirInst::BinOp { dst, op, lhs, rhs, ty, .. } => {
                let half_kind = self.val_f16_or_bf16_env(*lhs, env).or_else(|| self.val_f16_or_bf16_env(*rhs, env));
                let any_f32 = half_kind.is_none()
                    && (*ty == MirType::Float32
                        || [lhs, rhs, dst].iter().any(|v| matches!(self.val_kinds.get(v), Some(MirValKind::Scalar(MirType::Float32)))));
                if any_f32 {
                    ch |= self.coerce_const_float_to_f32(*lhs);
                    ch |= self.coerce_const_float_to_f32(*rhs);
                }
                if let Some(is_f16) = half_kind && matches!(op.as_str(), "Add" | "Sub" | "Mul" | "Div") {
                    ch |= self.set_val_ty_str(*dst, if is_f16 { "Float16" } else { "BFloat16" }.into());
                }
                if matches!(op.as_str(), "Add" | "Sub")
                    && let Some(lts) = self.val_type_strs.get(lhs).cloned()
                    && (lts.starts_with("Ptr[") || lts.starts_with("MutPtr["))
                {
                    ch |= self.set_val_ty_str(*dst, lts);
                }
                if matches!(op.as_str(), "Eq" | "Ne" | "Concat")
                    && (op == "Concat"
                        || matches!(self.val_kinds.get(lhs), Some(MirValKind::Text))
                        || matches!(self.val_kinds.get(rhs), Some(MirValKind::Text)))
                {
                    for &side in &[lhs, rhs] {
                        if matches!(self.val_kinds.get(side), None | Some(MirValKind::Scalar(MirType::Any)) | Some(MirValKind::AnyRc)) {
                            ch |= self.upgrade_val_kind(*side, MirValKind::Text);
                            if let Some(ln) = self.load_local_names.get(side).cloned()
                                && matches!(self.slot_kinds.get(&ln), None | Some(MirValKind::Scalar(MirType::Any)) | Some(MirValKind::AnyRc))
                            {
                                ch |= self.upgrade_slot_kind(&ln, MirValKind::Text);
                            }
                        }
                    }
                }
                let k = match op.as_str() {
                    "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" | "ULt" | "ULe" | "UGt" | "UGe"
                    | "And" | "Or" | "Implies" => MirValKind::Scalar(MirType::Bool),
                    "Concat" => MirValKind::Text,
                    _ if half_kind.is_some() => MirValKind::Scalar(MirType::UInt16),
                    _ if any_f32 => MirValKind::Scalar(MirType::Float32),
                    _ if *ty != MirType::Any => MirValKind::Scalar(*ty),
                    _ => self.val_kinds.get(lhs).or_else(|| self.val_kinds.get(rhs)).cloned().unwrap_or(MirValKind::Scalar(MirType::Int)),
                };
                ch |= self.upgrade_val_kind(*dst, k);
            }
            MirInst::CastInt { dst, bits, signed, .. } => {
                ch |= self.upgrade_val_kind(*dst, MirValKind::Scalar(MirType::from_int_spec(*bits, *signed)));
            }
            MirInst::AddrOfLocal { dst, name, width_bytes, signed, is_float, .. } => {
                self.addr_taken_locals.entry(name.clone()).or_insert((*width_bytes, *signed, *is_float));
                if !self.val_type_strs.contains_key(dst) {
                    let pointee = match self.slot_kinds.get(name) {
                        Some(MirValKind::FixedArray(meta)) => Some(meta.elem_ty_name.clone()),
                        Some(MirValKind::Record { name: rn, .. }) => Some(rn.clone()),
                        _ => self.slot_type_strs.get(name).cloned(),
                    };
                    if let Some(p) = pointee {
                        ch |= self.set_val_ty_str(*dst, format!("MutPtr[{}]", p));
                    }
                }
                ch |= self.upgrade_val_kind(*dst, MirValKind::Scalar(MirType::Int));
            }
            MirInst::MemLoad { dst, width_bytes, signed, is_float, is_bool, .. } => {
                let mty = if *is_bool {
                    MirType::Bool
                } else if *is_float {
                    if *width_bytes == 4 { MirType::Float32 } else { MirType::Float }
                } else {
                    MirType::from_int_spec(width_bytes * 8, *signed)
                };
                ch |= self.upgrade_val_kind(*dst, MirValKind::Scalar(mty));
            }
            MirInst::Call { dst, callee, args, ty } => {
                ch |= self.propagate_call_ret(*dst, callee, args, *ty, env);
            }
            MirInst::MethodCall { dst, receiver, method, ty, .. } => {
                let mut resolved_dyn = false;
                let iface_opt = match self.val_kinds.get(receiver) {
                    Some(MirValKind::DynBox { iface }) => Some(iface.clone()),
                    _ => self.val_type_strs.get(receiver).and_then(|ts| {
                        resolve_type_name_with_env(ts, env).strip_prefix("dyn ").map(|s| s.trim().to_string())
                    }),
                };
                if let Some((ret_ty, returns_rc)) = env.dyn_method_ret(iface_opt.as_deref(), method) {
                    if let Some(rt) = ret_ty {
                        let dn = rt.display_name();
                        ch |= self.set_val_ty_str(*dst, dn.clone());
                        if let Some(k) = classify_type_name_str(&dn, env) {
                            ch |= self.upgrade_val_kind(*dst, k);
                            resolved_dyn = true;
                        }
                    }
                    if !resolved_dyn && returns_rc {
                        ch |= self.upgrade_val_kind(*dst, MirValKind::AnyRc);
                        resolved_dyn = true;
                    }
                }
                if !resolved_dyn && *ty != MirType::Any {
                    ch |= self.upgrade_val_kind(*dst, mir_type_to_kind(*ty));
                }
            }
            _ => {}
        }
        ch
    }
}
