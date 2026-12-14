//! Fixed-point instruction & call-site type propagation for `MirFnTypeTable`.

use super::super::*;
use super::types::{
    MirFnTypeTable, MirValKind, classify_type_name_str, resolve_type_name_str,
    split_top_level_type_args,
};
use std::collections::{BTreeMap, BTreeSet};
use taut_mir::{MirInst, MirType, MirVal};

impl MirFnTypeTable {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn propagate_inst(
        &mut self,
        bb_id: u32,
        inst: &MirInst,
        block_enum_variant: &BTreeMap<(u32, MirVal), String>,
        block_local_enum_variant: &BTreeMap<(u32, String), String>,
        alias_bases: &BTreeMap<String, TypeExpr>,
        records: &BTreeMap<String, RecordLayout>,
        record_names: &BTreeSet<String>,
        enum_names: &BTreeSet<String>,
        enum_variants: &BTreeMap<String, EnumVariantLayout>,
        fn_metas: &BTreeMap<String, FnMeta>,
        extern_fns: &BTreeMap<String, ExternFnDecl>,
        dyn_interfaces: &BTreeMap<String, DynInterfaceLayout>,
        vtable_ifaces: &BTreeMap<String, String>,
    ) -> bool {
        let mut ch = false;
        match inst {
            MirInst::LoadLocal { dst, name, ty, .. } => {
                if let Some(sk) = self.slot_kinds.get(name).cloned() {
                    ch |= self.upgrade_val_kind(*dst, sk);
                } else if *ty != MirType::Any {
                    let k = if *ty == MirType::Text {
                        MirValKind::Text
                    } else {
                        MirValKind::Scalar(*ty)
                    };
                    ch |= self.upgrade_val_kind(*dst, k);
                }
                if let Some(ts) = self.slot_type_strs.get(name).cloned()
                    && !self.val_type_strs.contains_key(dst)
                {
                    self.val_type_strs.insert(*dst, ts);
                    ch = true;
                }
            }
            MirInst::StoreLocal { name, val } => {
                if matches!(
                    self.slot_kinds.get(name),
                    Some(MirValKind::Scalar(MirType::Float32))
                ) {
                    ch |= self.coerce_const_float_to_f32(*val);
                }
                if let Some(vk) = self.val_kinds.get(val).cloned() {
                    ch |= self.upgrade_slot_kind(name, vk);
                }
                if let Some(ts) = self.val_type_strs.get(val).cloned()
                    && !self.slot_type_strs.contains_key(name)
                {
                    self.slot_type_strs.insert(name.clone(), ts);
                    ch = true;
                }
                if let Some(sk) = self.slot_kinds.get(name).cloned() {
                    if let (MirValKind::FixedArray(sm), Some(MirValKind::FixedArray(vm))) =
                        (&sk, self.val_kinds.get(val))
                        && sm != vm
                    {
                        self.val_kinds.insert(*val, sk.clone());
                        ch = true;
                    }
                    let should_backprop = match (&sk, self.val_kinds.get(val)) {
                        (
                            MirValKind::FixedArray(_),
                            None | Some(MirValKind::List { .. }) | Some(MirValKind::AnyRc),
                        ) => true,
                        (
                            MirValKind::List {
                                elem_ty_name: Some(_),
                                ..
                            },
                            None | Some(MirValKind::List { elem_ty_name: None, .. })
                                | Some(MirValKind::AnyRc),
                        ) => true,
                        (_, None | Some(MirValKind::Scalar(MirType::Any)) | Some(MirValKind::AnyRc))
                            if sk.is_rc() =>
                        {
                            true
                        }
                        _ => false,
                    };
                    if should_backprop {
                        ch |= self.upgrade_val_kind(*val, sk);
                    }
                }
            }
            MirInst::StoreIndex { target, val, .. } => {
                let elem_is_f32 = match self.slot_kinds.get(target) {
                    Some(MirValKind::List {
                        elem_ty_name: Some(et),
                        ..
                    }) => resolve_type_name_str(et, alias_bases) == "Float32",
                    Some(MirValKind::FixedArray(meta)) => meta.elem_mir_ty == MirType::Float32,
                    _ => false,
                };
                if elem_is_f32 {
                    ch |= self.coerce_const_float_to_f32(*val);
                }
            }
            MirInst::AllocRecord {
                dst,
                record,
                fields,
                ..
            } => {
                if let Some(lay) = records.get(record) {
                    for (fname, fval) in fields {
                        if let Some(fl) = lay.fields.iter().find(|fl| fl.name == *fname) {
                            let fdn = fl.ty.display_name();
                            if resolve_type_name_str(&fdn, alias_bases) == "Float32" {
                                ch |= self.coerce_const_float_to_f32(*fval);
                            } else if let Some(k) = classify_type_name_str(
                                &fdn,
                                alias_bases,
                                records,
                                record_names,
                                enum_names,
                            ) {
                                match k {
                                    MirValKind::FixedArray(meta)
                                        if matches!(
                                            self.val_kinds.get(fval),
                                            None | Some(MirValKind::List { .. })
                                                | Some(MirValKind::AnyRc)
                                        ) =>
                                    {
                                        ch |= self
                                            .upgrade_val_kind(*fval, MirValKind::FixedArray(meta));
                                    }
                                    MirValKind::List {
                                        elem_ty_name: Some(et),
                                        elem_is_rc,
                                    } if matches!(
                                        self.val_kinds.get(fval),
                                        None | Some(MirValKind::List { elem_ty_name: None, .. })
                                            | Some(MirValKind::AnyRc)
                                    ) =>
                                    {
                                        ch |= self.upgrade_val_kind(
                                            *fval,
                                            MirValKind::List {
                                                elem_ty_name: Some(et),
                                                elem_is_rc,
                                            },
                                        );
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                }
                if !self.val_type_strs.contains_key(dst) {
                    self.val_type_strs.insert(*dst, record.clone());
                    ch = true;
                }
                let is_c = records.get(record).is_some_and(|l| l.c_layout.is_some());
                ch |= self.upgrade_val_kind(
                    *dst,
                    MirValKind::Record {
                        name: record.clone(),
                        is_c_struct: is_c,
                    },
                );
            }
            MirInst::FieldStore {
                dst,
                target,
                field,
                val,
            } => {
                if let Some(MirValKind::Record { name, .. }) = self.val_kinds.get(target).cloned()
                    && let Some(lay) = records.get(&name)
                    && let Some(fl) = lay.fields.iter().find(|fl| fl.name == *field)
                    && resolve_type_name_str(&fl.ty.display_name(), alias_bases) == "Float32"
                {
                    ch |= self.coerce_const_float_to_f32(*val);
                }
                if let Some(tk) = self.val_kinds.get(target).cloned() {
                    ch |= self.upgrade_val_kind(*dst, tk);
                }
            }
            MirInst::FieldLoad {
                dst,
                target,
                field,
                ty,
            } => {
                if let Some(MirValKind::Record { name, .. }) = self.val_kinds.get(target).cloned()
                    && let Some(lay) = records.get(&name)
                    && let Some(fl) = lay.fields.iter().find(|fl| fl.name == *field)
                {
                    let dn = fl.ty.display_name();
                    if !self.val_type_strs.contains_key(dst) {
                        self.val_type_strs.insert(*dst, dn.clone());
                        ch = true;
                    }
                    if let Some(k) =
                        classify_type_name_str(&dn, alias_bases, records, record_names, enum_names)
                    {
                        ch |= self.upgrade_val_kind(*dst, k);
                    }
                } else if *ty != MirType::Any {
                    let k = if *ty == MirType::Text {
                        MirValKind::Text
                    } else {
                        MirValKind::Scalar(*ty)
                    };
                    ch |= self.upgrade_val_kind(*dst, k);
                }
            }
            MirInst::AllocEnum {
                dst,
                enum_name,
                variant,
                fields,
                ..
            } => {
                if !self.val_type_strs.contains_key(dst) {
                    if enum_name == "Option"
                        && variant == "Some"
                        && let Some(a0) = fields.first()
                        && let Some(ts) = self.val_type_strs.get(a0).cloned()
                    {
                        self.val_type_strs.insert(*dst, format!("Option[{}]", ts));
                        ch = true;
                    } else if enum_name == "Result"
                        && fields.len() == 1
                        && let Some(ts) = self.val_type_strs.get(&fields[0]).cloned()
                    {
                        if variant == "Ok" {
                            self.val_type_strs.insert(*dst, format!("Result[{}, Any]", ts));
                            ch = true;
                        } else if variant == "Err" {
                            self.val_type_strs.insert(*dst, format!("Result[Any, {}]", ts));
                            ch = true;
                        }
                    }
                }
                ch |= self.upgrade_val_kind(
                    *dst,
                    MirValKind::Enum {
                        name: enum_name.clone(),
                    },
                );
            }
            MirInst::EnumTagEq { dst, target, .. } => {
                if !self.val_kinds.contains_key(target) {
                    ch |= self.upgrade_val_kind(*target, MirValKind::AnyRc);
                }
                ch |= self.upgrade_val_kind(*dst, MirValKind::Scalar(MirType::Bool));
            }
            MirInst::EnumFieldLoad {
                dst,
                target,
                index,
                ty,
            } => {
                let matched_variant = block_enum_variant
                    .get(&(bb_id, *target))
                    .or_else(|| {
                        self.load_local_names
                            .get(target)
                            .and_then(|ln| block_local_enum_variant.get(&(bb_id, ln.clone())))
                    })
                    .map(String::as_str);
                let mut payload_ty_str: Option<String> = None;
                if let Some(ts) = self.val_type_strs.get(target).cloned() {
                    let resolved = resolve_type_name_str(&ts, alias_bases);
                    if let Some((head, rest)) = resolved.split_once('[')
                        && let Some(inner) = rest.strip_suffix(']')
                    {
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
                    let enum_name_opt: Option<String> = match self.val_kinds.get(target) {
                        Some(MirValKind::Enum { name }) if !name.is_empty() => Some(name.clone()),
                        _ => self.val_type_strs.get(target).map(|ts| {
                            let r = resolve_type_name_str(ts, alias_bases);
                            r.split('[').next().unwrap_or(&r).to_string()
                        }),
                    };
                    if let Some(vname) = matched_variant {
                        let vl = enum_name_opt
                            .as_deref()
                            .and_then(|en| enum_variants.get(&format!("{en}.{vname}")))
                            .or_else(|| enum_variants.get(vname));
                        if let Some(vl) = vl
                            && let Some(pt) = vl.payload_tys.get(*index)
                        {
                            payload_ty_str = Some(pt.display_name());
                        }
                    }
                }
                if let Some(pts) = payload_ty_str {
                    if !self.val_type_strs.contains_key(dst) {
                        self.val_type_strs.insert(*dst, pts.clone());
                        ch = true;
                    }
                    if let Some(k) = classify_type_name_str(
                        &pts,
                        alias_bases,
                        records,
                        record_names,
                        enum_names,
                    ) {
                        ch |= self.upgrade_val_kind(*dst, k);
                    }
                } else if *ty != MirType::Any {
                    let k = if *ty == MirType::Text {
                        MirValKind::Text
                    } else {
                        MirValKind::Scalar(*ty)
                    };
                    ch |= self.upgrade_val_kind(*dst, k);
                }
            }
            MirInst::AllocTuple { dst, elems } => {
                if !self.val_type_strs.contains_key(dst) && !elems.is_empty() {
                    let elem_strs: Vec<String> = elems
                        .iter()
                        .map(|e| {
                            self.val_type_strs
                                .get(e)
                                .cloned()
                                .unwrap_or_else(|| "Any".into())
                        })
                        .collect();
                    if elem_strs.iter().any(|s| s != "Any") {
                        self.val_type_strs
                            .insert(*dst, format!("({})", elem_strs.join(", ")));
                        ch = true;
                    }
                }
                let elem_is_rc = elems.iter().map(|e| self.is_val_rc(*e)).collect();
                ch |= self.upgrade_val_kind(*dst, MirValKind::Tuple { elem_is_rc });
            }
            MirInst::TupleLoad {
                dst,
                target,
                index,
                ty,
            } => {
                if let Some(ts) = self.val_type_strs.get(target).cloned() {
                    let resolved = resolve_type_name_str(&ts, alias_bases);
                    if let Some(inner) = resolved.strip_prefix('(').and_then(|x| x.strip_suffix(')'))
                        && let Some(ets) = split_top_level_type_args(inner).get(*index).cloned()
                        && ets != "Any"
                    {
                        if !self.val_type_strs.contains_key(dst) {
                            self.val_type_strs.insert(*dst, ets.clone());
                            ch = true;
                        }
                        if let Some(k) = classify_type_name_str(
                            &ets,
                            alias_bases,
                            records,
                            record_names,
                            enum_names,
                        ) {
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
                    let k = if *ty == MirType::Text {
                        MirValKind::Text
                    } else {
                        MirValKind::Scalar(*ty)
                    };
                    ch |= self.upgrade_val_kind(*dst, k);
                }
            }
            MirInst::AllocList { dst, elems } => {
                let dst_is_f32_elem = match self.val_kinds.get(dst) {
                    Some(MirValKind::List {
                        elem_ty_name: Some(et),
                        ..
                    }) => resolve_type_name_str(et, alias_bases) == "Float32",
                    Some(MirValKind::FixedArray(meta)) => meta.elem_mir_ty == MirType::Float32,
                    _ => false,
                };
                if dst_is_f32_elem {
                    for el in elems {
                        ch |= self.coerce_const_float_to_f32(*el);
                    }
                }
                if !matches!(
                    self.val_kinds.get(dst),
                    Some(
                        MirValKind::List {
                            elem_ty_name: Some(_),
                            ..
                        } | MirValKind::FixedArray(_)
                    )
                ) {
                    if let Some(first) = elems.first() {
                        if let Some(ets) = self.val_type_strs.get(first).cloned() {
                            let elem_is_rc = classify_type_name_str(
                                &ets,
                                alias_bases,
                                records,
                                record_names,
                                enum_names,
                            )
                            .is_some_and(|k| k.is_rc());
                            ch |= self.upgrade_val_kind(
                                *dst,
                                MirValKind::List {
                                    elem_ty_name: Some(ets),
                                    elem_is_rc,
                                },
                            );
                        } else {
                            let elem_is_rc = self.is_val_rc(*first);
                            ch |= self.upgrade_val_kind(
                                *dst,
                                MirValKind::List {
                                    elem_ty_name: None,
                                    elem_is_rc,
                                },
                            );
                        }
                    } else {
                        ch |= self.upgrade_val_kind(
                            *dst,
                            MirValKind::List {
                                elem_ty_name: None,
                                elem_is_rc: false,
                            },
                        );
                    }
                }
            }
            MirInst::LoadIndex {
                dst,
                target,
                index,
                ..
            } => {
                let is_range_slice = match self.val_kinds.get(index) {
                    Some(MirValKind::Tuple { .. }) => true,
                    Some(MirValKind::Record { name, .. }) if name == "Range" => true,
                    _ => false,
                };
                if is_range_slice {
                    if matches!(self.val_kinds.get(target), Some(MirValKind::Bytes)) {
                        if !self.val_type_strs.contains_key(dst) {
                            self.val_type_strs.insert(*dst, "BytesSlice".into());
                            ch = true;
                        }
                        ch |= self.upgrade_val_kind(*dst, MirValKind::OpaqueRc);
                    } else {
                        if !self.val_type_strs.contains_key(dst)
                            && let Some(ts) = self.val_type_strs.get(target).cloned()
                        {
                            self.val_type_strs.insert(*dst, ts);
                            ch = true;
                        }
                        if let Some(tk) = self.val_kinds.get(target).cloned() {
                            ch |= self.upgrade_val_kind(*dst, tk);
                        } else {
                            ch |= self.upgrade_val_kind(*dst, MirValKind::AnyRc);
                        }
                    }
                } else {
                    match self.val_kinds.get(target).cloned() {
                        Some(MirValKind::Bytes | MirValKind::Text) => {
                            ch |= self.upgrade_val_kind(*dst, MirValKind::Scalar(MirType::UInt8));
                        }
                        Some(MirValKind::OpaqueRc)
                            if self
                                .val_type_strs
                                .get(target)
                                .is_some_and(|n| n == "BytesSlice") =>
                        {
                            ch |= self.upgrade_val_kind(*dst, MirValKind::Scalar(MirType::UInt8));
                        }
                        Some(MirValKind::FixedArray(meta)) => {
                            if !self.val_type_strs.contains_key(dst) {
                                self.val_type_strs.insert(*dst, meta.elem_ty_name.clone());
                                ch = true;
                            }
                            if let Some(k) = classify_type_name_str(
                                &meta.elem_ty_name,
                                alias_bases,
                                records,
                                record_names,
                                enum_names,
                            ) {
                                ch |= self.upgrade_val_kind(*dst, k);
                            } else {
                                ch |= self.upgrade_val_kind(*dst, MirValKind::Scalar(meta.elem_mir_ty));
                            }
                        }
                        Some(MirValKind::List {
                            elem_ty_name,
                            elem_is_rc,
                        }) => {
                            if let Some(et) = elem_ty_name {
                                if !self.val_type_strs.contains_key(dst) {
                                    self.val_type_strs.insert(*dst, et.clone());
                                    ch = true;
                                }
                                if let Some(k) = classify_type_name_str(
                                    &et,
                                    alias_bases,
                                    records,
                                    record_names,
                                    enum_names,
                                ) {
                                    ch |= self.upgrade_val_kind(*dst, k);
                                }
                            } else if elem_is_rc {
                                ch |= self.upgrade_val_kind(*dst, MirValKind::AnyRc);
                            } else {
                                ch |= self.upgrade_val_kind(*dst, MirValKind::Scalar(MirType::Int));
                            }
                        }
                        _ => {
                            if matches!(
                                self.val_kinds.get(target),
                                None | Some(MirValKind::Scalar(MirType::Any))
                            ) {
                                ch |= self.upgrade_val_kind(*target, MirValKind::AnyRc);
                            }
                        }
                    }
                }
            }
            MirInst::UnaryOp {
                dst,
                op,
                operand,
                ty,
            } => {
                if *ty == MirType::Float32
                    || matches!(
                        self.val_kinds.get(dst),
                        Some(MirValKind::Scalar(MirType::Float32))
                    )
                {
                    ch |= self.coerce_const_float_to_f32(*operand);
                }
                if op != "Not"
                    && !self.val_type_strs.contains_key(dst)
                    && let Some(ts) = self.val_type_strs.get(operand).cloned()
                {
                    self.val_type_strs.insert(*dst, ts);
                    ch = true;
                }
                let k = match op.as_str() {
                    "Not" => MirValKind::Scalar(MirType::Bool),
                    _ => self
                        .val_kinds
                        .get(operand)
                        .cloned()
                        .unwrap_or(MirValKind::Scalar(*ty)),
                };
                ch |= self.upgrade_val_kind(*dst, k);
            }
            MirInst::BinOp {
                dst,
                op,
                lhs,
                rhs,
                ty,
                ..
            } => {
                let half_kind = self
                    .val_f16_or_bf16(*lhs, alias_bases)
                    .or_else(|| self.val_f16_or_bf16(*rhs, alias_bases));
                let any_f32 = half_kind.is_none()
                    && (*ty == MirType::Float32
                        || matches!(
                            self.val_kinds.get(lhs),
                            Some(MirValKind::Scalar(MirType::Float32))
                        )
                        || matches!(
                            self.val_kinds.get(rhs),
                            Some(MirValKind::Scalar(MirType::Float32))
                        )
                        || matches!(
                            self.val_kinds.get(dst),
                            Some(MirValKind::Scalar(MirType::Float32))
                        ));
                if any_f32 {
                    ch |= self.coerce_const_float_to_f32(*lhs);
                    ch |= self.coerce_const_float_to_f32(*rhs);
                }
                if let Some(is_f16) = half_kind
                    && matches!(op.as_str(), "Add" | "Sub" | "Mul" | "Div")
                    && !self.val_type_strs.contains_key(dst)
                {
                    self.val_type_strs
                        .insert(*dst, if is_f16 { "Float16" } else { "BFloat16" }.into());
                    ch = true;
                }
                if matches!(op.as_str(), "Add" | "Sub")
                    && !self.val_type_strs.contains_key(dst)
                    && let Some(lts) = self.val_type_strs.get(lhs).cloned()
                    && (lts.starts_with("Ptr[") || lts.starts_with("MutPtr["))
                {
                    self.val_type_strs.insert(*dst, lts);
                    ch = true;
                }
                if matches!(op.as_str(), "Eq" | "Ne" | "Concat") {
                    let lhs_txt = matches!(self.val_kinds.get(lhs), Some(MirValKind::Text));
                    let rhs_txt = matches!(self.val_kinds.get(rhs), Some(MirValKind::Text));
                    if op == "Concat" || lhs_txt || rhs_txt {
                        for &side in &[lhs, rhs] {
                            if matches!(
                                self.val_kinds.get(side),
                                None | Some(MirValKind::Scalar(MirType::Any))
                                    | Some(MirValKind::AnyRc)
                            ) {
                                ch |= self.upgrade_val_kind(*side, MirValKind::Text);
                                if let Some(ln) = self.load_local_names.get(side).cloned()
                                    && matches!(
                                        self.slot_kinds.get(&ln),
                                        None | Some(MirValKind::Scalar(MirType::Any))
                                            | Some(MirValKind::AnyRc)
                                    )
                                {
                                    ch |= self.upgrade_slot_kind(&ln, MirValKind::Text);
                                }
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
                    _ => self
                        .val_kinds
                        .get(lhs)
                        .or_else(|| self.val_kinds.get(rhs))
                        .cloned()
                        .unwrap_or(MirValKind::Scalar(MirType::Int)),
                };
                ch |= self.upgrade_val_kind(*dst, k);
            }
            MirInst::CastInt {
                dst, bits, signed, ..
            } => {
                ch |= self.upgrade_val_kind(
                    *dst,
                    MirValKind::Scalar(MirType::from_int_spec(*bits, *signed)),
                );
            }
            MirInst::AddrOfLocal {
                dst,
                name,
                width_bytes,
                signed,
                is_float,
                ..
            } => {
                self.addr_taken_locals
                    .entry(name.clone())
                    .or_insert((*width_bytes, *signed, *is_float));
                if !self.val_type_strs.contains_key(dst) {
                    let pointee = match self.slot_kinds.get(name) {
                        Some(MirValKind::FixedArray(meta)) => Some(meta.elem_ty_name.clone()),
                        Some(MirValKind::Record { name: rn, .. }) => Some(rn.clone()),
                        _ => self.slot_type_strs.get(name).cloned(),
                    };
                    if let Some(p) = pointee {
                        self.val_type_strs.insert(*dst, format!("MutPtr[{}]", p));
                        ch = true;
                    }
                }
                ch |= self.upgrade_val_kind(*dst, MirValKind::Scalar(MirType::Int));
            }
            MirInst::MemLoad {
                dst,
                width_bytes,
                signed,
                is_float,
                is_bool,
                ..
            } => {
                let mty = if *is_bool {
                    MirType::Bool
                } else if *is_float {
                    if *width_bytes == 4 {
                        MirType::Float32
                    } else {
                        MirType::Float
                    }
                } else {
                    MirType::from_int_spec(width_bytes * 8, *signed)
                };
                ch |= self.upgrade_val_kind(*dst, MirValKind::Scalar(mty));
            }
            MirInst::Call {
                dst,
                callee,
                args,
                ty,
            } => {
                ch |= self.propagate_call_ret(
                    *dst,
                    callee,
                    args,
                    *ty,
                    alias_bases,
                    records,
                    record_names,
                    enum_names,
                    fn_metas,
                    extern_fns,
                    vtable_ifaces,
                );
            }
            MirInst::MethodCall {
                dst,
                receiver,
                method,
                ty,
                ..
            } => {
                let mut resolved_dyn = false;
                let iface_opt = match self.val_kinds.get(receiver) {
                    Some(MirValKind::DynBox { iface }) => Some(iface.clone()),
                    _ => self.val_type_strs.get(receiver).and_then(|ts| {
                        let r = resolve_type_name_str(ts, alias_bases);
                        r.strip_prefix("dyn ").map(|s| s.trim().to_string())
                    }),
                };
                let dm_opt = iface_opt
                    .as_deref()
                    .and_then(|iface| dyn_interfaces.get(iface))
                    .and_then(|di| di.methods.iter().find(|m| m.name == *method))
                    .or_else(|| {
                        let mut found = None;
                        for di in dyn_interfaces.values() {
                            if let Some(m) = di.methods.iter().find(|m| m.name == *method) {
                                if found.is_some() {
                                    return None;
                                }
                                found = Some(m);
                            }
                        }
                        found
                    });
                if let Some(dm) = dm_opt {
                    if let Some(rt) = &dm.ret_ty {
                        let dn = rt.display_name();
                        if !self.val_type_strs.contains_key(dst) {
                            self.val_type_strs.insert(*dst, dn.clone());
                            ch = true;
                        }
                        if let Some(k) = classify_type_name_str(
                            &dn,
                            alias_bases,
                            records,
                            record_names,
                            enum_names,
                        ) {
                            ch |= self.upgrade_val_kind(*dst, k);
                            resolved_dyn = true;
                        }
                    }
                    if !resolved_dyn && dm.returns_rc {
                        ch |= self.upgrade_val_kind(*dst, MirValKind::AnyRc);
                        resolved_dyn = true;
                    }
                }
                if !resolved_dyn && *ty != MirType::Any {
                    let k = if *ty == MirType::Text {
                        MirValKind::Text
                    } else {
                        MirValKind::Scalar(*ty)
                    };
                    ch |= self.upgrade_val_kind(*dst, k);
                }
            }
            _ => {}
        }
        ch
    }

    #[allow(clippy::too_many_arguments)]
    fn propagate_call_ret(
        &mut self,
        dst: MirVal,
        callee: &str,
        args: &[MirVal],
        ty: MirType,
        alias_bases: &BTreeMap<String, TypeExpr>,
        records: &BTreeMap<String, RecordLayout>,
        record_names: &BTreeSet<String>,
        enum_names: &BTreeSet<String>,
        fn_metas: &BTreeMap<String, FnMeta>,
        extern_fns: &BTreeMap<String, ExternFnDecl>,
        vtable_ifaces: &BTreeMap<String, String>,
    ) -> bool {
        let mut ch = false;
        if callee == "list_filled" && args.len() == 2 {
            let elem_is_f32 = match self.val_kinds.get(&dst) {
                Some(MirValKind::List {
                    elem_ty_name: Some(et),
                    ..
                }) => resolve_type_name_str(et, alias_bases) == "Float32",
                Some(MirValKind::FixedArray(meta)) => meta.elem_mir_ty == MirType::Float32,
                _ => false,
            };
            if elem_is_f32 {
                ch |= self.coerce_const_float_to_f32(args[1]);
            }
            if !matches!(
                self.val_kinds.get(&dst),
                Some(
                    MirValKind::List {
                        elem_ty_name: Some(_),
                        ..
                    } | MirValKind::FixedArray(_)
                )
            ) {
                if let Some(ets) = self.val_type_strs.get(&args[1]).cloned() {
                    let elem_is_rc = classify_type_name_str(
                        &ets,
                        alias_bases,
                        records,
                        record_names,
                        enum_names,
                    )
                    .is_some_and(|k| k.is_rc());
                    if !self.val_type_strs.contains_key(&dst) {
                        self.val_type_strs.insert(dst, format!("List[{}]", ets));
                        ch = true;
                    }
                    ch |= self.upgrade_val_kind(
                        dst,
                        MirValKind::List {
                            elem_ty_name: Some(ets),
                            elem_is_rc,
                        },
                    );
                } else {
                    let elem_is_rc = self.is_val_rc(args[1]);
                    ch |= self.upgrade_val_kind(
                        dst,
                        MirValKind::List {
                            elem_ty_name: None,
                            elem_is_rc,
                        },
                    );
                }
            }
            return ch;
        }
        if matches!(callee, "push" | "list_push") && args.len() == 2 {
            if let Some(MirValKind::List {
                elem_ty_name: Some(et),
                ..
            }) = self.val_kinds.get(&args[0]).cloned()
                && resolve_type_name_str(&et, alias_bases) == "Float32"
            {
                ch |= self.coerce_const_float_to_f32(args[1]);
            }
            if matches!(
                self.val_kinds.get(&args[0]),
                None | Some(MirValKind::Scalar(MirType::Any))
                    | Some(MirValKind::AnyRc)
                    | Some(MirValKind::List {
                        elem_ty_name: None,
                        ..
                    })
            ) {
                let new_k = if let Some(ets) = self.val_type_strs.get(&args[1]).cloned() {
                    let elem_is_rc = classify_type_name_str(
                        &ets,
                        alias_bases,
                        records,
                        record_names,
                        enum_names,
                    )
                    .is_some_and(|k| k.is_rc());
                    MirValKind::List {
                        elem_ty_name: Some(ets),
                        elem_is_rc,
                    }
                } else {
                    MirValKind::List {
                        elem_ty_name: None,
                        elem_is_rc: self.is_val_rc(args[1]),
                    }
                };
                ch |= self.upgrade_val_kind(args[0], new_k.clone());
                if let Some(ln) = self.load_local_names.get(&args[0]).cloned() {
                    ch |= self.upgrade_slot_kind(&ln, new_k);
                }
            }
        }
        if callee == "__box_dyn" && args.len() == 3 {
            if let Some(vsym) = self.const_texts.get(&args[1])
                && let Some(iface) = vtable_ifaces.get(vsym)
            {
                return ch
                    | self.upgrade_val_kind(
                        dst,
                        MirValKind::DynBox {
                            iface: iface.clone(),
                        },
                    );
            }
            return ch | self.upgrade_val_kind(dst, MirValKind::OpaqueRc);
        }
        if callee == "__make_closure" && args.len() >= 2 {
            let ret_ty = self
                .const_texts
                .get(&args[0])
                .and_then(|csym| fn_metas.get(csym))
                .and_then(|m| m.ret_ty.as_ref())
                .map(|rt| rt.display_name());
            return ch | self.upgrade_val_kind(dst, MirValKind::Closure { ret_ty });
        }
        if matches!(callee, "__call_closure" | "<indirect>") && !args.is_empty() {
            if let Some(MirValKind::Closure { ret_ty: Some(rt) }) =
                self.val_kinds.get(&args[0]).cloned()
            {
                if !self.val_type_strs.contains_key(&dst) {
                    self.val_type_strs.insert(dst, rt.clone());
                    ch = true;
                }
                if let Some(k) =
                    classify_type_name_str(&rt, alias_bases, records, record_names, enum_names)
                {
                    return ch | self.upgrade_val_kind(dst, k);
                }
            }
            if let Some(ts) = self.val_type_strs.get(&args[0]).cloned() {
                let resolved = resolve_type_name_str(&ts, alias_bases);
                if let Some(rt) = super::types::parse_fn_ret_type_str(&resolved) {
                    if !self.val_type_strs.contains_key(&dst) {
                        self.val_type_strs.insert(dst, rt.clone());
                        ch = true;
                    }
                    if let Some(k) = classify_type_name_str(
                        &rt,
                        alias_bases,
                        records,
                        record_names,
                        enum_names,
                    ) {
                        return ch | self.upgrade_val_kind(dst, k);
                    }
                }
            }
            return ch;
        }
        if callee == "__cell_new" && !args.is_empty() {
            let elem_is_rc = self.is_val_rc(args[0]);
            if let Some(ets) = self.val_type_strs.get(&args[0]).cloned()
                && !self.val_type_strs.contains_key(&dst)
            {
                self.val_type_strs.insert(dst, format!("Cell[{}]", ets));
                ch = true;
            }
            return ch | self.upgrade_val_kind(dst, MirValKind::Cell { elem_is_rc });
        }
        if matches!(callee, "__cell_get" | "mutex_get") && args.len() == 1 {
            if let Some(ts) = self.val_type_strs.get(&args[0]).cloned() {
                let res = resolve_type_name_str(&ts, alias_bases);
                if let Some(inner) = res
                    .strip_prefix("Mutex[")
                    .or_else(|| res.strip_prefix("Cell["))
                    .and_then(|s| s.strip_suffix(']'))
                {
                    let inner_s = inner.trim().to_string();
                    if !self.val_type_strs.contains_key(&dst) {
                        self.val_type_strs.insert(dst, inner_s.clone());
                        ch = true;
                    }
                    if let Some(k) = classify_type_name_str(
                        &inner_s,
                        alias_bases,
                        records,
                        record_names,
                        enum_names,
                    ) {
                        return ch | self.upgrade_val_kind(dst, k);
                    }
                }
            }
            if matches!(
                self.val_kinds.get(&args[0]),
                Some(MirValKind::Cell { elem_is_rc: true })
            ) {
                return ch | self.upgrade_val_kind(dst, MirValKind::AnyRc);
            }
            return ch;
        }
        if matches!(callee, "chan_recv" | "chan_try_recv") && args.len() == 1 {
            if let Some(ts) = self.val_type_strs.get(&args[0]).cloned() {
                let res = resolve_type_name_str(&ts, alias_bases);
                if let Some(inner) = res
                    .strip_prefix("Channel[")
                    .and_then(|s| s.strip_suffix(']'))
                    && !self.val_type_strs.contains_key(&dst)
                {
                    self.val_type_strs
                        .insert(dst, format!("Option[{}]", inner.trim()));
                    ch = true;
                }
            }
            return ch
                | self.upgrade_val_kind(
                    dst,
                    MirValKind::Enum {
                        name: "Option".to_string(),
                    },
                );
        }
        if callee == "weak_new" && args.len() == 1 {
            if let Some(ts) = self.val_type_strs.get(&args[0]).cloned()
                && !self.val_type_strs.contains_key(&dst)
            {
                self.val_type_strs.insert(dst, format!("Weak[{}]", ts));
                ch = true;
            }
            return ch | self.upgrade_val_kind(dst, MirValKind::OpaqueRc);
        }
        if callee == "weak_upgrade" && args.len() == 1 {
            if let Some(ts) = self.val_type_strs.get(&args[0]).cloned() {
                let res = resolve_type_name_str(&ts, alias_bases);
                if let Some(inner) = res.strip_prefix("Weak[").and_then(|s| s.strip_suffix(']'))
                    && !self.val_type_strs.contains_key(&dst)
                {
                    self.val_type_strs
                        .insert(dst, format!("Option[{}]", inner.trim()));
                    ch = true;
                }
            }
            return ch
                | self.upgrade_val_kind(
                    dst,
                    MirValKind::Enum {
                        name: "Option".to_string(),
                    },
                );
        }
        if callee == "rc_freeze_immortal" && args.len() == 1 {
            if let Some(ts) = self.val_type_strs.get(&args[0]).cloned()
                && !self.val_type_strs.contains_key(&dst)
            {
                self.val_type_strs.insert(dst, ts);
                ch = true;
            }
            if let Some(ak) = self.val_kinds.get(&args[0]).cloned() {
                return ch | self.upgrade_val_kind(dst, ak);
            }
            return ch;
        }
        if matches!(callee, "future_poll" | "weak_is_alive" | "rc_is_immortal") {
            return ch | self.upgrade_val_kind(dst, MirValKind::Scalar(MirType::Bool));
        }
        if callee == "future_wait_hint" {
            return ch | self.upgrade_val_kind(dst, MirValKind::Scalar(MirType::Int));
        }
        if matches!(callee, "text_eq" | "text_cmp" | "str_concat") && args.len() == 2 {
            for &side in &args[..2] {
                if matches!(
                    self.val_kinds.get(&side),
                    None | Some(MirValKind::Scalar(MirType::Any)) | Some(MirValKind::AnyRc)
                ) {
                    ch |= self.upgrade_val_kind(side, MirValKind::Text);
                }
            }
        }
        if callee == "len" && args.len() == 1 {
            if matches!(
                self.val_kinds.get(&args[0]),
                None | Some(MirValKind::Scalar(MirType::Any))
            ) {
                ch |= self.upgrade_val_kind(args[0], MirValKind::AnyRc);
            }
            return ch | self.upgrade_val_kind(dst, MirValKind::Scalar(MirType::Int));
        }
        if callee == "__mir_to_f16" {
            if !self.val_type_strs.contains_key(&dst) {
                self.val_type_strs.insert(dst, "Float16".to_string());
                ch = true;
            }
            return ch | self.upgrade_val_kind(dst, MirValKind::Scalar(MirType::UInt16));
        }
        if callee == "__mir_to_bf16" {
            if !self.val_type_strs.contains_key(&dst) {
                self.val_type_strs.insert(dst, "BFloat16".to_string());
                ch = true;
            }
            return ch | self.upgrade_val_kind(dst, MirValKind::Scalar(MirType::UInt16));
        }
        if matches!(callee, "__mir_f16_to_f64" | "__mir_bf16_to_f64") {
            return ch | self.upgrade_val_kind(dst, MirValKind::Scalar(MirType::Float));
        }
        if matches!(
            callee,
            "gpu_exp"
                | "gpu_log"
                | "gpu_sqrt"
                | "gpu_rsqrt"
                | "gpu_sin"
                | "gpu_cos"
                | "gpu_tanh"
                | "gpu_abs"
                | "gpu_floor"
                | "gpu_ceil"
                | "gpu_fma"
                | "gpu_pow"
                | "gpu_min"
                | "gpu_max"
                | "int_to_f32"
                | "u64_to_f32"
                | "float_to_f32"
                | "__mir_to_f32"
                | "f32_from_bits"
                | "Float32.from_bits"
                | "parse_f32"
                | "Float32.parse_lossy"
        ) {
            if callee.starts_with("gpu_") {
                for a in args {
                    ch |= self.coerce_const_float_to_f32(*a);
                }
            }
            return ch | self.upgrade_val_kind(dst, MirValKind::Scalar(MirType::Float32));
        }
        if matches!(callee, "f32_to_f64" | "f32_to_bits" | "f32_to_text" | "f32_to_int") {
            if let Some(&a0) = args.first() {
                ch |= self.coerce_const_float_to_f32(a0);
            }
            if callee == "f32_to_text" {
                return ch | self.upgrade_val_kind(dst, MirValKind::Text);
            }
            if callee == "f32_to_f64" {
                return ch | self.upgrade_val_kind(dst, MirValKind::Scalar(MirType::Float));
            }
        }
        if let Some(meta) = fn_metas.get(callee) {
            for (pt, a) in meta.param_tys.iter().zip(args.iter()) {
                if resolve_type_name_str(&pt.display_name(), alias_bases) == "Float32" {
                    ch |= self.coerce_const_float_to_f32(*a);
                }
            }
        }
        if let Some(ef) = extern_fns.get(callee) {
            for (p, a) in ef.params.iter().zip(args.iter()) {
                if resolve_type_name_str(&p.ty.display_name(), alias_bases) == "Float32" {
                    ch |= self.coerce_const_float_to_f32(*a);
                }
            }
        }
        if matches!(callee, "ptr_of" | "mut_ptr_of") && args.len() == 1 {
            if !self.val_type_strs.contains_key(&dst) {
                let pointee = match self.val_kinds.get(&args[0]) {
                    Some(MirValKind::FixedArray(meta)) => Some(meta.elem_ty_name.clone()),
                    Some(MirValKind::Record { name, .. }) => Some(name.clone()),
                    Some(MirValKind::Bytes | MirValKind::Text) => Some("UInt8".to_string()),
                    _ => self.val_type_strs.get(&args[0]).cloned(),
                };
                if let Some(p) = pointee {
                    self.val_type_strs.insert(dst, format!("MutPtr[{}]", p));
                    ch = true;
                }
            }
            return ch | self.upgrade_val_kind(dst, MirValKind::Scalar(MirType::Int));
        }
        if matches!(callee, "__ptr_add" | "wrapping_add" | "wrapping_sub") && !args.is_empty() {
            if !self.val_type_strs.contains_key(&dst)
                && let Some(pts) = self.val_type_strs.get(&args[0]).cloned()
                && (callee == "__ptr_add" || pts.starts_with("Ptr[") || pts.starts_with("MutPtr["))
            {
                self.val_type_strs.insert(dst, pts);
                ch = true;
            }
            if callee == "__ptr_add" {
                return ch | self.upgrade_val_kind(dst, MirValKind::Scalar(MirType::Int));
            }
        }
        if matches!(callee, "ptr_read" | "volatile_read") && args.len() == 1 {
            if let Some(pts) = self.val_type_strs.get(&args[0]).cloned() {
                let res = resolve_type_name_str(&pts, alias_bases);
                if let Some(inner) = res
                    .strip_prefix("Ptr[")
                    .or_else(|| res.strip_prefix("MutPtr["))
                    .and_then(|s| s.strip_suffix(']'))
                {
                    let inner_s = inner.trim().to_string();
                    if !self.val_type_strs.contains_key(&dst) {
                        self.val_type_strs.insert(dst, inner_s.clone());
                        ch = true;
                    }
                    if let Some(k) = classify_type_name_str(
                        &inner_s,
                        alias_bases,
                        records,
                        record_names,
                        enum_names,
                    ) {
                        return ch | self.upgrade_val_kind(dst, k);
                    }
                }
            }
        }
        if matches!(
            callee,
            "push"
                | "list_push"
                | "list_pop_shrink"
                | "list_clear"
                | "list_extend"
                | "list_slice"
                | "__mir_slice"
        ) && !args.is_empty()
        {
            if let Some(ts) = self.val_type_strs.get(&args[0]).cloned()
                && !self.val_type_strs.contains_key(&dst)
            {
                self.val_type_strs.insert(dst, ts);
                ch = true;
            }
            if let Some(ak) = self.val_kinds.get(&args[0]).cloned() {
                return ch | self.upgrade_val_kind(dst, ak);
            }
        }
        if matches!(
            callee,
            "__taut_async_alloc" | "yield_val" | "async_task" | "__taut_async_take_owned"
        ) {
            if callee == "__taut_async_take_owned" && !args.is_empty() {
                if let Some(ts) = self.val_type_strs.get(&args[0]).cloned()
                    && !self.val_type_strs.contains_key(&dst)
                {
                    self.val_type_strs.insert(dst, ts);
                    ch = true;
                }
                if let Some(ak) = self.val_kinds.get(&args[0]).cloned() {
                    return ch | self.upgrade_val_kind(dst, ak);
                }
                return ch | self.upgrade_val_kind(dst, MirValKind::AnyRc);
            }
            if callee == "async_task" && !args.is_empty() {
                if let Some(ts) = self.val_type_strs.get(&args[0]).cloned()
                    && !self.val_type_strs.contains_key(&dst)
                {
                    let res = resolve_type_name_str(&ts, alias_bases);
                    let fts = if res.starts_with("Future[") {
                        res
                    } else {
                        format!("Future[{}]", res)
                    };
                    self.val_type_strs.insert(dst, fts);
                    ch = true;
                }
                if let Some(fk @ MirValKind::Future { .. }) = self.val_kinds.get(&args[0]).cloned()
                {
                    return ch | self.upgrade_val_kind(dst, fk);
                }
            }
            let inner_ty = if matches!(callee, "yield_val" | "async_task") && !args.is_empty() {
                self.val_type_strs.get(&args[0]).cloned()
            } else {
                None
            };
            return ch | self.upgrade_val_kind(dst, MirValKind::Future { inner_ty });
        }
        if matches!(callee, "block_on" | "future_result") && args.len() == 1 {
            if let Some(MirValKind::Future { inner_ty: Some(it) }) =
                self.val_kinds.get(&args[0]).cloned()
            {
                if !self.val_type_strs.contains_key(&dst) {
                    self.val_type_strs.insert(dst, it.clone());
                    ch = true;
                }
                if let Some(k) =
                    classify_type_name_str(&it, alias_bases, records, record_names, enum_names)
                {
                    return ch | self.upgrade_val_kind(dst, k);
                }
            }
        }
        if callee == "c_call_ptr_pair" {
            return ch
                | self.upgrade_val_kind(
                    dst,
                    MirValKind::Tuple {
                        elem_is_rc: vec![false, false],
                    },
                );
        }
        if let Some(meta) = fn_metas.get(callee) {
            if let Some(rt) = &meta.ret_ty {
                let dn = rt.display_name();
                if !self.val_type_strs.contains_key(&dst) {
                    self.val_type_strs.insert(dst, dn.clone());
                    ch = true;
                }
                if let Some(k) =
                    classify_type_name_str(&dn, alias_bases, records, record_names, enum_names)
                {
                    return ch | self.upgrade_val_kind(dst, k);
                }
            }
            if meta.returns_rc {
                return ch | self.upgrade_val_kind(dst, MirValKind::AnyRc);
            }
        }
        if let Some(ef) = extern_fns.get(callee)
            && let Some(rt) = &ef.ret_ty
        {
            let dn = rt.display_name();
            if !self.val_type_strs.contains_key(&dst) {
                self.val_type_strs.insert(dst, dn.clone());
                ch = true;
            }
            if let Some(k) =
                classify_type_name_str(&dn, alias_bases, records, record_names, enum_names)
            {
                return ch | self.upgrade_val_kind(dst, k);
            }
        }
        if let Some(spec) = CORE_SYSCALLS.iter().find(|s| s.taut_name == callee) {
            if spec.ret_ty != "Any" {
                if !self.val_type_strs.contains_key(&dst) {
                    self.val_type_strs.insert(dst, spec.ret_ty.to_string());
                    ch = true;
                }
                if let Some(k) = classify_type_name_str(
                    spec.ret_ty,
                    alias_bases,
                    records,
                    record_names,
                    enum_names,
                ) {
                    return ch | self.upgrade_val_kind(dst, k);
                }
            }
            if spec.returns_rc {
                return ch | self.upgrade_val_kind(dst, MirValKind::AnyRc);
            }
        }
        if ty != MirType::Any {
            let k = if ty == MirType::Text {
                MirValKind::Text
            } else {
                MirValKind::Scalar(ty)
            };
            return ch | self.upgrade_val_kind(dst, k);
        }
        ch
    }
}
