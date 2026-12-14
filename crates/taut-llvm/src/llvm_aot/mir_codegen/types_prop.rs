//! Fixed-Point MIR Instruction Type Propagation (`propagate_inst`).

use super::super::*;
use super::types::{
    ListFlatKind, MirFnTypeTable, MirValKind, classify_list_elem_str, classify_type_name_str,
    compute_flat_pod_layout, is_pod_record_layout, resolve_type_name_str,
    split_top_level_type_args,
};
use std::collections::{BTreeMap, BTreeSet};
use taut_mir::{MirInst, MirType, MirVal};

impl MirFnTypeTable {
    pub(super) fn propagate_inst(
        &mut self,
        bb_id: u32,
        inst: &MirInst,
        block_enum_variant: &BTreeMap<(u32, MirVal), String>,
        block_local_enum_variant: &BTreeMap<(u32, String), String>,
        alias_bases: &BTreeMap<String, TypeExpr>,
        records: &BTreeMap<String, LlvmRecordLayout>,
        record_names: &BTreeSet<String>,
        enum_names: &BTreeSet<String>,
        enum_variants: &BTreeMap<String, LlvmEnumVariantLayout>,
        fn_metas: &BTreeMap<String, LlvmFnMeta>,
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
                // Back-propagate known slot type (e.g. from `let mw Middleware = __closure_get(...)`
                // or annotated `var xs List[T] = []`) into untyped/generic `val`!
                if let Some(sk) = self.slot_kinds.get(name).cloned() {
                    if let (
                        MirValKind::FixedArray(sm),
                        Some(MirValKind::FixedArray(vm)),
                    ) = (&sk, self.val_kinds.get(val))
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
                        (MirValKind::List { elem_ty_name: Some(_), .. }, None | Some(MirValKind::List { elem_ty_name: None, .. }) | Some(MirValKind::AnyRc)) => true,
                        (_, None | Some(MirValKind::Scalar(MirType::Any)) | Some(MirValKind::AnyRc))
                            if sk.is_rc() => true,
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
                            } else if let Some(MirValKind::List {
                                elem_ty_name: Some(et),
                                flat,
                            }) = classify_type_name_str(
                                &fdn,
                                alias_bases,
                                records,
                                record_names,
                                enum_names,
                            ) && matches!(
                                self.val_kinds.get(fval),
                                None | Some(MirValKind::List { elem_ty_name: None, .. })
                                    | Some(MirValKind::AnyRc)
                            ) {
                                ch |= self.upgrade_val_kind(
                                    *fval,
                                    MirValKind::List {
                                        elem_ty_name: Some(et),
                                        flat,
                                    },
                                );
                            }
                        }
                    }
                }
                let is_c = records
                    .get(record)
                    .is_some_and(|lay| lay.c_layout.is_some());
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
                {
                    let fdn = fl.ty.display_name();
                    if resolve_type_name_str(&fdn, alias_bases) == "Float32" {
                        ch |= self.coerce_const_float_to_f32(*val);
                    } else if let Some(MirValKind::List {
                        elem_ty_name: Some(et),
                        flat,
                    }) = classify_type_name_str(
                        &fdn,
                        alias_bases,
                        records,
                        record_names,
                        enum_names,
                    ) && matches!(
                        self.val_kinds.get(val),
                        None | Some(MirValKind::List { elem_ty_name: None, .. })
                            | Some(MirValKind::AnyRc)
                    ) {
                        ch |= self.upgrade_val_kind(
                            *val,
                            MirValKind::List {
                                elem_ty_name: Some(et),
                                flat,
                            },
                        );
                    }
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
                    } else if enum_name == "Result" && fields.len() == 1 {
                        if let Some(ts) = self.val_type_strs.get(&fields[0]).cloned() {
                            if variant == "Ok" {
                                self.val_type_strs.insert(*dst, format!("Result[{}, Any]", ts));
                                ch = true;
                            } else if variant == "Err" {
                                self.val_type_strs.insert(*dst, format!("Result[Any, {}]", ts));
                                ch = true;
                            }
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
                let matched_variant: Option<&str> = block_enum_variant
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
                    } else if let Some(en) = enum_name_opt.as_deref() {
                        let mut uniq: Option<String> = None;
                        let mut ambig = false;
                        for (k, vl) in enum_variants {
                            if vl.enum_name == en
                                && k.contains('.')
                                && let Some(pt) = vl.payload_tys.get(*index)
                            {
                                let dn = pt.display_name();
                                match &uniq {
                                    None => uniq = Some(dn),
                                    Some(prev) if prev == &dn => {}
                                    Some(_) => {
                                        ambig = true;
                                        break;
                                    }
                                }
                            }
                        }
                        if !ambig {
                            payload_ty_str = uniq;
                        }
                    }
                }
                if let Some(pt) = payload_ty_str {
                    if !self.val_type_strs.contains_key(dst) {
                        self.val_type_strs.insert(*dst, pt.clone());
                        ch = true;
                    }
                    if let Some(k) =
                        classify_type_name_str(&pt, alias_bases, records, record_names, enum_names)
                    {
                        ch |= self.upgrade_val_kind(*dst, k);
                    }
                } else if !self.val_kinds.contains_key(dst) && *ty != MirType::Any {
                    let k = if *ty == MirType::Text {
                        MirValKind::Text
                    } else {
                        MirValKind::Scalar(*ty)
                    };
                    ch |= self.upgrade_val_kind(*dst, k);
                }
            }
            MirInst::AllocTuple { dst, elems } => {
                let elem_is_rc: Vec<bool> = elems
                    .iter()
                    .map(|el| self.val_kinds.get(el).is_some_and(MirValKind::is_rc))
                    .collect();
                let elem_strs: Vec<String> = elems
                    .iter()
                    .map(|el| {
                        if let Some(ts) = self.val_type_strs.get(el)
                            && !ts.is_empty()
                            && ts != "Any"
                        {
                            return ts.clone();
                        }
                        match self.val_kinds.get(el) {
                            Some(MirValKind::Text) => "Text".to_string(),
                            Some(MirValKind::Bytes) => "Bytes".to_string(),
                            Some(MirValKind::Record { name, .. }) if !name.is_empty() => name.clone(),
                            Some(MirValKind::Enum { name }) if !name.is_empty() => name.clone(),
                            Some(MirValKind::List {
                                elem_ty_name: Some(et),
                                ..
                            }) => format!("List[{}]", et),
                            Some(MirValKind::Scalar(mt)) => match mt {
                                MirType::Int => "Int".to_string(),
                                MirType::Int8 => "Int8".to_string(),
                                MirType::Int16 => "Int16".to_string(),
                                MirType::Int32 => "Int32".to_string(),
                                MirType::UInt8 => "UInt8".to_string(),
                                MirType::UInt16 => "UInt16".to_string(),
                                MirType::UInt32 => "UInt32".to_string(),
                                MirType::UInt64 => "UInt64".to_string(),
                                MirType::Float => "Float".to_string(),
                                MirType::Float32 => "Float32".to_string(),
                                MirType::Bool => "Bool".to_string(),
                                _ => "Any".to_string(),
                            },
                            _ => "Any".to_string(),
                        }
                    })
                    .collect();
                if elem_strs.iter().any(|s| s != "Any") {
                    let new_ts = format!("({})", elem_strs.join(", "));
                    let new_anys = elem_strs.iter().filter(|s| s.as_str() == "Any").count();
                    let should_update = match self.val_type_strs.get(dst) {
                        None => true,
                        Some(cur) if cur != &new_ts => {
                            let cur_anys = cur
                                .strip_prefix('(')
                                .and_then(|x| x.strip_suffix(')'))
                                .map(|inner| {
                                    split_top_level_type_args(inner)
                                        .iter()
                                        .filter(|s| s.as_str() == "Any")
                                        .count()
                                })
                                .unwrap_or(usize::MAX);
                            new_anys < cur_anys
                        }
                        _ => false,
                    };
                    if should_update {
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
                    _ => {
                        ch |= self.upgrade_val_kind(*dst, new_kind);
                    }
                }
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
                    {
                        let parts = split_top_level_type_args(inner);
                        if let Some(et) = parts.get(*index)
                            && et != "Any"
                        {
                            if !self
                                .val_type_strs
                                .get(dst)
                                .is_some_and(|s| !s.is_empty() && s != "Any")
                            {
                                self.val_type_strs.insert(*dst, et.clone());
                                ch = true;
                            }
                            if let Some(k) = classify_type_name_str(
                                et,
                                alias_bases,
                                records,
                                record_names,
                                enum_names,
                            ) {
                                ch |= self.upgrade_val_kind(*dst, k);
                            }
                        }
                    }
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
                            let flat = classify_list_elem_str(
                                &ets,
                                alias_bases,
                                records,
                                record_names,
                                enum_names,
                            );
                            ch |= self.upgrade_val_kind(
                                *dst,
                                MirValKind::List {
                                    elem_ty_name: Some(ets),
                                    flat,
                                },
                            );
                        } else if let Some(fk) = self.val_kinds.get(first).cloned() {
                            let flat = match &fk {
                                MirValKind::Simd {
                                    kind,
                                    llvm_vec_ty,
                                    elem_bytes,
                                    flat_tag,
                                } => ListFlatKind::Simd {
                                    llvm_vec_ty,
                                    elem_bytes: *elem_bytes,
                                    flat_tag: *flat_tag,
                                    kind: *kind,
                                },
                                MirValKind::Scalar(MirType::Int16) => {
                                    ListFlatKind::Scalar2 { is_signed: true }
                                }
                                MirValKind::Scalar(MirType::UInt16) => {
                                    ListFlatKind::Scalar2 { is_signed: false }
                                }
                                MirValKind::Scalar(MirType::Int32) => {
                                    ListFlatKind::Scalar4 { is_signed: true }
                                }
                                MirValKind::Scalar(MirType::UInt32 | MirType::Float32) => {
                                    ListFlatKind::Scalar4 { is_signed: false }
                                }
                                MirValKind::Record { name, is_c_struct: false }
                                    if records.get(name).is_some_and(is_pod_record_layout) =>
                                {
                                    ListFlatKind::Pod {
                                        record_name: name.clone(),
                                        layout: compute_flat_pod_layout(
                                            &records[name],
                                            alias_bases,
                                        ),
                                    }
                                }
                                k if k.is_rc() => ListFlatKind::RcPtr,
                                _ => ListFlatKind::Prim64,
                            };
                            ch |= self.upgrade_val_kind(
                                *dst,
                                MirValKind::List {
                                    elem_ty_name: None,
                                    flat,
                                },
                            );
                        } else {
                            ch |= self.upgrade_val_kind(
                                *dst,
                                MirValKind::List {
                                    elem_ty_name: None,
                                    flat: ListFlatKind::Prim64,
                                },
                            );
                        }
                    } else {
                        ch |= self.upgrade_val_kind(
                            *dst,
                            MirValKind::List {
                                elem_ty_name: None,
                                flat: ListFlatKind::Prim64,
                            },
                        );
                    }
                }
            }
            MirInst::LoadIndex { dst, target, .. } => {
                match self.val_kinds.get(target).cloned() {
                    Some(MirValKind::Bytes) => {
                        ch |= self.upgrade_val_kind(*dst, MirValKind::Scalar(MirType::UInt8));
                    }
                    Some(MirValKind::FixedArray(meta)) => {
                        ch |= self.upgrade_val_kind(*dst, MirValKind::Scalar(meta.elem_mir_ty));
                    }
                    Some(MirValKind::List { elem_ty_name, flat }) => {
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
                        } else {
                            let k = match flat {
                                ListFlatKind::Simd {
                                    llvm_vec_ty,
                                    elem_bytes,
                                    flat_tag,
                                    kind,
                                } => MirValKind::Simd {
                                    kind,
                                    llvm_vec_ty,
                                    elem_bytes,
                                    flat_tag,
                                },
                                ListFlatKind::Pod { record_name, .. } => MirValKind::Record {
                                    name: record_name,
                                    is_c_struct: false,
                                },
                                ListFlatKind::Scalar2 { is_signed } => MirValKind::Scalar(
                                    if is_signed { MirType::Int16 } else { MirType::UInt16 },
                                ),
                                ListFlatKind::Scalar4 { is_signed } => MirValKind::Scalar(
                                    if is_signed { MirType::Int32 } else { MirType::UInt32 },
                                ),
                                ListFlatKind::RcPtr => MirValKind::AnyRc,
                                ListFlatKind::Prim64 => MirValKind::Scalar(MirType::Int),
                            };
                            ch |= self.upgrade_val_kind(*dst, k);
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
            MirInst::UnaryOp { dst, op, operand, ty } => {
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
            MirInst::CastInt { dst, bits, signed, .. } => {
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
}
