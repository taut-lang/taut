//! Fixed-Point MIR Call / Builtin Return Type Propagation (`propagate_call_ret`).

use super::super::*;
use super::types::{
    ListFlatKind, MirFnTypeTable, MirValKind, classify_list_elem_str, classify_type_name_str,
    compute_flat_pod_layout, is_pod_record_layout, resolve_type_name_str, simd_info_by_name,
};
use std::collections::{BTreeMap, BTreeSet};
use taut_mir::{MirType, MirVal};

impl MirFnTypeTable {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn propagate_call_ret(
        &mut self,
        dst: MirVal,
        callee: &str,
        args: &[MirVal],
        ty: MirType,
        alias_bases: &BTreeMap<String, TypeExpr>,
        records: &BTreeMap<String, LlvmRecordLayout>,
        record_names: &BTreeSet<String>,
        enum_names: &BTreeSet<String>,
        fn_metas: &BTreeMap<String, LlvmFnMeta>,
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
                    let flat = classify_list_elem_str(
                        &ets,
                        alias_bases,
                        records,
                        record_names,
                        enum_names,
                    );
                    let list_ts = format!("List[{}]", ets);
                    if !self.val_type_strs.contains_key(&dst) {
                        self.val_type_strs.insert(dst, list_ts);
                        ch = true;
                    }
                    ch |= self.upgrade_val_kind(
                        dst,
                        MirValKind::List {
                            elem_ty_name: Some(ets),
                            flat,
                        },
                    );
                } else if let Some(fk) = self.val_kinds.get(&args[1]).cloned() {
                    let (ets_opt, flat) = match &fk {
                        MirValKind::Simd {
                            kind,
                            llvm_vec_ty,
                            elem_bytes,
                            flat_tag,
                        } => (
                            None,
                            ListFlatKind::Simd {
                                llvm_vec_ty,
                                elem_bytes: *elem_bytes,
                                flat_tag: *flat_tag,
                                kind: *kind,
                            },
                        ),
                        MirValKind::Scalar(MirType::Int16) => {
                            (Some("Int16".into()), ListFlatKind::Scalar2 { is_signed: true })
                        }
                        MirValKind::Scalar(MirType::UInt16) => {
                            (Some("UInt16".into()), ListFlatKind::Scalar2 { is_signed: false })
                        }
                        MirValKind::Scalar(MirType::Int32) => {
                            (Some("Int32".into()), ListFlatKind::Scalar4 { is_signed: true })
                        }
                        MirValKind::Scalar(MirType::UInt32) => {
                            (Some("UInt32".into()), ListFlatKind::Scalar4 { is_signed: false })
                        }
                        MirValKind::Scalar(MirType::Float32) => {
                            (Some("Float32".into()), ListFlatKind::Scalar4 { is_signed: false })
                        }
                        MirValKind::Record {
                            name,
                            is_c_struct: false,
                        } if records.get(name).is_some_and(is_pod_record_layout) => (
                            Some(name.clone()),
                            ListFlatKind::Pod {
                                record_name: name.clone(),
                                layout: compute_flat_pod_layout(&records[name], alias_bases),
                            },
                        ),
                        k if k.is_rc() => (None, ListFlatKind::RcPtr),
                        _ => (None, ListFlatKind::Prim64),
                    };
                    ch |= self.upgrade_val_kind(
                        dst,
                        MirValKind::List {
                            elem_ty_name: ets_opt,
                            flat,
                        },
                    );
                } else {
                    ch |= self.upgrade_val_kind(
                        dst,
                        MirValKind::List {
                            elem_ty_name: None,
                            flat: ListFlatKind::Prim64,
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
                let elem_list_kind: Option<(Option<String>, ListFlatKind)> =
                    if let Some(ets) = self.val_type_strs.get(&args[1]).cloned()
                        && classify_type_name_str(
                            &ets,
                            alias_bases,
                            records,
                            record_names,
                            enum_names,
                        )
                        .is_some()
                    {
                        let flat = classify_list_elem_str(
                            &ets,
                            alias_bases,
                            records,
                            record_names,
                            enum_names,
                        );
                        Some((Some(ets), flat))
                    } else if let Some(ek) = self.val_kinds.get(&args[1]).cloned() {
                        let flat = match &ek {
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
                            MirValKind::Record {
                                name,
                                is_c_struct: false,
                            } if records.get(name).is_some_and(is_pod_record_layout) => {
                                ListFlatKind::Pod {
                                    record_name: name.clone(),
                                    layout: compute_flat_pod_layout(&records[name], alias_bases),
                                }
                            }
                            k if k.is_rc() => ListFlatKind::RcPtr,
                            _ => ListFlatKind::Prim64,
                        };
                        Some((None, flat))
                    } else {
                        None
                    };
                if let Some((elem_ty_name, flat)) = elem_list_kind {
                    let lk = MirValKind::List { elem_ty_name, flat };
                    ch |= self.upgrade_val_kind(args[0], lk.clone());
                    if let Some(ln) = self.load_local_names.get(&args[0]).cloned() {
                        ch |= self.upgrade_slot_kind(&ln, lk);
                    }
                }
            }
        }
        if callee == "list_extend" && args.len() == 2 {
            if matches!(
                self.val_kinds.get(&args[0]),
                None | Some(MirValKind::AnyRc)
                    | Some(MirValKind::List {
                        elem_ty_name: None,
                        ..
                    })
            ) && let Some(bk @ MirValKind::List {
                elem_ty_name: Some(_),
                ..
            }) = self.val_kinds.get(&args[1]).cloned()
            {
                ch |= self.upgrade_val_kind(args[0], bk.clone());
                if let Some(ln) = self.load_local_names.get(&args[0]).cloned() {
                    ch |= self.upgrade_slot_kind(&ln, bk);
                }
            }
        }
        if matches!(
            callee,
            "ptr_of" | "mut_ptr_of" | "__ptr_of" | "Ptr.of" | "MutPtr.of"
        ) && args.len() == 1
        {
            if !self.val_type_strs.contains_key(&dst) {
                let pointee = match self.val_kinds.get(&args[0]) {
                    Some(MirValKind::FixedArray(meta)) => Some(meta.elem_ty_name.clone()),
                    Some(MirValKind::Record { name, .. }) => Some(name.clone()),
                    _ => self.val_type_strs.get(&args[0]).cloned(),
                };
                if let Some(p) = pointee {
                    let pfx = if callee.contains("mut") || callee.contains("Mut") {
                        "MutPtr"
                    } else {
                        "Ptr"
                    };
                    self.val_type_strs.insert(dst, format!("{}[{}]", pfx, p));
                    ch = true;
                }
            }
            return ch | self.upgrade_val_kind(dst, MirValKind::Scalar(MirType::Int));
        }
        if matches!(callee, "__ptr_add" | "ptr_add" | "wrapping_add" | "wrapping_sub") && !args.is_empty() {
            if let Some(pts) = self.val_type_strs.get(&args[0]).cloned()
                && (pts.starts_with("Ptr[") || pts.starts_with("MutPtr["))
                && !self.val_type_strs.contains_key(&dst)
            {
                self.val_type_strs.insert(dst, pts);
                ch = true;
            }
            if matches!(callee, "__ptr_add" | "ptr_add") {
                return ch | self.upgrade_val_kind(dst, MirValKind::Scalar(MirType::Int));
            }
        }
        if callee == "__cell_new" && !args.is_empty() {
            let elem_is_rc = args
                .get(1)
                .and_then(|v| self.const_ints.get(v))
                .is_some_and(|&flag| flag != 0)
                || self.val_kinds.get(&args[0]).is_some_and(MirValKind::is_rc);
            if let Some(ts) = self.val_type_strs.get(&args[0]).cloned()
                && !self.val_type_strs.contains_key(&dst)
            {
                self.val_type_strs.insert(dst, format!("Cell[{}]", ts));
                ch = true;
            }
            return ch | self.upgrade_val_kind(dst, MirValKind::Cell { elem_is_rc });
        }
        if callee == "__cell_set" && args.len() == 2 {
            if self.val_kinds.get(&args[1]).is_some_and(MirValKind::is_rc) {
                ch |= self.upgrade_val_kind(args[0], MirValKind::Cell { elem_is_rc: true });
                if let Some(ln) = self.load_local_names.get(&args[0]).cloned() {
                    ch |= self.upgrade_slot_kind(&ln, MirValKind::Cell { elem_is_rc: true });
                }
            }
            return ch | self.upgrade_val_kind(dst, MirValKind::Scalar(MirType::Int));
        }
        if matches!(callee, "mutex_get" | "__cell_get") && args.len() == 1 {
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
                {
                    if !self.val_type_strs.contains_key(&dst) {
                        self.val_type_strs
                            .insert(dst, format!("Option[{}]", inner.trim()));
                        ch = true;
                    }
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
                if let Some(inner) = res
                    .strip_prefix("Weak[")
                    .and_then(|s| s.strip_suffix(']'))
                {
                    if !self.val_type_strs.contains_key(&dst) {
                        self.val_type_strs
                            .insert(dst, format!("Option[{}]", inner.trim()));
                        ch = true;
                    }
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
                    if let Some(ln) = self.load_local_names.get(&side).cloned()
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
        if matches!(callee, "text_slice" | "byte_at") && !args.is_empty() {
            if matches!(
                self.val_kinds.get(&args[0]),
                None | Some(MirValKind::Scalar(MirType::Any)) | Some(MirValKind::AnyRc)
            ) {
                ch |= self.upgrade_val_kind(args[0], MirValKind::Text);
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
        if matches!(
            callee,
            "gpu_exp" | "gpu_log" | "gpu_sqrt" | "gpu_rsqrt" | "gpu_sin" | "gpu_cos" | "gpu_tanh"
                | "gpu_abs" | "gpu_floor" | "gpu_ceil" | "gpu_fma" | "gpu_pow" | "gpu_min"
                | "gpu_max"
        ) {
            for a in args {
                ch |= self.coerce_const_float_to_f32(*a);
            }
            ch |= self.upgrade_val_kind(dst, MirValKind::Scalar(MirType::Float32));
            return ch;
        }
        if callee == "__mir_to_f16" {
            if !self.val_type_strs.contains_key(&dst) {
                self.val_type_strs.insert(dst, "Float16".to_string());
                ch = true;
            }
            ch |= self.upgrade_val_kind(dst, MirValKind::Scalar(MirType::UInt16));
            return ch;
        }
        if callee == "__mir_to_bf16" {
            if !self.val_type_strs.contains_key(&dst) {
                self.val_type_strs.insert(dst, "BFloat16".to_string());
                ch = true;
            }
            ch |= self.upgrade_val_kind(dst, MirValKind::Scalar(MirType::UInt16));
            return ch;
        }
        if matches!(callee, "__mir_f16_to_f64" | "__mir_bf16_to_f64") {
            ch |= self.upgrade_val_kind(dst, MirValKind::Scalar(MirType::Float));
            return ch;
        }
        if matches!(
            callee,
            "int_to_f32" | "u64_to_f32" | "float_to_f32" | "__mir_to_f32" | "f32_from_bits"
                | "Float32.from_bits" | "parse_f32" | "Float32.parse_lossy"
        ) {
            ch |= self.upgrade_val_kind(dst, MirValKind::Scalar(MirType::Float32));
            return ch;
        }
        if matches!(callee, "f32_to_f64" | "f32_to_bits" | "f32_to_text" | "f32_to_int") {
            if let Some(&a0) = args.first() {
                ch |= self.coerce_const_float_to_f32(a0);
            }
            if callee == "f32_to_text" {
                ch |= self.upgrade_val_kind(dst, MirValKind::Text);
                return ch;
            }
            if callee == "f32_to_f64" {
                ch |= self.upgrade_val_kind(dst, MirValKind::Scalar(MirType::Float));
                return ch;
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
            "push" | "list_push" | "list_pop_shrink" | "list_clear" | "list_extend" | "list_slice"
                | "__mir_slice"
        ) && let Some(a0) = args.first()
        {
            if let Some(ts) = self.val_type_strs.get(a0).cloned()
                && !self.val_type_strs.contains_key(&dst)
            {
                self.val_type_strs.insert(dst, ts);
                ch = true;
            }
            if let Some(ak) = self.val_kinds.get(a0).cloned() {
                return ch | self.upgrade_val_kind(dst, ak);
            }
        }
        if matches!(
            callee,
            "str_concat" | "buf_finish" | "bytes_to_text" | "bytes_to_hex" | "text_slice"
                | "int_to_text" | "float_to_text" | "bool_to_text" | "int_to_str" | "float_to_str"
                | "f32_to_text"
        ) {
            return ch | self.upgrade_val_kind(dst, MirValKind::Text);
        }
        if matches!(
            callee,
            "bytes_new" | "bytes_zeroed" | "bytes_with_capacity" | "bytes_push"
                | "bytes_push_u8" | "bytes_set" | "bytes_set_u8" | "bytes_append"
                | "bytes_append_range" | "bytes_push_text" | "bytes_from_text" | "text_to_bytes"
                | "bytes_slice" | "bytes_copy_slice" | "bytes_resize" | "bytes_clear"
        ) {
            return ch | self.upgrade_val_kind(dst, MirValKind::Bytes);
        }
        if callee == "__make_closure" {
            let ret_ty = args
                .first()
                .and_then(|v| self.const_texts.get(v))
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
        }
        if callee == "__box_dyn" {
            let iface = args
                .get(1)
                .and_then(|v| self.const_texts.get(v))
                .and_then(|vsym| vtable_ifaces.get(vsym))
                .cloned()
                .unwrap_or_default();
            return ch | self.upgrade_val_kind(dst, MirValKind::DynBox { iface });
        }
        if callee == "__taut_async_alloc" || callee == "yield_val" || callee == "async_task" {
            if callee == "async_task" && args.len() == 1 {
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
        if !fn_metas.get(callee).is_some_and(|m| m.is_defined_taut_fn)
            && callee.starts_with("simd_")
        {
            if let Some(sk) = infer_simd_builtin_ret_kind(callee) {
                return ch | self.upgrade_val_kind(dst, sk);
            }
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

fn infer_simd_builtin_ret_kind(callee: &str) -> Option<MirValKind> {
    if callee.ends_with("_sum")
        || callee.ends_with("_hsum")
        || callee.ends_with("_dot")
        || callee.ends_with("_extract")
        || callee.ends_with("_lane")
        || callee.ends_with("_mask")
        || callee.ends_with("_bitmask")
        || callee.ends_with("_any")
        || callee.ends_with("_all")
        || callee.ends_with("_store")
    {
        return None;
    }
    let name = if callee.starts_with("simd_f32x8_") {
        "Float32x8"
    } else if callee.starts_with("simd_f32x4_") {
        "Float32x4"
    } else if callee.starts_with("simd_f64x4_") {
        "Float64x4"
    } else if callee.starts_with("simd_i64x4_") {
        "Int64x4"
    } else if callee.starts_with("simd_i32x4_") {
        "Int32x4"
    } else if callee.starts_with("simd_u8x16_") {
        "UInt8x16"
    } else if callee.starts_with("simd_f16x8_") {
        "Float16x8"
    } else {
        return None;
    };
    let (kind, llvm_vec_ty, elem_bytes, flat_tag) = simd_info_by_name(name)?;
    Some(MirValKind::Simd {
        kind,
        llvm_vec_ty,
        elem_bytes,
        flat_tag,
    })
}
