//! Fixed-Point MIR Call / Builtin Return Type Propagation (`MirFnTypeTable::propagate_call_ret`).

use super::{
    MirFnTypeTable, MirListFlatKind, MirTypeEnv, MirValKind, classify_list_elem_str,
    classify_type_name_str, flat_kind_from_val_kind, mir_type_to_kind, parse_fn_ret_type_str,
    resolve_type_name_with_env, simd_kind_by_name,
};
use crate::{MirType, MirVal};

impl MirFnTypeTable {
    fn copy_val_ty_and_kind(&mut self, dst: MirVal, src: MirVal) -> (bool, bool) {
        let mut ch = false;
        if let Some(ts) = self.val_type_strs.get(&src).cloned() {
            ch |= self.set_val_ty_str(dst, ts);
        }
        if let Some(ak) = self.val_kinds.get(&src).cloned() {
            (ch | self.upgrade_val_kind(dst, ak), true)
        } else {
            (ch, false)
        }
    }

    pub(super) fn propagate_call_ret(
        &mut self,
        dst: MirVal,
        callee: &str,
        args: &[MirVal],
        ty: MirType,
        env: &dyn MirTypeEnv,
    ) -> bool {
        let mut ch = false;
        if callee == "list_filled" && args.len() == 2 {
            let elem_is_f32 = match self.val_kinds.get(&dst) {
                Some(MirValKind::List { elem_ty_name: Some(et), .. }) => resolve_type_name_with_env(et, env) == "Float32",
                Some(MirValKind::FixedArray(meta)) => meta.elem_mir_ty == MirType::Float32,
                _ => false,
            };
            if elem_is_f32 {
                ch |= self.coerce_const_float_to_f32(args[1]);
            }
            if !matches!(self.val_kinds.get(&dst), Some(MirValKind::List { elem_ty_name: Some(_), .. } | MirValKind::FixedArray(_))) {
                if let Some(ets) = self.val_type_strs.get(&args[1]).cloned() {
                    let flat = classify_list_elem_str(&ets, env);
                    ch |= self.set_val_ty_str(dst, format!("List[{}]", ets));
                    ch |= self.upgrade_val_kind(dst, MirValKind::List { elem_ty_name: Some(ets), flat });
                } else if let Some(fk) = self.val_kinds.get(&args[1]).cloned() {
                    let flat = flat_kind_from_val_kind(&fk, env);
                    let ets_opt = if env.enable_flat_lists() {
                        match &fk {
                            MirValKind::Scalar(MirType::Int16) => Some("Int16".into()),
                            MirValKind::Scalar(MirType::UInt16) => Some("UInt16".into()),
                            MirValKind::Scalar(MirType::Int32) => Some("Int32".into()),
                            MirValKind::Scalar(MirType::UInt32) => Some("UInt32".into()),
                            MirValKind::Scalar(MirType::Float32) => Some("Float32".into()),
                            MirValKind::Record { name, is_c_struct: false } if env.is_pod_record(name) => Some(name.clone()),
                            _ => None,
                        }
                    } else {
                        None
                    };
                    ch |= self.upgrade_val_kind(dst, MirValKind::List { elem_ty_name: ets_opt, flat });
                } else {
                    ch |= self.upgrade_val_kind(dst, MirValKind::List { elem_ty_name: None, flat: MirListFlatKind::Prim64 });
                }
            }
            return ch;
        }
        if matches!(callee, "push" | "list_push") && args.len() == 2 {
            if let Some(MirValKind::List { elem_ty_name: Some(et), .. }) = self.val_kinds.get(&args[0]).cloned()
                && resolve_type_name_with_env(&et, env) == "Float32"
            {
                ch |= self.coerce_const_float_to_f32(args[1]);
            }
            if matches!(self.val_kinds.get(&args[0]), None | Some(MirValKind::Scalar(MirType::Any)) | Some(MirValKind::AnyRc) | Some(MirValKind::List { elem_ty_name: None, .. })) {
                let elem_list_kind = if let Some(ets) = self.val_type_strs.get(&args[1]).cloned()
                    && classify_type_name_str(&ets, env).is_some()
                {
                    let flat = classify_list_elem_str(&ets, env);
                    Some((Some(ets), flat))
                } else {
                    self.val_kinds.get(&args[1]).cloned().map(|ek| (None, flat_kind_from_val_kind(&ek, env)))
                };
                if let Some((elem_ty_name, flat)) = elem_list_kind {
                    ch |= self.upgrade_val_and_slot(args[0], MirValKind::List { elem_ty_name, flat });
                }
            }
        }
        if callee == "list_extend" && args.len() == 2
            && matches!(self.val_kinds.get(&args[0]), None | Some(MirValKind::AnyRc) | Some(MirValKind::List { elem_ty_name: None, .. }))
            && let Some(bk @ MirValKind::List { elem_ty_name: Some(_), .. }) = self.val_kinds.get(&args[1]).cloned()
        {
            ch |= self.upgrade_val_and_slot(args[0], bk);
        }
        if matches!(callee, "ptr_of" | "mut_ptr_of" | "__ptr_of" | "Ptr.of" | "MutPtr.of") && args.len() == 1 {
            if !self.val_type_strs.contains_key(&dst) {
                let pointee = match self.val_kinds.get(&args[0]) {
                    Some(MirValKind::FixedArray(meta)) => Some(meta.elem_ty_name.clone()),
                    Some(MirValKind::Record { name, .. }) => Some(name.clone()),
                    Some(MirValKind::Bytes | MirValKind::Text) => Some("UInt8".to_string()),
                    _ => self.val_type_strs.get(&args[0]).cloned(),
                };
                if let Some(p) = pointee {
                    let pfx = if callee.contains("mut") || callee.contains("Mut") { "MutPtr" } else { "Ptr" };
                    ch |= self.set_val_ty_str(dst, format!("{}[{}]", pfx, p));
                }
            }
            return ch | self.upgrade_val_kind(dst, MirValKind::Scalar(MirType::Int));
        }
        if matches!(callee, "__ptr_add" | "ptr_add" | "wrapping_add" | "wrapping_sub") && !args.is_empty() {
            if let Some(pts) = self.val_type_strs.get(&args[0]).cloned()
                && (callee == "__ptr_add" || pts.starts_with("Ptr[") || pts.starts_with("MutPtr["))
            {
                ch |= self.set_val_ty_str(dst, pts);
            }
            if matches!(callee, "__ptr_add" | "ptr_add") {
                return ch | self.upgrade_val_kind(dst, MirValKind::Scalar(MirType::Int));
            }
        }
        if callee == "__cell_new" && !args.is_empty() {
            let elem_is_rc = args.get(1).and_then(|v| self.const_ints.get(v)).is_some_and(|&f| f != 0)
                || self.is_val_rc(args[0]);
            if let Some(ts) = self.val_type_strs.get(&args[0]).cloned() {
                ch |= self.set_val_ty_str(dst, format!("Cell[{}]", ts));
            }
            return ch | self.upgrade_val_kind(dst, MirValKind::Cell { elem_is_rc });
        }
        if callee == "__cell_set" && args.len() == 2 {
            if self.is_val_rc(args[1]) {
                ch |= self.upgrade_val_and_slot(args[0], MirValKind::Cell { elem_is_rc: true });
            }
            return ch | self.upgrade_val_kind(dst, MirValKind::Scalar(MirType::Int));
        }
        if matches!(callee, "mutex_get" | "__cell_get") && args.len() == 1 {
            if let Some(ts) = self.val_type_strs.get(&args[0]).cloned() {
                let res = resolve_type_name_with_env(&ts, env);
                if let Some(inner) = res.strip_prefix("Mutex[").or_else(|| res.strip_prefix("Cell[")).and_then(|s| s.strip_suffix(']')) {
                    let inner_s = inner.trim().to_string();
                    ch |= self.set_val_ty_str(dst, inner_s.clone());
                    if let Some(k) = classify_type_name_str(&inner_s, env) {
                        return ch | self.upgrade_val_kind(dst, k);
                    }
                }
            }
            if matches!(self.val_kinds.get(&args[0]), Some(MirValKind::Cell { elem_is_rc: true })) {
                return ch | self.upgrade_val_kind(dst, MirValKind::AnyRc);
            }
            return ch;
        }
        if matches!(callee, "chan_recv" | "chan_try_recv" | "weak_upgrade") && args.len() == 1 {
            let pfx = if callee == "weak_upgrade" { "Weak[" } else { "Channel[" };
            if let Some(ts) = self.val_type_strs.get(&args[0]).cloned()
                && let Some(inner) = resolve_type_name_with_env(&ts, env).strip_prefix(pfx).and_then(|s| s.strip_suffix(']'))
            {
                ch |= self.set_val_ty_str(dst, format!("Option[{}]", inner.trim()));
            }
            return ch | self.upgrade_val_kind(dst, MirValKind::Enum { name: "Option".into() });
        }
        if callee == "weak_new" && args.len() == 1 {
            if let Some(ts) = self.val_type_strs.get(&args[0]).cloned() {
                ch |= self.set_val_ty_str(dst, format!("Weak[{}]", ts));
            }
            return ch | self.upgrade_val_kind(dst, MirValKind::OpaqueRc);
        }
        if callee == "rc_freeze_immortal" && args.len() == 1 {
            return ch | self.copy_val_ty_and_kind(dst, args[0]).0;
        }
        if matches!(callee, "future_poll" | "weak_is_alive" | "rc_is_immortal") {
            return ch | self.upgrade_val_kind(dst, MirValKind::Scalar(MirType::Bool));
        }
        if callee == "future_wait_hint" {
            return ch | self.upgrade_val_kind(dst, MirValKind::Scalar(MirType::Int));
        }
        if matches!(callee, "text_eq" | "text_cmp" | "str_concat") && args.len() == 2 {
            for &side in &args[..2] {
                if matches!(self.val_kinds.get(&side), None | Some(MirValKind::Scalar(MirType::Any)) | Some(MirValKind::AnyRc)) {
                    ch |= self.upgrade_val_kind(side, MirValKind::Text);
                    if let Some(ln) = self.load_local_names.get(&side).cloned()
                        && matches!(self.slot_kinds.get(&ln), None | Some(MirValKind::Scalar(MirType::Any)) | Some(MirValKind::AnyRc))
                    {
                        ch |= self.upgrade_slot_kind(&ln, MirValKind::Text);
                    }
                }
            }
        }
        if matches!(callee, "text_slice" | "byte_at") && !args.is_empty()
            && matches!(self.val_kinds.get(&args[0]), None | Some(MirValKind::Scalar(MirType::Any)) | Some(MirValKind::AnyRc))
        {
            ch |= self.upgrade_val_kind(args[0], MirValKind::Text);
        }
        if callee == "len" && args.len() == 1 {
            if matches!(self.val_kinds.get(&args[0]), None | Some(MirValKind::Scalar(MirType::Any))) {
                ch |= self.upgrade_val_kind(args[0], MirValKind::AnyRc);
            }
            return ch | self.upgrade_val_kind(dst, MirValKind::Scalar(MirType::Int));
        }
        if matches!(
            callee,
            "gpu_exp" | "gpu_log" | "gpu_sqrt" | "gpu_rsqrt" | "gpu_sin" | "gpu_cos" | "gpu_tanh"
            | "gpu_abs" | "gpu_floor" | "gpu_ceil" | "gpu_fma" | "gpu_pow" | "gpu_min" | "gpu_max"
            | "int_to_f32" | "u64_to_f32" | "float_to_f32" | "__mir_to_f32" | "f32_from_bits"
            | "Float32.from_bits" | "parse_f32" | "Float32.parse_lossy"
        ) {
            if callee.starts_with("gpu_") {
                for a in args {
                    ch |= self.coerce_const_float_to_f32(*a);
                }
            }
            return ch | self.upgrade_val_kind(dst, MirValKind::Scalar(MirType::Float32));
        }
        if matches!(callee, "__mir_to_f16" | "__mir_to_bf16") {
            ch |= self.set_val_ty_str(dst, if callee == "__mir_to_f16" { "Float16" } else { "BFloat16" }.into());
            return ch | self.upgrade_val_kind(dst, MirValKind::Scalar(MirType::UInt16));
        }
        if matches!(callee, "__mir_f16_to_f64" | "__mir_bf16_to_f64") {
            return ch | self.upgrade_val_kind(dst, MirValKind::Scalar(MirType::Float));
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
        if let Some(meta) = env.fn_sig_info(callee) {
            for (pt, a) in meta.param_tys.iter().zip(args.iter()) {
                if resolve_type_name_with_env(&pt.display_name(), env) == "Float32" {
                    ch |= self.coerce_const_float_to_f32(*a);
                }
            }
        }
        if let Some((eparams, _)) = env.extern_fn_sig_info(callee) {
            for (p, a) in eparams.iter().zip(args.iter()) {
                if resolve_type_name_with_env(&p.ty.display_name(), env) == "Float32" {
                    ch |= self.coerce_const_float_to_f32(*a);
                }
            }
        }
        if matches!(callee, "ptr_read" | "volatile_read") && args.len() == 1
            && let Some(pts) = self.val_type_strs.get(&args[0]).cloned()
        {
            let res = resolve_type_name_with_env(&pts, env);
            if let Some(inner) = res
                .strip_prefix("Ptr[")
                .or_else(|| res.strip_prefix("MutPtr["))
                .and_then(|s| s.strip_suffix(']'))
                .map(|s| s.trim().to_string())
            {
                ch |= self.set_val_ty_str(dst, inner.clone());
                if let Some(k) = classify_type_name_str(&inner, env) {
                    return ch | self.upgrade_val_kind(dst, k);
                }
            }
        }
        if matches!(callee, "push" | "list_push" | "list_pop_shrink" | "list_clear" | "list_extend" | "list_slice" | "__mir_slice")
            && let Some(&a0) = args.first()
        {
            let (c, had_kind) = self.copy_val_ty_and_kind(dst, a0);
            ch |= c;
            if had_kind {
                return ch;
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
            "bytes_new" | "bytes_zeroed" | "bytes_with_capacity" | "bytes_push" | "bytes_push_u8"
            | "bytes_set" | "bytes_set_u8" | "bytes_append" | "bytes_append_range"
            | "bytes_push_text" | "bytes_from_text" | "text_to_bytes" | "bytes_slice"
            | "bytes_copy_slice" | "bytes_resize" | "bytes_clear"
        ) {
            return ch | self.upgrade_val_kind(dst, MirValKind::Bytes);
        }
        if callee == "__make_closure" {
            let ret_ty = args.first()
                .and_then(|v| self.const_texts.get(v))
                .and_then(|csym| env.fn_sig_info(csym))
                .and_then(|m| m.ret_ty)
                .map(|rt| rt.display_name());
            return ch | self.upgrade_val_kind(dst, MirValKind::Closure { ret_ty });
        }
        if matches!(callee, "__call_closure" | "<indirect>") && !args.is_empty() {
            let ret_opt = match self.val_kinds.get(&args[0]) {
                Some(MirValKind::Closure { ret_ty: Some(rt) }) => Some(rt.clone()),
                _ => self.val_type_strs.get(&args[0]).and_then(|ts| {
                    parse_fn_ret_type_str(&resolve_type_name_with_env(ts, env))
                }),
            };
            if let Some(rt) = ret_opt {
                ch |= self.set_val_ty_str(dst, rt.clone());
                if let Some(k) = classify_type_name_str(&rt, env) {
                    return ch | self.upgrade_val_kind(dst, k);
                }
            }
            return ch;
        }
        if callee == "__box_dyn" {
            if let Some(iface) = args.get(1).and_then(|v| self.const_texts.get(v)).and_then(|vs| env.vtable_iface(vs)) {
                return ch | self.upgrade_val_kind(dst, MirValKind::DynBox { iface: iface.to_string() });
            }
            return ch | self.upgrade_val_kind(
                dst,
                if env.enable_flat_lists() { MirValKind::DynBox { iface: String::new() } } else { MirValKind::OpaqueRc },
            );
        }
        if matches!(callee, "__taut_async_alloc" | "yield_val" | "async_task" | "__taut_async_take_owned") {
            if callee == "__taut_async_take_owned" && !args.is_empty() {
                let (c, had_kind) = self.copy_val_ty_and_kind(dst, args[0]);
                return ch | c | if had_kind { false } else { self.upgrade_val_kind(dst, MirValKind::AnyRc) };
            }
            if callee == "async_task" && !args.is_empty() {
                if let Some(ts) = self.val_type_strs.get(&args[0]).cloned() {
                    let res = resolve_type_name_with_env(&ts, env);
                    ch |= self.set_val_ty_str(dst, if res.starts_with("Future[") { res } else { format!("Future[{}]", res) });
                }
                if let Some(fk @ MirValKind::Future { .. }) = self.val_kinds.get(&args[0]).cloned() {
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
        if matches!(callee, "block_on" | "future_result") && args.len() == 1
            && let Some(MirValKind::Future { inner_ty: Some(it) }) = self.val_kinds.get(&args[0]).cloned()
        {
            ch |= self.set_val_ty_str(dst, it.clone());
            if let Some(k) = classify_type_name_str(&it, env) {
                return ch | self.upgrade_val_kind(dst, k);
            }
        }
        if callee == "c_call_ptr_pair" {
            return ch | self.upgrade_val_kind(dst, MirValKind::Tuple { elem_is_rc: vec![false, false] });
        }
        if env.enable_flat_lists()
            && !env.fn_sig_info(callee).is_some_and(|m| m.is_defined_taut_fn)
            && callee.starts_with("simd_")
            && let Some(sk) = infer_simd_builtin_ret_kind(callee)
        {
            return ch | self.upgrade_val_kind(dst, sk);
        }
        if let Some(meta) = env.fn_sig_info(callee) {
            if let Some(rt) = meta.ret_ty {
                let dn = rt.display_name();
                ch |= self.set_val_ty_str(dst, dn.clone());
                if let Some(k) = classify_type_name_str(&dn, env) {
                    return ch | self.upgrade_val_kind(dst, k);
                }
            }
            if meta.returns_rc {
                return ch | self.upgrade_val_kind(dst, MirValKind::AnyRc);
            }
        }
        if let Some((_, Some(rt))) = env.extern_fn_sig_info(callee) {
            let dn = rt.display_name();
            ch |= self.set_val_ty_str(dst, dn.clone());
            if let Some(k) = classify_type_name_str(&dn, env) {
                return ch | self.upgrade_val_kind(dst, k);
            }
        }
        if let Some((ret_ty_str, returns_rc)) = env.core_syscall_ret(callee) {
            if ret_ty_str != "Any" {
                ch |= self.set_val_ty_str(dst, ret_ty_str.to_string());
                if let Some(k) = classify_type_name_str(ret_ty_str, env) {
                    return ch | self.upgrade_val_kind(dst, k);
                }
            }
            if returns_rc {
                return ch | self.upgrade_val_kind(dst, MirValKind::AnyRc);
            }
        }
        if ty != MirType::Any {
            return ch | self.upgrade_val_kind(dst, mir_type_to_kind(ty));
        }
        ch
    }
}

fn infer_simd_builtin_ret_kind(callee: &str) -> Option<MirValKind> {
    if ["_sum", "_hsum", "_dot", "_extract", "_lane", "_mask", "_bitmask", "_any", "_all", "_store"]
        .iter()
        .any(|suf| callee.ends_with(suf))
    {
        return None;
    }
    let name = if callee.starts_with("simd_f32x8_") { "Float32x8" }
        else if callee.starts_with("simd_f32x4_") { "Float32x4" }
        else if callee.starts_with("simd_f64x4_") { "Float64x4" }
        else if callee.starts_with("simd_i64x4_") { "Int64x4" }
        else if callee.starts_with("simd_i32x4_") { "Int32x4" }
        else if callee.starts_with("simd_u8x16_") { "UInt8x16" }
        else if callee.starts_with("simd_f16x8_") { "Float16x8" }
        else { return None };
    Some(MirValKind::Simd(simd_kind_by_name(name)?))
}
