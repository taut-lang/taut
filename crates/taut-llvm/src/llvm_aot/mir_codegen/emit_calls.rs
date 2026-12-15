//! Call, Builtin, Extern-C ABI, Closure, Dyn Interface, Async & System Intrinsic Emission
//! for Single-Source `taut-mir` -> LLVM 22 IR Codegen.

use super::rc::{ConsumeSite, SlotOwnership};
use super::types::{ListFlatKind, MirValKind};
use super::*;
use taut_mir::{MirType, MirVal};

impl<'a, 'b, 'e> MirFnEmitter<'a, 'b, 'e> {
    pub(super) fn can_emit_musttail_call(&self, callee: &str, args: &[MirVal]) -> bool {
        if args.len() != self.f.params.len()
            || self.env.extern_fns.contains_key(callee)
            || self.env.syscall_map.contains_key(callee)
            || self.env.sret_pod_fns.contains_key(callee)
            || self.env.opt_unboxed_fns.contains(callee)
            || !self.rc.exit_drop_slots.is_empty()
        {
            return false;
        }
        let Some(meta) = self.env.fn_metas.get(callee) else {
            return false;
        };
        if meta.params_inout.len() != args.len() || meta.returns_rc != self.fn_returns_rc {
            return false;
        }
        // Every `inout` arg must pass through a caller `inout` parameter directly (LLVM `musttail`
        // forbids passing addresses of current-frame `alloca`s).
        for (idx, &a) in args.iter().enumerate() {
            if meta.params_inout[idx] {
                let ok = self.types.load_local_names.get(&a).is_some_and(|sn| {
                    matches!(
                        self.rc.slot_ownership.get(sn),
                        Some(SlotOwnership::InoutParam { .. })
                    )
                });
                if !ok {
                    return false;
                }
            }
        }
        true
    }

    pub(super) fn emit_musttail_call_and_ret(
        &mut self,
        callee: &str,
        args: &[MirVal],
    ) -> Result<(), String> {
        let meta = self.env.fn_metas.get(callee).cloned().unwrap();
        let mut arg_list = Vec::with_capacity(args.len());
        for (idx, &a) in args.iter().enumerate() {
            if meta.params_inout[idx] {
                let sn = self.types.load_local_names.get(&a).cloned().unwrap();
                let slot = self.local_slots[&sn].clone();
                let p = self.fresh_tmp();
                self.code
                    .push_str(&format!("  {} = load i64, ptr {}\n", p, slot));
                arg_list.push(format!("i64 {}", p));
            } else {
                arg_list.push(format!("i64 {}", self.val_reg(a)));
            }
        }
        let res = self.fresh_tmp();
        let dbg = if self.env.debug_sp_id.is_some() {
            self.env.dbg_suffix_for_line(self.f.span.line as u32)
        } else {
            String::new()
        };
        self.code.push_str(&format!(
            "  {} = musttail call i64 @taut_fn_{}({}){}\n  ret i64 {}{}\n",
            res,
            sanitize(callee),
            arg_list.join(", "),
            dbg,
            res,
            dbg
        ));
        Ok(())
    }

    pub(super) fn emit_call(
        &mut self,
        bid: u32,
        ii: usize,
        dst: MirVal,
        callee: &str,
        args: &[MirVal],
    ) -> Result<(), String> {
        // 0. Zero-alloc fused `Option[Scalar]` method calls (`.is_some()`, `.is_none()`, `.unwrap_or()`)
        if let Some(&kind) = self.env.opt_unboxed_methods.get(callee)
            && let Some((tag_i1, pay_i64)) = args
                .first()
                .and_then(|a| self.unboxed_opt_regs.get(a).cloned())
        {
            match kind {
                super::opt_abi::OptUnboxedMethodKind::IsSome => {
                    self.code.push_str(&format!(
                        "  %mv_{} = zext i1 {} to i64\n",
                        dst.0, tag_i1
                    ));
                    return Ok(());
                }
                super::opt_abi::OptUnboxedMethodKind::IsNone => {
                    let inv = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = xor i1 {}, true\n  %mv_{} = zext i1 {} to i64\n",
                        inv, tag_i1, dst.0, inv
                    ));
                    return Ok(());
                }
                super::opt_abi::OptUnboxedMethodKind::UnwrapOr if args.len() == 2 => {
                    let fb = self.val_reg(args[1]);
                    self.code.push_str(&format!(
                        "  %mv_{} = select i1 {}, i64 {}, i64 {}\n",
                        dst.0, tag_i1, pay_i64, fb
                    ));
                    return Ok(());
                }
                _ => {}
            }
        }
        // 1. Static mutable globals (`__mir_static_load/store/addr::<name>`)
        if let Some(gname) = callee.strip_prefix("__mir_static_load::") {
            let (gsym, _, _, _) = self
                .env
                .static_globals
                .get(gname)
                .ok_or_else(|| format!("unknown static global `{}`", gname))?;
            self.code.push_str(&format!(
                "  %mv_{} = load i64, ptr @{}, align 8\n",
                dst.0, gsym
            ));
            return Ok(());
        }
        if let Some(gname) = callee.strip_prefix("__mir_static_store::")
            && args.len() == 1
        {
            let (gsym, _, _, _) = self
                .env
                .static_globals
                .get(gname)
                .ok_or_else(|| format!("unknown static global `{}`", gname))?;
            let vr = self.val_reg(args[0]);
            self.code.push_str(&format!(
                "  store i64 {}, ptr @{}, align 8\n  %mv_{} = add i64 0, 0\n",
                vr, gsym, dst.0
            ));
            return Ok(());
        }
        if let Some(gname) = callee.strip_prefix("__mir_static_addr::") {
            let (gsym, _, _, _) = self
                .env
                .static_globals
                .get(gname)
                .ok_or_else(|| format!("unknown static global `{}`", gname))?;
            self.code.push_str(&format!(
                "  %mv_{} = ptrtoint ptr @{} to i64\n",
                dst.0, gsym
            ));
            return Ok(());
        }
        // 2. Rodata static lookup arrays (`__mir_rodata_load[_chk]::<name>`)
        if let Some(rname) = callee
            .strip_prefix("__mir_rodata_load_chk::")
            .or_else(|| callee.strip_prefix("__mir_rodata_load::"))
            && args.len() == 1
        {
            let spec = self
                .env
                .rodata_arrays
                .get(rname)
                .cloned()
                .ok_or_else(|| format!("unknown rodata array `{}`", rname))?;
            let checked = callee.starts_with("__mir_rodata_load_chk::");
            let idx_r = self.val_reg(args[0]);
            if checked {
                let cmp = self.fresh_tmp();
                let ok_l = self.fresh_lbl("rd_ok");
                let oob_l = self.fresh_lbl("rd_oob");
                let end_l = self.fresh_lbl("rd_end");
                self.slot_id += 1;
                let rslot = format!("%rdv_{}", self.slot_id);
                self.entry_allocas
                    .push_str(&format!("  {} = alloca i64, align 8\n", rslot));
                self.code.push_str(&format!(
                    "  {} = icmp ult i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n",
                    cmp, idx_r, spec.len, cmp, ok_l, oob_l, ok_l
                ));
                let lv = self.emit_rodata_array_load(&spec, &idx_r);
                self.code.push_str(&format!(
                    "  store i64 {}, ptr {}, align 8\n  br label %{}\n{}:\n  store i64 0, ptr {}, align 8\n  br label %{}\n{}:\n  %mv_{} = load i64, ptr {}, align 8\n",
                    lv, rslot, end_l, oob_l, rslot, end_l, end_l, dst.0, rslot
                ));
                self.cur_lbl = end_l;
            } else {
                let lv = self.emit_rodata_array_load(&spec, &idx_r);
                self.code
                    .push_str(&format!("  %mv_{} = add i64 {}, 0\n", dst.0, lv));
            }
            return Ok(());
        }

        // 3. Synthetic MIR / `mir_prep` intrinsics
        match callee {
            "__mir_assert" if args.len() == 1 => {
                let cr = self.val_reg(args[0]);
                let line = self.val_line(dst);
                let c1 = self.fresh_tmp();
                let ok_lbl = self.fresh_lbl("assert_ok");
                let fail_lbl = self.fresh_lbl("assert_fail");
                self.code.push_str(&format!(
                    "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_assert_fail(i64 {})\n  unreachable\n{}:\n  %mv_{} = add i64 0, 0\n",
                    c1, cr, c1, ok_lbl, fail_lbl, fail_lbl, line, ok_lbl, dst.0
                ));
                self.cur_lbl = ok_lbl;
                return Ok(());
            }
            "__mir_c_fn_ptr" if args.len() == 1 => {
                let target = self
                    .const_texts
                    .get(&args[0])
                    .cloned()
                    .ok_or_else(|| "`c_fn_ptr` requires a top-level function identifier".to_string())?;
                self.code.push_str(&format!(
                    "  %mv_{} = ptrtoint ptr @__taut_ccb_{} to i64\n",
                    dst.0,
                    sanitize(&target)
                ));
                return Ok(());
            }
            "__mir_bytes_data_ptr" | "__mir_text_cstr_ptr" | "__mir_list_data_ptr"
                if args.len() == 1 =>
            {
                let v = self.val_reg(args[0]);
                let off = match self.types.val_kinds.get(&args[0]) {
                    Some(MirValKind::List {
                        flat: ListFlatKind::Simd { .. } | ListFlatKind::Pod { .. },
                        ..
                    }) => 64,
                    _ => 40,
                };
                let p = self.fresh_tmp();
                let dp = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n  %mv_{} = ptrtoint ptr {} to i64\n",
                    p, v, dp, p, off, dst.0, dp
                ));
                return Ok(());
            }
            "__mir_slice" if args.len() == 3 => {
                let tr = self.val_reg(args[0]);
                let sr = self.val_reg(args[1]);
                let er = self.val_reg(args[2]);
                match self.types.val_kinds.get(&args[0]) {
                    Some(MirValKind::Text) => {
                        self.code.push_str(&format!(
                            "  %mv_{} = call i64 @taut_str_slice(i64 {}, i64 {}, i64 {})\n",
                            dst.0, tr, sr, er
                        ));
                    }
                    Some(MirValKind::Bytes) => {
                        self.code.push_str(&format!(
                            "  %mv_{} = call i64 @taut_bytes_slice(i64 {}, i64 {}, i64 {})\n",
                            dst.0, tr, sr, er
                        ));
                    }
                    _ => {
                        self.code.push_str(&format!(
                            "  %mv_{} = call i64 @taut_list_slice(i64 {}, i64 {}, i64 {})\n",
                            dst.0, tr, sr, er
                        ));
                    }
                }
                return Ok(());
            }
            "__mir_to_int" if args.len() == 1 => {
                let vr = self.val_reg(args[0]);
                match self.types.val_kinds.get(&args[0]) {
                    Some(MirValKind::Scalar(MirType::Float)) => {
                        let d = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = bitcast i64 {} to double\n  %mv_{} = fptosi double {} to i64\n",
                            d, vr, dst.0, d
                        ));
                    }
                    Some(MirValKind::Scalar(MirType::Float32)) => {
                        let t = self.fresh_tmp();
                        let f = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = trunc i64 {} to i32\n  {} = bitcast i32 {} to float\n  %mv_{} = fptosi float {} to i64\n",
                            t, vr, f, t, dst.0, f
                        ));
                    }
                    _ => {
                        self.code
                            .push_str(&format!("  %mv_{} = add i64 {}, 0\n", dst.0, vr));
                    }
                }
                return Ok(());
            }
            "__mir_to_float" | "int_to_float" if args.len() == 1 => {
                let vr = self.val_reg(args[0]);
                let arg_ts = self
                    .types
                    .val_type_strs
                    .get(&args[0])
                    .map(|s| types::resolve_type_name_str(s, self.env.alias_bases));
                if arg_ts.as_deref() == Some("Float16") {
                    let t = self.fresh_tmp();
                    let h = self.fresh_tmp();
                    let d = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = trunc i64 {} to i16\n  {} = bitcast i16 {} to half\n  {} = fpext half {} to double\n  %mv_{} = bitcast double {} to i64\n",
                        t, vr, h, t, d, h, dst.0, d
                    ));
                    return Ok(());
                }
                if arg_ts.as_deref() == Some("BFloat16") {
                    let t = self.fresh_tmp();
                    let z = self.fresh_tmp();
                    let s = self.fresh_tmp();
                    let f = self.fresh_tmp();
                    let d = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = trunc i64 {} to i16\n  {} = zext i16 {} to i32\n  {} = shl i32 {}, 16\n  {} = bitcast i32 {} to float\n  {} = fpext float {} to double\n  %mv_{} = bitcast double {} to i64\n",
                        t, vr, z, t, s, z, f, s, d, f, dst.0, d
                    ));
                    return Ok(());
                }
                match self.types.val_kinds.get(&args[0]) {
                    Some(MirValKind::Scalar(MirType::Float)) => {
                        self.code
                            .push_str(&format!("  %mv_{} = add i64 {}, 0\n", dst.0, vr));
                    }
                    Some(MirValKind::Scalar(MirType::Float32)) => {
                        let t = self.fresh_tmp();
                        let f = self.fresh_tmp();
                        let d = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = trunc i64 {} to i32\n  {} = bitcast i32 {} to float\n  {} = fpext float {} to double\n  %mv_{} = bitcast double {} to i64\n",
                            t, vr, f, t, d, f, dst.0, d
                        ));
                    }
                    Some(MirValKind::Scalar(MirType::UInt64)) => {
                        let d = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = uitofp i64 {} to double\n  %mv_{} = bitcast double {} to i64\n",
                            d, vr, dst.0, d
                        ));
                    }
                    _ => {
                        let d = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = sitofp i64 {} to double\n  %mv_{} = bitcast double {} to i64\n",
                            d, vr, dst.0, d
                        ));
                    }
                }
                return Ok(());
            }
            "u64_to_f64" if args.len() == 1 => {
                let vr = self.val_reg(args[0]);
                let d = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = uitofp i64 {} to double\n  %mv_{} = bitcast double {} to i64\n",
                    d, vr, dst.0, d
                ));
                return Ok(());
            }
            "u64_to_f32" if args.len() == 1 => {
                let vr = self.val_reg(args[0]);
                let f = self.fresh_tmp();
                let b = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = uitofp i64 {} to float\n  {} = bitcast float {} to i32\n  %mv_{} = zext i32 {} to i64\n",
                    f, vr, b, f, dst.0, b
                ));
                return Ok(());
            }
            "int_to_f32" | "__mir_to_f32" if args.len() == 1 => {
                let vr = self.val_reg(args[0]);
                if let Some(is_f16) = self.types.val_f16_or_bf16(args[0], self.env.alias_bases) {
                    let f = self.emit_f16_or_bf16_to_f32(&vr, is_f16);
                    let b = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = bitcast float {} to i32\n  %mv_{} = zext i32 {} to i64\n",
                        b, f, dst.0, b
                    ));
                    return Ok(());
                }
                match self.types.val_kinds.get(&args[0]) {
                    Some(MirValKind::Scalar(MirType::Float32)) => {
                        self.code
                            .push_str(&format!("  %mv_{} = add i64 {}, 0\n", dst.0, vr));
                    }
                    Some(MirValKind::Scalar(MirType::Float)) => {
                        let d = self.fresh_tmp();
                        let f = self.fresh_tmp();
                        let b = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = bitcast i64 {} to double\n  {} = fptrunc double {} to float\n  {} = bitcast float {} to i32\n  %mv_{} = zext i32 {} to i64\n",
                            d, vr, f, d, b, f, dst.0, b
                        ));
                    }
                    _ => {
                        let f = self.fresh_tmp();
                        let b = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = sitofp i64 {} to float\n  {} = bitcast float {} to i32\n  %mv_{} = zext i32 {} to i64\n",
                            f, vr, b, f, dst.0, b
                        ));
                    }
                }
                return Ok(());
            }
            "f32_to_f64" if args.len() == 1 => {
                let vr = self.val_reg(args[0]);
                let t = self.fresh_tmp();
                let f = self.fresh_tmp();
                let d = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = trunc i64 {} to i32\n  {} = bitcast i32 {} to float\n  {} = fpext float {} to double\n  %mv_{} = bitcast double {} to i64\n",
                    t, vr, f, t, d, f, dst.0, d
                ));
                return Ok(());
            }
            "float_to_f32" if args.len() == 1 => {
                let vr = self.val_reg(args[0]);
                if let Some(is_f16) = self.types.val_f16_or_bf16(args[0], self.env.alias_bases) {
                    let f = self.emit_f16_or_bf16_to_f32(&vr, is_f16);
                    let b = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = bitcast float {} to i32\n  %mv_{} = zext i32 {} to i64\n",
                        b, f, dst.0, b
                    ));
                } else if matches!(
                    self.types.val_kinds.get(&args[0]),
                    Some(MirValKind::Scalar(MirType::Float32))
                ) {
                    self.code
                        .push_str(&format!("  %mv_{} = add i64 {}, 0\n", dst.0, vr));
                } else {
                    let d = self.fresh_tmp();
                    let f = self.fresh_tmp();
                    let b = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = bitcast i64 {} to double\n  {} = fptrunc double {} to float\n  {} = bitcast float {} to i32\n  %mv_{} = zext i32 {} to i64\n",
                        d, vr, f, d, b, f, dst.0, b
                    ));
                }
                return Ok(());
            }
            "float_to_int" | "float_to_uint" if args.len() == 1 => {
                let vr = self.val_reg(args[0]);
                let fop = if callee == "float_to_uint" {
                    "fptoui"
                } else {
                    "fptosi"
                };
                if let Some(is_f16) = self.types.val_f16_or_bf16(args[0], self.env.alias_bases) {
                    let f = self.emit_f16_or_bf16_to_f32(&vr, is_f16);
                    self.code.push_str(&format!(
                        "  %mv_{} = {} float {} to i64\n",
                        dst.0, fop, f
                    ));
                } else if matches!(
                    self.types.val_kinds.get(&args[0]),
                    Some(MirValKind::Scalar(MirType::Float32))
                ) {
                    let t = self.fresh_tmp();
                    let f = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = trunc i64 {} to i32\n  {} = bitcast i32 {} to float\n  %mv_{} = {} float {} to i64\n",
                        t, vr, f, t, dst.0, fop, f
                    ));
                } else {
                    let d = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = bitcast i64 {} to double\n  %mv_{} = {} double {} to i64\n",
                        d, vr, dst.0, fop, d
                    ));
                }
                return Ok(());
            }
            "__mir_f16_to_f64" if args.len() == 1 => {
                let vr = self.val_reg(args[0]);
                let t = self.fresh_tmp();
                let h = self.fresh_tmp();
                let d = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = trunc i64 {} to i16\n  {} = bitcast i16 {} to half\n  {} = fpext half {} to double\n  %mv_{} = bitcast double {} to i64\n",
                    t, vr, h, t, d, h, dst.0, d
                ));
                return Ok(());
            }
            "__mir_bf16_to_f64" if args.len() == 1 => {
                let vr = self.val_reg(args[0]);
                let t = self.fresh_tmp();
                let z = self.fresh_tmp();
                let s = self.fresh_tmp();
                let f = self.fresh_tmp();
                let d = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = trunc i64 {} to i16\n  {} = zext i16 {} to i32\n  {} = shl i32 {}, 16\n  {} = bitcast i32 {} to float\n  {} = fpext float {} to double\n  %mv_{} = bitcast double {} to i64\n",
                    t, vr, z, t, s, z, f, s, d, f, dst.0, d
                ));
                return Ok(());
            }
            "__mir_to_f16" if args.len() == 1 => {
                let vr = self.val_reg(args[0]);
                let f = self.emit_val_as_f32(args[0], &vr);
                let h = self.fresh_tmp();
                let b = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = fptrunc float {} to half\n  {} = bitcast half {} to i16\n  %mv_{} = zext i16 {} to i64\n",
                    h, f, b, h, dst.0, b
                ));
                return Ok(());
            }
            "__mir_to_bf16" if args.len() == 1 => {
                let vr = self.val_reg(args[0]);
                let f = self.emit_val_as_f32(args[0], &vr);
                let b = self.fresh_tmp();
                let hi = self.fresh_tmp();
                let lsb = self.fresh_tmp();
                let bias = self.fresh_tmp();
                let rnd = self.fresh_tmp();
                let sh = self.fresh_tmp();
                let m = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = bitcast float {} to i32\n  {} = lshr i32 {}, 16\n  {} = and i32 {}, 1\n  {} = add i32 {}, 32767\n  {} = add i32 {}, {}\n  {} = lshr i32 {}, 16\n  {} = and i32 {}, 65535\n  %mv_{} = zext i32 {} to i64\n",
                    b, f, hi, b, lsb, hi, bias, lsb, rnd, b, bias, sh, rnd, m, sh, dst.0, m
                ));
                return Ok(());
            }
            // Stackless async state machine intrinsics (generated by `taut-lower/src/mir_prep.rs`)
            "__taut_async_alloc" if args.len() >= 3 => {
                let total_slots = self.val_reg(args[0]);
                let poll_name = self
                    .const_texts
                    .get(&args[1])
                    .cloned()
                    .ok_or_else(|| "__taut_async_alloc expects poll fn name string".to_string())?;
                let pp = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = ptrtoint ptr @taut_fn_{} to i64\n",
                    pp,
                    sanitize(&poll_name)
                ));
                if args.len() > 3 {
                    let words: Vec<u64> = args[3..]
                        .iter()
                        .map(|a| self.types.const_ints.get(a).copied().unwrap_or(0) as u64)
                        .collect();
                    let gname = self.env.intern_rcmask_global(&words);
                    let bm = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = ptrtoint ptr @{} to i64\n  %mv_{} = call i64 @taut_async_frame_alloc_overflow(i64 {}, i64 {}, i64 {})\n",
                        bm, gname, dst.0, total_slots, pp, bm
                    ));
                } else {
                    let rc_mask = self.types.const_ints.get(&args[2]).copied().unwrap_or(0);
                    self.code.push_str(&format!(
                        "  %mv_{} = call i64 @taut_async_frame_alloc(i64 {}, i64 {})\n",
                        dst.0, total_slots, pp
                    ));
                    if rc_mask != 0 {
                        self.code.push_str(&format!(
                            "  call void @__tn_rc_set_rc_mask(i64 %mv_{}, i64 {})\n",
                            dst.0, rc_mask
                        ));
                    }
                }
                return Ok(());
            }
            "__taut_async_slot_get" if args.len() == 2 => {
                let fr = self.val_reg(args[0]);
                let sl = self.val_reg(args[1]);
                self.code.push_str(&format!(
                    "  %mv_{} = call i64 @__tn_slot_get(i64 {}, i64 {})\n",
                    dst.0, fr, sl
                ));
                return Ok(());
            }
            "__taut_async_slot_set" if args.len() == 3 => {
                let fr = self.val_reg(args[0]);
                let sl = self.val_reg(args[1]);
                let val = self.val_reg(args[2]);
                self.code.push_str(&format!(
                    "  call void @__tn_slot_set_prim(i64 {}, i64 {}, i64 {})\n  %mv_{} = add i64 0, 0\n",
                    fr, sl, val, dst.0
                ));
                return Ok(());
            }
            "__taut_async_slot_set_owned" if args.len() == 3 => {
                let fr = self.val_reg(args[0]);
                let sl = self.val_reg(args[1]);
                let val = self.emit_acquire_owned(args[2], ConsumeSite::Inst(bid, ii, 2));
                self.code.push_str(&format!(
                    "  call void @__tn_slot_set_prim(i64 {}, i64 {}, i64 {})\n  %mv_{} = add i64 0, 0\n",
                    fr, sl, val, dst.0
                ));
                return Ok(());
            }
            "__taut_async_poll_frame" if args.len() == 1 => {
                let cf = self.val_reg(args[0]);
                self.code.push_str(&format!(
                    "  %mv_{} = call i64 @taut_async_poll_frame(i64 {})\n",
                    dst.0, cf
                ));
                return Ok(());
            }
            "__taut_async_rc_dec" if args.len() == 1 => {
                let cf = self.val_reg(args[0]);
                self.code.push_str(&format!(
                    "  call void @__tn_rc_dec(i64 {})\n  %mv_{} = add i64 0, 0\n",
                    cf, dst.0
                ));
                return Ok(());
            }
            "__taut_async_take_owned" if args.len() == 1 => {
                let v = self.val_reg(args[0]);
                self.code
                    .push_str(&format!("  %mv_{} = add i64 {}, 0\n", dst.0, v));
                return Ok(());
            }
            "__taut_async_preempt_check" => {
                let pf = self.fresh_tmp();
                let nz = self.fresh_tmp();
                let chk_l = self.fresh_lbl("apre_chk");
                let done_l = self.fresh_lbl("apre_done");
                let slow_v = self.fresh_tmp();
                let slow_b = self.fresh_tmp();
                let slow_64 = self.fresh_tmp();
                let entry_lbl = self.cur_lbl.clone();
                self.code.push_str(&format!(
                    "  {} = load atomic i32, ptr @taut_preempt_flag monotonic, align 4\n  {} = icmp ne i32 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = call i64 @taut_async_should_preempt()\n  {} = icmp ne i64 {}, 0\n  {} = zext i1 {} to i64\n  br label %{}\n{}:\n  %mv_{} = phi i64 [ 0, %{} ], [ {}, %{} ]\n",
                    pf, nz, pf, nz, chk_l, done_l,
                    chk_l, slow_v, slow_b, slow_v, slow_64, slow_b, done_l,
                    done_l, dst.0, entry_lbl, slow_64, chk_l
                ));
                self.cur_lbl = done_l;
                return Ok(());
            }
            // Closures & `dyn Interface` boxes (lowered by `taut-lower/src/lower_interfaces/`)
            "__make_closure" if args.len() >= 2 => {
                let csym = self
                    .const_texts
                    .get(&args[0])
                    .cloned()
                    .ok_or_else(|| "__make_closure expects closure fn symbol string".to_string())?;
                let rc_mask = self.types.const_ints.get(&args[1]).copied().unwrap_or(0);
                let captures = &args[2..];
                self.code.push_str(&format!(
                    "  %mv_{} = call i64 @taut_rc_alloc(i64 {}, i64 {})\n",
                    dst.0,
                    TAG_CLOSURE,
                    1 + captures.len()
                ));
                if rc_mask != 0 {
                    self.code.push_str(&format!(
                        "  call void @__tn_rc_set_rc_mask(i64 %mv_{}, i64 {})\n",
                        dst.0, rc_mask
                    ));
                }
                let fptr = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = ptrtoint ptr @taut_fn_{} to i64\n  call void @__tn_slot_set_prim(i64 %mv_{}, i64 0, i64 {})\n",
                    fptr,
                    sanitize(&csym),
                    dst.0,
                    fptr
                ));
                for (k, &cap) in captures.iter().enumerate() {
                    let bit = 1i64.checked_shl((k + 1) as u32).unwrap_or(0);
                    let cv = if (rc_mask & bit) != 0 {
                        self.emit_acquire_owned(cap, ConsumeSite::Inst(bid, ii, (k + 2) as u8))
                    } else {
                        self.val_reg(cap)
                    };
                    self.code.push_str(&format!(
                        "  call void @__tn_slot_set_prim(i64 %mv_{}, i64 {}, i64 {})\n",
                        dst.0,
                        k + 1,
                        cv
                    ));
                }
                return Ok(());
            }
            "__closure_get" if args.len() == 2 => {
                let env_r = self.val_reg(args[0]);
                let idx_r = self.val_reg(args[1]);
                self.code.push_str(&format!(
                    "  %mv_{} = call i64 @__tn_slot_get(i64 {}, i64 {})\n",
                    dst.0, env_r, idx_r
                ));
                return Ok(());
            }
            "__call_closure" | "<indirect>" if !args.is_empty() => {
                let cl_r = self.val_reg(args[0]);
                let fn_i64 = self.fresh_tmp();
                let fn_ptr = self.fresh_tmp();
                let mut call_args = Vec::with_capacity(args.len());
                call_args.push(format!("i64 {}", cl_r));
                for &a in &args[1..] {
                    call_args.push(format!("i64 {}", self.val_reg(a)));
                }
                self.code.push_str(&format!(
                    "  {} = call i64 @__tn_slot_get(i64 {}, i64 0)\n  {} = inttoptr i64 {} to ptr\n  %mv_{} = call i64 {}({})\n",
                    fn_i64,
                    cl_r,
                    fn_ptr,
                    fn_i64,
                    dst.0,
                    fn_ptr,
                    call_args.join(", ")
                ));
                return Ok(());
            }
            "__box_dyn" if args.len() == 3 => {
                let vsym = self
                    .const_texts
                    .get(&args[1])
                    .cloned()
                    .ok_or_else(|| "__box_dyn expects vtable symbol string".to_string())?;
                let data_is_rc = self.types.const_ints.get(&args[2]).copied().unwrap_or(0) != 0;
                let data_val = if data_is_rc {
                    self.emit_acquire_owned(args[0], ConsumeSite::Inst(bid, ii, 0))
                } else {
                    self.val_reg(args[0])
                };
                let vt_i64 = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  %mv_{} = call i64 @taut_rc_alloc(i64 {}, i64 2)\n",
                    dst.0, TAG_DYN
                ));
                if data_is_rc {
                    self.code.push_str(&format!(
                        "  call void @__tn_rc_set_rc_mask(i64 %mv_{}, i64 1)\n",
                        dst.0
                    ));
                }
                self.code.push_str(&format!(
                    "  call void @__tn_slot_set_prim(i64 %mv_{}, i64 0, i64 {})\n  {} = ptrtoint ptr @{} to i64\n  call void @__tn_slot_set_prim(i64 %mv_{}, i64 1, i64 {})\n",
                    dst.0, data_val, vt_i64, sanitize(&vsym), dst.0, vt_i64
                ));
                return Ok(());
            }
            // Formatted print intrinsics
            "__print_int"
            | "__print_float"
            | "__print_bool"
            | "__print_text"
            | "__print_int_part"
            | "__print_float_part"
            | "__print_bool_part"
            | "__print_text_part"
                if args.len() == 1 =>
            {
                let rt_sym = match callee {
                    "__print_int" => "@taut_rt_print_int",
                    "__print_float" => "@taut_rt_print_float",
                    "__print_bool" => "@taut_rt_print_bool",
                    "__print_text" => "@taut_rt_print_text",
                    "__print_int_part" => "@taut_rt_print_int_part",
                    "__print_float_part" => "@taut_rt_print_float_part",
                    "__print_bool_part" => "@taut_rt_print_bool_part",
                    _ => "@taut_rt_print_text_part",
                };
                let ar = self.val_reg(args[0]);
                self.code.push_str(&format!(
                    "  %mv_{} = call i64 {}(i64 {})\n",
                    dst.0, rt_sym, ar
                ));
                return Ok(());
            }
            "len" if args.len() == 1
                && !self.env.fn_metas.contains_key("len")
                && !self.env.extern_fns.contains_key("len") =>
            {
                if let Some(MirValKind::FixedArray(meta)) = self.types.val_kinds.get(&args[0]) {
                    self.code
                        .push_str(&format!("  %mv_{} = add i64 {}, 0\n", dst.0, meta.len));
                    return Ok(());
                }
                let ar = self.val_reg(args[0]);
                let is_bytes_slice = self
                    .types
                    .val_type_strs
                    .get(&args[0])
                    .is_some_and(|n| n == "BytesSlice");
                let sym = if is_bytes_slice {
                    "@taut_slice_len"
                } else {
                    "@__tn_rc_len"
                };
                self.code.push_str(&format!(
                    "  %mv_{} = call i64 {}(i64 {})\n",
                    dst.0, sym, ar
                ));
                return Ok(());
            }
            "null_ptr" if args.is_empty() => {
                self.code
                    .push_str(&format!("  %mv_{} = add i64 0, 0\n", dst.0));
                return Ok(());
            }
            "ptr_is_null" if args.len() == 1 => {
                let pr = self.val_reg(args[0]);
                let c = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = icmp eq i64 {}, 0\n  %mv_{} = zext i1 {} to i64\n",
                    c, pr, dst.0, c
                ));
                return Ok(());
            }
            "ptr_of" | "mut_ptr_of" if args.len() == 1 => {
                if let Some(sname) = self.types.load_local_names.get(&args[0]).cloned()
                    && let Some((cslot, _, _, _)) = self.stack_cstruct_slots.get(&sname).cloned()
                {
                    self.code.push_str(&format!(
                        "  %mv_{} = ptrtoint ptr {} to i64\n",
                        dst.0, cslot
                    ));
                    return Ok(());
                }
                let v = self.val_reg(args[0]);
                let is_buf = matches!(
                    self.types.val_kinds.get(&args[0]),
                    Some(
                        MirValKind::Bytes
                            | MirValKind::Text
                            | MirValKind::FixedArray(_)
                            | MirValKind::Record {
                                is_c_struct: true,
                                ..
                            }
                    )
                );
                if is_buf {
                    if callee == "mut_ptr_of"
                        && let Some(sname) = self.types.load_local_names.get(&args[0]).cloned()
                    {
                        let uniq = self.emit_ensure_unique_cstruct_or_stack(&v);
                        if let Some(slot) = self.local_slots.get(&sname).cloned() {
                            if matches!(
                                self.rc.slot_ownership.get(&sname),
                                Some(SlotOwnership::InoutParam { .. })
                            ) {
                                let ai = self.fresh_tmp();
                                let ap = self.fresh_tmp();
                                self.code.push_str(&format!(
                                    "  {} = load i64, ptr {}\n  {} = inttoptr i64 {} to ptr\n  store i64 {}, ptr {}, align 8, !tbaa !14\n",
                                    ai, slot, ap, ai, uniq, ap
                                ));
                            } else {
                                self.code
                                    .push_str(&format!("  store i64 {}, ptr {}\n", uniq, slot));
                            }
                        }
                        self.code.push_str(&format!(
                            "  %mv_{} = call i64 @__tn_cstruct_data_ptr(i64 {})\n",
                            dst.0, uniq
                        ));
                    } else {
                        self.code.push_str(&format!(
                            "  %mv_{} = call i64 @__tn_cstruct_data_ptr(i64 {})\n",
                            dst.0, v
                        ));
                    }
                } else {
                    // Spill non-local scalar to temporary stack slot and take address.
                    self.slot_id += 1;
                    let s = format!("%ptrof_{}", self.slot_id);
                    self.entry_allocas
                        .push_str(&format!("  {} = alloca i64\n", s));
                    self.code.push_str(&format!(
                        "  store i64 {}, ptr {}\n  %mv_{} = ptrtoint ptr {} to i64\n",
                        v, s, dst.0, s
                    ));
                }
                return Ok(());
            }
            "__ptr_add" if args.len() == 3 => {
                let p = self.val_reg(args[0]);
                let n = self.val_reg(args[1]);
                let sz = self.val_reg(args[2]);
                let off = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = mul i64 {}, {}\n  %mv_{} = add i64 {}, {}\n",
                    off, n, sz, dst.0, p, off
                ));
                return Ok(());
            }
            "ptr_read" | "volatile_read" if args.len() == 1 => {
                let pr = self.val_reg(args[0]);
                let bp = self.fresh_tmp();
                self.code
                    .push_str(&format!("  {} = inttoptr i64 {} to ptr\n", bp, pr));
                let elem_ty = self.pointee_type_expr_of(args[0]);
                let lv = self.emit_c_mem_load_ptr(&bp, 0, &elem_ty, callee == "volatile_read");
                self.code
                    .push_str(&format!("  %mv_{} = add i64 {}, 0\n", dst.0, lv));
                return Ok(());
            }
            "ptr_write" | "volatile_write" if args.len() == 2 => {
                let pr = self.val_reg(args[0]);
                let vr = self.val_reg(args[1]);
                let bp = self.fresh_tmp();
                self.code
                    .push_str(&format!("  {} = inttoptr i64 {} to ptr\n", bp, pr));
                let elem_ty = self.pointee_type_expr_of(args[0]);
                self.emit_c_mem_store_ptr(&bp, 0, &vr, &elem_ty, callee == "volatile_write");
                self.code
                    .push_str(&format!("  %mv_{} = add i64 0, 0\n", dst.0));
                return Ok(());
            }
            "c_call_ptr" | "c_call_ptr_pair" if !args.is_empty() => {
                let fp_i64 = self.val_reg(args[0]);
                let fp_ptr = self.fresh_tmp();
                self.code
                    .push_str(&format!("  {} = inttoptr i64 {} to ptr\n", fp_ptr, fp_i64));
                let call_args: Vec<String> = args[1..]
                    .iter()
                    .map(|&a| format!("i64 {}", self.val_reg(a)))
                    .collect();
                if callee == "c_call_ptr" {
                    self.code.push_str(&format!(
                        "  %mv_{} = call i64 {}({})\n",
                        dst.0,
                        fp_ptr,
                        call_args.join(", ")
                    ));
                } else {
                    let pair = self.fresh_tmp();
                    let r0 = self.fresh_tmp();
                    let r1 = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call {{ i64, i64 }} {}({})\n  {} = extractvalue {{ i64, i64 }} {}, 0\n  {} = extractvalue {{ i64, i64 }} {}, 1\n  %mv_{} = call i64 @taut_rc_alloc(i64 {}, i64 2)\n  call void @__tn_slot_set_prim(i64 %mv_{}, i64 0, i64 {})\n  call void @__tn_slot_set_prim(i64 %mv_{}, i64 1, i64 {})\n",
                        pair, fp_ptr, call_args.join(", "), r0, pair, r1, pair,
                        dst.0, TAG_TUPLE, dst.0, r0, dst.0, r1
                    ));
                }
                return Ok(());
            }
            "atomic_fence" if args.len() == 1 => {
                let ord_kw = match self.types.const_ints.get(&args[0]).copied() {
                    Some(1) => "acquire",
                    Some(2) => "release",
                    Some(3) => "acq_rel",
                    _ => "seq_cst",
                };
                self.code
                    .push_str(&format!("  fence {}\n  %mv_{} = add i64 0, 0\n", ord_kw, dst.0));
                return Ok(());
            }
            "asm_memory_barrier" if args.is_empty() => {
                self.code.push_str(&format!(
                    "  call void asm sideeffect \"\", \"~{{memory}}\"()\n  %mv_{} = add i64 0, 0\n",
                    dst.0
                ));
                return Ok(());
            }
            "raw_asm" if args.len() == 1 => {
                let tmpl = self.const_texts.get(&args[0]).cloned().ok_or_else(|| {
                    "`raw_asm(tmpl)` requires a compile-time constant string template".to_string()
                })?;
                let escaped = super::super::ir_module::escape_llvm_bytes(tmpl.as_bytes());
                self.code.push_str(&format!(
                    "  call void asm sideeffect \"{}\", \"~{{memory}}\"()\n  %mv_{} = add i64 0, 0\n",
                    escaped, dst.0
                ));
                return Ok(());
            }
            "atomic_load_raw" if args.len() == 2 => {
                let p = self.val_reg(args[0]);
                let ord_kw = match self.types.const_ints.get(&args[1]).copied() {
                    Some(0) => "monotonic",
                    Some(1) => "acquire",
                    _ => "seq_cst",
                };
                let pr = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = inttoptr i64 {} to ptr\n  %mv_{} = load atomic i64, ptr {} {}, align 8\n",
                    pr, p, dst.0, pr, ord_kw
                ));
                return Ok(());
            }
            "atomic_store_raw" if args.len() == 3 => {
                let p = self.val_reg(args[0]);
                let v = self.val_reg(args[1]);
                let ord_kw = match self.types.const_ints.get(&args[2]).copied() {
                    Some(0) => "monotonic",
                    Some(2) => "release",
                    _ => "seq_cst",
                };
                let pr = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = inttoptr i64 {} to ptr\n  store atomic i64 {}, ptr {} {}, align 8\n  %mv_{} = add i64 0, 0\n",
                    pr, p, v, pr, ord_kw, dst.0
                ));
                return Ok(());
            }
            "atomic_xchg_raw" | "atomic_fetch_add_raw" | "atomic_fetch_sub_raw"
                if args.len() == 3 =>
            {
                let p = self.val_reg(args[0]);
                let v = self.val_reg(args[1]);
                let op_kw = match callee {
                    "atomic_xchg_raw" => "xchg",
                    "atomic_fetch_add_raw" => "add",
                    _ => "sub",
                };
                let ord_kw = match self.types.const_ints.get(&args[2]).copied() {
                    Some(0) => "monotonic",
                    Some(1) => "acquire",
                    Some(2) => "release",
                    Some(3) => "acq_rel",
                    _ => "seq_cst",
                };
                let pr = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = inttoptr i64 {} to ptr\n  %mv_{} = atomicrmw {} ptr {}, i64 {} {}, align 8\n",
                    pr, p, dst.0, op_kw, pr, v, ord_kw
                ));
                return Ok(());
            }
            "atomic_cas_raw" | "atomic_cas_val_raw" if args.len() == 5 => {
                let p = self.val_reg(args[0]);
                let exp = self.val_reg(args[1]);
                let des = self.val_reg(args[2]);
                let succ_kw = match self.types.const_ints.get(&args[3]).copied() {
                    Some(0) => "monotonic",
                    Some(1) => "acquire",
                    Some(2) => "release",
                    Some(3) => "acq_rel",
                    _ => "seq_cst",
                };
                let fail_kw = match self.types.const_ints.get(&args[4]).copied() {
                    Some(0) => "monotonic",
                    Some(1) => "acquire",
                    _ => "seq_cst",
                };
                let (eff_succ, eff_fail) = match (succ_kw, fail_kw) {
                    ("monotonic", "acquire")
                    | ("monotonic", "seq_cst")
                    | ("acquire", "seq_cst")
                    | ("release", "acquire")
                    | ("release", "seq_cst")
                    | ("acq_rel", "seq_cst") => ("seq_cst", "seq_cst"),
                    pair => pair,
                };
                let pr = self.fresh_tmp();
                let pair_r = self.fresh_tmp();
                if callee == "atomic_cas_raw" {
                    let ok_b = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = inttoptr i64 {} to ptr\n  {} = cmpxchg ptr {}, i64 {}, i64 {} {} {}, align 8\n  {} = extractvalue {{ i64, i1 }} {}, 1\n  %mv_{} = zext i1 {} to i64\n",
                        pr, p, pair_r, pr, exp, des, eff_succ, eff_fail, ok_b, pair_r, dst.0, ok_b
                    ));
                } else {
                    self.code.push_str(&format!(
                        "  {} = inttoptr i64 {} to ptr\n  {} = cmpxchg ptr {}, i64 {}, i64 {} {} {}, align 8\n  %mv_{} = extractvalue {{ i64, i1 }} {}, 0\n",
                        pr, p, pair_r, pr, exp, des, eff_succ, eff_fail, dst.0, pair_r
                    ));
                }
                return Ok(());
            }
            "math_sqrt" if args.len() == 1 => {
                let v = self.val_reg(args[0]);
                if matches!(
                    self.types.val_kinds.get(&args[0]),
                    Some(MirValKind::Scalar(MirType::Float32))
                ) {
                    let i32v = self.fresh_tmp();
                    let fv = self.fresh_tmp();
                    let sq = self.fresh_tmp();
                    let out32 = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = trunc i64 {} to i32\n  {} = bitcast i32 {} to float\n  {} = call float @llvm.sqrt.f32(float {})\n  {} = bitcast float {} to i32\n  %mv_{} = zext i32 {} to i64\n",
                        i32v, v, fv, i32v, sq, fv, out32, sq, dst.0, out32
                    ));
                } else {
                    let dv = self.fresh_tmp();
                    let sq = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = bitcast i64 {} to double\n  {} = call double @llvm.sqrt.f64(double {})\n  %mv_{} = bitcast double {} to i64\n",
                        dv, v, sq, dv, dst.0, sq
                    ));
                }
                return Ok(());
            }
            "f32_from_bits" | "f32_to_bits" if args.len() == 1 => {
                let v = self.val_reg(args[0]);
                self.code.push_str(&format!(
                    "  %mv_{} = and i64 {}, 4294967295\n",
                    dst.0, v
                ));
                return Ok(());
            }
            "f64_from_bits" | "f64_to_bits" if args.len() == 1 => {
                let v = self.val_reg(args[0]);
                self.code
                    .push_str(&format!("  %mv_{} = add i64 {}, 0\n", dst.0, v));
                return Ok(());
            }
            "clz" | "ctz" | "popcnt" | "bswap16" | "bswap32" | "bswap64" if args.len() == 1 => {
                let v = self.val_reg(args[0]);
                match callee {
                    "clz" => self.code.push_str(&format!(
                        "  %mv_{} = call i64 @llvm.ctlz.i64(i64 {}, i1 false)\n",
                        dst.0, v
                    )),
                    "ctz" => self.code.push_str(&format!(
                        "  %mv_{} = call i64 @llvm.cttz.i64(i64 {}, i1 false)\n",
                        dst.0, v
                    )),
                    "popcnt" => self.code.push_str(&format!(
                        "  %mv_{} = call i64 @llvm.ctpop.i64(i64 {})\n",
                        dst.0, v
                    )),
                    "bswap16" => {
                        let t = self.fresh_tmp();
                        let b = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = trunc i64 {} to i16\n  {} = call i16 @llvm.bswap.i16(i16 {})\n  %mv_{} = zext i16 {} to i64\n",
                            t, v, b, t, dst.0, b
                        ));
                    }
                    "bswap32" => {
                        let t = self.fresh_tmp();
                        let b = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = trunc i64 {} to i32\n  {} = call i32 @llvm.bswap.i32(i32 {})\n  %mv_{} = zext i32 {} to i64\n",
                            t, v, b, t, dst.0, b
                        ));
                    }
                    _ => self.code.push_str(&format!(
                        "  %mv_{} = call i64 @llvm.bswap.i64(i64 {})\n",
                        dst.0, v
                    )),
                }
                return Ok(());
            }
            "rotl64" | "rotr64" if args.len() == 2 => {
                let x = self.val_reg(args[0]);
                let n = self.val_reg(args[1]);
                let intr = if callee == "rotl64" {
                    "@llvm.fshl.i64"
                } else {
                    "@llvm.fshr.i64"
                };
                self.code.push_str(&format!(
                    "  %mv_{} = call i64 {}(i64 {}, i64 {}, i64 {})\n",
                    dst.0, intr, x, x, n
                ));
                return Ok(());
            }
            "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "saturating_add"
            | "saturating_sub" | "saturating_mul"
                if args.len() == 2 =>
            {
                self.emit_wrapping_or_sat_binop(dst, callee, args[0], args[1]);
                return Ok(());
            }
            "push" | "list_push" if args.len() == 2 => {
                self.emit_push_call(bid, ii, dst, args[0], args[1])?;
                return Ok(());
            }
            "list_filled" if args.len() == 2 => {
                self.emit_list_filled_call(dst, args[0], args[1])?;
                return Ok(());
            }
            "list_pop_shrink" if args.len() == 1 => {
                let xs = self.emit_acquire_owned(args[0], ConsumeSite::Inst(bid, ii, 0));
                self.code.push_str(&format!(
                    "  %mv_{} = call i64 @__tn_list_pop_shrink(i64 {})\n",
                    dst.0, xs
                ));
                return Ok(());
            }
            "__rc_tag" if args.len() == 1 => {
                let v = self.val_reg(args[0]);
                self.code.push_str(&format!(
                    "  %mv_{} = call i64 @taut_rc_get_tag(i64 {})\n",
                    dst.0, v
                ));
                return Ok(());
            }
            "panic" if args.len() == 1 => {
                let msg = self.val_reg(args[0]);
                let file_s = self.env.source_file_for_span(self.f.span);
                let file_p = self.emit_cstr_ptr_i64(&file_s);
                let line = self.val_line(dst);
                self.code.push_str(&format!(
                    "  %mv_{} = call i64 @taut_rt_panic(i64 {}, i64 {}, i64 {})\n",
                    dst.0, msg, file_p, line
                ));
                return Ok(());
            }
            "yield_val" if args.len() == 1 => {
                let v = self.val_reg(args[0]);
                self.code.push_str(&format!(
                    "  %mv_{} = call i64 @taut_async_yield_create(i64 {})\n",
                    dst.0, v
                ));
                return Ok(());
            }
            "block_on" if args.len() == 1 => {
                let f_owned = self.emit_acquire_owned(args[0], ConsumeSite::Inst(bid, ii, 0));
                self.code.push_str(&format!(
                    "  %mv_{} = call i64 @taut_async_block_on(i64 {})\n",
                    dst.0, f_owned
                ));
                return Ok(());
            }
            "async_task" if args.len() == 1 => {
                let f_owned = self.emit_acquire_owned(args[0], ConsumeSite::Inst(bid, ii, 0));
                self.code
                    .push_str(&format!("  %mv_{} = add i64 {}, 0\n", dst.0, f_owned));
                return Ok(());
            }
            "future_poll" if args.len() == 1 => {
                let fut = self.val_reg(args[0]);
                let rdy = self.fresh_tmp();
                let cmp = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = call i64 @taut_async_poll_frame(i64 {})\n  {} = icmp ne i64 {}, 0\n  %mv_{} = zext i1 {} to i64\n",
                    rdy, fut, cmp, rdy, dst.0, cmp
                ));
                return Ok(());
            }
            "future_result" if args.len() == 1 => {
                let fut = self.val_reg(args[0]);
                self.code.push_str(&format!(
                    "  %mv_{} = call i64 @taut_async_take_result(i64 {})\n",
                    dst.0, fut
                ));
                return Ok(());
            }
            "future_wait_hint" if args.len() == 1 => {
                let fut = self.val_reg(args[0]);
                self.code.push_str(&format!(
                    "  %mv_{} = call i64 @taut_async_wait_hint(i64 {})\n",
                    dst.0, fut
                ));
                return Ok(());
            }
            "task_spawn" if args.len() == 1 && self.env.syscall_map.contains_key("task_spawn") => {
                let cl = self.emit_acquire_owned(args[0], ConsumeSite::Inst(bid, ii, 0));
                self.code.push_str(&format!(
                    "  %mv_{} = call i64 @taut_sched_spawn_owned(i64 {})\n",
                    dst.0, cl
                ));
                return Ok(());
            }
            "rc_freeze_immortal" if args.len() == 1 => {
                let av = self.val_reg(args[0]);
                if self.types.is_val_rc(args[0]) || self.types.is_val_rc(dst) {
                    self.code.push_str(&format!(
                        "  %mv_{} = call i64 @taut_rc_freeze_immortal(i64 {})\n",
                        dst.0, av
                    ));
                } else {
                    self.code
                        .push_str(&format!("  %mv_{} = add i64 {}, 0\n", dst.0, av));
                }
                return Ok(());
            }
            "rc_is_immortal" if args.len() == 1 => {
                let av = self.val_reg(args[0]);
                if self.types.is_val_rc(args[0]) {
                    let raw = self.fresh_tmp();
                    let b = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @taut_rc_is_immortal(i64 {})\n  {} = icmp ne i64 {}, 0\n  %mv_{} = zext i1 {} to i64\n",
                        raw, av, b, raw, dst.0, b
                    ));
                } else {
                    self.code
                        .push_str(&format!("  %mv_{} = add i64 0, 0\n", dst.0));
                }
                return Ok(());
            }
            _ => {}
        }

        // 4. Native LLVM SIMD vector builtins (must precede CORE_SYSCALLS!)
        if self.try_emit_simd_call(bid, ii, dst, callee, args)? {
            return Ok(());
        }

        // 5. `extern "C"` declarations (full C ABI Direct/Pair/Indirect + variadic)
        if let Some(ef) = self.env.extern_fns.get(callee).cloned() {
            self.emit_extern_c_call_mir(dst, &ef, args)?;
            return Ok(());
        }

        // 6. Consuming COW runtime builtins (`bytes_*`, `list_clear`, `list_extend`)
        if is_consuming_cow_builtin(callee)
            && !args.is_empty()
            && let Some(&csym) = self.env.syscall_map.get(callee)
        {
            let a0 = self.emit_acquire_owned(args[0], ConsumeSite::Inst(bid, ii, 0));
            let mut avals = Vec::with_capacity(args.len());
            avals.push(format!("i64 {}", a0));
            for &a in &args[1..] {
                avals.push(format!("i64 {}", self.val_reg(a)));
            }
            let target_sym = match csym {
                "taut_bytes_set" => "__tn_bytes_set",
                _ => csym,
            };
            self.code.push_str(&format!(
                "  %mv_{} = call i64 @{}({})\n",
                dst.0,
                target_sym,
                avals.join(", ")
            ));
            return Ok(());
        }

        // 7. Standard `CORE_SYSCALLS`
        if let Some(&csym) = self.env.syscall_map.get(callee) {
            let avals: Vec<String> = args
                .iter()
                .map(|&a| format!("i64 {}", self.val_reg(a)))
                .collect();
            let target_sym = match csym {
                "taut_byte_at" => "__tn_byte_at",
                "taut_buf_push_byte" => "__tn_buf_push_byte",
                "taut_buf_push_str" => "__tn_buf_push_str",
                "taut_buf_push_slice" => "__tn_buf_push_slice",
                "taut_bytes_get" => "__tn_bytes_get",
                "taut_bytes_len" => "__tn_bytes_len",
                "taut_text_eq" => "__tn_text_eq",
                _ => csym,
            };
            self.code.push_str(&format!(
                "  %mv_{} = call i64 @{}({})\n",
                dst.0,
                target_sym,
                avals.join(", ")
            ));
            return Ok(());
        }

        // 8. User-defined Taut direct call (`@taut_fn_<callee>`, with optional `inout` slots)
        self.emit_direct_taut_call(dst, callee, args)
    }

    pub(super) fn emit_direct_taut_call(
        &mut self,
        dst: MirVal,
        callee: &str,
        args: &[MirVal],
    ) -> Result<(), String> {
        let meta = self.env.fn_metas.get(callee).cloned();
        let wbs = self
            .mfn
            .call_inout_writebacks
            .get(&dst)
            .cloned()
            .unwrap_or_default();
        let wb_by_idx: BTreeMap<usize, String> = wbs.into_iter().collect();

        let mut call_args = Vec::with_capacity(args.len());
        let mut temp_writebacks: Vec<(String, String)> = Vec::new();
        for (idx, &a) in args.iter().enumerate() {
            let is_inout = meta
                .as_ref()
                .and_then(|m| m.params_inout.get(idx).copied())
                .unwrap_or(false);
            if is_inout {
                if let Some(sname) = wb_by_idx.get(&idx) {
                    let cur = self.load_slot_current_val(sname)?;
                    self.slot_id += 1;
                    let tmp_slot = format!("%io_{}_{}", self.slot_id, idx);
                    self.entry_allocas
                        .push_str(&format!("  {} = alloca i64, align 8\n", tmp_slot));
                    let addr_i = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  store i64 {}, ptr {}, align 8, !tbaa !14\n  {} = ptrtoint ptr {} to i64\n",
                        cur, tmp_slot, addr_i, tmp_slot
                    ));
                    call_args.push(format!("i64 {}", addr_i));
                    temp_writebacks.push((sname.clone(), tmp_slot));
                } else {
                    // Fallback: pass temp stack slot initialized with `a`.
                    let vr = self.val_reg(a);
                    self.slot_id += 1;
                    let tmp_slot = format!("%io_{}_{}", self.slot_id, idx);
                    self.entry_allocas
                        .push_str(&format!("  {} = alloca i64, align 8\n", tmp_slot));
                    let addr_i = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  store i64 {}, ptr {}, align 8, !tbaa !14\n  {} = ptrtoint ptr {} to i64\n",
                        vr, tmp_slot, addr_i, tmp_slot
                    ));
                    call_args.push(format!("i64 {}", addr_i));
                }
            } else {
                call_args.push(format!("i64 {}", self.val_reg(a)));
            }
        }
        if let Some(lname) = self.opt.sret_call_targets.get(&dst).cloned()
            && let Some((sslot, _)) = self.stack_pod_sret_slots.get(&lname).cloned()
        {
            let mut sret_args = Vec::with_capacity(1 + call_args.len());
            sret_args.push(format!("ptr {}", sslot));
            sret_args.extend(call_args);
            let sym = super::opt_abi::llvm_sret_symbol(callee);
            self.code.push_str(&format!(
                "  call void @{}({})\n",
                sym,
                sret_args.join(", ")
            ));
        } else if self.opt.unboxed_opt_calls.contains_key(&dst) {
            let sym = super::opt_abi::llvm_opt_unboxed_symbol(callee);
            let raw = self.fresh_tmp();
            let tag_i1 = self.fresh_tmp();
            let pay_i64 = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = call {{ i1, i64 }} @{}({})\n  {} = extractvalue {{ i1, i64 }} {}, 0\n  {} = extractvalue {{ i1, i64 }} {}, 1\n",
                raw, sym, call_args.join(", "), tag_i1, raw, pay_i64, raw
            ));
            self.unboxed_opt_regs.insert(dst, (tag_i1, pay_i64));
        } else {
            let range_suffix = if !self.proofs.is_rt_core_kernel
                && let Some((lo, hi)) =
                    super::opt_proofs::verified_callee_return_range(callee, self.env)
                && let Some(md_id) = self.intern_range_md(lo, hi)
            {
                format!(", !range !{}", md_id)
            } else {
                String::new()
            };
            self.code.push_str(&format!(
                "  %mv_{} = call i64 @taut_fn_{}({}){}\n",
                dst.0,
                sanitize(callee),
                call_args.join(", "),
                range_suffix
            ));
        }
        for (sname, tmp_slot) in temp_writebacks {
            let updated = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = load i64, ptr {}, align 8, !tbaa !14\n",
                updated, tmp_slot
            ));
            self.store_slot_raw_val(&sname, &updated)?;
        }
        Ok(())
    }
}
