//! Local Slot, Memory, Unary/Binary Arithmetic, Flat-POD Loop Cache & Switch-Chain Emission
//! for Single-Source `taut-mir` -> LLVM 22 IR Codegen.

use super::rc::{ConsumeSite, SlotOwnership};
use super::types::MirValKind;
use super::*;
use std::collections::BTreeSet;
use taut_mir::{BasicBlock, MirInst, MirTerminator, MirType, MirVal};

impl<'a, 'b, 'e> MirFnEmitter<'a, 'b, 'e> {
    pub(super) fn has_flat_pod_loop_edge_ops(&self, from_bb: u32, to_bb: u32) -> bool {
        self.opt.flat_pod_loops.iter().any(|lp| {
            (from_bb == lp.preheader_bb && to_bb == lp.header_bb)
                || (lp.body_bbs.contains(&from_bb) && !lp.body_bbs.contains(&to_bb))
        })
    }

    pub(super) fn emit_flat_pod_loop_edge_ops(&mut self, from_bb: u32, to_bb: u32) {
        let loops: Vec<(bool, bool, String, usize)> = self
            .opt
            .flat_pod_loops
            .iter()
            .filter_map(|lp| {
                let is_init = from_bb == lp.preheader_bb && to_bb == lp.header_bb;
                let is_exit = lp.body_bbs.contains(&from_bb) && !lp.body_bbs.contains(&to_bb);
                if is_init || is_exit {
                    Some((is_init, is_exit, lp.list_local.clone(), lp.layout.elem_bytes))
                } else {
                    None
                }
            })
            .collect();
        for (is_init, is_exit, lname, elem_bytes) in loops {
            if is_init {
                self.emit_init_flat_pod_loop_cache(&lname, elem_bytes);
            }
            if is_exit {
                self.emit_flush_flat_pod_loop_cache(&lname);
            }
        }
    }

    pub(super) fn emit_flush_flat_pod_loops_on_return(&mut self, bid: u32) {
        let names: Vec<String> = self
            .opt
            .flat_pod_loops
            .iter()
            .filter(|lp| lp.body_bbs.contains(&bid))
            .map(|lp| lp.list_local.clone())
            .collect();
        for lname in names {
            self.emit_flush_flat_pod_loop_cache(&lname);
        }
    }

    pub(super) fn emit_init_flat_pod_loop_cache(&mut self, lname: &str, elem_bytes: usize) {
        let Some((len_slot, cap_slot, _)) = self.loop_pod_cache_slots.get(lname).cloned() else {
            return;
        };
        let Some(vslot) = self.local_slots.get(lname).cloned() else {
            return;
        };
        let xs = self.fresh_tmp();
        let nz = self.fresh_tmp();
        let chk_l = self.fresh_lbl("fpod_init_chk");
        let ok_l = self.fresh_lbl("fpod_init_ok");
        let zero_l = self.fresh_lbl("fpod_init_z");
        let done_l = self.fresh_lbl("fpod_init_done");
        let obj = self.fresh_tmp();
        let rc_v = self.fresh_tmp();
        let is_u = self.fresh_tmp();
        let tp = self.fresh_tmp();
        let tag = self.fresh_tmp();
        let is_t = self.fresh_tmp();
        let both = self.fresh_tmp();
        let lp = self.fresh_tmp();
        let cur_len = self.fresh_tmp();
        let cp = self.fresh_tmp();
        let cap_w = self.fresh_tmp();
        let cap_b = self.fresh_tmp();
        let cap_e = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = load i64, ptr {}\n  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = inttoptr i64 {} to ptr\n  {} = load i64, ptr {}, align 8, !tbaa !6\n  {} = icmp eq i64 {}, 1\n  {} = getelementptr inbounds i8, ptr {}, i64 8\n  {} = load i64, ptr {}, align 8, !tbaa !7\n  {} = icmp eq i64 {}, 21\n  {} = and i1 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8, !tbaa !8\n  store i64 {}, ptr {}, align 8\n  {} = getelementptr inbounds i8, ptr {}, i64 24\n  {} = load i64, ptr {}, align 8, !tbaa !12\n  {} = shl i64 {}, 3\n  {} = udiv i64 {}, {}\n  store i64 {}, ptr {}, align 8\n  br label %{}\n{}:\n  store i64 0, ptr {}, align 8\n  store i64 0, ptr {}, align 8\n  br label %{}\n{}:\n",
            xs, vslot, nz, xs, nz, chk_l, zero_l,
            chk_l, obj, xs, rc_v, obj, is_u, rc_v, tp, obj, tag, tp, is_t, tag, both, is_u, is_t, both, ok_l, zero_l,
            ok_l, lp, obj, cur_len, lp, cur_len, len_slot, cp, obj, cap_w, cp, cap_b, cap_w, cap_e, cap_b, elem_bytes, cap_e, cap_slot, done_l,
            zero_l, len_slot, cap_slot, done_l,
            done_l
        ));
        self.cur_lbl = done_l;
    }

    pub(super) fn emit_flush_flat_pod_loop_cache(&mut self, lname: &str) {
        let Some((len_slot, cap_slot, _)) = self.loop_pod_cache_slots.get(lname).cloned() else {
            return;
        };
        let Some(vslot) = self.local_slots.get(lname).cloned() else {
            return;
        };
        let cap_v = self.fresh_tmp();
        let active = self.fresh_tmp();
        let do_l = self.fresh_lbl("fpod_flush_do");
        let done_l = self.fresh_lbl("fpod_flush_done");
        let xs = self.fresh_tmp();
        let obj = self.fresh_tmp();
        let lp = self.fresh_tmp();
        let len_v = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = load i64, ptr {}, align 8\n  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = load i64, ptr {}\n  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8\n  store i64 {}, ptr {}, align 8, !tbaa !8\n  br label %{}\n{}:\n",
            cap_v, cap_slot, active, cap_v, active, do_l, done_l,
            do_l, xs, vslot, obj, xs, lp, obj, len_v, len_slot, len_v, lp, done_l,
            done_l
        ));
        self.cur_lbl = done_l;
    }

    pub(super) fn emit_load_local(&mut self, dst: MirVal, name: &str) -> Result<(), String> {
        if self.opt.is_stack_promoted_local(name) {
            return Ok(());
        }
        let slot = self
            .local_slots
            .get(name)
            .cloned()
            .ok_or_else(|| format!("MIR local `{}` missing slot in `{}`", name, self.f.name))?;
        match self.rc.slot_ownership.get(name).copied() {
            Some(SlotOwnership::InoutParam { .. }) => {
                let ai = self.fresh_tmp();
                let ap = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = load i64, ptr {}\n  {} = inttoptr i64 {} to ptr\n  %mv_{} = load i64, ptr {}, align 8, !tbaa !14\n",
                    ai, slot, ap, ai, dst.0, ap
                ));
            }
            _ => {
                if let Some(&(w @ (1 | 2 | 4), signed, false)) =
                    self.types.addr_taken_locals.get(name)
                {
                    let ity = match w {
                        1 => "i8",
                        2 => "i16",
                        _ => "i32",
                    };
                    let ld = self.fresh_tmp();
                    if matches!(
                        self.types.val_kinds.get(&dst),
                        Some(MirValKind::Scalar(MirType::Bool))
                    ) {
                        let nz = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = load i8, ptr {}, align 1\n  {} = icmp ne i8 {}, 0\n  %mv_{} = zext i1 {} to i64\n",
                            ld, slot, nz, ld, dst.0, nz
                        ));
                    } else {
                        let ext = if signed { "sext" } else { "zext" };
                        self.code.push_str(&format!(
                            "  {} = load {}, ptr {}, align 1\n  %mv_{} = {} {} {} to i64\n",
                            ld, ity, slot, dst.0, ext, ity, ld
                        ));
                    }
                } else {
                    let range_suffix = if !self.proofs.is_rt_core_kernel
                        && let Some(&(lo, hi)) = self.proofs.param_ranges.get(name)
                        && let Some(md_id) = self.intern_range_md(lo, hi)
                    {
                        format!(", !range !{}", md_id)
                    } else {
                        String::new()
                    };
                    self.code.push_str(&format!(
                        "  %mv_{} = load i64, ptr {}{}\n",
                        dst.0, slot, range_suffix
                    ));
                }
            }
        }
        Ok(())
    }

    pub(super) fn emit_store_local(
        &mut self,
        bid: u32,
        ii: usize,
        name: &str,
        val: MirVal,
    ) -> Result<(), String> {
        if self.opt.is_stack_promoted_local(name) {
            return Ok(());
        }
        let own = self
            .rc
            .slot_ownership
            .get(name)
            .copied()
            .unwrap_or(SlotOwnership::Scalar);
        // If storing a value into a `StackArray` local (e.g. `var b [UInt8; 512] = a` value copy):
        if let Some(MirValKind::FixedArray(meta)) = self.types.slot_kinds.get(name).cloned() {
            let src_reg = self.val_reg(val);
            // If `val` was freshly stack-allocated right here (`AllocList` / `list_filled`),
            // store its stack `TautObj*` directly if slot is still 0, or copy bytes if already bound!
            let slot = self.local_slots.get(name).cloned().ok_or_else(|| {
                format!("MIR local `{}` missing slot in `{}`", name, self.f.name)
            })?;
            let is_fresh_arr = !matches!(own, SlotOwnership::InoutParam { .. })
                && self.mfn.blocks.iter().any(|b| {
                    b.insts.iter().any(|i| match i {
                        MirInst::AllocList { dst, .. } => *dst == val,
                        MirInst::Call { dst, callee, .. } => {
                            *dst == val
                                && matches!(
                                    callee.as_str(),
                                    "list_filled" | "__list_filled" | "list_repeat"
                                )
                        }
                        _ => false,
                    })
                });
            if is_fresh_arr && !self.stack_array_slots.contains_key(name) {
                self.code
                    .push_str(&format!("  store i64 {}, ptr {}\n", src_reg, slot));
                return Ok(());
            }
            // Value-semantics copy into a fresh stack array alloca for `name` (or existing stack array / inout target)!
            let (stride, total_bytes, _, _) =
                types::stack_array_layout(&meta, self.env.records, self.env.layout_engine);
            let dst_obj = if matches!(own, SlotOwnership::InoutParam { .. }) {
                let ai = self.fresh_tmp();
                let ap = self.fresh_tmp();
                let cur = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = load i64, ptr {}\n  {} = inttoptr i64 {} to ptr\n  {} = load i64, ptr {}, align 8, !tbaa !14\n",
                    ai, slot, ap, ai, cur, ap
                ));
                cur
            } else if let Some((stka, _, _, _, _)) = self.stack_array_slots.get(name).cloned()
            {
                let d = self.fresh_tmp();
                self.code
                    .push_str(&format!("  {} = ptrtoint ptr {} to i64\n", d, stka));
                d
            } else {
                let (stka, _dp, obj, elem_ir, hdr_words) = self.emit_stack_array_alloca(&meta);
                self.stack_array_slots.insert(
                    name.to_string(),
                    (stka, elem_ir, meta.len, stride, hdr_words),
                );
                self.code
                    .push_str(&format!("  store i64 {}, ptr {}\n", obj, slot));
                obj
            };
            let dst_i = self.fresh_tmp();
            let dst_p = self.fresh_tmp();
            let src_i = self.fresh_tmp();
            let src_p = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n",
                dst_i, dst_obj, dst_p, dst_i, src_i, src_reg, src_p, src_i
            ));
            self.emit_memcpy_bytes(&dst_p, &src_p, total_bytes);
            return Ok(());
        }
        if own.is_owned_rc_cell() {
            if matches!(own, SlotOwnership::AsyncFrameVar { is_rc: true })
                && self.async_slot_get_vals.contains(&val)
            {
                let vr = self.val_reg(val);
                let slot = self.local_slots[name].clone();
                self.code
                    .push_str(&format!("  store i64 {}, ptr {}\n", vr, slot));
            } else {
                let new_owned = self.emit_acquire_owned(val, ConsumeSite::Inst(bid, ii, 0));
                if matches!(own, SlotOwnership::AsyncFrameVar { is_rc: true }) {
                    let slot = self.local_slots[name].clone();
                    let old = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = load i64, ptr {}\n  store i64 {}, ptr {}\n  call void @__tn_rc_dec(i64 {})\n",
                        old, slot, new_owned, slot, old
                    ));
                } else {
                    self.emit_store_rc_into_slot(name, &new_owned);
                }
            }
        } else {
            let vr = self.val_reg(val);
            self.emit_store_rc_into_slot(name, &vr);
        }
        Ok(())
    }

    pub(super) fn emit_addr_of_local(&mut self, dst: MirVal, name: &str) -> Result<(), String> {
        if let Some((cslot, _, _, _)) = self.stack_cstruct_slots.get(name).cloned() {
            self.code
                .push_str(&format!("  %mv_{} = ptrtoint ptr {} to i64\n", dst.0, cslot));
            return Ok(());
        }
        let slot = self
            .local_slots
            .get(name)
            .cloned()
            .ok_or_else(|| format!("MIR local `{}` missing slot in `{}`", name, self.f.name))?;
        if matches!(
            self.rc.slot_ownership.get(name),
            Some(SlotOwnership::InoutParam { .. })
        ) {
            self.code
                .push_str(&format!("  %mv_{} = load i64, ptr {}\n", dst.0, slot));
        } else {
            self.code
                .push_str(&format!("  %mv_{} = ptrtoint ptr {} to i64\n", dst.0, slot));
        }
        Ok(())
    }

    pub(super) fn emit_mem_load_inst(
        &mut self,
        dst: MirVal,
        ptr: MirVal,
        width_bytes: u8,
        signed: bool,
        is_bool: bool,
        volatile: bool,
    ) {
        let pr = self.val_reg(ptr);
        let bp = self.fresh_tmp();
        let vol = if volatile { "volatile " } else { "" };
        self.code
            .push_str(&format!("  {} = inttoptr i64 {} to ptr\n", bp, pr));
        if width_bytes == 8 {
            self.code.push_str(&format!(
                "  %mv_{} = load {}i64, ptr {}, align 1\n",
                dst.0, vol, bp
            ));
        } else {
            let ity = match width_bytes {
                1 => "i8",
                2 => "i16",
                _ => "i32",
            };
            let ld = self.fresh_tmp();
            if is_bool {
                let nz = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = load {}i8, ptr {}, align 1\n  {} = icmp ne i8 {}, 0\n  %mv_{} = zext i1 {} to i64\n",
                    ld, vol, bp, nz, ld, dst.0, nz
                ));
            } else {
                let ext = if signed { "sext" } else { "zext" };
                self.code.push_str(&format!(
                    "  {} = load {}{}, ptr {}, align 1\n  %mv_{} = {} {} {} to i64\n",
                    ld, vol, ity, bp, dst.0, ext, ity, ld
                ));
            }
        }
    }

    pub(super) fn emit_mem_store_inst(
        &mut self,
        ptr: MirVal,
        val: MirVal,
        width_bytes: u8,
        volatile: bool,
    ) {
        let pr = self.val_reg(ptr);
        let vr = self.val_reg(val);
        let bp = self.fresh_tmp();
        let vol = if volatile { "volatile " } else { "" };
        self.code
            .push_str(&format!("  {} = inttoptr i64 {} to ptr\n", bp, pr));
        if width_bytes == 8 {
            self.code.push_str(&format!(
                "  store {}i64 {}, ptr {}, align 1\n",
                vol, vr, bp
            ));
        } else {
            let ity = match width_bytes {
                1 => "i8",
                2 => "i16",
                _ => "i32",
            };
            let tr = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = trunc i64 {} to {}\n  store {}{} {}, ptr {}, align 1\n",
                tr, vr, ity, vol, ity, tr, bp
            ));
        }
    }

    fn emit_narrow_signed_range_guard(&mut self, res_reg: &str, bits: u8, line: usize) {
        let lo = -(1i64 << (bits - 1));
        let hi = (1i64 << (bits - 1)) - 1;
        let lt_lo = self.fresh_tmp();
        let gt_hi = self.fresh_tmp();
        let bad = self.fresh_tmp();
        let ok_lbl = self.fresh_lbl("nrov_ok");
        let trap_lbl = self.fresh_lbl("nrov_trap");
        self.code.push_str(&format!(
            "  {} = icmp slt i64 {}, {}\n  {} = icmp sgt i64 {}, {}\n  {} = or i1 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n",
            lt_lo, res_reg, lo, gt_hi, res_reg, hi, bad, lt_lo, gt_hi, bad, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl
        ));
        self.cur_lbl = ok_lbl;
    }

    fn emit_narrow_unsigned_hi_guard(&mut self, res_reg: &str, bits: u8, line: usize) {
        let hi = (1u64 << bits) - 1;
        let bad = self.fresh_tmp();
        let ok_lbl = self.fresh_lbl("unrov_ok");
        let trap_lbl = self.fresh_lbl("unrov_trap");
        self.code.push_str(&format!(
            "  {} = icmp ugt i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n",
            bad, res_reg, hi, bad, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl
        ));
        self.cur_lbl = ok_lbl;
    }

    pub(super) fn emit_unary_op(
        &mut self,
        dst: MirVal,
        op: &str,
        operand: MirVal,
        ty: MirType,
    ) -> Result<(), String> {
        let op_r = self.val_reg(operand);
        let op_kind = self.types.val_kinds.get(&operand).cloned();
        let half_kind = self.types.val_f16_or_bf16(operand, self.env.alias_bases);
        let is_f32 = half_kind.is_none()
            && (ty == MirType::Float32
                || matches!(op_kind, Some(MirValKind::Scalar(MirType::Float32))));
        let is_f64 = half_kind.is_none()
            && !is_f32
            && (ty == MirType::Float
                || matches!(op_kind, Some(MirValKind::Scalar(MirType::Float))));
        match op {
            "Copy" => {
                self.code
                    .push_str(&format!("  %mv_{} = add i64 {}, 0\n", dst.0, op_r));
            }
            "Neg" if half_kind.is_some() => {
                let is_f16 = half_kind.unwrap();
                let fv = self.emit_f16_or_bf16_to_f32(&op_r, is_f16);
                let nf = self.fresh_tmp();
                self.code
                    .push_str(&format!("  {} = fneg float {}\n", nf, fv));
                let dst_reg = format!("%mv_{}", dst.0);
                self.emit_f32_to_f16_or_bf16(&nf, is_f16, &dst_reg);
            }
            "Neg" if is_f32 => {
                let t = self.fresh_tmp();
                let fv = self.fresh_tmp();
                let nf = self.fresh_tmp();
                let b = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = trunc i64 {} to i32\n  {} = bitcast i32 {} to float\n  {} = fneg float {}\n  {} = bitcast float {} to i32\n  %mv_{} = zext i32 {} to i64\n",
                    t, op_r, fv, t, nf, fv, b, nf, dst.0, b
                ));
            }
            "Neg" if is_f64 => {
                let fv = self.fresh_tmp();
                let nf = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = bitcast i64 {} to double\n  {} = fneg double {}\n  %mv_{} = bitcast double {} to i64\n",
                    fv, op_r, nf, fv, dst.0, nf
                ));
            }
            "Neg" => {
                let proved = self.mfn.proved_no_overflow_vals.contains(&dst);
                let width = self.mfn.val_int_widths.get(&dst).copied();
                if self.env.checked_overflow && !proved {
                    let line = self.val_line(dst);
                    match width {
                        Some((bits @ (8 | 16 | 32), true)) => {
                            let min_v = -(1i64 << (bits - 1));
                            let is_min = self.fresh_tmp();
                            let ok_lbl = self.fresh_lbl("nneg_ok");
                            let trap_lbl = self.fresh_lbl("nneg_trap");
                            self.code.push_str(&format!(
                                "  {} = icmp eq i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n  %mv_{} = sub i64 0, {}\n",
                                is_min, op_r, min_v, is_min, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl, dst.0, op_r
                            ));
                            self.cur_lbl = ok_lbl;
                        }
                        _ => {
                            let ov_tup = self.fresh_tmp();
                            let ov_bit = self.fresh_tmp();
                            let ok_lbl = self.fresh_lbl("neg_ok");
                            let trap_lbl = self.fresh_lbl("neg_trap");
                            self.code.push_str(&format!(
                                "  {} = call {{ i64, i1 }} @llvm.ssub.with.overflow.i64(i64 0, i64 {})\n  {} = extractvalue {{ i64, i1 }} {}, 1\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n  %mv_{} = extractvalue {{ i64, i1 }} {}, 0\n",
                                ov_tup, op_r, ov_bit, ov_tup, ov_bit, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl, dst.0, ov_tup
                            ));
                            self.cur_lbl = ok_lbl;
                        }
                    }
                } else if proved && matches!(width, None | Some((64, true))) {
                    self.code
                        .push_str(&format!("  %mv_{} = sub nsw i64 0, {}\n", dst.0, op_r));
                } else {
                    self.code
                        .push_str(&format!("  %mv_{} = sub i64 0, {}\n", dst.0, op_r));
                }
            }
            "Not" => {
                let c = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = icmp eq i64 {}, 0\n  %mv_{} = zext i1 {} to i64\n",
                    c, op_r, dst.0, c
                ));
            }
            "BitNot" => {
                let width = self.mfn.val_int_widths.get(&dst).copied();
                match width {
                    Some((bits @ (8 | 16 | 32), signed)) => {
                        let raw = self.fresh_tmp();
                        let tr = self.fresh_tmp();
                        let ext = if signed { "sext" } else { "zext" };
                        self.code.push_str(&format!(
                            "  {} = xor i64 {}, -1\n  {} = trunc i64 {} to i{}\n  %mv_{} = {} i{} {} to i64\n",
                            raw, op_r, tr, raw, bits, dst.0, ext, bits, tr
                        ));
                    }
                    _ => {
                        self.code
                            .push_str(&format!("  %mv_{} = xor i64 {}, -1\n", dst.0, op_r));
                    }
                }
            }
            other => return Err(format!("unsupported MIR unary `{}`", other)),
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn emit_bin_op(
        &mut self,
        dst: MirVal,
        op: &str,
        lhs: MirVal,
        rhs: MirVal,
        ty: MirType,
        proved_no_overflow: bool,
        proved_nonzero_div: bool,
    ) -> Result<(), String> {
        let lr = self.val_reg(lhs);
        let rr = self.val_reg(rhs);
        let lk = self.types.val_kinds.get(&lhs).cloned();
        let rk = self.types.val_kinds.get(&rhs).cloned();
        let is_text = self.mfn.text_cmp_vals.contains(&dst)
            || op == "Concat"
            || lk.as_ref().is_some_and(MirValKind::is_text)
            || rk.as_ref().is_some_and(MirValKind::is_text);
        if is_text {
            match op {
                "Eq" => {
                    self.code.push_str(&format!(
                        "  %mv_{} = call i64 @__tn_text_eq(i64 {}, i64 {})\n",
                        dst.0, lr, rr
                    ));
                }
                "Ne" => {
                    let eq_v = self.fresh_tmp();
                    let ne_b = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @__tn_text_eq(i64 {}, i64 {})\n  {} = icmp eq i64 {}, 0\n  %mv_{} = zext i1 {} to i64\n",
                        eq_v, lr, rr, ne_b, eq_v, dst.0, ne_b
                    ));
                }
                "Lt" | "Le" | "Gt" | "Ge" => {
                    let cmp_v = self.fresh_tmp();
                    let cmp_b = self.fresh_tmp();
                    let pred = match op {
                        "Lt" => "slt",
                        "Le" => "sle",
                        "Gt" => "sgt",
                        _ => "sge",
                    };
                    self.code.push_str(&format!(
                        "  {} = call i64 @taut_text_cmp(i64 {}, i64 {})\n  {} = icmp {} i64 {}, 0\n  %mv_{} = zext i1 {} to i64\n",
                        cmp_v, lr, rr, cmp_b, pred, cmp_v, dst.0, cmp_b
                    ));
                }
                "Concat" => {
                    self.code.push_str(&format!(
                        "  %mv_{} = call i64 @taut_str_concat(i64 {}, i64 {})\n",
                        dst.0, lr, rr
                    ));
                }
                other => return Err(format!("unsupported MIR text op `{}`", other)),
            }
            return Ok(());
        }

        if self.mfn.unit_enum_eq_vals.contains(&dst) && matches!(op, "Eq" | "Ne") {
            let ta = self.fresh_tmp();
            let tb = self.fresh_tmp();
            let cmp = self.fresh_tmp();
            let pred = if op == "Eq" { "eq" } else { "ne" };
            self.code.push_str(&format!(
                "  {} = call i64 @__tn_rc_tag(i64 {})\n  {} = call i64 @__tn_rc_tag(i64 {})\n  {} = icmp {} i64 {}, {}\n  %mv_{} = zext i1 {} to i64\n",
                ta, lr, tb, rr, cmp, pred, ta, tb, dst.0, cmp
            ));
            return Ok(());
        }

        if let Some(is_f16) = self
            .types
            .val_f16_or_bf16(lhs, self.env.alias_bases)
            .or_else(|| self.types.val_f16_or_bf16(rhs, self.env.alias_bases))
        {
            let lf = self.emit_val_as_f32(lhs, &lr);
            let rf = self.emit_val_as_f32(rhs, &rr);
            match op {
                "Add" | "Sub" | "Mul" | "Div" => {
                    let fop = match op {
                        "Add" => "fadd",
                        "Sub" => "fsub",
                        "Mul" => "fmul",
                        _ => "fdiv",
                    };
                    let fres = self.fresh_tmp();
                    self.code
                        .push_str(&format!("  {} = {} float {}, {}\n", fres, fop, lf, rf));
                    let dst_reg = format!("%mv_{}", dst.0);
                    self.emit_f32_to_f16_or_bf16(&fres, is_f16, &dst_reg);
                }
                "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" => {
                    let pred = match op {
                        "Eq" => "oeq",
                        "Ne" => "une",
                        "Lt" => "olt",
                        "Le" => "ole",
                        "Gt" => "ogt",
                        _ => "oge",
                    };
                    let c = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = fcmp {} float {}, {}\n  %mv_{} = zext i1 {} to i64\n",
                        c, pred, lf, rf, dst.0, c
                    ));
                }
                other => return Err(format!("unsupported MIR f16/bf16 op `{}`", other)),
            }
            return Ok(());
        }

        let is_f32 = ty == MirType::Float32
            || lk.as_ref().is_some_and(MirValKind::is_f32)
            || rk.as_ref().is_some_and(MirValKind::is_f32);
        if is_f32 {
            let lt = self.fresh_tmp();
            let lf = self.fresh_tmp();
            let rt = self.fresh_tmp();
            let rf = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = trunc i64 {} to i32\n  {} = bitcast i32 {} to float\n  {} = trunc i64 {} to i32\n  {} = bitcast i32 {} to float\n",
                lt, lr, lf, lt, rt, rr, rf, rt
            ));
            match op {
                "Add" | "Sub" | "Mul" | "Div" => {
                    let fop = match op {
                        "Add" => "fadd",
                        "Sub" => "fsub",
                        "Mul" => "fmul",
                        _ => "fdiv",
                    };
                    let fres = self.fresh_tmp();
                    let b = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = {} float {}, {}\n  {} = bitcast float {} to i32\n  %mv_{} = zext i32 {} to i64\n",
                        fres, fop, lf, rf, b, fres, dst.0, b
                    ));
                }
                "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" => {
                    let pred = match op {
                        "Eq" => "oeq",
                        "Ne" => "une",
                        "Lt" => "olt",
                        "Le" => "ole",
                        "Gt" => "ogt",
                        _ => "oge",
                    };
                    let c = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = fcmp {} float {}, {}\n  %mv_{} = zext i1 {} to i64\n",
                        c, pred, lf, rf, dst.0, c
                    ));
                }
                other => return Err(format!("unsupported MIR f32 op `{}`", other)),
            }
            return Ok(());
        }

        let is_f64 = ty == MirType::Float
            || lk.as_ref().is_some_and(MirValKind::is_float)
            || rk.as_ref().is_some_and(MirValKind::is_float);
        if is_f64 {
            let lf = self.fresh_tmp();
            let rf = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = bitcast i64 {} to double\n  {} = bitcast i64 {} to double\n",
                lf, lr, rf, rr
            ));
            match op {
                "Add" | "Sub" | "Mul" | "Div" => {
                    let fop = match op {
                        "Add" => "fadd",
                        "Sub" => "fsub",
                        "Mul" => "fmul",
                        _ => "fdiv",
                    };
                    let fres = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = {} double {}, {}\n  %mv_{} = bitcast double {} to i64\n",
                        fres, fop, lf, rf, dst.0, fres
                    ));
                }
                "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" => {
                    let pred = match op {
                        "Eq" => "oeq",
                        "Ne" => "une",
                        "Lt" => "olt",
                        "Le" => "ole",
                        "Gt" => "ogt",
                        _ => "oge",
                    };
                    let c = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = fcmp {} double {}, {}\n  %mv_{} = zext i1 {} to i64\n",
                        c, pred, lf, rf, dst.0, c
                    ));
                }
                other => return Err(format!("unsupported MIR float op `{}`", other)),
            }
            return Ok(());
        }

        let line = self.val_line(dst);
        let width = self.mfn.val_int_widths.get(&dst).copied();
        match op {
            "Add" | "Sub" | "Mul" => {
                if self.env.checked_overflow && !proved_no_overflow {
                    match width {
                        Some((64, false)) => {
                            let intr = match op {
                                "Add" => "@llvm.uadd.with.overflow.i64",
                                "Sub" => "@llvm.usub.with.overflow.i64",
                                _ => "@llvm.umul.with.overflow.i64",
                            };
                            let ov_tup = self.fresh_tmp();
                            let ov_bit = self.fresh_tmp();
                            let ok_lbl = self.fresh_lbl("uov_ok");
                            let trap_lbl = self.fresh_lbl("uov_trap");
                            self.code.push_str(&format!(
                                "  {} = call {{ i64, i1 }} {}(i64 {}, i64 {})\n  {} = extractvalue {{ i64, i1 }} {}, 1\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n  %mv_{} = extractvalue {{ i64, i1 }} {}, 0\n",
                                ov_tup, intr, lr, rr, ov_bit, ov_tup, ov_bit, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl, dst.0, ov_tup
                            ));
                            self.cur_lbl = ok_lbl;
                        }
                        Some((bits @ (8 | 16 | 32), true)) => {
                            let iop = match op {
                                "Add" => "add",
                                "Sub" => "sub",
                                _ => "mul",
                            };
                            let dst_reg = format!("%mv_{}", dst.0);
                            self.code
                                .push_str(&format!("  {} = {} i64 {}, {}\n", dst_reg, iop, lr, rr));
                            self.emit_narrow_signed_range_guard(&dst_reg, bits, line);
                        }
                        Some((bits @ (8 | 16 | 32), false)) => {
                            if op == "Sub" {
                                let bad = self.fresh_tmp();
                                let ok_lbl = self.fresh_lbl("usub_ok");
                                let trap_lbl = self.fresh_lbl("usub_trap");
                                self.code.push_str(&format!(
                                    "  {} = icmp ult i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n  %mv_{} = sub i64 {}, {}\n",
                                    bad, lr, rr, bad, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl, dst.0, lr, rr
                                ));
                                self.cur_lbl = ok_lbl;
                            } else {
                                let iop = if op == "Add" { "add" } else { "mul" };
                                let dst_reg = format!("%mv_{}", dst.0);
                                self.code.push_str(&format!(
                                    "  {} = {} i64 {}, {}\n",
                                    dst_reg, iop, lr, rr
                                ));
                                self.emit_narrow_unsigned_hi_guard(&dst_reg, bits, line);
                            }
                        }
                        _ => {
                            let intr = match op {
                                "Add" => "@llvm.sadd.with.overflow.i64",
                                "Sub" => "@llvm.ssub.with.overflow.i64",
                                _ => "@llvm.smul.with.overflow.i64",
                            };
                            let ov_tup = self.fresh_tmp();
                            let ov_bit = self.fresh_tmp();
                            let ok_lbl = self.fresh_lbl("ov_ok");
                            let trap_lbl = self.fresh_lbl("ov_trap");
                            self.code.push_str(&format!(
                                "  {} = call {{ i64, i1 }} {}(i64 {}, i64 {})\n  {} = extractvalue {{ i64, i1 }} {}, 1\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n  %mv_{} = extractvalue {{ i64, i1 }} {}, 0\n",
                                ov_tup, intr, lr, rr, ov_bit, ov_tup, ov_bit, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl, dst.0, ov_tup
                            ));
                            self.cur_lbl = ok_lbl;
                        }
                    }
                } else {
                    let iop = match op {
                        "Add" => "add",
                        "Sub" => "sub",
                        _ => "mul",
                    };
                    let is_i64_signed = matches!(width, None | Some((64, true)));
                    let fl = if proved_no_overflow && is_i64_signed {
                        " nsw"
                    } else {
                        ""
                    };
                    self.code.push_str(&format!(
                        "  %mv_{} = {}{} i64 {}, {}\n",
                        dst.0, iop, fl, lr, rr
                    ));
                }
            }
            "Div" | "Mod" => {
                let is_rem = op == "Mod";
                let is_unsigned = width.is_some_and(|(_, signed)| !signed);
                let need_div0 = self.env.checked_overflow && !proved_nonzero_div;
                let need_min_m1 =
                    self.env.checked_overflow && !proved_no_overflow && !is_unsigned;
                if need_div0 || need_min_m1 {
                    let div0_cond = if need_div0 {
                        let is_z = self.fresh_tmp();
                        self.code
                            .push_str(&format!("  {} = icmp eq i64 {}, 0\n", is_z, rr));
                        Some(is_z)
                    } else {
                        None
                    };
                    let min_m1_cond = if need_min_m1 {
                        let is_min = self.fresh_tmp();
                        let is_m1 = self.fresh_tmp();
                        let min_m1 = self.fresh_tmp();
                        let min_val = match width {
                            Some((bits @ (8 | 16 | 32), true)) => -(1i64 << (bits - 1)),
                            _ => i64::MIN,
                        };
                        self.code.push_str(&format!(
                            "  {} = icmp eq i64 {}, {}\n  {} = icmp eq i64 {}, -1\n  {} = and i1 {}, {}\n",
                            is_min, lr, min_val, is_m1, rr, min_m1, is_min, is_m1
                        ));
                        Some(min_m1)
                    } else {
                        None
                    };
                    let bad = match (div0_cond, min_m1_cond) {
                        (Some(a), Some(b)) => {
                            let both = self.fresh_tmp();
                            self.code
                                .push_str(&format!("  {} = or i1 {}, {}\n", both, a, b));
                            both
                        }
                        (Some(a), None) | (None, Some(a)) => a,
                        (None, None) => unreachable!(),
                    };
                    let ok_lbl = self.fresh_lbl(if is_rem { "rem_ok" } else { "div_ok" });
                    let trap_lbl = self.fresh_lbl(if is_rem { "rem_trap" } else { "div_trap" });
                    self.code.push_str(&format!(
                        "  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n",
                        bad, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl
                    ));
                    self.cur_lbl = ok_lbl;
                }
                let iop = if is_rem { "srem" } else { "sdiv" };
                self.code
                    .push_str(&format!("  %mv_{} = {} i64 {}, {}\n", dst.0, iop, lr, rr));
            }
            "UDiv" | "UMod" => {
                let is_rem = op == "UMod";
                if self.env.checked_overflow && !proved_nonzero_div {
                    let is_z = self.fresh_tmp();
                    let ok_lbl = self.fresh_lbl(if is_rem { "urem_ok" } else { "udiv_ok" });
                    let trap_lbl = self.fresh_lbl(if is_rem { "urem_trap" } else { "udiv_trap" });
                    self.code.push_str(&format!(
                        "  {} = icmp eq i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n",
                        is_z, rr, is_z, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl
                    ));
                    self.cur_lbl = ok_lbl;
                }
                let iop = if is_rem { "urem" } else { "udiv" };
                self.code
                    .push_str(&format!("  %mv_{} = {} i64 {}, {}\n", dst.0, iop, lr, rr));
            }
            "Shl" | "Shr" | "UShr" => {
                let iop = match op {
                    "Shl" => "shl",
                    "UShr" => "lshr",
                    _ => "ashr",
                };
                let shift_bits = width.map(|(b, _)| b as i64).unwrap_or(64);
                if self.env.checked_overflow
                    && !proved_no_overflow
                    && !self.proofs.proved_safe_shifts.contains(&dst)
                {
                    let bad = self.fresh_tmp();
                    let ok_lbl = self.fresh_lbl("shift_ok");
                    let trap_lbl = self.fresh_lbl("shift_trap");
                    self.code.push_str(&format!(
                        "  {} = icmp uge i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n",
                        bad, rr, shift_bits, bad, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl
                    ));
                    self.cur_lbl = ok_lbl;
                }
                match (op, width) {
                    ("Shl", Some((bits @ (8 | 16 | 32), signed))) => {
                        let raw = self.fresh_tmp();
                        let tr = self.fresh_tmp();
                        let ext = if signed { "sext" } else { "zext" };
                        self.code.push_str(&format!(
                            "  {} = shl i64 {}, {}\n  {} = trunc i64 {} to i{}\n  %mv_{} = {} i{} {} to i64\n",
                            raw, lr, rr, tr, raw, bits, dst.0, ext, bits, tr
                        ));
                    }
                    ("UShr", Some((bits @ (8 | 16 | 32), _)))
                    | ("Shr", Some((bits @ (8 | 16 | 32), false))) => {
                        let tr = self.fresh_tmp();
                        let zx = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = trunc i64 {} to i{}\n  {} = zext i{} {} to i64\n  %mv_{} = lshr i64 {}, {}\n",
                            tr, lr, bits, zx, bits, tr, dst.0, zx, rr
                        ));
                    }
                    ("Shr", Some((bits @ (8 | 16 | 32), true))) => {
                        let tr = self.fresh_tmp();
                        let sx = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = trunc i64 {} to i{}\n  {} = sext i{} {} to i64\n  %mv_{} = ashr i64 {}, {}\n",
                            tr, lr, bits, sx, bits, tr, dst.0, sx, rr
                        ));
                    }
                    _ => {
                        self.code
                            .push_str(&format!("  %mv_{} = {} i64 {}, {}\n", dst.0, iop, lr, rr));
                    }
                }
            }
            "BitAnd" => self
                .code
                .push_str(&format!("  %mv_{} = and i64 {}, {}\n", dst.0, lr, rr)),
            "BitOr" => self
                .code
                .push_str(&format!("  %mv_{} = or i64 {}, {}\n", dst.0, lr, rr)),
            "BitXor" => self
                .code
                .push_str(&format!("  %mv_{} = xor i64 {}, {}\n", dst.0, lr, rr)),
            "And" | "Or" | "Implies" => {
                let lb = self.fresh_tmp();
                let rb = self.fresh_tmp();
                let comb = self.fresh_tmp();
                let lpred = if op == "Implies" { "eq" } else { "ne" };
                let lop = if op == "And" { "and" } else { "or" };
                self.code.push_str(&format!(
                    "  {} = icmp {} i64 {}, 0\n  {} = icmp ne i64 {}, 0\n  {} = {} i1 {}, {}\n  %mv_{} = zext i1 {} to i64\n",
                    lb, lpred, lr, rb, rr, comb, lop, lb, rb, dst.0, comb
                ));
            }
            "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" | "ULt" | "ULe" | "UGt" | "UGe" => {
                let pred = match op {
                    "Eq" => "eq",
                    "Ne" => "ne",
                    "Lt" => "slt",
                    "Le" => "sle",
                    "Gt" => "sgt",
                    "Ge" => "sge",
                    "ULt" => "ult",
                    "ULe" => "ule",
                    "UGt" => "ugt",
                    _ => "uge",
                };
                let c = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = icmp {} i64 {}, {}\n  %mv_{} = zext i1 {} to i64\n",
                    c, pred, lr, rr, dst.0, c
                ));
            }
            other => return Err(format!("unsupported MIR binop `{}`", other)),
        }
        Ok(())
    }

    pub(super) fn try_collect_switch_chain(
        &self,
        bb: &BasicBlock,
        cond: MirVal,
        then_bb: u32,
        else_bb: u32,
    ) -> Option<(MirVal, Vec<(i64, u32)>, u32, Vec<u32>)> {
        let find_eq_in_block = |blk: &BasicBlock, cval: MirVal| -> Option<(MirVal, i64)> {
            for inst in blk.insts.iter().rev() {
                if let MirInst::BinOp {
                    dst,
                    op,
                    lhs,
                    rhs,
                    ..
                } = inst
                    && *dst == cval
                    && op == "Eq"
                    && !self.mfn.text_cmp_vals.contains(dst)
                    && !self.mfn.unit_enum_eq_vals.contains(dst)
                    && !self
                        .types
                        .val_kinds
                        .get(lhs)
                        .is_some_and(|k| k.is_float() || k.is_f32() || k.is_text())
                    && !self
                        .types
                        .val_kinds
                        .get(rhs)
                        .is_some_and(|k| k.is_float() || k.is_f32() || k.is_text())
                {
                    if let Some(&k) = self.types.const_ints.get(rhs) {
                        return Some((*lhs, k));
                    }
                    if let Some(&k) = self.types.const_ints.get(lhs) {
                        return Some((*rhs, k));
                    }
                }
            }
            None
        };

        let (scrut_val, first_k) = find_eq_in_block(bb, cond)?;
        let scrut_local = self.types.load_local_names.get(&scrut_val).cloned();
        let mut cases: Vec<(i64, u32)> = vec![(first_k, then_bb)];
        let mut seen_keys: BTreeSet<i64> = BTreeSet::new();
        seen_keys.insert(first_k);
        let mut absorbed: Vec<u32> = Vec::new();
        let mut cur_else = else_bb;

        for _ in 0..256 {
            if self.block_pred_counts.get(&cur_else).copied().unwrap_or(0) != 1 {
                break;
            }
            let ebb = self.mfn.blocks.iter().find(|b| b.id.0 == cur_else)?;
            if !ebb.params.is_empty() {
                break;
            }
            let MirTerminator::Branch {
                cond: econd,
                then_bb: ethen,
                then_args: etargs,
                else_bb: eelse,
                else_args: eeargs,
            } = &ebb.term
            else {
                break;
            };
            if !etargs.is_empty() || !eeargs.is_empty() {
                break;
            }
            let pure_dispatch = ebb.insts.iter().all(|inst| match inst {
                MirInst::ConstInt { .. } | MirInst::RcMove { .. } => true,
                MirInst::LoadLocal { name, .. } => scrut_local.as_deref() == Some(name.as_str()),
                MirInst::BinOp { dst, op, .. } => *dst == *econd && op == "Eq",
                _ => false,
            });
            if !pure_dispatch {
                break;
            }
            let (escrut, ek) = find_eq_in_block(ebb, *econd)?;
            let same_scrut = escrut == scrut_val
                || (scrut_local.is_some()
                    && self.types.load_local_names.get(&escrut) == scrut_local.as_ref());
            if !same_scrut || !seen_keys.insert(ek) {
                break;
            }
            cases.push((ek, ethen.0));
            absorbed.push(cur_else);
            cur_else = eelse.0;
        }
        if cases.len() >= 2 {
            Some((scrut_val, cases, cur_else, absorbed))
        } else {
            None
        }
    }
}
