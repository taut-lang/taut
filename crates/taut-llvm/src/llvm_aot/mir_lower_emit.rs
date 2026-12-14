//! LLVM 22 IR block & instruction emission for single-source `taut-mir` lowering (`mir_lower`).

use super::mir_lower::MirLlvmLowerer;
use super::*;
use std::collections::BTreeMap;
use taut_mir::{BasicBlock, MirInst, MirTerminator, MirType, MirVal};

impl<'a> MirLlvmLowerer<'a> {
    fn emit_narrow_signed_range_guard(
        &mut self,
        code: &mut String,
        res_reg: &str,
        bits: u8,
        line: usize,
        cur_lbl: &mut String,
    ) {
        let lo = -(1i64 << (bits - 1));
        let hi = (1i64 << (bits - 1)) - 1;
        let lt_lo = self.fresh_tmp();
        let gt_hi = self.fresh_tmp();
        let bad = self.fresh_tmp();
        let ok_lbl = self.fresh_lbl("nrov_ok");
        let trap_lbl = self.fresh_lbl("nrov_trap");
        code.push_str(&format!(
            "  {} = icmp slt i64 {}, {}\n  {} = icmp sgt i64 {}, {}\n  {} = or i1 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n",
            lt_lo, res_reg, lo, gt_hi, res_reg, hi, bad, lt_lo, gt_hi, bad, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl
        ));
        *cur_lbl = ok_lbl;
    }

    fn emit_narrow_unsigned_hi_guard(
        &mut self,
        code: &mut String,
        res_reg: &str,
        bits: u8,
        line: usize,
        cur_lbl: &mut String,
    ) {
        let hi = (1u64 << bits) - 1;
        let bad = self.fresh_tmp();
        let ok_lbl = self.fresh_lbl("unrov_ok");
        let trap_lbl = self.fresh_lbl("unrov_trap");
        code.push_str(&format!(
            "  {} = icmp ugt i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n",
            bad, res_reg, hi, bad, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl
        ));
        *cur_lbl = ok_lbl;
    }

    /// Detects a chain of pure `Eq(scrut, ConstInt(c))` + `Branch` blocks (generated from `match`
    /// on integers or `@ffi.repr(Int*)` enums) and folds them into a single LLVM `switch i64` jump table.
    fn try_collect_switch_chain(
        &self,
        bb: &BasicBlock,
        cond: MirVal,
        then_bb: u32,
        else_bb: u32,
    ) -> Option<(MirVal, Vec<(i64, u32)>, u32, Vec<u32>)> {
        let find_eq_in_block = |blk: &BasicBlock, cval: MirVal| -> Option<(MirVal, i64)> {
            for inst in blk.insts.iter().rev() {
                if let MirInst::BinOp { dst, op, lhs, rhs, ty, .. } = inst
                    && *dst == cval
                    && op == "Eq"
                    && self.eff_val_ty(*lhs, *ty) != MirType::Float
                    && self.eff_val_ty(*lhs, *ty) != MirType::Text
                {
                    if let Some(&k) = self.const_ints.get(rhs) {
                        return Some((*lhs, k));
                    }
                    if let Some(&k) = self.const_ints.get(lhs) {
                        return Some((*rhs, k));
                    }
                }
            }
            None
        };

        let (scrut_val, first_k) = find_eq_in_block(bb, cond)?;
        let scrut_local = self.load_local_names.get(&scrut_val).cloned();
        let mut cases: Vec<(i64, u32)> = vec![(first_k, then_bb)];
        let mut seen_keys: BTreeSet<i64> = BTreeSet::new();
        seen_keys.insert(first_k);
        let mut absorbed: Vec<u32> = Vec::new();
        let mut cur_else = else_bb;

        for _ in 0..256 {
            if self.block_pred_counts.get(&cur_else).copied().unwrap_or(0) != 1 {
                break;
            }
            let Some(ebb) = self.mfn.blocks.iter().find(|b| b.id.0 == cur_else) else {
                break;
            };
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
            // Ensure `ebb` contains ONLY pure comparison boilerplate (no side effects or defs used outside).
            let pure_dispatch = ebb.insts.iter().all(|inst| match inst {
                MirInst::ConstInt { .. }
                | MirInst::RcMove { .. }
                | MirInst::DropLocal { .. } => true,
                MirInst::LoadLocal { name, .. } => {
                    scrut_local.as_deref() == Some(name.as_str())
                }
                MirInst::BinOp { dst, op, .. } => *dst == *econd && op == "Eq",
                _ => false,
            });
            if !pure_dispatch {
                break;
            }
            let Some((escrut, ek)) = find_eq_in_block(ebb, *econd) else {
                break;
            };
            let same_scrut = escrut == scrut_val
                || (scrut_local.is_some()
                    && self.load_local_names.get(&escrut) == scrut_local.as_ref());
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

    pub(super) fn emit_block_body(
        &mut self,
        bb: &BasicBlock,
        mut cur_lbl: String,
        phi_edges: &mut BTreeMap<(u32, usize), Vec<(String, String)>>,
    ) -> Result<String, String> {
        let mut code = String::new();
        for (inst_idx, inst) in bb.insts.iter().enumerate() {
            match inst {
                MirInst::ConstInt { .. }
                | MirInst::ConstFloat { .. }
                | MirInst::ConstBool { .. }
                | MirInst::ConstUnit { .. }
                | MirInst::RcMove { .. }
                | MirInst::DropLocal { .. } => {}
                MirInst::ConstText { dst, .. } | MirInst::ConstCStr { dst, .. } => {
                    let gname = self
                        .const_text_globals
                        .get(dst)
                        .ok_or_else(|| format!("missing interned string global for %{}", dst.0))?;
                    code.push_str(&format!(
                        "  %mv_{} = ptrtoint ptr @{} to i64\n",
                        dst.0, gname
                    ));
                }
                MirInst::Trap { .. } => {
                    let line = self.f.span.line;
                    code.push_str(&format!(
                        "  call void @taut_rt_assert_fail(i64 {})\n  unreachable\n",
                        line
                    ));
                    return Ok(code);
                }
                MirInst::LoadLocal { dst, name, .. } => {
                    let slot = self
                        .local_slots
                        .get(name)
                        .ok_or_else(|| format!("MIR local `{}` missing slot", name))?
                        .clone();
                    if let Some(&(w @ (1 | 2 | 4), signed, false)) =
                        self.addr_taken_locals.get(name)
                    {
                        let ity = match w {
                            1 => "i8",
                            2 => "i16",
                            _ => "i32",
                        };
                        let ld = self.fresh_tmp();
                        if self.eff_val_ty(*dst, MirType::Any) == MirType::Bool {
                            let nz = self.fresh_tmp();
                            code.push_str(&format!(
                                "  {} = load i8, ptr {}, align 1\n  {} = icmp ne i8 {}, 0\n  %mv_{} = zext i1 {} to i64\n",
                                ld, slot, nz, ld, dst.0, nz
                            ));
                        } else {
                            let ext = if signed { "sext" } else { "zext" };
                            code.push_str(&format!(
                                "  {} = load {}, ptr {}, align 1\n  %mv_{} = {} {} {} to i64\n",
                                ld, ity, slot, dst.0, ext, ity, ld
                            ));
                        }
                    } else {
                        code.push_str(&format!("  %mv_{} = load i64, ptr {}\n", dst.0, slot));
                    }
                }
                MirInst::StoreLocal { name, val } => {
                    let slot = self
                        .local_slots
                        .get(name)
                        .ok_or_else(|| format!("MIR local `{}` missing slot", name))?;
                    let vr = self.val_reg(*val);
                    code.push_str(&format!("  store i64 {}, ptr {}\n", vr, slot));
                }
                MirInst::AddrOfLocal { dst, name, .. } => {
                    let slot = self
                        .local_slots
                        .get(name)
                        .ok_or_else(|| format!("MIR local `{}` missing slot", name))?;
                    code.push_str(&format!("  %mv_{} = ptrtoint ptr {} to i64\n", dst.0, slot));
                }
                MirInst::MemLoad {
                    dst,
                    ptr,
                    width_bytes,
                    signed,
                    is_bool,
                    volatile,
                    ..
                } => {
                    let pr = self.val_reg(*ptr);
                    let bp = self.fresh_tmp();
                    let vol = if *volatile { "volatile " } else { "" };
                    code.push_str(&format!("  {} = inttoptr i64 {} to ptr\n", bp, pr));
                    if *width_bytes == 8 {
                        code.push_str(&format!(
                            "  %mv_{} = load {}i64, ptr {}, align 1\n",
                            dst.0, vol, bp
                        ));
                    } else {
                        let ity = match *width_bytes {
                            1 => "i8",
                            2 => "i16",
                            _ => "i32",
                        };
                        let ld = self.fresh_tmp();
                        if *is_bool {
                            let nz = self.fresh_tmp();
                            code.push_str(&format!(
                                "  {} = load {}i8, ptr {}, align 1\n  {} = icmp ne i8 {}, 0\n  %mv_{} = zext i1 {} to i64\n",
                                ld, vol, bp, nz, ld, dst.0, nz
                            ));
                        } else {
                            let ext = if *signed { "sext" } else { "zext" };
                            code.push_str(&format!(
                                "  {} = load {}{}, ptr {}, align 1\n  %mv_{} = {} {} {} to i64\n",
                                ld, vol, ity, bp, dst.0, ext, ity, ld
                            ));
                        }
                    }
                }
                MirInst::MemStore {
                    ptr,
                    val,
                    width_bytes,
                    volatile,
                    ..
                } => {
                    let pr = self.val_reg(*ptr);
                    let vr = self.val_reg(*val);
                    let bp = self.fresh_tmp();
                    let vol = if *volatile { "volatile " } else { "" };
                    code.push_str(&format!("  {} = inttoptr i64 {} to ptr\n", bp, pr));
                    if *width_bytes == 8 {
                        code.push_str(&format!(
                            "  store {}i64 {}, ptr {}, align 1\n",
                            vol, vr, bp
                        ));
                    } else {
                        let ity = match *width_bytes {
                            1 => "i8",
                            2 => "i16",
                            _ => "i32",
                        };
                        let tr = self.fresh_tmp();
                        code.push_str(&format!(
                            "  {} = trunc i64 {} to {}\n  store {}{} {}, ptr {}, align 1\n",
                            tr, vr, ity, vol, ity, tr, bp
                        ));
                    }
                }
                MirInst::UnaryOp {
                    dst,
                    op,
                    operand,
                    ty,
                } => {
                    let op_r = self.val_reg(*operand);
                    let op_ty = self.eff_val_ty(*operand, *ty);
                    match (op.as_str(), op_ty) {
                        ("Neg", MirType::Float) => {
                            let fv = self.fresh_tmp();
                            let nf = self.fresh_tmp();
                            code.push_str(&format!(
                                "  {} = bitcast i64 {} to double\n  {} = fneg double {}\n  %mv_{} = bitcast double {} to i64\n",
                                fv, op_r, nf, fv, dst.0, nf
                            ));
                        }
                        ("Neg", _) => {
                            let proved = self.mfn.proved_no_overflow_vals.contains(dst);
                            let width = self.mfn.val_int_widths.get(dst).copied();
                            if self.checked_overflow && !proved {
                                let line = self.val_line(*dst);
                                match width {
                                    Some((bits @ (8 | 16 | 32), true)) => {
                                        let min_v = -(1i64 << (bits - 1));
                                        let is_min = self.fresh_tmp();
                                        let ok_lbl = self.fresh_lbl("nneg_ok");
                                        let trap_lbl = self.fresh_lbl("nneg_trap");
                                        code.push_str(&format!(
                                            "  {} = icmp eq i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n  %mv_{} = sub i64 0, {}\n",
                                            is_min, op_r, min_v, is_min, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl, dst.0, op_r
                                        ));
                                        cur_lbl = ok_lbl;
                                    }
                                    _ => {
                                        let ov_tup = self.fresh_tmp();
                                        let ov_bit = self.fresh_tmp();
                                        let ok_lbl = self.fresh_lbl("neg_ok");
                                        let trap_lbl = self.fresh_lbl("neg_trap");
                                        code.push_str(&format!(
                                            "  {} = call {{ i64, i1 }} @llvm.ssub.with.overflow.i64(i64 0, i64 {})\n  {} = extractvalue {{ i64, i1 }} {}, 1\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n  %mv_{} = extractvalue {{ i64, i1 }} {}, 0\n",
                                            ov_tup, op_r, ov_bit, ov_tup, ov_bit, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl, dst.0, ov_tup
                                        ));
                                        cur_lbl = ok_lbl;
                                    }
                                }
                            } else if proved && matches!(width, None | Some((64, true))) {
                                code.push_str(&format!("  %mv_{} = sub nsw i64 0, {}\n", dst.0, op_r));
                            } else {
                                code.push_str(&format!("  %mv_{} = sub i64 0, {}\n", dst.0, op_r));
                            }
                        }
                        ("Not", _) => {
                            let c = self.fresh_tmp();
                            code.push_str(&format!(
                                "  {} = icmp eq i64 {}, 0\n  %mv_{} = zext i1 {} to i64\n",
                                c, op_r, dst.0, c
                            ));
                        }
                        ("BitNot", _) => {
                            code.push_str(&format!("  %mv_{} = xor i64 {}, -1\n", dst.0, op_r));
                        }
                        (other, _) => return Err(format!("unsupported MIR unary `{}`", other)),
                    }
                }
                MirInst::BinOp {
                    dst,
                    op,
                    lhs,
                    rhs,
                    ty,
                    proved_no_overflow,
                    proved_nonzero_div,
                } => {
                    let lr = self.val_reg(*lhs);
                    let rr = self.val_reg(*rhs);
                    let lt = self.eff_val_ty(*lhs, *ty);
                    let rt = self.eff_val_ty(*rhs, *ty);
                    if self.mfn.text_cmp_vals.contains(dst)
                        || lt == MirType::Text
                        || rt == MirType::Text
                    {
                        match op.as_str() {
                            "Eq" => {
                                code.push_str(&format!(
                                    "  %mv_{} = call i64 @__tn_text_eq(i64 {}, i64 {})\n",
                                    dst.0, lr, rr
                                ));
                            }
                            "Ne" => {
                                let eq_v = self.fresh_tmp();
                                let ne_b = self.fresh_tmp();
                                code.push_str(&format!(
                                    "  {} = call i64 @__tn_text_eq(i64 {}, i64 {})\n  {} = icmp eq i64 {}, 0\n  %mv_{} = zext i1 {} to i64\n",
                                    eq_v, lr, rr, ne_b, eq_v, dst.0, ne_b
                                ));
                            }
                            "Lt" | "Le" | "Gt" | "Ge" => {
                                let cmp_v = self.fresh_tmp();
                                let cmp_b = self.fresh_tmp();
                                let pred = match op.as_str() {
                                    "Lt" => "slt",
                                    "Le" => "sle",
                                    "Gt" => "sgt",
                                    _ => "sge",
                                };
                                code.push_str(&format!(
                                    "  {} = call i64 @taut_text_cmp(i64 {}, i64 {})\n  {} = icmp {} i64 {}, 0\n  %mv_{} = zext i1 {} to i64\n",
                                    cmp_v, lr, rr, cmp_b, pred, cmp_v, dst.0, cmp_b
                                ));
                            }
                            "Concat" => {
                                code.push_str(&format!(
                                    "  %mv_{} = call i64 @taut_str_concat(i64 {}, i64 {})\n",
                                    dst.0, lr, rr
                                ));
                            }
                            other => return Err(format!("unsupported MIR text op `{}`", other)),
                        }
                    } else if lt == MirType::Float {
                        let lf = self.fresh_tmp();
                        let rf = self.fresh_tmp();
                        code.push_str(&format!(
                            "  {} = bitcast i64 {} to double\n  {} = bitcast i64 {} to double\n",
                            lf, lr, rf, rr
                        ));
                        match op.as_str() {
                            "Add" | "Sub" | "Mul" | "Div" => {
                                let fop = match op.as_str() {
                                    "Add" => "fadd",
                                    "Sub" => "fsub",
                                    "Mul" => "fmul",
                                    _ => "fdiv",
                                };
                                let fres = self.fresh_tmp();
                                code.push_str(&format!(
                                    "  {} = {} double {}, {}\n  %mv_{} = bitcast double {} to i64\n",
                                    fres, fop, lf, rf, dst.0, fres
                                ));
                            }
                            "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" => {
                                let pred = match op.as_str() {
                                    "Eq" => "oeq",
                                    "Ne" => "une",
                                    "Lt" => "olt",
                                    "Le" => "ole",
                                    "Gt" => "ogt",
                                    _ => "oge",
                                };
                                let c = self.fresh_tmp();
                                code.push_str(&format!(
                                    "  {} = fcmp {} double {}, {}\n  %mv_{} = zext i1 {} to i64\n",
                                    c, pred, lf, rf, dst.0, c
                                ));
                            }
                            other => return Err(format!("unsupported MIR float op `{}`", other)),
                        }
                    } else {
                        let line = self.val_line(*dst);
                        let width = self.mfn.val_int_widths.get(dst).copied();
                        match op.as_str() {
                            "Add" | "Sub" | "Mul" => {
                                if self.checked_overflow && !*proved_no_overflow {
                                    match width {
                                        Some((64, false)) => {
                                            let intr = match op.as_str() {
                                                "Add" => "@llvm.uadd.with.overflow.i64",
                                                "Sub" => "@llvm.usub.with.overflow.i64",
                                                _ => "@llvm.umul.with.overflow.i64",
                                            };
                                            let ov_tup = self.fresh_tmp();
                                            let ov_bit = self.fresh_tmp();
                                            let ok_lbl = self.fresh_lbl("uov_ok");
                                            let trap_lbl = self.fresh_lbl("uov_trap");
                                            code.push_str(&format!(
                                                "  {} = call {{ i64, i1 }} {}(i64 {}, i64 {})\n  {} = extractvalue {{ i64, i1 }} {}, 1\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n  %mv_{} = extractvalue {{ i64, i1 }} {}, 0\n",
                                                ov_tup, intr, lr, rr, ov_bit, ov_tup, ov_bit, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl, dst.0, ov_tup
                                            ));
                                            cur_lbl = ok_lbl;
                                        }
                                        Some((bits @ (8 | 16 | 32), true)) => {
                                            let iop = match op.as_str() {
                                                "Add" => "add",
                                                "Sub" => "sub",
                                                _ => "mul",
                                            };
                                            let dst_reg = format!("%mv_{}", dst.0);
                                            code.push_str(&format!(
                                                "  {} = {} i64 {}, {}\n",
                                                dst_reg, iop, lr, rr
                                            ));
                                            self.emit_narrow_signed_range_guard(
                                                &mut code,
                                                &dst_reg,
                                                bits,
                                                line,
                                                &mut cur_lbl,
                                            );
                                        }
                                        Some((bits @ (8 | 16 | 32), false)) => {
                                            if op == "Sub" {
                                                let bad = self.fresh_tmp();
                                                let ok_lbl = self.fresh_lbl("usub_ok");
                                                let trap_lbl = self.fresh_lbl("usub_trap");
                                                code.push_str(&format!(
                                                    "  {} = icmp ult i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n  %mv_{} = sub i64 {}, {}\n",
                                                    bad, lr, rr, bad, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl, dst.0, lr, rr
                                                ));
                                                cur_lbl = ok_lbl;
                                            } else {
                                                let iop = if op == "Add" { "add" } else { "mul" };
                                                let dst_reg = format!("%mv_{}", dst.0);
                                                code.push_str(&format!(
                                                    "  {} = {} i64 {}, {}\n",
                                                    dst_reg, iop, lr, rr
                                                ));
                                                self.emit_narrow_unsigned_hi_guard(
                                                    &mut code,
                                                    &dst_reg,
                                                    bits,
                                                    line,
                                                    &mut cur_lbl,
                                                );
                                            }
                                        }
                                        _ => {
                                            let intr = match op.as_str() {
                                                "Add" => "@llvm.sadd.with.overflow.i64",
                                                "Sub" => "@llvm.ssub.with.overflow.i64",
                                                _ => "@llvm.smul.with.overflow.i64",
                                            };
                                            let ov_tup = self.fresh_tmp();
                                            let ov_bit = self.fresh_tmp();
                                            let ok_lbl = self.fresh_lbl("ov_ok");
                                            let trap_lbl = self.fresh_lbl("ov_trap");
                                            code.push_str(&format!(
                                                "  {} = call {{ i64, i1 }} {}(i64 {}, i64 {})\n  {} = extractvalue {{ i64, i1 }} {}, 1\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n  %mv_{} = extractvalue {{ i64, i1 }} {}, 0\n",
                                                ov_tup, intr, lr, rr, ov_bit, ov_tup, ov_bit, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl, dst.0, ov_tup
                                            ));
                                            cur_lbl = ok_lbl;
                                        }
                                    }
                                } else {
                                    let iop = match op.as_str() {
                                        "Add" => "add",
                                        "Sub" => "sub",
                                        _ => "mul",
                                    };
                                    let is_i64_signed = matches!(width, None | Some((64, true)));
                                    let fl = if *proved_no_overflow && is_i64_signed {
                                        " nsw"
                                    } else {
                                        ""
                                    };
                                    code.push_str(&format!(
                                        "  %mv_{} = {}{} i64 {}, {}\n",
                                        dst.0, iop, fl, lr, rr
                                    ));
                                }
                            }
                            "Div" | "Mod" => {
                                let is_rem = op == "Mod";
                                let is_unsigned = width.is_some_and(|(_, signed)| !signed);
                                let need_div0 = self.checked_overflow && !*proved_nonzero_div;
                                let need_min_m1 =
                                    self.checked_overflow && !*proved_no_overflow && !is_unsigned;
                                if need_div0 || need_min_m1 {
                                    let div0_cond = if need_div0 {
                                        let is_z = self.fresh_tmp();
                                        code.push_str(&format!(
                                            "  {} = icmp eq i64 {}, 0\n",
                                            is_z, rr
                                        ));
                                        Some(is_z)
                                    } else {
                                        None
                                    };
                                    let min_m1_cond = if need_min_m1 {
                                        let is_min = self.fresh_tmp();
                                        let is_m1 = self.fresh_tmp();
                                        let min_m1 = self.fresh_tmp();
                                        let min_val = match width {
                                            Some((bits @ (8 | 16 | 32), true)) => {
                                                -(1i64 << (bits - 1))
                                            }
                                            _ => i64::MIN,
                                        };
                                        code.push_str(&format!(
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
                                            code.push_str(&format!(
                                                "  {} = or i1 {}, {}\n",
                                                both, a, b
                                            ));
                                            both
                                        }
                                        (Some(a), None) | (None, Some(a)) => a,
                                        (None, None) => unreachable!(),
                                    };
                                    let ok_lbl =
                                        self.fresh_lbl(if is_rem { "rem_ok" } else { "div_ok" });
                                    let trap_lbl = self
                                        .fresh_lbl(if is_rem { "rem_trap" } else { "div_trap" });
                                    code.push_str(&format!(
                                        "  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n",
                                        bad, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl
                                    ));
                                    cur_lbl = ok_lbl;
                                }
                                let iop = if is_rem { "srem" } else { "sdiv" };
                                code.push_str(&format!("  %mv_{} = {} i64 {}, {}\n", dst.0, iop, lr, rr));
                            }
                            "UDiv" | "UMod" => {
                                let is_rem = op == "UMod";
                                if self.checked_overflow && !*proved_nonzero_div {
                                    let is_z = self.fresh_tmp();
                                    let ok_lbl = self.fresh_lbl(if is_rem { "urem_ok" } else { "udiv_ok" });
                                    let trap_lbl = self.fresh_lbl(if is_rem { "urem_trap" } else { "udiv_trap" });
                                    code.push_str(&format!(
                                        "  {} = icmp eq i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n",
                                        is_z, rr, is_z, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl
                                    ));
                                    cur_lbl = ok_lbl;
                                }
                                let iop = if is_rem { "urem" } else { "udiv" };
                                code.push_str(&format!("  %mv_{} = {} i64 {}, {}\n", dst.0, iop, lr, rr));
                            }
                            "Shl" | "Shr" | "UShr" => {
                                let iop = match op.as_str() {
                                    "Shl" => "shl",
                                    "UShr" => "lshr",
                                    _ => "ashr",
                                };
                                let shift_bits = width.map(|(b, _)| b as i64).unwrap_or(64);
                                if self.checked_overflow && !*proved_no_overflow {
                                    let bad = self.fresh_tmp();
                                    let ok_lbl = self.fresh_lbl("shift_ok");
                                    let trap_lbl = self.fresh_lbl("shift_trap");
                                    code.push_str(&format!(
                                        "  {} = icmp uge i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n",
                                        bad, rr, shift_bits, bad, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl
                                    ));
                                    cur_lbl = ok_lbl;
                                }
                                code.push_str(&format!("  %mv_{} = {} i64 {}, {}\n", dst.0, iop, lr, rr));
                            }
                            "BitAnd" => {
                                code.push_str(&format!("  %mv_{} = and i64 {}, {}\n", dst.0, lr, rr));
                            }
                            "BitOr" => {
                                code.push_str(&format!("  %mv_{} = or i64 {}, {}\n", dst.0, lr, rr));
                            }
                            "BitXor" => {
                                code.push_str(&format!("  %mv_{} = xor i64 {}, {}\n", dst.0, lr, rr));
                            }
                            "And" | "Or" | "Implies" => {
                                let lb = self.fresh_tmp();
                                let rb = self.fresh_tmp();
                                let comb = self.fresh_tmp();
                                let lpred = if op == "Implies" { "eq" } else { "ne" };
                                let lop = if op == "And" { "and" } else { "or" };
                                code.push_str(&format!(
                                    "  {} = icmp {} i64 {}, 0\n  {} = icmp ne i64 {}, 0\n  {} = {} i1 {}, {}\n  %mv_{} = zext i1 {} to i64\n",
                                    lb, lpred, lr, rb, rr, comb, lop, lb, rb, dst.0, comb
                                ));
                            }
                            "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" | "ULt" | "ULe" | "UGt" | "UGe" => {
                                let pred = match op.as_str() {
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
                                code.push_str(&format!(
                                    "  {} = icmp {} i64 {}, {}\n  %mv_{} = zext i1 {} to i64\n",
                                    c, pred, lr, rr, dst.0, c
                                ));
                            }
                            other => return Err(format!("unsupported MIR binop `{}`", other)),
                        }
                    }
                }
                MirInst::CastInt {
                    dst,
                    operand,
                    bits,
                    signed,
                } => {
                    let op_r = self.val_reg(*operand);
                    if *bits == 64 {
                        code.push_str(&format!("  %mv_{} = add i64 {}, 0\n", dst.0, op_r));
                    } else {
                        let tr = self.fresh_tmp();
                        let ext = if *signed { "sext" } else { "zext" };
                        code.push_str(&format!(
                            "  {} = trunc i64 {} to i{}\n  %mv_{} = {} i{} {} to i64\n",
                            tr, op_r, bits, dst.0, ext, bits, tr
                        ));
                    }
                }
                MirInst::AllocRecord {
                    dst,
                    record,
                    fields,
                    ..
                } => {
                    let lay = self
                        .records
                        .get(record)
                        .ok_or_else(|| format!("missing record layout `{}`", record))?;
                    let n = lay.fields.len();
                    let sptr = self.fresh_tmp();
                    self.entry_allocas.push_str(&format!(
                        "  {} = alloca [{} x i64], align 8\n",
                        sptr, n
                    ));
                    for (fname, fval) in fields {
                        let fidx = lay
                            .fields
                            .iter()
                            .position(|fl| fl.name == *fname)
                            .ok_or_else(|| format!("missing field `{}` on `{}`", fname, record))?;
                        let gep = self.fresh_tmp();
                        let vr = self.val_reg(*fval);
                        code.push_str(&format!(
                            "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n  store i64 {}, ptr {}\n",
                            gep, n, sptr, fidx, vr, gep
                        ));
                    }
                    code.push_str(&format!("  %mv_{} = ptrtoint ptr {} to i64\n", dst.0, sptr));
                }
                MirInst::FieldLoad {
                    dst,
                    target,
                    field,
                    ..
                } => {
                    let rn = self
                        .val_record_names
                        .get(target)
                        .ok_or_else(|| "FieldLoad target missing record type".to_string())?;
                    let lay = self.records.get(rn).unwrap();
                    let n = lay.fields.len();
                    let fidx = lay
                        .fields
                        .iter()
                        .position(|fl| fl.name == *field)
                        .unwrap();
                    let tr = self.val_reg(*target);
                    let p = self.fresh_tmp();
                    let gep = self.fresh_tmp();
                    code.push_str(&format!(
                        "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n  %mv_{} = load i64, ptr {}\n",
                        p, tr, gep, n, p, fidx, dst.0, gep
                    ));
                }
                MirInst::FieldStore {
                    dst,
                    target,
                    field,
                    val,
                } => {
                    let rn = self
                        .val_record_names
                        .get(target)
                        .ok_or_else(|| "FieldStore target missing record type".to_string())?;
                    let lay = self.records.get(rn).unwrap();
                    let n = lay.fields.len();
                    let fidx = lay
                        .fields
                        .iter()
                        .position(|fl| fl.name == *field)
                        .unwrap();
                    let tr = self.val_reg(*target);
                    let vr = self.val_reg(*val);
                    let old_p = self.fresh_tmp();
                    let new_p = self.fresh_tmp();
                    self.entry_allocas.push_str(&format!(
                        "  {} = alloca [{} x i64], align 8\n",
                        new_p, n
                    ));
                    code.push_str(&format!("  {} = inttoptr i64 {} to ptr\n", old_p, tr));
                    for i in 0..n {
                        let dst_gep = self.fresh_tmp();
                        code.push_str(&format!(
                            "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n",
                            dst_gep, n, new_p, i
                        ));
                        if i == fidx {
                            code.push_str(&format!("  store i64 {}, ptr {}\n", vr, dst_gep));
                        } else {
                            let src_gep = self.fresh_tmp();
                            let fv = self.fresh_tmp();
                            code.push_str(&format!(
                                "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n  {} = load i64, ptr {}\n  store i64 {}, ptr {}\n",
                                src_gep, n, old_p, i, fv, src_gep, fv, dst_gep
                            ));
                        }
                    }
                    code.push_str(&format!("  %mv_{} = ptrtoint ptr {} to i64\n", dst.0, new_p));
                }
                MirInst::AllocTuple { dst, elems } => {
                    let n = elems.len();
                    let sptr = self.fresh_tmp();
                    self.entry_allocas.push_str(&format!(
                        "  {} = alloca [{} x i64], align 8\n",
                        sptr, n
                    ));
                    for (i, el) in elems.iter().enumerate() {
                        let gep = self.fresh_tmp();
                        let vr = self.val_reg(*el);
                        code.push_str(&format!(
                            "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n  store i64 {}, ptr {}\n",
                            gep, n, sptr, i, vr, gep
                        ));
                    }
                    code.push_str(&format!("  %mv_{} = ptrtoint ptr {} to i64\n", dst.0, sptr));
                }
                MirInst::TupleLoad { dst, target, index, .. } => {
                    let n = self
                        .val_tuple_elem_tys
                        .get(target)
                        .map(|v| v.len())
                        .ok_or_else(|| "TupleLoad target missing tuple arity".to_string())?;
                    let tr = self.val_reg(*target);
                    let p = self.fresh_tmp();
                    let gep = self.fresh_tmp();
                    code.push_str(&format!(
                        "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n  %mv_{} = load i64, ptr {}\n",
                        p, tr, gep, n, p, index, dst.0, gep
                    ));
                }
                MirInst::AllocEnum { dst, enum_name, variant, fields } => {
                    let slots = 1 + self.enum_max_arities.get(enum_name).copied().unwrap_or(fields.len());
                    let tag_id = self.resolve_enum_tag_id(enum_name, variant);
                    let sptr = self.fresh_tmp();
                    self.entry_allocas.push_str(&format!(
                        "  {} = alloca [{} x i64], align 8\n",
                        sptr, slots
                    ));
                    let tgep = self.fresh_tmp();
                    code.push_str(&format!(
                        "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 0\n  store i64 {}, ptr {}\n",
                        tgep, slots, sptr, tag_id, tgep
                    ));
                    for (i, fv) in fields.iter().enumerate() {
                        let fgep = self.fresh_tmp();
                        let vr = self.val_reg(*fv);
                        code.push_str(&format!(
                            "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n  store i64 {}, ptr {}\n",
                            fgep, slots, sptr, i + 1, vr, fgep
                        ));
                    }
                    code.push_str(&format!("  %mv_{} = ptrtoint ptr {} to i64\n", dst.0, sptr));
                }
                MirInst::EnumTagEq { dst, target, variant } => {
                    let en = self
                        .val_enum_names
                        .get(target)
                        .cloned()
                        .ok_or_else(|| "EnumTagEq target missing enum type".to_string())?;
                    let slots = 1 + self.enum_max_arities.get(&en).copied().unwrap_or(0);
                    let expected_tag = self.resolve_enum_tag_id(&en, variant);
                    let tr = self.val_reg(*target);
                    let p = self.fresh_tmp();
                    let tgep = self.fresh_tmp();
                    let tv = self.fresh_tmp();
                    let c = self.fresh_tmp();
                    code.push_str(&format!(
                        "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 0\n  {} = load i64, ptr {}\n  {} = icmp eq i64 {}, {}\n  %mv_{} = zext i1 {} to i64\n",
                        p, tr, tgep, slots, p, tv, tgep, c, tv, expected_tag, dst.0, c
                    ));
                }
                MirInst::EnumFieldLoad { dst, target, index, .. } => {
                    let en = self
                        .val_enum_names
                        .get(target)
                        .cloned()
                        .ok_or_else(|| "EnumFieldLoad target missing enum type".to_string())?;
                    let slots = 1 + self.enum_max_arities.get(&en).copied().unwrap_or(index + 1);
                    let tr = self.val_reg(*target);
                    let p = self.fresh_tmp();
                    let fgep = self.fresh_tmp();
                    code.push_str(&format!(
                        "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n  %mv_{} = load i64, ptr {}\n",
                        p, tr, fgep, slots, p, index + 1, dst.0, fgep
                    ));
                }
                MirInst::AllocList { dst, elems } => {
                    code.push_str(&format!(
                        "  %mv_{} = call i64 @taut_rc_alloc(i64 {}, i64 {})\n",
                        dst.0,
                        TAG_LIST,
                        elems.len()
                    ));
                    for (i, el) in elems.iter().enumerate() {
                        let er = self.val_reg(*el);
                        code.push_str(&format!(
                            "  call void @__tn_list_set_prim_unchecked(i64 %mv_{}, i64 {}, i64 {})\n",
                            dst.0, i, er
                        ));
                    }
                }
                MirInst::LoadIndex {
                    dst,
                    target,
                    index,
                    proved_in_bounds,
                } => {
                    let tr = self.val_reg(*target);
                    let ir = self.val_reg(*index);
                    let helper = if *proved_in_bounds {
                        "@__tn_list_get_unchecked"
                    } else {
                        "@__tn_list_get"
                    };
                    code.push_str(&format!(
                        "  %mv_{} = call i64 {}(i64 {}, i64 {})\n",
                        dst.0, helper, tr, ir
                    ));
                }
                MirInst::StoreIndex {
                    target,
                    index,
                    val,
                    proved_in_bounds,
                } => {
                    let slot = self
                        .local_slots
                        .get(target)
                        .cloned()
                        .ok_or_else(|| format!("MIR list local `{}` missing slot", target))?;
                    let h = self.fresh_tmp();
                    let ir = self.val_reg(*index);
                    let vr = self.val_reg(*val);
                    let helper = if *proved_in_bounds {
                        "@__tn_list_set_prim_unchecked"
                    } else {
                        "@__tn_list_set_prim"
                    };
                    code.push_str(&format!(
                        "  {} = load i64, ptr {}\n  call void {}(i64 {}, i64 {}, i64 {})\n",
                        h, slot, helper, h, ir, vr
                    ));
                }
                MirInst::Call {
                    dst, callee, args, ..
                } => {
                    self.emit_call_inst(dst, callee, args, &mut code, &mut cur_lbl)?;
                }
                other => return Err(format!("unsupported MIR inst in LLVM lowering: {:?}", other)),
            }
            if let Some(drops) = self
                .temp_heap_text_drops_after_inst
                .get(&(bb.id.0, inst_idx))
                .cloned()
            {
                for dv in drops {
                    let dr = self.val_reg(dv);
                    code.push_str(&format!("  call void @__tn_rc_dec(i64 {})\n", dr));
                }
            }
        }

        match &bb.term {
            MirTerminator::Jump { target, args } => {
                for (pi, a) in args.iter().enumerate() {
                    phi_edges
                        .entry((target.0, pi))
                        .or_default()
                        .push((cur_lbl.clone(), self.val_reg(*a)));
                }
                let tgt_lbl = if target.0 == 0 {
                    "entry".to_string()
                } else {
                    format!("bb_{}", target.0)
                };
                code.push_str(&format!("  br label %{}\n", tgt_lbl));
            }
            MirTerminator::Branch {
                cond,
                then_bb,
                then_args,
                else_bb,
                else_args,
            } => {
                if then_args.is_empty()
                    && else_args.is_empty()
                    && let Some((scrut_val, cases, default_bb, absorbed)) =
                        self.try_collect_switch_chain(bb, *cond, then_bb.0, else_bb.0)
                {
                    for ab in absorbed {
                        self.skipped_switch_blocks.insert(ab);
                    }
                    let sr = self.val_reg(scrut_val);
                    let def_lbl = if default_bb == 0 {
                        "entry".to_string()
                    } else {
                        format!("bb_{}", default_bb)
                    };
                    code.push_str(&format!("  switch i64 {}, label %{} [\n", sr, def_lbl));
                    for (k, tgt) in cases {
                        let t_lbl = if tgt == 0 {
                            "entry".to_string()
                        } else {
                            format!("bb_{}", tgt)
                        };
                        code.push_str(&format!("    i64 {}, label %{}\n", k, t_lbl));
                    }
                    code.push_str("  ]\n");
                } else {
                    let cr = self.val_reg(*cond);
                    let c1 = self.fresh_tmp();
                    let t_lbl = if then_bb.0 == 0 {
                        "entry".to_string()
                    } else {
                        format!("bb_{}", then_bb.0)
                    };
                    let e_lbl = if else_bb.0 == 0 {
                        "entry".to_string()
                    } else {
                        format!("bb_{}", else_bb.0)
                    };
                    for (pi, a) in then_args.iter().enumerate() {
                        phi_edges
                            .entry((then_bb.0, pi))
                            .or_default()
                            .push((cur_lbl.clone(), self.val_reg(*a)));
                    }
                    for (pi, a) in else_args.iter().enumerate() {
                        phi_edges
                            .entry((else_bb.0, pi))
                            .or_default()
                            .push((cur_lbl.clone(), self.val_reg(*a)));
                    }
                    code.push_str(&format!(
                        "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n",
                        c1, cr, c1, t_lbl, e_lbl
                    ));
                }
            }
            MirTerminator::Return(opt_v) => {
                let rv = opt_v
                    .map(|v| self.val_reg(v))
                    .unwrap_or_else(|| "0".to_string());
                if self.ret_is_text {
                    let is_direct_fresh = opt_v.is_some_and(|v| self.direct_return_heap_text.contains(&v));
                    if !is_direct_fresh {
                        code.push_str(&format!("  call void @__tn_rc_inc(i64 {})\n", rv));
                    }
                }
                let owned_lists: Vec<String> = self.owned_list_locals.iter().cloned().collect();
                for name in owned_lists.iter().rev() {
                    if let Some(slot) = self.local_slots.get(name).cloned() {
                        let h = self.fresh_tmp();
                        code.push_str(&format!(
                            "  {} = load i64, ptr {}\n  call void @__tn_rc_dec(i64 {})\n",
                            h, slot, h
                        ));
                    }
                }
                let owned_texts: Vec<String> = self.owned_text_locals.iter().cloned().collect();
                for name in owned_texts.iter().rev() {
                    if let Some(slot) = self.local_slots.get(name).cloned() {
                        let h = self.fresh_tmp();
                        code.push_str(&format!(
                            "  {} = load i64, ptr {}\n  call void @__tn_rc_dec(i64 {})\n",
                            h, slot, h
                        ));
                    }
                }
                if self.no_cow_active {
                    code.push_str("  call void @taut_no_cow_exit()\n");
                }
                if self.trace_active {
                    code.push_str("  call void @taut_trace_pop()\n");
                }
                code.push_str(&format!("  ret i64 {}\n", rv));
            }
            MirTerminator::Unreachable => {
                code.push_str("  unreachable\n");
            }
        }
        Ok(code)
    }

    fn emit_call_inst(
        &mut self,
        dst: &MirVal,
        callee: &str,
        args: &[MirVal],
        code: &mut String,
        cur_lbl: &mut String,
    ) -> Result<(), String> {
        if callee == "math_sqrt" && args.len() == 1 {
            let xr = self.val_reg(args[0]);
            let dv = self.fresh_tmp();
            let sq = self.fresh_tmp();
            let dr = self.val_reg(*dst);
            code.push_str(&format!(
                "  {} = bitcast i64 {} to double\n  {} = call double @llvm.sqrt.f64(double {})\n  {} = bitcast double {} to i64\n",
                dv, xr, sq, dv, dr, sq
            ));
            return Ok(());
        }
        if callee == "__mir_assert" && args.len() == 1 {
            let cr = self.val_reg(args[0]);
            let line = self.val_line(*dst);
            let c1 = self.fresh_tmp();
            let ok_lbl = self.fresh_lbl("assert_ok");
            let fail_lbl = self.fresh_lbl("assert_fail");
            code.push_str(&format!(
                "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_assert_fail(i64 {})\n  unreachable\n{}:\n",
                c1, cr, c1, ok_lbl, fail_lbl, fail_lbl, line, ok_lbl
            ));
            *cur_lbl = ok_lbl;
            return Ok(());
        }
        if matches!(
            callee,
            "__print_int"
                | "__print_float"
                | "__print_bool"
                | "__print_text"
                | "__print_int_part"
                | "__print_float_part"
                | "__print_bool_part"
                | "__print_text_part"
        ) && args.len() == 1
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
            code.push_str(&format!(
                "  %mv_{} = call i64 {}(i64 {})\n",
                dst.0, rt_sym, ar
            ));
            return Ok(());
        }
        if callee == "len" && args.len() == 1 {
            let ar = self.val_reg(args[0]);
            code.push_str(&format!("  %mv_{} = call i64 @__tn_rc_len(i64 {})\n", dst.0, ar));
            return Ok(());
        }
        if callee == "buf_new" && args.is_empty() {
            code.push_str(&format!("  %mv_{} = call i64 @taut_buf_new()\n", dst.0));
            return Ok(());
        }
        if callee == "buf_push_str" && args.len() == 2 {
            let b = self.val_reg(args[0]);
            let s = self.val_reg(args[1]);
            code.push_str(&format!(
                "  %mv_{} = call i64 @taut_buf_push_str(i64 {}, i64 {})\n",
                dst.0, b, s
            ));
            return Ok(());
        }
        if callee == "buf_finish" && args.len() == 1 {
            let b = self.val_reg(args[0]);
            code.push_str(&format!(
                "  %mv_{} = call i64 @taut_buf_finish(i64 {})\n",
                dst.0, b
            ));
            return Ok(());
        }
        if callee == "str_concat" && args.len() == 2 {
            let a = self.val_reg(args[0]);
            let b = self.val_reg(args[1]);
            code.push_str(&format!(
                "  %mv_{} = call i64 @taut_str_concat(i64 {}, i64 {})\n",
                dst.0, a, b
            ));
            return Ok(());
        }
        if callee == "text_eq" && args.len() == 2 {
            let a = self.val_reg(args[0]);
            let b = self.val_reg(args[1]);
            code.push_str(&format!(
                "  %mv_{} = call i64 @__tn_text_eq(i64 {}, i64 {})\n",
                dst.0, a, b
            ));
            return Ok(());
        }
        if callee == "push" && args.len() == 2 {
            let list_h = self.val_reg(args[0]);
            let elem = self.val_reg(args[1]);
            code.push_str(&format!(
                "  %mv_{} = call i64 @__tn_list_push(i64 {}, i64 {})\n",
                dst.0, list_h, elem
            ));
            return Ok(());
        }
        if let Some((tname, proved)) = taut_mir::parse_rodata_load_callee(callee)
            && args.len() == 1
            && let Some(spec) = self.rodata_arrays.get(tname)
        {
            let idx_r = self.val_reg(args[0]);
            if !proved {
                let oob = self.fresh_tmp();
                let fail_lbl = self.fresh_lbl("ro_oob");
                let ok_lbl = self.fresh_lbl("ro_ok");
                code.push_str(&format!(
                    "  {} = icmp uge i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_assert_fail(i64 {})\n  unreachable\n{}:\n",
                    oob, idx_r, spec.len, oob, fail_lbl, ok_lbl,
                    fail_lbl, self.f.span.line, ok_lbl
                ));
            }
            let gsym = format!("@__taut_rodata_arr_{}", spec.sanitized_symbol());
            let (ety, align) = match spec.elem_bytes {
                1 => ("i8", 1),
                2 => ("i16", 2),
                4 => ("i32", 4),
                _ => ("i64", 8),
            };
            let ep = self.fresh_tmp();
            let raw = self.fresh_tmp();
            code.push_str(&format!(
                "  {} = getelementptr inbounds [{} x {}], ptr {}, i64 0, i64 {}\n  {} = load {}, ptr {}, align {}\n",
                ep, spec.len, ety, gsym, idx_r, raw, ety, ep, align
            ));
            if spec.is_float && spec.elem_bytes == 4 {
                let f32v = self.fresh_tmp();
                let f64v = self.fresh_tmp();
                code.push_str(&format!(
                    "  {} = bitcast i32 {} to float\n  {} = fpext float {} to double\n  %mv_{} = bitcast double {} to i64\n",
                    f32v, raw, f64v, f32v, dst.0, f64v
                ));
            } else if spec.elem_bytes < 8 {
                let ext = if spec.signed { "sext" } else { "zext" };
                code.push_str(&format!(
                    "  %mv_{} = {} {} {} to i64\n",
                    dst.0, ext, ety, raw
                ));
            } else {
                code.push_str(&format!("  %mv_{} = add i64 {}, 0\n", dst.0, raw));
            }
            return Ok(());
        }
        if matches!(callee, "wrapping_add" | "wrapping_sub" | "wrapping_mul") && args.len() == 2 {
            let lr = self.val_reg(args[0]);
            let rr = self.val_reg(args[1]);
            let iop = match callee {
                "wrapping_add" => "add",
                "wrapping_sub" => "sub",
                _ => "mul",
            };
            if let Some((bits @ (8 | 16 | 32), signed)) = self.mfn.val_int_widths.get(dst).copied() {
                let raw = self.fresh_tmp();
                let tr = self.fresh_tmp();
                let ext = if signed { "sext" } else { "zext" };
                code.push_str(&format!(
                    "  {} = {} i64 {}, {}\n  {} = trunc i64 {} to i{}\n  %mv_{} = {} i{} {} to i64\n",
                    raw, iop, lr, rr, tr, raw, bits, dst.0, ext, bits, tr
                ));
            } else {
                code.push_str(&format!("  %mv_{} = {} i64 {}, {}\n", dst.0, iop, lr, rr));
            }
            return Ok(());
        }
        if matches!(callee, "__mir_to_int" | "float_to_int") && args.len() == 1 {
            let ar = self.val_reg(args[0]);
            if callee == "float_to_int"
                || self.eff_val_ty(args[0], MirType::Any) == MirType::Float
            {
                let dv = self.fresh_tmp();
                code.push_str(&format!(
                    "  {} = bitcast i64 {} to double\n  %mv_{} = fptosi double {} to i64\n",
                    dv, ar, dst.0, dv
                ));
            } else {
                code.push_str(&format!("  %mv_{} = add i64 {}, 0\n", dst.0, ar));
            }
            return Ok(());
        }
        if matches!(callee, "__mir_to_float" | "int_to_float") && args.len() == 1 {
            let ar = self.val_reg(args[0]);
            if callee != "int_to_float"
                && self.eff_val_ty(args[0], MirType::Any) == MirType::Float
            {
                code.push_str(&format!("  %mv_{} = add i64 {}, 0\n", dst.0, ar));
            } else {
                let dv = self.fresh_tmp();
                code.push_str(&format!(
                    "  {} = sitofp i64 {} to double\n  %mv_{} = bitcast double {} to i64\n",
                    dv, ar, dst.0, dv
                ));
            }
            return Ok(());
        }

        let params_inout = self
            .fn_metas
            .get(callee)
            .map(|m| m.params_inout.as_slice())
            .unwrap_or(&[]);
        let wbs = self.mfn.call_inout_writebacks.get(dst);
        let mut cargs: Vec<String> = Vec::with_capacity(args.len());
        let mut writebacks: Vec<(String, String)> = Vec::new();
        for (idx, a) in args.iter().enumerate() {
            let is_io = params_inout.get(idx).copied().unwrap_or(false);
            if is_io {
                let (_, slot_name) = wbs
                    .and_then(|list| list.iter().find(|(i, _)| *i == idx))
                    .ok_or_else(|| {
                        format!("missing inout writeback for call `{}` arg {}", callee, idx)
                    })?;
                let tmp_slot = format!("%mio_{}_{}", dst.0, idx);
                self.entry_allocas
                    .push_str(&format!("  {} = alloca i64, align 8\n", tmp_slot));
                let addr_i = self.fresh_tmp();
                code.push_str(&format!(
                    "  store i64 {}, ptr {}, align 8\n  {} = ptrtoint ptr {} to i64\n",
                    self.val_reg(*a),
                    tmp_slot,
                    addr_i,
                    tmp_slot
                ));
                cargs.push(format!("i64 {}", addr_i));
                writebacks.push((slot_name.clone(), tmp_slot));
            } else {
                cargs.push(format!("i64 {}", self.val_reg(*a)));
            }
        }
        code.push_str(&format!(
            "  %mv_{} = call i64 @taut_fn_{}({})\n",
            dst.0,
            sanitize(callee),
            cargs.join(", ")
        ));
        for (slot_name, tmp_slot) in writebacks {
            let dst_ptr = self.local_slots.get(&slot_name).cloned().ok_or_else(|| {
                format!("missing local slot `{}` for inout writeback", slot_name)
            })?;
            let updated = self.fresh_tmp();
            code.push_str(&format!(
                "  {} = load i64, ptr {}, align 8\n  store i64 {}, ptr {}\n",
                updated, tmp_slot, updated, dst_ptr
            ));
        }
        Ok(())
    }
}
