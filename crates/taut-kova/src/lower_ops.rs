//! Scalar arithmetic, comparison, cast, address-of, and raw memory instruction lowering
//! (`taut-mir` -> Kova KIR v0.1). Extracted from `lower.rs` to keep modules modular (`H15`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use taut_mir::{MirFunction, MirInst, MirType, MirVal};

use super::lower::KirEmitOptions;
use super::ssa_opt::{emit_mem_load_kir, emit_mem_store_kir};
use super::types::*;

pub(crate) struct ScalarOpCtx<'a> {
    pub f: &'a MirFunction,
    pub opts: &'a KirEmitOptions,
    pub uses_taut_rt: bool,
    pub val_tys: &'a BTreeMap<MirVal, KirScalar>,
    pub val_ty_names: &'a BTreeMap<MirVal, String>,
    pub val_const_ints: &'a BTreeMap<MirVal, i64>,
    pub int_cmp_origins: &'a BTreeMap<MirVal, (MirVal, MirVal)>,
    pub slot_regs: &'a BTreeMap<String, (String, KirScalar)>,
    pub emitted_tys: &'a mut BTreeMap<MirVal, KirScalar>,
    pub extern_decls: &'a mut BTreeMap<String, String>,
    pub body_out: &'a mut String,
    pub next_tmp: &'a mut dyn FnMut(&str) -> String,
    pub split_counter: &'a mut usize,
    pub used_bcast: &'a mut bool,
    pub nsw_ops: &'a mut usize,
    pub ovf_ops: &'a mut usize,
}

pub(crate) fn emit_scalar_or_mem_inst(
    ctx: &mut ScalarOpCtx<'_>,
    inst: &MirInst,
) -> Result<(), String> {
    match inst {
        MirInst::UnaryOp { dst, op, operand, ty } => match op.as_str() {
            "Neg" => {
                let is_fp = ctx.val_tys.get(dst) == Some(&KirScalar::F64)
                    || ctx.emitted_tys.get(operand) == Some(&KirScalar::F64);
                if is_fp {
                    let oreg = coerce_reg(
                        ctx.body_out,
                        ctx.next_tmp,
                        ctx.used_bcast,
                        reg_name(*operand),
                        ctx.emitted_tys.get(operand).copied().unwrap_or(KirScalar::F64),
                        KirScalar::F64,
                    );
                    let _ = writeln!(ctx.body_out, "    {} = fneg.f64 {}", reg_name(*dst), oreg);
                    ctx.emitted_tys.insert(*dst, KirScalar::F64);
                } else {
                    let oreg = coerce_reg(
                        ctx.body_out,
                        ctx.next_tmp,
                        ctx.used_bcast,
                        reg_name(*operand),
                        ctx.emitted_tys.get(operand).copied().unwrap_or(KirScalar::I64),
                        KirScalar::I64,
                    );
                    let width = ty
                        .int_spec()
                        .or_else(|| ctx.f.val_types.get(dst).and_then(|t| t.int_spec()))
                        .or_else(|| ctx.f.val_int_widths.get(dst).copied());
                    let use_nsw = !ctx.opts.checked_overflow || ctx.f.proved_no_overflow_vals.contains(dst);
                    if use_nsw {
                        if matches!(width, None | Some((64, true)))
                            && ctx.f.proved_no_overflow_vals.contains(dst)
                        {
                            *ctx.nsw_ops += 1;
                            let _ = writeln!(ctx.body_out, "    {} = neg.nsw.i64 {}", reg_name(*dst), oreg);
                        } else {
                            let _ = writeln!(ctx.body_out, "    {} = neg.i64 {}", reg_name(*dst), oreg);
                        }
                    } else {
                        *ctx.ovf_ops += 1;
                        match width {
                            Some((_, false)) => {
                                let z = (ctx.next_tmp)("unegz");
                                let ov = (ctx.next_tmp)("unegov");
                                let _ = writeln!(ctx.body_out, "    {} = const.i64 0", z);
                                let _ = writeln!(ctx.body_out, "    {} = icmp.ne.i1 {}, {}", ov, oreg, z);
                                emit_ovf_trap_guard(ctx.body_out, ctx.split_counter, &ov);
                                let _ = writeln!(ctx.body_out, "    {} = const.i64 0", reg_name(*dst));
                            }
                            Some((bits @ (8 | 16 | 32), true)) => {
                                let lo = (ctx.next_tmp)("nneglo");
                                let ov = (ctx.next_tmp)("nnegov");
                                let _ = writeln!(ctx.body_out, "    {} = const.i64 {}", lo, -(1i64 << (bits - 1)));
                                let _ = writeln!(ctx.body_out, "    {} = icmp.eq.i1 {}, {}", ov, oreg, lo);
                                emit_ovf_trap_guard(ctx.body_out, ctx.split_counter, &ov);
                                let _ = writeln!(ctx.body_out, "    {} = neg.i64 {}", reg_name(*dst), oreg);
                            }
                            _ => {
                                let _ = writeln!(ctx.body_out, "    {} = neg.ovf.i64 {}", reg_name(*dst), oreg);
                            }
                        }
                    }
                    ctx.emitted_tys.insert(*dst, KirScalar::I64);
                }
            }
            "Not" => {
                let oreg = coerce_reg(
                    ctx.body_out,
                    ctx.next_tmp,
                    ctx.used_bcast,
                    reg_name(*operand),
                    ctx.emitted_tys.get(operand).copied().unwrap_or(KirScalar::I1),
                    KirScalar::I1,
                );
                let one = (ctx.next_tmp)("one");
                let _ = writeln!(ctx.body_out, "    {} = const.i1 1", one);
                let _ = writeln!(ctx.body_out, "    {} = xor.i1 {}, {}", reg_name(*dst), oreg, one);
                ctx.emitted_tys.insert(*dst, KirScalar::I1);
            }
            "BitNot" => {
                let oreg = coerce_reg(
                    ctx.body_out,
                    ctx.next_tmp,
                    ctx.used_bcast,
                    reg_name(*operand),
                    ctx.emitted_tys.get(operand).copied().unwrap_or(KirScalar::I64),
                    KirScalar::I64,
                );
                let m1 = (ctx.next_tmp)("m1");
                let _ = writeln!(ctx.body_out, "    {} = const.i64 -1", m1);
                let narrow = ty
                    .int_spec()
                    .or_else(|| ctx.f.val_types.get(dst).and_then(|t| t.int_spec()))
                    .or_else(|| ctx.f.val_int_widths.get(dst).copied());
                if let Some((bits @ (8 | 16 | 32), signed)) = narrow {
                    let raw = (ctx.next_tmp)("bnot");
                    let tr = (ctx.next_tmp)("tr");
                    let ext = if signed { "sext" } else { "zext" };
                    let _ = writeln!(ctx.body_out, "    {} = xor.i64 {}, {}", raw, oreg, m1);
                    let _ = writeln!(ctx.body_out, "    {} = trunc.i{} {}", tr, bits, raw);
                    let _ = writeln!(ctx.body_out, "    {} = {}.i64 {}", reg_name(*dst), ext, tr);
                } else {
                    let _ = writeln!(ctx.body_out, "    {} = xor.i64 {}, {}", reg_name(*dst), oreg, m1);
                }
                ctx.emitted_tys.insert(*dst, KirScalar::I64);
            }
            other => {
                return Err(format!(
                    "Kova backend: unsupported unary op `{}` in `{}`",
                    other, ctx.f.name
                ));
            }
        },
        MirInst::BinOp {
            dst,
            op,
            lhs,
            rhs,
            ty,
            proved_no_overflow,
            proved_nonzero_div,
        } => {
            let lreg = reg_name(*lhs);
            let rreg = reg_name(*rhs);
            let dreg = reg_name(*dst);
            let lt_em = ctx.emitted_tys.get(lhs).copied().unwrap_or(KirScalar::I64);
            let rt_em = ctx.emitted_tys.get(rhs).copied().unwrap_or(KirScalar::I64);
            let is_fp = lt_em == KirScalar::F64 || rt_em == KirScalar::F64;
            let use_nsw = !ctx.opts.checked_overflow || *proved_no_overflow;
            match op.as_str() {
                "Add" | "Sub" | "Mul" | "Div" if is_fp => {
                    let mnem = match op.as_str() {
                        "Add" => "fadd",
                        "Sub" => "fsub",
                        "Mul" => "fmul",
                        _ => "fdiv",
                    };
                    let lc = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, lreg, lt_em, KirScalar::F64);
                    let rc = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, rreg, rt_em, KirScalar::F64);
                    let is_f32 = ctx.val_ty_names.get(dst).is_some_and(|t| t == "Float32")
                        || (ctx.val_ty_names.get(lhs).is_some_and(|t| t == "Float32")
                            && !ctx.val_ty_names.get(rhs).is_some_and(|t| matches!(t.as_str(), "Float" | "Float64")))
                        || (ctx.val_ty_names.get(rhs).is_some_and(|t| t == "Float32")
                            && !ctx.val_ty_names.get(lhs).is_some_and(|t| matches!(t.as_str(), "Float" | "Float64")));
                    if is_f32 {
                        let lf = (ctx.next_tmp)("f32l");
                        let rf = (ctx.next_tmp)("f32r");
                        let df = (ctx.next_tmp)("f32d");
                        let _ = writeln!(ctx.body_out, "    {} = ftrunc.f32 {}", lf, lc);
                        let _ = writeln!(ctx.body_out, "    {} = ftrunc.f32 {}", rf, rc);
                        let _ = writeln!(ctx.body_out, "    {} = {}.f32 {}, {}", df, mnem, lf, rf);
                        let _ = writeln!(ctx.body_out, "    {} = fext.f64 {}", dreg, df);
                    } else {
                        let _ = writeln!(ctx.body_out, "    {} = {}.f64 {}, {}", dreg, mnem, lc, rc);
                    }
                    ctx.emitted_tys.insert(*dst, KirScalar::F64);
                }
                "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" if is_fp => {
                    let lc = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, lreg, lt_em, KirScalar::F64);
                    let rc = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, rreg, rt_em, KirScalar::F64);
                    if op == "Ne" {
                        let eq_r = (ctx.next_tmp)("feq");
                        let one_r = (ctx.next_tmp)("fone");
                        let _ = writeln!(ctx.body_out, "    {} = fcmp.oeq.i1 {}, {}", eq_r, lc, rc);
                        let _ = writeln!(ctx.body_out, "    {} = const.i1 1", one_r);
                        let _ = writeln!(ctx.body_out, "    {} = xor.i1 {}, {}", dreg, eq_r, one_r);
                    } else {
                        let pred = match op.as_str() {
                            "Eq" => "oeq",
                            "Lt" => "olt",
                            "Le" => "ole",
                            "Gt" => "ogt",
                            _ => "oge",
                        };
                        let _ = writeln!(ctx.body_out, "    {} = fcmp.{}.i1 {}, {}", dreg, pred, lc, rc);
                    }
                    ctx.emitted_tys.insert(*dst, KirScalar::I1);
                }
                "Add" | "Sub" | "Mul" => {
                    let mnem = match op.as_str() {
                        "Add" => "add",
                        "Sub" => "sub",
                        _ => "mul",
                    };
                    let width = ty
                        .int_spec()
                        .or_else(|| ctx.f.val_types.get(dst).and_then(|t| t.int_spec()))
                        .or_else(|| ctx.f.val_int_widths.get(dst).copied());
                    let lc = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, lreg, lt_em, KirScalar::I64);
                    let rc = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, rreg, rt_em, KirScalar::I64);
                    if use_nsw {
                        // DEF-80: Never attach signed `.nsw` to unsigned or unproved wrapping ops!
                        match (width, *proved_no_overflow) {
                            (None | Some((64, true)), true) => {
                                *ctx.nsw_ops += 1;
                                let _ = writeln!(ctx.body_out, "    {} = {}.nsw.i64 {}, {}", dreg, mnem, lc, rc);
                            }
                            (Some((64, false)), true) => {
                                *ctx.nsw_ops += 1;
                                let _ = writeln!(ctx.body_out, "    {} = {}.nuw.i64 {}, {}", dreg, mnem, lc, rc);
                            }
                            (_, true) => {
                                *ctx.nsw_ops += 1;
                                let _ = writeln!(ctx.body_out, "    {} = {}.i64 {}, {}", dreg, mnem, lc, rc);
                            }
                            (Some((bits @ (8 | 16 | 32), signed)), false) => {
                                let raw = (ctx.next_tmp)("wn");
                                let tr = (ctx.next_tmp)("wtr");
                                let ext = if signed { "sext" } else { "zext" };
                                let _ = writeln!(ctx.body_out, "    {} = {}.i64 {}, {}", raw, mnem, lc, rc);
                                let _ = writeln!(ctx.body_out, "    {} = trunc.i{} {}", tr, bits, raw);
                                let _ = writeln!(ctx.body_out, "    {} = {}.i64 {}", dreg, ext, tr);
                            }
                            (_, false) => {
                                let _ = writeln!(ctx.body_out, "    {} = {}.i64 {}, {}", dreg, mnem, lc, rc);
                            }
                        }
                    } else {
                        *ctx.ovf_ops += 1;
                        match width {
                            // DEF-80: Unsigned 64-bit checked carry/borrow/high-half overflow traps
                            // (never signed `add.ovf`/`sub.ovf`/`mul.ovf` which wrongly trap across MSB!).
                            Some((64, false)) => match op.as_str() {
                                "Add" => {
                                    let ov = (ctx.next_tmp)("uov");
                                    let _ = writeln!(ctx.body_out, "    {} = add.i64 {}, {}", dreg, lc, rc);
                                    let _ = writeln!(ctx.body_out, "    {} = icmp.ult.i1 {}, {}", ov, dreg, lc);
                                    emit_ovf_trap_guard(ctx.body_out, ctx.split_counter, &ov);
                                }
                                "Sub" => {
                                    let ov = (ctx.next_tmp)("uov");
                                    let _ = writeln!(ctx.body_out, "    {} = icmp.ult.i1 {}, {}", ov, lc, rc);
                                    emit_ovf_trap_guard(ctx.body_out, ctx.split_counter, &ov);
                                    let _ = writeln!(ctx.body_out, "    {} = sub.i64 {}, {}", dreg, lc, rc);
                                }
                                _ => {
                                    let hi = (ctx.next_tmp)("umulhi");
                                    let z = (ctx.next_tmp)("umulz");
                                    let ov = (ctx.next_tmp)("uov");
                                    let _ = writeln!(ctx.body_out, "    {} = intrin.umulh.i64 {}, {}", hi, lc, rc);
                                    let _ = writeln!(ctx.body_out, "    {} = const.i64 0", z);
                                    let _ = writeln!(ctx.body_out, "    {} = icmp.ne.i1 {}, {}", ov, hi, z);
                                    emit_ovf_trap_guard(ctx.body_out, ctx.split_counter, &ov);
                                    let _ = writeln!(ctx.body_out, "    {} = mul.i64 {}, {}", dreg, lc, rc);
                                }
                            },
                            Some((bits @ (8 | 16 | 32), false)) => {
                                if op == "Sub" {
                                    let ov = (ctx.next_tmp)("uov");
                                    let _ = writeln!(ctx.body_out, "    {} = icmp.ult.i1 {}, {}", ov, lc, rc);
                                    emit_ovf_trap_guard(ctx.body_out, ctx.split_counter, &ov);
                                    let _ = writeln!(ctx.body_out, "    {} = sub.i64 {}, {}", dreg, lc, rc);
                                } else {
                                    let hi_c = (ctx.next_tmp)("uhi");
                                    let ov = (ctx.next_tmp)("uov");
                                    let max_v = ((1u64 << bits) - 1) as i64;
                                    let _ = writeln!(ctx.body_out, "    {} = {}.i64 {}, {}", dreg, mnem, lc, rc);
                                    let _ = writeln!(ctx.body_out, "    {} = const.i64 {}", hi_c, max_v);
                                    let _ = writeln!(ctx.body_out, "    {} = icmp.ugt.i1 {}, {}", ov, dreg, hi_c);
                                    emit_ovf_trap_guard(ctx.body_out, ctx.split_counter, &ov);
                                }
                            }
                            Some((bits @ (8 | 16 | 32), true)) => {
                                let lo_c = (ctx.next_tmp)("slo");
                                let hi_c = (ctx.next_tmp)("shi");
                                let under = (ctx.next_tmp)("sunder");
                                let over = (ctx.next_tmp)("sover");
                                let ov = (ctx.next_tmp)("sov");
                                let lo_v = -(1i64 << (bits - 1));
                                let hi_v = (1i64 << (bits - 1)) - 1;
                                let _ = writeln!(ctx.body_out, "    {} = {}.i64 {}, {}", dreg, mnem, lc, rc);
                                let _ = writeln!(ctx.body_out, "    {} = const.i64 {}", lo_c, lo_v);
                                let _ = writeln!(ctx.body_out, "    {} = const.i64 {}", hi_c, hi_v);
                                let _ = writeln!(ctx.body_out, "    {} = icmp.slt.i1 {}, {}", under, dreg, lo_c);
                                let _ = writeln!(ctx.body_out, "    {} = icmp.sgt.i1 {}, {}", over, dreg, hi_c);
                                let _ = writeln!(ctx.body_out, "    {} = or.i1 {}, {}", ov, under, over);
                                emit_ovf_trap_guard(ctx.body_out, ctx.split_counter, &ov);
                            }
                            _ => {
                                let _ = writeln!(ctx.body_out, "    {} = {}.ovf.i64 {}, {}", dreg, mnem, lc, rc);
                            }
                        }
                    }
                    ctx.emitted_tys.insert(*dst, KirScalar::I64);
                }
                "Div" | "Mod" => {
                    let mnem = if op == "Mod" { "srem" } else { "sdiv" };
                    let lc = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, lreg, lt_em, KirScalar::I64);
                    let rc = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, rreg, rt_em, KirScalar::I64);
                    let narrow = ty
                        .int_spec()
                        .or_else(|| ctx.f.val_types.get(dst).and_then(|t| t.int_spec()))
                        .or_else(|| ctx.f.val_int_widths.get(dst).copied());
                    let is_unsigned = narrow.is_some_and(|(_, signed)| !signed);
                    let need_div0 = ctx.opts.checked_overflow && !*proved_nonzero_div;
                    let need_min_m1 = ctx.opts.checked_overflow && !*proved_no_overflow && !is_unsigned;
                    if need_div0 || need_min_m1 {
                        *ctx.ovf_ops += 1;
                        let div0_cond = if need_div0 {
                            let z = (ctx.next_tmp)("divz");
                            let is_z = (ctx.next_tmp)("divis0");
                            let _ = writeln!(ctx.body_out, "    {} = const.i64 0", z);
                            let _ = writeln!(ctx.body_out, "    {} = icmp.eq.i1 {}, {}", is_z, rc, z);
                            Some(is_z)
                        } else {
                            None
                        };
                        let min_m1_cond = if need_min_m1 {
                            let min_v = match narrow {
                                Some((bits @ (8 | 16 | 32), true)) => -(1i64 << (bits - 1)),
                                _ => i64::MIN,
                            };
                            let min_c = (ctx.next_tmp)("divmin");
                            let m1_c = (ctx.next_tmp)("divm1");
                            let is_min = (ctx.next_tmp)("ismin");
                            let is_m1 = (ctx.next_tmp)("ism1");
                            let ov = (ctx.next_tmp)("divov");
                            let _ = writeln!(ctx.body_out, "    {} = const.i64 {}", min_c, min_v);
                            let _ = writeln!(ctx.body_out, "    {} = const.i64 -1", m1_c);
                            let _ = writeln!(ctx.body_out, "    {} = icmp.eq.i1 {}, {}", is_min, lc, min_c);
                            let _ = writeln!(ctx.body_out, "    {} = icmp.eq.i1 {}, {}", is_m1, rc, m1_c);
                            let _ = writeln!(ctx.body_out, "    {} = and.i1 {}, {}", ov, is_min, is_m1);
                            Some(ov)
                        } else {
                            None
                        };
                        let bad = match (div0_cond, min_m1_cond) {
                            (Some(a), Some(b)) => {
                                let both = (ctx.next_tmp)("divbad");
                                let _ = writeln!(ctx.body_out, "    {} = or.i1 {}, {}", both, a, b);
                                both
                            }
                            (Some(a), None) | (None, Some(a)) => a,
                            (None, None) => unreachable!(),
                        };
                        emit_ovf_trap_guard(ctx.body_out, ctx.split_counter, &bad);
                    } else if ctx.opts.checked_overflow {
                        *ctx.nsw_ops += 1;
                    }
                    let _ = writeln!(ctx.body_out, "    {} = {}.i64 {}, {}", dreg, mnem, lc, rc);
                    ctx.emitted_tys.insert(*dst, KirScalar::I64);
                }
                "UDiv" | "UMod" => {
                    let mnem = if op == "UMod" { "urem" } else { "udiv" };
                    let lc = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, lreg, lt_em, KirScalar::I64);
                    let rc = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, rreg, rt_em, KirScalar::I64);
                    if ctx.opts.checked_overflow && !*proved_nonzero_div {
                        *ctx.ovf_ops += 1;
                        let z = (ctx.next_tmp)("udivz");
                        let is_z = (ctx.next_tmp)("udivis0");
                        let _ = writeln!(ctx.body_out, "    {} = const.i64 0", z);
                        let _ = writeln!(ctx.body_out, "    {} = icmp.eq.i1 {}, {}", is_z, rc, z);
                        emit_ovf_trap_guard(ctx.body_out, ctx.split_counter, &is_z);
                    } else if ctx.opts.checked_overflow {
                        *ctx.nsw_ops += 1;
                    }
                    let _ = writeln!(ctx.body_out, "    {} = {}.i64 {}, {}", dreg, mnem, lc, rc);
                    ctx.emitted_tys.insert(*dst, KirScalar::I64);
                }
                "Shl" | "Shr" | "UShr" => {
                    let mnem = match op.as_str() {
                        "Shl" => "shl",
                        "Shr" => "ashr",
                        _ => "lshr",
                    };
                    let lc = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, lreg, lt_em, KirScalar::I64);
                    let rc = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, rreg, rt_em, KirScalar::I64);
                    let narrow = ty
                        .int_spec()
                        .or_else(|| ctx.f.val_types.get(dst).and_then(|t| t.int_spec()))
                        .or_else(|| ctx.f.val_int_widths.get(dst).copied());
                    let shift_bits = narrow.map(|(b, _)| b as i64).unwrap_or(64);
                    // Shift-count bounds (`unsigned(k) >= operand_width`) trap unconditionally in
                    // MIR regardless of `checked_overflow`, and may only be elided when proved safe
                    // by the verifier (`proved_no_overflow` / `proved_no_overflow_vals`).
                    let need_shift_check = !*proved_no_overflow
                        && !ctx.f.proved_no_overflow_vals.contains(dst);
                    if need_shift_check {
                        *ctx.ovf_ops += 1;
                        let lim = (ctx.next_tmp)("shlim");
                        let bad = (ctx.next_tmp)("shov");
                        let _ = writeln!(ctx.body_out, "    {} = const.i64 {}", lim, shift_bits);
                        let _ = writeln!(ctx.body_out, "    {} = icmp.uge.i1 {}, {}", bad, rc, lim);
                        emit_ovf_trap_guard(ctx.body_out, ctx.split_counter, &bad);
                    } else if ctx.opts.checked_overflow {
                        *ctx.nsw_ops += 1;
                    }
                    match (op.as_str(), narrow) {
                        ("Shl", Some((bits @ (8 | 16 | 32), signed))) => {
                            let raw = (ctx.next_tmp)("shn");
                            let tr = (ctx.next_tmp)("tr");
                            let ext = if signed { "sext" } else { "zext" };
                            let _ = writeln!(ctx.body_out, "    {} = shl.i64 {}, {}", raw, lc, rc);
                            let _ = writeln!(ctx.body_out, "    {} = trunc.i{} {}", tr, bits, raw);
                            let _ = writeln!(ctx.body_out, "    {} = {}.i64 {}", dreg, ext, tr);
                        }
                        ("UShr", Some((bits @ (8 | 16 | 32), _)))
                        | ("Shr", Some((bits @ (8 | 16 | 32), false))) => {
                            let tr = (ctx.next_tmp)("tr");
                            let zx = (ctx.next_tmp)("zx");
                            let _ = writeln!(ctx.body_out, "    {} = trunc.i{} {}", tr, bits, lc);
                            let _ = writeln!(ctx.body_out, "    {} = zext.i64 {}", zx, tr);
                            let _ = writeln!(ctx.body_out, "    {} = lshr.i64 {}, {}", dreg, zx, rc);
                        }
                        ("Shr", Some((bits @ (8 | 16 | 32), true))) => {
                            let tr = (ctx.next_tmp)("tr");
                            let sx = (ctx.next_tmp)("sx");
                            let _ = writeln!(ctx.body_out, "    {} = trunc.i{} {}", tr, bits, lc);
                            let _ = writeln!(ctx.body_out, "    {} = sext.i64 {}", sx, tr);
                            let _ = writeln!(ctx.body_out, "    {} = ashr.i64 {}, {}", dreg, sx, rc);
                        }
                        _ => {
                            let _ = writeln!(ctx.body_out, "    {} = {}.i64 {}, {}", dreg, mnem, lc, rc);
                        }
                    }
                    ctx.emitted_tys.insert(*dst, KirScalar::I64);
                }
                "BitAnd" | "BitOr" | "BitXor" => {
                    let mnem = match op.as_str() {
                        "BitAnd" => "and",
                        "BitOr" => "or",
                        _ => "xor",
                    };
                    let bty = if lt_em == KirScalar::I1 && rt_em == KirScalar::I1 {
                        KirScalar::I1
                    } else {
                        KirScalar::I64
                    };
                    let lc = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, lreg, lt_em, bty);
                    let rc = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, rreg, rt_em, bty);
                    let _ = writeln!(ctx.body_out, "    {} = {}.{} {}, {}", dreg, mnem, bty.kir_name(), lc, rc);
                    ctx.emitted_tys.insert(*dst, bty);
                }
                "And" | "Or" => {
                    let mnem = if op == "And" { "and" } else { "or" };
                    let lc = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, lreg, lt_em, KirScalar::I1);
                    let rc = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, rreg, rt_em, KirScalar::I1);
                    let _ = writeln!(ctx.body_out, "    {} = {}.i1 {}, {}", dreg, mnem, lc, rc);
                    ctx.emitted_tys.insert(*dst, KirScalar::I1);
                }
                "Implies" => {
                    let lc = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, lreg, lt_em, KirScalar::I1);
                    let rc = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, rreg, rt_em, KirScalar::I1);
                    let one = (ctx.next_tmp)("one");
                    let nl = (ctx.next_tmp)("notl");
                    let _ = writeln!(ctx.body_out, "    {} = const.i1 1", one);
                    let _ = writeln!(ctx.body_out, "    {} = xor.i1 {}, {}", nl, lc, one);
                    let _ = writeln!(ctx.body_out, "    {} = or.i1 {}, {}", dreg, nl, rc);
                    ctx.emitted_tys.insert(*dst, KirScalar::I1);
                }
                "Concat" => {
                    ctx.extern_decls.insert(
                        "kova_taut_text_concat".to_string(),
                        "extern fn @kova_taut_text_concat(ptr<as0>, ptr<as0>) -> (ptr<as0>) cc(c)".to_string(),
                    );
                    let lco = coerce_reg(
                        ctx.body_out,
                        ctx.next_tmp,
                        ctx.used_bcast,
                        lreg,
                        ctx.emitted_tys.get(lhs).copied().unwrap_or(KirScalar::Ptr),
                        KirScalar::Ptr,
                    );
                    let rco = coerce_reg(
                        ctx.body_out,
                        ctx.next_tmp,
                        ctx.used_bcast,
                        rreg,
                        ctx.emitted_tys.get(rhs).copied().unwrap_or(KirScalar::Ptr),
                        KirScalar::Ptr,
                    );
                    let _ = writeln!(
                        ctx.body_out,
                        "    {} = call.ptr<as0> @kova_taut_text_concat({}, {})",
                        dreg, lco, rco
                    );
                    ctx.emitted_tys.insert(*dst, KirScalar::Ptr);
                }
                "Eq" | "Ne"
                    if ctx.f.unit_enum_eq_vals.contains(dst)
                        && (ctx.emitted_tys.get(lhs) == Some(&KirScalar::Ptr)
                            || ctx.emitted_tys.get(rhs) == Some(&KirScalar::Ptr)) =>
                {
                    let lco = coerce_reg(
                        ctx.body_out,
                        ctx.next_tmp,
                        ctx.used_bcast,
                        lreg,
                        ctx.emitted_tys.get(lhs).copied().unwrap_or(KirScalar::Ptr),
                        KirScalar::Ptr,
                    );
                    let rco = coerce_reg(
                        ctx.body_out,
                        ctx.next_tmp,
                        ctx.used_bcast,
                        rreg,
                        ctx.emitted_tys.get(rhs).copied().unwrap_or(KirScalar::Ptr),
                        KirScalar::Ptr,
                    );
                    let ta = (ctx.next_tmp)("uta");
                    let tb = (ctx.next_tmp)("utb");
                    let _ = writeln!(ctx.body_out, "    {} = load.i64 {}, align 8", ta, lco);
                    let _ = writeln!(ctx.body_out, "    {} = load.i64 {}, align 8", tb, rco);
                    let pred = if op == "Eq" { "eq" } else { "ne" };
                    let _ = writeln!(ctx.body_out, "    {} = icmp.{}.i1 {}, {}", dreg, pred, ta, tb);
                    ctx.emitted_tys.insert(*dst, KirScalar::I1);
                }
                "Eq" | "Ne"
                    if ctx.uses_taut_rt
                        && ctx.emitted_tys.get(lhs) == Some(&KirScalar::Ptr)
                        && ctx.emitted_tys.get(rhs) == Some(&KirScalar::Ptr) =>
                {
                    ctx.extern_decls.insert(
                        "kova_taut_ptr_eq".to_string(),
                        "extern fn @kova_taut_ptr_eq(ptr<as0>, ptr<as0>) -> (i64) cc(c)".to_string(),
                    );
                    let lco = coerce_reg(
                        ctx.body_out,
                        ctx.next_tmp,
                        ctx.used_bcast,
                        lreg,
                        ctx.emitted_tys.get(lhs).copied().unwrap_or(KirScalar::Ptr),
                        KirScalar::Ptr,
                    );
                    let rco = coerce_reg(
                        ctx.body_out,
                        ctx.next_tmp,
                        ctx.used_bcast,
                        rreg,
                        ctx.emitted_tys.get(rhs).copied().unwrap_or(KirScalar::Ptr),
                        KirScalar::Ptr,
                    );
                    let eq_v = (ctx.next_tmp)("peq");
                    let zero = (ctx.next_tmp)("pz");
                    let _ = writeln!(
                        ctx.body_out,
                        "    {} = call.readonly.i64 @kova_taut_ptr_eq({}, {})",
                        eq_v, lco, rco
                    );
                    let _ = writeln!(ctx.body_out, "    {} = const.i64 0", zero);
                    let pred = if op == "Eq" { "ne" } else { "eq" };
                    let _ = writeln!(ctx.body_out, "    {} = icmp.{}.i1 {}, {}", dreg, pred, eq_v, zero);
                    ctx.emitted_tys.insert(*dst, KirScalar::I1);
                }
                "Lt" | "Le" | "Gt" | "Ge"
                    if ctx.uses_taut_rt
                        && (ctx.f.text_cmp_vals.contains(dst)
                            || ctx.f.val_types.get(lhs) == Some(&MirType::Text)
                            || ctx.f.val_types.get(rhs) == Some(&MirType::Text)
                            || ctx
                                .val_ty_names
                                .get(lhs)
                                .is_some_and(|t| matches!(t.as_str(), "Text" | "String"))
                            || ctx
                                .val_ty_names
                                .get(rhs)
                                .is_some_and(|t| matches!(t.as_str(), "Text" | "String"))
                            || (ctx.emitted_tys.get(lhs) == Some(&KirScalar::Ptr)
                                && ctx.emitted_tys.get(rhs) == Some(&KirScalar::Ptr)
                                && !ctx.val_ty_names.get(lhs).is_some_and(|t| {
                                    matches!(strip_type_generics(t).as_str(), "Ptr" | "MutPtr" | "CStr")
                                })
                                && !ctx.val_ty_names.get(rhs).is_some_and(|t| {
                                    matches!(strip_type_generics(t).as_str(), "Ptr" | "MutPtr" | "CStr")
                                }))) =>
                {
                    let known_text = ctx.f.text_cmp_vals.contains(dst)
                        || ctx.f.val_types.get(lhs) == Some(&MirType::Text)
                        || ctx.f.val_types.get(rhs) == Some(&MirType::Text)
                        || ctx
                            .val_ty_names
                            .get(lhs)
                            .is_some_and(|t| matches!(t.as_str(), "Text" | "String"))
                        || ctx
                            .val_ty_names
                            .get(rhs)
                            .is_some_and(|t| matches!(t.as_str(), "Text" | "String"));
                    let helper = if known_text {
                        "kova_taut_text_cmp"
                    } else {
                        "kova_taut_ptr_cmp"
                    };
                    ctx.extern_decls.insert(
                        helper.to_string(),
                        format!("extern fn @{}(ptr<as0>, ptr<as0>) -> (i64) cc(c)", helper),
                    );
                    let lco = coerce_reg(
                        ctx.body_out,
                        ctx.next_tmp,
                        ctx.used_bcast,
                        lreg,
                        ctx.emitted_tys.get(lhs).copied().unwrap_or(KirScalar::Ptr),
                        KirScalar::Ptr,
                    );
                    let rco = coerce_reg(
                        ctx.body_out,
                        ctx.next_tmp,
                        ctx.used_bcast,
                        rreg,
                        ctx.emitted_tys.get(rhs).copied().unwrap_or(KirScalar::Ptr),
                        KirScalar::Ptr,
                    );
                    let cmp_v = (ctx.next_tmp)("tcmp");
                    let zero = (ctx.next_tmp)("tz");
                    let _ = writeln!(
                        ctx.body_out,
                        "    {} = call.readonly.i64 @{}({}, {})",
                        cmp_v, helper, lco, rco
                    );
                    let _ = writeln!(ctx.body_out, "    {} = const.i64 0", zero);
                    let pred = match op.as_str() {
                        "Lt" => "slt",
                        "Le" => "sle",
                        "Gt" => "sgt",
                        _ => "sge",
                    };
                    let _ = writeln!(
                        ctx.body_out,
                        "    {} = icmp.{}.i1 {}, {}",
                        dreg, pred, cmp_v, zero
                    );
                    ctx.emitted_tys.insert(*dst, KirScalar::I1);
                }
                "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" | "ULt" | "ULe" | "UGt" | "UGe" => {
                    let fused_cmp = if matches!(op.as_str(), "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge") {
                        if let Some(&(ca, cb)) = ctx.int_cmp_origins.get(lhs)
                            && ctx.val_const_ints.get(rhs) == Some(&0)
                        {
                            let p = match op.as_str() {
                                "Eq" => "eq",
                                "Ne" => "ne",
                                "Lt" => "slt",
                                "Le" => "sle",
                                "Gt" => "sgt",
                                _ => "sge",
                            };
                            Some((ca, cb, p))
                        } else if let Some(&(ca, cb)) = ctx.int_cmp_origins.get(rhs)
                            && ctx.val_const_ints.get(lhs) == Some(&0)
                        {
                            let p = match op.as_str() {
                                "Eq" => "eq",
                                "Ne" => "ne",
                                "Lt" => "sgt",
                                "Le" => "sge",
                                "Gt" => "slt",
                                _ => "sle",
                            };
                            Some((ca, cb, p))
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                    if let Some((ca, cb, pred)) = fused_cmp {
                        let ca_r = coerce_reg(
                            ctx.body_out,
                            ctx.next_tmp,
                            ctx.used_bcast,
                            reg_name(ca),
                            ctx.emitted_tys.get(&ca).copied().unwrap_or(KirScalar::I64),
                            KirScalar::I64,
                        );
                        let cb_r = coerce_reg(
                            ctx.body_out,
                            ctx.next_tmp,
                            ctx.used_bcast,
                            reg_name(cb),
                            ctx.emitted_tys.get(&cb).copied().unwrap_or(KirScalar::I64),
                            KirScalar::I64,
                        );
                        let _ = writeln!(ctx.body_out, "    {} = icmp.{}.i1 {}, {}", dreg, pred, ca_r, cb_r);
                        ctx.emitted_tys.insert(*dst, KirScalar::I1);
                    } else {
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
                        let lt = ctx.emitted_tys.get(lhs).copied().unwrap_or(KirScalar::I64);
                        let rt = ctx.emitted_tys.get(rhs).copied().unwrap_or(KirScalar::I64);
                        let cmp_ty = if lt == KirScalar::I1 && rt == KirScalar::I1 && matches!(op.as_str(), "Eq" | "Ne") {
                            KirScalar::I1
                        } else {
                            KirScalar::I64
                        };
                        let lco = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, lreg, lt, cmp_ty);
                        let rco = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, rreg, rt, cmp_ty);
                        let _ = writeln!(ctx.body_out, "    {} = icmp.{}.i1 {}, {}", dreg, pred, lco, rco);
                        ctx.emitted_tys.insert(*dst, KirScalar::I1);
                    }
                }
                other => {
                    return Err(format!(
                        "Kova backend: unsupported binop `{}` in `{}`",
                        other, ctx.f.name
                    ));
                }
            }
        }
        MirInst::CastInt {
            dst,
            operand,
            bits,
            signed,
        } => {
            let dreg = reg_name(*dst);
            let oty = ctx.emitted_tys.get(operand).copied().unwrap_or(KirScalar::I64);
            if oty == KirScalar::F64 {
                if !*signed && *bits == 64 {
                    let _ = writeln!(ctx.body_out, "    {} = fptoui.i64 {}", dreg, reg_name(*operand));
                } else if *bits == 64 {
                    let _ = writeln!(ctx.body_out, "    {} = fptosi.i64 {}", dreg, reg_name(*operand));
                } else {
                    let fi = (ctx.next_tmp)("f2i");
                    let tr = (ctx.next_tmp)("tr");
                    let ext_op = if *signed { "sext" } else { "zext" };
                    let _ = writeln!(ctx.body_out, "    {} = fptosi.i64 {}", fi, reg_name(*operand));
                    let _ = writeln!(ctx.body_out, "    {} = trunc.i{} {}", tr, bits, fi);
                    let _ = writeln!(ctx.body_out, "    {} = {}.i64 {}", dreg, ext_op, tr);
                }
            } else {
                let oreg = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, reg_name(*operand), oty, KirScalar::I64);
                match *bits {
                    64 => {
                        let _ = writeln!(ctx.body_out, "    {} = freeze.i64 {}", dreg, oreg);
                    }
                    8 | 16 | 32 => {
                        let tr = (ctx.next_tmp)("tr");
                        let ext_op = if *signed { "sext" } else { "zext" };
                        let _ = writeln!(ctx.body_out, "    {} = trunc.i{} {}", tr, bits, oreg);
                        let _ = writeln!(ctx.body_out, "    {} = {}.i64 {}", dreg, ext_op, tr);
                    }
                    other => {
                        return Err(format!(
                            "Kova backend: unsupported CastInt bit width {} in `{}`",
                            other, ctx.f.name
                        ));
                    }
                }
            }
            ctx.emitted_tys.insert(*dst, KirScalar::I64);
        }
        MirInst::AddrOfLocal { dst, name, .. } => {
            let Some((sreg, _)) = ctx.slot_regs.get(name) else {
                return Err(format!(
                    "Kova backend: AddrOfLocal on unknown local `{}` in `{}`",
                    name, ctx.f.name
                ));
            };
            let _ = writeln!(ctx.body_out, "    {} = freeze.ptr<as0> {}", reg_name(*dst), sreg);
            ctx.emitted_tys.insert(*dst, KirScalar::Ptr);
        }
        MirInst::MemLoad {
            dst,
            ptr,
            width_bytes,
            signed,
            is_float,
            is_bool,
            volatile,
        } => {
            emit_mem_load_kir(
                ctx.body_out,
                ctx.next_tmp,
                ctx.used_bcast,
                ctx.emitted_tys,
                *dst,
                *ptr,
                *width_bytes,
                *signed,
                *is_float,
                *is_bool,
                *volatile,
            );
        }
        MirInst::MemStore {
            ptr,
            val,
            width_bytes,
            is_float,
            volatile,
        } => {
            emit_mem_store_kir(
                ctx.body_out,
                ctx.next_tmp,
                ctx.used_bcast,
                ctx.emitted_tys,
                *ptr,
                *val,
                *width_bytes,
                *is_float,
                *volatile,
            );
        }
        _ => unreachable!("emit_scalar_or_mem_inst only handles scalar/mem ops"),
    }
    let _ = BTreeSet::<MirVal>::new;
    Ok(())
}

/// Emit a fail-closed conditional hardware trap (`br %ov, uov_trap_S(), uov_ok_S()`) for checked
/// unsigned or narrow integer overflow (`DEF-80`).
fn emit_ovf_trap_guard(body_out: &mut String, split_counter: &mut usize, ov_reg: &str) {
    let sid = *split_counter;
    *split_counter += 1;
    let trap_lbl = format!("uov_trap_{}", sid);
    let ok_lbl = format!("uov_ok_{}", sid);
    let _ = writeln!(body_out, "    br {}, {}(), {}()", ov_reg, trap_lbl, ok_lbl);
    let _ = writeln!(body_out, "  {}:", trap_lbl);
    let _ = writeln!(body_out, "    trap 1");
    let _ = writeln!(body_out, "  {}:", ok_lbl);
}

/// Emit exact width- and signedness-preserving saturating integer arithmetic
/// (`saturating_add` / `saturating_sub` / `saturating_mul`) across all 8 integer widths
/// (`Int8`, `UInt8`, `Int16`, `UInt16`, `Int32`, `UInt32`, `Int64`/`Int`, `UInt64`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_saturating_int_op(
    f: &MirFunction,
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    extern_decls: &mut BTreeMap<String, String>,
    emitted_tys: &mut BTreeMap<MirVal, KirScalar>,
    dst: MirVal,
    op: &str,
    lhs: MirVal,
    rhs: MirVal,
) {
    let lt = emitted_tys.get(&lhs).copied().unwrap_or(KirScalar::I64);
    let rt = emitted_tys.get(&rhs).copied().unwrap_or(KirScalar::I64);
    let lc = coerce_reg(body_out, next_tmp, used_bcast, reg_name(lhs), lt, KirScalar::I64);
    let rc = coerce_reg(body_out, next_tmp, used_bcast, reg_name(rhs), rt, KirScalar::I64);
    let (bits, signed) = f
        .val_types
        .get(&dst)
        .and_then(|t| t.int_spec())
        .or_else(|| f.val_int_widths.get(&dst).copied())
        .or_else(|| f.val_types.get(&lhs).and_then(|t| t.int_spec()))
        .or_else(|| f.val_int_widths.get(&lhs).copied())
        .unwrap_or((64, true));
    let dreg = reg_name(dst);
    if matches!(bits, 8 | 16 | 32) {
        let kir_op = match op {
            "saturating_add" => "add",
            "saturating_sub" => "sub",
            _ => "mul",
        };
        let raw = next_tmp("satraw");
        let _ = writeln!(body_out, "    {} = {}.wrap.i64 {}, {}", raw, kir_op, lc, rc);
        if signed {
            let lo = next_tmp("satlo");
            let hi = next_tmp("sathi");
            let is_lo = next_tmp("satislo");
            let c1 = next_tmp("satc1");
            let is_hi = next_tmp("satishi");
            let _ = writeln!(body_out, "    {} = const.i64 {}", lo, -(1i64 << (bits - 1)));
            let _ = writeln!(body_out, "    {} = const.i64 {}", hi, (1i64 << (bits - 1)) - 1);
            let _ = writeln!(body_out, "    {} = icmp.slt.i1 {}, {}", is_lo, raw, lo);
            let _ = writeln!(body_out, "    {} = select.i64 {}, {}, {}", c1, is_lo, lo, raw);
            let _ = writeln!(body_out, "    {} = icmp.sgt.i1 {}, {}", is_hi, c1, hi);
            let _ = writeln!(body_out, "    {} = select.i64 {}, {}, {}", dreg, is_hi, hi, c1);
        } else if op == "saturating_sub" {
            let z = next_tmp("satz");
            let under = next_tmp("satund");
            let _ = writeln!(body_out, "    {} = const.i64 0", z);
            let _ = writeln!(body_out, "    {} = icmp.ult.i1 {}, {}", under, lc, rc);
            let _ = writeln!(body_out, "    {} = select.i64 {}, {}, {}", dreg, under, z, raw);
        } else {
            let hi = next_tmp("satuhi");
            let over = next_tmp("satov");
            let max_v = ((1u64 << bits) - 1) as i64;
            let _ = writeln!(body_out, "    {} = const.i64 {}", hi, max_v);
            let _ = writeln!(body_out, "    {} = icmp.ugt.i1 {}, {}", over, raw, hi);
            let _ = writeln!(body_out, "    {} = select.i64 {}, {}, {}", dreg, over, hi, raw);
        }
    } else {
        let sym = match (op, signed) {
            ("saturating_add", true) => "kova_taut_saturating_add_i64",
            ("saturating_add", false) => "kova_taut_saturating_add_u64",
            ("saturating_sub", true) => "kova_taut_saturating_sub_i64",
            ("saturating_sub", false) => "kova_taut_saturating_sub_u64",
            ("saturating_mul", true) => "kova_taut_saturating_mul_i64",
            _ => "kova_taut_saturating_mul_u64",
        };
        extern_decls.insert(
            sym.to_string(),
            format!("extern fn @{}(i64, i64) -> (i64) cc(c)", sym),
        );
        let _ = writeln!(body_out, "    {} = call.i64 @{}({}, {})", dreg, sym, lc, rc);
    }
    emitted_tys.insert(dst, KirScalar::I64);
}

/// Emit width-preserving integer bit-rotation (`.rotl` / `.rotr`) directly in KIR.
/// Uses `intrin.{rotl,rotr}.i64` for 64-bit values and exact portable `trunc`/`zext`/`shl`/`lshr`
/// rotation for narrow integers (`Int8`/`UInt8`/`Int16`/`UInt16`/`Int32`/`UInt32`), matching
/// `taut-mir/src/eval_builtins.rs` bit-for-bit across all 8 integer widths and all 6 Kova targets.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_bitop_rot(
    f: &MirFunction,
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    emitted_tys: &mut BTreeMap<MirVal, KirScalar>,
    dst: MirVal,
    is_left: bool,
    receiver: MirVal,
    count: MirVal,
) {
    let x = coerce_reg(
        body_out,
        next_tmp,
        used_bcast,
        reg_name(receiver),
        emitted_tys.get(&receiver).copied().unwrap_or(KirScalar::I64),
        KirScalar::I64,
    );
    let n = coerce_reg(
        body_out,
        next_tmp,
        used_bcast,
        reg_name(count),
        emitted_tys.get(&count).copied().unwrap_or(KirScalar::I64),
        KirScalar::I64,
    );
    let (bits, signed) = f
        .val_types
        .get(&dst)
        .and_then(|t| t.int_spec())
        .or_else(|| f.val_int_widths.get(&dst).copied())
        .or_else(|| f.val_types.get(&receiver).and_then(|t| t.int_spec()))
        .or_else(|| f.val_int_widths.get(&receiver).copied())
        .unwrap_or((64, true));
    let dreg = reg_name(dst);
    if matches!(bits, 8 | 16 | 32) {
        let w = bits as i64;
        let mask = w - 1;
        let tr0 = next_tmp("rottr0");
        let xm = next_tmp("rotxm");
        let cm = next_tmp("rotcm");
        let cw = next_tmp("rotcw");
        let k = next_tmp("rotk");
        let sub = next_tmp("rotsub");
        let inv = next_tmp("rotinv");
        let p1 = next_tmp("rotp1");
        let p2 = next_tmp("rotp2");
        let raw = next_tmp("rotraw");
        let tr1 = next_tmp("rottr1");
        let ext = if signed { "sext" } else { "zext" };
        let _ = writeln!(body_out, "    {} = trunc.i{} {}", tr0, bits, x);
        let _ = writeln!(body_out, "    {} = zext.i64 {}", xm, tr0);
        let _ = writeln!(body_out, "    {} = const.i64 {}", cm, mask);
        let _ = writeln!(body_out, "    {} = const.i64 {}", cw, w);
        let _ = writeln!(body_out, "    {} = and.i64 {}, {}", k, n, cm);
        let _ = writeln!(body_out, "    {} = sub.i64 {}, {}", sub, cw, k);
        let _ = writeln!(body_out, "    {} = and.i64 {}, {}", inv, sub, cm);
        if is_left {
            let _ = writeln!(body_out, "    {} = shl.i64 {}, {}", p1, xm, k);
            let _ = writeln!(body_out, "    {} = lshr.i64 {}, {}", p2, xm, inv);
        } else {
            let _ = writeln!(body_out, "    {} = lshr.i64 {}, {}", p1, xm, k);
            let _ = writeln!(body_out, "    {} = shl.i64 {}, {}", p2, xm, inv);
        }
        let _ = writeln!(body_out, "    {} = or.i64 {}, {}", raw, p1, p2);
        let _ = writeln!(body_out, "    {} = trunc.i{} {}", tr1, bits, raw);
        let _ = writeln!(body_out, "    {} = {}.i64 {}", dreg, ext, tr1);
    } else {
        let intr = if is_left { "rotl" } else { "rotr" };
        let _ = writeln!(body_out, "    {} = intrin.{}.i64 {}, {}", dreg, intr, x, n);
    }
    emitted_tys.insert(dst, KirScalar::I64);
}

/// Emit `bswap16` / `bswap32` / `bswap64` directly in KIR (zero `@taut_bswap*` runtime self-call!).
/// Uses hardware `intrin.bswap.{i16,i32,i64}` on native targets and portable bitwise KIR on Wasm32.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_bitop_bswap(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    emitted_tys: &mut BTreeMap<MirVal, KirScalar>,
    dst: MirVal,
    src: MirVal,
    bits: u8,
    target_is_wasm32: bool,
) {
    let x = coerce_reg(
        body_out,
        next_tmp,
        used_bcast,
        reg_name(src),
        emitted_tys.get(&src).copied().unwrap_or(KirScalar::I64),
        KirScalar::I64,
    );
    let dreg = reg_name(dst);
    if !target_is_wasm32 {
        match bits {
            16 => {
                let t = next_tmp("bs16t");
                let b = next_tmp("bs16b");
                let _ = writeln!(body_out, "    {} = trunc.i16 {}", t, x);
                let _ = writeln!(body_out, "    {} = intrin.bswap.i16 {}", b, t);
                let _ = writeln!(body_out, "    {} = zext.i64 {}", dreg, b);
            }
            32 => {
                let t = next_tmp("bs32t");
                let b = next_tmp("bs32b");
                let _ = writeln!(body_out, "    {} = trunc.i32 {}", t, x);
                let _ = writeln!(body_out, "    {} = intrin.bswap.i32 {}", b, t);
                let _ = writeln!(body_out, "    {} = zext.i64 {}", dreg, b);
            }
            _ => {
                let _ = writeln!(body_out, "    {} = intrin.bswap.i64 {}", dreg, x);
            }
        }
    } else {
        let c8 = next_tmp("bs8");
        let _ = writeln!(body_out, "    {} = const.i64 8", c8);
        match bits {
            16 => {
                let mff = next_tmp("bsff");
                let lo = next_tmp("bslo");
                let sh = next_tmp("bssh");
                let hi = next_tmp("bshi");
                let hm = next_tmp("bshm");
                let _ = writeln!(body_out, "    {} = const.i64 255", mff);
                let _ = writeln!(body_out, "    {} = and.i64 {}, {}", lo, x, mff);
                let _ = writeln!(body_out, "    {} = shl.i64 {}, {}", sh, lo, c8);
                let _ = writeln!(body_out, "    {} = lshr.i64 {}, {}", hi, x, c8);
                let _ = writeln!(body_out, "    {} = and.i64 {}, {}", hm, hi, mff);
                let _ = writeln!(body_out, "    {} = or.i64 {}, {}", dreg, sh, hm);
            }
            32 => {
                let c16 = next_tmp("bs16");
                let m32 = next_tmp("bsm32");
                let m1 = next_tmp("bsm1");
                let m2 = next_tmp("bsm2");
                let x32 = next_tmp("bsx32");
                let a1 = next_tmp("bsa1");
                let s1 = next_tmp("bss1");
                let r1 = next_tmp("bsr1");
                let b1 = next_tmp("bsb1");
                let t1 = next_tmp("bst1");
                let a2 = next_tmp("bsa2");
                let s2 = next_tmp("bss2");
                let r2 = next_tmp("bsr2");
                let b2 = next_tmp("bsb2");
                let _ = writeln!(body_out, "    {} = const.i64 16", c16);
                let _ = writeln!(body_out, "    {} = const.i64 4294967295", m32);
                let _ = writeln!(body_out, "    {} = const.i64 16711935", m1);
                let _ = writeln!(body_out, "    {} = const.i64 65535", m2);
                let _ = writeln!(body_out, "    {} = and.i64 {}, {}", x32, x, m32);
                let _ = writeln!(body_out, "    {} = and.i64 {}, {}", a1, x32, m1);
                let _ = writeln!(body_out, "    {} = shl.i64 {}, {}", s1, a1, c8);
                let _ = writeln!(body_out, "    {} = lshr.i64 {}, {}", r1, x32, c8);
                let _ = writeln!(body_out, "    {} = and.i64 {}, {}", b1, r1, m1);
                let _ = writeln!(body_out, "    {} = or.i64 {}, {}", t1, s1, b1);
                let _ = writeln!(body_out, "    {} = and.i64 {}, {}", a2, t1, m2);
                let _ = writeln!(body_out, "    {} = shl.i64 {}, {}", s2, a2, c16);
                let _ = writeln!(body_out, "    {} = lshr.i64 {}, {}", r2, t1, c16);
                let _ = writeln!(body_out, "    {} = and.i64 {}, {}", b2, r2, m2);
                let _ = writeln!(body_out, "    {} = or.i64 {}, {}", dreg, s2, b2);
            }
            _ => {
                let c16 = next_tmp("bs16");
                let c32 = next_tmp("bs32");
                let m1 = next_tmp("bsm1");
                let m2 = next_tmp("bsm2");
                let a1 = next_tmp("bsa1");
                let s1 = next_tmp("bss1");
                let r1 = next_tmp("bsr1");
                let b1 = next_tmp("bsb1");
                let t1 = next_tmp("bst1");
                let a2 = next_tmp("bsa2");
                let s2 = next_tmp("bss2");
                let r2 = next_tmp("bsr2");
                let b2 = next_tmp("bsb2");
                let t2 = next_tmp("bst2");
                let s3 = next_tmp("bss3");
                let r3 = next_tmp("bsr3");
                let _ = writeln!(body_out, "    {} = const.i64 16", c16);
                let _ = writeln!(body_out, "    {} = const.i64 32", c32);
                let _ = writeln!(body_out, "    {} = const.i64 71777214294589695", m1);
                let _ = writeln!(body_out, "    {} = const.i64 281470681808895", m2);
                let _ = writeln!(body_out, "    {} = and.i64 {}, {}", a1, x, m1);
                let _ = writeln!(body_out, "    {} = shl.i64 {}, {}", s1, a1, c8);
                let _ = writeln!(body_out, "    {} = lshr.i64 {}, {}", r1, x, c8);
                let _ = writeln!(body_out, "    {} = and.i64 {}, {}", b1, r1, m1);
                let _ = writeln!(body_out, "    {} = or.i64 {}, {}", t1, s1, b1);
                let _ = writeln!(body_out, "    {} = and.i64 {}, {}", a2, t1, m2);
                let _ = writeln!(body_out, "    {} = shl.i64 {}, {}", s2, a2, c16);
                let _ = writeln!(body_out, "    {} = lshr.i64 {}, {}", r2, t1, c16);
                let _ = writeln!(body_out, "    {} = and.i64 {}, {}", b2, r2, m2);
                let _ = writeln!(body_out, "    {} = or.i64 {}, {}", t2, s2, b2);
                let _ = writeln!(body_out, "    {} = shl.i64 {}, {}", s3, t2, c32);
                let _ = writeln!(body_out, "    {} = lshr.i64 {}, {}", r3, t2, c32);
                let _ = writeln!(body_out, "    {} = or.i64 {}, {}", dreg, s3, r3);
            }
        }
    }
    emitted_tys.insert(dst, KirScalar::I64);
}

/// Canonical KIR data symbol and 2-instruction address accessor symbol for a `@static_global` /
/// `@thread_local` variable (`DEF-81`).
pub(crate) fn static_global_sym_and_accessor(name: &str) -> (String, String) {
    let sym = format!("taut_static_{}", sanitize_kir_ident(name));
    let acc = format!("__kova_static_addr_{}", sym);
    (sym, acc)
}

fn mem_order_kir_name(code: Option<i64>) -> &'static str {
    match code {
        Some(0) => "relaxed",
        Some(1) => "acquire",
        Some(2) => "release",
        Some(3) => "acq_rel",
        _ => "seq_cst",
    }
}

/// Lowers `__mir_static_{load,store,addr}::<name>` and raw pointer atomic primitives
/// (`atomic_{load,store,fetch_add,fetch_sub,xchg,cas,cas_val}_raw`) directly to KIR (`DEF-81`).
pub(crate) fn try_emit_static_or_raw_atomic_call(
    ctx: &mut super::calls::CallEmitCtx<'_>,
    inst: &MirInst,
) -> Result<bool, String> {
    let MirInst::Call { dst, callee, args, .. } = inst else {
        return Ok(false);
    };
    if let Some(gname) = taut_mir::parse_static_load_callee(callee) {
        let sg = ctx
            .static_globals
            .get(gname)
            .ok_or_else(|| format!("Kova backend: unknown `@static_global` `{}`", gname))?;
        ctx.used_statics.insert(gname.to_string());
        let (_, acc) = static_global_sym_and_accessor(gname);
        let ptr_r = (ctx.next_tmp)("sgp");
        let _ = writeln!(ctx.body_out, "    {} = call.readonly.ptr<as0> @{}()", ptr_r, acc);
        let raw_r = (ctx.next_tmp)("sgv");
        let _ = writeln!(ctx.body_out, "    {} = load.i64 {}, align 8", raw_r, ptr_r);
        let dreg = reg_name(*dst);
        match sg.ty {
            MirType::Float | MirType::Float32 => {
                let _ = writeln!(ctx.body_out, "    {} = bitcast.f64 {}", dreg, raw_r);
                ctx.emitted_tys.insert(*dst, KirScalar::F64);
            }
            MirType::Bool => {
                let z = (ctx.next_tmp)("sgz");
                let _ = writeln!(ctx.body_out, "    {} = const.i64 0", z);
                let _ = writeln!(ctx.body_out, "    {} = icmp.ne.i1 {}, {}", dreg, raw_r, z);
                ctx.emitted_tys.insert(*dst, KirScalar::I1);
            }
            _ => {
                if let Some((bits @ (8 | 16 | 32), signed)) = sg.ty.int_spec() {
                    let tr = (ctx.next_tmp)("sgtr");
                    let ext = if signed { "sext" } else { "zext" };
                    let _ = writeln!(ctx.body_out, "    {} = trunc.i{} {}", tr, bits, raw_r);
                    let _ = writeln!(ctx.body_out, "    {} = {}.i64 {}", dreg, ext, tr);
                } else {
                    let _ = writeln!(ctx.body_out, "    {} = freeze.i64 {}", dreg, raw_r);
                }
                ctx.emitted_tys.insert(*dst, KirScalar::I64);
            }
        }
        return Ok(true);
    }
    if let Some(gname) = taut_mir::parse_static_store_callee(callee)
        && args.len() == 1
    {
        if !ctx.static_globals.contains_key(gname) {
            return Err(format!("Kova backend: unknown `@static_global` `{}`", gname));
        }
        ctx.used_statics.insert(gname.to_string());
        let (_, acc) = static_global_sym_and_accessor(gname);
        let ptr_r = (ctx.next_tmp)("sgp");
        let _ = writeln!(ctx.body_out, "    {} = call.readonly.ptr<as0> @{}()", ptr_r, acc);
        let vt = ctx.emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64);
        let v_i64 = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, reg_name(args[0]), vt, KirScalar::I64);
        let _ = writeln!(ctx.body_out, "    store {}, {}, align 8", ptr_r, v_i64);
        let _ = writeln!(ctx.body_out, "    {} = const.i64 0", reg_name(*dst));
        ctx.emitted_tys.insert(*dst, KirScalar::I64);
        return Ok(true);
    }
    if let Some(gname) = taut_mir::parse_static_addr_callee(callee) {
        if !ctx.static_globals.contains_key(gname) {
            return Err(format!("Kova backend: unknown `@static_global` `{}`", gname));
        }
        ctx.used_statics.insert(gname.to_string());
        let (_, acc) = static_global_sym_and_accessor(gname);
        let ptr_r = (ctx.next_tmp)("sgp");
        let _ = writeln!(ctx.body_out, "    {} = call.readonly.ptr<as0> @{}()", ptr_r, acc);
        let addr_i64 = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, ptr_r, KirScalar::Ptr, KirScalar::I64);
        let _ = writeln!(ctx.body_out, "    {} = freeze.i64 {}", reg_name(*dst), addr_i64);
        ctx.emitted_tys.insert(*dst, KirScalar::I64);
        return Ok(true);
    }
    match (callee.as_str(), args.len()) {
        ("atomic_load_raw", 2) => {
            let pt = ctx.emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64);
            let p = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, reg_name(args[0]), pt, KirScalar::Ptr);
            let ord = mem_order_kir_name(ctx.val_const_ints.get(&args[1]).copied());
            let _ = writeln!(ctx.body_out, "    {} = atomic_load.{}.i64 {}", reg_name(*dst), ord, p);
            ctx.emitted_tys.insert(*dst, KirScalar::I64);
            return Ok(true);
        }
        ("atomic_store_raw", 3) => {
            let pt = ctx.emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64);
            let vt = ctx.emitted_tys.get(&args[1]).copied().unwrap_or(KirScalar::I64);
            let p = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, reg_name(args[0]), pt, KirScalar::Ptr);
            let v = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, reg_name(args[1]), vt, KirScalar::I64);
            let ord = mem_order_kir_name(ctx.val_const_ints.get(&args[2]).copied());
            let _ = writeln!(ctx.body_out, "    atomic_store.{}.i64 {}, {}", ord, p, v);
            let _ = writeln!(ctx.body_out, "    {} = const.i64 0", reg_name(*dst));
            ctx.emitted_tys.insert(*dst, KirScalar::I64);
            return Ok(true);
        }
        ("atomic_fetch_add_raw" | "atomic_fetch_sub_raw", 3) => {
            let pt = ctx.emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64);
            let dt = ctx.emitted_tys.get(&args[1]).copied().unwrap_or(KirScalar::I64);
            let p = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, reg_name(args[0]), pt, KirScalar::Ptr);
            let mut d = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, reg_name(args[1]), dt, KirScalar::I64);
            if callee == "atomic_fetch_sub_raw" {
                let neg = (ctx.next_tmp)("asub");
                let _ = writeln!(ctx.body_out, "    {} = neg.i64 {}", neg, d);
                d = neg;
            }
            let ord = mem_order_kir_name(ctx.val_const_ints.get(&args[2]).copied());
            let _ = writeln!(ctx.body_out, "    {} = atomic_add.{}.i64 {}, {}", reg_name(*dst), ord, p, d);
            ctx.emitted_tys.insert(*dst, KirScalar::I64);
            return Ok(true);
        }
        ("atomic_cas_raw" | "atomic_cas_val_raw", 5) => {
            let pt = ctx.emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64);
            let et = ctx.emitted_tys.get(&args[1]).copied().unwrap_or(KirScalar::I64);
            let dt = ctx.emitted_tys.get(&args[2]).copied().unwrap_or(KirScalar::I64);
            let p = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, reg_name(args[0]), pt, KirScalar::Ptr);
            let e = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, reg_name(args[1]), et, KirScalar::I64);
            let d = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, reg_name(args[2]), dt, KirScalar::I64);
            let ord = mem_order_kir_name(ctx.val_const_ints.get(&args[3]).copied());
            if callee == "atomic_cas_val_raw" {
                let _ = writeln!(ctx.body_out, "    {} = atomic_cas.{}.i64 {}, {}, {}", reg_name(*dst), ord, p, e, d);
                ctx.emitted_tys.insert(*dst, KirScalar::I64);
            } else {
                let prev = (ctx.next_tmp)("casprev");
                let _ = writeln!(ctx.body_out, "    {} = atomic_cas.{}.i64 {}, {}, {}", prev, ord, p, e, d);
                let _ = writeln!(ctx.body_out, "    {} = icmp.eq.i1 {}, {}", reg_name(*dst), prev, e);
                ctx.emitted_tys.insert(*dst, KirScalar::I1);
            }
            return Ok(true);
        }
        ("atomic_xchg_raw", 3) => {
            let pt = ctx.emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64);
            let vt = ctx.emitted_tys.get(&args[1]).copied().unwrap_or(KirScalar::I64);
            let p = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, reg_name(args[0]), pt, KirScalar::Ptr);
            let v = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, reg_name(args[1]), vt, KirScalar::I64);
            let ord = mem_order_kir_name(ctx.val_const_ints.get(&args[2]).copied());
            let sid = *ctx.split_counter;
            *ctx.split_counter += 1;
            let init = (ctx.next_tmp)("xinit");
            let cur = (ctx.next_tmp)("xcur");
            let prev = (ctx.next_tmp)("xprev");
            let ok = (ctx.next_tmp)("xok");
            let lp = format!("axchg_lp_{}", sid);
            let dn = format!("axchg_dn_{}", sid);
            let _ = writeln!(ctx.body_out, "    {} = atomic_load.relaxed.i64 {}", init, p);
            let _ = writeln!(ctx.body_out, "    jmp {}({})", lp, init);
            let _ = writeln!(ctx.body_out, "  {}(i64 {}):", lp, cur);
            let _ = writeln!(ctx.body_out, "    {} = atomic_cas.{}.i64 {}, {}, {}", prev, ord, p, cur, v);
            let _ = writeln!(ctx.body_out, "    {} = icmp.eq.i1 {}, {}", ok, prev, cur);
            let _ = writeln!(ctx.body_out, "    br {}, {}({}), {}({})", ok, dn, prev, lp, prev);
            let _ = writeln!(ctx.body_out, "  {}(i64 {}):", dn, reg_name(*dst));
            ctx.emitted_tys.insert(*dst, KirScalar::I64);
            return Ok(true);
        }
        _ => {}
    }
    Ok(false)
}

/// Emits KIR storage declarations (`data.mut`/`bss`/`tls`, plus `c"..."` rodata relocs) and
/// 2-instruction `@__kova_static_addr_<sym>()` accessor functions for referenced `@static_global` /
/// `@thread_local` variables (`DEF-81`).
pub(crate) fn emit_static_global_decls_and_accessors(
    static_globals: &BTreeMap<String, taut_mir::MirStaticGlobal>,
    used_statics: &BTreeSet<String>,
    header_decls: &mut Vec<String>,
    body_out: &mut String,
) {
    for (gname, sg) in static_globals {
        if !used_statics.contains(gname) && !sg.is_used {
            continue;
        }
        let (sym, acc) = static_global_sym_and_accessor(gname);
        let sec_clause = sg
            .link_section
            .as_deref()
            .map(|s| format!(" section \"{}\"", s.replace('\\', "\\\\").replace('"', "\\\"")))
            .unwrap_or_default();
        if let Some(cbytes) = &sg.cstr_bytes {
            let csym = format!("__kova_static_cstr_{}", sym);
            let mut nul_terminated = cbytes.clone();
            if !nul_terminated.ends_with(&[0]) {
                nul_terminated.push(0);
            }
            header_decls.push(format!(
                "data @{} = \"{}\", align 1",
                csym,
                escape_kir_bytes(&nul_terminated)
            ));
            let kw = if sg.is_thread_local {
                if sg.is_used { "tls.used" } else { "tls" }
            } else if sg.is_used {
                "data.mut.used"
            } else {
                "data.mut"
            };
            header_decls.push(format!(
                "{}{} @{} = \"{}\", align 8, reloc 0 @{}",
                kw,
                sec_clause,
                sym,
                escape_kir_bytes(&0u64.to_le_bytes()),
                csym
            ));
        } else if sg.is_thread_local {
            let kw = if sg.is_used { "tls.used" } else { "tls" };
            header_decls.push(format!(
                "{}{} @{} = \"{}\", align 8",
                kw,
                sec_clause,
                sym,
                escape_kir_bytes(&sg.init_bits.to_le_bytes())
            ));
        } else if sg.init_bits == 0 && sg.link_section.is_none() {
            let kw = if sg.is_used { "bss.used" } else { "bss" };
            header_decls.push(format!("{} @{} = 8, align 8", kw, sym));
        } else {
            let kw = if sg.is_used { "data.mut.used" } else { "data.mut" };
            header_decls.push(format!(
                "{}{} @{} = \"{}\", align 8",
                kw,
                sec_clause,
                sym,
                escape_kir_bytes(&sg.init_bits.to_le_bytes())
            ));
        }
        let _ = writeln!(
            body_out,
            "\nfn @{}() -> (ptr<as0>) cc(c) {{\n  entry:\n    %p = sym_addr.ptr<as0> @{}\n    ret %p\n}}",
            acc, sym
        );
    }
}

#[cfg(test)]
mod def80_tests {
    use crate::{KirEmitOptions, emit_kir_from_mir, encode_kir_text_to_kbc};
    use taut_mir::{MirProofHints, lower_program_to_ssa_mir};

    #[test]
    fn def80_checked_u64_and_narrow_arith_emits_unsigned_traps_not_signed_ovf() {
        let src = r#"
pub fn u64_sub(a UInt64, b UInt64) UInt64 { a - b }
pub fn u64_add(a UInt64, b UInt64) UInt64 { a + b }
pub fn u64_mul(a UInt64, b UInt64) UInt64 { a * b }
pub fn u8_add(a UInt8, b UInt8) UInt8 { a + b }
pub fn i8_sub(a Int8, b Int8) Int8 { a - b }
pub fn main() Int { 0 }
"#;
        let prog = taut_syntax::parse(src).expect("parse");
        let mir = lower_program_to_ssa_mir(&prog, &MirProofHints::default());
        let kir = emit_kir_from_mir(
            &mir,
            &KirEmitOptions {
                module_name: "def80_u64".into(),
                checked_overflow: true,
                rename_main_for_c_entry: true,
                ..Default::default()
            },
        )
        .expect("emit KIR for DEF-80");

        assert!(
            !kir.kir_text.contains("add.ovf.i64")
                && !kir.kir_text.contains("sub.ovf.i64")
                && !kir.kir_text.contains("mul.ovf.i64"),
            "unsigned & narrow checked arithmetic MUST NOT emit signed 64-bit *.ovf.i64:\n{}",
            kir.kir_text
        );
        assert!(
            kir.kir_text.contains("icmp.ult.i1"),
            "expected unsigned carry/borrow `icmp.ult.i1` guard in KIR:\n{}",
            kir.kir_text
        );
        assert!(
            kir.kir_text.contains("intrin.umulh.i64"),
            "expected unsigned 64-bit mul high-half `intrin.umulh.i64` guard in KIR:\n{}",
            kir.kir_text
        );
        assert!(
            kir.kir_text.contains("trap 1"),
            "expected explicit `trap 1` overflow guard in KIR:\n{}",
            kir.kir_text
        );
        let kbc = encode_kir_text_to_kbc(&kir.kir_text).expect("DEF-80 KIR must encode to .kbc");
        assert!(!kbc.is_empty());
    }

    #[test]
    fn proved_nonzero_div_decouples_div0_and_min_m1_guards_in_kir_and_val_type_names() {
        let src = r#"
record Boxed {
    val Int
}
pub fn safe_div(x Int, d Int where self > 0) Int { x / d }
pub fn safe_udiv(x UInt64, d UInt64 where self != 0u64) UInt64 { x / d }
pub fn nz_div_maybe_neg1(x Int, d Int where self != 0) Int { x / d }
pub fn make_box(v Int) Boxed { Boxed { val = v } }
pub fn main() Int { 0 }
"#;
        let prog = taut_syntax::parse(src).expect("parse");
        let rep = taut_verify::check_program(&prog);
        assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);
        assert!(
            rep.mir.proved_nonzero_divs.len() >= 3,
            "expected all 3 divisions in proved_nonzero_divs, got {:?}",
            rep.mir.proved_nonzero_divs
        );

        // 1. Verified lowering: `safe_div` & `safe_udiv` emit 0 guards; `nz_div_maybe_neg1`
        //    elides `%divis0` while keeping `%divmin`/`%divm1`/`trap 1` for `i64::MIN / -1`.
        let mir_verified = lower_program_to_ssa_mir(&prog, &rep.mir.to_mir_hints());
        let make_box_fn = mir_verified
            .functions
            .iter()
            .find(|f| f.name == "make_box")
            .expect("make_box MIR");
        assert!(
            make_box_fn.val_type_names.values().any(|t| t == "Boxed"),
            "expected MirFunction.val_type_names to record nominal `Boxed`, got {:?}",
            make_box_fn.val_type_names
        );

        let kir_v = emit_kir_from_mir(
            &mir_verified,
            &KirEmitOptions {
                module_name: "proved_nz_verified".into(),
                checked_overflow: true,
                rename_main_for_c_entry: true,
                ..Default::default()
            },
        )
        .expect("emit verified KIR");

        let fn_body = |kir: &str, name: &str| -> String {
            let marker = format!("@{name}(");
            let start = kir
                .find(&marker)
                .unwrap_or_else(|| panic!("missing fn `{name}` in KIR:\n{kir}"));
            let tail = &kir[start..];
            let end = tail.find("\n}\n").map(|i| i + 3).unwrap_or(tail.len());
            tail[..end].to_string()
        };

        let body_safe_div = fn_body(&kir_v.kir_text, "taut_fn_safe_div");
        assert!(
            body_safe_div.contains("sdiv.i64")
                && !body_safe_div.contains("divis0")
                && !body_safe_div.contains("divmin")
                && !body_safe_div.contains("trap 1"),
            "safe_div (d > 0) must emit 0 div-by-zero and 0 MIN/-1 guards:\n{}",
            body_safe_div
        );

        let body_safe_udiv = fn_body(&kir_v.kir_text, "taut_fn_safe_udiv");
        assert!(
            body_safe_udiv.contains("udiv.i64")
                && !body_safe_udiv.contains("udivis0")
                && !body_safe_udiv.contains("trap 1"),
            "safe_udiv (d != 0u64) must emit 0 div-by-zero guards:\n{}",
            body_safe_udiv
        );

        let body_nz_div = fn_body(&kir_v.kir_text, "taut_fn_nz_div_maybe_neg1");
        assert!(
            body_nz_div.contains("sdiv.i64")
                && !body_nz_div.contains("divis0")
                && body_nz_div.contains("divmin")
                && body_nz_div.contains("divm1")
                && body_nz_div.contains("trap 1"),
            "nz_div_maybe_neg1 (d != 0) must elide div-zero check while KEEPING MIN/-1 trap guard:\n{}",
            body_nz_div
        );

        // 2. Fail-closed unproved lowering (`proved_nonzero_divs` empty EVEN WITH `proved_no_overflow` set):
        //    both `safe_div` and `safe_udiv` MUST emit explicit divisor==0 trap guards!
        let mut hints_no_nz = rep.mir.to_mir_hints();
        hints_no_nz.proved_nonzero_divs = taut_syntax::ProofSet::new();
        let mir_unproved = lower_program_to_ssa_mir(&prog, &hints_no_nz);
        let kir_u = emit_kir_from_mir(
            &mir_unproved,
            &KirEmitOptions {
                module_name: "proved_nz_unproved".into(),
                checked_overflow: true,
                rename_main_for_c_entry: true,
                ..Default::default()
            },
        )
        .expect("emit unproved KIR");

        let u_safe_div = fn_body(&kir_u.kir_text, "taut_fn_safe_div");
        assert!(
            u_safe_div.contains("divis0") && u_safe_div.contains("trap 1"),
            "unproved signed div must fail closed and emit div-by-zero guard:\n{}",
            u_safe_div
        );
        let u_safe_udiv = fn_body(&kir_u.kir_text, "taut_fn_safe_udiv");
        assert!(
            u_safe_udiv.contains("udivis0") && u_safe_udiv.contains("trap 1"),
            "unproved UInt64 div must fail closed and emit div-by-zero guard even when proved_no_overflow is set:\n{}",
            u_safe_udiv
        );

        assert!(!encode_kir_text_to_kbc(&kir_v.kir_text).expect("encode verified KIR").is_empty());
        assert!(!encode_kir_text_to_kbc(&kir_u.kir_text).expect("encode unproved KIR").is_empty());
    }
}
