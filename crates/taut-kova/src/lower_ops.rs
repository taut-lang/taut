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
                    let use_nsw = !ctx.opts.checked_overflow || ctx.f.proved_no_overflow_vals.contains(dst);
                    if use_nsw {
                        *ctx.nsw_ops += 1;
                        let _ = writeln!(ctx.body_out, "    {} = neg.nsw.i64 {}", reg_name(*dst), oreg);
                    } else {
                        *ctx.ovf_ops += 1;
                        let _ = writeln!(ctx.body_out, "    {} = neg.ovf.i64 {}", reg_name(*dst), oreg);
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
                    let flag = if use_nsw {
                        *ctx.nsw_ops += 1;
                        "nsw"
                    } else {
                        *ctx.ovf_ops += 1;
                        "ovf"
                    };
                    let lc = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, lreg, lt_em, KirScalar::I64);
                    let rc = coerce_reg(ctx.body_out, ctx.next_tmp, ctx.used_bcast, rreg, rt_em, KirScalar::I64);
                    let _ = writeln!(ctx.body_out, "    {} = {}.{}.i64 {}, {}", dreg, mnem, flag, lc, rc);
                    ctx.emitted_tys.insert(*dst, KirScalar::I64);
                }
                "Div" | "UDiv" | "Mod" | "UMod" | "Shl" | "Shr" | "UShr" => {
                    let mnem = match op.as_str() {
                        "Div" => "sdiv",
                        "UDiv" => "udiv",
                        "Mod" => "srem",
                        "UMod" => "urem",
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
                    match (op.as_str(), narrow) {
                        ("Shl", Some((bits @ (8 | 16 | 32), signed))) => {
                            let raw = (ctx.next_tmp)("shn");
                            let tr = (ctx.next_tmp)("tr");
                            let ext = if signed { "sext" } else { "zext" };
                            let _ = writeln!(ctx.body_out, "    {} = shl.i64 {}, {}", raw, lc, rc);
                            let _ = writeln!(ctx.body_out, "    {} = trunc.i{} {}", tr, bits, raw);
                            let _ = writeln!(ctx.body_out, "    {} = {}.i64 {}", dreg, ext, tr);
                        }
                        ("UShr", Some((bits @ (8 | 16 | 32), _))) => {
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
