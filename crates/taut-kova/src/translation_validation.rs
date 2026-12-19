//! MIR <-> Kova KIR `QF_BV` / `QF_FPBV` Translation Validation (`taut build --backend kova --validate-lowering`).
//!
//! Independently verifies that the emitted Kova KIR v0.1 text for every scalar/control-flow Taut
//! function is bit-for-bit semantically equivalent (`(_ BitVec 64)` + IEEE-754 `Float64`) to its
//! formal `taut-mir` operational semantics across all `2^(64 * k)` inputs!
//!
//! Catches real lowering bug classes fail-closed with concrete Z3 counterexamples:
//! - Signed `ashr` vs unsigned `lshr` on `UInt64`
//! - Signed `icmp.slt`/`sle`/`sgt`/`sge` vs unsigned `icmp.ult`/`ule`/`ugt`/`uge` on `UInt64`
//! - Ordered `fcmp.one` vs IEEE-754 unordered `!(fcmp.oeq)` / `fcmp.une` on `Float !=` (NaN)
//! - Signed `fptosi`/`sitofp` vs unsigned `fptoui`/`uitofp` on `Float <-> UInt64`
//! - Wrong narrow cast sign/zero extension (`Int8..UInt32`) or corrupted arithmetic inside branches/loops

use std::collections::{BTreeMap, BTreeSet};
use taut_mir::{BasicBlock, MirFunction, MirInst, MirProgram, MirTerminator, MirType, MirVal};

pub use super::tv_trap::KirTvOptions;
pub(crate) use super::tv_trap::{BvExpr, canonical_param_bv};
use super::tv_trap::{
    SymOutcome, bv_bool, bv_or, encode_mir_fp_binop, encode_mir_pure_int_binop, mir_arith_trap,
    mir_div_trap, mir_neg_checked, mir_rot_op, mir_saturating_op, mir_shift_trap, sadd64_ovf,
    smul64_ovf, sneg64_ovf, ssub64_ovf,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum KirTvStatus {
    ProvedEquivalent,
    Mismatch { counterexample: String },
    Unknown { reason: String },
    SkippedUnsupported { reason: String },
}

#[derive(Debug, Clone)]
pub struct KirTvFnResult {
    pub fn_name: String,
    pub kir_symbol: String,
    pub status: KirTvStatus,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct KirTvSkipBreakdown {
    /// MIR functions pruned before KIR emission (not present in the emitted KIR module).
    pub not_emitted: usize,
    /// Recognized KIR functions whose signature uses non-scalar or `inout` parameters outside QF_BV.
    pub non_scalar_sig: usize,
    /// Recognized scalar KIR functions whose body contains unsupported instructions/loops/calls.
    pub unsupported_ir: usize,
}

#[derive(Debug, Clone)]
pub struct KirTranslationValidationReport {
    pub ok: bool,
    /// Number of MIR functions matched to a parsed KIR function definition.
    pub recognized: usize,
    pub proved: usize,
    pub skipped: usize,
    pub failed: usize,
    pub unknown: usize,
    pub skip_breakdown: KirTvSkipBreakdown,
    pub functions: Vec<KirTvFnResult>,
}

// =================================================================================================
// 2. Symbolic MIR Evaluator (Acyclic + Bounded Loops + Cutpoint Segments)
// =================================================================================================

pub(crate) const MAX_STEPS: usize = 96;
const MAX_CALL_DEPTH: usize = 6;

fn is_scalar_tv_mir_ty(t: MirType) -> bool {
    t.is_int_like() || t.is_float_like() || t == MirType::Bool
}

pub(crate) fn eval_mir_inst(
    f: &MirFunction,
    inst: &MirInst,
    locals: &mut BTreeMap<String, BvExpr>,
    vals: &mut BTreeMap<MirVal, BvExpr>,
    trap: &mut BvExpr,
    mir_fns: &BTreeMap<String, &MirFunction>,
    opts: &KirTvOptions,
    call_depth: usize,
) -> Result<(), String> {
    match inst {
        MirInst::ConstInt { dst, val } => {
            vals.insert(*dst, BvExpr::Const(*val));
        }
        MirInst::ConstFloat { dst, val } => {
            vals.insert(*dst, BvExpr::Const(val.to_bits() as i64));
        }
        MirInst::ConstBool { dst, val } => {
            vals.insert(*dst, BvExpr::Const(if *val { 1 } else { 0 }));
        }
        MirInst::ConstUnit { dst } => {
            vals.insert(*dst, BvExpr::Const(0));
        }
        MirInst::LoadLocal { dst, name, .. } => {
            let v = locals
                .get(name)
                .cloned()
                .ok_or_else(|| format!("undefined MIR local `{}`", name))?;
            vals.insert(*dst, v);
        }
        MirInst::StoreLocal { name, val } => {
            let v = vals
                .get(val)
                .cloned()
                .ok_or_else(|| format!("undefined MIR val {:?}", val))?;
            locals.insert(name.clone(), v.simplify());
        }
        MirInst::UnaryOp { dst, op, operand, ty } => {
            let v = vals
                .get(operand)
                .cloned()
                .ok_or_else(|| format!("missing unary operand {:?}", operand))?;
            let is_fp = ty.is_float_like()
                || f.val_types.get(operand).copied().is_some_and(MirType::is_float_like);
            let res = match op.as_str() {
                "Neg" if is_fp => BvExpr::FpNeg(Box::new(v)),
                "Neg" => {
                    let width = ty
                        .int_spec()
                        .or_else(|| f.val_types.get(dst).and_then(|t| t.int_spec()))
                        .or_else(|| f.val_int_widths.get(dst).copied());
                    let use_nsw = !opts.checked_overflow || f.proved_no_overflow_vals.contains(dst);
                    if use_nsw {
                        BvExpr::Neg(Box::new(v))
                    } else {
                        let (neg_val, neg_ov) = mir_neg_checked(&v, width);
                        *trap = bv_or(std::mem::replace(trap, BvExpr::Const(0)), neg_ov);
                        neg_val
                    }
                }
                "BitNot" => {
                    let raw = BvExpr::BitNot(Box::new(v));
                    let narrow = ty
                        .int_spec()
                        .or_else(|| f.val_types.get(dst).and_then(|t| t.int_spec()))
                        .or_else(|| f.val_int_widths.get(dst).copied());
                    if let Some((bits @ (8 | 16 | 32), signed)) = narrow {
                        BvExpr::CastInt {
                            expr: Box::new(raw),
                            bits,
                            signed,
                        }
                    } else {
                        raw
                    }
                }
                "Not" => BvExpr::BoolNot(Box::new(v)),
                other => return Err(format!("unsupported MIR unary `{}`", other)),
            };
            vals.insert(*dst, res.simplify());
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
            let l = vals
                .get(lhs)
                .cloned()
                .ok_or_else(|| format!("missing lhs {:?}", lhs))?;
            let r = vals
                .get(rhs)
                .cloned()
                .ok_or_else(|| format!("missing rhs {:?}", rhs))?;
            let is_fp = ty.is_float_like()
                || f.val_types.get(lhs).copied().is_some_and(MirType::is_float_like)
                || f.val_types.get(rhs).copied().is_some_and(MirType::is_float_like);
            let is_f32 = *ty == MirType::Float32
                || (f.val_types.get(lhs) == Some(&MirType::Float32)
                    && f.val_types.get(rhs) != Some(&MirType::Float))
                || (f.val_types.get(rhs) == Some(&MirType::Float32)
                    && f.val_types.get(lhs) != Some(&MirType::Float));
            let narrow = ty
                .int_spec()
                .or_else(|| f.val_types.get(dst).and_then(|t| t.int_spec()))
                .or_else(|| f.val_int_widths.get(dst).copied());
            let res = if is_fp {
                encode_mir_fp_binop(op.as_str(), l, r, is_f32)?
            } else if let Some(pure_res) = encode_mir_pure_int_binop(op.as_str(), l.clone(), r.clone()) {
                pure_res
            } else {
                match op.as_str() {
                    "Add" | "+" | "Sub" | "-" | "Mul" | "*" => {
                        let smt_op = match op.as_str() {
                            "Add" | "+" => "bvadd",
                            "Sub" | "-" => "bvsub",
                            _ => "bvmul",
                        };
                        let raw = BvExpr::Bin(smt_op, Box::new(l.clone()), Box::new(r.clone())).simplify();
                        let use_nsw = !opts.checked_overflow || *proved_no_overflow;
                        if !use_nsw {
                            let ov = mir_arith_trap(op.as_str(), &l, &r, &raw, narrow);
                            *trap = bv_or(std::mem::replace(trap, BvExpr::Const(0)), ov);
                            raw
                        } else if !*proved_no_overflow {
                            if let Some((bits @ (8 | 16 | 32), signed)) = narrow {
                                BvExpr::CastInt {
                                    expr: Box::new(raw),
                                    bits,
                                    signed,
                                }
                            } else {
                                raw
                            }
                        } else {
                            raw
                        }
                    }
                    "Div" | "/" | "Mod" | "%" => {
                        let is_unsigned = narrow.is_some_and(|(_, signed)| !signed);
                        let need_div0 = opts.checked_overflow && !*proved_nonzero_div;
                        let need_min_m1 =
                            opts.checked_overflow && !*proved_no_overflow && !is_unsigned;
                        if need_div0 || need_min_m1 {
                            let ov = mir_div_trap(&l, &r, is_unsigned, narrow, need_div0, need_min_m1);
                            *trap = bv_or(std::mem::replace(trap, BvExpr::Const(0)), ov);
                        }
                        let smt_op = if matches!(op.as_str(), "Mod" | "%") {
                            "bvsrem"
                        } else {
                            "bvsdiv"
                        };
                        BvExpr::Bin(smt_op, Box::new(l), Box::new(r))
                    }
                    "UDiv" | "UMod" => {
                        if opts.checked_overflow && !*proved_nonzero_div {
                            let ov = mir_div_trap(&l, &r, true, narrow, true, false);
                            *trap = bv_or(std::mem::replace(trap, BvExpr::Const(0)), ov);
                        }
                        let smt_op = if op == "UMod" { "bvurem" } else { "bvudiv" };
                        BvExpr::Bin(smt_op, Box::new(l), Box::new(r))
                    }
                    "Shl" | "<<" => {
                        if !*proved_no_overflow && !f.proved_no_overflow_vals.contains(dst) {
                            let ov = mir_shift_trap(&r, narrow);
                            *trap = bv_or(std::mem::replace(trap, BvExpr::Const(0)), ov);
                        }
                        let raw = BvExpr::Bin("bvshl", Box::new(l), Box::new(r));
                        if let Some((bits @ (8 | 16 | 32), signed)) = narrow {
                            BvExpr::CastInt {
                                expr: Box::new(raw),
                                bits,
                                signed,
                            }
                        } else {
                            raw
                        }
                    }
                    "Shr" | ">>" => {
                        if !*proved_no_overflow && !f.proved_no_overflow_vals.contains(dst) {
                            let ov = mir_shift_trap(&r, narrow);
                            *trap = bv_or(std::mem::replace(trap, BvExpr::Const(0)), ov);
                        }
                        let base = if let Some((bits @ (8 | 16 | 32), signed)) = narrow {
                            BvExpr::CastInt {
                                expr: Box::new(l),
                                bits,
                                signed,
                            }
                        } else {
                            l
                        };
                        BvExpr::Bin("bvashr", Box::new(base), Box::new(r))
                    }
                    "UShr" => {
                        if !*proved_no_overflow && !f.proved_no_overflow_vals.contains(dst) {
                            let ov = mir_shift_trap(&r, narrow);
                            *trap = bv_or(std::mem::replace(trap, BvExpr::Const(0)), ov);
                        }
                        let base = if let Some((bits @ (8 | 16 | 32), _)) = narrow {
                            BvExpr::CastInt {
                                expr: Box::new(l),
                                bits,
                                signed: false,
                            }
                        } else {
                            l
                        };
                        BvExpr::Bin("bvlshr", Box::new(base), Box::new(r))
                    }
                    other => return Err(format!("unsupported MIR binop `{}`", other)),
                }
            };
            vals.insert(*dst, res.simplify());
        }
        MirInst::CastInt { dst, operand, bits, signed } => {
            let v = vals
                .get(operand)
                .cloned()
                .ok_or_else(|| format!("missing cast operand {:?}", operand))?;
            let is_fp = f
                .val_types
                .get(operand)
                .copied()
                .is_some_and(MirType::is_float_like);
            let out = if is_fp {
                if !*signed && *bits == 64 {
                    BvExpr::Fptoui(Box::new(v))
                } else if *bits == 64 {
                    BvExpr::Fptosi(Box::new(v))
                } else {
                    BvExpr::CastInt {
                        expr: Box::new(BvExpr::Fptosi(Box::new(v))),
                        bits: *bits,
                        signed: *signed,
                    }
                }
            } else {
                BvExpr::CastInt {
                    expr: Box::new(v),
                    bits: *bits,
                    signed: *signed,
                }
            };
            vals.insert(*dst, out.simplify());
        }
        MirInst::Call { dst, callee, args, .. } => {
            let get = |i: usize| -> Result<BvExpr, String> {
                args.get(i)
                    .and_then(|v| vals.get(v).cloned())
                    .ok_or_else(|| format!("missing call arg {} for `{}`", i, callee))
            };
            let wrap_narrow = |raw: BvExpr| -> BvExpr {
                let narrow = f
                    .val_types
                    .get(dst)
                    .and_then(|t| t.int_spec())
                    .or_else(|| f.val_int_widths.get(dst).copied());
                if let Some((bits @ (8 | 16 | 32), signed)) = narrow {
                    BvExpr::CastInt {
                        expr: Box::new(raw),
                        bits,
                        signed,
                    }
                } else {
                    raw
                }
            };
            let arg0_fp = args
                .first()
                .and_then(|v| f.val_types.get(v).copied())
                .is_some_and(MirType::is_float_like);
            let res = match callee.as_str() {
                "wrapping_add" => wrap_narrow(BvExpr::Bin("bvadd", Box::new(get(0)?), Box::new(get(1)?))),
                "wrapping_sub" => wrap_narrow(BvExpr::Bin("bvsub", Box::new(get(0)?), Box::new(get(1)?))),
                "wrapping_mul" => wrap_narrow(BvExpr::Bin("bvmul", Box::new(get(0)?), Box::new(get(1)?))),
                "rotl64" | "rotr64" => {
                    mir_rot_op(callee == "rotl64", &get(0)?, &get(1)?, Some((64, false)))
                }
                "saturating_add" | "saturating_sub" | "saturating_mul" => {
                    let width = f
                        .val_types
                        .get(dst)
                        .and_then(|t| t.int_spec())
                        .or_else(|| f.val_int_widths.get(dst).copied())
                        .or_else(|| args.first().and_then(|a| f.val_types.get(a).and_then(|t| t.int_spec())))
                        .or_else(|| args.first().and_then(|a| f.val_int_widths.get(a).copied()));
                    mir_saturating_op(callee.as_str(), &get(0)?, &get(1)?, width)
                }
                "int_to_float" => BvExpr::Sitofp(Box::new(get(0)?)),
                "__mir_to_float" => {
                    if arg0_fp { get(0)? } else { BvExpr::Sitofp(Box::new(get(0)?)) }
                }
                "u64_to_f64" => BvExpr::Uitofp(Box::new(get(0)?)),
                "u64_to_f32" => BvExpr::F32BitsToF64(Box::new(BvExpr::F64ToF32Bits(Box::new(
                    BvExpr::Uitofp(Box::new(get(0)?)),
                )))),
                "float_to_int" => BvExpr::Fptosi(Box::new(get(0)?)),
                "__mir_to_int" => {
                    if arg0_fp { BvExpr::Fptosi(Box::new(get(0)?)) } else { get(0)? }
                }
                "float_to_uint" => BvExpr::Fptoui(Box::new(get(0)?)),
                "f64_to_bits" | "float_bits" | "Float.from_bits" | "f64_from_bits"
                | "f32_to_f64" => get(0)?,
                "f32_to_bits" => BvExpr::F64ToF32Bits(Box::new(get(0)?)),
                "Float32.from_bits" | "f32_from_bits" => BvExpr::F32BitsToF64(Box::new(get(0)?)),
                "float_to_f32" => BvExpr::F32BitsToF64(Box::new(BvExpr::F64ToF32Bits(Box::new(get(0)?)))),
                "int_to_f32" | "__mir_to_f32" => {
                    let base = if arg0_fp { get(0)? } else { BvExpr::Sitofp(Box::new(get(0)?)) };
                    BvExpr::F32BitsToF64(Box::new(BvExpr::F64ToF32Bits(Box::new(base))))
                }
                other => {
                    if call_depth < MAX_CALL_DEPTH
                        && let Some(&callee_fn) = mir_fns.get(other)
                        && callee_fn.inout_params.is_empty()
                        && callee_fn.params.len() == args.len()
                        && callee_fn.param_types.iter().all(|&t| is_scalar_tv_mir_ty(t))
                        && (is_scalar_tv_mir_ty(callee_fn.ret_mir_ty)
                            || callee_fn.ret_mir_ty == MirType::Unit)
                    {
                        let mut c_locals = BTreeMap::new();
                        for (i, (pname, _)) in callee_fn.params.iter().enumerate() {
                            c_locals.insert(pname.clone(), get(i)?);
                        }
                        let cout = eval_mir_block(
                            callee_fn,
                            0,
                            c_locals,
                            BTreeMap::new(),
                            BvExpr::Const(0),
                            mir_fns,
                            opts,
                            0,
                            call_depth + 1,
                        )?;
                        *trap = bv_or(std::mem::replace(trap, BvExpr::Const(0)), cout.trap);
                        cout.val
                    } else {
                        return Err(format!("external/non-scalar MIR call `{}`", other));
                    }
                }
            };
            vals.insert(*dst, res.simplify());
        }
        MirInst::MethodCall { dst, receiver, method, args, .. } => {
            let rv = vals
                .get(receiver)
                .cloned()
                .ok_or_else(|| format!("missing receiver {:?}", receiver))?;
            let get_a = |i: usize| -> Result<BvExpr, String> {
                args.get(i)
                    .and_then(|v| vals.get(v).cloned())
                    .ok_or_else(|| format!("missing method arg {} for `{}`", i, method))
            };
            let wrap_narrow = |raw: BvExpr| -> BvExpr {
                let narrow = f
                    .val_types
                    .get(dst)
                    .and_then(|t| t.int_spec())
                    .or_else(|| f.val_types.get(receiver).and_then(|t| t.int_spec()))
                    .or_else(|| f.val_int_widths.get(dst).copied());
                if let Some((bits @ (8 | 16 | 32), signed)) = narrow {
                    BvExpr::CastInt {
                        expr: Box::new(raw),
                        bits,
                        signed,
                    }
                } else {
                    raw
                }
            };
            let res = match method.as_str() {
                "wrapping_add" => wrap_narrow(BvExpr::Bin("bvadd", Box::new(rv), Box::new(get_a(0)?))),
                "wrapping_sub" => wrap_narrow(BvExpr::Bin("bvsub", Box::new(rv), Box::new(get_a(0)?))),
                "wrapping_mul" => wrap_narrow(BvExpr::Bin("bvmul", Box::new(rv), Box::new(get_a(0)?))),
                "rotl" | "rotr" => {
                    let width = f
                        .val_types
                        .get(dst)
                        .and_then(|t| t.int_spec())
                        .or_else(|| f.val_int_widths.get(dst).copied())
                        .or_else(|| f.val_types.get(receiver).and_then(|t| t.int_spec()))
                        .or_else(|| f.val_int_widths.get(receiver).copied());
                    mir_rot_op(method == "rotl", &rv, &get_a(0)?, width)
                }
                "saturating_add" | "saturating_sub" | "saturating_mul" => {
                    let width = f
                        .val_types
                        .get(dst)
                        .and_then(|t| t.int_spec())
                        .or_else(|| f.val_int_widths.get(dst).copied())
                        .or_else(|| f.val_types.get(receiver).and_then(|t| t.int_spec()))
                        .or_else(|| f.val_int_widths.get(receiver).copied());
                    mir_saturating_op(method.as_str(), &rv, &get_a(0)?, width)
                }
                "to_bits" if args.is_empty() => {
                    if f.val_types.get(receiver) == Some(&MirType::Float32) {
                        BvExpr::F64ToF32Bits(Box::new(rv))
                    } else {
                        rv
                    }
                }
                other => return Err(format!("non-scalar MIR method `{}`", other)),
            };
            vals.insert(*dst, res.simplify());
        }
        MirInst::RcMove { .. } | MirInst::DropLocal { .. } => {}
        other => return Err(format!("MIR inst `{:?}` outside scalar KIR TV subset", other)),
    }
    Ok(())
}

fn eval_mir_block(
    f: &MirFunction,
    bb_idx: usize,
    mut locals: BTreeMap<String, BvExpr>,
    mut vals: BTreeMap<MirVal, BvExpr>,
    mut trap: BvExpr,
    mir_fns: &BTreeMap<String, &MirFunction>,
    opts: &KirTvOptions,
    steps: usize,
    call_depth: usize,
) -> Result<SymOutcome, String> {
    if steps > MAX_STEPS {
        return Err("MIR loop/CFG depth exceeded bounded TV unroll budget".into());
    }
    let bb: &BasicBlock = f
        .blocks
        .get(bb_idx)
        .ok_or_else(|| format!("invalid MIR block {}", bb_idx))?;
    for inst in &bb.insts {
        if matches!(inst, MirInst::Trap { .. }) {
            return Ok(SymOutcome::trapped());
        }
        eval_mir_inst(f, inst, &mut locals, &mut vals, &mut trap, mir_fns, opts, call_depth)?;
    }
    match &bb.term {
        MirTerminator::Return(Some(v)) => {
            let rv = vals
                .get(v)
                .cloned()
                .ok_or_else(|| format!("missing MIR ret {:?}", v))?;
            Ok(SymOutcome::with_trap(rv, trap))
        }
        MirTerminator::Return(None) => Ok(SymOutcome::with_trap(BvExpr::Const(0), trap)),
        MirTerminator::Jump { target, args } => {
            let tbb = f
                .blocks
                .get(target.0 as usize)
                .ok_or_else(|| format!("invalid jump target {}", target.0))?;
            for (bp, av) in tbb.params.iter().zip(args.iter()) {
                let v = vals
                    .get(av)
                    .cloned()
                    .ok_or_else(|| format!("missing jump arg {:?}", av))?;
                vals.insert(bp.val, v);
            }
            eval_mir_block(
                f,
                target.0 as usize,
                locals,
                vals,
                trap,
                mir_fns,
                opts,
                steps + 1,
                call_depth,
            )
        }
        MirTerminator::Branch {
            cond,
            then_bb,
            then_args,
            else_bb,
            else_args,
        } => {
            let cv = vals
                .get(cond)
                .cloned()
                .ok_or_else(|| format!("missing branch cond {:?}", cond))?
                .simplify();
            let eval_arm = |tgt: usize, targs: &[MirVal], arm_trap: BvExpr| -> Result<SymOutcome, String> {
                let mut avals = vals.clone();
                let tbb = f
                    .blocks
                    .get(tgt)
                    .ok_or_else(|| format!("invalid branch target {}", tgt))?;
                for (bp, av) in tbb.params.iter().zip(targs.iter()) {
                    let v = vals
                        .get(av)
                        .cloned()
                        .ok_or_else(|| format!("missing arm arg {:?}", av))?;
                    avals.insert(bp.val, v);
                }
                eval_mir_block(
                    f,
                    tgt,
                    locals.clone(),
                    avals,
                    arm_trap,
                    mir_fns,
                    opts,
                    steps + 1,
                    call_depth,
                )
            };
            if let BvExpr::Const(k) = cv {
                return if k != 0 {
                    eval_arm(then_bb.0 as usize, then_args, trap)
                } else {
                    eval_arm(else_bb.0 as usize, else_args, trap)
                };
            }
            // Checked narrowing-cast / guard trap block (`br %in_range, ok_bb, trap_bb`):
            // fold trap predicate linearly into `trap` (mirroring KIR `is_pure_trap_blk`)
            // so consecutive checked casts compose cleanly without ITE blowup!
            let is_pure_mir_trap_blk = |idx: usize| {
                f.blocks.get(idx).is_some_and(|b| {
                    b.insts.first().is_some_and(|i| matches!(i, MirInst::Trap { .. }))
                        || (b.insts.is_empty() && matches!(b.term, MirTerminator::Unreachable))
                })
            };
            if is_pure_mir_trap_blk(then_bb.0 as usize) {
                let next_trap = bv_or(trap, bv_bool(cv));
                return eval_arm(else_bb.0 as usize, else_args, next_trap);
            }
            if is_pure_mir_trap_blk(else_bb.0 as usize) {
                let next_trap = bv_or(trap, BvExpr::BoolNot(Box::new(cv)).simplify());
                return eval_arm(then_bb.0 as usize, then_args, next_trap);
            }
            let tv = eval_arm(then_bb.0 as usize, then_args, trap.clone())?;
            let ev = eval_arm(else_bb.0 as usize, else_args, trap)?;
            Ok(SymOutcome::ite(cv, tv, ev))
        }
        MirTerminator::Unreachable => Ok(SymOutcome::trapped()),
    }
}

// =================================================================================================
// 3. Kova KIR Parser & Symbolic Evaluator
// =================================================================================================

#[derive(Debug, Clone)]
pub(crate) struct ParsedKirBlock {
    pub(crate) params: Vec<String>,
    pub(crate) lines: Vec<String>,
}

#[derive(Debug, Clone)]
pub(crate) struct ParsedKirFn {
    pub(crate) params: Vec<String>,
    pub(crate) entry_lbl: String,
    pub(crate) blocks: BTreeMap<String, ParsedKirBlock>,
    pub(crate) block_order: BTreeMap<String, usize>,
}

fn skip_kir_quoted_string(bytes: &[u8], open_quote: usize) -> Option<usize> {
    let mut i = open_quote + 1;
    while i < bytes.len() {
        if bytes[i] == b'\\' {
            i = i.checked_add(2)?;
            continue;
        }
        if bytes[i] == b'"' {
            return Some(i + 1);
        }
        i += 1;
    }
    None
}

fn skip_kir_paren_clause(bytes: &[u8], open_paren: usize) -> Option<usize> {
    let mut depth = 0usize;
    let mut i = open_paren;
    while i < bytes.len() {
        if bytes[i] == b'"' {
            i = skip_kir_quoted_string(bytes, i)?;
            continue;
        }
        match bytes[i] {
            b'(' => depth += 1,
            b')' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return Some(i + 1);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// Parses the `@symbol` name from any defined KIR function header line, regardless of
/// leading or dotted codegen attributes (`fn.used`, `fn.naked.used`, `section "..."`,
/// `used fn`, `section("...") fn`, `local`, `hidden`, `weak`, `cold`, `inline`, `noinline`,
/// `export`, etc.), while strictly skipping `extern fn @...` declarations, comments, and
/// non-function items (`data`/`bss`/`tls`/`module`).
pub(crate) fn parse_kir_fn_def_header_sym(line: &str) -> Option<&str> {
    let trimmed = line.trim();
    if trimmed.is_empty() || trimmed.starts_with(';') || !trimmed.ends_with('{') {
        return None;
    }
    let bytes = trimmed.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;

    // 1. Parse optional leading visibility/linkage/attribute modifiers before `fn` / `fn.<attrs>`.
    let mut found_fn = false;
    while i < len {
        while i < len && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= len {
            return None;
        }
        let tok_start = i;
        while i < len
            && !bytes[i].is_ascii_whitespace()
            && bytes[i] != b'('
            && bytes[i] != b'@'
            && bytes[i] != b'{'
        {
            i += 1;
        }
        let tok = &trimmed[tok_start..i];
        if tok.is_empty() || tok == "extern" {
            return None;
        }
        if tok == "fn"
            || tok.strip_prefix("fn.").is_some_and(|rest| {
                !rest.is_empty()
                    && rest
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'.')
            })
        {
            found_fn = true;
            break;
        }
        if matches!(tok, "section" | "link_section" | "align") {
            if i < len && bytes[i] == b'(' {
                i = skip_kir_paren_clause(bytes, i)?;
                continue;
            }
            while i < len && bytes[i].is_ascii_whitespace() {
                i += 1;
            }
            if i < len && bytes[i] == b'"' {
                i = skip_kir_quoted_string(bytes, i)?;
                continue;
            }
            if tok == "align" {
                let d0 = i;
                while i < len && bytes[i].is_ascii_digit() {
                    i += 1;
                }
                if i > d0 {
                    continue;
                }
            }
            return None;
        }
        if matches!(
            tok,
            "local"
                | "hidden"
                | "weak"
                | "naked"
                | "used"
                | "cold"
                | "inline"
                | "noinline"
                | "alwaysinline"
                | "export"
                | "pub"
                | "internal"
                | "private"
                | "preserve_most"
                | "preserve_all"
        ) {
            continue;
        }
        return None;
    }
    if !found_fn {
        return None;
    }

    // 2. Scan post-`fn` clauses (e.g. `section ".text.boot"`, `section(".text.boot")`, `used`)
    //    quote-aware and paren-aware until `@<symbol>(`.
    while i < len {
        while i < len && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= len || bytes[i] == b'{' {
            return None;
        }
        if bytes[i] == b'"' {
            i = skip_kir_quoted_string(bytes, i)?;
            continue;
        }
        if bytes[i] == b'(' {
            i = skip_kir_paren_clause(bytes, i)?;
            continue;
        }
        if bytes[i] == b'@' {
            let sym_start = i + 1;
            let mut sym_end = sym_start;
            while sym_end < len
                && (bytes[sym_end].is_ascii_alphanumeric()
                    || matches!(bytes[sym_end], b'_' | b'.' | b'$'))
            {
                sym_end += 1;
            }
            if sym_end == sym_start {
                return None;
            }
            let mut lp = sym_end;
            while lp < len && bytes[lp].is_ascii_whitespace() {
                lp += 1;
            }
            if lp < len && bytes[lp] == b'(' {
                return Some(&trimmed[sym_start..sym_end]);
            }
            return None;
        }
        while i < len
            && !bytes[i].is_ascii_whitespace()
            && bytes[i] != b'"'
            && bytes[i] != b'('
            && bytes[i] != b'@'
            && bytes[i] != b'{'
        {
            i += 1;
        }
    }
    None
}

fn parse_kir_functions(kir_text: &str) -> BTreeMap<String, ParsedKirFn> {
    let mut fns = BTreeMap::new();
    let lines: Vec<&str> = kir_text.lines().collect();
    let mut i = 0;
    while i < lines.len() {
        let l = lines[i].trim();
        if let Some(sym_str) = parse_kir_fn_def_header_sym(l) {
            let sym = sym_str.to_string();
            i += 1;
            let mut blocks: BTreeMap<String, ParsedKirBlock> = BTreeMap::new();
            let mut block_order: BTreeMap<String, usize> = BTreeMap::new();
            let mut entry_lbl = String::new();
            let mut entry_params = Vec::new();
            let mut cur_lbl: Option<String> = None;
            let mut cur_params: Vec<String> = Vec::new();
            let mut cur_lines: Vec<String> = Vec::new();

            while i < lines.len() {
                let bl = lines[i].trim();
                i += 1;
                if bl == "}" {
                    if let Some(lbl) = cur_lbl.take() {
                        block_order.insert(lbl.clone(), blocks.len());
                        blocks.insert(
                            lbl.clone(),
                            ParsedKirBlock {
                                params: cur_params,
                                lines: cur_lines,
                            },
                        );
                    }
                    break;
                }
                if bl.is_empty() || bl.starts_with(';') {
                    continue;
                }
                if crate::validate_module::parse_kir_block_label(bl).is_some() {
                    if let Some(prev) = cur_lbl.take() {
                        block_order.insert(prev.clone(), blocks.len());
                        blocks.insert(
                            prev.clone(),
                            ParsedKirBlock {
                                params: std::mem::take(&mut cur_params),
                                lines: std::mem::take(&mut cur_lines),
                            },
                        );
                    }
                    let hdr = bl.trim_end_matches(':').trim();
                    let (lbl, p_str) = if let Some(lp) = hdr.find('(') {
                        let rp = hdr.rfind(')').unwrap_or(hdr.len());
                        (hdr[..lp].trim().to_string(), &hdr[lp + 1..rp])
                    } else {
                        (hdr.to_string(), "")
                    };
                    let mut pnames = Vec::new();
                    for part in p_str.split(',') {
                        let p = part.trim();
                        if let Some(reg) = p.split_whitespace().last()
                            && reg.starts_with('%')
                        {
                            pnames.push(reg.to_string());
                        }
                    }
                    if entry_lbl.is_empty() {
                        entry_lbl = lbl.clone();
                        entry_params = pnames.clone();
                    }
                    cur_lbl = Some(lbl);
                    cur_params = pnames;
                    cur_lines = Vec::new();
                } else {
                    cur_lines.push(bl.to_string());
                }
            }
            if !entry_lbl.is_empty() {
                fns.insert(
                    sym,
                    ParsedKirFn {
                        params: entry_params,
                        entry_lbl,
                        blocks,
                        block_order,
                    },
                );
            }
        } else {
            i += 1;
        }
    }
    fns
}

pub(crate) fn parse_kir_target_and_args(s: &str) -> Result<(String, Vec<String>), String> {
    let t = s.trim();
    if let Some(lp) = t.find('(') {
        let rp = t
            .rfind(')')
            .ok_or_else(|| format!("malformed KIR target `{}`", t))?;
        let lbl = t[..lp].trim().to_string();
        let inner = t[lp + 1..rp].trim();
        let args = if inner.is_empty() {
            Vec::new()
        } else {
            inner.split(',').map(|a| a.trim().to_string()).collect()
        };
        Ok((lbl, args))
    } else {
        Ok((t.to_string(), Vec::new()))
    }
}

pub(crate) fn split_top_level_commas(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (i, ch) in s.char_indices() {
        match ch {
            '(' | '[' => depth += 1,
            ')' | ']' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                out.push(s[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
    }
    out.push(s[start..].trim());
    out
}

pub(crate) fn eval_kir_operand(tok: &str, regs: &BTreeMap<String, BvExpr>) -> Result<BvExpr, String> {
    let t = tok.trim().trim_end_matches(',');
    if let Some(v) = regs.get(t) {
        return Ok(v.clone());
    }
    if let Ok(n) = t.parse::<i64>() {
        return Ok(BvExpr::Const(n));
    }
    if let Ok(u) = t.parse::<u64>() {
        return Ok(BvExpr::Const(u as i64));
    }
    Err(format!("unresolved KIR operand `{}`", t))
}

fn parse_kir_const_f64(raw: &str) -> Result<i64, String> {
    let t = raw.trim();
    if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        let u = u64::from_str_radix(hex, 16).map_err(|_| format!("bad hex float `{}`", t))?;
        return Ok(u as i64);
    }
    if !t.contains('.') && !t.contains('e') && !t.contains('E') {
        if let Ok(u) = t.parse::<u64>() {
            return Ok(u as i64);
        }
        if let Ok(n) = t.parse::<i64>() {
            return Ok(n);
        }
    }
    let f: f64 = t.parse().map_err(|_| format!("bad f64 const `{}`", t))?;
    Ok(f.to_bits() as i64)
}

pub(crate) fn eval_kir_non_term_line(
    line: &str,
    regs: &mut BTreeMap<String, BvExpr>,
    reg_widths: &mut BTreeMap<String, u8>,
    slots: &mut BTreeMap<String, BvExpr>,
    trap: &mut BvExpr,
    kir_fns: &BTreeMap<String, ParsedKirFn>,
    call_depth: usize,
) -> Result<bool, String> {
    if line.starts_with("assume ") || line.starts_with("assume.") {
        return Ok(false);
    }
    if line.starts_with("ret")
        || line.starts_with("jmp ")
        || line.starts_with("br ")
        || line.starts_with("br.cold ")
        || line.starts_with("switch ")
        || line.starts_with("tailcall ")
        || line.starts_with("trap")
        || line.starts_with("unreachable")
    {
        return Ok(true);
    }
    if let Some(rest) = line.strip_prefix("store ") {
        let parts: Vec<&str> = rest.split(',').map(str::trim).collect();
        if parts.len() >= 2 {
            let slot = parts[0].to_string();
            let val = eval_kir_operand(parts[1], regs)?;
            slots.insert(slot, val.simplify());
            return Ok(false);
        }
        return Err(format!("malformed KIR store `{}`", line));
    }
    if let Some((lhs_raw, rhs_raw)) = line.split_once('=') {
        let dst = lhs_raw.trim().to_string();
        let rhs = rhs_raw.trim();
        let mut toks = rhs.split_whitespace();
        let op = toks
            .next()
            .ok_or_else(|| format!("empty KIR rhs `{}`", line))?;
        let rest = rhs[op.len()..].trim();

        if op.starts_with("stack_slot") {
            slots.entry(dst.clone()).or_insert(BvExpr::Const(0));
            return Ok(false);
        }
        if op == "const.i64" || op == "const.i32" || op == "const.i16" || op == "const.i8" {
            let v = if let Ok(n) = rest.parse::<i64>() {
                n
            } else if let Ok(u) = rest.parse::<u64>() {
                u as i64
            } else {
                return Err(format!("bad int const `{}`", line));
            };
            let w = match op {
                "const.i8" => 8,
                "const.i16" => 16,
                "const.i32" => 32,
                _ => 64,
            };
            regs.insert(dst.clone(), BvExpr::Const(v));
            reg_widths.insert(dst, w);
            return Ok(false);
        }
        if op == "const.i1" {
            let v = match rest {
                "true" | "1" => 1,
                "false" | "0" => 0,
                _ => return Err(format!("bad i1 const `{}`", line)),
            };
            regs.insert(dst.clone(), BvExpr::Const(v));
            reg_widths.insert(dst, 1);
            return Ok(false);
        }
        if op == "const.f64" {
            regs.insert(dst.clone(), BvExpr::Const(parse_kir_const_f64(rest)?));
            reg_widths.insert(dst, 64);
            return Ok(false);
        }
        if op.starts_with("load.") {
            let slot = rest.split(',').next().unwrap_or("").trim();
            let v = slots
                .get(slot)
                .cloned()
                .ok_or_else(|| format!("load from unknown KIR slot `{}`", slot))?;
            let w = if op.ends_with(".i8") {
                8
            } else if op.ends_with(".i16") {
                16
            } else if op.ends_with(".i32") || op.ends_with(".f32") {
                32
            } else if op.ends_with(".i1") {
                1
            } else {
                64
            };
            regs.insert(dst.clone(), v);
            reg_widths.insert(dst, w);
            return Ok(false);
        }
        if op.starts_with("freeze.") {
            let v = eval_kir_operand(rest, regs)?;
            let w = reg_widths.get(rest.trim()).copied().unwrap_or(64);
            regs.insert(dst.clone(), v);
            reg_widths.insert(dst, w);
            return Ok(false);
        }
        if let Some(bc_ty) = op.strip_prefix("bitcast.") {
            let v = eval_kir_operand(rest, regs)?;
            let (out, w) = match bc_ty {
                "i32" | "f32" => (
                    BvExpr::CastInt {
                        expr: Box::new(v),
                        bits: 32,
                        signed: false,
                    }
                    .simplify(),
                    32,
                ),
                "i64" | "f64" => (v, 64),
                _ => (v, 64),
            };
            regs.insert(dst.clone(), out);
            reg_widths.insert(dst, w);
            return Ok(false);
        }
        if op == "ftrunc.f32" {
            let v = eval_kir_operand(rest, regs)?;
            regs.insert(dst.clone(), BvExpr::F64ToF32Bits(Box::new(v)).simplify());
            reg_widths.insert(dst, 32);
            return Ok(false);
        }
        if op == "fext.f64" {
            let v = eval_kir_operand(rest, regs)?;
            regs.insert(dst.clone(), BvExpr::F32BitsToF64(Box::new(v)).simplify());
            reg_widths.insert(dst, 64);
            return Ok(false);
        }
        if op.starts_with("neg.") {
            let v = eval_kir_operand(rest, regs)?;
            if op == "neg.ovf.i64" {
                *trap = bv_or(std::mem::replace(trap, BvExpr::Const(0)), sneg64_ovf(&v));
            }
            regs.insert(dst.clone(), BvExpr::Neg(Box::new(v)).simplify());
            reg_widths.insert(dst, 64);
            return Ok(false);
        }
        if matches!(
            op,
            "zext.i64"
                | "zext.i32"
                | "zext.i16"
                | "sext.i64"
                | "sext.i32"
                | "sext.i16"
                | "trunc.i8"
                | "trunc.i16"
                | "trunc.i32"
                | "trunc.i1"
        ) {
            let v = eval_kir_operand(rest, regs)?;
            let src_w = reg_widths.get(rest.trim()).copied().unwrap_or(64);
            let (out, dst_w) = match op {
                "trunc.i1" => (
                    BvExpr::CastInt {
                        expr: Box::new(v),
                        bits: 1,
                        signed: false,
                    },
                    1,
                ),
                "trunc.i8" => (
                    BvExpr::CastInt {
                        expr: Box::new(v),
                        bits: 8,
                        signed: false,
                    },
                    8,
                ),
                "trunc.i16" => (
                    BvExpr::CastInt {
                        expr: Box::new(v),
                        bits: 16,
                        signed: false,
                    },
                    16,
                ),
                "trunc.i32" => (
                    BvExpr::CastInt {
                        expr: Box::new(v),
                        bits: 32,
                        signed: false,
                    },
                    32,
                ),
                "zext.i16" | "zext.i32" | "zext.i64" => {
                    let tw = match op {
                        "zext.i16" => 16,
                        "zext.i32" => 32,
                        _ => 64,
                    };
                    let expr = if src_w < 64 {
                        BvExpr::CastInt {
                            expr: Box::new(v),
                            bits: src_w,
                            signed: false,
                        }
                    } else {
                        v
                    };
                    (expr, tw)
                }
                "sext.i16" | "sext.i32" | "sext.i64" => {
                    let tw = match op {
                        "sext.i16" => 16,
                        "sext.i32" => 32,
                        _ => 64,
                    };
                    let expr = if src_w < 64 {
                        BvExpr::CastInt {
                            expr: Box::new(v),
                            bits: src_w,
                            signed: true,
                        }
                    } else {
                        match v {
                            BvExpr::CastInt { expr, bits, .. } => BvExpr::CastInt {
                                expr,
                                bits,
                                signed: true,
                            },
                            other => other,
                        }
                    };
                    (expr, tw)
                }
                _ => (v, 64),
            };
            regs.insert(dst.clone(), out.simplify());
            reg_widths.insert(dst, dst_w);
            return Ok(false);
        }
        if op.starts_with("call.") {
            if let Some(at_pos) = rest.find('@') {
                let after = &rest[at_pos + 1..];
                if let Some(lp) = after.find('(') {
                    let callee = after[..lp].trim();
                    let rp = after.rfind(')').unwrap_or(after.len());
                    let a_str = after[lp + 1..rp].trim();
                    let args: Vec<&str> = if a_str.is_empty() {
                        Vec::new()
                    } else {
                        a_str.split(',').map(str::trim).collect()
                    };
                    if args.len() == 1 {
                        let v = eval_kir_operand(args[0], regs)?;
                        let mapped = match callee {
                            "kova_taut_f64_to_u64" => Some(BvExpr::Fptoui(Box::new(v))),
                            "kova_taut_f64_to_i64" => Some(BvExpr::Fptosi(Box::new(v))),
                            "kova_taut_u64_to_f64" => Some(BvExpr::Uitofp(Box::new(v))),
                            "kova_taut_i64_to_f64" => Some(BvExpr::Sitofp(Box::new(v))),
                            _ => None,
                        };
                        if let Some(expr) = mapped {
                            regs.insert(dst, expr);
                            return Ok(false);
                        }
                    }
                    if call_depth < MAX_CALL_DEPTH
                        && let Some(kcallee) = kir_fns.get(callee)
                        && kcallee.params.len() == args.len()
                    {
                        let mut c_regs = BTreeMap::new();
                        let mut c_widths = BTreeMap::new();
                        for (pn, an) in kcallee.params.iter().zip(args.iter()) {
                            c_regs.insert(pn.clone(), eval_kir_operand(an, regs)?);
                            c_widths.insert(pn.clone(), reg_widths.get(*an).copied().unwrap_or(64));
                        }
                        let cout = eval_kir_block(
                            kcallee,
                            &kcallee.entry_lbl,
                            c_regs,
                            c_widths,
                            BTreeMap::new(),
                            BvExpr::Const(0),
                            kir_fns,
                            0,
                            call_depth + 1,
                        )?;
                        *trap = bv_or(std::mem::replace(trap, BvExpr::Const(0)), cout.trap);
                        let ret_w = if op.ends_with(".i1") {
                            1
                        } else if op.ends_with(".i8") {
                            8
                        } else if op.ends_with(".i16") {
                            16
                        } else if op.ends_with(".i32") || op.ends_with(".f32") {
                            32
                        } else {
                            64
                        };
                        regs.insert(dst.clone(), cout.val);
                        reg_widths.insert(dst, ret_w);
                        return Ok(false);
                    }
                }
            }
        }
        if op == "sitofp.f64" {
            let v = eval_kir_operand(rest, regs)?;
            regs.insert(dst, BvExpr::Sitofp(Box::new(v)));
            return Ok(false);
        }
        if op == "uitofp.f64" {
            let v = eval_kir_operand(rest, regs)?;
            regs.insert(dst, BvExpr::Uitofp(Box::new(v)));
            return Ok(false);
        }
        if op == "fptosi.i64" {
            let v = eval_kir_operand(rest, regs)?;
            regs.insert(dst, BvExpr::Fptosi(Box::new(v)));
            return Ok(false);
        }
        if op == "fptoui.i64" {
            let v = eval_kir_operand(rest, regs)?;
            regs.insert(dst, BvExpr::Fptoui(Box::new(v)));
            return Ok(false);
        }
        if op == "fneg.f64" {
            let v = eval_kir_operand(rest, regs)?;
            regs.insert(dst, BvExpr::FpNeg(Box::new(v)));
            return Ok(false);
        }
        if op == "not.i1" {
            let v = eval_kir_operand(rest, regs)?;
            regs.insert(dst, BvExpr::BoolNot(Box::new(v)).simplify());
            return Ok(false);
        }
        if op.starts_with("select.") {
            let parts: Vec<&str> = rest.split(',').map(str::trim).collect();
            if parts.len() == 3 {
                let c = eval_kir_operand(parts[0], regs)?;
                let t = eval_kir_operand(parts[1], regs)?;
                let e = eval_kir_operand(parts[2], regs)?;
                regs.insert(dst, BvExpr::Ite(Box::new(c), Box::new(t), Box::new(e)).simplify());
                return Ok(false);
            }
        }
        if let Some(pred) = op.strip_prefix("icmp.") {
            let pkind = pred.split('.').next().unwrap_or("");
            let parts: Vec<&str> = rest.split(',').map(str::trim).collect();
            if parts.len() == 2 {
                let a = eval_kir_operand(parts[0], regs)?;
                let b = eval_kir_operand(parts[1], regs)?;
                let smt_cmp = match pkind {
                    "eq" => "eq",
                    "ne" => "ne",
                    "slt" => "bvslt",
                    "sle" => "bvsle",
                    "sgt" => "bvsgt",
                    "sge" => "bvsge",
                    "ult" => "bvult",
                    "ule" => "bvule",
                    "ugt" => "bvugt",
                    "uge" => "bvuge",
                    _ => return Err(format!("unsupported KIR icmp `{}`", op)),
                };
                regs.insert(dst.clone(), BvExpr::Cmp(smt_cmp, Box::new(a), Box::new(b)).simplify());
                reg_widths.insert(dst, 1);
                return Ok(false);
            }
        }
        if let Some(pred) = op.strip_prefix("fcmp.") {
            let pkind = pred.split('.').next().unwrap_or("");
            let parts: Vec<&str> = rest.split(',').map(str::trim).collect();
            if parts.len() == 2 {
                let a = eval_kir_operand(parts[0], regs)?;
                let b = eval_kir_operand(parts[1], regs)?;
                let fp_cmp = match pkind {
                    "oeq" => "oeq",
                    "one" => "one",
                    "une" => "une",
                    "olt" => "olt",
                    "ole" => "ole",
                    "ogt" => "ogt",
                    "oge" => "oge",
                    "ord" => "ord",
                    "uno" => "uno",
                    _ => return Err(format!("unsupported KIR fcmp `{}`", op)),
                };
                regs.insert(dst.clone(), BvExpr::FpCmp(fp_cmp, Box::new(a), Box::new(b)));
                reg_widths.insert(dst, 1);
                return Ok(false);
            }
        }
        if op == "intrin.umulh.i64" {
            let parts: Vec<&str> = rest.split(',').map(str::trim).collect();
            if parts.len() == 2 {
                let a = eval_kir_operand(parts[0], regs)?;
                let b = eval_kir_operand(parts[1], regs)?;
                regs.insert(dst.clone(), BvExpr::Umulh(Box::new(a), Box::new(b)).simplify());
                reg_widths.insert(dst, 64);
                return Ok(false);
            }
        }
        if matches!(op, "intrin.rotl.i64" | "intrin.rotr.i64") {
            let parts: Vec<&str> = rest.split(',').map(str::trim).collect();
            if parts.len() == 2 {
                let x = eval_kir_operand(parts[0], regs)?;
                let k = BvExpr::Bin(
                    "bvand",
                    Box::new(eval_kir_operand(parts[1], regs)?),
                    Box::new(BvExpr::Const(63)),
                )
                .simplify();
                let inv = BvExpr::Bin(
                    "bvand",
                    Box::new(BvExpr::Bin("bvsub", Box::new(BvExpr::Const(64)), Box::new(k.clone()))),
                    Box::new(BvExpr::Const(63)),
                )
                .simplify();
                let expr = if op == "intrin.rotl.i64" {
                    BvExpr::Bin(
                        "bvor",
                        Box::new(BvExpr::Bin("bvshl", Box::new(x.clone()), Box::new(k))),
                        Box::new(BvExpr::Bin("bvlshr", Box::new(x), Box::new(inv))),
                    )
                } else {
                    BvExpr::Bin(
                        "bvor",
                        Box::new(BvExpr::Bin("bvlshr", Box::new(x.clone()), Box::new(k))),
                        Box::new(BvExpr::Bin("bvshl", Box::new(x), Box::new(inv))),
                    )
                };
                regs.insert(dst.clone(), expr.simplify());
                reg_widths.insert(dst, 64);
                return Ok(false);
            }
        }
        // Binary arithmetic/bitwise/fp ops (e.g. `add.i64`, `add.nsw.i64`, `add.ovf.i64`, `lshr.i64`, `fadd.f64`, `fadd.f32`)
        let base_op = op.split('.').next().unwrap_or("");
        let is_f32_op = op.ends_with(".f32");
        let out_w: u8 = if op.ends_with(".i1") {
            1
        } else if op.ends_with(".i8") {
            8
        } else if op.ends_with(".i16") {
            16
        } else if op.ends_with(".i32") || is_f32_op {
            32
        } else {
            64
        };
        let parts: Vec<&str> = rest.split(',').map(str::trim).collect();
        if parts.len() == 2 {
            let a = eval_kir_operand(parts[0], regs)?;
            let b = eval_kir_operand(parts[1], regs)?;
            if op == "add.ovf.i64" {
                *trap = bv_or(std::mem::replace(trap, BvExpr::Const(0)), sadd64_ovf(&a, &b));
            } else if op == "sub.ovf.i64" {
                *trap = bv_or(std::mem::replace(trap, BvExpr::Const(0)), ssub64_ovf(&a, &b));
            } else if op == "mul.ovf.i64" {
                *trap = bv_or(std::mem::replace(trap, BvExpr::Const(0)), smul64_ovf(&a, &b));
            }
            let expr = match base_op {
                "add" => BvExpr::Bin("bvadd", Box::new(a), Box::new(b)),
                "sub" => BvExpr::Bin("bvsub", Box::new(a), Box::new(b)),
                "mul" => BvExpr::Bin("bvmul", Box::new(a), Box::new(b)),
                "sdiv" => BvExpr::Bin("bvsdiv", Box::new(a), Box::new(b)),
                "udiv" => BvExpr::Bin("bvudiv", Box::new(a), Box::new(b)),
                "srem" => BvExpr::Bin("bvsrem", Box::new(a), Box::new(b)),
                "urem" => BvExpr::Bin("bvurem", Box::new(a), Box::new(b)),
                "and" => BvExpr::Bin("bvand", Box::new(a), Box::new(b)),
                "or" => BvExpr::Bin("bvor", Box::new(a), Box::new(b)),
                "xor" => BvExpr::Bin("bvxor", Box::new(a), Box::new(b)),
                "shl" => BvExpr::Bin("bvshl", Box::new(a), Box::new(b)),
                "ashr" => BvExpr::Bin("bvashr", Box::new(a), Box::new(b)),
                "lshr" => BvExpr::Bin("bvlshr", Box::new(a), Box::new(b)),
                "fadd" if is_f32_op => BvExpr::Fp32Bin("fp.add", Box::new(a), Box::new(b)),
                "fsub" if is_f32_op => BvExpr::Fp32Bin("fp.sub", Box::new(a), Box::new(b)),
                "fmul" if is_f32_op => BvExpr::Fp32Bin("fp.mul", Box::new(a), Box::new(b)),
                "fdiv" if is_f32_op => BvExpr::Fp32Bin("fp.div", Box::new(a), Box::new(b)),
                "fadd" => BvExpr::FpBin("fp.add", Box::new(a), Box::new(b)),
                "fsub" => BvExpr::FpBin("fp.sub", Box::new(a), Box::new(b)),
                "fmul" => BvExpr::FpBin("fp.mul", Box::new(a), Box::new(b)),
                "fdiv" => BvExpr::FpBin("fp.div", Box::new(a), Box::new(b)),
                _ => return Err(format!("unsupported KIR instruction `{}`", line)),
            };
            regs.insert(dst.clone(), expr.simplify());
            reg_widths.insert(dst, out_w);
            return Ok(false);
        }
        return Err(format!("unsupported KIR instruction `{}`", line));
    }
    Err(format!("unsupported KIR statement `{}`", line))
}

fn eval_kir_block(
    kfn: &ParsedKirFn,
    lbl: &str,
    mut regs: BTreeMap<String, BvExpr>,
    mut reg_widths: BTreeMap<String, u8>,
    mut slots: BTreeMap<String, BvExpr>,
    mut trap: BvExpr,
    kir_fns: &BTreeMap<String, ParsedKirFn>,
    steps: usize,
    call_depth: usize,
) -> Result<SymOutcome, String> {
    if steps > MAX_STEPS {
        return Err("KIR loop/CFG depth exceeded bounded TV unroll budget".into());
    }
    let bb = kfn
        .blocks
        .get(lbl)
        .ok_or_else(|| format!("missing KIR block `{}`", lbl))?;
    for line in &bb.lines {
        if !eval_kir_non_term_line(
            line,
            &mut regs,
            &mut reg_widths,
            &mut slots,
            &mut trap,
            kir_fns,
            call_depth,
        )? {
            continue;
        }
        if line.starts_with("trap") || line.starts_with("unreachable") {
            return Ok(SymOutcome::trapped());
        }
        if let Some(rest) = line.strip_prefix("tailcall ") {
            if let Some(at_pos) = rest.find('@') {
                let after = &rest[at_pos + 1..];
                if let Some(lp) = after.find('(') {
                    let callee = after[..lp].trim();
                    let rp = after.rfind(')').unwrap_or(after.len());
                    let a_str = after[lp + 1..rp].trim();
                    let args: Vec<&str> = if a_str.is_empty() {
                        Vec::new()
                    } else {
                        a_str.split(',').map(str::trim).collect()
                    };
                    if call_depth < MAX_CALL_DEPTH
                        && let Some(kcallee) = kir_fns.get(callee)
                        && kcallee.params.len() == args.len()
                    {
                        let mut c_regs = BTreeMap::new();
                        let mut c_widths = BTreeMap::new();
                        for (pn, an) in kcallee.params.iter().zip(args.iter()) {
                            c_regs.insert(pn.clone(), eval_kir_operand(an, &regs)?);
                            c_widths.insert(pn.clone(), reg_widths.get(*an).copied().unwrap_or(64));
                        }
                        let cout = eval_kir_block(
                            kcallee,
                            &kcallee.entry_lbl,
                            c_regs,
                            c_widths,
                            BTreeMap::new(),
                            BvExpr::Const(0),
                            kir_fns,
                            0,
                            call_depth + 1,
                        )?;
                        let combined_trap = bv_or(trap, cout.trap);
                        return Ok(SymOutcome::with_trap(cout.val, combined_trap));
                    }
                }
            }
            return Err(format!("unsupported KIR tailcall `{}`", line));
        }
        if line == "ret" {
            return Ok(SymOutcome::with_trap(BvExpr::Const(0), trap));
        }
        if let Some(rv) = line.strip_prefix("ret ") {
            return Ok(SymOutcome::with_trap(eval_kir_operand(rv, &regs)?, trap));
        }
        if let Some(rest) = line.strip_prefix("jmp ") {
            let (tgt, args) = parse_kir_target_and_args(rest)?;
            let tbb = kfn
                .blocks
                .get(&tgt)
                .ok_or_else(|| format!("missing jmp target `{}`", tgt))?;
            let mut nregs = regs.clone();
            let mut nw = reg_widths.clone();
            for (pn, an) in tbb.params.iter().zip(args.iter()) {
                nregs.insert(pn.clone(), eval_kir_operand(an, &regs)?);
                nw.insert(pn.clone(), reg_widths.get(an.trim()).copied().unwrap_or(64));
            }
            return eval_kir_block(
                kfn,
                &tgt,
                nregs,
                nw,
                slots,
                trap,
                kir_fns,
                steps + 1,
                call_depth,
            );
        }
        if let Some(rest) = line
            .strip_prefix("br.cold ")
            .or_else(|| line.strip_prefix("br "))
        {
            let parts = split_top_level_commas(rest);
            if parts.len() != 3 {
                return Err(format!("malformed KIR br `{}`", line));
            }
            let cv = eval_kir_operand(parts[0], &regs)?.simplify();
            let (t_lbl, t_args) = parse_kir_target_and_args(parts[1])?;
            let (e_lbl, e_args) = parse_kir_target_and_args(parts[2])?;
            let eval_arm = |tgt: &str, a_list: &[String], arm_trap: BvExpr| -> Result<SymOutcome, String> {
                let tbb = kfn
                    .blocks
                    .get(tgt)
                    .ok_or_else(|| format!("missing br target `{}`", tgt))?;
                let mut nregs = regs.clone();
                let mut nw = reg_widths.clone();
                for (pn, an) in tbb.params.iter().zip(a_list.iter()) {
                    nregs.insert(pn.clone(), eval_kir_operand(an, &regs)?);
                    nw.insert(pn.clone(), reg_widths.get(an.trim()).copied().unwrap_or(64));
                }
                eval_kir_block(
                    kfn,
                    tgt,
                    nregs,
                    nw,
                    slots.clone(),
                    arm_trap,
                    kir_fns,
                    steps + 1,
                    call_depth,
                )
            };
            if let BvExpr::Const(k) = cv {
                return if k != 0 {
                    eval_arm(&t_lbl, &t_args, trap)
                } else {
                    eval_arm(&e_lbl, &e_args, trap)
                };
            }
            // Checked overflow / div-by-zero trap guard (`br %ov, uov_trap_N(), uov_ok_N()`):
            // accumulate exact trap predicate into `trap` and continue along the ok block so
            // consecutive checks compose linearly without exponential ITE blowup!
            let is_pure_trap_blk = |lbl_name: &str| {
                kfn.blocks.get(lbl_name).is_some_and(|b| {
                    b.lines.len() == 1
                        && (b.lines[0].starts_with("trap") || b.lines[0].starts_with("unreachable"))
                })
            };
            if is_pure_trap_blk(&t_lbl) {
                let next_trap = bv_or(trap, bv_bool(cv));
                return eval_arm(&e_lbl, &e_args, next_trap);
            }
            if is_pure_trap_blk(&e_lbl) {
                let next_trap = bv_or(trap, BvExpr::BoolNot(Box::new(cv)).simplify());
                return eval_arm(&t_lbl, &t_args, next_trap);
            }
            let tv = eval_arm(&t_lbl, &t_args, trap.clone())?;
            let ev = eval_arm(&e_lbl, &e_args, trap)?;
            return Ok(SymOutcome::ite(cv, tv, ev));
        }
        if let Some(rest) = line.strip_prefix("switch ") {
            // `switch %v, default_lbl(), [0 => arm0(), 1 => arm1()]`
            let lb = rest.find('[').ok_or_else(|| format!("malformed switch `{}`", line))?;
            let rb = rest.rfind(']').ok_or_else(|| format!("malformed switch `{}`", line))?;
            let head = split_top_level_commas(rest[..lb].trim().trim_end_matches(','));
            if head.len() < 2 {
                return Err(format!("malformed switch header `{}`", line));
            }
            let sv = eval_kir_operand(head[0], &regs)?.simplify();
            let (def_lbl, def_args) = parse_kir_target_and_args(head[1])?;
            let eval_arm = |tgt: &str, a_list: &[String]| -> Result<SymOutcome, String> {
                let tbb = kfn
                    .blocks
                    .get(tgt)
                    .ok_or_else(|| format!("missing switch target `{}`", tgt))?;
                let mut nregs = regs.clone();
                let mut nw = reg_widths.clone();
                for (pn, an) in tbb.params.iter().zip(a_list.iter()) {
                    nregs.insert(pn.clone(), eval_kir_operand(an, &regs)?);
                    nw.insert(pn.clone(), reg_widths.get(an.trim()).copied().unwrap_or(64));
                }
                eval_kir_block(
                    kfn,
                    tgt,
                    nregs,
                    nw,
                    slots.clone(),
                    trap.clone(),
                    kir_fns,
                    steps + 1,
                    call_depth,
                )
            };
            let mut acc = eval_arm(&def_lbl, &def_args)?;
            let arms_str = rest[lb + 1..rb].trim();
            if !arms_str.is_empty() {
                for arm in split_top_level_commas(arms_str).into_iter().rev() {
                    if let Some((k_str, tgt_str)) = arm.split_once("=>") {
                        let k = k_str
                            .trim()
                            .parse::<i64>()
                            .map_err(|_| format!("bad switch case `{}`", k_str))?;
                        let (tl, ta) = parse_kir_target_and_args(tgt_str)?;
                        let arm_v = eval_arm(&tl, &ta)?;
                        let cond = BvExpr::Cmp("eq", Box::new(sv.clone()), Box::new(BvExpr::Const(k)));
                        acc = SymOutcome::ite(cond, arm_v, acc);
                    }
                }
            }
            return Ok(acc);
        }
        return Err(format!("unsupported KIR terminator `{}`", line));
    }
    Err(format!("KIR block `{}` missing terminator", lbl))
}

// =================================================================================================
// 4. Unbounded Single-Loop Inductive Cutpoint Equivalence (MIR <-> KIR)
// =================================================================================================

pub(crate) fn run_z3_equivalence_query(
    num_syms: usize,
    uses_fp: bool,
    extra_defs: &str,
    disjuncts: &[String],
    get_vals: &str,
) -> Result<KirTvStatus, String> {
    if disjuncts.is_empty() {
        return Ok(KirTvStatus::ProvedEquivalent);
    }
    let mut smt = String::with_capacity(1024);
    if uses_fp {
        smt.push_str("(set-logic QF_FPBV)\n");
        smt.push_str("(define-fun fp_to_bv64 ((f Float64)) (_ BitVec 64) (fp.to_ieee_bv f))\n");
        smt.push_str("(define-fun fp_to_bv32 ((f Float32)) (_ BitVec 32) (fp.to_ieee_bv f))\n");
        smt.push_str(
            "(define-fun bv64_eq_fp ((a (_ BitVec 64)) (b (_ BitVec 64))) Bool \
             (or (= a b) (and (fp.isNaN ((_ to_fp 11 53) a)) (fp.isNaN ((_ to_fp 11 53) b)))))\n",
        );
    } else {
        smt.push_str("(set-logic QF_BV)\n");
    }
    for i in 0..num_syms {
        smt.push_str(&format!("(declare-const arg_{} (_ BitVec 64))\n", i));
    }
    smt.push_str(extra_defs);
    if disjuncts.len() == 1 {
        smt.push_str(&format!("(assert {})\n", disjuncts[0]));
    } else {
        smt.push_str(&format!("(assert (or {}))\n", disjuncts.join(" ")));
    }
    smt.push_str(&format!("(check-sat)\n(get-value ({}))\n", get_vals));

    #[cfg(not(target_arch = "wasm32"))]
    {
        use std::io::Write;
        use std::process::{Command, Stdio};
        let mut child = Command::new("z3")
            .args(["-smt2", "-in", "-T:30"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| format!("Kova translation validation requires `z3` on PATH: {}", e))?;
        if let Some(mut stdin) = child.stdin.take() {
            let _ = stdin.write_all(smt.as_bytes());
        }
        let out = child
            .wait_with_output()
            .map_err(|e| format!("failed to read z3 output: {}", e))?;
        let stdout = String::from_utf8_lossy(&out.stdout);
        let first = stdout.lines().next().unwrap_or("").trim();
        match first {
            "unsat" => Ok(KirTvStatus::ProvedEquivalent),
            "sat" => {
                let model = stdout.lines().skip(1).collect::<Vec<_>>().join(" ");
                Ok(KirTvStatus::Mismatch {
                    counterexample: model.trim().to_string(),
                })
            }
            other => Ok(KirTvStatus::Unknown {
                reason: format!("z3 returned `{}`", other),
            }),
        }
    }
    #[cfg(target_arch = "wasm32")]
    {
        let _ = smt;
        Ok(KirTvStatus::SkippedUnsupported {
            reason: "z3 unavailable on wasm32".into(),
        })
    }
}

// =================================================================================================
// 5. Public Entrypoint: Validate MIR Program against Emitted Kova KIR
// =================================================================================================

fn kir_symbol_candidates_for_mir_fn(
    mir_name: &str,
    ffi_exports: &BTreeMap<String, String>,
) -> Vec<String> {
    let sanitize = |s: &str| -> String {
        s.chars()
            .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
            .collect()
    };
    let sanitized = sanitize(mir_name);
    let mut cands = Vec::with_capacity(4);
    if let Some(exp) = ffi_exports.get(mir_name) {
        let es = sanitize(exp);
        if !es.is_empty() {
            cands.push(es);
        }
    }
    let prefixed = format!("taut_fn_{}", sanitized);
    if !cands.contains(&prefixed) {
        cands.push(prefixed);
    }
    if !sanitized.is_empty() && !cands.contains(&sanitized) {
        cands.push(sanitized);
    }
    if mir_name == "main" {
        let tm = "taut_main".to_string();
        if !cands.contains(&tm) {
            cands.push(tm);
        }
    }
    cands
}

fn kir_symbol_for_mir_fn(
    mir_name: &str,
    kir_fns: &BTreeMap<String, ParsedKirFn>,
    ffi_exports: &BTreeMap<String, String>,
) -> Option<String> {
    kir_symbol_candidates_for_mir_fn(mir_name, ffi_exports)
        .into_iter()
        .find(|cand| kir_fns.contains_key(cand))
}

/// Formally validates bit-for-bit `QF_BV` / `QF_FPBV` semantic equivalence (with wrapping
/// arithmetic defaults) between every eligible scalar/control-flow `MirFunction` in `mir` and
/// its lowered Kova KIR function in `kir_text`.
pub fn validate_mir_to_kir(
    mir: &MirProgram,
    kir_text: &str,
) -> Result<KirTranslationValidationReport, String> {
    validate_mir_vs_kir(mir, kir_text, &KirTvOptions { checked_overflow: false })
}

/// Formally validates bit-for-bit `QF_BV` / `QF_FPBV` return-value AND trap equivalence
/// (`forall args. mir_traps(args) == kir_traps(args) /\ (!mir_traps => mir_ret == kir_ret)`)
/// between every eligible scalar/control-flow `MirFunction` in `mir` and its lowered Kova KIR.
pub fn validate_mir_vs_kir(
    mir: &MirProgram,
    kir_text: &str,
    opts: &KirTvOptions,
) -> Result<KirTranslationValidationReport, String> {
    validate_mir_vs_kir_with_metadata(mir, kir_text, opts, &BTreeMap::new(), None)
}

/// Full metadata-aware MIR <-> Kova KIR translation validation:
/// - Resolves `@ffi.export("custom")` symbol overrides from `ffi_exports`.
/// - When `emitted_kir_syms` is provided (from `KirModuleOutput::emitted_fns`), FAILS CLOSED
///   with `KirTvStatus::Mismatch` if any emitted KIR function fails to parse in `parse_kir_functions`
///   so codegen attributes can NEVER silently drop TV coverage again!
pub fn validate_mir_vs_kir_with_metadata(
    mir: &MirProgram,
    kir_text: &str,
    opts: &KirTvOptions,
    ffi_exports: &BTreeMap<String, String>,
    emitted_kir_syms: Option<&BTreeSet<String>>,
) -> Result<KirTranslationValidationReport, String> {
    let kir_fns = parse_kir_functions(kir_text);
    let mir_fn_map: BTreeMap<String, &MirFunction> =
        mir.functions.iter().map(|f| (f.name.clone(), f)).collect();
    let mut results = Vec::new();
    let mut recognized = 0usize;
    let mut proved = 0usize;
    let mut skipped = 0usize;
    let mut failed = 0usize;
    let mut unknown = 0usize;
    let mut skip_breakdown = KirTvSkipBreakdown::default();

    for mfn in &mir.functions {
        let Some(ksym) = kir_symbol_for_mir_fn(&mfn.name, &kir_fns, ffi_exports) else {
            if let Some(emitted) = emitted_kir_syms
                && let Some(missing_sym) = kir_symbol_candidates_for_mir_fn(&mfn.name, ffi_exports)
                    .into_iter()
                    .find(|cand| emitted.contains(cand))
            {
                failed += 1;
                results.push(KirTvFnResult {
                    fn_name: mfn.name.clone(),
                    kir_symbol: missing_sym.clone(),
                    status: KirTvStatus::Mismatch {
                        counterexample: format!(
                            "FAIL-CLOSED: KIR TV parser failed to recognize emitted function `{}` (`@{}`)",
                            mfn.name, missing_sym
                        ),
                    },
                });
                continue;
            }
            skipped += 1;
            skip_breakdown.not_emitted += 1;
            results.push(KirTvFnResult {
                fn_name: mfn.name.clone(),
                kir_symbol: String::new(),
                status: KirTvStatus::SkippedUnsupported {
                    reason: "function not emitted in KIR module".into(),
                },
            });
            continue;
        };
        recognized += 1;
        let kfn = &kir_fns[&ksym];
        if !mfn.inout_params.is_empty()
            || mfn.param_types.iter().any(|&t| !is_scalar_tv_mir_ty(t))
            || !(is_scalar_tv_mir_ty(mfn.ret_mir_ty) || mfn.ret_mir_ty == MirType::Unit)
            || kfn.params.len() != mfn.params.len()
        {
            if let Some(slice_status) =
                super::tv_slice_inout::try_validate_single_inout_slice_fn(mfn, kfn, opts)?
            {
                match &slice_status {
                    KirTvStatus::ProvedEquivalent => proved += 1,
                    KirTvStatus::SkippedUnsupported { .. } => {
                        skipped += 1;
                        skip_breakdown.unsupported_ir += 1;
                    }
                    KirTvStatus::Mismatch { .. } => failed += 1,
                    KirTvStatus::Unknown { .. } => unknown += 1,
                }
                results.push(KirTvFnResult {
                    fn_name: mfn.name.clone(),
                    kir_symbol: ksym,
                    status: slice_status,
                });
                continue;
            }
            skipped += 1;
            skip_breakdown.non_scalar_sig += 1;
            results.push(KirTvFnResult {
                fn_name: mfn.name.clone(),
                kir_symbol: ksym,
                status: KirTvStatus::SkippedUnsupported {
                    reason: "non-scalar or inout signature outside QF_BV subset".into(),
                },
            });
            continue;
        }

        let mut init_mir = BTreeMap::new();
        for (i, (pname, _)) in mfn.params.iter().enumerate() {
            let pty = mfn.param_types.get(i).copied().unwrap_or(MirType::Int);
            init_mir.insert(pname.clone(), canonical_param_bv(i, pty));
        }
        let mut init_kregs = BTreeMap::new();
        let mut init_kwidths = BTreeMap::new();
        for (i, p) in kfn.params.iter().enumerate() {
            let pty = mfn.param_types.get(i).copied().unwrap_or(MirType::Int);
            init_kregs.insert(p.clone(), canonical_param_bv(i, pty));
            init_kwidths.insert(p.clone(), if pty == MirType::Bool { 1 } else { 64 });
        }

        let status = match (
            eval_mir_block(
                mfn,
                0,
                init_mir,
                BTreeMap::new(),
                BvExpr::Const(0),
                &mir_fn_map,
                opts,
                0,
                0,
            ),
            eval_kir_block(
                kfn,
                &kfn.entry_lbl,
                init_kregs,
                init_kwidths,
                BTreeMap::new(),
                BvExpr::Const(0),
                &kir_fns,
                0,
                0,
            ),
        ) {
            (Ok(mir_out), Ok(kir_out)) => {
                if mir_out == kir_out {
                    KirTvStatus::ProvedEquivalent
                } else {
                    let uses_fp = mir_out.uses_fp() || kir_out.uses_fp();
                    let extra = format!(
                        "(define-fun mir_ret () (_ BitVec 64) {})\n\
                         (define-fun kir_ret () (_ BitVec 64) {})\n\
                         (define-fun mir_trap () (_ BitVec 64) {})\n\
                         (define-fun kir_trap () (_ BitVec 64) {})\n",
                        mir_out.val.to_smt_kova(),
                        kir_out.val.to_smt_kova(),
                        mir_out.trap.to_smt_kova(),
                        kir_out.trap.to_smt_kova(),
                    );
                    let ret_neq = if uses_fp && mfn.ret_mir_ty.is_float_like() {
                        "(not (bv64_eq_fp mir_ret kir_ret))".to_string()
                    } else {
                        "(not (= mir_ret kir_ret))".to_string()
                    };
                    let mut disjuncts = Vec::new();
                    if mir_out.trap != kir_out.trap {
                        disjuncts.push("(not (= mir_trap kir_trap))".to_string());
                    }
                    if mir_out.val != kir_out.val {
                        if mir_out.trap == BvExpr::Const(0) {
                            disjuncts.push(ret_neq);
                        } else {
                            disjuncts.push(format!(
                                "(and (= mir_trap #x0000000000000000) {})",
                                ret_neq
                            ));
                        }
                    }
                    let mut get_vals: Vec<String> = (0..mfn.params.len())
                        .map(|i| format!("arg_{}", i))
                        .collect();
                    get_vals.push("mir_ret".into());
                    get_vals.push("kir_ret".into());
                    get_vals.push("mir_trap".into());
                    get_vals.push("kir_trap".into());
                    run_z3_equivalence_query(
                        mfn.params.len(),
                        uses_fp,
                        &extra,
                        &disjuncts,
                        &get_vals.join(" "),
                    )?
                }
            }
            (Err(me), _) | (_, Err(me)) => {
                if let Some(loop_status) =
                    super::tv_loop_cutpoint::try_validate_kir_loop_cutpoint(
                        mfn,
                        kfn,
                        &mir_fn_map,
                        &kir_fns,
                        opts,
                    )?
                {
                    loop_status
                } else {
                    KirTvStatus::SkippedUnsupported { reason: me }
                }
            }
        };

        match &status {
            KirTvStatus::ProvedEquivalent => proved += 1,
            KirTvStatus::SkippedUnsupported { .. } => {
                skipped += 1;
                skip_breakdown.unsupported_ir += 1;
            }
            KirTvStatus::Mismatch { .. } => failed += 1,
            KirTvStatus::Unknown { .. } => unknown += 1,
        }
        results.push(KirTvFnResult {
            fn_name: mfn.name.clone(),
            kir_symbol: ksym,
            status,
        });
    }

    // Also formally validate all emitted `Bytes.read_u{16,32,64}_le` align-1 microkernels via `QF_ABV`.
    for mk_res in super::tv_bytes_mk::validate_bytes_read_le_microkernels(&kir_fns)? {
        recognized += 1;
        match &mk_res.status {
            KirTvStatus::ProvedEquivalent => proved += 1,
            KirTvStatus::SkippedUnsupported { .. } => {
                skipped += 1;
                skip_breakdown.unsupported_ir += 1;
            }
            KirTvStatus::Mismatch { .. } => failed += 1,
            KirTvStatus::Unknown { .. } => unknown += 1,
        }
        results.push(mk_res);
    }

    Ok(KirTranslationValidationReport {
        ok: failed == 0 && unknown == 0,
        recognized,
        proved,
        skipped,
        failed,
        unknown,
        skip_breakdown,
        functions: results,
    })
}

#[cfg(test)]
#[path = "translation_validation_tests.rs"]
mod tests;
