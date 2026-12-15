//! MIR symbolic segment & loop-header evaluators for unbounded loop inductive cutpoint TV.

use super::mir_eval::{
    TvMirCtx, compute_mir_binop_trap, compute_mir_unary_trap, encode_mir_fn_with_args,
};
use super::*;

pub(super) struct MirSegOut {
    pub(super) did_break: BvExpr,
    pub(super) loop_locals: Option<BTreeMap<String, BvExpr>>,
    pub(super) break_locals: Option<BTreeMap<String, BvExpr>>,
    pub(super) ret: Option<BvExpr>,
    pub(super) trap: BvExpr,
}

fn merge_opt_locals(
    cond: &BvExpr,
    lt: Option<BTreeMap<String, BvExpr>>,
    le: Option<BTreeMap<String, BvExpr>>,
) -> Option<BTreeMap<String, BvExpr>> {
    match (lt, le) {
        (Some(t), Some(e)) => {
            let mut merged = BTreeMap::new();
            for (k, vt) in t {
                let ve = e.get(&k).cloned().unwrap_or_else(|| vt.clone());
                if vt == ve {
                    merged.insert(k, vt);
                } else {
                    merged.insert(
                        k,
                        BvExpr::Ite(Box::new(cond.clone()), Box::new(vt), Box::new(ve)).simplify(),
                    );
                }
            }
            Some(merged)
        }
        (Some(t), None) => Some(t),
        (None, Some(e)) => Some(e),
        (None, None) => None,
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn eval_mir_until(
    f: &MirFunction,
    mir_ctx: &TvMirCtx<'_>,
    bb_idx: u32,
    stop_bb: Option<u32>,
    break_bb: Option<u32>,
    mut locals: BTreeMap<String, BvExpr>,
    mut vals: BTreeMap<MirVal, BvExpr>,
    records: &mut BTreeMap<i64, BTreeMap<String, BvExpr>>,
    enums: &mut BTreeMap<i64, (String, Vec<BvExpr>)>,
    next_rec_id: &mut i64,
    depth: usize,
) -> Result<MirSegOut, String> {
    if depth > 256 {
        return Err("cutpoint segment exceeded depth".into());
    }
    if stop_bb == Some(bb_idx) {
        return Ok(MirSegOut {
            did_break: BvExpr::Const(0),
            loop_locals: Some(locals),
            break_locals: None,
            ret: None,
            trap: BvExpr::Const(0),
        });
    }
    if break_bb == Some(bb_idx) {
        return Ok(MirSegOut {
            did_break: BvExpr::Const(1),
            loop_locals: None,
            break_locals: Some(locals),
            ret: None,
            trap: BvExpr::Const(0),
        });
    }
    let bb = f
        .blocks
        .iter()
        .find(|b| b.id.0 == bb_idx)
        .ok_or_else(|| format!("missing MIR block bb{}", bb_idx))?;
    let mut cur_trap = BvExpr::Const(0);

    for inst in &bb.insts {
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
                    .ok_or_else(|| format!("uninitialized MIR local `{}`", name))?;
                vals.insert(*dst, v);
            }
            MirInst::StoreLocal { name, val } => {
                let v = vals
                    .get(val)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR value {:?}", val))?;
                locals.insert(name.clone(), v);
            }
            MirInst::UnaryOp { dst, op, operand, ty } => {
                let v = vals
                    .get(operand)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR operand {:?}", operand))?;
                let is_fp = ty.is_float_like()
                    || f.val_types.get(operand).copied().is_some_and(MirType::is_float_like);
                if let Some(t) =
                    compute_mir_unary_trap(f, *dst, op.as_str(), &v, is_fp, mir_ctx.checked_overflow)
                {
                    cur_trap = bv_or_bool(cur_trap, t);
                }
                let res = match op.as_str() {
                    "-" | "Neg" if is_fp => BvExpr::FpNeg(Box::new(v)),
                    "-" | "Neg" => BvExpr::Neg(Box::new(v)),
                    "!" | "Not" => BvExpr::BoolNot(Box::new(v)),
                    "~" | "BitNot" => BvExpr::BitNot(Box::new(v)),
                    other => return Err(format!("unsupported MIR unary op `{}`", other)),
                };
                vals.insert(*dst, res);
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
                    .ok_or_else(|| format!("missing MIR lhs {:?}", lhs))?;
                let r = vals
                    .get(rhs)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR rhs {:?}", rhs))?;
                let is_fp = ty.is_float_like()
                    || f.val_types.get(lhs).copied().is_some_and(MirType::is_float_like)
                    || f.val_types.get(rhs).copied().is_some_and(MirType::is_float_like);
                if let Some(t) = compute_mir_binop_trap(
                    f,
                    *dst,
                    op.as_str(),
                    &l,
                    &r,
                    is_fp,
                    mir_ctx.checked_overflow,
                    *proved_no_overflow || f.proved_no_overflow_vals.contains(dst),
                    *proved_nonzero_div,
                ) {
                    cur_trap = bv_or_bool(cur_trap, t);
                }
                let res = if is_fp {
                    match op.as_str() {
                        "+" | "Add" => BvExpr::FpBin("fp.add", Box::new(l), Box::new(r)),
                        "-" | "Sub" => BvExpr::FpBin("fp.sub", Box::new(l), Box::new(r)),
                        "*" | "Mul" => BvExpr::FpBin("fp.mul", Box::new(l), Box::new(r)),
                        "/" | "Div" => BvExpr::FpBin("fp.div", Box::new(l), Box::new(r)),
                        "==" | "Eq" => BvExpr::FpCmp("oeq", Box::new(l), Box::new(r)),
                        "!=" | "Ne" => BvExpr::FpCmp("une", Box::new(l), Box::new(r)),
                        "<" | "Lt" => BvExpr::FpCmp("olt", Box::new(l), Box::new(r)),
                        "<=" | "Le" => BvExpr::FpCmp("ole", Box::new(l), Box::new(r)),
                        ">" | "Gt" => BvExpr::FpCmp("ogt", Box::new(l), Box::new(r)),
                        ">=" | "Ge" => BvExpr::FpCmp("oge", Box::new(l), Box::new(r)),
                        other => return Err(format!("unsupported MIR float binop `{}`", other)),
                    }
                } else {
                    match op.as_str() {
                        "+" | "Add" => BvExpr::Bin("bvadd", Box::new(l), Box::new(r)),
                        "-" | "Sub" => BvExpr::Bin("bvsub", Box::new(l), Box::new(r)),
                        "*" | "Mul" => BvExpr::Bin("bvmul", Box::new(l), Box::new(r)),
                        "/" | "Div" => BvExpr::Bin("bvsdiv", Box::new(l), Box::new(r)),
                        "UDiv" => BvExpr::Bin("bvudiv", Box::new(l), Box::new(r)),
                        "%" | "Mod" => BvExpr::Bin("bvsrem", Box::new(l), Box::new(r)),
                        "UMod" => BvExpr::Bin("bvurem", Box::new(l), Box::new(r)),
                        "&" | "BitAnd" => BvExpr::Bin("bvand", Box::new(l), Box::new(r)),
                        "|" | "BitOr" => BvExpr::Bin("bvor", Box::new(l), Box::new(r)),
                        "^" | "BitXor" => BvExpr::Bin("bvxor", Box::new(l), Box::new(r)),
                        "<<" | "Shl" => BvExpr::Bin("bvshl", Box::new(l), Box::new(r)),
                        ">>" | "Shr" => BvExpr::Bin("bvashr", Box::new(l), Box::new(r)),
                        "UShr" => BvExpr::Bin("bvlshr", Box::new(l), Box::new(r)),
                        "==" | "Eq" => BvExpr::Cmp("eq", Box::new(l), Box::new(r)),
                        "!=" | "Ne" => BvExpr::Cmp("ne", Box::new(l), Box::new(r)),
                        "<" | "Lt" => BvExpr::Cmp("bvslt", Box::new(l), Box::new(r)),
                        "<=" | "Le" => BvExpr::Cmp("bvsle", Box::new(l), Box::new(r)),
                        ">" | "Gt" => BvExpr::Cmp("bvsgt", Box::new(l), Box::new(r)),
                        ">=" | "Ge" => BvExpr::Cmp("bvsge", Box::new(l), Box::new(r)),
                        "ULt" => BvExpr::Cmp("bvult", Box::new(l), Box::new(r)),
                        "ULe" => BvExpr::Cmp("bvule", Box::new(l), Box::new(r)),
                        "UGt" => BvExpr::Cmp("bvugt", Box::new(l), Box::new(r)),
                        "UGe" => BvExpr::Cmp("bvuge", Box::new(l), Box::new(r)),
                        "&&" | "And" => BvExpr::Ite(
                            Box::new(l),
                            Box::new(BvExpr::Cmp("ne", Box::new(r), Box::new(BvExpr::Const(0)))),
                            Box::new(BvExpr::Const(0)),
                        ),
                        "||" | "Or" => BvExpr::Ite(
                            Box::new(l),
                            Box::new(BvExpr::Const(1)),
                            Box::new(BvExpr::Cmp("ne", Box::new(r), Box::new(BvExpr::Const(0)))),
                        ),
                        other => return Err(format!("unsupported MIR binop `{}`", other)),
                    }
                };
                vals.insert(*dst, res.simplify());
            }
            MirInst::CastInt { dst, operand, bits, signed } => {
                let v = vals
                    .get(operand)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR cast operand {:?}", operand))?;
                vals.insert(
                    *dst,
                    BvExpr::CastInt {
                        expr: Box::new(v),
                        bits: *bits,
                        signed: *signed,
                    }
                    .simplify(),
                );
            }
            MirInst::AllocRecord { dst, fields, .. } => {
                let mut fmap = BTreeMap::new();
                for (fname, fval) in fields {
                    let v = vals
                        .get(fval)
                        .cloned()
                        .ok_or_else(|| format!("missing MIR record field val {:?}", fval))?;
                    fmap.insert(fname.clone(), v.simplify());
                }
                let rid = *next_rec_id;
                *next_rec_id = next_rec_id.wrapping_sub(1);
                records.insert(rid, fmap);
                vals.insert(*dst, BvExpr::Const(rid));
            }
            MirInst::FieldLoad { dst, target, field, .. } => {
                let tv = vals.get(target).cloned().ok_or("missing field target")?.simplify();
                let BvExpr::Const(rid) = tv else {
                    return Err("symbolic record in cutpoint FieldLoad".into());
                };
                let fval = records
                    .get(&rid)
                    .and_then(|m| m.get(field))
                    .cloned()
                    .ok_or_else(|| format!("missing MIR record field `{}`", field))?;
                vals.insert(*dst, fval);
            }
            MirInst::FieldStore { dst, target, field, val } => {
                let tv = vals.get(target).cloned().ok_or("missing field target")?.simplify();
                let BvExpr::Const(rid) = tv else {
                    return Err("symbolic record in cutpoint FieldStore".into());
                };
                let nv = vals.get(val).cloned().ok_or("missing field val")?.simplify();
                let mut fmap = records.get(&rid).cloned().ok_or("missing MIR record")?;
                fmap.insert(field.clone(), nv);
                let new_rid = *next_rec_id;
                *next_rec_id = next_rec_id.wrapping_sub(1);
                records.insert(new_rid, fmap);
                vals.insert(*dst, BvExpr::Const(new_rid));
            }
            MirInst::AllocEnum { dst, variant, fields, .. } => {
                let mut fvals = Vec::with_capacity(fields.len());
                for fv in fields {
                    let v = vals
                        .get(fv)
                        .cloned()
                        .ok_or_else(|| format!("missing MIR enum field val {:?}", fv))?;
                    fvals.push(v.simplify());
                }
                let eid = *next_rec_id;
                *next_rec_id = next_rec_id.wrapping_sub(1);
                enums.insert(eid, (variant.clone(), fvals));
                vals.insert(*dst, BvExpr::Const(eid));
            }
            MirInst::EnumTagEq { dst, target, variant } => {
                let tv = vals
                    .get(target)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR enum target {:?}", target))?
                    .simplify();
                let BvExpr::Const(eid) = tv else {
                    return Err("symbolic enum handle in EnumTagEq".into());
                };
                let (actual_var, _) = enums
                    .get(&eid)
                    .ok_or_else(|| format!("missing MIR enum handle {}", eid))?;
                let matched = actual_var == variant
                    || actual_var.rsplit('.').next() == Some(variant.as_str())
                    || variant.rsplit('.').next() == Some(actual_var.as_str());
                vals.insert(*dst, BvExpr::Const(if matched { 1 } else { 0 }));
            }
            MirInst::EnumFieldLoad { dst, target, index, .. } => {
                let tv = vals
                    .get(target)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR enum field target {:?}", target))?
                    .simplify();
                let BvExpr::Const(eid) = tv else {
                    return Err("symbolic enum handle in EnumFieldLoad".into());
                };
                let fval = enums
                    .get(&eid)
                    .and_then(|(_, fs)| fs.get(*index))
                    .cloned()
                    .ok_or_else(|| format!("missing MIR enum payload slot {}", index))?;
                vals.insert(*dst, fval);
            }
            MirInst::AllocTuple { dst, elems } => {
                let mut fvals = Vec::with_capacity(elems.len());
                for ev in elems {
                    let v = vals
                        .get(ev)
                        .cloned()
                        .ok_or_else(|| format!("missing MIR tuple elem {:?}", ev))?;
                    fvals.push(v.simplify());
                }
                let tid = *next_rec_id;
                *next_rec_id = next_rec_id.wrapping_sub(1);
                enums.insert(tid, ("__Tuple".into(), fvals));
                vals.insert(*dst, BvExpr::Const(tid));
            }
            MirInst::TupleLoad { dst, target, index, .. } => {
                let tv = vals
                    .get(target)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR tuple target {:?}", target))?
                    .simplify();
                let BvExpr::Const(tid) = tv else {
                    return Err("symbolic tuple handle in TupleLoad".into());
                };
                let fval = enums
                    .get(&tid)
                    .and_then(|(_, fs)| fs.get(*index))
                    .cloned()
                    .ok_or_else(|| format!("missing MIR tuple slot {}", index))?;
                vals.insert(*dst, fval);
            }
            MirInst::AllocList { dst, elems } => {
                let mut fvals = Vec::with_capacity(elems.len());
                for ev in elems {
                    let v = vals
                        .get(ev)
                        .cloned()
                        .ok_or_else(|| format!("missing MIR list elem {:?}", ev))?;
                    fvals.push(v.simplify());
                }
                let lid = *next_rec_id;
                *next_rec_id = next_rec_id.wrapping_sub(1);
                enums.insert(lid, ("__List".into(), fvals));
                vals.insert(*dst, BvExpr::Const(lid));
            }
            MirInst::LoadIndex { dst, target, index, .. } => {
                let tv = vals
                    .get(target)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR list target {:?}", target))?
                    .simplify();
                let iv = vals
                    .get(index)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR list index {:?}", index))?
                    .simplify();
                let BvExpr::Const(lid) = tv else {
                    return Err("symbolic list handle in LoadIndex".into());
                };
                let elems = enums
                    .get(&lid)
                    .map(|(_, fs)| fs)
                    .ok_or_else(|| format!("missing MIR list handle {}", lid))?;
                if elems.is_empty() {
                    return Err("LoadIndex on empty list".into());
                }
                let res = if let BvExpr::Const(k) = iv {
                    let ku = usize::try_from(k).map_err(|_| format!("negative LoadIndex {}", k))?;
                    elems
                        .get(ku)
                        .cloned()
                        .ok_or_else(|| format!("out-of-bounds LoadIndex {}", k))?
                } else {
                    let mut acc = elems[elems.len() - 1].clone();
                    for idx_i in (0..elems.len() - 1).rev() {
                        let cond = BvExpr::Cmp("eq", Box::new(iv.clone()), Box::new(BvExpr::Const(idx_i as i64)));
                        acc = BvExpr::Ite(Box::new(cond), Box::new(elems[idx_i].clone()), Box::new(acc)).simplify();
                    }
                    acc
                };
                vals.insert(*dst, res);
            }
            MirInst::StoreIndex { target, index, val, .. } => {
                let tv = locals
                    .get(target)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR list local `{}`", target))?
                    .simplify();
                let iv = vals
                    .get(index)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR StoreIndex idx {:?}", index))?
                    .simplify();
                let nv = vals
                    .get(val)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR StoreIndex val {:?}", val))?
                    .simplify();
                let BvExpr::Const(lid) = tv else {
                    return Err("symbolic list handle in StoreIndex".into());
                };
                let mut elems = enums
                    .get(&lid)
                    .map(|(_, fs)| fs.clone())
                    .ok_or_else(|| format!("missing MIR list handle {}", lid))?;
                if let BvExpr::Const(k) = iv {
                    let ku = usize::try_from(k).map_err(|_| format!("negative StoreIndex {}", k))?;
                    if ku >= elems.len() {
                        return Err(format!("out-of-bounds StoreIndex {}", k));
                    }
                    elems[ku] = nv;
                } else {
                    for (idx_i, slot) in elems.iter_mut().enumerate() {
                        let cond = BvExpr::Cmp("eq", Box::new(iv.clone()), Box::new(BvExpr::Const(idx_i as i64)));
                        *slot = BvExpr::Ite(Box::new(cond), Box::new(nv.clone()), Box::new(slot.clone())).simplify();
                    }
                }
                let new_lid = *next_rec_id;
                *next_rec_id = next_rec_id.wrapping_sub(1);
                enums.insert(new_lid, ("__List".into(), elems));
                locals.insert(target.clone(), BvExpr::Const(new_lid));
            }
            MirInst::Call { dst, callee, args, .. } => {
                if callee == "len" && args.len() == 1 {
                    let tv = vals
                        .get(&args[0])
                        .cloned()
                        .ok_or_else(|| "missing MIR len() arg".to_string())?
                        .simplify();
                    if let BvExpr::Const(lid) = tv {
                        if let Some((_, fs)) = enums.get(&lid) {
                            vals.insert(*dst, BvExpr::Const(fs.len() as i64));
                            continue;
                        }
                    }
                }
                if matches!(callee.as_str(), "wrapping_add" | "wrapping_sub" | "wrapping_mul")
                    && args.len() == 2
                {
                    let a = vals
                        .get(&args[0])
                        .cloned()
                        .ok_or_else(|| format!("missing MIR {} lhs arg", callee))?
                        .simplify();
                    let b = vals
                        .get(&args[1])
                        .cloned()
                        .ok_or_else(|| format!("missing MIR {} rhs arg", callee))?
                        .simplify();
                    let op = match callee.as_str() {
                        "wrapping_add" => "bvadd",
                        "wrapping_sub" => "bvsub",
                        _ => "bvmul",
                    };
                    let raw = BvExpr::Bin(op, Box::new(a), Box::new(b));
                    let (bits, signed) = f
                        .val_int_widths
                        .get(dst)
                        .or_else(|| f.val_int_widths.get(&args[0]))
                        .copied()
                        .unwrap_or((64, true));
                    let res = if bits < 64 {
                        BvExpr::CastInt {
                            expr: Box::new(raw),
                            bits,
                            signed,
                        }
                        .simplify()
                    } else {
                        raw.simplify()
                    };
                    vals.insert(*dst, res);
                    continue;
                }
                if callee == "push" && args.len() == 2 {
                    let tv = vals
                        .get(&args[0])
                        .cloned()
                        .ok_or_else(|| "missing MIR push() list arg".to_string())?
                        .simplify();
                    let nv = vals
                        .get(&args[1])
                        .cloned()
                        .ok_or_else(|| "missing MIR push() val arg".to_string())?
                        .simplify();
                    if let BvExpr::Const(lid) = tv {
                        if let Some((_, fs)) = enums.get(&lid).cloned() {
                            let mut nfs = fs;
                            nfs.push(nv);
                            let new_lid = *next_rec_id;
                            *next_rec_id = next_rec_id.wrapping_sub(1);
                            enums.insert(new_lid, ("__List".into(), nfs));
                            vals.insert(*dst, BvExpr::Const(new_lid));
                            continue;
                        }
                    }
                }
                let Some(callee_fn) = mir_ctx.fns.get(callee.as_str()).copied() else {
                    return Err(format!("unsupported MIR call `{}` in cutpoint segment", callee));
                };
                let mut eval_args = Vec::with_capacity(args.len());
                for a in args {
                    eval_args.push(vals.get(a).cloned().ok_or("missing MIR call arg")?.simplify());
                }
                let (res, callee_trap) = encode_mir_fn_with_args(callee_fn, mir_ctx, &eval_args, 1)?;
                cur_trap = bv_or_bool(cur_trap, callee_trap);
                vals.insert(*dst, res.simplify());
            }
            MirInst::RcMove { .. } | MirInst::DropLocal { .. } => {}
            _ => return Err("unsupported MIR instruction in cutpoint segment".into()),
        }
    }

    match &bb.term {
        MirTerminator::Return(v) => {
            if stop_bb.is_some() || break_bb.is_some() {
                return Err("early return inside cutpoint segment".into());
            }
            let r = match v {
                Some(mv) => vals
                    .get(mv)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR return {:?}", mv))?,
                None => BvExpr::Const(0),
            };
            Ok(MirSegOut {
                did_break: BvExpr::Const(0),
                loop_locals: Some(locals),
                break_locals: None,
                ret: Some(r.simplify()),
                trap: cur_trap,
            })
        }
        MirTerminator::Jump { target, args } => {
            if !args.is_empty() {
                return Err("non-empty jump args in cutpoint segment".into());
            }
            let mut out = eval_mir_until(
                f,
                mir_ctx,
                target.0,
                stop_bb,
                break_bb,
                locals,
                vals,
                records,
                enums,
                next_rec_id,
                depth + 1,
            )?;
            out.trap = bv_or_bool(cur_trap, out.trap);
            Ok(out)
        }
        MirTerminator::Branch {
            cond,
            then_bb,
            then_args,
            else_bb,
            else_args,
        } => {
            if !then_args.is_empty() || !else_args.is_empty() {
                return Err("non-empty branch args in cutpoint segment".into());
            }
            let c = vals
                .get(cond)
                .cloned()
                .ok_or_else(|| format!("missing MIR branch cond {:?}", cond))?
                .simplify();
            if let BvExpr::Const(v) = c {
                let tgt = if v != 0 { then_bb.0 } else { else_bb.0 };
                let mut out = eval_mir_until(
                    f,
                    mir_ctx,
                    tgt,
                    stop_bb,
                    break_bb,
                    locals,
                    vals,
                    records,
                    enums,
                    next_rec_id,
                    depth + 1,
                )?;
                out.trap = bv_or_bool(cur_trap, out.trap);
                return Ok(out);
            }
            let ot = eval_mir_until(
                f,
                mir_ctx,
                then_bb.0,
                stop_bb,
                break_bb,
                locals.clone(),
                vals.clone(),
                records,
                enums,
                next_rec_id,
                depth + 1,
            )?;
            let oe = eval_mir_until(
                f,
                mir_ctx,
                else_bb.0,
                stop_bb,
                break_bb,
                locals,
                vals,
                records,
                enums,
                next_rec_id,
                depth + 1,
            )?;
            let did_break = if ot.did_break == oe.did_break {
                ot.did_break
            } else {
                BvExpr::Ite(Box::new(c.clone()), Box::new(ot.did_break), Box::new(oe.did_break))
                    .simplify()
            };
            let loop_locals = merge_opt_locals(&c, ot.loop_locals, oe.loop_locals);
            let break_locals = merge_opt_locals(&c, ot.break_locals, oe.break_locals);
            let branch_trap = if ot.trap == oe.trap {
                ot.trap
            } else {
                BvExpr::Ite(Box::new(c.clone()), Box::new(ot.trap), Box::new(oe.trap))
                    .simplify_shallow()
            };
            let ret = match (ot.ret, oe.ret) {
                (Some(a), Some(b)) => Some(BvExpr::Ite(Box::new(c), Box::new(a), Box::new(b)).simplify()),
                (None, None) => None,
                _ => return Err("mismatched return/continue branch in cutpoint segment".into()),
            };
            Ok(MirSegOut {
                did_break,
                loop_locals,
                break_locals,
                ret,
                trap: bv_or_bool(cur_trap, branch_trap),
            })
        }
        _ => Err("unsupported MIR terminator in cutpoint segment".into()),
    }
}

pub(super) fn eval_mir_header_cond(
    f: &MirFunction,
    mir_ctx: &TvMirCtx<'_>,
    hdr_bb: u32,
    locals: &BTreeMap<String, BvExpr>,
) -> Result<(BvExpr, BvExpr, u32, u32), String> {
    let bb = f
        .blocks
        .iter()
        .find(|b| b.id.0 == hdr_bb)
        .ok_or_else(|| format!("missing MIR header bb{}", hdr_bb))?;
    let mut vals: BTreeMap<MirVal, BvExpr> = BTreeMap::new();
    let mut cur_trap = BvExpr::Const(0);
    for inst in &bb.insts {
        match inst {
            MirInst::ConstInt { dst, val } => { vals.insert(*dst, BvExpr::Const(*val)); }
            MirInst::ConstFloat { dst, val } => { vals.insert(*dst, BvExpr::Const(val.to_bits() as i64)); }
            MirInst::ConstBool { dst, val } => { vals.insert(*dst, BvExpr::Const(if *val { 1 } else { 0 })); }
            MirInst::LoadLocal { dst, name, .. } => {
                let v = locals.get(name).cloned().ok_or_else(|| format!("missing local `{}`", name))?;
                vals.insert(*dst, v);
            }
            MirInst::UnaryOp { dst, op, operand, ty } => {
                let v = vals.get(operand).cloned().ok_or("missing operand")?;
                let is_fp = ty.is_float_like()
                    || f.val_types.get(operand).copied().is_some_and(MirType::is_float_like);
                if let Some(t) =
                    compute_mir_unary_trap(f, *dst, op.as_str(), &v, is_fp, mir_ctx.checked_overflow)
                {
                    cur_trap = bv_or_bool(cur_trap, t);
                }
                let r = match op.as_str() {
                    "-" | "Neg" if is_fp => BvExpr::FpNeg(Box::new(v)),
                    "-" | "Neg" => BvExpr::Neg(Box::new(v)),
                    "!" | "Not" => BvExpr::BoolNot(Box::new(v)),
                    "~" | "BitNot" => BvExpr::BitNot(Box::new(v)),
                    _ => return Err("unsupported header unary op".into()),
                };
                vals.insert(*dst, r.simplify());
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
                let l = vals.get(lhs).cloned().ok_or("missing lhs")?;
                let r = vals.get(rhs).cloned().ok_or("missing rhs")?;
                let is_fp = ty.is_float_like()
                    || f.val_types.get(lhs).copied().is_some_and(MirType::is_float_like)
                    || f.val_types.get(rhs).copied().is_some_and(MirType::is_float_like);
                if let Some(t) = compute_mir_binop_trap(
                    f,
                    *dst,
                    op.as_str(),
                    &l,
                    &r,
                    is_fp,
                    mir_ctx.checked_overflow,
                    *proved_no_overflow || f.proved_no_overflow_vals.contains(dst),
                    *proved_nonzero_div,
                ) {
                    cur_trap = bv_or_bool(cur_trap, t);
                }
                let res = if is_fp {
                    match op.as_str() {
                        "+" | "Add" => BvExpr::FpBin("fp.add", Box::new(l), Box::new(r)),
                        "-" | "Sub" => BvExpr::FpBin("fp.sub", Box::new(l), Box::new(r)),
                        "*" | "Mul" => BvExpr::FpBin("fp.mul", Box::new(l), Box::new(r)),
                        "/" | "Div" => BvExpr::FpBin("fp.div", Box::new(l), Box::new(r)),
                        "==" | "Eq" => BvExpr::FpCmp("oeq", Box::new(l), Box::new(r)),
                        "!=" | "Ne" => BvExpr::FpCmp("une", Box::new(l), Box::new(r)),
                        "<" | "Lt" => BvExpr::FpCmp("olt", Box::new(l), Box::new(r)),
                        "<=" | "Le" => BvExpr::FpCmp("ole", Box::new(l), Box::new(r)),
                        ">" | "Gt" => BvExpr::FpCmp("ogt", Box::new(l), Box::new(r)),
                        ">=" | "Ge" => BvExpr::FpCmp("oge", Box::new(l), Box::new(r)),
                        _ => return Err("unsupported header float binop".into()),
                    }
                } else {
                    match op.as_str() {
                        "+" | "Add" => BvExpr::Bin("bvadd", Box::new(l), Box::new(r)),
                        "-" | "Sub" => BvExpr::Bin("bvsub", Box::new(l), Box::new(r)),
                        "*" | "Mul" => BvExpr::Bin("bvmul", Box::new(l), Box::new(r)),
                        "&" | "BitAnd" => BvExpr::Bin("bvand", Box::new(l), Box::new(r)),
                        "|" | "BitOr" => BvExpr::Bin("bvor", Box::new(l), Box::new(r)),
                        "^" | "BitXor" => BvExpr::Bin("bvxor", Box::new(l), Box::new(r)),
                        "==" | "Eq" => BvExpr::Cmp("eq", Box::new(l), Box::new(r)),
                        "!=" | "Ne" => BvExpr::Cmp("ne", Box::new(l), Box::new(r)),
                        "<" | "Lt" => BvExpr::Cmp("bvslt", Box::new(l), Box::new(r)),
                        "<=" | "Le" => BvExpr::Cmp("bvsle", Box::new(l), Box::new(r)),
                        ">" | "Gt" => BvExpr::Cmp("bvsgt", Box::new(l), Box::new(r)),
                        ">=" | "Ge" => BvExpr::Cmp("bvsge", Box::new(l), Box::new(r)),
                        _ => return Err("unsupported header binop".into()),
                    }
                };
                vals.insert(*dst, res.simplify());
            }
            _ => return Err("unsupported instruction in MIR loop header".into()),
        }
    }
    match &bb.term {
        MirTerminator::Branch { cond, then_bb, else_bb, .. } => {
            let c = vals.get(cond).cloned().ok_or("missing header cond")?.simplify();
            Ok((c, cur_trap, then_bb.0, else_bb.0))
        }
        _ => Err("MIR loop header does not end in Branch".into()),
    }
}

fn subst_bv_param(expr: &BvExpr, target_idx: usize, rep: &BvExpr) -> BvExpr {
    match expr {
        BvExpr::Param(i) if *i == target_idx => rep.clone(),
        BvExpr::Param(i) => BvExpr::Param(*i),
        BvExpr::Const(k) => BvExpr::Const(*k),
        BvExpr::SymAddr(s) => BvExpr::SymAddr(s.clone()),
        BvExpr::HeapHandle(h) => BvExpr::HeapHandle(*h),
        BvExpr::Neg(a) => BvExpr::Neg(Box::new(subst_bv_param(a, target_idx, rep))),
        BvExpr::BitNot(a) => BvExpr::BitNot(Box::new(subst_bv_param(a, target_idx, rep))),
        BvExpr::BoolNot(a) => BvExpr::BoolNot(Box::new(subst_bv_param(a, target_idx, rep))),
        BvExpr::Bin(op, a, b) => BvExpr::Bin(
            op,
            Box::new(subst_bv_param(a, target_idx, rep)),
            Box::new(subst_bv_param(b, target_idx, rep)),
        ),
        BvExpr::Cmp(op, a, b) => BvExpr::Cmp(
            op,
            Box::new(subst_bv_param(a, target_idx, rep)),
            Box::new(subst_bv_param(b, target_idx, rep)),
        ),
        BvExpr::Ite(c, t, e) => BvExpr::Ite(
            Box::new(subst_bv_param(c, target_idx, rep)),
            Box::new(subst_bv_param(t, target_idx, rep)),
            Box::new(subst_bv_param(e, target_idx, rep)),
        ),
        BvExpr::CastInt { expr, bits, signed } => BvExpr::CastInt {
            expr: Box::new(subst_bv_param(expr, target_idx, rep)),
            bits: *bits,
            signed: *signed,
        },
        BvExpr::FpNeg(a) => BvExpr::FpNeg(Box::new(subst_bv_param(a, target_idx, rep))),
        BvExpr::FpBin(op, a, b) => BvExpr::FpBin(
            op,
            Box::new(subst_bv_param(a, target_idx, rep)),
            Box::new(subst_bv_param(b, target_idx, rep)),
        ),
        BvExpr::FpCmp(op, a, b) => BvExpr::FpCmp(
            op,
            Box::new(subst_bv_param(a, target_idx, rep)),
            Box::new(subst_bv_param(b, target_idx, rep)),
        ),
        BvExpr::AddOverflow { lhs, rhs, bits, signed } => BvExpr::AddOverflow {
            lhs: Box::new(subst_bv_param(lhs, target_idx, rep)),
            rhs: Box::new(subst_bv_param(rhs, target_idx, rep)),
            bits: *bits,
            signed: *signed,
        },
        BvExpr::SubOverflow { lhs, rhs, bits, signed } => BvExpr::SubOverflow {
            lhs: Box::new(subst_bv_param(lhs, target_idx, rep)),
            rhs: Box::new(subst_bv_param(rhs, target_idx, rep)),
            bits: *bits,
            signed: *signed,
        },
        BvExpr::MulOverflow { lhs, rhs, signed } => BvExpr::MulOverflow {
            lhs: Box::new(subst_bv_param(lhs, target_idx, rep)),
            rhs: Box::new(subst_bv_param(rhs, target_idx, rep)),
            signed: *signed,
        },
        BvExpr::SignedRangeOverflow { expr, bits } => BvExpr::SignedRangeOverflow {
            expr: Box::new(subst_bv_param(expr, target_idx, rep)),
            bits: *bits,
        },
        BvExpr::Trunc65To64(w) => {
            BvExpr::Trunc65To64(Box::new(subst_bv65_param(w, target_idx, rep)))
        }
        BvExpr::Bit64Of65(w) => {
            BvExpr::Bit64Of65(Box::new(subst_bv65_param(w, target_idx, rep)))
        }
    }
}

fn subst_bv65_param(w: &Bv65Expr, target_idx: usize, rep: &BvExpr) -> Bv65Expr {
    match w {
        Bv65Expr::Const(v) => Bv65Expr::Const(*v),
        Bv65Expr::Zext64(e) => Bv65Expr::Zext64(Box::new(subst_bv_param(e, target_idx, rep))),
        Bv65Expr::Sext64(e) => Bv65Expr::Sext64(Box::new(subst_bv_param(e, target_idx, rep))),
        Bv65Expr::Bin(op, a, b) => Bv65Expr::Bin(
            op,
            Box::new(subst_bv65_param(a, target_idx, rep)),
            Box::new(subst_bv65_param(b, target_idx, rep)),
        ),
    }
}

/// Sound mathematical induction proof (`QF_BV`) validating that a straight-line closed-form
/// Post-Opt LLVM expression `(post_bv(n), post_trap(n))` (e.g. LLVM `-O2` SCEV loop collapse)
/// is bit-for-bit equivalent to a counted single-loop MIR function `mfn(n)` across all `2^64`
/// inputs satisfying `fn_requires`.
///
/// Discharges ALL 5 exact obligations simultaneously in Z3:
/// 0. `@llvm.assume` / UB obligations hold under `fn_requires`.
/// 1. Zero-trip / pre-header-trap base: `(mir_pre_trap || mir_hdr_trap(init) || !mir_cond(init))`
///    implies `mir_total_trap <=> post_trap` and `!post_trap => mir_exit(init) == post_bv(n)`.
/// 2. Loop-entering base (`k = 0`): `!mir_pre_trap && !mir_hdr_trap(init) && mir_cond(init)`
///    implies `0 <s n`, `init[i] == 0`, and `init[acc] == post_bv(0)`.
/// 3. Inductive step (`0 <=s k <s n`, state `i = k, acc = post_bv(k)`): header & body do not trap,
///    guard holds, `next[i] == k + 1`, and `next[acc] == post_bv(k + 1)`.
/// 4. Loop exit (`0 <s n`, state `i = n, acc = post_bv(n)`): header & exit do not trap,
///    guard is false, `!post_trap(n)`, and `mir_exit(n, post_bv(n)) == post_bv(n)`.
pub(super) fn try_validate_closed_form_loop_equivalence(
    mfn: &MirFunction,
    mir_ctx: &TvMirCtx<'_>,
    post_bv: &BvExpr,
    post_trap: &BvExpr,
    post_assume_checks: &[BvExpr],
    fn_requires: &[BvExpr],
) -> Result<Option<TvStatus>, String> {
    if mfn.params.len() != 1
        || !mfn.param_types[0].is_int_like()
        || !(mfn.ret_mir_ty.is_int_like() || mfn.ret_mir_ty == MirType::Bool)
        || mfn.blocks.is_empty()
    {
        return Ok(None);
    }
    let mut mir_headers: Vec<u32> = Vec::new();
    for bb in &mfn.blocks {
        let targets: Vec<u32> = match &bb.term {
            MirTerminator::Jump { target, .. } => vec![target.0],
            MirTerminator::Branch { then_bb, else_bb, .. } => vec![then_bb.0, else_bb.0],
            _ => vec![],
        };
        for t in targets {
            if t <= bb.id.0 && !mir_headers.contains(&t) {
                mir_headers.push(t);
            }
        }
    }
    if mir_headers.len() != 1 {
        return Ok(None);
    }
    let mir_hdr = mir_headers[0];

    let mut init_locals = BTreeMap::new();
    init_locals.insert(mfn.params[0].0.clone(), BvExpr::Param(0));
    let mut r1 = BTreeMap::new();
    let mut e1 = BTreeMap::new();
    let mut rid1 = -0x7000_0000_0000_0001i64;
    let Ok(MirSegOut {
        loop_locals: Some(mir_pre),
        ret: None,
        trap: mir_pre_trap,
        ..
    }) = eval_mir_until(
        mfn, mir_ctx, 0, Some(mir_hdr), None, init_locals, BTreeMap::new(), &mut r1, &mut e1, &mut rid1, 0,
    ) else {
        return Ok(None);
    };

    // Identify the two loop-carried variables `(idx_var, acc_var)` (excluding the read-only param `n`).
    let param_name = &mfn.params[0].0;
    let non_param_vars: Vec<String> = mir_pre
        .keys()
        .filter(|k| *k != param_name)
        .cloned()
        .collect();
    if non_param_vars.len() != 2 {
        return Ok(None);
    }

    // Evaluate initial header & zero-trip exit directly from `mir_pre`.
    let Ok((mir_init_cond, mir_init_hdr_trap, mir_body_bb, mir_exit_bb)) =
        eval_mir_header_cond(mfn, mir_ctx, mir_hdr, &mir_pre)
    else {
        return Ok(None);
    };
    let mut r_zi = BTreeMap::new();
    let mut e_zi = BTreeMap::new();
    let mut rid_zi = -0x7000_0000_0000_0001i64;
    let Ok(MirSegOut {
        ret: Some(mir_init_exit),
        trap: mir_init_exit_trap,
        ..
    }) = eval_mir_until(
        mfn, mir_ctx, mir_exit_bb, None, None, mir_pre.clone(), BTreeMap::new(), &mut r_zi, &mut e_zi, &mut rid_zi, 0,
    ) else {
        return Ok(None);
    };

    // Try both assignments of `(idx_var, acc_var)` among the two loop-carried locals.
    let f_zero = subst_bv_param(post_bv, 0, &BvExpr::Const(0)).simplify();
    let k_sym = BvExpr::Param(1);
    let f_k = subst_bv_param(post_bv, 0, &k_sym).simplify();
    let k_plus_1 = BvExpr::Bin("bvadd", Box::new(k_sym.clone()), Box::new(BvExpr::Const(1)));
    let f_k_plus_1 = subst_bv_param(post_bv, 0, &k_plus_1).simplify();
    let f_n = post_bv.clone().simplify();
    let n_sym = BvExpr::Param(0);

    let mut last_failure: Option<TvStatus> = None;
    for (idx_var, acc_var) in [
        (&non_param_vars[0], &non_param_vars[1]),
        (&non_param_vars[1], &non_param_vars[0]),
    ] {
        if mir_pre.get(idx_var).cloned().map(BvExpr::simplify) != Some(BvExpr::Const(0)) {
            continue;
        }
        let mut step_state = BTreeMap::new();
        step_state.insert(param_name.clone(), n_sym.clone());
        step_state.insert(idx_var.clone(), k_sym.clone());
        step_state.insert(acc_var.clone(), f_k.clone());

        let Ok((step_cond, step_hdr_trap, _, _)) =
            eval_mir_header_cond(mfn, mir_ctx, mir_hdr, &step_state)
        else {
            continue;
        };
        let mut r_st = BTreeMap::new();
        let mut e_st = BTreeMap::new();
        let mut rid_st = -0x7000_0000_0000_0001i64;
        let Ok(step_out) = eval_mir_until(
            mfn,
            mir_ctx,
            mir_body_bb,
            Some(mir_hdr),
            Some(mir_exit_bb),
            step_state,
            BTreeMap::new(),
            &mut r_st,
            &mut e_st,
            &mut rid_st,
            0,
        ) else {
            continue;
        };
        if step_out.ret.is_some() || step_out.did_break != BvExpr::Const(0) {
            continue;
        }
        let Some(step_next) = step_out.loop_locals else {
            continue;
        };
        let (Some(next_i), Some(next_acc)) = (step_next.get(idx_var), step_next.get(acc_var)) else {
            continue;
        };
        if step_next.get(param_name) != Some(&n_sym) {
            continue;
        }

        let mut exit_state = BTreeMap::new();
        exit_state.insert(param_name.clone(), n_sym.clone());
        exit_state.insert(idx_var.clone(), n_sym.clone());
        exit_state.insert(acc_var.clone(), f_n.clone());
        let Ok((exit_cond, exit_hdr_trap, _, _)) =
            eval_mir_header_cond(mfn, mir_ctx, mir_hdr, &exit_state)
        else {
            continue;
        };
        let mut r_ex = BTreeMap::new();
        let mut e_ex = BTreeMap::new();
        let mut rid_ex = -0x7000_0000_0000_0001i64;
        let Ok(MirSegOut {
            ret: Some(exit_ret),
            trap: exit_trap,
            ..
        }) = eval_mir_until(
            mfn, mir_ctx, mir_exit_bb, None, None, exit_state, BTreeMap::new(), &mut r_ex, &mut e_ex, &mut rid_ex, 0,
        ) else {
            continue;
        };

        let init_acc = mir_pre.get(acc_var).cloned().unwrap_or(BvExpr::Const(0));
        let mir_zero_trip_trap = bv_or_bool(
            mir_pre_trap.clone(),
            bv_or_bool(mir_init_hdr_trap.clone(), mir_init_exit_trap.clone()),
        );
        let uses_fp = post_bv.uses_fp()
            || post_trap.uses_fp()
            || mir_init_exit.uses_fp()
            || next_acc.uses_fp()
            || exit_ret.uses_fp()
            || post_assume_checks.iter().any(|c| c.uses_fp())
            || fn_requires.iter().any(|r| r.uses_fp());
        let mut smt = String::new();
        smt.push_str(if uses_fp { "(set-logic QF_FPBV)\n" } else { "(set-logic QF_BV)\n" });
        smt.push_str("(declare-const arg_0 (_ BitVec 64))\n");
        smt.push_str("(declare-const arg_1 (_ BitVec 64))\n");
        match mfn.params[0].1.as_str() {
            "Int8" => smt.push_str("(assert (= arg_0 ((_ sign_extend 56) ((_ extract 7 0) arg_0))))\n"),
            "UInt8" | "Byte" => smt.push_str("(assert (= arg_0 ((_ zero_extend 56) ((_ extract 7 0) arg_0))))\n"),
            "Int16" => smt.push_str("(assert (= arg_0 ((_ sign_extend 48) ((_ extract 15 0) arg_0))))\n"),
            "UInt16" => smt.push_str("(assert (= arg_0 ((_ zero_extend 48) ((_ extract 15 0) arg_0))))\n"),
            "Int32" | "CInt" => smt.push_str("(assert (= arg_0 ((_ sign_extend 32) ((_ extract 31 0) arg_0))))\n"),
            "UInt32" | "CUInt" => smt.push_str("(assert (= arg_0 ((_ zero_extend 32) ((_ extract 31 0) arg_0))))\n"),
            "Bool" => smt.push_str("(assert (or (= arg_0 #x0000000000000000) (= arg_0 #x0000000000000001)))\n"),
            _ => {}
        }
        let mut sym_addrs = std::collections::BTreeSet::new();
        for e in [
            post_bv,
            post_trap,
            &mir_pre_trap,
            &mir_init_hdr_trap,
            &mir_init_exit_trap,
            &mir_init_cond,
            &mir_init_exit,
            &mir_zero_trip_trap,
            &init_acc,
            &f_zero,
            &f_n,
            &f_k_plus_1,
            &k_plus_1,
            &step_cond,
            &step_hdr_trap,
            &step_out.trap,
            &next_i,
            &next_acc,
            &exit_cond,
            &exit_hdr_trap,
            &exit_trap,
            &exit_ret,
        ] {
            e.collect_sym_addrs(&mut sym_addrs);
        }
        for req in fn_requires {
            req.collect_sym_addrs(&mut sym_addrs);
        }
        for chk in post_assume_checks {
            chk.collect_sym_addrs(&mut sym_addrs);
        }
        emit_sym_addr_decls_and_axioms(&sym_addrs, &mut smt);
        for req in fn_requires {
            smt.push_str(&format!(
                "(assert (not (= {} #x0000000000000000)))\n",
                req.to_smt()
            ));
        }
        let check_non_vacuous = !fn_requires.is_empty();
        if check_non_vacuous {
            // Non-vacuity gate: contradictory preconditions MUST NEVER discharge induction vacuously!
            smt.push_str("(push 1)\n(check-sat)\n(pop 1)\n");
        }

        let nz = |e: &BvExpr| format!("(not (= {} #x0000000000000000))", e.to_smt());
        let zr = |e: &BvExpr| format!("(= {} #x0000000000000000)", e.to_smt());
        let mut disjs: Vec<String> = Vec::new();

        for chk in post_assume_checks {
            disjs.push(zr(chk));
        }

        let zero_trip_guard = format!(
            "(or {} {} {})",
            nz(&mir_pre_trap),
            nz(&mir_init_hdr_trap),
            zr(&mir_init_cond)
        );
        disjs.push(format!(
            "(and {} (not (= {} {})))",
            zero_trip_guard,
            nz(&mir_zero_trip_trap),
            nz(post_trap)
        ));
        disjs.push(format!(
            "(and {} {} (not (= {} {})))",
            zero_trip_guard,
            zr(post_trap),
            mir_init_exit.to_smt(),
            f_n.to_smt()
        ));

        let enter_guard = format!(
            "(and {} {} {})",
            zr(&mir_pre_trap),
            zr(&mir_init_hdr_trap),
            nz(&mir_init_cond)
        );
        disjs.push(format!(
            "(and {} (not (bvslt #x0000000000000000 arg_0)))",
            enter_guard
        ));
        disjs.push(format!(
            "(and {} (not (= {} {})))",
            enter_guard,
            init_acc.to_smt(),
            f_zero.to_smt()
        ));

        let step_guard = "(and (bvsle #x0000000000000000 arg_1) (bvslt arg_1 arg_0))";
        disjs.push(format!("(and {} {})", step_guard, zr(&step_cond)));
        disjs.push(format!("(and {} {})", step_guard, nz(&step_hdr_trap)));
        disjs.push(format!("(and {} {})", step_guard, nz(&step_out.trap)));
        disjs.push(format!(
            "(and {} (not (= {} {})))",
            step_guard,
            next_i.to_smt(),
            k_plus_1.to_smt()
        ));
        disjs.push(format!(
            "(and {} (not (= {} {})))",
            step_guard,
            next_acc.to_smt(),
            f_k_plus_1.to_smt()
        ));

        let exit_guard = "(bvslt #x0000000000000000 arg_0)";
        disjs.push(format!("(and {} {})", exit_guard, nz(&exit_cond)));
        disjs.push(format!("(and {} {})", exit_guard, nz(&exit_hdr_trap)));
        disjs.push(format!("(and {} {})", exit_guard, nz(&exit_trap)));
        disjs.push(format!("(and {} {})", exit_guard, nz(post_trap)));
        disjs.push(format!(
            "(and {} (not (= {} {})))",
            exit_guard,
            exit_ret.to_smt(),
            f_n.to_smt()
        ));

        smt.push_str(&format!(
            "(assert (or {}))\n(check-sat)\n(get-model)\n",
            disjs.join(" ")
        ));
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
                .map_err(|e| format!("translation validation requires `z3` on PATH: {}", e))?;
            if let Some(mut stdin) = child.stdin.take() {
                let _ = stdin.write_all(smt.as_bytes());
            }
            let out = child
                .wait_with_output()
                .map_err(|e| format!("failed to read z3 output: {}", e))?;
            let stdout = String::from_utf8_lossy(&out.stdout);
            let mut lines = stdout.lines();
            if check_non_vacuous {
                let pre_sat = lines.next().unwrap_or("").trim();
                if pre_sat != "sat" {
                    return Ok(Some(TvStatus::Mismatch {
                        counterexample: format!(
                            "{}closed-form loop induction preconditions unsatisfiable/inconclusive (`{}`)",
                            TV_HARD_FAIL_PREFIX, pre_sat
                        ),
                    }));
                }
            }
            let verdict = lines.next().unwrap_or("").trim();
            if verdict == "unsat" {
                return Ok(Some(TvStatus::ProvedEquivalent));
            }
            let model_out = lines.take(12).collect::<Vec<_>>().join(" ");
            last_failure = Some(TvStatus::Mismatch {
                counterexample: format!(
                    "closed-form loop induction failed ({}): {}",
                    verdict, model_out
                ),
            });
        }
        #[cfg(target_arch = "wasm32")]
        {
            let _ = smt;
            return Ok(None);
        }
    }

    Ok(last_failure)
}

