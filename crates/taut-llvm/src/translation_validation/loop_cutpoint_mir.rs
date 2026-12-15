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

