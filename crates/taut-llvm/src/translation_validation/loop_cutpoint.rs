use super::llvm_eval::{
    LlvmMemState, TvLlvmFn, eval_llvm_block, eval_llvm_gep, is_llvm_overflow_trap_block,
    parse_llvm_direct_call, parse_llvm_operand, try_eval_llvm_overflow_op,
};
use super::mir_eval::{TvMirCtx, encode_mir_fn_with_args};
use super::*;

// 4B. Unbounded Loop Inductive Cutpoint Equivalence (`∀ args, state : BV64`)
// =================================================================================================
//
// Proves bit-for-bit `QF_BV` equivalence across ALL `2^64` trip counts for single-loop functions
// (`while cond { body }`) by induction on the iteration count `t >= 0`:
//   1. Base entry:     pre-header state entering header `H` matches (`mir_init[k] == llvm_init[k]`).
//   2. Guard parity:   for arbitrary state `s`, `(mir_cond(s) != 0) <=> (llvm_cond(s) != 0)`.
//   3. Inductive step: under `mir_cond(s) != 0`, 1-step body `mir_next[k](s) == llvm_next[k](s)`.
//   4. Post-loop exit: under `mir_cond(s) == 0`, post-loop return `mir_exit(s) == llvm_exit(s)`.

fn llvm_alloca_to_var_name(alloca_reg: &str) -> Option<String> {
    let rest = alloca_reg.strip_prefix("%v_")?;
    let (var, suffix) = rest.rsplit_once('_')?;
    if !var.is_empty() && suffix.chars().all(|c| c.is_ascii_digit()) {
        Some(var.to_string())
    } else {
        None
    }
}

struct MirSegOut {
    did_break: BvExpr,
    loop_locals: Option<BTreeMap<String, BvExpr>>,
    break_locals: Option<BTreeMap<String, BvExpr>>,
    ret: Option<BvExpr>,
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
fn eval_mir_until(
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
        });
    }
    if break_bb == Some(bb_idx) {
        return Ok(MirSegOut {
            did_break: BvExpr::Const(1),
            loop_locals: None,
            break_locals: Some(locals),
            ret: None,
        });
    }
    let bb = f
        .blocks
        .iter()
        .find(|b| b.id.0 == bb_idx)
        .ok_or_else(|| format!("missing MIR block bb{}", bb_idx))?;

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
                let res = match op.as_str() {
                    "-" | "Neg" if is_fp => BvExpr::FpNeg(Box::new(v)),
                    "-" | "Neg" => BvExpr::Neg(Box::new(v)),
                    "!" | "Not" => BvExpr::BoolNot(Box::new(v)),
                    "~" | "BitNot" => BvExpr::BitNot(Box::new(v)),
                    other => return Err(format!("unsupported MIR unary op `{}`", other)),
                };
                vals.insert(*dst, res);
            }
            MirInst::BinOp { dst, op, lhs, rhs, ty, .. } => {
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
                let (res, _trap) = encode_mir_fn_with_args(callee_fn, mir_ctx, &eval_args, 1)?;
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
            })
        }
        MirTerminator::Jump { target, args } => {
            if !args.is_empty() {
                return Err("non-empty jump args in cutpoint segment".into());
            }
            eval_mir_until(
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
            )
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
                return eval_mir_until(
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
                );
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
            })
        }
        _ => Err("unsupported MIR terminator in cutpoint segment".into()),
    }
}

fn eval_mir_header_cond(
    f: &MirFunction,
    hdr_bb: u32,
    locals: &BTreeMap<String, BvExpr>,
) -> Result<(BvExpr, u32, u32), String> {
    let bb = f
        .blocks
        .iter()
        .find(|b| b.id.0 == hdr_bb)
        .ok_or_else(|| format!("missing MIR header bb{}", hdr_bb))?;
    let mut vals: BTreeMap<MirVal, BvExpr> = BTreeMap::new();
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
                let r = match op.as_str() {
                    "-" | "Neg" if is_fp => BvExpr::FpNeg(Box::new(v)),
                    "-" | "Neg" => BvExpr::Neg(Box::new(v)),
                    "!" | "Not" => BvExpr::BoolNot(Box::new(v)),
                    "~" | "BitNot" => BvExpr::BitNot(Box::new(v)),
                    _ => return Err("unsupported header unary op".into()),
                };
                vals.insert(*dst, r.simplify());
            }
            MirInst::BinOp { dst, op, lhs, rhs, ty, .. } => {
                let l = vals.get(lhs).cloned().ok_or("missing lhs")?;
                let r = vals.get(rhs).cloned().ok_or("missing rhs")?;
                let is_fp = ty.is_float_like()
                    || f.val_types.get(lhs).copied().is_some_and(MirType::is_float_like)
                    || f.val_types.get(rhs).copied().is_some_and(MirType::is_float_like);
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
            Ok((c, then_bb.0, else_bb.0))
        }
        _ => Err("MIR loop header does not end in Branch".into()),
    }
}

struct LlvmSegOut {
    did_break: BvExpr,
    loop_mem: Option<LlvmMemState>,
    break_mem: Option<LlvmMemState>,
    ret: Option<BvExpr>,
    header_branch: Option<(BvExpr, String, String)>,
}

fn merge_opt_llvm_mem(
    cond_bv: &BvExpr,
    mt: Option<LlvmMemState>,
    me: Option<LlvmMemState>,
) -> Option<LlvmMemState> {
    match (mt, me) {
        (Some(t), Some(e)) => {
            let mut merged = t.clone();
            for (k, vt) in &t.slots {
                let ve = e.slots.get(k).cloned().unwrap_or_else(|| vt.clone());
                if vt == &ve {
                    merged.slots.insert(k.clone(), vt.clone());
                } else {
                    merged.slots.insert(
                        k.clone(),
                        BvExpr::Ite(Box::new(cond_bv.clone()), Box::new(vt.clone()), Box::new(ve))
                            .simplify(),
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
fn eval_llvm_segment_block(
    llvm_fns: &BTreeMap<String, TvLlvmFn>,
    blocks: &BTreeMap<String, Vec<String>>,
    label: &str,
    stop_label: Option<&str>,
    break_label: Option<&str>,
    mut regs: BTreeMap<String, BvExpr>,
    mut mem: LlvmMemState,
    depth: usize,
) -> Result<LlvmSegOut, String> {
    if depth > 256 {
        return Err("LLVM cutpoint segment exceeded depth".into());
    }
    if stop_label == Some(label) {
        return Ok(LlvmSegOut {
            did_break: BvExpr::Const(0),
            loop_mem: Some(mem),
            break_mem: None,
            ret: None,
            header_branch: None,
        });
    }
    if break_label == Some(label) {
        return Ok(LlvmSegOut {
            did_break: BvExpr::Const(1),
            loop_mem: None,
            break_mem: Some(mem),
            ret: None,
            header_branch: None,
        });
    }
    let lines = blocks
        .get(label)
        .ok_or_else(|| format!("missing LLVM block `%{}`", label))?;
    for raw_line in lines {
        let line = raw_line.split(", !").next().unwrap_or(raw_line).trim();
        let line_no_tail = line
            .strip_prefix("tail ")
            .or_else(|| line.strip_prefix("musttail "))
            .unwrap_or(line);
        if line.is_empty()
            || line.starts_with(';')
            || line.contains("@taut_preempt_flag")
            || line_no_tail.starts_with("call void @llvm.assume(")
            || line_no_tail.starts_with("call void @__tn_rc_inc(")
            || line_no_tail.starts_with("call void @__tn_rc_dec(")
            || line_no_tail.starts_with("call void @taut_rc_inc(")
            || line_no_tail.starts_with("call void @taut_rc_dec(")
            || line_no_tail.starts_with("call void @__tn_rc_set_rc_mask(")
        {
            continue;
        }
        if line.starts_with("call void @__tn_slot_set_prim(")
            || line.starts_with("call void @__tn_slot_set(")
            || line.starts_with("call void @__tn_list_set_prim_unchecked(")
            || line.starts_with("call void @__tn_list_set_prim_nonnull(")
            || line.starts_with("call void @__tn_list_set_prim(")
        {
            if let Some((_, cargs)) = parse_llvm_direct_call(line, &regs)? {
                if cargs.len() == 3 {
                    if let BvExpr::Const(hid) = &cargs[0] {
                        if let BvExpr::Const(sidx) = &cargs[1] {
                            mem.enum_slots.insert((*hid, *sidx), cargs[2].clone());
                            continue;
                        } else if let Some(&llen) = mem.list_lens.get(hid) {
                            for idx_i in 0..llen {
                                if let Some(old_v) = mem.enum_slots.get(&(*hid, idx_i)).cloned() {
                                    let cond = BvExpr::Cmp(
                                        "eq",
                                        Box::new(cargs[1].clone()),
                                        Box::new(BvExpr::Const(idx_i)),
                                    );
                                    let nv = BvExpr::Ite(
                                        Box::new(cond),
                                        Box::new(cargs[2].clone()),
                                        Box::new(old_v),
                                    )
                                    .simplify();
                                    mem.enum_slots.insert((*hid, idx_i), nv);
                                }
                            }
                            continue;
                        }
                    }
                }
            }
        }
        if line.starts_with("ret ") {
            let rest = line.strip_prefix("ret ").unwrap().trim();
            let r = if rest == "void" {
                BvExpr::Const(0)
            } else {
                let parts: Vec<&str> = rest.split_whitespace().collect();
                if parts.len() >= 2 {
                    parse_llvm_operand(parts[1], &regs)?
                } else {
                    return Err(format!("malformed ret `{}`", line));
                }
            };
            if stop_label.is_some() || break_label.is_some() {
                return Err("early ret in LLVM cutpoint segment".into());
            }
            return Ok(LlvmSegOut {
                did_break: BvExpr::Const(0),
                loop_mem: Some(mem),
                break_mem: None,
                ret: Some(r.simplify()),
                header_branch: None,
            });
        }
        if let Some(rest) = line.strip_prefix("br label %") {
            let target = rest.split(|c: char| c.is_whitespace() || c == ',').next().unwrap_or("");
            if stop_label == Some(target) {
                return Ok(LlvmSegOut {
                    did_break: BvExpr::Const(0),
                    loop_mem: Some(mem),
                    break_mem: None,
                    ret: None,
                    header_branch: None,
                });
            }
            if break_label == Some(target) {
                return Ok(LlvmSegOut {
                    did_break: BvExpr::Const(1),
                    loop_mem: None,
                    break_mem: Some(mem),
                    ret: None,
                    header_branch: None,
                });
            }
            return eval_llvm_segment_block(
                llvm_fns,
                blocks,
                target,
                stop_label,
                break_label,
                regs,
                mem,
                depth + 1,
            );
        }
        if let Some(rest) = line.strip_prefix("br i1 ") {
            let parts: Vec<&str> = rest.split(',').map(|s| s.trim()).collect();
            if parts.len() != 3 {
                return Err(format!("malformed br i1 `{}`", line));
            }
            let cond_bv = parse_llvm_operand(parts[0], &regs)?.simplify();
            let t_lbl = parts[1].strip_prefix("label %").ok_or("bad then label")?.to_string();
            let e_lbl = parts[2].strip_prefix("label %").ok_or("bad else label")?.to_string();
            if stop_label != Some("__HEADER_COND__") {
                if is_llvm_overflow_trap_block(blocks, &t_lbl) && !is_llvm_overflow_trap_block(blocks, &e_lbl) {
                    return eval_llvm_segment_block(
                        llvm_fns,
                        blocks,
                        &e_lbl,
                        stop_label,
                        break_label,
                        regs,
                        mem,
                        depth + 1,
                    );
                }
                if is_llvm_overflow_trap_block(blocks, &e_lbl) && !is_llvm_overflow_trap_block(blocks, &t_lbl) {
                    return eval_llvm_segment_block(
                        llvm_fns,
                        blocks,
                        &t_lbl,
                        stop_label,
                        break_label,
                        regs,
                        mem,
                        depth + 1,
                    );
                }
            }
            if stop_label == Some("__HEADER_COND__") {
                return Ok(LlvmSegOut {
                    did_break: BvExpr::Const(0),
                    loop_mem: Some(mem),
                    break_mem: None,
                    ret: None,
                    header_branch: Some((cond_bv, t_lbl, e_lbl)),
                });
            }
            if let BvExpr::Const(cv) = cond_bv {
                let tgt = if cv != 0 { t_lbl.as_str() } else { e_lbl.as_str() };
                if stop_label == Some(tgt) {
                    return Ok(LlvmSegOut {
                        did_break: BvExpr::Const(0),
                        loop_mem: Some(mem),
                        break_mem: None,
                        ret: None,
                        header_branch: None,
                    });
                }
                if break_label == Some(tgt) {
                    return Ok(LlvmSegOut {
                        did_break: BvExpr::Const(1),
                        loop_mem: None,
                        break_mem: Some(mem),
                        ret: None,
                        header_branch: None,
                    });
                }
                return eval_llvm_segment_block(
                    llvm_fns,
                    blocks,
                    tgt,
                    stop_label,
                    break_label,
                    regs,
                    mem,
                    depth + 1,
                );
            }
            let ot = eval_llvm_segment_block(
                llvm_fns,
                blocks,
                &t_lbl,
                stop_label,
                break_label,
                regs.clone(),
                mem.clone(),
                depth + 1,
            )?;
            let oe = eval_llvm_segment_block(
                llvm_fns,
                blocks,
                &e_lbl,
                stop_label,
                break_label,
                regs,
                mem,
                depth + 1,
            )?;
            let did_break = if ot.did_break == oe.did_break {
                ot.did_break
            } else {
                BvExpr::Ite(
                    Box::new(cond_bv.clone()),
                    Box::new(ot.did_break),
                    Box::new(oe.did_break),
                )
                .simplify()
            };
            let loop_mem = merge_opt_llvm_mem(&cond_bv, ot.loop_mem, oe.loop_mem);
            let break_mem = merge_opt_llvm_mem(&cond_bv, ot.break_mem, oe.break_mem);
            let ret = match (ot.ret, oe.ret) {
                (Some(a), Some(b)) => Some(BvExpr::Ite(Box::new(cond_bv), Box::new(a), Box::new(b)).simplify()),
                (None, None) => None,
                _ => return Err("mismatched ret/continue in LLVM cutpoint branch".into()),
            };
            return Ok(LlvmSegOut {
                did_break,
                loop_mem,
                break_mem,
                ret,
                header_branch: None,
            });
        }
        if let Some(rest) = line.strip_prefix("store ") {
            let parts: Vec<&str> = rest.split(',').map(|s| s.trim()).collect();
            if parts.len() >= 2 {
                let val_tok = parts[0].split_whitespace().nth(1).unwrap_or("");
                let ptr_tok = parts[1].split_whitespace().nth(1).unwrap_or("");
                let v = parse_llvm_operand(val_tok, &regs)?;
                mem.store_ptr(ptr_tok, v.simplify());
                continue;
            }
        }
        if let Some((lhs, rhs)) = line.split_once(" = ") {
            let dst = lhs.trim().to_string();
            let rhs = rhs.trim();
            if let Some(ov_res) = try_eval_llvm_overflow_op(rhs, &regs) {
                regs.insert(dst, ov_res?);
                continue;
            }
            if rhs.starts_with("alloca ") {
                mem.ptr_map.insert(dst.clone(), (dst.clone(), 0));
                mem.slots.entry(dst).or_insert(BvExpr::Const(0));
                continue;
            }
            if rhs.starts_with("getelementptr") {
                let loc = eval_llvm_gep(rhs, &mem, &regs)?;
                mem.ptr_map.insert(dst, loc);
                continue;
            }
            if let Some(rest) = rhs.strip_prefix("ptrtoint ") {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() >= 4 {
                    if let Some(tag_str) = toks[1].strip_prefix("@.unit_enum.") {
                        if let Ok(tag) = tag_str.parse::<i64>() {
                            let hid = mem.alloc_handle((toks[1].to_string(), 0));
                            mem.enum_tags.insert(hid, tag);
                            regs.insert(dst, BvExpr::Const(hid));
                            continue;
                        }
                    }
                    let loc = mem.resolve_ptr(toks[1]);
                    let hid = mem.alloc_handle(loc);
                    regs.insert(dst, BvExpr::Const(hid));
                    continue;
                }
            }
            if let Some(rest) = rhs.strip_prefix("inttoptr ") {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() >= 4 {
                    if let BvExpr::Const(hid) = parse_llvm_operand(toks[1], &regs)?.simplify() {
                        if let Some(loc) = mem.ptr_handles.get(&hid).cloned() {
                            mem.ptr_map.insert(dst, loc);
                            continue;
                        }
                    }
                    return Err(format!("unresolved inttoptr handle in cutpoint `{}`", line));
                }
            }
            if let Some((sym, cargs)) = parse_llvm_direct_call(rhs, &regs)? {
                if sym == "taut_rc_alloc" && cargs.len() >= 2 {
                    if let (BvExpr::Const(tag), BvExpr::Const(nfields)) = (&cargs[0], &cargs[1]) {
                        let base = format!("@enum_{}", mem.next_ptr_id.unsigned_abs());
                        let hid = mem.alloc_handle((base, 0));
                        mem.enum_tags.insert(hid, *tag);
                        mem.list_lens.insert(hid, *nfields);
                        regs.insert(dst, BvExpr::Const(hid));
                        continue;
                    }
                }
                if sym == "__tn_rc_ensure_unique" && cargs.len() == 1 {
                    if let BvExpr::Const(old_hid) = &cargs[0] {
                        let base = format!("@cow_{}", mem.next_ptr_id.unsigned_abs());
                        let new_hid = mem.alloc_handle((base, 0));
                        if let Some(&tg) = mem.enum_tags.get(old_hid) {
                            mem.enum_tags.insert(new_hid, tg);
                        }
                        if let Some(&ll) = mem.list_lens.get(old_hid) {
                            mem.list_lens.insert(new_hid, ll);
                            for idx_i in 0..ll {
                                if let Some(v) = mem.enum_slots.get(&(*old_hid, idx_i)).cloned() {
                                    mem.enum_slots.insert((new_hid, idx_i), v);
                                }
                            }
                        }
                        regs.insert(dst, BvExpr::Const(new_hid));
                        continue;
                    }
                }
                if sym == "__tn_rc_len" && cargs.len() == 1 {
                    if let BvExpr::Const(hid) = &cargs[0] {
                        if let Some(&ll) = mem.list_lens.get(hid) {
                            regs.insert(dst, BvExpr::Const(ll));
                            continue;
                        }
                    }
                }
                if sym == "__tn_list_push" && cargs.len() == 2 {
                    if let BvExpr::Const(old_hid) = &cargs[0] {
                        if let Some(&ll) = mem.list_lens.get(old_hid) {
                            let base = format!("@listpush_{}", mem.next_ptr_id.unsigned_abs());
                            let new_hid = mem.alloc_handle((base, 0));
                            if let Some(&tg) = mem.enum_tags.get(old_hid) {
                                mem.enum_tags.insert(new_hid, tg);
                            }
                            for idx_i in 0..ll {
                                if let Some(v) = mem.enum_slots.get(&(*old_hid, idx_i)).cloned() {
                                    mem.enum_slots.insert((new_hid, idx_i), v);
                                }
                            }
                            mem.enum_slots.insert((new_hid, ll), cargs[1].clone());
                            mem.list_lens.insert(new_hid, ll + 1);
                            regs.insert(dst, BvExpr::Const(new_hid));
                            continue;
                        }
                    }
                }
                if matches!(
                    sym.as_str(),
                    "__tn_list_get" | "__tn_list_get_unchecked" | "__tn_list_get_nonnull"
                ) && cargs.len() == 2
                {
                    if let BvExpr::Const(hid) = &cargs[0] {
                        if let BvExpr::Const(sidx) = &cargs[1] {
                            if let Some(v) = mem.enum_slots.get(&(*hid, *sidx)).cloned() {
                                regs.insert(dst, v);
                                continue;
                            }
                        } else if let Some(&ll) = mem.list_lens.get(hid) {
                            if ll > 0 {
                                if let Some(mut acc) = mem.enum_slots.get(&(*hid, ll - 1)).cloned() {
                                    let mut ok_all = true;
                                    for idx_i in (0..ll - 1).rev() {
                                        if let Some(sv) = mem.enum_slots.get(&(*hid, idx_i)).cloned() {
                                            let cond = BvExpr::Cmp(
                                                "eq",
                                                Box::new(cargs[1].clone()),
                                                Box::new(BvExpr::Const(idx_i)),
                                            );
                                            acc = BvExpr::Ite(
                                                Box::new(cond),
                                                Box::new(sv),
                                                Box::new(acc),
                                            )
                                            .simplify();
                                        } else {
                                            ok_all = false;
                                            break;
                                        }
                                    }
                                    if ok_all {
                                        regs.insert(dst, acc);
                                        continue;
                                    }
                                }
                            }
                        }
                    }
                }
                if sym == "__tn_rc_tag" && cargs.len() == 1 {
                    if let BvExpr::Const(hid) = &cargs[0] {
                        if let Some(&tag) = mem.enum_tags.get(hid) {
                            regs.insert(dst, BvExpr::Const(tag));
                            continue;
                        }
                    }
                }
                if sym == "__tn_slot_get" && cargs.len() == 2 {
                    if let (BvExpr::Const(hid), BvExpr::Const(sidx)) = (&cargs[0], &cargs[1]) {
                        if let Some(v) = mem.enum_slots.get(&(*hid, *sidx)).cloned() {
                            regs.insert(dst, v);
                            continue;
                        }
                    }
                }
                if sym == "__tn_record_new" {
                    let base = format!("@heaprec_{}", mem.next_ptr_id.unsigned_abs());
                    let hid = mem.alloc_handle((base, 0));
                    regs.insert(dst, BvExpr::Const(hid));
                    continue;
                }
                if sym == "__tn_record_get" && cargs.len() == 2 {
                    if let (BvExpr::Const(hid), BvExpr::Const(fidx)) = (&cargs[0], &cargs[1]) {
                        if let Some((base, off)) = mem.ptr_handles.get(hid).cloned() {
                            if let Some(v) = mem.slots.get(&LlvmMemState::slot_key(&base, off + 5 + *fidx)).cloned() {
                                regs.insert(dst, v);
                                continue;
                            }
                        }
                    }
                }
                if sym == "__tn_record_set" && cargs.len() == 3 {
                    if let (BvExpr::Const(hid), BvExpr::Const(fidx)) = (&cargs[0], &cargs[1]) {
                        if let Some((base, off)) = mem.ptr_handles.get(hid).cloned() {
                            mem.slots.insert(LlvmMemState::slot_key(&base, off + 5 + *fidx), cargs[2].clone());
                            regs.insert(dst, BvExpr::Const(0));
                            continue;
                        }
                    }
                }
                if let Some(callee_fn) = llvm_fns.get(&sym) {
                    if callee_fn.params.len() == cargs.len() {
                        let mut cregs = BTreeMap::new();
                        for (p, av) in callee_fn.params.iter().zip(cargs.into_iter()) {
                            cregs.insert(p.clone(), av);
                        }
                        let mut sb = 0usize;
                        let res = eval_llvm_block(
                            llvm_fns,
                            &callee_fn.blocks,
                            &callee_fn.entry_lbl,
                            None,
                            cregs,
                            LlvmMemState::new(),
                            &BTreeMap::new(),
                            0,
                            1,
                            &mut sb,
                        )?;
                        regs.insert(dst, res.simplify());
                        continue;
                    }
                }
                return Err(format!("unsupported LLVM call `@{}` in cutpoint", sym));
            }
            if let Some(rest) = rhs.strip_prefix("load ") {
                if let Some(ptr_part) = rest.split(',').nth(1) {
                    let ptr_tok = ptr_part.trim().split_whitespace().nth(1).unwrap_or("");
                    if let Some(v) = mem.load_ptr(ptr_tok) {
                        regs.insert(dst, v);
                        continue;
                    }
                }
                return Err(format!("untracked load in cutpoint `{}`", line));
            }
            if let Some(rest) = rhs.strip_prefix("zext ").or_else(|| rhs.strip_prefix("sext ")).or_else(|| rhs.strip_prefix("trunc ")) {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() >= 4 {
                    let v = parse_llvm_operand(toks[1], &regs)?;
                    let dst_ty = toks[3];
                    let res = if rhs.starts_with("trunc ") {
                        let bits = dst_ty.strip_prefix('i').and_then(|s| s.parse::<u8>().ok()).unwrap_or(64);
                        if bits == 1 {
                            BvExpr::Cmp("ne", Box::new(v), Box::new(BvExpr::Const(0)))
                        } else {
                            BvExpr::CastInt { expr: Box::new(v), bits, signed: false }
                        }
                    } else if rhs.starts_with("sext ") {
                        let bits = toks[0].strip_prefix('i').and_then(|s| s.parse::<u8>().ok()).unwrap_or(64);
                        BvExpr::CastInt { expr: Box::new(v), bits, signed: true }
                    } else {
                        v
                    };
                    regs.insert(dst, res.simplify());
                    continue;
                }
            }
            if let Some(rest) = rhs.strip_prefix("bitcast ") {
                // `bitcast i64 %x to double` or `bitcast double %x to i64`
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() >= 4
                    && matches!(
                        (toks[0], toks[3]),
                        ("i64", "double") | ("double", "i64")
                    )
                {
                    let v = parse_llvm_operand(toks[1], &regs)?;
                    regs.insert(dst, v);
                    continue;
                }
            }
            if let Some(rest) = rhs.strip_prefix("fneg ") {
                // `fneg [fast-math flags...] double %x`
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if let Some(ty_pos) = toks.iter().position(|&t| t == "double") {
                    if ty_pos + 1 < toks.len() {
                        let v = parse_llvm_operand(toks[ty_pos + 1], &regs)?;
                        regs.insert(dst, BvExpr::FpNeg(Box::new(v)));
                        continue;
                    }
                }
            }
            if let Some(rest) = rhs.strip_prefix("fcmp ") {
                // `fcmp [fast-math flags...] <pred> double %a, %b`
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if let Some(ty_pos) = toks.iter().position(|&t| t == "double") {
                    if ty_pos >= 1 && ty_pos + 2 < toks.len() {
                        let pred = toks[ty_pos - 1];
                        let a = parse_llvm_operand(toks[ty_pos + 1], &regs)?;
                        let b = parse_llvm_operand(toks[ty_pos + 2], &regs)?;
                        let smt_pred = match pred {
                            "oeq" => "oeq",
                            "une" => "une",
                            "olt" => "olt",
                            "ole" => "ole",
                            "ogt" => "ogt",
                            "oge" => "oge",
                            other => return Err(format!("unsupported fcmp pred `{}`", other)),
                        };
                        regs.insert(dst, BvExpr::FpCmp(smt_pred, Box::new(a), Box::new(b)));
                        continue;
                    }
                }
            }
            if let Some(rest) = rhs.strip_prefix("icmp ") {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() >= 4 {
                    let a = parse_llvm_operand(toks[2], &regs)?;
                    let b = parse_llvm_operand(toks[3], &regs)?;
                    let smt_pred = match toks[0] {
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
                        _ => return Err("unsupported icmp pred in cutpoint".into()),
                    };
                    regs.insert(dst, BvExpr::Cmp(smt_pred, Box::new(a), Box::new(b)).simplify());
                    continue;
                }
            }
            if let Some(rest) = rhs.strip_prefix("select ") {
                let parts: Vec<&str> = rest.split(',').map(|s| s.trim()).collect();
                if parts.len() == 3 {
                    let c = parse_llvm_operand(parts[0].split_whitespace().nth(1).unwrap_or(""), &regs)?;
                    let t = parse_llvm_operand(parts[1].split_whitespace().nth(1).unwrap_or(""), &regs)?;
                    let e = parse_llvm_operand(parts[2].split_whitespace().nth(1).unwrap_or(""), &regs)?;
                    regs.insert(dst, BvExpr::Ite(Box::new(c), Box::new(t), Box::new(e)).simplify());
                    continue;
                }
            }
            let toks: Vec<&str> = rhs.split_whitespace().collect();
            if !toks.is_empty() {
                let fp_op = match toks[0] {
                    "fadd" => Some("fp.add"),
                    "fsub" => Some("fp.sub"),
                    "fmul" => Some("fp.mul"),
                    "fdiv" => Some("fp.div"),
                    _ => None,
                };
                if let Some(fop) = fp_op {
                    if let Some(ty_pos) = toks.iter().position(|&t| t == "double") {
                        if ty_pos + 2 < toks.len() {
                            let a = parse_llvm_operand(toks[ty_pos + 1], &regs)?;
                            let b = parse_llvm_operand(toks[ty_pos + 2], &regs)?;
                            regs.insert(dst, BvExpr::FpBin(fop, Box::new(a), Box::new(b)).simplify());
                            continue;
                        }
                    }
                }
                let smt_op = match toks[0] {
                    "add" => Some("bvadd"),
                    "sub" => Some("bvsub"),
                    "mul" => Some("bvmul"),
                    "sdiv" => Some("bvsdiv"),
                    "srem" => Some("bvsrem"),
                    "and" => Some("bvand"),
                    "or" => Some("bvor"),
                    "xor" => Some("bvxor"),
                    "shl" => Some("bvshl"),
                    "ashr" => Some("bvashr"),
                    "lshr" => Some("bvlshr"),
                    _ => None,
                };
                if let Some(sop) = smt_op {
                    let mut ti = 1usize;
                    while ti < toks.len() && matches!(toks[ti], "nsw" | "nuw" | "exact" | "disjoint") {
                        ti += 1;
                    }
                    if ti + 2 < toks.len() {
                        let a = parse_llvm_operand(toks[ti + 1], &regs)?;
                        let b = parse_llvm_operand(toks[ti + 2], &regs)?;
                        regs.insert(dst, BvExpr::Bin(sop, Box::new(a), Box::new(b)).simplify());
                        continue;
                    }
                }
            }
            return Err(format!("unsupported LLVM inst in cutpoint: `{}`", line));
        }
        return Err(format!("unsupported LLVM stmt in cutpoint: `{}`", line));
    }
    Err(format!("LLVM cutpoint block `%{}` lacked terminator", label))
}

/// Encodes a pure scalar AST loop invariant expression (`0 <= i && i <= n`, `i >= 0`, etc.)
/// into an exact 64-bit `BvExpr` boolean predicate evaluated against `state`.
fn encode_loop_inv_scalar(
    expr: &taut_mir::MirScalarExpr,
    state: &BTreeMap<String, BvExpr>,
    entry_var_map: &BTreeMap<String, String>,
) -> Option<BvExpr> {
    use taut_mir::MirScalarExpr;
    use taut_syntax::{BinOp, UnOp};
    match expr {
        MirScalarExpr::Int(n) => Some(BvExpr::Const(*n)),
        MirScalarExpr::Bool(b) => Some(BvExpr::Const(if *b { 1 } else { 0 })),
        MirScalarExpr::Var(name) => {
            let slot = entry_var_map.get(name).unwrap_or(name);
            state.get(slot).cloned().or_else(|| state.get(name).cloned())
        }
        MirScalarExpr::Unary(op, inner) => {
            let v = encode_loop_inv_scalar(inner, state, entry_var_map)?;
            match op {
                UnOp::Neg => Some(BvExpr::Neg(Box::new(v)).simplify()),
                UnOp::BitNot => Some(BvExpr::BitNot(Box::new(v)).simplify()),
                UnOp::Not => Some(BvExpr::BoolNot(Box::new(v)).simplify()),
            }
        }
        MirScalarExpr::Binary(op, left, right) => {
            let l = encode_loop_inv_scalar(left, state, entry_var_map)?;
            let r = encode_loop_inv_scalar(right, state, entry_var_map)?;
            let e = match op {
                BinOp::Add => BvExpr::Bin("bvadd", Box::new(l), Box::new(r)),
                BinOp::Sub => BvExpr::Bin("bvsub", Box::new(l), Box::new(r)),
                BinOp::Mul => BvExpr::Bin("bvmul", Box::new(l), Box::new(r)),
                BinOp::Div => BvExpr::Bin("bvsdiv", Box::new(l), Box::new(r)),
                BinOp::Mod => BvExpr::Bin("bvsrem", Box::new(l), Box::new(r)),
                BinOp::BitAnd => BvExpr::Bin("bvand", Box::new(l), Box::new(r)),
                BinOp::BitOr => BvExpr::Bin("bvor", Box::new(l), Box::new(r)),
                BinOp::BitXor => BvExpr::Bin("bvxor", Box::new(l), Box::new(r)),
                BinOp::Shl => BvExpr::Bin("bvshl", Box::new(l), Box::new(r)),
                BinOp::Shr => BvExpr::Bin("bvashr", Box::new(l), Box::new(r)),
                BinOp::Eq => BvExpr::Cmp("eq", Box::new(l), Box::new(r)),
                BinOp::Ne => BvExpr::Cmp("ne", Box::new(l), Box::new(r)),
                BinOp::Lt => BvExpr::Cmp("bvslt", Box::new(l), Box::new(r)),
                BinOp::Le => BvExpr::Cmp("bvsle", Box::new(l), Box::new(r)),
                BinOp::Gt => BvExpr::Cmp("bvsgt", Box::new(l), Box::new(r)),
                BinOp::Ge => BvExpr::Cmp("bvsge", Box::new(l), Box::new(r)),
                BinOp::And => BvExpr::Ite(
                    Box::new(l),
                    Box::new(BvExpr::Cmp("ne", Box::new(r), Box::new(BvExpr::Const(0)))),
                    Box::new(BvExpr::Const(0)),
                ),
                BinOp::Or => BvExpr::Ite(
                    Box::new(l),
                    Box::new(BvExpr::Const(1)),
                    Box::new(BvExpr::Cmp("ne", Box::new(r), Box::new(BvExpr::Const(0)))),
                ),
                BinOp::Implies => BvExpr::Ite(
                    Box::new(l),
                    Box::new(BvExpr::Cmp("ne", Box::new(r), Box::new(BvExpr::Const(0)))),
                    Box::new(BvExpr::Const(1)),
                ),
                _ => return None,
            };
            Some(e.simplify())
        }
    }
}

fn encode_loop_inv_conjunction(
    invariants: &[taut_syntax::Expr],
    state: &BTreeMap<String, BvExpr>,
    entry_var_map: &BTreeMap<String, String>,
) -> Option<String> {
    if invariants.is_empty() {
        return None;
    }
    let mut parts = Vec::with_capacity(invariants.len());
    for inv in invariants {
        let se = taut_mir::MirScalarExpr::from_ast(inv)?;
        let bv = encode_loop_inv_scalar(&se, state, entry_var_map)?;
        parts.push(format!("(not (= {} #x0000000000000000))", bv.to_smt()));
    }
    if parts.len() == 1 {
        Some(parts.remove(0))
    } else {
        Some(format!("(and {})", parts.join(" ")))
    }
}

/// Attempts inductive loop-cutpoint `QF_BV` equivalence validation for a single-loop or
/// nested (bounded inner loop inside unbounded outer loop) function.
/// Proves Base Entry + Guard Parity + 1-Step Transition + Post-Loop Exit across all `2^64` trip counts!
pub(super) fn try_validate_unbounded_loop_cutpoint(
    mfn: &MirFunction,
    mir_ctx: &TvMirCtx<'_>,
    llvm_fns: &BTreeMap<String, TvLlvmFn>,
    llvm_sym: &str,
    fn_requires: &[BvExpr],
) -> Result<Option<TvStatus>, String> {
    if mfn
        .param_types
        .iter()
        .any(|t| !(t.is_int_like() || t.is_float_like() || *t == MirType::Bool))
        || !(mfn.ret_mir_ty.is_int_like()
            || mfn.ret_mir_ty.is_float_like()
            || matches!(mfn.ret_mir_ty, MirType::Bool | MirType::Unit))
        || mfn.blocks.is_empty()
    {
        return Ok(None);
    }

    // 1. Find MIR natural loop headers (blocks `H` with back-edge `B -> H` where `B >= H`).
    // Pick the outermost loop header (smallest block id); any inner bounded loops unroll inside the step!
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
    let Some(&mir_hdr) = mir_headers.iter().min() else {
        return Ok(None);
    };

    // 2. Look up pre-parsed LLVM blocks and find outermost LLVM natural loop header.
    let Some(lfn) = llvm_fns.get(llvm_sym) else {
        return Ok(None);
    };
    if lfn.blocks.is_empty() || lfn.params.len() != mfn.params.len() {
        return Ok(None);
    }
    let entry_lbl = lfn.entry_lbl.clone();
    let block_order = &lfn.block_order;
    let blocks = &lfn.blocks;
    let mut llvm_headers: Vec<(usize, String)> = Vec::new();
    for (lbl, lines) in blocks {
        let cur_ord = block_order[lbl];
        for l in lines {
            let t = l.trim();
            if let Some(rest) = t.strip_prefix("br label %") {
                let dst = rest.split(|c: char| c.is_whitespace() || c == ',').next().unwrap_or("");
                if let Some(&dst_ord) = block_order.get(dst) {
                    if dst_ord <= cur_ord && !llvm_headers.iter().any(|(_, h)| h == dst) {
                        llvm_headers.push((dst_ord, dst.to_string()));
                    }
                }
            }
        }
    }
    llvm_headers.sort_by_key(|(ord, _)| *ord);
    let Some((_, llvm_hdr)) = llvm_headers.first() else {
        return Ok(None);
    };

    // 3. Evaluate pre-header (entry -> outermost loop header) in both MIR and LLVM IR.
    let mut init_mir_locals = BTreeMap::new();
    for (idx, (pname, _)) in mfn.params.iter().enumerate() {
        init_mir_locals.insert(pname.clone(), BvExpr::Param(idx));
    }
    let mut mir_recs = BTreeMap::new();
    let mut mir_enums = BTreeMap::new();
    let mut mir_next_rid = -0x7000_0000_0000_0001i64;
    let Ok(MirSegOut {
        loop_locals: Some(mir_pre),
        ret: None,
        ..
    }) = eval_mir_until(
        mfn,
        mir_ctx,
        0,
        Some(mir_hdr),
        None,
        init_mir_locals,
        BTreeMap::new(),
        &mut mir_recs,
        &mut mir_enums,
        &mut mir_next_rid,
        0,
    ) else {
        return Ok(None);
    };
    let mut init_llvm_regs = BTreeMap::new();
    for (idx, p) in lfn.params.iter().enumerate() {
        init_llvm_regs.insert(p.clone(), BvExpr::Param(idx));
    }
    let Ok(LlvmSegOut {
        loop_mem: Some(llvm_pre_mem),
        ret: None,
        header_branch: None,
        ..
    }) = eval_llvm_segment_block(
        llvm_fns,
        blocks,
        &entry_lbl,
        Some(llvm_hdr.as_str()),
        None,
        init_llvm_regs.clone(),
        LlvmMemState::new(),
        0,
    ) else {
        return Ok(None);
    };

    // Map each MIR outer-loop-carried local variable name to its LLVM alloca `%v_<name>_<id>`.
    let mut var_to_alloca: BTreeMap<String, String> = BTreeMap::new();
    for reg in llvm_pre_mem.slots.keys() {
        if let Some(vname) = llvm_alloca_to_var_name(reg) {
            if mir_pre.contains_key(&vname) {
                var_to_alloca.insert(vname, reg.clone());
            }
        }
    }
    if var_to_alloca.len() != mir_pre.len() || var_to_alloca.is_empty() {
        return Ok(None);
    }

    // 4. Construct fresh symbolic loop-carried state variables `arg_{num_params + k}` for each variable.
    let num_params = mfn.params.len();
    let var_names: Vec<String> = var_to_alloca.keys().cloned().collect();
    let total_syms = num_params + var_names.len();
    let mut sym_mir_state: BTreeMap<String, BvExpr> = BTreeMap::new();
    // Preserve hoisted entry-block allocas (e.g. inner loop variables initialized inside the outer body).
    let mut sym_llvm_mem = llvm_pre_mem.clone();
    for (k, vname) in var_names.iter().enumerate() {
        let sym = BvExpr::Param(num_params + k);
        sym_mir_state.insert(vname.clone(), sym.clone());
        sym_llvm_mem.slots.insert(var_to_alloca[vname].clone(), sym);
    }

    // 5. Evaluate Header Guard from arbitrary symbolic state `s`.
    let Ok((mir_cond, mir_body_bb, mir_exit_bb)) = eval_mir_header_cond(mfn, mir_hdr, &sym_mir_state) else {
        return Ok(None);
    };
    let Ok(LlvmSegOut {
        ret: None,
        header_branch: Some((llvm_cond, llvm_body_lbl, llvm_exit_lbl)),
        ..
    }) = eval_llvm_segment_block(
        llvm_fns,
        blocks,
        llvm_hdr,
        Some("__HEADER_COND__"),
        None,
        init_llvm_regs.clone(),
        sym_llvm_mem.clone(),
        0,
    ) else {
        return Ok(None);
    };

    // 6. Evaluate 1-Step Loop Body Transition (`body -> header` via latch/continue, OR `body -> exit` via break)
    // from symbolic state `s` (automatically unrolling bounded inner loops and inlining scalar helpers!).
    let mut step_recs = BTreeMap::new();
    let mut step_enums = BTreeMap::new();
    let mut step_rid = -0x7000_0000_0000_0001i64;
    let Ok(mir_step) = eval_mir_until(
        mfn,
        mir_ctx,
        mir_body_bb,
        Some(mir_hdr),
        Some(mir_exit_bb),
        sym_mir_state.clone(),
        BTreeMap::new(),
        &mut step_recs,
        &mut step_enums,
        &mut step_rid,
        0,
    ) else {
        return Ok(None);
    };
    if mir_step.ret.is_some() {
        return Ok(None);
    }
    let Ok(llvm_step) = eval_llvm_segment_block(
        llvm_fns,
        blocks,
        &llvm_body_lbl,
        Some(llvm_hdr.as_str()),
        Some(llvm_exit_lbl.as_str()),
        init_llvm_regs.clone(),
        sym_llvm_mem.clone(),
        0,
    ) else {
        return Ok(None);
    };
    if llvm_step.ret.is_some() || llvm_step.header_branch.is_some() {
        return Ok(None);
    }

    // 7. Evaluate Post-Loop Exit (`exit -> ret`) from symbolic state `s`.
    let mut exit_recs = BTreeMap::new();
    let mut exit_enums = BTreeMap::new();
    let mut exit_rid = -0x7000_0000_0000_0001i64;
    let Ok(MirSegOut { ret: Some(mir_exit), .. }) = eval_mir_until(
        mfn,
        mir_ctx,
        mir_exit_bb,
        None,
        None,
        sym_mir_state.clone(),
        BTreeMap::new(),
        &mut exit_recs,
        &mut exit_enums,
        &mut exit_rid,
        0,
    ) else {
        return Ok(None);
    };
    let Ok(LlvmSegOut {
        ret: Some(llvm_exit),
        header_branch: None,
        ..
    }) = eval_llvm_segment_block(
        llvm_fns,
        blocks,
        &llvm_exit_lbl,
        None,
        None,
        init_llvm_regs,
        sym_llvm_mem,
        0,
    ) else {
        return Ok(None);
    };

    // 8. Discharge all inductive cutpoint obligations (base, guard, break/continue parity,
    // loop-back step, break-out state, post-loop exit) in a single `QF_BV` / `QF_FPBV` Z3 query!
    let mut uses_fp = mir_cond.uses_fp()
        || llvm_cond.uses_fp()
        || mir_step.did_break.uses_fp()
        || llvm_step.did_break.uses_fp()
        || mir_exit.uses_fp()
        || llvm_exit.uses_fp();
    for vname in &var_names {
        if mir_pre[vname].uses_fp() || llvm_pre_mem.slots[&var_to_alloca[vname]].uses_fp() {
            uses_fp = true;
        }
        if let Some(m) = &mir_step.loop_locals {
            if m.get(vname).is_some_and(BvExpr::uses_fp) {
                uses_fp = true;
            }
        }
        if let Some(m) = &llvm_step.loop_mem {
            if m.slots.get(&var_to_alloca[vname]).is_some_and(BvExpr::uses_fp) {
                uses_fp = true;
            }
        }
        if let Some(m) = &mir_step.break_locals {
            if m.get(vname).is_some_and(BvExpr::uses_fp) {
                uses_fp = true;
            }
        }
        if let Some(m) = &llvm_step.break_mem {
            if m.slots.get(&var_to_alloca[vname]).is_some_and(BvExpr::uses_fp) {
                uses_fp = true;
            }
        }
    }

    let mut smt = String::with_capacity(2048);
    if uses_fp {
        smt.push_str("(set-logic QF_FPBV)\n");
    } else {
        smt.push_str("(set-logic QF_BV)\n");
    }
    for i in 0..total_syms {
        smt.push_str(&format!("(declare-const arg_{} (_ BitVec 64))\n", i));
    }
    for (i, (_, pty)) in mfn.params.iter().enumerate() {
        match pty.as_str() {
            "Int8" => smt.push_str(&format!(
                "(assert (= arg_{} ((_ sign_extend 56) ((_ extract 7 0) arg_{}))))\n",
                i, i
            )),
            "UInt8" | "Byte" => smt.push_str(&format!(
                "(assert (= arg_{} ((_ zero_extend 56) ((_ extract 7 0) arg_{}))))\n",
                i, i
            )),
            "Int16" => smt.push_str(&format!(
                "(assert (= arg_{} ((_ sign_extend 48) ((_ extract 15 0) arg_{}))))\n",
                i, i
            )),
            "UInt16" => smt.push_str(&format!(
                "(assert (= arg_{} ((_ zero_extend 48) ((_ extract 15 0) arg_{}))))\n",
                i, i
            )),
            "Int32" | "CInt" => smt.push_str(&format!(
                "(assert (= arg_{} ((_ sign_extend 32) ((_ extract 31 0) arg_{}))))\n",
                i, i
            )),
            "UInt32" | "CUInt" => smt.push_str(&format!(
                "(assert (= arg_{} ((_ zero_extend 32) ((_ extract 31 0) arg_{}))))\n",
                i, i
            )),
            "Bool" => smt.push_str(&format!(
                "(assert (or (= arg_{} #x0000000000000000) (= arg_{} #x0000000000000001)))\n",
                i, i
            )),
            _ => {}
        }
    }
    for req in fn_requires {
        smt.push_str(&format!(
            "(assert (not (= {} #x0000000000000000)))\n",
            req.to_smt()
        ));
    }
    let check_non_vacuous = !fn_requires.is_empty();
    if check_non_vacuous {
        smt.push_str("(push 1)\n(check-sat)\n(pop 1)\n");
    }

    // Optional inductive loop invariant (`MirLoopInfo.invariants`):
    // Verified soundly inside the SAME `QF_BV` proof (Base `inv(pre)` AND Step
    // `inv(s) && mir_cond && !mir_brk => inv(next)`) before guarding cutpoint parity!
    let loop_inv_clauses: Option<(String, String, Option<String>)> = mfn
        .loops
        .iter()
        .find(|l| l.hdr_bb.0 == mir_hdr && !l.invariants.is_empty())
        .and_then(|linfo| {
            let inv_pre = encode_loop_inv_conjunction(&linfo.invariants, &mir_pre, &linfo.entry_var_map)?;
            let inv_cur =
                encode_loop_inv_conjunction(&linfo.invariants, &sym_mir_state, &linfo.entry_var_map)?;
            let inv_next = mir_step
                .loop_locals
                .as_ref()
                .and_then(|mn| encode_loop_inv_conjunction(&linfo.invariants, mn, &linfo.entry_var_map));
            Some((inv_pre, inv_cur, inv_next))
        });

    let mut disjuncts: Vec<String> = Vec::new();
    // (a) Base entry state parity
    for vname in &var_names {
        let m0 = &mir_pre[vname];
        let l0 = &llvm_pre_mem.slots[&var_to_alloca[vname]];
        if m0 != l0 {
            disjuncts.push(format!("(not (= {} {}))", m0.to_smt(), l0.to_smt()));
        }
    }
    // (b) Header guard parity
    smt.push_str(&format!(
        "(define-fun mir_cond () Bool (not (= {} #x0000000000000000)))\n",
        mir_cond.to_smt()
    ));
    smt.push_str(&format!(
        "(define-fun llvm_cond () Bool (not (= {} #x0000000000000000)))\n",
        llvm_cond.to_smt()
    ));
    let has_inv = if let Some((ref inv_pre, ref inv_cur, ref inv_next)) = loop_inv_clauses {
        smt.push_str(&format!("(define-fun inv_pre () Bool {})\n", inv_pre));
        smt.push_str(&format!("(define-fun inv_cur () Bool {})\n", inv_cur));
        // Prove base invariant holds unconditionally on entry!
        disjuncts.push("(not inv_pre)".into());
        if let Some(inext) = inv_next {
            smt.push_str(&format!("(define-fun inv_next () Bool {})\n", inext));
        }
        true
    } else {
        false
    };
    let guard_inv = |cond_expr: String| -> String {
        if has_inv {
            format!("(and inv_cur {})", cond_expr)
        } else {
            cond_expr
        }
    };
    disjuncts.push(guard_inv("(not (= mir_cond llvm_cond))".into()));

    // (c1) Break-vs-Continue parity under `mir_cond`
    let has_break = mir_step.break_locals.is_some() || llvm_step.break_mem.is_some();
    smt.push_str(&format!(
        "(define-fun mir_brk () Bool (not (= {} #x0000000000000000)))\n",
        mir_step.did_break.to_smt()
    ));
    smt.push_str(&format!(
        "(define-fun llvm_brk () Bool (not (= {} #x0000000000000000)))\n",
        llvm_step.did_break.to_smt()
    ));
    if has_inv && loop_inv_clauses.as_ref().is_some_and(|(_, _, n)| n.is_some()) {
        // Prove inductive preservation of invariant across 1 loop step!
        disjuncts.push("(and inv_cur mir_cond (not mir_brk) (not inv_next))".into());
    }
    if mir_step.did_break != llvm_step.did_break {
        disjuncts.push(guard_inv("(and mir_cond (not (= mir_brk llvm_brk)))".into()));
    }

    // (c2) Loop-back (latch/continue) state parity under `mir_cond && !mir_brk`
    if let (Some(mir_next), Some(llvm_next_mem)) = (&mir_step.loop_locals, &llvm_step.loop_mem) {
        for vname in &var_names {
            let mn = &mir_next[vname];
            let ln = &llvm_next_mem.slots[&var_to_alloca[vname]];
            if mn != ln {
                disjuncts.push(guard_inv(format!(
                    "(and mir_cond (not mir_brk) (not (= {} {})))",
                    mn.to_smt(),
                    ln.to_smt()
                )));
            }
        }
    } else if mir_step.loop_locals.is_some() != llvm_step.loop_mem.is_some() {
        disjuncts.push(guard_inv("(and mir_cond (not mir_brk))".into()));
    }

    // (c3) Break-out state parity under `mir_cond && mir_brk`
    if let (Some(mir_brk_st), Some(llvm_brk_mem)) = (&mir_step.break_locals, &llvm_step.break_mem) {
        for vname in &var_names {
            let mb = &mir_brk_st[vname];
            let lb = &llvm_brk_mem.slots[&var_to_alloca[vname]];
            if mb != lb {
                disjuncts.push(guard_inv(format!(
                    "(and mir_cond mir_brk (not (= {} {})))",
                    mb.to_smt(),
                    lb.to_smt()
                )));
            }
        }
    } else if mir_step.break_locals.is_some() != llvm_step.break_mem.is_some() {
        disjuncts.push(guard_inv("(and mir_cond mir_brk)".into()));
    }

    // (d) Post-loop exit parity: under `(not mir_cond)` when no break exists, or unconditionally
    // for all states `s` entering exit block when `break` can exit from arbitrary states!
    smt.push_str(&format!("(define-fun mir_ret () (_ BitVec 64) {})\n", mir_exit.to_smt()));
    smt.push_str(&format!("(define-fun llvm_ret () (_ BitVec 64) {})\n", llvm_exit.to_smt()));
    if mir_exit != llvm_exit {
        if has_break {
            disjuncts.push(guard_inv("(not (= mir_ret llvm_ret))".into()));
        } else {
            disjuncts.push(guard_inv("(and (not mir_cond) (not (= mir_ret llvm_ret)))".into()));
        }
    }

    smt.push_str(&format!("(assert (or {}))\n", disjuncts.join(" ")));
    smt.push_str("(check-sat)\n(get-value (mir_cond llvm_cond mir_ret llvm_ret))\n");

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
                return Ok(None);
            }
        }
        let first_line = lines.next().unwrap_or("").trim();
        match first_line {
            "unsat" => Ok(Some(TvStatus::ProvedEquivalent)),
            "sat" => {
                let model = lines.collect::<Vec<_>>().join(" ");
                Ok(Some(TvStatus::Mismatch {
                    counterexample: model.trim().to_string(),
                }))
            }
            _ => Ok(None),
        }
    }
    #[cfg(target_arch = "wasm32")]
    {
        let _ = smt;
        Ok(None)
    }
}

