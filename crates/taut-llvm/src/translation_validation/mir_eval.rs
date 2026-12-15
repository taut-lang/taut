use super::*;

// =================================================================================================
// 2. Formal MIR Operational Semantics -> BvExpr
// =================================================================================================

pub(super) struct TvMirCtx<'a> {
    pub(super) fns: BTreeMap<String, &'a MirFunction>,
    pub(super) checked_overflow: bool,
}

pub(super) const MAX_TV_CALL_DEPTH: usize = 6;

fn eval_mir_sym_handle<F>(expr: &BvExpr, f: &F) -> Option<BvExpr>
where
    F: Fn(i64) -> Option<BvExpr>,
{
    match expr {
        BvExpr::Const(hid) => f(*hid),
        BvExpr::Ite(cond, t, e) => {
            let tv = eval_mir_sym_handle(t, f)?;
            let ev = eval_mir_sym_handle(e, f)?;
            Some(BvExpr::Ite(cond.clone(), Box::new(tv), Box::new(ev)).simplify())
        }
        _ => None,
    }
}

fn eval_mir_sym_handle_partial<F>(expr: &BvExpr, f: &F) -> Option<BvExpr>
where
    F: Fn(i64) -> Option<BvExpr>,
{
    match expr {
        BvExpr::Const(hid) => f(*hid),
        BvExpr::Ite(cond, t, e) => match (
            eval_mir_sym_handle_partial(t, f),
            eval_mir_sym_handle_partial(e, f),
        ) {
            (Some(tv), Some(ev)) => {
                Some(BvExpr::Ite(cond.clone(), Box::new(tv), Box::new(ev)).simplify())
            }
            (Some(tv), None) => {
                Some(BvExpr::Ite(cond.clone(), Box::new(tv), Box::new(BvExpr::Const(0))).simplify())
            }
            (None, Some(ev)) => {
                Some(BvExpr::Ite(cond.clone(), Box::new(BvExpr::Const(0)), Box::new(ev)).simplify())
            }
            (None, None) => None,
        },
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn encode_mir_fn_with_state(
    f: &MirFunction,
    mir_ctx: &TvMirCtx<'_>,
    arg_exprs: &[BvExpr],
    records: &mut BTreeMap<i64, BTreeMap<String, BvExpr>>,
    enums: &mut BTreeMap<i64, (String, Vec<BvExpr>)>,
    next_rec_id: &mut i64,
    call_depth: usize,
) -> Result<(BvExpr, BvExpr), String> {
    if call_depth > MAX_TV_CALL_DEPTH {
        return Err("scalar helper call recursion depth exceeded".into());
    }
    if !f.inout_params.is_empty() {
        return Err("inout params outside scalar TV subset".into());
    }
    if call_depth == 0 {
        if f.param_types
            .iter()
            .any(|t| !(t.is_int_like() || t.is_float_like() || *t == MirType::Bool))
        {
            return Err("non-scalar parameter type".into());
        }
        if !(f.ret_mir_ty.is_int_like()
            || f.ret_mir_ty.is_float_like()
            || matches!(f.ret_mir_ty, MirType::Bool | MirType::Unit))
        {
            return Err("non-scalar return type".into());
        }
    }
    if f.blocks.is_empty() || arg_exprs.len() != f.params.len() {
        return Err("empty MIR function or arity mismatch".into());
    }
    let mut locals: BTreeMap<String, BvExpr> = BTreeMap::new();
    for (idx, (pname, _)) in f.params.iter().enumerate() {
        locals.insert(pname.clone(), arg_exprs[idx].clone());
    }
    let vals: BTreeMap<MirVal, BvExpr> = BTreeMap::new();
    let visits: BTreeMap<u32, usize> = BTreeMap::new();
    let mut sym_branches: usize = 0;
    eval_mir_block(
        f,
        mir_ctx,
        0,
        locals,
        vals,
        records,
        enums,
        next_rec_id,
        &visits,
        0,
        call_depth,
        &mut sym_branches,
    )
}

pub(super) fn encode_mir_fn_with_args(
    f: &MirFunction,
    mir_ctx: &TvMirCtx<'_>,
    arg_exprs: &[BvExpr],
    call_depth: usize,
) -> Result<(BvExpr, BvExpr), String> {
    let mut records: BTreeMap<i64, BTreeMap<String, BvExpr>> = BTreeMap::new();
    let mut enums: BTreeMap<i64, (String, Vec<BvExpr>)> = BTreeMap::new();
    let mut next_rec_id: i64 = -0x7000_0000_0000_0001i64;
    encode_mir_fn_with_state(
        f,
        mir_ctx,
        arg_exprs,
        &mut records,
        &mut enums,
        &mut next_rec_id,
        call_depth,
    )
}

pub(super) fn encode_mir_fn(
    f: &MirFunction,
    mir_ctx: &TvMirCtx<'_>,
) -> Result<(BvExpr, BvExpr), String> {
    let args: Vec<BvExpr> = (0..f.params.len()).map(BvExpr::Param).collect();
    encode_mir_fn_with_args(f, mir_ctx, &args, 0)
}

#[inline(never)]
pub(super) fn compute_mir_unary_trap(
    f: &MirFunction,
    dst: MirVal,
    op: &str,
    v: &BvExpr,
    is_fp: bool,
    checked_overflow: bool,
) -> Option<BvExpr> {
    if !is_fp
        && matches!(op, "-" | "Neg")
        && checked_overflow
        && !f.proved_no_overflow_vals.contains(&dst)
    {
        let min_v = match f.val_int_widths.get(&dst).copied() {
            Some((bits @ (8 | 16 | 32), true)) => -(1i64 << (bits - 1)),
            _ => i64::MIN,
        };
        return Some(BvExpr::Cmp("eq", Box::new(v.clone()), Box::new(BvExpr::Const(min_v))).simplify_shallow());
    }
    None
}

#[inline(never)]
pub(super) fn compute_mir_binop_trap(
    f: &MirFunction,
    dst: MirVal,
    op: &str,
    l: &BvExpr,
    r: &BvExpr,
    is_fp: bool,
    checked_overflow: bool,
    proved_no_overflow: bool,
    proved_nonzero_div: bool,
) -> Option<BvExpr> {
    if is_fp || !checked_overflow {
        return None;
    }
    let width = f.val_int_widths.get(&dst).copied();
    match op {
        "+" | "Add" if !proved_no_overflow => {
            let (bits, signed) = width.unwrap_or((64, true));
            Some(
                BvExpr::AddOverflow {
                    lhs: Box::new(l.clone()),
                    rhs: Box::new(r.clone()),
                    bits,
                    signed,
                }
                .simplify_shallow(),
            )
        }
        "-" | "Sub" if !proved_no_overflow => {
            let (bits, signed) = width.unwrap_or((64, true));
            Some(
                BvExpr::SubOverflow {
                    lhs: Box::new(l.clone()),
                    rhs: Box::new(r.clone()),
                    bits,
                    signed,
                }
                .simplify_shallow(),
            )
        }
        "*" | "Mul" if !proved_no_overflow => {
            let trap_c = match width {
                Some((64, false)) => BvExpr::MulOverflow {
                    lhs: Box::new(l.clone()),
                    rhs: Box::new(r.clone()),
                    signed: false,
                },
                Some((bits @ (8 | 16 | 32), true)) => {
                    let raw = BvExpr::Bin("bvmul", Box::new(l.clone()), Box::new(r.clone())).simplify_shallow();
                    BvExpr::SignedRangeOverflow {
                        expr: Box::new(raw),
                        bits,
                    }
                }
                Some((bits @ (8 | 16 | 32), false)) => {
                    let hi = ((1u64 << bits) - 1) as i64;
                    let raw = BvExpr::Bin("bvmul", Box::new(l.clone()), Box::new(r.clone())).simplify_shallow();
                    BvExpr::Cmp("bvugt", Box::new(raw), Box::new(BvExpr::Const(hi)))
                }
                _ => BvExpr::MulOverflow {
                    lhs: Box::new(l.clone()),
                    rhs: Box::new(r.clone()),
                    signed: true,
                },
            };
            Some(trap_c.simplify_shallow())
        }
        "/" | "Div" | "%" | "Mod" => {
            let is_unsigned = width.is_some_and(|(_, signed)| !signed);
            let mut acc = BvExpr::Const(0);
            if !proved_nonzero_div {
                let zc = BvExpr::Cmp("eq", Box::new(r.clone()), Box::new(BvExpr::Const(0))).simplify_shallow();
                acc = bv_or_bool(acc, zc);
            }
            if !proved_no_overflow && !is_unsigned {
                let min_val = match width {
                    Some((bits @ (8 | 16 | 32), true)) => -(1i64 << (bits - 1)),
                    _ => i64::MIN,
                };
                let is_min = BvExpr::Cmp("eq", Box::new(l.clone()), Box::new(BvExpr::Const(min_val))).simplify_shallow();
                let is_m1 = BvExpr::Cmp("eq", Box::new(r.clone()), Box::new(BvExpr::Const(-1))).simplify_shallow();
                acc = bv_or_bool(acc, bv_and_bool(is_min, is_m1));
            }
            (acc != BvExpr::Const(0)).then_some(acc)
        }
        "UDiv" | "UMod" => {
            if !proved_nonzero_div {
                Some(BvExpr::Cmp("eq", Box::new(r.clone()), Box::new(BvExpr::Const(0))).simplify_shallow())
            } else {
                None
            }
        }
        "<<" | "Shl" | ">>" | "Shr" | "UShr" if !proved_no_overflow => {
            let shift_bits = width.map(|(b, _)| b as i64).unwrap_or(64);
            Some(BvExpr::Cmp("bvuge", Box::new(r.clone()), Box::new(BvExpr::Const(shift_bits))).simplify_shallow())
        }
        _ => None,
    }
}

pub(super) const MAX_TV_BLOCK_VISITS: usize = 32;
pub(super) const MAX_TV_DEPTH: usize = 160;
pub(super) const MAX_TV_SYM_BRANCHES: usize = 64;

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn eval_mir_block_insts(
    f: &MirFunction,
    mir_ctx: &TvMirCtx<'_>,
    bb: &BasicBlock,
    locals: &mut BTreeMap<String, BvExpr>,
    vals: &mut BTreeMap<MirVal, BvExpr>,
    records: &mut BTreeMap<i64, BTreeMap<String, BvExpr>>,
    enums: &mut BTreeMap<i64, (String, Vec<BvExpr>)>,
    next_rec_id: &mut i64,
    call_depth: usize,
    cur_trap: &mut BvExpr,
) -> Result<bool, String> {
    let checked_overflow = mir_ctx.checked_overflow;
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
                if let Some(t) = compute_mir_unary_trap(f, *dst, op.as_str(), &v, is_fp, checked_overflow) {
                    *cur_trap = bv_or_bool(std::mem::replace(cur_trap, BvExpr::Const(0)), t);
                }
                let res = match op.as_str() {
                    "-" | "Neg" if is_fp => BvExpr::FpNeg(Box::new(v)),
                    "-" | "Neg" => BvExpr::Neg(Box::new(v)),
                    "!" | "Not" => BvExpr::BoolNot(Box::new(v)),
                    "~" | "BitNot" => BvExpr::BitNot(Box::new(v)),
                    other => return Err(format!("unsupported MIR unary op `{}`", other)),
                };
                vals.insert(*dst, res.simplify_shallow());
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
                    checked_overflow,
                    *proved_no_overflow,
                    *proved_nonzero_div,
                ) {
                    *cur_trap = bv_or_bool(std::mem::replace(cur_trap, BvExpr::Const(0)), t);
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
                vals.insert(*dst, res.simplify_shallow());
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
                    },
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
                let tv = vals
                    .get(target)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR field target {:?}", target))?
                    .simplify();
                let BvExpr::Const(rid) = tv else {
                    return Err("symbolic record handle outside scalar TV subset".into());
                };
                let fval = records
                    .get(&rid)
                    .and_then(|m| m.get(field))
                    .cloned()
                    .ok_or_else(|| format!("missing MIR record field `{}`", field))?;
                vals.insert(*dst, fval);
            }
            MirInst::FieldStore { dst, target, field, val } => {
                let tv = vals
                    .get(target)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR field store target {:?}", target))?
                    .simplify();
                let BvExpr::Const(rid) = tv else {
                    return Err("symbolic record handle in FieldStore".into());
                };
                let nv = vals
                    .get(val)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR field store val {:?}", val))?
                    .simplify();
                let mut fmap = records
                    .get(&rid)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR record {}", rid))?;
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
                let res = eval_mir_sym_handle(&tv, &|eid| {
                    let (actual_var, _) = enums.get(&eid)?;
                    let matched = actual_var == variant
                        || actual_var.rsplit('.').next() == Some(variant.as_str())
                        || variant.rsplit('.').next() == Some(actual_var.as_str());
                    Some(BvExpr::Const(if matched { 1 } else { 0 }))
                })
                .ok_or_else(|| "symbolic enum handle in EnumTagEq".to_string())?;
                vals.insert(*dst, res);
            }
            MirInst::EnumFieldLoad { dst, target, index, .. } => {
                let tv = vals
                    .get(target)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR enum field target {:?}", target))?
                    .simplify();
                let fval = eval_mir_sym_handle_partial(&tv, &|eid| {
                    enums.get(&eid).and_then(|(_, fs)| fs.get(*index)).cloned()
                })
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
                    let in_b = BvExpr::Cmp(
                        "bvult",
                        Box::new(iv.clone()),
                        Box::new(BvExpr::Const(elems.len() as i64)),
                    );
                    let oob = BvExpr::BoolNot(Box::new(in_b)).simplify();
                    *cur_trap = bv_or_bool(cur_trap.clone(), oob);
                    let mut acc = BvExpr::Const(0);
                    for idx_i in (0..elems.len()).rev() {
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
                    let in_b = BvExpr::Cmp(
                        "bvult",
                        Box::new(iv.clone()),
                        Box::new(BvExpr::Const(elems.len() as i64)),
                    );
                    let oob = BvExpr::BoolNot(Box::new(in_b)).simplify();
                    *cur_trap = bv_or_bool(cur_trap.clone(), oob);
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
                if callee == "list_filled" && args.len() == 2 {
                    let nv = vals
                        .get(&args[0])
                        .cloned()
                        .ok_or_else(|| "missing MIR list_filled() len arg".to_string())?
                        .simplify();
                    let vv = vals
                        .get(&args[1])
                        .cloned()
                        .ok_or_else(|| "missing MIR list_filled() val arg".to_string())?
                        .simplify();
                    if let BvExpr::Const(n) = nv
                        && (0..=64).contains(&n)
                    {
                        let new_lid = *next_rec_id;
                        *next_rec_id = next_rec_id.wrapping_sub(1);
                        enums.insert(new_lid, ("__List".into(), vec![vv; n as usize]));
                        vals.insert(*dst, BvExpr::Const(new_lid));
                        continue;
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
                if callee == "__mir_assert" {
                    if let Some(cond_val) = args.first() {
                        let cv = vals
                            .get(cond_val)
                            .cloned()
                            .ok_or_else(|| format!("missing MIR __mir_assert arg {:?}", cond_val))?
                            .simplify();
                        *cur_trap = bv_or_bool(
                            std::mem::replace(cur_trap, BvExpr::Const(0)),
                            BvExpr::Cmp("eq", Box::new(cv), Box::new(BvExpr::Const(0))),
                        );
                    }
                    vals.insert(*dst, BvExpr::Const(0));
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
                    return Err(format!("MIR call to external/unknown `{}` outside scalar TV subset", callee));
                };
                let mut eval_args = Vec::with_capacity(args.len());
                for a in args {
                    let av = vals
                        .get(a)
                        .cloned()
                        .ok_or_else(|| format!("missing MIR call arg {:?}", a))?
                        .simplify();
                    eval_args.push(av);
                }
                let (res, callee_trap) = encode_mir_fn_with_state(
                    callee_fn,
                    mir_ctx,
                    &eval_args,
                    records,
                    enums,
                    next_rec_id,
                    call_depth + 1,
                )?;
                *cur_trap = bv_or_bool(std::mem::replace(cur_trap, BvExpr::Const(0)), callee_trap);
                vals.insert(*dst, res.simplify());
            }
            MirInst::MethodCall {
                dst,
                receiver,
                method,
                args,
                inout_slot,
                ..
            } => {
                let rv = vals
                    .get(receiver)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR MethodCall receiver {:?}", receiver))?
                    .simplify();
                if matches!(method.as_str(), "len" | "byte_len") && args.is_empty() {
                    if let BvExpr::Const(lid) = rv
                        && let Some((_, fs)) = enums.get(&lid)
                    {
                        vals.insert(*dst, BvExpr::Const(fs.len() as i64));
                        continue;
                    }
                }
                if method == "push" && args.len() == 1 {
                    let nv = vals
                        .get(&args[0])
                        .cloned()
                        .ok_or_else(|| "missing MIR MethodCall push arg".to_string())?
                        .simplify();
                    if let BvExpr::Const(lid) = rv
                        && let Some((_, fs)) = enums.get(&lid).cloned()
                    {
                        let mut nfs = fs;
                        nfs.push(nv);
                        let new_lid = *next_rec_id;
                        *next_rec_id = next_rec_id.wrapping_sub(1);
                        enums.insert(new_lid, ("__List".into(), nfs));
                        if let Some(slot) = inout_slot {
                            locals.insert(slot.clone(), BvExpr::Const(new_lid));
                        }
                        vals.insert(*dst, BvExpr::Const(new_lid));
                        continue;
                    }
                }
                // Match unique `<Type>.<method>` or `<Type>__<method>` impl function in `mir_ctx.fns`
                let dot_suffix = format!(".{}", method);
                let dunder_suffix = format!("__{}", method);
                let mut matches = mir_ctx.fns.iter().filter(|(k, mf)| {
                    (k.ends_with(&dot_suffix) || k.ends_with(&dunder_suffix))
                        && mf.params.len() == args.len() + 1
                });
                if let Some((_, &callee_fn)) = matches.next()
                    && matches.next().is_none()
                {
                    let mut eval_args = Vec::with_capacity(args.len() + 1);
                    eval_args.push(rv);
                    for a in args {
                        let av = vals
                            .get(a)
                            .cloned()
                            .ok_or_else(|| format!("missing MIR MethodCall arg {:?}", a))?
                            .simplify();
                        eval_args.push(av);
                    }
                    let (res, callee_trap) = encode_mir_fn_with_state(
                        callee_fn,
                        mir_ctx,
                        &eval_args,
                        records,
                        enums,
                        next_rec_id,
                        call_depth + 1,
                    )?;
                    *cur_trap = bv_or_bool(std::mem::replace(cur_trap, BvExpr::Const(0)), callee_trap);
                    vals.insert(*dst, res.simplify());
                    continue;
                }
                return Err(format!(
                    "MIR MethodCall `{}` outside scalar TV subset",
                    method
                ));
            }
            MirInst::Trap { .. } => {
                return Ok(true);
            }
            MirInst::RcMove { .. } | MirInst::DropLocal { .. } => {}
            other => return Err(format!("MIR inst outside scalar TV subset: {:?}", other)),
        }
    }
    Ok(false)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn eval_mir_block(
    f: &MirFunction,
    mir_ctx: &TvMirCtx<'_>,
    mut bb_idx: u32,
    mut locals: BTreeMap<String, BvExpr>,
    mut vals: BTreeMap<MirVal, BvExpr>,
    records: &mut BTreeMap<i64, BTreeMap<String, BvExpr>>,
    enums: &mut BTreeMap<i64, (String, Vec<BvExpr>)>,
    next_rec_id: &mut i64,
    visits: &BTreeMap<u32, usize>,
    mut depth: usize,
    call_depth: usize,
    sym_branches: &mut usize,
) -> Result<(BvExpr, BvExpr), String> {
    let mut cur_trap = BvExpr::Const(0);
    let mut next_vis = visits.clone();
    loop {
    let cur_visits = next_vis.get(&bb_idx).copied().unwrap_or(0);
    if depth > MAX_TV_DEPTH || cur_visits >= MAX_TV_BLOCK_VISITS {
        return Err("unbounded loop or cyclic CFG outside bounded TV subset".into());
    }
    let bb: &BasicBlock = f
        .blocks
        .iter()
        .find(|b| b.id.0 == bb_idx)
        .ok_or_else(|| format!("missing MIR block bb{}", bb_idx))?;

    next_vis.insert(bb_idx, cur_visits + 1);
    if eval_mir_block_insts(
        f,
        mir_ctx,
        bb,
        &mut locals,
        &mut vals,
        records,
        enums,
        next_rec_id,
        call_depth,
        &mut cur_trap,
    )? {
        return Ok((BvExpr::Const(0), BvExpr::Const(1)));
    }

    match &bb.term {
        MirTerminator::Return(Some(v)) => {
            let rv = vals
                .get(v)
                .cloned()
                .ok_or_else(|| format!("missing MIR return val {:?}", v))?;
            return Ok((rv, cur_trap));
        }
        MirTerminator::Return(None) => return Ok((BvExpr::Const(0), cur_trap)),
        MirTerminator::Jump { target, args } => {
            if let Some(tbb) = f.blocks.iter().find(|b| b.id == *target) {
                let bound: Vec<(MirVal, BvExpr)> = tbb
                    .params
                    .iter()
                    .zip(args.iter())
                    .filter_map(|(bp, a)| vals.get(a).cloned().map(|av| (bp.val, av)))
                    .collect();
                for (bpv, av) in bound {
                    vals.insert(bpv, av);
                }
            }
            bb_idx = target.0;
            depth += 1;
            continue;
        }
        MirTerminator::Branch {
            cond,
            then_bb,
            then_args,
            else_bb,
            else_args,
        } => {
            let c = vals
                .get(cond)
                .cloned()
                .ok_or_else(|| format!("missing MIR branch cond {:?}", cond))?
                .simplify();
            if let BvExpr::Const(v) = c {
                let (tgt, targs) = if v != 0 {
                    (then_bb, then_args)
                } else {
                    (else_bb, else_args)
                };
                if let Some(tbb) = f.blocks.iter().find(|b| b.id == *tgt) {
                    let bound: Vec<(MirVal, BvExpr)> = tbb
                        .params
                        .iter()
                        .zip(targs.iter())
                        .filter_map(|(bp, a)| vals.get(a).cloned().map(|av| (bp.val, av)))
                        .collect();
                    for (bpv, av) in bound {
                        vals.insert(bpv, av);
                    }
                }
                bb_idx = tgt.0;
                depth += 1;
                continue;
            }
            *sym_branches += 1;
            if *sym_branches > MAX_TV_SYM_BRANCHES {
                return Err("symbolic branch budget exceeded (unbounded loop or CFG)".into());
            }
            let mut t_vals = vals.clone();
            if let Some(tbb) = f.blocks.iter().find(|b| b.id == *then_bb) {
                for (bp, a) in tbb.params.iter().zip(then_args.iter()) {
                    if let Some(av) = vals.get(a).cloned() {
                        t_vals.insert(bp.val, av);
                    }
                }
            }
            let mut e_vals = vals.clone();
            if let Some(ebb) = f.blocks.iter().find(|b| b.id == *else_bb) {
                for (bp, a) in ebb.params.iter().zip(else_args.iter()) {
                    if let Some(av) = vals.get(a).cloned() {
                        e_vals.insert(bp.val, av);
                    }
                }
            }
            let (tv, tt) = eval_mir_block(f, mir_ctx, then_bb.0, locals.clone(), t_vals, records, enums, next_rec_id, &next_vis, depth + 1, call_depth, sym_branches)?;
            let (ev, et) = eval_mir_block(f, mir_ctx, else_bb.0, locals, e_vals, records, enums, next_rec_id, &next_vis, depth + 1, call_depth, sym_branches)?;
            let ret = BvExpr::Ite(Box::new(c.clone()), Box::new(tv), Box::new(ev));
            let branch_trap = BvExpr::Ite(Box::new(c), Box::new(tt), Box::new(et));
            return Ok((ret, bv_or_bool(cur_trap, branch_trap)));
        }
        MirTerminator::Unreachable => return Err("unreachable MIR terminator".into()),
    }
    }
}

