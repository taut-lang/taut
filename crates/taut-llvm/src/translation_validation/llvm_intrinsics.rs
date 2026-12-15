use super::llvm_eval::{check_unnamed_addr_cast, record_llvm_cast_flag_definedness};
use super::llvm_ir_parse::{
    LlvmMemState, canon_llvm_local_sym, parse_llvm_operand,
};
use super::*;

pub(super) fn parse_llvm_int_bits(ty_tok: &str) -> Option<u32> {
    ty_tok.strip_prefix('i')?.parse::<u32>().ok()
}

pub(super) fn parse_llvm_bv64_bits(ty_tok: &str) -> Result<u8, String> {
    let Some(bits) = parse_llvm_int_bits(ty_tok) else {
        return Err(format!(
            "unsupported LLVM integer type `{}` in BV64 TV subset",
            ty_tok
        ));
    };
    if bits == 0 || bits > 64 {
        return Err(format!(
            "{}LLVM integer width `{}` exceeds BV64 TV subset",
            TV_HARD_FAIL_PREFIX, ty_tok
        ));
    }
    Ok(bits as u8)
}

/// Validates that every field type of an LLVM aggregate `{ T0, T1, ... }` stays strictly within
/// the scalar BV64 TV subset (rejecting wide integers like `i128` and nested aggregates/vectors
/// fail-closed with `TV_HARD_FAIL_PREFIX`!).
pub(super) fn validate_llvm_struct_fields_bv64(fields: &[String]) -> Result<(), String> {
    for ft in fields {
        let f = ft.trim();
        if f == "double" || f == "ptr" {
            continue;
        }
        if parse_llvm_int_bits(f).is_some() {
            let _ = parse_llvm_bv64_bits(f)?;
            continue;
        }
        return Err(format!(
            "{}unsupported aggregate field type `{}` outside BV64 TV subset (fail closed)",
            TV_HARD_FAIL_PREFIX, f
        ));
    }
    Ok(())
}

pub(super) fn norm_width(expr: BvExpr, bits: u8, signed: bool) -> BvExpr {
    if bits == 64 || bits == 0 {
        expr
    } else {
        BvExpr::CastInt {
            expr: Box::new(expr),
            bits,
            signed,
        }
    }
}

/// Evaluates pure LLVM 18–22 scalar intrinsics synthesized by `-O2`/`-O3` (`InstCombine` /
/// `SimplifyCFG` / `VectorCombine`), e.g. `@llvm.smax.i64`, `@llvm.abs.i64`, `@llvm.fshl.i64`.
/// Rejects wide integer widths (`> 64` or `0`, e.g. `i128`) fail-closed with `TV_HARD_FAIL_PREFIX`,
/// and enforces the `is_int_min_poison` (`cargs[1]`) poison obligation on `@llvm.abs.iN`!
pub(super) fn try_eval_llvm_intrinsic(
    sym: &str,
    cargs: &[BvExpr],
    path_cond: &BvExpr,
    assume_checks: &mut Vec<BvExpr>,
) -> Option<Result<BvExpr, String>> {
    for (prefix, cmp_op, signed) in [
        ("llvm.smax.i", "bvsgt", true),
        ("llvm.smin.i", "bvslt", true),
        ("llvm.umax.i", "bvugt", false),
        ("llvm.umin.i", "bvult", false),
    ] {
        if let Some(w_str) = sym.strip_prefix(prefix)
            && cargs.len() == 2
        {
            let bits = match parse_llvm_bv64_bits(&format!("i{}", w_str)) {
                Ok(b) => b,
                Err(e) => return Some(Err(e)),
            };
            let a = norm_width(cargs[0].clone(), bits, signed);
            let b = norm_width(cargs[1].clone(), bits, signed);
            let c = BvExpr::Cmp(cmp_op, Box::new(a.clone()), Box::new(b.clone()));
            return Some(Ok(BvExpr::Ite(Box::new(c), Box::new(a), Box::new(b)).simplify()));
        }
    }
    if let Some(w_str) = sym.strip_prefix("llvm.abs.i")
        && cargs.len() == 2
    {
        let bits = match parse_llvm_bv64_bits(&format!("i{}", w_str)) {
            Ok(b) => b,
            Err(e) => return Some(Err(e)),
        };
        let a = norm_width(cargs[0].clone(), bits, true);
        // Per LLVM LangRef, `@llvm.abs.iN(x, true)` produces poison iff `x == INT_MIN(N)`.
        let is_poison_flag = cargs[1].clone().simplify();
        if is_poison_flag != BvExpr::Const(0) {
            let smin: i64 = if bits == 64 {
                i64::MIN
            } else {
                -(1i64 << (bits - 1))
            };
            let is_min = BvExpr::Cmp("eq", Box::new(a.clone()), Box::new(BvExpr::Const(smin)));
            let flag_nz = BvExpr::Cmp(
                "ne",
                Box::new(is_poison_flag),
                Box::new(BvExpr::Const(0)),
            );
            let defined = BvExpr::BoolNot(Box::new(bv_and_bool(flag_nz, is_min))).simplify();
            let obligation = BvExpr::Ite(
                Box::new(path_cond.clone()),
                Box::new(defined),
                Box::new(BvExpr::Const(1)),
            )
            .simplify();
            if obligation != BvExpr::Const(1) && !assume_checks.contains(&obligation) {
                assume_checks.push(obligation);
            }
        }
        let is_neg = BvExpr::Cmp("bvslt", Box::new(a.clone()), Box::new(BvExpr::Const(0)));
        let neg_a = norm_width(BvExpr::Neg(Box::new(a.clone())), bits, true);
        return Some(Ok(BvExpr::Ite(Box::new(is_neg), Box::new(neg_a), Box::new(a)).simplify()));
    }
    if sym == "llvm.fshl.i64" && cargs.len() == 3 {
        let a = cargs[0].clone();
        let b = cargs[1].clone();
        let k = BvExpr::Bin("bvand", Box::new(cargs[2].clone()), Box::new(BvExpr::Const(63)));
        let inv_k = BvExpr::Bin("bvsub", Box::new(BvExpr::Const(64)), Box::new(k.clone()));
        let hi = BvExpr::Bin("bvshl", Box::new(a.clone()), Box::new(k.clone()));
        let lo = BvExpr::Bin("bvlshr", Box::new(b), Box::new(inv_k));
        let combined = BvExpr::Bin("bvor", Box::new(hi), Box::new(lo));
        let is_zero = BvExpr::Cmp("eq", Box::new(k), Box::new(BvExpr::Const(0)));
        return Some(Ok(BvExpr::Ite(Box::new(is_zero), Box::new(a), Box::new(combined)).simplify()));
    }
    if sym == "llvm.fshr.i64" && cargs.len() == 3 {
        let a = cargs[0].clone();
        let b = cargs[1].clone();
        let k = BvExpr::Bin("bvand", Box::new(cargs[2].clone()), Box::new(BvExpr::Const(63)));
        let inv_k = BvExpr::Bin("bvsub", Box::new(BvExpr::Const(64)), Box::new(k.clone()));
        let lo = BvExpr::Bin("bvlshr", Box::new(b.clone()), Box::new(k.clone()));
        let hi = BvExpr::Bin("bvshl", Box::new(a), Box::new(inv_k));
        let combined = BvExpr::Bin("bvor", Box::new(hi), Box::new(lo));
        let is_zero = BvExpr::Cmp("eq", Box::new(k), Box::new(BvExpr::Const(0)));
        return Some(Ok(BvExpr::Ite(Box::new(is_zero), Box::new(b), Box::new(combined)).simplify()));
    }
    None
}

fn parse_llvm_bv65_operand(tok: &str, mem: &LlvmMemState) -> Result<Bv65Expr, String> {
    let t = tok.trim().trim_end_matches(',');
    let canon = canon_llvm_local_sym(t);
    if let Some(w) = mem.wide65_regs.get(&canon) {
        return Ok(w.clone());
    }
    if t == "undef" || t == "poison" {
        return Err(format!(
            "{}reachable LLVM i65 `{}` operand cannot be materialized (fail closed)",
            TV_HARD_FAIL_PREFIX, t
        ));
    }
    if let Ok(v) = t.parse::<i128>() {
        return Ok(Bv65Expr::Const((v as u128) & BV65_MASK));
    }
    if let Ok(v) = t.parse::<u128>()
        && v <= BV65_MASK
    {
        return Ok(Bv65Expr::Const(v));
    }
    Err(format!(
        "{}unresolved LLVM i65 operand `{}`",
        TV_HARD_FAIL_PREFIX, t
    ))
}

/// Evaluates exact 65-bit LLVM `-O2` SCEV instructions (`zext/sext -> i65`, unflagged `i65`
/// arithmetic/shifts with constant `< 65` shift amounts, and `trunc [nuw] [nsw] i65 -> iN` with
/// exact bit-64 poison obligations). Returns `Ok(true)` if handled, `Ok(false)` otherwise.
pub(super) fn try_eval_llvm_i65_inst(
    rhs: &str,
    dst: &str,
    regs: &mut BTreeMap<String, BvExpr>,
    mem: &mut LlvmMemState,
    path_cond: &BvExpr,
    assume_checks: &mut Vec<BvExpr>,
) -> Result<bool, String> {
    if let Some(rest) = rhs.strip_prefix("zext ") {
        let toks: Vec<&str> = rest.split_whitespace().collect();
        let mut ti = 0usize;
        let mut has_nneg = false;
        while ti < toks.len() && toks[ti] == "nneg" {
            has_nneg = true;
            ti += 1;
        }
        if ti + 3 < toks.len() && toks[ti + 2] == "to" && toks[ti + 3] == "i65" {
            let src_bits = parse_llvm_bv64_bits(toks[ti])?;
            let v = parse_llvm_operand(toks[ti + 1], regs)?;
            check_unnamed_addr_cast(toks[ti + 1], &v, mem)?;
            record_llvm_cast_flag_definedness(
                false,
                false,
                false,
                has_nneg,
                src_bits,
                64,
                &v,
                path_cond,
                assume_checks,
            );
            let v64 = if src_bits == 1 {
                BvExpr::Cmp("ne", Box::new(v), Box::new(BvExpr::Const(0)))
            } else {
                norm_width(v, src_bits, false)
            };
            mem.wide65_regs
                .insert(dst.to_string(), Bv65Expr::Zext64(Box::new(v64)));
            regs.remove(dst);
            return Ok(true);
        }
    }
    if let Some(rest) = rhs.strip_prefix("sext ") {
        let toks: Vec<&str> = rest.split_whitespace().collect();
        if toks.len() >= 4 && toks[2] == "to" && toks[3] == "i65" {
            let src_bits = parse_llvm_bv64_bits(toks[0])?;
            let v = parse_llvm_operand(toks[1], regs)?;
            check_unnamed_addr_cast(toks[1], &v, mem)?;
            let v64 = norm_width(v, src_bits, true);
            mem.wide65_regs
                .insert(dst.to_string(), Bv65Expr::Sext64(Box::new(v64)));
            regs.remove(dst);
            return Ok(true);
        }
    }
    if let Some(rest) = rhs.strip_prefix("trunc ") {
        let toks: Vec<&str> = rest.split_whitespace().collect();
        let mut ti = 0usize;
        let mut has_nuw = false;
        let mut has_nsw = false;
        while ti < toks.len() && matches!(toks[ti], "nuw" | "nsw") {
            if toks[ti] == "nuw" {
                has_nuw = true;
            } else {
                has_nsw = true;
            }
            ti += 1;
        }
        if ti + 3 < toks.len() && toks[ti] == "i65" && toks[ti + 2] == "to" {
            let dst_bits = parse_llvm_bv64_bits(toks[ti + 3])?;
            let w = parse_llvm_bv65_operand(toks[ti + 1], mem)?;
            let low64 = BvExpr::Trunc65To64(Box::new(w.clone())).simplify();
            let bit64 = BvExpr::Bit64Of65(Box::new(w)).simplify();
            let mut conds = Vec::new();
            if has_nuw {
                conds.push(
                    BvExpr::Cmp("eq", Box::new(bit64.clone()), Box::new(BvExpr::Const(0)))
                        .simplify(),
                );
                if dst_bits < 64 {
                    conds.push(
                        BvExpr::Cmp(
                            "eq",
                            Box::new(low64.clone()),
                            Box::new(norm_width(low64.clone(), dst_bits, false)),
                        )
                        .simplify(),
                    );
                }
            }
            if has_nsw {
                let sign63 =
                    BvExpr::Cmp("bvslt", Box::new(low64.clone()), Box::new(BvExpr::Const(0)));
                conds.push(BvExpr::Cmp("eq", Box::new(bit64), Box::new(sign63)).simplify());
                if dst_bits < 64 {
                    conds.push(
                        BvExpr::Cmp(
                            "eq",
                            Box::new(low64.clone()),
                            Box::new(norm_width(low64.clone(), dst_bits, true)),
                        )
                        .simplify(),
                    );
                }
            }
            for defined in conds {
                let obligation = BvExpr::Ite(
                    Box::new(path_cond.clone()),
                    Box::new(defined),
                    Box::new(BvExpr::Const(1)),
                )
                .simplify();
                if obligation != BvExpr::Const(1) && !assume_checks.contains(&obligation) {
                    assume_checks.push(obligation);
                }
            }
            regs.insert(dst.to_string(), norm_width(low64, dst_bits, false));
            return Ok(true);
        }
    }
    let toks: Vec<&str> = rhs.split_whitespace().collect();
    if toks.len() >= 4 && toks[1] == "i65" {
        let smt_op = match toks[0] {
            "add" => Some("bvadd"),
            "sub" => Some("bvsub"),
            "mul" => Some("bvmul"),
            "and" => Some("bvand"),
            "or" => Some("bvor"),
            "xor" => Some("bvxor"),
            "shl" => Some("bvshl"),
            "lshr" => Some("bvlshr"),
            "ashr" => Some("bvashr"),
            _ => None,
        };
        if let Some(sop) = smt_op {
            let a = parse_llvm_bv65_operand(toks[2], mem)?;
            let b = parse_llvm_bv65_operand(toks[3], mem)?;
            if matches!(sop, "bvshl" | "bvlshr" | "bvashr") {
                match b.clone().simplify() {
                    Bv65Expr::Const(k) if k < 65 => {}
                    _ => {
                        return Err(format!(
                            "{}non-constant or out-of-range i65 shift in `{}` (fail closed)",
                            TV_HARD_FAIL_PREFIX, rhs
                        ));
                    }
                }
            }
            mem.wide65_regs.insert(
                dst.to_string(),
                Bv65Expr::Bin(sop, Box::new(a), Box::new(b)).simplify(),
            );
            regs.remove(dst);
            return Ok(true);
        }
    }
    Ok(false)
}
