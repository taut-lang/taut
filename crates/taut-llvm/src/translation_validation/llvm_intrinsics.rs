use super::llvm_eval::{
    check_unnamed_addr_cast, has_balanced_parens_outside_quotes, record_llvm_cast_flag_definedness,
};
use super::llvm_ir_parse::{
    LlvmMemState, RET_FLAG_PTRTOINT_ORIG, RET_FLAG_UNNAMED_ADDR, TvLlvmFn, canon_llvm_local_sym,
    find_llvm_at_outside_quotes, find_matching_paren, parse_llvm_operand, scan_llvm_at_symbol,
    scan_llvm_quoted_end, scan_llvm_token, split_top_level_commas,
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

/// Parses an LLVM direct call `call [tail/fastcc/...] <ret_ty> @<sym>(<ty> <arg>, ...)` returning
/// `(symbol_name, evaluated_args, arg_taint_flags)`. NEVER resolves indirect `%reg(...)` calls!
pub(super) fn parse_llvm_direct_call(
    rhs: &str,
    regs: &BTreeMap<String, BvExpr>,
    mem: &mut LlvmMemState,
) -> Result<Option<(String, Vec<BvExpr>, Vec<u8>)>, String> {
    Ok(parse_llvm_call_args_and_sym(rhs, regs, mem, None)?
        .map(|(sym, args, taints, _)| (sym, args, taints)))
}

/// Parses a direct `@<sym>(...)` OR a verified indirect closure/fn-pointer call `%reg(...)`.
/// Indirect `%reg(...)` calls are resolved ONLY when `%reg` maps deterministically in
/// `mem.ptr_map` to `(base, 0)` where `base` is `@<fn_sym>` AND `<fn_sym>` is positively a
/// **defined function in `llvm_fns`** (NEVER a data global like `@taut_rc_inc = global i64 0`,
/// NEVER an undeclared extern, and NEVER an `llvm.*` intrinsic!). Returns `is_indirect = true`
/// so callers never dispatch indirect calls into hardcoded runtime-helper shortcuts.
pub(super) fn parse_llvm_call_with_fns(
    rhs: &str,
    regs: &BTreeMap<String, BvExpr>,
    mem: &mut LlvmMemState,
    llvm_fns: &BTreeMap<String, TvLlvmFn>,
) -> Result<Option<(String, Vec<BvExpr>, Vec<u8>, bool)>, String> {
    parse_llvm_call_args_and_sym(rhs, regs, mem, Some(llvm_fns))
}

fn parse_llvm_call_args_and_sym(
    rhs: &str,
    regs: &BTreeMap<String, BvExpr>,
    mem: &mut LlvmMemState,
    defined_fns: Option<&BTreeMap<String, TvLlvmFn>>,
) -> Result<Option<(String, Vec<BvExpr>, Vec<u8>, bool)>, String> {
    let trimmed = rhs.trim();
    let after_call = if let Some(r) = trimmed.strip_prefix("tail call ") {
        r
    } else if let Some(r) = trimmed.strip_prefix("musttail call ") {
        r
    } else if let Some(r) = trimmed.strip_prefix("notail call ") {
        r
    } else if let Some(r) = trimmed.strip_prefix("call ") {
        r
    } else {
        return Ok(None);
    };
    let direct_callee = find_llvm_at_outside_quotes(after_call).and_then(|at_pos| {
        if !has_balanced_parens_outside_quotes(&after_call[..at_pos]) {
            return None;
        }
        let (end_pos, sym) = scan_llvm_at_symbol(after_call, at_pos)?;
        let rest = &after_call[end_pos..];
        rest.trim_start().starts_with('(').then_some((sym, rest))
    });
    let (sym, rest, is_indirect) = if let Some((sym, rest)) = direct_callee {
        (sym, rest, false)
    } else {
        let Some(fns) = defined_fns else {
            return Ok(None);
        };
        let ab = after_call.as_bytes();
        let n = ab.len();
        let mut i = 0usize;
        let mut depth = 0usize;
        let mut bdepth = 0usize;
        let mut cdepth = 0usize;
        let mut found_reg: Option<(String, usize)> = None;
        while i < n {
            if depth == 0 && bdepth == 0 && cdepth == 0 && matches!(ab[i], b'[' | b'#') {
                if found_reg.is_some() {
                    break;
                }
            }
            if depth == 0 && bdepth == 0 && cdepth == 0 && ab[i] == b'%' {
                let end = if i + 1 < n && ab[i + 1] == b'"' {
                    scan_llvm_quoted_end(ab, i + 1)
                } else {
                    let mut j = i + 1;
                    while j < n
                        && (ab[j].is_ascii_alphanumeric()
                            || matches!(ab[j], b'_' | b'.' | b'-' | b'$'))
                    {
                        j += 1;
                    }
                    j
                };
                let mut next_idx = end;
                while next_idx < n && ab[next_idx].is_ascii_whitespace() {
                    next_idx += 1;
                }
                if next_idx < n && ab[next_idx] == b'(' {
                    found_reg = Some((canon_llvm_local_sym(&after_call[i..end]), end));
                    if let Some(rp) = find_matching_paren(after_call, next_idx) {
                        i = rp + 1;
                        continue;
                    }
                    break;
                }
                i = end.max(i + 1);
                continue;
            }
            if ab[i] == b'"' {
                i = scan_llvm_quoted_end(ab, i);
                continue;
            }
            match ab[i] {
                b'(' => depth += 1,
                b')' => depth = depth.saturating_sub(1),
                b'[' => bdepth += 1,
                b']' => bdepth = bdepth.saturating_sub(1),
                b'{' => cdepth += 1,
                b'}' => cdepth = cdepth.saturating_sub(1),
                _ => {}
            }
            i += 1;
        }
        let Some((reg_sym, end_pos)) = found_reg else {
            return Ok(None);
        };
        let Some((base, 0)) = mem.ptr_map.get(&reg_sym) else {
            return Ok(None);
        };
        let Some(fn_sym) = base.strip_prefix('@') else {
            return Ok(None);
        };
        if fn_sym.starts_with("llvm.") || !fns.contains_key(fn_sym) {
            return Ok(None);
        }
        (fn_sym.to_string(), &after_call[end_pos..], true)
    };
    if !rest.trim_start().starts_with('(') {
        return Ok(None);
    }
    let Some(lp) = rest.find('(') else {
        return Ok(None);
    };
    let Some(rp) = find_matching_paren(rest, lp) else {
        return Err(format!("malformed call args `{}`", rhs));
    };
    let arg_str = rest[lp + 1..rp].trim();
    let mut args = Vec::new();
    let mut arg_taints = Vec::new();
    if !arg_str.is_empty() {
        for part in split_top_level_commas(arg_str) {
            let pt = part.trim();
            if pt.is_empty() {
                continue;
            }
            if let Some(p_idx) = pt.find("ptrtoint (")
                && p_idx > 0
                && pt.as_bytes()[p_idx - 1].is_ascii_whitespace()
                && !pt[..p_idx].contains('"')
                && let Some(inner) = pt[p_idx + "ptrtoint (".len()..].strip_suffix(')')
                && let Some((v, flags)) = eval_llvm_ptrtoint(inner, mem)?
            {
                args.push(v);
                arg_taints.push(flags);
                continue;
            }
            let mut rem = pt;
            let mut last_tok = None;
            while let Some((tok, next)) = scan_llvm_token(rem) {
                last_tok = Some(tok);
                rem = next;
            }
            let val_tok = last_tok
                .ok_or_else(|| format!("malformed call arg `{}`", pt))?;
            let v = parse_llvm_operand(val_tok, regs)?.simplify();
            let flags = mem.operand_taints(val_tok, &v);
            args.push(v);
            arg_taints.push(flags);
        }
    }
    Ok(Some((sym, args, arg_taints, is_indirect)))
}

/// Evaluates an LLVM `getelementptr [inbounds] [nusw] [nuw] <ty>, ptr <base>, ...` into
/// `(base, word_offset)`, preserving quoted global names with spaces and rejecting `poison`/`undef`!
pub(super) fn eval_llvm_gep(
    rhs: &str,
    mem: &LlvmMemState,
    regs: &BTreeMap<String, BvExpr>,
) -> Result<(String, i64), String> {
    let mut rest = rhs
        .strip_prefix("getelementptr")
        .ok_or_else(|| format!("not a gep: `{}`", rhs))?
        .trim();
    loop {
        let next = rest
            .strip_prefix("inbounds")
            .or_else(|| rest.strip_prefix("nusw"))
            .or_else(|| rest.strip_prefix("nuw"))
            .filter(|r| r.starts_with(char::is_whitespace));
        if let Some(r) = next {
            rest = r.trim_start();
        } else {
            break;
        }
    }
    let parts = split_top_level_commas(rest);
    if parts.len() < 3 {
        return Err(format!("malformed gep: `{}`", rhs));
    }
    let elem_ty = parts[0];
    let (_, after_ptr_ty) =
        scan_llvm_token(parts[1]).ok_or_else(|| format!("malformed gep base: `{}`", rhs))?;
    let (base_tok, _) =
        scan_llvm_token(after_ptr_ty).ok_or_else(|| format!("malformed gep base: `{}`", rhs))?;
    if base_tok == "poison" || base_tok == "undef" {
        return Err(format!(
            "{}reachable LLVM `getelementptr ... ptr {}` (fail closed)",
            TV_HARD_FAIL_PREFIX, base_tok
        ));
    }
    let (base, base_off) = mem.resolve_ptr(base_tok);
    let idx_const = |part: &str| -> Result<i64, String> {
        let (_, after_ty) =
            scan_llvm_token(part).ok_or_else(|| format!("malformed gep idx: `{}`", part))?;
        let (tok, _) =
            scan_llvm_token(after_ty).ok_or_else(|| format!("malformed gep idx: `{}`", part))?;
        match parse_llvm_operand(tok, regs)?.simplify() {
            BvExpr::Const(k) => Ok(k),
            _ => Err(format!("non-constant gep index `{}`", part)),
        }
    };
    if elem_ty.starts_with("{ [5 x i64], [") && elem_ty.ends_with("x i64] }") && parts.len() >= 4 {
        let i0 = idx_const(parts[2])?;
        let i1 = idx_const(parts[3])?;
        if i0 != 0 {
            return Err(format!("non-zero outer struct gep index {}", i0));
        }
        let field_word_base = match i1 {
            0 => 0i64,
            1 => 5i64,
            _ => return Err(format!("unsupported stack-array struct field index {}", i1)),
        };
        let i2 = if parts.len() >= 5 { idx_const(parts[4])? } else { 0 };
        Ok((base, base_off + field_word_base + i2))
    } else if elem_ty.starts_with('[') && elem_ty.contains("x i64]") && parts.len() >= 4 {
        let i0 = idx_const(parts[2])?;
        let i1 = idx_const(parts[3])?;
        if i0 != 0 {
            return Err(format!("non-zero outer array gep index {}", i0));
        }
        Ok((base, base_off + i1))
    } else if elem_ty == "i64" && parts.len() == 3 {
        let k = idx_const(parts[2])?;
        Ok((base, base_off + k))
    } else if elem_ty == "i8" && parts.len() == 3 {
        let bytes = idx_const(parts[2])?;
        if bytes % 8 != 0 {
            return Err(format!("unaligned i8 gep offset {}", bytes));
        }
        Ok((base, base_off + bytes / 8))
    } else {
        Err(format!("unsupported gep type `{}` in `{}`", elem_ty, rhs))
    }
}

/// Evaluates `ptrtoint <src_ty> <ptr_tok> to <dst_ty>` (given `rest` after `"ptrtoint "`),
/// returning `(bv_val, provenance_flags)`. Recognizes resolved `null` pointers BEFORE allocating
/// synthetic handles, rejects `poison`/`undef`, and preserves `unnamed_addr` + `PTRTOINT_ORIG`.
pub(super) fn eval_llvm_ptrtoint(
    rest: &str,
    mem: &mut LlvmMemState,
) -> Result<Option<(BvExpr, u8)>, String> {
    let Some((src_ty, after_ty)) = scan_llvm_token(rest) else {
        return Ok(None);
    };
    if src_ty != "ptr" {
        return Ok(None);
    }
    let Some((ptr_tok, after_ptr)) = scan_llvm_token(after_ty) else {
        return Ok(None);
    };
    let Some(after_to) = after_ptr.trim_start().strip_prefix("to ") else {
        return Ok(None);
    };
    let Some((dst_ty, dst_rem)) = scan_llvm_token(after_to) else {
        return Ok(None);
    };
    let dst_rem_t = dst_rem.trim();
    if dst_ty != "i64" || (!dst_rem_t.is_empty() && !dst_rem_t.starts_with(',')) {
        return Ok(None);
    }
    if ptr_tok == "poison" || ptr_tok == "undef" {
        return Err(format!(
            "{}reachable LLVM `ptrtoint ptr {}` cannot be materialized as a concrete handle (fail closed)",
            TV_HARD_FAIL_PREFIX, ptr_tok
        ));
    }
    if ptr_tok == "null" {
        return Ok(Some((BvExpr::Const(0), 0)));
    }
    if let Some((hid, is_unnamed)) = mem.materialize_global_ptr_ex(ptr_tok) {
        mem.ptrtoint_addrs.insert(hid);
        let flags = RET_FLAG_PTRTOINT_ORIG | (if is_unnamed { RET_FLAG_UNNAMED_ADDR } else { 0 });
        return Ok(Some((BvExpr::Const(hid), flags)));
    }
    let loc = mem.resolve_ptr(ptr_tok);
    if loc.0 == "poison" || loc.0 == "undef" {
        return Err(format!(
            "{}reachable LLVM `ptrtoint` of `{}` pointer (fail closed)",
            TV_HARD_FAIL_PREFIX, loc.0
        ));
    }
    if loc.0 == "null" {
        if loc.1 == 0 {
            return Ok(Some((BvExpr::Const(0), 0)));
        }
        return Err(format!(
            "{}reachable LLVM `ptrtoint` of non-zero offset from null pointer (fail closed)",
            TV_HARD_FAIL_PREFIX
        ));
    }
    if let Some((base_hid, is_unnamed)) = mem.materialize_global_ptr_ex(&loc.0) {
        let byte_off = loc.1.checked_mul(8);
        if !is_unnamed
            && loc.1 != 0
            && !byte_off.is_some_and(|b| (0..0x1_0000_0000i64).contains(&b))
        {
            return Err(format!(
                "{}out-of-window derived global GEP offset ({} words) on `{}` cannot be safely materialized (fail closed)",
                TV_HARD_FAIL_PREFIX, loc.1, loc.0
            ));
        }
        let addr = base_hid.wrapping_add(loc.1.wrapping_mul(8));
        mem.ptrtoint_addrs.insert(addr);
        let flags = RET_FLAG_PTRTOINT_ORIG | (if is_unnamed { RET_FLAG_UNNAMED_ADDR } else { 0 });
        return Ok(Some((BvExpr::Const(addr), flags)));
    }
    let hid = mem
        .ptr_handles
        .iter()
        .find_map(|(&id, l)| (*l == loc).then_some(id))
        .unwrap_or_else(|| mem.alloc_handle(loc));
    mem.ptrtoint_addrs.insert(hid);
    Ok(Some((BvExpr::Const(hid), RET_FLAG_PTRTOINT_ORIG)))
}

/// Evaluates an LLVM scalar value expression — either an inline `ptrtoint (ptr ... to i64)`
/// constant expression or a single register/literal token — returning `(bv_val, provenance_flags)`.
pub(super) fn eval_llvm_value_expr(
    raw: &str,
    regs: &BTreeMap<String, BvExpr>,
    mem: &mut LlvmMemState,
) -> Result<(BvExpr, u8), String> {
    let mut trimmed = raw.trim();
    while let Some(after) = trimmed.strip_prefix("noundef ") {
        trimmed = after.trim_start();
    }
    if let Some(after_p) = trimmed.strip_prefix("ptrtoint")
        && let Some(inner) = after_p
            .trim_start()
            .strip_prefix('(')
            .and_then(|s| s.strip_suffix(')'))
        && let Some((v, flags)) = eval_llvm_ptrtoint(inner, mem)?
    {
        return Ok((v, flags));
    }
    let (val_tok, trailing) =
        scan_llvm_token(trimmed).ok_or_else(|| format!("malformed LLVM value `{}`", trimmed))?;
    if !trailing.trim().is_empty() {
        return Err(format!("unresolved LLVM operand `{}`", trimmed));
    }
    let v = parse_llvm_operand(val_tok, regs)?;
    let flags = mem.operand_taints(val_tok, &v);
    Ok((v, flags))
}
