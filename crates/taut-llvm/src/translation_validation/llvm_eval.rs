use super::mir_eval::{MAX_TV_BLOCK_VISITS, MAX_TV_CALL_DEPTH, MAX_TV_DEPTH, MAX_TV_SYM_BRANCHES};
use super::*;
pub(super) use super::llvm_agg::*;
pub(super) use super::llvm_intrinsics::*;
pub(super) use super::llvm_ir_parse::*;

pub(super) fn has_balanced_parens_outside_quotes(s: &str) -> bool {
    let bytes = s.as_bytes();
    let mut depth = 0isize;
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'%' && i + 1 < bytes.len() && bytes[i + 1] == b'"' {
            i = scan_llvm_quoted_end(bytes, i + 1);
            continue;
        }
        if bytes[i] == b'"' {
            i = scan_llvm_quoted_end(bytes, i);
            continue;
        }
        match bytes[i] {
            b'(' => depth += 1,
            b')' => depth -= 1,
            _ => {}
        }
        i += 1;
    }
    depth == 0
}

pub(super) const RET_FLAG_UNNAMED_ADDR: u8 = 1;
pub(super) const RET_FLAG_PTRTOINT: u8 = 2;

/// Returns `true` ONLY if `lbl` is a pure deterministic trap block containing a single
/// explicit runtime trap call (`@taut_rt_overflow_trap`, `@taut_rt_assert_fail`, `@llvm.trap`)
/// followed immediately by `unreachable`, with ZERO preceding side-effecting or UB instructions
/// (such as `@llvm.assume`). Blocks with preceding instructions or bare `unreachable` MUST NOT
/// be shortcutted and must be evaluated symbolically.
pub(super) fn is_llvm_overflow_trap_block(blocks: &BTreeMap<String, Vec<String>>, lbl: &str) -> bool {
    let Some(lines) = blocks.get(lbl) else {
        return false;
    };
    let mut saw_trap = false;
    let mut saw_unreach = false;
    for raw in lines {
        let line = strip_llvm_metadata(raw);
        let line_no_tail = line
            .strip_prefix("tail ")
            .or_else(|| line.strip_prefix("musttail "))
            .unwrap_or(line);
        if line.is_empty()
            || line.starts_with(';')
            || line_no_tail.starts_with("call void @llvm.dbg.")
            || line_no_tail.starts_with("call void @llvm.lifetime.")
            || line_no_tail.starts_with("call void @taut_trace_push(")
            || line_no_tail.starts_with("call void @taut_trace_pop(")
        {
            continue;
        }
        if !saw_trap
            && (line_no_tail.starts_with("call void @taut_rt_overflow_trap(")
                || line_no_tail.starts_with("call void @taut_rt_assert_fail(")
                || line_no_tail.starts_with("call void @llvm.trap("))
        {
            saw_trap = true;
            continue;
        }
        if saw_trap && !saw_unreach && line == "unreachable" {
            saw_unreach = true;
            continue;
        }
        return false;
    }
    saw_trap && saw_unreach
}

/// Records path-sensitive LLVM immediate-UB definedness obligations for `sdiv`/`srem`/`udiv`/`urem`:
/// - `udiv`/`urem`: `path_cond => b != 0`
/// - `sdiv`/`srem`: `path_cond => (b != 0 && !(a == signed_min(bits) && b == -1))`
/// Ensures UB instructions placed before an explicit trap (`%bad = sdiv i64 1, 0`) are NEVER
/// certified equivalent to deterministic runtime traps!
pub(super) fn record_llvm_div_rem_definedness(
    sop: &str,
    bits: u8,
    a: &BvExpr,
    b: &BvExpr,
    path_cond: &BvExpr,
    assume_checks: &mut Vec<BvExpr>,
) {
    let is_signed_div = matches!(sop, "bvsdiv" | "bvsrem");
    let is_unsigned_div = matches!(sop, "bvudiv" | "bvurem");
    if !is_signed_div && !is_unsigned_div {
        return;
    }
    let b_nonzero = BvExpr::Cmp("ne", Box::new(b.clone()), Box::new(BvExpr::Const(0)));
    let defined = if is_signed_div {
        let smin: i64 = if bits >= 64 {
            i64::MIN
        } else {
            -(1i64 << (bits - 1))
        };
        let is_min_neg1 = bv_and_bool(
            BvExpr::Cmp("eq", Box::new(a.clone()), Box::new(BvExpr::Const(smin))),
            BvExpr::Cmp("eq", Box::new(b.clone()), Box::new(BvExpr::Const(-1))),
        );
        bv_and_bool(b_nonzero, BvExpr::BoolNot(Box::new(is_min_neg1)))
    } else {
        b_nonzero
    };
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

/// Records path-sensitive poison-freedom obligations for LLVM `trunc nuw` / `trunc nsw` and
/// `zext nneg` casts so reachable poison-producing casts (e.g. `trunc nuw i64 2 to i1`) fail closed!
pub(super) fn record_llvm_cast_flag_definedness(
    is_trunc: bool,
    has_nuw: bool,
    has_nsw: bool,
    has_nneg: bool,
    src_bits: u8,
    dst_bits: u8,
    v: &BvExpr,
    path_cond: &BvExpr,
    assume_checks: &mut Vec<BvExpr>,
) {
    let mut conds = Vec::new();
    if is_trunc {
        if has_nuw {
            let src_u = norm_width(v.clone(), src_bits, false);
            let dst_u = norm_width(v.clone(), dst_bits, false);
            conds.push(BvExpr::Cmp("eq", Box::new(src_u), Box::new(dst_u)).simplify());
        }
        if has_nsw {
            let src_s = norm_width(v.clone(), src_bits, true);
            let dst_s = norm_width(v.clone(), dst_bits, true);
            conds.push(BvExpr::Cmp("eq", Box::new(src_s), Box::new(dst_s)).simplify());
        }
    } else if has_nneg {
        // Per LLVM LangRef, signed `i1 true` is `-1`, so `zext nneg i1 true` produces poison!
        let src_s = norm_width(v.clone(), src_bits, true);
        conds.push(BvExpr::Cmp("bvsge", Box::new(src_s), Box::new(BvExpr::Const(0))).simplify());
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
}

/// Records path-sensitive poison-freedom obligations for LLVM `icmp samesign`:
/// per LLVM LangRef, `icmp samesign` produces poison if the sign bits of the two
/// `bits`-wide operands differ (`(sa <s 0) != (sb <s 0)`).
pub(super) fn record_llvm_icmp_samesign_definedness(
    bits: u8,
    raw_a: &BvExpr,
    raw_b: &BvExpr,
    path_cond: &BvExpr,
    assume_checks: &mut Vec<BvExpr>,
) {
    let sa = norm_width(raw_a.clone(), bits, true);
    let sb = norm_width(raw_b.clone(), bits, true);
    let sa_neg = BvExpr::Cmp("bvslt", Box::new(sa), Box::new(BvExpr::Const(0)));
    let sb_neg = BvExpr::Cmp("bvslt", Box::new(sb), Box::new(BvExpr::Const(0)));
    let defined = BvExpr::Cmp("eq", Box::new(sa_neg), Box::new(sb_neg)).simplify();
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

/// Rejects address-dependent `icmp` comparisons on `unnamed_addr` / `local_unnamed_addr` globals
/// (allowing ONLY deterministic null checks `eq`/`ne` against `0`). Checks BOTH symbolic SSA
/// register provenance (`unnamed_addr_regs`) AND synthetic handle ranges!
pub(super) fn check_unnamed_addr_icmp(
    pred: &str,
    a_tok: &str,
    a: &BvExpr,
    b_tok: &str,
    b: &BvExpr,
    mem: &LlvmMemState,
) -> Result<(), String> {
    let a_u = mem.is_operand_unnamed_addr(a_tok, a);
    let b_u = mem.is_operand_unnamed_addr(b_tok, b);
    if !a_u && !b_u {
        return Ok(());
    }
    let a_s = a.clone().simplify();
    let b_s = b.clone().simplify();
    // Allow deterministic null checks (`eq`/`ne` against `0`) ONLY for an exact un-offset
    // base global handle (never a derived GEP/add address whose wrapping/nullness is unspecified).
    let is_exact_base = |expr: &BvExpr| {
        matches!(expr, BvExpr::Const(k) if mem.unnamed_addr_handles.contains(k))
    };
    if matches!(pred, "eq" | "ne")
        && ((a_s == BvExpr::Const(0) && !a_u && is_exact_base(&b_s))
            || (b_s == BvExpr::Const(0) && !b_u && is_exact_base(&a_s)))
    {
        return Ok(());
    }
    Err(format!(
        "{}address comparison on `unnamed_addr` global is unspecified in LLVM (fail closed)",
        TV_HARD_FAIL_PREFIX
    ))
}

/// Rejects address-dependent integer binops on `unnamed_addr` globals (allowing ONLY small
/// constant byte-offset `bvadd` for `inttoptr` field addressing, returning `Ok(true)` so the
/// result retains symbolic `unnamed_addr` taint even if chained outside 64 KiB!).
pub(super) fn check_unnamed_addr_binop(
    sop: &str,
    a_tok: &str,
    a: &BvExpr,
    b_tok: &str,
    b: &BvExpr,
    mem: &LlvmMemState,
) -> Result<bool, String> {
    let a_u = mem.is_operand_unnamed_addr(a_tok, a);
    let b_u = mem.is_operand_unnamed_addr(b_tok, b);
    if !a_u && !b_u {
        return Ok(false);
    }
    if sop == "bvadd" && a_u != b_u {
        let a_s = a.clone().simplify();
        let b_s = b.clone().simplify();
        let (base_e, off_e) = if a_u { (&a_s, &b_s) } else { (&b_s, &a_s) };
        if let (BvExpr::Const(_), BvExpr::Const(off_raw)) = (base_e, off_e)
            && (0..0x1_0000).contains(off_raw)
        {
            return Ok(true);
        }
    }
    Err(format!(
        "{}address-dependent `{}` on `unnamed_addr` global is unspecified in LLVM (fail closed)",
        TV_HARD_FAIL_PREFIX, sop
    ))
}

/// Rejects address-dependent integer casts (`trunc`/`sext`/`zext`) on `unnamed_addr` globals.
pub(super) fn check_unnamed_addr_cast(
    tok: &str,
    v: &BvExpr,
    mem: &LlvmMemState,
) -> Result<(), String> {
    if mem.is_operand_unnamed_addr(tok, v) {
        return Err(format!(
            "{}address-dependent cast on `unnamed_addr` global is unspecified in LLVM (fail closed)",
            TV_HARD_FAIL_PREFIX
        ));
    }
    Ok(())
}

/// Evaluates `@llvm.{s,u}{add,sub,mul}.with.overflow.iN` and `extractvalue { iN, i1 } %t, {0,1}`.
/// Uses token-aware direct-callee parsing (`find_llvm_at_outside_quotes` + `scan_llvm_at_symbol`)
/// so indirect calls through quoted local pointers like `%"@llvm.sadd.with.overflow.i64"` can
/// NEVER spoof an overflow intrinsic!
pub(super) fn try_eval_llvm_overflow_op_with_flag(
    rhs: &str,
    regs: &BTreeMap<String, BvExpr>,
    ov_flags: &BTreeMap<String, BvExpr>,
    mem: &LlvmMemState,
) -> Option<Result<(BvExpr, Option<BvExpr>, bool), String>> {
    let agg_handles = &mem.agg_handles;
    let agg_fields = &mem.agg_fields;
    if let Some(rest) = rhs.strip_prefix("extractvalue ")
        && let Some((fields, after_ty)) = parse_llvm_struct_type(rest)
        && fields.len() == 2
        && parse_llvm_int_bits(&fields[0]).is_some()
        && fields[1] == "i1"
    {
        if let Err(e) = parse_llvm_bv64_bits(&fields[0]) {
            return Some(Err(e));
        }
        // Overflow-shaped tuple `{ iN, i1 }` (NOT `{ i1, i64 }` unboxed Option!).
        let (agg_part, idx_part) = after_ty.split_once(',')?;
        let tup_tok = canon_llvm_local_sym(agg_part);
        let idx_str = idx_part.trim();
        if idx_str == "0" {
            if ov_flags.contains_key(&tup_tok) {
                return Some(parse_llvm_operand(&tup_tok, regs).map(|v| {
                    let t = mem.is_operand_unnamed_addr(&tup_tok, &v);
                    (v, None, t)
                }));
            }
            if let Some(agg_h) = agg_handles.get(&tup_tok)
                && let Some(ev) =
                    eval_llvm_sym_handle(agg_h, &|hid| agg_fields.get(&(hid, 0)).cloned())
            {
                let t = sym_handle_any(agg_h, &|hid| {
                    mem.unnamed_addr_agg_fields.contains(&(hid, 0))
                }) || mem.expr_mentions_unnamed_addr(&ev);
                return Some(Ok((ev, None, t)));
            }
            return Some(Err(format!(
                "{}unresolved overflow value extraction from `{}` (fail closed)",
                TV_HARD_FAIL_PREFIX, tup_tok
            )));
        }
        if idx_str == "1" {
            if let Some(fv) = ov_flags.get(&tup_tok) {
                return Some(Ok((fv.clone(), None, false)));
            }
            if let Some(agg_h) = agg_handles.get(&tup_tok)
                && let Some(ev) =
                    eval_llvm_sym_handle(agg_h, &|hid| agg_fields.get(&(hid, 1)).cloned())
            {
                let t = sym_handle_any(agg_h, &|hid| {
                    mem.unnamed_addr_agg_fields.contains(&(hid, 1))
                }) || mem.expr_mentions_unnamed_addr(&ev);
                return Some(Ok((ev, None, t)));
            }
            return Some(Err(format!(
                "{}unresolved overflow flag extraction from `{}` (fail closed)",
                TV_HARD_FAIL_PREFIX, tup_tok
            )));
        }
    }
    let after_call = rhs
        .strip_prefix("tail call ")
        .or_else(|| rhs.strip_prefix("musttail call "))
        .or_else(|| rhs.strip_prefix("notail call "))
        .or_else(|| rhs.strip_prefix("call "))?;
    let at_pos = find_llvm_at_outside_quotes(after_call)?;
    if !has_balanced_parens_outside_quotes(&after_call[..at_pos]) {
        return None;
    }
    let (end_pos, sym) = scan_llvm_at_symbol(after_call, at_pos)?;
    let rest_after_sym = &after_call[end_pos..];
    if !rest_after_sym.trim_start().starts_with('(') {
        return None;
    }
    let bv_op = if sym.starts_with("llvm.sadd.with.overflow.i")
        || sym.starts_with("llvm.uadd.with.overflow.i")
    {
        "bvadd"
    } else if sym.starts_with("llvm.ssub.with.overflow.i")
        || sym.starts_with("llvm.usub.with.overflow.i")
    {
        "bvsub"
    } else if sym.starts_with("llvm.smul.with.overflow.i")
        || sym.starts_with("llvm.umul.with.overflow.i")
    {
        "bvmul"
    } else {
        return None;
    };
    let open = rest_after_sym.find('(')?;
    let close = find_matching_paren(rest_after_sym, open)?;
    let w_tok = sym.rsplit('.').next().unwrap_or("");
    let bits = match parse_llvm_bv64_bits(w_tok) {
        Ok(b) => b,
        Err(e) => return Some(Err(e)),
    };
    let is_signed = sym.contains(".sadd.") || sym.contains(".ssub.") || sym.contains(".smul.");
    let arg_str = &rest_after_sym[open + 1..close];
    let parts = split_top_level_commas(arg_str);
    if parts.len() == 2 {
        let a_tok = parts[0].split_whitespace().last()?;
        let b_tok = parts[1].split_whitespace().last()?;
        return Some((|| {
            let raw_a = parse_llvm_operand(a_tok, regs)?;
            let raw_b = parse_llvm_operand(b_tok, regs)?;
            if mem.is_operand_unnamed_addr(a_tok, &raw_a)
                || mem.is_operand_unnamed_addr(b_tok, &raw_b)
            {
                return Err(format!(
                    "{}overflow intrinsic `@{}` on `unnamed_addr` global address is unspecified in LLVM (fail closed)",
                    TV_HARD_FAIL_PREFIX, sym
                ));
            }
            let res_tainted = false;
            let a = norm_width(raw_a, bits, is_signed).simplify_shallow();
            let b = norm_width(raw_b, bits, is_signed).simplify_shallow();
            let raw_res =
                BvExpr::Bin(bv_op, Box::new(a.clone()), Box::new(b.clone())).simplify_shallow();
            let res = norm_width(raw_res.clone(), bits, is_signed).simplify_shallow();
            let flag = match (bv_op, is_signed) {
                ("bvadd", signed) => BvExpr::AddOverflow {
                    lhs: Box::new(a),
                    rhs: Box::new(b),
                    bits,
                    signed,
                },
                ("bvsub", signed) => BvExpr::SubOverflow {
                    lhs: Box::new(a),
                    rhs: Box::new(b),
                    bits,
                    signed,
                },
                ("bvmul", signed) => {
                    if bits <= 32 {
                        BvExpr::Cmp("ne", Box::new(raw_res), Box::new(res.clone()))
                    } else if bits == 64 {
                        BvExpr::MulOverflow {
                            lhs: Box::new(a),
                            rhs: Box::new(b),
                            signed,
                        }
                    } else {
                        return Err(format!(
                            "{}unsupported mul.with.overflow width `i{}` (33..=63) in BV64 TV subset (fail closed)",
                            TV_HARD_FAIL_PREFIX, bits
                        ));
                    }
                }
                _ => return Err(format!("unsupported overflow intrinsic op `{}`", bv_op)),
            };
            Ok((res, Some(flag.simplify_shallow()), res_tainted))
        })());
    }
    None
}

#[inline(never)]
fn eval_llvm_leading_phis(
    lines: &[String],
    label: &str,
    prev_label: Option<&str>,
    regs: &mut BTreeMap<String, BvExpr>,
    mem: &mut LlvmMemState,
) -> Result<usize, String> {
    let mut idx = 0usize;
    let pred = prev_label
        .ok_or_else(|| format!("phi in entry block `%{}` without predecessor", label))?;
    let entry_regs = regs.clone();
    let entry_aggs = mem.agg_handles.clone();
    let entry_ptrs = mem.ptr_map.clone();
    let entry_unnamed = mem.unnamed_addr_regs.clone();
    let entry_p2i = mem.ptrtoint_regs.clone();
    let mut phi_updates: Vec<(String, BvExpr, bool, bool, bool)> = Vec::new();
    let mut ptr_phi_updates: Vec<(String, (String, i64))> = Vec::new();
    while idx < lines.len() {
        let raw_line = &lines[idx];
        let line = strip_llvm_metadata(raw_line);
        if let Some((lhs_raw, rhs_raw)) = split_llvm_assignment(line)
            && let Some(rest) = rhs_raw.strip_prefix("phi ")
        {
            let is_agg_phi = rest.trim_start().starts_with('{');
            let is_ptr_phi = rest.trim_start().starts_with("ptr ");
            if is_agg_phi
                && let Some((fields, _)) = parse_llvm_struct_type(rest)
            {
                validate_llvm_struct_fields_bv64(&fields)?;
            }
            let mut found_val = None;
            let mut found_ptr: Option<(String, i64)> = None;
            let mut found_tainted = false;
            let mut found_p2i = false;
            for (val_part, lbl_part) in parse_llvm_phi_incoming_pairs(rest) {
                if canon_llvm_local_sym(lbl_part).strip_prefix('%') == Some(pred) {
                    let vt = val_part.trim();
                    let vt_canon = canon_llvm_local_sym(vt);
                    if is_ptr_phi {
                        if vt == "poison" || vt == "undef" {
                            return Err(format!(
                                "{}reachable LLVM `phi ptr` incoming `{}` (fail closed)",
                                TV_HARD_FAIL_PREFIX, vt
                            ));
                        }
                        if let Some(loc) = entry_ptrs.get(&vt_canon) {
                            found_ptr = Some(loc.clone());
                        } else if let Some(canon) = canon_llvm_global_sym(vt) {
                            found_ptr = Some((canon, 0));
                        } else if vt == "null" {
                            found_ptr = Some(("null".to_string(), 0));
                        }
                    } else if is_agg_phi {
                        if vt == "undef" || vt == "poison" {
                            found_val = Some(BvExpr::Const(mem.alloc_agg_id()));
                        } else if vt == "zeroinitializer"
                            && let Some((fields, _)) = parse_llvm_struct_type(rest)
                        {
                            let aid = mem.alloc_agg_id();
                            for fi in 0..(fields.len() as i64) {
                                mem.agg_fields.insert((aid, fi), BvExpr::Const(0));
                            }
                            found_val = Some(BvExpr::Const(aid));
                        } else {
                            found_val = entry_aggs.get(&vt_canon).cloned();
                        }
                    } else if let Some(after_p) = vt.strip_prefix("ptrtoint")
                        && let Some(inner) = after_p
                            .trim_start()
                            .strip_prefix('(')
                            .and_then(|s| s.strip_suffix(')'))
                        && let Some((pv, ptainted)) = eval_llvm_ptrtoint(inner, mem)?
                    {
                        found_tainted = ptainted || mem.expr_mentions_unnamed_addr(&pv);
                        found_p2i = mem.expr_mentions_ptrtoint_addr(&pv);
                        found_val = Some(pv);
                    } else {
                        let pv = parse_llvm_operand(vt, &entry_regs)?;
                        found_tainted = entry_unnamed.contains(&vt_canon)
                            || mem.expr_mentions_unnamed_addr(&pv);
                        found_p2i = entry_p2i.contains(&vt_canon)
                            || mem.expr_mentions_ptrtoint_addr(&pv);
                        found_val = Some(pv);
                    }
                    break;
                }
            }
            if is_ptr_phi {
                let loc = found_ptr.ok_or_else(|| {
                    format!("phi ptr `{}` missing incoming pred `%{}`", line, pred)
                })?;
                ptr_phi_updates.push((canon_llvm_local_sym(lhs_raw), loc));
            } else {
                let v = found_val
                    .ok_or_else(|| format!("phi `{}` missing incoming pred `%{}`", line, pred))?;
                phi_updates.push((canon_llvm_local_sym(lhs_raw), v, is_agg_phi, found_tainted, found_p2i));
            }
            idx += 1;
            continue;
        }
        break;
    }
    for (dst, loc) in ptr_phi_updates {
        mem.ptr_map.insert(dst.clone(), loc);
        mem.agg_handles.remove(&dst);
        regs.remove(&dst);
    }
    for (dst, v, is_agg, tainted, p2i) in phi_updates {
        if is_agg {
            mem.agg_handles.insert(dst.clone(), v);
            mem.set_reg_unnamed_addr(&dst, false);
            mem.set_reg_ptrtoint(&dst, false);
            regs.remove(&dst);
        } else {
            mem.agg_handles.remove(&dst);
            mem.set_reg_unnamed_addr(&dst, tainted);
            mem.set_reg_ptrtoint(&dst, p2i);
            regs.insert(dst, v);
        }
    }
    Ok(idx)
}

fn is_unmodified_p2i_expr(e: &BvExpr, mem: &LlvmMemState) -> bool {
    match e {
        BvExpr::Const(k) => mem.ptrtoint_addrs.contains(k),
        BvExpr::Ite(_, t, f) => {
            (is_unmodified_p2i_expr(t, mem) || matches!(t.as_ref(), BvExpr::Const(0)))
                && (is_unmodified_p2i_expr(f, mem) || matches!(f.as_ref(), BvExpr::Const(0)))
        }
        _ => false,
    }
}

pub(super) fn check_ptrtoint_icmp(
    pred: &str,
    a_tok: &str,
    raw_a: &BvExpr,
    b_tok: &str,
    raw_b: &BvExpr,
    mem: &LlvmMemState,
) -> Result<(), String> {
    let a_p2i = mem.is_operand_ptrtoint(a_tok, raw_a);
    let b_p2i = mem.is_operand_ptrtoint(b_tok, raw_b);
    if !a_p2i && !b_p2i {
        return Ok(());
    }
    if !matches!(pred, "eq" | "ne") {
        return Err(format!(
            "{}ordered `icmp {}` on synthetic `ptrtoint` address is non-portable (fail closed)",
            TV_HARD_FAIL_PREFIX, pred
        ));
    }
    let a_ok = a_p2i && is_unmodified_p2i_expr(raw_a, mem);
    let b_ok = b_p2i && is_unmodified_p2i_expr(raw_b, mem);
    let a_zero = !a_p2i && *raw_a == BvExpr::Const(0);
    let b_zero = !b_p2i && *raw_b == BvExpr::Const(0);
    if !((a_ok && b_ok) || (a_ok && b_zero) || (b_ok && a_zero)) {
        return Err(format!(
            "{}comparing arithmetic/derived `ptrtoint` address or comparing against arbitrary integer is non-portable (fail closed)",
            TV_HARD_FAIL_PREFIX
        ));
    }
    Ok(())
}

#[inline(never)]
fn eval_llvm_store_stmt(
    rest: &str,
    line: &str,
    regs: &BTreeMap<String, BvExpr>,
    mem: &mut LlvmMemState,
) -> Result<bool, String> {
    if eval_llvm_agg_store(rest, line, mem)? {
        return Ok(true);
    }
    let parts = split_top_level_commas(rest);
    if parts.len() >= 2 {
        let (_, after_ty) =
            scan_llvm_token(parts[0]).ok_or_else(|| format!("malformed store val: `{}`", line))?;
        let ptr_tok = extract_llvm_ptr_operand(parts[1], line)?;
        let (v, tainted) = eval_llvm_value_expr(after_ty, regs, mem)?;
        let val_p2i = mem.is_operand_ptrtoint(after_ty.trim(), &v);
        let flags = (if tainted { RET_FLAG_UNNAMED_ADDR } else { 0 })
            | (if val_p2i { RET_FLAG_PTRTOINT } else { 0 });
        let v = v.simplify_shallow();
        let (base, off) = mem.resolve_ptr(ptr_tok);
        mem.write_scalar_slot(&base, off, v, flags);
        return Ok(true);
    }
    Ok(false)
}

#[inline(never)]
pub(super) fn eval_llvm_slot_set_stmt(
    line: &str,
    regs: &BTreeMap<String, BvExpr>,
    mem: &mut LlvmMemState,
) -> Result<bool, String> {
    if let Some((_, cargs, arg_taints)) = parse_llvm_direct_call(line, regs, mem)? {
        if cargs.len() == 3 {
            let val_flags = arg_taints.get(2).copied().unwrap_or(0);
            if let BvExpr::Const(hid) = &cargs[0] {
                if let BvExpr::Const(sidx) = &cargs[1] {
                    let (base, off) = mem.resolve_handle_backing(*hid).ok_or_else(|| {
                        format!(
                            "{}unresolved handle backing in slot setter `{}` (fail closed)",
                            TV_HARD_FAIL_PREFIX, line
                        )
                    })?;
                    mem.write_scalar_slot(&base, off + 5 + *sidx, cargs[2].clone(), val_flags);
                    return Ok(true);
                } else if let Some(&llen) = mem.list_lens.get(hid) {
                    let (base, off) = mem.resolve_handle_backing(*hid).ok_or_else(|| {
                        format!(
                            "{}unresolved handle backing in symbolic slot setter `{}` (fail closed)",
                            TV_HARD_FAIL_PREFIX, line
                        )
                    })?;
                    mem.invalidate_agg_slots_for_base(&base);
                    for idx_i in 0..llen {
                        if let Some(old_v) = mem.enum_slots.get(&(*hid, idx_i)).cloned() {
                            let sk = LlvmMemState::slot_key(&base, off + 5 + idx_i);
                            let old_flags = (if mem.unnamed_addr_enum_slots.contains(&(*hid, idx_i))
                                || mem.unnamed_addr_slots.contains(&sk)
                            {
                                RET_FLAG_UNNAMED_ADDR
                            } else {
                                0
                            }) | (if mem.ptrtoint_slots.contains(&sk) {
                                RET_FLAG_PTRTOINT
                            } else {
                                0
                            });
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
                            .simplify_shallow();
                            mem.write_scalar_slot(&base, off + 5 + idx_i, nv, old_flags | val_flags);
                        } else {
                            let sk = LlvmMemState::slot_key(&base, off + 5 + idx_i);
                            mem.slots.remove(&sk);
                            mem.unnamed_addr_slots.remove(&sk);
                            mem.ptrtoint_slots.remove(&sk);
                        }
                    }
                    return Ok(true);
                }
            }
        }
    }
    Ok(false)
}

enum SwitchStep {
    Jump(String),
    Done(BvExpr, BvExpr, Box<LlvmMemState>, u8),
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn eval_llvm_switch_term(
    rest: &str,
    lines: &[String],
    idx: &mut usize,
    llvm_fns: &BTreeMap<String, TvLlvmFn>,
    blocks: &BTreeMap<String, Vec<String>>,
    label: &str,
    regs: BTreeMap<String, BvExpr>,
    ov_flags: BTreeMap<String, BvExpr>,
    mem: Box<LlvmMemState>,
    next_vis: &BTreeMap<String, usize>,
    depth: usize,
    call_depth: usize,
    sym_branches: &mut usize,
    path_cond: BvExpr,
    cur_trap: BvExpr,
    emitted_assume_checks: &mut Vec<BvExpr>,
) -> Result<SwitchStep, String> {
    let mut full = rest.to_string();
    while !full.contains(']') && *idx < lines.len() {
        full.push(' ');
        full.push_str(lines[*idx].trim());
        *idx += 1;
    }
    let Some((head, body_with_close)) = full.split_once('[') else {
        return Err(format!("malformed LLVM switch: `{}`", full));
    };
    let body = body_with_close.split(']').next().unwrap_or("").trim();
    let head_parts: Vec<&str> = head.split(',').map(|s| s.trim()).collect();
    if head_parts.len() != 2 {
        return Err(format!("malformed LLVM switch header: `{}`", head));
    }
    let (_, after_ty) =
        scan_llvm_token(head_parts[0]).ok_or_else(|| format!("malformed switch scrutinee: `{}`", head))?;
    let (val_tok, _) =
        scan_llvm_token(after_ty).ok_or_else(|| format!("malformed switch scrutinee: `{}`", head))?;
    let scrut = parse_llvm_operand(val_tok, &regs)?.simplify();
    if mem.is_operand_unnamed_addr(val_tok, &scrut) {
        return Err(format!(
            "{}branching (`switch`) on `unnamed_addr` global address `{}` is unspecified in LLVM (fail closed)",
            TV_HARD_FAIL_PREFIX, val_tok
        ));
    }
    let def_lbl = head_parts[1]
        .strip_prefix("label %")
        .ok_or_else(|| format!("bad switch default `{}`", head_parts[1]))?
        .trim();
    let body_toks: Vec<&str> = body.split_whitespace().collect();
    let mut cases: Vec<(i64, String)> = Vec::new();
    let mut bi = 0usize;
    while bi + 3 < body_toks.len() {
        let k_str = body_toks[bi + 1].trim_end_matches(',');
        let k = k_str
            .parse::<i64>()
            .map_err(|_| format!("bad switch case int `{}`", k_str))?;
        let lbl = body_toks[bi + 3]
            .strip_prefix('%')
            .ok_or_else(|| format!("bad switch target `{}`", body_toks[bi + 3]))?;
        cases.push((k, lbl.to_string()));
        bi += 4;
    }
    if let BvExpr::Const(kv) = scrut {
        let tgt = cases
            .iter()
            .find(|(k, _)| *k == kv)
            .map(|(_, l)| l.as_str())
            .unwrap_or(def_lbl)
            .to_string();
        return Ok(SwitchStep::Jump(tgt));
    }
    *sym_branches += cases.len();
    if *sym_branches > MAX_TV_SYM_BRANCHES {
        return Err(format!("symbolic branch budget exceeded in switch at `%{}`", label));
    }
    let mut def_path = path_cond.clone();
    for (k, _) in &cases {
        let ne_k = BvExpr::Cmp("ne", Box::new(scrut.clone()), Box::new(BvExpr::Const(*k)));
        def_path = BvExpr::Ite(Box::new(def_path), Box::new(ne_k), Box::new(BvExpr::Const(0)))
            .simplify();
    }
    let (mut acc, mut acc_trap, mut acc_mem, mut acc_tainted) = eval_llvm_block_with_assumes(
        llvm_fns,
        blocks,
        def_lbl,
        Some(label),
        regs.clone(),
        ov_flags.clone(),
        mem.clone(),
        next_vis,
        depth + 1,
        call_depth,
        sym_branches,
        def_path,
        emitted_assume_checks,
    )?;
    let mut arm_base_mem = mem;
    arm_base_mem.sync_sibling_alloc_state_from(&acc_mem);
    for (k, clbl) in cases.into_iter().rev() {
        let cond = BvExpr::Cmp("eq", Box::new(scrut.clone()), Box::new(BvExpr::Const(k)));
        let arm_path = bv_and_bool(path_cond.clone(), cond.clone());
        let (arm_v, arm_trap, arm_mem, arm_tainted) = eval_llvm_block_with_assumes(
            llvm_fns,
            blocks,
            &clbl,
            Some(label),
            regs.clone(),
            ov_flags.clone(),
            arm_base_mem.clone(),
            next_vis,
            depth + 1,
            call_depth,
            sym_branches,
            arm_path,
            emitted_assume_checks,
        )?;
        arm_base_mem.sync_sibling_alloc_state_from(&arm_mem);
        acc_mem = LlvmMemState::merge_branch_memories(&cond, &arm_mem, &acc_mem, false)?;
        acc = BvExpr::Ite(Box::new(cond.clone()), Box::new(arm_v), Box::new(acc));
        acc_trap = BvExpr::Ite(Box::new(cond), Box::new(arm_trap), Box::new(acc_trap));
        acc_tainted |= arm_tainted;
    }
    Ok(SwitchStep::Done(
        acc,
        bv_or_bool(cur_trap, acc_trap),
        acc_mem,
        acc_tainted,
    ))
}

#[allow(clippy::too_many_arguments)]
pub(super) fn eval_llvm_block_with_assumes(
    llvm_fns: &BTreeMap<String, TvLlvmFn>,
    blocks: &BTreeMap<String, Vec<String>>,
    label_init: &str,
    prev_label_init: Option<&str>,
    mut regs: BTreeMap<String, BvExpr>,
    mut ov_flags: BTreeMap<String, BvExpr>,
    mut mem: Box<LlvmMemState>,
    visits: &BTreeMap<String, usize>,
    mut depth: usize,
    call_depth: usize,
    sym_branches: &mut usize,
    mut path_cond: BvExpr,
    emitted_assume_checks: &mut Vec<BvExpr>,
) -> Result<(BvExpr, BvExpr, Box<LlvmMemState>, u8), String> {
    let mut cur_label = label_init.to_string();
    let mut prev_label_owned: Option<String> = prev_label_init.map(str::to_string);
    let mut next_vis = visits.clone();
    let mut cur_trap = BvExpr::Const(0);
    'cfg: loop {
    let label = cur_label.as_str();
    let prev_label = prev_label_owned.as_deref();
    let cur_visits = next_vis.get(label).copied().unwrap_or(0);
    if depth > MAX_TV_DEPTH || cur_visits >= MAX_TV_BLOCK_VISITS {
        return Err(format!("unbounded LLVM CFG loop at `%{}` outside bounded TV subset", label));
    }
    let lines = blocks
        .get(label)
        .ok_or_else(|| format!("missing LLVM block `%{}`", label))?;
    next_vis.insert(label.to_string(), cur_visits + 1);

    // Snapshot incoming register environment for simultaneous parallel-`phi` evaluation at block entry.
    let mut idx = if lines
        .first()
        .is_some_and(|l| split_llvm_assignment(l.trim()).is_some_and(|(_, r)| r.starts_with("phi ")))
    {
        eval_llvm_leading_phis(lines, label, prev_label, &mut regs, &mut mem)?
    } else {
        0
    };

    while idx < lines.len() {
        let raw_line = &lines[idx];
        idx += 1;
        // Strip trailing metadata `, !tbaa ...` / `, !dbg ...`
        let line = strip_llvm_metadata(raw_line);
        let line_no_tail = line
            .strip_prefix("tail ")
            .or_else(|| line.strip_prefix("musttail "))
            .unwrap_or(line);
        if line_no_tail.starts_with("call void @llvm.assume(") {
            // NEVER blindly assume LLVM IR `@llvm.assume(i1 %cond)` (which would allow vacuous
            // proofs on UB assumes!). Instead, record `(path_cond => cond != 0)` as a PROOF
            // OBLIGATION verified against source `FnDecl.requires`! Fail closed if malformed.
            let Some((_, cargs, _)) = parse_llvm_direct_call(line_no_tail, &regs, &mut mem)? else {
                return Err(format!("{}malformed @llvm.assume call: `{}`", TV_HARD_FAIL_PREFIX, line));
            };
            if cargs.len() != 1 {
                return Err(format!(
                    "{}unexpected @llvm.assume arity {}: `{}`",
                    TV_HARD_FAIL_PREFIX,
                    cargs.len(),
                    line
                ));
            }
            let obligation = BvExpr::Ite(
                Box::new(path_cond.clone()),
                Box::new(BvExpr::Cmp(
                    "ne",
                    Box::new(cargs[0].clone()),
                    Box::new(BvExpr::Const(0)),
                )),
                Box::new(BvExpr::Const(1)),
            )
            .simplify();
            if obligation != BvExpr::Const(1) && !emitted_assume_checks.contains(&obligation) {
                emitted_assume_checks.push(obligation);
            }
            continue;
        }
        if line_no_tail.starts_with("call void @llvm.lifetime.")
            || line_no_tail.starts_with("call void @llvm.dbg.")
            || line_no_tail.starts_with("call void @taut_trace_push(")
            || line_no_tail.starts_with("call void @taut_trace_pop(")
            || line_no_tail.starts_with("call void @__tn_rc_inc(")
            || line_no_tail.starts_with("call void @__tn_rc_dec(")
            || line_no_tail.starts_with("call void @taut_rc_inc(")
            || line_no_tail.starts_with("call void @taut_rc_dec(")
            || line_no_tail.starts_with("call void @taut_rc_free_obj(")
            || line_no_tail.starts_with("call void @__tn_rc_set_rc_mask(")
            || line_no_tail.starts_with("call void @__tn_assume_unique(")
        {
            continue;
        }
        if line.starts_with("call void @__tn_slot_set_prim(")
            || line.starts_with("call void @__tn_slot_set(")
            || line.starts_with("call void @__tn_slot_set_rc(")
            || line.starts_with("call void @__tn_list_set_prim_unchecked(")
            || line.starts_with("call void @__tn_list_set_prim_nonnull(")
            || line.starts_with("call void @__tn_list_set_prim(")
        {
            if eval_llvm_slot_set_stmt(line, &regs, &mut mem)? {
                continue;
            }
        }
        if line_no_tail.starts_with("call void @taut_rt_overflow_trap(")
            || line_no_tail.starts_with("call void @taut_rt_assert_fail(")
            || line_no_tail.starts_with("call void @llvm.trap(")
        {
            return Ok((BvExpr::Const(0), BvExpr::Const(1), mem, 0));
        }
        if line == "unreachable" {
            // Bare LLVM `unreachable` (not preceded by a deterministic runtime trap) is LLVM
            // Undefined Behavior, NEVER equivalent to a runtime trap! Prove it is unreachable
            // under `fn_requires` (`path_cond == 0`) or fail with a counterexample.
            let no_ub = BvExpr::BoolNot(Box::new(path_cond.clone())).simplify();
            if no_ub != BvExpr::Const(1) && !emitted_assume_checks.contains(&no_ub) {
                emitted_assume_checks.push(no_ub);
            }
            return Ok((BvExpr::Const(0), cur_trap, mem, 0));
        }
        if let Some(rest) = line.strip_prefix("ret ") {
            let trimmed_r = rest.trim();
            if trimmed_r == "void" {
                return Ok((BvExpr::Const(0), cur_trap, mem, 0));
            }
            if trimmed_r.starts_with('{') {
                let val_tok = trimmed_r.split_whitespace().last().unwrap_or("");
                if let Some(agg_h) = mem.agg_handles.get(&canon_llvm_local_sym(val_tok)).cloned() {
                    return Ok((agg_h, cur_trap, mem, 0));
                }
            }
            if let Some((_, after_ty)) = scan_llvm_token(trimmed_r)
                && !after_ty.trim().is_empty()
            {
                let (rv, ret_tainted) = eval_llvm_value_expr(after_ty, &regs, &mut mem)?;
                let ret_p2i = mem.is_operand_ptrtoint(after_ty.trim(), &rv);
                let flags = (if ret_tainted { RET_FLAG_UNNAMED_ADDR } else { 0 })
                    | (if ret_p2i { RET_FLAG_PTRTOINT } else { 0 });
                return Ok((rv.simplify(), cur_trap, mem, flags));
            }
            return Err(format!("malformed LLVM ret: `{}`", line));
        }
        if let Some(rest) = line.strip_prefix("br label %") {
            let tgt = rest.trim().to_string();
            prev_label_owned = Some(cur_label);
            cur_label = tgt;
            depth += 1;
            continue 'cfg;
        }
        if let Some(rest) = line.strip_prefix("br i1 ") {
            // `br i1 %c, label %t, label %e`
            let parts = split_top_level_commas(rest);
            if parts.len() != 3 {
                return Err(format!("malformed LLVM conditional br: `{}`", line));
            }
            let c = parse_llvm_operand(parts[0], &regs)?.simplify();
            if mem.is_operand_unnamed_addr(parts[0], &c) {
                return Err(format!(
                    "{}branching (`br i1`) on `unnamed_addr` global address `{}` is unspecified in LLVM (fail closed)",
                    TV_HARD_FAIL_PREFIX, parts[0]
                ));
            }
            let t_lbl = parts[1]
                .strip_prefix("label %")
                .ok_or_else(|| format!("bad br target `{}`", parts[1]))?;
            let e_lbl = parts[2]
                .strip_prefix("label %")
                .ok_or_else(|| format!("bad br target `{}`", parts[2]))?;
            let t_is_trap = is_llvm_overflow_trap_block(blocks, t_lbl);
            let e_is_trap = is_llvm_overflow_trap_block(blocks, e_lbl);
            if t_is_trap && e_is_trap {
                return Ok((BvExpr::Const(0), BvExpr::Const(1), mem, 0));
            }
            if t_is_trap && !e_is_trap {
                // Taking `t_lbl` traps (`c != 0`); record exact trap condition and continue on `e_lbl`.
                let cond_true = BvExpr::Cmp("ne", Box::new(c.clone()), Box::new(BvExpr::Const(0))).simplify_shallow();
                cur_trap = bv_or_bool(cur_trap, cond_true);
                path_cond = bv_and_bool(path_cond, BvExpr::BoolNot(Box::new(c)).simplify_shallow());
                prev_label_owned = Some(cur_label);
                cur_label = e_lbl.to_string();
                depth += 1;
                continue 'cfg;
            }
            if e_is_trap && !t_is_trap {
                // Taking `e_lbl` traps (`c == 0`); record exact trap condition and continue on `t_lbl`.
                let cond_false = BvExpr::BoolNot(Box::new(c.clone())).simplify_shallow();
                cur_trap = bv_or_bool(cur_trap, cond_false);
                path_cond = bv_and_bool(
                    path_cond,
                    BvExpr::Cmp("ne", Box::new(c), Box::new(BvExpr::Const(0))).simplify_shallow(),
                );
                prev_label_owned = Some(cur_label);
                cur_label = t_lbl.to_string();
                depth += 1;
                continue 'cfg;
            }
            if let BvExpr::Const(v) = c {
                let tgt = if v != 0 { t_lbl } else { e_lbl }.to_string();
                prev_label_owned = Some(cur_label);
                cur_label = tgt;
                depth += 1;
                continue 'cfg;
            }
            *sym_branches += 1;
            if *sym_branches > MAX_TV_SYM_BRANCHES {
                return Err(format!("symbolic branch budget exceeded at `%{}`", label));
            }
            let then_path = bv_and_bool(path_cond.clone(), c.clone());
            let else_path = bv_and_bool(path_cond, BvExpr::BoolNot(Box::new(c.clone())));
            let (tv, tt, mem_t, t_tainted) = eval_llvm_block_with_assumes(llvm_fns, blocks, t_lbl, Some(label), regs.clone(), ov_flags.clone(), mem.clone(), &next_vis, depth + 1, call_depth, sym_branches, then_path, emitted_assume_checks)?;
            let mut else_mem = mem;
            else_mem.sync_sibling_alloc_state_from(&mem_t);
            let (ev, et, mem_e, e_tainted) = eval_llvm_block_with_assumes(llvm_fns, blocks, e_lbl, Some(label), regs, ov_flags, else_mem, &next_vis, depth + 1, call_depth, sym_branches, else_path, emitted_assume_checks)?;
            let merged_mem = LlvmMemState::merge_branch_memories(&c, &mem_t, &mem_e, false)?;
            let ret = BvExpr::Ite(Box::new(c.clone()), Box::new(tv), Box::new(ev));
            let branch_trap = BvExpr::Ite(Box::new(c), Box::new(tt), Box::new(et));
            return Ok((ret, bv_or_bool(cur_trap, branch_trap), merged_mem, t_tainted | e_tainted));
        }
        if let Some(rest) = line.strip_prefix("switch ") {
            match eval_llvm_switch_term(
                rest,
                lines,
                &mut idx,
                llvm_fns,
                blocks,
                label,
                regs.clone(),
                ov_flags.clone(),
                mem.clone(),
                &next_vis,
                depth,
                call_depth,
                sym_branches,
                path_cond.clone(),
                cur_trap.clone(),
                emitted_assume_checks,
            )? {
                SwitchStep::Jump(tgt) => {
                    prev_label_owned = Some(cur_label);
                    cur_label = tgt;
                    depth += 1;
                    continue 'cfg;
                }
                SwitchStep::Done(r, tr, m, t) => return Ok((r, tr, m, t)),
            }
        }
        if let Some(rest) = line.strip_prefix("store ") {
            if eval_llvm_store_stmt(rest, line, &regs, &mut mem)? {
                continue;
            }
        }
        if let Some((lhs_raw, rhs_raw)) = split_llvm_assignment(line) {
            if is_llvm_preempt_poll_rhs(rhs_raw) {
                let pf_dst = canon_llvm_local_sym(lhs_raw);
                if let Some(cont_lbl) =
                    try_match_canonical_preempt_poll(blocks, label, lines, idx, &pf_dst)
                {
                    prev_label_owned = Some(cur_label);
                    cur_label = cont_lbl;
                    depth += 1;
                    continue 'cfg;
                }
                return Err(format!(
                    "{}non-safepoint load from mutable global `@taut_preempt_flag` cannot be folded to 0 (fail closed)",
                    TV_HARD_FAIL_PREFIX
                ));
            }
            eval_llvm_assign_stmt(
                llvm_fns,
                label,
                prev_label,
                line,
                lhs_raw,
                rhs_raw,
                &mut regs,
                &mut ov_flags,
                &mut mem,
                call_depth,
                sym_branches,
                &mut path_cond,
                &mut cur_trap,
                emitted_assume_checks,
            )?;
            continue;
        }
        return Err(format!("unsupported LLVM statement in TV subset: `{}`", line));
    }
    return Err(format!("LLVM block `%{}` fell through without terminator", label));
    }
}

#[inline(never)]
fn eval_llvm_ptr_icmp(
    pred: &str,
    rest: &str,
    dst: &str,
    regs: &mut BTreeMap<String, BvExpr>,
    mem: &LlvmMemState,
) -> Result<bool, String> {
    let parts = split_top_level_commas(rest);
    if parts.len() == 2
        && let Some((_, after_ptr_kw)) = parts[0].split_once("ptr")
        && let Some((tok_a, _)) = scan_llvm_token(after_ptr_kw)
        && let Some((tok_b, _)) = scan_llvm_token(parts[1])
    {
        let resolve_ptr_eq = |tok: &str| -> Result<Option<(String, i64, bool)>, String> {
            if tok == "poison" || tok == "undef" {
                return Err(format!(
                    "{}reachable LLVM `icmp {} ptr {}` (fail closed)",
                    TV_HARD_FAIL_PREFIX, pred, tok
                ));
            }
            if tok == "null" {
                return Ok(Some(("null".to_string(), 0, false)));
            }
            if let Some(canon) = canon_llvm_global_sym(tok) {
                let is_u = mem.unnamed_addr_globals.contains(&canon);
                return Ok(Some((canon, 0, is_u)));
            }
            if let Some((base, off)) = mem.ptr_map.get(&canon_llvm_local_sym(tok)) {
                let is_u = mem.unnamed_addr_globals.contains(base);
                return Ok(Some((base.clone(), *off, is_u)));
            }
            Ok(None)
        };
        if let (Some((ba, oa, ua)), Some((bb, ob, ub))) =
            (resolve_ptr_eq(tok_a)?, resolve_ptr_eq(tok_b)?)
        {
            let a_is_null = ba == "null" && oa == 0;
            let b_is_null = bb == "null" && ob == 0;
            if (ua || ub) && !((a_is_null && ob == 0) || (b_is_null && oa == 0)) {
                return Err(format!(
                    "{}pointer comparison on `unnamed_addr` global is unspecified in LLVM (fail closed)",
                    TV_HARD_FAIL_PREFIX
                ));
            }
            if ba == bb || (oa == 0 && ob == 0) {
                let is_eq = ba == bb && oa == ob;
                let res = if pred == "eq" { is_eq } else { !is_eq };
                regs.insert(dst.to_string(), BvExpr::Const(if res { 1 } else { 0 }));
                return Ok(true);
            }
        }
    }
    Ok(false)
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn eval_llvm_assign_stmt(
    llvm_fns: &BTreeMap<String, TvLlvmFn>,
    label: &str,
    prev_label: Option<&str>,
    line: &str,
    lhs_raw: &str,
    rhs_raw: &str,
    regs: &mut BTreeMap<String, BvExpr>,
    ov_flags: &mut BTreeMap<String, BvExpr>,
    mem: &mut LlvmMemState,
    call_depth: usize,
    sym_branches: &mut usize,
    path_cond: &mut BvExpr,
    cur_trap: &mut BvExpr,
    emitted_assume_checks: &mut Vec<BvExpr>,
) -> Result<(), String> {
    let dst = canon_llvm_local_sym(lhs_raw);
    let rhs = rhs_raw.trim();
    if let Some(ov_res) = try_eval_llvm_overflow_op_with_flag(rhs, regs, ov_flags, mem) {
        let (val, ov_flag, val_tainted) = ov_res?;
        if let Some(fv) = ov_flag {
            // Also materialize as a first-class `{ iN, i1 }` aggregate handle so `insertvalue`,
            // `select`, `phi`, and `store` preserve BOTH field 0 and the overflow flag field 1!
            let aid = mem.alloc_agg_id();
            mem.agg_fields.insert((aid, 0), val.clone());
            if val_tainted {
                mem.unnamed_addr_agg_fields.insert((aid, 0));
            }
            mem.agg_fields.insert((aid, 1), fv.clone());
            mem.agg_handles.insert(dst.clone(), BvExpr::Const(aid));
            ov_flags.insert(dst.clone(), fv);
        } else {
            ov_flags.remove(&dst);
            mem.agg_handles.remove(&dst);
        }
        mem.set_reg_unnamed_addr(&dst, val_tainted);
        regs.insert(dst, val);
        return Ok(());
    }
    let prev_dst_tainted = mem.unnamed_addr_regs.contains(&dst);
    let prev_dst_p2i = mem.ptrtoint_regs.contains(&dst);
    ov_flags.remove(&dst);
    mem.agg_handles.remove(&dst);
    mem.wide65_regs.remove(&dst);
    mem.set_reg_unnamed_addr(&dst, false);
    mem.set_reg_ptrtoint(&dst, false);
    if try_eval_llvm_i65_inst(rhs, &dst, regs, mem, path_cond, emitted_assume_checks)? {
        return Ok(());
    }
    if try_eval_llvm_vec_inst(rhs, &dst, regs, mem, path_cond, emitted_assume_checks)? {
        return Ok(());
    }
    if rhs.starts_with("alloca ") {
        mem.ptr_map.insert(dst.clone(), (dst.clone(), 0));
        mem.slots.entry(dst).or_insert(BvExpr::Const(0));
        return Ok(());
    }
    if rhs.starts_with("getelementptr") {
        let loc = eval_llvm_gep(rhs, mem, regs)?;
        mem.ptr_map.insert(dst, loc);
        return Ok(());
    }
    if let Some(rest) = rhs.strip_prefix("ptrtoint ") {
        if let Some((v, tainted)) = eval_llvm_ptrtoint(rest, mem)? {
            mem.set_reg_unnamed_addr(&dst, tainted);
            mem.set_reg_ptrtoint(&dst, mem.expr_mentions_ptrtoint_addr(&v));
            regs.insert(dst, v);
            return Ok(());
        }
    }
    if let Some(rest) = rhs.strip_prefix("inttoptr ") {
        let toks: Vec<&str> = rest.split_whitespace().collect();
        if toks.len() >= 4 {
            if let BvExpr::Const(hid) = parse_llvm_operand(toks[1], regs)?.simplify()
                && let Some(loc) = mem.resolve_handle_backing(hid)
            {
                mem.ptr_map.insert(dst, loc);
                return Ok(());
            }
            return Err(format!("unresolved inttoptr handle in `{}`", line));
        }
    }
    if let Some((sym, cargs, arg_taints, is_indirect)) =
        parse_llvm_call_with_fns(rhs, regs, mem, llvm_fns)?
    {
        if !is_indirect {
        if matches!(sym.as_str(), "__tn_rc_inc" | "taut_rc_inc") && cargs.len() == 1 {
            mem.set_reg_taints(
                &dst,
                (arg_taints[0] & RET_FLAG_UNNAMED_ADDR) != 0,
                (arg_taints[0] & RET_FLAG_PTRTOINT) != 0,
            );
            regs.insert(dst, cargs[0].clone());
            return Ok(());
        }
        if sym == "taut_rc_alloc" && cargs.len() >= 2 {
            if let (BvExpr::Const(tag), BvExpr::Const(nfields)) = (&cargs[0], &cargs[1]) {
                // Matches `taut_perceus_core.c:916`: `lu = max(len, 0); cap = max(lu, 1)`.
                let lu = (*nfields).max(0);
                let cap = lu.max(1);
                let (base, hid) = mem.alloc_synthetic_heap_base("enum");
                mem.enum_tags.insert(hid, *tag);
                mem.list_lens.insert(hid, lu);
                mem.slots.insert(LlvmMemState::slot_key(&base, 0), BvExpr::Const(1));
                mem.slots.insert(LlvmMemState::slot_key(&base, 1), BvExpr::Const(*tag));
                mem.slots.insert(LlvmMemState::slot_key(&base, 2), BvExpr::Const(lu));
                mem.slots.insert(LlvmMemState::slot_key(&base, 3), BvExpr::Const(cap));
                mem.slots.insert(LlvmMemState::slot_key(&base, 4), BvExpr::Const(0));
                for fi in 0..cap.min(64) {
                    mem.slots.insert(LlvmMemState::slot_key(&base, 5 + fi), BvExpr::Const(0));
                    mem.enum_slots.insert((hid, fi), BvExpr::Const(0));
                }
                regs.insert(dst, BvExpr::Const(hid));
                return Ok(());
            }
        }
        if matches!(sym.as_str(), "__tn_rc_ensure_unique" | "taut_rc_ensure_unique")
            && cargs.len() == 1
        {
            if let BvExpr::Const(old_hid) = &cargs[0] {
                let (base, new_hid) = mem.alloc_synthetic_heap_base("cow");
                let tg_val = mem.enum_tags.get(old_hid).copied().unwrap_or(0);
                let ll_val = mem.list_lens.get(old_hid).copied().unwrap_or(0);
                let old_cap = mem
                    .ptr_handles
                    .get(old_hid)
                    .and_then(|(ob, oo)| mem.slots.get(&LlvmMemState::slot_key(ob, oo + 3)))
                    .and_then(|v| match v.clone().simplify() {
                        BvExpr::Const(c) => Some(c),
                        _ => None,
                    })
                    .unwrap_or_else(|| ll_val.max(1))
                    .max(1);
                mem.slots.insert(LlvmMemState::slot_key(&base, 0), BvExpr::Const(1));
                mem.slots.insert(LlvmMemState::slot_key(&base, 1), BvExpr::Const(tg_val));
                mem.slots.insert(LlvmMemState::slot_key(&base, 2), BvExpr::Const(ll_val));
                mem.slots.insert(LlvmMemState::slot_key(&base, 3), BvExpr::Const(old_cap));
                mem.slots.insert(LlvmMemState::slot_key(&base, 4), BvExpr::Const(0));
                if let Some(&tg) = mem.enum_tags.get(old_hid) {
                    mem.enum_tags.insert(new_hid, tg);
                }
                if let Some((old_base, old_off)) = mem.ptr_handles.get(old_hid).cloned() {
                    for sidx in 0..32 {
                        let osk = LlvmMemState::slot_key(&old_base, old_off + 5 + sidx);
                        if let Some(v) = mem.slots.get(&osk).cloned() {
                            let nsk = LlvmMemState::slot_key(&base, 5 + sidx);
                            mem.slots.insert(nsk.clone(), v.clone());
                            mem.enum_slots.insert((new_hid, sidx), v);
                            if mem.unnamed_addr_slots.contains(&osk) {
                                mem.unnamed_addr_slots.insert(nsk);
                                mem.unnamed_addr_enum_slots.insert((new_hid, sidx));
                            }
                        }
                    }
                }
                if let Some(&ll) = mem.list_lens.get(old_hid) {
                    mem.list_lens.insert(new_hid, ll);
                    for idx_i in 0..ll {
                        if let Some(v) = mem.enum_slots.get(&(*old_hid, idx_i)).cloned() {
                            let nsk = LlvmMemState::slot_key(&base, 5 + idx_i);
                            mem.slots.insert(nsk.clone(), v.clone());
                            mem.enum_slots.insert((new_hid, idx_i), v);
                            if mem.unnamed_addr_enum_slots.contains(&(*old_hid, idx_i)) {
                                mem.unnamed_addr_slots.insert(nsk);
                                mem.unnamed_addr_enum_slots.insert((new_hid, idx_i));
                            }
                        }
                    }
                }
                regs.insert(dst, BvExpr::Const(new_hid));
                return Ok(());
            }
        }
        if matches!(sym.as_str(), "taut_list_filled" | "__tn_list_filled") && cargs.len() >= 2 {
            if let BvExpr::Const(n) = &cargs[0]
                && (0..=64).contains(n)
            {
                let lu = (*n).max(0);
                let cap = lu.max(1);
                let (base, hid) = mem.alloc_synthetic_heap_base("listfill");
                mem.list_lens.insert(hid, lu);
                mem.slots.insert(LlvmMemState::slot_key(&base, 0), BvExpr::Const(1));
                mem.slots.insert(LlvmMemState::slot_key(&base, 1), BvExpr::Const(taut_rt_src::abi::TAG_LIST));
                mem.slots.insert(LlvmMemState::slot_key(&base, 2), BvExpr::Const(lu));
                mem.slots.insert(LlvmMemState::slot_key(&base, 3), BvExpr::Const(cap));
                mem.slots.insert(LlvmMemState::slot_key(&base, 4), BvExpr::Const(0));
                for idx_i in 0..lu {
                    let sk = LlvmMemState::slot_key(&base, 5 + idx_i);
                    mem.slots.insert(sk.clone(), cargs[1].clone());
                    mem.enum_slots.insert((hid, idx_i), cargs[1].clone());
                    let f1 = arg_taints.get(1).copied().unwrap_or(0);
                    if (f1 & RET_FLAG_UNNAMED_ADDR) != 0 {
                        mem.unnamed_addr_slots.insert(sk.clone());
                        mem.unnamed_addr_enum_slots.insert((hid, idx_i));
                    }
                    if (f1 & RET_FLAG_PTRTOINT) != 0 {
                        mem.ptrtoint_slots.insert(sk);
                    }
                }
                regs.insert(dst, BvExpr::Const(hid));
                return Ok(());
            }
        }
        if sym == "__tn_rc_len" && cargs.len() == 1 {
            if let BvExpr::Const(hid) = &cargs[0] {
                if let Some(&ll) = mem.list_lens.get(hid) {
                    regs.insert(dst, BvExpr::Const(ll));
                    return Ok(());
                }
            }
        }
        if matches!(sym.as_str(), "__tn_list_push" | "taut_list_push") && cargs.len() == 2 {
            if let BvExpr::Const(old_hid) = &cargs[0] {
                let old_loc = mem.ptr_handles.get(old_hid).cloned();
                let ll_opt = old_loc
                    .as_ref()
                    .and_then(|(ob, oo)| mem.slots.get(&LlvmMemState::slot_key(ob, oo + 2)))
                    .and_then(|v| match v.clone().simplify() {
                        BvExpr::Const(n) => Some(n),
                        _ => None,
                    })
                    .or_else(|| mem.list_lens.get(old_hid).copied());
                if let Some(ll) = ll_opt {
                    let old_cap = old_loc
                        .as_ref()
                        .and_then(|(ob, oo)| mem.slots.get(&LlvmMemState::slot_key(ob, oo + 3)))
                        .and_then(|v| match v.clone().simplify() {
                            BvExpr::Const(c) => Some(c),
                            _ => None,
                        })
                        .unwrap_or_else(|| ll.max(1));
                    let new_cap = if ll < old_cap {
                        old_cap
                    } else {
                        let doubled = if old_cap >= 134_217_728 {
                            268_435_456
                        } else {
                            old_cap * 2
                        };
                        doubled.max(ll + 1).max(8)
                    };
                    let (base, new_hid) = mem.alloc_synthetic_heap_base("listpush");
                    let tg_val = mem
                        .enum_tags
                        .get(old_hid)
                        .copied()
                        .unwrap_or(taut_rt_src::abi::TAG_LIST);
                    mem.slots.insert(LlvmMemState::slot_key(&base, 0), BvExpr::Const(1));
                    mem.slots.insert(LlvmMemState::slot_key(&base, 1), BvExpr::Const(tg_val));
                    mem.slots.insert(LlvmMemState::slot_key(&base, 2), BvExpr::Const(ll + 1));
                    mem.slots.insert(LlvmMemState::slot_key(&base, 3), BvExpr::Const(new_cap));
                    mem.slots.insert(LlvmMemState::slot_key(&base, 4), BvExpr::Const(0));
                    mem.enum_tags.insert(new_hid, tg_val);
                    for idx_i in 0..ll {
                        let slot_val = old_loc.as_ref().and_then(|(ob, oo)| {
                            let osk = LlvmMemState::slot_key(ob, oo + 5 + idx_i);
                            mem.slots
                                .get(&osk)
                                .cloned()
                                .map(|v| (v, mem.unnamed_addr_slots.contains(&osk)))
                        });
                        let elem = slot_val.or_else(|| {
                            mem.enum_slots.get(&(*old_hid, idx_i)).cloned().map(|v| {
                                (v, mem.unnamed_addr_enum_slots.contains(&(*old_hid, idx_i)))
                            })
                        });
                        if let Some((v, tainted)) = elem {
                            let sk = LlvmMemState::slot_key(&base, 5 + idx_i);
                            mem.slots.insert(sk.clone(), v.clone());
                            mem.enum_slots.insert((new_hid, idx_i), v);
                            if tainted {
                                mem.unnamed_addr_slots.insert(sk);
                                mem.unnamed_addr_enum_slots.insert((new_hid, idx_i));
                            }
                        }
                    }
                    let new_sk = LlvmMemState::slot_key(&base, 5 + ll);
                    mem.slots.insert(new_sk.clone(), cargs[1].clone());
                    mem.enum_slots.insert((new_hid, ll), cargs[1].clone());
                    let f1 = arg_taints.get(1).copied().unwrap_or(0);
                    if (f1 & RET_FLAG_UNNAMED_ADDR) != 0 {
                        mem.unnamed_addr_slots.insert(new_sk.clone());
                        mem.unnamed_addr_enum_slots.insert((new_hid, ll));
                    }
                    if (f1 & RET_FLAG_PTRTOINT) != 0 {
                        mem.ptrtoint_slots.insert(new_sk);
                    }
                    mem.list_lens.insert(new_hid, ll + 1);
                    regs.insert(dst, BvExpr::Const(new_hid));
                    return Ok(());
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
                        let tainted = mem.unnamed_addr_enum_slots.contains(&(*hid, *sidx))
                            || mem.expr_mentions_unnamed_addr(&v);
                        mem.set_reg_unnamed_addr(&dst, tainted);
                        regs.insert(dst, v);
                        return Ok(());
                    }
                } else if let Some(&ll) = mem.list_lens.get(hid) {
                    if ll > 0 {
                        if let Some(mut acc) = mem.enum_slots.get(&(*hid, ll - 1)).cloned() {
                            let mut any_tainted =
                                mem.unnamed_addr_enum_slots.contains(&(*hid, ll - 1));
                            let mut ok_all = true;
                            for idx_i in (0..ll - 1).rev() {
                                if let Some(sv) = mem.enum_slots.get(&(*hid, idx_i)).cloned() {
                                    if mem.unnamed_addr_enum_slots.contains(&(*hid, idx_i)) {
                                        any_tainted = true;
                                    }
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
                                let tainted =
                                    any_tainted || mem.expr_mentions_unnamed_addr(&acc);
                                mem.set_reg_unnamed_addr(&dst, tainted);
                                regs.insert(dst, acc);
                                return Ok(());
                            }
                        }
                    }
                }
            }
        }
        if matches!(sym.as_str(), "__tn_rc_tag" | "taut_rc_get_tag") && cargs.len() == 1 {
            if let Some(tag_expr) = eval_llvm_sym_handle(&cargs[0].clone().simplify(), &|hid| {
                if hid == 0 {
                    return Some(BvExpr::Const(-1));
                }
                mem.enum_tags.get(&hid).copied().map(BvExpr::Const).or_else(|| {
                    mem.ptr_handles.get(&hid).and_then(|(base, off)| {
                        mem.slots
                            .get(&LlvmMemState::slot_key(base, off + 1))
                            .cloned()
                    })
                })
            }) {
                regs.insert(dst, tag_expr);
                return Ok(());
            }
        }
        if sym == "__tn_slot_get" && cargs.len() == 2 {
            if let BvExpr::Const(sidx) = &cargs[1] {
                let sidx = *sidx;
                let h_simp = cargs[0].clone().simplify();
                // Fail closed on ANY unresolved reachable arm of a symbolic handle (NEVER
                // fabricate `Const(0)` for an unknown/65th field!).
                if let Some(val_expr) = eval_llvm_sym_handle(&h_simp, &|hid| {
                    if let Some(v) = mem.enum_slots.get(&(hid, sidx)).cloned() {
                        return Some(v);
                    }
                    if let Some((base, off)) = mem.resolve_handle_backing(hid) {
                        if let Some(v) = mem
                            .slots
                            .get(&LlvmMemState::slot_key(&base, off + 5 + sidx))
                            .cloned()
                        {
                            return Some(v);
                        }
                    }
                    None
                }) {
                    let tainted = sym_handle_any(&h_simp, &|hid| {
                        mem.unnamed_addr_enum_slots.contains(&(hid, sidx))
                            || mem.resolve_handle_backing(hid).is_some_and(|(base, off)| {
                                mem.unnamed_addr_slots
                                    .contains(&LlvmMemState::slot_key(&base, off + 5 + sidx))
                            })
                    }) || mem.expr_mentions_unnamed_addr(&val_expr);
                    let p2i = sym_handle_any(&h_simp, &|hid| {
                        mem.resolve_handle_backing(hid).is_some_and(|(base, off)| {
                            mem.ptrtoint_slots
                                .contains(&LlvmMemState::slot_key(&base, off + 5 + sidx))
                        })
                    }) || mem.expr_mentions_ptrtoint_addr(&val_expr);
                    mem.set_reg_taints(&dst, tainted, p2i);
                    regs.insert(dst, val_expr);
                    return Ok(());
                }
            }
        }
        if (sym == "taut_cstruct_alloc" && cargs.len() == 1)
            || (sym == "taut_cstruct_alloc_aligned" && cargs.len() == 2)
        {
            let (_base, hid) = mem.alloc_synthetic_heap_base("cstruct");
            if let BvExpr::Const(bytes) = &cargs[0] {
                mem.list_lens.insert(hid, *bytes / 8);
            }
            regs.insert(dst, BvExpr::Const(hid));
            return Ok(());
        }
        if sym == "__tn_cstruct_data_ptr" && cargs.len() == 1 {
            if let BvExpr::Const(hid) = &cargs[0]
                && let Some((base, off)) = mem.ptr_handles.get(hid).cloned()
                && base.starts_with("%stka_")
            {
                let data_hid = mem.alloc_handle((base, off + 5));
                regs.insert(dst, BvExpr::Const(data_hid));
                return Ok(());
            }
            regs.insert(dst, cargs[0].clone());
            return Ok(());
        }
        if sym == "__tn_record_new" {
            let (base, hid) = mem.alloc_synthetic_heap_base("heaprec");
            let cap = cargs
                .first()
                .and_then(|v| match v {
                    BvExpr::Const(n) => Some((*n).max(1)),
                    _ => None,
                })
                .unwrap_or(1);
            mem.slots.insert(LlvmMemState::slot_key(&base, 0), BvExpr::Const(1));
            mem.slots.insert(LlvmMemState::slot_key(&base, 1), BvExpr::Const(0));
            mem.slots.insert(LlvmMemState::slot_key(&base, 2), BvExpr::Const(0));
            mem.slots.insert(LlvmMemState::slot_key(&base, 3), BvExpr::Const(cap));
            mem.slots.insert(LlvmMemState::slot_key(&base, 4), BvExpr::Const(0));
            for fi in 0..cap.min(64) {
                mem.slots.insert(LlvmMemState::slot_key(&base, 5 + fi), BvExpr::Const(0));
                mem.enum_slots.insert((hid, fi), BvExpr::Const(0));
            }
            regs.insert(dst, BvExpr::Const(hid));
            return Ok(());
        }
        if sym == "__tn_record_get" && cargs.len() == 2 {
            if let (BvExpr::Const(hid), BvExpr::Const(fidx)) = (&cargs[0], &cargs[1]) {
                if let Some((base, off)) = mem.ptr_handles.get(hid).cloned() {
                    let sk = LlvmMemState::slot_key(&base, off + 5 + *fidx);
                    if let Some(v) = mem.slots.get(&sk).cloned() {
                        let tainted = mem.unnamed_addr_slots.contains(&sk)
                            || mem.expr_mentions_unnamed_addr(&v);
                        let p2i = mem.ptrtoint_slots.contains(&sk)
                            || mem.expr_mentions_ptrtoint_addr(&v);
                        mem.set_reg_taints(&dst, tainted, p2i);
                        regs.insert(dst, v);
                        return Ok(());
                    }
                }
            }
        }
        if sym == "__tn_record_set" && cargs.len() == 3 {
            if let (BvExpr::Const(hid), BvExpr::Const(fidx)) = (&cargs[0], &cargs[1]) {
                if let Some((base, off)) = mem.ptr_handles.get(hid).cloned() {
                    let val_flags = arg_taints.get(2).copied().unwrap_or(0);
                    mem.write_scalar_slot(&base, off + 5 + *fidx, cargs[2].clone(), val_flags);
                    regs.insert(dst, BvExpr::Const(0));
                    return Ok(());
                }
            }
        }
        if let Some(iv_res) =
            try_eval_llvm_intrinsic(&sym, &cargs, path_cond, emitted_assume_checks)
        {
            let iv = iv_res?;
            if arg_taints.iter().any(|&f| (f & RET_FLAG_UNNAMED_ADDR) != 0)
                || cargs.iter().any(|a| mem.expr_mentions_unnamed_addr(a))
            {
                return Err(format!(
                    "{}address-dependent intrinsic `@{}` on `unnamed_addr` global is unspecified in LLVM (fail closed)",
                    TV_HARD_FAIL_PREFIX, sym
                ));
            }
            let any_p2i = arg_taints.iter().any(|&f| (f & RET_FLAG_PTRTOINT) != 0)
                || cargs.iter().any(|a| mem.expr_mentions_ptrtoint_addr(a));
            mem.set_reg_ptrtoint(&dst, any_p2i);
            regs.insert(dst, iv);
            return Ok(());
        }
        } // end `if !is_indirect`
        if call_depth < MAX_TV_CALL_DEPTH {
            if let Some(callee_fn) = llvm_fns.get(&sym) {
                if callee_fn.params.len() == cargs.len() {
                    let mut cregs = BTreeMap::new();
                    let mut cmem = Box::new(mem.clone());
                    cmem.ptr_map.clear();
                    cmem.unnamed_addr_regs.clear();
                    cmem.ptrtoint_regs.clear();
                    cmem.wide65_regs.clear();
                    cmem.invalidated_scalar_bases.clear();
                    cmem.invalidated_agg_bases.clear();
                    cmem.invalidated_enum_tags.clear();
                    cmem.invalidated_list_lens.clear();
                    for ((p, av), &flags) in callee_fn
                        .params
                        .iter()
                        .zip(cargs.into_iter())
                        .zip(arg_taints.iter())
                    {
                        if (flags & RET_FLAG_PTRTOINT) != 0 || mem.expr_mentions_ptrtoint_addr(&av)
                        {
                            cmem.ptrtoint_regs.insert(p.clone());
                        }
                        if (flags & RET_FLAG_UNNAMED_ADDR) != 0 {
                            cmem.unnamed_addr_regs.insert(p.clone());
                        }
                        cregs.insert(p.clone(), av);
                    }
                    let (res, callee_trap, cmem_out, callee_ret_flags) =
                        eval_llvm_block_with_assumes(
                            llvm_fns,
                            &callee_fn.blocks,
                            &callee_fn.entry_lbl,
                            None,
                            cregs,
                            BTreeMap::new(),
                            cmem,
                            &BTreeMap::new(),
                            0,
                            call_depth + 1,
                            sym_branches,
                            path_cond.clone(),
                            emitted_assume_checks,
                        )?;
                    *cur_trap = bv_or_bool(std::mem::replace(cur_trap, BvExpr::Const(0)), callee_trap.clone());
                    *path_cond = bv_and_bool(std::mem::replace(path_cond, BvExpr::Const(1)), BvExpr::BoolNot(Box::new(callee_trap)));
                    mem.apply_callee_heap_from(&cmem_out);
                    if rhs.contains("call {") || rhs.contains("call fastcc {") {
                        mem.agg_handles.insert(dst.clone(), res.simplify());
                        regs.remove(&dst);
                    } else {
                        mem.set_reg_unnamed_addr(
                            &dst,
                            (callee_ret_flags & RET_FLAG_UNNAMED_ADDR) != 0,
                        );
                        mem.set_reg_ptrtoint(
                            &dst,
                            (callee_ret_flags & RET_FLAG_PTRTOINT) != 0,
                        );
                        regs.insert(dst, res.simplify());
                    }
                    return Ok(());
                }
            }
        }
        return Err(format!("unsupported LLVM call `@{}` in TV subset", sym));
    }
    if let Some(rest) = rhs.strip_prefix("insertvalue ") {
        if eval_llvm_insertvalue(rest, &dst, regs, mem)? {
            return Ok(());
        }
    }
    if let Some(rest) = rhs.strip_prefix("extractvalue ") {
        if eval_llvm_extractvalue(rest, &dst, regs, mem)? {
            return Ok(());
        }
    }
    if let Some(rest) = rhs.strip_prefix("phi ") {
        let pred = prev_label
            .ok_or_else(|| format!("phi in entry block `%{}` without predecessor", label))?;
        let is_agg_phi = rest.trim_start().starts_with('{');
        let is_ptr_phi = rest.trim_start().starts_with("ptr ");
        if is_agg_phi
            && let Some((fields, _)) = parse_llvm_struct_type(rest)
        {
            validate_llvm_struct_fields_bv64(&fields)?;
        }
        let mut found_val = None;
        let mut found_ptr: Option<(String, i64)> = None;
        let mut found_tainted = false;
        for (val_part, lbl_part) in parse_llvm_phi_incoming_pairs(rest) {
            if canon_llvm_local_sym(lbl_part).strip_prefix('%') == Some(pred) {
                let vt = val_part.trim();
                let vt_canon = canon_llvm_local_sym(vt);
                if is_ptr_phi {
                    if vt == "poison" || vt == "undef" {
                        return Err(format!(
                            "{}reachable LLVM `phi ptr` incoming `{}` (fail closed)",
                            TV_HARD_FAIL_PREFIX, vt
                        ));
                    }
                    if let Some(loc) = mem.ptr_map.get(&vt_canon) {
                        found_ptr = Some(loc.clone());
                    } else if let Some(canon) = canon_llvm_global_sym(vt) {
                        found_ptr = Some((canon, 0));
                    } else if vt == "null" {
                        found_ptr = Some(("null".to_string(), 0));
                    }
                } else if is_agg_phi {
                    if vt == "undef" || vt == "poison" {
                        found_val = Some(BvExpr::Const(mem.alloc_agg_id()));
                    } else if vt == "zeroinitializer"
                        && let Some((fields, _)) = parse_llvm_struct_type(rest)
                    {
                        let aid = mem.alloc_agg_id();
                        for fi in 0..(fields.len() as i64) {
                            mem.agg_fields.insert((aid, fi), BvExpr::Const(0));
                        }
                        found_val = Some(BvExpr::Const(aid));
                    } else {
                        found_val = mem.agg_handles.get(&vt_canon).cloned();
                    }
                } else {
                    let v = parse_llvm_operand(vt, regs)?;
                    found_tainted = mem.is_operand_unnamed_addr(vt, &v);
                    found_val = Some(v);
                }
                break;
            }
        }
        if is_ptr_phi {
            let loc = found_ptr
                .ok_or_else(|| format!("phi ptr `{}` missing incoming pred `%{}`", line, pred))?;
            mem.ptr_map.insert(dst.clone(), loc);
            mem.agg_handles.remove(&dst);
            regs.remove(&dst);
            return Ok(());
        }
        let v = found_val
            .ok_or_else(|| format!("phi `{}` missing incoming pred `%{}`", line, pred))?;
        if is_agg_phi {
            mem.agg_handles.insert(dst.clone(), v);
            regs.remove(&dst);
        } else {
            mem.set_reg_unnamed_addr(&dst, found_tainted);
            regs.insert(dst, v);
        }
        return Ok(());
    }
    if let Some(rest) = rhs.strip_prefix("load ") {
        if eval_llvm_agg_load(rest, line, &dst, regs, mem)? {
            return Ok(());
        }
        // `load i64, ptr %slot`
        let parts = split_top_level_commas(rest);
        if parts.len() >= 2 {
            let ptr_tok = extract_llvm_ptr_operand(parts[1], line)?;
            let (base, off) = mem.resolve_ptr(ptr_tok);
            let key = LlvmMemState::slot_key(&base, off);
            if base.starts_with('@')
                && !mem.slots.contains_key(&key)
                && !mem.has_agg_slot_for_base(&base)
                && !mem.invalidated_scalar_bases.contains(&base)
            {
                let _ = mem.materialize_global_ptr_ex(&base);
            }
            let v = mem
                .slots
                .get(&key)
                .cloned()
                .ok_or_else(|| {
                    if mem.has_agg_slot_for_base(&base) {
                        format!(
                            "{}scalar load from aggregate-clobbered slot `{}`",
                            TV_HARD_FAIL_PREFIX, ptr_tok
                        )
                    } else if mem.invalidated_scalar_bases.contains(&base) {
                        format!(
                            "{}scalar load from invalidated slot `{}`",
                            TV_HARD_FAIL_PREFIX, ptr_tok
                        )
                    } else {
                        format!("load from unknown slot `{}`", ptr_tok)
                    }
                })?;
            let tainted =
                mem.unnamed_addr_slots.contains(&key) || mem.expr_mentions_unnamed_addr(&v);
            let p2i = mem.ptrtoint_slots.contains(&key) || mem.expr_mentions_ptrtoint_addr(&v);
            mem.set_reg_unnamed_addr(&dst, tainted);
            mem.set_reg_ptrtoint(&dst, p2i);
            regs.insert(dst, v);
            return Ok(());
        }
    }
    if let Some(rest) = rhs.strip_prefix("freeze ") {
        let toks: Vec<&str> = rest.split_whitespace().collect();
        if toks.len() >= 2 {
            let vtok = toks.last().copied().unwrap_or("");
            let v = parse_llvm_operand(vtok, regs)?;
            let tainted = mem.is_operand_unnamed_addr(vtok, &v);
            let p2i = mem.is_operand_ptrtoint(vtok, &v);
            mem.set_reg_unnamed_addr(&dst, tainted);
            mem.set_reg_ptrtoint(&dst, p2i);
            regs.insert(dst, v);
            return Ok(());
        }
    }
    if let Some(rest) = rhs.strip_prefix("zext ") {
        // `zext [nneg] i1 %x to i64` or `zext [nneg] i8 %x to i64`
        let toks: Vec<&str> = rest.split_whitespace().collect();
        let mut ti = 0usize;
        let mut has_nneg = false;
        while ti < toks.len() && toks[ti] == "nneg" {
            has_nneg = true;
            ti += 1;
        }
        if ti + 3 < toks.len() {
            let v = parse_llvm_operand(toks[ti + 1], regs)?;
            check_unnamed_addr_cast(toks[ti + 1], &v, mem)?;
            let p2i = mem.is_operand_ptrtoint(toks[ti + 1], &v);
            let src_bits: u8 = parse_llvm_bv64_bits(toks[ti])?;
            let dst_bits: u8 = parse_llvm_bv64_bits(toks[ti + 3])?;
            record_llvm_cast_flag_definedness(
                false,
                false,
                false,
                has_nneg,
                src_bits,
                dst_bits,
                &v,
                path_cond,
                emitted_assume_checks,
            );
            let res = if src_bits == 1 {
                BvExpr::Cmp("ne", Box::new(v), Box::new(BvExpr::Const(0)))
            } else {
                BvExpr::CastInt {
                    expr: Box::new(v),
                    bits: src_bits,
                    signed: false,
                }
            };
            mem.set_reg_ptrtoint(&dst, p2i);
            regs.insert(dst, res);
            return Ok(());
        }
    }
    if let Some(rest) = rhs.strip_prefix("sext ") {
        let toks: Vec<&str> = rest.split_whitespace().collect();
        if toks.len() >= 4 {
            let v = parse_llvm_operand(toks[1], regs)?;
            check_unnamed_addr_cast(toks[1], &v, mem)?;
            let p2i = mem.is_operand_ptrtoint(toks[1], &v);
            let src_bits: u8 = parse_llvm_bv64_bits(toks[0])?;
            let _dst_bits: u8 = parse_llvm_bv64_bits(toks[3])?;
            mem.set_reg_ptrtoint(&dst, p2i);
            regs.insert(
                dst,
                BvExpr::CastInt {
                    expr: Box::new(v),
                    bits: src_bits,
                    signed: true,
                },
            );
            return Ok(());
        }
    }
    if let Some(rest) = rhs.strip_prefix("trunc ") {
        // `trunc [nuw] [nsw] i64 %x to i32`
        let toks: Vec<&str> = rest.split_whitespace().collect();
        let mut ti = 0usize;
        let mut has_nuw = false;
        let mut has_nsw = false;
        while ti < toks.len() && matches!(toks[ti], "nuw" | "nsw") {
            if toks[ti] == "nuw" {
                has_nuw = true;
            }
            if toks[ti] == "nsw" {
                has_nsw = true;
            }
            ti += 1;
        }
        if ti + 3 < toks.len() {
            let v = parse_llvm_operand(toks[ti + 1], regs)?;
            check_unnamed_addr_cast(toks[ti + 1], &v, mem)?;
            let p2i = mem.is_operand_ptrtoint(toks[ti + 1], &v);
            let src_bits: u8 = parse_llvm_bv64_bits(toks[ti])?;
            let dst_bits: u8 = parse_llvm_bv64_bits(toks[ti + 3])?;
            record_llvm_cast_flag_definedness(
                true,
                has_nuw,
                has_nsw,
                false,
                src_bits,
                dst_bits,
                &v,
                path_cond,
                emitted_assume_checks,
            );
            mem.set_reg_ptrtoint(&dst, p2i);
            regs.insert(
                dst,
                BvExpr::CastInt {
                    expr: Box::new(v),
                    bits: dst_bits,
                    signed: false,
                },
            );
            return Ok(());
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
            let v = parse_llvm_operand(toks[1], regs)?;
            let tainted = (canon_llvm_local_sym(toks[1]) == dst && prev_dst_tainted)
                || mem.is_operand_unnamed_addr(toks[1], &v);
            let p2i = (canon_llvm_local_sym(toks[1]) == dst && prev_dst_p2i)
                || mem.is_operand_ptrtoint(toks[1], &v);
            mem.set_reg_unnamed_addr(&dst, tainted);
            mem.set_reg_ptrtoint(&dst, p2i);
            regs.insert(dst, v);
            return Ok(());
        }
    }
    if let Some(rest) = rhs.strip_prefix("fneg ") {
        // `fneg [fast-math flags...] double %x`
        let toks: Vec<&str> = rest.split_whitespace().collect();
        if let Some(ty_pos) = toks.iter().position(|&t| t == "double") {
            if ty_pos + 1 < toks.len() {
                let v = parse_llvm_operand(toks[ty_pos + 1], regs)?;
                check_unnamed_addr_cast(toks[ty_pos + 1], &v, mem)?;
                regs.insert(dst, BvExpr::FpNeg(Box::new(v)));
                return Ok(());
            }
        }
    }
    if let Some(rest) = rhs.strip_prefix("fcmp ") {
        // `fcmp [fast-math flags...] <pred> double %a, %b`
        let toks: Vec<&str> = rest.split_whitespace().collect();
        if let Some(ty_pos) = toks.iter().position(|&t| t == "double") {
            if ty_pos >= 1 && ty_pos + 2 < toks.len() {
                let pred = toks[ty_pos - 1];
                let a = parse_llvm_operand(toks[ty_pos + 1], regs)?;
                let b = parse_llvm_operand(toks[ty_pos + 2], regs)?;
                check_unnamed_addr_cast(toks[ty_pos + 1], &a, mem)?;
                check_unnamed_addr_cast(toks[ty_pos + 2], &b, mem)?;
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
                return Ok(());
            }
        }
    }
    if let Some(rest) = rhs.strip_prefix("icmp ") {
        // `icmp [samesign] slt i64 %a, %b`
        let toks: Vec<&str> = rest.split_whitespace().collect();
        let mut ti = 0usize;
        let mut has_samesign = false;
        while ti < toks.len() && toks[ti] == "samesign" {
            has_samesign = true;
            ti += 1;
        }
        if ti + 3 < toks.len() {
            let pred = toks[ti];
            if toks[ti + 1] == "ptr" && matches!(pred, "eq" | "ne") {
                if eval_llvm_ptr_icmp(pred, rest, &dst, regs, mem)? {
                    return Ok(());
                }
            }
            let bits = parse_llvm_bv64_bits(toks[ti + 1])?;
            let raw_a = parse_llvm_operand(toks[ti + 2], regs)?;
            let raw_b = parse_llvm_operand(toks[ti + 3], regs)?;
            check_unnamed_addr_icmp(pred, toks[ti + 2], &raw_a, toks[ti + 3], &raw_b, mem)?;
            check_ptrtoint_icmp(pred, toks[ti + 2], &raw_a, toks[ti + 3], &raw_b, mem)?;
            if has_samesign {
                record_llvm_icmp_samesign_definedness(
                    bits,
                    &raw_a,
                    &raw_b,
                    path_cond,
                    emitted_assume_checks,
                );
            }
            let is_signed_pred = matches!(pred, "slt" | "sle" | "sgt" | "sge");
            let a = norm_width(raw_a, bits, is_signed_pred);
            let b = norm_width(raw_b, bits, is_signed_pred);
            let smt_pred = match pred {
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
                other => return Err(format!("unsupported icmp pred `{}`", other)),
            };
            regs.insert(
                dst,
                BvExpr::Cmp(smt_pred, Box::new(a), Box::new(b)).simplify_shallow(),
            );
            return Ok(());
        }
    }
    if let Some(rest) = rhs.strip_prefix("select ") {
        if eval_llvm_select(rest, &dst, regs, mem)? {
            return Ok(());
        }
    }
    // Binary arithmetic/bitwise ops: `<op> [nsw] [nuw] [exact] [disjoint] i64 %a, %b`
    let toks: Vec<&str> = rhs.split_whitespace().collect();
    if !toks.is_empty() {
        let op = toks[0];
        let fp_op = match op {
            "fadd" => Some("fp.add"),
            "fsub" => Some("fp.sub"),
            "fmul" => Some("fp.mul"),
            "fdiv" => Some("fp.div"),
            _ => None,
        };
        if let Some(fop) = fp_op {
            if let Some(ty_pos) = toks.iter().position(|&t| t == "double") {
                if ty_pos + 2 < toks.len() {
                    let a = parse_llvm_operand(toks[ty_pos + 1], regs)?;
                    let b = parse_llvm_operand(toks[ty_pos + 2], regs)?;
                    check_unnamed_addr_cast(toks[ty_pos + 1], &a, mem)?;
                    check_unnamed_addr_cast(toks[ty_pos + 2], &b, mem)?;
                    regs.insert(dst, BvExpr::FpBin(fop, Box::new(a), Box::new(b)));
                    return Ok(());
                }
            }
        }
        let smt_op = match op {
            "add" => Some("bvadd"),
            "sub" => Some("bvsub"),
            "mul" => Some("bvmul"),
            "sdiv" => Some("bvsdiv"),
            "udiv" => Some("bvudiv"),
            "srem" => Some("bvsrem"),
            "urem" => Some("bvurem"),
            "and" => Some("bvand"),
            "or" => Some("bvor"),
            "xor" => Some("bvxor"),
            "shl" => Some("bvshl"),
            "ashr" => Some("bvashr"),
            "lshr" => Some("bvlshr"),
            _ => None,
        };
        if let Some(sop) = smt_op {
            // Skip flags `nsw`, `nuw`, `exact`, `disjoint` until type token `i64`/`i32`...
            let mut ti = 1usize;
            while ti < toks.len()
                && matches!(toks[ti], "nsw" | "nuw" | "exact" | "disjoint")
            {
                ti += 1;
            }
            if ti + 2 < toks.len() {
                let bits = parse_llvm_bv64_bits(toks[ti])?;
                let raw_a = parse_llvm_operand(toks[ti + 1], regs)?;
                let raw_b = parse_llvm_operand(toks[ti + 2], regs)?;
                let res_tainted =
                    check_unnamed_addr_binop(sop, toks[ti + 1], &raw_a, toks[ti + 2], &raw_b, mem)?;
                let res_p2i = mem.is_operand_ptrtoint(toks[ti + 1], &raw_a)
                    || mem.is_operand_ptrtoint(toks[ti + 2], &raw_b);
                let (a, b) = if bits < 64 {
                    let signed_inputs = matches!(sop, "bvashr" | "bvsdiv" | "bvsrem");
                    (
                        norm_width(raw_a, bits, signed_inputs),
                        norm_width(raw_b, bits, signed_inputs),
                    )
                } else {
                    (raw_a, raw_b)
                };
                // Emit path-sensitive immediate-UB definedness obligations for `sdiv`/`srem`/`udiv`/`urem`
                // so UB instructions preceding a deterministic trap can NEVER be certified equivalent!
                record_llvm_div_rem_definedness(sop, bits, &a, &b, path_cond, emitted_assume_checks);
                let res = BvExpr::Bin(sop, Box::new(a), Box::new(b));
                mem.set_reg_unnamed_addr(&dst, res_tainted);
                mem.set_reg_ptrtoint(&dst, res_p2i);
                regs.insert(dst, norm_width(res, bits, false));
                return Ok(());
            }
        }
    }
    return Err(format!("unsupported LLVM instruction in TV subset: `{}`", line));
}

pub(super) fn encode_llvm_fn_full(
    llvm_fns: &BTreeMap<String, TvLlvmFn>,
    sym: &str,
) -> Result<(BvExpr, BvExpr, Vec<BvExpr>), String> {
    let f = llvm_fns
        .get(sym)
        .ok_or_else(|| format!("LLVM function `@{}` not found in IR", sym))?;
    let mut regs = BTreeMap::new();
    for (idx, p) in f.params.iter().enumerate() {
        regs.insert(p.clone(), BvExpr::Param(idx));
    }
    let mut sym_branches: usize = 0;
    let mut emitted_assume_checks = Vec::new();
    let (expr, trap, mem_out, ret_flags) = eval_llvm_block_with_assumes(
        llvm_fns,
        &f.blocks,
        &f.entry_lbl,
        None,
        regs,
        BTreeMap::new(),
        Box::new(LlvmMemState::new_for_fn(f)),
        &BTreeMap::new(),
        0,
        0,
        &mut sym_branches,
        BvExpr::Const(1),
        &mut emitted_assume_checks,
    )?;
    if (ret_flags & RET_FLAG_UNNAMED_ADDR) != 0 || mem_out.expr_mentions_unnamed_addr(&expr) {
        return Err(format!(
            "{}returning raw address of `unnamed_addr` global is unspecified in LLVM (fail closed)",
            TV_HARD_FAIL_PREFIX
        ));
    }
    if (ret_flags & RET_FLAG_PTRTOINT) != 0 || mem_out.expr_mentions_ptrtoint_addr(&expr) {
        return Err(format!(
            "{}returning synthetic `ptrtoint` handle/address escapes abstract address domain (fail closed)",
            TV_HARD_FAIL_PREFIX
        ));
    }
    Ok((expr, trap, emitted_assume_checks))
}

#[allow(dead_code)]
pub(super) fn encode_llvm_fn(
    llvm_fns: &BTreeMap<String, TvLlvmFn>,
    sym: &str,
) -> Result<BvExpr, String> {
    encode_llvm_fn_full(llvm_fns, sym).map(|(e, _, _)| e)
}

