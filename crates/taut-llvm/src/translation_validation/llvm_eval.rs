use super::mir_eval::{MAX_TV_BLOCK_VISITS, MAX_TV_CALL_DEPTH, MAX_TV_DEPTH, MAX_TV_SYM_BRANCHES};
use super::*;
pub(super) use super::llvm_ir_parse::*;

fn eval_llvm_sym_handle<F>(expr: &BvExpr, f: &F) -> Option<BvExpr>
where
    F: Fn(i64) -> Option<BvExpr>,
{
    match expr {
        BvExpr::Const(hid) => f(*hid),
        BvExpr::Ite(cond, t, e) => {
            let tv = eval_llvm_sym_handle(t, f)?;
            let ev = eval_llvm_sym_handle(e, f)?;
            Some(BvExpr::Ite(cond.clone(), Box::new(tv), Box::new(ev)).simplify())
        }
        _ => None,
    }
}

fn eval_llvm_sym_handle_partial<F>(expr: &BvExpr, f: &F) -> Option<BvExpr>
where
    F: Fn(i64) -> Option<BvExpr>,
{
    match expr {
        BvExpr::Const(hid) => f(*hid),
        BvExpr::Ite(cond, t, e) => match (
            eval_llvm_sym_handle_partial(t, f),
            eval_llvm_sym_handle_partial(e, f),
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

/// Splits a comma-separated LLVM operand list at top-level commas (outside `{...}` / `[...]`).
fn split_top_level_commas(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut depth: i32 = 0;
    let mut start = 0usize;
    for (i, b) in s.bytes().enumerate() {
        match b {
            b'{' | b'[' | b'(' => depth += 1,
            b'}' | b']' | b')' => depth = (depth - 1).max(0),
            b',' if depth == 0 => {
                out.push(s[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
    }
    if start <= s.len() {
        out.push(s[start..].trim());
    }
    out
}

/// Evaluates an LLVM `getelementptr [inbounds] [nusw] [nuw] <ty>, ptr %base, ...` into `(base, word_offset)`.
pub(super) fn eval_llvm_gep(rhs: &str, mem: &LlvmMemState, regs: &BTreeMap<String, BvExpr>) -> Result<(String, i64), String> {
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
    let base_tok = parts[1]
        .split_whitespace()
        .nth(1)
        .ok_or_else(|| format!("malformed gep base: `{}`", rhs))?;
    let (base, base_off) = mem.resolve_ptr(base_tok);
    let idx_const = |part: &str| -> Result<i64, String> {
        let tok = part
            .split_whitespace()
            .nth(1)
            .ok_or_else(|| format!("malformed gep idx: `{}`", part))?;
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

/// Parses an LLVM direct call `call [tail/fastcc/...] <ret_ty> @<sym>(<ty> <arg>, ...)`
pub(super) fn parse_llvm_direct_call(
    rhs: &str,
    regs: &BTreeMap<String, BvExpr>,
    mem: &mut LlvmMemState,
) -> Result<Option<(String, Vec<BvExpr>)>, String> {
    let trimmed = rhs.trim();
    let after_call = if let Some(r) = trimmed.strip_prefix("tail call ") {
        r
    } else if let Some(r) = trimmed.strip_prefix("musttail call ") {
        r
    } else if let Some(r) = trimmed.strip_prefix("call ") {
        r
    } else {
        return Ok(None);
    };
    let Some(at_pos) = find_llvm_at_outside_quotes(after_call) else {
        return Ok(None);
    };
    let Some((end_pos, sym)) = scan_llvm_at_symbol(after_call, at_pos) else {
        return Ok(None);
    };
    let rest = &after_call[end_pos..];
    let Some(lp) = rest.find('(') else {
        return Ok(None);
    };
    let Some(rp) = find_matching_paren(rest, lp) else {
        return Err(format!("malformed call args `{}`", rhs));
    };
    let arg_str = rest[lp + 1..rp].trim();
    let mut args = Vec::new();
    if !arg_str.is_empty() {
        for part in arg_str.split(',') {
            let pt = part.trim();
            if pt.is_empty() {
                continue;
            }
            if let Some(p_idx) = pt.find("ptrtoint (")
                && let Some(inner) = pt[p_idx + "ptrtoint (".len()..].strip_suffix(')')
            {
                let itoks: Vec<&str> = inner.split_whitespace().collect();
                if itoks.len() >= 4
                    && let Some(hid) = mem.materialize_global_ptr(itoks[1])
                {
                    args.push(BvExpr::Const(hid));
                    continue;
                }
            }
            let val_tok = pt
                .split_whitespace()
                .last()
                .ok_or_else(|| format!("malformed call arg `{}`", pt))?;
            args.push(parse_llvm_operand(val_tok, regs)?.simplify());
        }
    }
    Ok(Some((sym, args)))
}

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
        let line = raw.split(", !").next().unwrap_or(raw).trim();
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

fn parse_llvm_int_bits(ty_tok: &str) -> Option<u8> {
    ty_tok.strip_prefix('i')?.parse::<u8>().ok()
}

fn norm_width(expr: BvExpr, bits: u8, signed: bool) -> BvExpr {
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
pub(super) fn try_eval_llvm_intrinsic(sym: &str, cargs: &[BvExpr]) -> Option<BvExpr> {
    if let Some(w_str) = sym.strip_prefix("llvm.smax.i")
        && let Ok(bits) = w_str.parse::<u8>()
        && cargs.len() == 2
    {
        let a = norm_width(cargs[0].clone(), bits, true);
        let b = norm_width(cargs[1].clone(), bits, true);
        let c = BvExpr::Cmp("bvsgt", Box::new(a.clone()), Box::new(b.clone()));
        return Some(BvExpr::Ite(Box::new(c), Box::new(a), Box::new(b)).simplify());
    }
    if let Some(w_str) = sym.strip_prefix("llvm.smin.i")
        && let Ok(bits) = w_str.parse::<u8>()
        && cargs.len() == 2
    {
        let a = norm_width(cargs[0].clone(), bits, true);
        let b = norm_width(cargs[1].clone(), bits, true);
        let c = BvExpr::Cmp("bvslt", Box::new(a.clone()), Box::new(b.clone()));
        return Some(BvExpr::Ite(Box::new(c), Box::new(a), Box::new(b)).simplify());
    }
    if let Some(w_str) = sym.strip_prefix("llvm.umax.i")
        && let Ok(bits) = w_str.parse::<u8>()
        && cargs.len() == 2
    {
        let a = norm_width(cargs[0].clone(), bits, false);
        let b = norm_width(cargs[1].clone(), bits, false);
        let c = BvExpr::Cmp("bvugt", Box::new(a.clone()), Box::new(b.clone()));
        return Some(BvExpr::Ite(Box::new(c), Box::new(a), Box::new(b)).simplify());
    }
    if let Some(w_str) = sym.strip_prefix("llvm.umin.i")
        && let Ok(bits) = w_str.parse::<u8>()
        && cargs.len() == 2
    {
        let a = norm_width(cargs[0].clone(), bits, false);
        let b = norm_width(cargs[1].clone(), bits, false);
        let c = BvExpr::Cmp("bvult", Box::new(a.clone()), Box::new(b.clone()));
        return Some(BvExpr::Ite(Box::new(c), Box::new(a), Box::new(b)).simplify());
    }
    if let Some(w_str) = sym.strip_prefix("llvm.abs.i")
        && let Ok(bits) = w_str.parse::<u8>()
        && cargs.len() == 2
    {
        let a = norm_width(cargs[0].clone(), bits, true);
        let is_neg = BvExpr::Cmp("bvslt", Box::new(a.clone()), Box::new(BvExpr::Const(0)));
        let neg_a = norm_width(BvExpr::Neg(Box::new(a.clone())), bits, true);
        return Some(BvExpr::Ite(Box::new(is_neg), Box::new(neg_a), Box::new(a)).simplify());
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
        return Some(BvExpr::Ite(Box::new(is_zero), Box::new(a), Box::new(combined)).simplify());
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
        return Some(BvExpr::Ite(Box::new(is_zero), Box::new(b), Box::new(combined)).simplify());
    }
    None
}

/// Structurally parses an LLVM aggregate type `{ T0, T1, ... }` (whitespace-insensitive,
/// handling both `{i64,i1}` and `{ i64, i1 }`, plus nested structs) at the start of `s`,
/// returning `(trimmed_field_types, remainder_after_closing_brace)`.
pub(super) fn parse_llvm_struct_type(s: &str) -> Option<(Vec<String>, &str)> {
    let s = s.trim_start();
    let inner_start = s.strip_prefix('{')?;
    let mut depth = 1usize;
    let mut close_idx = None;
    let mut fields = Vec::new();
    let mut field_start = 0usize;
    for (i, ch) in inner_start.char_indices() {
        match ch {
            '{' | '(' | '[' | '<' => depth += 1,
            '}' | ')' | ']' | '>' => {
                depth = depth.saturating_sub(1);
                if depth == 0 && ch == '}' {
                    let f = inner_start[field_start..i].trim();
                    if !f.is_empty() {
                        fields.push(f.to_string());
                    }
                    close_idx = Some(i);
                    break;
                }
            }
            ',' if depth == 1 => {
                fields.push(inner_start[field_start..i].trim().to_string());
                field_start = i + 1;
            }
            _ => {}
        }
    }
    let ci = close_idx?;
    Some((fields, inner_start[ci + 1..].trim_start()))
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
/// (allowing ONLY deterministic null checks `eq`/`ne` against `0`).
pub(super) fn check_unnamed_addr_icmp(
    pred: &str,
    a: &BvExpr,
    b: &BvExpr,
    mem: &LlvmMemState,
) -> Result<(), String> {
    if !mem.expr_mentions_unnamed_addr(a) && !mem.expr_mentions_unnamed_addr(b) {
        return Ok(());
    }
    let a_s = a.clone().simplify();
    let b_s = b.clone().simplify();
    if matches!(pred, "eq" | "ne") && (a_s == BvExpr::Const(0) || b_s == BvExpr::Const(0)) {
        return Ok(());
    }
    Err(format!(
        "{}address comparison on `unnamed_addr` global is unspecified in LLVM (fail closed)",
        TV_HARD_FAIL_PREFIX
    ))
}

/// Rejects address-dependent integer binops on `unnamed_addr` globals (allowing ONLY small
/// constant byte-offset `bvadd` within the handle's 64 KiB field window for `inttoptr` loads).
pub(super) fn check_unnamed_addr_binop(
    sop: &str,
    a: &BvExpr,
    b: &BvExpr,
    mem: &LlvmMemState,
) -> Result<(), String> {
    let a_u = mem.expr_mentions_unnamed_addr(a);
    let b_u = mem.expr_mentions_unnamed_addr(b);
    if !a_u && !b_u {
        return Ok(());
    }
    if sop == "bvadd" && a_u != b_u {
        let a_s = a.clone().simplify();
        let b_s = b.clone().simplify();
        if let (BvExpr::Const(x), BvExpr::Const(y)) = (a_s, b_s) {
            let (base, off) = if a_u { (x, y) } else { (y, x) };
            if (0..0x1_0000).contains(&off) && mem.is_unnamed_addr_const(base.wrapping_add(off)) {
                return Ok(());
            }
        }
    }
    Err(format!(
        "{}address-dependent `{}` on `unnamed_addr` global is unspecified in LLVM (fail closed)",
        TV_HARD_FAIL_PREFIX, sop
    ))
}

/// Rejects address-dependent integer casts (`trunc`/`sext`/`zext`) on `unnamed_addr` globals.
pub(super) fn check_unnamed_addr_cast(v: &BvExpr, mem: &LlvmMemState) -> Result<(), String> {
    if mem.expr_mentions_unnamed_addr(v) {
        return Err(format!(
            "{}address-dependent cast on `unnamed_addr` global is unspecified in LLVM (fail closed)",
            TV_HARD_FAIL_PREFIX
        ));
    }
    Ok(())
}

/// Shared strict `insertvalue { ... } <agg>, <ty> <val>, <idx>` evaluator (used by both
/// `llvm_eval.rs` and `loop_cutpoint.rs`). Inserting `poison` or `undef` leaves field `idx`
/// explicitly ABSENT (undefined) in `mem.agg_fields` so any subsequent `extractvalue` fails closed!
pub(super) fn eval_llvm_insertvalue(
    rest: &str,
    dst: &str,
    regs: &mut BTreeMap<String, BvExpr>,
    mem: &mut LlvmMemState,
) -> Result<bool, String> {
    let Some((struct_fields, after_ty)) = parse_llvm_struct_type(rest) else {
        return Ok(false);
    };
    let parts: Vec<&str> = after_ty.split(',').map(|s| s.trim()).collect();
    if parts.len() != 3 {
        return Ok(false);
    }
    let agg_tok = parts[0];
    let val_tok = parts[1].split_whitespace().last().unwrap_or("");
    let Ok(idx_i) = parts[2].parse::<i64>() else {
        return Ok(false);
    };
    let is_undef_val = val_tok == "undef" || val_tok == "poison";
    let val_opt = if is_undef_val {
        None
    } else {
        Some(parse_llvm_operand(val_tok, regs)?.simplify())
    };
    let new_aid = mem.alloc_agg_id();
    if agg_tok == "undef" || agg_tok == "poison" {
        // Start with empty aggregate fields.
    } else if agg_tok == "zeroinitializer" {
        for fi in 0..(struct_fields.len() as i64) {
            mem.agg_fields.insert((new_aid, fi), BvExpr::Const(0));
        }
    } else if let Some(old_h) = mem.agg_handles.get(agg_tok).cloned() {
        match old_h {
            BvExpr::Const(old_aid) => {
                let existing: Vec<(i64, BvExpr)> = mem
                    .agg_fields
                    .range((old_aid, i64::MIN)..=(old_aid, i64::MAX))
                    .map(|(&(_, k), v)| (k, v.clone()))
                    .collect();
                for (k, v) in existing {
                    mem.agg_fields.insert((new_aid, k), v);
                }
            }
            ref sym_h => {
                for fi in 0..(struct_fields.len() as i64) {
                    if fi == idx_i {
                        continue;
                    }
                    if let Some(fv) = eval_llvm_sym_handle(sym_h, &|aid| {
                        mem.agg_fields.get(&(aid, fi)).cloned()
                    }) {
                        mem.agg_fields.insert((new_aid, fi), fv);
                    }
                }
            }
        }
    } else {
        return Err(format!(
            "{}unresolved aggregate operand `{}` in insertvalue (fail closed)",
            TV_HARD_FAIL_PREFIX, agg_tok
        ));
    }
    if let Some(val) = val_opt {
        mem.agg_fields.insert((new_aid, idx_i), val);
    } else {
        // Explicitly clear field `idx_i` when inserting `poison`/`undef` — NEVER fabricate `0`!
        mem.agg_fields.remove(&(new_aid, idx_i));
    }
    mem.agg_handles.insert(dst.to_string(), BvExpr::Const(new_aid));
    regs.remove(dst);
    Ok(true)
}

/// Shared strict `extractvalue { ... } <agg>, <idx>` evaluator (used by both `llvm_eval.rs` and
/// `loop_cutpoint.rs`): resolves strictly across ALL reachable arms, failing closed on missing or
/// poison/undef fields!
pub(super) fn eval_llvm_extractvalue(
    rest: &str,
    dst: &str,
    regs: &mut BTreeMap<String, BvExpr>,
    mem: &LlvmMemState,
) -> Result<bool, String> {
    let Some((_, after_ty)) = parse_llvm_struct_type(rest) else {
        return Ok(false);
    };
    let Some((agg_part, idx_part)) = after_ty.split_once(',') else {
        return Ok(false);
    };
    let Ok(idx_i) = idx_part.trim().parse::<i64>() else {
        return Ok(false);
    };
    let agg_tok = agg_part.trim();
    if let Some(agg_h) = mem.agg_handles.get(agg_tok)
        && let Some(ev) =
            eval_llvm_sym_handle(agg_h, &|aid| mem.agg_fields.get(&(aid, idx_i)).cloned())
    {
        regs.insert(dst.to_string(), ev);
        return Ok(true);
    }
    Err(format!(
        "{}unresolved aggregate extractvalue `{}` field {}",
        TV_HARD_FAIL_PREFIX, agg_tok, idx_i
    ))
}

fn resolve_agg_operand(
    tok: &str,
    struct_fields: &[String],
    mem: &mut LlvmMemState,
) -> Result<BvExpr, String> {
    let t = tok.trim();
    if t == "undef" || t == "poison" {
        let aid = mem.alloc_agg_id();
        return Ok(BvExpr::Const(aid));
    }
    if t == "zeroinitializer" {
        let aid = mem.alloc_agg_id();
        for fi in 0..(struct_fields.len() as i64) {
            mem.agg_fields.insert((aid, fi), BvExpr::Const(0));
        }
        return Ok(BvExpr::Const(aid));
    }
    mem.agg_handles.get(t).cloned().ok_or_else(|| {
        format!(
            "{}select on unknown aggregate `{}`",
            TV_HARD_FAIL_PREFIX, t
        )
    })
}

/// Shared `select` evaluator handling BOTH `{ ... }` aggregates and scalar values (used by both
/// `llvm_eval.rs` and `loop_cutpoint.rs`).
pub(super) fn eval_llvm_select(
    rest: &str,
    dst: &str,
    regs: &mut BTreeMap<String, BvExpr>,
    mem: &mut LlvmMemState,
) -> Result<bool, String> {
    let Some((cond_part, after_cond)) = rest.split_once(',') else {
        return Ok(false);
    };
    let c = parse_llvm_operand(cond_part.split_whitespace().last().unwrap_or(""), regs)?.simplify();
    if let Some((t_fields, after_t_ty)) = parse_llvm_struct_type(after_cond)
        && let Some((t_tok, after_t)) = after_t_ty.split_once(',')
        && let Some((e_fields, e_tok)) = parse_llvm_struct_type(after_t)
    {
        let chosen = if let BvExpr::Const(cv) = c {
            if cv != 0 {
                resolve_agg_operand(t_tok, &t_fields, mem)?
            } else {
                resolve_agg_operand(e_tok, &e_fields, mem)?
            }
        } else {
            let t = resolve_agg_operand(t_tok, &t_fields, mem)?;
            let e = resolve_agg_operand(e_tok, &e_fields, mem)?;
            BvExpr::Ite(Box::new(c), Box::new(t), Box::new(e))
        };
        mem.agg_handles.insert(dst.to_string(), chosen);
        regs.remove(dst);
        return Ok(true);
    }
    let parts: Vec<&str> = rest.split(',').map(|s| s.trim()).collect();
    if parts.len() == 3 {
        let t_tok = parts[1].split_whitespace().last().unwrap_or("");
        let e_tok = parts[2].split_whitespace().last().unwrap_or("");
        let chosen = if let BvExpr::Const(cv) = c {
            if cv != 0 {
                parse_llvm_operand(t_tok, regs)?.simplify()
            } else {
                parse_llvm_operand(e_tok, regs)?.simplify()
            }
        } else {
            let t = parse_llvm_operand(t_tok, regs)?;
            let e = parse_llvm_operand(e_tok, regs)?;
            BvExpr::Ite(Box::new(c), Box::new(t), Box::new(e)).simplify()
        };
        regs.insert(dst.to_string(), chosen);
        return Ok(true);
    }
    Ok(false)
}

/// Shared aggregate `store { ... } %agg, ptr %slot` evaluator.
pub(super) fn eval_llvm_agg_store(
    rest: &str,
    line: &str,
    mem: &mut LlvmMemState,
) -> Result<bool, String> {
    let Some((fields, after_ty)) = parse_llvm_struct_type(rest) else {
        return Ok(false);
    };
    let Some((val_part, ptr_part)) = after_ty.split_once(',') else {
        return Ok(false);
    };
    let val_tok = val_part.trim();
    let ptr_tok = ptr_part
        .trim()
        .split_whitespace()
        .nth(1)
        .ok_or_else(|| format!("malformed aggregate store ptr: `{}`", line))?;
    let (base, off) = mem.resolve_ptr(ptr_tok);
    let key = LlvmMemState::slot_key(&base, off);
    let agg_h = resolve_agg_operand(val_tok, &fields, mem)?;
    mem.agg_slot_handles.insert(key, agg_h);
    Ok(true)
}

/// Shared aggregate `load { ... }, ptr %slot` evaluator.
pub(super) fn eval_llvm_agg_load(
    rest: &str,
    line: &str,
    dst: &str,
    regs: &mut BTreeMap<String, BvExpr>,
    mem: &mut LlvmMemState,
) -> Result<bool, String> {
    let Some((_, after_ty)) = parse_llvm_struct_type(rest) else {
        return Ok(false);
    };
    let Some(ptr_part) = after_ty.strip_prefix(',').map(str::trim) else {
        return Ok(false);
    };
    let ptr_tok = ptr_part
        .split_whitespace()
        .nth(1)
        .ok_or_else(|| format!("malformed aggregate load ptr: `{}`", line))?;
    let (base, off) = mem.resolve_ptr(ptr_tok);
    let key = LlvmMemState::slot_key(&base, off);
    let agg_h = mem
        .agg_slot_handles
        .get(&key)
        .cloned()
        .ok_or_else(|| format!("load of unknown aggregate slot `{}`", ptr_tok))?;
    mem.agg_handles.insert(dst.to_string(), agg_h);
    regs.remove(dst);
    Ok(true)
}

/// Evaluates `@llvm.{s,u}{add,sub,mul}.with.overflow.iN` and `extractvalue { iN, i1 } %t, {0,1}`.
/// Uses structural aggregate type parsing (whitespace-insensitive, e.g. `{i64,i1}` or `{ i64, i1 }`),
/// stores overflow flags strictly in `ov_flags` (disjoint from scalar `regs` and `agg_handles`),
/// and fails closed (`TV_HARD_FAIL`) on unresolved overflow extraction BEFORE any generic fallback.
pub(super) fn try_eval_llvm_overflow_op_with_flag(
    rhs: &str,
    regs: &BTreeMap<String, BvExpr>,
    ov_flags: &BTreeMap<String, BvExpr>,
    mem: &LlvmMemState,
) -> Option<Result<(BvExpr, Option<BvExpr>), String>> {
    let agg_handles = &mem.agg_handles;
    let agg_fields = &mem.agg_fields;
    if let Some(rest) = rhs.strip_prefix("extractvalue ")
        && let Some((fields, after_ty)) = parse_llvm_struct_type(rest)
        && fields.len() == 2
        && parse_llvm_int_bits(&fields[0]).is_some()
        && fields[1] == "i1"
    {
        // Overflow-shaped tuple `{ iN, i1 }` (NOT `{ i1, i64 }` unboxed Option!).
        let (agg_part, idx_part) = after_ty.split_once(',')?;
        let tup_tok = agg_part.trim();
        let idx_str = idx_part.trim();
        if idx_str == "0" {
            if ov_flags.contains_key(tup_tok) {
                return Some(parse_llvm_operand(tup_tok, regs).map(|v| (v, None)));
            }
            if let Some(agg_h) = agg_handles.get(tup_tok)
                && let Some(ev) =
                    eval_llvm_sym_handle(agg_h, &|hid| agg_fields.get(&(hid, 0)).cloned())
            {
                return Some(Ok((ev, None)));
            }
            return Some(Err(format!(
                "{}unresolved overflow value extraction from `{}` (fail closed)",
                TV_HARD_FAIL_PREFIX, tup_tok
            )));
        }
        if idx_str == "1" {
            if let Some(fv) = ov_flags.get(tup_tok) {
                return Some(Ok((fv.clone(), None)));
            }
            if let Some(agg_h) = agg_handles.get(tup_tok)
                && let Some(ev) =
                    eval_llvm_sym_handle(agg_h, &|hid| agg_fields.get(&(hid, 1)).cloned())
            {
                return Some(Ok((ev, None)));
            }
            return Some(Err(format!(
                "{}unresolved overflow flag extraction from `{}` (fail closed)",
                TV_HARD_FAIL_PREFIX, tup_tok
            )));
        }
    }
    let is_call = rhs.starts_with("call ")
        || rhs.starts_with("tail call ")
        || rhs.starts_with("musttail call ");
    if is_call && rhs.contains(".with.overflow.i") {
        let bv_op = if rhs.contains("@llvm.sadd.with.overflow.i")
            || rhs.contains("@llvm.uadd.with.overflow.i")
        {
            "bvadd"
        } else if rhs.contains("@llvm.ssub.with.overflow.i")
            || rhs.contains("@llvm.usub.with.overflow.i")
        {
            "bvsub"
        } else if rhs.contains("@llvm.smul.with.overflow.i")
            || rhs.contains("@llvm.umul.with.overflow.i")
        {
            "bvmul"
        } else {
            return None;
        };
        let at_pos = rhs.find("@llvm.")?;
        let open = at_pos + rhs[at_pos..].find('(')?;
        let close = find_matching_paren(rhs, open)?;
        let sym = &rhs[at_pos + 1..open];
        let bits = sym
            .rsplit(".i")
            .next()
            .and_then(|s| s.parse::<u8>().ok())
            .unwrap_or(64);
        let is_signed = sym.contains(".sadd.") || sym.contains(".ssub.") || sym.contains(".smul.");
        let arg_str = &rhs[open + 1..close];
        let parts: Vec<&str> = arg_str.split(',').map(|s| s.trim()).collect();
        if parts.len() == 2 {
            let a_tok = parts[0].split_whitespace().last()?;
            let b_tok = parts[1].split_whitespace().last()?;
            return Some((|| {
                let raw_a = parse_llvm_operand(a_tok, regs)?;
                let raw_b = parse_llvm_operand(b_tok, regs)?;
                check_unnamed_addr_binop(bv_op, &raw_a, &raw_b, mem)?;
                let a = norm_width(raw_a, bits, is_signed).simplify_shallow();
                let b = norm_width(raw_b, bits, is_signed).simplify_shallow();
                let raw_res = BvExpr::Bin(bv_op, Box::new(a.clone()), Box::new(b.clone())).simplify_shallow();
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
                        } else {
                            BvExpr::MulOverflow {
                                lhs: Box::new(a),
                                rhs: Box::new(b),
                                signed,
                            }
                        }
                    }
                    _ => return Err(format!("unsupported overflow intrinsic op `{}`", bv_op)),
                };
                Ok((res, Some(flag.simplify_shallow())))
            })());
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
pub(super) fn eval_llvm_block_with_assumes(
    llvm_fns: &BTreeMap<String, TvLlvmFn>,
    blocks: &BTreeMap<String, Vec<String>>,
    label_init: &str,
    prev_label_init: Option<&str>,
    mut regs: BTreeMap<String, BvExpr>,
    mut ov_flags: BTreeMap<String, BvExpr>,
    mut mem: LlvmMemState,
    visits: &BTreeMap<String, usize>,
    mut depth: usize,
    call_depth: usize,
    sym_branches: &mut usize,
    mut path_cond: BvExpr,
    emitted_assume_checks: &mut Vec<BvExpr>,
) -> Result<(BvExpr, BvExpr, LlvmMemState), String> {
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
    let mut idx = 0usize;
    let has_leading_phi = lines.first().is_some_and(|l| l.contains(" = phi "));
    if has_leading_phi {
        let pred = prev_label
            .ok_or_else(|| format!("phi in entry block `%{}` without predecessor", label))?;
        let entry_regs = regs.clone();
        let entry_aggs = mem.agg_handles.clone();
        let mut phi_updates: Vec<(String, BvExpr, bool)> = Vec::new();
        while idx < lines.len() {
            let raw_line = &lines[idx];
            let line = raw_line.split(", !").next().unwrap_or(raw_line).trim();
            if let Some((lhs_raw, rhs_raw)) = line.split_once(" = ")
                && let Some(rest) = rhs_raw.trim().strip_prefix("phi ")
            {
                let is_agg_phi = rest.trim_start().starts_with('{');
                let mut found_val = None;
                for seg in rest.split('[') {
                    if let Some(inner) = seg.split(']').next() {
                        if let Some((val_part, lbl_part)) = inner.split_once(',') {
                            if lbl_part.trim().strip_prefix('%') == Some(pred) {
                                let vt = val_part.trim();
                                if is_agg_phi {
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
                                        found_val = entry_aggs.get(vt).cloned();
                                    }
                                } else {
                                    found_val = Some(parse_llvm_operand(vt, &entry_regs)?);
                                }
                                break;
                            }
                        }
                    }
                }
                let v = found_val
                    .ok_or_else(|| format!("phi `{}` missing incoming pred `%{}`", line, pred))?;
                phi_updates.push((lhs_raw.trim().to_string(), v, is_agg_phi));
                idx += 1;
                continue;
            }
            break;
        }
        for (dst, v, is_agg) in phi_updates {
            if is_agg {
                mem.agg_handles.insert(dst.clone(), v);
                regs.remove(&dst);
            } else {
                mem.agg_handles.remove(&dst);
                regs.insert(dst, v);
            }
        }
    }

    while idx < lines.len() {
        let raw_line = &lines[idx];
        idx += 1;
        // Strip trailing metadata `, !tbaa ...` / `, !dbg ...`
        let line = raw_line.split(", !").next().unwrap_or(raw_line).trim();
        let line_no_tail = line
            .strip_prefix("tail ")
            .or_else(|| line.strip_prefix("musttail "))
            .unwrap_or(line);
        if line_no_tail.starts_with("call void @llvm.assume(") {
            // NEVER blindly assume LLVM IR `@llvm.assume(i1 %cond)` (which would allow vacuous
            // proofs on UB assumes!). Instead, record `(path_cond => cond != 0)` as a PROOF
            // OBLIGATION verified against source `FnDecl.requires`! Fail closed if malformed.
            let Some((_, cargs)) = parse_llvm_direct_call(line_no_tail, &regs, &mut mem)? else {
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
            if let Some((_, cargs)) = parse_llvm_direct_call(line, &regs, &mut mem)? {
                if cargs.len() == 3 {
                    if let BvExpr::Const(hid) = &cargs[0] {
                        if let BvExpr::Const(sidx) = &cargs[1] {
                            mem.enum_slots.insert((*hid, *sidx), cargs[2].clone());
                            if let Some((base, off)) = mem.ptr_handles.get(hid).cloned() {
                                mem.slots.insert(
                                    LlvmMemState::slot_key(&base, off + 5 + *sidx),
                                    cargs[2].clone(),
                                );
                            }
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
        if line_no_tail.starts_with("call void @taut_rt_overflow_trap(")
            || line_no_tail.starts_with("call void @taut_rt_assert_fail(")
            || line_no_tail.starts_with("call void @llvm.trap(")
        {
            return Ok((BvExpr::Const(0), BvExpr::Const(1), mem));
        }
        if line == "unreachable" {
            // Bare LLVM `unreachable` (not preceded by a deterministic runtime trap) is LLVM
            // Undefined Behavior, NEVER equivalent to a runtime trap! Prove it is unreachable
            // under `fn_requires` (`path_cond == 0`) or fail with a counterexample.
            let no_ub = BvExpr::BoolNot(Box::new(path_cond.clone())).simplify();
            if no_ub != BvExpr::Const(1) && !emitted_assume_checks.contains(&no_ub) {
                emitted_assume_checks.push(no_ub);
            }
            return Ok((BvExpr::Const(0), cur_trap, mem));
        }
        if let Some(rest) = line.strip_prefix("ret ") {
            let toks: Vec<&str> = rest.split_whitespace().collect();
            if toks.first() == Some(&"void") {
                return Ok((BvExpr::Const(0), cur_trap, mem));
            }
            if toks.len() >= 2 {
                let val_tok = toks.last().copied().unwrap_or(toks[1]);
                if rest.trim_start().starts_with('{')
                    && let Some(agg_h) = mem.agg_handles.get(val_tok).cloned()
                {
                    return Ok((agg_h, cur_trap, mem));
                }
                let rv = parse_llvm_operand(val_tok, &regs)?.simplify();
                return Ok((rv, cur_trap, mem));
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
            let parts: Vec<&str> = rest.split(',').map(|s| s.trim()).collect();
            if parts.len() != 3 {
                return Err(format!("malformed LLVM conditional br: `{}`", line));
            }
            let c = parse_llvm_operand(parts[0], &regs)?.simplify();
            let t_lbl = parts[1]
                .strip_prefix("label %")
                .ok_or_else(|| format!("bad br target `{}`", parts[1]))?;
            let e_lbl = parts[2]
                .strip_prefix("label %")
                .ok_or_else(|| format!("bad br target `{}`", parts[2]))?;
            let t_is_trap = is_llvm_overflow_trap_block(blocks, t_lbl);
            let e_is_trap = is_llvm_overflow_trap_block(blocks, e_lbl);
            if t_is_trap && e_is_trap {
                return Ok((BvExpr::Const(0), BvExpr::Const(1), mem));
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
            let (tv, tt, mem_t) = eval_llvm_block_with_assumes(llvm_fns, blocks, t_lbl, Some(label), regs.clone(), ov_flags.clone(), mem.clone(), &next_vis, depth + 1, call_depth, sym_branches, then_path, emitted_assume_checks)?;
            mem.merge_heap_from(&mem_t);
            let (ev, et, mem_e) = eval_llvm_block_with_assumes(llvm_fns, blocks, e_lbl, Some(label), regs, ov_flags, mem.clone(), &next_vis, depth + 1, call_depth, sym_branches, else_path, emitted_assume_checks)?;
            mem.merge_heap_from(&mem_e);
            let ret = BvExpr::Ite(Box::new(c.clone()), Box::new(tv), Box::new(ev));
            let branch_trap = BvExpr::Ite(Box::new(c), Box::new(tt), Box::new(et));
            return Ok((ret, bv_or_bool(cur_trap, branch_trap), mem));
        }
        if let Some(rest) = line.strip_prefix("switch ") {
            // Multi-arm LLVM `switch i64 %val, label %def [ i64 k1, label %b1 ... ]`
            let mut full = rest.to_string();
            while !full.contains(']') && idx < lines.len() {
                full.push(' ');
                full.push_str(lines[idx].trim());
                idx += 1;
            }
            let Some((head, body_with_close)) = full.split_once('[') else {
                return Err(format!("malformed LLVM switch: `{}`", full));
            };
            let body = body_with_close.split(']').next().unwrap_or("").trim();
            let head_parts: Vec<&str> = head.split(',').map(|s| s.trim()).collect();
            if head_parts.len() != 2 {
                return Err(format!("malformed LLVM switch header: `{}`", head));
            }
            let val_tok = head_parts[0]
                .split_whitespace()
                .nth(1)
                .ok_or_else(|| format!("malformed switch scrutinee: `{}`", head))?;
            let scrut = parse_llvm_operand(val_tok, &regs)?.simplify();
            let def_lbl = head_parts[1]
                .strip_prefix("label %")
                .ok_or_else(|| format!("bad switch default `{}`", head_parts[1]))?
                .trim();
            // Parse pairs `i64 <k>, label %<lbl>`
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
                prev_label_owned = Some(cur_label);
                cur_label = tgt;
                depth += 1;
                continue 'cfg;
            }
            *sym_branches += cases.len();
            if *sym_branches > MAX_TV_SYM_BRANCHES {
                return Err(format!("symbolic branch budget exceeded in switch at `%{}`", label));
            }
            let mut def_path = path_cond.clone();
            for (k, _) in &cases {
                let ne_k = BvExpr::Cmp("ne", Box::new(scrut.clone()), Box::new(BvExpr::Const(*k)));
                def_path = BvExpr::Ite(Box::new(def_path), Box::new(ne_k), Box::new(BvExpr::Const(0))).simplify();
            }
            let (mut acc, mut acc_trap, def_mem) = eval_llvm_block_with_assumes(
                llvm_fns,
                blocks,
                def_lbl,
                Some(label),
                regs.clone(),
                ov_flags.clone(),
                mem.clone(),
                &next_vis,
                depth + 1,
                call_depth,
                sym_branches,
                def_path,
                emitted_assume_checks,
            )?;
            mem.merge_heap_from(&def_mem);
            for (k, clbl) in cases.into_iter().rev() {
                let cond = BvExpr::Cmp("eq", Box::new(scrut.clone()), Box::new(BvExpr::Const(k)));
                let arm_path = bv_and_bool(path_cond.clone(), cond.clone());
                let (arm_v, arm_trap, arm_mem) = eval_llvm_block_with_assumes(
                    llvm_fns,
                    blocks,
                    &clbl,
                    Some(label),
                    regs.clone(),
                    ov_flags.clone(),
                    mem.clone(),
                    &next_vis,
                    depth + 1,
                    call_depth,
                    sym_branches,
                    arm_path,
                    emitted_assume_checks,
                )?;
                mem.merge_heap_from(&arm_mem);
                acc = BvExpr::Ite(Box::new(cond.clone()), Box::new(arm_v), Box::new(acc));
                acc_trap = BvExpr::Ite(Box::new(cond), Box::new(arm_trap), Box::new(acc_trap));
            }
            return Ok((acc, bv_or_bool(cur_trap, acc_trap), mem));
        }
        if let Some(rest) = line.strip_prefix("store ") {
            if eval_llvm_agg_store(rest, line, &mut mem)? {
                continue;
            }
            // `store i64 %v, ptr %slot`
            let parts: Vec<&str> = rest.split(',').map(|s| s.trim()).collect();
            if parts.len() >= 2 {
                let val_tok = parts[0]
                    .split_whitespace()
                    .nth(1)
                    .ok_or_else(|| format!("malformed store val: `{}`", line))?;
                let ptr_tok = parts[1]
                    .split_whitespace()
                    .nth(1)
                    .ok_or_else(|| format!("malformed store ptr: `{}`", line))?;
                let v = parse_llvm_operand(val_tok, &regs)?;
                mem.store_ptr(ptr_tok, v);
                continue;
            }
        }
        if let Some((lhs_raw, rhs_raw)) = line.split_once(" = ") {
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
    let dst = lhs_raw.trim().to_string();
    let rhs = rhs_raw.trim();
    if let Some(ov_res) = try_eval_llvm_overflow_op_with_flag(rhs, regs, ov_flags, mem) {
        let (val, ov_flag) = ov_res?;
        if let Some(fv) = ov_flag {
            // Also materialize as a first-class `{ iN, i1 }` aggregate handle so `insertvalue`,
            // `select`, `phi`, and `store` preserve BOTH field 0 and the overflow flag field 1!
            let aid = mem.alloc_agg_id();
            mem.agg_fields.insert((aid, 0), val.clone());
            mem.agg_fields.insert((aid, 1), fv.clone());
            mem.agg_handles.insert(dst.clone(), BvExpr::Const(aid));
            ov_flags.insert(dst.clone(), fv);
        } else {
            ov_flags.remove(&dst);
            mem.agg_handles.remove(&dst);
        }
        regs.insert(dst, val);
        return Ok(());
    }
    ov_flags.remove(&dst);
    mem.agg_handles.remove(&dst);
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
        let toks: Vec<&str> = rest.split_whitespace().collect();
        if toks.len() >= 4 {
            if let Some(hid) = mem.materialize_global_ptr(toks[1]) {
                regs.insert(dst, BvExpr::Const(hid));
                return Ok(());
            }
            let loc = mem.resolve_ptr(toks[1]);
            if let Some(base_hid) = mem.materialize_global_ptr(&loc.0) {
                let addr = base_hid.wrapping_add(loc.1.wrapping_mul(8));
                regs.insert(dst, BvExpr::Const(addr));
                return Ok(());
            }
            let hid = mem.alloc_handle(loc);
            regs.insert(dst, BvExpr::Const(hid));
            return Ok(());
        }
    }
    if let Some(rest) = rhs.strip_prefix("inttoptr ") {
        let toks: Vec<&str> = rest.split_whitespace().collect();
        if toks.len() >= 4 {
            if let BvExpr::Const(hid) = parse_llvm_operand(toks[1], regs)?.simplify() {
                if let Some(loc) = mem.ptr_handles.get(&hid).cloned() {
                    mem.ptr_map.insert(dst, loc);
                    return Ok(());
                }
                if let Some((&base_id, (base, off))) = mem.ptr_handles.range(..=hid).next_back() {
                    let delta = hid.wrapping_sub(base_id);
                    if (0..0x1_0000).contains(&delta) && delta % 8 == 0 {
                        mem.ptr_map.insert(dst, (base.clone(), *off + delta / 8));
                        return Ok(());
                    }
                }
            }
            return Err(format!("unresolved inttoptr handle in `{}`", line));
        }
    }
    if let Some((sym, cargs)) = parse_llvm_direct_call(rhs, regs, mem)? {
        if matches!(sym.as_str(), "__tn_rc_inc" | "taut_rc_inc") && cargs.len() == 1 {
            regs.insert(dst, cargs[0].clone());
            return Ok(());
        }
        if sym == "taut_rc_alloc" && cargs.len() >= 2 {
            if let (BvExpr::Const(tag), BvExpr::Const(nfields)) = (&cargs[0], &cargs[1]) {
                let base = format!("@enum_{}", mem.next_ptr_id.unsigned_abs());
                let hid = mem.alloc_handle((base.clone(), 0));
                mem.enum_tags.insert(hid, *tag);
                mem.list_lens.insert(hid, *nfields);
                mem.slots.insert(LlvmMemState::slot_key(&base, 0), BvExpr::Const(1));
                mem.slots.insert(LlvmMemState::slot_key(&base, 1), BvExpr::Const(*tag));
                mem.slots.insert(LlvmMemState::slot_key(&base, 2), BvExpr::Const(*nfields));
                mem.slots.insert(LlvmMemState::slot_key(&base, 3), BvExpr::Const(*nfields));
                mem.slots.insert(LlvmMemState::slot_key(&base, 4), BvExpr::Const(0));
                regs.insert(dst, BvExpr::Const(hid));
                return Ok(());
            }
        }
        if matches!(sym.as_str(), "__tn_rc_ensure_unique" | "taut_rc_ensure_unique")
            && cargs.len() == 1
        {
            if let BvExpr::Const(old_hid) = &cargs[0] {
                let base = format!("@cow_{}", mem.next_ptr_id.unsigned_abs());
                let new_hid = mem.alloc_handle((base.clone(), 0));
                let tg_val = mem.enum_tags.get(old_hid).copied().unwrap_or(0);
                let ll_val = mem.list_lens.get(old_hid).copied().unwrap_or(0);
                mem.slots.insert(LlvmMemState::slot_key(&base, 0), BvExpr::Const(1));
                mem.slots.insert(LlvmMemState::slot_key(&base, 1), BvExpr::Const(tg_val));
                mem.slots.insert(LlvmMemState::slot_key(&base, 2), BvExpr::Const(ll_val));
                mem.slots.insert(LlvmMemState::slot_key(&base, 3), BvExpr::Const(ll_val));
                mem.slots.insert(LlvmMemState::slot_key(&base, 4), BvExpr::Const(0));
                if let Some(&tg) = mem.enum_tags.get(old_hid) {
                    mem.enum_tags.insert(new_hid, tg);
                }
                if let Some((old_base, old_off)) = mem.ptr_handles.get(old_hid).cloned() {
                    for sidx in 0..32 {
                        if let Some(v) = mem
                            .slots
                            .get(&LlvmMemState::slot_key(&old_base, old_off + 5 + sidx))
                            .cloned()
                        {
                            mem.slots
                                .insert(LlvmMemState::slot_key(&base, 5 + sidx), v.clone());
                            mem.enum_slots.insert((new_hid, sidx), v);
                        }
                    }
                }
                if let Some(&ll) = mem.list_lens.get(old_hid) {
                    mem.list_lens.insert(new_hid, ll);
                    for idx_i in 0..ll {
                        if let Some(v) = mem.enum_slots.get(&(*old_hid, idx_i)).cloned() {
                            mem.slots
                                .insert(LlvmMemState::slot_key(&base, 5 + idx_i), v.clone());
                            mem.enum_slots.insert((new_hid, idx_i), v);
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
                let base = format!("@listfill_{}", mem.next_ptr_id.unsigned_abs());
                let hid = mem.alloc_handle((base.clone(), 0));
                mem.list_lens.insert(hid, *n);
                mem.slots.insert(LlvmMemState::slot_key(&base, 0), BvExpr::Const(1));
                mem.slots.insert(LlvmMemState::slot_key(&base, 1), BvExpr::Const(taut_rt_src::abi::TAG_LIST));
                mem.slots.insert(LlvmMemState::slot_key(&base, 2), BvExpr::Const(*n));
                mem.slots.insert(LlvmMemState::slot_key(&base, 3), BvExpr::Const(*n));
                mem.slots.insert(LlvmMemState::slot_key(&base, 4), BvExpr::Const(0));
                for idx_i in 0..*n {
                    mem.slots.insert(LlvmMemState::slot_key(&base, 5 + idx_i), cargs[1].clone());
                    mem.enum_slots.insert((hid, idx_i), cargs[1].clone());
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
        if sym == "__tn_list_push" && cargs.len() == 2 {
            if let BvExpr::Const(old_hid) = &cargs[0] {
                if let Some(&ll) = mem.list_lens.get(old_hid) {
                    let base = format!("@listpush_{}", mem.next_ptr_id.unsigned_abs());
                    let new_hid = mem.alloc_handle((base.clone(), 0));
                    let tg_val = mem.enum_tags.get(old_hid).copied().unwrap_or(taut_rt_src::abi::TAG_LIST);
                    mem.slots.insert(LlvmMemState::slot_key(&base, 0), BvExpr::Const(1));
                    mem.slots.insert(LlvmMemState::slot_key(&base, 1), BvExpr::Const(tg_val));
                    mem.slots.insert(LlvmMemState::slot_key(&base, 2), BvExpr::Const(ll + 1));
                    mem.slots.insert(LlvmMemState::slot_key(&base, 3), BvExpr::Const(ll + 1));
                    mem.slots.insert(LlvmMemState::slot_key(&base, 4), BvExpr::Const(0));
                    if let Some(&tg) = mem.enum_tags.get(old_hid) {
                        mem.enum_tags.insert(new_hid, tg);
                    }
                    for idx_i in 0..ll {
                        if let Some(v) = mem.enum_slots.get(&(*old_hid, idx_i)).cloned() {
                            mem.slots.insert(LlvmMemState::slot_key(&base, 5 + idx_i), v.clone());
                            mem.enum_slots.insert((new_hid, idx_i), v);
                        }
                    }
                    mem.slots.insert(LlvmMemState::slot_key(&base, 5 + ll), cargs[1].clone());
                    mem.enum_slots.insert((new_hid, ll), cargs[1].clone());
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
                        regs.insert(dst, v);
                        return Ok(());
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
                if let Some(val_expr) =
                    eval_llvm_sym_handle_partial(&cargs[0].clone().simplify(), &|hid| {
                        if let Some(v) = mem.enum_slots.get(&(hid, sidx)).cloned() {
                            return Some(v);
                        }
                        if let Some((base, off)) = mem.ptr_handles.get(&hid).cloned() {
                            if let Some(v) = mem
                                .slots
                                .get(&LlvmMemState::slot_key(&base, off + 5 + sidx))
                                .cloned()
                            {
                                return Some(v);
                            }
                        }
                        None
                    })
                {
                    regs.insert(dst, val_expr);
                    return Ok(());
                }
            }
        }
        if (sym == "taut_cstruct_alloc" && cargs.len() == 1)
            || (sym == "taut_cstruct_alloc_aligned" && cargs.len() == 2)
        {
            let base = format!("@cstruct_{}", mem.next_ptr_id.unsigned_abs());
            let hid = mem.alloc_handle((base, 0));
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
            let base = format!("@heaprec_{}", mem.next_ptr_id.unsigned_abs());
            let hid = mem.alloc_handle((base.clone(), 0));
            mem.slots.insert(LlvmMemState::slot_key(&base, 0), BvExpr::Const(1));
            mem.slots.insert(LlvmMemState::slot_key(&base, 1), BvExpr::Const(0));
            mem.slots.insert(LlvmMemState::slot_key(&base, 2), BvExpr::Const(0));
            mem.slots.insert(LlvmMemState::slot_key(&base, 3), BvExpr::Const(0));
            mem.slots.insert(LlvmMemState::slot_key(&base, 4), BvExpr::Const(0));
            regs.insert(dst, BvExpr::Const(hid));
            return Ok(());
        }
        if sym == "__tn_record_get" && cargs.len() == 2 {
            if let (BvExpr::Const(hid), BvExpr::Const(fidx)) = (&cargs[0], &cargs[1]) {
                if let Some((base, off)) = mem.ptr_handles.get(hid).cloned() {
                    if let Some(v) = mem.slots.get(&LlvmMemState::slot_key(&base, off + 5 + *fidx)).cloned() {
                        regs.insert(dst, v);
                        return Ok(());
                    }
                }
            }
        }
        if sym == "__tn_record_set" && cargs.len() == 3 {
            if let (BvExpr::Const(hid), BvExpr::Const(fidx)) = (&cargs[0], &cargs[1]) {
                if let Some((base, off)) = mem.ptr_handles.get(hid).cloned() {
                    mem.slots.insert(LlvmMemState::slot_key(&base, off + 5 + *fidx), cargs[2].clone());
                    regs.insert(dst, BvExpr::Const(0));
                    return Ok(());
                }
            }
        }
        if let Some(iv) = try_eval_llvm_intrinsic(&sym, &cargs) {
            if cargs.iter().any(|a| mem.expr_mentions_unnamed_addr(a)) {
                return Err(format!(
                    "{}address-dependent intrinsic `@{}` on `unnamed_addr` global is unspecified in LLVM (fail closed)",
                    TV_HARD_FAIL_PREFIX, sym
                ));
            }
            regs.insert(dst, iv);
            return Ok(());
        }
        if call_depth < MAX_TV_CALL_DEPTH {
            if let Some(callee_fn) = llvm_fns.get(&sym) {
                if callee_fn.params.len() == cargs.len() {
                    let mut cregs = BTreeMap::new();
                    for (p, av) in callee_fn.params.iter().zip(cargs.into_iter()) {
                        cregs.insert(p.clone(), av);
                    }
                    let mut cmem = mem.clone();
                    cmem.ptr_map.clear();
                    let (res, callee_trap, cmem_out) = eval_llvm_block_with_assumes(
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
                        regs.insert(dst, res.simplify());
                    }
                    return Ok(());
                }
            }
        }
        return Err(format!("unsupported LLVM call `@{}` in TV subset", sym));
    }
    if rhs.starts_with("load atomic ") && rhs.contains("@taut_preempt_flag") {
        // Cooperative scheduler safepoint poll has no pure scalar effect on function return value.
        regs.insert(dst, BvExpr::Const(0));
        return Ok(());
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
        let mut found_val = None;
        for seg in rest.split('[') {
            if let Some(inner) = seg.split(']').next() {
                if let Some((val_part, lbl_part)) = inner.split_once(',') {
                    if lbl_part.trim().strip_prefix('%') == Some(pred) {
                        let vt = val_part.trim();
                        if is_agg_phi {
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
                                found_val = mem.agg_handles.get(vt).cloned();
                            }
                        } else {
                            found_val = Some(parse_llvm_operand(vt, regs)?);
                        }
                        break;
                    }
                }
            }
        }
        let v = found_val
            .ok_or_else(|| format!("phi `{}` missing incoming pred `%{}`", line, pred))?;
        if is_agg_phi {
            mem.agg_handles.insert(dst.clone(), v);
            regs.remove(&dst);
        } else {
            regs.insert(dst, v);
        }
        return Ok(());
    }
    if let Some(rest) = rhs.strip_prefix("load ") {
        if eval_llvm_agg_load(rest, line, &dst, regs, mem)? {
            return Ok(());
        }
        // `load i64, ptr %slot`
        let parts: Vec<&str> = rest.split(',').map(|s| s.trim()).collect();
        if parts.len() >= 2 {
            let ptr_tok = parts[1]
                .split_whitespace()
                .nth(1)
                .ok_or_else(|| format!("malformed load ptr: `{}`", line))?;
            let v = mem
                .load_ptr(ptr_tok)
                .ok_or_else(|| format!("load from unknown slot `{}`", ptr_tok))?;
            regs.insert(dst, v);
            return Ok(());
        }
    }
    if let Some(rest) = rhs.strip_prefix("freeze ") {
        let toks: Vec<&str> = rest.split_whitespace().collect();
        if toks.len() >= 2 {
            let v = parse_llvm_operand(toks.last().copied().unwrap_or(""), regs)?;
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
            check_unnamed_addr_cast(&v, mem)?;
            let src_bits: u8 = parse_llvm_int_bits(toks[ti]).unwrap_or(64);
            let dst_bits: u8 = parse_llvm_int_bits(toks[ti + 3]).unwrap_or(64);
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
            regs.insert(dst, res);
            return Ok(());
        }
    }
    if let Some(rest) = rhs.strip_prefix("sext ") {
        let toks: Vec<&str> = rest.split_whitespace().collect();
        if toks.len() >= 4 {
            let v = parse_llvm_operand(toks[1], regs)?;
            check_unnamed_addr_cast(&v, mem)?;
            let src_bits: u8 = parse_llvm_int_bits(toks[0]).unwrap_or(64);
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
            check_unnamed_addr_cast(&v, mem)?;
            let src_bits: u8 = parse_llvm_int_bits(toks[ti]).unwrap_or(64);
            let dst_bits: u8 = parse_llvm_int_bits(toks[ti + 3]).unwrap_or(64);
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
            let bits = parse_llvm_int_bits(toks[ti + 1]).unwrap_or(64);
            let raw_a = parse_llvm_operand(toks[ti + 2], regs)?;
            let raw_b = parse_llvm_operand(toks[ti + 3], regs)?;
            check_unnamed_addr_icmp(pred, &raw_a, &raw_b, mem)?;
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
            regs.insert(dst, BvExpr::Cmp(smt_pred, Box::new(a), Box::new(b)));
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
                let bits = parse_llvm_int_bits(toks[ti]).unwrap_or(64);
                let raw_a = parse_llvm_operand(toks[ti + 1], regs)?;
                let raw_b = parse_llvm_operand(toks[ti + 2], regs)?;
                check_unnamed_addr_binop(sop, &raw_a, &raw_b, mem)?;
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
    let (expr, trap, mem_out) = eval_llvm_block_with_assumes(
        llvm_fns,
        &f.blocks,
        &f.entry_lbl,
        None,
        regs,
        BTreeMap::new(),
        LlvmMemState::new_with_globals(
            std::sync::Arc::clone(&f.const_objs),
            std::sync::Arc::clone(&f.unnamed_addr_globals),
        ),
        &BTreeMap::new(),
        0,
        0,
        &mut sym_branches,
        BvExpr::Const(1),
        &mut emitted_assume_checks,
    )?;
    if mem_out.expr_mentions_unnamed_addr(&expr) {
        return Err(format!(
            "{}returning raw address of `unnamed_addr` global is unspecified in LLVM (fail closed)",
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

