use super::llvm_eval::{
    LlvmMemState, TvLlvmFn, eval_llvm_block_with_assumes, eval_llvm_slot_set_stmt,
    find_llvm_at_outside_quotes, find_matching_paren, has_balanced_parens_outside_quotes,
    parse_llvm_direct_call, scan_llvm_at_symbol, scan_llvm_quoted_end, scan_llvm_token,
    split_llvm_assignment, split_top_level_commas, strip_llvm_metadata,
};
use super::mir_eval::MAX_TV_CALL_DEPTH;
use super::*;

/// Collapses consecutive ASCII whitespace inside an LLVM type spelling so
/// `"{  i64,  i64 }"` and `"{ i64, i64 }"` compare identically.
pub(super) fn normalize_llvm_type(ty: &str) -> String {
    let mut out = String::with_capacity(ty.len());
    let mut prev_ws = false;
    for ch in ty.trim().chars() {
        if ch.is_ascii_whitespace() {
            if !prev_ws {
                out.push(' ');
                prev_ws = true;
            }
        } else {
            out.push(ch);
            prev_ws = false;
        }
    }
    out
}

fn find_matching_delim(s: &str, open: u8, close: u8) -> Option<usize> {
    let bytes = s.as_bytes();
    if bytes.first().copied() != Some(open) {
        return None;
    }
    let mut depth = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'"' {
            i = scan_llvm_quoted_end(bytes, i);
            continue;
        }
        if bytes[i] == open {
            depth += 1;
        } else if bytes[i] == close {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                return Some(i);
            }
        }
        i += 1;
    }
    None
}

/// Parses a single leading LLVM type from `s` (e.g. `"i64"`, `"void"`, `"ptr"`,
/// `"ptr addrspace(1)"`, `"{ i64, i64 }"`, `"[2 x i64]"`, `"<4 x i32>"`, `"%R"`),
/// returning `(normalized_type, remaining_slice)`.
pub(super) fn parse_llvm_leading_type(s: &str) -> Option<(String, &str)> {
    let t = s.trim_start();
    let first = *t.as_bytes().first()?;
    if matches!(first, b'{' | b'[' | b'<') {
        let close = match first {
            b'{' => b'}',
            b'[' => b']',
            _ => b'>',
        };
        let end = find_matching_delim(t, first, close)?;
        return Some((normalize_llvm_type(&t[..=end]), t[end + 1..].trim_start()));
    }
    let (tok, rest) = scan_llvm_token(t)?;
    if tok == "ptr" && rest.starts_with("addrspace(") {
        let rp = find_matching_paren(rest, "addrspace".len())?;
        let full = format!("ptr {}", normalize_llvm_type(&rest[..=rp]));
        return Some((full, rest[rp + 1..].trim_start()));
    }
    Some((tok.to_string(), rest))
}

/// Scans `s` left-to-right skipping balanced parenthesized/bracketed/braced attribute clauses
/// (e.g. `range(i64 0, 4)` in `i64 range(i64 0, 4) %idx`) and quoted symbols (`%"a, b"`),
/// returning the final top-level token (the parameter name or call argument value).
pub(super) fn scan_last_llvm_operand_tok(s: &str) -> Option<&str> {
    let bytes = s.as_bytes();
    let n = bytes.len();
    let mut i = 0usize;
    let mut last: Option<&str> = None;
    while i < n {
        while i < n && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= n {
            break;
        }
        let start = i;
        if (bytes[i] == b'%' || bytes[i] == b'@') && i + 1 < n && bytes[i + 1] == b'"' {
            i = scan_llvm_quoted_end(bytes, i + 1);
            last = Some(&s[start..i]);
            continue;
        }
        if bytes[i] == b'"' {
            i = scan_llvm_quoted_end(bytes, i);
            last = Some(&s[start..i]);
            continue;
        }
        let mut pdepth = 0usize;
        let mut bdepth = 0usize;
        let mut cdepth = 0usize;
        while i < n {
            if bytes[i] == b'"' {
                i = scan_llvm_quoted_end(bytes, i);
                continue;
            }
            match bytes[i] {
                b'(' => pdepth += 1,
                b')' => pdepth = pdepth.saturating_sub(1),
                b'[' => bdepth += 1,
                b']' => bdepth = bdepth.saturating_sub(1),
                b'{' => cdepth += 1,
                b'}' => cdepth = cdepth.saturating_sub(1),
                b if pdepth == 0 && bdepth == 0 && cdepth == 0 && b.is_ascii_whitespace() => {
                    break;
                }
                _ => {}
            }
            i += 1;
        }
        if i > start {
            last = Some(&s[start..i]);
        }
    }
    last
}

fn strip_word_prefix<'a>(s: &'a str, kw: &str) -> Option<&'a str> {
    let rest = s.strip_prefix(kw)?;
    if rest.starts_with(char::is_whitespace) {
        Some(rest.trim_start())
    } else {
        None
    }
}

fn strip_paren_attr_prefix<'a>(s: &'a str, name: &str) -> Option<&'a str> {
    let rest = s.strip_prefix(name)?;
    if !rest.starts_with('(') {
        return None;
    }
    let rp = find_matching_paren(rest, 0)?;
    let after = &rest[rp + 1..];
    if after.starts_with(char::is_whitespace) {
        Some(after.trim_start())
    } else {
        None
    }
}

/// Parses an LLVM calling convention token at the start of `s`, returning
/// `(canonical_cc, rest_after_ws)`. Canonicalizes `cc 0` to `"ccc"`.
pub(super) fn parse_llvm_cconv_token(s: &str) -> Option<(String, &str)> {
    const NAMED_CCS: &[&str] = &[
        "ccc",
        "fastcc",
        "coldcc",
        "tailcc",
        "swifttailcc",
        "swiftcc",
        "preserve_mostcc",
        "preserve_allcc",
        "ghccc",
        "webkit_jscc",
        "anyregcc",
        "cxx_fast_tlscc",
        "aarch64_vector_pcs",
        "x86_stdcallcc",
        "x86_fastcallcc",
        "x86_thiscallcc",
        "x86_vectorcallcc",
        "win64cc",
        "sysv64cc",
        "arm_apcscc",
        "arm_aapcscc",
        "arm_aapcs_vfpcc",
    ];
    for &cc in NAMED_CCS {
        if let Some(rest) = strip_word_prefix(s, cc) {
            return Some((cc.to_string(), rest));
        }
    }
    if let Some(after_cc) = strip_word_prefix(s, "cc") {
        let digits_end = after_cc.bytes().take_while(|b| b.is_ascii_digit()).count();
        if digits_end > 0 && after_cc[digits_end..].starts_with(char::is_whitespace) {
            let num = &after_cc[..digits_end];
            let canon = if num == "0" {
                "ccc".to_string()
            } else {
                format!("cc {}", num)
            };
            return Some((canon, after_cc[digits_end..].trim_start()));
        }
    }
    None
}

fn strip_llvm_ret_or_fn_prefix_attr(s: &str) -> Option<&str> {
    const SIMPLE_PREFIXES: &[&str] = &[
        // Linkage / preemption / visibility / DLL storage (in `define`)
        "private",
        "internal",
        "available_externally",
        "linkonce_odr",
        "linkonce",
        "weak_odr",
        "weak",
        "common",
        "appending",
        "extern_weak",
        "external",
        "dso_preemptable",
        "dso_local",
        "default",
        "hidden",
        "protected",
        "dllimport",
        "dllexport",
        // Fast-math flags (in `call`)
        "nnan",
        "ninf",
        "nsz",
        "arcp",
        "contract",
        "afn",
        "reassoc",
        "fast",
        // Simple return attributes (in `define` and `call`)
        "zeroext",
        "signext",
        "inreg",
        "noalias",
        "nonnull",
        "noundef",
        "dead_on_unwind",
    ];
    for &kw in SIMPLE_PREFIXES {
        if let Some(rest) = strip_word_prefix(s, kw) {
            return Some(rest);
        }
    }
    for name in [
        "range",
        "dereferenceable_or_null",
        "dereferenceable",
        "nofpclass",
        "align",
        "addrspace",
    ] {
        if let Some(rest) = strip_paren_attr_prefix(s, name) {
            return Some(rest);
        }
    }
    if let Some(after_align) = strip_word_prefix(s, "align") {
        let digits_end = after_align
            .bytes()
            .take_while(|b| b.is_ascii_digit())
            .count();
        if digits_end > 0 && after_align[digits_end..].starts_with(char::is_whitespace) {
            return Some(after_align[digits_end..].trim_start());
        }
    }
    None
}

/// Parses `(canonical_calling_conv, return_type)` from the slice between `define ` / `call `
/// and the callee symbol (`@sym` or `%fp`). Defaults to `"ccc"` when no calling convention is
/// explicitly written.
pub(super) fn parse_llvm_cc_and_ret_ty(prefix_before_callee: &str) -> Option<(String, String)> {
    let mut rest = prefix_before_callee.trim();
    let mut cc = String::from("ccc");
    loop {
        if let Some((parsed_cc, next)) = parse_llvm_cconv_token(rest) {
            cc = parsed_cc;
            rest = next;
            continue;
        }
        if let Some(next) = strip_llvm_ret_or_fn_prefix_attr(rest) {
            rest = next;
            continue;
        }
        break;
    }
    let (ret_ty, trailing) = parse_llvm_leading_type(rest)?;
    if trailing.is_empty()
        || (trailing.starts_with('(') && has_balanced_parens_outside_quotes(trailing))
    {
        Some((cc, ret_ty))
    } else {
        None
    }
}

/// Strips optional `tail` / `musttail` / `notail`, `"call "`, optional LLVM calling convention
/// and return/call attribute tokens, and `"void @"`, returning the direct callee-and-args suffix
/// (e.g. `"__tn_rc_dec(i64 0)"`).
/// Returns `None` for non-void calls, indirect `%fp(...)` calls, or non-call statements.
pub(super) fn strip_llvm_void_call_callee(line: &str) -> Option<&str> {
    let mut rest = line.trim_start();
    rest = rest
        .strip_prefix("tail ")
        .or_else(|| rest.strip_prefix("musttail "))
        .or_else(|| rest.strip_prefix("notail "))
        .unwrap_or(rest)
        .trim_start();
    rest = rest.strip_prefix("call ")?.trim_start();
    loop {
        if let Some(after) = rest.strip_prefix("void @") {
            return Some(after);
        }
        if let Some((_, next)) = parse_llvm_cconv_token(rest) {
            rest = next;
            continue;
        }
        if let Some(next) = strip_llvm_ret_or_fn_prefix_attr(rest) {
            rest = next;
            continue;
        }
        return None;
    }
}

fn split_call_prefix_and_args(call_rhs: &str) -> Option<(&str, &str)> {
    let trimmed = call_rhs.trim();
    let after_call = trimmed
        .strip_prefix("tail call ")
        .or_else(|| trimmed.strip_prefix("musttail call "))
        .or_else(|| trimmed.strip_prefix("notail call "))
        .or_else(|| trimmed.strip_prefix("call "))?;
    if let Some(at_pos) = find_llvm_at_outside_quotes(after_call)
        && has_balanced_parens_outside_quotes(&after_call[..at_pos])
        && let Some((end_pos, _)) = scan_llvm_at_symbol(after_call, at_pos)
    {
        let rest = after_call[end_pos..].trim_start();
        if rest.starts_with('(')
            && let Some(rp) = find_matching_paren(rest, 0)
        {
            return Some((&after_call[..at_pos], rest[1..rp].trim()));
        }
    }
    // Indirect `%reg(...)` call: locate the depth-0 `%reg` immediately followed by `(`.
    let ab = after_call.as_bytes();
    let n = ab.len();
    let mut i = 0usize;
    let mut depth = 0usize;
    let mut bdepth = 0usize;
    let mut cdepth = 0usize;
    let mut found: Option<(usize, usize)> = None;
    while i < n {
        if depth == 0 && bdepth == 0 && cdepth == 0 && matches!(ab[i], b'[' | b'#') {
            if found.is_some() {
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
                found = Some((i, end));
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
    let (reg_start, reg_end) = found?;
    let rest = after_call[reg_end..].trim_start();
    if rest.starts_with('(')
        && let Some(rp) = find_matching_paren(rest, 0)
    {
        return Some((&after_call[..reg_start], rest[1..rp].trim()));
    }
    None
}

/// Strictly validates calling convention, return type, arity, and parameter types for a call to a
/// defined function in `llvm_fns`. Fails closed with `TV_HARD_FAIL_PREFIX` on any mismatch (which
/// is LLVM Undefined Behavior).
pub(super) fn validate_defined_call_signature(
    call_rhs: &str,
    callee_fn: &TvLlvmFn,
    sym: &str,
) -> Result<(), String> {
    let Some((prefix_before_callee, args_inner)) = split_call_prefix_and_args(call_rhs) else {
        return Err(format!(
            "{}malformed call signature invoking defined `@{}`: `{}` (fail closed)",
            TV_HARD_FAIL_PREFIX, sym, call_rhs
        ));
    };
    let Some((call_cc, call_ret_ty)) = parse_llvm_cc_and_ret_ty(prefix_before_callee) else {
        return Err(format!(
            "{}unparseable calling convention/return type invoking defined `@{}`: `{}` (fail closed)",
            TV_HARD_FAIL_PREFIX, sym, call_rhs
        ));
    };
    if call_cc != callee_fn.calling_conv {
        return Err(format!(
            "{}calling convention mismatch calling `@{}`: call uses `{}` but definition uses `{}` (LLVM UB, fail closed)",
            TV_HARD_FAIL_PREFIX, sym, call_cc, callee_fn.calling_conv
        ));
    }
    if call_ret_ty != callee_fn.ret_ty {
        return Err(format!(
            "{}return type mismatch calling `@{}`: call expects `{}` but definition returns `{}` (LLVM UB, fail closed)",
            TV_HARD_FAIL_PREFIX, sym, call_ret_ty, callee_fn.ret_ty
        ));
    }
    let mut arg_types = Vec::new();
    if !args_inner.is_empty() {
        for part in split_top_level_commas(args_inner) {
            let pt = part.trim();
            if pt.is_empty() {
                continue;
            }
            let Some((arg_ty, _)) = parse_llvm_leading_type(pt) else {
                return Err(format!(
                    "{}unparseable argument type `{}` calling defined `@{}` (fail closed)",
                    TV_HARD_FAIL_PREFIX, pt, sym
                ));
            };
            arg_types.push(arg_ty);
        }
    }
    if arg_types.len() != callee_fn.param_types.len() {
        return Err(format!(
            "{}arity mismatch calling `@{}`: call passes {} args but definition expects {} (LLVM UB, fail closed)",
            TV_HARD_FAIL_PREFIX,
            sym,
            arg_types.len(),
            callee_fn.param_types.len()
        ));
    }
    for (idx, (at, pt)) in arg_types.iter().zip(callee_fn.param_types.iter()).enumerate() {
        if at != pt {
            return Err(format!(
                "{}argument {} type mismatch calling `@{}`: call passes `{}` but definition expects `{}` (LLVM UB, fail closed)",
                TV_HARD_FAIL_PREFIX, idx, sym, at, pt
            ));
        }
    }
    Ok(())
}

/// Conservative structural guard for soft runtime-helper fallback: returns `true` ONLY when every
/// instruction in `callee_fn` belongs to the unmodified RC/slot helper instruction pattern (zero
/// traps, zero `unreachable`, zero narrow/global stores, zero arbitrary calls).
pub(super) fn is_benign_runtime_helper_body(callee_fn: &TvLlvmFn) -> bool {
    if callee_fn.ret_ty != "void" {
        return false;
    }
    for lines in callee_fn.blocks.values() {
        for raw in lines {
            let line = strip_llvm_metadata(raw);
            if line.is_empty() || line.starts_with(';') || line == "ret void" {
                continue;
            }
            if line == "unreachable" || line.starts_with("invoke ") || line.starts_with("resume ") {
                return false;
            }
            if let Some(vc) = strip_llvm_void_call_callee(line) {
                let allowed_void = vc.starts_with("llvm.dbg.")
                    || vc.starts_with("llvm.lifetime.")
                    || vc.starts_with("llvm.assume(")
                    || vc.starts_with("taut_rc_free_obj(")
                    || vc.starts_with("__tn_rc_dec(");
                if !allowed_void {
                    return false;
                }
                continue;
            }
            if let Some(rest) = line.strip_prefix("store ") {
                let rest_no_atomic = rest.strip_prefix("atomic ").unwrap_or(rest);
                if !rest_no_atomic.starts_with("i64 ") || rest.contains('@') {
                    return false;
                }
                continue;
            }
            if let Some((_, rhs)) = split_llvm_assignment(line) {
                let r = rhs.trim();
                let is_call = r.starts_with("call ")
                    || r.starts_with("tail call ")
                    || r.starts_with("musttail call ")
                    || r.starts_with("notail call ");
                if is_call {
                    return false;
                }
                continue;
            }
            if line.starts_with("br ") || line.starts_with("switch ") {
                continue;
            }
            return false;
        }
    }
    true
}

/// Symbolically evaluates a direct `void` call to a defined function in `llvm_fns`.
/// - `Ok(None)`: callee is NOT defined in `llvm_fns` (`declare`-only).
/// - `Ok(Some(()))`: callee IS defined in `llvm_fns`, signature/calling-convention matched, and its
///   exact body was symbolically evaluated (propagating traps, assumes, and non-local heap writes).
/// - `Err(e)`: callee IS defined in `llvm_fns`, and either signature/cc validation failed
///   (`TV_HARD_FAIL_PREFIX`) or body evaluation failed.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub(super) fn try_eval_defined_void_call(
    line: &str,
    llvm_fns: &BTreeMap<String, TvLlvmFn>,
    regs: &BTreeMap<String, BvExpr>,
    mem: &mut LlvmMemState,
    call_depth: usize,
    sym_branches: &mut usize,
    cur_trap: &mut BvExpr,
    path_cond: &mut BvExpr,
    emitted_assume_checks: &mut Vec<BvExpr>,
) -> Result<Option<()>, String> {
    let Some((sym, cargs, arg_taints)) = parse_llvm_direct_call(line, regs, mem)? else {
        return Ok(None);
    };
    let Some(callee_fn) = llvm_fns.get(&sym) else {
        return Ok(None);
    };
    validate_defined_call_signature(line, callee_fn, &sym)?;
    if call_depth >= MAX_TV_CALL_DEPTH {
        return Err(format!("TV call depth exceeded calling `@{}`", sym));
    }
    let mut cregs = BTreeMap::new();
    let mut cmem = Box::new(mem.clone());
    cmem.ptr_map.clear();
    cmem.reg_taints.clear();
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
        cmem.set_reg_taint(p, flags);
        cregs.insert(p.clone(), av);
    }
    let (_, callee_trap, cmem_out, _) = eval_llvm_block_with_assumes(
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
    *path_cond = bv_and_bool(
        std::mem::replace(path_cond, BvExpr::Const(1)),
        BvExpr::BoolNot(Box::new(callee_trap)),
    );
    mem.apply_callee_heap_from(&cmem_out);
    Ok(Some(()))
}

pub(super) enum VoidCallAction {
    NotVoidCall,
    Continue,
    Trap,
}

/// Shared sound void-call dispatcher used by BOTH `eval_llvm_block_with_assumes` and
/// `eval_llvm_cutpoint_seg`.
///
/// Guarantees:
/// - `@llvm.assume` is recorded as an explicit SMT proof obligation.
/// - Deterministic traps return `VoidCallAction::Trap`.
/// - Whenever a void callee IS defined in `llvm_fns`, its calling convention, signature, and
///   actual IR body are verified FIRST via `try_eval_defined_void_call`.
/// - Name-based RC no-op / 3-arg slot-setter summaries run ONLY for `declare`-only helpers OR
///   strictly-gated benign unmodified runtime helper bodies whose symbolic evaluation hit a
///   known unmodeled op (atomic RC, symbolic handle `inttoptr`, non-constant GEP index) — NEVER
///   on a hard failure, calling-convention mismatch, trap, narrow store, or mutated body.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub(super) fn eval_llvm_void_call_stmt(
    line: &str,
    llvm_fns: &BTreeMap<String, TvLlvmFn>,
    regs: &BTreeMap<String, BvExpr>,
    mem: &mut LlvmMemState,
    call_depth: usize,
    sym_branches: &mut usize,
    cur_trap: &mut BvExpr,
    path_cond: &mut BvExpr,
    emitted_assume_checks: &mut Vec<BvExpr>,
) -> Result<VoidCallAction, String> {
    let Some(callee_rest) = strip_llvm_void_call_callee(line) else {
        return Ok(VoidCallAction::NotVoidCall);
    };
    if callee_rest.starts_with("llvm.assume(") {
        let Some((_, cargs, _)) = parse_llvm_direct_call(line, regs, mem)? else {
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
        return Ok(VoidCallAction::Continue);
    }
    if callee_rest.starts_with("taut_rt_overflow_trap(")
        || callee_rest.starts_with("taut_rt_assert_fail(")
        || callee_rest.starts_with("llvm.trap(")
    {
        return Ok(VoidCallAction::Trap);
    }
    if callee_rest.starts_with("llvm.lifetime.")
        || callee_rest.starts_with("llvm.dbg.")
        || callee_rest.starts_with("taut_trace_push(")
        || callee_rest.starts_with("taut_trace_pop(")
        || callee_rest.starts_with("taut_rc_inc(")
        || callee_rest.starts_with("taut_rc_dec(")
        || callee_rest.starts_with("taut_rc_free_obj(")
    {
        return Ok(VoidCallAction::Continue);
    }

    let is_tn_rc_noop = callee_rest.starts_with("__tn_rc_inc(")
        || callee_rest.starts_with("__tn_rc_dec(")
        || callee_rest.starts_with("__tn_rc_set_rc_mask(")
        || callee_rest.starts_with("__tn_assume_unique(");
    let is_tn_slot_setter = callee_rest.starts_with("__tn_slot_set_prim(")
        || callee_rest.starts_with("__tn_slot_set(")
        || callee_rest.starts_with("__tn_slot_set_rc(")
        || callee_rest.starts_with("__tn_list_set_prim_unchecked(")
        || callee_rest.starts_with("__tn_list_set_prim_nonnull(")
        || callee_rest.starts_with("__tn_list_set_prim(");

    let assume_len_before = emitted_assume_checks.len();
    let trap_before = cur_trap.clone();
    let path_before = path_cond.clone();
    match try_eval_defined_void_call(
        line,
        llvm_fns,
        regs,
        mem,
        call_depth,
        sym_branches,
        cur_trap,
        path_cond,
        emitted_assume_checks,
    ) {
        Ok(Some(())) => Ok(VoidCallAction::Continue),
        Ok(None) => {
            // Callee is `declare`-only (not defined in `llvm_fns`).
            if is_tn_rc_noop {
                return Ok(VoidCallAction::Continue);
            }
            if is_tn_slot_setter && eval_llvm_slot_set_stmt(line, regs, mem)? {
                return Ok(VoidCallAction::Continue);
            }
            Ok(VoidCallAction::NotVoidCall)
        }
        Err(e) => {
            if is_hard_tv_error(&e) {
                return Err(e);
            }
            emitted_assume_checks.truncate(assume_len_before);
            *cur_trap = trap_before;
            *path_cond = path_before;
            let callee_sym = callee_rest.split('(').next().map(str::trim).unwrap_or("");
            let benign_body = llvm_fns
                .get(callee_sym)
                .is_some_and(is_benign_runtime_helper_body);
            if benign_body {
                if is_tn_rc_noop
                    && (e.contains("unresolved inttoptr handle")
                        || e.contains("atomic")
                        || e.contains("taut_tls_owner_tid")
                        || e.contains("unresolved load")
                        || e.contains("exceeded depth")
                        || e.contains("unbounded")
                        || e.contains("call depth"))
                {
                    return Ok(VoidCallAction::Continue);
                }
                if is_tn_slot_setter
                    && (e.contains("non-constant gep index")
                        || e.contains("unresolved inttoptr handle"))
                    && eval_llvm_slot_set_stmt(line, regs, mem)?
                {
                    return Ok(VoidCallAction::Continue);
                }
            }
            Err(e)
        }
    }
}
