use super::llvm_eval::{
    canon_llvm_local_sym, find_llvm_at_outside_quotes, find_matching_paren, parse_all_llvm_fns,
    scan_llvm_at_symbol, scan_llvm_quoted_end, scan_llvm_token, split_llvm_assignment,
    split_top_level_commas, strip_llvm_metadata,
};
use super::*;

// =================================================================================================
// 4C. Inter-Block CFG Perceus RC Balance & Use-After-Release Audit on Emitted LLVM IR
// =================================================================================================

fn strip_llvm_call_prefix(rhs: &str) -> Option<&str> {
    let t = rhs.trim();
    t.strip_prefix("tail call ")
        .or_else(|| t.strip_prefix("musttail call "))
        .or_else(|| t.strip_prefix("notail call "))
        .or_else(|| t.strip_prefix("call "))
}

fn extract_rc_arg_from_line(line: &str, expected_sym: &str) -> Option<String> {
    let clean = strip_llvm_metadata(line);
    let rhs = split_llvm_assignment(clean)
        .map(|(_, r)| r)
        .unwrap_or(clean);
    let after_call = strip_llvm_call_prefix(rhs)?;
    let at_pos = find_llvm_at_outside_quotes(after_call)?;
    // Ensure `@sym` is in direct callee position, NOT inside a prior argument list `call void %fp(ptr @__tn_rc_inc)`.
    let mut pdepth = 0isize;
    for b in after_call[..at_pos].bytes() {
        if b == b'(' {
            pdepth += 1;
        } else if b == b')' {
            pdepth -= 1;
        }
    }
    if pdepth != 0 {
        return None;
    }
    let (end_pos, sym) = scan_llvm_at_symbol(after_call, at_pos)?;
    if sym != expected_sym {
        return None;
    }
    let rest = after_call[end_pos..].trim_start();
    if !rest.starts_with('(') {
        return None;
    }
    let rp = find_matching_paren(rest, 0)?;
    let arg_str = rest[1..rp].trim();
    let first_arg = split_top_level_commas(arg_str).into_iter().next()?;
    let mut rem = first_arg.trim();
    let mut last_tok = None;
    while let Some((tok, next)) = scan_llvm_token(rem) {
        last_tok = Some(tok);
        rem = next;
    }
    let reg = last_tok?;
    if reg.starts_with('%') {
        Some(canon_llvm_local_sym(reg))
    } else {
        None
    }
}

/// Locates the `(` opening a call instruction's argument list AFTER any composite/array/struct
/// return type (`[2 x i64]`, `{ [2 x i64], i64 }`, `%R`), explicit function-pointer signature
/// `(ty, ...)`, and quoted callee identifier (`@"consume(value)"` or `%"fp(1)"`). Returns the LAST
/// depth-zero callee-attached `(` before trailing attributes (`#0`) or operand bundles (`[...]`).
fn find_llvm_call_arg_list_open(after_call: &str) -> Option<usize> {
    let bytes = after_call.as_bytes();
    let n = bytes.len();
    let mut i = 0usize;
    let mut depth = 0usize;
    let mut bracket_depth = 0usize;
    let mut brace_depth = 0usize;
    let mut last_arg_open: Option<usize> = None;
    while i < n {
        if depth == 0
            && bracket_depth == 0
            && brace_depth == 0
            && last_arg_open.is_some()
            && matches!(bytes[i], b'[' | b'#')
        {
            break;
        }
        if depth == 0 && bracket_depth == 0 && brace_depth == 0 && bytes[i] == b'@' {
            if let Some((end, _)) = scan_llvm_at_symbol(after_call, i) {
                let mut next_idx = end;
                while next_idx < n && bytes[next_idx].is_ascii_whitespace() {
                    next_idx += 1;
                }
                if next_idx < n && bytes[next_idx] == b'(' {
                    last_arg_open = Some(next_idx);
                    if let Some(rp) = find_matching_paren(after_call, next_idx) {
                        i = rp + 1;
                        continue;
                    }
                    return last_arg_open;
                }
                i = end;
                continue;
            }
        } else if depth == 0 && bracket_depth == 0 && brace_depth == 0 && bytes[i] == b'%' {
            let end = if i + 1 < n && bytes[i + 1] == b'"' {
                scan_llvm_quoted_end(bytes, i + 1)
            } else {
                let mut j = i + 1;
                while j < n
                    && (bytes[j].is_ascii_alphanumeric()
                        || matches!(bytes[j], b'_' | b'.' | b'-' | b'$'))
                {
                    j += 1;
                }
                j
            };
            let mut next_idx = end;
            while next_idx < n && bytes[next_idx].is_ascii_whitespace() {
                next_idx += 1;
            }
            if next_idx < n && bytes[next_idx] == b'(' {
                // Note: `%R (i64) @"consume(value)"(i64 %h)` has `%R` as an identified struct
                // return type followed by explicit signature `(i64)` and the real callee! Record
                // as candidate and advance past matching `)` so the subsequent callee wins!
                last_arg_open = Some(next_idx);
                if let Some(rp) = find_matching_paren(after_call, next_idx) {
                    i = rp + 1;
                    continue;
                }
                return last_arg_open;
            }
            i = end.max(i + 1);
            continue;
        }
        if bytes[i] == b'"' {
            i = scan_llvm_quoted_end(bytes, i);
            continue;
        }
        match bytes[i] {
            b'(' => depth += 1,
            b')' => depth = depth.saturating_sub(1),
            b'[' => bracket_depth += 1,
            b']' => bracket_depth = bracket_depth.saturating_sub(1),
            b'{' => brace_depth += 1,
            b'}' => brace_depth = brace_depth.saturating_sub(1),
            _ => {}
        }
        i += 1;
    }
    last_arg_open
}

fn extract_call_arg_local_regs(rhs: &str) -> Vec<String> {
    let Some(after_call) = strip_llvm_call_prefix(rhs) else {
        return Vec::new();
    };
    let Some(lp) = find_llvm_call_arg_list_open(after_call) else {
        return Vec::new();
    };
    let Some(rp) = find_matching_paren(after_call, lp) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for part in split_top_level_commas(&after_call[lp + 1..rp]) {
        let mut rem = part.trim();
        let mut last_tok = None;
        while let Some((tok, next)) = scan_llvm_token(rem) {
            last_tok = Some(tok);
            rem = next;
        }
        if let Some(tok) = last_tok
            && tok.starts_with('%')
        {
            out.push(canon_llvm_local_sym(tok));
        }
    }
    out
}

fn extract_llvm_block_succs(lines: &[String]) -> Vec<String> {
    let mut succs = Vec::new();
    let mut idx = 0usize;
    while idx < lines.len() {
        let t = strip_llvm_metadata(&lines[idx]);
        idx += 1;
        if let Some(rest) = t.strip_prefix("br label %") {
            let lbl = rest.split(|c: char| c.is_whitespace() || c == ',').next().unwrap_or("");
            if !lbl.is_empty() {
                succs.push(lbl.to_string());
            }
        } else if let Some(rest) = t.strip_prefix("br i1 ") {
            for seg in rest.split(',').skip(1) {
                if let Some(lbl) = seg.trim().strip_prefix("label %") {
                    let clean = lbl.split(|c: char| c.is_whitespace() || c == ',').next().unwrap_or("");
                    if !clean.is_empty() {
                        succs.push(clean.to_string());
                    }
                }
            }
        } else if let Some(rest) = t.strip_prefix("switch ") {
            let mut full = rest.to_string();
            while !full.contains(']') && idx < lines.len() {
                full.push(' ');
                full.push_str(lines[idx].trim());
                idx += 1;
            }
            for seg in full.split("label %").skip(1) {
                let clean = seg.split(|c: char| c.is_whitespace() || matches!(c, ',' | ']' | '[')).next().unwrap_or("");
                if !clean.is_empty() && !succs.iter().any(|s| s == clean) {
                    succs.push(clean.to_string());
                }
            }
        }
    }
    succs
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
struct RcCfgState {
    /// SSA handles that MAY have been released (`rc_dec`) along some CFG path reaching this point
    /// without a subsequent re-definition (`%v = ...`) or intervening `rc_inc` credit.
    may_released: std::collections::BTreeSet<String>,
    /// Minimum guaranteed extra `rc_inc` retention balance across all paths reaching this point.
    min_retained: BTreeMap<String, usize>,
    /// SSA values statically proven to be non-RC scalar results (`sext`/`zext` from narrow int/bool,
    /// `bitcast double`, `fptosi`, etc.) — passing these to `rc_dec`/`rc_inc` is a fatal ownership bug
    /// (e.g. `extern "C" fn open(...) Int32` colliding with `std.os.fs.open`).
    known_scalar: std::collections::BTreeSet<String>,
    /// Stack `alloca` slots whose current stored value is statically proven to be a non-RC scalar.
    scalar_slots: std::collections::BTreeSet<String>,
}

/// Audits emitted LLVM IR across the FULL inter-block CFG for Perceus reference-count safety:
///   1. No intra-block OR cross-block double-release `@__tn_rc_dec(i64 %v)` / `@taut_rc_dec(i64 %v)`
///      without an intervening `rc_inc` or SSA redefinition.
///   2. No intra-block OR cross-block use-after-release: an SSA handle released along a predecessor
///      path must not subsequently be passed to a runtime dereference call or re-retained without
///      redefinition.
pub fn audit_llvm_ir_rc_balance(llvm_ir: &str) -> RcBalanceReport {
    use std::collections::{BTreeSet, VecDeque};

    let llvm_fns = parse_all_llvm_fns(llvm_ir);
    let mut violations = Vec::new();
    let functions_audited = llvm_fns.len();
    let mut rc_ops_checked = 0usize;

    let step_block = |fname: &str,
                      lbl: &str,
                      lines: &[String],
                      mut st: RcCfgState,
                      record_violations: bool,
                      rc_ops: &mut usize,
                      out_viols: &mut Vec<RcBalanceViolation>|
     -> RcCfgState {
        for raw in lines {
            let line = strip_llvm_metadata(raw);
            // 1. Check `rc_inc` / `rc_dec` (quote-aware; NEVER spoofed by quoted LHS names!)
            if let Some(reg) = extract_rc_arg_from_line(line, "__tn_rc_inc")
                .or_else(|| extract_rc_arg_from_line(line, "taut_rc_inc"))
            {
                if record_violations {
                    *rc_ops += 1;
                    if st.known_scalar.contains(&reg) {
                        out_viols.push(RcBalanceViolation {
                            fn_name: fname.to_string(),
                            block: lbl.to_string(),
                            reason: format!(
                                "type-unsound Perceus retain: `@__tn_rc_inc(i64 {})` called on proven non-RC scalar value",
                                reg
                            ),
                        });
                    }
                    if st.may_released.contains(&reg) {
                        out_viols.push(RcBalanceViolation {
                            fn_name: fname.to_string(),
                            block: lbl.to_string(),
                            reason: format!(
                                "use-after-release: `@__tn_rc_inc(i64 {})` after prior `rc_dec`",
                                reg
                            ),
                        });
                    }
                }
                st.may_released.remove(&reg);
                *st.min_retained.entry(reg.clone()).or_insert(0) += 1;
                if let Some((lhs, _)) = split_llvm_assignment(line) {
                    let dst = canon_llvm_local_sym(lhs);
                    if dst != reg {
                        st.known_scalar.remove(&dst);
                        st.may_released.remove(&dst);
                        st.min_retained.remove(&dst);
                    }
                }
                continue;
            }
            if let Some(reg) = extract_rc_arg_from_line(line, "__tn_rc_dec")
                .or_else(|| extract_rc_arg_from_line(line, "taut_rc_dec"))
            {
                if record_violations {
                    *rc_ops += 1;
                    if st.known_scalar.contains(&reg) {
                        out_viols.push(RcBalanceViolation {
                            fn_name: fname.to_string(),
                            block: lbl.to_string(),
                            reason: format!(
                                "type-unsound Perceus release: `@__tn_rc_dec(i64 {})` called on proven non-RC scalar value (possible extern/fn name collision)",
                                reg
                            ),
                        });
                    }
                }
                if let Some(cnt) = st.min_retained.get_mut(&reg) {
                    if *cnt > 0 {
                        *cnt -= 1;
                        if *cnt == 0 {
                            st.min_retained.remove(&reg);
                        }
                        continue;
                    }
                }
                if !st.may_released.insert(reg.clone()) && record_violations {
                    out_viols.push(RcBalanceViolation {
                        fn_name: fname.to_string(),
                        block: lbl.to_string(),
                        reason: format!(
                            "double Perceus release `@__tn_rc_dec(i64 {})` (intra- or cross-block) without intervening `rc_inc`",
                            reg
                        ),
                    });
                }
                continue;
            }

            let rhs_only = split_llvm_assignment(line)
                .map(|(_, r)| r)
                .unwrap_or(line);

            // 2. Check use-after-release in any other runtime/helper call before clearing redefined LHS.
            if record_violations && !st.may_released.is_empty() && strip_llvm_call_prefix(rhs_only).is_some() {
                for arg_reg in extract_call_arg_local_regs(rhs_only) {
                    if st.may_released.contains(&arg_reg) {
                        out_viols.push(RcBalanceViolation {
                            fn_name: fname.to_string(),
                            block: lbl.to_string(),
                            reason: format!(
                                "use-after-release of `{}` (intra- or cross-block) after `@__tn_rc_dec` in `{}`",
                                arg_reg, line
                            ),
                        });
                    }
                }
            }

            // 2b. Track proven-scalar propagation through stack `store` / `load` slots.
            if let Some(rest) = line.strip_prefix("store i64 ") {
                let parts = split_top_level_commas(rest);
                if parts.len() >= 2
                    && let Some((val_tok, _)) = scan_llvm_token(parts[0])
                    && let Some(ptr_rest) = parts[1].trim().strip_prefix("ptr ")
                    && let Some((slot_tok, _)) = scan_llvm_token(ptr_rest)
                {
                    let val_canon = canon_llvm_local_sym(val_tok);
                    let slot_canon = canon_llvm_local_sym(slot_tok);
                    if st.known_scalar.contains(&val_canon) {
                        st.scalar_slots.insert(slot_canon);
                    } else {
                        st.scalar_slots.remove(&slot_canon);
                    }
                }
            }

            // 3. SSA redefinition `%dst = ...` creates a fresh value (e.g. inside a loop body).
            if let Some((lhs, rhs)) = split_llvm_assignment(line) {
                let dst = canon_llvm_local_sym(lhs);
                if dst.starts_with('%') {
                    let r = rhs.trim();
                    let loaded_from_scalar_slot = r
                        .strip_prefix("load i64, ptr ")
                        .and_then(|s| scan_llvm_token(s).map(|(tok, _)| canon_llvm_local_sym(tok)))
                        .is_some_and(|slot| st.scalar_slots.contains(&slot));
                    let is_proven_scalar = loaded_from_scalar_slot
                        || r.starts_with("sext i32 ")
                        || r.starts_with("sext i16 ")
                        || r.starts_with("sext i8 ")
                        || r.starts_with("zext i1 ")
                        || r.starts_with("zext i8 ")
                        || r.starts_with("zext i16 ")
                        || r.starts_with("zext i32 ")
                        || r.starts_with("bitcast double ")
                        || r.starts_with("fptosi ")
                        || r.starts_with("fptoui ");
                    if is_proven_scalar {
                        st.known_scalar.insert(dst.clone());
                    } else {
                        st.known_scalar.remove(&dst);
                    }
                    st.may_released.remove(&dst);
                    st.min_retained.remove(&dst);
                }
            }
        }
        st
    };

    for (sym, lfn) in &llvm_fns {
        let fname = sym.strip_prefix("taut_fn_").unwrap_or(sym);
        if lfn.blocks.is_empty() {
            continue;
        }
        let mut succs_map: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for (lbl, lines) in &lfn.blocks {
            succs_map.insert(lbl.clone(), extract_llvm_block_succs(lines));
        }

        // Monotonic forward CFG dataflow worklist until fixed point.
        let mut in_states: BTreeMap<String, RcCfgState> = BTreeMap::new();
        let mut visited: BTreeSet<String> = BTreeSet::new();
        let mut worklist: VecDeque<String> = VecDeque::new();
        in_states.insert(lfn.entry_lbl.clone(), RcCfgState::default());
        visited.insert(lfn.entry_lbl.clone());
        worklist.push_back(lfn.entry_lbl.clone());

        let mut dummy_ops = 0usize;
        let mut dummy_viols = Vec::new();
        let mut iters = 0usize;
        let max_iters = (lfn.blocks.len().saturating_mul(12)).max(64);
        while let Some(lbl) = worklist.pop_front() {
            iters += 1;
            if iters > max_iters {
                break;
            }
            let Some(lines) = lfn.blocks.get(&lbl) else {
                continue;
            };
            let st_in = in_states.get(&lbl).cloned().unwrap_or_default();
            let st_out = step_block(fname, &lbl, lines, st_in, false, &mut dummy_ops, &mut dummy_viols);
            if let Some(succs) = succs_map.get(&lbl) {
                for succ in succs {
                    if !lfn.blocks.contains_key(succ) {
                        continue;
                    }
                    if !visited.contains(succ) {
                        visited.insert(succ.clone());
                        in_states.insert(succ.clone(), st_out.clone());
                        worklist.push_back(succ.clone());
                    } else if let Some(cur_in) = in_states.get_mut(succ) {
                        let mut changed = false;
                        for r in &st_out.may_released {
                            if cur_in.may_released.insert(r.clone()) {
                                changed = true;
                            }
                        }
                        // Join `min_retained` conservatively via intersection/min across all incoming paths.
                        let keys: Vec<String> = cur_in.min_retained.keys().cloned().collect();
                        for k in keys {
                            let other_cnt = st_out.min_retained.get(&k).copied().unwrap_or(0);
                            if other_cnt == 0 {
                                cur_in.min_retained.remove(&k);
                                changed = true;
                            } else if let Some(c) = cur_in.min_retained.get_mut(&k) {
                                if other_cnt < *c {
                                    *c = other_cnt;
                                    changed = true;
                                }
                            }
                        }
                        let ks_before = cur_in.known_scalar.len();
                        cur_in.known_scalar.retain(|r| st_out.known_scalar.contains(r));
                        if cur_in.known_scalar.len() != ks_before {
                            changed = true;
                        }
                        let ss_before = cur_in.scalar_slots.len();
                        cur_in.scalar_slots.retain(|s| st_out.scalar_slots.contains(s));
                        if cur_in.scalar_slots.len() != ss_before {
                            changed = true;
                        }
                        if changed {
                            worklist.push_back(succ.clone());
                        }
                    }
                }
            }
        }

        // Single clean audit pass over all reachable blocks using converged `in_states`.
        let mut ordered_blocks: Vec<(&String, usize)> = lfn
            .block_order
            .iter()
            .filter(|(lbl, _)| visited.contains(*lbl))
            .map(|(lbl, &ord)| (lbl, ord))
            .collect();
        ordered_blocks.sort_by_key(|(_, ord)| *ord);
        for (lbl, _) in ordered_blocks {
            if let Some(lines) = lfn.blocks.get(lbl) {
                let st_in = in_states.get(lbl).cloned().unwrap_or_default();
                let _ = step_block(
                    fname,
                    lbl,
                    lines,
                    st_in,
                    true,
                    &mut rc_ops_checked,
                    &mut violations,
                );
            }
        }
    }

    RcBalanceReport {
        ok: violations.is_empty(),
        functions_audited,
        rc_ops_checked,
        violations,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rc_audit_rule3_rejects_scalar_from_extern_i32_passed_to_rc_dec() {
        let bad_ir = r#"
declare i32 @open(ptr, i32)
declare void @__tn_rc_dec(i64)

define internal i64 @taut_fn_bad_fd_leak(i64 %p) {
entry:
  %fd_slot = alloca i64, align 8
  %raw = call i32 @open(ptr null, i32 0)
  %ext = sext i32 %raw to i64
  store i64 %ext, ptr %fd_slot, align 8
  %reloaded = load i64, ptr %fd_slot, align 8
  call void @__tn_rc_dec(i64 %reloaded)
  ret i64 %reloaded
}
"#;
        let rep = audit_llvm_ir_rc_balance(bad_ir);
        assert!(
            !rep.ok
                && rep
                    .violations
                    .iter()
                    .any(|v| v.reason.contains("proven non-RC scalar")),
            "expected proven non-RC scalar violation, got: {:?}",
            rep
        );

        let clean_ir = r#"
declare i32 @open(ptr, i32)

define internal i64 @taut_fn_clean_fd() {
entry:
  %raw = call i32 @open(ptr null, i32 0)
  %ext = sext i32 %raw to i64
  ret i64 %ext
}
"#;
        let ok_rep = audit_llvm_ir_rc_balance(clean_ir);
        assert!(ok_rep.ok, "expected clean scalar extern IR to pass, got: {:?}", ok_rep);
    }

    #[test]
    fn rc_audit_rejects_quoted_lhs_rc_inc_spoof_and_quoted_double_release() {
        // Codex R7 Part B #10: a quoted SSA destination containing `call void @__tn_rc_inc(i64 %h)`
        // MUST NEVER fabricate retain credit to hide a double release!
        let spoof_ir = r#"
declare void @__tn_rc_dec(i64)

define internal i64 @taut_fn_double_rel_spoof(i64 %h) {
entry:
  %"x = call void @__tn_rc_inc(i64 %h)" = add i64 0, 0
  call void @__tn_rc_dec(i64 %h)
  call void @__tn_rc_dec(i64 %"h")
  ret i64 0
}
"#;
        let rep = audit_llvm_ir_rc_balance(spoof_ir);
        assert!(
            !rep.ok
                && rep
                    .violations
                    .iter()
                    .any(|v| v.reason.contains("double Perceus release")),
            "R8 #10: quoted LHS `@__tn_rc_inc` spoof MUST NOT hide double release: {:?}",
            rep
        );

        // Codex R8 Part B1 #6: UAF call to a quoted callee containing `(` in its name
        // (`@"consume(value)"(i64 %h)`) or explicit fn-type signature MUST be caught!
        let uaf_quoted_callee_ir = r#"
declare void @__tn_rc_dec(i64)
declare void @"consume(value)"(i64)

define internal i64 @taut_fn_uaf_quoted_callee(i64 %h) {
entry:
  call void @__tn_rc_dec(i64 %h)
  call void (i64) @"consume(value)"(i64 %h)
  ret i64 0
}
"#;
        let rep_uaf = audit_llvm_ir_rc_balance(uaf_quoted_callee_ir);
        assert!(
            !rep_uaf.ok
                && rep_uaf
                    .violations
                    .iter()
                    .any(|v| v.reason.contains("use-after-release")),
            "R9 #9: UAF on quoted callee `@\"consume(value)\"(i64 %h)` MUST be caught: {:?}",
            rep_uaf
        );

        // Codex R9 Part B1 #5: identified struct return type `%R (i64) @"consume(value)"(i64 %h)`
        // MUST skip `%R (i64)` and inspect the actual call argument `(i64 %h)`!
        let uaf_named_ret_ir = r#"
%R = type { i64 }
declare void @__tn_rc_dec(i64)
declare %R @"consume(value)"(i64)

define internal i64 @taut_fn_uaf_named_ret(i64 %h) {
entry:
  call void @__tn_rc_dec(i64 %h)
  %r = call %R (i64) @"consume(value)"(i64 %h)
  ret i64 0
}
"#;
        let rep_uaf_nr = audit_llvm_ir_rc_balance(uaf_named_ret_ir);
        assert!(
            !rep_uaf_nr.ok
                && rep_uaf_nr
                    .violations
                    .iter()
                    .any(|v| v.reason.contains("use-after-release")),
            "R10 #8: UAF with identified struct return type `%R (i64) @\"consume(value)\"(i64 %h)` MUST be caught: {:?}",
            rep_uaf_nr
        );

        // Codex R10 Part B1 #1: array & struct-containing-array return types (`[2 x i64]`,
        // `{ [2 x i64], i64 }`, `[2 x %R]`) MUST NOT stop scanning at `[` before the callee!
        for (label, call_line) in [
            ("array_ret", "%r = call [2 x i64] (i64) @consume(i64 %h)"),
            (
                "struct_array_ret",
                "%r = call { [2 x i64], i64 } (i64) @consume(i64 %h)",
            ),
            (
                "array_named_ret",
                "%r = call [2 x %R] (i64) @consume(i64 %h)",
            ),
        ] {
            let uaf_arr_ir = format!(
                "%R = type {{ i64 }}\ndeclare void @__tn_rc_dec(i64)\ndeclare [2 x i64] @consume(i64)\n\ndefine internal i64 @taut_fn_uaf_{label}(i64 %h) {{\nentry:\n  call void @__tn_rc_dec(i64 %h)\n  {call_line}\n  ret i64 0\n}}\n"
            );
            let rep_arr = audit_llvm_ir_rc_balance(&uaf_arr_ir);
            assert!(
                !rep_arr.ok
                    && rep_arr
                        .violations
                        .iter()
                        .any(|v| v.reason.contains("use-after-release")),
                "R11 #1 ({}): `{}` UAF MUST be caught: {:?}",
                label,
                call_line,
                rep_arr
            );
        }
    }
}

