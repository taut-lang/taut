use super::llvm_eval::parse_all_llvm_fns;
use super::*;

// =================================================================================================
// 4C. Inter-Block CFG Perceus RC Balance & Use-After-Release Audit on Emitted LLVM IR
// =================================================================================================

fn extract_rc_arg_from_line(line: &str, needle: &str) -> Option<String> {
    let after = line.split(needle).nth(1)?;
    let inner = after.split(')').next()?.trim();
    let reg = inner.split_whitespace().last()?;
    if reg.starts_with('%') {
        Some(reg.to_string())
    } else {
        None
    }
}

fn extract_llvm_block_succs(lines: &[String]) -> Vec<String> {
    let mut succs = Vec::new();
    let mut idx = 0usize;
    while idx < lines.len() {
        let t = lines[idx].split(", !").next().unwrap_or(&lines[idx]).trim();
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
            let line = raw.trim();
            // 1. Check `rc_inc` / `rc_dec`
            if let Some(reg) = extract_rc_arg_from_line(line, "@__tn_rc_inc(")
                .or_else(|| extract_rc_arg_from_line(line, "@taut_rc_inc("))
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
                *st.min_retained.entry(reg).or_insert(0) += 1;
                continue;
            }
            if let Some(reg) = extract_rc_arg_from_line(line, "@__tn_rc_dec(")
                .or_else(|| extract_rc_arg_from_line(line, "@taut_rc_dec("))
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

            // 2. Check use-after-release in any other runtime/helper call before clearing redefined LHS.
            if record_violations && !st.may_released.is_empty() && line.contains("call ") {
                for rel_reg in &st.may_released {
                    let pat1 = format!("i64 {})", rel_reg);
                    let pat2 = format!("i64 {},", rel_reg);
                    if line.contains(&pat1) || line.contains(&pat2) {
                        out_viols.push(RcBalanceViolation {
                            fn_name: fname.to_string(),
                            block: lbl.to_string(),
                            reason: format!(
                                "use-after-release of `{}` (intra- or cross-block) after `@__tn_rc_dec` in `{}`",
                                rel_reg, line
                            ),
                        });
                    }
                }
            }

            // 2b. Track proven-scalar propagation through stack `store` / `load` slots.
            if let Some(rest) = line.strip_prefix("store i64 ") {
                let mut parts = rest.split(',');
                let val_tok = parts.next().unwrap_or("").trim();
                let ptr_part = parts.next().unwrap_or("").trim();
                if let Some(slot) = ptr_part.strip_prefix("ptr ").map(|s| s.trim()) {
                    if st.known_scalar.contains(val_tok) {
                        st.scalar_slots.insert(slot.to_string());
                    } else {
                        st.scalar_slots.remove(slot);
                    }
                }
            }

            // 3. SSA redefinition `%dst = ...` creates a fresh value (e.g. inside a loop body).
            if let Some((lhs, rhs)) = line.split_once(" = ") {
                let dst = lhs.trim();
                if dst.starts_with('%') {
                    let r = rhs.trim();
                    let loaded_from_scalar_slot = r
                        .strip_prefix("load i64, ptr ")
                        .and_then(|s| s.split(',').next())
                        .map(|s| s.trim())
                        .is_some_and(|slot| st.scalar_slots.contains(slot));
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
                        st.known_scalar.insert(dst.to_string());
                    } else {
                        st.known_scalar.remove(dst);
                    }
                    st.may_released.remove(dst);
                    st.min_retained.remove(dst);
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
}

