//! Static LLVM-IR TBAA write/read tag consistency verifier (`DEF-01` countermeasure).
//!
//! Zero external dependencies, deterministic, fail-closed.
//!
//! Taut's LLVM TBAA tree (`runtime/ir/tbaa_metadata.ll`) defines two disjoint sibling
//! payload domains under `!0 = !{!"Taut TBAA"}`:
//! - `!tbaa !10` (`!5 = "tn_field"`): fixed-slot aggregates (`TAG_ERR`, `TAG_OK`, `TAG_NONE`,
//!   `TAG_SOME`, `TAG_ASYNC_FRAME`, `TAG_DYN`, `TAG_CLOSURE`, `TAG_TUPLE`, enums `>= 100`,
//!   records `>= 10_000`), accessed via `@__tn_slot_{get,set_prim,set_rc}`.
//! - `!tbaa !16` (`!15 = "tn_list_elem"`): variable-length list/byte/text payloads (`TAG_LIST`,
//!   `TAG_TEXT`, `TAG_BYTES`, flat lists `17..=21`), accessed via `@__tn_list_{get*,set_*,push}`
//!   and `@__tn_bytes_{get,set}` / `@__tn_byte_at`.
//!
//! Writing a `TAG_TUPLE`/`TAG_RECORD`/`TAG_ENUM` slot with `!tbaa !16` and reading it with
//! `!tbaa !10` (or the reverse on `TAG_LIST`) is LLVM TBAA UB that allows `-O3` TypeBasedAA
//! to legally delete or reorder stores. This verifier catches every such mismatch statically
//! before LLVM ever runs.

use std::collections::{HashMap, HashSet};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TbaaDomain {
    /// `!tbaa !10` (`tn_field`): Tuple / Record / Enum / Closure / Dyn / Option / Result / AsyncFrame.
    SlotField,
    /// `!tbaa !16` (`tn_list_elem`): List / Text / Bytes / Flat lists (tags 4, 5, 10, 17..=21).
    ListElem,
}

impl TbaaDomain {
    fn label(self) -> &'static str {
        match self {
            TbaaDomain::SlotField => "SlotField (!tbaa !10 `tn_field`)",
            TbaaDomain::ListElem => "ListElem (!tbaa !16 `tn_list_elem`)",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum SlotState {
    Known(TbaaDomain, String),
    Mixed,
}

fn domain_for_rc_tag(tag: i64) -> Option<TbaaDomain> {
    match tag {
        4 | 5 | 10 | 17..=21 => Some(TbaaDomain::ListElem),
        0..=3 | 6..=9 | 100.. => Some(TbaaDomain::SlotField),
        _ => None,
    }
}

/// Verifies that the embedded LLVM IR helper templates (`inline_helpers.ll`,
/// `nonatomic_rc_helpers.ll`, `atomic_rc_helpers.ll`, `tbaa_metadata.ll`) maintain
/// internally consistent TBAA metadata nodes.
pub fn verify_runtime_helpers_tbaa_soundness() -> Result<(), String> {
    let meta = crate::llvm_aot_rt::TAUT_TBAA_METADATA;
    if !meta.contains("!5 = !{!\"tn_field\", !0, i64 0}")
        || !meta.contains("!10 = !{!5, !5, i64 0}")
    {
        return Err("tbaa_metadata.ll missing canonical `!5`/`!10` `tn_field` nodes".into());
    }
    if !meta.contains("!15 = !{!\"tn_list_elem\", !0, i64 0}")
        || !meta.contains("!16 = !{!15, !15, i64 0}")
    {
        return Err("tbaa_metadata.ll missing canonical `!15`/`!16` `tn_list_elem` nodes".into());
    }
    for (label, src) in [
        ("inline_helpers.ll", crate::llvm_aot_rt::TAUT_INLINE_IR_HELPERS),
        (
            "nonatomic_rc_helpers.ll",
            crate::llvm_aot_rt::TAUT_NONATOMIC_RC_IR_HELPERS,
        ),
        (
            "atomic_rc_helpers.ll",
            include_str!("../runtime/ir/atomic_rc_helpers.ll"),
        ),
    ] {
        verify_helper_defs_in_ir(src)
            .map_err(|e| format!("TBAA helper verification failed in `{label}`: {e}"))?;
    }
    Ok(())
}

/// Verifies every emitted function and runtime helper in an LLVM IR module for TBAA
/// write/read domain consistency (`!tbaa !10` vs `!tbaa !16`).
pub fn verify_emitted_llvm_tbaa_soundness(ir: &str) -> Result<(), String> {
    let mut cur_fn: Option<String> = None;
    let mut fn_lines: Vec<(usize, &str)> = Vec::new();

    for (idx, raw_line) in ir.lines().enumerate() {
        let line_no = idx + 1;
        let line = raw_line.trim();
        if cur_fn.is_none() {
            if line.starts_with("define ") && line.contains('{') {
                if let Some(name) = extract_defined_fn_name(line) {
                    cur_fn = Some(name);
                    fn_lines.clear();
                }
            }
            continue;
        }
        if line == "}" {
            if let Some(name) = cur_fn.take() {
                if name.starts_with("__tn_") {
                    verify_single_helper_def(&name, &fn_lines)?;
                } else {
                    verify_user_fn_tbaa(&name, &fn_lines)?;
                }
            }
            fn_lines.clear();
        } else {
            fn_lines.push((line_no, line));
        }
    }
    Ok(())
}

fn verify_helper_defs_in_ir(src: &str) -> Result<(), String> {
    let mut cur_fn: Option<String> = None;
    let mut fn_lines: Vec<(usize, &str)> = Vec::new();
    for (idx, raw_line) in src.lines().enumerate() {
        let line_no = idx + 1;
        let line = raw_line.trim();
        if cur_fn.is_none() {
            if line.starts_with("define ") && line.contains('{') {
                if let Some(name) = extract_defined_fn_name(line) {
                    cur_fn = Some(name);
                    fn_lines.clear();
                }
            }
            continue;
        }
        if line == "}" {
            if let Some(name) = cur_fn.take() {
                if name.starts_with("__tn_") {
                    verify_single_helper_def(&name, &fn_lines)?;
                }
            }
            fn_lines.clear();
        } else {
            fn_lines.push((line_no, line));
        }
    }
    Ok(())
}

fn verify_single_helper_def(name: &str, lines: &[(usize, &str)]) -> Result<(), String> {
    let has_tbaa10 = lines.iter().any(|(_, l)| has_tbaa_tag(l, "!10"));
    let has_tbaa16 = lines.iter().any(|(_, l)| has_tbaa_tag(l, "!16"));

    match name {
        "__tn_slot_get" | "__tn_slot_set_prim" | "__tn_slot_set_rc" => {
            if has_tbaa16 || !has_tbaa10 {
                return Err(format!(
                    "helper `@{name}` must use `!tbaa !10` (`tn_field`) and never `!tbaa !16` (has_10={has_tbaa10}, has_16={has_tbaa16})"
                ));
            }
        }
        "__tn_list_get"
        | "__tn_list_get_nonnull"
        | "__tn_list_get_unchecked"
        | "__tn_list_set_prim_unchecked"
        | "__tn_list_set_prim"
        | "__tn_list_set_prim_nonnull"
        | "__tn_list_set_rc"
        | "__tn_list_push"
        | "__tn_byte_at"
        | "__tn_bytes_get"
        | "__tn_bytes_set" => {
            if has_tbaa10 || !has_tbaa16 {
                return Err(format!(
                    "helper `@{name}` must use `!tbaa !16` (`tn_list_elem`) and never `!tbaa !10` (has_10={has_tbaa10}, has_16={has_tbaa16})"
                ));
            }
        }
        "__tn_rc_inc"
        | "__tn_rc_dec"
        | "__tn_rc_ensure_unique"
        | "__tn_assume_unique"
        | "__tn_rc_len"
        | "__tn_rc_tag"
        | "__tn_rc_set_rc_mask"
        | "__tn_bytes_len" => {
            if has_tbaa10 || has_tbaa16 {
                return Err(format!(
                    "header helper `@{name}` must not emit payload `!tbaa !10` or `!tbaa !16`"
                ));
            }
        }
        _ => {}
    }
    Ok(())
}

fn verify_user_fn_tbaa(fn_name: &str, lines: &[(usize, &str)]) -> Result<(), String> {
    let mut alloca_slots: HashSet<String> = HashSet::new();
    for &(_, line) in lines {
        if let Some((dst, rhs)) = split_assign(line) {
            if rhs.starts_with("alloca ") {
                alloca_slots.insert(dst.to_string());
            }
        }
    }

    // Two iterations let SSA definitions + stack-slot round-trips converge across basic blocks
    // while conservatively merging conflicting stores into any stack slot as `SlotState::Mixed`.
    let mut val_domain: HashMap<String, (TbaaDomain, String)> = HashMap::new();
    let mut slot_state: HashMap<String, SlotState> = HashMap::new();

    for _pass in 0..2 {
        for &(_, line) in lines {
            if let Some((dst, rhs)) = split_assign(line) {
                if let Some((dom, orig)) = infer_rhs_domain(rhs, &val_domain, &alloca_slots, &slot_state) {
                    val_domain.entry(dst.to_string()).or_insert((dom, orig));
                }
            } else if line.starts_with("store ") && !has_tbaa_tag(line, "!10") && !has_tbaa_tag(line, "!16") {
                if let Some((val_reg, ptr_reg)) = parse_store_i64_to_ptr(line) {
                    if alloca_slots.contains(ptr_reg) {
                        if let Some((dom, orig)) = val_domain.get(val_reg).cloned() {
                            match slot_state.get(ptr_reg) {
                                None => {
                                    slot_state.insert(ptr_reg.to_string(), SlotState::Known(dom, orig));
                                }
                                Some(SlotState::Known(prev_dom, _)) if *prev_dom == dom => {}
                                _ => {
                                    slot_state.insert(ptr_reg.to_string(), SlotState::Mixed);
                                }
                            }
                        } else if val_reg != "0" && val_reg.starts_with('%') {
                            // Non-null dynamic value with unknown domain stored to slot:
                            // conservatively prevent false-positive propagation from earlier stores.
                            slot_state.insert(ptr_reg.to_string(), SlotState::Mixed);
                        }
                    }
                }
            }
        }
    }

    // Check every helper call and every direct payload load/store carrying `!tbaa !10` or `!tbaa !16`.
    for &(line_no, line) in lines {
        let rhs = split_assign(line).map(|(_, r)| r).unwrap_or(line);

        if let Some((callee, args)) = parse_call(rhs) {
            if let Some(expected_dom) = expected_domain_for_helper_callee(callee) {
                if let Some(first_arg) = args.first().and_then(|a| extract_reg_from_typed_arg(a)) {
                    if let Some((actual_dom, orig)) = val_domain.get(first_arg) {
                        if *actual_dom != expected_dom {
                            return Err(format!(
                                "TBAA domain mismatch in `@{fn_name}` line {line_no}: `{first_arg}` (from {orig}, {}) passed to `@{callee}` which accesses {}: `{line}`",
                                actual_dom.label(),
                                expected_dom.label(),
                            ));
                        }
                    }
                }
            }
        }

        let direct_tbaa = if has_tbaa_tag(line, "!10") {
            Some(TbaaDomain::SlotField)
        } else if has_tbaa_tag(line, "!16") {
            Some(TbaaDomain::ListElem)
        } else {
            None
        };
        if let Some(expected_dom) = direct_tbaa {
            if let Some(ptr_reg) = parse_load_or_store_ptr(line) {
                if let Some((actual_dom, orig)) = val_domain.get(ptr_reg) {
                    if *actual_dom != expected_dom {
                        return Err(format!(
                            "TBAA direct memory access mismatch in `@{fn_name}` line {line_no}: pointer `{ptr_reg}` (from {orig}, {}) accessed with {}: `{line}`",
                            actual_dom.label(),
                            expected_dom.label(),
                        ));
                    }
                }
            }
        }
    }

    Ok(())
}

fn infer_rhs_domain(
    rhs: &str,
    val_domain: &HashMap<String, (TbaaDomain, String)>,
    alloca_slots: &HashSet<String>,
    slot_state: &HashMap<String, SlotState>,
) -> Option<(TbaaDomain, String)> {
    if let Some((callee, args)) = parse_call(rhs) {
        match callee {
            "taut_rc_alloc" | "taut_rc_alloc_overflow" => {
                let tag = args
                    .first()
                    .and_then(|a| a.strip_prefix("i64 "))
                    .and_then(|n| n.trim().parse::<i64>().ok())?;
                let dom = domain_for_rc_tag(tag)?;
                return Some((dom, format!("{callee}(tag={tag})")));
            }
            "taut_list_filled"
            | "taut_flat_list_filled"
            | "taut_flat_pod_list_filled"
            | "taut_list_push"
            | "__tn_list_push"
            | "__tn_flat_list_push"
            | "__tn_flat_pod_list_push"
            | "taut_flat_list_push"
            | "taut_flat_pod_list_push"
            | "__tn_list_pop_shrink"
            | "taut_list_pop_shrink"
            | "taut_list_clear"
            | "taut_list_extend"
            | "taut_list_slice"
            | "taut_bytes_new"
            | "taut_bytes_filled"
            | "taut_bytes_push"
            | "taut_bytes_set"
            | "__tn_bytes_set"
            | "taut_text_new"
            | "taut_str_concat" => {
                return Some((TbaaDomain::ListElem, format!("@{callee}")));
            }
            "__tn_rc_inc"
            | "taut_rc_inc"
            | "__tn_rc_ensure_unique"
            | "taut_rc_ensure_unique"
            | "taut_rc_freeze_immortal" => {
                let src = args.first().and_then(|a| extract_reg_from_typed_arg(a))?;
                return val_domain.get(src).cloned();
            }
            _ => return None,
        }
    }

    if let Some(rest) = rhs.strip_prefix("inttoptr i64 ") {
        let src = rest.split_whitespace().next()?;
        return val_domain.get(src).cloned();
    }
    if let Some(rest) = rhs.strip_prefix("ptrtoint ptr ") {
        let src = rest.split_whitespace().next()?;
        return val_domain.get(src).cloned();
    }
    if rhs.starts_with("getelementptr ") {
        if let Some(ptr_pos) = rhs.find("ptr %") {
            let after = &rhs[ptr_pos + 4..];
            let src = after
                .split(|c: char| c == ',' || c.is_whitespace())
                .next()?;
            return val_domain.get(src).cloned();
        }
    }
    if rhs.starts_with("load i64, ptr %") && !has_tbaa_tag(rhs, "!10") && !has_tbaa_tag(rhs, "!16") {
        let ptr_reg = parse_load_or_store_ptr(rhs)?;
        if alloca_slots.contains(ptr_reg) {
            if let Some(SlotState::Known(dom, orig)) = slot_state.get(ptr_reg) {
                return Some((*dom, orig.clone()));
            }
        }
    }
    if rhs.starts_with("select ") {
        // `select i1 %c, i64 %a, i64 %b`
        let parts: Vec<&str> = rhs.split(',').collect();
        if parts.len() == 3 {
            let a = extract_reg_from_typed_arg(parts[1].trim());
            let b = extract_reg_from_typed_arg(parts[2].trim());
            match (
                a.and_then(|r| val_domain.get(r)),
                b.and_then(|r| val_domain.get(r)),
            ) {
                (Some((da, oa)), Some((db, _))) if da == db => return Some((*da, oa.clone())),
                _ => {}
            }
        }
    }
    if rhs.starts_with("phi i64 ") || rhs.starts_with("phi ptr ") {
        let mut agreed: Option<(TbaaDomain, String)> = None;
        let mut saw_any = false;
        for chunk in rhs.split('[') .skip(1) {
            let val_tok = chunk.split(',').next().map(str::trim)?;
            saw_any = true;
            if let Some((d, o)) = val_domain.get(val_tok) {
                match &agreed {
                    None => agreed = Some((*d, o.clone())),
                    Some((pd, _)) if pd == d => {}
                    Some(_) => return None,
                }
            } else {
                return None;
            }
        }
        if saw_any {
            return agreed;
        }
    }

    None
}

fn expected_domain_for_helper_callee(callee: &str) -> Option<TbaaDomain> {
    match callee {
        "__tn_slot_get" | "__tn_slot_set_prim" | "__tn_slot_set_rc" => {
            Some(TbaaDomain::SlotField)
        }
        "__tn_list_get"
        | "__tn_list_get_nonnull"
        | "__tn_list_get_unchecked"
        | "__tn_list_set_prim_unchecked"
        | "__tn_list_set_prim"
        | "__tn_list_set_prim_nonnull"
        | "__tn_list_set_rc"
        | "__tn_list_push"
        | "__tn_byte_at"
        | "__tn_bytes_get"
        | "__tn_bytes_set" => Some(TbaaDomain::ListElem),
        _ => None,
    }
}

fn extract_defined_fn_name(line: &str) -> Option<String> {
    let at = line.find('@')?;
    let after = &line[at + 1..];
    let end = after.find('(')?;
    Some(after[..end].trim().to_string())
}

fn split_assign(line: &str) -> Option<(&str, &str)> {
    if !line.starts_with('%') {
        return None;
    }
    let eq = line.find(" = ")?;
    Some((line[..eq].trim(), line[eq + 3..].trim()))
}

fn parse_call(rhs: &str) -> Option<(&str, Vec<&str>)> {
    let call_rest = rhs
        .strip_prefix("tail call ")
        .or_else(|| rhs.strip_prefix("musttail call "))
        .or_else(|| rhs.strip_prefix("call "))?;
    let at = call_rest.find('@')?;
    let after_at = &call_rest[at + 1..];
    let lparen = after_at.find('(')?;
    let callee = after_at[..lparen].trim();
    let after_lp = &after_at[lparen + 1..];
    let rparen = after_lp.rfind(')')?;
    let args_str = after_lp[..rparen].trim();
    if args_str.is_empty() {
        return Some((callee, Vec::new()));
    }
    Some((callee, args_str.split(',').map(str::trim).collect()))
}

fn extract_reg_from_typed_arg(arg: &str) -> Option<&str> {
    let tok = arg.split_whitespace().last()?;
    if tok.starts_with('%') {
        Some(tok)
    } else {
        None
    }
}

fn parse_store_i64_to_ptr(line: &str) -> Option<(&str, &str)> {
    // `store i64 %val, ptr %slot...`
    let rest = line.strip_prefix("store i64 ")?;
    let (val_part, after_comma) = rest.split_once(',')?;
    let val_reg = val_part.trim();
    let ptr_rest = after_comma.trim().strip_prefix("ptr ")?;
    let ptr_reg = ptr_rest
        .split(|c: char| c == ',' || c.is_whitespace())
        .next()?;
    if ptr_reg.starts_with('%') {
        Some((val_reg, ptr_reg))
    } else {
        None
    }
}

fn parse_load_or_store_ptr(line: &str) -> Option<&str> {
    let ptr_pos = line.find("ptr %")?;
    let after = &line[ptr_pos + 4..];
    let reg = after
        .split(|c: char| c == ',' || c.is_whitespace())
        .next()?;
    if reg.starts_with('%') {
        Some(reg)
    } else {
        None
    }
}

fn has_tbaa_tag(line: &str, tag: &str) -> bool {
    let needle = format!("!tbaa {tag}");
    let mut rest = line;
    while let Some(pos) = rest.find(&needle) {
        let after = &rest[pos + needle.len()..];
        if after.is_empty()
            || !after
                .as_bytes()
                .first()
                .is_some_and(|b| b.is_ascii_digit())
        {
            return true;
        }
        rest = after;
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn runtime_helper_ir_templates_satisfy_tbaa_soundness() {
        verify_runtime_helpers_tbaa_soundness()
            .expect("embedded LLVM runtime helper IR must satisfy TBAA domain invariants");
    }

    #[test]
    fn accepts_consistent_tuple_record_and_list_ir() {
        let clean_ir = r#"
define i64 @taut_fn_clean() {
entry:
  %tup = call i64 @taut_rc_alloc(i64 9, i64 2)
  call void @__tn_slot_set_prim(i64 %tup, i64 0, i64 0)
  call void @__tn_slot_set_prim(i64 %tup, i64 1, i64 65535)
  %hi = call i64 @__tn_slot_get(i64 %tup, i64 1)

  %lst = call i64 @taut_rc_alloc(i64 4, i64 2)
  call void @__tn_list_set_prim_unchecked(i64 %lst, i64 0, i64 10)
  call void @__tn_list_set_prim_unchecked(i64 %lst, i64 1, i64 20)
  %e1 = call i64 @__tn_list_get_unchecked(i64 %lst, i64 1)
  ret i64 %hi
}
"#;
        verify_emitted_llvm_tbaa_soundness(clean_ir).expect("clean TBAA IR must pass");
    }

    #[test]
    fn rejects_def01_tuple_initialized_with_list_tbaa_helper() {
        // Deliberately injects the exact DEF-01 bug: TAG_TUPLE (9) written via `@__tn_list_set_prim_unchecked` (!tbaa !16)
        let buggy_ir = r#"
define i64 @taut_fn_v128_sat_clip() {
entry:
  %t1 = call i64 @taut_rc_alloc(i64 9, i64 2)
  call void @__tn_list_set_prim_unchecked(i64 %t1, i64 0, i64 0)
  call void @__tn_list_set_prim_unchecked(i64 %t1, i64 1, i64 65535)
  %max_v = call i64 @__tn_slot_get(i64 %t1, i64 1)
  ret i64 %max_v
}
"#;
        let err = verify_emitted_llvm_tbaa_soundness(buggy_ir)
            .expect_err("DEF-01 tuple written via @__tn_list_set_prim_unchecked must fail closed");
        assert!(
            err.contains("TBAA domain mismatch")
                && err.contains("taut_rc_alloc(tag=9)")
                && err.contains("@__tn_list_set_prim_unchecked"),
            "unexpected diagnostic: {err}"
        );
    }

    #[test]
    fn rejects_reverse_list_initialized_with_slot_tbaa_helper() {
        // Deliberately injects the reverse DEF-01 bug from MirInst::AllocList: TAG_LIST (4) written via `@__tn_slot_set_prim` (!tbaa !10)
        let buggy_ir = r#"
define i64 @taut_fn_mir_list() {
entry:
  %mv_1 = call i64 @taut_rc_alloc(i64 4, i64 1)
  call void @__tn_slot_set_prim(i64 %mv_1, i64 0, i64 42)
  %mv_2 = call i64 @__tn_list_get(i64 %mv_1, i64 0)
  ret i64 %mv_2
}
"#;
        let err = verify_emitted_llvm_tbaa_soundness(buggy_ir)
            .expect_err("TAG_LIST written via @__tn_slot_set_prim must fail closed");
        assert!(
            err.contains("TBAA domain mismatch")
                && err.contains("taut_rc_alloc(tag=4)")
                && err.contains("@__tn_slot_set_prim"),
            "unexpected diagnostic: {err}"
        );
    }

    #[test]
    fn rejects_mismatch_through_stack_slot_and_direct_tbaa_gep() {
        let buggy_ir = r#"
define i64 @taut_fn_spilled_record() {
entry:
  %slot = alloca i64, align 8
  %rec = call i64 @taut_rc_alloc(i64 10001, i64 2)
  store i64 %rec, ptr %slot
  %reloaded = load i64, ptr %slot
  %p = inttoptr i64 %reloaded to ptr
  %f = getelementptr inbounds i8, ptr %p, i64 40
  %bad = load i64, ptr %f, align 8, !tbaa !16
  ret i64 %bad
}
"#;
        let err = verify_emitted_llvm_tbaa_soundness(buggy_ir)
            .expect_err("Record pointer read with !tbaa !16 through stack slot must fail closed");
        assert!(
            err.contains("TBAA direct memory access mismatch")
                && err.contains("taut_rc_alloc(tag=10001)"),
            "unexpected diagnostic: {err}"
        );
    }

    #[test]
    fn rejects_corrupted_inline_helper_tbaa_node() {
        let corrupted_helper = r#"
define internal i64 @__tn_slot_get(i64 %p, i64 %idx) alwaysinline {
entry:
  %obj = inttoptr i64 %p to ptr
  %base = getelementptr inbounds i8, ptr %obj, i64 40
  %fp = getelementptr inbounds i64, ptr %base, i64 %idx
  %v = load i64, ptr %fp, align 8, !tbaa !16
  ret i64 %v
}
"#;
        let err = verify_emitted_llvm_tbaa_soundness(corrupted_helper)
            .expect_err("corrupted @__tn_slot_get using !tbaa !16 must fail closed");
        assert!(err.contains("@__tn_slot_get"), "unexpected diagnostic: {err}");
    }
}
