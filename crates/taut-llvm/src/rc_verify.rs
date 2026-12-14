//! Static LLVM-IR Perceus RC Balance & Early-Return Edge Verifier (`DEF-04` / `DEF-05` countermeasure).
//!
//! Zero external dependencies, deterministic, fail-closed.
//!
//! Runs alongside `tbaa_verify` in debug/test builds and when `TAUT_VERIFY_LLVM_RC=1`, enforcing
//! three structural compiler-soundness invariants over every emitted LLVM IR module:
//!
//! 1. **No duplicate `@__tn_rc_dec` / `@taut_rc_dec` (double-free / double-dec)**:
//!    Tracks both SSA RC handles (`%v`) and owned stack slots (`alloca i64`) across straight-line
//!    and CFG edges (`br`, `switch`, early `ret`). Releasing the same handle or unrefreshed stack
//!    slot twice without an intervening `rc_inc` credit or fresh `store` fails closed.
//! 2. **No use-after-dec**:
//!    An already-decremented un-incremented SSA handle (or value reloaded from a decremented
//!    unrefreshed stack slot) MUST NOT be passed to `@__tn_rc_inc`, `@__tn_slot_*`, `@__tn_list_*`,
//!    `@__tn_bytes_*`, `@__tn_rc_ensure_unique`, runtime/user calls, `inttoptr`, `store`, or `ret`.
//! 3. **Strict block-termination hygiene**:
//!    No instruction may appear after a terminator (`ret`, `br`, `switch ... ]`, `unreachable`,
//!    `resume`, `indirectbr`, `invoke`) inside any LLVM basic block (`DEF-05` terminated-block guard).

use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[derive(Debug, Clone)]
struct ParsedBlock<'a> {
    label: String,
    lines: Vec<(usize, &'a str)>,
    succs: Vec<String>,
}

#[derive(Debug, Clone)]
struct ParsedFn<'a> {
    name: String,
    blocks: Vec<ParsedBlock<'a>>,
    alloca_slots: BTreeSet<String>,
    has_rc_dec: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
struct RcCfgState {
    /// SSA handles that MAY have been released (`rc_dec`) without intervening `rc_inc` or redef.
    may_released: BTreeSet<String>,
    /// Minimum guaranteed extra `rc_inc` retention credits across all incoming CFG paths.
    min_retained: BTreeMap<String, usize>,
    /// Stack `alloca` slots whose stored RC handle MAY have been released without a subsequent
    /// `store` or address-taken mutating `call`.
    slot_may_released: BTreeSet<String>,
    /// Stack `alloca` slots statically proven to hold `0` across all incoming paths.
    slot_is_zero: BTreeSet<String>,
    /// Mapping `%ssa -> %slot` when `%ssa = load i64, ptr %slot` and `%slot` has not been
    /// overwritten since.
    val_live_slot: BTreeMap<String, String>,
    /// Mapping `%child -> %parent` for un-retained borrowed projections (`@__tn_slot_get`,
    /// `@__tn_list_get*`) so releasing `%parent` invalidates un-retained RC child derefs (`DEF-134`).
    borrowed_owner: BTreeMap<String, String>,
    /// Borrowed child handles whose owning parent MAY have been released before the child was
    /// retained via `rc_inc` (`DEF-134`). Scalar fields may still be used arithmetically, but
    /// passing such a handle to `rc_inc`/`rc_dec` or any `@__tn_*` object-deref call is a UAF.
    child_owner_released: BTreeSet<String>,
}

/// Verifies every defined function in an emitted LLVM IR module for:
/// - Rule 3: strict basic-block termination (no instruction emitted after a terminator),
/// - Rule 1: no intra- or cross-block duplicate `rc_dec` on an SSA handle or unrefreshed stack slot,
/// - Rule 2: no intra- or cross-block use-after-dec (runtime deref, `rc_inc`, `inttoptr`, `ret`).
pub fn verify_emitted_llvm_rc_balance(ir: &str) -> Result<(), String> {
    let mut cur_name: Option<String> = None;
    let mut cur_lines: Vec<(usize, &str)> = Vec::new();

    for (idx, raw_line) in ir.lines().enumerate() {
        let line_no = idx + 1;
        let line = raw_line.trim();
        if cur_name.is_none() {
            if line.starts_with("define ") && line.contains('{') {
                if let Some(name) = extract_defined_fn_name(line) {
                    cur_name = Some(name);
                    cur_lines.clear();
                }
            }
            continue;
        }
        if line == "}" {
            if let Some(fname) = cur_name.take() {
                verify_single_function(&fname, &cur_lines)?;
            }
            cur_lines.clear();
        } else {
            cur_lines.push((line_no, line));
        }
    }
    Ok(())
}

fn strip_llvm_comment(line: &str) -> &str {
    // Comments in LLVM IR start with `;` outside string quotes.
    let mut in_quotes = false;
    let bytes = line.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' {
            in_quotes = !in_quotes;
        } else if b == b'\\' && in_quotes {
            i += 1;
        } else if b == b';' && !in_quotes {
            return line[..i].trim();
        }
        i += 1;
    }
    line.trim()
}

fn extract_defined_fn_name(define_line: &str) -> Option<String> {
    let after_at = define_line.split('@').nth(1)?;
    let name = after_at
        .split(|c: char| c == '(' || c.is_whitespace())
        .next()?
        .trim();
    if name.is_empty() {
        None
    } else {
        Some(name.to_string())
    }
}

fn parse_block_label(code: &str) -> Option<String> {
    let raw = code.strip_suffix(':')?;
    if raw.is_empty() || raw.contains('=') || raw.contains(char::is_whitespace) {
        return None;
    }
    Some(raw.to_string())
}

fn is_terminator_start(code: &str) -> bool {
    code == "ret"
        || code.starts_with("ret ")
        || code.starts_with("br ")
        || code == "unreachable"
        || code.starts_with("unreachable ")
        || code.starts_with("resume ")
        || code.starts_with("indirectbr ")
        || code.starts_with("invoke ")
        || code.starts_with("switch ")
}

fn collect_branch_targets(code: &str, out: &mut Vec<String>) {
    let clean = code.split(", !").next().unwrap_or(code).trim();
    if let Some(rest) = clean.strip_prefix("br label %") {
        let lbl = rest
            .split(|c: char| c.is_whitespace() || c == ',')
            .next()
            .unwrap_or("");
        if !lbl.is_empty() && !out.iter().any(|s| s == lbl) {
            out.push(lbl.to_string());
        }
        return;
    }
    if clean.starts_with("br i1 ")
        || clean.starts_with("switch ")
        || clean.starts_with("indirectbr ")
        || clean.starts_with("invoke ")
        || clean.contains("label %")
    {
        for seg in clean.split("label %").skip(1) {
            let lbl = seg
                .split(|c: char| c.is_whitespace() || matches!(c, ',' | ']' | '[' | ')'))
                .next()
                .unwrap_or("");
            if !lbl.is_empty() && !out.iter().any(|s| s == lbl) {
                out.push(lbl.to_string());
            }
        }
    }
}

fn parse_function_blocks<'a>(
    fname: &str,
    lines: &[(usize, &'a str)],
) -> Result<ParsedFn<'a>, String> {
    let mut blocks: Vec<ParsedBlock<'a>> = Vec::new();
    let mut cur_label = "entry".to_string();
    let mut cur_insts: Vec<(usize, &'a str)> = Vec::new();
    let mut cur_succs: Vec<String> = Vec::new();
    let mut started_any_block = false;
    let mut terminated = false;
    let mut in_switch_table = false;
    let mut has_rc_dec = false;
    let mut alloca_slots: BTreeSet<String> = BTreeSet::new();

    for &(line_no, raw) in lines {
        let code = strip_llvm_comment(raw);
        if code.is_empty() {
            continue;
        }
        if let Some(lbl) = parse_block_label(code) {
            if in_switch_table {
                return Err(format!(
                    "DEF-05 LLVM IR CFG violation in `@{fname}` (line {line_no}): block label `{lbl}:` encountered inside unclosed `switch` jump table"
                ));
            }
            if started_any_block {
                blocks.push(ParsedBlock {
                    label: cur_label,
                    lines: std::mem::take(&mut cur_insts),
                    succs: std::mem::take(&mut cur_succs),
                });
            }
            cur_label = lbl;
            started_any_block = true;
            terminated = false;
            continue;
        }

        if !started_any_block {
            started_any_block = true;
        }

        if in_switch_table {
            collect_branch_targets(code, &mut cur_succs);
            if code.contains(']') {
                in_switch_table = false;
                terminated = true;
            }
            continue;
        }

        if terminated {
            return Err(format!(
                "DEF-05 post-terminator instruction in `@{fname}` block `{cur_label}` (line {line_no}): `{code}` emitted after block terminator"
            ));
        }

        if code.contains("@__tn_rc_dec(") || code.contains("@taut_rc_dec(") {
            has_rc_dec = true;
        }
        if let Some((lhs, rhs)) = code.split_once(" = ") {
            let dst = lhs.trim();
            if dst.starts_with('%') && rhs.trim().starts_with("alloca ") {
                alloca_slots.insert(dst.to_string());
            }
        }
        cur_insts.push((line_no, code));

        if is_terminator_start(code) {
            collect_branch_targets(code, &mut cur_succs);
            if code.starts_with("switch ") && !code.contains(']') {
                in_switch_table = true;
            } else {
                terminated = true;
            }
        }
    }

    if in_switch_table {
        return Err(format!(
            "DEF-05 LLVM IR CFG violation in `@{fname}`: unclosed `switch` jump table at end of function"
        ));
    }
    if started_any_block {
        blocks.push(ParsedBlock {
            label: cur_label,
            lines: cur_insts,
            succs: cur_succs,
        });
    }

    Ok(ParsedFn {
        name: fname.to_string(),
        blocks,
        alloca_slots,
        has_rc_dec,
    })
}

fn extract_rc_unary_arg(code: &str, needle: &str) -> Option<String> {
    let after = code.split(needle).nth(1)?;
    let inner = after.split(')').next()?.trim();
    let tok = inner.split_whitespace().last()?;
    if tok.starts_with('%') {
        Some(tok.to_string())
    } else {
        None
    }
}

fn extract_store_i64_slot(code: &str) -> Option<(&str, &str)> {
    let rest = code.strip_prefix("store i64 ")?;
    let mut parts = rest.split(',');
    let val = parts.next()?.trim();
    let ptr_seg = parts.next()?.trim();
    let slot = ptr_seg.strip_prefix("ptr ")?.trim();
    if slot.starts_with('%') {
        Some((val, slot))
    } else {
        None
    }
}

fn extract_load_i64_slot(rhs: &str) -> Option<&str> {
    let rest = rhs.strip_prefix("load i64, ptr ")?;
    let slot = rest
        .split(|c: char| c == ',' || c.is_whitespace())
        .next()?
        .trim();
    if slot.starts_with('%') {
        Some(slot)
    } else {
        None
    }
}

/// Extract every `ptr %slot` argument passed to a call instruction so stack slots whose addresses
/// escape to callees (`inout`, `sret`, `memcpy`, C FFI) are treated conservatively as mutated.
fn collect_call_ptr_args<'a>(code: &'a str, out: &mut Vec<&'a str>) {
    let Some(open) = code.find('(') else {
        return;
    };
    let Some(close) = code.rfind(')') else {
        return;
    };
    if close <= open {
        return;
    }
    for seg in code[open + 1..close].split(',') {
        let s = seg.trim();
        if let Some(after_ptr) = s.strip_prefix("ptr ") {
            let tok = after_ptr
                .split_whitespace()
                .last()
                .unwrap_or("")
                .trim();
            if tok.starts_with('%') {
                out.push(tok);
            }
        }
    }
}

/// Extract every `i64 %reg` argument passed to a call instruction.
fn collect_call_i64_args<'a>(code: &'a str, out: &mut Vec<&'a str>) {
    let Some(open) = code.find('(') else {
        return;
    };
    let Some(close) = code.rfind(')') else {
        return;
    };
    if close <= open {
        return;
    }
    for seg in code[open + 1..close].split(',') {
        let s = seg.trim();
        if let Some(after_ty) = s.strip_prefix("i64 ") {
            let tok = after_ty
                .split_whitespace()
                .last()
                .unwrap_or("")
                .trim();
            if tok.starts_with('%') {
                out.push(tok);
            }
        }
    }
}

fn is_debug_or_lifetime_intrinsic(code: &str) -> bool {
    code.contains("@llvm.dbg.")
        || code.contains("@llvm.lifetime.")
        || code.contains("@llvm.assume(")
}

fn extract_borrowed_proj_parent(rhs: &str) -> Option<&str> {
    let call_needles = [
        "@__tn_slot_get(",
        "@__tn_list_get(",
        "@__tn_list_get_unchecked(",
        "@__tn_list_get_nonnull(",
    ];
    for needle in call_needles {
        if let Some(after) = rhs.split(needle).nth(1) {
            let first_arg = after.split(',').next()?.trim();
            let tok = first_arg.strip_prefix("i64 ")?.split_whitespace().last()?;
            if tok.starts_with('%') {
                return Some(tok);
            }
        }
    }
    None
}

fn extract_rc_deref_first_arg(code: &str) -> Option<&str> {
    let deref_needles = [
        "@__tn_slot_get(",
        "@__tn_slot_set_prim(",
        "@__tn_slot_set_rc(",
        "@__tn_list_get(",
        "@__tn_list_get_unchecked(",
        "@__tn_list_get_nonnull(",
        "@__tn_list_set_prim(",
        "@__tn_list_set_prim_unchecked(",
        "@__tn_list_set_rc(",
        "@__tn_list_push(",
        "@__tn_list_pop_shrink(",
        "@__tn_bytes_len(",
        "@__tn_bytes_get(",
        "@__tn_bytes_set(",
        "@__tn_rc_len(",
        "@__tn_rc_tag(",
        "@__tn_rc_ensure_unique(",
        "@__tn_cstruct_data_ptr(",
    ];
    for needle in deref_needles {
        if let Some(after) = code.split(needle).nth(1) {
            let first_arg = after.split([',', ')']).next()?.trim();
            let tok = first_arg.strip_prefix("i64 ")?.split_whitespace().last()?;
            if tok.starts_with('%') {
                return Some(tok);
            }
        }
    }
    None
}

fn mark_borrowed_children_owner_released(st: &mut RcCfgState, released_parent: &str) {
    let mut work: Vec<String> = vec![released_parent.to_string()];
    let mut visited: BTreeSet<String> = BTreeSet::new();
    while let Some(cur) = work.pop() {
        if !visited.insert(cur.clone()) {
            continue;
        }
        let children: Vec<String> = st
            .borrowed_owner
            .iter()
            .filter_map(|(ch, par)| if par == &cur { Some(ch.clone()) } else { None })
            .collect();
        for ch in children {
            if st.min_retained.get(&ch).copied().unwrap_or(0) == 0 {
                st.child_owner_released.insert(ch.clone());
                work.push(ch);
            }
        }
    }
}

fn step_block_rc(
    fname: &str,
    blk: &ParsedBlock<'_>,
    alloca_slots: &BTreeSet<String>,
    mut st: RcCfgState,
    check_errors: bool,
) -> Result<RcCfgState, String> {
    let mut ptr_args: Vec<&str> = Vec::new();
    let mut i64_args: Vec<&str> = Vec::new();

    for &(line_no, code) in &blk.lines {
        // 1. Explicit `rc_inc`
        if let Some(reg) = extract_rc_unary_arg(code, "@__tn_rc_inc(")
            .or_else(|| extract_rc_unary_arg(code, "@taut_rc_inc("))
        {
            if check_errors && st.may_released.contains(&reg) {
                return Err(format!(
                    "DEF-04/DEF-05 use-after-dec in `@{fname}` block `{}` (line {line_no}): `rc_inc(i64 {reg})` called on already-decremented handle",
                    blk.label
                ));
            }
            if check_errors && st.child_owner_released.contains(&reg) {
                return Err(format!(
                    "DEF-134 borrowed-child use-after-dec in `@{fname}` block `{}` (line {line_no}): `rc_inc(i64 {reg})` called after its parent owner was released",
                    blk.label
                ));
            }
            st.may_released.remove(&reg);
            st.child_owner_released.remove(&reg);
            st.borrowed_owner.remove(&reg);
            *st.min_retained.entry(reg).or_insert(0) += 1;
            continue;
        }

        // 2. Explicit `rc_dec`
        if let Some(reg) = extract_rc_unary_arg(code, "@__tn_rc_dec(")
            .or_else(|| extract_rc_unary_arg(code, "@taut_rc_dec("))
        {
            if let Some(cnt) = st.min_retained.get_mut(&reg) {
                if *cnt > 0 {
                    *cnt -= 1;
                    if *cnt == 0 {
                        st.min_retained.remove(&reg);
                    }
                    continue;
                }
            }
            if check_errors && st.child_owner_released.contains(&reg) {
                return Err(format!(
                    "DEF-134 borrowed-child use-after-dec in `@{fname}` block `{}` (line {line_no}): `rc_dec(i64 {reg})` called after its parent owner was released",
                    blk.label
                ));
            }
            if st.may_released.contains(&reg) {
                if check_errors {
                    return Err(format!(
                        "DEF-04/DEF-05 double-dec in `@{fname}` block `{}` (line {line_no}): duplicate `rc_dec(i64 {reg})` without intervening `rc_inc`",
                        blk.label
                    ));
                }
            } else {
                st.may_released.insert(reg.clone());
            }
            mark_borrowed_children_owner_released(&mut st, &reg);
            if let Some(slot) = st.val_live_slot.get(&reg).cloned() {
                if !st.slot_is_zero.contains(&slot) {
                    st.slot_may_released.insert(slot);
                }
            }
            continue;
        }

        // 3. Use-after-dec checks (return, runtime/user calls, inttoptr, store of freed handle,
        //    plus DEF-134 RC/object deref of a borrowed child whose parent owner was released)
        if check_errors && !st.child_owner_released.is_empty() {
            if let Some(arg) = extract_rc_deref_first_arg(code) {
                if st.child_owner_released.contains(arg) {
                    return Err(format!(
                        "DEF-134 borrowed-child use-after-dec in `@{fname}` block `{}` (line {line_no}): dereferencing borrowed handle `{arg}` after its parent owner was released in `{code}`",
                        blk.label
                    ));
                }
            }
        }
        if check_errors && !st.may_released.is_empty() {
            if let Some(ret_rest) = code.strip_prefix("ret i64 ") {
                let tok = ret_rest
                    .split(|c: char| c.is_whitespace() || c == ',')
                    .next()
                    .unwrap_or("");
                if st.may_released.contains(tok) {
                    return Err(format!(
                        "DEF-04/DEF-05 use-after-dec in `@{fname}` block `{}` (line {line_no}): returning already-decremented handle `{tok}`",
                        blk.label
                    ));
                }
            } else if code.contains("call ") && !is_debug_or_lifetime_intrinsic(code) {
                i64_args.clear();
                collect_call_i64_args(code, &mut i64_args);
                for &arg in &i64_args {
                    if st.may_released.contains(arg) {
                        return Err(format!(
                            "DEF-04/DEF-05 use-after-dec in `@{fname}` block `{}` (line {line_no}): passing already-decremented handle `{arg}` to `{code}`",
                            blk.label
                        ));
                    }
                }
            } else if let Some((_, rhs)) = code.split_once(" = ") {
                let r = rhs.trim();
                if let Some(rest) = r.strip_prefix("inttoptr i64 ") {
                    let tok = rest.split_whitespace().next().unwrap_or("");
                    if st.may_released.contains(tok) {
                        return Err(format!(
                            "DEF-04/DEF-05 use-after-dec in `@{fname}` block `{}` (line {line_no}): `inttoptr` dereference of already-decremented handle `{tok}`",
                            blk.label
                        ));
                    }
                }
            } else if let Some((val, _slot)) = extract_store_i64_slot(code) {
                if st.may_released.contains(val) {
                    return Err(format!(
                        "DEF-04/DEF-05 use-after-dec in `@{fname}` block `{}` (line {line_no}): storing already-decremented handle `{val}` into stack slot",
                        blk.label
                    ));
                }
            }
        }

        // 4. Stack-slot mutation via `store` or address-taken `call ... (ptr %slot)`
        if let Some((val, slot)) = extract_store_i64_slot(code) {
            if alloca_slots.contains(slot) {
                st.slot_may_released.remove(slot);
                st.val_live_slot.retain(|_, s| s != slot);
                if val == "0" || val == "null" {
                    st.slot_is_zero.insert(slot.to_string());
                } else {
                    st.slot_is_zero.remove(slot);
                }
            }
            continue;
        }

        if code.contains("call ") && !is_debug_or_lifetime_intrinsic(code) {
            ptr_args.clear();
            collect_call_ptr_args(code, &mut ptr_args);
            for &slot in &ptr_args {
                st.slot_may_released.remove(slot);
                st.slot_is_zero.remove(slot);
                st.val_live_slot.retain(|_, s| s != slot);
            }
        }

        // 5. SSA redefinition `%dst = ...`
        if let Some((lhs, rhs)) = code.split_once(" = ") {
            let dst = lhs.trim();
            if dst.starts_with('%') {
                let r = rhs.trim();
                st.may_released.remove(dst);
                st.min_retained.remove(dst);
                st.val_live_slot.remove(dst);
                st.slot_may_released.remove(dst);
                st.slot_is_zero.remove(dst);
                st.borrowed_owner.remove(dst);
                st.child_owner_released.remove(dst);
                if let Some(slot) = extract_load_i64_slot(r) {
                    if alloca_slots.contains(slot) {
                        if st.slot_may_released.contains(slot) {
                            st.may_released.insert(dst.to_string());
                        } else if !st.slot_is_zero.contains(slot) {
                            st.val_live_slot.insert(dst.to_string(), slot.to_string());
                        }
                    }
                } else if let Some(parent) = extract_borrowed_proj_parent(r) {
                    if st.may_released.contains(parent) || st.child_owner_released.contains(parent) {
                        st.child_owner_released.insert(dst.to_string());
                    } else {
                        st.borrowed_owner.insert(dst.to_string(), parent.to_string());
                    }
                }
            }
        }
    }

    Ok(st)
}

fn merge_rc_state(dst: &mut RcCfgState, incoming: &RcCfgState) -> bool {
    let mut changed = false;
    for r in &incoming.may_released {
        if dst.may_released.insert(r.clone()) {
            changed = true;
        }
    }
    for r in &incoming.child_owner_released {
        if dst.child_owner_released.insert(r.clone()) {
            changed = true;
        }
    }
    for s in &incoming.slot_may_released {
        if dst.slot_may_released.insert(s.clone()) {
            changed = true;
        }
    }
    let keys: Vec<String> = dst.min_retained.keys().cloned().collect();
    for k in keys {
        let other = incoming.min_retained.get(&k).copied().unwrap_or(0);
        if other == 0 {
            dst.min_retained.remove(&k);
            changed = true;
        } else if let Some(cur) = dst.min_retained.get_mut(&k) {
            if other < *cur {
                *cur = other;
                changed = true;
            }
        }
    }
    let sz_before = dst.slot_is_zero.len();
    dst.slot_is_zero
        .retain(|s| incoming.slot_is_zero.contains(s));
    if dst.slot_is_zero.len() != sz_before {
        changed = true;
    }
    let vl_before = dst.val_live_slot.len();
    dst.val_live_slot
        .retain(|k, v| incoming.val_live_slot.get(k) == Some(v));
    if dst.val_live_slot.len() != vl_before {
        changed = true;
    }
    let bo_before = dst.borrowed_owner.len();
    dst.borrowed_owner
        .retain(|k, v| incoming.borrowed_owner.get(k) == Some(v));
    if dst.borrowed_owner.len() != bo_before {
        changed = true;
    }
    changed
}

fn verify_single_function(fname: &str, lines: &[(usize, &str)]) -> Result<(), String> {
    // Rule 3 runs unconditionally on EVERY defined function (including runtime helpers).
    let parsed = parse_function_blocks(fname, lines)?;

    // Rules 1 & 2 skip internal low-level RC helper implementations (`@__tn_*`) and pure-scalar
    // functions that contain zero `rc_dec` calls.
    if fname.starts_with("__tn_") || !parsed.has_rc_dec || parsed.blocks.is_empty() {
        return Ok(());
    }

    let mut label_to_idx: BTreeMap<&str, usize> = BTreeMap::new();
    for (i, b) in parsed.blocks.iter().enumerate() {
        label_to_idx.insert(b.label.as_str(), i);
    }

    let n = parsed.blocks.len();
    let mut in_states: Vec<Option<RcCfgState>> = vec![None; n];
    let mut worklist: VecDeque<usize> = VecDeque::new();
    in_states[0] = Some(RcCfgState::default());
    worklist.push_back(0);

    let max_iters = (n.saturating_mul(12)).max(64);
    let mut iters = 0usize;
    while let Some(bi) = worklist.pop_front() {
        iters += 1;
        if iters > max_iters {
            break;
        }
        let st_in = in_states[bi].clone().unwrap_or_default();
        let st_out = step_block_rc(
            &parsed.name,
            &parsed.blocks[bi],
            &parsed.alloca_slots,
            st_in,
            false,
        )?;
        for succ in &parsed.blocks[bi].succs {
            let Some(&si) = label_to_idx.get(succ.as_str()) else {
                continue;
            };
            match &mut in_states[si] {
                None => {
                    in_states[si] = Some(st_out.clone());
                    worklist.push_back(si);
                }
                Some(existing) => {
                    if merge_rc_state(existing, &st_out) {
                        worklist.push_back(si);
                    }
                }
            }
        }
    }

    // Final deterministic verification pass over all reachable blocks.
    for (bi, blk) in parsed.blocks.iter().enumerate() {
        if let Some(st_in) = in_states[bi].clone() {
            let _ = step_block_rc(&parsed.name, blk, &parsed.alloca_slots, st_in, true)?;
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn accepts_balanced_rc_with_inc_dec_and_slot_zeroing() {
        let ir = r#"
define internal i64 @taut_fn_clean(i64 %cond) {
entry:
  %slot = alloca i64, align 8
  %h = call i64 @taut_rc_alloc(i64 9, i64 2)
  store i64 %h, ptr %slot, align 8
  %c = icmp ne i64 %cond, 0
  br i1 %c, label %early_ret, label %normal_path

early_ret:
  %moved = load i64, ptr %slot, align 8
  store i64 0, ptr %slot, align 8
  ret i64 %moved

normal_path:
  %cur = load i64, ptr %slot, align 8
  call void @__tn_rc_inc(i64 %cur)
  %f0 = call i64 @__tn_slot_get(i64 %cur, i64 0)
  call void @__tn_rc_dec(i64 %cur)
  %still_ok = call i64 @__tn_slot_get(i64 %cur, i64 1)
  %end_v = load i64, ptr %slot, align 8
  call void @__tn_rc_dec(i64 %end_v)
  %sum = add i64 %f0, %still_ok
  ret i64 %sum
}
"#;
        verify_emitted_llvm_rc_balance(ir)
            .expect("balanced Perceus IR with slot zeroing and inc/dec credit must pass");
    }

    #[test]
    fn rejects_double_rc_dec_ssa_and_cross_block_slot() {
        // 1. Direct SSA double-dec without intervening `rc_inc`
        let bad_ssa = r#"
define internal i64 @taut_fn_double_dec_ssa() {
entry:
  %h = call i64 @taut_rc_alloc(i64 4, i64 4)
  call void @__tn_rc_dec(i64 %h)
  call void @__tn_rc_dec(i64 %h)
  ret i64 0
}
"#;
        let err1 = verify_emitted_llvm_rc_balance(bad_ssa)
            .expect_err("must reject duplicate rc_dec on same SSA handle");
        assert!(err1.contains("double-dec") && err1.contains("%h"), "err1: {err1}");

        // 2. Cross-block stack-slot double-dec (`DEF-04` early-branch dec without zeroing slot)
        let bad_slot = r#"
define internal i64 @taut_fn_double_dec_slot(i64 %cond) {
entry:
  %slot = alloca i64, align 8
  %h = call i64 @taut_rc_alloc(i64 10000, i64 2)
  store i64 %h, ptr %slot, align 8
  %c = icmp ne i64 %cond, 0
  br i1 %c, label %err_branch, label %cleanup

err_branch:
  %v1 = load i64, ptr %slot, align 8
  call void @__tn_rc_dec(i64 %v1)
  br label %cleanup

cleanup:
  %v2 = load i64, ptr %slot, align 8
  call void @__tn_rc_dec(i64 %v2)
  ret i64 0
}
"#;
        let err2 = verify_emitted_llvm_rc_balance(bad_slot)
            .expect_err("must reject cross-block stack-slot double-dec when slot is not zeroed");
        assert!(err2.contains("double-dec") && err2.contains("%v2"), "err2: {err2}");
    }

    #[test]
    fn rejects_use_after_dec_on_deref_and_return() {
        let bad_deref = r#"
define internal i64 @taut_fn_uaf_slot_get() {
entry:
  %h = call i64 @taut_rc_alloc(i64 9, i64 2)
  call void @__tn_rc_dec(i64 %h)
  %x = call i64 @__tn_slot_get(i64 %h, i64 0)
  ret i64 %x
}
"#;
        let err1 = verify_emitted_llvm_rc_balance(bad_deref)
            .expect_err("must reject @__tn_slot_get after @__tn_rc_dec");
        assert!(err1.contains("use-after-dec") && err1.contains("%h"), "err1: {err1}");

        let bad_ret = r#"
define internal i64 @taut_fn_uaf_return() {
entry:
  %h = call i64 @taut_rc_alloc(i64 4, i64 2)
  call void @__tn_rc_dec(i64 %h)
  ret i64 %h
}
"#;
        let err2 = verify_emitted_llvm_rc_balance(bad_ret)
            .expect_err("must reject returning already-decremented SSA handle");
        assert!(err2.contains("use-after-dec") && err2.contains("%h"), "err2: {err2}");
    }

    #[test]
    fn rejects_post_terminator_instruction_def05() {
        let bad_term = r#"
define internal i64 @taut_fn_post_terminator(i64 %x) {
entry:
  ret i64 %x
  %dead = add i64 %x, 1
}
"#;
        let err = verify_emitted_llvm_rc_balance(bad_term)
            .expect_err("must reject instruction emitted after `ret` terminator (DEF-05)");
        assert!(
            err.contains("DEF-05") && err.contains("post-terminator"),
            "err: {err}"
        );
    }

    #[test]
    fn accepts_multiline_switch_terminator_and_valid_blocks() {
        let ok_sw = r#"
define internal i64 @taut_fn_switch(i64 %k) {
entry:
  switch i64 %k, label %def [
    i64 0, label %arm0
    i64 1, label %arm1
  ]
arm0:
  ret i64 10
arm1:
  ret i64 20
def:
  ret i64 30
}
"#;
        verify_emitted_llvm_rc_balance(ok_sw)
            .expect("multi-line LLVM switch jump table must be parsed cleanly");
    }

    #[test]
    fn def26_loop_match_fallthrough_clears_mres_slot_and_catches_stale_handle() {
        // Regression test for `DEF-26` (caught live by `rc_verify.rs` on `examples/web_app`!):
        // A `match` inside a loop that produces an owned RC handle without a wildcard `_` arm
        // MUST zero `%mres_*` on the fallthrough edge (`store i64 0, ptr %mres_*`) so iteration
        // `k-1`'s freed handle can never leak across the loop back-edge into iteration `k`.
        let src = r#"
fn step(i Int) Result[Option[Text], Text] {
    if i < 3 {
        Ok(Some("item_" ++ i.to_text()))
    } else {
        Ok(None)
    }
}

pub fn run_loop() Result[Int, Text] {
    var i = 0
    var total = 0
    while true {
        match step(i)? {
            Some(s) => {
                total += s.len()
                i += 1
            }
            None => {
                break
            }
        }
    }
    Ok(total)
}
"#;
        let prog = taut_syntax::parse(src).expect("parse def26 repro");
        let rep = taut_verify::check_program(&prog);
        assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);
        let ir = crate::llvm_aot::emit_llvm_ir_with_options(&prog, false)
            .expect("emit LLVM IR for def26 loop match");
        verify_emitted_llvm_rc_balance(&ir)
            .expect("MIR SSA loop-match IR must pass rc_verify with zero stale match slots");
        assert!(
            !ir.contains("%mres_"),
            "100% MIR-only SSA block-param codegen structurally eliminates legacy %mres_* slots (DEF-26)"
        );

        // Negative fault injection: verify `rc_verify` still catches DEF-26 loop-carried stale
        // `%mres_*` UAF fail-closed when a loop falls through without zeroing the match-result slot!
        let synthetic_def26_ok = r#"
define internal i64 @taut_fn_loop_match_def26(i64 %arg_0) {
entry:
  %mres_1 = alloca i64
  store i64 0, ptr %mres_1
  br label %loop_hdr
loop_hdr:
  %t0 = call i64 @taut_rc_alloc(i64 5, i64 1)
  store i64 %t0, ptr %mres_1
  %t1 = load i64, ptr %mres_1
  store i64 0, ptr %mres_1
  call void @__tn_rc_dec(i64 %t1)
  %cond = icmp ne i64 %arg_0, 0
  br i1 %cond, label %loop_hdr, label %done
done:
  %t2 = load i64, ptr %mres_1
  call void @__tn_rc_dec(i64 %t2)
  ret i64 0
}
"#;
        verify_emitted_llvm_rc_balance(synthetic_def26_ok)
            .expect("zeroed %mres_1 slot must pass rc_verify");
        let poisoned = synthetic_def26_ok.replace("  store i64 0, ptr %mres_1\n  call void @__tn_rc_dec", "  call void @__tn_rc_dec");
        let err = verify_emitted_llvm_rc_balance(&poisoned)
            .expect_err("rc_verify MUST catch DEF-26 loop-carried stale %mres_* UAF");
        assert!(
            err.contains("use-after-dec") || err.contains("double-dec"),
            "unexpected diagnostic: {err}"
        );
    }

    #[test]
    fn pure_taut_runtime_ir_files_pass_rc_balance_and_tbaa_verifiers() {
        use crate::llvm_aot::rt_compile::{PureRtUnit, get_or_compile_pure_rt_ir};
        for unit in [
            PureRtUnit::RtCore,
            PureRtUnit::CoreAbi,
            PureRtUnit::SyncAbi,
            PureRtUnit::PalDarwin,
            PureRtUnit::PalLinux,
            PureRtUnit::PalWindows,
        ] {
            let ir = get_or_compile_pure_rt_ir(unit)
                .unwrap_or_else(|e| panic!("{} failed on-demand runtime compile: {e}", unit.tag()));
            if unit != PureRtUnit::RtCore {
                verify_emitted_llvm_rc_balance(ir.as_str())
                    .unwrap_or_else(|e| panic!("{} failed static RC balance verifier: {e}", unit.tag()));
                crate::tbaa_verify::verify_emitted_llvm_tbaa_soundness(ir.as_str())
                    .unwrap_or_else(|e| panic!("{} failed static TBAA verifier: {e}", unit.tag()));
                // DEF-124 regression guard: zero leaked `taut_fn_*` external symbols!
                let leaked: Vec<&str> = ir
                    .lines()
                    .filter(|l| l.starts_with("define ") && !l.starts_with("define internal ") && l.contains("@taut_fn_"))
                    .collect();
                assert!(
                    leaked.is_empty(),
                    "DEF-124: {} leaked non-internal taut_fn_* symbols: {:?}",
                    unit.tag(),
                    leaked
                );
            }
        }
    }

    #[test]
    fn def134_rejects_borrowed_child_rc_inc_and_deref_after_parent_rc_dec() {
        // Exact pre-fix `DEF-134` miscompilation pattern from `kova/ir_utils.taut:443`
        // (`ir_count_preds`): `%mv_6` borrows field 0 of FreshOwned `%mv_5`, then `%mv_5` is
        // released BEFORE `%mv_6` is retained via `@__tn_rc_inc` -> heap-use-after-free!
        let broken_ir = r#"
define internal i64 @taut_fn_ir_count_preds(i64 %arg_0) {
entry:
  %mv_5 = call i64 @taut_rc_alloc(i64 10, i64 1)
  %mv_6 = call i64 @__tn_slot_get(i64 %mv_5, i64 0)
  call void @__tn_rc_dec(i64 %mv_5)
  %t5 = call i64 @__tn_rc_inc(i64 %mv_6)
  ret i64 %t5
}
"#;
        let err = verify_emitted_llvm_rc_balance(broken_ir)
            .expect_err("rc_verify MUST catch DEF-134 borrowed-child rc_inc after parent rc_dec");
        assert!(
            err.contains("DEF-134") && err.contains("%mv_6"),
            "unexpected diagnostic: {err}"
        );

        let broken_deref = r#"
define internal i64 @taut_fn_deref_after_parent_free(i64 %arg_0) {
entry:
  %mv_5 = call i64 @taut_rc_alloc(i64 10, i64 1)
  %mv_6 = call i64 @__tn_slot_get(i64 %mv_5, i64 0)
  call void @__tn_rc_dec(i64 %mv_5)
  %len = call i64 @__tn_rc_len(i64 %mv_6)
  ret i64 %len
}
"#;
        let err2 = verify_emitted_llvm_rc_balance(broken_deref)
            .expect_err("rc_verify MUST catch DEF-134 borrowed-child deref after parent rc_dec");
        assert!(
            err2.contains("DEF-134") && err2.contains("%mv_6"),
            "unexpected diagnostic: {err2}"
        );

        // Fixed ordering: retain `%mv_6` BEFORE releasing `%mv_5` must pass cleanly.
        let fixed_ir = r#"
define internal i64 @taut_fn_ir_count_preds_fixed(i64 %arg_0) {
entry:
  %mv_5 = call i64 @taut_rc_alloc(i64 10, i64 1)
  %mv_6 = call i64 @__tn_slot_get(i64 %mv_5, i64 0)
  %t5 = call i64 @__tn_rc_inc(i64 %mv_6)
  call void @__tn_rc_dec(i64 %mv_5)
  ret i64 %t5
}
"#;
        verify_emitted_llvm_rc_balance(fixed_ir)
            .expect("retaining borrowed child before parent rc_dec must pass rc_verify");
    }
}
