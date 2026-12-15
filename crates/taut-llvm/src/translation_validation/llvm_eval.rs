use super::mir_eval::{MAX_TV_BLOCK_VISITS, MAX_TV_CALL_DEPTH, MAX_TV_DEPTH, MAX_TV_SYM_BRANCHES};
use super::*;
use std::collections::BTreeSet;

// =================================================================================================
// 3. Formal LLVM IR Text Parser & Operational Semantics -> BvExpr
// =================================================================================================

#[derive(Debug, Clone)]
struct LlvmBlock {
    label: String,
    lines: Vec<String>,
}

pub(super) fn parse_llvm_operand(tok: &str, regs: &BTreeMap<String, BvExpr>) -> Result<BvExpr, String> {
    let t = tok.trim().trim_end_matches(',');
    if let Some(v) = regs.get(t) {
        return Ok(v.clone());
    }
    if t == "true" {
        return Ok(BvExpr::Const(1));
    }
    if t == "false" || t == "undef" || t == "poison" {
        return Ok(BvExpr::Const(0));
    }
    if let Ok(k) = t.parse::<i64>() {
        return Ok(BvExpr::Const(k));
    }
    if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        if let Ok(bits) = u64::from_str_radix(hex, 16) {
            return Ok(BvExpr::Const(bits as i64));
        }
    }
    if let Ok(f) = t.parse::<f64>() {
        return Ok(BvExpr::Const(f.to_bits() as i64));
    }
    Err(format!("unresolved LLVM operand `{}`", t))
}

#[derive(Debug, Clone)]
pub(super) struct TvLlvmFn {
    pub(super) params: Vec<String>,
    pub(super) entry_lbl: String,
    pub(super) blocks: BTreeMap<String, Vec<String>>,
    pub(super) block_order: BTreeMap<String, usize>,
    /// Positively `true` ONLY for `define internal ` or `define private ` linkage.
    /// `define hidden ` has external linkage with hidden DSO visibility and is `false`!
    pub(super) is_local_linkage: bool,
    /// Shared module-level `.rodata` `@.cobj.*` constant list objects (`@sym -> (tag, len, elems)`).
    pub(super) const_objs: std::sync::Arc<BTreeMap<String, (i64, i64, Vec<i64>)>>,
}

fn decode_llvm_c_bytes(s: &str) -> Option<Vec<u8>> {
    let mut out = Vec::new();
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'\\' {
            if i + 2 >= bytes.len() {
                return None;
            }
            let hex = std::str::from_utf8(&bytes[i + 1..i + 3]).ok()?;
            let b = u8::from_str_radix(hex, 16).ok()?;
            out.push(b);
            i += 3;
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    Some(out)
}

fn parse_llvm_const_obj_global(t: &str) -> Option<(String, (i64, i64, Vec<i64>))> {
    if !t.starts_with("@.cobj.") {
        return None;
    }
    let (lhs, rhs) = t.split_once('=')?;
    let sym = lhs.trim().to_string();
    let (_, after_const) = rhs.split_once("constant ")?;
    let first_open = after_const.find('{')?;
    let first_close = after_const[first_open..].find('}')? + first_open;
    let init_part = after_const[first_close + 1..].trim();
    let init_open = init_part.find('{')?;
    let init_close = init_part.rfind('}')?;
    let fields = init_part[init_open + 1..init_close].trim();
    let c_pos = fields.find("c\"")?;
    let header = fields[..c_pos].trim().trim_end_matches(',');
    let mut hdr_vals = Vec::new();
    for part in header.split(',') {
        let pt = part.trim();
        if let Some(num_s) = pt.strip_prefix("i64 ")
            && let Ok(v) = num_s.trim().parse::<i64>()
        {
            hdr_vals.push(v);
        }
    }
    if hdr_vals.len() < 4 {
        return None;
    }
    let tag = hdr_vals[1];
    let len = hdr_vals[2];
    if tag != taut_rt_src::abi::TAG_LIST || !(0..=64).contains(&len) {
        return None;
    }
    let after_c = &fields[c_pos + 2..];
    let end_q = after_c.find('"')?;
    let raw = decode_llvm_c_bytes(&after_c[..end_q])?;
    if raw.len() < (len as usize) * 8 {
        return None;
    }
    let mut elems = Vec::with_capacity(len as usize);
    for idx in 0..(len as usize) {
        let mut chunk = [0u8; 8];
        chunk.copy_from_slice(&raw[idx * 8..idx * 8 + 8]);
        elems.push(i64::from_le_bytes(chunk));
    }
    Some((sym, (tag, len, elems)))
}

fn strip_llvm_comment(s: &str) -> &str {
    let mut in_quotes = false;
    let bytes = s.as_bytes();
    for i in 0..bytes.len() {
        match bytes[i] {
            b'"' => in_quotes = !in_quotes,
            b';' if !in_quotes => return s[..i].trim(),
            _ => {}
        }
    }
    s.trim()
}

fn find_matching_paren(s: &str, open_idx: usize) -> Option<usize> {
    let mut depth = 0usize;
    for (off, ch) in s[open_idx..].char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return Some(open_idx + off);
                }
            }
            _ => {}
        }
    }
    None
}

/// Collects every `@taut_fn...` (or `@"taut_fn..."`) symbol occurrence on a stripped LLVM IR line,
/// returning `(at_byte_idx, end_byte_idx, unquoted_sym_name)`.
fn collect_taut_fn_refs(t: &str) -> Vec<(usize, usize, String)> {
    let bytes = t.as_bytes();
    let mut out = Vec::new();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'@' {
            let start = i;
            if i + 1 < bytes.len() && bytes[i + 1] == b'"' {
                if let Some(rel_end) = t[i + 2..].find('"') {
                    let sym = &t[i + 2..i + 2 + rel_end];
                    let end = i + 2 + rel_end + 1;
                    if sym.starts_with("taut_fn_") || sym.starts_with("taut_fn.") {
                        out.push((start, end, sym.to_string()));
                    }
                    i = end;
                    continue;
                }
            } else {
                let mut end = i + 1;
                while end < bytes.len()
                    && (bytes[end].is_ascii_alphanumeric()
                        || matches!(bytes[end], b'_' | b'.' | b'$' | b'-'))
                {
                    end += 1;
                }
                let sym = &t[i + 1..end];
                if sym.starts_with("taut_fn_") || sym.starts_with("taut_fn.") {
                    out.push((start, end, sym.to_string()));
                }
                i = end;
                continue;
            }
        }
        i += 1;
    }
    out
}

/// Returns `true` iff the `@sym` occurrence spanning `at_pos..end_pos` on an in-function LLVM IR
/// instruction line `t` is strictly a direct callee of `call`/`invoke` (never passed as a
/// function-pointer argument, stored, returned, or bitcast).
fn is_direct_call_callee(t: &str, at_pos: usize, end_pos: usize) -> bool {
    if !t[end_pos..].trim_start().starts_with('(') {
        return false;
    }
    let before = t[..at_pos].trim_end();
    // Strip optional `%dst = ` assignment prefix.
    let call_prefix = before
        .split_once(" = ")
        .map(|(_, rhs)| rhs.trim_start())
        .unwrap_or(before);
    let is_call_like = call_prefix.starts_with("call ")
        || call_prefix.starts_with("tail call ")
        || call_prefix.starts_with("musttail call ")
        || call_prefix.starts_with("notail call ")
        || call_prefix.starts_with("invoke ");
    if !is_call_like {
        return false;
    }
    // Must not be inside an outer call's argument list (balanced parens before `@sym` must be 0
    // for function-type signatures, wait: `call i64 (i64) @sym(` has closed parens before `@sym`,
    // whereas `call void @ext(ptr @sym)` has an UNCLOSED `(` before `@sym`!).
    let mut paren_depth = 0isize;
    for ch in call_prefix.chars() {
        match ch {
            '(' => paren_depth += 1,
            ')' => paren_depth -= 1,
            _ => {}
        }
    }
    paren_depth == 0
}

pub(super) fn parse_all_llvm_fns(ir: &str) -> BTreeMap<String, TvLlvmFn> {
    let mut out = BTreeMap::new();
    let mut escaped_syms: BTreeSet<String> = BTreeSet::new();
    let mut const_objs_map: BTreeMap<String, (i64, i64, Vec<i64>)> = BTreeMap::new();
    let empty_const_objs = std::sync::Arc::new(BTreeMap::new());
    let mut in_any_fn = false;
    let mut cur_sym: Option<String> = None;
    let mut cur_params: Vec<String> = Vec::new();
    let mut cur_blocks: Vec<LlvmBlock> = Vec::new();
    let mut cur_label = String::from("entry");
    let mut cur_lines: Vec<String> = Vec::new();
    let mut cur_is_local = false;
    let mut saw_any_label = false;

    for raw in ir.lines() {
        let t = strip_llvm_comment(raw);
        if !in_any_fn {
            if t.starts_with("define ") && t.ends_with('{') {
                in_any_fn = true;
                if (t.contains("@taut_fn_") || t.contains("@taut_fn.") || t.contains("@\"taut_fn"))
                    && let Some(at_pos) = t
                        .find("@taut_fn_")
                        .or_else(|| t.find("@taut_fn."))
                        .or_else(|| t.find("@\"taut_fn"))
                {
                    let after_at = &t[at_pos + 1..];
                    if let Some(lp_rel) = after_at.find('(') {
                        let sym = after_at[..lp_rel].trim().trim_matches('"').to_string();
                        let lp = at_pos + 1 + lp_rel;
                        if let Some(rp) = find_matching_paren(t, lp) {
                            cur_sym = Some(sym);
                            // Require positively established module-local linkage (`internal` or `private`).
                            // `define hidden` is external linkage with hidden DSO visibility — never local!
                            cur_is_local = t.starts_with("define internal ")
                                || t.starts_with("define private ");
                            cur_params.clear();
                            cur_blocks.clear();
                            cur_lines.clear();
                            saw_any_label = false;
                            let mut unnamed_idx = 0usize;
                            for part in t[lp + 1..rp].split(',') {
                                let pt = part.trim();
                                if !pt.is_empty() {
                                    let tok = pt.split_whitespace().last().unwrap_or("");
                                    if tok.starts_with('%') {
                                        cur_params.push(tok.to_string());
                                    } else {
                                        cur_params.push(format!("%{}", unnamed_idx));
                                        unnamed_idx += 1;
                                    }
                                }
                            }
                            // In LLVM IR, an unnamed entry block has label `%<unnamed_param_count>`.
                            cur_label = unnamed_idx.to_string();
                        }
                    }
                }
                continue;
            }
            // Module-level escape scan: ANY alias (`@pub = alias ..., ptr @taut_fn_x`),
            // global initializer/vtable, or `ifunc` referencing `@taut_fn_*` (other than
            // `declare` and LLVM's `@llvm.used` / `@llvm.compiler.used` GC-root lists)
            // allows external callers to bypass Taut's caller-checked preconditions!
            if !t.is_empty()
                && !t.starts_with("declare ")
                && !t.starts_with("@llvm.used ")
                && !t.starts_with("@llvm.used=")
                && !t.starts_with("@llvm.compiler.used ")
                && !t.starts_with("@llvm.compiler.used=")
            {
                for (_, _, sym) in collect_taut_fn_refs(t) {
                    escaped_syms.insert(sym);
                }
                if let Some((csym, cdef)) = parse_llvm_const_obj_global(t) {
                    const_objs_map.insert(csym, cdef);
                }
            }
            continue;
        }
        if t == "}" {
            in_any_fn = false;
            if !cur_lines.is_empty() || !cur_blocks.is_empty() {
                cur_blocks.push(LlvmBlock {
                    label: cur_label.clone(),
                    lines: std::mem::take(&mut cur_lines),
                });
            }
            if let Some(sym) = cur_sym.take() {
                if !cur_blocks.is_empty() {
                    let entry_lbl = cur_blocks[0].label.clone();
                    let mut blocks = BTreeMap::new();
                    let mut block_order = BTreeMap::new();
                    for (i, b) in cur_blocks.drain(..).enumerate() {
                        block_order.insert(b.label.clone(), i);
                        blocks.insert(b.label, b.lines);
                    }
                    out.insert(
                        sym,
                        TvLlvmFn {
                            params: std::mem::take(&mut cur_params),
                            entry_lbl,
                            blocks,
                            block_order,
                            is_local_linkage: cur_is_local,
                            const_objs: std::sync::Arc::clone(&empty_const_objs),
                        },
                    );
                }
            }
            continue;
        }
        if t.is_empty() {
            continue;
        }
        // In-function address-taken escape scan (even inside non-`taut_fn` functions like `@main`):
        // taking the address of `@taut_fn_*` (not a direct `call`/`invoke` callee) escapes it!
        for (at_pos, end_pos, sym) in collect_taut_fn_refs(t) {
            if !is_direct_call_callee(t, at_pos, end_pos) {
                escaped_syms.insert(sym);
            }
        }
        if cur_sym.is_none() {
            continue;
        }
        if let Some(lbl) = t.strip_suffix(':') {
            if !cur_lines.is_empty() {
                cur_blocks.push(LlvmBlock {
                    label: cur_label.clone(),
                    lines: std::mem::take(&mut cur_lines),
                });
            }
            cur_label = lbl.trim().to_string();
            saw_any_label = true;
        } else {
            let _ = saw_any_label;
            cur_lines.push(t.to_string());
        }
    }
    for sym in escaped_syms {
        if let Some(f) = out.get_mut(&sym) {
            f.is_local_linkage = false;
        }
    }
    if !const_objs_map.is_empty() {
        let shared = std::sync::Arc::new(const_objs_map);
        for f in out.values_mut() {
            f.const_objs = std::sync::Arc::clone(&shared);
        }
    }
    out
}

#[derive(Debug, Clone)]
pub(super) struct LlvmMemState {
    pub(super) slots: BTreeMap<String, BvExpr>,
    pub(super) ptr_map: BTreeMap<String, (String, i64)>,
    pub(super) ptr_handles: BTreeMap<i64, (String, i64)>,
    pub(super) enum_tags: BTreeMap<i64, i64>,
    pub(super) list_lens: BTreeMap<i64, i64>,
    pub(super) enum_slots: BTreeMap<(i64, i64), BvExpr>,
    /// Shared module-level `.rodata` `@.cobj.*` constant list definitions.
    pub(super) const_objs: std::sync::Arc<BTreeMap<String, (i64, i64, Vec<i64>)>>,
    /// Separate SSA aggregate handle table (disjoint from scalar `regs` / `enum_slots` so no
    /// 64-bit scalar arithmetic result can ever collide with an `insertvalue` aggregate handle!).
    pub(super) agg_handles: BTreeMap<String, BvExpr>,
    /// Separate stack-slot aggregate handle table for `store`/`load` of `{ ... }` aggregates.
    pub(super) agg_slot_handles: BTreeMap<String, BvExpr>,
    /// Field values of `insertvalue`-constructed `{ ... }` aggregates keyed by `(agg_id, field_idx)`.
    pub(super) agg_fields: BTreeMap<(i64, i64), BvExpr>,
    pub(super) next_ptr_id: i64,
    pub(super) next_agg_id: i64,
}

impl LlvmMemState {
    pub(super) fn new_with_const_objs(
        const_objs: std::sync::Arc<BTreeMap<String, (i64, i64, Vec<i64>)>>,
    ) -> Self {
        Self {
            slots: BTreeMap::new(),
            ptr_map: BTreeMap::new(),
            ptr_handles: BTreeMap::new(),
            enum_tags: BTreeMap::new(),
            list_lens: BTreeMap::new(),
            enum_slots: BTreeMap::new(),
            const_objs,
            agg_handles: BTreeMap::new(),
            agg_slot_handles: BTreeMap::new(),
            agg_fields: BTreeMap::new(),
            next_ptr_id: -0x6000_0000_0000_0000i64,
            next_agg_id: 1,
        }
    }

    pub(super) fn materialize_const_obj(&mut self, sym: &str) -> Option<i64> {
        let (tag, len, elems) = self.const_objs.get(sym)?.clone();
        let hid = self.alloc_handle((sym.to_string(), 0));
        self.enum_tags.insert(hid, tag);
        self.list_lens.insert(hid, len);
        for (i, v) in elems.into_iter().enumerate() {
            let idx = i as i64;
            self.enum_slots.insert((hid, idx), BvExpr::Const(v));
            self.slots
                .insert(Self::slot_key(sym, 5 + idx), BvExpr::Const(v));
        }
        Some(hid)
    }

    pub(super) fn alloc_agg_id(&mut self) -> i64 {
        let id = self.next_agg_id;
        self.next_agg_id += 1;
        id
    }

    pub(super) fn resolve_ptr(&self, tok: &str) -> (String, i64) {
        self.ptr_map
            .get(tok)
            .cloned()
            .unwrap_or_else(|| (tok.to_string(), 0))
    }

    pub(super) fn slot_key(base: &str, off: i64) -> String {
        if off == 0 {
            base.to_string()
        } else {
            format!("{}@{}", base, off)
        }
    }

    pub(super) fn store_ptr(&mut self, ptr_tok: &str, val: BvExpr) {
        let (base, off) = self.resolve_ptr(ptr_tok);
        self.slots.insert(Self::slot_key(&base, off), val);
    }

    pub(super) fn load_ptr(&self, ptr_tok: &str) -> Option<BvExpr> {
        let (base, off) = self.resolve_ptr(ptr_tok);
        self.slots.get(&Self::slot_key(&base, off)).cloned()
    }

    pub(super) fn alloc_handle(&mut self, loc: (String, i64)) -> i64 {
        let id = self.next_ptr_id;
        // Reserve a 64 KiB non-overlapping address range per handle so byte-offset pointer
        // arithmetic (`add i64 %base, 24` -> `inttoptr`) resolves cleanly back to `(base, off + delta/8)`.
        self.next_ptr_id = self.next_ptr_id.wrapping_sub(0x1_0000);
        self.ptr_handles.insert(id, loc);
        id
    }

    /// Merges newly allocated heap state from a branch or callee back into `self` without
    /// clobbering caller-local `%alloca` stack slots or `ptr_map`.
    pub(super) fn merge_heap_from(&mut self, other: &LlvmMemState) {
        if other.next_ptr_id < self.next_ptr_id {
            self.next_ptr_id = other.next_ptr_id;
        }
        if other.next_agg_id > self.next_agg_id {
            self.next_agg_id = other.next_agg_id;
        }
        for (k, v) in &other.agg_fields {
            self.agg_fields.entry(*k).or_insert_with(|| v.clone());
        }
        for (k, v) in &other.ptr_handles {
            self.ptr_handles.entry(*k).or_insert_with(|| v.clone());
        }
        for (k, v) in &other.enum_tags {
            self.enum_tags.entry(*k).or_insert(*v);
        }
        for (k, v) in &other.list_lens {
            self.list_lens.entry(*k).or_insert(*v);
        }
        for (k, v) in &other.enum_slots {
            self.enum_slots.entry(*k).or_insert_with(|| v.clone());
        }
        for (k, v) in &other.slots {
            if k.starts_with('@') {
                self.slots.entry(k.clone()).or_insert_with(|| v.clone());
            }
        }
    }
}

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
    let Some(at_pos) = after_call.find('@') else {
        return Ok(None);
    };
    let rest = &after_call[at_pos + 1..];
    let Some(lp) = rest.find('(') else {
        return Ok(None);
    };
    let sym = rest[..lp].trim().to_string();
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
                if itoks.len() >= 4 {
                    if let Some(hid) = mem.materialize_const_obj(itoks[1]) {
                        args.push(BvExpr::Const(hid));
                        continue;
                    }
                    if let Some(tag_str) = itoks[1].strip_prefix("@.unit_enum.")
                        && let Ok(tag) = tag_str.parse::<i64>()
                    {
                        let hid = mem.alloc_handle((itoks[1].to_string(), 0));
                        mem.enum_tags.insert(hid, tag);
                        args.push(BvExpr::Const(hid));
                        continue;
                    }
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

/// Evaluates `@llvm.{s,u}{add,sub,mul}.with.overflow.iN` and `extractvalue { iN, i1 } %t, {0,1}`.
/// Uses structural aggregate type parsing (whitespace-insensitive, e.g. `{i64,i1}` or `{ i64, i1 }`),
/// stores overflow flags strictly in `ov_flags` (disjoint from scalar `regs` and `agg_handles`),
/// and fails closed (`TV_HARD_FAIL`) on unresolved overflow extraction BEFORE any generic fallback.
pub(super) fn try_eval_llvm_overflow_op_with_flag(
    rhs: &str,
    regs: &BTreeMap<String, BvExpr>,
    ov_flags: &BTreeMap<String, BvExpr>,
    agg_handles: &BTreeMap<String, BvExpr>,
    agg_fields: &BTreeMap<(i64, i64), BvExpr>,
) -> Option<Result<(BvExpr, Option<BvExpr>), String>> {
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
                && let Some(ev) = eval_llvm_sym_handle_partial(agg_h, &|hid| {
                    agg_fields.get(&(hid, 0)).cloned()
                })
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
                && let Some(ev) = eval_llvm_sym_handle_partial(agg_h, &|hid| {
                    agg_fields.get(&(hid, 1)).cloned()
                })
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
                                    found_val = entry_aggs.get(vt).cloned();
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
            if let Some((_, after_ty)) = parse_llvm_struct_type(rest) {
                if let Some((val_part, ptr_part)) = after_ty.split_once(',') {
                    let val_tok = val_part.trim();
                    let ptr_tok = ptr_part
                        .trim()
                        .split_whitespace()
                        .nth(1)
                        .ok_or_else(|| format!("malformed aggregate store ptr: `{}`", line))?;
                    let (base, off) = mem.resolve_ptr(ptr_tok);
                    let key = LlvmMemState::slot_key(&base, off);
                    if let Some(agg_h) = mem.agg_handles.get(val_tok).cloned() {
                        mem.agg_slot_handles.insert(key, agg_h);
                        continue;
                    }
                    return Err(format!("store of unknown aggregate `{}`", val_tok));
                }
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
    if let Some(ov_res) = try_eval_llvm_overflow_op_with_flag(
        rhs,
        regs,
        ov_flags,
        &mem.agg_handles,
        &mem.agg_fields,
    ) {
        let (val, ov_flag) = ov_res?;
        if let Some(fv) = ov_flag {
            ov_flags.insert(dst.clone(), fv);
        } else {
            ov_flags.remove(&dst);
        }
        mem.agg_handles.remove(&dst);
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
            if let Some(hid) = mem.materialize_const_obj(toks[1]) {
                regs.insert(dst, BvExpr::Const(hid));
                return Ok(());
            }
            if let Some(tag_str) = toks[1].strip_prefix("@.unit_enum.") {
                if let Ok(tag) = tag_str.parse::<i64>() {
                    let hid = mem.alloc_handle((toks[1].to_string(), 0));
                    mem.enum_tags.insert(hid, tag);
                    regs.insert(dst, BvExpr::Const(hid));
                    return Ok(());
                }
            }
            let loc = mem.resolve_ptr(toks[1]);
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
                let hid = mem.alloc_handle((base, 0));
                mem.enum_tags.insert(hid, *tag);
                mem.list_lens.insert(hid, *nfields);
                regs.insert(dst, BvExpr::Const(hid));
                return Ok(());
            }
        }
        if sym == "__tn_rc_ensure_unique" && cargs.len() == 1 {
            if let BvExpr::Const(old_hid) = &cargs[0] {
                let base = format!("@cow_{}", mem.next_ptr_id.unsigned_abs());
                let new_hid = mem.alloc_handle((base.clone(), 0));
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
                let hid = mem.alloc_handle((base, 0));
                mem.list_lens.insert(hid, *n);
                for idx_i in 0..*n {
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
                    let new_hid = mem.alloc_handle((base, 0));
                    if let Some(&tg) = mem.enum_tags.get(old_hid) {
                        mem.enum_tags.insert(new_hid, tg);
                    }
                    for idx_i in 0..ll {
                        if let Some(v) = mem.enum_slots.get(&(*old_hid, idx_i)).cloned() {
                            mem.enum_slots.insert((new_hid, idx_i), v);
                        }
                    }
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
            let hid = mem.alloc_handle((base, 0));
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
                    mem.merge_heap_from(&cmem_out);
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
        // `insertvalue { ... } <agg>, <ty> <val>, <idx>`
        // Stored strictly in `mem.agg_handles` + `mem.agg_fields` (never scalar `regs` or
        // `enum_slots`), eliminating any possibility of scalar bitvector/handle collision!
        if let Some((_, after_ty)) = parse_llvm_struct_type(rest) {
            let parts: Vec<&str> = after_ty.split(',').map(|s| s.trim()).collect();
            if parts.len() == 3 {
                let agg_tok = parts[0];
                let val_tok = parts[1].split_whitespace().last().unwrap_or("");
                if let Ok(idx_i) = parts[2].parse::<i64>() {
                    let val = parse_llvm_operand(val_tok, regs)?.simplify();
                    let new_aid = mem.alloc_agg_id();
                    if let Some(BvExpr::Const(old_aid)) = mem.agg_handles.get(agg_tok).cloned() {
                        let existing: Vec<(i64, BvExpr)> = mem
                            .agg_fields
                            .range((old_aid, i64::MIN)..=(old_aid, i64::MAX))
                            .map(|(&(_, k), v)| (k, v.clone()))
                            .collect();
                        for (k, v) in existing {
                            mem.agg_fields.insert((new_aid, k), v);
                        }
                    }
                    mem.agg_fields.insert((new_aid, idx_i), val);
                    mem.agg_handles.insert(dst.clone(), BvExpr::Const(new_aid));
                    regs.remove(&dst);
                    return Ok(());
                }
            }
        }
    }
    if let Some(rest) = rhs.strip_prefix("extractvalue ") {
        // `extractvalue { ... } <agg>, <idx>`: ONLY resolves from `mem.agg_handles` +
        // `mem.agg_fields` (never scalar `regs`), failing closed on unknown aggregates!
        if let Some((_, after_ty)) = parse_llvm_struct_type(rest) {
            if let Some((agg_part, idx_part)) = after_ty.split_once(',') {
                if let Ok(idx_i) = idx_part.trim().parse::<i64>() {
                    let agg_tok = agg_part.trim();
                    if let Some(agg_h) = mem.agg_handles.get(agg_tok)
                        && let Some(ev) = eval_llvm_sym_handle_partial(agg_h, &|aid| {
                            mem.agg_fields.get(&(aid, idx_i)).cloned()
                        })
                    {
                        regs.insert(dst, ev);
                        return Ok(());
                    }
                    return Err(format!(
                        "{}unresolved aggregate extractvalue `{}` field {}",
                        TV_HARD_FAIL_PREFIX, agg_tok, idx_i
                    ));
                }
            }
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
                            found_val = mem.agg_handles.get(vt).cloned();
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
        if let Some((_, after_ty)) = parse_llvm_struct_type(rest) {
            if let Some(ptr_part) = after_ty.strip_prefix(',').map(str::trim) {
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
                mem.agg_handles.insert(dst.clone(), agg_h);
                regs.remove(&dst);
                return Ok(());
            }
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
        while ti < toks.len() && toks[ti] == "nneg" {
            ti += 1;
        }
        if ti + 3 < toks.len() {
            let v = parse_llvm_operand(toks[ti + 1], regs)?;
            let src_bits: u8 = parse_llvm_int_bits(toks[ti]).unwrap_or(64);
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
        while ti < toks.len() && matches!(toks[ti], "nuw" | "nsw") {
            ti += 1;
        }
        if ti + 3 < toks.len() {
            let v = parse_llvm_operand(toks[ti + 1], regs)?;
            let dst_bits: u8 = parse_llvm_int_bits(toks[ti + 3]).unwrap_or(64);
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
        while ti < toks.len() && toks[ti] == "samesign" {
            ti += 1;
        }
        if ti + 3 < toks.len() {
            let pred = toks[ti];
            let bits = parse_llvm_int_bits(toks[ti + 1]).unwrap_or(64);
            let raw_a = parse_llvm_operand(toks[ti + 2], regs)?;
            let raw_b = parse_llvm_operand(toks[ti + 3], regs)?;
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
        // `select [fast-math flags...] i1 %c, <ty> %t, <ty> %e` (supports both scalar and `{ ... }`)
        if let Some((cond_part, after_cond)) = rest.split_once(',') {
            let c = parse_llvm_operand(cond_part.split_whitespace().last().unwrap_or(""), regs)?;
            if let Some((_, after_t_ty)) = parse_llvm_struct_type(after_cond)
                && let Some((t_tok, after_t)) = after_t_ty.split_once(',')
                && let Some((_, e_tok)) = parse_llvm_struct_type(after_t)
            {
                let t = mem
                    .agg_handles
                    .get(t_tok.trim())
                    .cloned()
                    .ok_or_else(|| format!("select on unknown aggregate `{}`", t_tok.trim()))?;
                let e = mem
                    .agg_handles
                    .get(e_tok.trim())
                    .cloned()
                    .ok_or_else(|| format!("select on unknown aggregate `{}`", e_tok.trim()))?;
                mem.agg_handles
                    .insert(dst.clone(), BvExpr::Ite(Box::new(c), Box::new(t), Box::new(e)));
                regs.remove(&dst);
                return Ok(());
            }
            let parts: Vec<&str> = rest.split(',').map(|s| s.trim()).collect();
            if parts.len() == 3 {
                let t = parse_llvm_operand(parts[1].split_whitespace().last().unwrap_or(""), regs)?;
                let e = parse_llvm_operand(parts[2].split_whitespace().last().unwrap_or(""), regs)?;
                regs.insert(dst, BvExpr::Ite(Box::new(c), Box::new(t), Box::new(e)));
                return Ok(());
            }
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
    let (expr, trap, _) = eval_llvm_block_with_assumes(
        llvm_fns,
        &f.blocks,
        &f.entry_lbl,
        None,
        regs,
        BTreeMap::new(),
        LlvmMemState::new_with_const_objs(std::sync::Arc::clone(&f.const_objs)),
        &BTreeMap::new(),
        0,
        0,
        &mut sym_branches,
        BvExpr::Const(1),
        &mut emitted_assume_checks,
    )?;
    Ok((expr, trap, emitted_assume_checks))
}

#[allow(dead_code)]
pub(super) fn encode_llvm_fn(
    llvm_fns: &BTreeMap<String, TvLlvmFn>,
    sym: &str,
) -> Result<BvExpr, String> {
    encode_llvm_fn_full(llvm_fns, sym).map(|(e, _, _)| e)
}

