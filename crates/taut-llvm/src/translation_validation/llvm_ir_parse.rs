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
    if t == "false" {
        return Ok(BvExpr::Const(0));
    }
    if t == "undef" || t == "poison" {
        return Err(format!(
            "{}reachable LLVM `{}` operand cannot be materialized as 0 (fail closed)",
            TV_HARD_FAIL_PREFIX, t
        ));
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
    /// Module-level globals declared with `unnamed_addr` or `local_unnamed_addr` (`@sym`), whose
    /// pointer address identity is unspecified per LLVM LangRef (may be merged or duplicated).
    pub(super) unnamed_addr_globals: std::sync::Arc<BTreeSet<String>>,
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
    let (end, decoded) = scan_llvm_at_symbol(t, 0)?;
    if !decoded.starts_with(".cobj.") {
        return None;
    }
    let sym = format!("@{}", decoded);
    let rhs = t[end..].trim_start().strip_prefix('=')?;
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

/// Returns `Some("@sym")` iff `t` declares a module-level global with `unnamed_addr` or
/// `local_unnamed_addr` (whose address identity is unspecified per LLVM LangRef).
fn parse_llvm_global_unnamed_addr(t: &str) -> Option<String> {
    let (end, decoded) = scan_llvm_at_symbol(t, 0)?;
    let rhs = t[end..].trim_start().strip_prefix('=')?;
    let prefix_end = rhs.find(['{', '[', '"', '(']).unwrap_or(rhs.len());
    let prefix = &rhs[..prefix_end];
    if prefix
        .split_whitespace()
        .any(|tok| matches!(tok, "unnamed_addr" | "local_unnamed_addr"))
    {
        Some(format!("@{}", decoded))
    } else {
        None
    }
}

/// Advances past an LLVM double-quoted literal or quoted identifier starting at `open_quote`
/// (`bytes[open_quote] == b'"'`), honoring `\\` and `\XX` hex escapes.
pub(super) fn scan_llvm_quoted_end(bytes: &[u8], open_quote: usize) -> usize {
    let mut i = open_quote + 1;
    while i < bytes.len() {
        if bytes[i] == b'\\' && i + 1 < bytes.len() {
            if bytes[i + 1] == b'\\' {
                i += 2;
                continue;
            }
            if i + 2 < bytes.len()
                && bytes[i + 1].is_ascii_hexdigit()
                && bytes[i + 2].is_ascii_hexdigit()
            {
                i += 3;
                continue;
            }
        }
        if bytes[i] == b'"' {
            return i + 1;
        }
        i += 1;
    }
    bytes.len()
}

/// Finds the first `@` character outside quoted local identifiers (`%"..."`) and string literals
/// (`"..."`, `c"..."`).
pub(super) fn find_llvm_at_outside_quotes(s: &str) -> Option<usize> {
    let bytes = s.as_bytes();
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
        if bytes[i] == b'@' {
            return Some(i);
        }
        i += 1;
    }
    None
}

pub(super) fn strip_llvm_comment(s: &str) -> &str {
    let bytes = s.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'"' {
            i = scan_llvm_quoted_end(bytes, i);
            continue;
        }
        if bytes[i] == b';' {
            return s[..i].trim();
        }
        i += 1;
    }
    s.trim()
}

pub(super) fn find_matching_paren(s: &str, open_idx: usize) -> Option<usize> {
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

/// Decodes LLVM quoted identifier escapes (`\XX` two-hex-digit byte escapes and `\\`) into the
/// canonical symbol name so `@"taut_fn_need\5Fpos"` and `@"\74aut_fn_need_pos"` both decode to
/// `"taut_fn_need_pos"`.
pub(super) fn decode_llvm_quoted_ident(raw: &str) -> String {
    let bytes = raw.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'\\' && i + 1 < bytes.len() {
            if bytes[i + 1] == b'\\' {
                out.push(b'\\');
                i += 2;
                continue;
            }
            if i + 2 < bytes.len()
                && let Ok(hex) = std::str::from_utf8(&bytes[i + 1..i + 3])
                && let Ok(b) = u8::from_str_radix(hex, 16)
            {
                out.push(b);
                i += 3;
                continue;
            }
        }
        out.push(bytes[i]);
        i += 1;
    }
    String::from_utf8_lossy(&out).into_owned()
}

/// Scans an LLVM `@sym` or `@"..."` symbol starting at byte index `at_pos` (`t.as_bytes()[at_pos] == b'@'`),
/// returning `(end_byte_idx, decoded_sym_name)`.
pub(super) fn scan_llvm_at_symbol(t: &str, at_pos: usize) -> Option<(usize, String)> {
    let bytes = t.as_bytes();
    if at_pos >= bytes.len() || bytes[at_pos] != b'@' {
        return None;
    }
    if at_pos + 1 < bytes.len() && bytes[at_pos + 1] == b'"' {
        let mut i = at_pos + 2;
        while i < bytes.len() {
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                if bytes[i + 1] == b'\\' {
                    i += 2;
                    continue;
                }
                if i + 2 < bytes.len()
                    && bytes[i + 1].is_ascii_hexdigit()
                    && bytes[i + 2].is_ascii_hexdigit()
                {
                    i += 3;
                    continue;
                }
            }
            if bytes[i] == b'"' {
                let decoded = decode_llvm_quoted_ident(&t[at_pos + 2..i]);
                return Some((i + 1, decoded));
            }
            i += 1;
        }
        None
    } else {
        let mut end = at_pos + 1;
        while end < bytes.len()
            && (bytes[end].is_ascii_alphanumeric()
                || matches!(bytes[end], b'_' | b'.' | b'$' | b'-'))
        {
            end += 1;
        }
        if end == at_pos + 1 {
            return None;
        }
        Some((end, t[at_pos + 1..end].to_string()))
    }
}

/// Collects every `@taut_fn...` (including quoted/hex-escaped `@"taut_fn_need\5Fpos"`) symbol
/// occurrence on a stripped LLVM IR line, returning `(at_byte_idx, end_byte_idx, decoded_sym_name)`.
/// Tokenizes quoted local identifiers (`%"..."`) and string literals (`"..."`) BEFORE scanning for
/// `@` so `%"@" = ptrtoint ptr @"taut_fn_need\5Fpos" to i64` never eats the real global reference!
pub(super) fn collect_taut_fn_refs(t: &str) -> Vec<(usize, usize, String)> {
    let bytes = t.as_bytes();
    let mut out = Vec::new();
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
        if bytes[i] == b'@'
            && let Some((end, sym)) = scan_llvm_at_symbol(t, i)
        {
            if sym.starts_with("taut_fn_") || sym.starts_with("taut_fn.") {
                out.push((i, end, sym));
            }
            i = end;
            continue;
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
    // Strip optional `%dst = ` (including quoted `%"..." = `) assignment prefix without splitting
    // inside a quoted local name!
    let after_lhs = if before.starts_with("%\"") {
        let qend = scan_llvm_quoted_end(before.as_bytes(), 1);
        &before[qend..]
    } else {
        before
    };
    let call_prefix = after_lhs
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
    let cbytes = call_prefix.as_bytes();
    let mut ci = 0usize;
    while ci < cbytes.len() {
        if cbytes[ci] == b'%' && ci + 1 < cbytes.len() && cbytes[ci + 1] == b'"' {
            ci = scan_llvm_quoted_end(cbytes, ci + 1);
            continue;
        }
        if cbytes[ci] == b'"' {
            ci = scan_llvm_quoted_end(cbytes, ci);
            continue;
        }
        match cbytes[ci] {
            b'(' => paren_depth += 1,
            b')' => paren_depth -= 1,
            _ => {}
        }
        ci += 1;
    }
    paren_depth == 0
}

pub(super) fn parse_all_llvm_fns(ir: &str) -> BTreeMap<String, TvLlvmFn> {
    let mut out = BTreeMap::new();
    let mut escaped_syms: BTreeSet<String> = BTreeSet::new();
    let mut const_objs_map: BTreeMap<String, (i64, i64, Vec<i64>)> = BTreeMap::new();
    let mut unnamed_addr_map: BTreeSet<String> = BTreeSet::new();
    let empty_const_objs = std::sync::Arc::new(BTreeMap::new());
    let empty_unnamed_addr = std::sync::Arc::new(BTreeSet::new());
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
                if let Some((_at_pos, end_pos, sym)) = collect_taut_fn_refs(t).into_iter().next() {
                    let after_sym = &t[end_pos..];
                    if let Some(lp_rel) = after_sym.find('(') {
                        let lp = end_pos + lp_rel;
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
                if let Some(usym) = parse_llvm_global_unnamed_addr(t) {
                    unnamed_addr_map.insert(usym);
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
                            unnamed_addr_globals: std::sync::Arc::clone(&empty_unnamed_addr),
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
    if !unnamed_addr_map.is_empty() {
        let shared = std::sync::Arc::new(unnamed_addr_map);
        for f in out.values_mut() {
            f.unnamed_addr_globals = std::sync::Arc::clone(&shared);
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
    /// Shared module-level set of `unnamed_addr` / `local_unnamed_addr` global symbols (`@sym`).
    pub(super) unnamed_addr_globals: std::sync::Arc<BTreeSet<String>>,
    /// Symbol-interned addresses for immutable globals (`@sym` -> `hid`) separated from payload
    /// decoding so EVERY global (including unsupported `.cobj.*` layouts) gets a single consistent
    /// handle across caller/callee!
    pub(super) const_obj_handles: BTreeMap<String, i64>,
    /// Synthetic base handle IDs allocated for `unnamed_addr` / `local_unnamed_addr` globals whose
    /// pointer address identity is unspecified per LLVM LangRef.
    pub(super) unnamed_addr_handles: BTreeSet<i64>,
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
    pub(super) fn new_with_globals(
        const_objs: std::sync::Arc<BTreeMap<String, (i64, i64, Vec<i64>)>>,
        unnamed_addr_globals: std::sync::Arc<BTreeSet<String>>,
    ) -> Self {
        Self {
            slots: BTreeMap::new(),
            ptr_map: BTreeMap::new(),
            ptr_handles: BTreeMap::new(),
            enum_tags: BTreeMap::new(),
            list_lens: BTreeMap::new(),
            enum_slots: BTreeMap::new(),
            const_objs,
            unnamed_addr_globals,
            const_obj_handles: BTreeMap::new(),
            unnamed_addr_handles: BTreeSet::new(),
            agg_handles: BTreeMap::new(),
            agg_slot_handles: BTreeMap::new(),
            agg_fields: BTreeMap::new(),
            next_ptr_id: -0x6000_0000_0000_0000i64,
            next_agg_id: 1,
        }
    }

    /// Interns ANY module-level global symbol (`@sym`, including `@.cobj.*` with unsupported
    /// layouts, `@.unit_enum.*`, `@.str.*`, or user globals) to a single deterministic synthetic
    /// handle per symbol name, decorating decoded list/unit-enum payloads when available and
    /// tracking `unnamed_addr` / `local_unnamed_addr` globals whose pointer identity is unspecified!
    pub(super) fn materialize_global_ptr(&mut self, tok: &str) -> Option<i64> {
        if !tok.starts_with('@') {
            return None;
        }
        let sym = if let Some((_, decoded)) = scan_llvm_at_symbol(tok, 0) {
            format!("@{}", decoded)
        } else {
            tok.to_string()
        };
        if let Some(&existing_hid) = self.const_obj_handles.get(&sym) {
            return Some(existing_hid);
        }
        let hid = self.alloc_handle((sym.clone(), 0));
        self.const_obj_handles.insert(sym.clone(), hid);
        if self.unnamed_addr_globals.contains(&sym) {
            self.unnamed_addr_handles.insert(hid);
        }
        if let Some((tag, len, elems)) = self.const_objs.get(&sym).cloned() {
            self.enum_tags.insert(hid, tag);
            self.list_lens.insert(hid, len);
            self.slots.insert(Self::slot_key(&sym, 0), BvExpr::Const(-1));
            self.slots.insert(Self::slot_key(&sym, 1), BvExpr::Const(tag));
            self.slots.insert(Self::slot_key(&sym, 2), BvExpr::Const(len));
            self.slots.insert(Self::slot_key(&sym, 3), BvExpr::Const(len));
            self.slots.insert(Self::slot_key(&sym, 4), BvExpr::Const(0));
            for (i, v) in elems.into_iter().enumerate() {
                let idx = i as i64;
                self.enum_slots.insert((hid, idx), BvExpr::Const(v));
                self.slots
                    .insert(Self::slot_key(&sym, 5 + idx), BvExpr::Const(v));
            }
        } else if let Some(tag_str) = sym.strip_prefix("@.unit_enum.")
            && let Ok(tag) = tag_str.parse::<i64>()
        {
            self.enum_tags.insert(hid, tag);
            self.slots.insert(Self::slot_key(&sym, 0), BvExpr::Const(-1));
            self.slots.insert(Self::slot_key(&sym, 1), BvExpr::Const(tag));
            self.slots.insert(Self::slot_key(&sym, 2), BvExpr::Const(0));
            self.slots.insert(Self::slot_key(&sym, 3), BvExpr::Const(0));
            self.slots.insert(Self::slot_key(&sym, 4), BvExpr::Const(0));
        }
        Some(hid)
    }

    /// Returns `true` iff `k` falls within the 64 KiB synthetic address window of any
    /// `unnamed_addr` / `local_unnamed_addr` global handle.
    pub(super) fn is_unnamed_addr_const(&self, k: i64) -> bool {
        if self.unnamed_addr_handles.is_empty() {
            return false;
        }
        if let Some(&base_hid) = self.unnamed_addr_handles.range(..=k).next_back() {
            let delta = k.wrapping_sub(base_hid);
            return (0..0x1_0000).contains(&delta);
        }
        false
    }

    /// Returns `true` iff `expr` mentions any synthetic handle belonging to an `unnamed_addr` or
    /// `local_unnamed_addr` global (recursing through `Ite` / compound ops).
    pub(super) fn expr_mentions_unnamed_addr(&self, expr: &BvExpr) -> bool {
        if self.unnamed_addr_handles.is_empty() {
            return false;
        }
        match expr {
            BvExpr::Const(k) => self.is_unnamed_addr_const(*k),
            BvExpr::Param(_) => false,
            BvExpr::Neg(a)
            | BvExpr::BitNot(a)
            | BvExpr::BoolNot(a)
            | BvExpr::FpNeg(a)
            | BvExpr::CastInt { expr: a, .. }
            | BvExpr::SignedRangeOverflow { expr: a, .. } => self.expr_mentions_unnamed_addr(a),
            BvExpr::Bin(_, a, b)
            | BvExpr::Cmp(_, a, b)
            | BvExpr::FpBin(_, a, b)
            | BvExpr::FpCmp(_, a, b)
            | BvExpr::AddOverflow { lhs: a, rhs: b, .. }
            | BvExpr::SubOverflow { lhs: a, rhs: b, .. }
            | BvExpr::MulOverflow { lhs: a, rhs: b, .. } => {
                self.expr_mentions_unnamed_addr(a) || self.expr_mentions_unnamed_addr(b)
            }
            BvExpr::Ite(c, t, e) => {
                self.expr_mentions_unnamed_addr(c)
                    || self.expr_mentions_unnamed_addr(t)
                    || self.expr_mentions_unnamed_addr(e)
            }
        }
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
        for (k, v) in &other.const_obj_handles {
            self.const_obj_handles.entry(k.clone()).or_insert(*v);
        }
        for &hid in &other.unnamed_addr_handles {
            self.unnamed_addr_handles.insert(hid);
        }
        for (k, v) in &other.slots {
            if k.starts_with('@') {
                self.slots.entry(k.clone()).or_insert_with(|| v.clone());
            }
        }
    }

    /// Applies heap side effects from a direct callee's output memory back into the caller,
    /// OVERWRITING mutated heap fields (`enum_slots`, `enum_tags`, `list_lens`, `@`-prefixed
    /// heap slots) while preserving caller-local `%alloca` slots and `ptr_map`.
    pub(super) fn apply_callee_heap_from(&mut self, other: &LlvmMemState) {
        self.merge_heap_from(other);
        for (&k, &v) in &other.enum_tags {
            self.enum_tags.insert(k, v);
        }
        for (&k, &v) in &other.list_lens {
            self.list_lens.insert(k, v);
        }
        for (&k, v) in &other.enum_slots {
            self.enum_slots.insert(k, v.clone());
        }
        for (k, v) in &other.slots {
            if k.starts_with('@') {
                self.slots.insert(k.clone(), v.clone());
            }
        }
    }
}
