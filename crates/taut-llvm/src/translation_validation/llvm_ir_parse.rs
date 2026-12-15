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
    /// Shared module-level `.rodata` `@.cobj.*` constant list objects (`@sym -> (tag, len, cap, elems)`).
    pub(super) const_objs: std::sync::Arc<BTreeMap<String, (i64, i64, i64, Vec<i64>)>>,
    /// Shared module-level `.rodata` `@.unit_enum.*` constant 6-word headers parsed directly from
    /// each global's actual initializer (`@sym -> [rc, tag, len, cap, mask, payload0]`).
    pub(super) unit_enums: std::sync::Arc<BTreeMap<String, [i64; 6]>>,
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

fn parse_llvm_const_obj_global(t: &str) -> Option<(String, (i64, i64, i64, Vec<i64>))> {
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
    let cap = hdr_vals[3];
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
    Some((sym, (tag, len, cap, elems)))
}

/// Parses an actual `@.unit_enum.* = ... constant { i64, i64, i64, i64, i64, i64 } { ... }` (or
/// `[6 x i64] [ ... ]` or `zeroinitializer`) global initializer. NEVER fabricates unit-enum fields
/// or capacity from the symbol name!
fn parse_llvm_unit_enum_global(t: &str) -> Option<(String, [i64; 6])> {
    let (end, decoded) = scan_llvm_at_symbol(t, 0)?;
    if !decoded.starts_with(".unit_enum.") {
        return None;
    }
    let sym = format!("@{}", decoded);
    let rhs = t[end..].trim_start().strip_prefix('=')?;
    let (_, after_const) = rhs.split_once("constant ")?;
    let after_ty = if let Some((ty_fields, rem)) = parse_llvm_struct_type(after_const) {
        if ty_fields.len() != 6 || ty_fields.iter().any(|f| f != "i64") {
            return None;
        }
        rem
    } else if let Some(rem) = after_const
        .trim_start()
        .strip_prefix("[6 x i64]")
    {
        rem.trim_start()
    } else {
        return None;
    };
    if after_ty.starts_with("zeroinitializer") {
        return Some((sym, [0; 6]));
    }
    let (open_ch, close_ch) = if after_ty.starts_with('{') {
        ('{', '}')
    } else if after_ty.starts_with('[') {
        ('[', ']')
    } else {
        return None;
    };
    let open = after_ty.find(open_ch)?;
    let close = after_ty[open + 1..].find(close_ch)? + open + 1;
    let body = after_ty[open + 1..close].trim();
    let mut words = [0i64; 6];
    let parts: Vec<&str> = body.split(',').collect();
    if parts.len() != 6 {
        return None;
    }
    for (idx, part) in parts.into_iter().enumerate() {
        let num_s = part.trim().strip_prefix("i64 ")?;
        words[idx] = num_s.trim().parse::<i64>().ok()?;
    }
    Some((sym, words))
}

/// Quote-aware LLVM SSA assignment splitter (`%dst = rhs` or `%"..." = rhs`).
/// NEVER splits inside a quoted local destination identifier like `%"x = call ..." = call i64 %fp()`!
pub(super) fn split_llvm_assignment(line: &str) -> Option<(&str, &str)> {
    let t = line.trim_start();
    if !t.starts_with('%') {
        return None;
    }
    let (lhs, rest) = scan_llvm_token(t)?;
    let after_eq = rest.trim_start().strip_prefix('=')?;
    if !after_eq.starts_with(char::is_whitespace) {
        return None;
    }
    Some((lhs, after_eq.trim()))
}

/// Returns `true` ONLY for the exact cooperative scheduler safepoint poll instruction
/// `load atomic i32, ptr @taut_preempt_flag ...` (quote-aware; NEVER matches quoted locals
/// like `%"@taut_preempt_flag"` or non-load instructions!).
pub(super) fn is_llvm_preempt_poll_rhs(rhs: &str) -> bool {
    let Some(rest) = rhs.strip_prefix("load atomic ") else {
        return false;
    };
    let parts = split_top_level_commas(rest);
    if parts.len() < 2 || parts[0].trim() != "i32" {
        return false;
    }
    let Some((ty_tok, after_ty)) = scan_llvm_token(parts[1]) else {
        return false;
    };
    if ty_tok != "ptr" {
        return false;
    }
    let Some((ptr_tok, after_ptr)) = scan_llvm_token(after_ty) else {
        return false;
    };
    if canon_llvm_global_sym(ptr_tok).as_deref() != Some("@taut_preempt_flag") {
        return false;
    }
    let ord = after_ptr.trim_start();
    ord.is_empty()
        || ord.starts_with("monotonic")
        || ord.starts_with("acquire")
        || ord.starts_with("seq_cst")
        || ord.starts_with("unordered")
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

/// Scans one LLVM operand token starting at `s` (trimmed), preserving quoted `@"..."` and
/// `%"..."` identifiers containing spaces, returning `(token, rest_after_token)`.
pub(super) fn scan_llvm_token(s: &str) -> Option<(&str, &str)> {
    let t = s.trim_start();
    if t.is_empty() {
        return None;
    }
    let bytes = t.as_bytes();
    if (bytes[0] == b'@' || bytes[0] == b'%') && bytes.len() > 1 && bytes[1] == b'"' {
        let end = scan_llvm_quoted_end(bytes, 1);
        return Some((&t[..end], &t[end..]));
    }
    if bytes[0] == b'"' {
        let end = scan_llvm_quoted_end(bytes, 0);
        return Some((&t[..end], &t[end..]));
    }
    let end = t
        .find(|c: char| c.is_whitespace() || c == ',' || c == ')')
        .unwrap_or(t.len());
    if end == 0 {
        None
    } else {
        Some((&t[..end], &t[end..]))
    }
}

/// Normalizes a global symbol token (`@sym` or `@"..."`) to canonical `"@decoded_name"`.
/// Idempotent on already-canonicalized `"@decoded name"` values stored in `ptr_map`.
pub(super) fn canon_llvm_global_sym(tok: &str) -> Option<String> {
    let t = tok.trim();
    if !t.starts_with('@') {
        return None;
    }
    if t.starts_with("@\"") {
        let (_, decoded) = scan_llvm_at_symbol(t, 0)?;
        Some(format!("@{}", decoded))
    } else {
        Some(t.to_string())
    }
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

/// Strips trailing LLVM metadata (`, !dbg !1`, `, !tbaa !2`) ONLY outside double quotes so
/// quoted identifiers containing `, !` are never truncated mid-token.
pub(super) fn strip_llvm_metadata(s: &str) -> &str {
    let bytes = s.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'"' {
            i = scan_llvm_quoted_end(bytes, i);
            continue;
        }
        if bytes[i] == b',' && i + 2 < bytes.len() && bytes[i + 1] == b' ' && bytes[i + 2] == b'!' {
            return s[..i].trim();
        }
        i += 1;
    }
    s.trim()
}

pub(super) fn find_matching_paren(s: &str, open_idx: usize) -> Option<usize> {
    let bytes = s.as_bytes();
    let mut depth = 0usize;
    let mut i = open_idx;
    while i < bytes.len() {
        if bytes[i] == b'"' {
            i = scan_llvm_quoted_end(bytes, i);
            continue;
        }
        match bytes[i] {
            b'(' => depth += 1,
            b')' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
        i += 1;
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
    let call_prefix = split_llvm_assignment(before)
        .map(|(_, rhs)| rhs)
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
    let mut const_objs_map: BTreeMap<String, (i64, i64, i64, Vec<i64>)> = BTreeMap::new();
    let mut unit_enums_map: BTreeMap<String, [i64; 6]> = BTreeMap::new();
    let mut unnamed_addr_map: BTreeSet<String> = BTreeSet::new();
    let empty_const_objs = std::sync::Arc::new(BTreeMap::new());
    let empty_unit_enums = std::sync::Arc::new(BTreeMap::new());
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
                if let Some((usym, uwords)) = parse_llvm_unit_enum_global(t) {
                    unit_enums_map.insert(usym, uwords);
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
                            unit_enums: std::sync::Arc::clone(&empty_unit_enums),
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
    if !unit_enums_map.is_empty() {
        let shared = std::sync::Arc::new(unit_enums_map);
        for f in out.values_mut() {
            f.unit_enums = std::sync::Arc::clone(&shared);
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
    /// Shared module-level `.rodata` `@.cobj.*` constant list definitions (`(tag, len, cap, elems)`).
    pub(super) const_objs: std::sync::Arc<BTreeMap<String, (i64, i64, i64, Vec<i64>)>>,
    /// Shared module-level `.rodata` `@.unit_enum.*` 6-word initializers parsed from actual IR.
    pub(super) unit_enums: std::sync::Arc<BTreeMap<String, [i64; 6]>>,
    /// Shared module-level set of `unnamed_addr` / `local_unnamed_addr` global symbols (`@sym`).
    pub(super) unnamed_addr_globals: std::sync::Arc<BTreeSet<String>>,
    /// Symbol-interned addresses for immutable globals (`@sym` -> `hid`) separated from payload
    /// decoding so EVERY global (including unsupported `.cobj.*` layouts) gets a single consistent
    /// handle across caller/callee!
    pub(super) const_obj_handles: BTreeMap<String, i64>,
    /// Synthetic base handle IDs allocated for `unnamed_addr` / `local_unnamed_addr` globals whose
    /// pointer address identity is unspecified per LLVM LangRef.
    pub(super) unnamed_addr_handles: BTreeSet<i64>,
    /// Symbolic per-register `unnamed_addr` provenance (tracks derived GEP/add addresses even
    /// outside the synthetic 64 KiB handle window!).
    pub(super) unnamed_addr_regs: BTreeSet<String>,
    /// Memory slots (`mem.slots` keys) currently holding values with `unnamed_addr` provenance.
    pub(super) unnamed_addr_slots: BTreeSet<String>,
    /// Heap `enum_slots` currently holding values with `unnamed_addr` provenance.
    pub(super) unnamed_addr_enum_slots: BTreeSet<(i64, i64)>,
    /// Aggregate fields `(agg_id, field_idx)` currently holding values with `unnamed_addr` provenance.
    pub(super) unnamed_addr_agg_fields: BTreeSet<(i64, i64)>,
    /// Separate SSA aggregate handle table (disjoint from scalar `regs` / `enum_slots` so no
    /// 64-bit scalar arithmetic result can ever collide with an `insertvalue` aggregate handle!).
    pub(super) agg_handles: BTreeMap<String, BvExpr>,
    /// Separate stack-slot aggregate handle table for `store`/`load` of `{ ... }` aggregates.
    pub(super) agg_slot_handles: BTreeMap<String, BvExpr>,
    /// Field values of `insertvalue`-constructed `{ ... }` aggregates keyed by `(agg_id, field_idx)`.
    pub(super) agg_fields: BTreeMap<(i64, i64), BvExpr>,
    /// Exact 65-bit SCEV SSA register values (`i65` intermediates from LLVM `-O2` loop collapse).
    pub(super) wide65_regs: BTreeMap<String, Bv65Expr>,
    pub(super) next_ptr_id: i64,
    pub(super) next_agg_id: i64,
}

impl LlvmMemState {
    pub(super) fn new_for_fn(f: &TvLlvmFn) -> Self {
        Self {
            slots: BTreeMap::new(),
            ptr_map: BTreeMap::new(),
            ptr_handles: BTreeMap::new(),
            enum_tags: BTreeMap::new(),
            list_lens: BTreeMap::new(),
            enum_slots: BTreeMap::new(),
            const_objs: std::sync::Arc::clone(&f.const_objs),
            unit_enums: std::sync::Arc::clone(&f.unit_enums),
            unnamed_addr_globals: std::sync::Arc::clone(&f.unnamed_addr_globals),
            const_obj_handles: BTreeMap::new(),
            unnamed_addr_handles: BTreeSet::new(),
            unnamed_addr_regs: BTreeSet::new(),
            unnamed_addr_slots: BTreeSet::new(),
            unnamed_addr_enum_slots: BTreeSet::new(),
            unnamed_addr_agg_fields: BTreeSet::new(),
            agg_handles: BTreeMap::new(),
            agg_slot_handles: BTreeMap::new(),
            agg_fields: BTreeMap::new(),
            wide65_regs: BTreeMap::new(),
            next_ptr_id: -0x6000_0000_0000_0000i64,
            next_agg_id: 1,
        }
    }

    pub(super) fn slot_key_base(key: &str) -> &str {
        if let Some(pos) = key.rfind('@')
            && pos > 0
            && key[pos + 1..].parse::<i64>().is_ok()
        {
            &key[..pos]
        } else {
            key
        }
    }

    pub(super) fn slot_key_matches_base(key: &str, base: &str) -> bool {
        key == base || Self::slot_key_base(key) == base
    }

    /// Invalidates all tracked aggregate handles backed by `base` whenever a scalar `store` writes
    /// to `base` (at any offset) so mixed scalar/aggregate aliasing NEVER reads stale aggregate fields!
    pub(super) fn invalidate_agg_slots_for_base(&mut self, base: &str) {
        self.agg_slot_handles
            .retain(|k, _| !Self::slot_key_matches_base(k, base));
    }

    /// Invalidates all tracked scalar slots backed by `base` whenever an aggregate `store` writes
    /// to `base` so mixed aggregate/scalar aliasing NEVER reads stale scalar words!
    pub(super) fn invalidate_scalar_slots_for_base(&mut self, base: &str) {
        self.slots
            .retain(|k, _| !Self::slot_key_matches_base(k, base));
        self.unnamed_addr_slots
            .retain(|k| !Self::slot_key_matches_base(k, base));
    }

    pub(super) fn has_agg_slot_for_base(&self, base: &str) -> bool {
        self.agg_slot_handles
            .keys()
            .any(|k| Self::slot_key_matches_base(k, base))
    }

    fn has_base_known(&self, base: &str) -> bool {
        self.slots.keys().any(|k| Self::slot_key_matches_base(k, base))
            || self
                .agg_slot_handles
                .keys()
                .any(|k| Self::slot_key_matches_base(k, base))
            || self.ptr_handles.values().any(|(b, _)| b == base)
    }

    /// Interns ANY module-level global symbol (`@sym`, including `@.cobj.*` with unsupported
    /// layouts, `@.unit_enum.*`, `@"quoted with spaces"`, or user globals) to a single deterministic
    /// synthetic handle per canonical symbol name, returning `(hid, is_unnamed_addr)`.
    pub(super) fn materialize_global_ptr_ex(&mut self, tok: &str) -> Option<(i64, bool)> {
        let sym = canon_llvm_global_sym(tok)?;
        let is_unnamed = self.unnamed_addr_globals.contains(&sym);
        if let Some(&existing_hid) = self.const_obj_handles.get(&sym) {
            if is_unnamed {
                self.unnamed_addr_handles.insert(existing_hid);
            }
            return Some((existing_hid, is_unnamed));
        }
        let hid = self.alloc_handle((sym.clone(), 0));
        self.const_obj_handles.insert(sym.clone(), hid);
        if is_unnamed {
            self.unnamed_addr_handles.insert(hid);
        }
        if let Some((tag, len, cap, elems)) = self.const_objs.get(&sym).cloned() {
            self.enum_tags.insert(hid, tag);
            self.list_lens.insert(hid, len);
            self.slots.insert(Self::slot_key(&sym, 0), BvExpr::Const(-1));
            self.slots.insert(Self::slot_key(&sym, 1), BvExpr::Const(tag));
            self.slots.insert(Self::slot_key(&sym, 2), BvExpr::Const(len));
            self.slots.insert(Self::slot_key(&sym, 3), BvExpr::Const(cap));
            self.slots.insert(Self::slot_key(&sym, 4), BvExpr::Const(0));
            for (i, v) in elems.into_iter().enumerate() {
                let idx = i as i64;
                self.enum_slots.insert((hid, idx), BvExpr::Const(v));
                self.slots
                    .insert(Self::slot_key(&sym, 5 + idx), BvExpr::Const(v));
            }
        } else if let Some(words) = self.unit_enums.get(&sym).copied() {
            // Populated strictly from the parsed module-level `@.unit_enum.*` global initializer
            // (NEVER fabricated from the symbol name!).
            self.enum_tags.insert(hid, words[1]);
            self.list_lens.insert(hid, words[2]);
            for (i, w) in words.into_iter().enumerate() {
                self.slots
                    .insert(Self::slot_key(&sym, i as i64), BvExpr::Const(w));
            }
            self.enum_slots.insert((hid, 0), BvExpr::Const(words[5]));
        }
        Some((hid, is_unnamed))
    }

    /// Returns `true` iff operand token `tok` (or its evaluated `BvExpr`) carries `unnamed_addr`
    /// provenance — works even after arbitrary GEP offsets outside the synthetic 64 KiB window!
    pub(super) fn is_operand_unnamed_addr(&self, tok: &str, expr: &BvExpr) -> bool {
        let t = tok.trim().trim_end_matches(',');
        self.unnamed_addr_regs.contains(t) || self.expr_mentions_unnamed_addr(expr)
    }

    pub(super) fn set_reg_unnamed_addr(&mut self, dst: &str, tainted: bool) {
        if tainted {
            self.unnamed_addr_regs.insert(dst.to_string());
        } else {
            self.unnamed_addr_regs.remove(dst);
        }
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
            BvExpr::Trunc65To64(w) | BvExpr::Bit64Of65(w) => self.bv65_mentions_unnamed_addr(w),
        }
    }

    pub(super) fn bv65_mentions_unnamed_addr(&self, w: &Bv65Expr) -> bool {
        match w {
            Bv65Expr::Const(_) => false,
            Bv65Expr::Zext64(e) | Bv65Expr::Sext64(e) => self.expr_mentions_unnamed_addr(e),
            Bv65Expr::Bin(_, a, b) => {
                self.bv65_mentions_unnamed_addr(a) || self.bv65_mentions_unnamed_addr(b)
            }
        }
    }

    pub(super) fn alloc_agg_id(&mut self) -> i64 {
        let id = self.next_agg_id;
        self.next_agg_id += 1;
        id
    }

    pub(super) fn resolve_ptr(&self, tok: &str) -> (String, i64) {
        let t = tok.trim().trim_end_matches(',');
        if let Some(loc) = self.ptr_map.get(t) {
            return loc.clone();
        }
        if let Some(canon) = canon_llvm_global_sym(t) {
            return (canon, 0);
        }
        (t.to_string(), 0)
    }

    pub(super) fn slot_key(base: &str, off: i64) -> String {
        if off == 0 {
            base.to_string()
        } else {
            format!("{}@{}", base, off)
        }
    }

    pub(super) fn alloc_handle(&mut self, loc: (String, i64)) -> i64 {
        let id = self.next_ptr_id;
        // Reserve a 4 GiB non-overlapping address range per handle so derived GEP/pointer
        // offsets cannot accidentally collide with adjacent synthetic handles.
        self.next_ptr_id = self.next_ptr_id.wrapping_sub(0x1_0000_0000);
        self.ptr_handles.insert(id, loc);
        id
    }

    /// Synchronizes ONLY monotonic allocator counters and immutable global symbol-interning tables
    /// from an already-evaluated sibling branch (`other`) into a clean base memory before evaluating
    /// the next sibling branch. Prevents BOTH aggregate/handle ID collisions AND leaking one
    /// branch's heap mutations into its sibling!
    pub(super) fn sync_sibling_alloc_state_from(&mut self, other: &LlvmMemState) {
        if other.next_ptr_id < self.next_ptr_id {
            self.next_ptr_id = other.next_ptr_id;
        }
        if other.next_agg_id > self.next_agg_id {
            self.next_agg_id = other.next_agg_id;
        }
        for (sym, &hid) in &other.const_obj_handles {
            if !self.const_obj_handles.contains_key(sym) {
                self.const_obj_handles.insert(sym.clone(), hid);
                if let Some(loc) = other.ptr_handles.get(&hid) {
                    self.ptr_handles.entry(hid).or_insert_with(|| loc.clone());
                }
                if other.unnamed_addr_handles.contains(&hid) {
                    self.unnamed_addr_handles.insert(hid);
                }
                if let Some(&tg) = other.enum_tags.get(&hid) {
                    self.enum_tags.entry(hid).or_insert(tg);
                }
                if let Some(&ll) = other.list_lens.get(&hid) {
                    self.list_lens.entry(hid).or_insert(ll);
                }
                // Copy initial immutable `.rodata` global slots for newly interned globals.
                if let Some((_, len, cap, elems)) = self.const_objs.get(sym).cloned() {
                    let tg = other.enum_tags.get(&hid).copied().unwrap_or(taut_rt_src::abi::TAG_LIST);
                    self.slots.entry(Self::slot_key(sym, 0)).or_insert(BvExpr::Const(-1));
                    self.slots.entry(Self::slot_key(sym, 1)).or_insert(BvExpr::Const(tg));
                    self.slots.entry(Self::slot_key(sym, 2)).or_insert(BvExpr::Const(len));
                    self.slots.entry(Self::slot_key(sym, 3)).or_insert(BvExpr::Const(cap));
                    self.slots.entry(Self::slot_key(sym, 4)).or_insert(BvExpr::Const(0));
                    for (i, v) in elems.into_iter().enumerate() {
                        let idx = i as i64;
                        self.enum_slots.entry((hid, idx)).or_insert(BvExpr::Const(v));
                        self.slots
                            .entry(Self::slot_key(sym, 5 + idx))
                            .or_insert(BvExpr::Const(v));
                    }
                } else if let Some(words) = self.unit_enums.get(sym).copied() {
                    for (i, w) in words.into_iter().enumerate() {
                        self.slots
                            .entry(Self::slot_key(sym, i as i64))
                            .or_insert(BvExpr::Const(w));
                    }
                    self.enum_slots
                        .entry((hid, 0))
                        .or_insert(BvExpr::Const(words[5]));
                }
            }
        }
    }

    /// Conditionally joins two branch output memories (`mem_t` when `cond != 0`, `mem_e` when
    /// `cond == 0`) with `BvExpr::Ite(cond, vt, ve)` on EVERY differing scalar slot, heap
    /// `enum_slots` field, and `agg_slot_handles` entry so conditional heap mutations NEVER vanish!
    /// When `include_local_slots` is `false` (post-`ret` merge in `eval_llvm_block_with_assumes`),
    /// skips dead function-local `%alloca` slots and merges only heap (`@`-prefixed) slots.
    pub(super) fn merge_branch_memories(
        cond: &BvExpr,
        mem_t: &LlvmMemState,
        mem_e: &LlvmMemState,
        include_local_slots: bool,
    ) -> Result<Box<LlvmMemState>, String> {
        let mut merged = Box::new(mem_t.clone());
        if mem_e.next_ptr_id < merged.next_ptr_id {
            merged.next_ptr_id = mem_e.next_ptr_id;
        }
        if mem_e.next_agg_id > merged.next_agg_id {
            merged.next_agg_id = mem_e.next_agg_id;
        }
        for (k, v) in &mem_e.agg_fields {
            merged.agg_fields.entry(*k).or_insert_with(|| v.clone());
        }
        for (k, v) in &mem_e.ptr_handles {
            merged.ptr_handles.entry(*k).or_insert_with(|| v.clone());
        }
        for (k, v) in &mem_e.const_obj_handles {
            merged.const_obj_handles.entry(k.clone()).or_insert(*v);
        }
        for &hid in &mem_e.unnamed_addr_handles {
            merged.unnamed_addr_handles.insert(hid);
        }
        for s in &mem_e.unnamed_addr_slots {
            merged.unnamed_addr_slots.insert(s.clone());
        }
        for &k in &mem_e.unnamed_addr_enum_slots {
            merged.unnamed_addr_enum_slots.insert(k);
        }
        for &k in &mem_e.unnamed_addr_agg_fields {
            merged.unnamed_addr_agg_fields.insert(k);
        }
        for (&hid, &te) in &mem_e.enum_tags {
            if let Some(&tt) = merged.enum_tags.get(&hid)
                && tt != te
            {
                return Err(format!(
                    "{}conflicting conditional heap enum_tags on handle {}",
                    TV_HARD_FAIL_PREFIX, hid
                ));
            }
            merged.enum_tags.insert(hid, te);
        }
        for (&hid, &le) in &mem_e.list_lens {
            if let Some(&lt) = merged.list_lens.get(&hid)
                && lt != le
            {
                return Err(format!(
                    "{}conflicting conditional heap list_lens on handle {}",
                    TV_HARD_FAIL_PREFIX, hid
                ));
            }
            merged.list_lens.insert(hid, le);
        }
        let mut all_slot_keys: BTreeSet<String> = mem_t
            .slots
            .keys()
            .filter(|k| include_local_slots || k.starts_with('@'))
            .cloned()
            .collect();
        all_slot_keys.extend(
            mem_e
                .slots
                .keys()
                .filter(|k| include_local_slots || k.starts_with('@'))
                .cloned(),
        );
        for k in all_slot_keys {
            match (mem_t.slots.get(&k), mem_e.slots.get(&k)) {
                (Some(vt), Some(ve)) if vt == ve => {
                    merged.slots.insert(k, vt.clone());
                }
                (Some(vt), Some(ve)) => {
                    merged.slots.insert(
                        k,
                        BvExpr::Ite(
                            Box::new(cond.clone()),
                            Box::new(vt.clone()),
                            Box::new(ve.clone()),
                        )
                        .simplify(),
                    );
                }
                (Some(vt), None) => {
                    if mem_e.has_base_known(Self::slot_key_base(&k)) {
                        // Existing base in `mem_e` lacked a tracked value for `k`: NEVER copy `vt`
                        // unconditionally across the merge (fail closed on subsequent read)!
                        merged.slots.remove(&k);
                        merged.unnamed_addr_slots.remove(&k);
                    } else {
                        merged.slots.insert(k, vt.clone());
                    }
                }
                (None, Some(ve)) => {
                    if mem_t.has_base_known(Self::slot_key_base(&k)) {
                        merged.slots.remove(&k);
                        merged.unnamed_addr_slots.remove(&k);
                    } else {
                        merged.slots.insert(k, ve.clone());
                    }
                }
                (None, None) => {}
            }
        }
        let mut all_enum_keys: BTreeSet<(i64, i64)> = mem_t.enum_slots.keys().copied().collect();
        all_enum_keys.extend(mem_e.enum_slots.keys().copied());
        for k in all_enum_keys {
            let (hid, sidx) = k;
            match (mem_t.enum_slots.get(&k), mem_e.enum_slots.get(&k)) {
                (Some(vt), Some(ve)) if vt == ve => {
                    merged.enum_slots.insert(k, vt.clone());
                }
                (Some(vt), Some(ve)) => {
                    merged.enum_slots.insert(
                        k,
                        BvExpr::Ite(
                            Box::new(cond.clone()),
                            Box::new(vt.clone()),
                            Box::new(ve.clone()),
                        )
                        .simplify(),
                    );
                }
                (Some(vt), None) => {
                    if let Some((base, off)) = mem_e.ptr_handles.get(&hid) {
                        if let Some(ve) = mem_e.slots.get(&Self::slot_key(base, off + 5 + sidx)) {
                            if vt == ve {
                                merged.enum_slots.insert(k, vt.clone());
                            } else {
                                merged.enum_slots.insert(
                                    k,
                                    BvExpr::Ite(
                                        Box::new(cond.clone()),
                                        Box::new(vt.clone()),
                                        Box::new(ve.clone()),
                                    )
                                    .simplify(),
                                );
                            }
                        } else {
                            // Handle already existed in `mem_e` without a known slot value: NEVER
                            // copy `vt` unconditionally across the branch!
                            merged.enum_slots.remove(&k);
                            merged.unnamed_addr_enum_slots.remove(&k);
                        }
                    } else {
                        merged.enum_slots.insert(k, vt.clone());
                    }
                }
                (None, Some(ve)) => {
                    if let Some((base, off)) = mem_t.ptr_handles.get(&hid) {
                        if let Some(vt) = mem_t.slots.get(&Self::slot_key(base, off + 5 + sidx)) {
                            if vt == ve {
                                merged.enum_slots.insert(k, vt.clone());
                            } else {
                                merged.enum_slots.insert(
                                    k,
                                    BvExpr::Ite(
                                        Box::new(cond.clone()),
                                        Box::new(vt.clone()),
                                        Box::new(ve.clone()),
                                    )
                                    .simplify(),
                                );
                            }
                        } else {
                            merged.enum_slots.remove(&k);
                            merged.unnamed_addr_enum_slots.remove(&k);
                        }
                    } else {
                        merged.enum_slots.insert(k, ve.clone());
                    }
                }
                (None, None) => {}
            }
        }
        if include_local_slots {
            let mut all_agg_keys: BTreeSet<String> =
                mem_t.agg_slot_handles.keys().cloned().collect();
            all_agg_keys.extend(mem_e.agg_slot_handles.keys().cloned());
            for k in all_agg_keys {
                match (
                    mem_t.agg_slot_handles.get(&k),
                    mem_e.agg_slot_handles.get(&k),
                ) {
                    (Some(vt), Some(ve)) if vt == ve => {
                        merged.agg_slot_handles.insert(k, vt.clone());
                    }
                    (Some(vt), Some(ve)) => {
                        merged.agg_slot_handles.insert(
                            k,
                            BvExpr::Ite(
                                Box::new(cond.clone()),
                                Box::new(vt.clone()),
                                Box::new(ve.clone()),
                            ),
                        );
                    }
                    (Some(vt), None) => {
                        // Arm `e` did not define this aggregate slot -> empty agg_id so extracting
                        // without proving `cond` holds fails closed!
                        let empty_aid = merged.alloc_agg_id();
                        merged.agg_slot_handles.insert(
                            k,
                            BvExpr::Ite(
                                Box::new(cond.clone()),
                                Box::new(vt.clone()),
                                Box::new(BvExpr::Const(empty_aid)),
                            ),
                        );
                    }
                    (None, Some(ve)) => {
                        let empty_aid = merged.alloc_agg_id();
                        merged.agg_slot_handles.insert(
                            k,
                            BvExpr::Ite(
                                Box::new(cond.clone()),
                                Box::new(BvExpr::Const(empty_aid)),
                                Box::new(ve.clone()),
                            ),
                        );
                    }
                    (None, None) => {}
                }
            }
        }
        Ok(merged)
    }

    /// Applies heap side effects from a direct callee's output memory back into the caller,
    /// OVERWRITING mutated heap fields (`enum_slots`, `enum_tags`, `list_lens`, `@`-prefixed
    /// heap slots) while preserving caller-local `%alloca` slots, `ptr_map`, and caller `unnamed_addr_regs`.
    pub(super) fn apply_callee_heap_from(&mut self, other: &LlvmMemState) {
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
        for (k, v) in &other.const_obj_handles {
            self.const_obj_handles.entry(k.clone()).or_insert(*v);
        }
        for &hid in &other.unnamed_addr_handles {
            self.unnamed_addr_handles.insert(hid);
        }
        for &k in &other.unnamed_addr_agg_fields {
            self.unnamed_addr_agg_fields.insert(k);
        }
        for (&k, &v) in &other.enum_tags {
            self.enum_tags.insert(k, v);
        }
        for (&k, &v) in &other.list_lens {
            self.list_lens.insert(k, v);
        }
        for (&k, v) in &other.enum_slots {
            self.enum_slots.insert(k, v.clone());
            if other.unnamed_addr_enum_slots.contains(&k) {
                self.unnamed_addr_enum_slots.insert(k);
            } else {
                self.unnamed_addr_enum_slots.remove(&k);
            }
        }
        for (k, v) in &other.slots {
            if k.starts_with('@') {
                self.slots.insert(k.clone(), v.clone());
                if other.unnamed_addr_slots.contains(k) {
                    self.unnamed_addr_slots.insert(k.clone());
                } else {
                    self.unnamed_addr_slots.remove(k);
                }
            }
        }
    }
}

pub(super) fn eval_llvm_sym_handle<F>(expr: &BvExpr, f: &F) -> Option<BvExpr>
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

pub(super) fn sym_handle_any<F>(expr: &BvExpr, pred: &F) -> bool
where
    F: Fn(i64) -> bool,
{
    match expr {
        BvExpr::Const(hid) => pred(*hid),
        BvExpr::Ite(_, t, e) => sym_handle_any(t, pred) || sym_handle_any(e, pred),
        _ => false,
    }
}

/// Splits a comma-separated LLVM operand list at top-level commas (outside `{...}`, `[...]`,
/// `(...)`, and double-quoted identifiers/strings).
pub(super) fn split_top_level_commas(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut depth: i32 = 0;
    let mut start = 0usize;
    let bytes = s.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'"' {
            i = scan_llvm_quoted_end(bytes, i);
            continue;
        }
        match bytes[i] {
            b'{' | b'[' | b'(' => depth += 1,
            b'}' | b']' | b')' => depth = (depth - 1).max(0),
            b',' if depth == 0 => {
                out.push(s[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    if start <= s.len() {
        out.push(s[start..].trim());
    }
    out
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
/// returning `(bv_val, is_unnamed_addr)`. Uses `scan_llvm_token` so quoted globals with spaces
/// (`@"foo bar"`) are NEVER truncated, rejects `poison`/`undef` pointer operands fail-closed,
/// and preserves `unnamed_addr` provenance across arbitrary GEP offsets!
pub(super) fn eval_llvm_ptrtoint(
    rest: &str,
    mem: &mut LlvmMemState,
) -> Result<Option<(BvExpr, bool)>, String> {
    let Some((_src_ty, after_ty)) = scan_llvm_token(rest) else {
        return Ok(None);
    };
    let Some((ptr_tok, after_ptr)) = scan_llvm_token(after_ty) else {
        return Ok(None);
    };
    if !after_ptr.trim_start().starts_with("to ") {
        return Ok(None);
    }
    if ptr_tok == "poison" || ptr_tok == "undef" {
        return Err(format!(
            "{}reachable LLVM `ptrtoint ptr {}` cannot be materialized as a concrete handle (fail closed)",
            TV_HARD_FAIL_PREFIX, ptr_tok
        ));
    }
    if ptr_tok == "null" {
        return Ok(Some((BvExpr::Const(0), false)));
    }
    if let Some((hid, is_unnamed)) = mem.materialize_global_ptr_ex(ptr_tok) {
        return Ok(Some((BvExpr::Const(hid), is_unnamed)));
    }
    let loc = mem.resolve_ptr(ptr_tok);
    if loc.0 == "poison" || loc.0 == "undef" {
        return Err(format!(
            "{}reachable LLVM `ptrtoint` of `{}` pointer (fail closed)",
            TV_HARD_FAIL_PREFIX, loc.0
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
        return Ok(Some((BvExpr::Const(addr), is_unnamed)));
    }
    let hid = mem.alloc_handle(loc);
    Ok(Some((BvExpr::Const(hid), false)))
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
    let parts = split_top_level_commas(after_ty);
    if parts.len() != 3 {
        return Ok(false);
    }
    let agg_tok = parts[0];
    let val_tok = parts[1].split_whitespace().last().unwrap_or("");
    let Ok(idx_i) = parts[2].parse::<i64>() else {
        return Ok(false);
    };
    let is_undef_val = val_tok == "undef" || val_tok == "poison";
    let (val_opt, val_tainted) = if is_undef_val {
        (None, false)
    } else {
        let v = parse_llvm_operand(val_tok, regs)?.simplify();
        let t = mem.is_operand_unnamed_addr(val_tok, &v);
        (Some(v), t)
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
                let existing: Vec<(i64, BvExpr, bool)> = mem
                    .agg_fields
                    .range((old_aid, i64::MIN)..=(old_aid, i64::MAX))
                    .map(|(&(_, k), v)| {
                        (k, v.clone(), mem.unnamed_addr_agg_fields.contains(&(old_aid, k)))
                    })
                    .collect();
                for (k, v, t) in existing {
                    mem.agg_fields.insert((new_aid, k), v);
                    if t {
                        mem.unnamed_addr_agg_fields.insert((new_aid, k));
                    }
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
                        if sym_handle_any(sym_h, &|aid| {
                            mem.unnamed_addr_agg_fields.contains(&(aid, fi))
                        }) {
                            mem.unnamed_addr_agg_fields.insert((new_aid, fi));
                        }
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
        if val_tainted {
            mem.unnamed_addr_agg_fields.insert((new_aid, idx_i));
        } else {
            mem.unnamed_addr_agg_fields.remove(&(new_aid, idx_i));
        }
    } else {
        // Explicitly clear field `idx_i` when inserting `poison`/`undef` — NEVER fabricate `0`!
        mem.agg_fields.remove(&(new_aid, idx_i));
        mem.unnamed_addr_agg_fields.remove(&(new_aid, idx_i));
    }
    mem.agg_handles.insert(dst.to_string(), BvExpr::Const(new_aid));
    mem.set_reg_unnamed_addr(dst, false);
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
    mem: &mut LlvmMemState,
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
    if let Some(agg_h) = mem.agg_handles.get(agg_tok).cloned()
        && let Some(ev) =
            eval_llvm_sym_handle(&agg_h, &|aid| mem.agg_fields.get(&(aid, idx_i)).cloned())
    {
        let tainted = sym_handle_any(&agg_h, &|aid| {
            mem.unnamed_addr_agg_fields.contains(&(aid, idx_i))
        }) || mem.expr_mentions_unnamed_addr(&ev);
        mem.set_reg_unnamed_addr(dst, tainted);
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
    let cond_tok = cond_part.split_whitespace().last().unwrap_or("");
    let c = parse_llvm_operand(cond_tok, regs)?.simplify();
    if mem.is_operand_unnamed_addr(cond_tok, &c) {
        return Err(format!(
            "{}branching (`select`) on `unnamed_addr` global address `{}` is unspecified in LLVM (fail closed)",
            TV_HARD_FAIL_PREFIX, cond_tok
        ));
    }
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
        mem.set_reg_unnamed_addr(dst, false);
        regs.remove(dst);
        return Ok(true);
    }
    let parts = split_top_level_commas(rest);
    if parts.len() == 3 {
        let t_tok = parts[1].split_whitespace().last().unwrap_or("");
        let e_tok = parts[2].split_whitespace().last().unwrap_or("");
        let (chosen, tainted) = if let BvExpr::Const(cv) = c {
            if cv != 0 {
                let tv = parse_llvm_operand(t_tok, regs)?.simplify();
                let tt = mem.is_operand_unnamed_addr(t_tok, &tv);
                (tv, tt)
            } else {
                let ev = parse_llvm_operand(e_tok, regs)?.simplify();
                let et = mem.is_operand_unnamed_addr(e_tok, &ev);
                (ev, et)
            }
        } else {
            let t = parse_llvm_operand(t_tok, regs)?;
            let e = parse_llvm_operand(e_tok, regs)?;
            let tainted = mem.is_operand_unnamed_addr(t_tok, &t)
                || mem.is_operand_unnamed_addr(e_tok, &e);
            (BvExpr::Ite(Box::new(c), Box::new(t), Box::new(e)).simplify(), tainted)
        };
        mem.set_reg_unnamed_addr(dst, tainted);
        regs.insert(dst.to_string(), chosen);
        return Ok(true);
    }
    Ok(false)
}

/// Extracts the pointer operand token from `ptr %slot[, align 8]` cleanly without retaining
/// trailing commas or splitting quoted `%"..."` / `@"..."` names.
pub(super) fn extract_llvm_ptr_operand<'a>(ptr_part: &'a str, line: &str) -> Result<&'a str, String> {
    let head = split_top_level_commas(ptr_part)
        .into_iter()
        .next()
        .unwrap_or("")
        .trim();
    let (_, after_ty) =
        scan_llvm_token(head).ok_or_else(|| format!("malformed ptr operand in `{}`", line))?;
    let (ptr_tok, _) =
        scan_llvm_token(after_ty).ok_or_else(|| format!("malformed ptr operand in `{}`", line))?;
    if ptr_tok == "poison" || ptr_tok == "undef" {
        return Err(format!(
            "{}reachable LLVM memory access through `ptr {}` (fail closed)",
            TV_HARD_FAIL_PREFIX, ptr_tok
        ));
    }
    Ok(ptr_tok)
}

/// Shared aggregate `store { ... } %agg, ptr %slot[, align N]` evaluator.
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
    let ptr_tok = extract_llvm_ptr_operand(ptr_part, line)?;
    let (base, off) = mem.resolve_ptr(ptr_tok);
    let key = LlvmMemState::slot_key(&base, off);
    let agg_h = resolve_agg_operand(val_tok, &fields, mem)?;
    mem.invalidate_scalar_slots_for_base(&base);
    mem.agg_slot_handles.insert(key, agg_h);
    Ok(true)
}

/// Shared aggregate `load { ... }, ptr %slot[, align N]` evaluator.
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
    let ptr_tok = extract_llvm_ptr_operand(ptr_part, line)?;
    let (base, off) = mem.resolve_ptr(ptr_tok);
    let key = LlvmMemState::slot_key(&base, off);
    let agg_h = mem
        .agg_slot_handles
        .get(&key)
        .cloned()
        .ok_or_else(|| {
            format!(
                "{}load of aggregate from uninitialized or scalar-clobbered slot `{}`",
                TV_HARD_FAIL_PREFIX, ptr_tok
            )
        })?;
    mem.agg_handles.insert(dst.to_string(), agg_h);
    mem.set_reg_unnamed_addr(dst, false);
    regs.remove(dst);
    Ok(true)
}

pub(super) fn parse_llvm_int_bits(ty_tok: &str) -> Option<u32> {
    ty_tok.strip_prefix('i')?.parse::<u32>().ok()
}

pub(super) fn parse_llvm_bv64_bits(ty_tok: &str) -> Result<u8, String> {
    let Some(bits) = parse_llvm_int_bits(ty_tok) else {
        return Err(format!("unsupported LLVM integer type `{}` in BV64 TV subset", ty_tok));
    };
    if bits == 0 || bits > 64 {
        return Err(format!(
            "{}LLVM integer width `{}` exceeds BV64 TV subset",
            TV_HARD_FAIL_PREFIX, ty_tok
        ));
    }
    Ok(bits as u8)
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
/// Rejects wide integer widths (`> 64` or `0`, e.g. `i128`) fail-closed with `TV_HARD_FAIL_PREFIX`.
pub(super) fn try_eval_llvm_intrinsic(sym: &str, cargs: &[BvExpr]) -> Option<Result<BvExpr, String>> {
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
    if let Some(w) = mem.wide65_regs.get(t) {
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
            super::llvm_eval::check_unnamed_addr_cast(toks[ti + 1], &v, mem)?;
            super::llvm_eval::record_llvm_cast_flag_definedness(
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
            mem.wide65_regs.insert(dst.to_string(), Bv65Expr::Zext64(Box::new(v64)));
            regs.remove(dst);
            return Ok(true);
        }
    }
    if let Some(rest) = rhs.strip_prefix("sext ") {
        let toks: Vec<&str> = rest.split_whitespace().collect();
        if toks.len() >= 4 && toks[2] == "to" && toks[3] == "i65" {
            let src_bits = parse_llvm_bv64_bits(toks[0])?;
            let v = parse_llvm_operand(toks[1], regs)?;
            super::llvm_eval::check_unnamed_addr_cast(toks[1], &v, mem)?;
            let v64 = norm_width(v, src_bits, true);
            mem.wide65_regs.insert(dst.to_string(), Bv65Expr::Sext64(Box::new(v64)));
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
                conds.push(BvExpr::Cmp("eq", Box::new(bit64.clone()), Box::new(BvExpr::Const(0))).simplify());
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
                let sign63 = BvExpr::Cmp("bvslt", Box::new(low64.clone()), Box::new(BvExpr::Const(0)));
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
        // Strictly unflagged exact 65-bit ops (`nsw`/`nuw`/`exact` on i65 fail closed!).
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
            mem.wide65_regs
                .insert(dst.to_string(), Bv65Expr::Bin(sop, Box::new(a), Box::new(b)).simplify());
            regs.remove(dst);
            return Ok(true);
        }
    }
    Ok(false)
}
