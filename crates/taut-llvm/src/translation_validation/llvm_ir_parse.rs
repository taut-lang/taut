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
    let canon_local = canon_llvm_local_sym(t);
    if let Some(v) = regs.get(&canon_local) {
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
    if let Ok(u) = t.parse::<u64>() {
        return Ok(BvExpr::Const(u as i64));
    }
    // Reject out-of-range pure integer decimal literals (e.g. `i128` constants > u64::MAX) BEFORE
    // float parsing so they can NEVER be silently reinterpreted as IEEE-754 `f64` bit patterns!
    let digits = t.strip_prefix('-').unwrap_or(t);
    if !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()) {
        return Err(format!(
            "{}LLVM integer literal `{}` exceeds 64-bit BV64 TV subset (fail closed)",
            TV_HARD_FAIL_PREFIX, t
        ));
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

/// Grammar-aware LLVM module-level global declaration header parser.
/// Scans ONLY valid unquoted prefix specifiers before `constant` / `global` / `alias` / `ifunc`,
/// skipping balanced `(...)` arguments (e.g. `thread_local(localexec)`, `addrspace(1)`).
/// Returns `(canon_sym, is_constant, is_unnamed_addr, after_storage_class)`.
/// NEVER misparses `constant` inside a quoted `section "constant ..."` attribute, and NEVER stops
/// scanning `unnamed_addr` early at `thread_local(localexec)`!
fn parse_llvm_global_decl_header(t: &str) -> Option<(String, bool, bool, &str)> {
    let (end, decoded) = scan_llvm_at_symbol(t, 0)?;
    let sym = format!("@{}", decoded);
    let rhs = t[end..].trim_start().strip_prefix('=')?;
    let bytes = rhs.as_bytes();
    let mut i = 0usize;
    let mut is_unnamed_addr = false;
    while i < bytes.len() {
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= bytes.len() {
            return None;
        }
        if !bytes[i].is_ascii_alphabetic() && bytes[i] != b'_' {
            return None;
        }
        let start = i;
        while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
            i += 1;
        }
        let tok = &rhs[start..i];
        match tok {
            "unnamed_addr" | "local_unnamed_addr" => {
                is_unnamed_addr = true;
            }
            "constant" => {
                return Some((sym, true, is_unnamed_addr, rhs[i..].trim_start()));
            }
            "global" | "alias" | "ifunc" => {
                return Some((sym, false, is_unnamed_addr, rhs[i..].trim_start()));
            }
            "thread_local" | "addrspace" => {
                // Skip optional balanced `(...)` qualifier even with intervening whitespace
                // (e.g. `thread_local(localexec)` OR `thread_local (localexec)`).
                let mut j = i;
                while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if j < bytes.len() && bytes[j] == b'(' {
                    let close = find_matching_paren(rhs, j)?;
                    i = close + 1;
                }
            }
            "private"
            | "internal"
            | "available_externally"
            | "linkonce"
            | "weak"
            | "common"
            | "appending"
            | "extern_weak"
            | "linkonce_odr"
            | "weak_odr"
            | "external"
            | "dso_local"
            | "dso_preemptable"
            | "default"
            | "hidden"
            | "protected"
            | "dllimport"
            | "dllexport"
            | "externally_initialized" => {}
            _ => return None,
        }
    }
    None
}

fn parse_llvm_const_obj_global(t: &str) -> Option<(String, (i64, i64, i64, Vec<i64>))> {
    let (sym, is_constant, _, after_const) = parse_llvm_global_decl_header(t)?;
    if !is_constant || !sym.starts_with("@.cobj.") {
        return None;
    }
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
/// or capacity from the symbol name, and strictly requires unquoted `constant` storage class!
fn parse_llvm_unit_enum_global(t: &str) -> Option<(String, [i64; 6])> {
    let (sym, is_constant, _, after_const) = parse_llvm_global_decl_header(t)?;
    if !is_constant || !sym.starts_with("@.unit_enum.") {
        return None;
    }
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

/// Losslessly canonicalizes an LLVM local SSA identifier:
/// - Named unquoted identifiers `%slot`, `%"slot"`, and `%"sl\6Ft"` all normalize to `"%slot"`.
/// - Unnamed numeric registers (`%0`) stay `"%0"`, STRICTLY DISTINCT from named `%"0"` (which
///   normalizes to `"%\"0\""`, matching `%"\30"` and NEVER colliding with `%0`!).
/// - Non-UTF-8 or special byte escapes (`%"\FF"` vs `%"\FE"`) are preserved losslessly in uppercase
///   hex-escaped quoted form (ZERO `String::from_utf8_lossy` collisions!).
pub(super) fn canon_llvm_local_sym(tok: &str) -> String {
    let t = tok.trim().trim_end_matches(',');
    if let Some(after_pct) = t.strip_prefix("%\"") {
        let bytes = t.as_bytes();
        let end = scan_llvm_quoted_end(bytes, 1);
        if end >= 3 && bytes[end - 1] == b'"' {
            let raw_bytes = decode_llvm_quoted_bytes(&after_pct[..end - 3]);
            if is_unquoted_llvm_named_ident(&raw_bytes) {
                return format!("%{}", std::str::from_utf8(&raw_bytes).unwrap());
            }
            return format!("%{}", format_lossless_quoted_llvm_bytes(&raw_bytes));
        }
    }
    t.to_string()
}

fn is_unquoted_llvm_named_ident(bytes: &[u8]) -> bool {
    let Some(&first) = bytes.first() else {
        return false;
    };
    let is_first = first.is_ascii_alphabetic() || matches!(first, b'-' | b'$' | b'.' | b'_');
    is_first
        && bytes[1..]
            .iter()
            .all(|&b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'$' | b'.' | b'_'))
}

fn format_lossless_quoted_llvm_bytes(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() + 2);
    out.push('"');
    for &b in bytes {
        if b == b'\\' {
            out.push_str("\\\\");
        } else if (0x20..=0x7E).contains(&b) && b != b'"' {
            out.push(b as char);
        } else {
            out.push_str(&format!("\\{:02X}", b));
        }
    }
    out.push('"');
    out
}

/// Collects every canonicalized `%...` / `%"..."` local SSA identifier token referenced on a line.
fn line_mentions_local_sym(line: &str, target: &str) -> bool {
    let bytes = line.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'"' {
            i = scan_llvm_quoted_end(bytes, i);
            continue;
        }
        if bytes[i] == b'@' && i + 1 < bytes.len() && bytes[i + 1] == b'"' {
            i = scan_llvm_quoted_end(bytes, i + 1);
            continue;
        }
        if bytes[i] == b'%' {
            if let Some((tok, _)) = scan_llvm_token(&line[i..]) {
                if canon_llvm_local_sym(tok) == target {
                    return true;
                }
                i += tok.len();
                continue;
            }
        }
        i += 1;
    }
    false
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

/// Soundly verifies that a recognized `%pf = load atomic i32, ptr @taut_preempt_flag ...`
/// participates EXCLUSIVELY in the canonical scheduler safepoint sequence:
///   `%nz = icmp ne|eq i32 %pf, 0`
///   `br i1 %nz, label %slow, label %cont` (or reversed for `eq`)
///   `slow: call void @taut_sched_preempt_point(); br label %cont`
/// with ZERO other uses of `%pf`/`%nz` anywhere in the function and ZERO `phi` in `%cont`.
/// Returns `Some(cont_lbl)` iff skipping directly to `cont_lbl` is semantically exact regardless
/// of whether `@taut_preempt_flag` is 0 or 1; returns `None` otherwise (caller MUST fail closed!).
pub(super) fn try_match_canonical_preempt_poll(
    blocks: &BTreeMap<String, Vec<String>>,
    cur_label: &str,
    lines: &[String],
    next_idx: usize,
    pf_dst: &str,
) -> Option<String> {
    if next_idx + 2 != lines.len() {
        return None;
    }
    let icmp_line = strip_llvm_metadata(&lines[next_idx]);
    let (nz_lhs, icmp_rhs) = split_llvm_assignment(icmp_line)?;
    let nz_dst = canon_llvm_local_sym(nz_lhs);
    let icmp_rest = icmp_rhs.strip_prefix("icmp ")?;
    let (pred, after_pred) = scan_llvm_token(icmp_rest)?;
    if !matches!(pred, "ne" | "eq") {
        return None;
    }
    let (ty_tok, after_ty) = scan_llvm_token(after_pred)?;
    if ty_tok != "i32" {
        return None;
    }
    let icmp_args = split_top_level_commas(after_ty);
    if icmp_args.len() != 2 {
        return None;
    }
    let a = canon_llvm_local_sym(icmp_args[0]);
    let b = canon_llvm_local_sym(icmp_args[1]);
    if !((a == pf_dst && b == "0") || (b == pf_dst && a == "0")) {
        return None;
    }
    let br_line = strip_llvm_metadata(&lines[next_idx + 1]);
    let br_rest = br_line.strip_prefix("br i1 ")?;
    let br_parts = split_top_level_commas(br_rest);
    if br_parts.len() != 3 || canon_llvm_local_sym(br_parts[0]) != nz_dst {
        return None;
    }
    let t_lbl = br_parts[1].strip_prefix("label %")?.trim();
    let e_lbl = br_parts[2].strip_prefix("label %")?.trim();
    let (slow_lbl, cont_lbl) = if pred == "ne" { (t_lbl, e_lbl) } else { (e_lbl, t_lbl) };
    if slow_lbl == cont_lbl || slow_lbl == cur_label {
        return None;
    }
    // Verify `slow_lbl` ONLY calls `@taut_sched_preempt_point()` and jumps straight to `cont_lbl`.
    let slow_lines = blocks.get(slow_lbl)?;
    let mut saw_yield = false;
    let mut saw_br = false;
    for raw in slow_lines {
        let l = strip_llvm_metadata(raw);
        let l_no_tail = l
            .strip_prefix("tail ")
            .or_else(|| l.strip_prefix("musttail "))
            .unwrap_or(l);
        if l.is_empty()
            || l.starts_with(';')
            || l_no_tail.starts_with("call void @llvm.dbg.")
            || l_no_tail.starts_with("call void @llvm.lifetime.")
        {
            continue;
        }
        if !saw_yield && l_no_tail == "call void @taut_sched_preempt_point()" {
            saw_yield = true;
            continue;
        }
        if saw_yield && !saw_br && l.strip_prefix("br label %").map(str::trim) == Some(cont_lbl) {
            saw_br = true;
            continue;
        }
        return None;
    }
    if !(saw_yield && saw_br) {
        return None;
    }
    // Reject if `cont_lbl` starts with a `phi` that could distinguish `cur_label` vs `slow_lbl`.
    let cont_lines = blocks.get(cont_lbl)?;
    if cont_lines
        .first()
        .is_some_and(|l| split_llvm_assignment(l.trim()).is_some_and(|(_, r)| r.starts_with("phi ")))
    {
        return None;
    }
    // Reject if `%pf` or `%nz` is referenced anywhere else in the function!
    let load_idx = next_idx.saturating_sub(1);
    for (blbl, blines) in blocks {
        for (li, raw) in blines.iter().enumerate() {
            if blbl == cur_label && (li == load_idx || li == next_idx || li == next_idx + 1) {
                continue;
            }
            let l = strip_llvm_metadata(raw);
            if line_mentions_local_sym(l, pf_dst) || line_mentions_local_sym(l, &nz_dst) {
                return None;
            }
        }
    }
    Some(cont_lbl.to_string())
}

/// Returns `Some("@sym")` iff `t` declares a module-level global/alias with `unnamed_addr` or
/// `local_unnamed_addr` (including declarations with `thread_local(localexec)` / `addrspace(N)`).
fn parse_llvm_global_unnamed_addr(t: &str) -> Option<String> {
    let (sym, _, is_unnamed, _) = parse_llvm_global_decl_header(t)?;
    if is_unnamed { Some(sym) } else { None }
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
pub(super) fn decode_llvm_quoted_bytes(raw: &str) -> Vec<u8> {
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
    out
}

fn decode_llvm_quoted_ident(raw: &str) -> String {
    let out = decode_llvm_quoted_bytes(raw);
    if !out.contains(&0)
        && let Ok(s) = std::str::from_utf8(&out)
    {
        return s.to_string();
    }
    format_lossless_quoted_llvm_bytes(&out)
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
                            for part in split_top_level_commas(&t[lp + 1..rp]) {
                                let pt = part.trim();
                                if !pt.is_empty() {
                                    let mut rem = pt;
                                    let mut last_tok = "";
                                    while let Some((tok, next)) = scan_llvm_token(rem) {
                                        last_tok = tok;
                                        rem = next;
                                    }
                                    if last_tok.starts_with('%') {
                                        cur_params.push(canon_llvm_local_sym(last_tok));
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
    /// Synthetic non-null addresses materialized by `ptrtoint` (must NOT escape top-level `ret`).
    pub(super) ptrtoint_addrs: BTreeSet<i64>,
    /// SSA registers carrying values derived from a synthetic `ptrtoint` address.
    pub(super) ptrtoint_regs: BTreeSet<String>,
    /// Memory slots (`mem.slots` keys) carrying values derived from a synthetic `ptrtoint` address.
    pub(super) ptrtoint_slots: BTreeSet<String>,
    /// Separate SSA aggregate handle table (disjoint from scalar `regs` / `enum_slots` so no
    /// 64-bit scalar arithmetic result can ever collide with an `insertvalue` aggregate handle!).
    pub(super) agg_handles: BTreeMap<String, BvExpr>,
    /// Separate stack-slot aggregate handle table for `store`/`load` of `{ ... }` aggregates.
    pub(super) agg_slot_handles: BTreeMap<String, BvExpr>,
    /// Field values of `insertvalue`-constructed `{ ... }` aggregates keyed by `(agg_id, field_idx)`.
    pub(super) agg_fields: BTreeMap<(i64, i64), BvExpr>,
    /// Exact 65-bit SCEV SSA register values (`i65` intermediates from LLVM `-O2` loop collapse).
    pub(super) wide65_regs: BTreeMap<String, Bv65Expr>,
    /// Global/heap base names whose scalar `slots` were invalidated (e.g. overwritten by an
    /// aggregate store or dropped in a branch merge) — propagated across callee returns!
    pub(super) invalidated_scalar_bases: BTreeSet<String>,
    /// Global/heap base names whose aggregate `agg_slot_handles` were invalidated (e.g. overwritten
    /// by a scalar store) — propagated across callee returns!
    pub(super) invalidated_agg_bases: BTreeSet<String>,
    /// Explicit provenance set of freshly allocated synthetic heap object bases (`taut_rc_alloc`,
    /// `__tn_record_new`, etc.) — NEVER guessed from `@enum_`/`@cow_` symbol name prefixes!
    pub(super) synthetic_heap_bases: BTreeSet<String>,
    /// Heap handles whose constant `enum_tags` cache was invalidated (symbolic header write,
    /// aggregate overwrite, or branch drop) — propagated across merges and callee returns!
    pub(super) invalidated_enum_tags: BTreeSet<i64>,
    /// Heap handles whose constant `list_lens` cache was invalidated — propagated across merges
    /// and callee returns!
    pub(super) invalidated_list_lens: BTreeSet<i64>,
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
            ptrtoint_addrs: BTreeSet::new(),
            ptrtoint_regs: BTreeSet::new(),
            ptrtoint_slots: BTreeSet::new(),
            agg_handles: BTreeMap::new(),
            agg_slot_handles: BTreeMap::new(),
            agg_fields: BTreeMap::new(),
            wide65_regs: BTreeMap::new(),
            invalidated_scalar_bases: BTreeSet::new(),
            invalidated_agg_bases: BTreeSet::new(),
            synthetic_heap_bases: BTreeSet::new(),
            invalidated_enum_tags: BTreeSet::new(),
            invalidated_list_lens: BTreeSet::new(),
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

    pub(super) fn is_nonlocal_base(s: &str) -> bool {
        s.starts_with('@') || s.starts_with("$heap_")
    }

    /// Allocates a fresh synthetic heap object base in a `$heap_` namespace completely disjoint
    /// from every valid LLVM module global (`@...`) and local (`%...`), and records explicit
    /// provenance in `synthetic_heap_bases`.
    pub(super) fn alloc_synthetic_heap_base(&mut self, prefix: &str) -> (String, i64) {
        let base = format!("$heap_{}_{}", prefix, self.next_ptr_id.unsigned_abs());
        let hid = self.alloc_handle((base.clone(), 0));
        self.synthetic_heap_bases.insert(base.clone());
        (base, hid)
    }

    /// Resolves either an exact handle ID OR an aligned derived handle offset (within the 64 KiB
    /// handle window) to its backing `(base, word_offset)` — shared consistently by `inttoptr` and
    /// `eval_llvm_slot_set_stmt`!
    pub(super) fn resolve_handle_backing(&self, hid: i64) -> Option<(String, i64)> {
        if let Some(loc) = self.ptr_handles.get(&hid) {
            return Some(loc.clone());
        }
        if let Some((&base_id, (base, off))) = self.ptr_handles.range(..=hid).next_back() {
            let delta = hid.wrapping_sub(base_id);
            if (0..0x1_0000).contains(&delta) && delta % 8 == 0 {
                return Some((base.clone(), *off + delta / 8));
            }
        }
        None
    }

    /// Invalidates all tracked aggregate handles backed by `base` whenever a scalar `store` writes
    /// to `base` (at any offset) so mixed scalar/aggregate aliasing NEVER reads stale aggregate fields!
    pub(super) fn invalidate_agg_slots_for_base(&mut self, base: &str) {
        self.agg_slot_handles
            .retain(|k, _| !Self::slot_key_matches_base(k, base));
        if Self::is_nonlocal_base(base) {
            self.invalidated_agg_bases.insert(base.to_string());
        }
    }

    /// Invalidates all tracked scalar slots (and matching heap `enum_slots`/`enum_tags`/`list_lens`)
    /// backed by `base` whenever an aggregate `store` writes to `base` so mixed aggregate/scalar
    /// aliasing NEVER reads stale scalar words or header caches!
    pub(super) fn invalidate_scalar_slots_for_base(&mut self, base: &str) {
        self.slots
            .retain(|k, _| !Self::slot_key_matches_base(k, base));
        self.unnamed_addr_slots
            .retain(|k| !Self::slot_key_matches_base(k, base));
        let matching_hids: BTreeSet<i64> = self
            .ptr_handles
            .iter()
            .filter_map(|(&hid, (hb, _))| (hb == base).then_some(hid))
            .collect();
        if !matching_hids.is_empty() {
            self.enum_slots
                .retain(|(hid, _), _| !matching_hids.contains(hid));
            self.unnamed_addr_enum_slots
                .retain(|(hid, _)| !matching_hids.contains(hid));
            for &hid in &matching_hids {
                self.enum_tags.remove(&hid);
                self.list_lens.remove(&hid);
                self.invalidated_enum_tags.insert(hid);
                self.invalidated_list_lens.insert(hid);
            }
        }
        if Self::is_nonlocal_base(base) {
            self.invalidated_scalar_bases.insert(base.to_string());
        }
    }

    /// Performs a coherent scalar `store` to `(base, off)`: invalidates overlapping aggregate slots,
    /// updates `slots`, AND keeps heap `enum_slots`/`enum_tags`/`list_lens` coherent when storing
    /// directly through an `inttoptr`+`gep` pointer into a heap object!
    pub(super) fn write_scalar_slot(&mut self, base: &str, off: i64, v: BvExpr, taint_flags: u8) {
        let tainted = (taint_flags & super::llvm_eval::RET_FLAG_UNNAMED_ADDR) != 0;
        let p2i = (taint_flags & super::llvm_eval::RET_FLAG_PTRTOINT) != 0
            || self.expr_mentions_ptrtoint_addr(&v);
        let key = Self::slot_key(base, off);
        self.invalidate_agg_slots_for_base(base);
        self.slots.insert(key.clone(), v.clone());
        if tainted {
            self.unnamed_addr_slots.insert(key.clone());
        } else {
            self.unnamed_addr_slots.remove(&key);
        }
        if p2i {
            self.ptrtoint_slots.insert(key);
        } else {
            self.ptrtoint_slots.remove(&key);
        }
        let matching_handles: Vec<(i64, i64)> = self
            .ptr_handles
            .iter()
            .filter_map(|(&hid, (hb, ho))| (hb == base).then_some((hid, off - *ho)))
            .collect();
        for (hid, rel_off) in matching_handles {
            if rel_off >= 5 {
                let sidx = rel_off - 5;
                self.enum_slots.insert((hid, sidx), v.clone());
                if tainted {
                    self.unnamed_addr_enum_slots.insert((hid, sidx));
                } else {
                    self.unnamed_addr_enum_slots.remove(&(hid, sidx));
                }
            } else if rel_off == 1 {
                if let BvExpr::Const(k) = v.clone().simplify() {
                    self.enum_tags.insert(hid, k);
                    self.invalidated_enum_tags.remove(&hid);
                } else {
                    self.enum_tags.remove(&hid);
                    self.invalidated_enum_tags.insert(hid);
                }
            } else if rel_off == 2 {
                if let BvExpr::Const(k) = v.clone().simplify() {
                    self.list_lens.insert(hid, k);
                    self.invalidated_list_lens.remove(&hid);
                } else {
                    self.list_lens.remove(&hid);
                    self.invalidated_list_lens.insert(hid);
                }
            }
        }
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
        let canon = canon_llvm_local_sym(tok);
        self.unnamed_addr_regs.contains(&canon) || self.expr_mentions_unnamed_addr(expr)
    }

    pub(super) fn set_reg_unnamed_addr(&mut self, dst: &str, tainted: bool) {
        let canon = canon_llvm_local_sym(dst);
        if tainted {
            self.unnamed_addr_regs.insert(canon);
        } else {
            self.unnamed_addr_regs.remove(&canon);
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

    pub(super) fn set_reg_ptrtoint(&mut self, dst: &str, derived: bool) {
        let canon = canon_llvm_local_sym(dst);
        if derived {
            self.ptrtoint_regs.insert(canon);
        } else {
            self.ptrtoint_regs.remove(&canon);
        }
    }

    pub(super) fn set_reg_taints(&mut self, dst: &str, unnamed: bool, p2i: bool) {
        self.set_reg_unnamed_addr(dst, unnamed);
        self.set_reg_ptrtoint(dst, p2i);
    }

    pub(super) fn is_operand_ptrtoint(&self, tok: &str, expr: &BvExpr) -> bool {
        let canon = canon_llvm_local_sym(tok);
        self.ptrtoint_regs.contains(&canon) || self.expr_mentions_ptrtoint_addr(expr)
    }

    pub(super) fn expr_mentions_ptrtoint_addr(&self, expr: &BvExpr) -> bool {
        if self.ptrtoint_addrs.is_empty() {
            return false;
        }
        Self::expr_mentions_const_pred(expr, &|k| {
            self.ptrtoint_addrs.contains(&k)
                || self
                    .ptrtoint_addrs
                    .range(..=k)
                    .next_back()
                    .is_some_and(|&b| (0..0x1_0000).contains(&k.wrapping_sub(b)))
        })
    }

    fn expr_mentions_const_pred<F: Fn(i64) -> bool>(expr: &BvExpr, pred: &F) -> bool {
        match expr {
            BvExpr::Const(k) => pred(*k),
            BvExpr::Param(_) => false,
            BvExpr::Neg(a)
            | BvExpr::BitNot(a)
            | BvExpr::BoolNot(a)
            | BvExpr::FpNeg(a)
            | BvExpr::CastInt { expr: a, .. }
            | BvExpr::SignedRangeOverflow { expr: a, .. } => Self::expr_mentions_const_pred(a, pred),
            BvExpr::Bin(_, a, b)
            | BvExpr::Cmp(_, a, b)
            | BvExpr::FpBin(_, a, b)
            | BvExpr::FpCmp(_, a, b)
            | BvExpr::AddOverflow { lhs: a, rhs: b, .. }
            | BvExpr::SubOverflow { lhs: a, rhs: b, .. }
            | BvExpr::MulOverflow { lhs: a, rhs: b, .. } => {
                Self::expr_mentions_const_pred(a, pred) || Self::expr_mentions_const_pred(b, pred)
            }
            BvExpr::Ite(c, t, e) => {
                Self::expr_mentions_const_pred(c, pred)
                    || Self::expr_mentions_const_pred(t, pred)
                    || Self::expr_mentions_const_pred(e, pred)
            }
            BvExpr::Trunc65To64(w) | BvExpr::Bit64Of65(w) => Self::bv65_mentions_const_pred(w, pred),
        }
    }

    fn bv65_mentions_const_pred<F: Fn(i64) -> bool>(w: &Bv65Expr, pred: &F) -> bool {
        match w {
            Bv65Expr::Const(_) => false,
            Bv65Expr::Zext64(e) | Bv65Expr::Sext64(e) => Self::expr_mentions_const_pred(e, pred),
            Bv65Expr::Bin(_, a, b) => {
                Self::bv65_mentions_const_pred(a, pred) || Self::bv65_mentions_const_pred(b, pred)
            }
        }
    }

    /// Returns `true` iff `expr` mentions any synthetic handle belonging to an `unnamed_addr` or
    /// `local_unnamed_addr` global (recursing through `Ite` / compound ops).
    pub(super) fn expr_mentions_unnamed_addr(&self, expr: &BvExpr) -> bool {
        if self.unnamed_addr_handles.is_empty() {
            return false;
        }
        Self::expr_mentions_const_pred(expr, &|k| self.is_unnamed_addr_const(k))
    }

    pub(super) fn alloc_agg_id(&mut self) -> i64 {
        let id = self.next_agg_id;
        self.next_agg_id += 1;
        id
    }

    pub(super) fn resolve_ptr(&self, tok: &str) -> (String, i64) {
        let t = tok.trim().trim_end_matches(',');
        if let Some(canon) = canon_llvm_global_sym(t) {
            if let Some(loc) = self.ptr_map.get(&canon) {
                return loc.clone();
            }
            return (canon, 0);
        }
        let lc = canon_llvm_local_sym(t);
        if let Some(loc) = self.ptr_map.get(&lc) {
            return loc.clone();
        }
        (lc, 0)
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
                // Copy ONLY immutable `.rodata` global initializers (`const_objs` / `unit_enums`)
                // for newly interned globals — NEVER copy mutable global `enum_tags`/`list_lens`
                // written on a sibling branch!
                if let Some((tag, len, cap, elems)) = self.const_objs.get(sym).cloned() {
                    self.enum_tags.entry(hid).or_insert(tag);
                    self.list_lens.entry(hid).or_insert(len);
                    self.slots.entry(Self::slot_key(sym, 0)).or_insert(BvExpr::Const(-1));
                    self.slots.entry(Self::slot_key(sym, 1)).or_insert(BvExpr::Const(tag));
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
                    self.enum_tags.entry(hid).or_insert(words[1]);
                    self.list_lens.entry(hid).or_insert(words[2]);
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
        for &a in &mem_e.ptrtoint_addrs {
            merged.ptrtoint_addrs.insert(a);
        }
        for s in &mem_e.ptrtoint_slots {
            merged.ptrtoint_slots.insert(s.clone());
        }
        for b in &mem_e.invalidated_scalar_bases {
            merged.invalidated_scalar_bases.insert(b.clone());
        }
        for b in &mem_e.invalidated_agg_bases {
            merged.invalidated_agg_bases.insert(b.clone());
        }
        for b in &mem_e.synthetic_heap_bases {
            merged.synthetic_heap_bases.insert(b.clone());
        }
        for &hid in &mem_e.invalidated_enum_tags {
            merged.invalidated_enum_tags.insert(hid);
        }
        for &hid in &mem_e.invalidated_list_lens {
            merged.invalidated_list_lens.insert(hid);
        }
        let is_fresh_only_in = |hid: i64, owner: &LlvmMemState, other: &LlvmMemState| -> bool {
            owner.ptr_handles.get(&hid).is_some_and(|(b, _)| {
                owner.synthetic_heap_bases.contains(b)
                    && !other.synthetic_heap_bases.contains(b)
                    && !other.ptr_handles.contains_key(&hid)
            })
        };
        let mut all_tag_hids: BTreeSet<i64> = mem_t.enum_tags.keys().copied().collect();
        all_tag_hids.extend(mem_e.enum_tags.keys().copied());
        for hid in all_tag_hids {
            match (mem_t.enum_tags.get(&hid), mem_e.enum_tags.get(&hid)) {
                (Some(&tt), Some(&te)) if tt == te => {
                    merged.enum_tags.insert(hid, tt);
                }
                (Some(_), Some(_)) => {
                    return Err(format!(
                        "{}conflicting conditional heap enum_tags on handle {}",
                        TV_HARD_FAIL_PREFIX, hid
                    ));
                }
                (Some(&tt), None) => {
                    if !mem_e.invalidated_enum_tags.contains(&hid)
                        && is_fresh_only_in(hid, mem_t, mem_e)
                    {
                        merged.enum_tags.insert(hid, tt);
                    } else {
                        merged.enum_tags.remove(&hid);
                        merged.invalidated_enum_tags.insert(hid);
                    }
                }
                (None, Some(&te)) => {
                    if !mem_t.invalidated_enum_tags.contains(&hid)
                        && is_fresh_only_in(hid, mem_e, mem_t)
                    {
                        merged.enum_tags.insert(hid, te);
                    } else {
                        merged.enum_tags.remove(&hid);
                        merged.invalidated_enum_tags.insert(hid);
                    }
                }
                (None, None) => {}
            }
        }
        let mut all_len_hids: BTreeSet<i64> = mem_t.list_lens.keys().copied().collect();
        all_len_hids.extend(mem_e.list_lens.keys().copied());
        for hid in all_len_hids {
            match (mem_t.list_lens.get(&hid), mem_e.list_lens.get(&hid)) {
                (Some(&lt), Some(&le)) if lt == le => {
                    merged.list_lens.insert(hid, lt);
                }
                (Some(_), Some(_)) => {
                    return Err(format!(
                        "{}conflicting conditional heap list_lens on handle {}",
                        TV_HARD_FAIL_PREFIX, hid
                    ));
                }
                (Some(&lt), None) => {
                    if !mem_e.invalidated_list_lens.contains(&hid)
                        && is_fresh_only_in(hid, mem_t, mem_e)
                    {
                        merged.list_lens.insert(hid, lt);
                    } else {
                        merged.list_lens.remove(&hid);
                        merged.invalidated_list_lens.insert(hid);
                    }
                }
                (None, Some(&le)) => {
                    if !mem_t.invalidated_list_lens.contains(&hid)
                        && is_fresh_only_in(hid, mem_e, mem_t)
                    {
                        merged.list_lens.insert(hid, le);
                    } else {
                        merged.list_lens.remove(&hid);
                        merged.invalidated_list_lens.insert(hid);
                    }
                }
                (None, None) => {}
            }
        }
        let mut all_slot_keys: BTreeSet<String> = mem_t
            .slots
            .keys()
            .filter(|k| include_local_slots || Self::is_nonlocal_base(k))
            .cloned()
            .collect();
        all_slot_keys.extend(
            mem_e
                .slots
                .keys()
                .filter(|k| include_local_slots || Self::is_nonlocal_base(k))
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
                    let base = Self::slot_key_base(&k);
                    let is_preexisting_global =
                        base.starts_with('@') && !mem_t.synthetic_heap_bases.contains(base);
                    if is_preexisting_global || mem_e.has_base_known(base) {
                        // Pre-existing global or base known in `mem_e` lacked a tracked value for
                        // `k`: NEVER copy `vt` unconditionally across the merge!
                        merged.slots.remove(&k);
                        merged.unnamed_addr_slots.remove(&k);
                        if Self::is_nonlocal_base(base) {
                            merged.invalidated_scalar_bases.insert(base.to_string());
                        }
                    } else {
                        merged.slots.insert(k, vt.clone());
                    }
                }
                (None, Some(ve)) => {
                    let base = Self::slot_key_base(&k);
                    let is_preexisting_global =
                        base.starts_with('@') && !mem_e.synthetic_heap_bases.contains(base);
                    if is_preexisting_global || mem_t.has_base_known(base) {
                        merged.slots.remove(&k);
                        merged.unnamed_addr_slots.remove(&k);
                        if Self::is_nonlocal_base(base) {
                            merged.invalidated_scalar_bases.insert(base.to_string());
                        }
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
                    if let Some((base, off)) = mem_e.ptr_handles.get(&hid)
                        && let Some(ve) = mem_e.slots.get(&Self::slot_key(base, off + 5 + sidx))
                    {
                        let sk = Self::slot_key(base, off + 5 + sidx);
                        if mem_e.unnamed_addr_slots.contains(&sk) {
                            merged.unnamed_addr_enum_slots.insert(k);
                        }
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
                    } else if is_fresh_only_in(hid, mem_t, mem_e) {
                        merged.enum_slots.insert(k, vt.clone());
                    } else {
                        // Pre-existing global or handle already known in `mem_e` lacked a tracked
                        // payload slot: NEVER copy `vt` unconditionally across the branch!
                        merged.enum_slots.remove(&k);
                        merged.unnamed_addr_enum_slots.remove(&k);
                        if let Some((base, _)) =
                            mem_t.ptr_handles.get(&hid).or_else(|| mem_e.ptr_handles.get(&hid))
                            && Self::is_nonlocal_base(base)
                        {
                            merged.invalidated_scalar_bases.insert(base.clone());
                        }
                    }
                }
                (None, Some(ve)) => {
                    if let Some((base, off)) = mem_t.ptr_handles.get(&hid)
                        && let Some(vt) = mem_t.slots.get(&Self::slot_key(base, off + 5 + sidx))
                    {
                        let sk = Self::slot_key(base, off + 5 + sidx);
                        if mem_t.unnamed_addr_slots.contains(&sk) {
                            merged.unnamed_addr_enum_slots.insert(k);
                        }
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
                    } else if is_fresh_only_in(hid, mem_e, mem_t) {
                        merged.enum_slots.insert(k, ve.clone());
                    } else {
                        merged.enum_slots.remove(&k);
                        merged.unnamed_addr_enum_slots.remove(&k);
                        if let Some((base, _)) =
                            mem_e.ptr_handles.get(&hid).or_else(|| mem_t.ptr_handles.get(&hid))
                            && Self::is_nonlocal_base(base)
                        {
                            merged.invalidated_scalar_bases.insert(base.clone());
                        }
                    }
                }
                (None, None) => {}
            }
        }
        let mut all_agg_keys: BTreeSet<String> = mem_t
            .agg_slot_handles
            .keys()
            .filter(|k| include_local_slots || Self::is_nonlocal_base(k))
            .cloned()
            .collect();
        all_agg_keys.extend(
            mem_e
                .agg_slot_handles
                .keys()
                .filter(|k| include_local_slots || Self::is_nonlocal_base(k))
                .cloned(),
        );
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
        Ok(merged)
    }

    /// Applies heap side effects from a direct callee's output memory back into the caller,
    /// propagating BOTH writes AND deletions/invalidations (scalar <-> aggregate clobbers on
    /// globals, dropped conditional slots) while preserving caller-local `%alloca` slots!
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
        for &a in &other.ptrtoint_addrs {
            self.ptrtoint_addrs.insert(a);
        }
        for s in &other.ptrtoint_slots {
            if Self::is_nonlocal_base(s) {
                self.ptrtoint_slots.insert(s.clone());
            }
        }
        for b in &other.synthetic_heap_bases {
            self.synthetic_heap_bases.insert(b.clone());
        }
        // Propagate callee scalar/aggregate/tag/len invalidations and dropped global/heap slots FIRST!
        for base in &other.invalidated_scalar_bases {
            if Self::is_nonlocal_base(base) {
                self.invalidate_scalar_slots_for_base(base);
            }
        }
        for base in &other.invalidated_agg_bases {
            if Self::is_nonlocal_base(base) {
                self.invalidate_agg_slots_for_base(base);
            }
        }
        for &hid in &other.invalidated_enum_tags {
            self.enum_tags.remove(&hid);
            self.invalidated_enum_tags.insert(hid);
        }
        for &hid in &other.invalidated_list_lens {
            self.list_lens.remove(&hid);
            self.invalidated_list_lens.insert(hid);
        }
        self.slots
            .retain(|k, _| !Self::is_nonlocal_base(k) || other.slots.contains_key(k));
        self.unnamed_addr_slots
            .retain(|k| !Self::is_nonlocal_base(k) || other.slots.contains_key(k));
        self.agg_slot_handles
            .retain(|k, _| !Self::is_nonlocal_base(k) || other.agg_slot_handles.contains_key(k));
        self.enum_slots.retain(|k, _| {
            !other.ptr_handles.contains_key(&k.0) || other.enum_slots.contains_key(k)
        });
        self.unnamed_addr_enum_slots.retain(|k| {
            !other.ptr_handles.contains_key(&k.0) || other.enum_slots.contains_key(k)
        });
        self.enum_tags
            .retain(|hid, _| !other.ptr_handles.contains_key(hid) || other.enum_tags.contains_key(hid));
        self.list_lens
            .retain(|hid, _| !other.ptr_handles.contains_key(hid) || other.list_lens.contains_key(hid));
        for (&k, &v) in &other.enum_tags {
            if !other.invalidated_enum_tags.contains(&k) {
                self.enum_tags.insert(k, v);
                self.invalidated_enum_tags.remove(&k);
            }
        }
        for (&k, &v) in &other.list_lens {
            if !other.invalidated_list_lens.contains(&k) {
                self.list_lens.insert(k, v);
                self.invalidated_list_lens.remove(&k);
            }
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
            if Self::is_nonlocal_base(k) {
                self.slots.insert(k.clone(), v.clone());
                if other.unnamed_addr_slots.contains(k) {
                    self.unnamed_addr_slots.insert(k.clone());
                } else {
                    self.unnamed_addr_slots.remove(k);
                }
                if other.ptrtoint_slots.contains(k) {
                    self.ptrtoint_slots.insert(k.clone());
                } else {
                    self.ptrtoint_slots.remove(k);
                }
            }
        }
        for (k, v) in &other.agg_slot_handles {
            if Self::is_nonlocal_base(k) {
                self.agg_slot_handles.insert(k.clone(), v.clone());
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
            b'{' | b'[' | b'(' | b'<' => depth += 1,
            b'}' | b']' | b')' | b'>' => depth = (depth - 1).max(0),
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
    let Some((src_ty, after_ty)) = scan_llvm_token(rest) else {
        return Ok(None);
    };
    if src_ty != "ptr" {
        return Ok(None);
    }
    let Some((ptr_tok, after_ptr)) = scan_llvm_token(after_ty) else {
        return Ok(None);
    };
    let Some(after_to) = after_ptr.trim_start().strip_prefix("to ") else {
        return Ok(None);
    };
    let Some((dst_ty, dst_rem)) = scan_llvm_token(after_to) else {
        return Ok(None);
    };
    let dst_rem_t = dst_rem.trim();
    if dst_ty != "i64" || (!dst_rem_t.is_empty() && !dst_rem_t.starts_with(',')) {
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
        mem.ptrtoint_addrs.insert(hid);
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
        mem.ptrtoint_addrs.insert(addr);
        return Ok(Some((BvExpr::Const(addr), is_unnamed)));
    }
    let hid = mem.alloc_handle(loc);
    mem.ptrtoint_addrs.insert(hid);
    Ok(Some((BvExpr::Const(hid), false)))
}

/// Evaluates an LLVM scalar value expression — either an inline `ptrtoint (ptr ... to i64)`
/// constant expression or a single register/literal token — returning `(bv_val, is_unnamed_addr)`.
pub(super) fn eval_llvm_value_expr(
    raw: &str,
    regs: &BTreeMap<String, BvExpr>,
    mem: &mut LlvmMemState,
) -> Result<(BvExpr, bool), String> {
    let trimmed = raw.trim();
    if let Some(after_p) = trimmed.strip_prefix("ptrtoint")
        && let Some(inner) = after_p
            .trim_start()
            .strip_prefix('(')
            .and_then(|s| s.strip_suffix(')'))
        && let Some((v, tainted)) = eval_llvm_ptrtoint(inner, mem)?
    {
        return Ok((v, tainted));
    }
    let (val_tok, trailing) =
        scan_llvm_token(trimmed).ok_or_else(|| format!("malformed LLVM value `{}`", trimmed))?;
    if !trailing.trim().is_empty() {
        return Err(format!("unresolved LLVM operand `{}`", trimmed));
    }
    let v = parse_llvm_operand(val_tok, regs)?;
    let tainted = mem.is_operand_unnamed_addr(val_tok, &v);
    Ok((v, tainted))
}
