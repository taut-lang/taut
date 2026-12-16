use super::llvm_intrinsics::parse_llvm_global_decl_header;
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
    /// Positively non-null module-level globals/functions (`global`/`constant` without `extern_weak`
    /// or non-zero `addrspace`, plus `define`d functions) — NEVER `alias`, `ifunc`, `extern_weak`, or undeclared!
    pub(super) nonnull_globals: std::sync::Arc<BTreeSet<String>>,
    /// Positively defined, non-weak, non-interposable, non-`unnamed_addr`, non-TLS, non-zero-sized
    /// module-level globals (`global`/`constant`) guaranteed pairwise distinct per LLVM LangRef!
    pub(super) distinct_defined_globals: std::sync::Arc<BTreeSet<String>>,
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
    let hdr = parse_llvm_global_decl_header(t)?;
    let (sym, is_constant, after_const) = (hdr.sym, hdr.is_constant, hdr.after_storage);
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
    let hdr = parse_llvm_global_decl_header(t)?;
    let (sym, is_constant, after_const) = (hdr.sym, hdr.is_constant, hdr.after_storage);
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
        let void_callee = strip_llvm_void_call_callee(l);
        if l.is_empty()
            || l.starts_with(';')
            || void_callee
                .is_some_and(|c| c.starts_with("llvm.dbg.") || c.starts_with("llvm.lifetime."))
        {
            continue;
        }
        if !saw_yield && void_callee == Some("taut_sched_preempt_point()") {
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

/// Removed standalone unnamed-addr helper — classified directly via `parse_llvm_global_decl_header`.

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

/// Losslessly canonicalizes a global symbol token (`@sym`, `@0`, `@"0"`, `@"foo"`, `@"\FF"`):
/// - Unquotes `@"name"` ONLY when `name` is a valid non-numeric unquoted LLVM named identifier
///   (`[A-Za-z._$-][A-Za-z0-9._$-]*`), keeping numbered `@0` strictly distinct from quoted `@"0"`
///   and preserving non-UTF-8 byte escapes (`@"\FF"` != `@"\FE"`)!
pub(super) fn canon_llvm_global_sym(tok: &str) -> Option<String> {
    let t = tok.trim();
    if !t.starts_with('@') {
        return None;
    }
    if let Some(after_at) = t.strip_prefix("@\"") {
        let bytes = t.as_bytes();
        let end = scan_llvm_quoted_end(bytes, 1);
        if end >= 3 && bytes[end - 1] == b'"' {
            let raw_bytes = decode_llvm_quoted_bytes(&after_at[..end - 3]);
            if is_unquoted_llvm_named_ident(&raw_bytes) {
                return Some(format!("@{}", std::str::from_utf8(&raw_bytes).unwrap()));
            }
            return Some(format!("@{}", format_lossless_quoted_llvm_bytes(&raw_bytes)));
        }
        return None;
    }
    Some(t.to_string())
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

/// Strips optional `tail` / `musttail` / `notail`, `"call "`, optional LLVM calling convention
/// and return/call attribute tokens (e.g. `fastcc`, `ccc`, `coldcc`, `tailcc`, `swifttailcc`,
/// `swiftcc`, `preserve_mostcc`, `preserve_allcc`, `ghccc`, `webkit_jscc`, `anyregcc`,
/// `cxx_fast_tlscc`, `cc <n>`, `noundef`, `addrspace(<n>)`), and `"void @"`, returning the
/// direct callee-and-args suffix (e.g. `"__tn_rc_dec(i64 0)"`).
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
        let next = rest
            .strip_prefix("fastcc ")
            .or_else(|| rest.strip_prefix("ccc "))
            .or_else(|| rest.strip_prefix("coldcc "))
            .or_else(|| rest.strip_prefix("tailcc "))
            .or_else(|| rest.strip_prefix("swifttailcc "))
            .or_else(|| rest.strip_prefix("swiftcc "))
            .or_else(|| rest.strip_prefix("preserve_mostcc "))
            .or_else(|| rest.strip_prefix("preserve_allcc "))
            .or_else(|| rest.strip_prefix("ghccc "))
            .or_else(|| rest.strip_prefix("webkit_jscc "))
            .or_else(|| rest.strip_prefix("anyregcc "))
            .or_else(|| rest.strip_prefix("cxx_fast_tlscc "))
            .or_else(|| {
                let after_cc = rest.strip_prefix("cc ")?.trim_start();
                let digits_end = after_cc
                    .bytes()
                    .take_while(|b| b.is_ascii_digit())
                    .count();
                if digits_end > 0 && after_cc[digits_end..].starts_with(char::is_whitespace) {
                    Some(&after_cc[digits_end..])
                } else {
                    None
                }
            })
            .or_else(|| rest.strip_prefix("noundef "))
            .or_else(|| {
                let after_as = rest.strip_prefix("addrspace(")?;
                let close = after_as.find(')')?;
                let after_paren = &after_as[close + 1..];
                if after_paren.starts_with(char::is_whitespace) {
                    Some(after_paren)
                } else {
                    None
                }
            });
        match next {
            Some(n) => rest = n.trim_start(),
            None => return None,
        }
    }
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

/// Strictly parses an LLVM `define ... @<fn_name>(<params>) ... {` header:
/// finds the VERY FIRST depth-0 `@<sym>` outside quotes/parens/brackets/braces (the defined
/// function's actual identifier, NEVER trailing `prefix ptr @...` or `personality ptr @...`)
/// and requires `(` immediately following `@<sym>`.
fn parse_llvm_define_header(t: &str) -> Option<(String, usize, usize)> {
    let bytes = t.as_bytes();
    let n = bytes.len();
    let mut i = "define ".len();
    let mut pdepth = 0usize;
    let mut bdepth = 0usize;
    let mut cdepth = 0usize;
    while i < n {
        if bytes[i] == b'%' && i + 1 < n && bytes[i + 1] == b'"' {
            i = scan_llvm_quoted_end(bytes, i + 1);
            continue;
        }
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
            b'@' if pdepth == 0 && bdepth == 0 && cdepth == 0 => {
                let (end_pos, _) = scan_llvm_at_symbol(t, i)?;
                let canon = canon_llvm_global_sym(&t[i..end_pos])?;
                let sym = canon.strip_prefix('@')?.to_string();
                let mut lp = end_pos;
                while lp < n && bytes[lp].is_ascii_whitespace() {
                    lp += 1;
                }
                if lp < n && bytes[lp] == b'(' {
                    let rp = find_matching_paren(t, lp)?;
                    return Some((sym, lp, rp));
                }
                return None;
            }
            _ => {}
        }
        i += 1;
    }
    None
}

pub(super) fn parse_all_llvm_fns(ir: &str) -> BTreeMap<String, TvLlvmFn> {
    parse_all_llvm_fns_inner(ir, false)
}

/// Parses all `@taut_fn_*` / `@taut_fn.*` functions PLUS module-local (`internal`/`private`)
/// `@__tn_*` runtime helpers so post-`O2` TV can symbolically evaluate LLVM DAE/IPSCCP-specialized
/// internal helpers (e.g. `define internal fastcc void @__tn_list_set_prim_unchecked(i64 %p)`).
pub(super) fn parse_all_llvm_fns_with_internal_helpers(ir: &str) -> BTreeMap<String, TvLlvmFn> {
    parse_all_llvm_fns_inner(ir, true)
}

fn parse_all_llvm_fns_inner(ir: &str, include_internal_tn_helpers: bool) -> BTreeMap<String, TvLlvmFn> {
    let mut out = BTreeMap::new();
    let mut escaped_syms: BTreeSet<String> = BTreeSet::new();
    let mut const_objs_map: BTreeMap<String, (i64, i64, i64, Vec<i64>)> = BTreeMap::new();
    let mut unit_enums_map: BTreeMap<String, [i64; 6]> = BTreeMap::new();
    let mut unnamed_addr_map: BTreeSet<String> = BTreeSet::new();
    let mut nonnull_globals_map: BTreeSet<String> = BTreeSet::new();
    let mut distinct_defined_globals_map: BTreeSet<String> = BTreeSet::new();
    let empty_const_objs = std::sync::Arc::new(BTreeMap::new());
    let empty_unit_enums = std::sync::Arc::new(BTreeMap::new());
    let empty_set = std::sync::Arc::new(BTreeSet::new());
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
                if let Some((sym, lp, rp)) = parse_llvm_define_header(t) {
                    let fn_at = format!("@{}", sym);
                    if !super::llvm_intrinsics::llvm_header_has_addrspace(t) {
                        nonnull_globals_map.insert(fn_at.clone());
                    }
                    if t[rp + 1..].contains("unnamed_addr") {
                        unnamed_addr_map.insert(fn_at);
                    }
                    // Any `@taut_fn_*` referenced in trailing header clauses (`prefix`/`prologue`/`personality`)
                    // is address-taken/escaped!
                    for (_, _, ref_sym) in collect_taut_fn_refs(&t[rp + 1..]) {
                        escaped_syms.insert(ref_sym);
                    }
                    let is_local_linkage =
                        t.starts_with("define internal ") || t.starts_with("define private ");
                    let keep_fn = sym.starts_with("taut_fn_")
                        || sym.starts_with("taut_fn.")
                        || (include_internal_tn_helpers
                            && is_local_linkage
                            && sym.starts_with("__tn_"));
                    if keep_fn {
                        cur_sym = Some(sym);
                        // Require positively established module-local linkage (`internal` or `private`).
                        // `define hidden` is external linkage with hidden DSO visibility — never local!
                        cur_is_local = is_local_linkage;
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
                if let Some(hdr) = parse_llvm_global_decl_header(t) {
                    if hdr.is_unnamed_addr {
                        unnamed_addr_map.insert(hdr.sym.clone());
                    }
                    if hdr.is_nonnull_def {
                        nonnull_globals_map.insert(hdr.sym.clone());
                    }
                    if hdr.is_distinct_defined {
                        distinct_defined_globals_map.insert(hdr.sym);
                    }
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
                            unnamed_addr_globals: std::sync::Arc::clone(&empty_set),
                            nonnull_globals: std::sync::Arc::clone(&empty_set),
                            distinct_defined_globals: std::sync::Arc::clone(&empty_set),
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
    if !nonnull_globals_map.is_empty() {
        let shared = std::sync::Arc::new(nonnull_globals_map);
        for f in out.values_mut() {
            f.nonnull_globals = std::sync::Arc::clone(&shared);
        }
    }
    if !distinct_defined_globals_map.is_empty() {
        let shared = std::sync::Arc::new(distinct_defined_globals_map);
        for f in out.values_mut() {
            f.distinct_defined_globals = std::sync::Arc::clone(&shared);
        }
    }
    out
}

/// Explicit 4-bit scalar/address provenance flags propagated across SSA registers, stack/global
/// slots, heap `enum_slots`, aggregates/vectors, calls, merges, and returns:
/// - `RET_FLAG_UNNAMED_ADDR` (1): derived from an `unnamed_addr` / `local_unnamed_addr` global
/// - `RET_FLAG_PTRTOINT_ORIG` (2): unmodified `ptrtoint` handle (direct copy / phi / portable null-select)
/// - `RET_FLAG_PTRTOINT_DERIVED` (4): arithmetic/cast/intrinsic/non-null-mixed derived `ptrtoint` integer
/// - `RET_FLAG_HEAP_HANDLE` (8): authenticated `$heap_` handle allocated by `taut_rc_alloc`/etc.
pub(super) const RET_FLAG_UNNAMED_ADDR: u8 = 1;
pub(super) const RET_FLAG_PTRTOINT_ORIG: u8 = 2;
pub(super) const RET_FLAG_PTRTOINT_DERIVED: u8 = 4;
pub(super) const RET_FLAG_PTRTOINT_ANY: u8 = RET_FLAG_PTRTOINT_ORIG | RET_FLAG_PTRTOINT_DERIVED;
pub(super) const RET_FLAG_HEAP_HANDLE: u8 = 8;

/// Joins two provenance bitmasks across a conditional branch (`Ite(cond, v1, v2)`).
/// Preserves `ORIG` ONLY when both sides are unmodified `ORIG` handles (or one is `ORIG` and the
/// other is pure literal `0` or an authenticated `$heap_` handle), downgrading any mix with a
/// non-zero integer or `DERIVED` to `DERIVED`!
pub(super) fn join_taints(t1: u8, v1: &BvExpr, t2: u8, v2: &BvExpr) -> u8 {
    let unnamed = (t1 | t2) & RET_FLAG_UNNAMED_ADDR;
    if ((t1 | t2) & RET_FLAG_PTRTOINT_DERIVED) != 0 {
        return unnamed | RET_FLAG_PTRTOINT_DERIVED;
    }
    let o1 = (t1 & RET_FLAG_PTRTOINT_ORIG) != 0;
    let o2 = (t2 & RET_FLAG_PTRTOINT_ORIG) != 0;
    let h1 = (t1 & RET_FLAG_HEAP_HANDLE) != 0;
    let h2 = (t2 & RET_FLAG_HEAP_HANDLE) != 0;
    if !o1 && !o2 {
        let heap = if (h1 && h2)
            || (h1 && (t2 & !RET_FLAG_HEAP_HANDLE) == 0 && *v2 == BvExpr::Const(0))
            || (h2 && (t1 & !RET_FLAG_HEAP_HANDLE) == 0 && *v1 == BvExpr::Const(0))
        {
            RET_FLAG_HEAP_HANDLE
        } else {
            0
        };
        return unnamed | heap;
    }
    if (o1 && (o2 || h2))
        || (o2 && h1)
        || (o1 && (t2 & !RET_FLAG_HEAP_HANDLE) == 0 && *v2 == BvExpr::Const(0))
        || (o2 && (t1 & !RET_FLAG_HEAP_HANDLE) == 0 && *v1 == BvExpr::Const(0))
    {
        unnamed | RET_FLAG_PTRTOINT_ORIG
    } else {
        unnamed | RET_FLAG_PTRTOINT_DERIVED
    }
}

/// Downgrades any `PTRTOINT_ORIG` provenance bit to `PTRTOINT_DERIVED` (and clears `HEAP_HANDLE`)
/// across arithmetic, casts, bitcasts, or intrinsics so modified integers can NEVER masquerade as
/// unmodified handles!
pub(super) fn downgrade_taint_to_derived(t: u8) -> u8 {
    let unnamed = t & RET_FLAG_UNNAMED_ADDR;
    if (t & RET_FLAG_PTRTOINT_ANY) != 0 {
        unnamed | RET_FLAG_PTRTOINT_DERIVED
    } else {
        unnamed
    }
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
    /// Positively non-null module-level globals/functions (`@sym`).
    pub(super) nonnull_globals: std::sync::Arc<BTreeSet<String>>,
    /// Positively defined, non-weak, non-alias, non-`unnamed_addr`, non-zero-sized globals (`@sym`).
    pub(super) distinct_defined_globals: std::sync::Arc<BTreeSet<String>>,
    /// Symbol-interned addresses for immutable globals (`@sym` -> `hid`) separated from payload
    /// decoding so EVERY global (including unsupported `.cobj.*` layouts) gets a single consistent
    /// handle across caller/callee!
    pub(super) const_obj_handles: BTreeMap<String, i64>,
    /// Synthetic base handle IDs allocated for `unnamed_addr` / `local_unnamed_addr` globals whose
    /// pointer address identity is unspecified per LLVM LangRef.
    pub(super) unnamed_addr_handles: BTreeSet<i64>,
    /// Metadata for uninterpreted symbolic `ptrtoint` addresses (`SymAddr(sym)` ->
    /// `(backing_hid, base, word_off, is_unnamed)`). `ptrtoint` NEVER yields a concrete magic
    /// `Const(hid)`, eliminating synthetic address constant-folding and forgery at the root!
    pub(super) sym_addr_info: BTreeMap<String, (i64, String, i64, bool)>,
    /// Handle IDs allocated EXCLUSIVELY by `$heap_` object allocators (`taut_rc_alloc`,
    /// `taut_list_filled`, `__tn_list_push`, `__tn_rc_ensure_unique`, `__tn_record_new`).
    /// Completely disjoint from global `ptrtoint` handles!
    pub(super) synthetic_heap_hids: BTreeSet<i64>,
    /// Explicit 3-bit provenance (`UNNAMED_ADDR | PTRTOINT_ORIG | PTRTOINT_DERIVED`) per SSA reg.
    pub(super) reg_taints: BTreeMap<String, u8>,
    /// Explicit 3-bit provenance per scalar memory slot (`mem.slots` key).
    pub(super) slot_taints: BTreeMap<String, u8>,
    /// Explicit 3-bit provenance per heap `enum_slots` entry.
    pub(super) enum_slot_taints: BTreeMap<(i64, i64), u8>,
    /// Explicit 3-bit provenance per aggregate/vector lane `(agg_id, field_idx)`.
    pub(super) agg_field_taints: BTreeMap<(i64, i64), u8>,
    /// Per-lane/per-field poison-definedness predicate (absent == unconditionally defined `1`),
    /// discharged lazily when a vector lane is consumed (`extractelement` / `vector.reduce`).
    pub(super) agg_field_defined: BTreeMap<(i64, i64), BvExpr>,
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
            nonnull_globals: std::sync::Arc::clone(&f.nonnull_globals),
            distinct_defined_globals: std::sync::Arc::clone(&f.distinct_defined_globals),
            const_obj_handles: BTreeMap::new(),
            unnamed_addr_handles: BTreeSet::new(),
            sym_addr_info: BTreeMap::new(),
            synthetic_heap_hids: BTreeSet::new(),
            reg_taints: BTreeMap::new(),
            slot_taints: BTreeMap::new(),
            enum_slot_taints: BTreeMap::new(),
            agg_field_taints: BTreeMap::new(),
            agg_field_defined: BTreeMap::new(),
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
        self.synthetic_heap_hids.insert(hid);
        (base, hid)
    }

    /// Creates a deterministic SMT-LIB-safe `BvExpr::SymAddr` variable name for `ptrtoint` of
    /// `(base, off)` and records its backing handle metadata in `sym_addr_info`.
    pub(super) fn make_sym_addr(&mut self, base: &str, off: i64, is_unnamed: bool, hid: i64) -> String {
        let mut hex = String::with_capacity(base.len() * 2);
        for &b in base.as_bytes() {
            hex.push_str(&format!("{:02x}", b));
        }
        let off_tag = if off >= 0 {
            format!("p{}", off)
        } else {
            format!("m{}", off.unsigned_abs())
        };
        let sym = if base.starts_with('@') {
            if is_unnamed {
                if self.nonnull_globals.contains(base) {
                    format!("__tv_p2i_u_nn_{}_{}", hex, off_tag)
                } else {
                    format!("__tv_p2i_u_any_{}_{}", hex, off_tag)
                }
            } else if self.distinct_defined_globals.contains(base) {
                if off == 0 {
                    format!("__tv_p2i_g0_{}", hex)
                } else {
                    format!("__tv_p2i_go_{}_{}", hex, off_tag)
                }
            } else if self.nonnull_globals.contains(base) {
                format!("__tv_p2i_nn_{}_{}", hex, off_tag)
            } else {
                format!("__tv_p2i_any_{}_{}", hex, off_tag)
            }
        } else {
            format!("__tv_p2i_l_{}_{}", hex, off_tag)
        };
        self.sym_addr_info
            .insert(sym.clone(), (hid, base.to_string(), off, is_unnamed));
        sym
    }

    /// Resolves an authenticated object handle expression (`BvExpr::SymAddr` from `ptrtoint`,
    /// `BvExpr::HeapHandle(hid)` from `$heap_` allocators, or `Const(0)` null) to its backing `hid`.
    /// Rejects ALL non-zero raw `BvExpr::Const(k)` integers fail-closed!
    pub(super) fn resolve_expr_handle(&self, expr: &BvExpr) -> Option<i64> {
        match expr {
            BvExpr::Const(0) => Some(0),
            BvExpr::HeapHandle(hid) if self.synthetic_heap_hids.contains(hid) => Some(*hid),
            BvExpr::SymAddr(s) => self.sym_addr_info.get(s).map(|(hid, _, _, _)| *hid),
            _ => None,
        }
    }

    /// Resolves a backing `(base, word_offset)` for an already-authenticated handle ID.
    pub(super) fn resolve_handle_backing(&self, hid: i64) -> Option<(String, i64)> {
        self.ptr_handles.get(&hid).cloned()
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
        self.slot_taints
            .retain(|k, _| !Self::slot_key_matches_base(k, base));
        let matching_hids: BTreeSet<i64> = self
            .ptr_handles
            .iter()
            .filter_map(|(&hid, (hb, _))| (hb == base).then_some(hid))
            .collect();
        if !matching_hids.is_empty() {
            self.enum_slots
                .retain(|(hid, _), _| !matching_hids.contains(hid));
            self.enum_slot_taints
                .retain(|(hid, _), _| !matching_hids.contains(hid));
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
    /// updates `slots` + `slot_taints`, AND keeps heap `enum_slots`/`enum_slot_taints`/`enum_tags`/`list_lens`
    /// coherent when storing directly through an `inttoptr`+`gep` pointer into a heap object!
    pub(super) fn write_scalar_slot(&mut self, base: &str, off: i64, v: BvExpr, taint_flags: u8) {
        let mut flags = taint_flags;
        if self.expr_mentions_unnamed_addr(&v) {
            flags |= RET_FLAG_UNNAMED_ADDR;
        }
        let key = Self::slot_key(base, off);
        self.invalidate_agg_slots_for_base(base);
        self.slots.insert(key.clone(), v.clone());
        if flags != 0 {
            self.slot_taints.insert(key, flags);
        } else {
            self.slot_taints.remove(&key);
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
                if flags != 0 {
                    self.enum_slot_taints.insert((hid, sidx), flags);
                } else {
                    self.enum_slot_taints.remove(&(hid, sidx));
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

    pub(super) fn set_reg_taint(&mut self, dst: &str, flags: u8) {
        let canon = canon_llvm_local_sym(dst);
        if flags != 0 {
            self.reg_taints.insert(canon, flags);
        } else {
            self.reg_taints.remove(&canon);
        }
    }

    pub(super) fn get_reg_taint(&self, tok: &str) -> u8 {
        self.reg_taints
            .get(&canon_llvm_local_sym(tok))
            .copied()
            .unwrap_or(0)
    }

    pub(super) fn get_slot_taint(&self, key: &str) -> u8 {
        self.slot_taints.get(key).copied().unwrap_or(0)
    }

    pub(super) fn set_slot_taint(&mut self, key: String, flags: u8) {
        if flags != 0 {
            self.slot_taints.insert(key, flags);
        } else {
            self.slot_taints.remove(&key);
        }
    }

    pub(super) fn get_enum_slot_taint(&self, k: (i64, i64)) -> u8 {
        self.enum_slot_taints.get(&k).copied().unwrap_or(0)
    }

    pub(super) fn set_enum_slot_taint(&mut self, k: (i64, i64), flags: u8) {
        if flags != 0 {
            self.enum_slot_taints.insert(k, flags);
        } else {
            self.enum_slot_taints.remove(&k);
        }
    }

    /// Computes intrinsic `UNNAMED_ADDR | PTRTOINT_ORIG | PTRTOINT_DERIVED` provenance directly
    /// from any `BvExpr::SymAddr` nodes inside `expr` so NO instruction can silently drop address
    /// taint! Portable `eq`/`ne` comparisons on valid `ORIG`/`0` non-`unnamed_addr` operands yield `0`.
    pub(super) fn expr_intrinsic_taint(&self, expr: &BvExpr) -> u8 {
        match expr {
            BvExpr::SymAddr(s) => {
                let mut f = RET_FLAG_PTRTOINT_ORIG;
                if self.sym_addr_info.get(s).is_some_and(|x| x.3)
                    || s.starts_with("__tv_p2i_u_")
                {
                    f |= RET_FLAG_UNNAMED_ADDR;
                }
                f
            }
            BvExpr::HeapHandle(_) => RET_FLAG_HEAP_HANDLE,
            BvExpr::Const(_) | BvExpr::Param(_) => 0,
            BvExpr::BoolNot(a) => {
                let t = self.expr_intrinsic_taint(a);
                if (t & (RET_FLAG_PTRTOINT_ANY | RET_FLAG_UNNAMED_ADDR)) == 0 {
                    0
                } else {
                    downgrade_taint_to_derived(t)
                }
            }
            BvExpr::Cmp(pred, a, b) => {
                let ta = self.expr_intrinsic_taint(a);
                let tb = self.expr_intrinsic_taint(b);
                if matches!(*pred, "eq" | "ne")
                    && ((ta | tb) & (RET_FLAG_UNNAMED_ADDR | RET_FLAG_PTRTOINT_DERIVED)) == 0
                {
                    let a_any = (ta & RET_FLAG_PTRTOINT_ANY) != 0;
                    let b_any = (tb & RET_FLAG_PTRTOINT_ANY) != 0;
                    if !a_any && !b_any {
                        return 0;
                    }
                    let a_ok = (ta & RET_FLAG_PTRTOINT_ORIG) != 0;
                    let b_ok = (tb & RET_FLAG_PTRTOINT_ORIG) != 0;
                    let a_zero = !a_any && *a.as_ref() == BvExpr::Const(0);
                    let b_zero = !b_any && *b.as_ref() == BvExpr::Const(0);
                    if (a_ok && b_ok) || (a_ok && b_zero) || (b_ok && a_zero) {
                        return 0;
                    }
                }
                downgrade_taint_to_derived(ta | tb)
            }
            BvExpr::Ite(c, t, e) => {
                let tc = self.expr_intrinsic_taint(c);
                let tt = self.expr_intrinsic_taint(t);
                let te = self.expr_intrinsic_taint(e);
                if (tc & (RET_FLAG_PTRTOINT_ANY | RET_FLAG_UNNAMED_ADDR)) != 0 {
                    downgrade_taint_to_derived(tc | tt | te)
                } else {
                    join_taints(tt, t, te, e)
                }
            }
            BvExpr::Neg(a)
            | BvExpr::BitNot(a)
            | BvExpr::FpNeg(a)
            | BvExpr::CastInt { expr: a, .. }
            | BvExpr::SignedRangeOverflow { expr: a, .. } => {
                downgrade_taint_to_derived(self.expr_intrinsic_taint(a))
            }
            BvExpr::Bin(_, a, b)
            | BvExpr::FpBin(_, a, b)
            | BvExpr::FpCmp(_, a, b)
            | BvExpr::AddOverflow { lhs: a, rhs: b, .. }
            | BvExpr::SubOverflow { lhs: a, rhs: b, .. }
            | BvExpr::MulOverflow { lhs: a, rhs: b, .. } => {
                downgrade_taint_to_derived(self.expr_intrinsic_taint(a) | self.expr_intrinsic_taint(b))
            }
            BvExpr::Trunc65To64(w) | BvExpr::Bit64Of65(w) => {
                downgrade_taint_to_derived(self.bv65_intrinsic_taint(w))
            }
        }
    }

    fn bv65_intrinsic_taint(&self, w: &Bv65Expr) -> u8 {
        match w {
            Bv65Expr::Const(_) => 0,
            Bv65Expr::Zext64(e) | Bv65Expr::Sext64(e) => self.expr_intrinsic_taint(e),
            Bv65Expr::Bin(_, a, b) => self.bv65_intrinsic_taint(a) | self.bv65_intrinsic_taint(b),
        }
    }

    /// Returns explicit provenance for operand `(tok, expr)`: combines `reg_taints[tok]` with
    /// intrinsic `SymAddr` provenance inside `expr`. Whenever `DERIVED` is present, clears `ORIG`.
    pub(super) fn operand_taints(&self, tok: &str, expr: &BvExpr) -> u8 {
        let mut f = self.get_reg_taint(tok) | self.expr_intrinsic_taint(expr);
        if self.expr_mentions_unnamed_addr(expr) {
            f |= RET_FLAG_UNNAMED_ADDR;
        }
        if (f & RET_FLAG_PTRTOINT_DERIVED) != 0 {
            f &= !RET_FLAG_PTRTOINT_ORIG;
        }
        f
    }

    pub(super) fn is_operand_unnamed_addr(&self, tok: &str, expr: &BvExpr) -> bool {
        (self.operand_taints(tok, expr) & RET_FLAG_UNNAMED_ADDR) != 0
    }

    /// Returns `true` iff `expr` mentions any `unnamed_addr` / `local_unnamed_addr` global
    /// (via `SymAddr` or synthetic handle ID).
    pub(super) fn expr_mentions_unnamed_addr(&self, expr: &BvExpr) -> bool {
        (self.expr_intrinsic_taint(expr) & RET_FLAG_UNNAMED_ADDR) != 0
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
        for (k, v) in &other.sym_addr_info {
            self.sym_addr_info.entry(k.clone()).or_insert_with(|| v.clone());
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
        for (&k, &t) in &mem_e.agg_field_taints {
            merged.agg_field_taints.entry(k).or_insert(t);
        }
        for (k, d) in &mem_e.agg_field_defined {
            merged.agg_field_defined.entry(*k).or_insert_with(|| d.clone());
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
        for (k, v) in &mem_e.sym_addr_info {
            merged.sym_addr_info.entry(k.clone()).or_insert_with(|| v.clone());
        }
        for &hid in &mem_e.synthetic_heap_hids {
            merged.synthetic_heap_hids.insert(hid);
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
            let tt = mem_t.get_slot_taint(&k);
            let te = mem_e.get_slot_taint(&k);
            match (mem_t.slots.get(&k), mem_e.slots.get(&k)) {
                (Some(vt), Some(ve)) if vt == ve => {
                    merged.slots.insert(k.clone(), vt.clone());
                    merged.set_slot_taint(k, join_taints(tt, vt, te, ve));
                }
                (Some(vt), Some(ve)) => {
                    merged.slots.insert(
                        k.clone(),
                        BvExpr::Ite(
                            Box::new(cond.clone()),
                            Box::new(vt.clone()),
                            Box::new(ve.clone()),
                        )
                        .simplify(),
                    );
                    merged.set_slot_taint(k, join_taints(tt, vt, te, ve));
                }
                (Some(vt), None) => {
                    let base = Self::slot_key_base(&k);
                    let is_preexisting_global =
                        base.starts_with('@') && !mem_t.synthetic_heap_bases.contains(base);
                    if is_preexisting_global || mem_e.has_base_known(base) {
                        merged.slots.remove(&k);
                        merged.slot_taints.remove(&k);
                        if Self::is_nonlocal_base(base) {
                            merged.invalidated_scalar_bases.insert(base.to_string());
                        }
                    } else {
                        merged.slots.insert(k.clone(), vt.clone());
                        merged.set_slot_taint(k, tt);
                    }
                }
                (None, Some(ve)) => {
                    let base = Self::slot_key_base(&k);
                    let is_preexisting_global =
                        base.starts_with('@') && !mem_e.synthetic_heap_bases.contains(base);
                    if is_preexisting_global || mem_t.has_base_known(base) {
                        merged.slots.remove(&k);
                        merged.slot_taints.remove(&k);
                        if Self::is_nonlocal_base(base) {
                            merged.invalidated_scalar_bases.insert(base.to_string());
                        }
                    } else {
                        merged.slots.insert(k.clone(), ve.clone());
                        merged.set_slot_taint(k, te);
                    }
                }
                (None, None) => {}
            }
        }
        let mut all_enum_keys: BTreeSet<(i64, i64)> = mem_t.enum_slots.keys().copied().collect();
        all_enum_keys.extend(mem_e.enum_slots.keys().copied());
        for k in all_enum_keys {
            let (hid, sidx) = k;
            let tt = mem_t.get_enum_slot_taint(k);
            let te = mem_e.get_enum_slot_taint(k);
            match (mem_t.enum_slots.get(&k), mem_e.enum_slots.get(&k)) {
                (Some(vt), Some(ve)) if vt == ve => {
                    merged.enum_slots.insert(k, vt.clone());
                    merged.set_enum_slot_taint(k, join_taints(tt, vt, te, ve));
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
                    merged.set_enum_slot_taint(k, join_taints(tt, vt, te, ve));
                }
                (Some(vt), None) => {
                    if let Some((base, off)) = mem_e.ptr_handles.get(&hid)
                        && let Some(ve) = mem_e.slots.get(&Self::slot_key(base, off + 5 + sidx))
                    {
                        let sk = Self::slot_key(base, off + 5 + sidx);
                        let se = mem_e.get_slot_taint(&sk);
                        merged.set_enum_slot_taint(k, join_taints(tt, vt, se, ve));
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
                        merged.set_enum_slot_taint(k, tt);
                    } else {
                        merged.enum_slots.remove(&k);
                        merged.enum_slot_taints.remove(&k);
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
                        let st = mem_t.get_slot_taint(&sk);
                        merged.set_enum_slot_taint(k, join_taints(st, vt, te, ve));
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
                        merged.set_enum_slot_taint(k, te);
                    } else {
                        merged.enum_slots.remove(&k);
                        merged.enum_slot_taints.remove(&k);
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
        for (&k, &t) in &other.agg_field_taints {
            self.agg_field_taints.entry(k).or_insert(t);
        }
        for (k, d) in &other.agg_field_defined {
            self.agg_field_defined.entry(*k).or_insert_with(|| d.clone());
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
        for (k, v) in &other.sym_addr_info {
            self.sym_addr_info.entry(k.clone()).or_insert_with(|| v.clone());
        }
        for &hid in &other.synthetic_heap_hids {
            self.synthetic_heap_hids.insert(hid);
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
        self.slot_taints
            .retain(|k, _| !Self::is_nonlocal_base(k) || other.slots.contains_key(k));
        self.agg_slot_handles
            .retain(|k, _| !Self::is_nonlocal_base(k) || other.agg_slot_handles.contains_key(k));
        self.enum_slots.retain(|k, _| {
            !other.ptr_handles.contains_key(&k.0) || other.enum_slots.contains_key(k)
        });
        self.enum_slot_taints.retain(|k, _| {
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
            self.set_enum_slot_taint(k, other.get_enum_slot_taint(k));
        }
        for (k, v) in &other.slots {
            if Self::is_nonlocal_base(k) {
                self.slots.insert(k.clone(), v.clone());
                self.set_slot_taint(k.clone(), other.get_slot_taint(k));
            }
        }
        for (k, v) in &other.agg_slot_handles {
            if Self::is_nonlocal_base(k) {
                self.agg_slot_handles.insert(k.clone(), v.clone());
            }
        }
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
