//! Canonical `api/*.txt` line parser and `api/` directory loader (`D-70`).

use crate::api_spec::{
    ApiBaseline, ApiDetails, ApiEntry, ApiEnumVariant, ApiGuarantees, ApiParam, ApiRecordField,
    ApiTraitMethod, StdApiVersionIndex, base_type_name, build_entry,
};
use crate::toolchain::TautVersion;
use std::fs;
use std::path::{Path, PathBuf};

fn strip_trailing_tag(line: &str) -> (&str, Option<String>) {
    let mut in_str = false;
    let mut esc = false;
    let bytes = line.as_bytes();
    for (i, &b) in bytes.iter().enumerate() {
        if esc {
            esc = false;
            continue;
        }
        if in_str {
            if b == b'\\' {
                esc = true;
            } else if b == b'"' {
                in_str = false;
            }
            continue;
        }
        if b == b'"' {
            in_str = true;
        } else if b == b'#' {
            let left = line[..i].trim_end();
            let tag = line[i + 1..].trim();
            return (
                left,
                if tag.is_empty() {
                    None
                } else {
                    Some(tag.to_string())
                },
            );
        }
    }
    (line.trim(), None)
}

/// Splits `s` on `delim` characters only at nesting depth 0 outside strings.
fn split_top_level(s: &str, delim: char) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut in_str = false;
    let mut esc = false;
    let mut p_depth = 0i32;
    let mut b_depth = 0i32;
    let mut c_depth = 0i32;
    for ch in s.chars() {
        if esc {
            cur.push(ch);
            esc = false;
            continue;
        }
        if in_str {
            cur.push(ch);
            if ch == '\\' {
                esc = true;
            } else if ch == '"' {
                in_str = false;
            }
            continue;
        }
        match ch {
            '"' => {
                in_str = true;
                cur.push(ch);
            }
            '(' => {
                p_depth += 1;
                cur.push(ch);
            }
            ')' => {
                p_depth -= 1;
                cur.push(ch);
            }
            '[' => {
                b_depth += 1;
                cur.push(ch);
            }
            ']' => {
                b_depth -= 1;
                cur.push(ch);
            }
            '{' => {
                c_depth += 1;
                cur.push(ch);
            }
            '}' => {
                c_depth -= 1;
                cur.push(ch);
            }
            c if c == delim && p_depth == 0 && b_depth == 0 && c_depth == 0 => {
                let t = cur.trim();
                if !t.is_empty() {
                    out.push(t.to_string());
                }
                cur.clear();
            }
            _ => cur.push(ch),
        }
    }
    let t = cur.trim();
    if !t.is_empty() {
        out.push(t.to_string());
    }
    out
}

/// Finds the matching closing delimiter (`)`, `]`, `}`) starting at `open_idx`.
fn find_matching_delim(s: &str, open_idx: usize, open: char, close: char) -> Option<usize> {
    if !s.get(open_idx..)?.starts_with(open) {
        return None;
    }
    let mut depth = 0i32;
    let mut in_str = false;
    let mut esc = false;
    for (offset, ch) in s[open_idx..].char_indices() {
        if esc {
            esc = false;
            continue;
        }
        if in_str {
            if ch == '\\' {
                esc = true;
            } else if ch == '"' {
                in_str = false;
            }
            continue;
        }
        if ch == '"' {
            in_str = true;
        } else if ch == open {
            depth += 1;
        } else if ch == close {
            depth -= 1;
            if depth == 0 {
                return Some(open_idx + offset);
            }
        }
    }
    None
}

/// Finds a top-level keyword token (bounded by whitespace/start/end) outside strings/brackets.
fn find_top_level_kw(s: &str, kw: &str) -> Option<usize> {
    let bytes = s.as_bytes();
    let mut in_str = false;
    let mut esc = false;
    let mut p_depth = 0i32;
    let mut b_depth = 0i32;
    let mut c_depth = 0i32;
    let kw_len = kw.len();
    for (i, ch) in s.char_indices() {
        if esc {
            esc = false;
            continue;
        }
        if in_str {
            if ch == '\\' {
                esc = true;
            } else if ch == '"' {
                in_str = false;
            }
            continue;
        }
        match ch {
            '"' => in_str = true,
            '(' => p_depth += 1,
            ')' => p_depth -= 1,
            '[' => b_depth += 1,
            ']' => b_depth -= 1,
            '{' => c_depth += 1,
            '}' => c_depth -= 1,
            _ => {
                if p_depth == 0
                    && b_depth == 0
                    && c_depth == 0
                    && s[i..].starts_with(kw)
                {
                    let before_ok = i == 0 || bytes[i - 1].is_ascii_whitespace();
                    let after_idx = i + kw_len;
                    let after_ok = after_idx == bytes.len()
                        || bytes[after_idx].is_ascii_whitespace();
                    if before_ok && after_ok {
                        return Some(i);
                    }
                }
            }
        }
    }
    None
}

fn parse_name_and_tparams(s: &str) -> (String, Vec<String>, &str) {
    let s = s.trim_start();
    let end_name = s
        .find(|c: char| {
            c.is_whitespace() || c == '[' || c == '(' || c == '{' || c == ':' || c == '='
        })
        .unwrap_or(s.len());
    let name = s[..end_name].to_string();
    let rest = &s[end_name..];
    if rest.starts_with('[') {
        if let Some(close) = find_matching_delim(rest, 0, '[', ']') {
            let tps = split_top_level(&rest[1..close], ',');
            return (name, tps, rest[close + 1..].trim_start());
        }
    }
    (name, Vec::new(), rest.trim_start())
}

fn parse_param_list(raw: &str) -> Vec<ApiParam> {
    split_top_level(raw, ',')
        .into_iter()
        .map(|part| {
            let mut s = part.trim();
            let is_inout = if let Some(r) = s.strip_prefix("inout ") {
                s = r.trim_start();
                true
            } else {
                false
            };
            let is_variadic = if let Some(r) = s.strip_prefix("...") {
                s = r.trim_start();
                true
            } else {
                false
            };
            let (head, where_pred) = if let Some(wi) = find_top_level_kw(s, "where") {
                (s[..wi].trim(), Some(s[wi + 5..].trim().to_string()))
            } else {
                (s, None)
            };
            let (name, ty) = match head.split_once(char::is_whitespace) {
                Some((n, t)) => (n.trim().to_string(), t.trim().to_string()),
                None => {
                    if head == "self" {
                        ("self".to_string(), "Self".to_string())
                    } else {
                        (head.to_string(), String::new())
                    }
                }
            };
            ApiParam {
                name,
                ty,
                is_inout,
                is_variadic,
                where_pred,
            }
        })
        .collect()
}

fn parse_callable_tail(
    mut tail: &str,
) -> (String, ApiGuarantees, Vec<String>, Vec<String>, bool) {
    let mut has_default = false;
    if let Some(stripped) = tail.trim_end().strip_suffix("= default") {
        has_default = true;
        tail = stripped.trim_end();
    }
    // Split off `requires` / `ensures` clauses scanning left-to-right at top level.
    let mut requires = Vec::new();
    let mut ensures = Vec::new();
    let mut head_end = tail.len();
    let mut clause_starts: Vec<(usize, bool)> = Vec::new();
    let mut scan = 0usize;
    while scan < tail.len() {
        let next_req = find_top_level_kw(&tail[scan..], "requires").map(|o| (scan + o, true));
        let next_ens = find_top_level_kw(&tail[scan..], "ensures").map(|o| (scan + o, false));
        let next = match (next_req, next_ens) {
            (Some(a), Some(b)) => Some(if a.0 < b.0 { a } else { b }),
            (a, b) => a.or(b),
        };
        let Some((pos, is_req)) = next else { break };
        clause_starts.push((pos, is_req));
        scan = pos + if is_req { 8 } else { 7 };
    }
    if let Some(&(first_pos, _)) = clause_starts.first() {
        head_end = first_pos;
    }
    for (idx, &(pos, is_req)) in clause_starts.iter().enumerate() {
        let start = pos + if is_req { 8 } else { 7 };
        let end = clause_starts
            .get(idx + 1)
            .map(|&(p, _)| p)
            .unwrap_or(tail.len());
        let clause = tail[start..end].trim().to_string();
        if !clause.is_empty() {
            if is_req {
                requires.push(clause);
            } else {
                ensures.push(clause);
            }
        }
    }
    let mut header = tail[..head_end].trim();
    let mut g = ApiGuarantees::default();
    loop {
        let trimmed = header.trim_end();
        if let Some(r) = trimmed.strip_suffix(" @mem.no_cow") {
            g.no_cow = true;
            header = r;
        } else if let Some(r) = trimmed.strip_suffix(" @mem.no_heap") {
            g.no_heap = true;
            header = r;
        } else if let Some(r) = trimmed.strip_suffix(" unsafe") {
            g.is_unsafe = true;
            header = r;
        } else if let Some(r) = trimmed.strip_suffix(" async") {
            g.is_async = true;
            header = r;
        } else if let Some(r) = trimmed.strip_suffix(" pure") {
            g.is_pure = true;
            header = r;
        } else {
            break;
        }
    }
    let ret_ty = if header.trim().is_empty() {
        "Unit".to_string()
    } else {
        header.trim().to_string()
    };
    (ret_ty, g, requires, ensures, has_default)
}

fn parse_record_fields_block(inner: &str) -> Vec<ApiRecordField> {
    split_top_level(inner, ',')
        .into_iter()
        .map(|part| {
            let s = part.trim().strip_prefix("pub ").unwrap_or(part.trim()).trim();
            let (head, predicate) = if let Some(wi) = find_top_level_kw(s, "where") {
                (s[..wi].trim(), Some(s[wi + 5..].trim().to_string()))
            } else {
                (s, None)
            };
            let (name, ty) = head
                .split_once(char::is_whitespace)
                .map(|(n, t)| (n.trim().to_string(), t.trim().to_string()))
                .unwrap_or_else(|| (head.to_string(), String::new()));
            ApiRecordField {
                name,
                ty,
                predicate,
            }
        })
        .collect()
}

/// Parses a single canonical `api/*.txt` line into a structured `ApiEntry`.
/// Returns `Ok(None)` for blank or comment-only lines.
pub fn parse_api_line(raw: &str) -> Result<Option<ApiEntry>, String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() || trimmed.starts_with('#') {
        return Ok(None);
    }
    let (body, tag) = strip_trailing_tag(trimmed);
    let rest = body
        .strip_prefix("pkg ")
        .ok_or_else(|| format!("expected `pkg <mod>, ...`, got `{}`", body))?;
    let (pkg, decl) = rest
        .split_once(',')
        .ok_or_else(|| format!("missing `,` after package name in `{}`", body))?;
    let pkg = pkg.trim();
    let decl = decl.trim();

    if let Some(after) = decl.strip_prefix("fn ") {
        let (name, type_params, rem) = parse_name_and_tparams(after);
        let close = find_matching_delim(rem, 0, '(', ')')
            .ok_or_else(|| format!("malformed fn parameter list in `{}`", body))?;
        let params = parse_param_list(&rem[1..close]);
        let (ret_ty, guarantees, requires, ensures, _) = parse_callable_tail(&rem[close + 1..]);
        let details = ApiDetails::Callable {
            receiver: None,
            type_params,
            params,
            ret_ty,
            guarantees,
            requires,
            ensures,
        };
        return Ok(Some(build_entry(pkg, &name, details, tag)));
    }
    if let Some(after) = decl.strip_prefix("method (") {
        let synthetic = format!("({}", after);
        let r_close = find_matching_delim(&synthetic, 0, '(', ')')
            .map(|i| i - 1)
            .ok_or_else(|| format!("malformed method receiver in `{}`", body))?;
        let recv = after[..r_close].trim().to_string();
        let after_recv = after[r_close + 1..].trim_start();
        let (name, type_params, rem) = parse_name_and_tparams(after_recv);
        let close = find_matching_delim(rem, 0, '(', ')')
            .ok_or_else(|| format!("malformed method parameter list in `{}`", body))?;
        let params = parse_param_list(&rem[1..close]);
        let (ret_ty, guarantees, requires, ensures, _) = parse_callable_tail(&rem[close + 1..]);
        let details = ApiDetails::Callable {
            receiver: Some(recv),
            type_params,
            params,
            ret_ty,
            guarantees,
            requires,
            ensures,
        };
        return Ok(Some(build_entry(pkg, &name, details, tag)));
    }
    if let Some(after) = decl.strip_prefix("const ") {
        let (name, ty) = after
            .split_once(char::is_whitespace)
            .ok_or_else(|| format!("malformed const declaration `{}`", body))?;
        let details = ApiDetails::Const {
            ty: ty.trim().to_string(),
        };
        return Ok(Some(build_entry(pkg, name.trim(), details, tag)));
    }
    if decl.starts_with("distinct type ") || decl.starts_with("type ") {
        let (is_distinct, after) = if let Some(a) = decl.strip_prefix("distinct type ") {
            (true, a)
        } else {
            (false, decl.strip_prefix("type ").unwrap())
        };
        let (name, type_params, mut rem) = parse_name_and_tparams(after);
        let mut derives = Vec::new();
        if let Some(after_d) = rem.strip_prefix("@derive(") {
            let synthetic = format!("({}", after_d);
            let close = find_matching_delim(&synthetic, 0, '(', ')')
                .ok_or_else(|| format!("malformed @derive in `{}`", body))?
                - 1;
            derives = split_top_level(&after_d[..close], ',');
            rem = after_d[close + 1..].trim_start();
        }
        let rhs = rem
            .strip_prefix('=')
            .ok_or_else(|| format!("missing `=` in type alias `{}`", body))?
            .trim();
        let (base_ty, where_pred) = if let Some(wi) = find_top_level_kw(rhs, "where") {
            (
                rhs[..wi].trim().to_string(),
                Some(rhs[wi + 5..].trim().to_string()),
            )
        } else {
            (rhs.to_string(), None)
        };
        let details = ApiDetails::TypeAlias {
            is_distinct,
            type_params,
            derives,
            base_ty,
            where_pred,
        };
        return Ok(Some(build_entry(pkg, &name, details, tag)));
    }
    if decl.starts_with("record ")
        || decl.starts_with("linear record ")
        || decl.starts_with("ghost record ")
        || decl.starts_with("ghost linear record ")
    {
        let mut s = decl;
        let is_ghost = if let Some(r) = s.strip_prefix("ghost ") {
            s = r;
            true
        } else {
            false
        };
        let is_linear = if let Some(r) = s.strip_prefix("linear ") {
            s = r;
            true
        } else {
            false
        };
        let after = s.strip_prefix("record ").unwrap();
        let (name, type_params, mut rem) = parse_name_and_tparams(after);
        let mut repr = None;
        let mut is_packed = false;
        let mut is_thread_local = false;
        loop {
            rem = rem.trim_start();
            if let Some(after_r) = rem.strip_prefix("@ffi.repr(") {
                let synthetic = format!("({}", after_r);
                let close = find_matching_delim(&synthetic, 0, '(', ')')
                    .ok_or_else(|| format!("malformed @ffi.repr in `{}`", body))?
                    - 1;
                repr = Some(after_r[..close].trim().to_string());
                rem = &after_r[close + 1..];
            } else if let Some(r) = rem.strip_prefix("@ffi.packed") {
                is_packed = true;
                rem = r;
            } else if let Some(r) = rem.strip_prefix("@mem.thread_local") {
                is_thread_local = true;
                rem = r;
            } else {
                break;
            }
        }
        rem = rem.trim_start();
        let (exposed_fields, tail) = if let Some(r) = rem.strip_prefix("(opaque)") {
            (None, r.trim_start())
        } else if rem.starts_with('{') {
            let close = find_matching_delim(rem, 0, '{', '}')
                .ok_or_else(|| format!("malformed record fields in `{}`", body))?;
            let fields = parse_record_fields_block(&rem[1..close]);
            (Some(fields), rem[close + 1..].trim_start())
        } else {
            return Err(format!("expected `(opaque)` or `{{ ... }}` in `{}`", body));
        };
        let mut where_clauses = Vec::new();
        let mut wrem = tail;
        while let Some(wi) = find_top_level_kw(wrem, "where") {
            let after_w = wrem[wi + 5..].trim_start();
            let next_w = find_top_level_kw(after_w, "where");
            match next_w {
                Some(nw) => {
                    where_clauses.push(after_w[..nw].trim().to_string());
                    wrem = &after_w[nw..];
                }
                None => {
                    if !after_w.is_empty() {
                        where_clauses.push(after_w.trim().to_string());
                    }
                    break;
                }
            }
        }
        let details = ApiDetails::Record {
            type_params,
            is_linear,
            is_ghost,
            repr,
            is_packed,
            is_thread_local,
            exposed_fields,
            where_clauses,
        };
        return Ok(Some(build_entry(pkg, &name, details, tag)));
    }
    if let Some(after) = decl.strip_prefix("enum ") {
        let (name, type_params, mut rem) = parse_name_and_tparams(after);
        let mut repr = None;
        if let Some(after_r) = rem.strip_prefix("@ffi.repr(") {
            let synthetic = format!("({}", after_r);
            let close = find_matching_delim(&synthetic, 0, '(', ')')
                .ok_or_else(|| format!("malformed @ffi.repr in `{}`", body))?
                - 1;
            repr = Some(after_r[..close].trim().to_string());
            rem = after_r[close + 1..].trim_start();
        }
        let close = find_matching_delim(rem, 0, '{', '}')
            .ok_or_else(|| format!("malformed enum body in `{}`", body))?;
        let variants = split_top_level(&rem[1..close], ',')
            .into_iter()
            .map(|v| {
                if let Some(op) = v.find('(') {
                    let vname = v[..op].trim().to_string();
                    let cl = find_matching_delim(&v, op, '(', ')').unwrap_or(v.len() - 1);
                    let payload_tys = split_top_level(&v[op + 1..cl], ',');
                    ApiEnumVariant {
                        name: vname,
                        payload_tys,
                    }
                } else {
                    ApiEnumVariant {
                        name: v.trim().to_string(),
                        payload_tys: Vec::new(),
                    }
                }
            })
            .collect();
        let details = ApiDetails::Enum {
            type_params,
            repr,
            variants,
        };
        return Ok(Some(build_entry(pkg, &name, details, tag)));
    }
    if let Some(after) = decl.strip_prefix("trait ") {
        let (name, type_params, mut rem) = parse_name_and_tparams(after);
        let mut supertraits = Vec::new();
        if let Some(after_c) = rem.strip_prefix(':') {
            let brace = after_c
                .find('{')
                .ok_or_else(|| format!("missing `{{` in trait `{}`", body))?;
            supertraits = after_c[..brace]
                .split('+')
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty())
                .collect();
            rem = &after_c[brace..];
        }
        let close = find_matching_delim(rem, 0, '{', '}')
            .ok_or_else(|| format!("malformed trait body in `{}`", body))?;
        let mut assoc_types = Vec::new();
        let mut methods = Vec::new();
        for member in split_top_level(&rem[1..close], ';') {
            if let Some(at) = member.strip_prefix("type ") {
                assoc_types.push(at.trim().to_string());
            } else if let Some(fn_s) = member.strip_prefix("fn ") {
                let (mname, mtp, mrem) = parse_name_and_tparams(fn_s);
                let mc = find_matching_delim(mrem, 0, '(', ')')
                    .ok_or_else(|| format!("malformed trait method `{}`", member))?;
                let params = parse_param_list(&mrem[1..mc]);
                let (ret_ty, guarantees, requires, ensures, has_default) =
                    parse_callable_tail(&mrem[mc + 1..]);
                methods.push(ApiTraitMethod {
                    name: mname,
                    type_params: mtp,
                    params,
                    ret_ty,
                    guarantees,
                    requires,
                    ensures,
                    has_default,
                });
            }
        }
        let details = ApiDetails::Trait {
            type_params,
            supertraits,
            assoc_types,
            methods,
        };
        return Ok(Some(build_entry(pkg, &name, details, tag)));
    }
    if let Some(after) = decl.strip_prefix("impl ") {
        let (trait_name, target_ty) = after
            .split_once(" for ")
            .ok_or_else(|| format!("malformed impl entry `{}`", body))?;
        let details = ApiDetails::Impl {
            trait_name: trait_name.trim().to_string(),
            target_ty: target_ty.trim().to_string(),
        };
        return Ok(Some(build_entry(pkg, after.trim(), details, tag)));
    }
    if let Some(after) = decl.strip_prefix("attr ") {
        let op = after
            .find('(')
            .ok_or_else(|| format!("malformed attr entry `{}`", body))?;
        let cl = find_matching_delim(after, op, '(', ')')
            .ok_or_else(|| format!("malformed attr params `{}`", body))?;
        let name = after[..op].trim().to_string();
        let params = parse_param_list(&after[op + 1..cl]);
        return Ok(Some(build_entry(pkg, &name, ApiDetails::Attr { params }, tag)));
    }
    if let Some(after) = decl.strip_prefix("macro ") {
        let op = after
            .find('(')
            .ok_or_else(|| format!("malformed macro entry `{}`", body))?;
        let cl = find_matching_delim(after, op, '(', ')')
            .ok_or_else(|| format!("malformed macro params `{}`", body))?;
        let name = after[..op].trim().to_string();
        let params = split_top_level(&after[op + 1..cl], ',');
        return Ok(Some(build_entry(
            pkg,
            &name,
            ApiDetails::Macro { params },
            tag,
        )));
    }
    if let Some(after) = decl.strip_prefix("bitfield ") {
        let (name, rem) = after
            .split_once(':')
            .ok_or_else(|| format!("malformed bitfield `{}`", body))?;
        let brace = rem
            .find('{')
            .ok_or_else(|| format!("missing `{{` in bitfield `{}`", body))?;
        let backing_ty = rem[..brace].trim().to_string();
        let close = find_matching_delim(rem, brace, '{', '}')
            .ok_or_else(|| format!("malformed bitfield body `{}`", body))?;
        let fields = split_top_level(&rem[brace + 1..close], ',')
            .into_iter()
            .filter_map(|p| {
                let (fnm, bits) = p.split_once(':')?;
                Some((fnm.trim().to_string(), bits.trim().parse::<u32>().ok()?))
            })
            .collect();
        return Ok(Some(build_entry(
            pkg,
            name.trim(),
            ApiDetails::Bitfield { backing_ty, fields },
            tag,
        )));
    }
    if let Some(after) = decl.strip_prefix("union ") {
        let brace = after
            .find('{')
            .ok_or_else(|| format!("missing `{{` in union `{}`", body))?;
        let name = after[..brace].trim().to_string();
        let close = find_matching_delim(after, brace, '{', '}')
            .ok_or_else(|| format!("malformed union body `{}`", body))?;
        let fields = parse_record_fields_block(&after[brace + 1..close]);
        return Ok(Some(build_entry(
            pkg,
            &name,
            ApiDetails::Union { fields },
            tag,
        )));
    }

    Err(format!("unrecognized API spec line `{}`", body))
}

/// Parses an entire `api/*.txt` file into structured `ApiEntry` values.
pub fn parse_api_text(text: &str, source_label: &str) -> Result<Vec<ApiEntry>, String> {
    let mut out = Vec::new();
    for (idx, line) in text.lines().enumerate() {
        match parse_api_line(line) {
            Ok(Some(entry)) => out.push(entry),
            Ok(None) => {}
            Err(e) => {
                return Err(format!("{}:{}: {}", source_label, idx + 1, e));
            }
        }
    }
    Ok(out)
}

/// Loads an entire Go-style `api/` directory (`taut*.txt`, `next/*.txt`, `except.txt`).
pub fn load_api_dir(api_dir: &Path) -> Result<ApiBaseline, String> {
    if !api_dir.is_dir() {
        return Err(format!(
            "API directory `{}` does not exist",
            api_dir.display()
        ));
    }
    let mut versioned: Vec<(TautVersion, PathBuf)> = Vec::new();
    for ent in fs::read_dir(api_dir)
        .map_err(|e| format!("failed to read `{}`: {}", api_dir.display(), e))?
    {
        let ent = ent.map_err(|e| e.to_string())?;
        let p = ent.path();
        if !p.is_file() {
            continue;
        }
        let Some(fname) = p.file_name().and_then(|s| s.to_str()) else {
            continue;
        };
        if let Some(ver) = TautVersion::parse_api_filename(fname) {
            versioned.push((ver, p));
        }
    }
    versioned.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));

    let mut baseline = ApiBaseline::default();

    // 1. Load exceptions (`api/except.txt`)
    let except_path = api_dir.join("except.txt");
    if except_path.is_file() {
        let text = fs::read_to_string(&except_path)
            .map_err(|e| format!("failed to read `{}`: {}", except_path.display(), e))?;
        for entry in parse_api_text(&text, &except_path.display().to_string())? {
            baseline.exceptions.insert(entry.canonical_line.clone());
            baseline.exception_keys.insert(entry.key.clone());
        }
    }

    // 2. Load versioned `api/taut*.txt` files in ascending version order
    for (ver, p) in versioned {
        let text = fs::read_to_string(&p)
            .map_err(|e| format!("failed to read `{}`: {}", p.display(), e))?;
        let entries = parse_api_text(&text, &p.display().to_string())?;
        for e in &entries {
            index_entry_version(&mut baseline.version_index, e, ver);
            if !baseline.exceptions.contains(&e.canonical_line)
                && !baseline.exception_keys.contains(&e.key)
            {
                baseline.effective.insert(e.key.clone(), e.clone());
            }
        }
        baseline.versioned_files.push((ver, p, entries));
    }

    // 3. Load staged `api/next/*.txt` files
    let next_dir = api_dir.join("next");
    if next_dir.is_dir() {
        let mut next_paths = Vec::new();
        for ent in fs::read_dir(&next_dir)
            .map_err(|e| format!("failed to read `{}`: {}", next_dir.display(), e))?
        {
            let ent = ent.map_err(|e| e.to_string())?;
            let p = ent.path();
            if p.is_file() && p.extension().and_then(|s| s.to_str()) == Some("txt") {
                next_paths.push(p);
            }
        }
        next_paths.sort();
        for p in next_paths {
            let text = fs::read_to_string(&p)
                .map_err(|e| format!("failed to read `{}`: {}", p.display(), e))?;
            let entries = parse_api_text(&text, &p.display().to_string())?;
            for e in &entries {
                if !baseline.exceptions.contains(&e.canonical_line)
                    && !baseline.exception_keys.contains(&e.key)
                {
                    baseline.effective.insert(e.key.clone(), e.clone());
                }
            }
            baseline.next_files.push((p, entries));
        }
    }

    Ok(baseline)
}

fn index_entry_version(idx: &mut StdApiVersionIndex, e: &ApiEntry, ver: TautVersion) {
    match &e.details {
        ApiDetails::Callable {
            receiver: Some(recv),
            ..
        } => {
            let base = base_type_name(recv);
            idx.record(&e.pkg, &format!("{}.{}", base, e.name), ver);
        }
        ApiDetails::Impl { .. } => {}
        _ => {
            idx.record(&e.pkg, &e.name, ver);
        }
    }
}
