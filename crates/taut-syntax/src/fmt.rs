//! Canonical source code formatter for Taut (shared between `taut fmt` CLI,
//! `taut lsp` `textDocument/formatting`, and the pure-WASM browser playground).

/// Normalizes redundant horizontal whitespace in `import` / `pub import` /
/// `attr` / `pub attr` header lines and removes stray spaces between `@domain.name`
/// and `(` on attribute lines, leaving string literals and `//` comments untouched.
fn normalize_header_line(trimmed: &str) -> String {
    let is_import = trimmed.starts_with("import ")
        || trimmed.starts_with("import\t")
        || trimmed.starts_with("pub import ")
        || trimmed.starts_with("pub import\t")
        || trimmed.starts_with("pub  ");
    let is_attr_decl = trimmed.starts_with("pub attr ")
        || trimmed.starts_with("pub attr\t")
        || trimmed.starts_with("attr ")
        || trimmed.starts_with("attr\t");
    let is_attr_use = trimmed.starts_with('@');

    if !(is_import || is_attr_decl || is_attr_use) {
        return trimmed.to_string();
    }

    // Split off trailing `//` comment outside string literals so comments stay verbatim.
    let (code_part, comment_part) = split_line_comment(trimmed);

    if is_attr_use {
        // Normalize `@domain.name  (...)` -> `@domain.name(...)` while preserving interior spacing.
        let bytes = code_part.as_bytes();
        let mut i = 1usize;
        while i < bytes.len()
            && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'.')
        {
            i += 1;
        }
        let mut j = i;
        while j < bytes.len() && (bytes[j] == b' ' || bytes[j] == b'\t') {
            j += 1;
        }
        let mut out = if j > i && j < bytes.len() && bytes[j] == b'(' {
            let mut s = String::with_capacity(code_part.len());
            s.push_str(&code_part[..i]);
            s.push_str(&code_part[j..]);
            s
        } else {
            code_part.trim_end().to_string()
        };
        if let Some(c) = comment_part {
            out.push(' ');
            out.push_str(c);
        }
        return out;
    }

    // Check specifically for `pub import` / `import` / `pub attr` / `attr` after collapsing whitespace.
    let collapsed = collapse_spaces_outside_strings(code_part.trim_end());
    let looks_like_decl = collapsed.starts_with("import ")
        || collapsed.starts_with("pub import ")
        || collapsed.starts_with("attr ")
        || collapsed.starts_with("pub attr ");
    if !looks_like_decl {
        return trimmed.to_string();
    }
    let mut out = if collapsed.starts_with("pub attr ") || collapsed.starts_with("attr ") {
        // Normalize `pub attr name (args)` -> `pub attr name(args)`.
        collapsed.replace(" (", "(")
    } else {
        // Normalize `import a.b.{ X , Y  as  Z }` spacing cleanly.
        collapsed
            .replace(" ,", ",")
            .replace("{ ", "{")
            .replace(" }", "}")
    };
    if let Some(c) = comment_part {
        out.push(' ');
        out.push_str(c);
    }
    out
}

/// Scans an inline `@attr` or `@domain.attr(...)` at the start of `s`, returning `(attr_slice, rest)`.
fn take_leading_inline_attr(s: &str) -> Option<(&str, &str)> {
    let bytes = s.as_bytes();
    if bytes.first().copied() != Some(b'@') {
        return None;
    }
    let mut i = 1usize;
    while i < bytes.len()
        && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'.')
    {
        i += 1;
    }
    if i == 1 {
        return None;
    }
    if i < bytes.len() && bytes[i] == b'(' {
        let mut depth = 0usize;
        let mut in_str = false;
        while i < bytes.len() {
            let b = bytes[i];
            if in_str {
                if b == b'\\' && i + 1 < bytes.len() {
                    i += 2;
                    continue;
                }
                if b == b'"' {
                    in_str = false;
                }
            } else if b == b'"' {
                in_str = true;
            } else if b == b'(' {
                depth += 1;
            } else if b == b')' {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    i += 1;
                    break;
                }
            }
            i += 1;
        }
        if depth != 0 {
            return None;
        }
    }
    // Must be followed by whitespace (another modifier or decl keyword on the same line).
    if i >= bytes.len() || !matches!(bytes[i], b' ' | b'\t') {
        return None;
    }
    Some((&s[..i], s[i..].trim_start()))
}

fn take_leading_word(s: &str) -> Option<(&str, &str)> {
    let bytes = s.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
        i += 1;
    }
    if i == 0 {
        return None;
    }
    let word = &s[..i];
    if word == "pub" && s[i..].starts_with("(pkg)") {
        let end = i + 5;
        if end < bytes.len() && matches!(bytes[end], b' ' | b'\t') {
            return Some((&s[..end], s[end..].trim_start()));
        }
        return None;
    }
    if i < bytes.len() && matches!(bytes[i], b' ' | b'\t') {
        return Some((word, s[i..].trim_start()));
    }
    None
}

/// Returns `true` when `s` starts with a contextual `alias <Ident>[...] = ...` declaration header
/// (requires an identifier followed by `=` or `[` so assignments like `alias = 1` are never matched).
fn is_alias_decl_head(s: &str) -> bool {
    let Some(rest) = s
        .strip_prefix("alias ")
        .or_else(|| s.strip_prefix("alias\t"))
    else {
        return false;
    };
    let rest = rest.trim_start();
    let bytes = rest.as_bytes();
    if bytes.is_empty() || !(bytes[0].is_ascii_alphabetic() || bytes[0] == b'_') {
        return false;
    }
    let mut i = 1usize;
    while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
        i += 1;
    }
    let after = rest[i..].trim_start();
    after.starts_with('=') || after.starts_with('[')
}

fn is_decl_head(s: &str, has_extern: bool) -> bool {
    s.starts_with("fn ")
        || s.starts_with("fn[")
        || s.starts_with("fn(")
        || s.starts_with("record ")
        || s.starts_with("enum ")
        || s.starts_with("union ")
        || s.starts_with("trait ")
        || s.starts_with("impl ")
        || s.starts_with("impl[")
        || s.starts_with("type ")
        || is_alias_decl_head(s)
        || s.starts_with("const ")
        || s.starts_with("var ")
        || s.starts_with("static ")
        || s.starts_with("macro ")
        || s.starts_with("attr ")
        || s.starts_with("import ")
        || (has_extern && s.starts_with('{'))
}

fn is_hoistable_item_decl_head(s: &str) -> bool {
    s.starts_with("fn ")
        || s.starts_with("fn[")
        || s.starts_with("record ")
        || s.starts_with("enum ")
        || s.starts_with("union ")
        || s.starts_with("trait ")
        || s.starts_with("impl ")
        || s.starts_with("impl[")
        || s.starts_with("type ")
        || is_alias_decl_head(s)
}

/// Hoists leading inline `@attr` annotations onto their own lines above
/// `record`, `enum`, `union`, `type`, `fn`, `trait`, and `impl` declarations
/// (e.g. `@linear pub record Foo {` -> `@linear\npub record Foo {`).
fn hoist_leading_item_attrs(trimmed: &str) -> Vec<String> {
    let (code_part, comment_part) = split_line_comment(trimmed);
    let code = code_part.trim();
    if !code.starts_with('@') {
        return vec![trimmed.to_string()];
    }
    let mut cur = code;
    let mut attrs: Vec<&str> = Vec::new();
    while let Some((attr_tok, rest)) = take_leading_inline_attr(cur) {
        attrs.push(attr_tok);
        cur = rest;
    }
    if attrs.is_empty() {
        return vec![trimmed.to_string()];
    }
    let decl_start = cur;
    let mut check = cur;
    while let Some((word, rest)) = take_leading_word(check) {
        match word {
            "pub" | "pub(pkg)" | "ghost" | "proof" | "pure" | "async" | "comptime" | "unsafe" => {
                check = rest;
            }
            "extern" => {
                if let Some(after_q) = rest.strip_prefix('"') {
                    if let Some(end_q) = after_q.find('"') {
                        let after_abi = &rest[end_q + 2..];
                        if after_abi.is_empty()
                            || after_abi.starts_with(' ')
                            || after_abi.starts_with('\t')
                        {
                            check = after_abi.trim_start();
                            continue;
                        }
                    }
                    break;
                } else {
                    check = rest;
                }
            }
            _ => break,
        }
    }
    if !is_hoistable_item_decl_head(check) {
        return vec![trimmed.to_string()];
    }
    let mut out = Vec::with_capacity(attrs.len() + 1);
    for attr in attrs {
        out.push(normalize_header_line(attr));
    }
    let mut decl_line = decl_start.to_string();
    if let Some(c) = comment_part {
        decl_line.push(' ');
        decl_line.push_str(c);
    }
    out.push(decl_line);
    out
}

/// Enforces `D-67` canonical declaration modifier order on single-line declaration headers:
/// `@attrs... -> pub / pub(pkg) -> [extern "C"] -> [ghost | proof] -> [pure | async | comptime | unsafe] -> decl`.
fn normalize_decl_modifier_order(trimmed: &str) -> String {
    let (code_part, comment_part) = split_line_comment(trimmed);
    let code = code_part.trim();
    if code.is_empty()
        || code.starts_with("//")
        || code.starts_with("/*")
        || code.starts_with("\"\"\"")
    {
        return trimmed.to_string();
    }

    let mut cur = code;
    let mut attrs: Vec<&str> = Vec::new();
    let mut vis: Option<&str> = None;
    let mut extern_mod: Option<String> = None;
    let mut tier: Option<&str> = None;
    let mut has_pure = false;
    let mut has_async = false;
    let mut has_comptime = false;
    let mut has_unsafe = false;
    let mut mod_count = 0usize;

    loop {
        if let Some((attr_tok, rest)) = take_leading_inline_attr(cur) {
            attrs.push(attr_tok);
            cur = rest;
            mod_count += 1;
            continue;
        }
        let Some((word, rest)) = take_leading_word(cur) else {
            break;
        };
        match word {
            "pub" | "pub(pkg)" if vis.is_none() => {
                vis = Some(word);
                cur = rest;
                mod_count += 1;
            }
            "extern" if extern_mod.is_none() => {
                // Capture optional ABI string literal (`extern "C"`).
                if let Some(after_q) = rest.strip_prefix('"') {
                    if let Some(end_q) = after_q.find('"') {
                        let abi_lit = &rest[..end_q + 2];
                        let after_abi = &rest[end_q + 2..];
                        if after_abi.is_empty() || after_abi.starts_with(' ') || after_abi.starts_with('\t') {
                            extern_mod = Some(format!("extern {}", abi_lit));
                            cur = after_abi.trim_start();
                            mod_count += 1;
                            continue;
                        }
                    }
                    break;
                } else {
                    extern_mod = Some("extern".to_string());
                    cur = rest;
                    mod_count += 1;
                }
            }
            "ghost" | "proof" if tier.is_none() => {
                tier = Some(word);
                cur = rest;
                mod_count += 1;
            }
            "pure" if !has_pure => {
                has_pure = true;
                cur = rest;
                mod_count += 1;
            }
            "async" if !has_async => {
                has_async = true;
                cur = rest;
                mod_count += 1;
            }
            "comptime" if !has_comptime => {
                has_comptime = true;
                cur = rest;
                mod_count += 1;
            }
            "unsafe" if !has_unsafe => {
                has_unsafe = true;
                cur = rest;
                mod_count += 1;
            }
            _ => break,
        }
    }

    if mod_count < 2 || !is_decl_head(cur, extern_mod.is_some()) {
        return trimmed.to_string();
    }

    let mut parts: Vec<&str> = Vec::with_capacity(mod_count + 1);
    parts.extend(attrs);
    if let Some(v) = vis {
        parts.push(v);
    }
    let extern_ref = extern_mod.as_deref();
    if let Some(ex) = extern_ref {
        parts.push(ex);
    }
    if let Some(t) = tier {
        parts.push(t);
    }
    if has_pure {
        parts.push("pure");
    }
    if has_async {
        parts.push("async");
    }
    if has_comptime {
        parts.push("comptime");
    }
    if has_unsafe {
        parts.push("unsafe");
    }
    parts.push(cur);

    let mut out = parts.join(" ");
    if let Some(c) = comment_part {
        out.push(' ');
        out.push_str(c);
    }
    out
}

/// If `bytes[idx..]` starts a Taut byte literal (`b'a'`, `b'\''`, `b'"'`, `b'{'`, `b'\xFF'`),
/// returns the index immediately after its closing `'`.
fn skip_byte_lit(bytes: &[u8], idx: usize) -> Option<usize> {
    if idx + 2 >= bytes.len() || bytes[idx] != b'b' || bytes[idx + 1] != b'\'' {
        return None;
    }
    let mut j = idx + 2;
    if j < bytes.len() && bytes[j] == b'\\' {
        j += 1;
        if j >= bytes.len() {
            return None;
        }
        if bytes[j] == b'x' {
            j += 3;
        } else {
            j += 1;
        }
    } else {
        j += 1;
    }
    if j < bytes.len() && bytes[j] == b'\'' {
        Some(j + 1)
    } else {
        None
    }
}

fn split_line_comment(line: &str) -> (&str, Option<&str>) {
    let bytes = line.as_bytes();
    let mut idx = 0usize;
    let mut in_str = false;
    while idx < bytes.len() {
        let b = bytes[idx];
        if in_str {
            if b == b'\\' && idx + 1 < bytes.len() {
                idx += 2;
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
        } else if let Some(next_idx) = skip_byte_lit(bytes, idx) {
            idx = next_idx;
            continue;
        } else if b == b'"' {
            in_str = true;
        } else if b == b'/' && idx + 1 < bytes.len() && bytes[idx + 1] == b'/' {
            return (line[..idx].trim_end(), Some(&line[idx..]));
        }
        idx += 1;
    }
    (line, None)
}

fn collapse_spaces_outside_strings(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let bytes = s.as_bytes();
    let mut i = 0usize;
    let mut in_str = false;
    let mut prev_space = false;
    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            out.push(b as char);
            if b == b'\\' && i + 1 < bytes.len() {
                i += 1;
                out.push(bytes[i] as char);
            } else if b == b'"' {
                in_str = false;
            }
            prev_space = false;
            i += 1;
            continue;
        }
        if b == b'"' {
            in_str = true;
            prev_space = false;
            out.push('"');
            i += 1;
            continue;
        }
        if b == b' ' || b == b'\t' {
            if !prev_space {
                out.push(' ');
                prev_space = true;
            }
            i += 1;
            continue;
        }
        prev_space = false;
        let ch = s[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

/// Returns `true` if `trimmed` begins a declaration or loop header that may be followed
/// by `where` / `requires` / `ensures` / `decreases` / `modifies` / `invariant` clauses
/// before its opening `{`.
fn starts_clause_bearing_header(trimmed: &str) -> bool {
    let mut s = trimmed;
    loop {
        if let Some((_, rest)) = take_leading_inline_attr(s) {
            s = rest;
        } else if let Some(rest) = s.strip_prefix("pub(pkg) ") {
            s = rest.trim_start();
        } else if let Some(rest) = s.strip_prefix("pub ") {
            s = rest.trim_start();
        } else if let Some(rest) = s.strip_prefix("pure ") {
            s = rest.trim_start();
        } else if let Some(rest) = s.strip_prefix("async ") {
            s = rest.trim_start();
        } else if let Some(rest) = s.strip_prefix("comptime ") {
            s = rest.trim_start();
        } else if let Some(rest) = s.strip_prefix("unsafe ") {
            s = rest.trim_start();
        } else if let Some(rest) = s.strip_prefix("ghost ") {
            s = rest.trim_start();
        } else if let Some(rest) = s.strip_prefix("proof ") {
            s = rest.trim_start();
        } else if let Some(rest) = s.strip_prefix("extern ") {
            s = rest.trim_start();
            if let Some(after_q) = s.strip_prefix('"') {
                if let Some(end_q) = after_q.find('"') {
                    s = after_q[end_q + 1..].trim_start();
                }
            }
        } else {
            break;
        }
    }
    s.starts_with("fn ")
        || s.starts_with("fn[")
        || s.starts_with("impl ")
        || s.starts_with("impl[")
        || s.starts_with("trait ")
        || s.starts_with("record ")
        || s.starts_with("enum ")
        || s.starts_with("while ")
        || s.starts_with("for ")
        || s.starts_with("type ")
        || is_alias_decl_head(s)
}

fn is_header_clause_line(trimmed: &str) -> bool {
    trimmed.starts_with("where ")
        || trimmed == "where"
        || trimmed.starts_with("requires ")
        || trimmed.starts_with("ensures ")
        || trimmed.starts_with("decreases ")
        || trimmed.starts_with("modifies ")
        || trimmed.starts_with("invariant ")
}

/// Normalizes redundant spaces right before `{` (e.g. `UInt32  {` -> `UInt32 {`) outside strings
/// and comments, while preserving intentional column alignment elsewhere on the line.
fn normalize_space_before_lbrace(line: &str) -> String {
    let (code_part, comment_part) = split_line_comment(line);
    let trimmed_code = code_part.trim_end();
    if let Some(prefix) = trimmed_code.strip_suffix('{') {
        let p_trim = prefix.trim_end();
        if !p_trim.is_empty() && prefix.len() - p_trim.len() > 1 {
            let mut out = format!("{} {{", p_trim);
            if let Some(c) = comment_part {
                out.push(' ');
                out.push_str(c);
            }
            return out;
        }
    }
    line.to_string()
}

/// Expands a complex single-line `{ stmt1; stmt2; ... }` block ending the line into multiple
/// lines, while deliberately preserving simple single-expression single-line `if cond { a } else { b }`
/// and single-expression short functions (`fn f(x Int) Int { x + 1 }`).
fn maybe_expand_semicolon_block(line: &str) -> Vec<String> {
    maybe_expand_semicolon_block_depth(line, 0)
}

fn maybe_expand_semicolon_block_depth(line: &str, depth: usize) -> Vec<String> {
    if depth >= 8 {
        return vec![line.to_string()];
    }
    let (code_part, comment_part) = split_line_comment(line);
    let code = code_part.trim();
    if !code.ends_with('}') || !code.contains(';') {
        return vec![line.to_string()];
    }
    let bytes = code.as_bytes();
    let mut in_str = false;
    let mut paren: usize = 0;
    let mut brack: usize = 0;
    let mut brace: usize = 0;
    let mut open_idx: Option<usize> = None;
    let mut close_idx: Option<usize> = None;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            if b == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if let Some(next_i) = skip_byte_lit(bytes, i) {
            i = next_i;
            continue;
        }
        if b == b'"' {
            in_str = true;
            i += 1;
            continue;
        }
        match b {
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'[' => brack += 1,
            b']' => brack = brack.saturating_sub(1),
            b'{' => {
                if paren == 0 && brack == 0 && brace == 0 && open_idx.is_none() {
                    open_idx = Some(i);
                }
                brace += 1;
            }
            b'}' => {
                brace = brace.saturating_sub(1);
                if paren == 0 && brack == 0 && brace == 0 && open_idx.is_some() && close_idx.is_none() {
                    close_idx = Some(i);
                }
            }
            _ => {}
        }
        i += 1;
    }

    // Only expand when the first top-level `{` matches the final `}` of the line
    // (avoiding mid-line blocks like `if a { x; y } else { z }` where expanding only half would break `else`).
    let (Some(oi), Some(ci)) = (open_idx, close_idx) else {
        return vec![line.to_string()];
    };
    if ci + 1 != bytes.len() {
        return vec![line.to_string()];
    }
    let prefix = code[..oi].trim_end();
    if prefix.is_empty() {
        return vec![line.to_string()];
    }
    let inner = &code[oi + 1..ci];
    // Split `inner` on top-level `;` (outside strings, byte literals, and nested delimiters).
    let ib = inner.as_bytes();
    let mut parts: Vec<String> = Vec::new();
    let mut seg_start = 0usize;
    let mut p = 0usize;
    let mut br = 0usize;
    let mut bc = 0usize;
    let mut s_in = false;
    let mut k = 0usize;
    while k < ib.len() {
        let b = ib[k];
        if s_in {
            if b == b'\\' && k + 1 < ib.len() {
                k += 2;
                continue;
            }
            if b == b'"' {
                s_in = false;
            }
            k += 1;
            continue;
        }
        if let Some(nk) = skip_byte_lit(ib, k) {
            k = nk;
            continue;
        }
        if b == b'"' {
            s_in = true;
            k += 1;
            continue;
        }
        match b {
            b'(' => p += 1,
            b')' => p = p.saturating_sub(1),
            b'[' => br += 1,
            b']' => br = br.saturating_sub(1),
            b'{' => bc += 1,
            b'}' => bc = bc.saturating_sub(1),
            b';' if p == 0 && br == 0 && bc == 0 => {
                let seg = inner[seg_start..k].trim();
                if !seg.is_empty() {
                    parts.push(seg.to_string());
                }
                seg_start = k + 1;
            }
            _ => {}
        }
        k += 1;
    }
    let tail = inner[seg_start..].trim();
    if !tail.is_empty() {
        parts.push(tail.to_string());
    }
    // Need at least 2 statements (or an explicit `;` separating statements) to justify expansion.
    if parts.len() < 2 {
        return vec![line.to_string()];
    }

    let mut expanded = Vec::with_capacity(parts.len() + 2);
    let mut head = format!("{} {{", prefix);
    if let Some(c) = comment_part {
        head.push(' ');
        head.push_str(c);
    }
    expanded.push(head);
    for p in parts {
        expanded.extend(maybe_expand_semicolon_block_depth(&p, depth + 1));
    }
    expanded.push("}".to_string());
    expanded
}

const MAX_LINE_WIDTH: usize = 120;

fn is_leading_binop_line(trimmed: &str) -> bool {
    trimmed.starts_with("&& ")
        || trimmed.starts_with("|| ")
        || trimmed.starts_with("| ")
        || trimmed.starts_with("++ ")
        || trimmed.starts_with("?? ")
}

/// Returns `true` if `prefix` starts a control-flow or function header whose
/// single-line `{ expr }` body can safely be expanded to 3 lines when over `MAX_LINE_WIDTH`.
fn is_expandable_long_block_prefix(prefix: &str) -> bool {
    let mut s = prefix.trim();
    loop {
        if let Some(rest) = s.strip_prefix("pub(pkg) ") {
            s = rest.trim_start();
        } else if let Some(rest) = s.strip_prefix("pub ") {
            s = rest.trim_start();
        } else if let Some(rest) = s.strip_prefix("pure ") {
            s = rest.trim_start();
        } else if let Some(rest) = s.strip_prefix("async ") {
            s = rest.trim_start();
        } else if let Some(rest) = s.strip_prefix("comptime ") {
            s = rest.trim_start();
        } else if let Some(rest) = s.strip_prefix("unsafe ") {
            s = rest.trim_start();
        } else {
            break;
        }
    }
    s.starts_with("fn ")
        || s.starts_with("fn[")
        || s.starts_with("if ")
        || s.starts_with("} else if ")
        || s.starts_with("else if ")
        || s.starts_with("while ")
        || s.starts_with("for ")
}

/// Expands a single-expression `{ expr }` block on a line exceeding `MAX_LINE_WIDTH`
/// (e.g. a 150-char single-line helper `pub fn f(...) Int { long_call(...) }`),
/// while keeping short single-line `if cond { a } else { b }` compact.
fn maybe_expand_long_single_line_block(line: &str, indent_cols: usize) -> Vec<String> {
    if indent_cols + line.len() <= MAX_LINE_WIDTH {
        return vec![line.to_string()];
    }
    let (code_part, comment_part) = split_line_comment(line);
    let code = code_part.trim();
    if !code.ends_with('}') {
        return vec![line.to_string()];
    }
    let bytes = code.as_bytes();
    let mut in_str = false;
    let mut paren: usize = 0;
    let mut brack: usize = 0;
    let mut brace: usize = 0;
    let mut open_idx: Option<usize> = None;
    let mut close_idx: Option<usize> = None;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            if b == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if let Some(next_i) = skip_byte_lit(bytes, i) {
            i = next_i;
            continue;
        }
        if b == b'"' {
            in_str = true;
            i += 1;
            continue;
        }
        match b {
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'[' => brack += 1,
            b']' => brack = brack.saturating_sub(1),
            b'{' => {
                if paren == 0 && brack == 0 && brace == 0 && open_idx.is_none() {
                    open_idx = Some(i);
                }
                brace += 1;
            }
            b'}' => {
                brace = brace.saturating_sub(1);
                if paren == 0 && brack == 0 && brace == 0 && open_idx.is_some() && close_idx.is_none() {
                    close_idx = Some(i);
                }
            }
            _ => {}
        }
        i += 1;
    }
    let (Some(oi), Some(ci)) = (open_idx, close_idx) else {
        return vec![line.to_string()];
    };
    if ci + 1 != bytes.len() {
        return vec![line.to_string()];
    }
    let prefix = code[..oi].trim_end();
    let inner = code[oi + 1..ci].trim();
    if prefix.is_empty() || inner.is_empty() || !is_expandable_long_block_prefix(prefix) {
        return vec![line.to_string()];
    }
    let mut head = format!("{} {{", prefix);
    if let Some(c) = comment_part {
        head.push(' ');
        head.push_str(c);
    }
    vec![head, inner.to_string(), "}".to_string()]
}

/// Wraps a long line (`> MAX_LINE_WIDTH`) at top-level ` && ` / ` || ` boundaries
/// (outside strings, byte literals, and nested `()`/`[]`/`{}`), placing the boolean
/// operator at the start of each continuation line (supported natively by Taut's parser).
fn maybe_wrap_long_bool_chain(line: &str, indent_cols: usize) -> Vec<String> {
    if indent_cols + line.len() <= MAX_LINE_WIDTH {
        return vec![line.to_string()];
    }
    let (code_part, comment_part) = split_line_comment(line);
    if comment_part.is_some() {
        return vec![line.to_string()];
    }
    let code = code_part.trim();
    if code.starts_with("//") || code.starts_with("/*") || code.starts_with("\"\"\"") {
        return vec![line.to_string()];
    }
    let bytes = code.as_bytes();
    let mut in_str = false;
    let mut paren: usize = 0;
    let mut brack: usize = 0;
    let mut brace: usize = 0;
    // Collect `(split_pos, op_str)` for top-level ` && ` / ` || ` operators.
    let mut splits: Vec<(usize, &'static str)> = Vec::new();
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            if b == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if let Some(next_i) = skip_byte_lit(bytes, i) {
            i = next_i;
            continue;
        }
        if b == b'"' {
            in_str = true;
            i += 1;
            continue;
        }
        match b {
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'[' => brack += 1,
            b']' => brack = brack.saturating_sub(1),
            b'{' => brace += 1,
            b'}' => brace = brace.saturating_sub(1),
            b'&' if paren == 0
                && brack == 0
                && brace == 0
                && i > 0
                && i + 2 < bytes.len()
                && bytes[i - 1] == b' '
                && bytes[i + 1] == b'&'
                && bytes[i + 2] == b' ' =>
            {
                splits.push((i, "&&"));
                i += 2;
                continue;
            }
            b'|' if paren == 0
                && brack == 0
                && brace == 0
                && i > 0
                && i + 2 < bytes.len()
                && bytes[i - 1] == b' '
                && bytes[i + 1] == b'|'
                && bytes[i + 2] == b' ' =>
            {
                splits.push((i, "||"));
                i += 2;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    if splits.is_empty() {
        return vec![line.to_string()];
    }
    // Build segments: first segment has no leading op; subsequent segments have `(op, rhs)`.
    let first = code[..splits[0].0].trim_end();
    if first.is_empty() {
        return vec![line.to_string()];
    }
    let mut parts: Vec<(&'static str, &str)> = Vec::with_capacity(splits.len());
    for (idx, &(pos, op)) in splits.iter().enumerate() {
        let start = pos + op.len();
        let end = if idx + 1 < splits.len() {
            splits[idx + 1].0
        } else {
            code.len()
        };
        parts.push((op, code[start..end].trim()));
    }
    // Greedily pack onto lines up to MAX_LINE_WIDTH so formatting is strictly idempotent.
    let cont_indent_cols = if is_leading_binop_line(first) {
        indent_cols
    } else {
        indent_cols + 4
    };
    let mut result: Vec<String> = Vec::new();
    let mut cur = first.to_string();
    let mut cur_cols = indent_cols;
    for (op, rhs) in parts {
        let cand_len = cur_cols + cur.len() + 1 + op.len() + 1 + rhs.len();
        if cand_len <= MAX_LINE_WIDTH {
            cur.push(' ');
            cur.push_str(op);
            cur.push(' ');
            cur.push_str(rhs);
        } else {
            result.push(cur);
            cur = format!("{} {}", op, rhs);
            cur_cols = cont_indent_cols;
        }
    }
    result.push(cur);
    if result.len() <= 1 {
        return vec![line.to_string()];
    }
    result
}

/// Wraps a long multi-pattern `match` arm (`A | B | C | D => ...` > `MAX_LINE_WIDTH`)
/// at top-level ` | ` separators before ` => `, placing `| ` at the start of continuation lines.
fn maybe_wrap_long_match_arm(line: &str, indent_cols: usize) -> Vec<String> {
    if indent_cols + line.len() <= MAX_LINE_WIDTH {
        return vec![line.to_string()];
    }
    let (code_part, comment_part) = split_line_comment(line);
    if comment_part.is_some() {
        return vec![line.to_string()];
    }
    let code = code_part.trim();
    if code.starts_with("//") || code.starts_with("/*") {
        return vec![line.to_string()];
    }
    let bytes = code.as_bytes();
    let mut in_str = false;
    let mut paren = 0usize;
    let mut brack = 0usize;
    let mut brace = 0usize;
    let mut arrow_pos: Option<usize> = None;
    let mut pipe_positions: Vec<usize> = Vec::new();
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            if b == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if let Some(ni) = skip_byte_lit(bytes, i) {
            i = ni;
            continue;
        }
        if b == b'"' {
            in_str = true;
            i += 1;
            continue;
        }
        match b {
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'[' => brack += 1,
            b']' => brack = brack.saturating_sub(1),
            b'{' => brace += 1,
            b'}' => brace = brace.saturating_sub(1),
            b'=' if paren == 0
                && brack == 0
                && brace == 0
                && i + 1 < bytes.len()
                && bytes[i + 1] == b'>' =>
            {
                arrow_pos = Some(i);
                break;
            }
            b'|' if paren == 0
                && brack == 0
                && brace == 0
                && i > 0
                && i + 1 < bytes.len()
                && bytes[i - 1] == b' '
                && bytes[i + 1] == b' ' =>
            {
                pipe_positions.push(i);
            }
            _ => {}
        }
        i += 1;
    }
    let Some(ap) = arrow_pos else {
        return vec![line.to_string()];
    };
    if pipe_positions.is_empty() {
        return vec![line.to_string()];
    }
    let pat_part = code[..ap].trim_end();
    let rhs_part = code[ap..].trim();
    let first = pat_part[..pipe_positions[0]].trim_end();
    if first.is_empty() {
        return vec![line.to_string()];
    }
    let mut segs: Vec<&str> = Vec::with_capacity(pipe_positions.len());
    for (idx, &pos) in pipe_positions.iter().enumerate() {
        let start = pos + 1;
        let end = if idx + 1 < pipe_positions.len() {
            pipe_positions[idx + 1]
        } else {
            pat_part.len()
        };
        segs.push(pat_part[start..end].trim());
    }
    let cont_cols = if first.starts_with("| ") {
        indent_cols
    } else {
        indent_cols + 4
    };
    let mut out: Vec<String> = Vec::new();
    let mut cur = first.to_string();
    let mut cur_cols = indent_cols;
    for seg in segs {
        let cand = cur_cols + cur.len() + 3 + seg.len();
        if cand <= MAX_LINE_WIDTH {
            cur.push_str(" | ");
            cur.push_str(seg);
        } else {
            out.push(cur);
            cur = format!("| {}", seg);
            cur_cols = cont_cols;
        }
    }
    if cur_cols + cur.len() + 1 + rhs_part.len() <= MAX_LINE_WIDTH {
        cur.push(' ');
        cur.push_str(rhs_part);
        out.push(cur);
    } else {
        // Attach `=> ...` to last continuation line (keep match arm syntax unambiguous)
        cur.push(' ');
        cur.push_str(rhs_part);
        out.push(cur);
    }
    if out.len() <= 1 {
        return vec![line.to_string()];
    }
    out
}

/// Wraps a long parenthesized bitwise-OR chain (`(a | b | c | d)`) > `MAX_LINE_WIDTH`
/// at ` | ` separators inside depth-1 parentheses (valid in Taut's parser with `paren_depth > 0`).
fn maybe_wrap_long_paren_bitor(line: &str, indent_cols: usize) -> Vec<String> {
    if indent_cols + line.len() <= MAX_LINE_WIDTH {
        return vec![line.to_string()];
    }
    let (code_part, comment_part) = split_line_comment(line);
    if comment_part.is_some() {
        return vec![line.to_string()];
    }
    let code = code_part.trim();
    if code.starts_with("//") || code.starts_with("/*") || code.contains("=>") {
        return vec![line.to_string()];
    }
    let bytes = code.as_bytes();
    let mut in_str = false;
    let mut paren = 0usize;
    let mut brack = 0usize;
    let mut brace = 0usize;
    let mut splits: Vec<usize> = Vec::new();
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            if b == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if let Some(ni) = skip_byte_lit(bytes, i) {
            i = ni;
            continue;
        }
        if b == b'"' {
            in_str = true;
            i += 1;
            continue;
        }
        match b {
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'[' => brack += 1,
            b']' => brack = brack.saturating_sub(1),
            b'{' => brace += 1,
            b'}' => brace = brace.saturating_sub(1),
            b'|' if paren == 1
                && brack == 0
                && brace == 0
                && i > 0
                && i + 1 < bytes.len()
                && bytes[i - 1] == b' '
                && bytes[i + 1] == b' ' =>
            {
                splits.push(i);
            }
            _ => {}
        }
        i += 1;
    }
    if splits.len() < 2 {
        return vec![line.to_string()];
    }
    let first = code[..splits[0]].trim_end();
    if first.is_empty() {
        return vec![line.to_string()];
    }
    let mut segs: Vec<&str> = Vec::with_capacity(splits.len());
    for (idx, &pos) in splits.iter().enumerate() {
        let start = pos + 1;
        let end = if idx + 1 < splits.len() {
            splits[idx + 1]
        } else {
            code.len()
        };
        segs.push(code[start..end].trim());
    }
    let cont_cols = indent_cols + 4;
    let mut out: Vec<String> = Vec::new();
    let mut cur = first.to_string();
    let mut cur_cols = indent_cols;
    for (idx, seg) in segs.iter().enumerate() {
        // DEF-93: Keep trailing `|` at the end of the previous line (never leading `|` on
        // continuation lines inside call parens) and reserve 2 columns for trailing ` |` when
        // more segments follow so formatting is strictly idempotent and always re-parses.
        let trail_reserve = if idx + 1 < segs.len() { 2 } else { 0 };
        let cand = cur_cols + cur.len() + 3 + seg.len() + trail_reserve;
        if cand <= MAX_LINE_WIDTH {
            cur.push_str(" | ");
            cur.push_str(seg);
        } else {
            cur.push_str(" |");
            out.push(cur);
            cur = (*seg).to_string();
            cur_cols = cont_cols;
        }
    }
    out.push(cur);
    if out.len() <= 1 {
        return vec![line.to_string()];
    }
    out
}

/// Wraps a long single-line function signature or function call parameter/argument list
/// (`> MAX_LINE_WIDTH` with >= 3 top-level comma-separated items inside its main `(...)`).
fn maybe_wrap_long_paren_list(line: &str, indent_cols: usize) -> Vec<String> {
    maybe_wrap_long_paren_list_depth(line, indent_cols, 0)
}

fn maybe_wrap_long_paren_list_depth(line: &str, indent_cols: usize, depth: usize) -> Vec<String> {
    if depth >= 6 || indent_cols + line.len() <= MAX_LINE_WIDTH {
        return vec![line.to_string()];
    }
    let (code_part, comment_part) = split_line_comment(line);
    if comment_part.is_some() {
        return vec![line.to_string()];
    }
    let code = code_part.trim();
    if code.starts_with("//")
        || code.starts_with("/*")
        || code.starts_with("if ")
        || code.starts_with("} else if ")
        || code.starts_with("while ")
        || code.starts_with("for ")
        || code.starts_with("requires ")
        || code.starts_with("ensures ")
        || code.starts_with("invariant ")
        || code.contains("=>")
    {
        return vec![line.to_string()];
    }
    let bytes = code.as_bytes();
    let mut in_str = false;
    let mut paren = 0usize;
    let mut brack = 0usize;
    let mut brace = 0usize;
    let mut open_p: Option<usize> = None;
    let mut close_p: Option<usize> = None;
    let mut commas: Vec<usize> = Vec::new();
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            if b == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if let Some(ni) = skip_byte_lit(bytes, i) {
            i = ni;
            continue;
        }
        if b == b'"' {
            in_str = true;
            i += 1;
            continue;
        }
        match b {
            b'[' => brack += 1,
            b']' => brack = brack.saturating_sub(1),
            b'{' => brace += 1,
            b'}' => brace = brace.saturating_sub(1),
            b'(' => {
                if paren == 0 && brack == 0 && brace == 0 && open_p.is_none() {
                    open_p = Some(i);
                }
                paren += 1;
            }
            b')' => {
                paren = paren.saturating_sub(1);
                if paren == 0 && brack == 0 && brace == 0 && open_p.is_some() && close_p.is_none() {
                    close_p = Some(i);
                    break;
                }
            }
            b',' if paren == 1 && brack == 0 && brace == 0 && open_p.is_some() && close_p.is_none() => {
                commas.push(i);
            }
            _ => {}
        }
        i += 1;
    }
    let (Some(op), Some(cp)) = (open_p, close_p) else {
        return vec![line.to_string()];
    };
    if commas.len() < 2 {
        return vec![line.to_string()];
    }
    let prefix = &code[..=op];
    let suffix = &code[cp..];
    // Only wrap function headers or standalone call/let-call lines whose `(...)` is the main span.
    let before_open = code[..op].trim();
    if before_open.is_empty()
        || before_open.ends_with('+')
        || before_open.ends_with('-')
        || before_open.ends_with('*')
        || before_open.ends_with('/')
    {
        return vec![line.to_string()];
    }
    // Avoid wrapping if suffix contains another unbalanced delimiter or binary op continuation
    if suffix.contains(';') {
        return vec![line.to_string()];
    }
    let mut items: Vec<&str> = Vec::with_capacity(commas.len() + 1);
    let mut seg_start = op + 1;
    for &cpos in &commas {
        let item = code[seg_start..cpos].trim();
        if !item.is_empty() {
            items.push(item);
        }
        seg_start = cpos + 1;
    }
    let last = code[seg_start..cp].trim();
    if !last.is_empty() {
        items.push(last);
    }
    if items.len() < 3 {
        return vec![line.to_string()];
    }
    let mut out = Vec::with_capacity(items.len() + 2);
    out.push(prefix.to_string());
    let child_cols = indent_cols + 4;
    for (idx, item) in items.iter().enumerate() {
        let item_line = if idx + 1 < items.len() {
            format!("{},", item)
        } else {
            (*item).to_string()
        };
        out.extend(maybe_wrap_long_paren_list_depth(
            &item_line,
            child_cols,
            depth + 1,
        ));
    }
    out.push(suffix.to_string());
    out
}

/// Formats Taut source code with consistent 4-space `{}` / `()` / `[]`
/// indentation, indented declaration/loop header clauses (`where`, `requires`,
/// `ensures`, `decreases`, `modifies`, `invariant`), automatic expansion of
/// multi-statement `;` single-line blocks (while preserving simple single-line
/// `if` expressions), collapsed consecutive blank lines, preserved multiline
/// `"""..."""` strings and `/* ... */` block comments, and normalized
/// `pub import` / `pub attr` / `@domain.name(...)` headers.
pub fn format_taut_source(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    let mut indent: usize = 0;
    let mut paren_brack_depth: usize = 0;
    let mut prev_blank = false;
    let mut in_triple_str = false;
    let mut block_comment_depth: usize = 0;
    let mut pending_header_indent: Option<usize> = None;

    for raw_line in src.lines() {
        // Preserve lines inside multi-line `"""..."""` raw/triple strings verbatim.
        if in_triple_str {
            out.push_str(raw_line);
            out.push('\n');
            let bytes = raw_line.as_bytes();
            let mut idx = 0usize;
            while idx + 2 < bytes.len() {
                if bytes[idx] == b'\\' {
                    idx += 2;
                    continue;
                }
                if bytes[idx] == b'"' && bytes[idx + 1] == b'"' && bytes[idx + 2] == b'"' {
                    in_triple_str = false;
                    idx += 3;
                    continue;
                }
                idx += 1;
            }
            prev_blank = false;
            continue;
        }

        let trimmed = raw_line.trim();
        if trimmed.is_empty() {
            if !out.is_empty() && !prev_blank {
                out.push('\n');
                prev_blank = true;
            }
            pending_header_indent = None;
            continue;
        }
        prev_blank = false;

        let logical_lines: Vec<String> = if block_comment_depth == 0 {
            let norm = normalize_space_before_lbrace(&normalize_decl_modifier_order(
                &normalize_header_line(trimmed),
            ));
            let mut expanded = Vec::new();
            for hoisted_line in hoist_leading_item_attrs(&norm) {
                for semi_line in maybe_expand_semicolon_block(&hoisted_line) {
                    let mut lc = 0usize;
                    for ch in semi_line.chars() {
                        if matches!(ch, '}' | ')' | ']') {
                            lc += 1;
                        } else {
                            break;
                        }
                    }
                    let est_cols = indent.saturating_sub(lc) * 4;
                    for blk_line in maybe_expand_long_single_line_block(&semi_line, est_cols) {
                        for bool_line in maybe_wrap_long_bool_chain(&blk_line, est_cols) {
                            for arm_line in maybe_wrap_long_match_arm(&bool_line, est_cols) {
                                for or_line in maybe_wrap_long_paren_bitor(&arm_line, est_cols) {
                                    expanded.extend(maybe_wrap_long_paren_list(&or_line, est_cols));
                                }
                            }
                        }
                    }
                }
            }
            expanded
        } else {
            vec![trimmed.to_string()]
        };

        for normalized in logical_lines {
            // Count leading closing delimiters (`}`, `)`, `]`) on this line to dedent before printing.
            let mut leading_closes = 0usize;
            if block_comment_depth == 0 {
                for ch in normalized.chars() {
                    if matches!(ch, '}' | ')' | ']') {
                        leading_closes += 1;
                    } else {
                        break;
                    }
                }
            }
            let base_indent = indent.saturating_sub(leading_closes);
            let is_clause = block_comment_depth == 0 && is_header_clause_line(&normalized);
            let is_cont = block_comment_depth == 0
                && paren_brack_depth == 0
                && is_leading_binop_line(&normalized);
            let extra_clause_indent = if is_cont {
                1
            } else {
                match pending_header_indent {
                    Some(hdr_indent) if is_clause && base_indent == hdr_indent => 1,
                    _ => 0,
                }
            };
            let line_indent = base_indent + extra_clause_indent;
            for _ in 0..line_indent {
                out.push_str("    ");
            }
            out.push_str(&normalized);
            out.push('\n');

            // Scan net delimiter delta outside strings, `"""..."""`, `/* ... */`, and `//` comments.
            let mut opens = 0usize;
            let mut closes = 0usize;
            let mut brace_opens = 0usize;
            let mut brace_closes = 0usize;
            let bytes = normalized.as_bytes();
            let mut idx = 0usize;
            let mut in_str = false;
            while idx < bytes.len() {
                let b = bytes[idx];
                if block_comment_depth > 0 {
                    if b == b'/' && idx + 1 < bytes.len() && bytes[idx + 1] == b'*' {
                        block_comment_depth += 1;
                        idx += 2;
                        continue;
                    }
                    if b == b'*' && idx + 1 < bytes.len() && bytes[idx + 1] == b'/' {
                        block_comment_depth -= 1;
                        idx += 2;
                        continue;
                    }
                    idx += 1;
                    continue;
                }
                if in_triple_str {
                    if b == b'\\' && idx + 1 < bytes.len() {
                        idx += 2;
                        continue;
                    }
                    if idx + 2 < bytes.len()
                        && b == b'"'
                        && bytes[idx + 1] == b'"'
                        && bytes[idx + 2] == b'"'
                    {
                        in_triple_str = false;
                        idx += 3;
                        continue;
                    }
                    idx += 1;
                    continue;
                }
                if in_str {
                    if b == b'\\' && idx + 1 < bytes.len() {
                        idx += 2;
                        continue;
                    }
                    if b == b'"' {
                        in_str = false;
                    }
                } else {
                    if b == b'/' && idx + 1 < bytes.len() && bytes[idx + 1] == b'/' {
                        break;
                    }
                    if b == b'/' && idx + 1 < bytes.len() && bytes[idx + 1] == b'*' {
                        block_comment_depth += 1;
                        idx += 2;
                        continue;
                    }
                    if idx + 2 < bytes.len()
                        && b == b'"'
                        && bytes[idx + 1] == b'"'
                        && bytes[idx + 2] == b'"'
                    {
                        in_triple_str = true;
                        idx += 3;
                        continue;
                    }
                    if let Some(next_idx) = skip_byte_lit(bytes, idx) {
                        idx = next_idx;
                        continue;
                    }
                    if b == b'"' {
                        in_str = true;
                    } else if matches!(b, b'{' | b'(' | b'[') {
                        opens += 1;
                        if b == b'{' {
                            brace_opens += 1;
                        } else {
                            paren_brack_depth += 1;
                        }
                    } else if matches!(b, b'}' | b')' | b']') {
                        closes += 1;
                        if b == b'}' {
                            brace_closes += 1;
                        } else {
                            paren_brack_depth = paren_brack_depth.saturating_sub(1);
                        }
                    }
                }
                idx += 1;
            }
            indent = indent.saturating_add(opens).saturating_sub(closes);

            // Update declaration/loop header clause tracking:
            // - Entering a `fn`/`impl`/`record`/`enum`/`trait`/`while`/`for` line without a body `{`
            //   arms `pending_header_indent` so subsequent `where`/`requires`/`ensures`/`decreases`/`modifies`/`invariant`
            //   lines indent +1 level cleanly.
            // - Opening `{` (or leaving the header via a non-clause/non-comment line at `<= hdr_indent`) disarms it.
            if block_comment_depth == 0 {
                if starts_clause_bearing_header(&normalized) {
                    if brace_opens == 0 {
                        pending_header_indent = Some(base_indent);
                    } else {
                        pending_header_indent = None;
                    }
                } else if let Some(hdr_indent) = pending_header_indent {
                    if brace_opens > brace_closes {
                        pending_header_indent = None;
                    } else if indent <= hdr_indent
                        && !is_clause
                        && !is_cont
                        && !normalized.starts_with("//")
                        && !normalized.starts_with(')')
                    {
                        pending_header_indent = None;
                    }
                }
            }
        }
    }
    while out.ends_with("\n\n") {
        out.pop();
    }
    out
}

#[cfg(test)]
mod tests {
    use super::format_taut_source;

    #[test]
    fn formats_pub_import_pub_attr_domain_attrs_and_unsafe_idempotently() {
        let messy = "\
pub   import   std.gpu.attr   as   gpu
import   std.ffi.{ CStr ,  Ptr  as  RawPtr }


@builtin_attr (\"demo.tag\")
pub   attr   tag (...args Any)

@verify.model_check (
init = init_s,
events = all_evs,
invariants = [
inv_a,
inv_b,
],
)
pub fn run_it(x Int) Int {
let s = \"\"\"
  keep raw
    indentation { intact }
\"\"\"
unsafe {
let y = x + 1
y
}
}
";
        let once = format_taut_source(messy);
        let twice = format_taut_source(&once);
        assert_eq!(once, twice, "formatter must be strictly idempotent");
        assert!(once.contains("pub import std.gpu.attr as gpu\n"));
        assert!(once.contains("import std.ffi.{CStr, Ptr as RawPtr}\n"));
        assert!(once.contains("@builtin_attr(\"demo.tag\")\n"));
        assert!(once.contains("pub attr tag(...args Any)\n"));
        assert!(once.contains("@verify.model_check(\n    init = init_s,\n    events = all_evs,\n    invariants = [\n        inv_a,\n        inv_b,\n    ],\n)\n"));
        assert!(once.contains("  keep raw\n    indentation { intact }\n"));
        assert!(once.contains("    unsafe {\n        let y = x + 1\n        y\n    }\n"));
    }

    #[test]
    fn formats_byte_literals_with_delimiters_and_record_shorthand_idempotently() {
        let src = "\
pub pure fn scan(b Bytes) Bool {
    if b[0] == b'{' || b[0] == b'}' || b[0] == b'\"' || b[0] == b'\\'' || b[0] == b'/' {
        return true
    }
    false
}
";
        let once = format_taut_source(src);
        let twice = format_taut_source(&once);
        assert_eq!(once, twice, "byte literals with delimiters must format idempotently");
        assert!(once.contains("    if b[0] == b'{'"));
        assert!(once.contains("        return true\n    }\n    false\n"));
    }

    #[test]
    fn indents_fn_and_loop_header_clauses_expands_semicolon_blocks_and_preserves_simple_if() {
        let messy = "\
pub pure fn align_up[T](
    n Int,
    xs List[T],
) Int
where T: Eq
requires n >= 0
ensures result >= n
{
    let simple = if n > 0 { n } else { 0 }
    while n > 0
    invariant n >= 0
    decreases n
    {
        return simple
    }
    simple
}

pub pure fn enc_add_w(rd Int, rn Int, rm Int) UInt32  { let hi = 0x0b000000 | (rm << 16); let lo = (rn << 5) | rd; (hi | lo) as UInt32 }

pub record Deque {
    cap Int
    where cap >= 0
}
";
        let once = format_taut_source(messy);
        let twice = format_taut_source(&once);
        assert_eq!(once, twice, "upgraded formatter must be strictly idempotent");
        assert!(
            once.contains(") Int\n    where T: Eq\n    requires n >= 0\n    ensures result >= n\n{\n"),
            "fn header clauses must be indented +1:\n{}",
            once
        );
        assert!(
            once.contains("    let simple = if n > 0 { n } else { 0 }\n"),
            "simple single-line if must be preserved:\n{}",
            once
        );
        assert!(
            once.contains("    while n > 0\n        invariant n >= 0\n        decreases n\n    {\n"),
            "while header clauses must be indented +1:\n{}",
            once
        );
        assert!(
            once.contains("pub pure fn enc_add_w(rd Int, rn Int, rm Int) UInt32 {\n    let hi = 0x0b000000 | (rm << 16)\n    let lo = (rn << 5) | rd\n    (hi | lo) as UInt32\n}\n"),
            "multi-statement semicolon block must expand cleanly with single space before `{{`:\n{}",
            once
        );
        assert!(
            once.contains("pub record Deque {\n    cap Int\n    where cap >= 0\n}\n"),
            "record body `where` must stay aligned with fields (no double indent):\n{}",
            once
        );
    }

    #[test]
    fn formats_all_stdlib_taut_files_idempotently_and_preserves_parsing() {
        fn walk(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
            let Ok(entries) = std::fs::read_dir(dir) else {
                return;
            };
            for ent in entries.flatten() {
                let p = ent.path();
                if p.is_dir() {
                    walk(&p, out);
                } else if p.extension().and_then(|e| e.to_str()) == Some("taut") {
                    out.push(p);
                }
            }
        }
        let std_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std");
        let mut files = Vec::new();
        walk(&std_dir, &mut files);
        assert!(files.len() >= 50, "expected >= 50 std/ .taut files");
        for f in files {
            let src = std::fs::read_to_string(&f).unwrap();
            let once = format_taut_source(&src);
            let twice = format_taut_source(&once);
            assert_eq!(
                once,
                twice,
                "formatter not idempotent on {}",
                f.display()
            );
            crate::parse_with_file_id(&once, 0).unwrap_or_else(|e| {
                panic!("formatted {} failed to parse: {}", f.display(), e);
            });
        }
    }

    #[test]
    fn leading_binary_operators_and_long_line_auto_wrap_are_idempotent_and_parse_preserving() {
        // 1. Parser accepts leading binary continuation operators across newlines (`&&`, `||`, `+`, `*`, `++`)
        //    while preserving `-1` as a standalone tail expression (not subtraction!).
        let leading_src = r#"
pub fn check_leading(a Bool, b Bool, c Bool, x Int, y Int) Int {
    if a
        && b
        || c {
        let v = x
            + y
            * 2
        let s = "hello"
            ++ " world"
        if len(s) > 0 {
            return v
        }
    }
    let _u = x
    -1
}
"#;
        let prog = crate::parse_with_file_id(leading_src, 0)
            .expect("leading binary operators across newlines must parse cleanly");
        assert_eq!(prog.items.len(), 1);
        let fmt1 = format_taut_source(leading_src);
        let fmt2 = format_taut_source(&fmt1);
        assert_eq!(fmt1, fmt2, "leading binop formatting must be idempotent");
        crate::parse_with_file_id(&fmt1, 0).expect("formatted leading binop code must parse");

        // 2. Long >120-char boolean chain wraps at top-level `&&`/`||` with leading operator & idempotence,
        //    and >120-char single-line helper expands to 3 lines while short `if cond { a } else { b }` stays intact.
        let long_src = r#"
pub fn long_helper(alpha_value Int, beta_value Int, gamma_value Int, delta_value Int) Int { alpha_value + beta_value + gamma_value + delta_value + 12345 }

pub fn check_long(first_flag Bool, second_flag Bool, third_flag Bool, fourth_flag Bool, fifth_flag Bool) Int {
    if first_flag && second_flag && third_flag && fourth_flag && fifth_flag && (first_flag || second_flag) && third_flag {
        return if first_flag { 1 } else { 2 }
    }
    0
}
"#;
        let wrapped1 = format_taut_source(long_src);
        let wrapped2 = format_taut_source(&wrapped1);
        assert_eq!(wrapped1, wrapped2, "auto-wrapped output must be strictly idempotent");
        assert!(
            wrapped1.contains("        && "),
            "expected wrapped continuation line with leading `&& `, got:\n{}",
            wrapped1
        );
        assert!(
            wrapped1.contains("return if first_flag { 1 } else { 2 }"),
            "short single-line if/else must remain compact, got:\n{}",
            wrapped1
        );
        assert!(
            wrapped1.contains("pub fn long_helper(alpha_value Int, beta_value Int, gamma_value Int, delta_value Int) Int {\n    alpha_value"),
            "over-120-char single-line helper must expand, got:\n{}",
            wrapped1
        );
        crate::parse_with_file_id(&wrapped1, 0)
            .expect("auto-wrapped code must parse cleanly");
    }

    #[test]
    fn round5_b3_leading_pipe_and_advanced_auto_wrapping() {
        // 1. Parser accepts leading `|` inside `(...)` (`paren_depth > 0`) and in `match` arm patterns.
        let leading_pipe_src = r#"
pub fn encode_word(op Int, rd Int, rn Int, rm Int) Int {
    (
        (op << 24)
        | (rm << 16)
        | (rn << 5)
        | rd
    )
}

pub fn classify_op(op Int) Int {
    match op {
        1 | 2
            | 3
            | 4 => 10
        _ => 0
    }
}
"#;
        let prog = crate::parse_with_file_id(leading_pipe_src, 0)
            .expect("leading `|` inside (...) and in match arms must parse cleanly");
        assert_eq!(prog.items.len(), 2);
        let lp1 = format_taut_source(leading_pipe_src);
        let lp2 = format_taut_source(&lp1);
        assert_eq!(lp1, lp2, "leading pipe formatting must be idempotent");
        crate::parse_with_file_id(&lp1, 0).expect("formatted leading pipe code must parse");

        // 2. Auto-wrap >120-col multi-pattern match arm, >120-col parenthesized bitwise `|` chain,
        //    and >120-col >=3-item function signature & call argument lists.
        let long_src = r#"
pub fn emit_long_signature(first_register_index Int, second_register_index Int, third_register_index Int, fourth_register_index Int) Int {
    let packed = ((first_register_index << 24) | (second_register_index << 16) | (third_register_index << 8) | (fourth_register_index << 4) | 255)
    let fallback = helper_call(first_register_index + 1000, second_register_index + 2000, third_register_index + 3000, fourth_register_index + 4000)
    match packed {
        100001 | 100002 | 100003 | 100004 | 100005 | 100006 | 100007 | 100008 | 100009 | 100010 | 100011 | 100012 | 100013 => 42
        _ => fallback
    }
}
"#;
        let w1 = format_taut_source(long_src);
        let w2 = format_taut_source(&w1);
        assert_eq!(w1, w2, "Round 5 B3 auto-wrapping must be strictly idempotent");
        assert!(
            w1.contains("\n        | 1000") || w1.contains("\n            | 1000"),
            "expected wrapped multi-pattern match arm, got:\n{}",
            w1
        );
        assert!(
            w1.contains(" |\n        ("),
            "expected wrapped parenthesized bitwise-OR chain with trailing `|`, got:\n{}",
            w1
        );
        assert!(
            w1.contains("pub fn emit_long_signature(\n"),
            "expected wrapped long function signature, got:\n{}",
            w1
        );
        assert!(
            w1.contains("helper_call(\n"),
            "expected wrapped long call argument list, got:\n{}",
            w1
        );
        crate::parse_with_file_id(&w1, 0)
            .unwrap_or_else(|e| panic!("wrapped B3 output failed to parse: {}\n{}", e, w1));
    }

    #[test]
    fn d67_canonical_modifier_order_is_enforced_and_idempotent() {
        let messy = r#"pure pub fn add(a Int, b Int) Int {
    a + b
}

unsafe async pub fn io_task() Int {
    1
}

ghost pub pure fn law_id(x Int) {
}

pure proof pub fn law_proof(x Int) {
}

extern "C" pub fn c_puts(s CStr) Int

ghost pub record GhostTok {
    pub id Int
}

pub @linear record LinearTok {
    id Int
}

pure pub(pkg) fn pkg_helper() Int {
    let linear = 1
    unsafe {
        linear
    }
}
"#;
        let once = format_taut_source(messy);
        let twice = format_taut_source(&once);
        assert_eq!(once, twice, "D-67 canonical modifier formatting must be strictly idempotent");
        assert!(once.contains("pub pure fn add(a Int, b Int) Int {\n"), "got:\n{}", once);
        assert!(once.contains("pub async unsafe fn io_task() Int {\n"), "got:\n{}", once);
        assert!(once.contains("pub ghost pure fn law_id(x Int) {\n"), "got:\n{}", once);
        assert!(once.contains("pub proof pure fn law_proof(x Int) {\n"), "got:\n{}", once);
        assert!(once.contains("pub extern \"C\" fn c_puts(s CStr) Int\n"), "got:\n{}", once);
        assert!(once.contains("pub ghost record GhostTok {\n"), "got:\n{}", once);
        assert!(once.contains("@linear\npub record LinearTok {\n"), "got:\n{}", once);
        assert!(once.contains("pub(pkg) pure fn pkg_helper() Int {\n"), "got:\n{}", once);
        assert!(once.contains("    let linear = 1\n    unsafe {\n"), "must not mangle local bindings/unsafe blocks:\n{}", once);
        crate::parse_with_file_id(&once, 0)
            .unwrap_or_else(|e| panic!("D-67 canonical formatted output failed to parse: {}\n{}", e, once));
    }

    #[test]
    fn def93_call_paren_bitor_and_binop_wrap_reparse_and_idempotent() {
        let src = r#"
pub fn emit_bits(vals List[Int], first_field_bits Int, second_field_bits Int, third_field_bits Int, fourth_field_bits Int) List[Int] {
    var out = vals
    out.push((first_field_bits << 24) | (second_field_bits << 16) | (third_field_bits << 8) | (fourth_field_bits << 4) | 255)
    let ok = first_field_bits > 0 && second_field_bits > 0 && third_field_bits > 0 && fourth_field_bits > 0 && (first_field_bits + second_field_bits) > 10
    if ok { out } else { out }
}
"#;
        let f1 = format_taut_source(src);
        let f2 = format_taut_source(&f1);
        assert_eq!(f1, f2, "DEF-93 formatted call-paren bitwise-OR must be strictly idempotent");
        assert!(
            !f1.contains("\n        | "),
            "DEF-93 must keep trailing `|` rather than emitting leading `|` inside call parens:\n{}",
            f1
        );
        crate::parse_with_file_id(&f1, 0)
            .unwrap_or_else(|e| panic!("DEF-93 formatted output failed to re-parse: {}\n{}", e, f1));

        // Hand-written leading `|` inside call parens must also parse cleanly now that call parens track `paren_depth`.
        let hand_leading_pipe = r#"
pub fn hand_call(vals List[Int], a Int, b Int, c Int) {
    vals.push(
        a
        | b
        | c
    )
}
"#;
        crate::parse_with_file_id(hand_leading_pipe, 0)
            .expect("leading `|` inside call parens must also parse cleanly");
    }

    #[test]
    fn hoists_leading_item_attrs_onto_own_lines_idempotently() {
        let src = r#"@linear pub record LinearTok {
    id Int
}

@ffi.repr(UInt8) pub enum WireKind {
    Ping,
    Pong,
}

@distinct @derive(Eq, Hash) pub type TokenId = Int where self > 0

@verify.gate pub pure fn check_tok(t TokenId) Bool {
    t.raw() > 0
}

@custom trait GateSink {
    @verify.requires_gate(check_tok) fn commit(self) Int
}

@custom impl GateSink for LinearTok {
    @verify.requires_gate(check_tok) fn commit(self) Int {
        self.id
    }
}

@distinct @derive(Eq)
pub type AlreadyHoisted = Int
"#;
        let once = format_taut_source(src);
        let twice = format_taut_source(&once);
        assert_eq!(once, twice, "attr hoisting must be strictly idempotent");
        assert!(once.contains("@linear\npub record LinearTok {\n"), "got:\n{}", once);
        assert!(once.contains("@ffi.repr(UInt8)\npub enum WireKind {\n"), "got:\n{}", once);
        assert!(
            once.contains("@distinct\n@derive(Eq, Hash)\npub type TokenId = Int where self > 0\n"),
            "got:\n{}",
            once
        );
        assert!(
            once.contains("@verify.gate\npub pure fn check_tok(t TokenId) Bool {\n"),
            "got:\n{}",
            once
        );
        assert!(
            once.contains("@custom\ntrait GateSink {\n    @verify.requires_gate(check_tok)\n    fn commit(self) Int\n}\n"),
            "got:\n{}",
            once
        );
        assert!(
            once.contains("@custom\nimpl GateSink for LinearTok {\n    @verify.requires_gate(check_tok)\n    fn commit(self) Int {\n"),
            "got:\n{}",
            once
        );
        assert!(
            once.contains("@distinct @derive(Eq)\npub type AlreadyHoisted = Int\n"),
            "already-hoisted attr line must stay untouched:\n{}",
            once
        );
        crate::parse_with_file_id(&once, 0)
            .unwrap_or_else(|e| panic!("hoisted formatted output failed to parse: {}\n{}", e, once));
    }

    #[test]
    fn formats_ergonomics_l2a_dot_variant_named_enum_and_opt_chain_idempotently() {
        let src = "\
pub enum EffectResolution {
    DispatchDenied
    CompletedOk { pub attempt Int, pub cost Int }
    OutcomeUnknown { pub attempt Int, pub exited Bool, pub slot_held Bool }
    where !exited || !slot_held
}

pub fn run(cfg Option[Int], s EffectResolution) EffectResolution {
    let x = cfg??.to_text() ?? \"none\"
    discard x
    if s == .DispatchDenied {
        return .OutcomeUnknown { attempt = 1, exited = false, slot_held = true }
    }
    .DispatchDenied
}
";
        let once = format_taut_source(src);
        let twice = format_taut_source(&once);
        assert_eq!(once, twice, "Wave L-2a formatting must be strictly idempotent");
        assert!(once.contains("    .DispatchDenied\n"), "got:\n{}", once);
        assert!(once.contains("cfg??.to_text() ?? \"none\""), "got:\n{}", once);
        crate::parse_with_file_id(&once, 0).unwrap_or_else(|e| {
            panic!("formatted Wave L-2a source must re-parse cleanly: {}\n{}", e, once)
        });
    }
}
