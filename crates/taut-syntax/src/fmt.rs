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

/// Normalizes redundant spaces right before `{` (e.g. `UInt32  {` -> `UInt32 {`) and
/// canonicalizes empty single-line `impl XTrait for Type {  }` -> `impl XTrait for Type {}`.
fn normalize_space_before_lbrace(line: &str) -> String {
    let (code_part, comment_part) = split_line_comment(line);
    let trimmed_code = code_part.trim_end();
    if let Some(before_rbrace) = trimmed_code.strip_suffix('}') {
        let mid = before_rbrace.trim_end();
        if let Some(before_lbrace) = mid.strip_suffix('{') {
            let head = before_lbrace.trim_end();
            if head.starts_with("impl ") || head.starts_with("impl[") {
                let mut out = format!("{} {{}}", head);
                if let Some(c) = comment_part {
                    out.push(' ');
                    out.push_str(c);
                }
                return out;
            }
        }
    }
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

/// Rewrites legacy prefix `await <expr>` into canonical chained `<expr>.await` using exact
/// lexer token boundaries (skipping comments/strings; parenthesizing lower-precedence prefix
/// unary operands like `await -x` -> `(-x).await`). Strictly idempotent on `.await`.
fn normalize_prefix_await(src: &str) -> String {
    use crate::lexer::{Token, TokenKind, lex_with_file_id};
    if !src.contains("await") {
        return src.to_string();
    }
    let mut cur = src.to_string();
    for _pass in 0..4096 {
        let Ok(toks) = lex_with_file_id(&cur, 0) else {
            break;
        };
        let mut prefix_idxs: Vec<usize> = Vec::new();
        for i in 0..toks.len() {
            if toks[i].kind != TokenKind::Await {
                continue;
            }
            let mut prev = i;
            let mut is_postfix = false;
            while prev > 0 {
                prev -= 1;
                if toks[prev].kind == TokenKind::Newline {
                    continue;
                }
                is_postfix = toks[prev].kind == TokenKind::Dot;
                break;
            }
            if !is_postfix {
                prefix_idxs.push(i);
            }
        }
        if prefix_idxs.is_empty() {
            break;
        }
        fn skip_balanced(toks: &[Token], mut p: usize, open: &TokenKind, close: &TokenKind) -> Option<usize> {
            let mut depth = 0usize;
            while p < toks.len() {
                if &toks[p].kind == open {
                    depth += 1;
                } else if &toks[p].kind == close {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        return Some(p + 1);
                    }
                } else if toks[p].kind == TokenKind::Eof {
                    return None;
                }
                p += 1;
            }
            None
        }
        let mut changed = false;
        // Rewrite right-to-left (innermost-first) so `await await f()` -> `f().await.await`.
        for &ai in prefix_idxs.iter().rev() {
            let mut p = ai + 1;
            while p < toks.len() && toks[p].kind == TokenKind::Newline {
                p += 1;
            }
            if p >= toks.len() || toks[p].kind == TokenKind::Eof {
                continue;
            }
            let op_start_idx = p;
            let mut needs_parens = false;
            while p < toks.len()
                && matches!(toks[p].kind, TokenKind::Minus | TokenKind::Bang | TokenKind::Tilde)
            {
                needs_parens = true;
                p += 1;
                while p < toks.len() && toks[p].kind == TokenKind::Newline {
                    p += 1;
                }
            }
            if p >= toks.len() || toks[p].kind == TokenKind::Await {
                continue;
            }
            // Scan primary expression.
            let end_after_primary = match &toks[p].kind {
                TokenKind::LParen => skip_balanced(&toks, p, &TokenKind::LParen, &TokenKind::RParen),
                TokenKind::LBracket => skip_balanced(&toks, p, &TokenKind::LBracket, &TokenKind::RBracket),
                TokenKind::LBrace => skip_balanced(&toks, p, &TokenKind::LBrace, &TokenKind::RBrace),
                TokenKind::Ident(_)
                | TokenKind::Int(_)
                | TokenKind::Float(_)
                | TokenKind::Str(_)
                | TokenKind::FStr(_)
                | TokenKind::CStr(_)
                | TokenKind::ByteStr(_)
                | TokenKind::True
                | TokenKind::False => Some(p + 1),
                _ => None,
            };
            let Some(mut end_p) = end_after_primary else {
                continue;
            };
            // Scan postfix chain (`?`, `(args)`, `[idx]`, `.field/.await/.as(...)`, `!(args)`).
            loop {
                let mut q = end_p;
                if q < toks.len() && toks[q].kind == TokenKind::Newline {
                    let mut look = q;
                    while look < toks.len() && toks[look].kind == TokenKind::Newline {
                        look += 1;
                    }
                    if look < toks.len() && toks[look].kind == TokenKind::Dot {
                        q = look;
                    } else {
                        break;
                    }
                }
                if q >= toks.len() {
                    break;
                }
                match &toks[q].kind {
                    TokenKind::Question => {
                        end_p = q + 1;
                    }
                    TokenKind::LParen => {
                        let Some(np) = skip_balanced(&toks, q, &TokenKind::LParen, &TokenKind::RParen) else {
                            break;
                        };
                        end_p = np;
                    }
                    TokenKind::LBracket => {
                        let Some(np) = skip_balanced(&toks, q, &TokenKind::LBracket, &TokenKind::RBracket) else {
                            break;
                        };
                        end_p = np;
                    }
                    TokenKind::Bang if q + 1 < toks.len() && toks[q + 1].kind == TokenKind::LParen => {
                        let Some(np) = skip_balanced(&toks, q + 1, &TokenKind::LParen, &TokenKind::RParen) else {
                            break;
                        };
                        end_p = np;
                    }
                    TokenKind::Dot => {
                        let next = q + 1;
                        if next >= toks.len() {
                            break;
                        }
                        match &toks[next].kind {
                            TokenKind::Await | TokenKind::Type | TokenKind::Int(_) | TokenKind::Ident(_) | TokenKind::Union => {
                                end_p = next + 1;
                            }
                            TokenKind::As => {
                                let mut k = next + 1;
                                if k < toks.len() && matches!(toks[k].kind, TokenKind::Question | TokenKind::Bang) {
                                    k += 1;
                                }
                                if k < toks.len() && toks[k].kind == TokenKind::LParen {
                                    let Some(np) = skip_balanced(&toks, k, &TokenKind::LParen, &TokenKind::RParen) else {
                                        break;
                                    };
                                    end_p = np;
                                } else {
                                    break;
                                }
                            }
                            TokenKind::Match => {
                                let k = next + 1;
                                if k < toks.len() && toks[k].kind == TokenKind::LParen {
                                    let Some(np) = skip_balanced(&toks, k, &TokenKind::LParen, &TokenKind::RParen) else {
                                        break;
                                    };
                                    end_p = np;
                                } else if k < toks.len() && toks[k].kind == TokenKind::LBrace {
                                    let Some(np) = skip_balanced(&toks, k, &TokenKind::LBrace, &TokenKind::RBrace) else {
                                        break;
                                    };
                                    end_p = np;
                                } else {
                                    break;
                                }
                            }
                            _ => break,
                        }
                    }
                    _ => break,
                }
            }
            if end_p <= op_start_idx {
                continue;
            }
            let replace_start = toks[ai].span.start;
            let op_start = toks[op_start_idx].span.start;
            let op_end = toks[end_p - 1].span.end;
            if replace_start < op_start && op_start < op_end && op_end <= cur.len() {
                let operand = cur[op_start..op_end].to_string();
                let replacement = if needs_parens {
                    format!("({}).await", operand)
                } else {
                    format!("{}.await", operand)
                };
                cur.replace_range(replace_start..op_end, &replacement);
                changed = true;
                break; // re-lex cleanly after mutation so offsets stay exact
            }
        }
        if !changed {
            break;
        }
    }
    cur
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
    let normalized_src = normalize_prefix_await(src);
    let src = normalized_src.as_str();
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
            // Collapse empty two-line `impl XTrait for Type {\n}` -> `impl XTrait for Type {}` (`D-76`).
            let collapsed_empty_impl = if block_comment_depth == 0 && normalized == "}" {
                let without_nl = out.strip_suffix('\n').unwrap_or("");
                let last_line = without_nl.rsplit('\n').next().unwrap_or("");
                let last_trimmed = last_line.trim_start();
                let last_spaces = last_line.len() - last_trimmed.len();
                if last_spaces == line_indent * 4
                    && (last_trimmed.starts_with("impl ") || last_trimmed.starts_with("impl["))
                    && last_trimmed.ends_with(" {")
                    && !last_trimmed.contains("//")
                {
                    let new_len = out.len() - 2; // strip `{\n`
                    out.truncate(new_len);
                    out.push_str("{}\n");
                    true
                } else {
                    false
                }
            } else {
                false
            };
            if !collapsed_empty_impl {
                for _ in 0..line_indent {
                    out.push_str("    ");
                }
                out.push_str(&normalized);
                out.push('\n');
            }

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
#[path = "fmt_tests.rs"]
mod tests;
