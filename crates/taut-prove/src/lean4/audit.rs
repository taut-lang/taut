//! Fail-closed Lean 4 certificate and live-kernel auditor (`taut verify-proofs --solver lean4`).
//!
//! Strips Lean 4 comments (`-- ...` and nested `/- ... -/`), verifies SHA-256 manifest integrity
//! and forbidden-token absence, and (when `lean` is available or `require_kernel == true`)
//! elaborates every manifest theorem against its exact signature and audits `#print axioms`!

use super::*;

/// Recognizes a Lean 4 character literal starting at `start` (`src.as_bytes()[start] == b'\''`),
/// returning the byte index immediately past the closing `'`, or `None` if this `'` is an
/// identifier prime (e.g. `x'`) or not a valid char literal.
fn scan_lean_char_literal(src: &str, start: usize) -> Option<usize> {
    let bytes = src.as_bytes();
    if start >= bytes.len() || bytes[start] != b'\'' {
        return None;
    }
    if start > 0 {
        let prev = bytes[start - 1];
        if prev.is_ascii_alphanumeric() || prev == b'_' || prev == b'\'' {
            return None;
        }
    }
    let mut i = start + 1;
    if i >= bytes.len() || bytes[i] == b'\'' || bytes[i] == b'\n' {
        return None;
    }
    if bytes[i] == b'\\' {
        i += 1;
        if i >= bytes.len() || bytes[i] == b'\n' {
            return None;
        }
        match bytes[i] {
            b'x' => {
                i += 1;
                if i + 2 <= bytes.len()
                    && bytes[i].is_ascii_hexdigit()
                    && bytes[i + 1].is_ascii_hexdigit()
                {
                    i += 2;
                } else {
                    return None;
                }
            }
            b'u' => {
                i += 1;
                if i < bytes.len() && bytes[i] == b'{' {
                    i += 1;
                    let hex_start = i;
                    while i < bytes.len() && bytes[i].is_ascii_hexdigit() {
                        i += 1;
                    }
                    if i == hex_start || i >= bytes.len() || bytes[i] != b'}' {
                        return None;
                    }
                    i += 1;
                } else if i + 4 <= bytes.len()
                    && bytes[i..i + 4].iter().all(u8::is_ascii_hexdigit)
                {
                    i += 4;
                } else {
                    return None;
                }
            }
            _ => {
                i += src[i..].chars().next().map_or(1, char::len_utf8);
            }
        }
    } else {
        i += src[i..].chars().next().map_or(1, char::len_utf8);
    }
    if i < bytes.len() && bytes[i] == b'\'' {
        Some(i + 1)
    } else {
        None
    }
}

/// Matches Lean 4.36's exact `Lean.isLetterLike` table (Greek, letterlike symbols including
/// `℘` U+2118 / `ℕ` / `ℤ` / `ℂ`, mathematical alphanumeric script/fraktur, Latin extended).
fn is_lean_letter_like(c: char) -> bool {
    let v = c as u32;
    (0x03B1..=0x03C9).contains(&v) && v != 0x03BB
        || (0x0391..=0x03A9).contains(&v) && v != 0x03A0 && v != 0x03A3
        || (0x03CA..=0x03FB).contains(&v)
        || (0x1F00..=0x1FFE).contains(&v)
        || (0x2100..=0x214F).contains(&v)
        || (0x1D49C..=0x1D59F).contains(&v)
        || (0x00C0..=0x00FF).contains(&v) && v != 0x00D7 && v != 0x00F7
        || (0x0100..=0x017F).contains(&v)
}

/// Matches Lean 4.36's exact `Lean.isSubScriptAlnum` table (`₀..₉`, `ₐ..ₜ`, `ᵢ..ᵪ`, `ⱼ`).
fn is_lean_subscript_alnum(c: char) -> bool {
    let v = c as u32;
    (0x2080..=0x2089).contains(&v)
        || (0x2090..=0x209C).contains(&v)
        || (0x1D62..=0x1D6A).contains(&v)
        || v == 0x2C7C
}

/// Matches Lean 4.36's exact `Lean.isIdRest` character set (excluding `!` and `?`, handled
/// separately so leading `!` remains the prefix Boolean NOT operator while trailing `!`/`?`
/// continue active identifiers). Uses ASCII alphanumeric matching Lean 4.36's `Char.isAlphanum`.
fn is_lean_id_part(c: char) -> bool {
    c.is_ascii_alphanumeric()
        || c == '_'
        || c == '\''
        || is_lean_letter_like(c)
        || is_lean_subscript_alnum(c)
}

/// Recognizes a Lean 4 raw string literal opener `r#*"` starting at `start`
/// (`src.as_bytes()[start] == b'r'`), returning `(content_start, hash_count)`.
/// Per Lean 4 syntax, raw strings disable backslash escaping completely and terminate ONLY
/// at `"` followed by the exact same `hash_count` `#` characters.
fn scan_lean_raw_string_open(src: &str, start: usize) -> Option<(usize, usize)> {
    let bytes = src.as_bytes();
    if start >= bytes.len() || bytes[start] != b'r' {
        return None;
    }
    if start > 0
        && let Some(prev_ch) = src[..start].chars().next_back()
        && (is_lean_id_part(prev_ch)
            || (prev_ch == '.' && !(start >= 2 && bytes[start - 2] == b'.')))
    {
        return None;
    }
    let mut k = 0usize;
    while start + 1 + k < bytes.len() && bytes[start + 1 + k] == b'#' {
        k += 1;
    }
    if start + 1 + k < bytes.len() && bytes[start + 1 + k] == b'"' {
        Some((start + 1 + k + 1, k))
    } else {
        None
    }
}

/// Computes `(start, end)` byte spans of all guillemet-escaped identifiers (`«...»`) in `s`,
/// respecting char literals (`'«'`) so a char literal never opens an escaped identifier.
fn compute_guillemet_spans(s: &str) -> Vec<(usize, usize)> {
    let mut spans = Vec::new();
    let n = s.len();
    let mut i = 0usize;
    while i < n {
        if let Some(char_end) = scan_lean_char_literal(s, i) {
            i = char_end;
            continue;
        }
        if s[i..].starts_with('«') {
            let start = i;
            i += '«'.len_utf8();
            while i < n && !s[i..].starts_with('»') {
                i += s[i..].chars().next().map_or(1, char::len_utf8);
            }
            if i < n && s[i..].starts_with('»') {
                i += '»'.len_utf8();
            }
            spans.push((start, i));
            continue;
        }
        i += s[i..].chars().next().map_or(1, char::len_utf8);
    }
    spans
}

fn blank_guillemet_interiors(s: &str) -> String {
    let spans = compute_guillemet_spans(s);
    if spans.is_empty() {
        return s.to_string();
    }
    let mut out = String::with_capacity(s.len());
    let mut prev = 0usize;
    for (gs, ge) in spans {
        out.push_str(&s[prev..gs]);
        for ch in s[gs..ge].chars() {
            if ch == '\n' {
                out.push('\n');
            } else {
                out.push(' ');
            }
        }
        prev = ge;
    }
    out.push_str(&s[prev..]);
    out
}

/// Pure context-free Lean 4 lexer pass: strips line comments (`-- ...`) and arbitrarily nested
/// block comments (`/- ... /- ... -/ ... -/`) while optionally blanking plain string (`"..."`),
/// raw string (`r#*"..."#*`), and char literal (`'c'`) interiors and preserving guillemet-escaped
/// identifiers (`«...»`) verbatim.
///
/// Intentionally NEVER enters Lean string interpolation `{ ... }`: all `interpolatedStr` macros
/// (`s!`, `f!`, `m!`, `v!`, `println!`, `dbg_trace`, `Macro.trace`, etc.) and `import Lean` are
/// unconditionally disallowed in audited proof files by
/// `contains_forbidden_lean_interpolator_or_meta_import`, making mixed shadowed/genuine
/// interpolation polyglots structurally impossible!
pub fn strip_lean_comments_ex(src: &str, blank_strings: bool) -> String {
    let bytes = src.as_bytes();
    let n = bytes.len();
    let mut out = String::with_capacity(n);
    let mut i = 0usize;
    let mut block_depth = 0usize;
    let mut in_string = false;
    // Tracks whether we are currently inside an identifier/dotted token so `scan_lean_raw_string_open`
    // cannot misfire inside `℘r"..."`, `a!r"..."`, `M.r"..."`, or `«Foo».r"..."`, while still
    // recognizing bare `r"..."`, `!r"..."`, and `«f»r"..."`.
    let mut in_ident = false;
    while i < n {
        if block_depth > 0 {
            if i + 1 < n && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                block_depth += 1;
                out.push_str("  ");
                i += 2;
            } else if i + 1 < n && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                block_depth -= 1;
                out.push_str("  ");
                i += 2;
            } else if bytes[i] == b'\n' {
                out.push('\n');
                i += 1;
            } else {
                // Skip UTF-8 char cleanly without splitting multi-byte sequences
                let ch_len = src[i..].chars().next().map(|c| c.len_utf8()).unwrap_or(1);
                out.push(' ');
                i += ch_len;
            }
            continue;
        }
        if in_string {
            if bytes[i] == b'\\' && i + 1 < n {
                let ch_len = src[i + 1..].chars().next().map(|c| c.len_utf8()).unwrap_or(1);
                if blank_strings {
                    out.push_str("  ");
                } else {
                    out.push_str(&src[i..i + 1 + ch_len]);
                }
                i += 1 + ch_len;
                continue;
            }
            if bytes[i] == b'"' {
                in_string = false;
                in_ident = false;
                out.push('"');
                i += 1;
                continue;
            }
            let ch_len = src[i..].chars().next().map(|c| c.len_utf8()).unwrap_or(1);
            if blank_strings {
                if bytes[i] == b'\n' {
                    out.push('\n');
                } else {
                    out.push(' ');
                }
            } else {
                out.push_str(&src[i..i + ch_len]);
            }
            i += ch_len;
            continue;
        }
        if !in_ident
            && let Some((content_start, hashes)) = scan_lean_raw_string_open(src, i)
        {
            let start = i;
            let mut j = content_start;
            let mut close_end = n;
            while j < n {
                if bytes[j] == b'"'
                    && j + 1 + hashes <= n
                    && bytes[j + 1..j + 1 + hashes].iter().all(|&b| b == b'#')
                {
                    close_end = j + 1 + hashes;
                    break;
                }
                j += src[j..].chars().next().map_or(1, char::len_utf8);
            }
            if blank_strings {
                out.push_str(&src[start..content_start]);
                let body_end = if close_end < n || (j < n && bytes[j] == b'"') {
                    j
                } else {
                    n
                };
                for ch in src[content_start..body_end].chars() {
                    if ch == '\n' {
                        out.push('\n');
                    } else {
                        out.push(' ');
                    }
                }
                if body_end < close_end {
                    out.push_str(&src[body_end..close_end]);
                }
            } else {
                out.push_str(&src[start..close_end]);
            }
            in_ident = false;
            i = close_end;
        } else if bytes[i] == b'"' {
            in_string = true;
            in_ident = false;
            out.push('"');
            i += 1;
        } else if let Some(char_end) = scan_lean_char_literal(src, i) {
            if blank_strings {
                out.push_str("' '");
            } else {
                out.push_str(&src[i..char_end]);
            }
            in_ident = false;
            i = char_end;
        } else if src[i..].starts_with('«') {
            // Preserve guillemet-escaped identifiers (`«x--y»`, `«x/-y»`) verbatim so `--` or `/-`
            // inside an escaped identifier NEVER starts a comment and discards the closing `»`!
            let start = i;
            i += '«'.len_utf8();
            while i < n && !src[i..].starts_with('»') {
                i += src[i..].chars().next().map_or(1, char::len_utf8);
            }
            if i < n && src[i..].starts_with('»') {
                i += '»'.len_utf8();
            }
            out.push_str(&src[start..i]);
            in_ident = false;
        } else if i + 1 < n && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            in_ident = false;
            block_depth = 1;
            out.push_str("  ");
            i += 2;
        } else if i + 1 < n && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            in_ident = false;
            while i < n && bytes[i] != b'\n' {
                let ch_len = src[i..].chars().next().map(|c| c.len_utf8()).unwrap_or(1);
                i += ch_len;
            }
        } else if bytes[i] == b'.' {
            // Multi-dot range operators (`..`, `...`) are separate tokens (so `"a"...r"..."` opens
            // a raw string), whereas a single dot (`foo.r`, `«Foo».r`) continues a dotted name.
            let mut dot_end = i + 1;
            while dot_end < n && bytes[dot_end] == b'.' {
                dot_end += 1;
            }
            out.push_str(&src[i..dot_end]);
            in_ident = dot_end - i == 1;
            i = dot_end;
        } else {
            let ch = src[i..].chars().next().unwrap_or('\0');
            let ch_len = ch.len_utf8();
            if is_lean_id_part(ch) {
                in_ident = true;
            } else if matches!(ch, '!' | '?') {
                // Leading `!` keeps `in_ident == false` (so `!r"..."` opens a raw string), while
                // trailing `!`/`?` continue an active identifier (`a!r`).
            } else {
                in_ident = false;
            }
            out.push_str(&src[i..i + ch_len]);
            i += ch_len;
        }
    }
    out
}

/// Rejects ALL Lean 4 `interpolatedStr` macros (`s!`, `f!`, `m!`, `v!`, `println!`, `dbg_trace`,
/// `Macro.trace`, `throwError*`, `throwNamedError*`, `logNamed*`, `report*Issue!`) and
/// `import Lean` / `import Lean.*` commands in audited proof files. Combined with context-free
/// plain-string lexing in `strip_lean_comments_ex`, this permanently prevents mixed shadowed +
/// genuine interpolation polyglots and metaprogramming imports while allowing harmless user
/// identifiers like `℘s!`, `foo.s!`, `«Foo».s!`, `a!s!`, or `keep!` with ordinary strings.
pub fn contains_forbidden_lean_interpolator_or_meta_import(
    stripped_no_strings: &str,
) -> Option<&'static str> {
    const FORBIDDEN_INTERP: &[&str] = &[
        "s!",
        "f!",
        "m!",
        "v!",
        "println!",
        "dbg_trace",
        "Macro.trace",
        "throwError",
        "throwErrorAt",
        "throwNamedError",
        "throwNamedErrorAt",
        "logNamedError",
        "logNamedErrorAt",
        "logNamedWarning",
        "logNamedWarningAt",
        "reportIssue!",
        "reportDbgIssue!",
        "reportEMatchIssue!",
    ];
    let bytes = stripped_no_strings.as_bytes();
    let n = bytes.len();
    let mut i = 0usize;
    let mut cur_ident = String::new();

    let flush_ident = |ident: &mut String, rest: &str| -> Option<&'static str> {
        if ident.is_empty() {
            return None;
        }
        let tok = ident.as_str();
        if let Some(&bad) = FORBIDDEN_INTERP.iter().find(|&&f| f == tok) {
            return Some(bad);
        }
        if matches!(tok, "trace" | "trace_goal") && rest.starts_with('[') {
            return Some(if tok == "trace" {
                "trace["
            } else {
                "trace_goal["
            });
        }
        if tok == "import" {
            // `import` is a reserved Lean 4 keyword outside `«...»` and `.import`; match it
            // everywhere (including consecutive same-line `import Init import Lean`, `prelude
            // import Lean`, `import Init public import Lean.Meta`, and multiline `import\n «Lean»`).
            let mut rem = rest.trim_start();
            loop {
                let first_end = rem
                    .find(|c: char| c.is_ascii_whitespace() || c == ';')
                    .unwrap_or(rem.len());
                let word = &rem[..first_end];
                if matches!(word, "all" | "public" | "meta") {
                    rem = rem[first_end..].trim_start();
                    continue;
                }
                if !word.is_empty() {
                    let root = word.split('.').next().unwrap_or(word);
                    let unquoted = root.trim_matches(|c| c == '«' || c == '»');
                    if unquoted == "Lean" {
                        return Some("import Lean");
                    }
                }
                break;
            }
        }
        ident.clear();
        None
    };

    while i < n {
        if let Some(char_end) = scan_lean_char_literal(stripped_no_strings, i) {
            if let Some(bad) = flush_ident(&mut cur_ident, &stripped_no_strings[i..]) {
                return Some(bad);
            }
            i = char_end;
            continue;
        }
        if stripped_no_strings[i..].starts_with('«') {
            if let Some(bad) = flush_ident(&mut cur_ident, &stripped_no_strings[i..]) {
                return Some(bad);
            }
            i += '«'.len_utf8();
            while i < n && !stripped_no_strings[i..].starts_with('»') {
                i += stripped_no_strings[i..]
                    .chars()
                    .next()
                    .map_or(1, char::len_utf8);
            }
            if i < n && stripped_no_strings[i..].starts_with('»') {
                i += '»'.len_utf8();
            }
            continue;
        }
        if bytes[i] == b'.' {
            let mut dot_end = i + 1;
            while dot_end < n && bytes[dot_end] == b'.' {
                dot_end += 1;
            }
            if dot_end - i >= 2 {
                // Multi-dot range operators (`..`, `...`) break tokens so `"a"...s!"..."` and
                // `0..s!"..."` tokenize `s!` as a standalone forbidden interpolator!
                if let Some(bad) = flush_ident(&mut cur_ident, &stripped_no_strings[i..]) {
                    return Some(bad);
                }
            } else {
                cur_ident.push('.');
            }
            i = dot_end;
            continue;
        }
        let ch = stripped_no_strings[i..].chars().next().unwrap_or('\0');
        let ch_len = ch.len_utf8();
        if is_lean_id_part(ch) {
            cur_ident.push(ch);
        } else if matches!(ch, '!' | '?') && !cur_ident.is_empty() {
            cur_ident.push(ch);
        } else if let Some(bad) = flush_ident(&mut cur_ident, &stripped_no_strings[i..]) {
            return Some(bad);
        }
        i += ch_len;
    }
    flush_ident(&mut cur_ident, "")
}

/// Rejects Lean 4 syntax/notation/macro/metaprogramming commands (including precedence-qualified
/// forms like `notation:max`, `infixl:65`, `syntax:lead`, `prefix:arg`, `macro:arg`, `elab:arg`,
/// `@[...]`-attributed commands, `local`/`scoped`/`global`-prefixed commands, and `... in <cmd>`
/// scoped commands) that could redefine identifiers or hijack elaboration.
pub fn contains_forbidden_lean_syntax_command(stripped_no_strings: &str) -> Option<&'static str> {
    const CMD_PREFIXES: &[&str] = &[
        "local",
        "scoped",
        "global",
        "private",
        "protected",
        "noncomputable",
        "unsafe",
        "partial",
        "meta",
    ];
    // Unambiguous Lean 4 syntax/metaprogramming commands: forbidden anywhere outside
    // guillemet-escaped identifiers (`«...»`) and field projections (`.name`).
    const ALWAYS_FORBIDDEN: &[&str] = &[
        "notation",
        "macro_rules",
        "elab_rules",
        "infixl",
        "infixr",
        "declare_syntax_cat",
        "builtin_syntax",
        "builtin_notation",
        "builtin_macro",
        "builtin_elab",
        "initialize",
        "builtin_initialize",
        "run_cmd",
        "run_meta",
    ];
    // Context-sensitive Lean 4 syntax commands: forbidden at command position (line start after
    // optional `@[...]` / modifiers, after `;` or `in`, or with a precedence suffix like `syntax:lead`).
    const CMD_POS_FORBIDDEN: &[&str] = &["macro", "syntax", "elab", "infix", "prefix", "postfix"];

    let bytes = stripped_no_strings.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut at_cmd_pos = true;
    while i < len {
        // Tokenize Lean char literals (`'«'`, `'\''`, etc.) BEFORE guillemet `«...»` handling so
        // a valid char literal like `'«'` can NEVER swallow subsequent commands as an identifier!
        if let Some(char_end) = scan_lean_char_literal(stripped_no_strings, i) {
            at_cmd_pos = false;
            i = char_end;
            continue;
        }
        // Skip guillemet-escaped Lean identifiers `«...»` (e.g. `«macro»`, `«syntax»`).
        if stripped_no_strings[i..].starts_with('«') {
            i += '«'.len_utf8();
            while i < len && !stripped_no_strings[i..].starts_with('»') {
                i += stripped_no_strings[i..].chars().next().map_or(1, char::len_utf8);
            }
            if i < len && stripped_no_strings[i..].starts_with('»') {
                i += '»'.len_utf8();
            }
            at_cmd_pos = false;
            continue;
        }
        let b = bytes[i];
        if b == b'\n' || b == b';' {
            at_cmd_pos = true;
            i += 1;
            continue;
        }
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        // Skip `@[...]` attribute blocks at command position without clearing `at_cmd_pos`.
        if at_cmd_pos && b == b'@' && i + 1 < len && bytes[i + 1] == b'[' {
            i += 2;
            let mut depth = 1usize;
            while i < len && depth > 0 {
                match bytes[i] {
                    b'[' => depth += 1,
                    b']' => depth -= 1,
                    _ => {}
                }
                i += 1;
            }
            continue;
        }
        if b.is_ascii_alphabetic() || b == b'_' {
            let preceded_by_dot = i > 0 && bytes[i - 1] == b'.';
            let start = i;
            while i < len
                && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'\'')
            {
                i += 1;
            }
            let ident = &stripped_no_strings[start..i];
            let has_prec_suffix = i < len && bytes[i] == b':';
            if !preceded_by_dot {
                if let Some(&bad) = ALWAYS_FORBIDDEN.iter().find(|&&f| f == ident) {
                    return Some(bad);
                }
                if (at_cmd_pos || has_prec_suffix)
                    && let Some(&bad) = CMD_POS_FORBIDDEN.iter().find(|&&f| f == ident)
                {
                    return Some(bad);
                }
            }
            if !preceded_by_dot && at_cmd_pos && CMD_PREFIXES.contains(&ident) {
                // Modifiers (`local`, `scoped`, `global`, ...) preserve command position!
                continue;
            }
            if !preceded_by_dot && ident == "in" {
                // `open M in notation:max ...` / `set_option ... in syntax ...` starts a command!
                at_cmd_pos = true;
                continue;
            }
            at_cmd_pos = false;
            continue;
        }
        at_cmd_pos = false;
        i += stripped_no_strings[i..].chars().next().map_or(1, char::len_utf8);
    }
    None
}

/// Returns `true` iff `stripped_no_strings` contains `expected_stmt` as an actual top-level /
/// line-start Lean declaration (not inside a comment, string/raw-string literal, or
/// guillemet-escaped identifier interior `«...»`).
fn contains_lean_theorem_decl(stripped_no_strings: &str, expected_stmt: &str) -> bool {
    let target = expected_stmt.trim();
    if target.is_empty() {
        return false;
    }
    let gspans = compute_guillemet_spans(stripped_no_strings);
    // Check both single-line declarations (`theorem foo ... : ... := ...`) and multi-line
    // statements starting at a clean line boundary outside any guillemet identifier.
    for (idx, _) in stripped_no_strings.match_indices(target) {
        let end = idx + target.len();
        if gspans
            .iter()
            .any(|&(gs, ge)| (gs <= idx && idx < ge) || (gs < end && end < ge))
        {
            continue;
        }
        let before = &stripped_no_strings[..idx];
        let line_prefix = before.rsplit('\n').next().unwrap_or(before).trim();
        let valid_prefix = line_prefix.is_empty()
            || line_prefix
                .split_whitespace()
                .all(|w| matches!(w, "private" | "protected" | "noncomputable"));
        if !valid_prefix {
            continue;
        }
        let after = &stripped_no_strings[idx + target.len()..];
        let after_trim = after.trim_start();
        if after_trim.is_empty()
            || after_trim.starts_with(":=")
            || after_trim.starts_with('|')
            || after_trim.starts_with("where")
        {
            return true;
        }
    }
    false
}

/// Returns `true` iff `stripped_no_strings` opens `namespace <module_name>` at a real
/// declaration line boundary (never inside a comment, string literal, or guillemet `«...»`).
fn has_lean_module_namespace(stripped_no_strings: &str, module_name: &str) -> bool {
    if module_name.is_empty() {
        return false;
    }
    let no_guillemets = blank_guillemet_interiors(stripped_no_strings);
    no_guillemets.lines().any(|line| {
        let mut toks = line.split_whitespace();
        toks.next() == Some("namespace") && toks.next() == Some(module_name)
    })
}

/// Converts a manifest `obl.lean_statement` (`theorem <name> [binders...] : <prop>`) into its
/// standalone Lean 4 proposition type (`∀ [binders...], <prop>` or `<prop>`) for live kernel
/// elaboration checking.
fn statement_to_lean_prop_type(lean_statement: &str, expected_thm_name: &str) -> Option<String> {
    let s = lean_statement.trim();
    let rest = s.strip_prefix("theorem")?;
    if !rest.starts_with(char::is_whitespace) {
        return None;
    }
    let rest = rest.trim_start();
    let after_name = rest.strip_prefix(expected_thm_name)?;
    if !after_name.is_empty()
        && !after_name.starts_with(char::is_whitespace)
        && !after_name.starts_with(':')
    {
        return None;
    }
    // Find the top-level `:` separating binders from the theorem's proposition type.
    let mut depth = 0usize;
    let mut in_str = false;
    let mut esc = false;
    let mut colon_idx = None;
    for (idx, ch) in after_name.char_indices() {
        if in_str {
            if esc {
                esc = false;
            } else if ch == '\\' {
                esc = true;
            } else if ch == '"' {
                in_str = false;
            }
            continue;
        }
        match ch {
            '"' => in_str = true,
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            ':' if depth == 0 => {
                colon_idx = Some(idx);
                break;
            }
            _ => {}
        }
    }
    let cidx = colon_idx?;
    let binders = after_name[..cidx].trim();
    let prop = after_name[cidx + 1..].trim();
    if prop.is_empty() {
        return None;
    }
    if binders.is_empty() {
        Some(prop.to_string())
    } else {
        Some(format!("∀ {}, {}", binders, prop))
    }
}

/// Returns `true` iff `stripped_no_strings` (produced by `strip_lean_comments_ex(_, true)`)
/// declares a `theorem` or `lemma` named `thm` (or `<Ns>.<thm>`) outside comments, string /
/// raw-string literals, and guillemet-escaped identifier interiors (`«...»`).
pub fn lean_source_declares_theorem_name(stripped_no_strings: &str, thm: &str) -> bool {
    let target = canonicalize_lean_axiom_thm_name(thm.trim());
    if target.is_empty() {
        return false;
    }
    let target_suffix = format!(".{}", target);
    let bytes = stripped_no_strings.as_bytes();
    let n = bytes.len();
    let mut i = 0usize;
    let mut prev_was_kw = false;
    while i < n {
        if let Some(char_end) = scan_lean_char_literal(stripped_no_strings, i) {
            prev_was_kw = false;
            i = char_end;
            continue;
        }
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        // Scan one Lean identifier / dotted name token (preserving `«...»` components).
        let preceded_by_dot = i > 0 && bytes[i - 1] == b'.';
        let start = i;
        let mut saw_guillemet_only = false;
        while i < n {
            if stripped_no_strings[i..].starts_with('«') {
                if i == start {
                    saw_guillemet_only = true;
                }
                i += '«'.len_utf8();
                while i < n && !stripped_no_strings[i..].starts_with('»') {
                    i += stripped_no_strings[i..]
                        .chars()
                        .next()
                        .map_or(1, char::len_utf8);
                }
                if i < n && stripped_no_strings[i..].starts_with('»') {
                    i += '»'.len_utf8();
                }
            } else {
                let ch = stripped_no_strings[i..].chars().next().unwrap_or('\0');
                if is_lean_id_part(ch) || ch == '.' {
                    i += ch.len_utf8();
                } else {
                    break;
                }
            }
        }
        if i == start {
            prev_was_kw = false;
            i += stripped_no_strings[i..]
                .chars()
                .next()
                .map_or(1, char::len_utf8);
            continue;
        }
        let tok = &stripped_no_strings[start..i];
        if prev_was_kw {
            let canon = canonicalize_lean_axiom_thm_name(tok);
            if canon == target || canon.ends_with(&target_suffix) {
                return true;
            }
            prev_was_kw = false;
        } else {
            prev_was_kw = !preceded_by_dot
                && !saw_guillemet_only
                && (tok == "theorem" || tok == "lemma");
        }
    }
    false
}

pub fn contains_unsound_lean_token_in_stripped(stripped: &str) -> Option<&'static str> {
    const FORBIDDEN: &[&str] = &[
        "sorry",
        "admit",
        "axiom",
        "unsafe",
        "implemented_by",
        "extern",
        "csimp",
        "native_decide",
        "sorryAx",
    ];
    const FORBIDDEN_SUBSTRS: &[&str] = &["Lean.ofReduceBool", "Lean.trustCompiler"];
    for sub in FORBIDDEN_SUBSTRS {
        if stripped.contains(sub) {
            return Some(sub);
        }
    }
    for line in stripped.lines() {
        let mut word = String::new();
        for ch in line.chars() {
            if ch.is_ascii_alphanumeric() || ch == '_' {
                word.push(ch);
            } else if !word.is_empty() {
                if let Some(&bad) = FORBIDDEN.iter().find(|&&f| f == word.as_str()) {
                    return Some(bad);
                }
                word.clear();
            }
        }
        if !word.is_empty()
            && let Some(&bad) = FORBIDDEN.iter().find(|&&f| f == word.as_str())
        {
            return Some(bad);
        }
    }
    None
}

pub fn contains_unsound_lean_token(src: &str) -> Option<&'static str> {
    let stripped = strip_lean_comments_ex(src, true);
    contains_unsound_lean_token_in_stripped(&stripped)
        .or_else(|| contains_forbidden_lean_interpolator_or_meta_import(&stripped))
}

/// Fail-closed auditor for exported Lean 4 proof directories (`taut verify-proofs <dir> --solver lean4`).
///
/// Runs static integrity/soundness checks (manifest SHA-256, theorem-statement match, forbidden
/// unsound tokens) and invokes the Lean 4 kernel (`lean`) when available. Any non-`NotFound`
/// kernel launch error (permission denied, exec format, I/O error) fails closed immediately; pass
/// `require_kernel = true` (via `verify_lean4_certificates_dir_with_opts` or `--require-lean-kernel`
/// / `--solver lean4-kernel`) to fail closed even when `lean` is absent from `PATH`.
pub fn verify_lean4_certificates_dir(dir: &Path) -> Result<ProofAuditReport, String> {
    verify_lean4_certificates_dir_with_opts(dir, false)
}

/// Fail-closed Lean 4 certificate auditor with explicit `require_kernel` control.
/// When `require_kernel == true`, missing or unlaunchable `lean` binary ALWAYS returns `Err`
/// instead of falling back to `lean4-static-auditor`.
pub fn verify_lean4_certificates_dir_with_opts(
    dir: &Path,
    require_kernel: bool,
) -> Result<ProofAuditReport, String> {
    verify_lean4_certificates_dir_with_full_opts(dir, require_kernel, false)
}

/// Loads and validates `lean4_manifest.json` in `dir`, rejecting missing files, malformed JSON,
/// or unsupported manifest formats fail-closed.
pub(super) fn load_and_validate_lean4_manifest(dir: &Path) -> Result<Lean4Manifest, String> {
    let manifest_path = dir.join("lean4_manifest.json");
    let raw = fs::read_to_string(&manifest_path)
        .map_err(|e| format!("failed to read `{}`: {}", manifest_path.display(), e))?;
    let manifest: Lean4Manifest = serde_json::from_str(&raw)
        .map_err(|e| format!("invalid lean4_manifest.json: {}", e))?;
    if manifest.format != LEAN4_BRIDGE_FORMAT {
        return Err(format!(
            "unsupported lean4 manifest format `{}` (expected `{}`)",
            manifest.format, LEAN4_BRIDGE_FORMAT
        ));
    }
    Ok(manifest)
}

/// Shared static integrity & hygiene audit result for an exported Lean 4 proof directory,
/// reused identically by both official `lean` (`audit.rs`) and native `taut-lean` (`taut_lean.rs`).
pub(super) struct Lean4StaticDirCheck {
    pub spec_path: std::path::PathBuf,
    pub lean_src: String,
    pub has_module_ns: bool,
    pub expected_kernel_checks: Vec<(String, String, String)>,
    pub failed: Vec<String>,
    pub verified: usize,
    pub static_hit_sorry: bool,
    pub static_hit_external: bool,
}

/// Runs the canonical fail-closed static integrity checks on `manifest.spec_file`:
/// - Strips comments & strings (`strip_lean_comments_ex`)
/// - Rejects forbidden unsound tokens (`sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`,
///   `extern`, `csimp`, `native_decide`, `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`)
/// - Rejects forbidden string-interpolation / meta-imports and syntax/notation hijack commands
/// - Verifies every manifest obligation's `statement_sha256`, top-level theorem declaration
///   presence, and parseable proposition signature.
pub(super) fn run_static_lean4_spec_audit(
    dir: &Path,
    manifest: &Lean4Manifest,
) -> Result<Lean4StaticDirCheck, String> {
    let spec_path = dir.join(&manifest.spec_file);
    let lean_src = fs::read_to_string(&spec_path)
        .map_err(|e| format!("failed to read `{}`: {}", spec_path.display(), e))?;
    let lean_no_comments_or_strings = strip_lean_comments_ex(&lean_src, true);
    let mut failed: Vec<String> = Vec::new();
    let mut verified = 0usize;
    let mut static_hit_sorry = false;
    let mut static_hit_external = false;
    if let Some(bad) = contains_unsound_lean_token_in_stripped(&lean_no_comments_or_strings) {
        if matches!(bad, "sorry" | "admit" | "sorryAx") {
            static_hit_sorry = true;
        } else {
            static_hit_external = true;
        }
        failed.push(format!(
            "{}: contains forbidden incomplete/unsound Lean 4 token `{}`",
            manifest.spec_file, bad
        ));
    }
    if let Some(bad_interp) =
        contains_forbidden_lean_interpolator_or_meta_import(&lean_no_comments_or_strings)
    {
        static_hit_external = true;
        failed.push(format!(
            "{}: contains disallowed Lean 4 string-interpolation/meta construct `{}`",
            manifest.spec_file, bad_interp
        ));
    }
    if let Some(bad_cmd) = contains_forbidden_lean_syntax_command(&lean_no_comments_or_strings) {
        static_hit_external = true;
        failed.push(format!(
            "{}: contains forbidden syntax/notation command `{}` that could hijack elaboration",
            manifest.spec_file, bad_cmd
        ));
    }
    let mut expected_kernel_checks: Vec<(String, String, String)> = Vec::new();
    let has_module_ns =
        has_lean_module_namespace(&lean_no_comments_or_strings, &manifest.module_name);
    for obl in &manifest.obligations {
        let expected_stmt_sha = sha256_hex(&obl.lean_statement);
        if expected_stmt_sha != obl.statement_sha256 {
            failed.push(format!(
                "{}: manifest statement_sha256 tampered",
                obl.obligation_id
            ));
            continue;
        }
        if !contains_lean_theorem_decl(&lean_no_comments_or_strings, &obl.lean_statement) {
            failed.push(format!(
                "{}: theorem statement missing, commented out, inside a string literal, or modified in `{}`",
                obl.obligation_id, manifest.spec_file
            ));
            continue;
        }
        let Some(prop_ty) = statement_to_lean_prop_type(&obl.lean_statement, &obl.lean_theorem_name)
        else {
            failed.push(format!(
                "{}: unparseable Lean 4 theorem signature `{}`",
                obl.obligation_id, obl.lean_statement
            ));
            continue;
        };
        let thm_ref = if has_module_ns {
            format!("{}.{}", manifest.module_name, obl.lean_theorem_name)
        } else {
            obl.lean_theorem_name.clone()
        };
        expected_kernel_checks.push((obl.obligation_id.clone(), thm_ref, prop_ty));
        if failed.is_empty() {
            verified += 1;
        }
    }
    Ok(Lean4StaticDirCheck {
        spec_path,
        lean_src,
        has_module_ns,
        expected_kernel_checks,
        failed,
        verified,
        static_hit_sorry,
        static_hit_external,
    })
}

/// Fail-closed Lean 4 certificate auditor with explicit `require_kernel` and `no_lean_worker`
/// clean-process replay control (`taut verify-proofs --no-lean-worker`).
pub fn verify_lean4_certificates_dir_with_full_opts(
    dir: &Path,
    require_kernel: bool,
    no_lean_worker: bool,
) -> Result<ProofAuditReport, String> {
    let prev = super::worker::lean_worker_disabled();
    if no_lean_worker {
        super::worker::set_lean_worker_disabled(true);
    }
    let lean_bin = super::worker::official_lean_env_override()
        .unwrap_or_else(|| std::ffi::OsString::from("lean"));
    let res = verify_lean4_certificates_dir_inner(dir, require_kernel, &lean_bin);
    if no_lean_worker {
        super::worker::set_lean_worker_disabled(prev);
    }
    res
}

pub(super) fn verify_lean4_certificates_dir_inner(
    dir: &Path,
    require_kernel: bool,
    lean_bin: &std::ffi::OsStr,
) -> Result<ProofAuditReport, String> {
    let manifest = load_and_validate_lean4_manifest(dir)?;

    let total = manifest.obligations.len();
    let mut verified = 0usize;
    let mut failed: Vec<String> = Vec::new();

    let certs_path = dir.join("lean4_certs.json");
    if certs_path.is_file() {
        let craw = fs::read_to_string(&certs_path)
            .map_err(|e| format!("failed to read `{}`: {}", certs_path.display(), e))?;
        let bundle: Lean4CertBundle = serde_json::from_str(&craw)
            .map_err(|e| format!("invalid lean4_certs.json: {}", e))?;
        if bundle.format != LEAN4_BRIDGE_FORMAT {
            return Err(format!(
                "unsupported lean4 cert bundle format `{}`",
                bundle.format
            ));
        }
        let cert_map: BTreeMap<&str, &Lean4ProofCert> = bundle
            .certs
            .iter()
            .map(|c| (c.obligation_id.as_str(), c))
            .collect();

        let mut certs_hit_sorry = false;
        let mut certs_hit_external = false;
        for obl in &manifest.obligations {
            let expected_stmt_sha = sha256_hex(&obl.lean_statement);
            if expected_stmt_sha != obl.statement_sha256 {
                failed.push(format!(
                    "{}: manifest statement_sha256 tampered",
                    obl.obligation_id
                ));
                continue;
            }
            let Some(cert) = cert_map.get(obl.obligation_id.as_str()) else {
                failed.push(format!(
                    "{}: missing Lean 4 proof certificate",
                    obl.obligation_id
                ));
                continue;
            };
            if cert.lean_theorem_name != obl.lean_theorem_name {
                failed.push(format!(
                    "{}: theorem name mismatch (`{}` != `{}`)",
                    obl.obligation_id, cert.lean_theorem_name, obl.lean_theorem_name
                ));
                continue;
            }
            if cert.statement_sha256 != obl.statement_sha256 {
                failed.push(format!(
                    "{}: certificate statement_sha256 mismatch (stale or tampered theorem)",
                    obl.obligation_id
                ));
                continue;
            }
            let expected_proof_sha = compute_lean4_proof_sha256(
                &cert.obligation_id,
                &cert.lean_theorem_name,
                &cert.statement_sha256,
                &cert.proof_script,
            );
            if cert.proof_sha256 != expected_proof_sha {
                failed.push(format!(
                    "{}: certificate proof_sha256 integrity mismatch",
                    obl.obligation_id
                ));
                continue;
            }
            if cert.proof_script.trim().is_empty() {
                failed.push(format!(
                    "{}: empty Lean 4 proof script",
                    obl.obligation_id
                ));
                continue;
            }
            if let Some(bad) = contains_unsound_lean_token(&cert.proof_script) {
                if matches!(bad, "sorry" | "admit" | "sorryAx") {
                    certs_hit_sorry = true;
                } else {
                    certs_hit_external = true;
                }
                failed.push(format!(
                    "{}: unsound Lean 4 token `{}` forbidden in verified certificate",
                    obl.obligation_id, bad
                ));
                continue;
            }
            verified += 1;
        }
        if require_kernel {
            return Err(
                "`--require-lean-kernel` requires Lean 4 kernel execution of the `.lean` spec, not static `lean4_certs.json` audit alone"
                    .to_string(),
            );
        }
        let lean_state = if total == 0 {
            crate::diag::LeanReceiptState::NotGenerated
        } else if certs_hit_sorry {
            crate::diag::LeanReceiptState::Pending
        } else if certs_hit_external {
            crate::diag::LeanReceiptState::ExternalAssumptions
        } else {
            // Static `lean4_certs.json` audit without kernel replay is never `Verified`.
            crate::diag::LeanReceiptState::Pending
        };
        return Ok(ProofAuditReport {
            solver: "lean4-cert-auditor".to_string(),
            total,
            verified,
            failed: failed.clone(),
            ok: failed.is_empty(),
            lean_state,
            theorem_axioms: BTreeMap::new(),
        });
    }

    let static_check = run_static_lean4_spec_audit(dir, &manifest)?;
    let lean_src = static_check.lean_src;
    let static_hit_sorry = static_check.static_hit_sorry;
    let static_hit_external = static_check.static_hit_external;
    let has_module_ns = static_check.has_module_ns;
    let expected_kernel_checks = static_check.expected_kernel_checks;
    failed.extend(static_check.failed);
    verified = static_check.verified;
    let mut theorem_axioms: BTreeMap<String, crate::diag::TheoremAxiomAudit> = BTreeMap::new();

    #[cfg(not(target_arch = "wasm32"))]
    let mut solver_name = "lean4-static-auditor".to_string();
    #[cfg(target_arch = "wasm32")]
    let solver_name = {
        if require_kernel {
            return Err(
                "Lean 4 kernel verification (`--require-lean-kernel`) is unavailable on wasm32"
                    .to_string(),
            );
        }
        "lean4-static-auditor".to_string()
    };

    #[cfg(not(target_arch = "wasm32"))]
    if failed.is_empty() && (total > 0 || require_kernel) {
        static AUDIT_TMP_COUNTER: std::sync::atomic::AtomicU64 =
            std::sync::atomic::AtomicU64::new(0);
        struct TempDirGuard(std::path::PathBuf);
        impl Drop for TempDirGuard {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }
        let seq = AUDIT_TMP_COUNTER.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let tmp_dir = std::env::temp_dir().join(format!(
            "taut_lean4_audit_{}_{}",
            std::process::id(),
            seq
        ));
        let _ = fs::remove_dir_all(&tmp_dir);
        fs::create_dir_all(&tmp_dir).map_err(|e| {
            format!(
                "failed to create temporary Lean 4 audit dir `{}`: {}",
                tmp_dir.display(),
                e
            )
        })?;
        let _guard = TempDirGuard(tmp_dir.clone());

        // Isolated 2-module Lean 4 kernel audit:
        // 1. Compile the audited spec into `TautAuditSpec.olean` so `local notation`, unclosed
        //    `namespace`/`section`, `open`, `variable`, or `local instance` state in the proof
        //    file CANNOT leak into the verification harness!
        // 2. Elaborate every manifest proposition + `#print axioms` inside a separate clean
        //    `TautAuditCheck.lean` importing `TautAuditSpec`.
        let spec_tmp_path = tmp_dir.join("TautAuditSpec.lean");
        let spec_olean_path = tmp_dir.join("TautAuditSpec.olean");
        let check_tmp_path = tmp_dir.join("TautAuditCheck.lean");
        fs::write(&spec_tmp_path, &lean_src).map_err(|e| {
            format!(
                "failed to write temporary Lean 4 spec `{}`: {}",
                spec_tmp_path.display(),
                e
            )
        })?;

        let mut check_lean = String::with_capacity(1024 + expected_kernel_checks.len() * 128);
        check_lean.push_str("import TautAuditSpec\nimport Lean\n");
        // Kernel-level environment & sysroot-provenance audit:
        // Verify every imported module's physical `.olean` provenance via `Lean.findSysroot` +
        // `Lean.findOLean` + `IO.FS.realPath` (NEVER trusting module-name prefixes like `Init.*`
        // or `Std.*` from user search paths!). Reject:
        // 1. Any non-sysroot module spoofing a reserved root (`Init`/`Std`/`Lean`/`Lake`), AND
        // 2. Any non-sysroot module (including `TautAuditSpec` and transitive user imports) that
        //    registers ANY parser, notation, macro, term-elaborator, or command-elaborator entry!
        // IMPORTANT: Use a raw multiline string so Lean 4 layout indentation is preserved verbatim
        // (Rust's `\`-newline continuation strips leading whitespace and would collapse blocks!).
        check_lean.push_str(r#"open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let sysroot ← Lean.findSysroot (← IO.appPath).toString
  let sysLibReal ← IO.FS.realPath (sysroot / "lib" / "lean")
  let sysComps := sysLibReal.components
  for h : idx in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[idx]
    let oleanPath ← Lean.findOLean m
    let oleanReal ← IO.FS.realPath oleanPath
    let modComps := oleanReal.components
    let inSysroot := sysComps.length <= modComps.length && modComps.take sysComps.length == sysComps
    if !inSysroot then
      let root := m.getRoot
      if root == `Init || root == `Std || root == `Lean || root == `Lake then
        throwError s!"module `{m}` spoofs reserved stdlib namespace from untrusted path `{oleanReal}`"
      let pEnt := Parser.parserExtension.ext.getModuleEntries env idx
      let mEnt := Elab.macroAttribute.ext.ext.getModuleEntries env idx
      let tEnt := Elab.Term.termElabAttribute.ext.ext.getModuleEntries env idx
      let cEnt := Elab.Command.commandElabAttribute.ext.ext.getModuleEntries env idx
      if !pEnt.isEmpty || !mEnt.isEmpty || !tEnt.isEmpty || !cEnt.isEmpty then
        throwError s!"module `{m}` exports forbidden syntax/notation/macro/elab extensions"
"#);
        if !expected_kernel_checks.is_empty() {
            check_lean.push_str("namespace __TautLean4KernelAudit\n");
            check_lean.push_str("set_option linter.unusedVariables false\n");
            if has_module_ns {
                check_lean.push_str(&format!("open {}\n", manifest.module_name));
            }
            for (i, (_obl_id, thm_ref, prop_ty)) in expected_kernel_checks.iter().enumerate() {
                check_lean.push_str(&format!(
                    "private theorem __audit_obl_{} : ({}) := @{}\n#print axioms {}\n",
                    i, prop_ty, thm_ref, thm_ref
                ));
            }
            check_lean.push_str("end __TautLean4KernelAudit\n");
        }
        fs::write(&check_tmp_path, &check_lean).map_err(|e| {
            format!(
                "failed to write temporary Lean 4 audit harness `{}`: {}",
                check_tmp_path.display(),
                e
            )
        })?;

        let sep = if cfg!(windows) { ";" } else { ":" };
        let mut lean_path_entries: Vec<String> = vec![tmp_dir.display().to_string()];
        if let Ok(canon_dir) = dir.canonicalize() {
            lean_path_entries.push(canon_dir.display().to_string());
        }
        if let Ok(existing) = std::env::var("LEAN_PATH")
            && !existing.is_empty()
        {
            lean_path_entries.push(existing);
        }
        let combined_lean_path = lean_path_entries.join(sep);

        let effective_lean_bin = super::worker::resolve_lean_bin_for_spawn(lean_bin);
        let compile_spec_res = std::process::Command::new(&effective_lean_bin)
            .arg("--root")
            .arg(&tmp_dir)
            .arg("-o")
            .arg(&spec_olean_path)
            .arg(&spec_tmp_path)
            .env("LEAN_PATH", &combined_lean_path)
            .output();

        let run_res = match compile_spec_res {
            Ok(out) if !out.status.success() => Ok(out),
            Ok(_) => std::process::Command::new(&effective_lean_bin)
                .arg("--root")
                .arg(&tmp_dir)
                .arg(&check_tmp_path)
                .env("LEAN_PATH", &combined_lean_path)
                .output(),
            Err(e) => Err(e),
        };

        match run_res {
            Ok(out) => {
                solver_name = "lean4-kernel".to_string();
                let stdout = String::from_utf8_lossy(&out.stdout);
                let stderr = String::from_utf8_lossy(&out.stderr);
                if !out.status.success() {
                    verified = 0;
                    failed.push(format!(
                        "lean4 kernel rejected `{}`:\nstdout:\n{}\nstderr:\n{}",
                        manifest.spec_file, stdout, stderr
                    ));
                } else if !expected_kernel_checks.is_empty() {
                    let (per_thm, parse_errs) = parse_lean4_print_axioms_per_theorem(&stdout);
                    failed.extend(parse_errs);
                    for (thm_k, audit) in &per_thm {
                        theorem_axioms.insert(thm_k.clone(), audit.clone());
                    }
                    for (obl_id, thm_ref, _) in &expected_kernel_checks {
                        let canon = canonicalize_lean_axiom_thm_name(thm_ref);
                        if !per_thm
                            .get(&canon)
                            .is_some_and(|a| a.state == crate::diag::LeanReceiptState::Verified)
                        {
                            failed.push(format!(
                                "{}: lean4 kernel `#print axioms` did not certify `{}`",
                                obl_id, thm_ref
                            ));
                        }
                    }
                    if !failed.is_empty() {
                        verified = 0;
                    }
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound && !require_kernel => {
                // `lean` is absent from PATH and caller did not require kernel replay;
                // explicitly label as `lean4-static-auditor` (never `lean4-kernel`).
            }
            Err(e) => {
                // Fail closed on any non-NotFound kernel launch error (permission denied,
                // exec format error, broken shim, I/O error) OR whenever `require_kernel` is set.
                return Err(format!(
                    "failed to launch Lean 4 kernel (`{}`) for `{}`: {}",
                    lean_bin.to_string_lossy(),
                    manifest.spec_file,
                    e
                ));
            }
        }
    }

    let lean_state = if total == 0 {
        if static_hit_sorry {
            crate::diag::LeanReceiptState::Pending
        } else if static_hit_external {
            crate::diag::LeanReceiptState::ExternalAssumptions
        } else {
            crate::diag::LeanReceiptState::NotGenerated
        }
    } else if static_hit_sorry || theorem_axioms.values().any(|a| a.uses_sorry) {
        crate::diag::LeanReceiptState::Pending
    } else if static_hit_external
        || theorem_axioms
            .values()
            .any(|a| a.state == crate::diag::LeanReceiptState::ExternalAssumptions)
    {
        crate::diag::LeanReceiptState::ExternalAssumptions
    } else if failed.is_empty() && verified == total && solver_name == "lean4-kernel" {
        crate::diag::LeanReceiptState::Verified
    } else {
        crate::diag::LeanReceiptState::Pending
    };

    Ok(ProofAuditReport {
        solver: solver_name,
        total,
        verified,
        failed: failed.clone(),
        ok: failed.is_empty(),
        lean_state,
        theorem_axioms,
    })
}

/// Canonicalizes a Lean 4 qualified theorem name to match Lean 4's `Name.toString` printing in
/// `#print axioms` WITHOUT collapsing distinct component boundaries:
/// - Strips `«` / `»` ONLY on a single plain-identifier component (e.g. `M.«where»` -> `M.where`).
/// - Preserves `«...»` intact on any component containing dots, brackets, whitespace, or quotes
///   (so `M.«a.b»` != `M.a.b` and `M.«A].b»` != `M.«A]».b`!).
pub fn canonicalize_lean_axiom_thm_name(s: &str) -> String {
    let mut parts: Vec<&str> = Vec::new();
    let mut in_g = false;
    let mut start = 0usize;
    let mut i = 0usize;
    while i < s.len() {
        if s[i..].starts_with('«') {
            in_g = true;
            i += '«'.len_utf8();
        } else if s[i..].starts_with('»') {
            in_g = false;
            i += '»'.len_utf8();
        } else if !in_g && s.as_bytes()[i] == b'.' {
            parts.push(&s[start..i]);
            i += 1;
            start = i;
        } else {
            i += s[i..].chars().next().map_or(1, char::len_utf8);
        }
    }
    parts.push(&s[start..]);
    let mut out = String::with_capacity(s.len());
    for (idx, comp) in parts.into_iter().enumerate() {
        if idx > 0 {
            out.push('.');
        }
        if let Some(inner) = comp.strip_prefix('«').and_then(|r| r.strip_suffix('»'))
            && !inner.is_empty()
            && (inner.as_bytes()[0].is_ascii_alphabetic() || inner.as_bytes()[0] == b'_')
            && inner
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'\'')
        {
            out.push_str(inner);
        } else {
            out.push_str(comp);
        }
    }
    out
}

/// Finds the LAST occurrence of `' depends on axioms: [` strictly OUTSIDE `«...»` guillemets,
/// so an escaped theorem name like `'M.«x' depends on axioms: [»' does not depend on any axioms`
/// can NEVER spoof an open axiom list!
fn find_axiom_list_marker_outside_guillemets(line: &str) -> Option<usize> {
    const MARKER: &str = "' depends on axioms: [";
    let mut in_g = false;
    let mut found = None;
    let mut i = 0usize;
    while i < line.len() {
        if line[i..].starts_with('«') {
            in_g = true;
            i += '«'.len_utf8();
        } else if line[i..].starts_with('»') {
            in_g = false;
            i += '»'.len_utf8();
        } else {
            if !in_g && line[i..].starts_with(MARKER) {
                found = Some(i);
            }
            i += line[i..].chars().next().map_or(1, char::len_utf8);
        }
    }
    found
}

/// Strictly parses Lean 4 `#print axioms` stdout lines into an exact per-theorem
/// `TheoremAxiomAudit` map (recording every core and extra axiom per theorem, classifying
/// `sorryAx` as `Pending`, compiler-trust/custom axioms as `ExternalAssumptions`, and
/// standard-core-only theorems as `Verified`), plus fail-closed audit errors.
pub fn parse_lean4_print_axioms_per_theorem(
    stdout: &str,
) -> (BTreeMap<String, crate::diag::TheoremAxiomAudit>, Vec<String>) {
    let mut per_thm: BTreeMap<String, crate::diag::TheoremAxiomAudit> = BTreeMap::new();
    let mut failed: Vec<String> = Vec::new();
    let mut normalized_lines: Vec<String> = Vec::new();
    for raw_line in stdout.lines() {
        let trimmed = raw_line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let prev_open_axioms = normalized_lines.last().is_some_and(|last| {
            last.starts_with('\'')
                && !last.ends_with("' does not depend on any axioms")
                && find_axiom_list_marker_outside_guillemets(last)
                    .is_some_and(|pos| pos > 1 && !last[pos..].contains(']'))
        });
        if prev_open_axioms {
            let last = normalized_lines.last_mut().unwrap();
            last.push(' ');
            last.push_str(trimmed);
        } else {
            normalized_lines.push(trimmed.to_string());
        }
    }
    for trimmed in &normalized_lines {
        if let Some(thm) = trimmed
            .strip_prefix('\'')
            .and_then(|s| s.strip_suffix("' does not depend on any axioms"))
        {
            if thm.is_empty() {
                failed.push(format!(
                    "lean4 kernel axiom audit saw empty theorem name in `{}`",
                    trimmed
                ));
            } else {
                let canon = canonicalize_lean_axiom_thm_name(thm);
                per_thm.insert(
                    canon.clone(),
                    crate::diag::TheoremAxiomAudit::from_axioms(canon, Vec::new()),
                );
            }
        } else if trimmed.starts_with('\'')
            && let Some(split_pos) = find_axiom_list_marker_outside_guillemets(trimmed)
            && split_pos > 1
        {
            let thm = &trimmed[1..split_pos];
            let after_bracket = &trimmed[split_pos + "' depends on axioms: [".len()..];
            let Some(ax_body) = after_bracket.strip_suffix(']') else {
                failed.push(format!(
                    "lean4 kernel axiom audit saw unclosed/malformed axiom list: `{}`",
                    trimmed
                ));
                continue;
            };
            if ax_body.contains('[') || ax_body.contains(']') || ax_body.trim().is_empty() {
                failed.push(format!(
                    "lean4 kernel axiom audit saw empty or malformed bracketed axiom list: `{}`",
                    trimmed
                ));
                continue;
            }
            let mut has_empty_entry = false;
            let mut raw_axioms: Vec<String> = Vec::new();
            for raw_item in ax_body.split(',') {
                let a = raw_item.trim();
                if a.is_empty() {
                    has_empty_entry = true;
                } else {
                    raw_axioms.push(a.to_string());
                }
            }
            if has_empty_entry {
                failed.push(format!(
                    "lean4 kernel axiom audit saw empty axiom entry in `{}`",
                    trimmed
                ));
            } else {
                let canon = canonicalize_lean_axiom_thm_name(thm);
                let audit = crate::diag::TheoremAxiomAudit::from_axioms(canon.clone(), raw_axioms);
                if !audit.extra_axioms.is_empty() {
                    failed.push(format!(
                        "lean4 kernel axiom audit rejected `{}`: forbidden axiom(s) [{}]",
                        thm,
                        audit.extra_axioms.join(", ")
                    ));
                }
                per_thm.insert(canon, audit);
            }
        } else if trimmed.contains("depends on axioms")
            || trimmed.contains("does not depend on any axioms")
        {
            failed.push(format!(
                "lean4 kernel axiom audit could not parse malformed axiom output: `{}`",
                trimmed
            ));
        }
    }
    (per_thm, failed)
}

/// Strictly parses Lean 4 `#print axioms` stdout lines (handling multi-line wrapped axiom lists
/// even when theorem names contain `]` or `'`, ignoring guillemet-escaped interiors, and failing
/// closed on ANY empty/malformed/unclosed axiom list or forbidden axiom dependency).
/// Returns `(certified_theorems, allowed_axioms_used, errors)`.
pub fn parse_lean4_print_axioms_detailed(
    stdout: &str,
) -> (BTreeSet<String>, BTreeSet<String>, Vec<String>) {
    let (per_thm, failed) = parse_lean4_print_axioms_per_theorem(stdout);
    let mut clean_thms: BTreeSet<String> = BTreeSet::new();
    let mut used_axioms: BTreeSet<String> = BTreeSet::new();
    for (thm, audit) in per_thm {
        if audit.state == crate::diag::LeanReceiptState::Verified {
            clean_thms.insert(thm);
            for a in audit.standard_axioms {
                used_axioms.insert(a);
            }
        }
    }
    (clean_thms, used_axioms, failed)
}

#[cfg(test)]
pub(super) fn parse_lean4_print_axioms_stdout(stdout: &str) -> (BTreeSet<String>, Vec<String>) {
    let (clean_thms, _used_axioms, failed) = parse_lean4_print_axioms_detailed(stdout);
    (clean_thms, failed)
}

/// Invokes the live Lean 4 kernel (`#print axioms <thm>`) on a `.lean` file and returns the exact
/// per-theorem `TheoremAxiomAudit` map (including `sorryAx`, `Lean.ofReduceBool`,
/// `Lean.trustCompiler`, and custom `axiom`s for negative-control auditing).
/// Rejects forbidden meta-imports and syntax-hijack commands before running `lean`.
#[cfg(not(target_arch = "wasm32"))]
pub fn audit_lean4_file_axioms_live(
    lean_path: &Path,
    theorems: &[String],
    lean_bin: Option<&std::ffi::OsStr>,
) -> Result<BTreeMap<String, crate::diag::TheoremAxiomAudit>, String> {
    let lean_src = fs::read_to_string(lean_path)
        .map_err(|e| format!("failed to read `{}`: {}", lean_path.display(), e))?;
    let stripped = strip_lean_comments_ex(&lean_src, true);
    if let Some(bad_interp) = contains_forbidden_lean_interpolator_or_meta_import(&stripped) {
        return Err(format!(
            "`{}` contains disallowed Lean 4 meta/interpolation construct `{}`",
            lean_path.display(),
            bad_interp
        ));
    }
    if let Some(bad_cmd) = contains_forbidden_lean_syntax_command(&stripped) {
        return Err(format!(
            "`{}` contains forbidden syntax/notation command `{}`",
            lean_path.display(),
            bad_cmd
        ));
    }
    let mut script = lean_src;
    script.push('\n');
    for thm in theorems {
        let clean = thm.trim();
        if !clean.is_empty() {
            script.push_str(&format!("#print axioms {}\n", clean));
        }
    }

    let sep = if cfg!(windows) { ";" } else { ":" };
    let mut lean_path_entries: Vec<String> = Vec::new();
    if let Some(parent) = lean_path.parent()
        && let Ok(canon) = parent.canonicalize()
    {
        lean_path_entries.push(canon.display().to_string());
    }
    if let Ok(existing) = std::env::var("LEAN_PATH")
        && !existing.is_empty()
    {
        lean_path_entries.push(existing);
    }
    let lp_joined = if lean_path_entries.is_empty() {
        None
    } else {
        Some(lean_path_entries.join(sep))
    };

    // Prefer a persistent work_dir (enclosing lean-toolchain dir or parent dir) so multiple
    // live axiom audits share a single warm resident Lean 4 worker cleanly!
    let work_dir_opt = lean_path.parent();
    let res = super::worker::check_lean4_source_auto(
        &script,
        lean_bin,
        lp_joined.as_deref(),
        work_dir_opt,
    )
    .map_err(|e| format!("failed to run Lean 4 on `{}`: {}", lean_path.display(), e))?;
    if !res.ok {
        return Err(format!(
            "Lean 4 rejected `{}`:\nstdout:\n{}\nstderr:\n{}",
            lean_path.display(),
            res.stdout.trim(),
            res.stderr.trim()
        ));
    }
    let (per_thm, _errs) = parse_lean4_print_axioms_per_theorem(&res.stdout);
    Ok(per_thm)
}

#[cfg(target_arch = "wasm32")]
pub fn audit_lean4_file_axioms_live(
    _lean_path: &Path,
    _theorems: &[String],
    _lean_bin: Option<&std::ffi::OsStr>,
) -> Result<BTreeMap<String, crate::diag::TheoremAxiomAudit>, String> {
    Err("live Lean 4 axiom audit is unavailable on wasm32".to_string())
}
