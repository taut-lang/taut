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
        } else if let Some(rest) = s.strip_prefix("linear ") {
            s = rest.trim_start();
        } else if let Some(rest) = s.strip_prefix("extern ") {
            s = rest.trim_start();
        } else {
            break;
        }
    }
    s.starts_with("fn ")
        || s.starts_with("fn[")
        || s.starts_with("impl ")
        || s.starts_with("impl[")
        || s.starts_with("interface ")
        || s.starts_with("record ")
        || s.starts_with("enum ")
        || s.starts_with("while ")
        || s.starts_with("for ")
        || s.starts_with("type ")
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
            let norm = normalize_space_before_lbrace(&normalize_header_line(trimmed));
            maybe_expand_semicolon_block(&norm)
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
            let extra_clause_indent = match pending_header_indent {
                Some(hdr_indent) if is_clause && base_indent == hdr_indent => 1,
                _ => 0,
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
                        }
                    } else if matches!(b, b'}' | b')' | b']') {
                        closes += 1;
                        if b == b'}' {
                            brace_closes += 1;
                        }
                    }
                }
                idx += 1;
            }
            indent = indent.saturating_add(opens).saturating_sub(closes);

            // Update declaration/loop header clause tracking:
            // - Entering a `fn`/`impl`/`record`/`enum`/`interface`/`while`/`for` line without a body `{`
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
}
