#!/usr/bin/env python3
"""Reusable migration tool for Taut `D-76` chained syntax convergence:
  - `wrapping { x as T }` -> `x.wrapping_as(T)` (or preserves `wrapping { ... }` when arithmetic is present)
  - `x as T` -> `x.as(T)` (parenthesizing unary `-`/`!`/`~` operands; skips `import ... as ...`, comments, strings)
  - `await expr` -> `expr.await` (skipping already-postfix `.await`)
  - Reports legacy `x as? T` sites (whose return type changes `Result[T, Text]` -> `Option[T]`)

Usage:
  python3 scripts/migrate_chained_syntax.py [--check | --dry-run] [--report-try-cast] <file-or-dir>...
"""

from __future__ import annotations

import argparse
import dataclasses
import pathlib
import re
import subprocess
import sys
from typing import Dict, List, Optional, Tuple


@dataclasses.dataclass
class Tok:
    kind: str  # "ws", "nl", "comment", "str", "ident", "num", "punct"
    text: str
    start: int
    end: int


MULTI_PUNCT = (
    "...", "..=", "..", "??", "::", "=>", "==", "!=", "<=", ">=",
    "&&", "||", "++", "<<", ">>", "+=", "-=", "*=", "/=", "%=",
    "&=", "|=", "^=", "<<=", ">>=",
)


def tokenize(src: str) -> List[Tok]:
    out: List[Tok] = []
    i = 0
    n = len(src)
    while i < n:
        ch = src[i]
        # Newline
        if ch == "\n":
            out.append(Tok("nl", "\n", i, i + 1))
            i += 1
            continue
        # Horizontal whitespace
        if ch in " \t\r":
            j = i + 1
            while j < n and src[j] in " \t\r":
                j += 1
            out.append(Tok("ws", src[i:j], i, j))
            i = j
            continue
        # Line comment
        if ch == "/" and i + 1 < n and src[i + 1] == "/":
            j = i + 2
            while j < n and src[j] != "\n":
                j += 1
            out.append(Tok("comment", src[i:j], i, j))
            i = j
            continue
        # Block comment (nested)
        if ch == "/" and i + 1 < n and src[i + 1] == "*":
            depth = 1
            j = i + 2
            while j < n and depth > 0:
                if src[j] == "/" and j + 1 < n and src[j + 1] == "*":
                    depth += 1
                    j += 2
                elif src[j] == "*" and j + 1 < n and src[j + 1] == "/":
                    depth -= 1
                    j += 2
                else:
                    j += 1
            out.append(Tok("comment", src[i:j], i, j))
            i = j
            continue
        # Prefixed strings / byte literals: c"...", b"...", f"...", r"...", b'x'
        if ch in "cbfr" and i + 1 < n and src[i + 1] in ("\"", "'"):
            q = src[i + 1]
            if q == "\"" and src[i + 1 : i + 4] == "\"\"\"":
                j = i + 4
                while j < n and src[j : j + 3] != "\"\"\"":
                    if src[j] == "\\" and j + 1 < n:
                        j += 2
                    else:
                        j += 1
                j = min(n, j + 3)
                out.append(Tok("str", src[i:j], i, j))
                i = j
                continue
            j = i + 2
            while j < n and src[j] != q:
                if src[j] == "\\" and j + 1 < n:
                    j += 2
                else:
                    j += 1
            j = min(n, j + 1)
            out.append(Tok("str", src[i:j], i, j))
            i = j
            continue
        # Regular or triple-quoted string
        if ch == "\"":
            if src[i : i + 3] == "\"\"\"":
                j = i + 3
                while j < n and src[j : j + 3] != "\"\"\"":
                    if src[j] == "\\" and j + 1 < n:
                        j += 2
                    else:
                        j += 1
                j = min(n, j + 3)
                out.append(Tok("str", src[i:j], i, j))
                i = j
                continue
            j = i + 1
            while j < n and src[j] != "\"":
                if src[j] == "\\" and j + 1 < n:
                    j += 2
                else:
                    j += 1
            j = min(n, j + 1)
            out.append(Tok("str", src[i:j], i, j))
            i = j
            continue
        # Char / label literal `'x'` or `'outer`
        if ch == "'":
            j = i + 1
            if j < n and src[j] == "\\":
                j += 2
                if j < n and src[j] == "'":
                    j += 1
                out.append(Tok("str", src[i:j], i, j))
                i = j
                continue
            if j + 1 < n and src[j + 1] == "'":
                out.append(Tok("str", src[i : j + 2], i, j + 2))
                i = j + 2
                continue
            while j < n and (src[j].isalnum() or src[j] == "_"):
                j += 1
            out.append(Tok("ident", src[i:j], i, j))
            i = j
            continue
        # Identifier / keyword
        if ch.isalpha() or ch == "_":
            j = i + 1
            while j < n and (src[j].isalnum() or src[j] == "_"):
                j += 1
            out.append(Tok("ident", src[i:j], i, j))
            i = j
            continue
        # Number (including hex/bin/oct, float, and type suffix like 42u8)
        if ch.isdigit():
            j = i + 1
            if ch == "0" and j < n and src[j] in "xXbBoO":
                j += 1
            while j < n and (src[j].isalnum() or src[j] == "_"):
                j += 1
            if (
                j + 1 < n
                and src[j] == "."
                and src[j + 1].isdigit()
                and not src[i:j].lower().startswith(("0x", "0b", "0o"))
            ):
                j += 1
                while j < n and (src[j].isalnum() or src[j] == "_"):
                    j += 1
                if j < n and src[j] in "+-" and src[j - 1] in "eE":
                    j += 1
                    while j < n and (src[j].isalnum() or src[j] == "_"):
                        j += 1
            out.append(Tok("num", src[i:j], i, j))
            i = j
            continue
        # Multi-character punctuation
        matched = False
        for mp in MULTI_PUNCT:
            if src.startswith(mp, i):
                out.append(Tok("punct", mp, i, i + len(mp)))
                i += len(mp)
                matched = True
                break
        if matched:
            continue
        out.append(Tok("punct", ch, i, i + 1))
        i += 1
    return out


def is_trivia(t: Tok) -> bool:
    return t.kind in ("ws", "nl", "comment")


def next_sig(toks: List[Tok], idx: int) -> Optional[int]:
    i = idx + 1
    while i < len(toks) and is_trivia(toks[i]):
        i += 1
    return i if i < len(toks) else None


def prev_sig(toks: List[Tok], idx: int) -> Optional[int]:
    i = idx - 1
    while i >= 0 and is_trivia(toks[i]):
        i -= 1
    return i if i >= 0 else None


def next_sig_same_line(toks: List[Tok], idx: int) -> Optional[int]:
    i = idx + 1
    while i < len(toks):
        if toks[i].kind == "nl":
            return None
        if not is_trivia(toks[i]):
            return i
        i += 1
    return None


def find_matching_close(toks: List[Tok], open_idx: int) -> Optional[int]:
    open_ch = toks[open_idx].text
    close_ch = {"(": ")", "[": "]", "{": "}"}[open_ch]
    depth = 1
    i = open_idx + 1
    while i < len(toks):
        if toks[i].kind == "punct":
            if toks[i].text == open_ch:
                depth += 1
            elif toks[i].text == close_ch:
                depth -= 1
                if depth == 0:
                    return i
        i += 1
    return None


def find_matching_open(toks: List[Tok], close_idx: int) -> Optional[int]:
    close_ch = toks[close_idx].text
    open_ch = {")": "(", "]": "[", "}": "{"}[close_ch]
    depth = 1
    i = close_idx - 1
    while i >= 0:
        if toks[i].kind == "punct":
            if toks[i].text == close_ch:
                depth += 1
            elif toks[i].text == open_ch:
                depth -= 1
                if depth == 0:
                    return i
        i -= 1
    return None


def parse_type_end(toks: List[Tok], start_idx: int) -> Optional[int]:
    """Given token index of start of a Taut TypeExpr, returns inclusive end token index."""
    if start_idx >= len(toks):
        return None
    t = toks[start_idx]
    if t.kind == "ident" and t.text == "dyn":
        nxt = next_sig(toks, start_idx)
        return parse_type_end(toks, nxt) if nxt is not None else None
    if t.kind == "punct" and t.text in ("[", "("):
        return find_matching_close(toks, start_idx)
    if t.kind != "ident":
        return None
    cur = start_idx
    # Qualified type path `mod.Type`
    while True:
        nxt = next_sig_same_line(toks, cur)
        if nxt is not None and toks[nxt].kind == "punct" and toks[nxt].text == ".":
            seg = next_sig_same_line(toks, nxt)
            if seg is not None and toks[seg].kind == "ident":
                cur = seg
                continue
        break
    # Optional generic args `Type[A, B]`
    nxt = next_sig_same_line(toks, cur)
    if nxt is not None and toks[nxt].kind == "punct" and toks[nxt].text == "[":
        close = find_matching_close(toks, nxt)
        if close is None:
            return None
        cur = close
    return cur


def find_cast_lhs_start(toks: List[Tok], as_idx: int) -> Optional[Tuple[int, bool]]:
    """Finds the start token index of the unary/postfix LHS expression before `as`,
    returning `(start_idx, has_leading_unary_op)`.
    """
    end_idx = prev_sig(toks, as_idx)
    if end_idx is None:
        return None
    cur = end_idx
    # Walk backward across postfix chain: `)`, `]`, `?`, `.field`, `.0`, `ident`, `num`, `str`, `}`
    while True:
        t = toks[cur]
        if t.kind == "punct" and t.text in (")", "]"):
            op = find_matching_open(toks, cur)
            if op is None:
                return None
            cur = op
            p = prev_sig(toks, cur)
            if p is not None and (
                toks[p].kind in ("ident", "num")
                or (toks[p].kind == "punct" and toks[p].text in (")", "]", "?"))
            ):
                # Could be call/index/generic-inst like `f(x)`, `a[i]`, `.as(T)`, `arr[0]`
                # Make sure previous ident is NOT a keyword that starts a statement/control-flow
                if toks[p].kind == "ident" and toks[p].text in (
                    "return", "if", "while", "for", "in", "match", "else", "let", "var",
                    "assert", "requires", "ensures", "where", "as", "await",
                ):
                    break
                cur = p
                continue
            break
        elif t.kind == "punct" and t.text == "?":
            p = prev_sig(toks, cur)
            if p is None:
                return None
            cur = p
            continue
        elif t.kind in ("ident", "num", "str"):
            p = prev_sig(toks, cur)
            if p is not None and toks[p].kind == "punct" and toks[p].text == ".":
                p2 = prev_sig(toks, p)
                if p2 is not None:
                    cur = p2
                    continue
            break
        elif t.kind == "punct" and t.text == "}":
            op = find_matching_open(toks, cur)
            if op is None:
                return None
            cur = op
            p = prev_sig(toks, cur)
            if p is not None and toks[p].kind == "ident" and toks[p].text in ("wrapping", "unsafe", "comptime"):
                cur = p
            break
        else:
            return None

    # Check for prefix unary operators `-`, `!`, `~` immediately preceding `cur`
    has_unary = False
    while True:
        p = prev_sig(toks, cur)
        if p is None or toks[p].kind != "punct" or toks[p].text not in ("-", "!", "~"):
            break
        # Distinguish unary `-` from binary `-`!
        # Unary `-` occurs when the token before `-` is None or an operator/delimiter/keyword.
        pp = prev_sig(toks, p)
        is_unary = False
        if toks[p].text in ("!", "~"):
            is_unary = True
        elif pp is None:
            is_unary = True
        elif toks[pp].kind == "punct" and toks[pp].text not in (")", "]", "}", "?"):
            is_unary = True
        elif toks[pp].kind == "ident" and toks[pp].text in (
            "return", "if", "else", "while", "in", "match", "assert",
            "requires", "ensures", "where", "let", "var", "break",
        ):
            is_unary = True
        if is_unary:
            cur = p
            has_unary = True
        else:
            break
    return (cur, has_unary)


def compute_import_as_indices(toks: List[Tok]) -> set[int]:
    """Marks every `as` token belonging to an `import` declaration so it is NEVER rewritten."""
    skip: set[int] = set()
    i = 0
    n = len(toks)
    while i < n:
        if toks[i].kind == "ident" and toks[i].text == "import":
            # Scan until end of line (or matching `}` if braced selective import)
            j = i + 1
            brace_depth = 0
            while j < n:
                if toks[j].kind == "punct" and toks[j].text == "{":
                    brace_depth += 1
                elif toks[j].kind == "punct" and toks[j].text == "}":
                    brace_depth = max(0, brace_depth - 1)
                elif toks[j].kind == "nl" and brace_depth == 0:
                    break
                elif toks[j].kind == "ident" and toks[j].text == "as":
                    skip.add(j)
                j += 1
            i = j
            continue
        i += 1
    return skip


def compute_wrapping_ranges(toks: List[Tok]) -> List[Tuple[int, int, int]]:
    """Returns `(wrapping_kw_idx, lbrace_idx, rbrace_idx)` for every `wrapping { ... }` block."""
    ranges: List[Tuple[int, int, int]] = []
    for i, t in enumerate(toks):
        if t.kind == "ident" and t.text == "wrapping":
            nxt = next_sig(toks, i)
            if nxt is not None and toks[nxt].kind == "punct" and toks[nxt].text == "{":
                close = find_matching_close(toks, nxt)
                if close is not None:
                    ranges.append((i, nxt, close))
    return ranges


def has_wrapping_sensitive_arith(toks: List[Tok], start_idx: int, end_idx: int) -> bool:
    """Returns True if tokens in `[start_idx, end_idx]` contain `+`, `-`, `*`, `<<`, `>>`,
    `+=`, `-=`, `*=` that rely on `wrapping { ... }` semantics (ignoring unary `-` on literal).
    """
    for i in range(start_idx, end_idx + 1):
        t = toks[i]
        if t.kind == "punct" and t.text in ("+", "*", "<<", ">>", "+=", "-=", "*="):
            return True
        if t.kind == "punct" and t.text == "-":
            # Unary minus on a non-literal still overflows on i64::MIN; only allow `-123` literal
            nxt = next_sig(toks, i)
            pp = prev_sig(toks, i)
            is_neg_lit = (
                nxt is not None
                and toks[nxt].kind == "num"
                and (pp is None or pp < start_idx or toks[pp].text in ("(", "[", ",", "="))
            )
            if not is_neg_lit:
                return True
    return False


def migrate_casts_once(src: str, report_try_casts: List[Tuple[int, str]]) -> Tuple[str, bool]:
    toks = tokenize(src)
    import_as = compute_import_as_indices(toks)
    wrap_ranges = compute_wrapping_ranges(toks)

    def enclosing_wrapping(idx: int) -> Optional[Tuple[int, int, int]]:
        best = None
        for r in wrap_ranges:
            if r[1] < idx < r[2]:
                if best is None or (r[2] - r[1]) < (best[2] - best[1]):
                    best = r
        return best

    for idx, t in enumerate(toks):
        if t.kind != "ident" or t.text != "as":
            continue
        if idx in import_as:
            continue
        p = prev_sig(toks, idx)
        if p is not None and toks[p].kind == "punct" and toks[p].text == ".":
            continue  # already chained `.as(...)` / `.as?(...)` / `.as!(...)`
        nxt = next_sig_same_line(toks, idx)
        if nxt is None:
            continue
        # Legacy `x as? T`
        if toks[nxt].kind == "punct" and toks[nxt].text == "?":
            line_no = src.count("\n", 0, t.start) + 1
            line_start = src.rfind("\n", 0, t.start) + 1
            line_end = src.find("\n", t.end)
            if line_end == -1:
                line_end = len(src)
            report_try_casts.append((line_no, src[line_start:line_end].strip()))
            continue
        # Must be followed by a valid type start (uppercase ident, `dyn`, `[`, `(`, or qualified `mod.Type`)
        ty_start = nxt
        ty_end = parse_type_end(toks, ty_start)
        if ty_end is None:
            continue
        # Guard: type head must start with uppercase, `dyn`, `[`, or `(` (or `pkg.Upper`)
        ty_txt = src[toks[ty_start].start : toks[ty_end].end]
        head_seg = ty_txt.split("[")[0].split(".")[-1]
        if not (
            ty_txt.startswith(("dyn ", "[", "("))
            or (head_seg and head_seg[0].isupper())
        ):
            continue
        lhs_info = find_cast_lhs_start(toks, idx)
        if lhs_info is None:
            continue
        lhs_start_idx, has_unary = lhs_info
        lhs_end_idx = prev_sig(toks, idx)
        assert lhs_end_idx is not None
        lhs_txt = src[toks[lhs_start_idx].start : toks[lhs_end_idx].end]

        enc = enclosing_wrapping(idx)
        if enc is not None:
            w_kw, w_lb, w_rb = enc
            # Check if this cast is the SOLE expression inside `wrapping { LHS as T }`
            first_in = next_sig(toks, w_lb)
            after_ty = next_sig(toks, ty_end)
            if (
                first_in == lhs_start_idx
                and after_ty == w_rb
                and not has_wrapping_sensitive_arith(toks, lhs_start_idx, lhs_end_idx)
            ):
                wrapped_lhs = f"({lhs_txt})" if has_unary else lhs_txt
                repl = f"{wrapped_lhs}.wrapping_as({ty_txt})"
                new_src = src[: toks[w_kw].start] + repl + src[toks[w_rb].end :]
                return new_src, True
            method = ".wrapping_as"
        else:
            method = ".as"

        wrapped_lhs = f"({lhs_txt})" if has_unary else lhs_txt
        repl = f"{wrapped_lhs}{method}({ty_txt})"
        new_src = src[: toks[lhs_start_idx].start] + repl + src[toks[ty_end].end :]
        return new_src, True

    return src, False


def parse_await_operand_end(toks: List[Tok], start_idx: int) -> Optional[Tuple[int, bool]]:
    """Matches prefix `await <unary_or_postfix_expr>` and returns `(end_idx, needs_parens)`."""
    if start_idx >= len(toks):
        return None
    cur = start_idx
    needs_parens = False
    while cur < len(toks) and toks[cur].kind == "punct" and toks[cur].text in ("-", "!", "~"):
        needs_parens = True
        nxt = next_sig(toks, cur)
        if nxt is None:
            return None
        cur = nxt
    if cur >= len(toks):
        return None
    t = toks[cur]
    if t.kind in ("ident", "num", "str"):
        end = cur
    elif t.kind == "punct" and t.text in ("(", "[", "{"):
        cl = find_matching_close(toks, cur)
        if cl is None:
            return None
        end = cl
    else:
        return None

    # Extend through postfix chain: `(args)`, `[idx]`, `.field`, `?`, `.as(T)`, etc.
    while True:
        nxt = next_sig_same_line(toks, end)
        if nxt is None:
            break
        nt = toks[nxt]
        if nt.kind == "punct" and nt.text in ("(", "["):
            cl = find_matching_close(toks, nxt)
            if cl is None:
                break
            end = cl
        elif nt.kind == "punct" and nt.text == "?":
            end = nxt
        elif nt.kind == "punct" and nt.text == ".":
            f = next_sig_same_line(toks, nxt)
            if f is None:
                break
            if toks[f].kind == "ident" and toks[f].text == "as":
                after = next_sig_same_line(toks, f)
                if after is not None and toks[after].text in ("?", "!"):
                    after = next_sig_same_line(toks, after)
                if after is not None and toks[after].text == "(":
                    cl = find_matching_close(toks, after)
                    if cl is not None:
                        end = cl
                        continue
                break
            if toks[f].kind in ("ident", "num"):
                end = f
            else:
                break
        else:
            break
    return (end, needs_parens)


def migrate_awaits_once(src: str) -> Tuple[str, bool]:
    toks = tokenize(src)
    for idx, t in enumerate(toks):
        if t.kind != "ident" or t.text != "await":
            continue
        p = prev_sig(toks, idx)
        if p is not None and toks[p].kind == "punct" and toks[p].text == ".":
            continue  # already postfix `.await`
        nxt = next_sig_same_line(toks, idx)
        if nxt is None:
            continue
        res = parse_await_operand_end(toks, nxt)
        if res is None:
            continue
        end_idx, needs_parens = res
        inner = src[toks[nxt].start : toks[end_idx].end]
        repl = f"({inner}).await" if needs_parens else f"{inner}.await"
        new_src = src[: t.start] + repl + src[toks[end_idx].end :]
        return new_src, True
    return src, False


def migrate_source(
    src: str, *, do_casts: bool = True, do_await: bool = True
) -> Tuple[str, int, int, List[Tuple[int, str]]]:
    cur = src
    cast_rewrites = 0
    await_rewrites = 0
    try_casts: List[Tuple[int, str]] = []
    if do_casts:
        for _ in range(10000):
            try_casts.clear()
            nxt, changed = migrate_casts_once(cur, try_casts)
            if not changed:
                break
            cur = nxt
            cast_rewrites += 1
    if do_await:
        for _ in range(10000):
            nxt, changed = migrate_awaits_once(cur)
            if not changed:
                break
            cur = nxt
            await_rewrites += 1
    return cur, cast_rewrites, await_rewrites, try_casts


def iter_taut_files(paths: List[str]) -> List[pathlib.Path]:
    files: List[pathlib.Path] = []
    for raw in paths:
        p = pathlib.Path(raw)
        if p.is_file():
            files.append(p)
        elif p.is_dir():
            for f in sorted(p.rglob("*.taut")):
                if any(part.startswith(".") or part == "target" for part in f.parts):
                    continue
                files.append(f)
    return files


FLOAT_TYPES = {"Float", "Float64", "Float32", "Float16", "BFloat16"}

RE_E0413 = re.compile(
    r"error\[E0413\]: unproved lossy or narrowing cast from `([^`]+)` to `([^`]+)` in `\.as\(([^)]+)\)`"
)
RE_E0413_WRAP = re.compile(
    r"error\[E0413\]: `\.wrapping_as\(([^)]+)\)` is only valid for two's-complement integer conversions \(got `([^`]+)` -> `([^`]+)`\)"
)
RE_LOC = re.compile(r"-->\s+(.+):(\d+):(\d+)")
RE_CARET = re.compile(r"^\s*\|\s*(\^+)\s*$")


def is_in_checkfree_fn(lines: List[str], line_no_1based: int) -> bool:
    """Heuristically checks whether the enclosing `fn` at `line_no_1based` has `@verify.checkfree`."""
    idx = min(line_no_1based - 1, len(lines) - 1)
    while idx >= 0:
        s = lines[idx].strip()
        if re.match(r"^(?:pub(?:\([^)]*\))?\s+)?(?:pure\s+)?(?:async\s+)?(?:unsafe\s+)?fn\b", s):
            j = idx - 1
            while j >= 0:
                prev = lines[j].strip()
                if not prev or prev.startswith("//"):
                    j -= 1
                    continue
                if prev.startswith("@"):
                    if "@verify.checkfree" in prev:
                        return True
                    j -= 1
                    continue
                break
            return False
        idx -= 1
    return False


def line_col_to_offset(src: str, line_1based: int, col_1based: int) -> Optional[int]:
    lines = src.splitlines(keepends=True)
    if line_1based < 1 or line_1based > len(lines):
        return None
    off = sum(len(l) for l in lines[: line_1based - 1])
    return off + max(0, col_1based - 1)


def find_cast_dot_in_span(
    src: str, start_off: int, end_off: Optional[int], dst_text: str, method_name: str = "as"
) -> Optional[int]:
    """Finds the byte offset of `.<method_name>(` belonging to the cast expression starting at `start_off`.
    When `end_off` is known (single-line caret span), selects the trailing `.<method_name>(` ending at `end_off`.
    Otherwise scans forward across balanced delimiters from `start_off`.
    """
    dst_norm = re.sub(r"\s+", "", dst_text)
    if end_off is not None and end_off <= len(src) and end_off > start_off:
        seg = src[start_off:end_off]
        toks = tokenize(seg)
        # Find the last closing `)` matching the trailing `.<method_name>(...)`
        close_idx = len(toks) - 1
        while close_idx >= 0 and is_trivia(toks[close_idx]):
            close_idx -= 1
        if close_idx >= 0 and toks[close_idx].kind == "punct" and toks[close_idx].text == ")":
            open_idx = find_matching_open(toks, close_idx)
            if open_idx is not None:
                kw_idx = prev_sig(toks, open_idx)
                if kw_idx is not None and toks[kw_idx].kind == "ident" and toks[kw_idx].text == method_name:
                    dot_idx = prev_sig(toks, kw_idx)
                    if dot_idx is not None and toks[dot_idx].kind == "punct" and toks[dot_idx].text == ".":
                        return start_off + toks[dot_idx].start

    # Multi-line / parenthesized-LHS fallback: tokenize from start_off and scan postfix chain.
    toks = tokenize(src[start_off : min(len(src), start_off + 2048)])
    depth = 0
    for i, t in enumerate(toks):
        if t.kind == "punct":
            if t.text in ("(", "[", "{"):
                depth += 1
            elif t.text in (")", "]", "}"):
                if depth > 0:
                    depth -= 1
                elif t.text != ")":
                    break
            elif depth == 0 and t.text == ".":
                kw = next_sig(toks, i)
                if kw is not None and toks[kw].kind == "ident" and toks[kw].text == method_name:
                    lp = next_sig(toks, kw)
                    if lp is not None and toks[lp].kind == "punct" and toks[lp].text == "(":
                        rp = find_matching_close(toks, lp)
                        if rp is not None:
                            inner = src[start_off + toks[lp].end : start_off + toks[rp].start]
                            if re.sub(r"\s+", "", inner) == dst_norm:
                                return start_off + t.start
    return None


def collect_check_targets(paths: List[str]) -> List[str]:
    targets: List[str] = []
    seen_dirs: set[str] = set()
    for raw in paths:
        p = pathlib.Path(raw)
        if p.is_file():
            targets.append(str(p))
            continue
        if not p.is_dir():
            continue
        for f in sorted(p.rglob("*.taut")):
            if any(part.startswith(".") or part == "target" for part in f.parts):
                continue
            # Treat standalone files under `examples/` and `*_test.taut` individually; group packages by dir
            if "examples" in f.parts or f.name.endswith("_test.taut"):
                targets.append(str(f))
            else:
                d = str(f.parent)
                if d not in seen_dirs:
                    seen_dirs.add(d)
                    targets.append(d)
    return targets


def fix_e0413_sites(
    taut_bin: str,
    paths: List[str],
    *,
    int_mode: str = "checked",
    dry_run: bool = False,
    target: Optional[str] = None,
) -> int:
    targets = collect_check_targets(paths)
    # Map resolved file path -> {(line, col, kind): (end_col_opt, src_ty, dst_ty, dst_expr)}
    sites_by_file: Dict[pathlib.Path, Dict[Tuple[int, int, str], Tuple[Optional[int], str, str, str]]] = {}

    for t in targets:
        cmd = [taut_bin, "check", t]
        if target:
            cmd.extend(["--target", target])
        proc = subprocess.run(
            cmd,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        lines = proc.stdout.splitlines()
        for i, ln in enumerate(lines):
            m = RE_E0413.search(ln)
            mw = None if m else RE_E0413_WRAP.search(ln)
            if (not m and not mw) or i + 1 >= len(lines):
                continue
            ml = RE_LOC.search(lines[i + 1])
            if not ml:
                continue
            fpath = pathlib.Path(ml.group(1)).resolve()
            lno = int(ml.group(2))
            col = int(ml.group(3))
            caret_len: Optional[int] = None
            for k in range(i + 2, min(len(lines), i + 6)):
                mc = RE_CARET.match(lines[k])
                if mc:
                    caret_len = len(mc.group(1))
                    break
            if m:
                sites_by_file.setdefault(fpath, {})[(lno, col, "as")] = (
                    caret_len,
                    m.group(1),
                    m.group(2),
                    m.group(3),
                )
            elif mw:
                sites_by_file.setdefault(fpath, {})[(lno, col, "wrapping_as")] = (
                    caret_len,
                    mw.group(2),
                    mw.group(3),
                    mw.group(1),
                )

    total_fixed = 0
    total_missed = 0
    modified_files = 0
    for fpath, site_map in sorted(sites_by_file.items()):
        if not fpath.exists():
            continue
        orig = fpath.read_text(encoding="utf-8")
        src_lines = orig.splitlines()
        edits: List[Tuple[int, int, str]] = []  # (start_off, end_off, replacement)
        for (lno, col, method_kind), (caret_len, src_ty, dst_ty, dst_expr) in site_map.items():
            start_off = line_col_to_offset(orig, lno, col)
            if start_off is None:
                total_missed += 1
                continue
            end_off = (start_off + caret_len) if caret_len is not None else None
            dot_off = find_cast_dot_in_span(orig, start_off, end_off, dst_expr, method_kind)
            prefix = f".{method_kind}("
            if dot_off is None or orig[dot_off : dot_off + len(prefix)] != prefix:
                total_missed += 1
                continue
            if method_kind == "wrapping_as":
                is_ptr_or_bool = any(
                    t.startswith(("Ptr[", "MutPtr[")) or t in ("CStr", "Bool", "Any")
                    for t in (src_ty, dst_ty)
                )
                repl = ".as(" if is_ptr_or_bool else ".as!("
            else:
                # D-76: `.wrapping_as` is strictly for two's-complement integer-to-integer casts ONLY.
                is_float_cast = src_ty in FLOAT_TYPES or dst_ty in FLOAT_TYPES
                use_wrapping = (
                    not is_float_cast
                    and (int_mode == "wrapping" or is_in_checkfree_fn(src_lines, lno))
                )
                repl = ".wrapping_as(" if use_wrapping else ".as!("
            edits.append((dot_off, dot_off + len(prefix), repl))

        if not edits:
            continue
        # Deduplicate by dot_off and apply from right to left
        dedup: Dict[int, Tuple[int, str]] = {}
        for s_off, e_off, repl in edits:
            dedup[s_off] = (e_off, repl)
        new_src = orig
        for s_off in sorted(dedup.keys(), reverse=True):
            e_off, repl = dedup[s_off]
            new_src = new_src[:s_off] + repl + new_src[e_off:]
            total_fixed += 1
        if new_src != orig:
            modified_files += 1
            if dry_run:
                print(f"[would-fix-e0413] {fpath} ({len(dedup)} site(s))")
            else:
                fpath.write_text(new_src, encoding="utf-8")

    print(
        f"E0413 fixer scanned {len(targets)} check target(s): "
        f"{total_fixed} cast(s) upgraded across {modified_files} file(s) (missed={total_missed})."
    )
    return 0 if total_missed == 0 else 1


def main() -> int:
    ap = argparse.ArgumentParser(description="Migrate legacy Taut `as`/`await` syntax to D-76 chained syntax.")
    ap.add_argument("paths", nargs="+", help="Files or directories containing `.taut` sources")
    ap.add_argument("--check", action="store_true", help="Exit non-zero if any file would change")
    ap.add_argument("--dry-run", action="store_true", help="Print changes without writing files")
    ap.add_argument("--report-try-cast", action="store_true", help="Print remaining legacy `x as? T` lines")
    ap.add_argument("--no-casts", action="store_true", help="Skip `as` cast migration")
    ap.add_argument("--no-await", action="store_true", help="Skip `await` migration")
    ap.add_argument(
        "--fix-e0413",
        metavar="TAUT_BIN",
        help="Run `<TAUT_BIN> check` and upgrade unproved `.as(T)` sites (float/checkfree -> `.wrapping_as(T)`, int -> `.as!(T)`)",
    )
    ap.add_argument(
        "--e0413-int-mode",
        choices=("checked", "wrapping"),
        default="checked",
        help="Replacement for unproved integer `.as(T)` outside `@verify.checkfree` (default: checked -> `.as!(T)`)",
    )
    ap.add_argument(
        "--target",
        metavar="TRIPLE",
        help="Optional `--target <triple>` forwarded to `<TAUT_BIN> check` during `--fix-e0413`",
    )
    args = ap.parse_args()

    if args.fix_e0413:
        return fix_e0413_sites(
            args.fix_e0413,
            args.paths,
            int_mode=args.e0413_int_mode,
            dry_run=args.dry_run or args.check,
            target=args.target,
        )

    files = iter_taut_files(args.paths)
    changed_files = 0
    total_casts = 0
    total_awaits = 0
    total_try_casts = 0

    for f in files:
        orig = f.read_text(encoding="utf-8")
        new_src, nc, na, tc = migrate_source(
            orig, do_casts=not args.no_casts, do_await=not args.no_await
        )
        if args.report_try_cast and tc:
            for ln, txt in tc:
                print(f"[try-cast] {f}:{ln}: {txt}")
        total_try_casts += len(tc)
        if new_src != orig:
            changed_files += 1
            total_casts += nc
            total_awaits += na
            if args.dry_run or args.check:
                print(f"[would-migrate] {f} (casts={nc}, awaits={na})")
            else:
                f.write_text(new_src, encoding="utf-8")

    print(
        f"Scanned {len(files)} file(s): {changed_files} modified "
        f"(casts={total_casts}, awaits={total_awaits}, legacy_as_q={total_try_casts})."
    )
    if args.check and changed_files > 0:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
