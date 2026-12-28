#!/usr/bin/env python3
"""Permanent CI static hygiene gate for the Taut repository.

Enforces orthogonal cleanliness invariants across stdlib, packages, apps,
examples, and documentation so regressions cannot silently re-enter the tree:

  1. Zero large constant lookup-table literals inside function bodies in `std/`
     (hoist to top-level `const` for zero-alloc immortal `.rodata`).
  2. Zero duplicate CRC32 / Adler-32 / SHA-256 / Base64 implementations outside
     their canonical `std/` modules (`std/encoding/compress.taut`,
     `std/crypto/crypto.taut`, `std/encoding/base64.taut`).
  3. Zero raw `tn_gpu_dispatch` calls outside `packages/taut-gpu/common/hal.taut`
     (use safe named-default `gpu_dispatch`).
  4. Zero O(N^2) `s = s ++ ...` string-concatenation loops in `std/` & `packages/`
     (use `buf_new`/`buf_push_str`/`buf_finish` or `TextBuilder`).
  5. Zero stale documentation caveats or drifted keyword-count claims in `site/`
     and top-level docs.
  6. Zero raw `list_pop_shrink(...)` calls outside `std/core/ops.taut` (use `.pop()`).
  7. Zero redundant float-literal `as Float32` casts (bidirectional narrow-float inference).
  8. Zero hardcoded `1179993927` GGUF magic outside `packages/taut-nn/gguf.taut` (`GGUF_MAGIC_LE`).
  9. Zero retired `@ghost`/`@bitfield`/`@bits`/`let _ =` syntax (`H9`).
  10. Canonical OOP builtins & `StdIntrinsic` firewall outside `std/` (`H10`).
  11. Zero duplicate FNV-1a / GPT-2 BPE tables outside canonical `packages/taut-ai/bpe/bpe.taut` (`H11`).
  12. Zero tracked compiled `.wasm` binary artifacts in Git (`H12`).
  13. Canonical stdlib OOP API discipline (`AGENTS.md` §3): zero retired procedural mirrors
      and zero top-level `pub fn <type>_new` free constructors for types defining `impl Type` (`H13`).
  14. Single authoritative decisions governance (`H14`): `docs/DECISIONS.md` exists, is referenced by
      `AGENTS.md`, and contains strictly finalized active decisions (zero comparisons/discussions/old proposals).
  15. Pure-Taut compiler modularity ratchet (`H15`): all production `packages/taut-compiler/**/*.taut` <= 1,450 LOC.
  16. Pure-Taut TCB kernel boundary (`H16`): `docs/THREAT_MODEL.md` + zero-escape `packages/taut-kernel/` checkers.
  17. Zero checked-in `.ll` files in Git (`H17`).
  18. Zero `.c` files under `std/` (`H18`).
  19. Wait-free Perceus drop lookup hot-path in `packages/taut-rt/core/perceus_core.taut` (`H19`).
  20. Pure-Taut Zero-C Perceus TLS bridge presence (`H20`).
  21. Zero undeclared stdlib ghost `@`-attributes (`H21`).
  22. 3-tier closed compiler enum exhaustiveness in `packages/taut-compiler/{verify,mir}/` (`H22`).
  23. Zero-Rust Pure-Taut repository hard invariant (`H23:zero-rust-pure-taut-repo`): strictly forbids
      `crates/`, `Cargo.toml`, `Cargo.lock`, `rust-toolchain*`, `.cargo/`, or any `*.rs` file anywhere in repo.
  24. Declarative 1-way module layering architecture DAG (`H24:arch-dag`): enforces `arch_dag.txt`
      (`forbid <from> -> <to>`, `forbid_cycles`, `exclude <prefix>`) across all production `.taut` packages.
"""
from __future__ import annotations

import os
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def iter_taut_files(*subdirs: str, exclude_prefixes: tuple[str, ...] = ()) -> list[Path]:
    out: list[Path] = []
    for sub in subdirs:
        base = ROOT / sub
        if not base.is_dir():
            continue
        for dp, _, fns in os.walk(base):
            for fn in sorted(fns):
                if not fn.endswith(".taut"):
                    continue
                p = Path(dp) / fn
                rel = p.relative_to(ROOT).as_posix()
                if any(rel.startswith(pref) for pref in exclude_prefixes):
                    continue
                out.append(p)
    return out


def strip_line_comments(text: str) -> str:
    return re.sub(r"//[^\n]*", "", text)


def check_duplicate_crypto_codec_tables(errors: list[str]) -> None:
    rules = [
        (
            "CRC32 polynomial",
            re.compile(r"\b(?:0x[Ee][Dd][Bb]88320|3988292384)\b"),
            {"std/encoding/compress/compress.taut", "std/freestanding/freestanding.taut"},
        ),
        (
            "Adler-32 modulus (65521)",
            re.compile(r"\b65521\b"),
            {"std/encoding/compress/compress.taut"},
        ),
        (
            "SHA-256 constant (0x6a09e667 / 0x428a2f98)",
            re.compile(r"\b(?:0x6[Aa]09[Ee]667|1779033703|0x428[Aa]2[Ff]98|1116352408)\b"),
            {"std/crypto/crypto.taut"},
        ),
        (
            "Base64 standard alphabet",
            re.compile(r"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789\+/"),
            {"std/encoding/base64/base64.taut"},
        ),
    ]
    for p in iter_taut_files("std", "packages", "apps", "examples", exclude_prefixes=("examples/bootstrap/",)):
        rel = p.relative_to(ROOT).as_posix()
        txt = strip_line_comments(p.read_text(encoding="utf-8"))
        for label, rx, allowed in rules:
            if rel in allowed:
                continue
            if rx.search(txt):
                errors.append(f"[H1:duplicate-codec] {rel}: duplicated {label} outside canonical {sorted(allowed)}")


def check_raw_gpu_dispatch(errors: list[str]) -> None:
    allowed = {"packages/taut-gpu/common/hal.taut"}
    rx = re.compile(r"\btn_gpu_dispatch\s*\(")
    for p in iter_taut_files("std", "packages", "apps", "examples"):
        rel = p.relative_to(ROOT).as_posix()
        if rel in allowed:
            continue
        txt = strip_line_comments(p.read_text(encoding="utf-8"))
        if rx.search(txt):
            errors.append(f"[H2:raw-gpu-dispatch] {rel}: raw `tn_gpu_dispatch(...)` outside packages/taut-gpu/common/hal.taut")


def check_hot_function_const_tables(errors: list[str]) -> None:
    """Reject large (>= 16-element) all-integer list literals inside `fn` bodies in `std/`."""
    # Match indented `[int, int, ...]` with >= 16 numeric items on lines starting with >= 4 spaces
    num_item = r"(?:-?(?:0x[0-9a-fA-F_]+|[0-9][0-9_]*)(?:[iu](?:8|16|32|64))?)"
    big_list_rx = re.compile(
        r"^( {4,})[^\n]*=\s*\[\s*" + num_item + r"(?:\s*,\s*" + num_item + r"){15,}\s*,?\s*\]",
        re.M,
    )
    for p in iter_taut_files("std"):
        rel = p.relative_to(ROOT).as_posix()
        if rel.endswith("_test.taut"):
            continue
        txt = strip_line_comments(p.read_text(encoding="utf-8"))
        for m in big_list_rx.finditer(txt):
            lineno = txt.count("\n", 0, m.start()) + 1
            errors.append(
                f"[H3:hot-const-table] {rel}:{lineno}: large constant numeric list literal inside function; hoist to top-level `const` for .rodata"
            )


def check_quadratic_string_concat_loops(errors: list[str]) -> None:
    """Reject `var = var ++ ...` inside `while`/`for` loops in `std/` and `packages/`."""
    loop_hdr = re.compile(r"^(\s*)(?:while|for)\b")
    concat_re = re.compile(r"^(\s*)([a-zA-Z_][a-zA-Z0-9_]*)\s*=\s*\2\s*\+\+")
    # Allow tiny fixed-arity formatting loops explicitly opted out or single non-loop concatenations
    allowlist_files = {
        "packages/taut-db/ddl/ddl.taut",       # 3-piece column def builder (not in unbounded loop)
    }
    for p in iter_taut_files("std", "packages"):
        rel = p.relative_to(ROOT).as_posix()
        if rel.endswith("_test.taut") or rel in allowlist_files:
            continue
        lines = p.read_text(encoding="utf-8").splitlines()
        loop_indents: list[int] = []
        for idx, raw in enumerate(lines, 1):
            code = raw.split("//", 1)[0]
            stripped = code.strip()
            if not stripped:
                continue
            indent = len(code) - len(code.lstrip(" "))
            while loop_indents and indent <= loop_indents[-1]:
                loop_indents.pop()
            if loop_hdr.match(code):
                loop_indents.append(indent)
                continue
            if loop_indents:
                m = concat_re.match(code)
                if m:
                    errors.append(
                        f"[H4:quadratic-concat] {rel}:{idx}: O(N^2) string concat `{m.group(2)} = {m.group(2)} ++ ...` inside loop; use `buf_new`/`buf_push_str`/`buf_finish` or `TextBuilder`"
                    )


def check_stale_docs(errors: list[str]) -> None:
    stale_site_patterns = [
        ("stale associated-type caveat", re.compile(r"missing unused associated type can pass checking", re.I)),
        ("stale alias-bound caveat", re.compile(r"discards interface bounds written on an alias parameter", re.I)),
        ("stale generic-where caveat", re.compile(r"consumes an inline where predicate without storing it", re.I)),
        ("stale fn-type-effect caveat", re.compile(r"discards its effect names from the function-type AST", re.I)),
        ("stale duplicate-impl caveat", re.compile(r"duplicate implementation can pass checking", re.I)),
        ("stale @c.struct doc reference", re.compile(r"@c\.struct\b")),
        ("phantom prefix move doc claim", re.compile(r"accepts prefix <code>move</code>", re.I)),
        ("legacy @ghost doc reference", re.compile(r"@ghost\b")),
        ("legacy @bitfield doc reference", re.compile(r"@bitfield\b")),
        ("legacy tenon-lang GitHub URL", re.compile(r"github\.com/[^/]+/tenon-lang", re.I)),
        ("stale keyword count (36/40/41 keywords)", re.compile(r"\b(?:36|40|41)[- ]keywords?\b", re.I)),
    ]
    site_dir = ROOT / "site"
    for p in sorted(site_dir.rglob("*.html")):
        if not p.is_file():
            continue
        rel = p.relative_to(ROOT).as_posix()
        txt = p.read_text(encoding="utf-8")
        for label, rx in stale_site_patterns:
            if rx.search(txt):
                errors.append(f"[H5:stale-docs] {rel}: found {label}")

    for top_doc in (ROOT / "README.md", ROOT / "std/README.md"):
        if top_doc.is_file():
            txt = top_doc.read_text(encoding="utf-8")
            rel = top_doc.relative_to(ROOT).as_posix()
            if re.search(r"\b(?:36|40|41)[- ]keywords?\b", txt, re.I):
                errors.append(f"[H5:stale-docs] {rel}: stale keyword count (expected 35 keywords)")


def check_legacy_list_pop_shrink(errors: list[str]) -> None:
    allowed = {"std/core/ops.taut"}
    rx = re.compile(r"\blist_pop_shrink\s*\(")
    for p in iter_taut_files("std", "packages", "apps", "examples", exclude_prefixes=("examples/bootstrap/",)):
        rel = p.relative_to(ROOT).as_posix()
        if rel in allowed:
            continue
        txt = strip_line_comments(p.read_text(encoding="utf-8"))
        if rx.search(txt):
            errors.append(
                f"[H6:legacy-list-pop-shrink] {rel}: raw `list_pop_shrink(...)` outside std/core/ops.taut; use `.pop()`"
            )


def check_redundant_float32_literal_casts(errors: list[str]) -> None:
    rx = re.compile(r"(?<![a-zA-Z0-9_.\"])\d+\.\d+(?:[eE][+-]?\d+)?\s+as\s+Float32\b")
    for p in iter_taut_files("std", "packages", "apps", "examples", exclude_prefixes=("examples/bootstrap/",)):
        rel = p.relative_to(ROOT).as_posix()
        txt = strip_line_comments(p.read_text(encoding="utf-8"))
        txt = re.sub(r'"(?:\\.|[^"\\])*"', '""', txt)
        m = rx.search(txt)
        if m:
            lineno = txt.count("\n", 0, m.start()) + 1
            errors.append(
                f"[H7:redundant-f32-lit-cast] {rel}:{lineno}: redundant `{m.group(0)}`; narrow-float literals infer `Float32` bidirectionally"
            )


def check_hardcoded_gguf_magic(errors: list[str]) -> None:
    allowed = {"packages/taut-nn/gguf.taut"}
    rx = re.compile(r"\b1179993927\b")
    for p in iter_taut_files("std", "packages", "apps", "examples", exclude_prefixes=("examples/bootstrap/",)):
        rel = p.relative_to(ROOT).as_posix()
        if rel in allowed:
            continue
        txt = strip_line_comments(p.read_text(encoding="utf-8"))
        if rx.search(txt):
            errors.append(
                f"[H8:hardcoded-gguf-magic] {rel}: hardcoded `1179993927` outside packages/taut-nn/gguf.taut; use `GGUF_MAGIC_LE`"
            )


def check_retired_batch_a_syntax(errors: list[str]) -> None:
    rx_attr = re.compile(r"@(?:ghost|bitfield|bits)\b")
    rx_let = re.compile(r"(?:^|[\{;]\s*)let\s+_\s*=", re.M)
    rx_asg = re.compile(r"(?:^|[\{;]\s*)_\s*=(?![=>])", re.M)
    for p in iter_taut_files("std", "packages", "apps", "examples", "benchmarks"):
        rel = p.relative_to(ROOT).as_posix()
        txt = strip_line_comments(p.read_text(encoding="utf-8"))
        if rx_attr.search(txt):
            errors.append(f"[H9:retired-syntax] {rel}: retired @ghost/@bitfield/@bits attribute")
        if rx_let.search(txt) or rx_asg.search(txt):
            errors.append(f"[H9:retired-syntax] {rel}: retired standalone `let _ =` / `_ =`; use `discard`")


def check_batch_b_oop_and_firewall(errors: list[str]) -> None:
    rx_legacy_conv = re.compile(r"\b(?:int_to_text|float_to_text|f32_to_text|byte_to_text)\s*\(")
    rx_legacy_simd = re.compile(
        r"\b(?:bytes_cmpeq_mask16|bytes_cmplt_mask16|bytes_cmpgt_mask16|"
        r"text_cmpeq_mask16|text_cmplt_mask16|text_cmpgt_mask16|"
        r"f32x4_load|f32x8_load|f32x8_splat|f32x8_from_halves|f64x4_load|"
        r"u8x16_load_bytes|u8x16_load_text)\s*\("
    )
    rx_firewalled = re.compile(
        r"(?<![.\w])(?:list_filled|list_clear|list_extend|list_slice|list_data_ptr|list_elem_stride|"
        r"bytes_new|bytes_filled|bytes_len|bytes_get|bytes_set|bytes_push(?:_u(?:16|32|64)_(?:le|be)|_text)?|"
        r"bytes_read_u(?:16|32|64)_(?:le|be)|bytes_write_u(?:16|32|64)_(?:le|be)|"
        r"bytes_to_text|bytes_slice_to_text|bytes_eq_range|bytes_eq_text_range|bytes_copy_range|"
        r"bytes_append(?:_range)?|bytes_clear|bytes_ptr|text_to_bytes|text_cstr_ptr|cstr_to_text|"
        r"buf_new|buf_push_str|buf_push_byte|buf_push_slice|buf_push_bytes_range|buf_finish|"
        r"sys_(?:write_|read_|is_eof|env|set_env|cwd|file_ok|exec|fs_|http_)[a-z0-9_]*|"
        r"net_(?:tcp_|udp_|unix_|dns_|read|write|close|set_|last_)[a-z0-9_]*|"
        r"reactor_(?:new|add|del|wait|close)|time_now_(?:ms|ns)|time_unix_secs|"
        r"atomic_[a-z0-9_]+|mutex_[a-z0-9_]+|chan_[a-z0-9_]+|weak_[a-z0-9_]+|"
        r"simd_[a-z0-9_]+|raw_(?:alloc|free|memcpy|memset|memcmp)|"
        r"ptr_(?:is_null|of|add|read|write)|mut_ptr_of|null_ptr|volatile_(?:read|write)|"
        r"thread_(?:spawn|join|sleep_ms|hw_concurrency)|task_(?:spawn|join|yield)|sched_[a-z0-9_]+)\s*\("
    )
    for p in iter_taut_files("std", "packages", "apps", "examples", "benchmarks", "tests", exclude_prefixes=("examples/bootstrap/",)):
        rel = p.relative_to(ROOT).as_posix()
        txt = strip_line_comments(p.read_text(encoding="utf-8"))
        txt_ns = re.sub(r'"(?:\\.|[^"\\])*"', '""', txt)
        if rel != "std/text/text.taut" and rx_legacy_conv.search(txt_ns):
            errors.append(
                f"[H10:oop-builtins] {rel}: legacy int/float/f32/byte_to_text call; use Text.from_* / text.from_* / .to_text()"
            )
        if rx_legacy_simd.search(txt_ns):
            errors.append(
                f"[H10:oop-builtins] {rel}: retired free SIMD helper; use Float32x4/Float32x8/Float64x4/UInt8x16/Bytes/Text OOP methods"
            )
        intrinsic_exempt = rel.startswith((
            "std/",
            "packages/taut-rt/",
            "packages/taut-rt-core/",
            "packages/taut-gpu/",
            "packages/taut-nn/",
            "packages/taut-ai/",
            "packages/taut-db/",
            "packages/taut-objc/",
        ))
        if not intrinsic_exempt:
            # `packages/taut-web/app.taut` uses `buf_*` inside its `comptime fn mount_annotated_routes()` macro.
            scan_txt = txt_ns
            if rel == "packages/taut-web/app.taut":
                scan_txt = re.sub(r"\bbuf_(?:new|push_str|finish)\s*\(", "", scan_txt)
            m = rx_firewalled.search(scan_txt)
            if m:
                errors.append(
                    f"[H10:oop-builtins] {rel}: raw StdIntrinsic `{m.group(0).strip()}` outside std/; use OOP / std.* API"
                )


def check_batch_d_single_source_rt_and_bpe(errors: list[str]) -> None:
    """Enforce zero duplicate FNV-1a / GPT-2 BPE tables outside canonical modules (`H11`)."""
    rx_fnv = re.compile(r"\b2166136261\b")
    rx_gpt2 = re.compile(r"b\s*>=\s*161\s*&&\s*b\s*<=\s*172")
    for p in iter_taut_files("packages", "apps", "examples", exclude_prefixes=("examples/bootstrap/",)):
        rel = p.relative_to(ROOT).as_posix()
        if rel in ("packages/taut-ai/bpe/bpe.taut", "packages/taut-nn/safetensors.taut"):
            continue
        txt = strip_line_comments(p.read_text(encoding="utf-8"))
        if rx_fnv.search(txt):
            errors.append(
                f"[H11:duplicate-bpe] {rel}: duplicated FNV-1a constant `2166136261` outside packages/taut-ai/bpe/bpe.taut; use `taut_ai.bpe.fnv1a_text` / `fnv1a_bytes`"
            )
        if rx_gpt2.search(txt):
            errors.append(
                f"[H11:duplicate-bpe] {rel}: duplicated GPT-2 byte-level table outside packages/taut-ai/bpe/bpe.taut; use `taut_ai.bpe.gpt2_*`"
            )


def check_no_tracked_wasm_binaries(errors: list[str]) -> None:
    """Reject compiled `.wasm` binary artifacts committed into Git (built fresh by CI/Pages)."""
    import subprocess
    res = subprocess.run(
        ["git", "ls-files", "*.wasm"],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    if res.returncode == 0:
        for line in res.stdout.splitlines():
            p = line.strip()
            if p:
                errors.append(
                    f"[H12:tracked-wasm] {p}: compiled .wasm binary must not be committed to Git (built fresh in CI/Pages)"
                )


def check_stdlib_oop_api_norm(errors: list[str]) -> None:
    """Enforce `AGENTS.md` §3: no retired procedural JSON/constructor mirrors, and no top-level
    `pub fn <type>_new` free constructors in `std/` files that define `impl Type`."""
    rx_retired = re.compile(
        r"\b(json_arr_new|json_obj_new|json_arr_push|json_obj_set|json_get|json_at|json_len|"
        r"json_as_str|json_as_int|json_as_float|json_as_bool|json_get_str|json_get_int|"
        r"json_get_float|json_get_bool|json_parse|json_stringify|json_encode|json_decode|"
        r"store_new|conn_pool_new|bytes_with_capacity|bytes_zeroed|task_scope_new|"
        r"web_app_new|radix_router_new)\s*(?:\[[^\]]*\])?\s*\("
    )
    for p in iter_taut_files(
        "std", "packages", "apps", "examples", "benchmarks", "tests",
        exclude_prefixes=("examples/bootstrap/",),
    ):
        rel = p.relative_to(ROOT).as_posix()
        txt = strip_line_comments(p.read_text(encoding="utf-8"))
        txt_ns = re.sub(r'"(?:\\.|[^"\\])*"', '""', txt)
        m = rx_retired.search(txt_ns)
        if m:
            errors.append(
                f"[H13:stdlib-oop-api] {rel}: retired procedural API `{m.group(1)}`; "
                f"use canonical OOP `Type.new()` / `JsonValue.*` methods (see AGENTS.md §3)"
            )

    rx_impl_ty = re.compile(r"^\s*impl(?:\[[^\]]*\])?\s+(?:[A-Za-z0-9_.\[\], ]+\s+for\s+)?([A-Z][A-Za-z0-9_]*)")
    rx_pub_new = re.compile(r"^pub\s+(?:pure\s+)?(?:unsafe\s+)?fn\s+([a-z][a-z0-9_]*)_new\s*(?:\[|\()")
    for p in iter_taut_files("std"):
        rel = p.relative_to(ROOT).as_posix()
        if rel.endswith("_test.taut"):
            continue
        lines = p.read_text(encoding="utf-8").splitlines()
        impl_snakes: set[str] = set()
        for line in lines:
            mi = rx_impl_ty.match(line)
            if mi:
                ty = mi.group(1)
                snake = re.sub(r"(?<!^)(?=[A-Z])", "_", ty).lower()
                impl_snakes.add(snake)
        if not impl_snakes:
            continue
        depth = 0
        for lineno, line in enumerate(lines, 1):
            code = line.split("//", 1)[0]
            if depth == 0:
                mf = rx_pub_new.match(code.strip())
                if mf and mf.group(1) in impl_snakes:
                    errors.append(
                        f"[H13:stdlib-oop-api] {rel}:{lineno}: top-level `pub fn {mf.group(1)}_new` "
                        f"duplicates `impl` type; define `pub fn new(...)` inside `impl` (AGENTS.md §3)"
                    )
            depth = max(0, depth + code.count("{") - code.count("}"))


def check_decisions_governance(errors: list[str]) -> None:
    """Enforce single authoritative final decisions document (`docs/DECISIONS.md`) referenced by `AGENTS.md` (`H14`)."""
    decisions_path = ROOT / "docs/DECISIONS.md"
    agents_path = ROOT / "AGENTS.md"
    if not decisions_path.is_file():
        errors.append("[H14:decisions-governance] missing sole authoritative decisions file `docs/DECISIONS.md`")
        return
    if not agents_path.is_file() or "docs/DECISIONS.md" not in agents_path.read_text(encoding="utf-8"):
        errors.append("[H14:decisions-governance] `AGENTS.md` must explicitly reference `docs/DECISIONS.md`")
    txt = decisions_path.read_text(encoding="utf-8")
    if len(txt.strip()) < 200:
        errors.append("[H14:decisions-governance] `docs/DECISIONS.md` appears empty or truncated")
    # Headings inside DECISIONS.md must stay strictly normative (no pros/cons, debates, or old proposals).
    forbidden_heading_rx = re.compile(
        r"^#{1,6}\s+.*(?:\bpros\b|\bcons\b|\btrade[- ]?offs?\b|\bcomparison\b|\bdiscussion\b|\bdebate\b|"
        r"\brejected\b|\bsuperseded\b|\bold proposal\b|\boption\s+[ab12]\b|优劣|对比|讨论|旧方案|已废弃方案)",
        re.I | re.M,
    )
    for m in forbidden_heading_rx.finditer(txt):
        lineno = txt.count("\n", 0, m.start()) + 1
        errors.append(
            f"[H14:decisions-governance] docs/DECISIONS.md:{lineno}: non-normative heading `{m.group(0).strip()}` "
            "(move discussions/comparisons/old proposals to docs/decision-log.md)"
        )


def check_arch_modularity_ratchets(errors: list[str]) -> None:
    """Enforce Pure-Taut compiler modularity ratchet (`H15`, D-23/D-79): all production `.taut`
    modules under `packages/taut-compiler/` MUST remain <= 1,450 LOC."""
    max_taut_lines = 1450
    comp_dir = ROOT / "packages/taut-compiler"
    if comp_dir.is_dir():
        for p in sorted(comp_dir.rglob("*.taut")):
            if not p.is_file():
                continue
            rel = p.relative_to(ROOT).as_posix()
            if rel.endswith("_test.taut") or "/fixtures/" in rel:
                continue
            n_lines = len(p.read_text(encoding="utf-8").splitlines())
            if n_lines > max_taut_lines:
                errors.append(
                    f"[H15:arch-monolith] {rel}: {n_lines} lines exceeds cap of {max_taut_lines} lines "
                    "(decompose into focused submodules per AGENTS.md §2.5)"
                )


def check_tcb_boundary(errors: list[str]) -> None:
    """Enforce explicit TCB manifest, threat model, and zero-escape Pure-Taut kernel boundaries (`H16`, D-24/D-79)."""
    tm = ROOT / "docs/THREAT_MODEL.md"
    if not tm.is_file() or len(tm.read_text(encoding="utf-8").strip()) < 200:
        errors.append("[H16:tcb-boundary] missing or empty `docs/THREAT_MODEL.md`")
    tcb_files = [
        "packages/taut-kernel/main.taut",
        "packages/taut-kernel/farkas.taut",
        "packages/taut-kernel/euf.taut",
        "packages/taut-kernel/bv_bounds.taut",
        "packages/taut-kernel/dep_kernel.taut",
        "packages/taut-kernel/dep_check.taut",
        "packages/taut-kernel/receipt.taut",
        "packages/taut-kernel/receipt_seal.taut",
        "scripts/audit_proof_kernel_independent.py",
    ]
    for rel in tcb_files:
        if not (ROOT / rel).is_file():
            errors.append(f"[H16:tcb-boundary] missing declared TCB module `{rel}`")
    # Pure kernel mathematical checkers must never invoke host subprocesses or network APIs.
    for rel in (
        "packages/taut-kernel/farkas.taut",
        "packages/taut-kernel/euf.taut",
        "packages/taut-kernel/bv_bounds.taut",
        "packages/taut-kernel/dep_kernel.taut",
        "packages/taut-kernel/dep_check.taut",
        "packages/taut-kernel/receipt_seal.taut",
    ):
        p = ROOT / rel
        if p.is_file():
            txt = strip_line_comments(p.read_text(encoding="utf-8"))
            for forbidden in ("import std.os.process", "import std.net"):
                if forbidden in txt:
                    errors.append(
                        f"[H16:tcb-boundary] pure TCB kernel `{rel}` must not reference `{forbidden}`"
                    )


def check_no_checked_in_generated_ll(errors: list[str]) -> None:
    """Reject ANY checked-in `.ll` LLVM IR blobs in Git (`H17`, D-74/D-79)."""
    import subprocess
    res = subprocess.run(
        ["git", "ls-files", "*.ll"],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    if res.returncode == 0:
        for line in res.stdout.splitlines():
            p = line.strip()
            if p:
                errors.append(
                    f"[H17:no-checked-in-ll] {p}: generated .ll blob must not be committed to Git "
                    "(D-74/D-79: Pure-Taut runtime compiles on demand from .taut sources)"
                )


def check_c11_rt_ceiling(errors: list[str]) -> dict[str, int]:
    """Enforce zero `.c` files under `std/` (`H18`, D-74/D-79)."""
    std_dir = ROOT / "std"
    if std_dir.is_dir():
        for p in sorted(std_dir.rglob("*.c")):
            if not p.is_file():
                continue
            rel = p.relative_to(ROOT).as_posix()
            errors.append(
                f"[H18:c11-rt-ceiling] {rel}: C source file forbidden under std/ (use Pure-Taut extern \"C\" / PAL)"
            )
    return {"std_c_files": 0}


def check_waitfree_drop_hotpath(errors: list[str]) -> None:
    """Enforce FPD-012 wait-free Perceus drop lookup hot-path in Pure-Taut runtime (`H19`)."""
    def _extract_brace_body(src: str, anchor_rx: str) -> str | None:
        m = re.search(anchor_rx, src, re.M)
        if not m:
            return None
        brace_idx = src.find("{", m.end() - 1)
        if brace_idx < 0:
            return None
        depth = 0
        for i in range(brace_idx, len(src)):
            ch = src[i]
            if ch == "{":
                depth += 1
            elif ch == "}":
                depth -= 1
                if depth == 0:
                    return src[brace_idx : i + 1]
        return None

    taut_path = ROOT / "packages/taut-rt/core/perceus_core.taut"
    taut_src = strip_line_comments(taut_path.read_text(encoding="utf-8"))
    taut_body = _extract_brace_body(taut_src, r"\bpub\s+fn\s+rt_rc_lookup_drop_abi\s*\([^)]*\)[^{]*\{")
    if taut_body is None:
        errors.append("[H19:waitfree-drop-hotpath] missing `rt_rc_lookup_drop_abi` in packages/taut-rt/core/perceus_core.taut")
    else:
        for bad in ("taut_drops_lock_abi", "taut_drops_unlock_abi", "pthread_mutex_lock", "malloc(", "realloc(", "free("):
            if bad in taut_body:
                errors.append(
                    f"[H19:waitfree-drop-hotpath] packages/taut-rt/core/perceus_core.taut: "
                    f"`rt_rc_lookup_drop_abi` must stay wait-free and zero-alloc (found `{bad}`)"
                )


def check_jit_mt_cache_hotpath(errors: list[str]) -> None:
    """Verify Pure-Taut Zero-C Perceus TLS slab bridge remains intact (`H20`)."""
    bridge = ROOT / "packages/taut-rt/zero_c/perceus_tls_bridge.taut"
    if not bridge.is_file():
        errors.append("[H20:pure-perceus-bridge] missing `packages/taut-rt/zero_c/perceus_tls_bridge.taut`")
        return
    txt = strip_line_comments(bridge.read_text(encoding="utf-8"))
    for sym in ("taut_zc_rc_inc", "taut_zc_rc_dec"):
        if sym not in txt:
            errors.append(f"[H20:pure-perceus-bridge] missing `{sym}` in packages/taut-rt/zero_c/perceus_tls_bridge.taut")


def check_no_ghost_attrs(errors: list[str]) -> None:
    """Enforce zero undeclared stdlib ghost `@`-attributes (`H21`).

    Every attribute queried via `has_attr(..., "...")` in `std/**/*.taut` MUST be declared either
    in the frozen built-in attribute set or via `pub attr` / `@builtin_attr(...)` in `std/`/`packages/`.
    """
    declared: set[str] = {
        "allow", "bench", "builtin_attr", "cfg", "codegen.link_section", "codegen.musttail",
        "codegen.naked", "codegen.used", "cold", "comptime.check", "deny", "derive",
        "derive_impl", "doc", "embed", "inline", "layout.niche", "linear", "mem.align",
        "mem.packed", "mem.thread_local", "must_use", "musttail", "no_prelude",
        "static_global", "target", "test", "thread_local",
    }

    for root_dir in ("std", "packages"):
        for p in iter_taut_files(root_dir):
            txt = strip_line_comments(p.read_text(encoding="utf-8"))
            for m in re.finditer(r'@builtin_attr\("([^"]+)"\)', txt):
                declared.add(m.group(1))
            rel_dir = p.parent.relative_to(ROOT / root_dir).as_posix()
            parts = [seg for seg in rel_dir.split("/") if seg and seg != "."]
            dom = parts[-1] if parts else ""
            dom_aliases: set[str] = set()
            if dom:
                dom_aliases.add(dom)
                dom_aliases.add(dom.replace("-", "_"))
                if dom.startswith("taut-"):
                    dom_aliases.add(dom[len("taut-"):])
            for m in re.finditer(r"\bpub\s+attr\s+([A-Za-z_][A-Za-z0-9_]*)", txt):
                name = m.group(1)
                declared.add(name)
                for da in dom_aliases:
                    declared.add(f"{da}.{name}")

    pat_std_has = re.compile(r'\bhas_attr\s*\([^,]+,\s*"([^"]+)"')
    for p in iter_taut_files("std"):
        rel = p.relative_to(ROOT).as_posix()
        if rel.endswith("_test.taut"):
            continue
        txt = strip_line_comments(p.read_text(encoding="utf-8"))
        for m in pat_std_has.finditer(txt):
            attr_name = m.group(1)
            if attr_name not in declared:
                ln = txt.count("\n", 0, m.start()) + 1
                errors.append(
                    f"[H21:no-ghost-attrs] {rel}:{ln}: stdlib queries undeclared ghost attribute `@{attr_name}`"
                )


def check_compiler_enum_exhaustiveness(errors: list[str]) -> None:
    """Enforce 3-tier ergonomic exhaustiveness on closed compiler enums in verify/ and mir/ (`H22`).

    Scans production `.taut` files under `packages/taut-compiler/{verify,mir}/` (excluding `*_test.taut`)
    using a tokenizing match-arm scanner (catching multiline, same-line, comma-less, qualified,
    newline-split `_\\n=>`, and wildcard-only `match k { _ => ... }` forms):
      - By default, ALL files in `verify/` and `mir/` (including newly added files) are strictly
        fail-closed with 0 `_ =>` wildcards on closed compiler enums (no `@allow` escape hatch).
      - ONLY explicitly allowlisted non-soundness helper files (`allow_wildcard_files`) may use
        `_ =>` on a closed compiler enum, and ONLY with an immediate `// @allow(wildcard_match: <reason>)`.
    """
    allow_wildcard_files = {
        "packages/taut-compiler/verify/l0_counterexample.taut",
        "packages/taut-compiler/verify/l0_bridge.taut",
    }
    compiler_enum_names = {
        "ExprKind", "StmtKind", "TyKind", "DeclKind", "MirOpKind", "MirTermKind", "MirTypeKind",
        "BinOpKind", "UnOpKind", "AssignOpKind", "PatKind", "TypeKind", "AliasKind", "CowMutMode",
        "ClauseStatus", "ClauseKind", "FnClauseKind", "PrecondKind", "DiagCode", "ProofTier",
        "SymKind", "LinearState", "GatePolarity", "L0BvOp",
    }
    enum_unqual_rx = re.compile(
        r"^(?:Ex|St|Ty|Dk|Op|Term|Mt|Bin|Un|Assign|Pat|Alias|Cow|Pre|Clause|Fn|Bv|Sym|Lin)[A-Z][A-Za-z0-9_]*$"
    )
    allow_rx = re.compile(r"//\s*@allow\s*\(\s*wildcard_match\s*:\s*[^)\s][^)]*\)")
    enum_union = "|".join(sorted(compiler_enum_names))
    typed_var_rx = re.compile(
        rf"\b([A-Za-z_][A-Za-z0-9_]*)\s*(?::\s*)?(?:[A-Za-z_][A-Za-z0-9_]*\.)?(?:{enum_union})\b"
    )

    def _tokenize(raw: str) -> list[tuple[str, str, int]]:
        toks: list[tuple[str, str, int]] = []
        n = len(raw)
        i = 0
        line = 1
        while i < n:
            ch = raw[i]
            if ch == "\n":
                line += 1
                i += 1
                continue
            if ch in " \t\r":
                i += 1
                continue
            if ch == "/" and i + 1 < n and raw[i + 1] == "/":
                while i < n and raw[i] != "\n":
                    i += 1
                continue
            if ch == "/" and i + 1 < n and raw[i + 1] == "*":
                i += 2
                while i + 1 < n and not (raw[i] == "*" and raw[i + 1] == "/"):
                    if raw[i] == "\n":
                        line += 1
                    i += 1
                i = min(n, i + 2)
                continue
            if ch == '"':
                start_ln = line
                if i + 2 < n and raw[i : i + 3] == '"""':
                    i += 3
                    while i + 2 < n and raw[i : i + 3] != '"""':
                        if raw[i] == "\n":
                            line += 1
                        i += 1
                    i = min(n, i + 3)
                else:
                    i += 1
                    while i < n:
                        c2 = raw[i]
                        if c2 == "\\" and i + 1 < n:
                            if raw[i + 1] == "\n":
                                line += 1
                            i += 2
                            continue
                        if c2 == "\n":
                            line += 1
                        i += 1
                        if c2 == '"':
                            break
                toks.append(("STR", '""', start_ln))
                continue
            if ch == "'":
                start_ln = line
                i += 1
                while i < n:
                    c2 = raw[i]
                    if c2 == "\\" and i + 1 < n:
                        i += 2
                        continue
                    i += 1
                    if c2 == "'":
                        break
                toks.append(("CHAR", "''", start_ln))
                continue
            if ch == "=" and i + 1 < n and raw[i + 1] == ">":
                toks.append(("ARROW", "=>", line))
                i += 2
                continue
            if ch in "{}()[],;|.":
                toks.append((ch, ch, line))
                i += 1
                continue
            if ch.isalpha() or ch == "_":
                j = i + 1
                while j < n and (raw[j].isalnum() or raw[j] == "_"):
                    j += 1
                toks.append(("IDENT", raw[i:j], line))
                i = j
                continue
            if ch.isdigit():
                j = i + 1
                while j < n and (raw[j].isalnum() or raw[j] == "_"):
                    j += 1
                toks.append(("NUM", raw[i:j], line))
                i = j
                continue
            toks.append(("SYM", ch, line))
            i += 1
        return toks

    def _extract_arm_pattern(toks: list[tuple[str, str, int]], seg_start: int, arrow_idx: int) -> list[tuple[str, str, int]]:
        """Extract the arm pattern tokens immediately preceding `=>` at `arrow_idx`."""
        end = arrow_idx
        # Strip optional `if <guard>` at depth 0 before `=>`
        pdepth = 0
        bdepth = 0
        k = seg_start
        while k < arrow_idx:
            tk, tv, _ = toks[k]
            if tk in "([":
                pdepth += 1
            elif tk in ")]" and pdepth > 0:
                pdepth -= 1
            elif tk == "{":
                bdepth += 1
            elif tk == "}" and bdepth > 0:
                bdepth -= 1
            elif pdepth == 0 and bdepth == 0 and tk == "IDENT" and tv == "if":
                end = k
                break
            k += 1

        # Walk backwards from `end - 1` collecting a valid pattern token run:
        # pattern atoms separated by `|` or `.`, plus balanced `(...)` / `[...]` subpatterns.
        # Stops at `{`, `,`, `;`, `ARROW`, or an adjacent non-pattern / previous-body token.
        pat: list[tuple[str, str, int]] = []
        idx = end - 1
        need_connector = False
        while idx >= seg_start:
            tk, tv, _ = toks[idx]
            if tk in (",", ";", "{", "ARROW"):
                break
            if tk in (")", "]"):
                if need_connector:
                    break
                close_ch = tk
                open_ch = "(" if close_ch == ")" else "["
                d = 1
                pat.append(toks[idx])
                idx -= 1
                while idx >= seg_start and d > 0:
                    if toks[idx][0] == close_ch:
                        d += 1
                    elif toks[idx][0] == open_ch:
                        d -= 1
                    pat.append(toks[idx])
                    idx -= 1
                # Keep the constructor name immediately preceding `(` if any
                need_connector = False
                continue
            if tk in ("|", "."):
                pat.append(toks[idx])
                need_connector = False
                idx -= 1
                continue
            if tk in ("IDENT", "NUM", "STR", "CHAR"):
                if need_connector:
                    # Two adjacent atoms without `|` or `.` (e.g. `true _ =>` comma-less arm separator)
                    break
                pat.append(toks[idx])
                need_connector = True
                idx -= 1
                continue
            break
        pat.reverse()
        return pat

    def _scan_taut_file(p: Path) -> None:
        rel = p.relative_to(ROOT).as_posix()
        raw = p.read_text(encoding="utf-8")
        lines = raw.splitlines()
        toks = _tokenize(raw)
        enum_typed_vars = set(typed_var_rx.findall(raw))
        ntoks = len(toks)
        ti = 0
        while ti < ntoks:
            if toks[ti][0] == "IDENT" and toks[ti][1] == "match":
                # Skip postfix `x.match(Pat)` calls (followed by `(`)
                if ti + 1 < ntoks and toks[ti + 1][0] == "(":
                    ti += 1
                    continue
                is_postfix_match = ti > 0 and toks[ti - 1][0] == "."
                # Find matching `{` of match block
                brace_idx = -1
                if is_postfix_match:
                    if ti + 1 < ntoks and toks[ti + 1][0] == "{":
                        brace_idx = ti + 1
                else:
                    k = ti + 1
                    pd = 0
                    while k < ntoks:
                        tk = toks[k][0]
                        if tk in "([":
                            pd += 1
                        elif tk in ")]" and pd > 0:
                            pd -= 1
                        elif pd == 0 and tk == "{":
                            brace_idx = k
                            break
                        elif pd == 0 and tk in (";", "}"):
                            break
                        k += 1
                if brace_idx < 0:
                    ti += 1
                    continue

                scrut_toks = toks[ti + 1 : brace_idx] if not is_postfix_match else toks[max(0, ti - 4) : ti - 1]
                # Collect depth-1 arrows in `{ ... }`
                depth = 0
                pdepth = 0
                pos = brace_idx
                seg_start = brace_idx + 1
                arms: list[list[tuple[str, str, int]]] = []
                while pos < ntoks:
                    tk = toks[pos][0]
                    if tk == "{":
                        depth += 1
                    elif tk == "}":
                        depth -= 1
                        if depth == 0:
                            break
                    elif depth == 1:
                        if tk in "([":
                            pdepth += 1
                        elif tk in ")]" and pdepth > 0:
                            pdepth -= 1
                        elif pdepth == 0 and tk == "ARROW":
                            arms.append(_extract_arm_pattern(toks, seg_start, pos))
                            seg_start = pos + 1
                    pos += 1

                if not arms:
                    ti += 1
                    continue

                # Determine whether this `match` dispatches on a closed compiler enum:
                # 1. Any arm pattern mentions a compiler enum name (`ExprKind.ExInt`) or variant (`ExInt`), OR
                # 2. The scrutinee is a compiler-enum-typed variable (`k ExprKind`) or `.kind`/`.bin_op`/`.un_op`/`.assign_op`
                #    (excluding `.tag()` which produces an open `UInt8`).
                is_compiler_enum = False
                for pat in arms:
                    for pi, (ptk, ptv, _) in enumerate(pat):
                        if ptk == "IDENT" and ptv in compiler_enum_names:
                            is_compiler_enum = True
                            break
                        if ptk == "IDENT" and enum_unqual_rx.match(ptv):
                            is_compiler_enum = True
                            break
                        if ptk == "." and pi > 0 and pat[pi - 1][1] in compiler_enum_names:
                            is_compiler_enum = True
                            break
                    if is_compiler_enum:
                        break
                if not is_compiler_enum and scrut_toks:
                    scrut_idents = [tv for tk, tv, _ in scrut_toks if tk == "IDENT"]
                    if "tag" not in scrut_idents:
                        if len(scrut_toks) == 1 and scrut_toks[0][0] == "IDENT" and scrut_toks[0][1] in enum_typed_vars:
                            is_compiler_enum = True
                        elif scrut_idents and scrut_idents[-1] in ("kind", "bin_op", "un_op", "assign_op"):
                            is_compiler_enum = True

                if is_compiler_enum:
                    for pat in arms:
                        pd = 0
                        for ptk, ptv, pln in pat:
                            if ptk in "([":
                                pd += 1
                            elif ptk in ")]" and pd > 0:
                                pd -= 1
                            elif pd == 0 and ptk == "IDENT" and ptv == "_":
                                cur_line = lines[pln - 1] if 0 <= pln - 1 < len(lines) else ""
                                prev_line = lines[pln - 2] if 0 <= pln - 2 < len(lines) else ""
                                has_allow = bool(allow_rx.search(cur_line) or allow_rx.search(prev_line))
                                if rel not in allow_wildcard_files:
                                    errors.append(
                                        f"[H22:compiler-enum-exhaustiveness] {rel}:{pln}: forbidden `_ =>` wildcard on closed "
                                        "compiler enum in soundness-critical dispatcher (enumerate every variant explicitly)"
                                    )
                                elif not has_allow:
                                    errors.append(
                                        f"[H22:compiler-enum-exhaustiveness] {rel}:{pln}: unannotated `_ =>` wildcard on closed "
                                        "compiler enum (enumerate variants, use enum total helper / `.match(...)`, or annotate "
                                        "`// @allow(wildcard_match: <reason>)` for fail-closed fallback)"
                                    )
                                break
            ti += 1

    for sub in ("packages/taut-compiler/verify", "packages/taut-compiler/mir"):
        sub_dir = ROOT / sub
        if not sub_dir.exists():
            continue
        for p in sorted(sub_dir.rglob("*.taut")):
            if not p.is_file():
                continue
            rel = p.relative_to(ROOT).as_posix()
            if rel.endswith("_test.taut") or "/fixtures/" in rel:
                continue
            _scan_taut_file(p)


def check_zero_rust_pure_taut_repo(errors: list[str]) -> None:
    """Enforce Zero-Rust Pure-Taut Repository Invariant (`D-79` / `H23:zero-rust-pure-taut-repo`).

    After physical extraction of the frozen Rust Stage-0 seed into `taut-lang/taut-stage0`,
    `taut-lang/taut` MUST contain ZERO `crates/` directories, ZERO `Cargo.toml` / `Cargo.lock` /
    `rust-toolchain*` / `.cargo/` files, and ZERO `*.rs` files anywhere in the working tree or index.
    """
    forbidden_names = {"Cargo.toml", "Cargo.lock", "rust-toolchain", "rust-toolchain.toml"}
    skip_dirs = {".git", ".lake", "node_modules", "target"}

    if (ROOT / "crates").exists():
        errors.append(
            "[H23:zero-rust-pure-taut-repo] `crates/` directory is permanently retired from `taut-lang/taut` "
            "(frozen Rust Stage-0 lives exclusively in `taut-lang/taut-stage0`)"
        )
    if (ROOT / ".cargo").exists():
        errors.append(
            "[H23:zero-rust-pure-taut-repo] `.cargo/` directory is forbidden in Pure-Taut `taut-lang/taut`"
        )

    for dp, dirnames, filenames in os.walk(ROOT):
        dirnames[:] = sorted(d for d in dirnames if d not in skip_dirs)
        cur = Path(dp)
        for fn in sorted(filenames):
            if fn in forbidden_names or fn.endswith(".rs"):
                rel = (cur / fn).relative_to(ROOT).as_posix()
                errors.append(
                    f"[H23:zero-rust-pure-taut-repo] {rel}: Rust/Cargo files are strictly forbidden in `taut-lang/taut` (`D-79`); "
                    "implement all compiler, verifier, runtime, and stdlib work in Pure Taut (`packages/`, `std/`)"
                )


def check_arch_dag_policy(errors: list[str]) -> None:
    """Enforce declarative 1-way module layering DAG policy (`H24:arch-dag`, `arch_dag.txt`).

    Mirrors `taut-kit/fmt_lint/style_arch_dag.taut` (`lint_style --dag-config arch_dag.txt`)
    fail-closed: validates `arch_dag.txt` directives, enforces every `forbid <from> -> <to>`
    boundary rule across production `.taut` files, and runs cycle detection across both
    repo-relative package paths and `[package].name` manifest aliases when `forbid_cycles` is set.
    """
    dag_path = ROOT / "arch_dag.txt"
    if not dag_path.is_file():
        errors.append("[H24:arch-dag] missing repository architecture DAG policy `arch_dag.txt`")
        return

    rules: list[tuple[str, str, str, int]] = []
    excludes: list[str] = []
    forbid_cycles = False
    prefix_rx = re.compile(r"^(?:\.|[A-Za-z_][A-Za-z0-9_-]*(?:\.[A-Za-z_][A-Za-z0-9_-]*)*)$")

    for lineno, raw_line in enumerate(dag_path.read_text(encoding="utf-8").splitlines(), 1):
        body, comment = (raw_line.split("#", 1) + [""])[:2]
        body = body.strip()
        comment = comment.strip()
        if not body:
            continue
        if body == "forbid_cycles":
            forbid_cycles = True
            continue
        if body.startswith(("exclude ", "exclude\t")):
            ex = body[7:].strip().replace("\\", "/").lstrip("./").rstrip("/")
            if not ex:
                errors.append(f"[H24:arch-dag] arch_dag.txt:{lineno}: empty `exclude` prefix")
                return
            excludes.append(ex)
            continue
        if body.startswith(("forbid ", "forbid\t")):
            rest = body[6:].strip()
            if "->" not in rest:
                errors.append(f"[H24:arch-dag] arch_dag.txt:{lineno}: missing `->` in `forbid` rule")
                return
            from_p, to_p = [part.strip() for part in rest.split("->", 1)]
            if not prefix_rx.match(from_p) or not prefix_rx.match(to_p):
                errors.append(
                    f"[H24:arch-dag] arch_dag.txt:{lineno}: invalid module prefix in `{from_p} -> {to_p}`"
                )
                return
            reason = comment or f"`{from_p}` must not depend on `{to_p}`"
            rules.append((from_p, to_p, reason, lineno))
            continue
        errors.append(f"[H24:arch-dag] arch_dag.txt:{lineno}: unknown directive `{body}`")
        return

    if not forbid_cycles or not rules:
        errors.append("[H24:arch-dag] `arch_dag.txt` must enable `forbid_cycles` and declare non-empty `forbid` rules")
        return

    def _norm_ident(s: str) -> str:
        return s.replace("-", "_")

    def _prefix_matches(mod: str, pref: str) -> bool:
        nm = _norm_ident(mod)
        np = _norm_ident(pref)
        return nm == np or nm.startswith(np + ".")

    def _is_excluded(rel: str) -> bool:
        for ex in excludes:
            if rel == ex or rel.startswith(ex + "/"):
                return True
        return False

    def _extract_imports(src: str) -> list[tuple[str, int]]:
        out: list[tuple[str, int]] = []
        n = len(src)
        i = 0
        line = 1
        depth = 0
        toks: list[tuple[str, str, int, int]] = []
        while i < n:
            ch = src[i]
            if ch == "\n":
                line += 1
                i += 1
                continue
            if ch in " \t\r":
                i += 1
                continue
            if ch == "/" and i + 1 < n and src[i + 1] == "/":
                while i < n and src[i] != "\n":
                    i += 1
                continue
            if ch == "/" and i + 1 < n and src[i + 1] == "*":
                i += 2
                while i + 1 < n and not (src[i] == "*" and src[i + 1] == "/"):
                    if src[i] == "\n":
                        line += 1
                    i += 1
                i = min(n, i + 2)
                continue
            if ch == '"':
                if i + 2 < n and src[i : i + 3] == '"""':
                    i += 3
                    while i + 2 < n and src[i : i + 3] != '"""':
                        if src[i] == "\n":
                            line += 1
                        i += 1
                    i = min(n, i + 3)
                else:
                    i += 1
                    while i < n:
                        c2 = src[i]
                        if c2 == "\\" and i + 1 < n:
                            if src[i + 1] == "\n":
                                line += 1
                            i += 2
                            continue
                        if c2 == "\n":
                            line += 1
                        i += 1
                        if c2 == '"':
                            break
                toks.append(("STR", '""', line, depth))
                continue
            if ch == "'":
                i += 1
                while i < n:
                    c2 = src[i]
                    if c2 == "\\" and i + 1 < n:
                        i += 2
                        continue
                    i += 1
                    if c2 == "'":
                        break
                toks.append(("CHAR", "''", line, depth))
                continue
            if ch == "{":
                depth += 1
                toks.append(("{", "{", line, depth))
                i += 1
                continue
            if ch == "}":
                depth = max(0, depth - 1)
                toks.append(("}", "}", line, depth))
                i += 1
                continue
            if ch == ".":
                toks.append((".", ".", line, depth))
                i += 1
                continue
            if ch.isalpha() or ch == "_":
                j = i + 1
                while j < n and (src[j].isalnum() or src[j] == "_"):
                    j += 1
                toks.append(("IDENT", src[i:j], line, depth))
                i = j
                continue
            toks.append(("SYM", ch, line, depth))
            i += 1

        nt = len(toks)
        ti = 0
        while ti < nt:
            tk, tv, tln, td = toks[ti]
            if td == 0 and tk == "IDENT" and tv == "import" and ti + 1 < nt and toks[ti + 1][0] == "IDENT":
                prev_blocks = ti > 0 and toks[ti - 1][1] in (".", "fn", "let", "var", "const", ":")
                if not prev_blocks:
                    parts = [toks[ti + 1][1]]
                    k = ti + 2
                    while k + 1 < nt and toks[k][0] == "." and toks[k + 1][0] == "IDENT":
                        parts.append(toks[k + 1][1])
                        k += 2
                    out.append((".".join(parts), tln))
                    ti = k
                    continue
            ti += 1
        return out

    skip_dirs = {".git", ".lake", "node_modules", "target", "build"}
    # Build manifest alias map (`[package].name` -> repo-relative pkg_norm) for cycle resolution.
    manifest_aliases: dict[str, str] = {}
    name_rx = re.compile(r'^\s*name\s*=\s*"([^"]+)"', re.M)
    for dp, dirnames, filenames in os.walk(ROOT):
        dirnames[:] = sorted(d for d in dirnames if d not in skip_dirs)
        if "taut.toml" in filenames:
            p = Path(dp) / "taut.toml"
            rel_dir = Path(dp).relative_to(ROOT).as_posix()
            if rel_dir != "." and not _is_excluded(rel_dir):
                m = name_rx.search(p.read_text(encoding="utf-8", errors="ignore"))
                if m:
                    pkg_norm = _norm_ident(rel_dir.replace("/", "."))
                    manifest_aliases[_norm_ident(m.group(1))] = pkg_norm

    pkg_files: list[tuple[str, str, str, list[tuple[str, int]]]] = []
    pkg_set: set[str] = set()
    for dp, dirnames, filenames in os.walk(ROOT):
        dirnames[:] = sorted(d for d in dirnames if d not in skip_dirs)
        for fn in sorted(filenames):
            if not fn.endswith(".taut") or fn.endswith("_test.taut"):
                continue
            p = Path(dp) / fn
            rel = p.relative_to(ROOT).as_posix()
            if _is_excluded(rel):
                continue
            pkg = rel.rsplit("/", 1)[0].replace("/", ".") if "/" in rel else "."
            pkg_norm = _norm_ident(pkg)
            imps = _extract_imports(p.read_text(encoding="utf-8"))
            pkg_set.add(pkg_norm)
            pkg_files.append((rel, pkg, pkg_norm, imps))
            for imp_tgt, imp_ln in imps:
                for from_p, to_p, reason, _ in rules:
                    if _prefix_matches(pkg, from_p) and _prefix_matches(imp_tgt, to_p):
                        errors.append(
                            f"[H24:arch-dag] {rel}:{imp_ln}: forbidden dependency `{pkg}` -> `{imp_tgt}` "
                            f"(violates `forbid {from_p} -> {to_p}`: {reason})"
                        )

    # Resolve package import edges for cycle detection (directory prefix + manifest alias prefix).
    node_aliases: dict[str, str] = {pn: pn for pn in pkg_set}
    for alias, base_pkg in manifest_aliases.items():
        if base_pkg in pkg_set:
            node_aliases[alias] = base_pkg
        base_pref = base_pkg + "."
        for pn in pkg_set:
            if pn.startswith(base_pref):
                sub = pn[len(base_pref):]
                node_aliases[f"{alias}.{sub}"] = pn

    def _resolve_node(imp_tgt: str) -> str | None:
        norm = _norm_ident(imp_tgt)
        if norm in node_aliases:
            return node_aliases[norm]
        while "." in norm:
            norm = norm.rsplit(".", 1)[0]
            if norm in node_aliases:
                return node_aliases[norm]
        return None

    adj: dict[str, set[str]] = {pn: set() for pn in pkg_set}
    edge_witness: dict[tuple[str, str], tuple[str, int, str]] = {}
    for rel, _pkg, pkg_norm, imps in pkg_files:
        for imp_tgt, imp_ln in imps:
            if imp_tgt == "std" or imp_tgt.startswith("std."):
                continue
            dst = _resolve_node(imp_tgt)
            if dst is not None and dst != pkg_norm:
                adj[pkg_norm].add(dst)
                edge_witness.setdefault((pkg_norm, dst), (rel, imp_ln, imp_tgt))

    # Deterministic DFS 3-color cycle detection across sorted nodes
    state: dict[str, int] = {}
    stack: list[str] = []
    reported_cycles: set[tuple[str, ...]] = set()

    def _dfs(u: str) -> None:
        state[u] = 1
        stack.append(u)
        for v in sorted(adj.get(u, ())):
            sv = state.get(v, 0)
            if sv == 1:
                idx = stack.index(v)
                cyc = stack[idx:]
                canon = tuple(sorted(cyc))
                if canon not in reported_cycles:
                    reported_cycles.add(canon)
                    chain = " -> ".join(cyc + [v])
                    rel, ln, tgt = edge_witness.get((u, v), (u, 1, v))
                    errors.append(
                        f"[H24:arch-dag] {rel}:{ln}: import cycle detected: {chain} "
                        f"(offending `import {tgt}` violates `forbid_cycles`)"
                    )
            elif sv == 0:
                _dfs(v)
        stack.pop()
        state[u] = 2

    for node in sorted(pkg_set):
        if state.get(node, 0) == 0:
            _dfs(node)


def check_selfhost_fixture_completeness(errors: list[str]) -> None:
    """H25: Every non-test production module in compiler core packages MUST be imported by
    `compiler_selfhost_main.taut` (modulo explicit host/kernel allowlist) and match `driver_selfhost_test.taut`."""
    fixture = ROOT / "packages/taut-compiler/driver/fixtures/compiler_selfhost_main.taut"
    test_file = ROOT / "packages/taut-compiler/driver/selfhost_tests/driver_selfhost_test.taut"
    if not fixture.is_file():
        errors.append("[H25:selfhost-fixture-sync] missing compiler_selfhost_main.taut")
        return
    sf_src = fixture.read_text(encoding="utf-8")
    rel_imps = re.findall(r'^import\s+"\.\./\.\./([^"]+)"', sf_src, flags=re.MULTILINE)
    imp_set = set(rel_imps)
    all_imps = re.findall(r'^import\s+', sf_src, flags=re.MULTILINE)
    # Audited non-pure / host-fs / taut-kernel-bridged modules intentionally excluded from pure Stage-2 fixture
    allow_excluded = {
        "verify/main.taut",
        "verify/l0_bridge.taut",
        "verify/borrow_view_iface.taut",
        "loader/graph.taut",
        "loader/manifest.taut",
    }
    comp_root = ROOT / "packages/taut-compiler"
    for pkg in ("syntax", "comptime", "mir", "verify", "loader"):
        pkg_dir = comp_root / pkg
        for p in sorted(pkg_dir.glob("*.taut")):
            if p.name.endswith("_test.taut"):
                continue
            rel = f"{pkg}/{p.name}"
            if rel not in imp_set and rel not in allow_excluded:
                errors.append(
                    f"[H25:selfhost-fixture-sync] production module `packages/taut-compiler/{rel}` is missing "
                    f"from `compiler_selfhost_main.taut` (add `import \"../../{rel}\"` and update `driver_selfhost_test.taut`)"
                )
    for rel in sorted(imp_set):
        if not (comp_root / rel).is_file():
            errors.append(
                f"[H25:selfhost-fixture-sync] `compiler_selfhost_main.taut` imports missing file `packages/taut-compiler/{rel}`"
            )
    if test_file.is_file():
        m = re.search(r"assert\s+len\(comp_imps\)\s*==\s*(\d+)", test_file.read_text(encoding="utf-8"))
        if m and int(m.group(1)) != len(all_imps):
            errors.append(
                f"[H25:selfhost-fixture-sync] `driver_selfhost_test.taut` asserts len(comp_imps)=={m.group(1)} "
                f"but `compiler_selfhost_main.taut` has {len(all_imps)} top-level imports"
            )


def check_proof_coverage_ratchet(errors: list[str]) -> None:
    """H26 (Rule A-12): Enforce per-package 100% proof-coverage lock & shrink-only allowlist ratchet."""
    script_dir = str(ROOT / "scripts")
    if script_dir not in sys.path:
        sys.path.insert(0, script_dir)
    import audit_proof_coverage_ratchet  # noqa: PLC0415

    audit_proof_coverage_ratchet.check_ratchet_hygiene(errors)


def check_skills_single_source(errors: list[str]) -> None:
    """Enforce Single-Source-of-Truth sync between `skills/*/SKILL.md` and `skill_data.taut`."""
    script_dir = str(ROOT / "scripts")
    if script_dir not in sys.path:
        sys.path.insert(0, script_dir)
    import sync_skills  # noqa: PLC0415

    for err in sync_skills.check_in_sync():
        errors.append(f"[H14:skills-sync] {err}")


def main() -> int:
    errors: list[str] = []
    check_duplicate_crypto_codec_tables(errors)
    check_raw_gpu_dispatch(errors)
    check_hot_function_const_tables(errors)
    check_quadratic_string_concat_loops(errors)
    check_stale_docs(errors)
    check_legacy_list_pop_shrink(errors)
    check_redundant_float32_literal_casts(errors)
    check_hardcoded_gguf_magic(errors)
    check_retired_batch_a_syntax(errors)
    check_batch_b_oop_and_firewall(errors)
    check_batch_d_single_source_rt_and_bpe(errors)
    check_no_tracked_wasm_binaries(errors)
    check_stdlib_oop_api_norm(errors)
    check_decisions_governance(errors)
    check_skills_single_source(errors)
    check_arch_modularity_ratchets(errors)
    check_tcb_boundary(errors)
    check_no_checked_in_generated_ll(errors)
    check_c11_rt_ceiling(errors)
    check_waitfree_drop_hotpath(errors)
    check_jit_mt_cache_hotpath(errors)
    check_no_ghost_attrs(errors)
    check_compiler_enum_exhaustiveness(errors)
    check_zero_rust_pure_taut_repo(errors)
    check_arch_dag_policy(errors)
    check_selfhost_fixture_completeness(errors)
    check_proof_coverage_ratchet(errors)
    if errors:
        print(f"Hygiene audit FAILED ({len(errors)} violation(s)):", file=sys.stderr)
        for e in errors:
            print(f"  - {e}", file=sys.stderr)
        return 1
    print(
        "  [OK] Static hygiene audit PASSED (0 duplicate codecs, 0 raw tn_gpu_dispatch, "
        "0 hot const tables, 0 O(N^2) std/pkg concat loops, 0 stale doc caveats, "
        "0 legacy list_pop_shrink, 0 redundant float-literal Float32 casts, 0 hardcoded GGUF magic, "
        "0 retired @ghost/@bitfield/@bits/let _ =, 0 legacy text/SIMD/firewalled StdIntrinsic calls outside std/, "
        "0 duplicate FNV-1a/GPT-2 BPE tables, 0 tracked .wasm binaries, canonical stdlib OOP APIs, "
        "authoritative docs/DECISIONS.md governance, H15 Pure-Taut compiler modularity (<=1450L), "
        "H16 Pure-Taut TCB kernel boundary, H17 0 checked-in .ll blobs, H18 0 std/*.c, "
        "H19 wait-free Perceus drop lookup hot-path, H20 Pure-Taut Zero-C Perceus bridge, "
        "H21 0 undeclared stdlib ghost @-attributes, H22 3-tier closed compiler enum exhaustiveness in verify/ & mir/, "
        "H23 zero-Rust Pure-Taut repo invariant [0 crates/, 0 Cargo.toml/lock, 0 *.rs], "
        "H24 declarative arch_dag.txt 1-way module layering DAG [0 upward leaks, 0 import cycles], "
        "H25 compiler_selfhost_main.taut production module completeness sync, "
        "H26 A-12 per-package 100% proof-coverage lock & shrink-only allowlist ratchet)"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
