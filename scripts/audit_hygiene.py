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
  11. Single-source C11 runtime in `crates/taut-rt-src/c/` & zero duplicate FNV-1a/BPE (`H11`).
  12. Zero tracked compiled `.wasm` binary artifacts in Git (`H12`).
  13. Canonical stdlib OOP API discipline (`AGENTS.md` §3): zero retired procedural mirrors
      and zero top-level `pub fn <type>_new` free constructors for types defining `impl Type` (`H13`).
  14. Single authoritative decisions governance (`H14`): `docs/DECISIONS.md` exists, is referenced by
      `AGENTS.md`, and contains strictly finalized active decisions (zero comparisons/discussions/old proposals).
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
    """Enforce single-source C11 runtime files in `crates/taut-rt-src/c/` and zero duplicate
    FNV-1a / GPT-2 BPE tables outside `std/`."""
    for retired in ("taut_aot_core.c", "taut_systems_core.c", "taut_aot_os.c", "taut_net.c", "taut_sync.c", "taut_aot_http.c"):
        p = ROOT / "crates/taut-llvm/runtime/c" / retired
        if p.exists():
            errors.append(
                f"[H11:single-source-rt] {p.relative_to(ROOT).as_posix()} should live only in crates/taut-rt-src/c/"
            )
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


def _parse_cargo_deps_section(cargo_path: Path) -> set[str]:
    deps: set[str] = set()
    in_deps = False
    for line in cargo_path.read_text(encoding="utf-8").splitlines():
        s = line.strip()
        if s.startswith("["):
            in_deps = s == "[dependencies]"
            continue
        if in_deps and "=" in s and not s.startswith("#"):
            key = s.split("=", 1)[0].strip().split(".", 1)[0].strip()
            if key:
                deps.add(key)
    return deps


def check_arch_modularity_ratchets(errors: list[str]) -> None:
    """Enforce architectural modularity, byte-size anti-packing guard, crate DAG isolation, and AST-sprawl ratchets (`H15`, D-23/D-41)."""
    max_rs_lines = 2250
    max_rs_bytes = 105 * 1024  # 105 KiB anti-horizontal-packing ceiling for non-test `.rs` files
    for p in sorted((ROOT / "crates").rglob("*.rs")):
        rel = str(p.relative_to(ROOT))
        raw_bytes = p.stat().st_size
        n_lines = len(p.read_text(encoding="utf-8").splitlines())
        if n_lines > max_rs_lines:
            errors.append(
                f"[H15:arch-monolith] {rel}: {n_lines} lines exceeds cap of {max_rs_lines} lines "
                "(decompose into focused submodules per docs/DECISIONS.md D-23)"
            )
        is_test_rs = "/tests/" in rel or rel.endswith("_tests.rs") or rel.endswith("/tests.rs")
        if not is_test_rs and raw_bytes > max_rs_bytes:
            errors.append(
                f"[H15:arch-monolith] {rel}: {raw_bytes} bytes ({raw_bytes / 1024:.1f} KiB) exceeds cap of "
                f"{max_rs_bytes} bytes ({max_rs_bytes // 1024} KiB) "
                "(decompose into focused submodules rather than horizontally packing lines)"
            )
    # Enforce AST-sprawl ratchets across CLI and backend crates so new codegen lands in `taut-mir`
    # lowering rather than re-expanding per-backend AST emitters (`D-23` / `D-25`).
    ast_caps = [
        ("crates/taut-cli/src", 5, 10, "centralize AST queries in crates/taut-syntax/src/ast_helpers.rs"),
        ("crates/taut-codegen/src", 0, 0, "taut-codegen is 100% single-source taut-mir; never re-introduce direct AST lowering"),
        ("crates/taut-llvm/src", 0, 0, "taut-llvm is 100% single-source taut-mir; never re-introduce direct AST lowering"),
    ]
    for rel_dir, ek_cap, st_cap, hint in ast_caps:
        ek = 0
        st = 0
        for p in sorted((ROOT / rel_dir).rglob("*.rs")):
            txt = p.read_text(encoding="utf-8")
            ek += txt.count("ExprKind::")
            st += txt.count("Stmt::")
        if ek > ek_cap:
            errors.append(
                f"[H15:ast-sprawl] {rel_dir} contains {ek} `ExprKind::` matches (cap <= {ek_cap}; {hint})"
            )
        if st > st_cap:
            errors.append(
                f"[H15:ast-sprawl] {rel_dir} contains {st} `Stmt::` matches (cap <= {st_cap}; {hint})"
            )
    # Enforce clean leaf crate boundaries for `taut-kova` and `taut-llvm` (`D-25`/`D-75`).
    kova_deps = _parse_cargo_deps_section(ROOT / "crates/taut-kova/Cargo.toml")
    for forbidden_dep in ("taut-llvm", "taut-codegen", "taut-wasm"):
        if forbidden_dep in kova_deps:
            errors.append(
                f"[H15:crate-dag] `taut-kova` must stay independent of `{forbidden_dep}`"
            )
    llvm_deps = _parse_cargo_deps_section(ROOT / "crates/taut-llvm/Cargo.toml")
    for forbidden_dep in ("taut-kova", "taut-rt", "taut-codegen"):
        if forbidden_dep in llvm_deps:
            errors.append(
                f"[H15:crate-dag] `taut-llvm` must stay independent of `{forbidden_dep}`"
            )
    if (ROOT / "crates/taut-wasm-playground").exists():
        errors.append(
            "[H15:crate-dag] retired crate `crates/taut-wasm-playground` must not be re-introduced (use Pure-Taut `packages/taut-compiler/playground/`)"
        )


def check_tcb_boundary(errors: list[str]) -> None:
    """Enforce explicit TCB manifest, threat model, and zero-escape kernel boundaries (`H16`, D-24)."""
    tm = ROOT / "docs/THREAT_MODEL.md"
    if not tm.is_file() or len(tm.read_text(encoding="utf-8").strip()) < 200:
        errors.append("[H16:tcb-boundary] missing or empty `docs/THREAT_MODEL.md`")
    tcb_files = [
        "crates/taut-prove/src/proof_kernel.rs",
        "crates/taut-prove/src/alethe.rs",
        "crates/taut-prove/src/dep_kernel.rs",
        "crates/taut-mir/src/lib.rs",
        "crates/taut-mir/src/cfg_audit.rs",
        "crates/taut-mir/src/eval.rs",
        "crates/taut-mir/src/eval_builtins.rs",
        "crates/taut-verify/src/receipt.rs",
        "crates/taut-verify/src/resolve.rs",
        "scripts/audit_proof_kernel_independent.py",
    ]
    for rel in tcb_files:
        if not (ROOT / rel).is_file():
            errors.append(f"[H16:tcb-boundary] missing declared TCB module `{rel}`")
    # Pure kernel modules must never invoke host subprocesses or network APIs.
    for rel in [
        "crates/taut-prove/src/proof_kernel.rs",
        "crates/taut-prove/src/alethe.rs",
        "crates/taut-prove/src/dep_kernel.rs",
        "crates/taut-verify/src/resolve.rs",
    ]:
        p = ROOT / rel
        if p.is_file():
            txt = p.read_text(encoding="utf-8")
            for forbidden in ("std::process::Command", "std::net::"):
                if forbidden in txt:
                    errors.append(
                        f"[H16:tcb-boundary] pure TCB kernel `{rel}` must not reference `{forbidden}`"
                    )
    # Enforce minimal dependency sets on `taut-syntax` and `taut-prove` [dependencies].
    syntax_deps = _parse_cargo_deps_section(ROOT / "crates/taut-syntax/Cargo.toml")
    if syntax_deps - {"serde"}:
        errors.append(
            f"[H16:tcb-boundary] `taut-syntax` unauthorized [dependencies]: {sorted(syntax_deps - {'serde'})}"
        )
    prove_allowed = {"taut-syntax", "taut-mir", "serde", "serde_json", "sha2"}
    prove_deps = _parse_cargo_deps_section(ROOT / "crates/taut-prove/Cargo.toml")
    if prove_deps - prove_allowed:
        errors.append(
            f"[H16:tcb-boundary] `taut-prove` unauthorized [dependencies]: {sorted(prove_deps - prove_allowed)}"
        )


def check_no_checked_in_generated_ll(errors: list[str]) -> None:
    """Reject checked-in generated `.ll` runtime blobs (`H17`, D-74 Wave 2).

    Only the 4 small hand-written LLVM IR helper templates under `crates/taut-llvm/runtime/ir/`
    are permitted in Git; Pure-Taut runtime modules compile on demand from embedded `.taut` sources.
    """
    import subprocess
    allowed_prefix = "crates/taut-llvm/runtime/ir/"
    res = subprocess.run(
        ["git", "ls-files", "*.ll"],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    if res.returncode == 0:
        for line in res.stdout.splitlines():
            p = line.strip()
            if p and not p.startswith(allowed_prefix):
                errors.append(
                    f"[H17:no-checked-in-ll] {p}: generated .ll blob must not be committed to Git "
                    f"(D-74: Pure-Taut runtime compiles on demand from embedded .taut sources)"
                )
    rt_ir_dir = ROOT / "crates/taut-rt-src/ir"
    if rt_ir_dir.is_dir():
        for p in sorted(rt_ir_dir.glob("*.ll")):
            rel = p.relative_to(ROOT).as_posix()
            errors.append(
                f"[H17:no-checked-in-ll] {rel}: retired generated runtime .ll file must not exist under crates/taut-rt-src/ir/"
            )


def check_c11_rt_ceiling(errors: list[str]) -> dict[str, int]:
    """Enforce zero `.c` files under `std/` and lock `crates/taut-rt-src/c/` raw + honest active LOC ceilings (`H18`, D-74).

    Counts ALL active preprocessed lines originating from `crates/taut-rt-src/c/` — both `.c` files
    AND same-directory `#include` headers (`taut_slab.h`, `taut_rt_core_gen.h`), deduplicating each
    local `.h` header once per build mode (`max` across translation units) so shared headers are
    neither hidden nor double-counted. Enforces tight ceilings on BOTH hand-written active C11 LOC
    (baseline 772L: .c=363L + taut_slab.h=409L; ceiling <= 800L) and total active C11 LOC including
    generated headers (baseline 1,019L: 772L hand-written + 247L taut_rt_core_gen.h; ceiling <= 1,050L).
    """
    stats = {
        "raw_total": 0,
        "raw_max": 8500,
        "active_c": 0,
        "active_handwritten_h": 0,
        "active_handwritten": 0,
        "active_handwritten_max": 800,
        "active_generated": 0,
        "active_total": 0,
        "active_total_max": 1050,
    }
    std_dir = ROOT / "std"
    if std_dir.is_dir():
        for p in sorted(std_dir.rglob("*.c")):
            rel = p.relative_to(ROOT).as_posix()
            errors.append(
                f"[H18:c11-rt-ceiling] {rel}: C source file forbidden under std/ (use Pure-Taut extern \"C\" / PAL)"
            )
    c_dir = ROOT / "crates/taut-rt-src/c"
    if c_dir.is_dir():
        c_dir_resolved = c_dir.resolve()
        total_loc = 0
        for p in sorted(c_dir.iterdir()):
            if p.is_file() and p.suffix in {".c", ".h"}:
                total_loc += len(p.read_text(encoding="utf-8").splitlines())
        stats["raw_total"] = total_loc
        max_c11_loc = stats["raw_max"]
        if total_loc > max_c11_loc:
            errors.append(
                f"[H18:c11-rt-ceiling] crates/taut-rt-src/c/ total LOC is {total_loc} (ceiling {max_c11_loc}); "
                f"migrate new runtime logic to Pure-Taut packages/taut-rt/ instead of growing C11"
            )
        if sys.platform != "win32":
            import shutil
            import subprocess
            clang_bin = shutil.which("clang")
            if clang_bin:
                per_c_loc: dict[str, int] = {}
                per_h_loc: dict[str, int] = {}
                for p in sorted(c_dir.glob("*.c")):
                    if p.name == "taut_cov.c":
                        continue
                    src = (
                        "#define TAUT_RT_PURE_TAUT_PAL 1\n"
                        "#define TAUT_RT_PURE_TAUT_CORE 1\n"
                        "#define TAUT_RT_PURE_TAUT_SYNC 1\n"
                        "#define TAUT_THREAD_SAFE 1\n"
                        "#define TAUT_USE_SYNC 1\n"
                        f'#include "{p.resolve()}"\n'
                    )
                    pp = subprocess.run([clang_bin, "-E", "-x", "c", "-"], input=src, text=True, capture_output=True)
                    if pp.returncode != 0:
                        errors.append(
                            f"[H18:c11-rt-ceiling] clang -E failed on {p.name}: {pp.stderr.strip()}"
                        )
                        continue
                    cur_local: str | None = None
                    tu_counts: dict[str, int] = {}
                    for raw in pp.stdout.splitlines():
                        if raw.startswith("# "):
                            m = re.match(r'# \d+ "([^"]+)"', raw)
                            if m:
                                inc_path = Path(m.group(1))
                                try:
                                    inc_resolved = inc_path.resolve()
                                except OSError:
                                    inc_resolved = inc_path
                                if inc_resolved.parent == c_dir_resolved:
                                    cur_local = inc_resolved.name
                                else:
                                    cur_local = None
                            continue
                        if cur_local is not None and raw.strip():
                            tu_counts[cur_local] = tu_counts.get(cur_local, 0) + 1
                    for fname, cnt in tu_counts.items():
                        if fname.endswith(".h"):
                            # Deduplicate each included local header once per build mode (max across TUs).
                            if cnt > per_h_loc.get(fname, 0):
                                per_h_loc[fname] = cnt
                        else:
                            per_c_loc[fname] = per_c_loc.get(fname, 0) + cnt
                active_c = sum(per_c_loc.values())
                active_gen = sum(v for k, v in per_h_loc.items() if k.endswith("_gen.h"))
                active_hw_h = sum(v for k, v in per_h_loc.items() if not k.endswith("_gen.h"))
                active_hw = active_c + active_hw_h
                active_total = active_hw + active_gen
                stats["active_c"] = active_c
                stats["active_handwritten_h"] = active_hw_h
                stats["active_handwritten"] = active_hw
                stats["active_generated"] = active_gen
                stats["active_total"] = active_total
                if active_hw > stats["active_handwritten_max"]:
                    errors.append(
                        f"[H18:c11-rt-ceiling] active Hosted Pure-Taut AOT hand-written C11 LOC is {active_hw} "
                        f"(.c={active_c}, local hand-written .h={active_hw_h}; ceiling {stats['active_handwritten_max']}); "
                        f"migrate runtime logic to Pure-Taut packages/taut-rt/ or guard under #ifndef TAUT_RT_PURE_TAUT_*"
                    )
                if active_total > stats["active_total_max"]:
                    errors.append(
                        f"[H18:c11-rt-ceiling] active Hosted Pure-Taut AOT total C11 LOC is {active_total} "
                        f"(hand-written={active_hw} + generated={active_gen}; ceiling {stats['active_total_max']})"
                    )
    return stats


def check_waitfree_drop_hotpath(errors: list[str]) -> None:
    """Enforce FPD-012 wait-free Perceus drop lookup hot-path across Pure-Taut, C11, and JIT (`H19`).

    Fails closed if `rt_rc_lookup_drop_abi`, `taut_rc_lookup_drop_c11`, `taut_rc_free_slow`, or
    `WaitFreeDropRegistry::lookup` ever acquires `taut_drops_lock_abi` / `pthread_mutex_lock` / `.lock(`.
    """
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

    c_path = ROOT / "crates/taut-rt-src/c/taut_perceus_core.c"
    c_src = re.sub(r"/\*.*?\*/", "", strip_line_comments(c_path.read_text(encoding="utf-8")), flags=re.S)
    c_lookup = _extract_brace_body(c_src, r"\btaut_rc_lookup_drop_c11\s*\([^)]*\)\s*\{")
    if c_lookup is None:
        errors.append("[H19:waitfree-drop-hotpath] missing `taut_rc_lookup_drop_c11` in crates/taut-rt-src/c/taut_perceus_core.c")
    else:
        for bad in ("taut_drops_lock_abi", "pthread_mutex_lock", "malloc(", "realloc(", "free("):
            if bad in c_lookup:
                errors.append(
                    f"[H19:waitfree-drop-hotpath] crates/taut-rt-src/c/taut_perceus_core.c: "
                    f"`taut_rc_lookup_drop_c11` must stay wait-free (found `{bad}`)"
                )
    c_free = _extract_brace_body(c_src, r"\bstatic\s+void\s+taut_rc_free_slow\s*\([^)]*\)\s*\{")
    if c_free is None:
        errors.append("[H19:waitfree-drop-hotpath] missing `taut_rc_free_slow` in crates/taut-rt-src/c/taut_perceus_core.c")
    else:
        for bad in ("taut_drops_lock_abi", "pthread_mutex_lock"):
            if bad in c_free:
                errors.append(
                    f"[H19:waitfree-drop-hotpath] crates/taut-rt-src/c/taut_perceus_core.c: "
                    f"`taut_rc_free_slow` must never directly acquire `{bad}`"
                )

    rs_path = ROOT / "crates/taut-rt/src/perceus.rs"
    rs_src = strip_line_comments(rs_path.read_text(encoding="utf-8"))
    rs_impl = _extract_brace_body(rs_src, r"\bimpl\s+WaitFreeDropRegistry\s*\{")
    rs_lookup = _extract_brace_body(rs_impl, r"\bfn\s+lookup\s*\([^)]*\)[^{]*\{") if rs_impl else None
    if rs_lookup is None:
        errors.append("[H19:waitfree-drop-hotpath] missing `WaitFreeDropRegistry::lookup` in crates/taut-rt/src/perceus.rs")
    elif ".lock(" in rs_lookup or "Mutex::" in rs_lookup:
        errors.append(
            "[H19:waitfree-drop-hotpath] crates/taut-rt/src/perceus.rs: "
            "`WaitFreeDropRegistry::lookup` must stay wait-free (found lock call)"
        )


def check_jit_mt_cache_hotpath(errors: list[str]) -> None:
    """Enforce FPD-016 unified `TautMtCache` + Biased RC hot-path under `-DTAUT_JIT_RUNTIME` (`H20`).

    Prevents regressing `TAUT_JIT_RUNTIME` (used by Cranelift JIT and statically linked `libkova.a`)
    to uncached `malloc`/`free`, shared-cache-line `TAUT_ATOMIC_ADD64(&g_live`/`&g_allocs`/`&g_reuse`,
    no-op `taut_rc_mark_shared`, or disabled biased `taut_tls_owner_tid`.
    """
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

    c_path = ROOT / "crates/taut-rt-src/c/taut_perceus_core.c"
    c_src = re.sub(r"/\*.*?\*/", "", strip_line_comments(c_path.read_text(encoding="utf-8")), flags=re.S)

    for fn_name, anchor in (
        ("taut_rc_inc", r"\bint64_t\s+taut_rc_inc\s*\([^)]*\)\s*\{"),
        ("taut_rc_dec", r"\bvoid\s+taut_rc_dec\s*\([^)]*\)\s*\{"),
        ("taut_rc_dec_in_drain", r"\btaut_rc_dec_in_drain\s*\([^)]*\)\s*\{"),
        ("taut_rc_inc_n_abi", r"\bvoid\s+taut_rc_inc_n_abi\s*\([^)]*\)\s*\{"),
    ):
        body = _extract_brace_body(c_src, anchor)
        if body is None:
            errors.append(f"[H20:jit-mt-cache-hotpath] missing `{fn_name}` in crates/taut-rt-src/c/taut_perceus_core.c")
        else:
            if "TAUT_JIT_RUNTIME" in body:
                errors.append(
                    f"[H20:jit-mt-cache-hotpath] `{fn_name}` must not bypass biased RC under `TAUT_JIT_RUNTIME`"
                )
            if "taut_tls_owner_tid" not in body:
                errors.append(
                    f"[H20:jit-mt-cache-hotpath] `{fn_name}` must check `taut_tls_owner_tid` biased fast path"
                )

    c_free = _extract_brace_body(c_src, r"\bstatic\s+void\s+taut_rc_free_slow\s*\([^)]*\)\s*\{")
    if c_free and re.search(r"TAUT_ATOMIC_SUB64\s*\(\s*&g_live\b", c_free):
        errors.append(
            "[H20:jit-mt-cache-hotpath] `taut_rc_free_slow` must not execute shared `TAUT_ATOMIC_SUB64(&g_live, ...)`"
        )

    for m in re.finditer(r"\bstatic\s+inline\s+TautObj\*\s+taut_rc_alloc_raw\s*\([^)]*\)\s*\{", c_src, re.M):
        body = _extract_brace_body(c_src[m.start():], r"^static\s+inline\s+TautObj\*\s+taut_rc_alloc_raw\s*\([^)]*\)\s*\{")
        if body and re.search(r"TAUT_ATOMIC_ADD64\s*\(\s*&(?:g_live|g_allocs)\b", body):
            errors.append(
                "[H20:jit-mt-cache-hotpath] `taut_rc_alloc_raw` must not execute shared `TAUT_ATOMIC_ADD64(&g_live/&g_allocs, ...)`"
            )

    if sys.platform != "win32":
        import shutil
        import subprocess
        clang_bin = shutil.which("clang")
        if clang_bin:
            pp_src = (
                "#define TAUT_JIT_RUNTIME 1\n"
                "#define TAUT_THREAD_SAFE 1\n"
                f'#include "{c_path.resolve()}"\n'
            )
            pp = subprocess.run([clang_bin, "-E", "-x", "c", "-"], input=pp_src, text=True, capture_output=True)
            if pp.returncode != 0:
                errors.append(f"[H20:jit-mt-cache-hotpath] clang -E failed under TAUT_JIT_RUNTIME: {pp.stderr.strip()}")
            else:
                lines: list[str] = []
                in_file = False
                target_str = str(c_path.resolve())
                for raw in pp.stdout.splitlines():
                    if raw.startswith("# "):
                        mm = re.match(r'# \d+ "([^"]+)"', raw)
                        if mm:
                            in_file = mm.group(1) == target_str
                        continue
                    if in_file:
                        lines.append(raw)
                jit_pp = "\n".join(lines)
                alloc_body = _extract_brace_body(jit_pp, r"\bstatic\s+inline\s+TautObj\*\s+taut_rc_alloc_raw\s*\([^)]*\)\s*\{")
                if not alloc_body:
                    errors.append("[H20:jit-mt-cache-hotpath] missing preprocessed `taut_rc_alloc_raw` under TAUT_JIT_RUNTIME")
                else:
                    for req in ("taut_mt_get_cache", "taut_slab_alloc", "taut_rt_core_biased_rc_init"):
                        if req not in alloc_body:
                            errors.append(
                                f"[H20:jit-mt-cache-hotpath] JIT `taut_rc_alloc_raw` missing `{req}` (regressed off L1 slab + TautMtCache)"
                            )
                    if re.search(r"__atomic_add_fetch\s*\(\s*&(?:g_live|g_allocs)\b", alloc_body):
                        errors.append(
                            "[H20:jit-mt-cache-hotpath] JIT `taut_rc_alloc_raw` must not atomically increment global `g_live`/`g_allocs`"
                        )
                free_body = _extract_brace_body(jit_pp, r"\bstatic\s+void\s+taut_rc_free_slow\s*\([^)]*\)\s*\{")
                if not free_body or "taut_mt_get_cache" not in free_body or "taut_slab_free" not in free_body:
                    errors.append(
                        "[H20:jit-mt-cache-hotpath] JIT `taut_rc_free_slow` must recycle via L1 `taut_slab_free` + `TautMtCache`"
                    )
                elif re.search(r"__atomic_sub_fetch\s*\(\s*&g_live\b", free_body):
                    errors.append(
                        "[H20:jit-mt-cache-hotpath] JIT `taut_rc_free_slow` must not atomically decrement global `g_live`"
                    )
                mark_body = _extract_brace_body(jit_pp, r"\bvoid\s+taut_rc_mark_shared\s*\([^)]*\)\s*\{")
                if not mark_body or "obj->rc" not in mark_body:
                    errors.append(
                        "[H20:jit-mt-cache-hotpath] JIT `taut_rc_mark_shared` must promote biased RC objects (must not be a no-op)"
                    )
                for stat_fn in ("taut_perceus_reset_stats", "taut_perceus_snapshot_stats"):
                    stat_body = _extract_brace_body(jit_pp, rf"\bvoid\s+{stat_fn}\s*\([^)]*\)\s*\{{")
                    if not stat_body or "g_mt_active_head" not in stat_body:
                        errors.append(
                            f"[H20:jit-mt-cache-hotpath] JIT `{stat_fn}` must aggregate/reset active `TautMtCache` entries"
                        )


def check_no_ghost_attrs(errors: list[str]) -> None:
    """Enforce zero undocumented compiler or stdlib ghost `@`-attributes (`H21`).

    Every `@`-attribute string matched by compiler passes in `crates/*/src/**/*.rs` or
    queried via `has_attr(..., "...")` in `std/**/*.taut` MUST be declared either in
    `crates/taut-syntax/src/lib.rs::is_builtin_attr_name` or via `pub attr` / `@builtin_attr(...)`
    in `std/**/*.taut` / `packages/**/*.taut`.
    """
    declared: set[str] = set()
    syntax_lib = (ROOT / "crates/taut-syntax/src/lib.rs").read_text(encoding="utf-8")
    m_bi = re.search(r"pub fn is_builtin_attr_name\(.*?\n\}", syntax_lib, re.S)
    if m_bi:
        for s in re.findall(r'"([^"]+)"', m_bi.group(0)):
            declared.add(s)

    for root_dir in ("std", "packages"):
        for p in iter_taut_files(root_dir):
            txt = strip_line_comments(p.read_text(encoding="utf-8"))
            for m in re.finditer(r'@builtin_attr\("([^"]+)"\)', txt):
                declared.add(m.group(1))
            rel_dir = p.parent.relative_to(ROOT / root_dir).as_posix()
            parts = [seg for seg in rel_dir.split("/") if seg and seg != "."]
            dom = parts[-1] if parts else ""
            # Map hyphenated package dirs like `taut-web` -> `taut_web` and short alias `web`.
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

    # Compiler-synthesized internal marker attributes (never user-writable).
    internal_synth = {
        "__taut_async_ctor",
        "__taut_async_poll",
        "__taut_async_frame_vars",
        "proof.fn",
    }
    # Explicitly retired attributes that exist ONLY to emit fail-closed parse/verify migration errors.
    retired_error_guards: dict[str, set[str]] = {
        "crates/taut-syntax/src/parser/items.rs": {"distinct", "bitfield", "bits", "ghost"},
        "crates/taut-verify/src/checker/distinct.rs": {"distinct"},
    }

    pat_eq = re.compile(r'\b(?:a|attr|at)\.name(?:\.as_str\(\))?\s*(?:==|!=)\s*"([^"]+)"')
    pat_has = re.compile(r'\b(?:fn_has_attr|has_attr|find_attr|get_attr)\s*\([^,]+,\s*"([^"]+)"')
    pat_matches = re.compile(r'matches!\s*\(\s*(?:a|attr|at)\.name\.as_str\(\)\s*,([^\)]+)\)', re.S)

    for p in sorted((ROOT / "crates").rglob("*.rs")):
        rel = p.relative_to(ROOT).as_posix()
        if "/tests/" in rel or rel.endswith("_tests.rs") or rel.endswith("/tests.rs"):
            continue
        txt = strip_line_comments(p.read_text(encoding="utf-8"))
        allowed_retired = retired_error_guards.get(rel, set())
        hits: list[tuple[int, str]] = []
        for rx in (pat_eq, pat_has):
            for m in rx.finditer(txt):
                hits.append((txt.count("\n", 0, m.start()) + 1, m.group(1)))
        for m in pat_matches.finditer(txt):
            ln = txt.count("\n", 0, m.start()) + 1
            for s in re.findall(r'"([^"]+)"', m.group(1)):
                hits.append((ln, s))
        for ln, attr_name in hits:
            if attr_name not in declared and attr_name not in internal_synth and attr_name not in allowed_retired:
                errors.append(
                    f"[H21:no-ghost-attrs] {rel}:{ln}: compiler matches undeclared ghost attribute `@{attr_name}` "
                    "(declare in `is_builtin_attr_name` or `std/`/`packages/` `pub attr`, or purge dead branch)"
                )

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
            rel = p.relative_to(ROOT).as_posix()
            if rel.endswith("_test.taut") or "/fixtures/" in rel:
                continue
            _scan_taut_file(p)


def check_crates_hard_lock(errors: list[str]) -> None:
    """Enforce Total `crates/` Hard Lock (`D-79` / `H23:crates-hard-lock`).

    Independently inspects all 4 git states under `crates/` unless explicit human
    break-glass env `TAUT_ALLOW_STAGE0_UNLOCK=1` is set:
      1. Committed edits `<base>..HEAD` (`origin/main` -> fallback `main` -> fallback `HEAD~1`),
      2. Staged edits (`git diff --cached`),
      3. Unstaged working-tree edits (`git diff`), and
      4. Untracked files (`git ls-files --others --exclude-standard`).
    """
    if os.environ.get("TAUT_ALLOW_STAGE0_UNLOCK") == "1":
        return
    import subprocess

    def _git(*args: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(["git", "-C", str(ROOT), *args], text=True, capture_output=True)

    if _git("rev-parse", "--is-inside-work-tree").returncode != 0:
        return

    touched: set[str] = set()

    # 1. Committed branch edits: origin/main -> main -> HEAD~1
    base_ref: str | None = None
    for cand in ("origin/main", "main"):
        if _git("rev-parse", "--verify", "--quiet", cand).returncode == 0:
            mb = _git("merge-base", cand, "HEAD")
            base_ref = mb.stdout.strip() if mb.returncode == 0 and mb.stdout.strip() else cand
            break
    if base_ref is None and _git("rev-parse", "--verify", "--quiet", "HEAD~1").returncode == 0:
        base_ref = "HEAD~1"
    if base_ref is not None:
        committed = _git("diff", "--name-only", f"{base_ref}..HEAD", "--", "crates/")
        if committed.returncode == 0:
            touched.update(l.strip() for l in committed.stdout.splitlines() if l.strip())

    # 2. Staged index edits
    staged = _git("diff", "--cached", "--name-only", "--", "crates/")
    if staged.returncode == 0:
        touched.update(l.strip() for l in staged.stdout.splitlines() if l.strip())

    # 3. Unstaged working-tree edits
    unstaged = _git("diff", "--name-only", "--", "crates/")
    if unstaged.returncode == 0:
        touched.update(l.strip() for l in unstaged.stdout.splitlines() if l.strip())

    # 4. Untracked files under crates/
    untracked = _git("ls-files", "--others", "--exclude-standard", "--", "crates/")
    if untracked.returncode == 0:
        touched.update(l.strip() for l in untracked.stdout.splitlines() if l.strip())

    for rel in sorted(touched):
        errors.append(
            f"[H23:crates-hard-lock] {rel}: `crates/` (Rust Stage-0) is strictly locked (`D-79`); "
            "implement compiler/verifier/receipt/comptime/backend changes in Pure Taut (`packages/taut-compiler/`, "
            "`packages/taut-kernel/`, `std/`, `kova`, `taut-lean`, `taut-kit`). "
            "(Break-glass override requires human `TAUT_ALLOW_STAGE0_UNLOCK=1`)"
        )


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
    check_arch_modularity_ratchets(errors)
    check_tcb_boundary(errors)
    check_no_checked_in_generated_ll(errors)
    h18 = check_c11_rt_ceiling(errors)
    check_waitfree_drop_hotpath(errors)
    check_jit_mt_cache_hotpath(errors)
    check_no_ghost_attrs(errors)
    check_compiler_enum_exhaustiveness(errors)
    check_crates_hard_lock(errors)
    if errors:
        print(f"Hygiene audit FAILED ({len(errors)} violation(s)):", file=sys.stderr)
        for e in errors:
            print(f"  - {e}", file=sys.stderr)
        return 1
    h18_desc = (
        f"H18 0 std/*.c & C11 rt {h18['raw_total']}/{h18['raw_max']} raw, "
        f"active {h18['active_total']}/{h18['active_total_max']} "
        f"(hand-written {h18['active_handwritten']}/{h18['active_handwritten_max']} "
        f"[.c={h18['active_c']} + .h={h18['active_handwritten_h']}] + generated {h18['active_generated']})"
    )
    print(
        "  [OK] Static hygiene audit PASSED (0 duplicate codecs, 0 raw tn_gpu_dispatch, "
        "0 hot const tables, 0 O(N^2) std/pkg concat loops, 0 stale doc caveats, "
        "0 legacy list_pop_shrink, 0 redundant float-literal Float32 casts, 0 hardcoded GGUF magic, "
        "0 retired @ghost/@bitfield/@bits/let _ =, 0 legacy text/SIMD/firewalled StdIntrinsic calls outside std/, "
        "single-source C11 runtime + zero duplicate FNV-1a/GPT-2 BPE tables outside std/, "
        "0 tracked .wasm binaries, canonical stdlib OOP APIs, authoritative docs/DECISIONS.md governance, "
        "H15 modularity (<=2250L, <=105KiB non-test .rs) & AST-sprawl ratchets, H16 TCB boundary & zero-escape kernel enforcement, "
        f"H17 0 checked-in generated .ll blobs, {h18_desc}, "
        "H19 wait-free Perceus drop lookup hot-path, H20 unified JIT TautMtCache + biased RC hot-path, "
        "H21 0 undeclared compiler/std ghost @-attributes, "
        "H22 3-tier closed compiler enum exhaustiveness in verify/ & mir/, "
        "H23 total crates/ hard lock)"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
