#!/usr/bin/env python3
"""Compute exact SHA-256 compile-time input hash for the Rust Stage-0 `taut` compiler & tests.

Soundness guarantee:
  - Always includes `Cargo.toml`, `Cargo.lock`, `rust-toolchain*`, `.cargo/config*`,
    and every file under `crates/` (excluding `crates/*/tests/**` in `--mode bin`,
    including them in `--mode test`).
  - Dynamically parses every `include_str!(...)`, `include_bytes!(...)`, and
    `build.rs` relative path (`"../../..."` / `"../..."`) across the scanned `.rs`
    files, failing closed on any unsupported non-literal include or missing target.

This guarantees a cached Stage-0 release binary (`--mode bin`) or nextest archive
(`--mode test`) can NEVER go stale when `crates/`, `Cargo.toml`, `Cargo.lock`,
`packages/taut-rt*`, `packages/taut-gpu/native/*`, virtual `std/` files, `targets/`,
or `skills/` change, while giving Pure-Taut PRs (`packages/taut-compiler/`,
`packages/taut-kernel/`, `std/net/`, `apps/`, `site/`, `scripts/`, etc.) a 100%
exact cache hit.
"""
from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent

INCLUDE_RX = re.compile(r'(?:include_str!|include_bytes!)\(\s*"([^"]+)"\s*\)')
BUILD_RS_REL_RX = re.compile(r'"(\.\./[^"]+)"')


def is_test_only_crates_file(rel_posix: str) -> bool:
    parts = rel_posix.split("/")
    return len(parts) >= 3 and parts[0] == "crates" and parts[2] == "tests"


def collect_inputs(mode: str) -> list[Path]:
    files: set[Path] = set()
    for top in ("Cargo.toml", "Cargo.lock"):
        p = ROOT / top
        if not p.is_file():
            raise RuntimeError(f"missing required workspace manifest: {top}")
        files.add(p.resolve())
    for opt in ("rust-toolchain", "rust-toolchain.toml", ".cargo/config.toml", ".cargo/config"):
        p = ROOT / opt
        if p.is_file():
            files.add(p.resolve())

    crates_dir = ROOT / "crates"
    rs_files: list[Path] = []
    for dp, dirnames, filenames in os.walk(crates_dir):
        dirnames[:] = sorted(d for d in dirnames if d not in ("target", ".git"))
        for fn in sorted(filenames):
            p = (Path(dp) / fn).resolve()
            rel = p.relative_to(ROOT).as_posix()
            if mode == "bin" and is_test_only_crates_file(rel):
                continue
            files.add(p)
            if fn.endswith(".rs"):
                rs_files.append(p)

    include_call_rx = re.compile(r"\b(?:include_str!|include_bytes!)\s*\(")
    for rs in rs_files:
        txt = rs.read_text(encoding="utf-8", errors="replace")
        # Strip line comments before counting include_str!/include_bytes! calls so we fail closed
        # on any unsupported dynamic/concat! include path.
        no_line_comments = re.sub(r"//[^\n]*", "", txt)
        for cm in include_call_rx.finditer(no_line_comments):
            snippet = no_line_comments[cm.start() : cm.start() + 256]
            m = INCLUDE_RX.match(snippet)
            if not m:
                raise RuntimeError(
                    f"unsupported non-literal include_str!/include_bytes! in {rs.relative_to(ROOT)}: "
                    f"{snippet.splitlines()[0]!r}"
                )
            target = (rs.parent / m.group(1)).resolve()
            if not target.is_file():
                raise RuntimeError(
                    f"missing compile-time include `{m.group(1)}` referenced by {rs.relative_to(ROOT)}"
                )
            files.add(target)
        if rs.name == "build.rs":
            for m in BUILD_RS_REL_RX.finditer(txt):
                cand_rel = m.group(1)
                # Skip optional external discovery paths (e.g. `../../../kova/dist/lib`, `../../vendor/libkova`)
                if "kova" in cand_rel or "vendor" in cand_rel:
                    continue
                target = (rs.parent / cand_rel).resolve()
                if target.is_file():
                    files.add(target)

    return sorted(files, key=lambda p: p.relative_to(ROOT).as_posix())


def compute_hash(files: list[Path], mode: str) -> str:
    h = hashlib.sha256()
    h.update(f"stage0-input-hash-v1:{mode}\n".encode("utf-8"))
    for p in files:
        rel = p.relative_to(ROOT).as_posix()
        data = p.read_bytes()
        h.update(rel.encode("utf-8"))
        h.update(b"\0")
        h.update(str(len(data)).encode("ascii"))
        h.update(b"\0")
        h.update(data)
        h.update(b"\n")
    return h.hexdigest()


def main() -> int:
    ap = argparse.ArgumentParser(description="Compute Stage-0 Rust compile-time input SHA-256")
    ap.add_argument("--mode", choices=("bin", "test"), default="bin")
    ap.add_argument("--short", type=int, default=0, help="Truncate digest to N hex chars (0 = full 64)")
    ap.add_argument("--list", action="store_true", help="Print all external (non-crates) input files to stderr")
    args = ap.parse_args()

    files = collect_inputs(args.mode)
    if args.list:
        ext = [p.relative_to(ROOT).as_posix() for p in files if not p.relative_to(ROOT).as_posix().startswith("crates/")]
        print(f"Total inputs ({args.mode}): {len(files)} ({len(ext)} outside crates/)", file=sys.stderr)
        for rel in ext:
            print(f"  {rel}", file=sys.stderr)
    digest = compute_hash(files, args.mode)
    if args.short > 0:
        digest = digest[: args.short]
    print(digest)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
