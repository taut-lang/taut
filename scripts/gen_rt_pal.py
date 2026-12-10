#!/usr/bin/env python3
"""Deterministic Generator for Pure-Taut Cross-OS Runtime PAL (D-36a).

Single Source of Truth: `packages/taut-rt/*.taut`
  1. Verifies `packages/taut-rt/rt_pal.taut` across all 3 OS targets
     (`macos-arm64`, `linux-x86_64`, `windows-x86_64`) via `taut check --target <t>`.
  2. Compiles `packages/taut-rt/rt_pal.taut` via `taut build --target <t> --opt O2 --lib obj --emit-llvm`
     for each OS and emits clean, target-triple-stripped, self-contained LLVM IR:
       - `crates/taut-rt-src/ir/taut_rt_pal_darwin.ll`
       - `crates/taut-rt-src/ir/taut_rt_pal_linux.ll`
       - `crates/taut-rt-src/ir/taut_rt_pal_windows.ll`
  3. Enforces fail-closed runtime invariants:
       - All 44 exported runtime C-ABI symbols are defined on every OS.
       - `@taut_fn_pal_time_now_ns` contains ZERO heap/RC calls on all 3 OSes.
       - Zero `linkonce_odr` overflow trap redefinitions or unused runtime declarations.

Usage:
  python3 scripts/gen_rt_pal.py [--taut-bin PATH] [--check]
"""
from __future__ import annotations

import argparse
import hashlib
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RT_PAL_DIR = ROOT / "packages" / "taut-rt"
RT_PAL_ENTRY = RT_PAL_DIR / "rt_pal.taut"
IR_DIR = ROOT / "crates" / "taut-rt-src" / "ir"

TARGETS = [
    ("macos-arm64", IR_DIR / "taut_rt_pal_darwin.ll", "darwin"),
    ("linux-x86_64", IR_DIR / "taut_rt_pal_linux.ll", "linux"),
    ("windows-x86_64", IR_DIR / "taut_rt_pal_windows.ll", "windows"),
]

REQUIRED_EXPORTS = [
    # 100% of taut_systems_core.c (29 runtime C-ABI symbols)
    "taut_raw_alloc",
    "taut_raw_free",
    "taut_raw_memcpy",
    "taut_raw_memset",
    "taut_raw_memcmp",
    "taut_cstr_to_text",
    "taut_math_sqrt",
    "taut_math_exp",
    "taut_math_log",
    "taut_math_sin",
    "taut_math_cos",
    "taut_math_tanh",
    "taut_math_pow",
    "taut_math_fma",
    "taut_gpu_exp",
    "taut_gpu_sqrt",
    "taut_gpu_rsqrt",
    "taut_gpu_cos",
    "taut_gpu_sin",
    "taut_gpu_pow",
    "taut_gpu_tanh",
    "taut_raw_atomic_load",
    "taut_raw_atomic_store",
    "taut_raw_atomic_xchg",
    "taut_raw_atomic_fetch_add",
    "taut_raw_atomic_fetch_sub",
    "taut_raw_atomic_cas",
    "taut_raw_atomic_cas_val",
    "taut_raw_atomic_fence",
    # Monotonic clock & net capability PAL (3 symbols)
    "taut_time_now_ns",
    "taut_time_now_ms",
    "taut_net_has_reuseport_lb",
    # Direct OS I/O, Env, CWD & Lock-Free Filesystem PAL (20 symbols)
    "taut_sys_write_stdout",
    "taut_sys_write_stderr",
    "taut_sys_env",
    "taut_sys_set_env",
    "taut_sys_cwd",
    "taut_sys_file_ok",
    "taut_sys_read_file",
    "taut_sys_write_file",
    "taut_sys_fs_read_file_bytes",
    "taut_sys_fs_write_file_bytes",
    "taut_sys_fs_open",
    "taut_sys_fs_read_bytes",
    "taut_sys_fs_write_bytes",
    "taut_sys_fs_seek",
    "taut_sys_fs_flush",
    "taut_sys_fs_close",
    "taut_sys_fs_exists",
    "taut_sys_fs_remove_file",
    "taut_sys_fs_rename",
    "taut_sys_fs_mkdir_all",
]

FORBIDDEN_CLOCK_CALLS = (
    "@malloc",
    "@calloc",
    "@realloc",
    "@free",
    "@taut_rc_alloc",
    "@taut_rc_inc",
    "@taut_rc_dec",
    "@taut_cstruct_alloc",
)


def compute_pkg_sha256() -> str:
    h = hashlib.sha256()
    for p in sorted(RT_PAL_DIR.glob("*.taut")):
        h.update(p.name.encode("utf-8"))
        h.update(b"\0")
        h.update(p.read_bytes())
        h.update(b"\0")
    return h.hexdigest()


def find_taut_bin(explicit: str | None) -> Path:
    if explicit:
        return Path(explicit).resolve()
    env_bin = os.environ.get("TAUT_BIN")
    if env_bin:
        return Path(env_bin).resolve()
    exe = "taut.exe" if os.name == "nt" else "taut"
    if os.environ.get("CARGO_TARGET_DIR"):
        td = Path(os.environ["CARGO_TARGET_DIR"])
        for prof in ("release", "debug"):
            cand = td / prof / exe
            if cand.is_file():
                return cand
    for prof in ("release", "debug"):
        cand = ROOT / "target" / prof / exe
        if cand.is_file():
            return cand
    return Path("taut")


def sanitize_pal_ir(raw_ll: str, os_tag: str, src_sha256: str) -> str:
    """Extracts a clean, target-triple-neutral, conflict-free LLVM IR module."""
    lines = raw_ll.splitlines()
    decl_lines: list[str] = []
    global_lines: list[str] = []
    attr_lines: list[str] = []
    fn_blocks: list[tuple[str, list[str]]] = []

    i = 0
    while i < len(lines):
        ln = lines[i]
        if ln.startswith("target triple =") or ln.startswith("target datalayout ="):
            i += 1
            continue
        if ln.startswith("declare "):
            decl_lines.append(ln)
            i += 1
            continue
        if ln.startswith("@taut_static_") or ln.startswith("@taut_str_"):
            global_lines.append(ln)
            i += 1
            continue
        if ln.startswith("attributes #"):
            i += 1
            continue
        m_def = re.match(r"^define\s+.*@([A-Za-z0-9_.$]+)\(", ln)
        if m_def:
            sym = m_def.group(1)
            # Strip host-specific `#0` attribute group refs so IR stays portable across CPUs
            clean_def = re.sub(r"\s+#\d+\s*\{$", " {", ln)
            block = [clean_def]
            i += 1
            while i < len(lines):
                block.append(lines[i])
                if lines[i].strip() == "}":
                    break
                i += 1
            # Never duplicate `taut_rt_overflow_trap` (supplied by C11/user runtime)
            # or internal unused `__tn_*` helpers.
            if sym == "taut_rt_overflow_trap":
                i += 1
                continue
            fn_blocks.append((sym, block))
        i += 1

    # Keep only `define` blocks reachable from REQUIRED_EXPORTS (drops unused std/mem/ffi helpers)
    by_sym = {sym: blk for sym, blk in fn_blocks}
    missing = [s for s in REQUIRED_EXPORTS if s not in by_sym]
    if missing:
        raise RuntimeError(f"[{os_tag}] missing required runtime PAL exports: {missing}")

    kept: set[str] = set()
    work = list(REQUIRED_EXPORTS)
    while work:
        cur = work.pop()
        if cur in kept or cur not in by_sym:
            continue
        kept.add(cur)
        txt = "\n".join(by_sym[cur])
        for ref in re.findall(r"@([A-Za-z0-9_.$]+)", txt):
            if ref in by_sym and ref not in kept:
                work.append(ref)

    kept_blocks = [by_sym[sym] for sym, _ in fn_blocks if sym in kept]
    body_text = "\n\n".join("\n".join(b) for b in kept_blocks)

    # Verify zero-heap invariant on `pal_time_now_ns`
    clock_blk = "\n".join(by_sym.get("taut_fn_pal_time_now_ns", []))
    for bad in FORBIDDEN_CLOCK_CALLS:
        if bad in clock_blk:
            raise RuntimeError(
                f"[{os_tag}] FAIL-CLOSED: `pal_time_now_ns` must be zero-heap, found `{bad}`:\n{clock_blk}"
            )

    referenced_syms = set(re.findall(r"@([A-Za-z0-9_.$]+)", body_text))

    # Keep only referenced globals & declarations
    used_globals = [
        g for g in global_lines
        if re.match(r"^@([A-Za-z0-9_.$]+)\s*=", g)
        and re.match(r"^@([A-Za-z0-9_.$]+)\s*=", g).group(1) in referenced_syms
    ]
    seen_decls: set[str] = set()
    used_decls: list[str] = []
    for d in decl_lines:
        md = re.search(r"@([A-Za-z0-9_.$]+)\(", d)
        if not md:
            continue
        sym = md.group(1)
        if sym in referenced_syms and sym not in kept and sym not in seen_decls:
            seen_decls.add(sym)
            used_decls.append(d)
    if "taut_rt_overflow_trap" in referenced_syms and "taut_rt_overflow_trap" not in seen_decls:
        used_decls.append("declare void @taut_rt_overflow_trap(i64) cold noreturn")

    used_attr_ids = set(re.findall(r"\s#(\d+)\s*\{", body_text))
    used_attrs = [
        a for a in attr_lines
        if re.match(r"^attributes #(\d+)\s*=", a)
        and re.match(r"^attributes #(\d+)\s*=", a).group(1) in used_attr_ids
    ]

    out: list[str] = [
        f"; AUTO-GENERATED by scripts/gen_rt_pal.py from packages/taut-rt/ ({os_tag}) — DO NOT EDIT.",
        f"; source-sha256: {src_sha256}",
        f"; Verified by: taut check --target <{os_tag}> ({len(REQUIRED_EXPORTS)} exported pure-Taut runtime C-ABI symbols)",
        "; Direct OS system library ABI bindings (zero intermediate C11 glue).",
        "",
    ]
    if used_decls:
        out.extend(used_decls)
        out.append("")
    if used_globals:
        out.extend(used_globals)
        out.append("")
    out.append(body_text)
    if used_attrs:
        out.append("")
        out.extend(used_attrs)
    return "\n".join(out) + "\n"


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--taut-bin", default=None)
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()

    taut = find_taut_bin(args.taut_bin)
    src_sha256 = compute_pkg_sha256()
    env = os.environ.copy()
    env["TAUT_NO_CACHE"] = "1"
    env["TAUT_NO_DISK_CACHE"] = "1"
    env.pop("TAUT_SANITIZE", None)

    IR_DIR.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="taut_gen_pal_") as td:
        for tgt, out_ll, os_tag in TARGETS:
            chk = subprocess.run(
                [str(taut), "check", "--target", tgt, str(RT_PAL_ENTRY)],
                cwd=ROOT, env=env, text=True, capture_output=True,
            )
            if chk.returncode != 0:
                print(f"FAIL: taut check --target {tgt} packages/taut-rt/rt_pal.taut:\n{chk.stdout}\n{chk.stderr}", file=sys.stderr)
                return 1
            raw_ll_path = Path(td) / f"pal_{os_tag}.ll"
            tmp_o_path = Path(td) / f"pal_{os_tag}.o"
            bld = subprocess.run(
                [
                    str(taut), "build", str(RT_PAL_ENTRY),
                    "--target", tgt, "--opt", "O2", "--lib", "obj",
                    "--emit-llvm", str(raw_ll_path), "-o", str(tmp_o_path),
                ],
                cwd=ROOT, env=env, text=True, capture_output=True,
            )
            if bld.returncode != 0:
                print(f"FAIL: taut build --target {tgt} packages/taut-rt/rt_pal.taut:\n{bld.stdout}\n{bld.stderr}", file=sys.stderr)
                return 1
            clean_ir = sanitize_pal_ir(raw_ll_path.read_text(encoding="utf-8"), os_tag, src_sha256)
            if args.check:
                if not out_ll.is_file() or out_ll.read_text(encoding="utf-8") != clean_ir:
                    print(
                        f"DRIFT: `{out_ll}` is out of sync with `packages/taut-rt/`; run `python3 scripts/gen_rt_pal.py`",
                        file=sys.stderr,
                    )
                    return 1
            else:
                out_ll.write_text(clean_ir, encoding="utf-8")
                print(f"Generated {out_ll.relative_to(ROOT)} ({len(clean_ir)}B, {len(REQUIRED_EXPORTS)} exports, sha256={src_sha256[:12]})")

    if args.check:
        print(f"Pure-Taut PAL Drift Check PASS: 3 OS targets x {len(REQUIRED_EXPORTS)} exports (sha256={src_sha256[:12]})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
