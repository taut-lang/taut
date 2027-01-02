#!/usr/bin/env python3
"""Permanent Per-Package 100% Proof-Coverage Lock & Shrink-Only Allowlist Ratchet (Rule A-12).

Enforces fail-closed governance over `verify/proof_coverage_allowlist.txt`:
  1. Static ratchet (`--check-ratchet`, also invoked by `H26:proof-coverage-ratchet` in
     `scripts/audit_hygiene.py`):
     - Validates allowlist syntax, uniqueness, and repo path existence.
     - Against base ref (`origin/main` when `verify/proof_coverage_allowlist.txt` exists there):
       * Rejects removing or downgrading any `LOCKED_100` package;
       * Rejects raising `ffi_max` on any `LOCKED_100` or `FFI_MAX` package;
       * Rejects adding ANY new `ALLOWLIST <pkg> <fn>` entry;
       * Rejects introducing ANY new `< 100%` package (new packages MUST enter as `LOCKED_100`).
       * Allows shrinking `ALLOWLIST`, lowering `ffi_max`, promoting `< 100%` -> `LOCKED_100`,
         and adding new `LOCKED_100` packages.
  2. Live Pure-Taut Stage-3 verification (`--verify-live --tautc <path>`):
     - Runs Pure-Taut `tautc check --std std --proof-coverage-json` on every `LOCKED_100`
       package (`--require-full-coverage` when `ffi_max == 0`) and (unless `--only-locked`)
       every tracked `< 100%` package.
     - Fails closed if any `LOCKED_100` package drops below 100.0% safe coverage (`safeN > 0`
       or `unsafe > ffi_max` or `total_fns == 0`), or if any `< 100%` package exhibits an
       unlisted safe gap or `unsafe > ffi_max`.
  3. Built-in positive & negative self-tests (`--self-test`).

Usage:
    python3 scripts/audit_proof_coverage_ratchet.py --self-test
    python3 scripts/audit_proof_coverage_ratchet.py --check-ratchet
    python3 scripts/audit_proof_coverage_ratchet.py --tautc target/release/tautc --verify-live
"""

from __future__ import annotations

import argparse
import concurrent.futures
import dataclasses
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_ALLOWLIST_REL = "verify/proof_coverage_allowlist.txt"

LOCKED_RE = re.compile(r"^LOCKED_100\s+(\S+)\s+\(ffi_max=(\d+)\)$")
FFI_MAX_RE = re.compile(r"^FFI_MAX\s+(\S+)\s+(\d+)$")
ALLOWLIST_RE = re.compile(r"^ALLOWLIST\s+(\S+)\s+(\S+)$")


@dataclasses.dataclass
class RatchetPolicy:
    locked_100: Dict[str, int]  # pkg -> ffi_max
    ffi_max_partial: Dict[str, int]  # partial pkg -> ffi_max
    allowlist: Dict[str, Set[str]]  # partial pkg -> allowed fn keys (`fn_name` or `subpath::fn_name`)

    @property
    def partial_packages(self) -> Set[str]:
        return set(self.ffi_max_partial.keys()) | set(self.allowlist.keys())


def parse_allowlist(text: str, source_label: str = DEFAULT_ALLOWLIST_REL) -> Tuple[RatchetPolicy, List[str]]:
    locked_100: Dict[str, int] = {}
    ffi_max_partial: Dict[str, int] = {}
    allowlist: Dict[str, Set[str]] = {}
    errors: List[str] = []

    for lineno, raw in enumerate(text.splitlines(), 1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        m_lock = LOCKED_RE.match(line)
        if m_lock:
            pkg, fmax = m_lock.group(1), int(m_lock.group(2))
            if pkg in locked_100:
                errors.append(f"{source_label}:{lineno}: duplicate LOCKED_100 for `{pkg}`")
            else:
                locked_100[pkg] = fmax
            continue
        m_ffi = FFI_MAX_RE.match(line)
        if m_ffi:
            pkg, fmax = m_ffi.group(1), int(m_ffi.group(2))
            if pkg in ffi_max_partial:
                errors.append(f"{source_label}:{lineno}: duplicate FFI_MAX for `{pkg}`")
            else:
                ffi_max_partial[pkg] = fmax
            continue
        m_al = ALLOWLIST_RE.match(line)
        if m_al:
            pkg, fn_key = m_al.group(1), m_al.group(2)
            bucket = allowlist.setdefault(pkg, set())
            if fn_key in bucket:
                errors.append(f"{source_label}:{lineno}: duplicate ALLOWLIST entry `{pkg} {fn_key}`")
            else:
                bucket.add(fn_key)
            continue
        errors.append(f"{source_label}:{lineno}: malformed allowlist directive `{line}`")

    for pkg in sorted(set(locked_100.keys()) & (set(ffi_max_partial.keys()) | set(allowlist.keys()))):
        errors.append(
            f"{source_label}: package `{pkg}` cannot appear in both LOCKED_100 and ALLOWLIST/FFI_MAX"
        )
    for pkg in sorted(set(allowlist.keys()) - set(ffi_max_partial.keys())):
        errors.append(f"{source_label}: partial package `{pkg}` with ALLOWLIST entries must declare FFI_MAX")

    if not locked_100:
        errors.append(f"{source_label}: policy must declare at least one LOCKED_100 package (fail-closed)")

    return RatchetPolicy(locked_100=locked_100, ffi_max_partial=ffi_max_partial, allowlist=allowlist), errors


def check_ratchet_transition(base: RatchetPolicy, head: RatchetPolicy) -> List[str]:
    """Fail-closed monotonic shrink-only ratchet comparison (`base` -> `head`)."""
    errors: List[str] = []

    # 1. LOCKED_100 packages may NEVER be removed, downgraded, or have ffi_max raised.
    for pkg, old_fmax in sorted(base.locked_100.items()):
        if pkg not in head.locked_100:
            if pkg in head.partial_packages:
                errors.append(
                    f"[A-12:ratchet] forbidden LOCKED_100 downgrade: `{pkg}` demoted from LOCKED_100 to partial ALLOWLIST"
                )
            else:
                errors.append(f"[A-12:ratchet] forbidden LOCKED_100 removal: `{pkg}` removed from lockfile")
            continue
        new_fmax = head.locked_100[pkg]
        if new_fmax > old_fmax:
            errors.append(
                f"[A-12:ratchet] forbidden ffi_max increase on LOCKED_100 `{pkg}`: {old_fmax} -> {new_fmax}"
            )

    # 2. Partial packages: NO new <100% packages, NO raised ffi_max, NO new ALLOWLIST entries!
    for pkg in sorted(head.partial_packages):
        if pkg not in base.partial_packages:
            errors.append(
                f"[A-12:ratchet] forbidden new <100% package `{pkg}` in allowlist (new packages MUST enter as LOCKED_100)"
            )
            continue
        old_fmax = base.ffi_max_partial.get(pkg, 0)
        new_fmax = head.ffi_max_partial.get(pkg, 0)
        if new_fmax > old_fmax:
            errors.append(
                f"[A-12:ratchet] forbidden FFI_MAX increase on `{pkg}`: {old_fmax} -> {new_fmax}"
            )
        old_fns = base.allowlist.get(pkg, set())
        new_fns = head.allowlist.get(pkg, set())
        added = sorted(new_fns - old_fns)
        if added:
            sample = ", ".join(added[:5])
            suffix = f" (+{len(added) - 5} more)" if len(added) > 5 else ""
            errors.append(
                f"[A-12:ratchet] forbidden ALLOWLIST growth on `{pkg}`: +{len(added)} entry(ies) ({sample}{suffix}); "
                "allowlist is shrink-only!"
            )

    return errors


def load_git_file(ref: str, rel_path: str) -> Optional[str]:
    proc = subprocess.run(
        ["git", "-C", str(REPO_ROOT), "show", f"{ref}:{rel_path}"],
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        return None
    return proc.stdout


def check_ratchet_hygiene(
    errors: List[str],
    allowlist_rel: str = DEFAULT_ALLOWLIST_REL,
    base_ref: Optional[str] = None,
) -> None:
    """Entry point invoked by `H26:proof-coverage-ratchet` in `scripts/audit_hygiene.py`."""
    allowlist_path = REPO_ROOT / allowlist_rel
    if not allowlist_path.is_file():
        errors.append(f"[H26:proof-coverage-ratchet] missing `{allowlist_rel}`")
        return

    head_policy, parse_errs = parse_allowlist(allowlist_path.read_text(encoding="utf-8"), allowlist_rel)
    for pe in parse_errs:
        errors.append(f"[H26:proof-coverage-ratchet] {pe}")
    if parse_errs:
        return

    # Verify all declared targets exist in the repository.
    for pkg in sorted(set(head_policy.locked_100.keys()) | head_policy.partial_packages):
        if not (REPO_ROOT / pkg).exists():
            errors.append(f"[H26:proof-coverage-ratchet] declared target `{pkg}` does not exist in repo")

    # Enforce mandatory core LOCKED_100 invariants (never silently dropped even on first commit).
    # Maps package path -> maximum audited `ffi_max` cap (`0` for pure packages).
    mandatory_locked: Dict[str, int] = {
        "packages/taut-compiler/syntax": 0,
        "packages/taut-compiler/loader": 0,
        "packages/taut-compiler/mir": 0,
        "packages/taut-compiler/driver": 0,
        "packages/taut-compiler/driver/spec": 0,
        "packages/taut-compiler/lsp": 0,
        "packages/taut-compiler/playground": 0,
        "packages/taut-compiler/comptime": 0,
        "packages/taut-compiler/verify": 0,
        "packages/taut-kernel": 0,
        "packages/taut-audit": 0,
        "packages/taut-rt-core": 0,
        "packages/taut-rt/proofs": 0,
        "packages/taut-rt/alloc": 30,
        "packages/taut-rt/sync/native": 67,
        "packages/taut-rt/zero_c": 122,
        "packages/taut-rt/sync": 209,
        "packages/taut-rt/core": 224,
    }
    for req_pkg, max_ffi in mandatory_locked.items():
        if req_pkg not in head_policy.locked_100:
            errors.append(f"[H26:proof-coverage-ratchet] mandatory package `{req_pkg}` MUST be LOCKED_100")
        elif max_ffi == 0 and head_policy.locked_100[req_pkg] != 0:
            errors.append(
                f"[H26:proof-coverage-ratchet] mandatory pure package `{req_pkg}` MUST have ffi_max=0"
            )
        elif head_policy.locked_100[req_pkg] > max_ffi:
            errors.append(
                f"[H26:proof-coverage-ratchet] mandatory package `{req_pkg}` ffi_max={head_policy.locked_100[req_pkg]} exceeds audited cap {max_ffi}"
            )

    ref = base_ref or os.environ.get("TAUT_RATCHET_BASE_REF", "origin/main")
    base_text = load_git_file(ref, allowlist_rel)
    if base_text is not None:
        base_policy, base_errs = parse_allowlist(base_text, f"{ref}:{allowlist_rel}")
        if base_errs:
            for be in base_errs:
                errors.append(f"[H26:proof-coverage-ratchet] base policy invalid: {be}")
        else:
            for re_err in check_ratchet_transition(base_policy, head_policy):
                errors.append(f"[H26:proof-coverage-ratchet] {re_err}")


def find_tautc(explicit: Optional[str]) -> str:
    if explicit:
        return explicit
    for cand in (REPO_ROOT / "target" / "release" / "tautc", REPO_ROOT / "target" / "tautc"):
        if cand.is_file() and os.access(cand, os.X_OK):
            return str(cand)
    which = shutil.which("tautc")
    if which:
        return which
    raise SystemExit("error: could not locate Pure-Taut `tautc` binary; pass `--tautc <path>`")


def run_tautc_coverage(
    tautc: str,
    std_dir: Path,
    cache_dir: Path,
    target: str,
    require_full: bool,
    target_triple: Optional[str] = None,
) -> Tuple[int, Dict]:
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as tf:
        out_json = tf.name
    try:
        cmd = [
            tautc,
            "check",
            "--std",
            str(std_dir),
            "--cache-dir",
            str(cache_dir),
            "--no-verify-watchdog",
            "--proof-coverage-json",
            "--proof-coverage-out",
            out_json,
        ]
        if target_triple:
            cmd.extend(["--target", target_triple])
        cmd.append("--require-full-coverage" if require_full else "--allow-partial-coverage")
        cmd.append(target)
        proc = subprocess.run(cmd, cwd=str(REPO_ROOT), stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
        if not os.path.isfile(out_json) or os.path.getsize(out_json) == 0:
            return proc.returncode, {
                "target": target,
                "error": f"no JSON coverage output (rc={proc.returncode}): {proc.stderr.strip()[:240]}",
            }
        return proc.returncode, json.loads(Path(out_json).read_text(encoding="utf-8"))
    finally:
        if os.path.exists(out_json):
            os.unlink(out_json)


def entry_matches_allowlist(pkg: str, entry: Dict, allowed: Set[str]) -> bool:
    fn_name = str(entry.get("fn_name", ""))
    if fn_name in allowed:
        return True
    file_p = str(entry.get("file", ""))
    pref = pkg.rstrip("/") + "/"
    sub = file_p[len(pref) :] if file_p.startswith(pref) else os.path.basename(file_p)
    return f"{sub}::{fn_name}" in allowed


def _target_source_bytes(pkg: str) -> int:
    """Estimate verification work for LPT (Longest Processing Time First) scheduling."""
    p = REPO_ROOT / pkg
    if p.is_file():
        return p.stat().st_size
    if p.is_dir():
        return sum(
            f.stat().st_size
            for f in p.rglob("*.taut")
            if f.is_file() and not f.name.endswith("_test.taut")
        )
    return 0


def order_lpt_targets(pkgs: List[str]) -> List[str]:
    """Order targets heaviest-first (LPT) with deterministic lexicographical tie-breaking."""
    return sorted(pkgs, key=lambda pkg: (-_target_source_bytes(pkg), pkg))


def verify_live(
    tautc: str,
    policy: RatchetPolicy,
    std_dir: Path,
    cache_dir: Path,
    only_locked: bool = False,
    target_triple: Optional[str] = None,
    jobs: int = 1,
) -> List[str]:
    failures: List[str] = []
    workers = max(1, jobs)

    print("=== A-12 Live Gate 1: LOCKED_100 Packages & Safe Modules ===")
    # Schedule heaviest targets first (LPT) when parallelized so large packages like
    # `packages/taut-compiler/verify` start at t=0 rather than tail-straggling, while
    # still reporting results in deterministic alphabetical order.
    locked_items = (
        [(pkg, policy.locked_100[pkg]) for pkg in order_lpt_targets(list(policy.locked_100.keys()))]
        if workers > 1
        else sorted(policy.locked_100.items())
    )

    def _run_locked(item: Tuple[str, int]) -> Tuple[str, int, int, Dict]:
        pkg, fmax = item
        slug = pkg.replace("/", "_").replace(".", "_")
        pkg_cache = cache_dir / slug
        pkg_cache.mkdir(parents=True, exist_ok=True)
        rc, data = run_tautc_coverage(
            tautc, std_dir, pkg_cache, pkg, require_full=(fmax == 0), target_triple=target_triple
        )
        return pkg, fmax, rc, data

    if workers == 1:
        locked_results = [_run_locked(it) for it in locked_items]
    else:
        with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
            locked_results = sorted(ex.map(_run_locked, locked_items), key=lambda row: row[0])

    for pkg, fmax, rc, data in locked_results:
        if "error" in data:
            failures.append(f"LOCKED_100 `{pkg}` failed: {data['error']}")
            print(f"  FAIL  {pkg:<44} {data['error']}")
            continue
        tot = int(data.get("total_fns", 0))
        pro = int(data.get("auto_proved", 0)) + int(data.get("external_lean", 0))
        needs = int(data.get("needs_proof", 0))
        ents = data.get("entries", [])
        unsafe_n = sum(1 for e in ents if e.get("gap_reason") == "unsafe_or_extern")
        safe_n = needs - unsafe_n
        if fmax == 0:
            ok = rc == 0 and bool(data.get("full_coverage_ok")) and tot > 0 and needs == 0 and unsafe_n == 0
        else:
            ok = tot > 0 and safe_n == 0 and unsafe_n <= fmax
        status = "PASS" if ok else "FAIL"
        safe_tot = max(tot - unsafe_n, 1)
        safe_pct = 100.0 * pro / safe_tot if tot > unsafe_n else 0.0
        print(
            f"  {status}  {pkg:<44} {pro:>4}/{tot:<4} (safe={safe_pct:5.1f}%, unsafe={unsafe_n}/{fmax}, safeN={safe_n})"
        )
        if not ok:
            uncov = [
                f"{e.get('fn_name', '?')}({e.get('gap_reason', '?')})"
                for e in ents
                if e.get("bucket") == "NeedsProofOrSpec" and e.get("gap_reason") != "unsafe_or_extern"
            ][:10]
            uncov_note = f", uncovered={uncov}" if uncov else ""
            failures.append(
                f"LOCKED_100 `{pkg}` violated lock (rc={rc}, proved={pro}/{tot}, unsafe={unsafe_n}, ffi_max={fmax}, safeN={safe_n}{uncov_note})"
            )

    if not only_locked:
        print("\n=== A-12 Live Gate 2: Shrink-Only ALLOWLIST Partial Packages ===")
        partial_pkgs = (
            order_lpt_targets(list(policy.partial_packages))
            if workers > 1
            else sorted(policy.partial_packages)
        )

        def _run_partial(pkg: str) -> Tuple[str, int, Dict]:
            slug = pkg.replace("/", "_").replace(".", "_")
            pkg_cache = cache_dir / slug
            pkg_cache.mkdir(parents=True, exist_ok=True)
            rc, data = run_tautc_coverage(
                tautc, std_dir, pkg_cache, pkg, require_full=False, target_triple=target_triple
            )
            return pkg, rc, data

        if workers == 1:
            partial_results = [_run_partial(p) for p in partial_pkgs]
        else:
            with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
                partial_results = sorted(ex.map(_run_partial, partial_pkgs), key=lambda row: row[0])

        for pkg, rc, data in partial_results:
            fmax = policy.ffi_max_partial.get(pkg, 0)
            allowed = policy.allowlist.get(pkg, set())
            if "error" in data:
                failures.append(f"ALLOWLIST `{pkg}` failed: {data['error']}")
                print(f"  FAIL  {pkg:<44} {data['error']}")
                continue
            tot = int(data.get("total_fns", 0))
            pro = int(data.get("auto_proved", 0)) + int(data.get("external_lean", 0))
            ents = data.get("entries", [])
            unsafe_n = sum(1 for e in ents if e.get("gap_reason") == "unsafe_or_extern")
            unlisted: List[str] = []
            for e in ents:
                if e.get("bucket") == "NeedsProofOrSpec" and e.get("gap_reason") != "unsafe_or_extern":
                    if not entry_matches_allowlist(pkg, e, allowed):
                        unlisted.append(f"{e.get('fn_name')}@{e.get('file')}:{e.get('line')}")
            ok = tot > 0 and unsafe_n <= fmax and len(unlisted) == 0
            status = "PASS" if ok else "FAIL"
            pct = 100.0 * pro / tot if tot else 0.0
            print(
                f"  {status}  {pkg:<44} {pro:>4}/{tot:<4} ({pct:5.1f}%, unsafe={unsafe_n}/{fmax}, allowlist={len(allowed)}, unlisted={len(unlisted)})"
            )
            if unsafe_n > fmax:
                failures.append(f"ALLOWLIST `{pkg}` exceeded FFI_MAX: unsafe={unsafe_n} > {fmax}")
            if unlisted:
                sample = ", ".join(unlisted[:5])
                failures.append(
                    f"ALLOWLIST `{pkg}` has {len(unlisted)} unlisted safe gap(s): {sample}"
                )

    return failures


def run_self_tests(tautc: Optional[str] = None) -> int:
    """Positive & negative unit tests proving A-12 ratchet rejects all regressions & growth."""
    base_txt = """
LOCKED_100 pkg/driver (ffi_max=0)
LOCKED_100 pkg/pal (ffi_max=2)
FFI_MAX pkg/partial 5
ALLOWLIST pkg/partial fn_a
ALLOWLIST pkg/partial fn_b
"""
    base, errs = parse_allowlist(base_txt, "base")
    assert not errs, f"unexpected base parse errors: {errs}"

    # POS 1: Shrinking allowlist (removing fn_b) -> PASS
    p1, e1 = parse_allowlist(base_txt.replace("ALLOWLIST pkg/partial fn_b\n", ""), "pos1")
    assert not e1 and not check_ratchet_transition(base, p1), "POS1 shrink allowlist must pass"

    # POS 2: Promoting partial -> LOCKED_100 + lowering ffi_max -> PASS
    p2_txt = """
LOCKED_100 pkg/driver (ffi_max=0)
LOCKED_100 pkg/pal (ffi_max=1)
LOCKED_100 pkg/partial (ffi_max=4)
LOCKED_100 pkg/brand_new (ffi_max=0)
"""
    p2, e2 = parse_allowlist(p2_txt, "pos2")
    assert not e2 and not check_ratchet_transition(base, p2), "POS2 promote/lower/add-locked must pass"

    # NEG 1: Downgrading LOCKED_100 -> partial ALLOWLIST -> REJECTED
    n1_txt = """
LOCKED_100 pkg/pal (ffi_max=2)
FFI_MAX pkg/driver 0
ALLOWLIST pkg/driver regressed_fn
FFI_MAX pkg/partial 5
ALLOWLIST pkg/partial fn_a
ALLOWLIST pkg/partial fn_b
"""
    n1, _ = parse_allowlist(n1_txt, "neg1")
    r1 = check_ratchet_transition(base, n1)
    assert any("downgrade" in x for x in r1), f"NEG1 downgrade must fail: {r1}"

    # NEG 2: Removing LOCKED_100 package -> REJECTED
    n2_txt = base_txt.replace("LOCKED_100 pkg/driver (ffi_max=0)\n", "")
    n2, _ = parse_allowlist(n2_txt, "neg2")
    r2 = check_ratchet_transition(base, n2)
    assert any("removal" in x for x in r2), f"NEG2 removal must fail: {r2}"

    # NEG 3: Raising ffi_max on LOCKED_100 -> REJECTED
    n3, _ = parse_allowlist(base_txt.replace("ffi_max=2", "ffi_max=3"), "neg3")
    r3 = check_ratchet_transition(base, n3)
    assert any("ffi_max increase" in x for x in r3), f"NEG3 locked ffi_max growth must fail: {r3}"

    # NEG 4: Raising FFI_MAX on partial package -> REJECTED
    n4, _ = parse_allowlist(base_txt.replace("FFI_MAX pkg/partial 5", "FFI_MAX pkg/partial 6"), "neg4")
    r4 = check_ratchet_transition(base, n4)
    assert any("FFI_MAX increase" in x for x in r4), f"NEG4 partial FFI_MAX growth must fail: {r4}"

    # NEG 5: Adding new ALLOWLIST entry -> REJECTED
    n5, _ = parse_allowlist(base_txt + "ALLOWLIST pkg/partial fn_c\n", "neg5")
    r5 = check_ratchet_transition(base, n5)
    assert any("ALLOWLIST growth" in x for x in r5), f"NEG5 allowlist growth must fail: {r5}"

    # NEG 6: Introducing new <100% package -> REJECTED
    n6, _ = parse_allowlist(base_txt + "FFI_MAX pkg/new_bad 0\nALLOWLIST pkg/new_bad f1\n", "neg6")
    r6 = check_ratchet_transition(base, n6)
    assert any("new <100% package" in x for x in r6), f"NEG6 new partial pkg must fail: {r6}"

    # NEG 7: Malformed / conflicting syntax -> REJECTED
    _, e7 = parse_allowlist("LOCKED_100 a (ffi_max=0)\nFFI_MAX a 0\nBOGUS_DIRECTIVE x\n", "neg7")
    assert len(e7) >= 2, f"NEG7 malformed policy must fail: {e7}"

    # POS 3: LPT scheduler places heaviest compiler package (`verify`) before smaller packages
    if (REPO_ROOT / "packages/taut-compiler/verify").is_dir() and (REPO_ROOT / "packages/taut-compiler/lsp").is_dir():
        lpt_sample = order_lpt_targets(["packages/taut-compiler/lsp", "packages/taut-compiler/verify"])
        assert lpt_sample[0] == "packages/taut-compiler/verify", f"POS3 LPT order failed: {lpt_sample}"

    # NEG 8 (Optional live Pure-Taut regression check when `--tautc` is available)
    live_note = "skipped (no --tautc)"
    if tautc:
        with tempfile.TemporaryDirectory(prefix="taut_a12_selftest_") as td:
            good_f = Path(td) / "good.taut"
            bad_f = Path(td) / "bad.taut"
            good_f.write_text(
                "pub pure fn ok_clamp(x int) int ensures result >= 0 { if x >= 0 { x } else { 0 } }\n",
                encoding="utf-8",
            )
            bad_f.write_text(
                "pub pure fn bad_unproved(x int) int ensures result >= 0 { x - 1 }\n",
                encoding="utf-8",
            )
            cache = Path(td) / "cache"
            cache.mkdir()
            rc_g, dg = run_tautc_coverage(tautc, REPO_ROOT / "std", cache, str(good_f), require_full=True)
            assert rc_g == 0 and dg.get("full_coverage_ok") and dg.get("needs_proof") == 0, f"LIVE POS failed: {dg}"
            rc_b, db = run_tautc_coverage(tautc, REPO_ROOT / "std", cache, str(bad_f), require_full=True)
            assert rc_b != 0 and not db.get("full_coverage_ok") and db.get("needs_proof", 0) >= 1, (
                f"LIVE NEG regression must fail closed: rc={rc_b} {db}"
            )
            live_note = "PASS (live Stage-3 tautc positive + regression negative control)"

    print(f"  [OK] A-12 ratchet self-test PASSED (2 positive + 7 negative static controls; live={live_note})")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--allowlist", default=DEFAULT_ALLOWLIST_REL, help="Allowlist file path relative to repo root")
    ap.add_argument("--base-ref", default=None, help="Git ref for shrink-only ratchet comparison (default origin/main)")
    ap.add_argument("--check-ratchet", action="store_true", help="Run static syntax + shrink-only git ratchet check")
    ap.add_argument("--verify-live", action="store_true", help="Run live Stage-3 `tautc` coverage verification")
    ap.add_argument("--only-locked", action="store_true", help="With --verify-live, verify only LOCKED_100 entries")
    ap.add_argument("--tautc", default=None, help="Path to Pure-Taut `tautc` compiler binary")
    ap.add_argument("--std", default=str(REPO_ROOT / "std"), help="Path to `std/` directory")
    ap.add_argument("--cache-dir", default=None, help="Optional persistent Stage-3 verification cache directory")
    ap.add_argument("--target", default=None, help="Optional target triple override for live check")
    ap.add_argument("--jobs", type=int, default=1, help="Parallel worker count for --verify-live")
    ap.add_argument("--self-test", action="store_true", help="Run positive & negative ratchet self-tests")
    args = ap.parse_args()

    if not (args.self_test or args.check_ratchet or args.verify_live):
        args.check_ratchet = True

    tautc_bin = find_tautc(args.tautc) if (args.verify_live or args.tautc) else None

    if args.self_test:
        rc = run_self_tests(tautc=tautc_bin)
        if rc != 0:
            return rc

    if args.check_ratchet:
        errs: List[str] = []
        check_ratchet_hygiene(errs, allowlist_rel=args.allowlist, base_ref=args.base_ref)
        if errs:
            print(f"FAIL: A-12 static ratchet check failed ({len(errs)} error(s)):", file=sys.stderr)
            for e in errs:
                print(f"  - {e}", file=sys.stderr)
            return 1
        print(f"  [OK] A-12 static ratchet check PASSED (`{args.allowlist}`)")

    if args.verify_live:
        assert tautc_bin is not None
        policy, perrs = parse_allowlist((REPO_ROOT / args.allowlist).read_text(encoding="utf-8"), args.allowlist)
        if perrs:
            for e in perrs:
                print(f"  - {e}", file=sys.stderr)
            return 1
        tmp_cache = None
        if args.cache_dir:
            cache_dir = Path(args.cache_dir).resolve()
            cache_dir.mkdir(parents=True, exist_ok=True)
        else:
            tmp_cache = tempfile.TemporaryDirectory(prefix="taut_a12_live_")
            cache_dir = Path(tmp_cache.name)
        try:
            failures = verify_live(
                tautc_bin,
                policy,
                Path(args.std).resolve(),
                cache_dir,
                only_locked=args.only_locked,
                target_triple=args.target,
                jobs=args.jobs,
            )
        finally:
            if tmp_cache is not None:
                tmp_cache.cleanup()
        if failures:
            print(f"\nFAIL: A-12 live proof-coverage gate rejected {len(failures)} violation(s):", file=sys.stderr)
            for f in failures:
                print(f"  - {f}", file=sys.stderr)
            return 1
        print("\nPASS: A-12 live proof-coverage ratchet gate satisfied (0 regressions, 0 unlisted gaps).")

    return 0


if __name__ == "__main__":
    sys.exit(main())
