#!/usr/bin/env python3
"""Thin compatibility shim delegating `skills/*/SKILL.md` sync to Pure-Taut `tools/sync_skills/`.

Preserves the `import sync_skills; sync_skills.check_in_sync()` import boundary
consumed by `scripts/audit_hygiene.py` until `audit_hygiene.py` migrates to Pure Taut.
All generation, SHA-256 hashing, and drift-checking logic now lives in Pure Taut
under `tools/sync_skills/`.
"""

from __future__ import annotations

import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TOOL_MAIN = ROOT / "tools" / "sync_skills" / "main.taut"


def _find_prebuilt_bin() -> Path | None:
    env_bin = os.environ.get("TAUT_SYNC_SKILLS_BIN")
    if env_bin:
        p = Path(env_bin)
        if p.is_file() and os.access(p, os.X_OK):
            return p
    for cand in (ROOT / "target" / "release" / "sync_skills", ROOT / "build" / "sync_skills"):
        if cand.is_file() and os.access(cand, os.X_OK):
            return cand
    return None


def _find_taut_compiler() -> str | None:
    env_taut = os.environ.get("TAUT_BIN")
    if env_taut and Path(env_taut).is_file():
        return env_taut
    for cand in (ROOT / "target" / "release" / "taut", ROOT / "target" / "release" / "taut.exe"):
        if cand.is_file() and os.access(cand, os.X_OK):
            return str(cand)
    return shutil.which("taut")


def _invoke_pure_taut(args: list[str]) -> subprocess.CompletedProcess[str]:
    prebuilt = _find_prebuilt_bin()
    if prebuilt is not None:
        return subprocess.run([str(prebuilt), *args], cwd=str(ROOT), capture_output=True, text=True)

    taut_bin = _find_taut_compiler()
    if taut_bin is None:
        return subprocess.CompletedProcess(
            args=[str(TOOL_MAIN), *args],
            returncode=1,
            stdout="",
            stderr="ERROR: could not locate `sync_skills` binary or `taut` compiler (run `python3 scripts/fetch_stage0.py --dest target/release`)",
        )

    env = os.environ.copy()
    env.setdefault("TAUT_STD_DIR", str(ROOT / "std"))
    backend = "kova" if (os.environ.get("KOVA_BIN") or shutil.which("kova")) else "llvm"
    with tempfile.TemporaryDirectory(prefix="taut_sync_skills_shim_") as td:
        out_bin = Path(td) / ("sync_skills.exe" if os.name == "nt" else "sync_skills")
        build = subprocess.run(
            [taut_bin, "build", "--backend", backend, "--opt", "O0", str(TOOL_MAIN), "-o", str(out_bin)],
            cwd=str(ROOT),
            env=env,
            capture_output=True,
            text=True,
        )
        if build.returncode != 0:
            return subprocess.CompletedProcess(
                args=[taut_bin, "build", str(TOOL_MAIN)],
                returncode=build.returncode,
                stdout=build.stdout,
                stderr=f"ERROR: failed to build Pure-Taut `tools/sync_skills`: {build.stderr.strip()}",
            )
        return subprocess.run([str(out_bin), *args], cwd=str(ROOT), env=env, capture_output=True, text=True)


def check_in_sync() -> list[str]:
    proc = _invoke_pure_taut(["--check", "--root", str(ROOT)])
    if proc.returncode == 0:
        return []
    errors: list[str] = []
    for raw in proc.stderr.splitlines():
        line = raw.strip()
        if line.startswith("ERROR: "):
            errors.append(line[7:])
        elif line:
            errors.append(line)
    return errors or [f"tools/sync_skills --check failed with exit code {proc.returncode}"]


def main() -> int:
    proc = _invoke_pure_taut(sys.argv[1:])
    if proc.stdout:
        sys.stdout.write(proc.stdout)
    if proc.stderr:
        sys.stderr.write(proc.stderr)
    return proc.returncode


if __name__ == "__main__":
    sys.exit(main())
