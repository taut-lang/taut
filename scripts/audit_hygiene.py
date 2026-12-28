#!/usr/bin/env python3
"""Thin CLI shim delegating static hygiene gates (H1-H25) to Pure-Taut `tools/audit_hygiene/`."""
from __future__ import annotations

import os, shutil, subprocess, sys, tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TOOL_MAIN = ROOT / "tools" / "audit_hygiene" / "main.taut"


def _exec_ok(p: Path) -> bool:
    return p.is_file() and os.access(p, os.X_OK)


def main() -> int:
    env_bin = os.environ.get("TAUT_AUDIT_HYGIENE_BIN")
    bins = ([Path(env_bin)] if env_bin else []) + [ROOT / "target/release/audit_hygiene", ROOT / "build/audit_hygiene"]
    prebuilt = next((p for p in bins if _exec_ok(p)), None)
    if prebuilt is not None:
        return subprocess.run([str(prebuilt), *sys.argv[1:]], cwd=str(ROOT)).returncode
    taut_cands = ([Path(os.environ["TAUT_BIN"])] if os.environ.get("TAUT_BIN") else []) + [
        ROOT / "target/release/taut", ROOT / "target/release/taut.exe",
    ]
    taut = next((str(p) for p in taut_cands if _exec_ok(p)), None) or shutil.which("taut")
    if not taut:
        sys.stderr.write("ERROR: could not locate `audit_hygiene` binary or `taut` compiler\n")
        return 1
    env = {**os.environ, "TAUT_STD_DIR": os.environ.get("TAUT_STD_DIR", str(ROOT / "std"))}
    backend = "kova" if (os.environ.get("KOVA_BIN") or shutil.which("kova")) else "llvm"
    with tempfile.TemporaryDirectory(prefix="taut_audit_hygiene_") as td:
        out = Path(td) / ("audit_hygiene.exe" if os.name == "nt" else "audit_hygiene")
        bld = subprocess.run([taut, "build", "--backend", backend, "--opt", "O2", str(TOOL_MAIN), "-o", str(out)], cwd=str(ROOT), env=env, capture_output=True, text=True)
        if bld.returncode != 0:
            sys.stderr.write(f"ERROR: failed to build Pure-Taut `tools/audit_hygiene`: {bld.stderr.strip()}\n")
            return bld.returncode
        return subprocess.run([str(out), *sys.argv[1:]], cwd=str(ROOT), env=env).returncode


if __name__ == "__main__":
    sys.exit(main())
