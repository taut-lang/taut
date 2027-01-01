#!/usr/bin/env python3
"""Fail-closed, SHA-256-pinned downloader for the rolling Pure-Taut bootstrap seed compiler.

Fetches prebuilt archives from `taut-lang/taut` (`v0.9.0-next.1`, commit `89634ff9`, 100% Pure-Taut
`bin/tautc[.exe]`) and strictly verifies every archive against its hardcoded 64-char SHA-256 digest
before extracting a single byte (exit 1 on any mismatch, missing target, or archive path traversal).
Installs the verified Pure-Taut `bin/tautc[.exe]` as both `bin/tautc[.exe]` and `bin/taut[.exe]`
(and removes any legacy `tautc-stage0[.exe]`), permanently retiring the frozen Rust Stage-0 seed.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import platform
import shutil
import stat
import sys
import tarfile
import tempfile
import time
import urllib.error
import urllib.request
import zipfile
from pathlib import Path

STAGE0_REPO = "taut-lang/taut"
STAGE0_TAG = "v0.9.0-next.1"
STAGE0_VERSION = "0.9.0-next.1"
STAGE0_SOURCE_SHA = "89634ff9"

# Exact pinned SHA-256 digests from https://github.com/taut-lang/taut/releases/tag/v0.9.0-next.1
PINNED_TARGETS: dict[str, tuple[str, str]] = {
    "aarch64-apple-darwin": (
        "taut-v0.9.0-next.1-aarch64-apple-darwin.tar.gz",
        "c69271850e6e52e5b0aa11c9ddf62399b56da7e428d3a4a07b908a9711ec1818",
    ),
    "x86_64-apple-darwin": (
        "taut-v0.9.0-next.1-x86_64-apple-darwin.tar.gz",
        "7834970f7364db7ce302af53ee622a67df3985a97f9d6167de508db48cecb81d",
    ),
    "aarch64-unknown-linux-gnu": (
        "taut-v0.9.0-next.1-aarch64-unknown-linux-gnu.tar.gz",
        "8845dc9405637435effb5b3e4fa75979d6191030c377d643970e5c46bc72d537",
    ),
    "x86_64-unknown-linux-gnu": (
        "taut-v0.9.0-next.1-x86_64-unknown-linux-gnu.tar.gz",
        "940ff326315c5ec8129c6a3a6672a6b876295ce55dda01e53c0bfad0aee426d9",
    ),
    "aarch64-pc-windows-msvc": (
        "taut-v0.9.0-next.1-aarch64-pc-windows-msvc.zip",
        "1558899373901a2fc3c36f6f8f90e219375b03ea11ec7da4fd4f23a2284950e1",
    ),
    "x86_64-pc-windows-msvc": (
        "taut-v0.9.0-next.1-x86_64-pc-windows-msvc.zip",
        "acdc2e880d2ab4f4e3c169dfec7fa2b8816166292b9f5e52d0d84e0b9b6f9b34",
    ),
}


def detect_host_target() -> str:
    sys_name = platform.system().lower()
    mach = platform.machine().lower()
    if mach in ("arm64", "aarch64"):
        arch = "aarch64"
    elif mach in ("x86_64", "amd64"):
        arch = "x86_64"
    else:
        raise RuntimeError(f"unsupported host architecture: {platform.machine()!r}")

    if sys_name == "darwin":
        target = f"{arch}-apple-darwin"
    elif sys_name == "linux":
        target = f"{arch}-unknown-linux-gnu"
    elif sys_name == "windows":
        target = f"{arch}-pc-windows-msvc"
    else:
        raise RuntimeError(f"unsupported host OS: {platform.system()!r}")

    if target not in PINNED_TARGETS:
        raise RuntimeError(f"no pinned Stage-0 binary for host target `{target}`")
    return target


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1024 * 1024)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def verify_sha256_fail_closed(path: Path, expected: str, label: str) -> None:
    actual = sha256_file(path)
    if actual != expected:
        raise RuntimeError(
            f"FAIL-CLOSED SHA-256 mismatch for {label}:\n"
            f"  expected: {expected}\n"
            f"  actual:   {actual}"
        )


def download_with_retries(url: str, dest: Path, token: str | None = None, attempts: int = 4) -> None:
    headers = {"User-Agent": "taut-fetch-stage0/1.0"}
    if token:
        headers["Authorization"] = f"Bearer {token}"
    tmp_dest = dest.with_suffix(dest.suffix + f".tmp.{os.getpid()}")
    last_err: Exception | None = None
    for attempt in range(1, attempts + 1):
        try:
            req = urllib.request.Request(url, headers=headers)
            with urllib.request.urlopen(req, timeout=120) as resp, tmp_dest.open("wb") as out:
                shutil.copyfileobj(resp, out)
            tmp_dest.replace(dest)
            return
        except (urllib.error.URLError, TimeoutError, OSError) as exc:
            last_err = exc
            if tmp_dest.exists():
                tmp_dest.unlink(missing_ok=True)
            if attempt < attempts:
                time.sleep(min(2 ** attempt, 10))
    raise RuntimeError(f"failed to download {url} after {attempts} attempts: {last_err}")


def _validate_archive_member_path(member_name: str, dest_root: Path) -> Path:
    norm = member_name.replace("\\", "/")
    if norm.startswith("/") or ".." in Path(norm).parts:
        raise RuntimeError(f"FAIL-CLOSED archive path traversal detected: {member_name!r}")
    resolved = (dest_root / norm).resolve()
    root_resolved = dest_root.resolve()
    if resolved != root_resolved and root_resolved not in resolved.parents:
        raise RuntimeError(f"FAIL-CLOSED archive member escapes destination: {member_name!r}")
    return resolved


def extract_verified_archive(archive_path: Path, dest_dir: Path, target: str) -> Path:
    prefix_name = f"taut-{STAGE0_TAG}-{target}"
    is_win = "windows" in target
    tautc_name = "tautc.exe" if is_win else "tautc"
    taut_name = "taut.exe" if is_win else "taut"
    legacy_stage0_name = "tautc-stage0.exe" if is_win else "tautc-stage0"
    with tempfile.TemporaryDirectory(prefix="taut_seed_extract_") as td:
        tmp_root = Path(td).resolve()
        if archive_path.name.endswith(".tar.gz"):
            with tarfile.open(archive_path, "r:gz") as tf:
                members = tf.getmembers()
                for m in members:
                    if m.issym() or m.islnk():
                        raise RuntimeError(f"FAIL-CLOSED unexpected symlink/hardlink in seed archive: {m.name!r}")
                    _validate_archive_member_path(m.name, tmp_root)
                tf.extractall(path=tmp_root, members=members)
        elif archive_path.name.endswith(".zip"):
            with zipfile.ZipFile(archive_path, "r") as zf:
                for info in zf.infolist():
                    _validate_archive_member_path(info.filename, tmp_root)
                zf.extractall(path=tmp_root)
        else:
            raise RuntimeError(f"unsupported archive format: {archive_path.name}")

        extracted_prefix = tmp_root / prefix_name
        if not extracted_prefix.is_dir():
            # Flat archive fallback if bin/ is directly at archive root (e.g. Windows .zip)
            if (tmp_root / "bin").is_dir():
                extracted_prefix = tmp_root
            else:
                raise RuntimeError(f"expected directory `{prefix_name}` inside {archive_path.name}")

        if not (extracted_prefix / "bin" / tautc_name).is_file():
            raise RuntimeError(f"extracted Pure-Taut seed archive missing `bin/{tautc_name}`")

        if dest_dir.exists():
            shutil.rmtree(dest_dir)
        dest_dir.parent.mkdir(parents=True, exist_ok=True)
        shutil.copytree(extracted_prefix, dest_dir)

    installed_tautc = dest_dir / "bin" / tautc_name
    installed_taut = dest_dir / "bin" / taut_name
    legacy_stage0 = dest_dir / "bin" / legacy_stage0_name
    # Install Pure-Taut `bin/tautc(.exe)` as BOTH `bin/tautc(.exe)` and `bin/taut(.exe)` and
    # remove any legacy `bin/tautc-stage0(.exe)` so the retired Rust binary is NEVER executed!
    shutil.copy2(installed_tautc, installed_taut)
    if legacy_stage0.exists():
        legacy_stage0.unlink()
    if not is_win:
        mode = stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH
        installed_tautc.chmod(installed_tautc.stat().st_mode | mode)
        installed_taut.chmod(installed_taut.stat().st_mode | mode)
    return installed_taut


def ensure_stage0(
    target: str,
    dest_dir: Path | None,
    cache_dir: Path,
    install_bin: Path | None,
    archive_out: Path | None,
    token: str | None,
) -> dict[str, str]:
    if target not in PINNED_TARGETS:
        raise RuntimeError(
            f"unknown/unpinned Stage-0 target `{target}` (expected one of: {', '.join(sorted(PINNED_TARGETS))})"
        )
    archive_name, expected_sha = PINNED_TARGETS[target]
    cache_dir.mkdir(parents=True, exist_ok=True)
    cached_archive = cache_dir / archive_name

    if cached_archive.is_file():
        if sha256_file(cached_archive) != expected_sha:
            print(
                f"Stage-0 cache entry {cached_archive} failed SHA-256 check; re-downloading...",
                file=sys.stderr,
            )
            cached_archive.unlink(missing_ok=True)

    if not cached_archive.is_file():
        url = f"https://github.com/{STAGE0_REPO}/releases/download/{STAGE0_TAG}/{archive_name}"
        download_with_retries(url, cached_archive, token=token)

    # Always fail-closed verify pinned SHA-256 before any consumption!
    verify_sha256_fail_closed(cached_archive, expected_sha, archive_name)

    if archive_out is not None:
        archive_out.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(cached_archive, archive_out)

    result: dict[str, str] = {
        "repo": STAGE0_REPO,
        "tag": STAGE0_TAG,
        "version": STAGE0_VERSION,
        "source_sha": STAGE0_SOURCE_SHA,
        "target": target,
        "archive": archive_name,
        "sha256": expected_sha,
        "cache_key": expected_sha[:16],
        "cached_archive": str(cached_archive.resolve()),
    }

    if dest_dir is not None:
        bin_path = extract_verified_archive(cached_archive, dest_dir, target)
        result["prefix"] = str(dest_dir.resolve())
        result["bin"] = str(bin_path.resolve())
        result["bin_dir"] = str(bin_path.parent.resolve())
        result["std_dir"] = str((dest_dir / "share" / "taut" / "std").resolve())
        if install_bin is not None:
            install_bin.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(bin_path, install_bin)
            if "windows" not in target:
                install_bin.chmod(install_bin.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
            result["installed_bin"] = str(install_bin.resolve())
    elif install_bin is not None:
        with tempfile.TemporaryDirectory(prefix="taut_stage0_bin_") as td:
            bin_path = extract_verified_archive(cached_archive, Path(td) / "prefix", target)
            install_bin.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(bin_path, install_bin)
            if "windows" not in target:
                install_bin.chmod(install_bin.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
            result["installed_bin"] = str(install_bin.resolve())
            result["bin"] = str(install_bin.resolve())
            result["bin_dir"] = str(install_bin.parent.resolve())

    return result


def run_self_test() -> int:
    assert len(PINNED_TARGETS) == 6, f"expected 6 pinned targets, got {len(PINNED_TARGETS)}"
    for tgt, (name, digest) in PINNED_TARGETS.items():
        assert len(digest) == 64 and all(c in "0123456789abcdef" for c in digest), f"invalid sha256 for {tgt}"
        assert name.startswith(f"taut-{STAGE0_TAG}-{tgt}."), f"mismatched archive name {name} for {tgt}"

    with tempfile.TemporaryDirectory(prefix="taut_seed_selftest_") as td:
        tmp = Path(td)
        # 1. Fail-closed SHA-256 mismatch rejection
        bad_file = tmp / "bad.tar.gz"
        bad_file.write_bytes(b"tampered bytes")
        try:
            verify_sha256_fail_closed(bad_file, "0" * 64, "bad.tar.gz")
            raise AssertionError("expected SHA-256 mismatch to fail closed")
        except RuntimeError as exc:
            assert "SHA-256 mismatch" in str(exc)

        # 2. Fail-closed path traversal rejection
        for bad_member in ("../escape", "/etc/passwd", "a/../../escape"):
            try:
                _validate_archive_member_path(bad_member, tmp)
                raise AssertionError(f"expected traversal {bad_member!r} to fail closed")
            except RuntimeError as exc:
                assert "traversal" in str(exc) or "escapes" in str(exc)

        # 3. Unknown target rejected
        try:
            ensure_stage0("mips64-unknown-none", None, tmp / "cache", None, None, None)
            raise AssertionError("expected unknown target to fail closed")
        except RuntimeError as exc:
            assert "unknown/unpinned Stage-0 target" in str(exc)

        # 4. Extraction promotes Pure-Taut `bin/tautc` -> `bin/taut` and removes legacy `bin/tautc-stage0`
        syn_tgt = "aarch64-apple-darwin"
        syn_root = tmp / f"taut-{STAGE0_TAG}-{syn_tgt}"
        (syn_root / "bin").mkdir(parents=True)
        (syn_root / "bin" / "tautc").write_bytes(b"PURE_TAUTC_BIN")
        (syn_root / "bin" / "taut").write_bytes(b"OLD_RUST_BIN")
        (syn_root / "bin" / "tautc-stage0").write_bytes(b"OLD_RUST_STAGE0")
        syn_tgz = tmp / f"taut-{STAGE0_TAG}-{syn_tgt}.tar.gz"
        with tarfile.open(syn_tgz, "w:gz") as tf:
            tf.add(syn_root, arcname=syn_root.name)
        out_dir = tmp / "extracted"
        out_bin = extract_verified_archive(syn_tgz, out_dir, syn_tgt)
        assert out_bin.read_bytes() == b"PURE_TAUTC_BIN", "expected bin/taut to be Pure-Taut tautc"
        assert (out_dir / "bin" / "tautc").read_bytes() == b"PURE_TAUTC_BIN"
        assert not (out_dir / "bin" / "tautc-stage0").exists(), "legacy tautc-stage0 must be removed"

    print(f"fetch_stage0.py self-test PASS (6 pinned targets, tag={STAGE0_TAG}, Pure-Taut seed promotion + fail-closed verified)")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Download and SHA-256 verify rolling Pure-Taut bootstrap seed (`tautc`).")
    ap.add_argument("--target", default="auto", help="Target triple or 'auto' for host detection.")
    ap.add_argument("--dest", type=Path, default=None, help="Directory to extract the verified Pure-Taut seed prefix.")
    ap.add_argument(
        "--cache-dir",
        type=Path,
        default=Path(os.environ.get("TAUT_STAGE0_CACHE_DIR", str(Path.home() / ".cache" / "taut-seed"))),
        help="Directory to cache verified Pure-Taut seed archives.",
    )
    ap.add_argument("--install-bin", type=Path, default=None, help="Copy the verified Pure-Taut `tautc(.exe)` binary to this path.")
    ap.add_argument("--archive-out", type=Path, default=None, help="Copy the verified archive file to this path.")
    ap.add_argument("--json", action="store_true", help="Print JSON metadata to stdout.")
    ap.add_argument("--print-bin", action="store_true", help="Print resolved binary path to stdout.")
    ap.add_argument("--print-tag", action="store_true", help="Print pinned Pure-Taut seed release tag and exit.")
    ap.add_argument("--print-target", action="store_true", help="Print resolved target triple and exit.")
    ap.add_argument("--print-sha256", action="store_true", help="Print pinned SHA-256 for the target and exit.")
    ap.add_argument("--self-test", action="store_true", help="Run fail-closed unit self-test and exit.")
    args = ap.parse_args()

    if args.self_test:
        return run_self_test()
    if args.print_tag:
        print(STAGE0_TAG)
        return 0

    target = detect_host_target() if args.target in ("auto", "") else args.target
    if args.print_target:
        if target not in PINNED_TARGETS:
            print(f"error: unknown target `{target}`", file=sys.stderr)
            return 1
        print(target)
        return 0
    if args.print_sha256:
        if target not in PINNED_TARGETS:
            print(f"error: unknown target `{target}`", file=sys.stderr)
            return 1
        print(PINNED_TARGETS[target][1])
        return 0

    token = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN") or None
    info = ensure_stage0(
        target=target,
        dest_dir=args.dest,
        cache_dir=args.cache_dir,
        install_bin=args.install_bin,
        archive_out=args.archive_out,
        token=token,
    )
    if args.json:
        print(json.dumps(info, indent=2, sort_keys=True))
    elif args.print_bin:
        print(info.get("bin", ""))
    else:
        print(
            f"Stage-0 OK: {info['archive']} (sha256={info['sha256']}, tag={info['tag']})"
            + (f" -> {info['bin']}" if "bin" in info else "")
        )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
