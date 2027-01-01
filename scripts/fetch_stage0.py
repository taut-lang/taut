#!/usr/bin/env python3
"""Fail-closed, SHA-256-pinned downloader for the rolling Pure-Taut bootstrap seed compiler.

Fetches prebuilt archives from `taut-lang/taut` (`v0.9.0-next.2`, commit `d69bcade`, 100% Pure-Taut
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
STAGE0_TAG = "v0.9.0-next.2"
STAGE0_VERSION = "0.9.0-next.2"
STAGE0_SOURCE_SHA = "d69bcade"

# Exact pinned SHA-256 digests from https://github.com/taut-lang/taut/releases/tag/v0.9.0-next.2
PINNED_TARGETS: dict[str, tuple[str, str]] = {
    "aarch64-apple-darwin": (
        "taut-v0.9.0-next.2-aarch64-apple-darwin.tar.gz",
        "a002003e212c854391df3d9f2654ed50b7cc7dbd96a547634e3a31fb42dc5adc",
    ),
    "x86_64-apple-darwin": (
        "taut-v0.9.0-next.2-x86_64-apple-darwin.tar.gz",
        "32e5947ae5ecd1363fb9e75cebf83e06dba3500958737da5ce86f06404724329",
    ),
    "aarch64-unknown-linux-gnu": (
        "taut-v0.9.0-next.2-aarch64-unknown-linux-gnu.tar.gz",
        "ac636e4ef2c950cf14003ea629cf8d28b3bd1b8645631cf605a706314a4f1da8",
    ),
    "x86_64-unknown-linux-gnu": (
        "taut-v0.9.0-next.2-x86_64-unknown-linux-gnu.tar.gz",
        "b929f3c364f84a7d8ac692bdd7e09c5445e29528b18392400d46e442ce96383e",
    ),
    "aarch64-pc-windows-msvc": (
        "taut-v0.9.0-next.2-aarch64-pc-windows-msvc.zip",
        "0f40d1ec7b16c623d5c3add73eb45800582c4e526bf0bd8e7491861f0bb9452f",
    ),
    "x86_64-pc-windows-msvc": (
        "taut-v0.9.0-next.2-x86_64-pc-windows-msvc.zip",
        "3b4f4ac9712cabb735d1a3b6b48aefbc01ccf43e5a85b1f3c6c1eeef44bda001",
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


def _link_or_copy(src: Path, dst: Path) -> None:
    dst.parent.mkdir(parents=True, exist_ok=True)
    if dst.exists() or dst.is_symlink():
        dst.unlink()
    try:
        os.link(src, dst)
    except OSError:
        shutil.copy2(src, dst)


def _extract_bin_only_from_archive(archive_path: Path, dest_dir: Path, target: str) -> Path:
    prefix_name = f"taut-{STAGE0_TAG}-{target}"
    is_win = "windows" in target
    tautc_name = "tautc.exe" if is_win else "tautc"
    taut_name = "taut.exe" if is_win else "taut"
    legacy_stage0_name = "tautc-stage0.exe" if is_win else "tautc-stage0"

    if dest_dir.exists():
        shutil.rmtree(dest_dir)
    (dest_dir / "bin").mkdir(parents=True, exist_ok=True)
    installed_tautc = dest_dir / "bin" / tautc_name
    installed_taut = dest_dir / "bin" / taut_name
    legacy_stage0 = dest_dir / "bin" / legacy_stage0_name

    wanted_tautc_suffixes = (f"{prefix_name}/bin/{tautc_name}", f"bin/{tautc_name}")
    found_tautc = False
    with tempfile.TemporaryDirectory(prefix="taut_seed_bin_") as td:
        tmp_root = Path(td).resolve()
        if archive_path.name.endswith(".tar.gz"):
            with tarfile.open(archive_path, "r:gz") as tf:
                members = tf.getmembers()
                tautc_member = None
                for m in members:
                    if m.issym() or m.islnk():
                        raise RuntimeError(f"FAIL-CLOSED unexpected symlink/hardlink in seed archive: {m.name!r}")
                    _validate_archive_member_path(m.name, tmp_root)
                    norm = m.name.replace("\\", "/").lstrip("./")
                    if m.isfile() and norm in wanted_tautc_suffixes:
                        tautc_member = m
                if tautc_member is None:
                    raise RuntimeError(f"extracted Pure-Taut seed archive missing `bin/{tautc_name}`")
                src_f = tf.extractfile(tautc_member)
                if src_f is None:
                    raise RuntimeError(f"failed to read `bin/{tautc_name}` from {archive_path.name}")
                with src_f, installed_tautc.open("wb") as out_f:
                    shutil.copyfileobj(src_f, out_f)
                found_tautc = True
        elif archive_path.name.endswith(".zip"):
            with zipfile.ZipFile(archive_path, "r") as zf:
                tautc_info = None
                for info in zf.infolist():
                    _validate_archive_member_path(info.filename, tmp_root)
                    norm = info.filename.replace("\\", "/").lstrip("./")
                    if not info.is_dir() and norm in wanted_tautc_suffixes:
                        tautc_info = info
                if tautc_info is None:
                    raise RuntimeError(f"extracted Pure-Taut seed archive missing `bin/{tautc_name}`")
                with zf.open(tautc_info, "r") as src_f, installed_tautc.open("wb") as out_f:
                    shutil.copyfileobj(src_f, out_f)
                found_tautc = True
        else:
            raise RuntimeError(f"unsupported archive format: {archive_path.name}")

    if not found_tautc or not installed_tautc.is_file():
        raise RuntimeError(f"extracted Pure-Taut seed archive missing `bin/{tautc_name}`")
    if legacy_stage0.exists():
        legacy_stage0.unlink()
    if not is_win:
        mode = stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH
        installed_tautc.chmod(installed_tautc.stat().st_mode | mode)
    _link_or_copy(installed_tautc, installed_taut)
    if not is_win:
        mode = stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH
        installed_taut.chmod(installed_taut.stat().st_mode | mode)
    return installed_taut


def extract_verified_archive(archive_path: Path, dest_dir: Path, target: str, bin_only: bool = False) -> Path:
    if bin_only:
        return _extract_bin_only_from_archive(archive_path, dest_dir, target)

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
        shutil.move(str(extracted_prefix), str(dest_dir))

    installed_tautc = dest_dir / "bin" / tautc_name
    installed_taut = dest_dir / "bin" / taut_name
    legacy_stage0 = dest_dir / "bin" / legacy_stage0_name
    # Install Pure-Taut `bin/tautc(.exe)` as BOTH `bin/tautc(.exe)` and `bin/taut(.exe)` and
    # remove any legacy `bin/tautc-stage0(.exe)` so the retired Rust binary is NEVER executed!
    if legacy_stage0.exists():
        legacy_stage0.unlink()
    if not is_win:
        mode = stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH
        installed_tautc.chmod(installed_tautc.stat().st_mode | mode)
    _link_or_copy(installed_tautc, installed_taut)
    if not is_win:
        mode = stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH
        installed_taut.chmod(installed_taut.stat().st_mode | mode)
    return installed_taut


def ensure_stage0(
    target: str,
    dest_dir: Path | None,
    cache_dir: Path,
    install_bin: Path | None,
    archive_out: Path | None,
    token: str | None,
    bin_only: bool = False,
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
        bin_path = extract_verified_archive(cached_archive, dest_dir, target, bin_only=bin_only)
        result["prefix"] = str(dest_dir.resolve())
        result["bin"] = str(bin_path.resolve())
        result["bin_dir"] = str(bin_path.parent.resolve())
        result["std_dir"] = str((dest_dir / "share" / "taut" / "std").resolve())
        if install_bin is not None:
            _link_or_copy(bin_path, install_bin)
            if "windows" not in target:
                install_bin.chmod(install_bin.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
            result["installed_bin"] = str(install_bin.resolve())
    elif install_bin is not None:
        with tempfile.TemporaryDirectory(prefix="taut_stage0_bin_") as td:
            bin_path = extract_verified_archive(cached_archive, Path(td) / "prefix", target, bin_only=True)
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
        (syn_root / "share" / "taut" / "std").mkdir(parents=True)
        (syn_root / "bin" / "tautc").write_bytes(b"PURE_TAUTC_BIN")
        (syn_root / "bin" / "taut").write_bytes(b"OLD_RUST_BIN")
        (syn_root / "bin" / "tautc-stage0").write_bytes(b"OLD_RUST_STAGE0")
        (syn_root / "share" / "taut" / "std" / "core.taut").write_bytes(b"// std")
        syn_tgz = tmp / f"taut-{STAGE0_TAG}-{syn_tgt}.tar.gz"
        with tarfile.open(syn_tgz, "w:gz") as tf:
            tf.add(syn_root, arcname=syn_root.name)
        out_dir = tmp / "extracted"
        out_bin = extract_verified_archive(syn_tgz, out_dir, syn_tgt)
        assert out_bin.read_bytes() == b"PURE_TAUTC_BIN", "expected bin/taut to be Pure-Taut tautc"
        assert (out_dir / "bin" / "tautc").read_bytes() == b"PURE_TAUTC_BIN"
        assert not (out_dir / "bin" / "tautc-stage0").exists(), "legacy tautc-stage0 must be removed"
        assert (out_dir / "share" / "taut" / "std" / "core.taut").is_file()

        # 5. Slim `--bin-only` extraction (tar.gz + flat Windows zip) skips share/taut/ bloat
        slim_dir = tmp / "extracted_slim"
        slim_bin = extract_verified_archive(syn_tgz, slim_dir, syn_tgt, bin_only=True)
        assert slim_bin.read_bytes() == b"PURE_TAUTC_BIN"
        assert (slim_dir / "bin" / "tautc").read_bytes() == b"PURE_TAUTC_BIN"
        assert not (slim_dir / "share").exists(), "--bin-only must skip share/taut/ files"

        win_tgt = "x86_64-pc-windows-msvc"
        win_zip = tmp / f"taut-{STAGE0_TAG}-{win_tgt}.zip"
        with zipfile.ZipFile(win_zip, "w") as zf:
            zf.writestr("bin/tautc.exe", b"PURE_WIN_TAUTC")
            zf.writestr("bin/taut.exe", b"DUP_WIN_TAUT")
            zf.writestr("share/taut/std/core.taut", b"// win std")
        win_slim_dir = tmp / "win_slim"
        win_slim_bin = extract_verified_archive(win_zip, win_slim_dir, win_tgt, bin_only=True)
        assert win_slim_bin.read_bytes() == b"PURE_WIN_TAUTC"
        assert (win_slim_dir / "bin" / "tautc.exe").read_bytes() == b"PURE_WIN_TAUTC"
        assert not (win_slim_dir / "share").exists(), "Windows --bin-only must skip share/taut/ files"

    print(f"fetch_stage0.py self-test PASS (6 pinned targets, tag={STAGE0_TAG}, Pure-Taut seed promotion + slim bin-only + fail-closed verified)")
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
    ap.add_argument("--bin-only", action="store_true", help="Extract only `bin/tautc(.exe)` into --dest (skipping bundled share/taut/ files when overlaying repo std/).")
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
        bin_only=args.bin_only,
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
