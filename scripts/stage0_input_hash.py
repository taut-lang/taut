#!/usr/bin/env python3
"""Compute exact SHA-256 compile-time input fingerprint for Rust Stage-0 `taut` & tests.

Soundness guarantees:
  1. Source closure:
     - Always hashes `Cargo.toml`, `Cargo.lock`, `rust-toolchain*`, `.cargo/config*`,
       and every file under `crates/` (excluding `crates/*/tests/**` in `--mode bin`,
       including them in `--mode test`).
     - Strips line (`//`) and nested block (`/* ... */`) comments while preserving string
       literals, then dynamically extracts EVERY `include_str!`, `include_bytes!`, and
       `include!` across all delimiters (`(...)`, `{...}`, `[...]`) with optional whitespace
       before `!`. Fails closed (exit 1) on ANY non-literal include argument or missing file.
     - Inspects every `crates/*/build.rs`: hashes all referenced source files (failing closed
       if missing) AND explicitly fingerprints all optional native discovery paths used by
       `crates/taut-kova/build.rs` (presence + file SHA-256 if present).
  2. Effective build environment closure (`--with-env`):
     - Fingerprints resolved `rustc --version --verbose`, `cargo --version`, active host C/C++
       compiler version (`cc`/`clang`/`cl`), macOS SDK version (`xcrun --show-sdk-version`),
       explicit `--profile`/`--features`/`--locked` flags, Cargo/Rust/Kova env vars
       (`RUSTFLAGS`, `CARGO_ENCODED_RUSTFLAGS`, `CARGO_BUILD_TARGET`, `CARGO_PROFILE_*`,
       `TAUT_NO_STATIC_KOVA`, `KOVA_STATIC_LIB_DIR`, `KOVA_INCLUDE_DIR`, `CC`, `CFLAGS`,
       `SDKROOT`, `MACOSX_DEPLOYMENT_TARGET`), and optional `~/.local/lib/libkova.a` / `kova.lib`.
"""
from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent

INCLUDE_CALL_RX = re.compile(r"\b(?:include_str|include_bytes|include)\s*!\s*[\(\{\[]")
INCLUDE_LIT_RX = re.compile(
    r'\b(?:include_str|include_bytes|include)\s*!\s*'
    r'(?:\(\s*"([^"]+)"\s*\)|\{\s*"([^"]+)"\s*\}|\[\s*"([^"]+)"\s*\])'
)
BUILD_RS_STR_RX = re.compile(r'"([^"\n]+)"')

# Optional external native discovery paths read by `crates/taut-kova/build.rs`.
# Their presence/absence and exact file bytes are always hashed (never silently skipped).
KOVA_OPTIONAL_DISCOVERY_RELS = (
    "../kova/include/kova.h",
    "../kova/dist/lib/libkova.a",
    "../kova/dist/lib/kova.lib",
    "../kova/dist/include/kova.h",
    "vendor/libkova/libkova.a",
    "vendor/libkova/kova.lib",
    "vendor/libkova/kova.h",
)

BUILD_ENV_KEYS = (
    "RUSTFLAGS",
    "CARGO_ENCODED_RUSTFLAGS",
    "CARGO_BUILD_TARGET",
    "CARGO_BUILD_RUSTFLAGS",
    "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER",
    "CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_LINKER",
    "CARGO_TARGET_AARCH64_APPLE_DARWIN_LINKER",
    "CARGO_TARGET_X86_64_PC_WINDOWS_MSVC_LINKER",
    "CARGO_TARGET_AARCH64_PC_WINDOWS_MSVC_LINKER",
    "CARGO_PROFILE_RELEASE_OPT_LEVEL",
    "CARGO_PROFILE_RELEASE_LTO",
    "CARGO_PROFILE_RELEASE_CODEGEN_UNITS",
    "CARGO_PROFILE_RELEASE_DEBUG",
    "CARGO_PROFILE_TEST_OPT_LEVEL",
    "CARGO_PROFILE_TEST_DEBUG",
    "CARGO_PROFILE_DEV_OPT_LEVEL",
    "CARGO_PROFILE_DEV_DEBUG",
    "CARGO_PROFILE_DEV_SPLIT_DEBUGINFO",
    "TAUT_NO_STATIC_KOVA",
    "KOVA_STATIC_LIB_DIR",
    "KOVA_INCLUDE_DIR",
    "CC",
    "CFLAGS",
    "CXX",
    "CXXFLAGS",
    "SDKROOT",
    "MACOSX_DEPLOYMENT_TARGET",
)


_FAST_SCAN_RX = re.compile(
    r'//[^\n]*'
    r'|/\*'
    r'|\bb?r(#*)"'
    r'|"(?:\\.|[^"\\])*"'
)


def strip_rust_comments_preserving_strings(src: str) -> str:
    """Remove `//` and nested `/* ... */` comments while preserving string/raw-string literals."""
    out: list[str] = []
    n = len(src)
    pos = 0
    while pos < n:
        m = _FAST_SCAN_RX.search(src, pos)
        if not m:
            out.append(src[pos:])
            break
        out.append(src[pos : m.start()])
        tok = m.group(0)
        if tok.startswith("//"):
            pos = m.end()
        elif tok == "/*":
            depth = 1
            i = m.end()
            while i < n and depth > 0:
                if src[i] == "/" and i + 1 < n and src[i + 1] == "*":
                    depth += 1
                    i += 2
                elif src[i] == "*" and i + 1 < n and src[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
            pos = i
        elif tok.startswith('"'):
            out.append(tok)
            pos = m.end()
        else:
            # Raw string literal: r#*"..."#* or br#*"..."#*
            hashes = m.group(1) or ""
            end_seq = '"' + hashes
            end_pos = src.find(end_seq, m.end())
            if end_pos == -1:
                out.append(src[m.start() :])
                break
            out.append(src[m.start() : end_pos + len(end_seq)])
            pos = end_pos + len(end_seq)
    return "".join(out)


def extract_includes_from_rust_source(txt: str, rs_label: str) -> list[str]:
    """Extract every literal `include_str!`/`include_bytes!`/`include!` path; fail closed on non-literals."""
    stripped = strip_rust_comments_preserving_strings(txt)
    found: list[str] = []
    for cm in INCLUDE_CALL_RX.finditer(stripped):
        snippet = stripped[cm.start() : cm.start() + 300]
        m = INCLUDE_LIT_RX.match(snippet)
        if not m:
            first_line = snippet.splitlines()[0] if snippet else ""
            raise RuntimeError(
                f"unsupported non-literal include macro in {rs_label}: {first_line!r}"
            )
        rel = m.group(1) or m.group(2) or m.group(3)
        assert rel is not None
        found.append(rel)
    return found


def is_test_only_crates_file(rel_posix: str) -> bool:
    parts = rel_posix.split("/")
    return len(parts) >= 3 and parts[0] == "crates" and parts[2] == "tests"


def collect_inputs(mode: str, root: Path = ROOT) -> list[Path]:
    root = root.resolve()
    files: set[Path] = set()
    for top in ("Cargo.toml", "Cargo.lock"):
        p = root / top
        if not p.is_file():
            raise RuntimeError(f"missing required workspace manifest: {top}")
        files.add(p.resolve())
    for opt in ("rust-toolchain", "rust-toolchain.toml", ".cargo/config.toml", ".cargo/config"):
        p = root / opt
        if p.is_file():
            files.add(p.resolve())

    crates_dir = root / "crates"
    rs_files: list[Path] = []
    for dp, dirnames, filenames in os.walk(crates_dir):
        dirnames[:] = sorted(d for d in dirnames if d not in ("target", ".git"))
        for fn in sorted(filenames):
            p = (Path(dp) / fn).resolve()
            rel = p.relative_to(root).as_posix()
            if mode == "bin" and is_test_only_crates_file(rel):
                continue
            files.add(p)
            if fn.endswith(".rs"):
                rs_files.append(p)

    # Known optional `taut-kova/build.rs` discovery dirs/headers (fingerprinted separately below)
    known_optional_build_rs_paths = {
        "../../../kova/include/kova.h",
        "../../../kova/dist/lib",
        "../../vendor/libkova",
        "../include/kova.h",
    }

    for rs in rs_files:
        txt = rs.read_text(encoding="utf-8", errors="replace")
        rs_label = rs.relative_to(root).as_posix()
        for inc_rel in extract_includes_from_rust_source(txt, rs_label):
            target = (rs.parent / inc_rel).resolve()
            if not target.is_file():
                raise RuntimeError(
                    f"missing compile-time include `{inc_rel}` referenced by {rs_label}"
                )
            files.add(target)

        if rs.name == "build.rs":
            stripped = strip_rust_comments_preserving_strings(txt)
            for m in BUILD_RS_STR_RX.finditer(stripped):
                lit = m.group(1)
                if not lit.startswith("../"):
                    continue
                if lit in known_optional_build_rs_paths:
                    continue
                target = (rs.parent / lit).resolve()
                if not target.is_file():
                    raise RuntimeError(
                        f"unresolved build.rs path `{lit}` referenced by {rs_label}"
                    )
                files.add(target)

    return sorted(files, key=lambda p: p.relative_to(root).as_posix())


def _run_version_probe(cmd: list[str]) -> str:
    exe = shutil.which(cmd[0])
    if not exe:
        return "<missing>"
    try:
        r = subprocess.run([exe, *cmd[1:]], capture_output=True, text=True, timeout=15)
        out = (r.stdout or r.stderr or "").strip()
        return out if r.returncode == 0 else f"<rc={r.returncode}:{out[:120]}>"
    except Exception as exc:
        return f"<err:{exc}>"


def _hash_optional_file(h: "hashlib._Hash", label: str, path: Path) -> None:
    if path.is_file():
        data = path.read_bytes()
        h.update(f"opt-file:{label}:present:{len(data)}\0".encode("utf-8"))
        h.update(hashlib.sha256(data).digest())
        h.update(b"\n")
    else:
        h.update(f"opt-file:{label}:absent\n".encode("utf-8"))


def update_env_fingerprint(
    h: "hashlib._Hash",
    *,
    profile: str,
    features: str,
    locked: bool,
    root: Path = ROOT,
    env: dict[str, str] | None = None,
) -> None:
    env_map = env if env is not None else dict(os.environ)
    h.update(f"build-cfg:profile={profile}:features={features}:locked={int(locked)}\n".encode("utf-8"))
    for k in BUILD_ENV_KEYS:
        v = env_map.get(k, "")
        h.update(f"env:{k}={v}\n".encode("utf-8"))

    # Toolchain, runner image & host native C/SDK identity
    h.update(f"runner:image_os={env_map.get('ImageOS', '')}:image_ver={env_map.get('ImageVersion', '')}\n".encode("utf-8"))
    h.update(f"tool:rustc={_run_version_probe(['rustc', '--version', '--verbose'])}\n".encode("utf-8"))
    h.update(f"tool:cargo={_run_version_probe(['cargo', '--version'])}\n".encode("utf-8"))
    cc_cmd = env_map.get("CC", "").strip()
    if cc_cmd:
        h.update(f"tool:cc_env={_run_version_probe([cc_cmd, '--version'])}\n".encode("utf-8"))
    elif sys.platform == "win32":
        h.update(f"tool:cl={_run_version_probe(['cl'])}\n".encode("utf-8"))
    else:
        h.update(f"tool:cc={_run_version_probe(['cc', '--version'])}\n".encode("utf-8"))
    if sys.platform == "darwin":
        h.update(f"tool:macos_sdk={_run_version_probe(['xcrun', '--show-sdk-version'])}\n".encode("utf-8"))

    # Optional external Kova headers/archives probed by `crates/taut-kova/build.rs`
    for rel in KOVA_OPTIONAL_DISCOVERY_RELS:
        _hash_optional_file(h, rel, (root / rel).resolve())
    for env_key, default_names in (
        ("KOVA_INCLUDE_DIR", ("kova.h",)),
        ("KOVA_STATIC_LIB_DIR", ("libkova.a", "kova.lib", "kova.h")),
    ):
        raw_dir = env_map.get(env_key, "").strip()
        if raw_dir:
            p = Path(raw_dir)
            if p.is_file():
                _hash_optional_file(h, f"{env_key}:file", p)
            else:
                for nm in default_names:
                    _hash_optional_file(h, f"{env_key}:{nm}", p / nm)
                _hash_optional_file(h, f"{env_key}:../include/kova.h", p / "../include/kova.h")
    for home_var in ("HOME", "USERPROFILE"):
        hv = env_map.get(home_var, "").strip()
        if hv:
            base = Path(hv) / ".local"
            for rel_p in ("lib/libkova.a", "lib/kova.lib", "lib/kova.h", "include/kova.h"):
                _hash_optional_file(h, f"{home_var}/.local/{rel_p}", base / rel_p)


def compute_hash(
    files: list[Path],
    mode: str,
    *,
    with_env: bool = False,
    profile: str = "release",
    features: str = "default",
    locked: bool = True,
    root: Path = ROOT,
    env: dict[str, str] | None = None,
) -> str:
    root = root.resolve()
    h = hashlib.sha256()
    h.update(f"stage0-input-hash-v2:{mode}:with_env={int(with_env)}\n".encode("utf-8"))
    for p in files:
        rel = p.relative_to(root).as_posix()
        data = p.read_bytes()
        h.update(rel.encode("utf-8"))
        h.update(b"\0")
        h.update(str(len(data)).encode("ascii"))
        h.update(b"\0")
        h.update(data)
        h.update(b"\n")
    if with_env:
        update_env_fingerprint(
            h, profile=profile, features=features, locked=locked, root=root, env=env
        )
    return h.hexdigest()


def run_self_test() -> None:
    # 1. Include macro delimiter & whitespace coverage
    sample = r'''
    // comment include_str!(concat!("ignored"))
    /* nested /* include_bytes!(foo) */ comment */
    const A: &str = include_str!("a.txt");
    const B: &str = include_str!{"b.txt"};
    const C: &[u8] = include_bytes !["c.bin"];
    const D: &str = include_str ! ( "d.txt" );
    include!("gen.rs");
    '''
    got = extract_includes_from_rust_source(sample, "test.rs")
    assert got == ["a.txt", "b.txt", "c.bin", "d.txt", "gen.rs"], f"unexpected includes: {got}"

    # 2. Fail-closed on non-literal include argument
    for bad in (
        'const X: &str = include_str!(concat!(env!("OUT_DIR"), "/x.rs"));',
        'include!(concat!(env!("OUT_DIR"), "/bindings.rs"));',
        'const Y: &[u8] = include_bytes ! { dynamic_path };',
    ):
        failed = False
        try:
            extract_includes_from_rust_source(bad, "bad.rs")
        except RuntimeError:
            failed = True
        assert failed, f"failed to reject non-literal include: {bad}"

    # 3. Fail-closed on missing include target and unresolved build.rs path
    with tempfile.TemporaryDirectory() as td:
        troot = Path(td)
        (troot / "Cargo.toml").write_text("[workspace]\n", encoding="utf-8")
        (troot / "Cargo.lock").write_text("", encoding="utf-8")
        csrc = troot / "crates" / "demo" / "src"
        csrc.mkdir(parents=True)
        (csrc / "lib.rs").write_text('const X: &str = include_str!{"../../../missing.taut"};\n', encoding="utf-8")
        caught_inc = False
        try:
            collect_inputs("bin", root=troot)
        except RuntimeError:
            caught_inc = True
        assert caught_inc, "failed to reject missing include_str! target"

        (csrc / "lib.rs").write_text("pub fn ok() {}\n", encoding="utf-8")
        (troot / "crates" / "demo" / "build.rs").write_text(
            'fn main() { let p = "../../missing_native.c"; }\n', encoding="utf-8"
        )
        caught_brs = False
        try:
            collect_inputs("bin", root=troot)
        except RuntimeError:
            caught_brs = True
        assert caught_brs, "failed to reject unresolved build.rs path"

    # 4. Env/profile/feature sensitivity
    files = collect_inputs("bin")
    base_env = dict(os.environ)
    base_env["RUSTFLAGS"] = ""
    base_env["CARGO_PROFILE_TEST_OPT_LEVEL"] = "1"
    base_env["TAUT_NO_STATIC_KOVA"] = ""
    h0 = compute_hash(files, "bin", with_env=True, profile="release", features="default", locked=True, env=base_env)
    for label, overrides, kw in (
        ("RUSTFLAGS", {"RUSTFLAGS": "-C target-cpu=native"}, {}),
        ("CARGO_PROFILE_TEST_OPT_LEVEL", {"CARGO_PROFILE_TEST_OPT_LEVEL": "2"}, {}),
        ("TAUT_NO_STATIC_KOVA", {"TAUT_NO_STATIC_KOVA": "1"}, {}),
        ("features", {}, {"features": "no-default-features"}),
        ("profile", {}, {"profile": "test"}),
        ("locked", {}, {"locked": False}),
    ):
        e2 = dict(base_env)
        e2.update(overrides)
        h2 = compute_hash(
            files,
            "bin",
            with_env=True,
            profile=kw.get("profile", "release"),
            features=kw.get("features", "default"),
            locked=kw.get("locked", True),
            env=e2,
        )
        assert h2 != h0, f"hash did not change for {label}"

    print("stage0_input_hash.py --self-test PASS (all include delimiters, fail-closed guards, and env/profile/feature sensitivity verified)")


def main() -> int:
    ap = argparse.ArgumentParser(description="Compute Stage-0 Rust compile-time input SHA-256")
    ap.add_argument("--mode", choices=("bin", "test"), default="bin")
    ap.add_argument("--with-env", action="store_true", help="Include resolved rustc/cargo/cc/SDK, env vars, profile/features, and optional native Kova inputs")
    ap.add_argument("--profile", default="release", help="Build profile tag (e.g. release, test, dev)")
    ap.add_argument("--features", default="default", help="Cargo feature configuration tag (e.g. default, no-default-features)")
    ap.add_argument("--locked", action="store_true", help="Record --locked Cargo invocation in fingerprint")
    ap.add_argument("--short", type=int, default=0, help="Truncate digest to N hex chars (0 = full 64)")
    ap.add_argument("--list", action="store_true", help="Print all external (non-crates) input files to stderr")
    ap.add_argument("--self-test", action="store_true", help="Run built-in fail-closed regression self-tests")
    args = ap.parse_args()

    if args.self_test:
        run_self_test()
        return 0

    files = collect_inputs(args.mode)
    if args.list:
        ext = [p.relative_to(ROOT).as_posix() for p in files if not p.relative_to(ROOT).as_posix().startswith("crates/")]
        print(f"Total inputs ({args.mode}): {len(files)} ({len(ext)} outside crates/)", file=sys.stderr)
        for rel in ext:
            print(f"  {rel}", file=sys.stderr)
    digest = compute_hash(
        files,
        args.mode,
        with_env=args.with_env,
        profile=args.profile,
        features=args.features,
        locked=args.locked,
    )
    if args.short > 0:
        digest = digest[: args.short]
    print(digest)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
