"""Transparent Python import hook for `.taut` extension modules (Mojo `importer.py` pattern).

Usage:
    import taut_importer
    taut_importer.install()

    import fast_kernels  # Finds `fast_kernels.taut` on sys.path, compiles via
                         # `taut build --lib shared --opt O3` into `__tautcache__/`,
                         # and loads the native CPython extension with zero `libpython` link.

Environment variables:
    TAUT_BIN               Explicit path to the `taut` compiler binary.
    TAUT_PYTHON_BACKEND    Codegen backend: `llvm` (default), `kova`, or `auto`.
    TAUT_PYTHON_OPT        Optimization level: `O3` (default), `O2`, `O1`, `O0`, `Os`, `Oz`.
    TAUT_PYTHON_CACHE_DIR  Override cache directory (default: `<module_dir>/__tautcache__`).
"""

from __future__ import annotations

import hashlib
import importlib.abc
import importlib.machinery
import importlib.util
import os
import platform
import shutil
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Iterable, Sequence

__all__ = [
    "TautCompileError",
    "TautFinder",
    "TautLoader",
    "compile_taut_module",
    "find_taut_bin",
    "install",
    "last_load_info",
    "uninstall",
]

_TAUT_VERSION_CACHE: dict[str, str] = {}
_LAST_LOAD_INFO: dict[str, Any] | None = None


class TautCompileError(ImportError):
    """Raised when `taut build --lib shared` fails while importing a `.taut` module."""


def _package_root() -> Path:
    return Path(__file__).resolve().parent.parent


def _repo_root() -> Path:
    return _package_root().parent.parent


def find_taut_bin(explicit: str | None = None) -> str:
    """Locate the `taut` compiler binary without hardcoding machine-specific paths."""
    candidates: list[str] = []
    if explicit:
        candidates.append(explicit)
    env_bin = os.environ.get("TAUT_BIN")
    if env_bin:
        candidates.append(env_bin)
    which_bin = shutil.which("taut")
    if which_bin:
        candidates.append(which_bin)
    home_bin = Path.home() / ".local" / "bin" / ("taut.exe" if os.name == "nt" else "taut")
    candidates.append(str(home_bin))
    repo_release = _repo_root() / "target" / "release" / ("taut.exe" if os.name == "nt" else "taut")
    candidates.append(str(repo_release))

    for cand in candidates:
        p = Path(cand)
        if p.is_file() and os.access(p, os.X_OK):
            return str(p)
    raise FileNotFoundError(
        "Could not locate the `taut` compiler binary. Set TAUT_BIN or install `taut` on PATH."
    )


def _taut_version(taut_bin: str) -> str:
    cached = _TAUT_VERSION_CACHE.get(taut_bin)
    if cached is not None:
        return cached
    try:
        out = subprocess.check_output(
            [taut_bin, "--version"],
            stderr=subprocess.STDOUT,
            text=True,
            timeout=10,
        ).strip()
    except Exception:
        out = "unknown"
    _TAUT_VERSION_CACHE[taut_bin] = out
    return out


def _platform_tag() -> str:
    sys_name = sys.platform.replace(" ", "_")
    arch = platform.machine().lower() or "unknown"
    py_tag = f"py{sys.version_info.major}{sys.version_info.minor}"
    return f"{sys_name}-{arch}-{py_tag}"


def _extension_suffix() -> str:
    if os.name == "nt":
        return ".pyd"
    if ".so" in importlib.machinery.EXTENSION_SUFFIXES:
        return ".so"
    return importlib.machinery.EXTENSION_SUFFIXES[0]


def _hash_file(h: "hashlib._Hash", path: Path, label: str) -> None:
    h.update(label.encode("utf-8"))
    h.update(b"\0")
    h.update(path.read_bytes())
    h.update(b"\0")


def _compute_cache_key(
    source_path: Path,
    *,
    backend: str,
    opt: str,
    taut_bin: str,
) -> str:
    h = hashlib.sha256()
    h.update(b"taut-python-importer-v1\0")
    h.update(_platform_tag().encode("utf-8"))
    h.update(b"\0")
    h.update(backend.encode("utf-8"))
    h.update(b"\0")
    h.update(opt.encode("utf-8"))
    h.update(b"\0")
    h.update(_taut_version(taut_bin).encode("utf-8"))
    h.update(b"\0")

    _hash_file(h, source_path, f"src:{source_path.name}")
    local_manifest = source_path.parent / "taut.toml"
    if local_manifest.is_file():
        _hash_file(h, local_manifest, "local:taut.toml")
        for sibling in sorted(source_path.parent.glob("*.taut")):
            if sibling.resolve() != source_path.resolve():
                _hash_file(h, sibling, f"sib:{sibling.name}")

    pkg_root = _package_root()
    for rel in (
        "taut.toml",
        "taut_python.taut",
        "src/taut.toml",
        "src/cpython_abi.c",
        "src/cpython.taut",
        "src/buffer.taut",
        "src/python.taut",
        "src/export.taut",
    ):
        p = pkg_root / rel
        if p.is_file():
            _hash_file(h, p, f"pkg:{rel}")

    return h.hexdigest()


def _prepare_build_source(source_path: Path, leaf_name: str, cache_dir: Path, digest: str) -> Path:
    """Return a `.taut` path inside a valid package directory with `taut_python` available."""
    if (source_path.parent / "taut.toml").is_file():
        return source_path

    stage_dir = cache_dir / f"_stage_{leaf_name}_{digest[:16]}"
    stage_dir.mkdir(parents=True, exist_ok=True)
    pkg_root = _package_root().resolve().as_posix()
    manifest_text = (
        "[package]\n"
        f'name = "{leaf_name}"\n'
        'version = "0.1.0"\n'
        'edition = "2026"\n\n'
        "[dependencies.taut_python]\n"
        f'path = "{pkg_root}"\n'
    )
    manifest_path = stage_dir / "taut.toml"
    if not manifest_path.is_file() or manifest_path.read_text(encoding="utf-8") != manifest_text:
        manifest_path.write_text(manifest_text, encoding="utf-8")

    staged_src = stage_dir / source_path.name
    src_bytes = source_path.read_bytes()
    if not staged_src.is_file() or staged_src.read_bytes() != src_bytes:
        staged_src.write_bytes(src_bytes)
    return staged_src


def compile_taut_module(
    mod_name: str,
    source_path: str | Path,
    *,
    cache_dir: str | Path | None = None,
    backend: str | None = None,
    opt: str | None = None,
    taut_bin: str | None = None,
    force: bool = False,
) -> tuple[Path, bool, float]:
    """Compile `source_path` into a cached shared library for CPython import.

    Returns `(so_path, cache_hit, compile_ms)`.
    """
    src = Path(source_path).resolve()
    if not src.is_file():
        raise FileNotFoundError(f"Taut module source not found: {src}")

    resolved_backend = (backend or os.environ.get("TAUT_PYTHON_BACKEND") or "llvm").strip().lower()
    if resolved_backend not in ("llvm", "kova", "auto"):
        raise ValueError(
            f"Unsupported TAUT_PYTHON_BACKEND={resolved_backend!r}; expected 'llvm', 'kova', or 'auto'"
        )
    resolved_opt = (opt or os.environ.get("TAUT_PYTHON_OPT") or "O3").strip()
    resolved_bin = find_taut_bin(taut_bin)

    env_cache = os.environ.get("TAUT_PYTHON_CACHE_DIR")
    if cache_dir is not None:
        resolved_cache_dir = Path(cache_dir).resolve()
    elif env_cache:
        resolved_cache_dir = Path(env_cache).resolve()
    else:
        resolved_cache_dir = src.parent / "__tautcache__"
    resolved_cache_dir.mkdir(parents=True, exist_ok=True)

    leaf_name = mod_name.rsplit(".", 1)[-1]
    digest = _compute_cache_key(
        src,
        backend=resolved_backend,
        opt=resolved_opt,
        taut_bin=resolved_bin,
    )
    ext_suffix = _extension_suffix()
    so_path = resolved_cache_dir / f"{leaf_name}.{_platform_tag()}.{digest[:16]}{ext_suffix}"

    if so_path.is_file() and not force:
        return so_path, True, 0.0

    build_src = _prepare_build_source(src, leaf_name, resolved_cache_dir, digest)
    tmp_so = resolved_cache_dir / f".{leaf_name}.{os.getpid()}.{digest[:8]}{ext_suffix}"

    cmd = [
        resolved_bin,
        "build",
        str(build_src),
        "-o",
        str(tmp_so),
        "--lib",
        "shared",
        "--backend",
        resolved_backend,
        "--opt",
        resolved_opt,
    ]
    if sys.platform == "darwin":
        cmd.extend(["--install-name", f"@rpath/{leaf_name}{ext_suffix}"])
    t0 = time.perf_counter()
    proc = subprocess.run(
        cmd,
        cwd=str(build_src.parent),
        capture_output=True,
        text=True,
    )
    elapsed_ms = (time.perf_counter() - t0) * 1000.0

    if proc.returncode != 0 or not tmp_so.is_file():
        try:
            tmp_so.unlink(missing_ok=True)
        except OSError:
            pass
        raise TautCompileError(
            f"Failed to compile Taut Python extension `{mod_name}` from `{src}` "
            f"(exit={proc.returncode}, backend={resolved_backend}, opt={resolved_opt}):\n"
            f"cmd: {' '.join(cmd)}\n"
            f"stdout:\n{proc.stdout}\n"
            f"stderr:\n{proc.stderr}",
            name=mod_name,
            path=str(src),
        )

    os.replace(tmp_so, so_path)
    return so_path, False, elapsed_ms


class TautLoader(importlib.abc.Loader):
    """Compiles a `.taut` source file into `__tautcache__` and loads it via `ExtensionFileLoader`."""

    def __init__(
        self,
        fullname: str,
        source_path: Path,
        *,
        backend: str | None = None,
        opt: str | None = None,
        cache_dir: str | Path | None = None,
        taut_bin: str | None = None,
    ) -> None:
        self.fullname = fullname
        self.source_path = source_path
        self.backend = backend
        self.opt = opt
        self.cache_dir = cache_dir
        self.taut_bin = taut_bin
        self._ext_loader: importlib.machinery.ExtensionFileLoader | None = None
        self._load_meta: dict[str, Any] = {}

    def create_module(self, spec: importlib.machinery.ModuleSpec) -> Any:
        so_path, cache_hit, compile_ms = compile_taut_module(
            self.fullname,
            self.source_path,
            cache_dir=self.cache_dir,
            backend=self.backend,
            opt=self.opt,
            taut_bin=self.taut_bin,
        )
        backend_used = (
            self.backend or os.environ.get("TAUT_PYTHON_BACKEND") or "llvm"
        ).strip().lower()
        opt_used = (self.opt or os.environ.get("TAUT_PYTHON_OPT") or "O3").strip()
        self._load_meta = {
            "module": self.fullname,
            "source": str(self.source_path),
            "cached_so": str(so_path),
            "cache_hit": cache_hit,
            "backend": backend_used,
            "opt": opt_used,
            "compile_ms": compile_ms,
        }
        self._ext_loader = importlib.machinery.ExtensionFileLoader(
            self.fullname,
            str(so_path),
        )
        ext_spec = importlib.machinery.ModuleSpec(
            name=self.fullname,
            loader=self._ext_loader,
            origin=str(so_path),
        )
        mod = self._ext_loader.create_module(ext_spec)
        if mod is not None:
            mod.__taut_source__ = str(self.source_path)
            mod.__taut_cached_so__ = str(so_path)
            mod.__taut_cache_hit__ = cache_hit
            mod.__taut_backend__ = backend_used
            mod.__taut_opt__ = opt_used
            mod.__taut_compile_ms__ = compile_ms
        return mod

    def exec_module(self, module: Any) -> None:
        global _LAST_LOAD_INFO
        if self._ext_loader is not None:
            self._ext_loader.exec_module(module)
        _LAST_LOAD_INFO = dict(self._load_meta)


class TautFinder(importlib.abc.MetaPathFinder):
    """`sys.meta_path` finder that discovers `<module>.taut` files along `sys.path`."""

    def __init__(
        self,
        *,
        backend: str | None = None,
        opt: str | None = None,
        cache_dir: str | Path | None = None,
        taut_bin: str | None = None,
    ) -> None:
        self.backend = backend
        self.opt = opt
        self.cache_dir = cache_dir
        self.taut_bin = taut_bin

    def find_spec(
        self,
        fullname: str,
        path: Sequence[str] | None,
        target: Any = None,
    ) -> importlib.machinery.ModuleSpec | None:
        leaf = fullname.rsplit(".", 1)[-1]
        search_dirs: Iterable[str] = path if path is not None else sys.path
        for entry in search_dirs:
            if not entry:
                entry = os.getcwd()
            cand = Path(entry) / f"{leaf}.taut"
            if cand.is_file():
                loader = TautLoader(
                    fullname,
                    cand.resolve(),
                    backend=self.backend,
                    opt=self.opt,
                    cache_dir=self.cache_dir,
                    taut_bin=self.taut_bin,
                )
                return importlib.util.spec_from_loader(
                    fullname,
                    loader,
                    origin=str(cand.resolve()),
                )
        return None


def install(
    search_paths: Sequence[str | Path] | None = None,
    *,
    prepend: bool = True,
    backend: str | None = None,
    opt: str | None = None,
    cache_dir: str | Path | None = None,
    taut_bin: str | None = None,
) -> TautFinder:
    """Install `TautFinder` onto `sys.meta_path` (idempotent).

    By default inserts immediately before `importlib.machinery.PathFinder` so `.taut`
    modules resolve cleanly without shadowing built-in or frozen Python modules, and
    never get shadowed by an accidental namespace package directory of the same name.
    """
    if search_paths:
        for raw in reversed(list(search_paths)):
            p = str(Path(raw).resolve())
            if p not in sys.path:
                sys.path.insert(0, p)

    for existing in sys.meta_path:
        if isinstance(existing, TautFinder):
            existing.backend = backend
            existing.opt = opt
            existing.cache_dir = cache_dir
            existing.taut_bin = taut_bin
            return existing

    finder = TautFinder(
        backend=backend,
        opt=opt,
        cache_dir=cache_dir,
        taut_bin=taut_bin,
    )
    if prepend:
        insert_at = len(sys.meta_path)
        for idx, entry in enumerate(sys.meta_path):
            if entry is importlib.machinery.PathFinder:
                insert_at = idx
                break
        sys.meta_path.insert(insert_at, finder)
    else:
        sys.meta_path.append(finder)
    return finder


def uninstall() -> None:
    """Remove all `TautFinder` instances from `sys.meta_path`."""
    sys.meta_path[:] = [f for f in sys.meta_path if not isinstance(f, TautFinder)]


def last_load_info() -> dict[str, Any] | None:
    """Return metadata from the most recent `.taut` module load (or `None`)."""
    return dict(_LAST_LOAD_INFO) if _LAST_LOAD_INFO is not None else None
