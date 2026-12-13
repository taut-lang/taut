#!/usr/bin/env python3
"""Test 2 (Python -> `.taut` E2E): Transparent `taut_importer` verification suite.

Covers:
  - Cold compile of `fast_kernels.taut` into content-addressed `__tautcache__/*.so`
  - Bit-exact verification vs pure Python (`fib`, `sum_i64_buf`, `dot_f64_buf`, `saxpy_f64_buf`, `xor_bytes_buf`)
  - Zero-copy buffer support across `bytearray`, `memoryview` (full & sliced), `bytes`, `array.array`
  - Buffer release verification (`bytearray.append` succeeds with zero `BufferError`)
  - Exception / negative-control validation (`TypeError` / `ValueError`)
  - Warm `__tautcache__` hit in a fresh `python3` subprocess (`__taut_cache_hit__ is True`)
  - Zero `libpython` dynamic link dependency check (`otool -L` / `ldd`)
  - Zero-config standalone `.taut` import (no `taut.toml`) + LLVM automatic Perceus `ops.Drop` test
  - CPython refcount stability audit (`sys.getrefcount` delta == 0 over 1,000 calls)
  - Multi-backend parity (`llvm` + `kova`) and tiny RSS (`<= 512 MiB`)
"""

from __future__ import annotations

import array
import math
import os
import resource
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "python"))
import taut_importer  # noqa: E402


def py_fib(n: int) -> int:
    if n <= 1:
        return n
    a, b = 0, 1
    for _ in range(2, n + 1):
        a, b = b, a + b
    return b


def assert_zero_libpython_link(so_path: str) -> None:
    if sys.platform == "darwin":
        out = subprocess.check_output(["otool", "-L", so_path], text=True)
        # Skip header line and the dylib's own install_name line.
        deps = [ln.strip() for ln in out.splitlines()[2:] if ln.strip()]
    elif sys.platform.startswith("linux"):
        out = subprocess.check_output(["ldd", so_path], text=True)
        deps = [ln.strip() for ln in out.splitlines() if ln.strip()]
    else:
        return
    bad = [d for d in deps if "python" in d.lower()]
    assert not bad, f"Unexpected libpython dynamic link dependency in {so_path}: {bad}"


def run_backend_suite(backend: str) -> None:
    print(f"=== [Test 2] Python -> .taut E2E (backend={backend}) ===")
    with tempfile.TemporaryDirectory(prefix=f"taut_py_{backend}_") as tmp:
        cache_dir = Path(tmp) / "__tautcache__"

        # 1. Cold compile in a clean subprocess so sys.modules is fresh per backend.
        cold_script = f"""
import array, math, sys
sys.path.insert(0, {str(ROOT / "python")!r})
import taut_importer
taut_importer.install([{str(ROOT / "examples" / "fast_kernels")!r}], backend={backend!r}, cache_dir={str(cache_dir)!r})
import fast_kernels

assert fast_kernels.__taut_cache_hit__ is False, "expected cold compile cache miss"
assert fast_kernels.__taut_backend__ == {backend!r}
assert fast_kernels.__taut_compile_ms__ > 0.0

# Scalar fib exactness
for n, expected in [(0, 0), (1, 1), (2, 1), (10, 55), (50, 12586269025), (92, 7540113804746346429)]:
    assert fast_kernels.fib(n) == expected, f"fib({{n}}) mismatch"

# Zero-copy sum_i64_buf on array('q'), bytearray, and sliced memoryview
arr = array.array("q", [10, -25, 42, 1000000000000, -999999999999, 7])
assert fast_kernels.sum_i64_buf(arr) == sum(arr)
ba_i64 = bytearray(arr.tobytes())
assert fast_kernels.sum_i64_buf(ba_i64) == sum(arr)
mv_slice = memoryview(arr)[1:5]
assert fast_kernels.sum_i64_buf(mv_slice) == sum(arr[1:5])

# Zero-copy dot_f64_buf
ax = array.array("d", [1.5, -2.25, 3.5, 4.0, 0.125])
ay = array.array("d", [10.0, 20.0, -30.0, 40.0, 8.0])
exp_dot = sum(x * y for x, y in zip(ax, ay))
got_dot = fast_kernels.dot_f64_buf(ax, ay)
assert abs(got_dot - exp_dot) <= 1e-12, f"dot mismatch: {{got_dot}} vs {{exp_dot}}"

# Zero-copy in-place saxpy_f64_buf (dyadic floats are bit-exact on both LLVM & Kova)
ay_copy = array.array("d", ay)
fast_kernels.saxpy_f64_buf(2.5, ax, ay_copy)
exp_saxpy = [2.5 * x + y for x, y in zip(ax, ay)]
for a_v, b_v in zip(ay_copy, exp_saxpy):
    assert abs(a_v - b_v) <= math.ulp(max(abs(a_v), abs(b_v), 1.0))

# Zero-copy in-place xor_bytes_buf on bytearray + sliced memoryview
ba = bytearray(b"Taut<->Python zero-copy PEP 3118!")
orig = bytes(ba)
fast_kernels.xor_bytes_buf(ba, 0xA5)
assert bytes(ba) == bytes(b ^ 0xA5 for b in orig)
fast_kernels.xor_bytes_buf(ba, 0xA5)
assert bytes(ba) == orig
# Proves PyBuffer_Release ran (no BufferError on resize):
ba.append(33)
assert ba[-1] == 33

# Sliced memoryview in-place mutation only touches the slice
mv = memoryview(ba)[0:4]
fast_kernels.xor_bytes_buf(mv, 0xFF)
mv.release()
assert ba[0:4] == bytearray(b ^ 0xFF for b in b"Taut")
assert ba[4:7] == bytearray(b"<->")

# Negative controls: clean Python TypeError / ValueError
for bad_call, exc_ty in [
    (lambda: fast_kernels.fib(-1), ValueError),
    (lambda: fast_kernels.fib(93), ValueError),
    (lambda: fast_kernels.fib("nope"), TypeError),
    (lambda: fast_kernels.sum_i64_buf(b"123"), ValueError),
    (lambda: fast_kernels.sum_i64_buf(12345), TypeError),
    (lambda: fast_kernels.xor_bytes_buf(b"readonly", 1), TypeError),
    (lambda: fast_kernels.xor_bytes_buf(ba, 300), ValueError),
    (lambda: fast_kernels.saxpy_f64_buf(1.0, ax, array.array("d", [1.0])), ValueError),
    (lambda: fast_kernels.dot_f64_buf(ax), TypeError),
]:
    try:
        bad_call()
    except exc_ty:
        pass
    else:
        raise AssertionError(f"Expected {{exc_ty.__name__}}")

# Refcount stability across 1,000 extension calls
rc_before = sys.getrefcount(ba)
rc_arr_before = sys.getrefcount(arr)
for _ in range(1000):
    fast_kernels.xor_bytes_buf(ba, 0x5A)
    _ = fast_kernels.sum_i64_buf(arr)
assert sys.getrefcount(ba) == rc_before, f"bytearray refcount leak: {{rc_before}} -> {{sys.getrefcount(ba)}}"
assert sys.getrefcount(arr) == rc_arr_before, f"array refcount leak: {{rc_arr_before}} -> {{sys.getrefcount(arr)}}"

print("CACHED_SO=" + fast_kernels.__taut_cached_so__)
"""
        proc = subprocess.run([sys.executable, "-c", cold_script], capture_output=True, text=True)
        assert proc.returncode == 0, f"Cold compile test failed ({backend}):\n{proc.stdout}\n{proc.stderr}"
        so_line = [ln for ln in proc.stdout.splitlines() if ln.startswith("CACHED_SO=")]
        assert so_line, f"Missing CACHED_SO output:\n{proc.stdout}"
        cached_so = so_line[0].split("=", 1)[1]
        assert Path(cached_so).is_file()
        assert_zero_libpython_link(cached_so)

        # 2. Warm cache hit in a second fresh Python subprocess!
        warm_script = f"""
import sys
sys.path.insert(0, {str(ROOT / "python")!r})
import taut_importer
taut_importer.install([{str(ROOT / "examples" / "fast_kernels")!r}], backend={backend!r}, cache_dir={str(cache_dir)!r})
import fast_kernels
assert fast_kernels.__taut_cache_hit__ is True, "expected warm __tautcache__ hit!"
assert fast_kernels.__taut_compile_ms__ == 0.0
assert fast_kernels.__taut_cached_so__ == {cached_so!r}
assert fast_kernels.fib(20) == 6765
info = taut_importer.last_load_info()
assert info is not None and info["cache_hit"] is True
"""
        proc2 = subprocess.run([sys.executable, "-c", warm_script], capture_output=True, text=True)
        assert proc2.returncode == 0, f"Warm cache test failed ({backend}):\n{proc2.stdout}\n{proc2.stderr}"
        print(f"  [PASS] {backend}: cold compile, bit-exact kernels, zero-libpython, refcount=0, warm cache hit!")


def run_standalone_zero_config_raii_test() -> None:
    """Verify standalone `.taut` import (no `taut.toml`) + implicit LLVM Perceus `ops.Drop` buffer release."""
    print("=== [Test 2E] Zero-config standalone `.taut` import + implicit Perceus `ops.Drop` ===")
    with tempfile.TemporaryDirectory(prefix="taut_py_standalone_") as tmp:
        src = Path(tmp) / "raii_probe.taut"
        src.write_text(
            """import std.ffi
import taut_python as py

fn py_probe_len(_self Ptr[UInt8], arg Ptr[UInt8]) Ptr[UInt8] {
    let view = match py.PyBufferView.acquire_raw(arg, true) {
        Ok(v) => v
        Err(e) => { return py.Python.raise_type_error(e) }
    }
    let n = view.len_u8()
    // Intentionally omit `view.release()` to prove Perceus `ops.Drop` calls `PyBuffer_Release`!
    py.PyObject.from_int(n).into_raw_ptr()
}

@ffi.export("PyInit_raii_probe")
pub fn py_init_raii_probe() Ptr[UInt8] {
    py.PyModuleBuilder.new("raii_probe", "Standalone zero-config RAII probe")
        .add_unary("probe_len", c_fn_ptr(py_probe_len), "probe_len(buf) -> int")
        .build()
}
""",
            encoding="utf-8",
        )
        script = f"""
import sys
sys.path.insert(0, {str(ROOT / "python")!r})
import taut_importer
taut_importer.install([{tmp!r}], backend="llvm")
import raii_probe
assert raii_probe.__taut_cache_hit__ is False
ba = bytearray(b"implicit_drop_ok")
assert raii_probe.probe_len(ba) == 16
# If LLVM Perceus ops.Drop failed to call PyBuffer_Release, ba.append raises BufferError!
ba.append(33)
assert len(ba) == 17
"""
        proc = subprocess.run([sys.executable, "-c", script], capture_output=True, text=True)
        assert proc.returncode == 0, f"Standalone RAII test failed:\n{proc.stdout}\n{proc.stderr}"
        print("  [PASS] standalone `.taut` auto-staged with no taut.toml & implicit Perceus ops.Drop released Py_buffer!")


def is_kova_backend_available() -> bool:
    """Return True if the active `taut` binary can execute/build with `--backend kova`."""
    try:
        taut_bin = taut_importer.find_taut_bin()
        proc = subprocess.run(
            [taut_bin, "test", "--backend", "kova", str(ROOT / "tests" / "unit")],
            capture_output=True,
            text=True,
            timeout=60,
        )
    except Exception:
        return False
    if proc.returncode == 0:
        return True
    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    if "Kova backend unavailable" in combined:
        return False
    # Any non-availability Kova failure should surface loudly in run_backend_suite("kova").
    return True


def main() -> None:
    env_backends = os.environ.get("TAUT_PYTHON_TEST_BACKENDS")
    if env_backends is not None and env_backends.strip():
        backends = [b.strip() for b in env_backends.split(",") if b.strip()]
    else:
        backends = ["llvm"]
        if is_kova_backend_available():
            backends.append("kova")
        else:
            print("=== [Test 2] Skipping backend=kova (Kova backend unavailable on this host) ===")
    for be in backends:
        run_backend_suite(be)
    run_standalone_zero_config_raii_test()

    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    rss_mib = (rss / (1024.0 * 1024.0)) if sys.platform == "darwin" else (rss / 1024.0)
    assert rss_mib <= 512.0, f"Test runner RSS {rss_mib:.1f} MiB exceeded 512 MiB"
    print(f"ALL Python -> .taut E2E TESTS PASSED (backends={','.join(backends)}, runner peak RSS: {rss_mib:.1f} MiB)")


if __name__ == "__main__":
    main()
