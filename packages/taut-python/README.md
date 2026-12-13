# `taut-python` — Zero-Header Bidirectional Taut ↔ Python Bridge

`packages/taut-python` provides a Mojo-inspired, zero-header, zero-`-lpython`-link bidirectional bridge between **Taut** and **CPython 3.10–3.14**:

- **Zero build-time `Python.h` dependency** and **zero link-time `-lpython` dependency** (`otool -L` / `ldd` links only system `libSystem` / `libc`).
- **Runtime dynamic CPython resolution**: probes `dlsym(RTLD_DEFAULT, ...)` first when loaded inside a running Python interpreter, falling back to `TAUT_PYTHON_LIB`, `python3` `sysconfig` discovery, and platform library candidates when invoked standalone from a Taut executable.
- **Perceus RAII handles (`ops.Drop` + idempotent `AtomicInt`)**:
  - `Python`: `Python.init()`, `Python.attach()`, `Python.gil()`, `Python.import_module(name)`, `Python.eval(expr)`, `Python.exec(code)`, `Python.version()`, `Python.raise_*_error(msg)`.
  - `GilGuard`: RAII `PyGILState_Ensure` / `PyGILState_Release`.
  - `PyObject`: RAII `Py_DecRef`, `.inc_ref()`, `.into_raw_ptr()`, `.is_valid()`, `.from_int` / `.from_float` / `.from_text` / `.from_bool` / `.none()`, `.to_int` / `.to_float` / `.to_bool` / `.to_text()`, `.attr` / `.set_attr`, `.get_item` / `.set_item`, `.call0` / `.call1` / `.call2` / `.call_args`, `.buffer(writable)`.
  - `PyBufferView`: zero-copy PEP 3118 `PyObject_GetBuffer` / `PyBuffer_Release` directly over Python `bytes`, `bytearray`, `memoryview`, `array.array`, and NumPy arrays with formally verified bounds contracts (`requires 0 <= idx && idx < self.byte_len / 8`, `requires !self.readonly`).
  - `PyModuleBuilder` + `PyArgs`: declarative pure-Taut CPython extension builder emitting `@ffi.export("PyInit_<modname>")` via `PyModule_Create2` (PEP 384 Stable ABI) with zero hand-written C glue.
- **Transparent Python import hook (`python/taut_importer.py`)**: pure-Python `sys.meta_path` Finder/Loader (`import taut_importer; taut_importer.install()`) that discovers `<mod>.taut` on `sys.path`, compiles on cache miss via `taut build --lib shared --opt O3` into content-addressed `__tautcache__/*.so`, supports both `TAUT_PYTHON_BACKEND=llvm` (default) and `TAUT_PYTHON_BACKEND=kova`, and auto-stages standalone `.taut` files with no `taut.toml` required.

## Quick Start

### 1. Python directly importing a `.taut` module

Write `fast_kernels.taut` (see [examples/fast_kernels/fast_kernels.taut](examples/fast_kernels/fast_kernels.taut)):

```taut
import std.ffi
import taut_python as py

fn py_sum_i64_buf(_self Ptr[UInt8], arg Ptr[UInt8]) Ptr[UInt8] {
    let view = match py.PyBufferView.acquire_raw(arg, false) {
        Ok(v) => v
        Err(e) => { return py.Python.raise_type_error(e) }
    }
    if view.len_bytes() % 8 != 0 {
        view.release()
        return py.Python.raise_value_error("buffer byte length must be a multiple of 8")
    }
    let n = view.len_i64()
    let ptr = view.as_i64_ptr()
    var acc = 0
    var i = 0
    while i < n
        invariant 0 <= i && i <= n
    {
        acc = acc.wrapping_add(unsafe { ptr.add(i).read() } as Int)
        i += 1
    }
    view.release()
    py.PyObject.from_int(acc).into_raw_ptr()
}

@ffi.export("PyInit_fast_kernels")
pub fn py_init_fast_kernels() Ptr[UInt8] {
    py.PyModuleBuilder.new("fast_kernels", "Zero-copy native Python kernels")
        .add_unary("sum_i64_buf", c_fn_ptr(py_sum_i64_buf), "sum_i64_buf(buf) -> int")
        .build()
}
```

Import it directly from Python:

```python
import array, sys
sys.path.insert(0, "packages/taut-python/python")
import taut_importer

taut_importer.install(["packages/taut-python/examples/fast_kernels"])
import fast_kernels  # Cold-compiles once into __tautcache__/, warm cache hit thereafter

arr = array.array("q", range(1_000_000))
print(fast_kernels.sum_i64_buf(arr))
```

### 2. Taut calling Python & mutating Python buffers zero-copy

See [examples/taut_calls_python/main.taut](examples/taut_calls_python/main.taut):

```taut
import taut_python as py

fn main() {
    let _rt = match py.Python.init() { Ok(r) => r, Err(_) => { return } }
    let _gil = py.Python.gil()
    let ba = match py.Python.eval("bytearray(b'taut')") { Ok(v) => v, Err(_) => { return } }
    {
        let view = match ba.buffer(true) { Ok(v) => v, Err(_) => { return } }
        let n = view.len_u8()
        if !view.is_readonly() {
            var i = 0
            while i < n
                invariant 0 <= i && i <= n
            {
                let b = view.get_u8(i) as Int
                view.set_u8(i, ((b - 32) & 255) as UInt8)
                i += 1
            }
        }
    }
}
```

## Measured Benchmarks (vs Pure Python)

Measured locally on **Apple Silicon (`Darwin arm64`)**, **CPython 3.14.8**, `opt=O3`, median of 5–9 runs via [`examples/bench_vs_python.py`](examples/bench_vs_python.py):

| Workload | Pure Python (ms) | Taut LLVM `-O3` (ms) | LLVM Speedup | Taut Kova `-O3` (ms) | Kova Speedup | Accuracy |
|---|---:|---:|---:|---:|---:|---|
| `fib(80)` × 20,000 calls | 21.724 | 1.530 | **14.2×** | 1.297 | **16.9×** | exact |
| `sum_i64_buf` (1M `int64`, 8 MiB) | 16.161 | 0.095 | **170.8×** | 0.296 | **55.4×** | exact |
| `dot_f64_buf` (500k `float64`) | 17.049 | 0.304 | **56.1×** | 0.451 | **37.9×** | exact |
| `saxpy_f64_buf` (500k `f64` in-place) | 23.002 | 0.143 | **161.4×** | 0.194 | **117.8×** | bit-exact (LLVM) / ≤1 ULP FMA (Kova) |
| `xor_bytes_buf` (1 MiB `bytearray`) | 38.231 | 0.153 | **250.2×** | 0.285 | **129.3×** | bit-exact |
| Warm `__tautcache__` import | — | 6.84 ms | — | 8.51 ms | — | — |
| Cold `.taut` → `.so` compile | — | ~2.2 s | — | **~128 ms** (92 KB `.so`) | — | — |
| Peak process RSS | — | 50.4 MiB | — | 59.7 MiB | — | ≤ 512 MiB budget |

> Numbers above compare against pure-Python `for` loops over `array.array` / `bytearray` (not NumPy C/BLAS). Run `python3 packages/taut-python/examples/bench_vs_python.py` to reproduce on your machine.

## Verification & Trust Boundary (`D-53`)

- **Machine-checked in Taut (`taut check`)**:
  - `packages/taut-python` verifies with **0 diagnostics** (**403 L0-fast + 35 L1-Z3** proofs across package + `std` deps; **0** `--strict-overflow` errors inside `packages/taut-python/src/`).
  - Buffer element-count, byte-offset alignment (`theorem_py_buffer_stride_bounds`), `PyBufferView` record invariants (`byte_len >= 0 && itemsize >= 1`), readonly guards (`requires !self.readonly`), and all loop invariants are statically discharged by L0/Z3.
- **Unverified FFI TCB boundary**:
  - `src/cpython_abi.c` (~795 LOC C11, compiled with `-std=c11 -O2 -Wall -Wextra -Werror`, zero `#include <Python.h>`) is outside the SMT proof boundary and relies on CPython's PEP 384 / PEP 3118 Stable ABI layouts (`PyMethodDef`, `Py_buffer`, `PyModuleDef`) for standard 64-bit CPython 3.10–3.14 builds (free-threaded `3.13t`/`3.14t` `Py_GIL_DISABLED` `PyObject` header layout is not yet targeted).
  - Automatic Perceus `ops.Drop` runs in LLVM AOT (`--backend llvm`, the default for `taut_importer.py`, verified by zero-release `PyBufferView` + `sys.getrefcount` tests). When targeting `--backend kova`, call idempotent `.release()` on `PyBufferView` / `PyObject` / `GilGuard` handles (no-op if already dropped).

## Running Tests

```bash
# Formal verification + formatting
taut fmt --check packages/taut-python
taut check packages/taut-python
taut check packages/taut-python/examples/fast_kernels
taut check packages/taut-python/examples/taut_calls_python

# Pure-Taut unit tests (no Python required, both backends)
taut test --backend aot packages/taut-python/tests/unit
taut test --backend kova packages/taut-python/tests/unit

# Test 1: Taut -> Python E2E (calls math/json/array, zero-copy buffers, 0 refcount leaks, live=0)
taut test --backend aot packages/taut-python/tests/taut_to_python

# Test 2: Python -> .taut E2E (both LLVM & Kova, warm cache, zero libpython, standalone RAII)
python3 packages/taut-python/tests/test_python_imports_taut.py

# Benchmark
python3 packages/taut-python/examples/bench_vs_python.py
```
