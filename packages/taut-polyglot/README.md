# `taut-polyglot` (Pure-Taut Polyglot Binding Generator)

100% Pure-Taut binding generator (`D-75` Stage 1) replacing the legacy Rust `crates/taut-polyglot` crate. Reads canonical Taut ABI JSON (`abi_version = 1`) and emits production host bindings for six target ecosystems:

- **C99/C11** (`<mod>.h`): `@ffi.repr(C)` packed/aligned structs, unit/tagged enums, Perceus handle typedefs, and `extern "C"` prototypes.
- **TypeScript + Wasm32** (`<mod>.d.ts`, `<mod>.mjs`): strict TypeScript declarations and zero-dependency ES module Wasm32 auto-object bridge with `try / finally` Perceus cleanup.
- **Python 3 C-API** (`<mod>_pyext.c`, `<mod>.pyi`, `pyproject.toml`, `setup.py`, `MANIFEST.in`): native CPython extension with PEP 3118 buffer protocol, DLPack `TautTensor`, `@ffi.repr(C)` & Perceus RC classes, `Py_BEGIN_ALLOW_THREADS`, and PEP 703 `Py_MOD_GIL_NOT_USED`.
- **Node.js N-API v8** (`<mod>_napi.c`, `<mod>_napi.d.ts`): zero-`node-gyp` native C addon with `napi_define_class`, external `ArrayBuffer` zero-copy typed arrays, finalizers, and TypeScript definitions.
- **Swift 6** (`Bindings.swift`, `module.modulemap`): `@_silgen_name` bridge with automatic `defer { _tn_rc_dec(...) }` UTF-8 string marshaling and Clang module map.
- **Java / Android JNI** (`<mod>_jni.c`, `<Class>.java`): JNI C bridge with `_1` underscore mangling and `System.loadLibrary` wrapper class.

## Usage

```bash
taut run packages/taut-polyglot/main.taut -- \
  --abi path/to/module.abi.json \
  --target all \
  --out ./generated
```

Supported `--target` values: `c`, `ts`, `python`, `napi`, `swift`, `jni`, `all`.
Optional Java flags: `--java-pkg com.example`, `--java-class MyBindings`.
