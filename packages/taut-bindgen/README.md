# `packages/taut-bindgen`

100% pure-Taut, zero-Rust, zero-C standalone multi-language C-ABI binding generator built on `std.encoding.json` and `std.text.TextBuilder`.

## Modules

- [`abi.taut`](abi.taut) — Strongly-typed C-ABI IR (`AbiType`, `AbiParam`, `AbiField`, `AbiStruct`, `AbiFunc`, `AbiModule`, `StructLayout`), formally verified LP64/LLP64 size/alignment/monotonic-layout contracts (`abi_size_of`, `abi_align_of`, `abi_align_up`, `abi_max_align`, `theorem_struct_layout_step_monotonic`), and validated JSON loader (`AbiModule.from_json`).
- [`emit_c.taut`](emit_c.taut) — Deterministic C99 header emitter (`.h`) with include guards, `<stdint.h>`/`<stdbool.h>`, `#ifdef __cplusplus extern "C"`, `typedef struct`, and strict `(void)` prototypes.
- [`emit_py.taut`](emit_py.taut) — Deterministic Python 3 `ctypes` emitter (`.py`) with `ctypes.Structure`, `argtypes`/`restype`, and UTF-8 safe wrappers.
- [`emit_rs.taut`](emit_rs.taut) — Deterministic Rust FFI emitter (`.rs`) with `#[repr(C)]` structs and `unsafe extern "C"` declarations.
- [`emit_ts.taut`](emit_ts.taut) — Deterministic TypeScript ambient declaration emitter (`.d.ts`) with typed interfaces and pointer aliases.
- [`bindgen_test.taut`](bindgen_test.taut) — End-to-end tests parsing a realistic `libkova_rt` JSON ABI spec, verifying exact C-ABI layout padding, deterministic 4-target code emission, and malformed JSON / ABI error handling.

## Verification & Testing

```bash
taut fmt --check packages/taut-bindgen
taut check packages/taut-bindgen
taut check --mir-verify packages/taut-bindgen
taut test packages/taut-bindgen --backend aot
taut test packages/taut-bindgen --backend kova
```
