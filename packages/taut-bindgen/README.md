# `packages/taut-bindgen`

100% pure-Taut, zero-Rust, zero-C standalone **7-language C-ABI binding generator** built on `std.encoding.json`, `std.text.TextBuilder`, `std.os.args`, and single-source `comptime for` match-arm splicing (`ABI_SCALAR_TABLE`), achieving full target-language parity with Rust `crates/taut-polyglot`.

## Modules

- [`abi.taut`](abi.taut) — Strongly-typed C-ABI IR (`AbiType`, `AbiParam`, `AbiField`, `AbiStruct`, `AbiFunc`, `AbiModule`, `StructLayout`), single-source `comptime` `ABI_SCALAR_TABLE`, formally verified LP64/LLP64 size/alignment/monotonic-layout contracts (`abi_size_of`, `abi_align_of`, `abi_align_up`, `abi_max_align`, `theorem_struct_layout_step_monotonic`, `theorem_two_field_layout_disjoint`), and validated JSON loader (`AbiModule.from_json`).
- [`emit_c.taut`](emit_c.taut) — Deterministic C99 header emitter (`.h`) with include guards, `<stdint.h>`/`<stdbool.h>`, `#ifdef __cplusplus extern "C"`, `typedef struct`, and strict `(void)` prototypes.
- [`emit_py.taut`](emit_py.taut) — Deterministic Python 3 `ctypes` emitter (`.py`) with `ctypes.Structure`, `argtypes`/`restype`, and UTF-8 safe wrappers.
- [`emit_rs.taut`](emit_rs.taut) — Deterministic Rust FFI emitter (`.rs`) with `#[repr(C)]` structs and `unsafe extern "C"` declarations.
- [`emit_ts.taut`](emit_ts.taut) — Deterministic TypeScript ambient declaration emitter (`.d.ts`) with typed interfaces and pointer aliases.
- [`emit_go.taut`](emit_go.taut) — Deterministic `gofmt`-clean Go `cgo` emitter (`.go`) with `#cgo LDFLAGS`, `toC()`/`*FromC()` struct converters, and `C.CString`/`defer C.free` wrappers.
- [`emit_swift.taut`](emit_swift.taut) — Deterministic Swift C-ABI emitter (`.swift` + `module.modulemap`) with `@frozen` structs, `@_silgen_name` declarations, and `withCString` wrappers.
- [`emit_kotlin.taut`](emit_kotlin.taut) — Deterministic Kotlin JNA emitter (`.kt`) with `@Structure.FieldOrder` `Structure.ByValue` structs, `Library` interface, and `Native.load` singleton facade.
- [`cli.taut`](cli.taut) — Pure CLI target dispatcher (`BindgenCli.run_args`, `TargetLang`, `GeneratedArtifact`) supporting `--lang c|python|rust|ts|go|swift|kotlin|all` and `--help`.
- [`bindgen_test.taut`](bindgen_test.taut) — End-to-end tests parsing a realistic `libkova_rt` JSON ABI spec, verifying C-ABI layout padding, deterministic 7-target emission, CLI dispatch, and malformed JSON/ABI error controls.

## Verification & Testing

```bash
taut fmt --check packages/taut-bindgen
taut check packages/taut-bindgen
taut check --mir-verify packages/taut-bindgen
taut test packages/taut-bindgen --backend aot
taut test packages/taut-bindgen --backend kova
```
