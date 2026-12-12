# `packages/taut-bindgen`

100% pure-Taut, zero-Rust, zero-C standalone **multi-language C-ABI binding generator & C99/C11 header importer** built on `std.encoding.json`, `std.text.TextBuilder`, `std.os.args`, `std.os.fs`, and single-source `comptime for` match-arm splicing (`ABI_SCALAR_TABLE` + `C_TO_TAUT_SCALAR_TABLE`).

## Modules

### Export (JSON ABI -> 7 Languages)
- [`abi.taut`](abi.taut) — Strongly-typed C-ABI IR (`AbiType`, `AbiParam`, `AbiField`, `AbiStruct`, `AbiFunc`, `AbiModule`, `StructLayout`), single-source `comptime` `ABI_SCALAR_TABLE`, formally verified LP64/LLP64 size/alignment/monotonic-layout contracts (`abi_size_of`, `abi_align_of`, `abi_align_up`, `abi_max_align`, `theorem_struct_layout_step_monotonic`, `theorem_two_field_layout_disjoint`), and validated JSON loader (`AbiModule.from_json`).
- [`emit_c.taut`](emit_c.taut) — Deterministic C99 header emitter (`.h`) with include guards, `<stdint.h>`/`<stdbool.h>`, `#ifdef __cplusplus extern "C"`, `typedef struct`, and strict `(void)` prototypes.
- [`emit_py.taut`](emit_py.taut) — Deterministic Python 3 `ctypes` emitter (`.py`) with `ctypes.Structure`, `argtypes`/`restype`, and UTF-8 safe wrappers.
- [`emit_rs.taut`](emit_rs.taut) — Deterministic Rust FFI emitter (`.rs`) with `#[repr(C)]` structs and `unsafe extern "C"` declarations.
- [`emit_ts.taut`](emit_ts.taut) — Deterministic TypeScript ambient declaration emitter (`.d.ts`) with typed interfaces and pointer aliases.
- [`emit_go.taut`](emit_go.taut) — Deterministic `gofmt`-clean Go `cgo` emitter (`.go`) with `#cgo LDFLAGS`, `toC()`/`*FromC()` struct converters, and `C.CString`/`defer C.free` wrappers.
- [`emit_swift.taut`](emit_swift.taut) — Deterministic Swift C-ABI emitter (`.swift` + `module.modulemap`) with `@frozen` structs, `@_silgen_name` declarations, and `withCString` wrappers.
- [`emit_kotlin.taut`](emit_kotlin.taut) — Deterministic Kotlin JNA emitter (`.kt`) with `@Structure.FieldOrder` `Structure.ByValue` structs, `Library` interface, and `Native.load` singleton facade.

### Import (C99/C11 `.h` -> Taut FFI Bindings)
- [`c_lexer.taut`](c_lexer.taut) — Pure-Taut C99/C11 comment stripper (`/* ... */`, `//`, `\<newline>` continuations), preprocessor directive handler (`#define` integer/hex/binary/octal/shift/bitwise expressions, `#ifdef __cplusplus` / `#if 0` conditional skipping, `#include`/`#pragma`/`#ifndef` guards), tokenizer, and checked constant-expression evaluator.
- [`c_types.taut`](c_types.taut) — Single-source `comptime` `C_TO_TAUT_SCALAR_TABLE` with target pointer-width awareness (`64`-bit / `32`-bit for `size_t`/`uintptr_t`/`ssize_t`/`intptr_t`/`ptrdiff_t`), formal pointer-width alignment theorems (`theorem_c_ptr_width_alignment`, `theorem_c_fixed_width_target_invariant`), C header AST records, and `taut fmt`-compliant Taut FFI emitter (`CHeaderModule.emit_taut`, `CImporter.import_header`).
- [`import_c.taut`](import_c.taut) — Recursive-descent C99/C11 header parser (`CHeaderModule.parse`) with fail-closed diagnostics.

### CLI & Tests
- [`cli.taut`](cli.taut) — Unified CLI controller (`BindgenCli.run_args`, `BindgenCli.run_import_c`, `BindgenCli.import_c_file`) supporting both `--lang c|python|rust|ts|go|swift|kotlin|all` export and `import-c <header.h>` import.
- [`bindgen_test.taut`](bindgen_test.taut) — Comprehensive tests for 7-language export, C99/C11 header import, pointer-width scaling, CLI dispatch, determinism, and fail-closed error diagnostics.

## `import-c` Usage

```text
taut-bindgen import-c <header.h> [--out <out.taut>] [--module <name>] [--lib <name>] [--c-src <file.c>] [--ptr-bits 32|64] [--cstr]
```

### Supported C99/C11 Header Subset
- **Comments & Preprocessor**: `/* ... */`, `//`, `\<newline>` continuations, `#include`, `#pragma`, `#ifndef`/`#ifdef`/`#if`/`#else`/`#elif`/`#endif` (automatically skipping `#ifdef __cplusplus` / `#if 0` blocks), `#define NAME <int|hex|bin|oct|shift|bitwise|arith>` constants (including references to earlier `#define` names).
- **Types & Scalars** (via single-source `comptime` `C_TO_TAUT_SCALAR_TABLE`):
  - `int8_t`..`int64_t` -> `Int8`..`Int64`; `uint8_t`..`uint64_t` -> `UInt8`..`UInt64`
  - `size_t`/`uintptr_t` -> `UInt64` (`UInt32` with `--ptr-bits 32`); `ssize_t`/`intptr_t`/`ptrdiff_t` -> `Int64` (`Int32` with `--ptr-bits 32`)
  - `float`/`double`/`bool`/`void` -> `Float32`/`Float64`/`Bool`/`Unit`
  - `const char*` -> `Ptr[UInt8]` (or `CStr` with `--cstr`); `const void*` -> `Ptr[UInt8]`; `void*` -> `MutPtr[UInt8]`; `const T*` -> `Ptr[T]`; `T*` -> `MutPtr[T]`; function pointers -> `Ptr[UInt8]` with doc comment noting the exact C signature
- **Declarations**:
  - `enum` & `typedef enum` (explicit values, bit shifts, negative values, auto-increment) -> `pub const NAME Int32 = ...`
  - `typedef` scalar, pointer, and function-pointer aliases -> `pub type Alias = ...`
  - `struct` & `typedef struct` (nested structs, self-referential tag aliases, pointers, fixed-size arrays `[T; N]`, bitfields `: N`, function-pointer fields, forward-declared opaque structs, and `__attribute__((packed))` -> `@ffi.packed`) -> `@ffi.repr(C)` `pub record ...`
  - `union` & `typedef union` -> `pub union ...`
  - `extern` and regular function prototypes (`const`/`volatile`/`restrict`, `(void)`/`()`, array parameter decay, keyword-safe parameter sanitization, and C variadics `...` with doc note) -> `pub extern "C" fn ...`
- **Fail-Closed Diagnostics**: Unterminated comments/`#if` blocks, unknown C types, unsupported ABI types (`long double`, `__int128`), flexible array members (`data[]`), and C function names colliding with Taut keywords fail closed with explicit line-numbered diagnostics instead of silently emitting bogus signatures.

## Verification & Testing

```bash
taut fmt --check packages/taut-bindgen
taut check packages/taut-bindgen
taut test packages/taut-bindgen --backend aot
taut test packages/taut-bindgen --backend kova
```
