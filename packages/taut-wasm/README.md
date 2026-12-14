# `packages/taut-wasm/` — Pure-Taut WebAssembly 1.0 MVP Compiler & Reactive Client Store

100% Pure-Taut WebAssembly 1.0 MVP binary encoder, fail-closed structural validator,
JSON-IR compiler, and reactive Wasm client store generator (`D-75` Stage 1, preparing
retirement of `crates/taut-wasm` and `crates/taut-wasm-client`):

- **`encode.taut`**: Nominal `@distinct` Wasm indices (`WasmTypeIdx`, `WasmFuncIdx`, `WasmLocalIdx`, `WasmGlobalIdx`, `WasmMemOffset`), `@ffi.repr(UInt8)` tags (`WasmValType`, `WasmSectionId`, `WasmExportKind`, `WasmOpcode`), verified ULEB128/SLEB128 codecs (`I64_MIN..=I64_MAX`, `0..=U32_MAX`), bit-exact IEEE-754 `f32`/`f64` encoders, and `WasmBuf`.
- **`module.taut`**: Flat-arena `WasmModule` builder (Sections 1..=11) + fail-closed `WasmModule.validate_structure()` (type/func/global/table/memory index bounds, non-void value types, MVP single-return check, unique non-empty exports, `<= 65536` memory pages).
- **`client_store.taut`**: Pure-Taut drop-in replacement for `crates/taut-wasm-client` (`WasmClientConfig` + `WasmClientCompiler.compile`) emitting a standalone `.wasm` reactive state store (`on_delta`, `on_snapshot`, `flush_due`, anti-join handoffs, `get_slot`/`set_slot`, `subscribe`, `reset`).
- **`ir_lower.taut`**: Pure-Taut JSON-IR -> Wasm 1.0 MVP compiler (`WasmIrModule.compile_json`) supporting `i32`/`i64`/`f32`/`f64`, globals, linear memory, data segments, structured `block`/`loop`/`if`/`br`/`br_if`, and direct/recursive function calls.
- **`main.taut`**: Standalone CLI (`emit-ir`, `emit-client`).

## Usage

```bash
taut run packages/taut-wasm/main.taut -- emit-ir --in module.json --out module.wasm
taut run packages/taut-wasm/main.taut -- emit-client --coalesce-ms 33 --out store.wasm
```
