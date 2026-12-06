# Taut Standard Library (`std/`) — Architecture Blueprint & Complete Module Map

The Taut Standard Library (**27 namespaces · 112 non-test modules**) follows a **layered, pure-Taut-first, formally verified** design:

- **Zero-FFI Core & Collections**: Every data structure (`List` methods, `Map`, `Set`, `Deque`, `MinHeap`/`MaxHeap`, `OrderedMap`, `OrderedSet`, `BitVec`, `LruCache`, `Store`, `CyclicGraph`, `Bytes`, `algo`, `math`, `random`, `text`, `unicode`, `path`, `time`, `base64`, `compress`, `serde`, `wire`, `json`, `toml`, `csv`, `url`, `dotenv`, `args`, `log`, `assert`) is implemented in pure Taut on top of minimal runtime primitives and Perceus COW value semantics.
- **Zero Cyclic RC References**: Tree, cache, and graph containers (`OrderedMap`, `OrderedSet`, `LruCache`, `Store`, `CyclicGraph`) use flat parallel index arenas with `free_list` reuse — guaranteeing deterministic deallocation (`live_objects == 0`) with zero GC pauses and zero per-node heap allocations.
- **Refinement Contracts at API Boundaries**: Domain invariants (`NonNegative`, `Positive`, `UnitFloat`, `ByteVal`, `Port`, `SliceRange`, `SafeRelPath`) are verified statically by L0/L1 (Z3) so bounds and division checks are eliminated at compile time wherever proved.
- **Value Semantics with In-Place Reuse**: Mutating container operations take `inout self` (and `mutate self { ... }` when preserving record invariants). When a container is uniquely owned (`rc == 1`), Perceus mutates backing buffers in place; when aliased (`rc > 1`), COW preserves full value isolation.
- **Importable Domain Attributes**: All domain attributes are ordinary `pub attr` declarations exported from `std/` (`@mem.no_heap`, `@mem.arena`, `@mem.fip`, `@ffi.repr(C)`, `@verify.model_check`, `@lock.lattice`, `@evolve.schema`, `@gpu.kernel`, `@gpu.specialize`, `@sync.*`, `@web.*`, `@ddl.*`) — never hard-coded global keywords.

---

## Layered Module Map & Maturity Matrix (All 27 Namespaces)

| Layer | Namespace / Modules | Primary Types & APIs | Status | Backing Representation |
|---|---|---|---|---|
| **L0 · Core** | `std/core/{types,ops,iter,freestanding,view}.taut` | `NonNegative`, `Positive`, `NonZero`, `ByteVal`, `HexNibble`, `FiniteFloat`, `NonNegFloat`, `UnitFloat`, `SliceRange`; `Eq`/`Ord`/`PartialOrd`/`Zero`/`Hash`/`Display`/`Add`/`Sub`/`Mul`/`Div`/`Neg`/`Index`/`Drop`/`StateMachine` + structural container `==`/`.hash()`/`.display()`; zero-cost lazy `Iterator` adapters; `@mem.no_heap` freestanding ring buffer / bump arena / CRC / Q16.16; reactive `view` primitives | **Stable** | Refined scalars, monomorphized static dispatch, deterministic RAII |
| **L0 · Verification & ABI Attrs** | `std/verify/verify.taut`, `std/lock/lock.taut`, `std/evolve/evolve.taut`, `std/mem/mem.taut`, `std/ffi/ffi.taut` | Importable domain attributes & pure-Taut `@comptime.check` verifiers: `@verify.{model_check,lemma,checkfree,strict_match}`, `@lock.{lattice,acquires}` (`E0953` deadlock-freedom), `@evolve.{schema,field,migration,archive,retain,allow_loss,from,alias,requires_cap,supports_cap}`, `@mem.{no_heap,arena,fip}`, `@ffi.{repr,packed,align,export,link,c_src}` | **Stable** | Compile-time reflection + static contract enforcement |
| **L1 · Collections** | `std/collections/{map,set,deque,heap,ordered_map,ordered_set,bitvec,lru,store,cyclic_graph,bytes,algo}.taut` | SwissTable `Map[K Hash + Eq, V]`, `Set[T Hash + Eq]`, ring-buffer `Deque[T]`, `MinHeap`/`MaxHeap`, flat-arena B-Tree/AVL `OrderedMap`/`OrderedSet`, 64-bit word `BitVec`, `LruCache`, generational `Store[T]`/`Handle`, flat-POD `CyclicGraph`, bulk-COW `Bytes`/`BytesSlice` (`bytes_append`, `bytes_push_text`, `bytes_eq_range`), `pdqsort` `algo` | **Stable** | Compact 4B `List[Int32]` arenas & Perceus unique in-place reuse |
| **L1 · Numerics** | `std/math/{math,numerics,linalg,fft,decimal,sqrt}.taut` | Overloaded & variadic `abs`/`min`/`max`/`clamp`/`sqrt`/`floor`/`ceil`/`round`/`sum`/`mean`/`variance`, Array-API dtype promotion, Kahan reduction, dense `lu_solve`/`cholesky_solve`, Cooley-Tukey `fft_radix2`, fixed-point `Decimal`, verified `sqrt` | **Stable** | Pure Taut + hardware bit intrinsics + Z3 IEEE-754 contracts |
| **L1 · Random** | `std/random/rng.taut` | `Rng` (`from_seed`, `next_int`, `next_non_neg`, `next_bool`, `next_bounded`, `range_int`, `next_float01`, `shuffle[T]`, `choose[T]`) | **Stable** | Deterministic SplitMix64 (use `std/crypto` for CSPRNG) |
| **L1 · Text** | `std/text/{text,builder,unicode}.taut` | `Text` methods, O(n) `TextBuilder`, RFC 3629 UTF-8 codec, Unicode SpecialCasing full case folding (`utf8_case_fold`, `utf8_eq_ignore_case`, `utf8_to_upper`), UAX #29 extended grapheme clusters | **Stable** | UTF-8 byte buffer + strict RFC 3629 / UAX #29 tables |
| **L1 · Regex** | `std/regex/regex.taut` | Thompson NFA linear-time regex engine (`is_match`, `find`) | **Stable** | Pure Taut NFA (immune to ReDoS) |
| **L1 · SIMD** | `std/simd/simd.taut` | `Float32x4`, `Float64x4`, `Int32x4`, `Int64x4`, `UInt8x16` typed vector wrappers | **Stable** | Native LLVM SIMD vector registers & Wasm32 `-msimd128` |
| **L2 · OS & Time** | `std/os/{env,fs,io,net,path,process,args,http}.taut`, `std/time/time.taut` | `Path`, `SafeRelPath`, `CliArgs`, overloaded `io.print`/`println`/`eprintln`, Pythonic `fs.{read,write,open,exists,read_bytes,write_bytes}` + RAII `Drop` `File`, FS metadata/dir walk, direct `exec_args`, RAII `Drop` TCP/UDP/DNS/Unix sockets, HTTP client; `Duration`, `Instant`, `DateTime`, `TimeZone` (UTC/Fixed/Local/IANA + DST), `ZonedDateTime`, RFC 3339 | **Stable (Frozen)** | Pure lexical path/calendar/TZ + POSIX/Win32 syscalls + RAII `Drop` |
| **L2 · Encoding** | `std/encoding/{serde,wire,json,toml,csv,url,dotenv,base64,compress}.taut` | Format-agnostic compile-time reflection `serde` (`@derive(Serialize, Deserialize)` with `@rename`, `@skip`, `@skip_if_none`, `@tag`, generic `Page[T]`, and refinement checks), zero-AST streaming JSON (`to_json_string`, `from_json_string`, `escape_string`, `push_escaped`, plus legacy DOM `ToJson`/`FromJson`/`JsonSchema`), compact binary `wire`, TOML v1.0, RFC 4180 CSV, URL, `.env`, strict RFC 4648 Base64/Base64URL, pure-Taut Deflate/GZIP/Zlib | **Stable (Frozen)** | Pure Taut zero-FFI streaming codecs & parsers |
| **L2 · Logging & Testing** | `std/log/log.taut`, `std/testing/assert.taut` | `Logger` (leveled text & JSON using `json.escape_string` + RFC 3339 timestamps), structured assertions (`assert_eq`, `assert_ne`, `assert_approx_eq`, `assert_some_eq`, `assert_ok_eq`, `assert_list_eq`) | **Stable (Frozen)** | Pure Taut |
| **L2 · Crypto** | `std/crypto/crypto.taut` | SHA-256, SHA-1, HMAC-SHA256, PBKDF2, JWT HS256, constant-time compare, Base64 helpers | **Stable (Frozen)** | Pure Taut |
| **L2 · Concurrency & Async** | `std/sync/{sync,sched,topology}.taut`, `std/net/{reactor,async_net}.taut` | `AtomicInt`, `Mutex[T]`, `Channel[T]`, work-stealing scheduler, `@sync.*` verified distributed sync topology, `Future[T]`, `CancelToken`, multi-task OS Reactor `AsyncExecutor` (`kqueue`/`epoll`/`WSAPoll`) | **Stable (Frozen)** | Native OS threads + CFG stackless coroutines + OS Reactor |
| **L3 · Net, Web & DB** | `std/net/{http,http2,sse,tls,ws}.taut`, `std/web/{app,router,middleware,static}.taut`, `std/db/{ddl,pool,postgres,sqlite}.taut` | HTTP/1.1, HTTP/2 HPACK, SSE, WebSocket, RAII `Drop` TLS; Radix router with zero-AST streaming `ctx.json_body[T serde.Deserialize]` & `ctx.json[T serde.Serialize]`, `@web.*` compile-time OpenAPI 3.1 + route mounting; `@ddl.*` SQLite/Postgres `CREATE TABLE ... CHECK` derivation, RAII `Drop` SQLite/Postgres + `ConnPool` | **Beta** | Pure Taut protocol logic + thin socket/DB shims |
| **L3 · Interop** | `std/interop/{objc,python}.taut` | Native Objective-C runtime bridge (`objc_msgSend` helpers) and zero-copy Python C-API / PEP 3118 / DLPack interop | **Beta** | Thin C ABI bridges |
| **L4 · GPU, NN, AI & UI** | `std/gpu/{attr,runtime,tensor,common/hal,metal/*,cuda/*,vulkan/*,rocm/*,tpu/*,window/*}.taut`, `std/nn/{tensor,autograd,module,train,gpu*,dlpack,gguf,safetensors,interop}.taut`, `std/ai/{bpe,gguf,hal,kernels,llm,cli,server}.taut`, `std/ui/{vdom,tui,layout,scene,font_raster,gpui_app,openui}.taut` | Canonical cross-platform Metal+CUDA `std.gpu.common.hal` (with safe named-default `gpu_dispatch` / `ai_dispatch`), `@gpu.kernel`/`@gpu.specialize`/`@gpu.struct`, `gpu_shared_f32`/`f16`/`i32`/`u32`, `Matrix[R, C]`/`Tensor[R, C]` shape-proved `std.nn` autograd & training, 100% Pure-Taut quantized GGUF LLM & MoE inference (`std.ai.*`, `taut llm`), unified VDOM/TUI/GPUI/OpenUI | **Beta** | Single-source `@gpu.kernel` shaders (MSL/CUDA/WGSL/SPIR-V/HIP/StableHLO) + thin OS/GPU HAL (`std/gpu/{metal,cuda}/tile_*_generated.{h,cuh}` are `tile_ir` unit-test snapshot fixtures) |

---

## Independent First-Party Ecosystem Packages (`packages/`, ADR-0008)

Per [ADR-0008](../docs/adr/0008-stdlib-stability-and-ecosystem-architecture.md), Core `std/` (L0–L2) is frozen for long-term additive-only stability, while fast-evolving vertical ecosystems live as standalone `taut.toml` packages under root `[workspace]` (`packages/*`), ready to be extracted to independent public or private Git repositories with zero code changes:

| Package | Path | Domain & Formal Verification + Metaprogramming Value |
|---|---|---|
| `taut_ai` | `packages/taut-ai` | Verified dense AI kernels (`ai_dot`, `verified_matmul`, `ai_rmsnorm`, `ai_softmax`, `verified_layernorm`, `ai_gelu`, `verified_adamw_step`), `comptime` tiling, and zero-copy Python C-API (`TautTensor` PEP 3118 + `__dlpack__`) + Node/C++/Rust/Zig polyglot export |
| `taut_web` | `packages/taut-web` | Dependent-invariant `RateLimiter`, injection-safe parameterized `SafeSqlQuery`, `@derive(Serialize, Deserialize, JsonSchema)` zero-AST streaming DTOs, `@db.table` DDL derivation, and verified `StateMachine` order workflows |
| `taut_desktop` | `packages/taut-desktop` | Hybrid Native GUI + WebView (`WKWebView`/`WebView2`/`WebKitGTK` C ABI header) with fail-closed `@derive(Serialize, Deserialize, JsonSchema)` IPC dispatch, `@ffi.repr(C)` window layout, and deterministic `StateMachine` UI state |
| `taut_game` | `packages/taut-game` | 2D/3D engine core from scratch: GPU-aligned `@ffi.repr(C)` math (`Vec2f`/`Vec4f`/`Quatf`/`Mat4f`), `@mem.no_heap`-proved frame hot paths, Generational `Store` ECS World, fixed-timestep loop, AABB collision & verified `RenderPassSpec` |

---

## API & Style Conventions

1. **Naming**:
   - Constructors: `Type.new()`, `Type.with_capacity(n)`, `Type.with_seed(s)`, `Type.with_random_seed()`, `Type.from_list(xs)`, `Type.from_seed(seed)`.
   - Queries: `len(self) NonNegative`, `is_empty(self) Bool`, `contains` / `has`, `get(key) Option[V]`, `get_or(key, default) V` (zero-Option fast path when desired).
   - Mutations: `inout self` methods (`set`, `remove`, `push`, `pop`, `clear`); pure functional transforms return new values (`union_with`, `intersection`, `difference`, `to_list`).
   - Avoid Taut reserved keywords in method names (e.g., `union_with` instead of `union`, `get` instead of `test`).
2. **Error Handling**:
   - Expected absence -> `Option[T]` (`get`, `pop`, `peek`, `find`, `extension`, `first_set`), ergomically matched via `if let Some(v) = ...` / `while let Some(v) = ...`.
   - Parse / I/O / domain failures -> `Result[T, E]` propagated with `?` (`parse_int`, `parse_rfc3339`, `from_json_string`, `from_toml_string`, `from_wire_bytes`, `base64_decode`, `utf8_chars`, `Bytes.from_hex`, `SafeRelPath.parse`).
   - Programming bugs / contract violations -> static refinement types (`Positive`, `NonNegative`, `requires lo < hi`) verified at compile time.
3. **Performance Rules for Stdlib Containers**:
   - Keep hot loops allocation-free (reuse scratch buffers inside flat arenas; use O(1) `list_pop_shrink`, bulk `bytes_append` / `bytes_push_text`, and Perceus unique `inout` mutation).
   - Prefer 4-byte `List[Int32]` for index/metadata tables (`Map.buckets`, `Set.buckets`, `OrderedMap`, `Store`) and scalar/POD fields so LLVM AOT applies `__sret` return-value optimization, flat unboxed `List[PodRecord]`, and `{ i1, i64 }` unboxed `Option[Scalar]` ABI automatically.

---

## Completed Roadmap Milestones (2026-12)

- **Format-Agnostic Compile-Time Reflection Serde (`std/encoding/serde.taut`)**: Zero-AST streaming `@derive(Serialize, Deserialize)` across JSON (`std.encoding.json`), compact binary (`std.encoding.wire`), and TOML (`std.encoding.toml`) with generic record support (`Page[T]`), tagged enums, and automatic compile-time refinement validation.
- **Language-Coupled Zero-Cost Iterators (`std/core/iter.taut`)**: Implemented atop ADR-0004 generic associated types (`Iterator { type Item }`), providing lazy `take`/`skip`/`map`/`filter`/`zip`/`enumerate`/`fold`/`collect`/`any`/`all`/`find`/`nth` without intermediate `List` allocations, integrated across `List`, `Deque`, `Map`, `Set`, `OrderedMap`, and `OrderedSet`.
- **Structural Container Value Equality & Pattern Ergonomics**: Deep structural `==`/`!=`/`.hash()`/`.display()` for tuples, `Option[T]`, `List[T]`, `Result[T, E]`, and `Bytes`, plus `if let` / `while let` pattern desugaring and Perceus RC-retained `match` bindings across scrutinee mutation.
- **Unicode Extended Tables (`std/text/unicode.taut`)**: Full Unicode SpecialCasing case folding and UAX #29 extended grapheme cluster segmentation.
- **Freestanding / Embedded Profile (`std/core/freestanding.taut`)**: `@mem.no_heap` ring buffer, bump arena offset allocator, CRC-16/CRC-32, and Q16.16 fixed-point arithmetic statically verified by Taut's `E0701` checker.
- **General-Purpose Language & Cross-Platform GPU/AI Completeness (ADR-0007 / ADR-0008)**: General `for ... in` `Iterator` protocol, operator overloading, shared RC-cell mutable closure capture, full OS/FS/UDP/DNS/Unix/Windows `WSAPoll`/GZIP+Zlib/IANA `TimeZone`, CFG-level `async/await`, deterministic RAII `Drop` + `Weak[T]`, canonical Metal+CUDA `std.gpu.common.hal` with named-default `gpu_dispatch`/`ai_dispatch`, `@gpu.specialize`, `gpu_shared_i32`/`u32`, and 100% Pure-Taut LLM/MoE/Browser AI runtimes.
- **Zero-Import Ergonomics & Runtime Performance (Round 4)**: f-string precision & radix specs (`f"{v:.2f}"`, `f"0x{n:04x}"`), functional record update spread (`Record { ..base, field = val }`), refutable `let <pat> = <expr> else { <diverge> }` and lazy null-coalescing `opt ?? default`, zero-import built-in container methods (`List.{len,is_empty,push,pop,clear,extend}`, `Option/Result.{is_some,is_none,is_ok,is_err,unwrap_or}`), Perceus O(1) `list_clear` & single-grow bulk `list_extend`, Wasm32 ESM `Int32Array`/`Uint32Array` auto-marshaling, and O(N) `Bytes` + `http_message_ready` networking.
