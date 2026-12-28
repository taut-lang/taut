# Taut Compiler & Standard Library — Agent Engineering Rules (`AGENTS.md`)

This file is automatically loaded by AI coding agents working in this repository. Follow every rule below strictly when designing, implementing, or reviewing changes.

---

## 0. Sole Authoritative Decisions Baseline (`docs/DECISIONS.md`) — MANDATORY

- **[`docs/DECISIONS.md`](docs/DECISIONS.md)** is the **single, canonical, authoritative decisions file** for Taut's language surface, compiler architecture, memory/arithmetic semantics, formal verification stack, and completeness governance.
- **Mandatory Agent Protocol**:
  1. Read [`docs/DECISIONS.md`](docs/DECISIONS.md) before designing, modifying, or reviewing any language, compiler, verification, or stdlib change. Never deviate from or silently contradict any finalized decision (`D-01`–`D-17`).
  2. Keep [`docs/DECISIONS.md`](docs/DECISIONS.md) strictly normative: it MUST contain **ONLY finalized active decisions** (zero pros/cons comparisons, zero debate prose, zero superseded/old proposals; enforced by `H14:decisions-governance` in `scripts/audit_hygiene.py`).
  3. Record engineering discussions, trade-offs, and chronological rationale exclusively in [`docs/decision-log.md`](docs/decision-log.md).
- **Zero-Rust Pure-Taut Repository (`D-79`, `H23:zero-rust-pure-taut-repo`)**:
  - `taut-lang/taut` is a **100% Zero-Rust Pure-Taut repository**: `crates/`, `Cargo.toml`, `Cargo.lock`, `rust-toolchain*`, `.cargo/`, and all `*.rs` files are permanently removed and statically forbidden by `H23:zero-rust-pure-taut-repo` in `scripts/audit_hygiene.py`.
  - The frozen Rust Stage-0 bootstrap seed lives exclusively in the standalone read-only repository [`taut-lang/taut-stage0`](https://github.com/taut-lang/taut-stage0) (`v0.6.1-stage0-frozen`, 6-platform SHA-256-pinned Release fetched via `scripts/fetch_stage0.py` and `.github/actions/setup-stage0`).
  - ALL compiler, verifier, proof-receipt, spec-audit, comptime/metaprogramming, runtime, stdlib, and backend work MUST land exclusively in Pure Taut (`packages/taut-compiler/`, `packages/taut-kernel/`, `packages/taut-rt/`, `packages/taut-rt-core/`, `std/`, `taut-lean`, `kova`, `taut-kit`).

---

## 1. Pure-Taut Workspace Architecture & Module Layering

The repository is strictly layered in Pure Taut to preserve fast incremental rebuilds, sound formal boundaries, and zero circular dependencies:

| Layer | Pure-Taut Packages / Artifacts | Role & Allowed Dependencies |
|---|---|---|
| **External Bootstrap Seed (`tautc-stage0`, Read-Only)** | `taut-lang/taut-stage0` (`v0.6.1-stage0-frozen`) | Frozen 6-platform prebuilt Stage-0 seed (`scripts/fetch_stage0.py` + `.github/actions/setup-stage0`, packaged as `tautc-stage0` + backwards-compat `taut`), zero local Rust/Cargo builds. |
| **Frozen Tier-0/Tier-1 Core Stdlib** | `std/` (`api/taut0.6.txt` locked) | Backwards-compatible core stdlib (`taut api check` 2,258/2,258 symbols, `ADR-0008`). |
| **Pure-Taut Verified Runtime** | `packages/taut-rt-core/` (36 kernels), `packages/taut-rt/` (PAL + Core/Sync ABI + `zero_c/`) | Verified zero-heap microkernel (`@mem.no_heap`/`@verify.checkfree`), cross-OS PAL & Perceus/M:N scheduler, 0 checked-in `.ll` blobs (`H17`). |
| **Zero-Dep Proof Kernel** | `packages/taut-kernel/` | Independent Pure-Taut proof-receipt & certificate checker (`FarkasUnsat`, `EufUnsat`, `EqualSubst`, `ResolutionUnsat`, `SmtCertIntegrity`). |
| **Pure-Taut Self-Hosting Compiler (`tautc`)** | `packages/taut-compiler/{syntax,comptime,loader,verify,mir,driver,playground}/` | Full Pure-Taut frontend, comptime evaluator, verifier, MIR + Perceus CoW + KBC emitter, CLI driver, genuine 81-mod `S2 -> S3` DDC fixed point, and Wasm32 playground (`scripts/build_wasm_playground.sh`). |
| **Tier-2 Domain & Tool Packages** | `packages/taut-{pkg,wasm,polyglot,evolve,gpu,nn,ai,web,db,ui,desktop,game,objc,python,bindgen}/` | High-velocity domain frameworks & CLI tools invoked on demand (`D-75`). |

### Hard Architectural Rules
1. **Strict Zero-Rust & Zero-Checked-in-Artifacts (`H12`, `H17`, `H23`)**: never add `crates/`, `Cargo.toml`, `Cargo.lock`, `*.rs`, compiled `.wasm` binaries, or checked-in `.ll` IR blobs to Git. Playground, AI Demo Wasm, and Pure-Taut runtime IR are built fresh from source by CI/scripts.
2. **Modular Pure-Taut Compiler (`H15`, `H22`)**: every non-test file under `packages/taut-compiler/**/*.taut` MUST stay `<= 1,450 LOC`, and soundness-critical `verify/` and `mir/` dispatchers MUST keep `0` closed-enum `_ =>` wildcards.
3. **Cross-platform parity (macOS / Linux / Windows MSVC / Wasm32)**: native AOT/Kova codegen and cache paths MUST preserve macOS, Linux, Windows MSVC, and Wasm32 parity without GCC-only assumptions, and Wasm32 builds MUST preserve exported entry points across dead-fn pruning.
4. **External Stage-0 Seed Isolation**: never mutate or fork `taut-stage0` for new features; all compiler, verifier, and runtime evolution happens in `packages/` and sibling Pure-Taut repos (`kova`, `taut-lean`, `taut-kit`).

---

## 2. Compiler Soundness, Identity & HIR Invariants

1. **No raw `span.start` keys for proofs or optimizations**:
   - Every safety proof (bounds-check elimination, overflow-free arithmetic, non-zero division, infallible casts) MUST use typed `NodeId` / `ProofKey` identity (never raw `span.start`), and `NodeId(0)` (`DUMMY`) MUST ALWAYS fail closed.
   - Generic instantiation-dependent proofs MUST be isolated by canonical monomorphized function identity, and any change to serialized `VerifiedHir` or proof cache format MUST bump its cache schema version.
2. **Typed HIR (`VerifiedHir`) is the single source of semantic truth**:
   - Semantic resolution (impl/method dispatch, generic calls, index ops, integer width/signedness/wrapping mode, MVS CoW write guards, and ghost erasure plans) is owned by `packages/taut-compiler/verify/` and carried directly into `packages/taut-compiler/mir/` and LSP.
   - **Never add duplicate type inference or silent width/signedness flattening** in `packages/taut-compiler/mir/` or backend emitters; fail closed with `Err` on any unsupported width/mode/CFG construct.
3. **Formal Verification, Proof Kernel & 0-Byte Ghost Erasure Rules**:
   - **Fail-Closed & Zero-Dep Proof Kernel (`H16`)**: `packages/taut-kernel/` (`FarkasUnsat`, `EufUnsat`, `EqualSubst`, `ResolutionUnsat`) MUST stay zero-external-dependency and deterministically re-checkable offline without Z3.
   - **Interprocedural Summaries & Cache Soundness**: Bottom-up pure fn summary inference MUST skip `@verify.opaque` functions; automatic precise `Reads`/`Writes` frame summaries MUST invalidate caller caches on callee body mutations.
   - **Scoped Proofs & `@verify.opaque`**: `reveal(fn_name)` inside `assert P by { ... }` MUST stay strictly scoped to the `by` block in both L0 and SMT/Lean export. Unrevealed `@verify.opaque` bodies must never leak.
   - **Layer-2 Ghost Primitives (Strict 0-Byte Runtime Erasure)**: `GhostSeq[T]`, `GhostMap[K, V]`, `GhostSet[T]`, `GhostMultiset[T]`, `@linear pub ghost record` types (`E0821`), `assert P by { ... }`, `reveal(...)`, and unbounded typed quantifiers MUST satisfy ghost non-interference (`E0703`) and erase completely to zero bytes and zero symbols at runtime.
   - **Well-Founded Induction, Model Checking & 3-Solver Proof Replay**: Structurally decreasing pure recursion attempts automatic base+step induction; `@verify.model_check` fails closed (`Unknown`) on hitting `max_depth`/`max_states`; `tautc check --export-lean4 <dir>` and `tautc verify-proofs <dir> --solver kernel|taut-lean|lean4` audit SHA-256-sealed proof bundles fail-closed (rejecting `sorry`/`admit`/`axiom`/`unsafe`/`implemented_by`/`native_decide`, vacuous manifests, or tampered hashes).
   - **Lean 4 Workspace / LSP Hygiene**: Every repository with `proofs/lean4/*Metatheory.lean` or `CoreTautSoundness.lean` (or any file importing `TautSpecDefs`) MUST maintain `proofs/lean4/lean-toolchain` (pinned to `leanprover/lean4:v4.36.0`), `proofs/lean4/lakefile.toml`, and `proofs/lean4/TautSpecDefs.lean` (when imported), ignore `proofs/lean4/.lake/` in `.gitignore`, and verify `cd proofs/lean4 && lake build && lake setup-file <Main.lean>` exits `0` so Lean 4 IDE LSP resolves imports with zero errors.
   - **Layer-3 Complete Formal Stack (Strictly Isolated behind `import std.proof`)**:
     - Contextual `proof fn`, `proof { ... }`, and `by { ... }` tactic blocks add **zero new lexer keywords**, strictly require `import std.proof` (`E0750` if omitted; `E0751` on incomplete/failed tactic scripts), and erase to **0 bytes / 0 symbols** at runtime.
     - Core separation-logic and proof theorems live in `std/proof/*`.
4. **Explicit MIR & MVS CoW Invariants (`mir_verify.taut`)**:
   - `mir_verify.taut` enforces full cross-block CFG dominator SSA validation, jump/branch/switch target and edge-arg arity/type matching, explicit integer width/signedness/wrapping op payloads, and mandatory MVS copy-on-write uniqueness guards before in-place mutations (`perceus_rc.taut`).
   - `TermSwitch` emission and KBC buffer serialization (`kbc_buf.taut`) MUST fail closed with `Err` on any unsupported switch shape or bounds overflow.
   - Bootstrap verification strictly distinguishes `SameDriverDoubleBuild` from genuine `TrueS2ToS3Bootstrap` (`S2` actually compiling `S3`) inside isolated per-run temp directories.

---

## 2.5. FTDD (Formal + Test Driven Development) & Ergonomic Exhaustiveness Standard

> **Mandatory Reading**: Read and follow [`docs/ftdd-and-formal-engineering.md`](docs/ftdd-and-formal-engineering.md) for all compiler, verifier, runtime, stdlib, and ecosystem work.

1. **FTDD 4-Step Loop (replaces plain TDD)**:
   - **Step 1 (Red Formal)**: Encode every defect or new invariant FIRST as a failing formal artifact (Lean 4 theorem/counterexample, Z3/L0 refutation, Taut `requires`/`ensures`/`where` contract, `@comptime.check`, `--audit-specs`, or `H22` exhaustiveness check).
   - **Step 2 (Green Formal)**: Fix the design/implementation until the formal obligation passes (`0 sorry`, standard axioms only, fail-closed).
   - **Step 3 (Executable Regression)**: Lock runtime behavior with unit/differential parity tests (`live=0`).
   - **Step 4 (Formal Reflection)**: Record the 3-question root-cause analysis (why prior formal layers missed it, what invariant kills the whole bug class, what roadmap gap to promote) in `docs/decision-log.md` / `docs/roadmap-tracker.md`.
2. **Ergonomic 3-Tier Compiler Exhaustiveness (`H22:compiler-enum-exhaustiveness`)**:
   - Put total exhaustive classification methods (0 `_ =>`) directly on closed compiler enums (`impl ExprKind`, `impl StmtKind`, `impl TyKind`, `impl BinOpKind`, `impl MirOpKind`) and use `x.match(A | B)` (`S011`) for short membership checks.
   - Keep soundness-critical dispatchers (`verify/{effects,frame,fn_summary*,types,l0_eval_*,l0_linear}.taut`, `mir/{mir_ir,mir_verify,perceus_rc,kbc_emit,lower*}.taut`) strictly **0 `_ =>`** (no `@allow` escape hatches); other `verify/`/`mir/` closed-enum wildcards require explicit `// @allow(wildcard_match: <reason>)`. Ordinary user code keeps `_ =>` freely.
3. **Unified Invalidation, Modularity (`<= 1,450 LOC`), & Codex CLI Formal Review**:
   - Route all `L0Env` variable/path invalidations through canonical `L0Env.invalidate_var` / `clear_facts_for_key` (zero partial per-table desync).
   - Keep all production `packages/taut-compiler/verify/*.taut` modules `<= 1,450 LOC`.
   - Every compiler/verifier/formal PR MUST pass an independent Codex CLI incremental formal review (`git diff origin/main`) and unified 5-dimension (`D-84`) checks where performance/footprint are touched before merge.

---

## 3. Standard Library & Language API Style Norm (OOP vs Procedural)

> **Canonical Style Guide & Agent Review Gate**: Read [`docs/style-guide.md`](docs/style-guide.md) for the complete normative Taut language & ecosystem style standard (`D-01`–`D-80`, `S001`–`S048`, FFI/pointer safety hierarchy, nominal typing, `@ffi.repr` enums, `@linear` typestates, `D-80` generic refinements, and the mandatory 8-item incremental Agent Style Review Gate in [`docs/style-guide.md` §9](docs/style-guide.md#9-incremental-pr-review-gate--mandatory-agent-style-audit-protocol)).

Follow one crisp rule across `std/`, `packages/`, `apps/`, and `examples/` so users never face dual procedural + OOP APIs for the same capability:

### Canonical Style Rule
- **Type-owned & stateful APIs → OOP (`impl Type`)**:
  - Constructors MUST be associated static methods on the type: `Type.new(...)`, `Type.with_capacity(...)`, `Type.zeroed(...)`, `Type.from_*`, `Type.parse(...)`, `Type.object()`, `Type.array()`.
  - Operations on an instance MUST be methods: `val.len()`, `val.get(k)`, `val.set(k, v)`, `val.push(x)`, `val.stringify()`, `conn.close()`.
  - **NEVER** add 1:1 procedural mirrors for types that have an `impl` block (e.g. no `json_obj_new`/`json_get`/`json_stringify`, no `store_new`, `conn_pool_new`, `bytes_zeroed`, `task_scope_new`, `web_app_new`, `radix_router_new`). Enforced statically by `H13:stdlib-oop-api` in `scripts/audit_hygiene.py`.
  - Pure-Taut `@derive_impl` comptime macros MUST emit canonical OOP method calls (e.g. `JsonValue.object()`, `.set(...)`, `.get(...)`), not procedural helpers.
- **Stateless pure algorithms & cross-type generic entry points → Procedural**:
  - Pure mathematical, cryptographic, sorting, and encoding combinators stay free functions in their module namespace: `math.*`, `algo.*`, `crypto.*`, `base64.*`, `print`/`println`, and generic serialization entry points (`json.encode[T]`, `json.decode[T]`, `json.to_json_string[T]`, `json.from_json_string[T]`).
- **StdIntrinsic firewall (`H10`)**:
  - Low-level procedural intrinsics (`bytes_*`, `simd_*`, `sys_*`, `net_*`, `atomic_*`, `chan_*`, `mutex_*`, `buf_*`, `reactor_*`, `thread_*`, `raw_*`, `ptr_*`) are internal building blocks for `std/` ONLY. Outside `std/`, always use the safe OOP types and `std.*` APIs.
- **RAII resource handles**:
  - OS/network/DB handles MUST implement `ops.Drop` (idempotent via `AtomicInt`) plus `is_open()` and explicit `.close()`.

### Explicit Module Layering (Do Not Duplicate Across Directories)
- **GGUF**: `packages/taut-nn/gguf.taut` is the canonical zero-copy binary cursor, header writer, and `GGUF_MAGIC_LE` single source of truth; `packages/taut-ai/gguf/gguf.taut` builds full LLM metadata + tokenizer parsing strictly on top of `taut_nn`.
- **HTTP**: `std/net/http/stream.taut` provides the minimal native streaming HTTP handle (`HttpStream`) over host transport alongside `std/net/http/http.taut` (pure-Taut full HTTP/1.1 client/server protocol stack).
- **GPU HAL**: `packages/taut-gpu/common/hal.taut` is the zero-AI cross-platform GPU compute HAL (`gpu_dispatch`); `packages/taut-ai/hal/hal.taut` adds AI LLM pipeline wrappers on top (`ai_dispatch`). Never call raw 30-arg `tn_gpu_dispatch` directly (`H2`).
- **Stability boundary (ADR-0008 & D-69)**: keep `std/` strictly Tier-0/Tier-1 frozen core (governed by `D-70` `api/taut*.txt`); evolve high-velocity Tier-2 domain frameworks inside `packages/*` (`taut-ai`, `taut-nn`, `taut-gpu`, `taut-ui`, `taut-web`, `taut-db`, `taut-evolve`, `taut-objc`, `taut-desktop`, `taut-game`, `taut-python`, `taut-bindgen`).

### Strong Nominal Typing (`type` vs `alias`), `@ffi.repr` Enums, `@linear` Record Typestates & `comptime` Layout Standard
All new systems, runtime, compiler, FFI, and domain code in `std/`, `packages/`, `apps/`, and downstream ecosystem repositories MUST follow these zero-cost safety standards (`D-54`–`D-67`):
1. **NEVER model distinct IDs, FDs, pointers, byte/word offsets, registers, ports, or trust states as bare `Int`** when a zero-cost nominal `type` (`D-54`) prevents cross-domain confusion (`0` bytes runtime overhead — Pass 4.4 erases nominal `type` completely to its underlying machine scalar; use contextual `alias` only for transparent type/refinement aliases):
   - Always pair nominal `type` with `where` range/alignment invariants whenever valid values are bounded (e.g., `pub type Fd = Int where self >= 0`, `pub type Port = Int where self >= 0 && self <= 65535`, `pub type WordCount = Int where self >= 0`, `pub type ArenaOff = Int where self >= 0`, `pub type PalFileSlot = Int where self >= 1 && self < 1024`), using auto-synthesized `T.try_from(v)` (`D-64`) at untrusted input boundaries.
   - Derive only the minimal algebraic traits needed (`@derive(Eq, Ord, Hash, Display)` for IDs/handles; add `Add`/`Sub` ONLY for true affine offsets/counts, never opaque pointers or FDs!).
   - Keep `std/` additions strictly backwards-compatible per `ADR-0008` (use nominal `type` internally and via additive typed accessors/constructors without breaking existing public field/function signatures).
   - At raw `@ffi.export` / `extern "C"` boundaries, wrap incoming raw `Int` handles/addresses immediately into nominal `type`s (`ObjPtr.from(ptr)`, `SocketFd.from(fd)`) and unwrap only at the exit edge (`.raw()`).
2. **Use `@ffi.repr(UInt8|Int32|...)` unit enums (`D-60`)** for C-ABI tags, wire opcodes, syscalls, and error codes instead of raw integer constants, using `.tag()` / `Enum.from_tag(raw)` for exhaustively checked conversions.
3. **Use `@linear pub record` typestates (`D-62`, `E0821`) & package-private fields (`D-63`, `E0235`)** for must-consume resources, capability tokens, and irreversible protocol/transaction state transitions (marking only genuine DTO fields `pub`, keeping internal handles/tokens package-private).
4. **Use `T.type.size` / `T.type.align` / `T.type.name` / `T.type.offset_of(field)` (`D-76`) and `.rodata` `c"..."`/`b"..."` literals (`D-55`)** for FFI/kernel/runtime struct layouts and static C strings instead of hand-computed magic byte offsets, heap-allocated temporary `Text` buffers, or deprecated procedural `size_of`/`align_of`/`offset_of`/`type_name` (`W0455`).

### Ecosystem Style Governance (`S001`–`S048`, `D-77`, `D-80`)
All `.taut` source code across `taut` and downstream ecosystem repositories MUST conform to [`docs/style-guide.md`](docs/style-guide.md) and the canonical `S001`–`S048` idiomatic style rules enforced incrementally (`--changed-since origin/main`) by Pure-Taut [`taut-kit/tools/lint_style`](../taut-kit/tools/lint_style/main.taut):
- **Hard-Retired Legacy Syntax (`E0452`–`E0454`, `E0456`–`E0458`)**: `@distinct` (`E0452` -> use `type Name = Base` or `alias Name = Base`), prefix `await expr` (`E0453` -> use `expr.await`), infix `x as T` / `x as? T` (`E0454` -> use `x.as(T)` / `x.as!(T)` / `x.as?(T)` / `x.wrapping_as(T)`), and retired `@verify.{pin,strict_match,induct}` (`E0456`–`E0458`).
- **Transitional Deprecation (`W0455`)**: procedural `size_of`/`align_of`/`offset_of`/`type_name` -> migrate to `T.type.{size, align, name, offset_of(field)}` (suppressible via `@allow(legacy_type_info)`).
- **Unified Style Rules (`lint_style [--fix] [--changed-since origin/main]`)**: `S001` (suffixed numeric literals over `<lit>.as(T)`), `S003` (`.wrapping_as(T)` over single-expr `wrapping { x.as(T) }`), `S004` (no legacy syntax/procedural type info), `S010` (`??` coalesce), `S011` (`x.match(A | B | C)`), `S012` (`?` try-propagate), `S020` (no OOP procedural mirrors, Error), `S040` (compiler-delegated `W0451`), `S041` (no retired `--strict-overflow`, `mutate x { ... }`, or `@verify.induct`, Error), and `S042`–`S048` (typed FFI pointers/`CStr`/`CVoid`, `USize`/`ISize`, no `0`/`-1` sentinels, no new pre-OOP procedural records `S046`, `@ffi.repr` unit enums, and `D-80` parameterized `NonNegative[T]`/`Finite[T]`).

---

## 4. Mandatory Verification Before Opening / Merging a PR

Run these checks locally before pushing:

```bash
# 1. Static hygiene gate (H1–H23: codecs, GPU HAL, O(N^2), StdIntrinsic firewall, .wasm/.ll, stdlib OOP API, decisions, modularity, TCB, hot-paths, ghost attrs, H22 compiler enum exhaustiveness, H23 zero-Rust Pure-Taut repo invariant)
python3 scripts/audit_hygiene.py

# 2. Fetch SHA-256-verified frozen Stage-0 seed (if not already present) & check frozen stdlib API
python3 scripts/fetch_stage0.py --dest target/release
./target/release/taut api check

# 3. Incremental formatting & style lint gate on touched `.taut` files (zero new S001–S048 violations)
./target/release/taut fmt --check <changed_taut_paths>
lint_style --changed-since origin/main --strict --deny-warnings

# 4. Keep site indexes in sync
python3 scripts/sync_site.py --check   # or run without --check to update

# 5. Run targeted Pure-Taut compiler, proof-kernel, runtime, and stdlib/package tests (`live=0`)
./target/release/taut test --backend kova packages/taut-compiler/syntax/syntax_test.taut
./target/release/taut test --backend kova packages/taut-compiler/comptime/comptime_test.taut
./target/release/taut test --backend kova packages/taut-compiler/verify/verify_test.taut
./target/release/taut test --backend kova packages/taut-compiler/mir/mir_test.taut
./target/release/taut test --backend kova packages/taut-compiler/driver/driver_test.taut
./target/release/taut test --backend kova packages/taut-kernel/kernel_test.taut
```

**Mandatory FTDD & Agent Style Review Gates ([`docs/ftdd-and-formal-engineering.md`](docs/ftdd-and-formal-engineering.md) & [`docs/style-guide.md` §9](docs/style-guide.md#9-incremental-pr-review-gate--mandatory-agent-style-audit-protocol))**: Before pushing or merging any PR that adds or modifies `.taut` code, verify FTDD Red-Formal -> Green-Formal -> Regression evidence (including negative controls & Lean 4 / `taut-kernel` axiom hygiene where applicable) AND run the **8-item Pass/Fail Agent Style Review Checklist** on `git diff origin/main -- '*.taut'` (typed FFI pointers/`CStr`/`CVoid`, no `0`/`-1` sentinels, nominal `type` + `@ffi.repr` enums, strict OOP/RAII/`@linear` with zero `S020`/`S046`, `USize`/`ISize` + `D-80` refinements + `c"..."` + `T.type.*`, idiomatic expressions with zero deprecated syntax, formal-first contracts, and module layering / `H10` firewall / clean tree). Any `FAIL` blocks push/merge until fixed.

When benchmarking execution/dev-loop latency, build and run Pure-Taut `tools/bench_dev_loop/main.taut` (`taut build --backend kova --opt O2 tools/bench_dev_loop/main.taut -o target/release/bench_dev_loop && ./target/release/bench_dev_loop`) with the fetched Stage-0 (`tautc-stage0`) or standalone `tautc` binary.
