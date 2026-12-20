# Taut Ecosystem — Canonical Decision Closure & Execution Tracker

> **Purpose**: Single living source of truth tracking every finalized architectural decision (`D-76`–`D-84`), pre-freeze approved language/runtime upgrades, FTDD / formal anti-escape protocols, metaprogramming & Pure-Taut backlogs, and active cross-repo competitive + formal milestones so no previously agreed decision is ever dropped between rounds.
>
> **Last Audited**: `2026-12-20` against merged `main` heads (`taut@455bed59` + Wave T2 PR, `kova@fd1e56c`, `carve@74beec7` / `#27` `5236c9b`, `pivot@4790c6a`, `keel@64b60a9`, `taut-lean@071a7d0`, `taut-kit@29badda`, `gantry@3f9f4d9`, `wasmvm@c95af29`, `p9ir@7feb145`, `goplus/llgo2@a8a8c46`).
>
> **Engineering & Formal Governance**: All repositories follow **FTDD — Formal + Test Driven Development** ([`docs/ftdd-and-formal-engineering.md`](ftdd-and-formal-engineering.md)) with the 3-Question Root-Cause Reflection Protocol, **Codex CLI incremental formal review** per PR/wave, **full formal soundness review** per milestone, and **Total `crates/` Hard Lock** (`D-79` / `H23:crates-hard-lock`).

---

## 1. Decision & Earlier-Agreed Feature Closure Matrix

Every finalized decision MUST sit in one of three explicit states: `LANDED` (with PR/commit), `IN_PROGRESS` (active branch/track), or `QUEUED_NEXT` (with concrete next-round owner and acceptance gate).

| ID / Topic | Decision Ref | Status | Verified Evidence / Concrete Next Gate |
| :--- | :--- | :--- | :--- |
| Chained postfix ergonomics (`.await`, `.as`/`.as?`/`.as!`/`.wrapping_as`, `.match`, `T.type.*`) & legacy syntax retirement (`E0452`–`E0458`) | `D-76`, `D-77` | **LANDED** | `taut@main` (`std/prelude/prelude.taut`, `crates/taut-syntax/src/prelude.rs`); 0 retired `@verify.{pin,strict_match,induct}` across ecosystem. |
| Canonical `std.prelude` single source of truth + `@derive` consolidation | `D-76`, `D-80` | **LANDED** | `std/prelude/prelude.taut` + `crates/taut-syntax/src/prelude.rs` + LSP jump-to-definition (`crates/taut-cli/src/lsp/nav.rs`). |
| Bootstrap syntax freeze (`D-78`) & Total `crates/` Hard Lock (`D-79` / `H23`) | `D-78`, `D-79` | **LANDED (LOCKED)** | `stage0-v0.6.1-frozen`; upgraded to **Total `crates/` Hard Lock** (`H23:crates-hard-lock` in `scripts/audit_hygiene.py`, `AGENTS.md` §0): ZERO Rust edits under `crates/` in agent PRs; ALL compiler/verifier/receipt/comptime/backend work lands exclusively in Pure Taut (`packages/taut-compiler/`, `packages/taut-kernel/`, `std/`, `kova`, `taut-lean`, `taut-kit`). |
| Formal law-carrying typeclasses (`PartialEq`/`Eq`, `PartialOrd`/`Ord`, `Numeric`/`Integer`/`UnsignedInt`/`Floating`/`Bitwise`/`Pod`), `ISize`/`USize` 32/64-bit completeness & unified `NonNegative[T]`/`Finite[T]` | `D-80` | **LANDED** | `taut#405`, `#418`, `#419`, `#420`, `#421` (`4ddbd3cc`); 32-bit Wasm32/MCU32 lowering & `shift32` Lean 4 proofs verified; 10/10 repos synced. |
| Ecosystem strong-typing style governance (`S001`–`S048`), 6/6 P0 FFI pointer cleanups & 10/10 incremental `lint_style` PR CI gates | `D-77`, `D-83` | **LANDED** | `10/10` repos pinned to `taut-kit@29badda` (`taut-kit#22`) with strict incremental `lint_style` CI gates; 8-item Agent Style Review Checklist in [`docs/style-guide.md`](style-guide.md). **Queued**: `S049` (scoped closed-compiler-enum exhaustiveness in `taut-kit/tools/lint_style` for `kova`/`carve`/`gantry`). |
| Declarative multi-arch C-ABI lowering layer inside Kova & Carve convergence | `D-83` | **LANDED** | `kova#54` (`a243b55`) + `carve#28` (`74beec7`, `-1,185` deletions, 125 metatheory + 540 obligations Lean 4, `117/117` pins, `9/9` ABI oracle). |
| `D-82` Slice 1: Sealed `@verify.law` trait laws & zero-whitelist generic caller reuse | `D-82` | **LANDED (v1)** | `taut#417`, `#420` (`9b8d3b79`). **Queued v2**: `Ord`/`Eq` consistency & `Bounded` order law in Pure Taut. |
| `D-82` Slice 2: Mathematical container `View` (`List.push` + branch-merge + Lean 4.36.0 replay) | `D-82` | **LANDED (v1)** | `taut#414`, `#420` (`9b8d3b79`). **Queued v2**: `List.set`/`pop`/`slice` & `Map` (`Option` missing-key semantics) in Pure Taut. |
| `D-82` Slice 3a: `@mem.no_heap` / `@verify.checkfree` callback & local fn-alias fail-closed tracking | `D-82` | **LANDED** | `taut#421` (`4ddbd3cc`, 20/20 Codex negative controls PASS). |
| `D-82` Slice 3b: Full `[effect E]` polymorphic propagation on higher-order combinators (`map`/`filter`/`fold`) + `is_nounwind` hoisting gate | `D-82` | **LANDED** | `taut#425` (`455bed59`, `packages/taut-compiler/verify/effects.taut` + `MirFunc.is_nounwind`). **Next**: land `#426` Pure-Taut effect-soundness items (Section 4) in `packages/taut-compiler/verify/effects.taut`. |
| `D-82` Slice 4: Unified Pure-Taut `Reads/Writes` Field-Level Frame Inference -> `VerifiedHir` -> Lean 4 export / Cross-Pkg / Kova IPA | `D-82` | **LANDED** | `taut#425` (`455bed59`) + Wave T2 split (`frame_types.taut`, `frame.taut`, `lean_export.taut`, `<= 1,450 LOC`). **Next**: wire `MirFunc` frame + `is_nounwind` flags into Kova IPA consumer. |
| `D-82` Slice 4b (P0-2): Private-helper automatic `Preconditions` + `Transition` (state-transition relation) summary synthesis in Pure-Taut | `D-82` | **LANDED** | Wave T2 (`packages/taut-compiler/verify/fn_summary_types.taut` + `fn_summary.taut` wired into `l0_checker.taut` / `l0_eval_stmt.taut` / `l0_eval_expr.taut`): proves canonical `stock.taut` (`take` called by `reserve`) **2/2 with 0 added contracts on `take`** (default + `--strict-overflow`, refined `NonNegative[Int]`/`where`, multi-hop helpers) and rejects all 7 negative controls fail-closed (wrong sign `E0414`, accidental `s.sku = 0` `E0414`, missing caller `requires` `E0411`/`E0412`, recursive/`@verify.opaque`/`pub` non-unfolding). |
| `D-82` Slice 4c (P0-3): Compositional Lean 4 call-correspondence lemma emission | `D-82` | **LANDED** | Wave T2 (`packages/taut-compiler/verify/lean_compositional.taut` + `emit-lean-compositional` CLI): exports `take_exec`/`take_spec` + compositional `reserve_ensures_1`/`reserve_ensures_2`/`reserve_contract` proved via `have h_call := take_spec ...`, verified live by **official Lean 4.36.0 with 0 `sorry`, 0 warnings, and 0 axioms (`does not depend on any axioms`)**. |
| `D-82` Slice 5: End-to-end MVS ↔ Perceus RC / CoW / In-Place Reuse Refinement Proof + Branded Resource Identity | `D-82` | **LANDED (v1 + Keel `RingEpoch`)** | `taut#425` (`455bed59`: `proofs/lean4/MvsCowRefinement.lean` 8 Lean 4.36.0 theorems 0 `sorry`/0 axioms + `mir/perceus_rc.taut` `RcVerifier`) + `keel#27` (`64b60a9`: branded `@linear` `RingEpoch` ABA-freedom). **Queued v2**: Kova RC-lowering correspondence proof. |
| FTDD Standard (`docs/ftdd-and-formal-engineering.md`), Ergonomic 3-Tier Exhaustiveness (`H22`), Unified `L0Env.invalidate_var` & `verify/*.taut <= 1,450 LOC` | `D-79`, `D-82` | **LANDED** | Wave T2 (`docs/ftdd-and-formal-engineering.md`, `AGENTS.md` §0/§2.5/§4, `H22`+`H23` in `scripts/audit_hygiene.py`, unified `L0Env.invalidate_var`/`clear_facts_for_key`, 0 closed-enum `_ =>` across `packages/taut-compiler/`, max `verify/*.taut` = `1,371 LOC <= 1,450`, Gate C1 expanded 43 -> **53 modules** bit-exact DDC `S2A == S2B` & `Stage-1 == Stage-2`). |
| `D-81` Provable Optimality (`L <= OPT <= U <= C_0`), raw `L` retention, `L > U` fail-closed rejection, witness binding & machine-code leaf proof | `D-81` | **LANDED (Kova + Keel + WasmVM)** | `kova#62` (`fd1e56c`: Mach-O & ELF64 `EM_AARCH64` leaf proof + calling-convention witness `L=U=3`, 2,337+ Lean 4 theorems), `keel#27` (`64b60a9`: 781/781 Lean 4 + dual-arch RV64/AArch64 ELF64 Z3 leaf proof), `wasmvm#14` (`c95af29`: 94 Lean 4 interp-vs-JIT equiv theorems). **Next**: `coro_kit -> Gantry` cross-package proof reuse. |
| `D-81` Proof Coverage Receipts & `--audit-specs --probe-degenerate` | `D-81` | **IN_PROGRESS (Pure-Taut T1)** | `taut#399`–`#401` baseline; Pure-Taut `packages/taut-kernel/receipt.taut` non-vacuous `NoObligations` + split endpoints owned by Wave T1 / post-`#426` Pure-Taut track. |
| `D-84` Unified 5-Dimension Benchmark Dashboard + `taut-lean` first-class showcase on `taut/site/` | `D-81`, `D-84` | **LANDED** | Wave T2: dedicated `site/taut-lean/index.html` (`taut-lean@071a7d0` 11/11 `--strict` 0-axiom parity vs Lean 4.36.0, 3.39 MB vs 3.0 GB, 1.88×–16.2× faster cold, 5.2×–54.8× less RSS) + 8-project verified 5-dim ecosystem scoreboard in `site/index.html` & `site/references/index.html`, verified by `scripts/sync_site.py --check`. |
| `D-84` `Wrapping[T]` wrapper type in `std/core` (alongside landed `wrapping { ... }`, `wrapping_*`, `.wrapping_as(T)`) | `D-84` | **QUEUED_NEXT** | Owner: **Taut stdlib/Pure-Taut wave**. Gate: `Wrapping[T Integer]` with `Add`/`Sub`/`Mul`/`Eq`/`Ord` + formal modular arithmetic laws + `taut api check` update. |
| `D-84` Keyword-only `*` parameter separator & strict all-named positional call mode | `D-84` | **QUEUED_NEXT (Post-C1/C2)** | Deferred by `D-78` syntax freeze; lands in Pure-Taut parser/checker (`packages/taut-compiler/`) after Gate C1/C2 cutover. |
| `D-84` 4-item `dyn Trait` representation upgrade (SBO inline storage, thin/fat layout, devirtualization, non-escaping zero-RC) | `D-84` | **QUEUED_NEXT** | Owner: **Pure-Taut MIR + Kova lowering wave**. Gate: 0-heap non-escaping `dyn Trait` dispatch + 5-dim bench proving C++-parity cost. |
| `D-84` 5-tier allocation hierarchy (formal escape-driven stack/inline promotion & slab/pool allocators) | `D-84` | **PARTIAL** | Tiers 1–3 (`[T; N]`, `Span[T]`, `ScratchArena` B+C) landed (`D-51`). **Next**: formal escape-to-stack/inline promotion + slab/pool in Pure-Taut runtime/MIR. |
| `D-84` Formalized closure capability tiers (zero-heap non-escaping, `inout` capture, single-shot HOF proofs) | `D-84` | **PARTIAL** | Single-shot HOF slots & `@mem.no_heap` alias checks landed. **Next**: zero-heap non-escaping closure proof & `inout` capture lowering in Pure-Taut + Kova. |
| `D-84` Inline conditional expression ergonomics (`select` / concise expression-level `if`) | `D-84` | **QUEUED_NEXT** | Owner: **Taut stdlib (`std/prelude`) / Post-C1**. Zero-keyword library combinator (`Bool.then` / `select`) can land without touching `D-78` grammar. |

---

## 2. Ecosystem Verified Milestone Board (Merged `main` Heads)

| # | Repo & Merged SHA | Verified Milestone Landed | Next-Wave Direction |
| :---: | :--- | :--- | :--- |
| **1** | **`taut`** (`455bed59` + Wave T2) | Gate C1 **53-module** Pure-Taut DDC fixed point (`S2A == S2B` bit-exact `.kbc`/`.o` & `Stage-1 == Stage-2` `.kbc`, `live=0`), `D-82` Slices 3b/4/4b/4c/5 (`stock.taut` 2/2 proved + 2/2 official Lean 4.36.0 0-axiom verified with 0 helper contracts), `verify/*.taut <= 1,450 LOC`, `H22` 3-tier exhaustiveness + `H23` total `crates/` lock, FTDD standard, `taut/site/` `taut-lean` + 5-dim scoreboard. | **Next-Wave Pure-Taut SSA-MIR Verification Migration** (Section 3), `#426` Pure-Taut re-implementation items (Section 4), 8 metaprogramming items (Section 5), Gate `C1 -> C2 -> C3` cutover. |
| **2** | **`kova`** (`#62` `fd1e56c`) | **Geomean `0.9785×` vs Clang/LLVM 22.1.8 `-O3`** across 6 industry kernels (all `ok=1`), **5.58× faster cold** (`12.79 ms / 6.4 MB` vs `71.40 ms / 57.8 MB`, `9.0×` less RSS), `16,976 B` stripped binary (`1.00×` parity), `2,337+` Lean 4 theorems + `D-81` Mach-O/ELF64 `EM_AARCH64` leaf proof + calling-convention witness (`L=U=3`). | Consume Pure-Taut `MirFunc` frame & `is_nounwind` IPA flags; close remaining `llgo2`-disassembly gaps; MVS/RC lowering correspondence. |
| **3** | **`taut-lean`** (`#16/#17` `071a7d0`) | **11/11 (100%) `--strict` zero-axiom parity** vs official Lean 4.36.0 (`certified=0, axioms=[]`), **1.88×–16.2× faster cold**, **5.2×–54.8× less RSS**, **`3.39 MB` standalone binary vs `3.0 GB`**, `@embed("prelude/")` real `.lean`/`.sexpr` libraries, `lean_kernel = 455/455 <= 460` (0 `unsafe`, 0 `extern`), 701/701 real-world corpus replay `2.70s` (`2.24×` faster than `leanchecker`), 6,235 dual-oracle SMT-LIB2 queries `0` contradictions. | Wire directly into Pure-Taut `tautc-pure` verifier (Gate `C3`) & compositional `D-82` Slice 4c theorem discharge. |
| **4** | **`carve`** (`#27` `5236c9b`, `#28` `74beec7`) | **Beats Apple Clang 21 on all 5 dims on 140,456-LOC `sqlite3.c`**: `7.54 ms` vs `8.12 ms` (`0.93×`), `3,202 ms` vs `6,240 ms` cold (`1.95×`), `658.3 KB` vs `770.9 KB` stripped (`-14.6%`); C-ABI converged onto Kova (`-1,185` deletions, 125 metatheory + 540 obligations Lean 4, `117/117` pins). | Expand real-world C/C++ corpus & C++ cross-ABI destructor/copy optimality proofs. |
| **5** | **`pivot`** (`#23` `4790c6a`) | 256×256 `float64` matmul **`1.525 ms`** (`2×8` register-blocked `v128` SIMD GEMM, `jit_deopts=0`, 65,536/65,536 exact) = **`3.4×` faster than Mojo 1.2.0 explicit SIMD4 (`5.240 ms`)**, `10.9×` Mojo scalar, `352×` CPython 3.14.8; `3.05 MiB` runtime, 200 Lean 4 theorems (0 `sorry`). | Broaden unboxed tensor/loop specialization & Python stdlib compatibility. |
| **6** | **`keel`** (`#27` `64b60a9`) | **781/781 Lean 4.36.0 theorems** (`0 sorry`), 38/38 ModelCheck, 115/115 pins, dual-arch ELF64 RV64 + AArch64 Z3 machine-code leaf proof, branded `@linear` `RingEpoch` ABA-freedom (`D-82` Slice 5), stripped ELFs **`103.0 KB` RV64 / `12.5 KB` MCU32**, migrated onto `taut_kit.verifykit`. | End-to-end user-observable syscall-to-machine refinement across SMP & device drivers. |
| **7** | **`gantry`** (`#46` `3f9f4d9`) | **19/19 (100%) faster than Go 1.27.4** & **12/17 (71%) faster than `llgo2 -O3`**, GraphCache warm `58.5 ms / 65.1 MiB` (`wasmvm_exec`, faster than Go `74.3 ms`), `49.3 KB` stripped single-file binary (`23.7×` smaller than Go `1,167.3 KB`), `tests/std` `175/179` (`97.8%`), `$GOROOT/test` `2,288/2,480` (`92.3%`). | Close remaining 4 `tests/std` + `llgo2` gaps; `coro_kit -> Gantry` cross-package proof reuse (`D-81`); split >1,450L hotspots. |
| **8** | **`wasmvm`** (`#14` `c95af29`) | **94 Lean 4.36.0 theorems** (`WasmInterpJitEquiv.lean`, `0 sorry`, 12 negative controls), CoreMark 1.0 Wasm **`53,377` / `53,269` iter/s (`1.43×` / `1.42×` faster than Go native JIT `37,442`)** at **`3.2–3.3 MB` RSS vs `29.6 MB` (`9×` less RAM)**, stripped **`2.19 MB` vs `16.6 MB` (`7.6×` smaller)**, `82,374/82,374` Wasm spec suites. | Extend interp-vs-JIT equivalence to SIMD & GC/multi-memory proposals. |
| **9** | **`taut-kit`** (`#22` `29badda`) | Unified KBC v1 SDK, `verifykit` adopted by `keel`, 0-consumer `benchkit`/`lsp_kit` retired, `lint_style` `S001`–`S048` pinned across ecosystem. | Add **`S049`** (scoped closed-compiler-enum exhaustiveness for `kova`/`carve`/`gantry` mirroring `H22`). |

---

## 3. Next-Wave Pure-Taut SSA-MIR Verification Migration & FTDD Protocol

Directly derived from our Codex R1–R13 formal reflection lessons and codified in [`docs/ftdd-and-formal-engineering.md`](ftdd-and-formal-engineering.md):

1. **FTDD (Formal + Test Driven Development) + 3-Question Root-Cause Reflection Protocol**:
   - Every defect or invariant begins with a **Red Formal** failing proof/refutation/contract, advances to **Green Formal** (`0 sorry`, fail-closed), locks runtime behavior via **Executable Regression** (`live=0`), and closes with **Formal Reflection** answering (a) why existing formal layers missed it, (b) what structural invariant prevents the entire bug family, and (c) which roadmap capability to promote.
2. **Next-Wave Pure-Taut SSA-MIR Verification Migration (`QUEUED_NEXT`)**:
   - **Goal**: Migrate Pure-Taut verification (`packages/taut-compiler/verify/`) progressively from AST name-keyed string tables (`bindings`, `sym_lin`, `rel_le`, `lt_len`, ...) onto **SSA `ValueId`s** in `packages/taut-compiler/mir/` so aliasing, shadowing, and partial-table invalidation bugs become unrepresentable by construction.
   - **Collection-`forall` Contracts on `L0Env`**: Attach formal `ensures forall k ...` / ghost-set invariants on `L0Env.invalidate_var` and `clear_facts_for_key` proving that mutating or shadowing any variable clears ALL fact tables atomically.
   - **Scoped `@deny(wildcard_match)` & `S049`**: Promote `H22`'s 3-tier ergonomic exhaustiveness rule into `taut-kit/tools/lint_style` (`S049`) for `kova`, `carve`, and `gantry`, and enforce compiler-checked `@deny(wildcard_match)` on soundness-critical dispatchers once Pure-Taut self-checks attributes natively.

---

## 4. Pure-Taut Re-Implementation Backlog (Post-`#426` Close / `H23` Total `crates/` Lock)

Following the closure of Rust PR `#426` and adoption of `H23:crates-hard-lock`, ALL of the following soundness items MUST be implemented exclusively in Pure Taut (`0` lines in `crates/`):

| # | Target Pure-Taut Module | Soundness Requirement & Acceptance Gate | Status |
| :---: | :--- | :--- | :--- |
| **1** | `packages/taut-kernel/receipt.taut` | Non-vacuous `NoObligations` status (forbid `0/0 == Covered` vacuity) + split/strict endpoint verification in Pure-Taut proof receipts (owned by parallel Wave T1). | **IN_PROGRESS (Wave T1)** |
| **2** | `packages/taut-compiler/verify/effects.taut` | Complete effect-soundness closure: (a) indirect field call `(r.f)(x)` vs method call `b.f(x)` disambiguation; (b) aliased higher-order function (`let g = f; hof(g)`) transitive effect propagation; (c) `inout` effect-polymorphism across HOF callbacks; (d) match-arm pattern-binding shadowing (preventing local match variable from masking outer effectful/alias binding). Must include failing-first Red-Formal negative controls for all 5 cases. | **QUEUED_NEXT** |
| **3** | `packages/taut-compiler/mir/` (`lower_expr.taut`, `lower_match.taut`, `mir_verify.taut`) | Enforce canonical enum-tag invariant **`tag("E.V") == tag("V")`** (qualified vs unqualified enum variant tags MUST map to identical discriminant integers across construction, pattern match, and `mir_verify` — verified via `@verify` invariant + negative control). | **QUEUED_NEXT** |

---

## 5. Verified Metaprogramming Backlog (`dast-os-v3/agent/tools/registry.taut` Audit — Pure-Taut Only)

All 8 verified metaprogramming capabilities below land strictly in Pure Taut (`packages/taut-compiler/` & `std/`, 0 `crates/` edits):

| # | Capability | Scope & Acceptance Gate | Status |
| :---: | :--- | :--- | :--- |
| **1** | `unquote_args` & field-level `comptime for` | Variadic argument/field splicing inside hygienic `quote` blocks without hand-unrolled arity macros. | **QUEUED_NEXT** |
| **2** | Stage-2 import/export context | Hygienic macro expansion resolves caller vs definition-site imports cleanly across Directory-as-Package modules. | **QUEUED_NEXT** |
| **3** | Comptime `inout self` + `simd_*` parity | Pure-Taut comptime evaluator matches runtime semantics for `inout self` methods and `simd_*` operations (zero silent divergence). | **IN_PROGRESS** |
| **4** | `///` `doc` reflection | Expose structured doc-comment metadata on `TypeInfo` / `FieldInfo` / `FnInfo` for schema/CLI/tool-registry generation. | **QUEUED_NEXT** |
| **5** | `taut expand` CLI subcommand | Pure-Taut driver subcommand printing expanded AST/source with original source spans for macro debugging. | **QUEUED_NEXT** |
| **6** | `comptime match` / `unquote_path` / `pkg.macro!()` | Pattern-matching on `TypeInfo` at compile time, qualified path splicing, and cross-package macro invocation. | **QUEUED_NEXT** |
| **7** | Typed `std.meta` + `comptime record` | First-class typed metaprogramming structs in `std.meta` for compile-time registries and schema builders. | **QUEUED_NEXT** |
| **8** | Migrate `std/` `@derive_impl` from `buf_push_str` to `quote items` | Replace string-concatenated derive generators in `std/` with typed AST `quote items` emission (enforcing span preservation and syntactic well-formedness by construction). | **QUEUED_NEXT** |

---

## 6. Zero-C11 Pure-Taut Runtime (`packages/taut-rt/`) & Stage-0 Extraction Path (`taut-lang/taut-stage0`)

Alongside `H23:crates-hard-lock`, an empirical audit of `crates/taut-rt-src/c/` confirmed that **95.5%** of the runtime is already implemented in Pure Taut (`packages/taut-rt/`: `25,578 LOC`, `484` `@ffi.export`, `381` `extern "C"`):
- Under `TAUT_RT_PURE_TAUT_CORE+PAL+SYNC=1`, `crates/taut-rt-src/c/` (`8,483` raw LOC) reduces to **~385 active C11 lines + `taut_slab.h`**.
- **Approved Per-OS Zero-C11 Pure-Taut PAL Architecture**:
  1. **macOS (Darwin)**: Direct `extern "C"` -> `libSystem.B.dylib` (NEVER raw unstable Darwin `svc #0x80` syscall numbers).
  2. **Linux**: Default `extern "C"` -> `libc`, plus optional zero-libc static direct-syscall PAL (`svc #0` / `syscall` / `ecall` via Kova).
  3. **Windows**: Direct `extern "C"` -> stable Win32 DLLs (`kernel32` / `ws2_32` / `bcrypt` / `ntdll` exports; NEVER raw unstable NT syscall numbers).
  4. **Eliminate Final ~385 Lines of C11 Glue (`packages/taut-rt/zero_c/` + `packages/taut-compiler/`, `QUEUED_NEXT`)**:
     - TLS Perceus slab / trace / JIT-slot bridge in Pure Taut,
     - Sub-word atomics + volatile MMIO via Kova native KIR ops,
     - Pure-Taut `@ffi.export` `main` + `sigaction` shutdown handler,
     - Pure-Taut `cov_core.taut` + `atexit` coverage hooks, and
     - Wasm32 freestanding PAL — enabling **100% zero-Rust, zero-C11, zero-host-`cc` builds** on `tautc-pure` and clean physical extraction of frozen `crates/` (including `crates/taut-rt-src/c/`) into archived `taut-lang/taut-stage0` after Gate `C3`.

---

## 7. Cross-Repo Architecture & Interface Convergence Ledger

| # | Convergence Item | Scope / Repos | Status | Concrete Acceptance Gate |
| :---: | :--- | :--- | :--- | :--- |
| **1** | **Unified KBC v1 Wire-Protocol Single-Source SDK** | `taut-kit`, `kova`, `gantry`, `taut-compiler`, `pivot`, `wasmvm`, `llgo2` | **LANDED (`taut-kit#22`)** | Canonical `taut-kit@29badda` KBC v1 SDK landed; **Next**: finish migrating remaining downstream emitters + golden KBC v1 binary contract check locking `llgo2`. |
| **2** | **Carve Target C-ABI Delegation to Kova (`D-83`)** | `carve`, `kova` | **LANDED (`carve#28`)** | `carve@74beec7` converged C-ABI onto `kova#54` (`-1,185` deletions, `117/117` pins, `9/9` ABI oracle). |
| **3** | **Pure-Taut & Gantry Modularity Ceiling (`<= 1,450 LOC` / `.taut` file)** | `taut`, `gantry` | **LANDED (`taut`), QUEUED (`gantry`)** | `packages/taut-compiler/verify/` 100% `<= 1,450 LOC` (max `1,371 LOC` in Wave T2); **Next**: split Gantry's >1,450L hotspots (`run_goroot_spec`, `mir/coro_lower`, `mir/opt_loops`, `mir/builder_proc`). |
| **4** | **`taut-kit` Slimming & `keel` `verifykit` Migration** | `taut-kit`, `keel` | **LANDED (`taut-kit#22`, `keel#27`)** | Retired 0-consumer `taut-kit/{benchkit,lsp_kit}` (`29badda`) and migrated `keel` onto `taut_kit.verifykit` (`64b60a9`). |
| **5** | **Strict `Taut <-> Kova` Optimization Attribute Contract** | `taut`, `kova` | **IN_PROGRESS (`is_readnone`/`is_nounwind` LANDED)** | `MirFunc.is_nounwind` + `is_hoistable_readonly()`/`is_hoistable_readnone()` landed in Pure-Taut MIR (`taut#425`); **Next**: wire `is_nounwind` + `noalias`/`nonnull` + Slice 4 frame flags directly into Kova IPA & `.kbc` function flags. |
