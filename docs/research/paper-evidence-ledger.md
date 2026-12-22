# Taut Ecosystem — Living Research, Design Debate & Engineering Evidence Ledger (Paper Archive)

> **Purpose**: Permanent, commit-grounded archive of (1) core research questions & design debates raised during development, (2) real-world compiler/verifier/runtime/concurrency defects encountered and resolved via FTDD, (3) negative results and rejected architectures, and (4) reproducible quantitative benchmarks — structured for future academic papers (POPL / PLDI / OOPSLA / CAV / SOSP / ASPLOS / ITP).
>
> **Living Archive Protocol**: Every major architectural decision, non-trivial defect, formal soundness gap, or rejected approach across `taut`, `kova`, `taut-lean`, `gantry`, `pivot`, `keel`, `carve`, `taut-kit`, `wasmvm`, and `llgo2` MUST be appended here (and synced to `taut/docs/research/paper-evidence-ledger.md` in Git) with exact commit SHAs, PR numbers, root causes, formal invariants, and empirical measurements.
>
> **Snapshot Date**: 2026-12-22 (205+ consecutive all-platform green cross-repo PRs merged; archived in Git via `feat/ai-first-spec-lock-sig-fast-mutate`).

---

## 1. Candidate Paper Tracks & Thesis Map

| Track | Target Venues | Core Thesis | Primary Evidence Sections |
|---|---|---|---|
| **Paper A — Program-as-Proof & Anti-Goodhart Full Coverage** | POPL / OOPSLA / PLDI | Ordinary imperative-looking MVS programs can serve directly as proofs via a Pre-RC `High-MIR` Proof-Carrying Core, default-ON 100% proof coverage, and fast 4-stage specification mutation testing (`--spec-mutate`) with container/statement operators + equivalent-mutant filtering (`omega`) to prevent weak/vacuous green builds. | §2.1, §2.2, §2.3, §2.3b, §3.1, §3.2, §3.13, §4.1 |
| **Paper B — Zero-Rust Self-Hosting & Multi-IR Boundary Soundness** | PLDI / CC / OOPSLA | Multi-layer compiler stacks fail primarily at **IR-to-IR semantic boundaries**, not inside proof kernels. Documenting 7 independently reproduced cross-boundary miscompilations (including `GatePassed` programs miscompiled downstream) and closing them via `VerifiedHir`, Pre-RC `High-MIR`, genuine `S2 -> S3` DDC bootstrap, and `taut-lang/taut-stage0` isolation. | §2.4, §3.3, §3.4, §4.2 |
| **Paper C — Kova: Verified Multi-Target Native Backend vs LLVM** | PLDI / CGO / CAV | A small Pure-Taut backend with Acyclic E-Graph (`AEGraph`) + Alive2-style automated translation validation (`--verify-opt`), Thin-LTO, and portable ISA lowering can rival/beat `LLVM-LTO` while slashing compile latency, peak RSS, and TCB size. | §2.5, §3.5, §3.6, §4.3 |
| **Paper D — Stackless Colorless Coroutines, Zero-Cost DWARF EH & Concurrency FTDD** | OOPSLA / SOSP / ASPLOS | Go-style colorless concurrency with precise GC favors MIR-level lazy-frame coroutine lowering (`mir/coro/`) over `llvm.coro.*`; retiring SJLJ for zero-cost DWARF EH + exact `HasCCallback` cold C-fences yields 3.3×–4.8× defer speedups, while FTDD model checking exposes hidden runtime deadlocks & OS scheduler starvation (`swtch_pri(0)`). | §2.6, §3.7, §3.8, §4.4 |
| **Paper E — Fast Independent Proof Checking (`taut-lean`) & Real-Kernel Soundness Binding** | ITP / CPP / CAV | Rather than full-kernel self-verification (where Rocq4All suffers 18–33× slowdown / timeouts), a native Pure-Taut checker (`taut-lean`) with build-time generated zero-axiom preludes and slice-by-slice real-kernel soundness bindings achieves 1.3×–5.3× speedup, 4×–12× lower RSS, and 23.6× smaller binaries than Lean 4.36.0. | §2.7, §3.9, §3.10, §4.5 |
| **Paper F — Multi-Language Ecosystem Empirical Case Studies (Pivot NoGIL/GPU & WasmVM)** | OOPSLA / CGO / PPoPP | Showing architecture right-sizing (rejecting bloated duplicate backends in favor of canonical IR paths) and zero-C Pure-Taut Metal GPU + NoGIL `prange` SIMD achieving 427×–1,716× over CPython 3.14 and beating external Wasm runtimes. | §3.11, §3.12, §4.6 |
| **Paper G — AI-First Formal Programming Language & Toolchain Design** | OOPSLA / PLDI / ICSE | Shifting PL/toolchain bottlenecks from human typing ergonomics to AI context bandwidth, verify-repair latency, and anti-reward-hacking via `--lock-specs` (`E0795`), contract-only `.taut.sig` summaries (`8.2×–16.1×` context compression), `--ai-json` token-minimal diagnostics (`-59%` to `-63%` bytes), and `20×–30×` faster cold / `>1,350×` warm `--spec-mutate`. | §2.3b, §3.13, §4 |

---

## 2. Core Research Questions & Design Debates (Archived Q&A)

### §2.1 "Why didn't Lean's `well-typed term ⇔ logically sound proof` hold in Taut, and can ordinary code desugar into sound proofs?"
- **Question Raised**: In Lean, a theorem is a type signature and a proof is a term inhabiting it; checking the term in a tiny trusted type checker guarantees logical soundness. Why did Taut previously experience verification drift, leaks, and unimplemented paths despite supporting `requires`/`ensures`/`decreases`/`assert`? Can programmers write ordinary code (without learning a separate tactic language) that desugars into kernel-checked proofs?
- **Root Analysis**:
  1. Taut's previous verification architecture split checks across an ad-hoc source-level L0 interpreter and external SMT/Lean exporters without a single canonical, typed, Pre-RC core representation — allowing source-level `GatePassed` checks to diverge from lowered MIR/RC/backend semantics (directly proven by the 2026-12-21 `wrapping { 255u8 + 1u8 }` and MVS record aliasing miscompilations).
  2. Users should NOT have to learn a separate Curry-Howard tactic language for 95%–98% of code: **programs and proofs should be unified** (`requires`/`ensures`/`invariant`/`decreases`/`assert`/`ghost fn`), with **zero new surface keywords (`D-78`)**.
- **Design Resolution (Adopted & Landed in `taut#445`, `#448`, `#449`, `#450`)**:
  - Introduce **Pre-RC `High-MIR` Proof-Carrying Core (PCC)**: ordinary Taut syntax desugars deterministically into a small, explicitly typed, Pre-RC `High-MIR` representation whose proof obligations are discharged by untrusted solvers (L0 / Z3 / Lean tactics) and independently re-checked by tiny trusted kernels (`taut-kernel` + `taut-lean` / Lean 4.36.0).
  - **4-Table Source Diagnostic Back-Mapping**: Because desugaring to `High-MIR` could otherwise produce inscrutable IR-level errors, every `High-MIR` node, SSA variable, obligation, and branch carries exact mappings back to source spans, variable names, and original syntactic constructs (`MirVar -> SrcVar`, `OriginTable`, `ObligationKind`, `Counterexample -> @test`).
  - **3-Bucket Proof Coverage** (`AutoProved` / `ExternalLeanProved` / `NeedsProofOrSpec`) made **DEFAULT-ON** (`--proof-coverage --require-full-coverage`, `E0791`) in `tautc-pure check`/`build` (`taut#450`, `101c5d81`), with opt-outs (`--allow-partial-coverage` / `--unproved`) cryptographically stamped into `receipt_sha256`.

### §2.2 "Can a compiler infer the specification directly from code (e.g., prove a sorting function is a sorting algorithm without writing specs)?"
- **Question Raised**: Compare two workflows: (1) write specs/proofs and synthesize code, vs (2) write ordinary code and have the compiler infer proofs automatically — ideally inferring that a sorting function is indeed a sorting algorithm with minimal or zero annotations.
- **Theoretical & Engineering Verdict**:
  - **Safety properties (memory, bounds, arithmetic overflow, div-by-zero, termination, linear resource safety)**: **YES** — largely inferable automatically from code structure, types, and loop patterns (demonstrated: `MAX_ALLOC_LEN = 2^48 < I64_MAX`, counted-loop auto-invariants, topological pure-function summaries pushed real-world auto-coverage from `63.0% -> 79.3%` zero-edit and `94.7% -> 100.0%` with targeted specs in `taut#446/#449/#450`).
  - **Functional intent (e.g., ascending sort vs descending sort vs deduplication vs stable sort)**: **Principally impossible to infer from code alone without a specification oracle** — a function implementing buggy code is always a "correct implementation of its own buggy behavior."
  - **Practical Two-Tier Synthesis**:
    1. Auto-infer safety + transparent helper summaries automatically (`AutoProved`, zero boilerplate).
    2. Require explicit functional `ensures` (or standard reusable semantic traits like `SortedAsc` / `Permutation`) at meaningful boundaries, and use **Proof↔Test Cross-Verification** (`--spec-mutate`, `--diff-oracle`, `--emit-cex-test`) to validate alignment between code, spec, and tests.

### §2.3 "Does 100% proof coverage actually improve software correctness? Can it automatically detect insufficient proofs (e.g., an under-specified sorting algorithm)?"
- **Questions Raised**:
  1. Does reaching 100% proof coverage truly increase software correctness, or is it just a vanity metric?
  2. Can the tooling automatically detect when a sorting algorithm's proof is insufficient (e.g., proves only length preservation or sortedness without permutation)?
- **Critical Analysis — Goodhart's Law & the 4 Blind Spots of Raw Coverage%**:
  - **Real gains**: Eliminates unverified glue/boundary functions (e.g., 80 `unproved_obligation` + 20 `needs_invariant` exposed in `taut-kernel` full-package audit), surfaces verifier soundness holes (`taut#449`), and provides full coverage hooks for automated mutation/differential testing.
  - **4 Blind Spots**:
    1. *Weak / Vacuous Specifications (Goodhart's Law)*: Writing trivial `ensures` just to clear `missing_ensures` yields 100% green with zero functional guarantee.
    2. *Lowering Semantic Gap*: Source-level `GatePassed` fails if MIR/RC/Kova miscompiles (`2026-12-21` P0 bugs).
    3. *Concurrency, Liveness & OS Scheduling*: Per-function sequential safety cannot catch multi-thread deadlocks or XNU `sched_yield` starvation (`gantry#50`).
    4. *Specification Intent Bugs*: Formal proofs verify `implementation |= spec`, not `spec |= user_intent`.
- **Automatic Detection of Insufficient Proofs via Specification Mutation Tightness (`--spec-mutate`)**:
  - **Key Principle (Compactness / Tightness)**: Every live statement/comparison/write in an implementation reflects programmer intent. If an automated single-point mutant changes observable semantics (confirmed non-equivalent by concrete boundary witness or Lean `omega` equivalent-mutant filter) yet the original proof still passes (`MutSurvivedWeakSpec`), then either the code is dead or **the proof/specification is demonstrably too weak (`WEAK SPEC`)**.
  - **Sorting Case Study (Empirically Verified in §3.13)**:
    - *Proved only safety + `length == old(length)` (missing sortedness)*: Caught automatically by `cond_negate`, `stmt_delete`, `elem_overwrite`, and `noop_body` with concrete witness `Arr2{a0=2, a1=1, length=2}` (`WEAK SPEC`, 6 survivors).
    - *Proved sortedness + length, missing permutation (`is_permutation`)*: Caught automatically by `elem_overwrite` (overwriting assigned element with constant `0`, producing `{a0=0, a1=2}` which satisfies `a0 <= a1`!) and `stmt_delete` (`WEAK SPEC`, 3 survivors; `cond_negate` killed).
    - *Strong spec (sorted + length + sum conservation + exact permutation)*: All 6 non-equivalent mutants KILLED in microseconds; `cmp_gt_to_ge` (`>` -> `>=`) proved `MutEquivalent` by batched Lean `omega` -> `STRONG` (`100%` effective kill).

### §2.3b "Is detecting weak proofs (`--spec-mutate`) slow? How do we achieve extreme speed, compare with Rattle, optimize Taut for 100% effective formalization, and rethink PL design for AI-first programming?"
- **Questions Raised (2026-12-22)**:
  1. Is `--spec-mutate` slow in practice, and how do we make weak-spec detection near-instant?
  2. How does Rattle (`anthropics/rattle` / `AnTT` / `x86-model`) compare with Taut across formal capability, proof ergonomics, and verification terminus?
  3. Under our upgraded goal of **100% effective formalization** (not vacuous 100%), what language-level improvements does Taut itself need?
  4. If the primary programmer shifts from human developers to AI agents, how should PL and toolchain design change for **extreme efficiency**?
- **Engineering & Research Analysis (Now Implemented & Benchmarked in §3.13)**:
  1. **4-Stage Fast `--spec-mutate` Funnel (`packages/taut-compiler/driver/pcc_mutate_{fast,batch}.taut` + `pcc_xverify.taut`)**:
     - *Stage 1 (Targeted Scoping + Microsecond Concrete Contract Falsification)*: Isolate `fn_name` + callees from unrelated siblings; evaluate concrete boundary inputs on mutant MIR — any concrete trap or `ensures` violation soundly proves `MutKilled` in `<0.1 ms` without spawning `taut-lean` (`82%–84%` of all mutants killed without Lean!).
     - *Stage 2 (Microsecond Concrete Boundary Witness Pre-Filter)*: Evaluate concrete boundary inputs on `orig` vs `mut` (scalars, `inout` records, small `List[Int]`); any witness `orig(x) != mut(x)` immediately classifies `MutSurvivedWeakSpec` with concrete `(input, orig, mut)` and skips `taut-lean` equivalence checking!
     - *Stage 3 (Unified Single-Invocation Cross-Function `taut-lean --strict` Batcher)*: Pack ALL remaining mutant verification VCs AND ALL ambiguous `omega` equivalence theorems across ALL functions in a file (pruning unused `taut_int_tdiv_*` lemmas) into **ONE** `.lean` file -> **1** `taut-lean` call total (`20.20×` faster cold on 4 fns, `30.31×` faster cold on 8 fns)!
     - *Stage 4 (Function-Level Content-Addressed Cache)*: Keyed by `sha256(fn_name + scoped_src)` (`--spec-mutate-cache <dir>` + in-memory `MutationAuditCache`) -> **`10.2–10.5 ms` (`1,358×–1,493×` faster warm)**, invalidating ONLY edited functions!
  2. **Rattle vs Taut Calibration (Grounded in `taut-lean/docs/research/rattle-vs-taut-2026-12-19/README.md` + `2026-12-22` Main)**:
     - *Where Rattle leads*: End-to-end **MIR -> optimizing backend -> x86-64 Linux process observable stdout/exit** refinement theorem (`x86-model` boots Linux/Doom), return-value `&mut` end-of-borrow specs (`^x`), and AnTT's declaration-level **expanded-body dependency tracking** (`antt-core --show`). Caveats: frontend->MIR & C FFI remain in TCB, x86-64 Linux userspace only, unmaintained research preview, heavy 5:1 proof-to-code bloat (`exprc`: 712 impl / 513 spec / 3,573 `.antt` proof LOC + manual `twin` mirror functions).
     - *Where Taut leads*: Unified **Program-as-Proof** under MVS (`0` parallel proof language, `D-78` 35-keyword freeze, no manual `twin` mirror functions), default-ON 100% proof coverage (`E0791`), **active fast weak-spec detection** (`@verify.unique_result`, `--audit-specs --probe-degenerate`, fast 4-stage `--spec-mutate` + `omega`), **`--lock-specs` anti-reward-hacking (`E0795`)**, `@verify.model_check` (DPOR + WF/SF fairness + `leads_to`), and 4-platform production ecosystem (`macOS/Linux/Win × ARM64/x86_64 + Wasm32 + RV64 + Xtensa`).
  3. **5 Language-Level Upgrades for "100% Effective Formalization" (No Keyword Bloat)**:
     - Transparent pure functions, first-class container `View` + reusable semantic spec traits, dual determinism contracts, disjoint sub-slice framing in MVS, and expanded-dependency proof bills.
  4. **AI-First Extreme-Efficiency Toolchain Shipped (`feat/ai-first-spec-lock-sig-fast-mutate`)**:
     - **Contract-Only Module Summaries (`tautc-pure emit-sig <file|pkg>`)**: `16.10×` byte / `14.84×` token compression on `packages/taut-compiler/driver` (19 files) and `8.18×` byte / `6.90×` token compression on `packages/taut-kernel` (18 files) in `36–79 ms`!
     - **Anti-Reward-Hacking Spec Lock (`--write-spec-lock` / `--lock-specs`, `E0795`)**: Cryptographically seals normalized contracts/refinements/signatures (`taut-spec-lock-v1`), allowing arbitrary body refactoring & local `assert` waypoints while rejecting weakened `ensures`, deleted `requires`, weakened `where` refinements, deleted functions, added `@allow`/`assume`/`unsafe` escapes, or tampered lockfiles fail-closed!
     - **Token-Minimal Structured Diagnostics (`--ai-json`, `taut-ai-diag-v1`)**: Single-line ANSI-free JSON (`file`, `line`, `col`, `code`, `fn`, `kind`, `obligation`, `cex`, `hint`), slashing diagnostic size by **`-59.2%` to `-62.8%`** vs standard JSON and **`-60.7%`** vs verbose human diagnostics!

### §2.4 "Is Lean 4 the strongest/most complete formal foundation, or are Coq/Rocq, HOL4/CakeML, Dafny, TLA+, or AnTT strictly better?"
- **Debate & Empirical Calibration (Synthesized from 2 external critiques + local repo audits)**:
  - **No single tool dominates all 6 dimensions** (mathematical expressiveness, proof automation/SMT, concurrent weak-memory separation logic, temporal/liveness model checking, machine-code refinement/TCB size, and kernel self-verification).
  - **Corrected Outdated Baseline (2026)**: Claims that "Lean can only reason about single programs/traces and lacks concurrency logic or model checking" are **outdated**:
    - **Veil (NUS VERSE Lab)**: Concrete & symbolic model checking (`#model_check`, `#temporal_check`), CEGAR invariant synthesis, and LTL liveness inside Lean 4.
    - **Iris in Lean (arXiv:2609.24252, 2026-09)**: Core Iris + Iris Proof Mode + Diaframe variant in Lean 4 (though Rocq/Coq remains more mature for ARMv8/x86 weak-memory `iGPS`/`iRSL`).
    - **Rattle / AnTT Lean x86-64 model**: Executable Lean x86-64/Linux semantics + small certified backend (frontend lowering remains in TCB).
  - **Final Architectural Verdict**: Keep **CIC / Lean 4 as unified small proof referee**, keep heavy search/SMT/E-Graph/CHC solvers **outside the TCB** emitting checkable certificates, and focus on **3 high-ROI grounded slices**: (1) Kova rewrite/pass automatic TV, (2) Pure-Taut private summaries + `Reads/Writes` frame inference (never leaking private `Transition`/`Cost` into public APIs!), and (3) `taut-lean` real-kernel soundness bindings.

### §2.5 "How does Kova support new ISAs (e.g., Xtensa) with minimal code compared to Espressif forking LLVM?"
- Kova decouples target-independent KIR/SSA/AEGraph/register-allocation scaffolding from a thin declarative ISA target descriptor + encoder/isel table, avoiding LLVM's multi-million-line TableGen/SelectionDAG/GlobalISel/MC/lld coupling (while honestly noting Espressif's LLVM fork also carries C++ ABI quirks, legacy assembly dialects, and silicon errata workarounds).

### §2.6 "Custom MIR Coroutine Lowering (`mir/coro/`) vs LLVM Built-in Coroutines (`llvm.coro.*`)"
- For Go's **colorless concurrency + precise GC + multi-backend (LLVM / Kova / Tier-0 / Wasm)**, custom MIR-level coroutine lowering (`~10.3k LOC`) decisively beats `llvm.coro.*` on backend independence, zero-cost un-suspended hot paths, first-class precise Go GC bitmaps, and reducible hot-loop CFGs.

### §2.7 "Code Value Density, String-Template Metaprogramming vs Hygienic `quote`, and `taut-stage0` Extraction"
- **Zero-Rust Pure-Taut Repo (`D-79`, `H23`)**: Extracted frozen Rust Stage-0 into read-only `taut-lang/taut-stage0` (`v0.6.1-stage0-frozen`, 6-platform SHA-256 release); permanently removed `crates/` and all `*.rs` from `taut-lang/taut`.
- **Language Expression Density (`taut#451`, `27c0628f`)**: Shipped `Option[T]` native `?`, refutable `let <Pat> = <expr> else { <diverging> }`, `@ffi.repr` enum native `==`/`!=` with L0 narrowing, and dedented `"""..."""` multiline strings with **0 new keywords (`D-78`)**.
- **Stage-1 Hygienic `quote` (`taut#447`, `170a8ca3`)**: Shipped capture-avoiding `AstRebinder`, `FieldInfo.refinement_ast`, structural `comptime for`/`match`, `tautc-pure expand` CLI, and dogfooded `@derive(Eq, Display, JsonCodec, SqlTable)` with 0 string templates.

---

## 3. Real-World Bugs, Soundness Holes & Negative Results Ledger (FTDD Evidence)

### §3.1 Verifier Soundness Hole: Refuted Callee `ensures` Leaking to Caller (`taut#449`, `9989a720`)
- While pushing real-world `--proof-coverage` from `63.0% -> 94.7%`, we discovered that if a callee function `f` had a false/refuted `ensures` clause, callers of `f` could still assume `f`'s unproved `ensures` as a verified fact. Fixed via `failed_ensures_fns` + topological `verified_ensures_fns` gating + anti-vacuity `ensures` gate + 26 negative controls.

### §3.2 First Full-Subsystem Dogfood of Default-ON 100% Proof Coverage (`packages/taut-kernel/`)
- Baseline (`taut@101c5d81`) across ALL 18 production files of `packages/taut-kernel/` (441 functions): **`44.7%` (197/441)** initial coverage (`144` `missing_ensures` = 59.0%, `80` `unproved_obligation` = 32.8%, `20` `needs_invariant` = 8.2%).

### §3.3 Seven Independently Reproduced Cross-Boundary P0 Miscompilations (`2026-12-21` IR Audit)
- Documented 7 cross-boundary miscompilations across `llgo2 -> Kova -> C ABI`, Kova function cache invalidation, `i8` switch bitwidth truncation in AEGraph, Pure Taut `wrapping { 255u8 + 1u8 }` (`GatePassed` -> wrong exit), MVS record aliasing (`GatePassed` -> silent mutation), Carve C `volatile` coalescing, and Kova GPU PTX store dropping. Proves frontend verification is necessary but insufficient without end-to-end MIR/RC/backend refinement.

### §3.4 Genuine `S2 -> S3` DDC Bootstrap Gap
- Strictly separated `SameDriverDoubleBuild` from genuine `TrueS2ToS3Bootstrap` (executing compiled `S2` binary to compile `S3` in isolated temp dirs and comparing bit-exact `.kbc`/`.o` outputs across 91 modules).

### §3.5 Kova Linux ELF64 `dlopen()` TLS Relocations & `emit_a64_sym_addr_cached` Bug (`kova#74`, `#75`)
- Added x86_64 `R_X86_64_TLSGD` + `__tls_get_addr@PLT` and AArch64 `TLSDESC` (`0` `DF_STATIC_TLS`), uncovering and fixing a latent `emit_a64_sym_addr_cached` TLS caching bug.

### §3.6 Upstream Backend Generalization Replaces Frontend Workarounds (`kova#76`, `f8dc649`)
- Moved 5 general optimizations upstream into Kova (`+31.7%` `vm-switch-64`, `+30.3%` `type-assert-switch`, `+8.5%–11.5%` `strconv-parse-fmt`), backed by `5,204/5,204` Lean 4 (`0 sorry`) and `432/432` Z3+Auto-TV.

### §3.7 Gantry Zero-Cost DWARF EH + Two Hidden Concurrency Deadlocks + macOS XNU `swtch_pri(0)` Starvation (`gantry#50`)
- Eliminated 2 pre-existing channel/STW-GC stack-pinning deadlocks (`45/45` `taut modelcheck`) and diagnosed macOS-only `gcgort.go` timeouts via LLDB as XNU `sched_yield() -> swtch_pri(0)` priority depression (`TH_SFLAG_DEPRESSED_MASK`), achieving **15×–48×** speedup under 4-burner E-core saturation and **>50×** under 8-burner oversubscription (`7e3b052a`).

### §3.8 Machine Exhaustion & 5-Limit Execution Guard (`run_guarded.py`)
- Deployed hard runtime thread caps + mandatory 5-limit `run_guarded.py` (`--slots 2 --max-threads 256 --max-procs 64 --max-rss-mb 4096 --nice 10`, `TAUT_KOVA_JOBS=1`). Zero host crashes since deployment.

### §3.9 `taut-lean#23` Real-Kernel Soundness Binding Exposed a Stale `infer_cache` Bug (`a2f0204`)
- Formally binding `lean_kernel/` + `tolean_{decode,cache}` to `DefEqFragmentSpec.lean` immediately uncovered and closed a real stale `infer_cache` hit across `env_visible_limit`.

### §3.10 `taut-lean#24` Removing 197,041 Lines of Checked-In `.tolean` Exposed 5 Silent Live-Prelude Bitrot Regressions (`853e7fc`)
- Eliminating checked-in `.tolean` caches in favor of deterministic ~0.6s build-time generation (`S1 == S2` bit-exact) immediately exposed 5 silent live-prelude bitrot regressions plus a 16 KiB nondeterminism bug.

### §3.11 Architecture Discipline Negative Result: Rejecting `cpunion/wasmvm#226` (`+9,221` LOC) in Favor of `#227` (`+374` LOC)
- Rejecting a bloated duplicate backend (`#226`) in favor of canonical IR engineering (`#227`) achieved 96.0% smaller diff, better results across all 5 dimensions, and uncovered a pre-existing baseline P0 miscompilation on `sha256-clang.wasm`.

### §3.12 Idle-Thread Memory Reclamation (`taut#446`) & Zero-C Metal GPU + NoGIL `prange` (`pivot#26`)
- `taut-rt/zero_c` idle RSS dropped from `8,000 KiB -> <= 64 KiB` (`-99.2%`); `pivot#26` achieved **427×–1,716×** over CPython 3.14 in a `2.80 MiB` zero-C binary.

### §3.13 Fast 4-Stage `--spec-mutate` + AI-First Toolchain (`feat/ai-first-spec-lock-sig-fast-mutate`)
- **Empirical Sorting Weak-Spec Benchmark (`Arr2` High-MIR PCC + `taut-lean --strict` + `List[Int]` L0 container fallback)**:
  | Sorting Spec Case | Spec Strength | Non-Equiv Mutants | Killed | Equivalent (`omega`) | Survived (`WEAK SPEC`) | Key Caught Operators & Concrete Witness | Latency |
  |---|---|---:|---:|---:|---:|---|---:|
  | **Case 1 (`sort2_len_only`)** — safety + length only | `WEAK SPEC` | 6 | 0 | 1 (`cmp_gt_to_ge`) | **6** | `cond_negate`, `stmt_delete`, `elem_overwrite`, `noop_body` (`in=Arr2{2,1,2} -> orig={1,2,2} mut={2,1,2}/{0,2,2}`) | `51 ms` |
  | **Case 2 (`sort2_sorted_no_perm`)** — sorted + length, no permutation | `WEAK SPEC` | 6 | 3 (`cond_negate`, `noop_body`, `elem_ow_1`) | 1 (`cmp_gt_to_ge`) | **3** | `elem_overwrite` (`a.a0 = 0`: `orig={1,2,2} mut={0,2,2}`), `stmt_delete` (`{2,2,2}`/`{1,1,2}`) | `50 ms` |
  | **Case 3 (`sort2_strong`)** — sorted + length + sum + permutation | **`STRONG`** | 6 | **6 (`100%`)** | 1 (`cmp_gt_to_ge`) | **0** | All 6 non-equivalent mutants killed in µs by concrete probe; `cmp_gt_to_ge` proved equiv by batched `omega` | `49 ms` |
  | **`List[Int]` (`sort_list_weak`)** — `a[0] = a[1]; a[1] = tmp`, length only | `WEAK SPEC` | 7 | 0 | 0 | **>=3** | `cond_negate`, `stmt_delete`, `elem_overwrite` (`a[0] = 0`, `a.set(1, 0)`) with concrete `[2, 1]` witness | `<10 ms` |
- **Before vs After `-O2` Standalone `tautc-pure --spec-mutate` Speedup (Apples-to-Apples vs `origin/main@27c0628f`)**:
  - **4-function suite** (`clamp`, `abs_i64`, `safe_div`, `max_u8`; `22` mutants vs `19` baseline):
    - Baseline: `15,727.8 ms` -> New Cold (`lean_calls=1`): **`778.6 ms` (`20.20×` faster)** -> New Warm (Stage-4 cache): **`10.5 ms` (`1,493.3×` faster)**!
  - **8-function suite** (`+min_i64`, `clamp_zero`, `bounded_add`, `max3`; `44` mutants vs `36` baseline):
    - Baseline: `13,805.9 ms` -> New Cold (`lean_calls=1`): **`455.4 ms` (`30.31×` faster; `37.0×` per mutant!)** -> New Warm (Stage-4 cache): **`10.2 ms` (`1,357.9×` faster)**!
  - **Key engineering insight**: Pruning unused `taut_int_tdiv_*` lemmas from the combined batch preamble when Stage-1b concrete falsification already killed all division-bearing mutants shaved ~350 ms off every batch invocation.
- **Anti-Reward-Hacking `--lock-specs` (`E0795`)**:
  - Verified 2 positive controls (unchanged + heavy body refactor with local `assert` waypoints & reformatting -> exit `0`) and 6 fail-closed negative controls (weakened `ensures`, deleted `requires`, weakened `type ... where`, deleted function, injected `@allow`/`assume`, tampered `lock_sha256` -> all rejected with `E0795: SpecLockViolation`, `live=0`, `11.5 ms`).
- **Contract-Only Module Summary (`tautc-pure emit-sig`)**:
  - `packages/taut-compiler/driver` (19 non-test files, `79.0 ms`): **`717,913 B -> 44,580 B` (`16.10×` bytes, `-93.8%`)**, **`177,239 -> 11,939` approx tokens (`14.84×`, `-93.3%`)**.
  - `packages/taut-kernel` (18 non-test files, `62.1 ms`): **`569,799 B -> 69,652 B` (`8.18×` bytes, `-87.8%`)**, **`141,529 -> 20,493` approx tokens (`6.90×`, `-85.5%`)**.
- **Token-Minimal `--ai-json` (`taut-ai-diag-v1`)**:
  - `--verify-pcc` failure (`bug_div.taut`): `697 B` verbose human / `671 B` full JSON -> **`274 B`** single-line `--ai-json` (`-60.7%` vs verbose human, `-59.2%` vs standard JSON, 0 ANSI codes, includes concrete `cex: {"amount":"1","denom":"0"}`).
  - `--spec-mutate` failure (`weak_clamp.taut`): `1,622 B` (`703` tokens) full JSON / `754 B` human -> **`603 B` (`321` tokens)** `--ai-json` (`-62.8%` bytes / `-54.3%` tokens vs full JSON, `-20.0%` bytes vs human).

---

## 4. Reproducible Quantitative Snapshot (Verified Commit-Pinned Benchmarks)

| Domain / System | Commit / PR | Metric | Result | Comparison Baseline |
|---|---|---|---|---|
| **Taut Proof Coverage** | `taut@101c5d81` (`#450`) | 8 real-world benchmark modules | **`232/232 = 100.0%`** (`Auto=195, ExtLean=37, Needs=0`), default-ON `E0791` | Up from `61.5%` (`#445`) -> `63.0%` (`#446`) -> `94.7%` (`#449`) |
| **Taut Fast 4-Stage `--spec-mutate`** | `feat/ai-first-spec-lock-sig-fast-mutate` | 4-fn / 8-fn cold & warm latency + sorting weak-spec | **4-fn: `20.20×` cold (`778.6ms`), `1,493×` warm (`10.5ms`)**; **8-fn: `30.31×` cold (`455.4ms`), `1,358×` warm (`10.2ms`)**; 3/3 sorting cases | `origin/main@27c0628f` (`15.7s` 4-fn / `13.8s` 8-fn) |
| **Taut AI-First `emit-sig` & `--ai-json`** | `feat/ai-first-spec-lock-sig-fast-mutate` | Context compression (37 files) & diagnostic tokens | **`16.10×` driver (`14.84×` toks)**, **`8.18×` kernel (`6.90×` toks)**; **`-59%` to `-63%`** diag bytes | Full `.taut` source / verbose human & standard JSON |
| **Taut-Kernel Full Dogfood (Baseline)** | `taut@101c5d81` | All 18 production files (441 fns) | `44.7%` (`197/441`: `144` missing_ensures, `80` unproved_obl, `20` needs_inv) | In active push to `100.0%` |
| **Taut-Lean vs Lean 4.36.0** | `taut-lean@a2f0204` (`#23`) & `853e7fc` (`#24`) | Metatheory coverage / Speed / RSS / Size | **`23/26`** (`45/48`, `0` axioms; pushing `26/26`), **`1.34×–5.26×` faster**, **`4.2×–11.9×` lower RSS**, **`7.9 MB` vs `189.38 MB` (`23.6×` smaller)** | Official Lean 4.36.0 |
| **LLGo2 + Kova Thin-LTO** | `llgo2@d7baf3c` (`#61`) | `ALL_43_LANG` geomean / Incr compile / RSS | **`1.3394× Go`** (`0.9849× LLVM-LTO`), **`2.90s` vs `16.48s` (`5.7×` faster incr)**, **`-35%/-57%` RSS**, **`-140 KB` binary** | Go 1.27 & full-program `LLVM-LTO` |
| **Gantry Zero-Cost DWARF EH** | `gantry@7e3b052a` (`#50`) | Defer hot-path / `gcgort` under 4-burner contention | **`3.32×`** (`withSingleDefer`), **`4.80×`** (`withTwoDefers`), **`15×–48×`** (`gcgort.go` E-core saturation), 0 Go `setjmp`, 0 `sched_yield` | Prior SJLJ + `sched_yield` runtime |
| **Taut-WasmVM vs Go-WasmVM** | `taut-lang/wasmvm@32df50a` (`#17`) | CoreMark 1.0 / RSS / Binary / Tier-2 SIMD | **`53,557` vs `41,600 iter/s` (`+28.7%`)**, **`1.48×` lower RSS**, **`1.94 MiB` vs `17.11 MiB` (`8.83×` smaller)**, **`33/33` `v128` SIMD** | `cpunion/wasmvm` |
| **Pivot NoGIL + Metal GPU** | `pivot@77878475` (`#26`) | Compute kernels (FMA / Jacobi / Dot / Black-Scholes) | **`427×–1,716×` faster**, `2.80 MiB` binary, `0` C glue | CPython 3.14 / 3.14t |
| **Kova Formal Verification** | `kova@f8dc649` (`#76`) | Lean 4 / Z3 + Auto-TV / Pins / AOT | **`5,204/5,204` Lean 4 (`0 sorry`)**, **`432/432` Z3+Auto-TV**, **`235/235` pins**, **`445/445` AOT (`live=0`)** | Self-consistent baseline |

---

## 5. Pending Entries (To Be Appended Automatically on Completion)

- [ ] `taut-kernel` 18/18 files `44.7% -> 100.0%` full-coverage empirical case study (verifier-rule yield vs handwritten-spec yield, anti-Goodhart audit).
- [x] Fast 4-stage `--spec-mutate` (`20×–30×` cold / `>1,350×` warm) + container/statement operators (`cond_negate`, `stmt_delete`, `elem_overwrite`) + canonical 3-case sorting weak-spec benchmark (§3.13).
- [x] AI-first `--lock-specs` (`E0795`), `tautc-pure emit-sig` (`8.2×–16.1×` context compression), and `--ai-json` (`-59%` to `-63%` diag bytes) (§3.13).
- [x] Sync this living ledger into Git at `docs/research/paper-evidence-ledger.md`.
- [ ] `taut-lean` `23/26 -> 26/26` (`48/48 = 100%`) full ecosystem metatheory completeness results.
- [ ] `llgo2` Phase B3 frontend retirement (`-800+` LOC) + Kova `.ksm` precise GC StackMap vs full-program `LLVM-LTO` (`> 1.00×` crossover study).
- [ ] `gantry#50` 4-OS CI final confirmation & MIR Coro `C-1`/`C-2` frame-compression study.
