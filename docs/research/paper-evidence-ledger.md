# Taut Ecosystem — Living Research, Design Debate & Engineering Evidence Ledger (Paper Archive)

> **Purpose**: Permanent, commit-grounded archive of (1) core research questions & design debates raised during development, (2) real-world compiler/verifier/runtime/concurrency defects encountered and resolved via FTDD, (3) negative results and rejected architectures, and (4) reproducible quantitative benchmarks — structured for future academic papers (POPL / PLDI / OOPSLA / CAV / SOSP / ASPLOS / ITP).
>
> **Living Archive Protocol**: Every major architectural decision, non-trivial defect, formal soundness gap, or rejected approach across `taut`, `kova`, `taut-lean`, `gantry`, `pivot`, `keel`, `carve`, `taut-kit`, `wasmvm`, and `llgo2` MUST be appended here (and synced to `taut/docs/research/paper-evidence-ledger.md` in Git) with exact commit SHAs, PR numbers, root causes, formal invariants, and empirical measurements.
>
> **Snapshot Date**: 2026-12-22 (211 consecutive all-platform green cross-repo PRs merged).

---

## 1. Candidate Paper Tracks & Thesis Map

| Track | Target Venues | Core Thesis | Primary Evidence Sections |
|---|---|---|---|
| **Paper A — Program-as-Proof & Anti-Goodhart Full Coverage** | POPL / OOPSLA / PLDI | Ordinary imperative-looking MVS programs can serve directly as proofs via a Pre-RC `High-MIR` Proof-Carrying Core, default-ON 100% proof coverage, and specification mutation testing (`--spec-mutate`) with equivalent-mutant filtering (`omega`) to prevent weak/vacuous green builds. | §2.1, §2.2, §2.3, §3.1, §3.2, §4.1 |
| **Paper B — Zero-Rust Self-Hosting & Multi-IR Boundary Soundness** | PLDI / CC / OOPSLA | Multi-layer compiler stacks fail primarily at **IR-to-IR semantic boundaries**, not inside proof kernels. Documenting 7 independently reproduced cross-boundary miscompilations (including `GatePassed` programs miscompiled downstream) and closing them via `VerifiedHir`, Pre-RC `High-MIR`, genuine `S2 -> S3` DDC bootstrap, and `taut-lang/taut-stage0` isolation. | §2.4, §3.3, §3.4, §4.2 |
| **Paper C — Kova: Verified Multi-Target Native Backend vs LLVM** | PLDI / CGO / CAV | A small Pure-Taut backend with Acyclic E-Graph (`AEGraph`) + Alive2-style automated translation validation (`--verify-opt`), Thin-LTO, and portable ISA lowering can rival/beat `LLVM-LTO` while slashing compile latency, peak RSS, and TCB size. | §2.5, §3.5, §3.6, §4.3 |
| **Paper D — Stackless Colorless Coroutines, Zero-Cost DWARF EH & Concurrency FTDD** | OOPSLA / SOSP / ASPLOS | Go-style colorless concurrency with precise GC favors MIR-level lazy-frame coroutine lowering (`mir/coro/`) over `llvm.coro.*`; retiring SJLJ for zero-cost DWARF EH + exact `HasCCallback` cold C-fences yields 3.3×–4.8× defer speedups, while FTDD model checking exposes hidden runtime deadlocks & OS scheduler starvation (`swtch_pri(0)`). | §2.6, §3.7, §3.8, §4.4 |
| **Paper E — Fast Independent Proof Checking (`taut-lean`) & Real-Kernel Soundness Binding** | ITP / CPP / CAV | Rather than full-kernel self-verification (where Rocq4All suffers 18–33× slowdown / timeouts), a native Pure-Taut checker (`taut-lean`) with build-time generated zero-axiom preludes and slice-by-slice real-kernel soundness bindings achieves 1.3×–5.3× speedup, 4×–12× lower RSS, and 23.6× smaller binaries than Lean 4.36.0. | §2.7, §3.9, §3.10, §4.5 |
| **Paper F — Multi-Language Ecosystem Empirical Case Studies (Pivot NoGIL/GPU & WasmVM)** | OOPSLA / CGO / PPoPP | Showing architecture right-sizing (rejecting bloated duplicate backends in favor of canonical IR paths) and zero-C Pure-Taut Metal GPU + NoGIL `prange` SIMD achieving 427×–1,716× over CPython 3.14 and beating external Wasm runtimes. | §3.11, §3.12, §4.6 |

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
  - **Key Principle (Compactness / Tightness)**: Every live statement/comparison/write in an implementation reflects programmer intent. If an automated single-point mutant changes observable semantics (confirmed non-equivalent by Lean `omega` equivalent-mutant filter) yet the original proof still passes (`MutSurvivedWeakSpec`), then either the code is dead or **the proof/specification is demonstrably too weak (`WEAK SPEC`)**.
  - **Sorting Case Study**:
    - *Proved only safety + `len(out) == len(xs)` (missing sortedness)*: Caught automatically TODAY by `CondNegate` (flipping `if a[j] > a[j+1]` into descending order) and `BoundaryFlip` (`packages/taut-kernel/spec_mutate.taut` + `packages/taut-compiler/driver/pcc_xverify.taut`).
    - *Proved sortedness + length, missing permutation (`is_permutation`)*: Caught automatically once we add 2 container/statement mutation operators — `StmtDelete` (skip swap/write) and `ElementOverwrite` (overwrite assigned element with constant `0`, producing a trivially sorted all-zero array that survives a permutation-free spec!).
    - *Implemented stable sort (`>` vs `>=`) without stability spec*: Caught by `BoundaryFlip` (`>` -> `>=`) on payload-carrying records.
    - *Both implementation and spec omit a requirement*: Requires canonical Spec Traits or `--diff-oracle`.
  - **Approved Next Step**: Add `StmtDelete` + `ElementOverwrite` to `spec_mutate.taut`, surface `SpecStrength` (`STRONG / PARTIAL / WEAK SPEC`) alongside `--proof-coverage`, and add opt-in `--require-strong-specs`.

### §2.3b "Is detecting weak proofs (`--spec-mutate`) slow? How do we achieve extreme speed, compare with Rattle, optimize Taut for 100% effective formalization, and rethink PL design for AI-first programming?"
- **Questions Raised (2026-12-22)**:
  1. Is `--spec-mutate` slow in practice, and how do we make weak-spec detection near-instant?
  2. How does Rattle (`anthropics/rattle` / `AnTT` / `x86-model`) compare with Taut across formal capability, proof ergonomics, and verification terminus?
  3. Under our upgraded goal of **100% effective formalization** (not vacuous 100%), what language-level improvements does Taut itself need?
  4. If the primary programmer shifts from human developers to AI agents, how should PL and toolchain design change for **extreme efficiency**?
- **Engineering & Research Analysis**:
  1. **Why `--spec-mutate` is currently slower than necessary — and the 4-step 20×–100× speedup architecture**:
     - Current bottleneck in `packages/taut-compiler/driver/pcc_xverify.taut`: (a) source-string mutation re-parses and re-verifies the entire file for every mutant, and (b) spawns one `taut-lean --strict` subprocess per surviving mutant for `omega` equivalence checking.
     - **4-Stage Fast Funnel**:
       1. *In-memory single-function `High-MIR` mutation* (0 re-parse, 0 re-check of untouched functions, reuse precomputed callee summaries -> `1–5 ms/fn`).
       2. *Microsecond concrete/boundary falsification pre-filter*: evaluate 16 boundary inputs on `orig(x)` vs `mut(x)`; a single witness `orig(x) != mut(x)` immediately proves non-equivalence in `<0.1 ms`, bypassing Lean `omega` for ~95% of real weak-spec mutants!
       3. *Batched single-invocation `taut-lean --strict`* only for the rare survivors that concrete sampling didn't distinguish.
       4. *Content-addressed cache* keyed by `(fn_body_hash, contract_hash, callee_summary_hash)` so unchanged functions cost `0 ms` (inner AI loop checks only edited functions in `<50 ms`; CI runs full sweep).
  2. **Rattle vs Taut Calibration (Grounded in `taut-lean/docs/research/rattle-vs-taut-2026-12-19/README.md` + `2026-12-22` Main)**:
     - *Where Rattle leads*: End-to-end **MIR -> optimizing backend -> x86-64 Linux process observable stdout/exit** refinement theorem (`x86-model` boots Linux/Doom), return-value `&mut` end-of-borrow specs (`^x`), and AnTT's declaration-level **expanded-body dependency tracking** (`antt-core --show`). Caveats: frontend->MIR & C FFI remain in TCB, x86-64 Linux userspace only, unmaintained research preview, heavy 5:1 proof-to-code bloat (`exprc`: 712 impl / 513 spec / 3,573 `.antt` proof LOC + manual `twin` mirror functions).
     - *Where Taut leads*: Unified **Program-as-Proof** under MVS (`0` parallel proof language, `D-78` 35-keyword freeze, no manual `twin` mirror functions), default-ON 100% proof coverage (`E0791`), **active weak-spec detection** (`@verify.unique_result`, `--audit-specs --probe-degenerate`, `--spec-mutate` + `omega`), `@verify.model_check` (DPOR + WF/SF fairness + `leads_to`), and 4-platform production ecosystem (`macOS/Linux/Win × ARM64/x86_64 + Wasm32 + RV64 + Xtensa`).
     - *Strategic priority*: Keep Taut's unified MVS ergonomics + anti-weak-spec tooling; adopt AnTT's expanded-body dependency accounting and push Kova's verified lowering toward object/machine-code refinement theorems.
  3. **5 Language-Level Upgrades for "100% Effective Formalization" (No Keyword Bloat)**:
     - *Transparent pure functions (`@verify.transparent` / auto-transparent acyclic expression helpers)*: eliminates the `59%` (`144/244`) `missing_ensures` boilerplate seen in `taut-kernel` dogfood while providing *exact* definitional specs instead of weak handwritten `ensures`.
     - *First-class standard container `View` + reusable semantic spec predicates/traits*: `List.view() -> GhostSeq`, `Map.view() -> GhostMap[K, Option[V]]`, `Set.view() -> GhostSet` + `is_sorted()`, `is_permutation_of()` so strong functional specs take 2 lines.
     - *Dual determinism contracts*: `@verify.unique_result` for deterministic algorithms vs `PermittedSet -> Exact` relational invariants for allocators/schedulers/distributed protocols.
     - *Disjoint sub-slice framing in MVS*: static non-overlapping `arr[0..mid]` vs `arr[mid..n]` exclusivity without Rust lifetime annotations, unblocking divide-and-conquer in-place algorithms (quicksort, mergesort, parallel `prange`).
     - *Expanded-dependency proof bills*: tamper-evident receipt reporting `(Safety%, SpecStrength/kill%, Endpoint, Axioms, ExpandedDeps)`.
  4. **Human-First vs AI-First Language Design for Extreme Efficiency (Candidate Paper G / Vision Section)**:
     - *Shifted bottlenecks*: AI bottlenecks are **context token bandwidth**, **verify-repair loop latency (`<50 ms` vs `20 s` = 400× search throughput)**, **Pass@1 syntactic entropy**, and **reward hacking (weakening specs/tests to get green)**.
     - *6 Concrete AI-First Design Shifts*:
       1. **Strict Single Canonical Syntax** (zero legacy aliases, zero implicit coercions/control flow -> minimal token entropy, higher `Pass@1`).
       2. **Contract-Only Module Summaries (`.taut.sig` / KSUM)** (`requires`/`ensures`/`Reads`/`Writes`/effects at public boundaries -> **10×–20× context compression**: AI reads 5% interface tokens instead of 95% implementation bodies).
       3. **Compiler-Native Anti-Reward-Hacking**: default-ON 100% coverage (`E0791`) + SHA-256 stamped opt-outs + `--spec-mutate` kill-rate gate + **`--lock-specs` mode** (cryptographically pins `requires`/`ensures` hashes while AI iterates on function bodies, physically preventing AI from weakening specs!).
       4. **Token-Minimal Structured Diagnostics**: compact JSON with `NodeId`, exact failing obligation formula, minimal concrete counterexample assignment, and candidate missing precond/invariant (cutting repair loops from ~5 turns to 1–2 turns and saving 60%–80% diagnostic tokens).
       5. **High-Frequency Local `assert` Waypoints + `<50 ms` Incremental Check**: AI excels at searching lightweight local `assert` hints when verification responds in tens of milliseconds, outperforming complex black-box proof tactic scripts.
       6. **Inspectable Hygienic Metaprogramming (`quote` + `expand`)**: transparent AST expansion preserves contracts and types visibly for AI reasoning (eliminating opaque string-template macros).
     - *Convergence Principle*: Keep private helpers zero-friction (auto-inferred / transparent) while enforcing strict contracts + `--lock-specs` + `--spec-mutate` at public boundaries — simultaneously optimal for human architects and extreme-throughput AI coding agents.

### §2.3c "For AI-First Programming: Explicit Lifetime Annotations (Rust / Rattle) vs Mutable Value Semantics (Taut MVS + Perceus CoW/RC)"
- **Question Raised (2026-12-22)**: If AI agents are the primary programmers, how do explicit lifetime annotations (`&'a T`, `&'a mut T`) compare against Taut's MVS (`inout` + Perceus CoW/RC + `@linear`)?
- **Debunking the Common Fallacy**:
  - A widespread assumption claims "lifetimes only hurt humans because humans dislike typing `'a`; AI doesn't mind verbose types."
  - In reality, lifetimes hit **two core LLM bottlenecks**:
    1. *Viral cross-file signature propagation*: changing a single struct field from owned to borrowed ripples `'a`/`'b` bounds across dozens of call-site signatures and traits, blowing up context windows and multi-file edit cost.
    2. *Borrow-checker local optima*: wrong initial data-structure choices (graphs, AST cross-refs, self-referential caches) trap AI agents in 6–10 turn repair loops (`'a` -> `Rc<RefCell>` -> `.clone()`), burning tokens and degrading architecture.
- **Balanced 7-Axis Trade-off (Honest Strengths & Real Weaknesses)**:
  - **Where MVS decisively beats lifetimes for AI**:
    1. *Pass@1 & repair turns*: No struct-level lifetime parameters; `inout` is strictly call-scoped and non-escaping.
    2. *Refactoring locality & `.taut.sig` token compression*: Public interfaces expose logical values + `inout`/`Reads`/`Writes` without leaking storage ownership across module boundaries.
    3. *Formal proof simplicity*: Pure mathematical value semantics (no prophecy variables `^x` for returned `&mut`, no lifetime subtyping, no separation-logic heap plumbing for ordinary code) — the structural enabler behind Taut's 95%–100% auto-verification coverage.
  - **Where explicit lifetimes genuinely beat plain MVS (even for AI!)**:
    1. *Static performance predictability (silent CoW/RC risk)*: In Rust, `.clone()` and `Arc` are explicit; in plain MVS, an accidental extra alias silently triggers `O(N)` CoW cloning or RC traffic (empirically measured in our own `tautc-pure`: **67.5% of `BL` calls (`75,834/112,355`) were Perceus RC/CoW/alloc** before cross-fn `UniqueInout` optimization!). AI cannot visually infer hidden RC refcounts.
    2. *Zero-copy nested views & bare-metal kernels (`keel`)*: `&'a [u8]` parses with 0 RC header and 0 heap overhead.
    3. *Thinner backend TCB*: Lifetimes check aliasing upfront in the frontend, whereas MVS shifts value-independence soundness onto MIR->Perceus RC/CoW lowering (evidenced by the 2026-12-21 `b = a; a.value = 42` bug that reported `GatePassed` yet mutated `b`).
- **Pareto-Optimal Synthesis for Taut (Zero Viral `'a`, Rust-Grade Perf Determinism)**:
  1. **Compile-time `@mem.no_cow` / `@mem.unique` hot-path contracts** (paired with existing `@mem.no_heap`): fail compilation and pinpoint the exact aliasing line whenever static uniqueness (`UniqueInout`) cannot prove zero CoW cloning — preventing AI from writing "proved-correct yet 5× slower" silent-CoW code!
  2. **Scoped non-escaping views & disjoint sub-slice framing** (Swift `borrowing`/`Span`-style parameter/block scopes, never storable viral struct lifetimes): covers 95% of zero-copy parsing, divide-and-conquer sort, and parallel `prange` with zero `'a` annotation entropy.
  3. **Mechanize MVS-to-Perceus RC/CoW refinement (`D-82` Slice 5) + cross-function `UniqueInout`/borrow elimination**: closes the backend TCB gap and eliminates the 67.5% RC call overhead.
- **Quantitative Runtime Overhead Breakdown (MVS+Perceus vs Rust Lifetimes, 2026-12-22)**:
  - Overhead is NOT a single constant — it polarizes sharply by workload class and compiler optimization maturity:
    - *Numeric / Array / SIMD / In-Place Loops*: **~0%** (often **0%–15% faster than Rust** when Taut's static proofs elide bounds checks; 11/16 benchmarks beat Rust in our 2026-12-13 study).
    - *Single-Writer Containers (`List.push`, `Map.set`, in-place sort)*: **2%–8%** with hoisted CoW checks + non-atomic thread-local RC (`15%–35%` before optimization).
    - *Compiler / AST / Tree / String-Heavy Workloads*: **5%–18%** with mature Perceus borrow inference + reuse + POD unboxing; **50%–200% (`1.5×–3.0×` slower)** before cross-function optimization — directly measured in `tautc-pure` (**67.5% `BL` calls = `75,834/112,355`**, `7,105` CoW clones) and `taut-lean` (**69.8% `BL` calls**), representing our single largest `1.8×–3.0×` speedup & `25%–35%` code-size opportunity!
    - *Multi-Threaded Read-Only Shared Objects*: **~0%–5%** with frozen/immortal RC bit (skipping atomic inc/dec), vs **30%–300%** slowdown if naive atomic RC causes cache-line bouncing.
    - *Accidental Alias Pathological CoW*: **$O(1) \to O(N)$ (`10×–1,000×` cliff)** without static guards — completely prevented at compile time by `@mem.no_cow`.
- **Can `rustc`/LLVM Optimize Back Where Taut Beats Rust? (Honest Structural Separation, 2026-12-22)**:
  - **YES (Rust/LLVM CAN tie or win)**: trivial counted loops (`0..n` / iterators via LLVM SCEV), standard scalar/SIMD math where no hidden domain invariant is required.
  - **NO — structurally unreachable by `rustc` WITHOUT either `unsafe` (sacrificing safety) or adopting refinement types/contracts into the language**:
    1. *Data-dependent & cross-function bounds (`weights[edge.dst]` where `edge.dst < num_nodes`)*: `usize` erases relational bounds across struct fields/function calls; LLVM cannot elide bounds checks safely.
    2. *`nsw` signed-overflow, non-zero division, & `Finite[Float64]`*: Rust release wraps silently (preventing safe `nsw` on `i32` loop IVs), must keep div-by-zero / `INT_MIN/-1` traps, and must preserve IEEE `NaN` branches; Taut proves these statically and feeds `nsw`/non-zero/`Finite` directly to codegen (`fminnm`/`fmaxnm`, SIMD vectorization) with zero `unsafe`.
    3. *Dead panic-path elimination & I-Cache/inlining cascade*: Proving safety eliminates cold panic blocks/landing pads, shrinking hot functions so more fit in inline budgets and L1I cache.
    4. *Semantic `pure` & field-level `Reads`/`Writes` frames without `UnsafeCell` escape hatches*: Rust `&T` permits interior mutability; Taut's `pure` + `FnFrameSummary` unlocks sound cross-module hoisting/CSE/LICM.
  - **Actionable Takeaway**: Taut's durable moat requires BOTH (a) eliminating the 67.5% RC overhead (`T-A1/A2` + `@mem.no_cow`) AND (b) piping `VerifiedHir` proof facts (`bounds`, `nsw`, `non-zero`, `Finite`, `Reads`/`Writes`, `nounwind`) directly into Kova IR (`T-B`).

### §2.3d "Counterfactual Thought Experiment: If Users Are AI, Would Replacing MVS with Explicit Lifetimes Unlock Extreme Runtime Performance?"
- **Question Raised (2026-12-22)**: Keeping all other syntax and formal capabilities unchanged, if we switch users from humans to AI and *replace* MVS with Rust-style explicit lifetime annotations, does that unlock extreme runtime performance?
- **Verdict**: **No — net negative for both AI productivity and effective formalization, with only a narrow theoretical ceiling gain that can be captured without replacing MVS.**
- **Theoretical Ceiling Gain vs Reality**:
  - *Best-case theoretical gain over mature optimized MVS*: **+0%** on numeric/SIMD/GPU loops; **+2%–10%** on general systems/compiler workloads; **+15%–50%** strictly in 3 niche regimes (zero-copy nested struct views like `Header<'a> { host: &'a str }`, multi-threaded read-only fine-grained graphs without frozen RC, and ultra-compact zero-header MCU/bare-metal layouts).
  - *Three Counter-Intuitive Regressions Under AI + 100% Formalization*:
    1. **AI Borrow-Checker Escape Reflex**: Faced with borrow errors, AI defaults to `.clone()`, `to_owned()`, and `Arc<Mutex<T>>` to turn builds green — often producing *worse* real-world performance than MVS + compiler borrow inference + `@mem.no_cow`!
    2. **Collapse of Auto-Formalization Coverage**: Replacing value independence with storable/returnable `&'a mut T` immediately forces **prophecy variables (`^x`)** or **separation logic** into the verifier (as seen in Creusot/Rattle's 5:1 proof-to-code ratio), sacrificing the very formal proof facts (`bounds`, `nsw`, `Finite`, `Reads/Writes`) that yield **10%–20%** zero-`unsafe` backend wins — losing more performance than the 2%–8% RC overhead saved!
    3. **Context Bloat**: Viral `'a` signatures leak storage ownership into `.taut.sig` interfaces, destroying local refactoring.
- **Optimal Synthesis ("Keep MVS, Add Scoped Zero-Copy Escape Hatches")**:
  - Retain MVS + `T-A1/A2` (`UniqueInout` / borrow inference / POD unboxing) + `@mem.no_cow` for 95% of code, and capture the remaining 5% zero-copy/multi-core ceiling via **(a) non-escaping `Span[T]`/`BytesView` (Swift `~Escapable`-style, 0 RC header, 0 viral struct `'a`), (b) immutable frozen `Arena` regions (0 atomic RC, 0 cache-line bouncing), and (c) disjoint sub-slice framing**.

### §2.3e "MVS Optimization Literature Audit (Swift/Mojo/Swiftlet/Futhark/Koka FIP/Hylo), Real `Span.from_bytes` Soundness Gap & 3-Arm Controlled Study Design"
- **Calibrated Prior Art (Strictly Bounded by Published Evidence, 2026-12-22)**:
  - **Swift (Apple TrueType Interpreter Migration)**: Early port spent ~20% runtime copying C data into Swift values; switching to lifetime-constrained projection views & borrowed `Span` eliminated copies and the final Swift rewrite averaged **13% faster than C**. Important discipline: those two numbers measure different scopes (cannot be subtracted) and show *how interface contracts change what the compiler can eliminate*, NOT a universal MVS upper bound.
  - **Swiftlet (OOPSLA/PLDI MVS subset study, §7)**: Benchmarked 1,344 synthetic programs + 5 microbenchmarks across Swiftlet, Swift (`-Ounchecked`), C++ (restricted cross-fn `&mut`), and Scala; Swift led most synthetic cases while C++ led write-intensive cases — validates CoW + local in-place competitiveness on nested arrays/structs, not universal distance to hand-tuned borrow code.
  - **Futhark (Uniqueness Types)**: Proves that for *in-place array updates* (`O(1)` scalar update without cloning), **consumption/uniqueness alone suffices** — no general lifetime parameters required.
  - **Koka (`Perceus` PLDI 2021 & `FP²` FIP) vs Lean 4 (`Counting Immutable Beans` IFL 2019)**: Separate attributions! Koka's ~10% vs `std::map` is on a specific tree-insertion benchmark; **Koka FIP** proves a formal resource bound (**zero heap alloc, zero heap free, constant stack space**) under FIP rules + unique input (allocations hit bottom, though CPU cycles still admit optimization).
  - **Mojo (`Origin` + explicit `^` move + default read borrow)**: Demonstrates coexistence of default value semantics, explicit ownership transfer, and origin-carrying returned references (`first(xs)`), without published head-to-head deltas against equally optimized pure MVS.
  - **Hylo (Correction to earlier draft!)**: Hylo's specification DOES define **stored projections** (tuples/product types capturing projections at construction) and illustrates **compiler-tracked provenance without mandatory Rust `'a` syntax** — whether current Hylo handles cross-library `Header` remains an empirical interface test.
- **Concrete Local Taut Codebase Finding & 3-Point Peer-Review Calibration**:
  1. **Live Soundness Gap Verified in `std/mem/span.taut:40-52`**: `Span[UInt8].from_bytes(b Bytes)` is a *non-`unsafe`* `pub fn` calling `unsafe { bytes_ptr(b) }`, with safety guaranteed ONLY by a doc comment (*"The caller must keep `b` alive and unmutated"*), while `ensures` checks only `result.len == bytes_len(b)`. Upgrading this comment into a cross-module compiler-checked **byte-view borrow contract** (rejecting buffer overwrite/drop before last read of `header.host`, permitting immediate reuse after last read) directly fixes a real soundness hole while avoiding deep-vs-shallow immutability ambiguity of generic `Span[T]` containing interior mutability!
  2. **`@mem.no_cow` / `@mem.fip` Already Exist (`std/mem/mem.taut:1-20`) — AND Have a Bypass Counterexample**: `std/mem/mem.taut` already declares `@mem.no_heap`, `@mem.arena`, `@mem.fip`, `@mem.no_cow`, `@mem.borrow`, `@mem.consume` (partially runtime-trapped for dynamic CoW). Crucially, **`@mem.no_heap + @mem.no_cow` STILL allows a valid bypass**: copying `host` byte-by-byte into a caller-preallocated buffer (0 heap allocs, 0 CoW, yet 100% payload copy!). True zero-copy parsers therefore need **two orthogonal checkable properties**: (a) *Provenance* (returned spans lie inside the original input buffer range), and (b) *Zero Payload Copy* (0 input payload bytes written to temp/destination buffers on the success path; reading bytes and copying `(ptr, len)` fat-pointer descriptors do not count).
  3. **Two-Axis Problem Decomposition & Publication-Grade 3-Arm Experiment**:
     - *Axis 1 ("Old value consumed -> O(1) in-place update?")*: Solved via uniqueness/consumption (`@mem.fip`, `@mem.consume`, static `@mem.no_cow`, `UniqueInout` — Futhark/Koka FIP).
     - *Axis 2 ("Cross-module zero-copy view outliving the call?")*: Solved via storable read-only provenance views (`Header` borrowing `buf`, starting with byte views over `Span[UInt8]`, compiler-tracked origin without requiring viral `'a`).
     - **3-Arm Controlled Benchmark (HTTP Parse + Route under identical layout & zero-copy cost contract)**:
       - Arm ①: Best current MVS (`buf` + `(host_range, path_range)` offsets)
       - Arm ②: MVS + storable read-only borrow views (`parse(buf) -> Header`)
       - Arm ③: Ownership-transfer & borrowing by default
       - *① vs ②* isolates the value of cross-library verifiable zero-copy views (even if generated hot-path code is identical, static rejection of premature buffer reuse across independent compilation units is already a decisive win); *② vs ③* isolates any true residual performance gain of replacing MVS as the default model.
- **Concrete 5-Step Compiler Implementation Blueprint (v2 — Peer-Review Revised & Source-Grounded in `std/io/io.taut` & `mir/perceus_rc.taut`)**:
  - *Review catches integrated*:
    1. **Canonical first acceptance target**: Existing `std/io/io.taut` `Cursor.as_span()` (L280–288: empty branch + non-zero `self.pos` `subspan`) & `SpanCursor` (L309–324: mutable `pos` field wrapping borrowed `Span[UInt8]`), plus cross-module `parse_http(buf) -> Result[Header, ParseErr]`. Adding `@mem.view` to existing `Span` propagates to `SpanCursor` (like Swift SE-0446 `~Escapable`), requiring a full caller compatibility audit rather than claiming "zero compat impact."
    2. **Three orthogonal contracts strictly separated** (verified via `rustc 1.100.0` `fn label<'a>(_buf: &'a [u8]) -> &'a [u8] { b"GET" }`):
       - *(a) Validity / lifetime safety*: view readable throughout borrow window (permits `Span.empty()` / static `b"GET"`).
       - *(b) Interval snapshot provenance*: verifier-only `(owner, offset, len)` proving `view[i] == snapshot(owner)[offset + i]` and `subspan(lo, n) => offset + lo` (fixing `s[i] == buf[i]` bug when `self.pos > 0`).
       - *(c) Zero payload copy*: **split out to Milestone 2** — `FnFrameSummary.writes == ∅` is neither sufficient (misses local scratch copies) nor necessary (rejects cursor `self.pos += n` updates); requires dedicated payload-copy event & interprocedural summary.
    3. **3-State Origin Lattice (Fail-Closed)**: `StaticOrEmpty | Borrowed(roots) | Unknown` — `Unknown` (missing/stale interface or unannotated `from_raw`) MUST NEVER collapse to `∅` and pass `∅ ⊆ {buf}`. Explicitly distinguish **borrowing an owner's storage** (`from_bytes(b)`) from **propagating an input view's underlying origin** (`subspan(self)`, `SpanCursor.new(data)`), preventing false `DanglingViewReturn` on local intermediate `full` in `Cursor.as_span()`.
    4. **Operation-Spanning Overlap Check + Reuse Existing `perceus_rc.taut` `BorrowEdge` (`DEF-134`)**: Check `ActiveViewsDuring(op) = ReadViewsIn(op) ∪ LiveViewsAfter(op)` so `foo(view, inout buf)` is rejected during the call while reuse is allowed immediately after the last use of all derived views on that control-flow path. Wire calls, struct fields, enum payloads, and branch merges into existing `RcPlan.borrow_edges` (`perceus_extend_liveness`, already Lean-proved in `MirMetatheory.lean#thm_def134_extend_liveness_monotone`) and verify post-opt MIR keeps owner alive.
    5. **True Separate-Compilation Verification & Accurate Rust Comparison**: Downstream callers must verify strictly from artifact-bound verified interface metadata without seeing upstream source bodies (not merely printed `.taut.sig` text). Also corrected Rust `Pair<'a, 'b>` comparison via `rustc 1.100.0`: field-level early thaw requires destructuring `let (x, y)` (direct `p.x.len(); mutate(a); p.y.len()` is rejected with `E0502`). Dropped unmeasured "10%/90%" and "500–700 LOC" estimates.
  - **Frozen v1 Normative Spec (Final Sign-Off, 2026-12-22)**:
    - *Frozen spellings*: `@mem.view` (type carrying borrowed views; own value fields like `SpanCursor.pos` remain mutable) & `@mem.borrows(buf)` (**single-origin only in v1**, named parameter or `self`; explicitly documented alongside existing `@mem.borrow` for linear params).
    - *Generic `Span[T]` vs Byte Snapshot separation*: Preserve generic `record Span[T]` and `impl[T] Span[T] subspan` (`ADR-0008`); apply `@mem.view` escape/validity rules cleanly to `Span[T]` (with full caller compat audit) while scoping interval-snapshot proofs strictly to `Span[UInt8]` in v1.
    - *Hybrid-view fail-closed*: Conservatively reject deriving an owner-borrow from an owned field inside a `@mem.view` param; defer multi-origin `@mem.borrows(a, b)` until merge semantics are formalized.
    - *Diagnostic codes*: Allocate fresh unused codes at implementation time (`E0825` is already assigned to `@static_global var` in `docs/diagnostic-codes.txt:106` & `docs/DECISIONS.md:399`).
    - *Canonical v1 pass/fail acceptance*: Separate-compilation caller reading ONLY verified interface accepts `first_byte_view` + `read_then_clear` (`let first = s.get_byte(0); buf.set(0, 0u8); first`), rejects moving `buf.set(0, 0u8)` before `s.get_byte(0)`, and handles `Span.from_bytes -> subspan -> Cursor.as_span -> SpanCursor` + `parse_http -> Header` with post-opt MIR keeping the owner alive via `BorrowEdge`.
  - **Deferred Items Follow-Up Roadmap (Milestone 2 -> Milestone 3 -> Evidence-Gated Non-Goals)**:
    - *Milestone 2A (Zero Payload Copy Cost Contract)*: Define explicit payload-write events (byte-wise loop writes & bulk `memcpy` into temp/output buffers) + interprocedural summary, explicitly permitting cursor/counter updates (`self.pos += n`) and `(ptr, len)` descriptor copies.
    - *Milestone 2B (3-Arm HTTP Empirical Study)*: Run controlled ① MVS offsets vs ② MVS + read-only views vs ③ ownership+borrow benchmark under identical layout & zero-payload-copy contracts (data-driven gate for all deeper ownership proposals + paper centerpiece).
    - *Milestone 2C (Multi-Origin & Hybrid `@mem.view`)*: Add `@mem.borrows(a, b)`, destructuring-aware field-origin separation, and path-level `@mem.borrows(self.data)` to distinguish borrowing an owned field from propagating an inherited view origin.
    - *Milestone 3A (Generic `Span[T]` Snapshot Proofs)*: Extend interval-snapshot semantics beyond `UInt8` to any pure/immutable value `T` (excluding interior-mutability types like `Atomic`/`Mutex`/raw handles).
    - *Milestone 3B (Scoped Local View Buffers, Demand-Driven)*: Keep ordinary `List[T]` 100% pure MVS; if multi-header batch parsing demonstrates real need, add a scoped `@mem.view` buffer/slice (`ViewBuf[Header]`) without polluting `List[T]` with `'a`.
    - *Evidence-Gated Deferral (Storable `&'a mut T` & HRTB `for<'a> Fn`)*: Deliberately kept out of roadmap; mutable splits handled by `inout` + disjoint sub-slice framing (`arr[lo..mid]` vs `arr[mid..hi]`) unless Milestone 2B or `keel`/`gantry`/`taut-compiler` exposes an unsolvable bottleneck.

### §2.4 "Is Lean 4 the strongest/most complete formal foundation, or are Coq/Rocq, HOL4/CakeML, Dafny, TLA+, or AnTT strictly better?"
- **Debate & Empirical Calibration (Synthesized from 2 external critiques + local repo audits)**:
  - **No single tool dominates all 6 dimensions** (mathematical expressiveness, proof automation/SMT, concurrent weak-memory separation logic, temporal/liveness model checking, machine-code refinement/TCB size, and kernel self-verification).
  - **Corrected Outdated Baseline (2026)**: Claims that "Lean can only reason about single programs/traces and lacks concurrency logic or model checking" are **outdated**:
    - **Veil (NUS VERSE Lab)**: Concrete & symbolic model checking (`#model_check`, `#temporal_check`), CEGAR invariant synthesis, and LTL liveness inside Lean 4.
    - **Iris in Lean (arXiv:2609.24252, 2026-09)**: Core Iris + Iris Proof Mode + Diaframe variant in Lean 4 (though Rocq/Coq remains more mature for ARMv8/x86 weak-memory `iGPS`/`iRSL`).
    - **Rattle / AnTT Lean x86-64 model**: Executable Lean x86-64/Linux semantics + small certified backend (frontend lowering remains in TCB).
  - **Evaluated Alternatives**:
    - *Coq/Rocq*: Mature Iris/CompCert/VST ecosystem; Rocq4All full-kernel self-verification was empirically benchmarked (`taut-lean/docs/research/rocq4all-vs-taut-2026-12-19/README.md`) — 18–33× slower in `safe` mode and timed out on Mathlib (`59,567/818,738` at 60s), so **slice-by-slice real-kernel soundness binding** beats premature full-kernel self-verification.
    - *HOL4 / CakeML / Pancake*: Gold standard for end-to-end machine-code TCB minimization (`LLVM`-free); inspires our Kova verified lowering & Keel ELF leaf audits (`leaf_mc_audit.taut`), while Taut retains CIC/Lean 4 as general proof substrate.
    - *TLA+ / TLC / Ivy*: Finite-state WF/SF model checking (`Tarjan-SCC` / `Emerson-Lei` fairness + `leads_to`) already exists in Taut (`@verify.model_check`); explicitly distinguish finite-state exploration (TLC) from unbounded parameterized induction (TLAPS/Ivy/IC3-PDR).
    - *QTT (Idris 2 / Granule)*: **Conceptual distinction clarified** — QTT enforces static 0/1/ω usage counts in dependent types, whereas Taut's MVS + Perceus RC is ω-copyable value semantics with runtime refcount uniqueness + static escape/uniqueness elimination. Do NOT conflate them or break `D-78`; instead prove **MVS-to-RC/CoW refinement (`D-82` Slice 5)**.
  - **Final Architectural Verdict**: Keep **CIC / Lean 4 as unified small proof referee**, keep heavy search/SMT/E-Graph/CHC solvers **outside the TCB** emitting checkable certificates, and focus on **3 high-ROI grounded slices**: (1) Kova rewrite/pass automatic TV, (2) Pure-Taut private summaries + `Reads/Writes` frame inference (never leaking private `Transition`/`Cost` into public APIs!), and (3) `taut-lean` real-kernel soundness bindings.

### §2.5 "How does Kova support new ISAs (e.g., Xtensa) with minimal code compared to Espressif forking LLVM?"
- **Question Raised**: Why does `kova/target/xtensa` take very little code while Espressif maintains a massive fork of LLVM?
- **Engineering Answer**:
  - Kova decouples target-independent KIR/SSA/AEGraph/register-allocation scaffolding from a thin declarative ISA target descriptor + encoder/isel table, avoiding LLVM's multi-million-line TableGen/SelectionDAG/GlobalISel/MC/lld coupling.
  - Trade-off honestly noted: Kova's `xtensa` target covers core scalar/control-flow codegen cleanly, whereas Espressif's LLVM fork also carries full GCC/C++ ABI quirks, legacy assembly dialects, linker relaxation across dozens of Xtensa LX6/LX7 silicon errata, and vendor DSP intrinsics.

### §2.6 "Custom MIR Coroutine Lowering (`mir/coro/`) vs LLVM Built-in Coroutines (`llvm.coro.*`)"
- **Key Architectural Finding** (`cpunion/llgo2` & `taut-lang/gantry`):
  - For Go's **colorless concurrency + precise GC + multi-backend (LLVM / Kova / Tier-0 / Wasm)**, custom MIR-level coroutine lowering (`~10.3k LOC`) decisively beats `llvm.coro.*` on 4 structural axes:
    1. *Backend independence* (LLVM, Kova, Tier-0, Wasm share one lowering; Kova retired its own `mod_coro`).
    2. *Zero-cost un-suspended hot path* (95%+ of colorless `MaySuspend` Go calls never suspend; lazy frame allocation avoids upfront `coro.begin` heap frames).
    3. *First-class precise Go GC bitmaps* (pointer fields grouped upfront, exact `PtrBitmap`, dead pointer slots zeroed at suspend sites — avoiding notorious `CoroSplit` + `gc.statepoint` fragility).
    4. *Reducible hot-loop CFG* (`F$coro` hot loop separated from cold `F$rescoro` resume switch, preserving LICM / LoopRotate / regalloc).
  - Two concrete ideas worth borrowing from LLVM CoroSplit: pre-split lightweight DCE/CSE/rematerialization to shrink suspended frame size (`C-1`), and DWARF frame-offset variable remapping (`C-2`).

### §2.7 "Code Value Density, String-Template Metaprogramming vs Hygienic `quote`, and `taut-stage0` Extraction"
- **Questions Raised**:
  1. Why were several PRs (`taut#442`, etc.) verbose in both implementation and formal proofs?
  2. Why was `comptime` emitting code via string templates (`buf_push_str`) instead of hygienic `quote`?
  3. When is the right moment to extract frozen Rust `stage0` out of the main repo?
- **Resolutions Landed**:
  1. **Zero-Rust Pure-Taut Repo (`D-79`, `H23`)**: Extracted frozen Rust Stage-0 into read-only `taut-lang/taut-stage0` (`v0.6.1-stage0-frozen`, 6-platform SHA-256 release); permanently removed `crates/` and all `*.rs` from `taut-lang/taut` with static hygiene enforcement (`H23`) and zero-C runtime (`taut-rt/zero_c` calling OS libc/syscalls directly).
  2. **Language Expression Density (`taut#451`, `27c0628f`)**: Shipped `Option[T]` native `?`, refutable `let <Pat> = <expr> else { <diverging> }`, `@ffi.repr` enum native `==`/`!=` with L0 narrowing, and dedented `"""..."""` multiline strings with **0 new keywords (`D-78`)**.
  3. **Stage-1 Hygienic `quote` (`taut#447`, `170a8ca3`)**: Shipped capture-avoiding `AstRebinder`, `FieldInfo.refinement_ast`, structural `comptime for`/`match`, `tautc-pure expand` CLI, and dogfooded `@derive(Eq, Display, JsonCodec, SqlTable)` with 0 string templates (Stage-2 `std/` migration staged cleanly behind self-hosting boundary).

---

## 3. Real-World Bugs, Soundness Holes & Negative Results Ledger (FTDD Evidence)

### §3.1 Verifier Soundness Hole: Refuted Callee `ensures` Leaking to Caller (`taut#449`, `9989a720`)
- **Encountered**: While pushing real-world `--proof-coverage` from `63.0% -> 94.7%`, we discovered that if a callee function `f` had a false/refuted `ensures` clause, callers of `f` could still assume `f`'s unproved `ensures` as a verified fact!
- **Root Cause**: Call-site contract assumption checked syntactic presence of `ensures` rather than verification status in topological call order.
- **FTDD Fix**: Added `failed_ensures_fns` + topological `verified_ensures_fns` gating + anti-vacuity `ensures` gate + 26 negative controls in `taut#449`.
- **Paper Angle (Paper A)**: Empirical proof that systematic full-coverage dogfooding uncovers real verifier soundness bugs that unit-test suites miss.

### §3.2 First Full-Subsystem Dogfood of Default-ON 100% Proof Coverage (`packages/taut-kernel/`, in progress)
- **Baseline Measurement (`taut@101c5d81`)**:
  - After 8 core benchmark modules hit `232/232 = 100.0%` (`Auto=195, ExtLean=37, Needs=0`) and default-ON `E0791` landed in `taut#450`, running the default gate across ALL 18 production files of `packages/taut-kernel/` (441 functions total) measured **`44.7%` (197/441)** initial coverage:
    - 4 previously hardened kernel files (`types`, `farkas`, `euf`, `bv_bounds`): `103/103 = 100.0%`
    - 14 newly audited files (`dep_*`, `receipt*`, `spec_mutate`, `trust_report`, `main`): `94/338 = 27.8%`
  - Exact gap taxonomy across the 244 uncovered functions:
    - `missing_ensures`: **144 (59.0%)** — mostly `impl` state-query/mutator helpers lacking automatic transparent summaries or explicit postconditions
    - `unproved_obligation`: **80 (32.8%)** — slice/byte-index bounds, condition refinement, recursion/step bounds
    - `needs_invariant`: **20 (8.2%)** — loops lacking auto-inferred or explicit invariants
- **Final Empirical Result (`taut#453`, 12/12 CI GREEN first try, merged as #211)**:
  - **ALL 18/18 production files of `packages/taut-kernel/` reached `443/443 = 100.0%`** (`AutoProved = 427` [transparent helpers jumped `141 -> 239` via general sound verifier rules], `ExternalLeanProved = 16` exact SHA-256 pins, `NeedsProofOrSpec = 0`, `unproved_obligation = 0`, `STD=0`, `TrueS2ToS3Bootstrap` `DdcBitExact` 0-byte diff, live CI gate locked in `.github/workflows/ci.yml`).
  - Anti-Goodhart audit verified zero vacuous `ensures` (real structural/functional postconditions like `self.entries.len() == old(self.entries.len()) + 1`, `result.raw() == old(self.nodes.len())`, `ind_name.len() == 0 => !result`).

### §3.3 Seven Independently Reproduced Cross-Boundary P0 Miscompilations (`2026-12-21` IR Audit)
- **Source**: `/Users/lijie/source/taut-lang/reviews/ir-architecture-2026-12-21/README.md`
- **All 7 Bugs & Root Causes**:
  1. `llgo2 -> Kova -> C ABI`: 24-byte 3×`int64` struct returned by value triggered `SIGBUS` under Kova (`-O0`/`-O2`) because C callee read indirect result pointer from `x8` while Kova caller passed it in `x0`.
  2. `Kova function cache -> machine code`: Adding `ctx(0)` calling-convention annotation didn't invalidate cached machine code (`42` cold vs `12` warm).
  3. `Kova switch -> AEGraph optimizer`: `i8` switch scrutinee `255` with case key `-1` returned `1` at `-O0` and `3` at `-O2/-O3` due to missing bitwidth truncation in `aegraph_helpers.taut`; large `i64` switch key triggered parser integer overflow.
  4. `Pure Taut -> integer MIR`: `wrapping { 255u8 + 1u8 }` reported **`GatePassed`** in Pure Taut verifier but emitted `i64` add without 8-bit truncation (`exit 1` instead of `0`).
  5. `Pure Taut -> MVS value semantics`: `b = a; a.value = 42` reported **`GatePassed`** yet mutated `b.value` due to missing CoW uniqueness guard.
  6. `Carve C -> KIR`: Two `volatile` reads lowered to plain loads and coalesced into one `ldr` under Kova `-O2`.
  7. `Kova KIR -> GPU PTX`: Pointer-writing GPU kernel passed default check and emitted PTX with neither pointer parameter nor `store`.
- **Lesson for Paper B**: Formal verification at the frontend is **necessary but insufficient** — bugs #4 and #5 explicitly passed frontend verification (`GatePassed`) while silently miscompiling downstream! Remediating these boundaries BEFORE mass code deletion reversed an overly aggressive initial pruning plan (saving `jump_thread`/`nounwind`/`alloc_zero` until upstream Kova equivalents were proved and verified).

### §3.4 Genuine `S2 -> S3` DDC Bootstrap Gap
- **Encountered**: Self-hosting verification initially accepted running the same compiler driver twice (`SameDriverDoubleBuild`) or skipping peer comparison while still reporting `DdcBitExact`.
- **Fix**: Strictly separated `SameDriverDoubleBuild` from genuine `TrueS2ToS3Bootstrap` (actually executing the `S2` binary to compile `S3` in isolated per-run temp dirs and comparing bit-exact KBC/object outputs; now passing on 91 modules in `taut#451`).

### §3.5 Kova Linux ELF64 `dlopen()` TLS Relocations & Hidden `emit_a64_sym_addr_cached` Bug (`kova#74`, `#75`)
- **Encountered**: Shared libraries compiled by Kova failed under `dlopen()` on Linux x86_64 and AArch64 when using static `TLSLE` (`DF_STATIC_TLS`).
- **Fix**:
  - `kova#74` (`fcf55b7`): Linux ELF64 x86_64 `R_X86_64_TLSGD` + `__tls_get_addr@PLT` + live 8 KB `.tdata` 2-pthread `dlopen()` test (immediately unblocked `pivot#25` 4-OS CI!).
  - `kova#75` (`c964383`): Linux ELF64 AArch64 `TLSDESC` (`R_AARCH64_TLSDESC_{ADR_PAGE21,LD64_LO12,ADD_LO12,CALL}`, 0 `DF_STATIC_TLS`, `TLSDESC -> TLSLE` exe relaxation) — and uncovered & fixed a latent `emit_a64_sym_addr_cached` TLS address caching bug!

### §3.6 Upstream Backend Generalization Replaces Frontend Workarounds (`kova#76`, `f8dc649`)
- **Encountered**: `llgo2`'s Kova backend accumulated 622+ LOC of Go-frontend workarounds (`jump_thread.go`, `alloc_zero.go` `azSunk`) to compensate for missing generic Kova backend passes.
- **Fix**: Moved 5 general optimizations upstream into Kova (`kova#76`), backed by Tarjan SCC loop safety, live `--verify-opt` Auto-TV, and Lean 4 proofs (`5,204/5,204` `0 sorry`, `432/432` Z3+Auto-TV):
  - `OP_SWITCH` empty trampoline forwarding (`+31.7%` on `vm-switch-64` no-FE)
  - Escaping-param diamond jump threading (`+30.3%` on `type-assert-switch` no-FE)
  - Dominator-LCA cold-slot zero-init sinking (`+8.5%–11.5%` on `strconv-parse-fmt` no-FE)
  - Read-only loop `MemFact` + pure-intrinsic LICM
  - Portable 32×32 schoolbook `umulh64 -> INTRIN_UMULH` (`+918` `umulh`, `-50 KB` stripped binary)
- **Paper Angle (Paper C)**: Quantifies the clean division of labor between language frontends (`llgo2`, `gantry`) and a general verified backend (`kova`), allowing deletion of frontend pass duplication without perf regression.
- **Confirmed Downstream Retirement (`cpunion/llgo2#62`, `13f4a17`, 19/19 CI GREEN)**: Deleted `backend/kova/jump_thread.go` (`-622 LOC`) and `backend/kova/alloc_zero.go` (`-379 LOC`) for **`-566` net prod LOC** while improving incremental build **`2.62s -> 2.37s` (`-9.5%`, `5.65×` faster than `llvm-lto`)**, cold RSS `-26.6 MB`, warm build `-5.6%`, `D3_dispatch +2.3%` (`1.057×` `LLVM-LTO`), and `D5_stdlib +1.3%` (5/5 faster). Also yielded two publication-worthy empirical findings:
  1. **Apple Silicon 64B L1I Fetch-Line Alignment Artifact**: `vm-switch-64` shifted `0.74 -> 0.94 ns/op` despite `llvm-objdump` proving **472/472 identical instructions (`text_diffs=0`)** vs `d7baf3c` — caused purely by loop entry landing at `addr mod 64 == 32` splitting `adr/ldrsw/add/br` across a 64B fetch boundary!
  2. **KSUM Audit Across 170 Modules (16,774 Functions)**: Exposed that `kova/opt/thinlto.taut:326` marked ALL `OP_SYM_ADDR(a0=0)` (even exported non-local global/rodata/type-desc symbols) as `THINLTO_FN_LOCAL_REF`, blocking **1,379** functions from Thin-LTO cross-module inlining! Fixed in **`taut-lang/kova#77`** (12/12 CI GREEN, merged as #210, `+276` net prod LOC + 2 Lean 4.36.0 `0 sorry` theorems `127/127` + `434/434` Z3 + `447/447` Kova/AOT `live=0`), unlocking **+324** newly Thin-LTO-importable stdlib helpers (`ALL_43_LANG +1.00%` to `1.2981× Go`, `0.9644× LLVM-LTO`, `D1_scalar +3.8%`, `D3_dispatch 1.03× LLVM-LTO`, Peak RSS `-38.7 MB`, `43/43` exact checksums).

### §3.7 Gantry Zero-Cost DWARF EH + Two Hidden Concurrency Deadlocks + macOS XNU `swtch_pri(0)` Starvation (`gantry#50`)
- **Encountered (3 distinct deep systems bugs uncovered during SJLJ retirement)**:
  1. *Pre-existing Deadlock #1 (`UNBUF_ST == 2` stack pinning)*: `thread_pool_help_one()` could nest another task on the same OS thread while waiting on unbuffered channel handshake `UNBUF_ST == 2`.
  2. *Pre-existing Deadlock #2 (`RT_OFF_GC_STW_REQ != 0` TOCTOU)*: Spurious stack nesting during STW GC trigger.
     - Both FTDD-modeled and eliminated (`unbuf_ack_ptr_addr`, `unbuf_complete_recv_locked`, `45/45` `taut modelcheck`, 600/600 local stress).
  3. *macOS-Only CI Timeout (`TIMEOUT [run] gcgort.go` on 3-vCPU runner while Linux x86_64/AArch64 & Windows x86_64 all passed 100%)*:
     - **Root Cause (Empirically Proven via LLDB + synthetic microbenchmark)**: `runtime.Gosched()` (~780k calls in `gcgort.go`) invoked macOS `sched_yield()` -> `cthread_yield()` -> Mach trap `swtch_pri(0)`, which sets `TH_SFLAG_DEPRESSED_MASK` (priority 0 for 10–50ms)! Under 3-vCPU CI contention against normal-priority build workers, 80+ runnable threads starved to **8.2%–32.9% CPU**, causing a **20× slowdown (`10.1s–24.0s`)** right at the 30s timeout cliff — compounded by unthrottled `ThreadPool` worker bursts (`109–208` simultaneous runnable threads) and thundering-herd `cnd.broadcast()`.
     - **FTDD Fix (`7e3b052a`)**: Replaced macOS `sched_yield()` with stack-allocated `nanosleep({0, 1000})` (matching Go's `os_darwin.go` `osyield() -> usleep(1)`, `0` `sched_yield` symbols in `gantry_rt.a`) + 8 cache-line-spaced `Gosched` counters + `PoolParThrottleState` active-runner throttling (formally model-checked in `48/48` `taut modelcheck` incl. 2 negative controls catching unthrottled burst & mutex stranding) + fast-path `gc_stw_handoff_and_unlock`.
     - **Measured Impact on 4 Apple Silicon E-cores (`taskpolicy -b`)**:
       - 4 burners (1:1 saturation): `7.28s–24.00s -> 0.372s–0.503s` (**15×–48× faster**)
       - 8 burners (2:1 oversubscription): `>30s -> 0.487s–0.628s` (**>50× faster**)
       - 350/350 stress PASS, 500/500 `$GOROOT/test` PASS (`55.0s`).
- **Paper Angle (Paper D)**: Textbook systems paper case study showing why OS-level scheduler semantics (`XNU swtch_pri(0)` vs Linux `sched_yield`) cannot be caught by single-threaded testing or sequential formal proofs, and how pairing LLDB empirical diagnosis with FTDD protocol model checking (`PoolParThrottleState`) solves both starvation and stranding without introducing new deadlocks.

### §3.8 Machine Exhaustion & 5-Limit Execution Guard (`run_guarded.py`)
- **Encountered**: Parallel multi-agent compiler + stress test runs caused host macOS machine reboots via unbounded OS thread/process/RSS spikes (e.g., `parked-100k` goroutine/pthread tests & parallel LLVM/Kova builds).
- **Root Cause & Fix**: Added hard thread caps in runtime + mandatory 5-limit `run_guarded.py` (`--slots 2 --max-threads 256 --max-procs 64 --max-rss-mb 4096 --nice 10`, `TAUT_KOVA_JOBS=1`, `GOMAXPROCS=2`, `GOMEMLIMIT=1536MiB`). Zero host crashes since deployment.

### §3.9 `taut-lean#23` Real-Kernel Soundness Binding Exposed a Stale `infer_cache` Bug (`a2f0204`)
- **Encountered**: Prior `DefEqFragmentSpec.lean` proved 25 theorems over a *handwritten mirror model* in Lean, disconnected from production `lean_kernel/def_eq.taut`.
- **What Binding Exposed**: Formally binding `lean_kernel/` + `tolean_{decode,cache}` to `DefEqFragmentSpec.lean` in `taut-lean#23` immediately uncovered and closed a **real stale `infer_cache` hit across `env_visible_limit`**!
- **Paper Angle (Paper E)**: Concrete empirical evidence that unlinked mirror proofs hide real implementation bugs, whereas targeted code-to-spec refinement bindings catch real soundness defects at low proof cost.

### §3.10 `taut-lean#24` Removing 197,041 Lines of Checked-In `.tolean` Exposed 5 Silent Live-Prelude Bitrot Regressions (`853e7fc`)
- **Encountered**: `lean_front/prelude_pre/{bv,lin}.tolean` (`197,041` lines / `2.7 MB`) had been checked into Git as a precompiled startup cache.
- **Negative Result & Discovery**: Eliminating checked-in artifacts in favor of deterministic ~0.6s build-time generation (`S1 == S2` bit-exact fixed point, CI `git ls-files '*.tolean' == 0`) immediately exposed **5 silent live-prelude bitrot regressions** (`int.lean`, `bv_nat.lean`, `bv.lean`) plus a 16 KiB `S1` vs `S2` nondeterminism bug that the stale checked-in cache had been masking!
- **Paper Angle (Paper E / Software Engineering)**: Checked-in compiled artifacts/caches in formal tooling silently mask bitrot in live proof pipelines; deterministic build-time regeneration with `S1 == S2` fixed-point checks preserves the `2.27×` startup speedup while eliminating drift and shrinking Git by `-196,743` net lines.

### §3.11 Architecture Discipline Negative Result: Rejecting `cpunion/wasmvm#226` (`+9,221` LOC) in Favor of `#227` (`+374` LOC) + Exposing a Baseline P0 Miscompilation
- **Encountered**: An automated optimization PR (`cpunion/wasmvm#226`) added a `+9,221` prod LOC duplicate ARM64+AMD64 backend that worsened peak RSS by `+6.7%–9.2%` and binary size by `+4.1%–8.5%`.
- **Decision**: **Rejected and closed `#226`**, demanding architectural optimization inside the canonical pipeline.
- **Outcome (`cpunion/wasmvm#227`, `987fdf7c`, 27/27 CI GREEN)**:
  - **96.0% smaller**: `+374` net prod LOC, `0` new files.
  - **Uncovered & fixed a pre-existing baseline P0 silent miscompilation** on `sha256-clang.wasm` (`1198938364` vs correct `3307539256`): 1-line root-cause fix (`call_state.go:21` `usesLoopCallRegisters` missed `|| e.fastLeaf`).
  - **Better on ALL 5 dimensions**: `+1.6%` Go / `+1.7%` LLGo `-O3` exec, `+9.7%` LLGo compile, 5/5 large-module Peak RSS **lower** (`-0.2% to -1.9%`), `+0.002%` binary size.
- **Paper Angle (Paper F / AI-Assisted Software Engineering)**: Strong empirical case study on human/architect governance over AI-generated performance PRs — showing how rejecting bloated parallel fast-paths in favor of canonical IR engineering simultaneously achieves better 5-dimensional metrics and exposes hidden baseline correctness bugs.

### §3.12 Idle-Thread Memory Reclamation (`taut#446`) & Zero-C Metal GPU + NoGIL `prange` (`pivot#26`)
- **`taut-rt/zero_c` (`taut#446`, `04e7ae52`)**: Idle-thread slab reclamation cut idle RSS from `8,000 KiB -> <= 64 KiB` (`-99.2%`), `taut_zc_slab_trim()` -> `0 KiB`.
- **`pivot#26` (`77878475`, 4/4 OS GREEN & MERGED)**: Pure-Taut zero-C zero-copy Metal GPU offload + lock-free NoGIL `pivot.prange` SIMD + JIT right-sizing (`2.80 MiB` binary, all files `<= 1,449 LOC`) achieved **427×–1,716× speedup over CPython 3.14** (FMA 16M `823×`, Jacobi `1,568×`, Dot `427×`, Black-Scholes `1,398×–1,716×`) with 281/281 + 231 Lean 4 `0 sorry` & `taut-lean --strict` 237/237 `axioms=0`.

---

## 4. Reproducible Quantitative Snapshot (Verified Commit-Pinned Benchmarks)

| Domain / System | Commit / PR | Metric | Result | Comparison Baseline |
|---|---|---|---|---|
| **Taut Proof Coverage** | `taut@101c5d81` (`#450`) | 8 real-world benchmark modules | **`232/232 = 100.0%`** (`Auto=195, ExtLean=37, Needs=0`), default-ON `E0791` | Up from `61.5%` (`#445`) -> `63.0%` (`#446`) -> `94.7%` (`#449`) |
| **Taut-Kernel Full Dogfood (Final)** | `taut#453` (12/12 CI GREEN) | All 18 production files (443 fns) | **`443/443 = 100.0%`** (`Auto=427 [239 transp], ExtLean=16, Needs=0`, live CI gate) | Up from `44.7%` (`197/441`) |
| **Taut-Lean vs Lean 4.36.0** | `taut-lean@a2f0204` (`#23`) & `853e7fc` (`#24`) | Metatheory coverage / Speed / RSS / Size | **`23/26`** (`45/48`, `0` axioms; pushing `26/26`), **`1.34×–5.26×` faster**, **`4.2×–11.9×` lower RSS**, **`7.9 MB` vs `189.38 MB` (`23.6×` smaller)** | Official Lean 4.36.0 |
| **LLGo2 + Kova Thin-LTO** | `llgo2@d7baf3c` (`#61`) | `ALL_43_LANG` geomean / Incr compile / RSS | **`1.3394× Go`** (`0.9849× LLVM-LTO`), **`2.90s` vs `16.48s` (`5.7×` faster incr)**, **`-35%/-57%` RSS**, **`-140 KB` binary** | Go 1.27 & full-program `LLVM-LTO` |
| **Gantry Zero-Cost DWARF EH** | `gantry#50` (4/4 OS GREEN) | Defer hot-path / `gcgort` under 4-burner contention | **`3.32×`** (`withSingleDefer`), **`4.80×`** (`withTwoDefers`), **`15×–48×`** (`gcgort.go` E-core saturation), 0 Go `setjmp`, 0 `sched_yield` | Prior SJLJ + `sched_yield` runtime |
| **Taut-WasmVM vs Go-WasmVM** | `taut-lang/wasmvm@32df50a` (`#17`) | CoreMark 1.0 / RSS / Binary / Tier-2 SIMD | **`53,557` vs `41,600 iter/s` (`+28.7%`)**, **`1.48×` lower RSS**, **`1.94 MiB` vs `17.11 MiB` (`8.83×` smaller)**, **`33/33` `v128` SIMD** | `cpunion/wasmvm` |
| **Pivot NoGIL + Metal GPU** | `pivot#26` (4/4 OS GREEN) | Compute kernels (FMA / Jacobi / Dot / Black-Scholes) | **`427×–1,716×` faster**, `2.80 MiB` binary, `0` C glue | CPython 3.14 / 3.14t |
| **Kova Formal Verification** | `kova@f8dc649` (`#76`) | Lean 4 / Z3 + Auto-TV / Pins / AOT | **`5,204/5,204` Lean 4 (`0 sorry`)**, **`432/432` Z3+Auto-TV**, **`235/235` pins**, **`445/445` AOT (`live=0`)** | Self-consistent baseline |

---

### §3.14 Live P0 Soundness Gap Caught by Code Inspection: `Finite[Float]` Assume-Without-Guarantee (`2026-12-22`)
- **Trigger**: User asked whether `Finite[Float]` can produce `NaN` during computation while retaining type `Finite[Float]`.
- **Direct Source Audit (`taut@c85aaa66`)**:
  - *Sound half*: `packages/taut-compiler/verify/l0_checker.taut:1367-1384` (`expr_is_known_finite`) is properly conservative — it accepts ONLY float literals, known-finite identifiers, and unary negation `-x`, returning `false` for all binary arithmetic (`+`, `-`, `*`, `/`) since finite floats are NOT closed under IEEE-754 arithmetic (`1e308 + 1e308 = +Inf`, `0.0 / 0.0 = NaN`, `1.0 / 0.0 = +Inf`).
  - *Real P0 Soundness Hole Caught*: `l0_checker.taut:637` seeds `env.add_finite(p.name)` for every parameter declared `Finite[Float]` or `UnitInterval[Float]` (**Assume**), YET Pure-Taut currently lacks symmetric **Guarantee** checks at `let z Finite[Float] = expr`, function return `-> Finite[Float]`, call-site argument passing `f(x / y)`, and record-field initialization! Thus a caller could pass `0.0 / 0.0` (`NaN`) into a `Finite[Float]` parameter whose body assumes `!x.is_nan()` (`x == x`).
- **Systemic Root Cause & Next-Phase Soundness Architecture ("Coverage -> Soundness")**:
  - Reaching 100% proof coverage is necessary but dangerous if the verifier contains *Assume-Without-Guarantee* asymmetry, uncertified L0 shortcuts, or source-to-Lean translation mismatches.
  - **5 Internal Proof Soundness Defenses**: (1) Solver/Kernel separation (migrate direct `AtomicCheckRes.proved(...)` shortcuts to emit checkable `taut-kernel` certificates), (2) **Assume-Guarantee Symmetry Matrix** + automated dirty-value negative tests at all 4 boundaries (`let`, `return`, call arg, struct field) for every refinement/contract, (3) mechanized soundness theorems for `taut-kernel` checkers + `H22` 0-wildcard closed enums, (4) **Differential Soundness Fuzzing** (generate boundary int/IEEE-754/wrapping/alias/loop programs; any verifier-accepted program that fails runtime/oracle checks exposes a verifier soundness bug), (5) MIR->RC->Kova->machine-code lowering refinement (Track D + `D-82` Slice 5).
  - **4 External Lean Soundness Defenses**: (1) Export strictly from typed Pre-RC `High-MIR` preserving exact bitwidths/truncation (`Int.tdiv`)/IEEE-754 semantics + `--diff-oracle` (`Lean #eval` vs Kova/LLVM) to catch translation drift, (2) `#print axioms` hygiene + non-vacuity `requires` satisfiability checks (ban `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`), (3) SHA-256 source-to-theorem pins (`@verify.lean` + `pins.txt`) & compiler-generated theorem statements preventing mirror drift, (4) dual independent kernel checking (official Lean 4.36.0 + zero-dep `taut-lean --strict`, `--pcc-solver both`).
- **Paper Angle (Paper A / Paper B)**: Concrete real-world demonstration of how human/reviewer questioning + code auditing catches a classic refinement-type Assume-Without-Guarantee bug even at 100% proof coverage, directly motivating the shift from Coverage to End-to-End Soundness.
- **Why Hardware FP Exception Traps (`SIGFPE` / `FPCR.IOE` / `MXCSR`) Cannot Implement Zero-Overhead `Finite[Float]` (2026-12-22 Hardware Analysis)**:
  1. *Non-portable silicon reality*: ARM64 trap-enable bits (`FPCR.{IOE,DZE,OFE}`) are optional and implemented as **RAZ/WI (Read-As-Zero, Write-Ignored)** on Apple Silicon (M1–M4) and most modern ARMv8/v9 cores; RISC-V RV64FD defines only sticky `fflags` (no FP traps); Wasm32 & Metal/CUDA/Vulkan GPUs have no FP trap mechanism. Only x86-64 `MXCSR` reliably traps.
  2. *Global thread-state clash with NaN-allowing code*: `MXCSR` is thread-global; toggling it around `Finite` vs NaN-permitting `Float` regions via `LDMXCSR` serializes out-of-order pipelines (~15–40 cycles/toggle), 10×–30× slower than a software check.
  3. *Optimizer & SIMD destruction*: Trapping FP instructions force `-ftrapping-math`, blocking speculative execution, LICM, and masked SIMD vectorization (unused lanes can falsely trap), turning "zero check instructions" into a 15%–50% hidden slowdown.
  4. *Modern Taut 3-tier solution*: (a) arithmetic on `Finite[Float]` yields `Float` (coexists cleanly with NaN-allowing ops); (b) static interval/bound proofs eliminate checks with **true 0 instructions** (e.g., `UnitInterval` addition); (c) at unproved boundary conversions (`Finite.try_from` / `if z.is_finite()`), emit non-serializing 2-instruction boundary checks (`x - x == 0.0` catches both `NaN` and `±Inf`, `<1 cycle` predicted not-taken) or loop-exit sticky `FPSR`/`fflags` batch checks — portable across ARM64/x86_64/RV64/Wasm/GPU with full SIMD intact.
  5. *Ergonomics & Matrix/Vector/Tensor Scaling*: Never enforce element-wise `Finite op Finite -> as!(Finite)` inside inner tensor loops! Instead: (a) propagate bounded scalar intervals (`UnitInterval`, `[lo, hi]`) automatically to eliminate boilerplate casts on safe formulas; (b) lift finiteness to **container-level refinement (`FiniteTensor = Tensor[F32] where self.all_finite()`, backed by 100% contiguous raw floats)**; (c) statically certify finiteness-preserving kernels once (`Softmax` with max-shift, `Sigmoid`, `Tanh`, `Clamp`, `LayerNorm(eps>0)`, quantized dequant) for **0 runtime overhead** downstream; (d) for general GEMM/backprop, fuse a single non-finite reduction flag into the SIMD/GPU store epilogue (**~0% extra memory bandwidth**) or check sticky `FPSR`/`fflags` once per block (also catching intermediate NaNs swallowed by `fminnm`/`fmaxnm`/ReLU).

### §3.15 Milestone 1 Landed: Cross-Module Compiler-Checked Read-Only Byte Views (`@mem.view` + `@mem.borrows(param)`, `feat/mem-view-borrows-m1`)
- **Problem Closed**: Eliminated the live `std/mem/span.taut` doc-comment soundness gap (`Span[UInt8].from_bytes` previously relied on prose to keep `b` alive/unmutated) with **0 new lexer keywords (`D-78`)**, **0 viral `'a` lifetime annotations**, **0 Rust (`H23`)**, and **100% backwards-compatible generic `Span[T]` (`taut api check` 2,260/2,260 PASS)**.
- **Implemented Architecture**:
  1. *Surface & Stdlib Compatibility*: Added `@mem.view` and single-origin `@mem.borrows(param)` in `std/mem/mem.taut` (documented alongside `@mem.borrow`), annotated `MutSpan[T]`, `Span.{from_bytes,subspan}`, `MutSpan.{as_span,subspan}`, `Cursor.as_span`, `SpanCursor`, `SpanCursor.new`, and audited all repo `Span`/`SpanCursor` callers (`std/mem`, `std/io`, `std/os/{fs,net}`, `taut-polyglot`, distinguishing non-view `syntax.Span`). Allocated fresh unused diagnostic codes `E0880`–`E0886`.
  2. *3-State Fail-Closed Origin Lattice & Operation-Spanning Overlap*: Implemented `OriginState = StaticOrEmpty | Borrowed(root) | Unknown` in `packages/taut-compiler/verify/borrow_view*.taut`, distinguishing owner borrows (`from_bytes`, `Cursor.as_span`) from view origin propagation (`subspan`, `SpanCursor.new`), rejecting hybrid `@mem.view` own-field borrows (`E0885`) and multi-origin `@mem.borrows(a, b)` (`E0884`), enforcing transitive `@mem.view` & heap/closure/global escape checks (`E0882`/`E0883`), and checking `ActiveViewsDuring(op) = ReadViewsIn(op) ∪ LiveViewsAfter(op)` (`E0880`) so same-call overlap `use_and_mutate(s, buf)` is rejected while ASAP reuse (`buf.set(0, 0u8)` right after `s.get_byte(0)`) and own non-view field mutation (`SpanCursor.reset(inout self)` / `cur.pos = 0`) are accepted.
  3. *Verifier-Only Byte-Interval Snapshot Algebra (`Span[UInt8]`)*: Tracks `(owner, offset, len)` in `borrow_view_snapshot.taut` (embedded in `L0EnvExt` for atomic invalidation), statically proving `view.get_byte(i) == snapshot(owner)[offset + i]` for `subspan(5, 3)`, nested `subspan(2, 10).subspan(3, 4)`, and `Cursor.as_span()` (`pos > 0`), while failing closed (`E0411`) on broken `view.get_byte(i) == owner[i]` when `offset > 0`.
  4. *True Separate-Compilation SHA-256-Sealed Verified Interface (`taut-view-iface-v1`)*: `ViewInterfaceEmitter` (`driver/view_iface.taut`) verifies library bodies fail-closed and emits a SHA-256-sealed JSON manifest containing **0% library implementation bodies**; `ViewInterfaceLoader` verifies downstream callers strictly from the JSON manifest and fails closed with `E0886` on tampered `payload_sha256`, stale `artifact_sha256`, or missing interface.
  5. *Full-Path Perceus RC `BorrowEdge` Wiring & 96-Module Self-Hosting*: Wired cross-module `@mem.borrows` calls, local slots, aggregate `@mem.view` structs (`Header`, `SpanCursor`), `Option`/`Result` payloads, and CFG branch merges into `RcPlan.borrow_edges` (`perceus_extend_liveness`, `DEF-134`) in `mir/borrow_edge.taut` + `mir/perceus_rc.taut`, proving `effective_last_use(owner) >= last_use(all derived views)` with **0 `OpRcInc`/`OpRcDec`/`OpRcDropLocal`** on views, and integrated all 5 pure modules into the 96-module self-hosted compiler (`S2A == S2B` bit-exact `.kbc`/`.o` + genuine `S2 -> S3` bootstrap).
  6. *Lean 4.36.0 Soundness Theorems (`0 sorry`)*: Proved 7 origin/overlap/offset/interface-gate theorems in `verify/proofs/lean4/VerifyMetatheory.lean` (`thm_view_origin_unknown_fails_closed`, `thm_view_origin_lattice_monotone`, `thm_view_mutation_overlap_and_asap`, `thm_span_subspan_offset_assoc`, `thm_span_snapshot_index_safe_sound`, `thm_span_nested_subspan_safe`, `thm_view_iface_gate_fail_closed`) and 2 Perceus `BorrowEdge` liveness theorems in `proofs/lean4/MirMetatheory.lean` (`thm_view_borrow_edge_branch_merge_preserves_liveness`, `thm_view_borrow_edge_pipeline_zero_uaf`).

---

## 5. Pending Entries (To Be Appended Automatically on Completion)

- [x] `taut` Milestone 1 (`feat/mem-view-borrows-m1`): Cross-module compiler-checked read-only byte views (`@mem.view` + `@mem.borrows(param)`), 3-state fail-closed origin lattice, `ActiveViewsDuring(op)` + ASAP reuse, verifier-only `Span[UInt8]` byte-interval snapshots, SHA-256-sealed separate-compilation interface (`taut-view-iface-v1`), full-path Perceus RC `BorrowEdge` wiring (0 RC ops on views), 9 Lean 4.36.0 `0 sorry` theorems, and 96-module self-host DDC bootstrap!
- [x] `taut-kernel` 18/18 files `44.7% -> 100.0%` (`443/443`, `taut#453`, 12/12 CI GREEN, merged as #211) full-coverage empirical case study (transparent auto-proved `141 -> 239`, zero vacuous specs, live CI gate).
- [ ] `spec_mutate.taut` container/statement mutation operators (`StmtDelete`, `ElementOverwrite`) + `SpecStrength` coverage column + sorting benchmark (`missing-sortedness` / `missing-permutation` / `missing-stability` detection table).
- [ ] `taut-lean` `23/26 -> 26/26` (`48/48 = 100%`) full ecosystem metatheory completeness results.
- [ ] `llgo2` Phase B3 frontend retirement (`-800+` LOC) + Kova `.ksm` precise GC StackMap vs full-program `LLVM-LTO` (`> 1.00×` crossover study).
- [x] `gantry#50` 4-OS CI final confirmation (4/4 GREEN, macOS ARM64 31m33s 500/500 `$GOROOT/test`, merged as #208). Next: Gantry MIR Coro `C-1`/`C-2` frame-compression & DWARF frame-var study.
- [x] `taut` Track A1 (`taut#452`, 11/11 CI GREEN, merged as #209): 4-stage fast `--spec-mutate` (**`20.2×–30.3×` faster cold / `1,358×–1,493×` faster warm**, `StmtDelete` + `ElementOverwrite` catching sorting missing-sortedness & missing-permutation in ~50 ms), AI-first `--lock-specs` (`E0795`, 6/6 fail-closed negative controls), `emit-sig` (**`11.27×` bytes / `9.83×` tokens** across 37 files; `16.10×` on driver), `--ai-json` (`-60.7%` to `-62.8%`), and living ledger checked into `docs/research/paper-evidence-ledger.md`!
- [ ] `taut` Track B/C (approved 2026-12-22): first-class `@verify.transparent` pure helpers, `SpecStrength` + `--require-strong-specs` in `--proof-coverage`, `std` Container `View` (`is_sorted`, `is_permutation_of`), **compile-time `@mem.no_cow` static zero-CoW hot-path gate** (paired with cross-function `UniqueInout`, scoped non-escaping views, disjoint sub-slice framing, and `D-82` Slice 5 MVS->Perceus RC/CoW refinement proof).
- [ ] `kova` Track D: Rattle-grade heap-free leaf object-code refinement (`KIR -> Mach-O/ELF __text` against independent ISA model + 3 negative controls + `Endpoint=MachineCode` receipt binding).
