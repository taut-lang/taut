# Taut Meta-Verification Architecture: Proving the Verifier Sound & Complete

> **Core Question (*Quis custodiet ipsos custodes?*)**: How do we establish high assurance that Taut's own formal verification stack (`taut-verify`, `taut-prove`, `taut-mir`, `taut-llvm`) is **sound** (never accepts an unsafe program) and **relatively complete** (consistently proves valid programs in its decidable fragments), without falling prey to circular reasoning?

---

## 1. Theoretical Boundary: Gödel, Rice & Practical Meta-Verification

By Gödel's Second Incompleteness Theorem and Rice's Theorem, no Turing-complete verification system can prove its own consistency purely from within itself, nor can any single algorithm be simultaneously sound, complete, and decidable over general recursion and nonlinear arithmetic.

Production verified toolchains (CompCert, seL4, CakeML, Lean4Lean, Verus) resolve this via **TCB Minimization + Independent Cross-Verification + Empirical Soundness Oracles + End-to-End Lowering Proofs**. Taut adopts a **4-Pillar Meta-Verification Architecture**:

```
   Source (.taut)
        │
        ├──► [Pillar 2] 42-Cell Cartesian Soundness Matrix, AST↔MIR Differential Audit & Completeness Gate
        │               (100+ metamorphic pairs + 42 `construct × invariant` cells: AST == MIR == Runtime)
        ▼
   taut-verify (3 Universal Soundness Chokepoints: Tot/Div, Unsealed Escape, Recursive Refinement)
        │       + Parallel Exact-Two's-Complement MIR Verifier (`mir_verify` M3–M5: generic monomorphs, nested `List[Record]`, `Tuple`)
        │       + Exhaustive Capability & Completeness Auditor (`taut audit-completeness`, zero-wildcard AST/MIR/Scalar/KernelRule checks)
        │       + GPU Barrier Uniformity (`E0842`), Disjoint-Write (`E0843`), & Intra-Workgroup Shared-Memory Race Freedom (`E0845`)
        │
        ├──► Emits `kernel_proofs.json` (Farkas + EUF + BV + SAT/RUP + Alethe L1 + SHA-256)
        │         ├──► [Pillar 1A] Rust Minimal Proof Kernel (`taut verify-proofs --solver kernel` & `--solver alethe`)
        │         ├──► [Pillar 1B] Independent Python Auditor (`scripts/audit_proof_kernel_independent.py`)
        │         ├──► [Pillar 1C] Self-Verified Pure-Taut 6-Theory Kernel (`packages/taut-math-proofs/proof_kernel_ref.taut`)
        │         └──► [Pillar 1D] Layer-3 De Bruijn LCF Kernel (`@proof.inductive`, `Type[u]`) & External Lean 4 Zero-`sorry` Export (`taut check --emit-lean4`)
        ▼
   taut-mir (Typed SSA CFG) ──► Live Single-Source `taut-mir -> LLVM AOT` Lowering (`mir_lower.rs`, default-on)
        │                   ──► [Pillar 3] Pre-`O0` & Post-`O2` Translation Validation (`--validate-lowering`)
        │                                   • QF_BV / QF_FPBV bit-exact MIR == pre-opt LLVM IR == post-`O2` LLVM IR
        │                                     (unbounded loops + break/continue, Enum/Option/Result, List/CoW, Float, Records, Calls)
        │                                   • Inter-block CFG Perceus RC balance & UAF audit
        ▼
   [Pillar 4] Verified Core Self-Hosting (Live Linear `UnsealedIrModule -> SealedIrModule` Gate in Stage-3 + Bit-Exact Stage-3 == Stage-4 Fixed Point)
        ▼
   Native / Wasm / GPU Binary
```

---

## 2. The Four Pillars in Detail

### Pillar 1 · Minimal TCB Proof Kernel & Independent Cross-Auditing (Meta-Soundness)
The untrusted solver stack (L0 abstract interpreter + Z3 SMT solver + tactic search, ~75k LOC) is **not** blindly trusted for kernel-audited fragments. Instead, it produces self-contained, SHA-256-sealed proof witnesses (`kernel_proofs.json`) covering **four foundational theories**:

1. **`FarkasUnsat` (Linear Integer/Real Arithmetic)**: Non-negative integer multipliers $\lambda_i \ge 0$ satisfying $\sum_i \lambda_i a_{i,j} = 0$ for every variable $x_j$ and $\sum_i \lambda_i b_i < 0$ (exact `i128` arithmetic), proving $\neg \exists \vec{x}$ without any solver.
2. **`EufUnsat` (Equality & Uninterpreted Functions)**: Ground congruence closure over first-order terms $f(t_1, \dots, t_k)$ proving $E \models s = t$ contradicting $s \neq t$.
3. **`BvBoundsUnsat` (Fixed-Width Bit-Vectors)**: Exact `i128` two's-complement / unsigned interval arithmetic proving non-wraparound and disjointness from forbidden regions across 8/16/32/64-bit operations (`+`, `-`, `*`, `&`, `|`, `>>`).
4. **`ResolutionUnsat` (Propositional SAT / DRAT-LRAT RUP)**: Reverse Unit Propagation checking every derived clause $C_k$ by assuming $\neg C_k$ and deriving a unit-propagation conflict until the empty clause `[]` is reached.
5. **`AletheUnsat` (L1 Zero-Solver SMT Proof Checking, `--solver alethe`)**: Independently replays cvc5/SMT-LIB Alethe proof scripts (`assume`, `refl`, `symm`, `trans`, `cong`, propositional rules, `resolution`/`th_resolution`, and exact-rational `la_generic` Farkas refutations) in Rust ([alethe.rs](../crates/taut-prove/src/alethe.rs)), Python ([audit_proof_kernel_independent.py](../scripts/audit_proof_kernel_independent.py)), and pure Taut ([proof_kernel_ref.taut](../packages/taut-math-proofs/proof_kernel_ref.taut)) with zero SMT solver invocation.
6. **Layer-3 De Bruijn LCF Kernel (`dep_kernel.rs` & `tactic.rs`)**: Independent pure CIC type-checker for constructive proofs (`proof fn`), user-defined `@proof.inductive` families (with strict positivity checking, subsingleton restriction, and automatic `<Name>.rec` recursors + generic `induction`/`cases`), universe polymorphism (`Type[u]`), and zero-`sorry` export to **Lean 4** (`taut check --emit-lean4`), all strictly isolated inside `import std.proof` with 0 new lexer keywords.

**3-Way Independent Kernel Cross-Audit**:
- Every `kernel_proofs.json` bundle (including real `std/math` and `std/collections/algo` bundles) is cross-audited by **three independent implementations** with **zero placeholder certificates** (`certified_l0_obligations` vs `uncertified_l0_obligations` transparently accounted), and all three independently reject forged certificates across every theory even with recomputed SHA-256:
  1. The minimal Rust kernel ([proof_kernel.rs](../crates/taut-prove/src/proof_kernel.rs), zero external deps, WASM-compatible).
  2. An independent zero-dependency Python auditor ([scripts/audit_proof_kernel_independent.py](../scripts/audit_proof_kernel_independent.py)) implementing all four mathematical checks from scratch.
  3. A complete 5-theory self-verified pure-Taut proof kernel ([packages/taut-math-proofs/proof_kernel_ref.taut](../packages/taut-math-proofs/proof_kernel_ref.taut)) covering Farkas matrices, fixed-width BV bounds, EUF congruence closure, multi-clause RUP refutations, and Dependent-Type equality rules — whose own array bounds, termination measures, and soundness lemmas are machine-checked by Taut (0 live bounds checks).

### Pillar 2 · Metamorphic Soundness Fuzzer & Relative-Completeness Gate
Soundness of a program verifier is formally defined as:
$$\forall P.\; \text{Verify}(P) = \text{OK} \implies \forall \vec{v} \in \text{Pre}(P).\; \text{Eval}(P, \vec{v}) \text{ satisfies all safety \& postcondition assertions}$$

Because subtle frontend/verifier bugs often arise at feature interactions (e.g. short-circuit `&&` + `linear` types, `match` guards + side effects, `ghost` loops without `decreases`, `inout` aliasing, Liskov interface strengthening), Taut enforces two continuous CI suites:

- **Red-Team Soundness Suite** ([soundness_red_team.rs](../crates/taut-verify/tests/soundness_red_team.rs)): Permanent regression suite of adversarial exploit patterns that MUST fail closed (`inout` aliasing, `match` guard mutations, closure captures, linear control-flow leaks, `Tot`/`Div` non-terminating callees in `ghost`/`assert` blocks, all `mutate`/`inout` unsealed record escape paths, recursive container/enum refinements, Liskov violations, L0 RREF edge cases).
- **42-Cell Cartesian Soundness Matrix & AST↔MIR Differential Verification** ([meta_soundness_and_completeness.rs](../crates/taut-verify/tests/meta_soundness_and_completeness.rs)):
  - **Cartesian Matrix**: Systematically sweeps 42 `surface construct × invariant` cells (`refinement × 11 container/value forms`, `record.where × 6 escape sinks`, `Tot/Div × 4 proof contexts`, `linear × 5 control-flow forms`, `closure/Mutex/Channel/Liskov/decreases × 10 forms`, plus **6 machine-integer soundness cells**: signed arithmetic `>>` parity, shift-count `E0412` OOB guards, `i64::MIN / -1` and `-i64::MIN` guards, and **Mathematical `ghost` $\mathbb{Z}$ vs Runtime 64-bit `Int` `--strict-overflow` reconciliation**), verifying every sound cell matches the MIR runtime oracle and every unsound cell is rejected.
  - **Runtime Integer Soundness**: Both LLVM AOT and Cranelift JIT default to checked overflow traps (`checked_overflow = true`, proof-elided to zero overhead whenever `proved_no_overflow` holds, opt-out via `--unchecked-overflow`, and explicit modular ops via `wrapping_add`/`wrapping_sub`/`wrapping_mul`), guaranteeing verified `ensures` are never silently violated by 64-bit wraparound, `i64::MIN / -1` SIGFPE, or out-of-range shift UB.
  - **AST ↔ MIR Differential Audit**: Independently runs the AST verifier and the exact two's-complement MIR CFG verifier (`audit_ast_mir_differential`, M3–M5) across real `std/` modules (`std/math`, `std/collections/algo`), `proof_kernel_ref.taut`, `verified_core_mir.taut`, and a dual-refutation corpus — flagging any `ast_accepted_mir_refuted` divergence fail-closed.
  - **Metamorphic Soundness Direction**: Mutates 100+ verified seed programs with single semantic faults (off-by-one, wrong operator, dropped invariant, broken termination, skipped linear release, strengthened impl precondition). Every single unsound mutant MUST be rejected; every accepted program MUST match MIR reference evaluation with 0 violations.
  - **Relative Completeness Direction**: Asserts **100% proof discharge (0 false rejections / 0 `Unknown` regressions)** across every decidable fragment Taut commits to:
    1. Difference Logic & Bounds Elimination (`0 <= i < len(xs)`)
    2. Pure-Rust L0 RREF Affine Conservation & `old(...)` Postconditions (0 Z3 calls)
    3. Fixed-Width Integer / BitVector Overflow & Masking (`BvBoundsUnsat`)
    4. Equality Congruence (`EufUnsat`) & Boolean Conflict (`ResolutionUnsat`)
    5. Liskov Behavioral Subtyping on `interface` / `impl` / generic bounds
    6. Linear Typestate across all control-flow constructs (`if`, `match`, `while`, `&&`/`||`, `?`, `return`)
    7. Total Correctness in `ghost` lemmas (`decreases` on both `while` loops and recursive `fn`s)
    8. Layer-3 `proof fn` -> Layer-1 theorem bridging

### Pillar 3 · End-to-End Lowering, Post-`O2` Optimization & Memory-Safety Translation Validation
Source verification is meaningless if code generation or LLVM optimization miscompiles verified IR or emits unbalanced Perceus reference-count operations. `taut build --validate-lowering` ([translation_validation/mod.rs](../crates/taut-llvm/src/translation_validation/mod.rs)) paired with default-on single-source MIR→LLVM lowering ([mir_lower.rs](../crates/taut-llvm/src/llvm_aot/mir_lower.rs)) closes this gap by:
- Proving `QF_BV` / `QF_FPBV` bit-exact equivalence (`MIR == pre-opt LLVM IR == post-O2 LLVM IR` via `opt -S -passes='default<O2>'` / `clang -x ir -O2 -S -emit-llvm`) across all $2^{64k}$ inputs for scalar integer & IEEE-754 `Float` (`double`) functions, multi-arm `match`/`switch`, tagged `Option`/`Result`/multi-field `enum` payloads, `List` indexing/CoW mutation/`push`/`len`, bounded loops, **unbounded `while` loops (including `break` and `continue`) via inductive cutpoints**, scalar helper calls, and scalar record fields — each covered by fault-injection negative controls.
- Running a **CFG-level inter-block Perceus RC dataflow audit** across all basic blocks and branches to detect double-release (`rc_dec` twice without `rc_inc`) and cross-block use-after-release.
- Enforcing **all-8-width checked overflow traps** (`Int8`/`UInt8`/`Int16`/`UInt16`/`Int32`/`UInt32`/`Int`/`UInt64`), shift-range `E0412` guards, and real source-line diagnostics uniformly across LLVM AOT, Cranelift JIT, and WasmDirect, while eliding traps to zero runtime overhead whenever `proved_no_overflow` holds.

### Pillar 4 · Verified Core Self-Hosting & Exhaustive Completeness Gate
To steadily shrink the remaining trusted compiler base without inflating compiler complexity:
- **Exhaustive Zero-Wildcard Completeness Auditor** ([completeness.rs](../crates/taut-verify/src/completeness.rs), `taut audit-completeness`, [docs/completeness-matrix.md](completeness-matrix.md)): Compile-time exhaustive match over all 148 AST/MIR/Scalar/KernelRule variants, Cartesian `ScalarKind × Operation` parity checks, and cross-cutting `Verification Properties × Proof Tiers`, with live anti-drift tests preventing documentation drift.
- **Self-Verified 6-Theory Proof Kernel** ([proof_kernel_ref.taut](../packages/taut-math-proofs/proof_kernel_ref.taut)): Full solver-free checkers + soundness lemmas for Farkas matrices, fixed-width BV bounds, EUF congruence closure, multi-clause RUP refutations, Alethe resolution/`la_generic`, and Dependent-Type equality, cross-audited live against Rust and Python kernels.
- **Verified Core MIR Chokepoint Module** ([verified_core_mir.taut](../examples/bootstrap/stage3/verified_core_mir.taut)): Implements Taut's core soundness chokepoints directly in Taut using *Correct-by-Construction* types — linear `UnsealedHandle → SealedHandle` sealing (making unsealed escape a compile-time linear type error), bounds-elided CFG well-formedness, fixed-point `Tot`/`Div` call-graph termination analysis, and refined container store checks.
- **Stage-3 Bit-Exact Self-Hosting Fixed Point with Live Linear Gate** ([taut_selfhost.taut](../examples/bootstrap/stage3/taut_selfhost.taut) + [verify_fixed_point.sh](../examples/bootstrap/stage3/verify_fixed_point.sh)): Wires `@linear pub record UnsealedIrModule` → `UnsealedIrModule::seal()` → `pub record SealedIrModule where ...` → `finish_verified_ir` directly into `compile_taut_file` (enforced statically by `taut check` AND self-compiled with 0% Rust across Stage-2 → Stage-3 → Stage-4), proving bit-exact `SHA-256(Stage-3) == SHA-256(Stage-4)` on both `.ll` IR and `.o` machine code on every CI run.

### External Industry Evaluation & Verification Stability (`D-28` / `D-29` / `D-30` / `D-31`)
To measure soundness, completeness, ergonomics, and SMT stability against **external, non-self-authored standards** (rather than internal tests alone), Taut maintains a continuously gated six-part external evaluation and TCB-narrowing suite:
1. **89-Task Clean-Room Industry Standards Corpus & SV-COMP Scoreboard** ([benchmarks/verification/SCOREBOARD.md](../benchmarks/verification/SCOREBOARD.md), [scripts/eval_formal_benchmarks.py](../scripts/eval_formal_benchmarks.py), [LICENSE_AND_PROVENANCE.md](../benchmarks/verification/LICENSE_AND_PROVENANCE.md)): 89 clean-room MIT tasks (57 `SAFE` / 32 `UNSAFE`, SV-COMP max 146/146) spanning **VerifyThis / VSTTE**, **SV-COMP**, **Rust-Systems / D-27**, **Advanced Algorithms/Graphs/Concurrency/IEEE-754**, and **Industry Standards** (CLRS AVL/RB-Tree, Tarjan SCC, Peterson's mutex + Sewell x86-TSO FIFO store-buffer unfenced vs `MFENCE`, Linux Seqlock, Raft Election + Multi-Term Log Matching & Leader Completeness, MPSC channel conservation, SEI CERT-C INT30/32/33-C, NIST Juliet / CWE-125/190/191/369/404/415, IEEE-754-2019 rounding/signed-zero/NaN, FIX basis-points settlement, HACL*/BearSSL constant-time masking, and RFC 8439 ChaCha20 Quarter-Round `@verify.checkfree` block). Scored with official SV-COMP asymmetric penalties (`+2`/`+1`/`-16`/`-32`, hard gate `WrongTrue == 0`), Dual-Kernel proof audit (Rust + Python, 1,290 certs), MIR reference execution parity, `L0Fast` offload %, and Proof-to-Code annotation ratio.
2. **Grammar-Based, 8-Family Deep 5-Way, Random Recursive-AST & Malformed-Input Fuzzers + Nightly Continuous Fuzzing** ([scripts/fuzz_verify_soundness.py](../scripts/fuzz_verify_soundness.py), [scripts/fuzz_deep_compiler_5way.py](../scripts/fuzz_deep_compiler_5way.py), [scripts/fuzz_random_ast_5way.py](../scripts/fuzz_random_ast_5way.py), [fuzz_malformed_robustness.rs](../crates/taut-verify/tests/fuzz_malformed_robustness.rs)): Procedurally synthesizes single-unit, deeply composed 8-family, and arbitrary recursive random-AST programs across all 5 oracles (`WrongTrue == 0`, 100% fault-kill rate, `live_objects == 0`), plus 1,035 malformed/mutated/512-deep nested inputs enforcing 0 panics, 0 stack overflows, and bounded latency — supplemented by the `nightly-continuous-fuzz` CI job running 540 daily UTC-seed-rotated randomized cases.
3. **Mariposa-Style Verification Stability Auditor** ([scripts/audit_mariposa_stability.py](../scripts/audit_mariposa_stability.py)): Sweeps every `SAFE` benchmark (57 tasks × 5 perturbations = 285 runs) across `TAUT_SMT_SEED` solver seeds (`42, 101, 2026, 7919, 99991`), contract-clause permutations, and parameter alpha-renaming to verify `STABLE_PASS == 100%` and `UNSTABLE == 0` (zero SMT butterfly instability).
4. **TCB Narrowing — Corpus-Wide Live `cvc5` Alethe Replay & 89-Benchmark AST↔MIR Lowering Audit** ([alethe.rs](../crates/taut-prove/src/alethe.rs), [scripts/audit_alethe_coverage.py](../scripts/audit_alethe_coverage.py), [ast_mir_lowering_audit.rs](../crates/taut-verify/tests/ast_mir_lowering_audit.rs)): Audits all 185 emitted L0 kernel steps across a 12-benchmark multi-track slice in both Rust and Python zero-solver kernels, exports live `cvc5` Alethe proofs across all 43 emitted `.smt2` VCs with strict Rust==Python zero-solver replay parity on CI, and systematically audits all 89 benchmarks + adversarial desugaring boundaries via `audit_ast_mir_differential_strict` (0 `ast_accepted_mir_refuted` divergences).
5. **Blind-Style Adversarial Red-Team & Multi-Core C11 Runtime Concurrency Stress** ([adversarial_blind_audit.rs](../crates/taut-verify/tests/adversarial_blind_audit.rs), [multicore_concurrency_stress_e2e.rs](../crates/taut-cli/tests/multicore_concurrency_stress_e2e.rs)): Gates 24 independent adversarial exploit vectors fail-closed and stress-tests compiled multi-threaded `AtomicInt` CAS loops, MPMC `Channel`s, `Mutex` ledgers, and M:N `async` coroutines across JIT and repeated LLVM AOT `-O2` runs with mandatory `live_objects == 0`.
6. **C11 Runtime Sanitizers Gate (`ASan + UBSan + TSan`)** ([scripts/audit_rt_sanitizers.py](../scripts/audit_rt_sanitizers.py), `TAUT_SANITIZE`): Verifies both ASan heap-OOB and TSan data-race negative controls, then runs collections, CoW snapshot updates, and 5-part multi-core concurrency/Biased-RC/`detach M` stress workloads under `ASan+UBSan` and `TSan` with 0 memory/UB/data-race findings and `live_objects == 0` (zero overhead when `TAUT_SANITIZE` is unset).
7. **Verified Taut Runtime Microkernel Bootstrap & Mechanized Lean 4 Metatheory (`D-32`)** ([packages/taut-rt-core/rt_core.taut](../packages/taut-rt-core/rt_core.taut), [scripts/audit_rt_core_bootstrap.py](../scripts/audit_rt_core_bootstrap.py), [proofs/lean4/CoreTautSoundness.lean](../proofs/lean4/CoreTautSoundness.lean), [scripts/audit_lean4_soundness.py](../scripts/audit_lean4_soundness.py)): Bootstraps 9 critical C11 runtime arithmetic/slice/ring/wait-hint/`sysmon` kernels into `@mem.no_heap` + `@verify.checkfree` + `@verify.model_check` pure Taut fused into C11 PAL via `alwaysinline` ThinLTO IR (108,000 differential checks, 0 residual calls, 0-byte binary overhead), and machine-checks 7 Core Taut soundness metatheorems (Type Preservation, Refinement Soundness, Exact-Once Linear Conservation, Ghost Non-Interference, Progress) in Lean 4 with 0 `sorry` and 0 custom axioms.

---

## 3. Explicit Remaining TCB Inventory (Honest Disclosure)

Even with all 4 pillars active, the following components remain in Taut's trusted computing base and are transparently documented:
1. **LLVM backend machine-code lowering & system linker (`SelectionDAG`/`GlobalISel` → asm → `.o`)** (MIR → pre-opt IR and pre-opt IR → post-`O2` IR are validated by `--validate-lowering`, while LLVM's final target codegen and linker remain trusted).
2. **Z3 / cvc5 SMT solver** for proof obligations outside the 5 kernel-audited & Alethe-checked theories (e.g. nonlinear real/integer arithmetic, arbitrary quantified array axioms, floating-point `QF_FP`).
3. **C11 OS/PAL shell** (`crates/taut-rt-src/c/`) and `@ffi` / `unsafe` OS boundaries (progressively narrowed by `packages/taut-rt-core/rt_core.taut` ThinLTO verified kernels, single-source C11, continuous ASan/TSan/UBSan CI gates, hardened closed-handle guards, and Perceus `live_objects == 0` invariants).
4. **Physical hardware execution** (ESP32, NVIDIA SM90/SM120, AMD ROCm) when tested via cross-compilation/QEMU/HIPRTC without attached physical boards.
