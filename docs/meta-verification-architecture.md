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
        │       + Parallel Exact-Two's-Complement MIR Verifier (`mir_verify` M3–M5)
        │
        ├──► Emits `kernel_proofs.json` (Farkas + EUF + BV + SAT/RUP + SHA-256)
        │         ├──► [Pillar 1A] Rust Minimal Proof Kernel (`taut verify-proofs --solver kernel`)
        │         ├──► [Pillar 1B] Independent Python Auditor (`scripts/audit_proof_kernel_independent.py`)
        │         ├──► [Pillar 1C] Self-Verified Pure-Taut 5-Theory Kernel (`packages/taut-math-proofs/proof_kernel_ref.taut`)
        │         └──► [Pillar 1D] External Lean 4 Zero-`sorry` Export (`taut check --export-lean4`)
        ▼
   taut-mir (Typed SSA CFG) ──► [Pillar 3] Translation Validation (`--validate-lowering`)
        │                                   • QF_BV / QF_FPBV bit-exact MIR == LLVM IR
        │                                     (unbounded loops + break/continue, Enum/Option/Result, List/CoW, Float, Records, Calls)
        │                                   • Inter-block CFG Perceus RC balance & UAF audit
        ▼
   [Pillar 4] Verified Core Self-Hosting (`examples/bootstrap/stage3/verified_core_mir.taut` + Stage-3 Bit-Exact Fixed Point)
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
5. **Layer-3 De Bruijn LCF Kernel (`dep_kernel.rs`)**: Independent pure type-checker for constructive proofs (`proof fn`) with zero-`sorry` export to **Lean 4** (`taut check --emit-lean4`).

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

### Pillar 3 · End-to-End Lowering & Memory-Safety Translation Validation
Source verification is meaningless if code generation miscompiles verified IR or emits unbalanced Perceus reference-count operations. `taut build --validate-lowering` ([translation_validation.rs](../crates/taut-llvm/src/translation_validation.rs)) closes this gap by:
- Proving `QF_BV` / `QF_FPBV` bit-exact equivalence (`MIR == LLVM IR`) across all $2^{64k}$ inputs for scalar integer & IEEE-754 `Float` (`double`) functions, multi-arm `match`/`switch`, tagged `Option`/`Result`/multi-field `enum` payloads, `List` indexing/CoW mutation/`push`/`len`, bounded loops, **unbounded `while` loops (including `break` and `continue`) via inductive cutpoints**, scalar helper calls, and scalar record fields — each covered by fault-injection negative controls.
- Running a **CFG-level inter-block Perceus RC dataflow audit** across all basic blocks and branches to detect double-release (`rc_dec` twice without `rc_inc`) and cross-block use-after-release.

### Pillar 4 · Verified Core Self-Hosting
To steadily shrink the remaining trusted compiler base without inflating compiler complexity:
- **Self-Verified 5-Theory Proof Kernel** ([proof_kernel_ref.taut](../packages/taut-math-proofs/proof_kernel_ref.taut)): Full solver-free checkers + soundness lemmas for Farkas matrices, fixed-width BV bounds, EUF congruence closure, multi-clause RUP refutations, and Dependent-Type equality, cross-audited live against Rust and Python kernels.
- **Verified Core MIR Chokepoint Module** ([verified_core_mir.taut](../examples/bootstrap/stage3/verified_core_mir.taut)): Implements Taut's core soundness chokepoints directly in Taut using *Correct-by-Construction* types — linear `UnsealedHandle → SealedHandle` sealing (making unsealed escape a compile-time linear type error), bounds-elided CFG well-formedness, fixed-point `Tot`/`Div` call-graph termination analysis, and refined container store checks.
- **Stage-3 Bit-Exact Self-Hosting Fixed Point** ([taut_selfhost.taut](../examples/bootstrap/stage3/taut_selfhost.taut) + [verify_fixed_point.sh](../examples/bootstrap/stage3/verify_fixed_point.sh)): Compiles itself with 0% Rust across Stage-2 → Stage-3 → Stage-4, enforces L0 `E0401`/`E0402`/`E0433` (including unguarded `while` in `ghost fn`), and proves bit-exact `SHA-256(Stage-3) == SHA-256(Stage-4)` on both `.ll` IR and `.o` machine code on every CI run.

---

## 3. Explicit Remaining TCB Inventory (Honest Disclosure)

Even with all 4 pillars active, the following components remain in Taut's trusted computing base and are transparently documented:
1. **External `clang` / LLVM `-O3` optimizer & system linker** (mitigated for MIR->LLVM IR lowering by `--validate-lowering`, though post-IR LLVM backend passes are trusted).
2. **Z3 SMT solver** for proof obligations outside the 4 kernel-audited theories (e.g. nonlinear real/integer arithmetic, arbitrary quantified array axioms, floating-point `QF_FP`).
3. **C11 runtime kernel** (`crates/taut-rt-src/c/`) and `@ffi` / `unsafe` OS boundaries (mitigated by single-source C11, ASan/TSan/UBSan testing, hardened closed-handle guards, and Perceus `live_objects == 0` invariants).
4. **Physical hardware execution** (ESP32, NVIDIA SM90/SM120, AMD ROCm) when tested via cross-compilation/QEMU/HIPRTC without attached physical boards.
