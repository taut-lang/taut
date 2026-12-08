# Taut Meta-Verification Architecture: Proving the Verifier Sound & Complete

> **Core Question (*Quis custodiet ipsos custodes?*)**: How do we establish high assurance that Taut's own formal verification stack (`taut-verify`, `taut-prove`, `taut-mir`, `taut-llvm`) is **sound** (never accepts an unsafe program) and **relatively complete** (consistently proves valid programs in its decidable fragments), without falling prey to circular reasoning?

---

## 1. Theoretical Boundary: Gödel, Rice & Practical Meta-Verification

By Gödel's Second Incompleteness Theorem and Rice's Theorem, no Turing-complete verification system can prove its own consistency purely from within itself, nor can any single algorithm be simultaneously sound, complete, and decidable over general recursion and nonlinear arithmetic.

Production verified toolchains (CompCert, seL4, CakeML, Lean4Lean, Verus) resolve this via **TCB Minimization + Independent Cross-Verification + Empirical Soundness Oracles + End-to-End Lowering Proofs**. Taut adopts a **4-Pillar Meta-Verification Architecture**:

```
   Source (.taut)
        │
        ├──► [Pillar 2] Metamorphic Soundness Fuzzer & Completeness Gate
        │               (100+ randomized sound/unsound pairs: Verifier == MIR/JIT/AOT)
        ▼
   taut-verify (L0 + L1 Z3 + L2 ModelCheck + L3 DepKernel)
        │
        ├──► Emits `kernel_proofs.json` (Farkas + EUF + BV + SAT/RUP + SHA-256)
        │         ├──► [Pillar 1A] Rust Minimal Proof Kernel (`taut verify-proofs --solver kernel`)
        │         ├──► [Pillar 1B] Independent Python Auditor (`scripts/audit_proof_kernel_independent.py`)
        │         ├──► [Pillar 1C] External Lean 4 Zero-`sorry` Export (`taut check --emit-lean4`)
        │         └──► [Pillar 4]  Self-Verified Pure-Taut Kernel (`packages/taut-math-proofs/proof_kernel_ref.taut`)
        ▼
   taut-mir (Typed SSA CFG) ──► [Pillar 3] Translation Validation (`--validate-lowering`)
        │                                   • QF_BV bit-exact MIR == LLVM IR (acyclic, bounded, unbounded loops, calls)
        │                                   • Inter-block CFG Perceus RC balance & UAF audit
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

**Multi-Implementation Defense**:
- Every `kernel_proofs.json` bundle is verified by **three independent implementations**:
  1. The minimal Rust kernel ([proof_kernel.rs](../crates/taut-prove/src/proof_kernel.rs), zero external deps, WASM-compatible).
  2. An independent zero-dependency Python auditor ([scripts/audit_proof_kernel_independent.py](../scripts/audit_proof_kernel_independent.py)) implementing all four mathematical checks from scratch.
  3. A verified pure-Taut reference kernel ([packages/taut-math-proofs/proof_kernel_ref.taut](../packages/taut-math-proofs/proof_kernel_ref.taut)) whose own array bounds and arithmetic invariants are machine-checked by Taut.

### Pillar 2 · Metamorphic Soundness Fuzzer & Relative-Completeness Gate
Soundness of a program verifier is formally defined as:
$$\forall P.\; \text{Verify}(P) = \text{OK} \implies \forall \vec{v} \in \text{Pre}(P).\; \text{Eval}(P, \vec{v}) \text{ satisfies all safety \& postcondition assertions}$$

Because subtle frontend/verifier bugs often arise at feature interactions (e.g. short-circuit `&&` + `linear` types, `match` guards + side effects, `ghost` loops without `decreases`, `inout` aliasing, Liskov interface strengthening), Taut enforces two continuous CI suites:

- **Red-Team Soundness Suite** ([soundness_red_team.rs](../crates/taut-verify/tests/soundness_red_team.rs)): Permanent regression suite of adversarial exploit patterns that MUST fail closed (`inout` aliasing, `match` guard mutations, closure captures, linear control-flow leaks, `ghost` non-terminating loops, Liskov violations, L0 RREF edge cases).
- **Metamorphic Soundness & Relative-Completeness Gate** ([meta_soundness_and_completeness.rs](../crates/taut-verify/tests/meta_soundness_and_completeness.rs)):
  - **Soundness Direction**: Mutates verified seed programs with single semantic faults (off-by-one, wrong operator, dropped invariant, broken termination, skipped linear release, strengthened impl precondition). Every single unsound mutant MUST be rejected; every accepted program MUST match MIR reference evaluation with 0 violations.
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
- Proving `QF_BV` bit-exact equivalence (`MIR == LLVM IR`) across all $2^{64k}$ inputs for scalar functions, multi-arm `match`/`switch`, bounded loops, **unbounded `while` loops via inductive cutpoints**, scalar helper calls, and scalar record fields.
- Running a **CFG-level inter-block Perceus RC dataflow audit** across all basic blocks and branches to detect double-release (`rc_dec` twice without `rc_inc`) and cross-block use-after-release.

### Pillar 4 · Bootstrapped Self-Verification
To steadily shrink the remaining trusted compiler base:
- Taut's own proof certificate verifier (`FarkasUnsat` + `ResolutionUnsat`) is implemented and verified in pure Taut (`packages/taut-math-proofs/proof_kernel_ref.taut`).
- Stage-3 self-hosting (`examples/bootstrap/`) verifies bit-exact SHA-256 fixed-point compilation (`Stage-3 == Stage-4`) on every CI run.

---

## 3. Explicit Remaining TCB Inventory (Honest Disclosure)

Even with all 4 pillars active, the following components remain in Taut's trusted computing base and are transparently documented:
1. **External `clang` / LLVM `-O3` optimizer & system linker** (mitigated for MIR->LLVM IR lowering by `--validate-lowering`, though post-IR LLVM backend passes are trusted).
2. **Z3 SMT solver** for proof obligations outside the 4 kernel-audited theories (e.g. nonlinear real/integer arithmetic, arbitrary quantified array axioms, floating-point `QF_FP`).
3. **C11 runtime kernel** (`crates/taut-rt-src/c/`) and `@ffi` / `unsafe` OS boundaries (mitigated by single-source C11, ASan/TSan/UBSan testing, hardened closed-handle guards, and Perceus `live_objects == 0` invariants).
4. **Physical hardware execution** (ESP32, NVIDIA SM90/SM120, AMD ROCm) when tested via cross-compilation/QEMU/HIPRTC without attached physical boards.
