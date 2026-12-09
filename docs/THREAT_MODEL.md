# Taut Verification Threat Model & Assurance Boundaries

> **Authoritative Trust Model** — Governs Taut's verification receipts (`taut check --receipt-out`),
> bounded human review (`taut receipt diff`), TCB boundaries (`H16`), and adversarial red-teaming.
> For finalized engineering rules, see [`docs/DECISIONS.md`](DECISIONS.md) (`D-11`–`D-17`, `D-24`).

---

## 1. Conditional Correctness Promise

Every `taut check --receipt-out <path>` run emits a SHA-256-sealed **Verification Receipt** (`taut-receipt-v1`) recording the verified specification surface, transitive unverified assumptions, proof-tier metrics, and taint flags.

**Promise:**
> **If** verification runs in an uncompromised execution environment (e.g., an isolated CI runner),
> **and** a human reviewer (or policy gate) audits and accepts **only** two bounded surfaces:
> 1. **The Specification Surface** (`requires`, `ensures`, `where` refinements, and their full transitive `spec_cone_sha256` dependency cone), and
> 2. **The TCB Audit Receipt** (every disclosed assumption: `unsafe`, `extern "C"`, `@ffi.c_src`, `@verify.opaque`, Z3-only uncertified obligations, and taint flags),
> **and** `taut check` exits `0` with an untainted receipt,
> **then** verified safe Taut code obeys its stated specifications, preserves memory/bounds/overflow/linear-resource safety, and satisfies exact runtime parity across MIR, JIT, LLVM AOT, and Wasm32.

---

## 2. Adversarial Contributor & Reward-Hacking AI Agent Model

Formal verification claims a property holds for *all* valid inputs. When external contributors or AI coding agents author code, contracts, and proofs, they have an incentive to make `taut check` exit `0` without discharging the intended property:

| Adversarial Vector | Concrete Attack Example | Taut Defense |
|---|---|---|
| **Indirect specification tampering** | Leaving `pub pure fn sort(...) ensures is_sorted(result)` untouched in a PR diff while editing upstream helper `is_sorted` to return `true`. | **Transitive `spec_cone_sha256`** hashes the full body of every helper `fn`, `const`, `type`, `record`, and `enum` transitively referenced by any contract/refinement. `taut receipt diff` flags `INDIRECT SPEC CHANGE` even when the caller's own signature is unchanged. |
| **Hidden unverified boundaries** | Slipping `unsafe { ... }`, `extern "C"`, `@ffi.c_src(...)`, or `@verify.opaque` into a transitive helper or upstream dependency. | **Transitive Assumption Propagation** walks the call graph and surfaces every reachable `unsafe_block`, `unsafe_fn`, `extern_ffi`, `unverified_c_src`, and `opaque_spec` at the top level of the receipt (`assumptions` + `assumptions_sha256`). |
| **Fail-open CLI / test omission** | Passing `*_test.taut` under `taut.toml` expecting silent skip, or tampering with receipt JSON. | Fail-closed package loader guard asserts explicit entry files are loaded; receipts are sealed with canonical `receipt_sha256` checked by `taut receipt inspect --verify`. |
| **Metaprogramming / AST injection** | Injecting keywords, whitespace, or arbitrary tokens via `unquote_ident(...)`, or performing OS/network I/O in `comptime`. | `taut-syntax` `comptime` evaluator is strictly pure in-memory (zero OS/FS/net APIs); `unquote_ident(...)` validates output against the canonical lexer fail-closed; `assert_post_expansion_closed` rejects any leaked macro/comptime/unquote sentinel. |
| **Forged / shortcut proofs** | Injecting `sorry`, custom `axiom`, `native_decide`, or tampered SHA-256 into exported Lean 4 / kernel / Alethe certificates. | `taut verify-proofs` independently replays zero-dep Rust (`proof_kernel`/`alethe`/`dep_kernel`) and independent Python (`scripts/audit_proof_kernel_independent.py`) checkers and rejects `sorry`/`admit`/`axiom`/`unsafe`/`implemented_by`/`native_decide` fail-closed. |
| **Self-confirming AI test loops** | Writing a verifier bug and a matching flawed test that passes together. | Continuous adversarial red-team suite (`crates/taut-cli/tests/redteam_adversarial_e2e.rs`), automated guard-mutation CI (`scripts/audit_guard_mutation.py`), AST ↔ MIR differential verification, and 3-way/4-way execution + exact Trap-Kind parity. |

---

## 3. Bounded Human Review & No Security Theater

Taut separates threats into **total structural defenses** vs. **explicit execution-environment assumptions**:

- **Total in-scope defenses** (enforced structurally by compiler, proof kernels, receipt generator, and CI):
  - No edit solely inside a verified function's implementation body (or Layer-2/Layer-3 `proof` / `ghost` proof steps) can alter `spec_cone_sha256` or silently introduce an unlogged assumption.
  - When `taut receipt diff old.json new.json` reports `[BOUNDED-REVIEW-CLEAN]` (0 direct spec changes, 0 indirect spec-cone changes, 0 assumption changes, both untainted PASS), reviewers can safely ignore implementation and proof body diffs.
- **Explicit out-of-scope assumptions** (not masked by bypassable band-aids):
  - An uncompromised CI/build host OS, Rust/LLVM/Z3 toolchain binaries, and uncompromised git checkout.
  - Semantic accuracy of user-written specifications and any `extern "C"` / `@ffi.c_src` / `unsafe` code explicitly listed in the receipt's `assumptions`.

---

## 4. Trusted Computing Base (TCB) Manifest

Taut minimizes the code that must be trusted without independently checked proof evidence. Search heuristics (L0 abstract domain heuristics, Z3 tactic search, Layer-3 LCF tactics) are **outside** the proof-checking TCB wherever certificates replay through the minimal kernels:

| TCB Component | Location | Trust Role & Enforcement (`H16`) |
|---|---|---|
| **Zero-Dep L0 Proof Kernel** | `crates/taut-prove/src/proof_kernel.rs` | Re-checks `FarkasUnsat`, `EufUnsat`, `BvBoundsUnsat`, `IntervalContains`, `ArraySelectStoreUnsat`, `RupUnsat` with zero external deps. |
| **Zero-Solver Alethe Checker** | `crates/taut-prove/src/alethe.rs` | Replays L1 SMT Alethe 2.0 proof scripts offline with zero Z3 dependency. |
| **Dependent Type Proof Kernel** | `crates/taut-prove/src/dep_kernel.rs` | Re-checks all Layer-3 LCF tactic output terms (De Bruijn, strict positivity, guarded `Fix`). |
| **Independent Reference Auditors** | `scripts/audit_proof_kernel_independent.py`, `packages/taut-math-proofs/proof_kernel_ref.taut` | Independent Python and self-hosted pure-Taut kernel implementations cross-checked 3-way. |
| **Typed SSA MIR Semantics Core** | `crates/taut-mir/src/{lib.rs,cfg_audit.rs,eval.rs,eval_builtins.rs}` | Canonical post-desugar semantics, linear CFG audit, and reference evaluator. |
| **Standalone Closed-World Resolver** | `crates/taut-verify/src/resolve.rs` | Pre-verification name, type, record-literal, specification, and lexical-scope closure with zero `"Any"` fallback (`G6`/`G8`). |
| **Receipt & Spec Cone Engine** | `crates/taut-verify/src/receipt.rs` | Canonical span-free `spec_cone_sha256`, transitive assumption tracking, and integrity sealing. |
| **External SMT / Lowering Anchors** | Z3 / cvc5 (for non-kernel L1 obligations) & `taut build --validate-lowering` | Disclosed in receipt (`z3_uncertified_l1`); MIR ↔ LLVM post-`O2` equivalence validated via `QF_BV`. |

---

## 5. Two-Phase Soundness Bug Management (`PHASE0_TRIPWIRE` SOP)

Whenever a soundness (false-positive / fail-open) defect is discovered in Taut's verifier, package loader, cache, or lowering:

1. **Phase 0 (Immediate Fail-Closed Containment):** Land the minimal strictly-monotonic fail-closed guard (`PHASE0_TRIPWIRE:<id>`) that rejects the affected pattern immediately, paired with a permanent negative-control regression test asserting refusal. Never leave a known soundness gap open behind a `// TODO`.
2. **Phase 1 (Root-Cause Fix & Cleanup):** Land the permanent architectural fix, completely remove the Phase-0 tripwire (zero commented or dead stubs), add guard-mutation coverage if applicable, and flip the regression test to verify exact positive/negative behavior.
