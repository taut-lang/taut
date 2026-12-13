# 2026-12-13 Empirical Study: Taut Systems Programming & Automatic Verification

This directory archives the three pure-text Chinese research reports from the 2026-12-13 empirical evaluation of Taut as a systems programming language and cross-language verification engine:

- [`taut-study.zh.md`](taut-study.zh.md) — Main 18-section empirical study covering cross-language semantics, specification sensitivity (6 AArch64 encoders × 122 mutations), nested opaque call composition, incremental verification latency (`wasmvm`), performance/memory boundaries, Lean 4 collaboration, and verification receipt transparency.
- [`cross-language.zh.md`](cross-language.zh.md) — Deep dive on cross-language verification guarantees (`Beh(S) ⊆ Beh(M)` vs `Beh(B) ⊆ Beh(S)`), pre-optimization obligation preservation, and dual-track source/IR pipelines.
- [`taut-vs-lean.zh.md`](taut-vs-lean.zh.md) — Side-by-side empirical comparison of Taut 0.6.1 and Lean 4.36.0 across bitvector mutation detection, runtime workloads, and proof/implementation collaboration boundaries.

## Baseline Snapshot

- **Repository / Commit**: `taut @ ad1b6cfb` (`taut 0.6.1`), Z3 5.4.2, Clang/LLVM 22.1.8, rustc 1.100.0, Zig 0.16.0, Lean 4.36.0 (Apple M4 Max, macOS).
- **Extracted Pure-Text Fixtures**: The 6-encoder × 122-mutation AArch64 benchmark suite from §09 lives under [`benchmarks/verification/arm64_enc_mutations/`](../../../benchmarks/verification/arm64_enc_mutations/). Binary study archives (`.pdf`, `.zip`) are intentionally kept out of Git.

## Status Updates Since the Study Snapshot (`ad1b6cfb`)

1. **Linker duplicate symbol warning (`libkova.a --no-runtime`)**: Fixed in **Taut PR #237** (`taut-kova/build.rs` archive guard) and **Kova PR #11** (`--no-runtime` static library packaging).
2. **Static IR & machine-code validators catching latent compiler bugs**:
   - **Taut PR #238 (`DEF-26`)**: `taut-llvm`'s new static Perceus RC verifier (`rc_verify.rs`) caught a latent loop-carried `match` fallthrough stale-RC handle UAF on its first CI run.
   - **Kova Wave 11 PR #12 (`DEF-27`)**: Always-on `emit_clobber_verify.taut` caught 4 latent emitter register clobbers on its first run (AArch64 `M_ADD_OVF` 8/16b `x16`, x86_64 `M_SDIV`/`UDIV` `r10`, `M_SHL`/`LSHR`/`ASHR` `r10`, `M_MADD` `r11`).
3. **Verifier precision, ergonomics & receipt transparency (Fixed in Taut PR #239)**:
   - **§10 Nested opaque call ANF binding**: Proof-only path-conditioned ANF result variables instantiate callee `ensures` without hoisting branch-guarded calls (`opaqueFull` passes with 0 `V1004`; `opaqueFullSplitBad` still refuted with `load=80, n=7 -> 8`).
   - **§09 Fixed-width `QF_BV` bitvector encoding, pure-predicate reuse & macro spans**: All 122 strengthened AArch64 encoder mutations are refuted with concrete counterexamples (`0 pass / 122 refuted / 0 unknown`), pure boolean predicate helpers verify identically to inline conjunctions, and comptime template macro diagnostics preserve call-site spans instead of reporting line 1.
   - **§16 Tiered verification receipts**: `crates/taut-verify/src/receipt.rs` exposes explicit per-function and module breakdowns (`applicable`, `proved_lean4`, `proved_z3_l0`, `unknown`, `skipped`, `refuted`, `trust_boundaries`) without summing across heterogeneous verification layers.
4. **Tracked Follow-ups**:
   - **§12 Incremental private-body invalidation (`pkg_meta_plan.rs`)**: Tracked for PR #240.
   - **§15 Kova `ir_clamp_u16` Lean body binding**: Tracked in Kova to bind Lean audit theorems directly to production definitions via `@verify.lean`.
