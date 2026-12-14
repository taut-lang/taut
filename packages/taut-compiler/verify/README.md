# `packages/taut-compiler/verify` — Pure-Taut Semantic Verifier & Safety Checker (`D-75` Stage 2 Phase 4)

A **100% Pure-Taut, zero-Rust, zero-Z3** semantic typechecker, L0 interval abstract interpreter, `taut-kernel` proof-certificate verifier, and formal safety rules engine built directly on top of [`packages/taut-compiler/syntax/`](../syntax/) and [`packages/taut-kernel/`](../../taut-kernel/).

## Architecture

| Module | Role |
|---|---|
| `types.taut` | Zero-cost nominal `@distinct` IDs (`TypeId`, `SymId`, `ScopeId`, `ObligId`, `GateId`), `@ffi.repr(UInt8)` tags (`TyKind`, `DiagCode`, `ProofTier`, `SymKind`, `LinearState`, `GatePolarity`), `TypeTable`, `SymTable`, `VerifiedHir`, `VerifyReport` |
| `resolve.taut`, `resolve_expr.taut` | Two-pass symbol & type resolver producing `VerifiedHir`; enforces `DEF-137` (`E0205` static-method-on-instance), `DEF-123` (`E0205` variant-pattern mismatch), `E0301` (match exhaustiveness), `D-63` (`E0235` package-private fields), and `D-54`/`D-71` (`@distinct` isolation & bare `@distinct` index rejection) |
| `l0_interval.taut` | 13 Lean-4-pinned interval lattice & 64-bit signed overflow kernels + `Interval` OOP abstract domain (`add`/`sub`/`mul`/`div`/`rem`/`bitand`/`bitor`/`shl`/`shr`/`join`/`intersect`/`widen`) |
| `l0_bridge.taut` | `KernelProofBridge` certifying linear/relational inequalities via `taut_kernel.FarkasChecker` and machine bounds/non-zero divisors via `taut_kernel.BvBoundsChecker`; `L0Env`, branch condition refinement, and zero-Z3 concrete counterexample probe (`E0414`) |
| `l0_checker.taut` | `L0Verifier` discharging `E0410` (bounds), `E0411` (`where`/contracts), `E0412` (`--strict-overflow` vs `wrapping {}`), `E0413` (non-zero divisor), and `E0414` (concrete counterexample) |
| `safety_rules.taut`, `safety_flow.taut`, `safety_helpers.taut` | 7 Lean-4-pinned safety decision kernels + flow-sensitive `SafetyChecker`: `E0821` (`@linear` typestate), `D-72` `E0763` (`DEF-130` `@verify.gate`/`@verify.requires_gate` outcome-polarity CFG dominance), `D-72` `E0823` (`DEF-131` N-hop anti-mint-and-consume provenance), and `E0703` (ghost non-interference) |
| `main.taut` | `PureVerifier.check_source` pipeline + standalone CLI (`check <file.taut> [--strict-overflow] [--json]`, `--self-test`, `--help`) |
| `verify_test.taut` | 13 positive/negative test suites covering every diagnostic code, `taut_kernel` certificates, all 20 pinned kernels, and Perceus `live=0` parity on LLVM AOT & Kova |
| `proofs/lean4/` | Machine-checked Lean 4 (`v4.36.0`) soundness metatheory (`VerifyMetatheory.lean` importing exported `TautSpecDefs.lean`, `0 sorry`, `0` custom axioms) + `proofs/pins.txt` (`20/20` wired pins) |

## Quickstart & Verification

```bash
# 1. Formal verification under --strict-overflow (0 E0412)
taut check --strict-overflow packages/taut-compiler/verify/main.taut

# 2. Unit & integration tests on LLVM AOT (Perceus live=0) and Kova
taut test --backend aot packages/taut-compiler/verify/verify_test.taut
taut test --backend kova packages/taut-compiler/verify/verify_test.taut

# 3. Standalone CLI build & self-test
taut build packages/taut-compiler/verify/main.taut --backend kova --opt O2 -o /tmp/taut-verify-pure
/tmp/taut-verify-pure --self-test
/tmp/taut-verify-pure check --strict-overflow --json packages/taut-compiler/verify/l0_interval.taut

# 4. Machine-checked Lean 4 soundness proofs & 20/20 strict-wired pin audit
(cd packages/taut-compiler/verify/proofs/lean4 && lake build && lake setup-file VerifyMetatheory.lean)
(cd packages/taut-compiler/verify && LEAN_PATH="$PWD/proofs/lean4/.lake/build/lib/lean" \
  taut verify-proofs --pins proofs/pins.txt --root . --scan . --strict-wired --lean proofs/lean4/VerifyMetatheory.lean)
```
