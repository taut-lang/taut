# `taut-kernel` — Formally Verified Pure-Taut Proof Kernel (`D-75` Stage 2)

A 100% Pure-Taut, zero-dependency, zero-Z3, Perceus-RC leak-free (`live = 0`) independent
proof certificate & dependent type checker that verifies Taut's own formal proof certificates —
closing the TCB loop (*"who verifies the verifier?"*).

## Architecture

Every `.taut` module is strictly `<= 1,000` LOC, uses canonical OOP `impl Type` style (`AGENTS.md` §3),
makes zero `StdIntrinsic` calls (`H10`), and passes `taut check --strict-overflow` with **0 `E0412`**.

| Module | Responsibility |
|---|---|
| `types.taut` | Zero-cost `@distinct` nominal IDs (`VarId`, `TermId`, `ClassId`, `RowIdx`, `LevelVal`, `LevelId`, `FVarId`, `CertVerdict`), `@ffi.repr(UInt8)` tag enums, `KernelErr` / `CheckResult`, overflow-checked `I64Math` |
| `farkas.taut` | Exact checked-`i64` Farkas linear-arithmetic UNSAT certificate checker (`w_i >= 0`, `sum w_i * a_ij == 0`, `sum w_i * c_i < 0`, fail-closed on overflow/residuals/negative weights) |
| `euf.taut` | Ground term parser, union-find forest (`ClassId`), fixed-point congruence closure, and explicit step-by-step EUF proof verifier (`AssertEq`, `Refl`, `Sym`, `Trans`, `Cong`, `ContraDiseq`) |
| `bv_bounds.taut` | Exact `BigInt` (`i128`-bounded) bitvector interval/bit-width/mask soundness checker (`Add`, `Sub`, `Mul`, `BitAnd`, `BitOr`, `Shl`, `Shr`, `Sext`, `require_no_wrap`, `[forbid_lo, forbid_hi]`) |
| `dep_level.taut` | Arena-based universe levels (`Zero`, `Succ`, `Max`, `IMax`, `Param`), normalization, `leq`/`eq_norm`, and pinned non-subsingleton `Prop` large-elimination guard |
| `dep_kernel.taut` | Flat arena-based De Bruijn terms (`Sort`, `BVar`, `FVar`, `Const`, `App`, `Lam`, `Pi`, `Let`, `Ind`, `Ctor`, `Rec`, `Fix`) with capture-avoiding `shift`, `subst`, `abstract_fvar`, and `subst_levels` |
| `dep_check.taut` | Fuel-bounded WHNF (`beta`/`delta`/`iota`/`zeta`, guarded `Fix`), definitional equality (`is_def_eq` with `eta` + proof irrelevance in `Prop`), and fail-closed bidirectional `infer_type`/`check_type` |
| `dep_guard.taut` | Structural termination checker (`DepFixGuard`) tracking strictly smaller inductive subterms across recursor minor premises and forbidding unapplied `Fix` escapes |
| `dep_inductive.taut` | Indexed inductive family verifier, strict positivity checker, non-subsingleton `Prop` large-elimination guard, automatic recursor (`I.rec`) generator, and standard prelude (`Nat`, `Eq`, `False`, `True`, `And`, `Or`) |
| `receipt.taut` + `dep_codec.taut` | Fail-closed SHA-256 JSON receipt & bundle auditor for BOTH `taut-kernel-proof-cert-v1` (`kernel_proofs.json`) and `taut-dep-kernel-cert-v1` (`dep_kernel_proofs.json`) |
| `main.taut` | Standalone Pure-Taut CLI (`taut-kernel verify <bundle.json> [--json]` and `taut-kernel --self-test`) |
| `kernel_test.taut` | Comprehensive positive proofs & adversarial forged/tampered certificate negative controls |
| `proofs/lean4/` | Auto-exported `TautSpecDefs.lean` + machine-checked `TautKernelMetatheory.lean` (`Lean 4 v4.36.0`, **104 theorems**, **0 `sorry`**, **0 custom axioms**) |

## Quickstart & Verification

```bash
# 1. Formal verification with strict 64-bit overflow proofs (0 E0412)
taut check --strict-overflow packages/taut-kernel/main.taut

# 2. Run positive + adversarial test suite on both LLVM AOT (`live=0`) and Zero-LLVM Kova
taut test --backend aot packages/taut-kernel/kernel_test.taut
taut test --backend kova packages/taut-kernel/kernel_test.taut

# 3. Build & run standalone zero-Z3 proof auditor CLI
taut build --backend kova -o build/taut-kernel packages/taut-kernel/main.taut
./build/taut-kernel --self-test
./build/taut-kernel verify path/to/kernel_proofs.json

# 4. Verify Lean 4 metatheory (0 sorry, standard axioms only)
cd packages/taut-kernel/proofs/lean4 && lake build && lake setup-file TautKernelMetatheory.lean
```
