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
| `dep_level.taut` | Arena-based universe levels (`Zero`, `Succ`, `Max`, `IMax`, `Param`), full Lean 4 universe normalization (`Succ(Max)` distribution, `IMax` zero/nonzero/associativity/distribution), sound & complete bounded `leq`/`eq_norm` (`p = 0` / `p = Succ p` splitting, fail-closed at depth > 64 or > 8 splits), and pinned non-subsingleton `Prop` large-elimination guard |
| `dep_kernel.taut` | Flat arena-based De Bruijn terms (`Sort`, `BVar`, `FVar`, `Const`, `App`, `Lam`, `Pi`, `Let`, `Ind`, `Ctor`, `Rec`, `Fix`) with capture-avoiding `shift`, `subst`, `abstract_fvar`, and `subst_levels` |
| `dep_check.taut` | Fuel-bounded WHNF (`beta`/`delta`/`iota`/`zeta`, guarded `Fix`), definitional equality (`is_def_eq` with `eta` + proof irrelevance in `Prop`), and fail-closed bidirectional `infer_type`/`check_type` |
| `dep_guard.taut` | Structural termination checker (`DepFixGuard`) tracking strictly smaller inductive subterms across recursor minor premises and forbidding unapplied `Fix` escapes |
| `dep_inductive.taut` | Indexed inductive family verifier, strict positivity checker, non-subsingleton `Prop` large-elimination guard, automatic recursor (`I.rec`) generator, and standard prelude (`Nat`, `Eq`, `False`, `True`, `And`, `Or`) |
| `dep_p3_prelude.taut` + `dep_p3_parse.taut` + `dep_p3_exec.taut` | Native Layer-3 P3 zero-axiom prelude (`Nat` with definitional truncated `Nat.sub`, `Eq.{u}`, `Fin[N]` + `Fin.elim0.{u}`, `AccNat` + `AccNat.wf_rec.{u}`), `DepUniverseGraph` cycle detector, and offline plan replayer |
| `receipt.taut` + `dep_codec.taut` + `receipt_axioms.taut` + `receipt_dep_bind.taut` | Fail-closed SHA-256 JSON receipt & bundle auditor for `taut-kernel-proof-cert-v1`, `taut-dep-kernel-cert-v1`, `taut-cic-fragment-v1`, and `taut-receipt-v1` (explicit transitive axiom policy & `dep_kernel_bindings` seals) |
| `main.taut` | Standalone Pure-Taut CLI (`taut-kernel verify <bundle.json> [--json]` and `taut-kernel --self-test`) |
| `kernel_test.taut` | Comprehensive positive proofs & adversarial forged/tampered certificate negative controls |
| `proofs/lean4/` | Auto-exported `TautSpecDefs.lean` + machine-checked `TautKernelMetatheory.lean` (`Lean 4 v4.36.0`, **0 `sorry`**, **0 custom axioms**) |

## Supported Universe & Dependent Proof Fragment (P2 / P3)

- **Universe Level Algebra (`dep_level.taut`)**: Supports `Zero` (`Prop`), `Succ`, `Max`, `IMax`, and named universe parameters `Param(u)`. `normalize` enforces exact identities (`Succ(Max a b) = Max(Succ a, Succ b)`, `IMax(a, 0) = 0`, `IMax(0, b) = b`, `IMax(a, b) = Max(a, b)` for `is_definitely_nonzero(b)`, `IMax` distribution over `Max`, and `IMax(a, IMax(b, c)) = IMax(Max(a, b), c)`). `leq` / `eq_norm` uses bounded Lean 4 `p = 0` vs `p = Succ p` case-splitting on irreducible `IMax` right-hand parameters (max `8` splits, max depth `64`; fails closed to `false` beyond budget — never returns a false positive). Soundness of all normalization and case-split rules is mechanized with `0 sorry` in `proofs/lean4/TautKernelMetatheory.lean`.
- **P2 Checked Proof Steps (`taut-kernel-proof-cert-v1`)**: Offline zero-Z3 replay of `FarkasUnsat` (`omega()`), `BvBoundsUnsat` (`bv()`), `EufUnsat` / `EqualSubst` (`rfl()`/`refl()`, `rw(h)`/`rewrite(h)`/`rw_rev(h)`, verified lemma calls, and equality `calc { ... }` chains), preserving D-80 IEEE-754 `NaN` non-reflexivity.
- **P3 Dependent Proof Types (`taut-dep-kernel-cert-v1` / `taut-cic-fragment-v1`)**: Strictly positive indexed `@proof.inductive` families (`Type[u]`/`Prop`), unbounded inductive `Nat` with truncated subtraction (`0 - 1 == 0`), `Fin[N]` + replayable omitted impossible `match` branches (`Fin[0]`, `Fin[n]` with `n == 0`, disjoint indexed constructors), `AccNat` well-founded recursion, and explicit transitive axiom auditing (zero hidden axioms; `sorryAx` always rejected under strict no-sorry policy).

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
