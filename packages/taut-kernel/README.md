# `taut-kernel` — Minimal Formally Verified Pure-Taut Mathematical Proof-Checking TCB (`<= 6,500 LOC`)

A 100% Pure-Taut, zero-dependency, zero-JSON, zero-crypto, zero-FS, zero-Z3, Perceus-RC leak-free
(`live = 0`) mathematical proof-checking kernel that verifies Taut's core proof obligations —
closing the TCB loop (*"who verifies the verifier?"*).

Non-TCB receipt auditing, JSON codecs, dependent preludes, CIC fragment runners, offline Lean
package scanning, spec mutation, and 3D trust-report formatting live in the sibling package
[`packages/taut-audit/`](../taut-audit/) (Layer 1, depending strictly downward on `taut-kernel`,
enforced by `arch_dag.txt` `H24` and `H16:tcb-boundary`).

## Architecture (`<= 6,500` Production LOC, 100% Proof Coverage, `16/16` Lean 4 Pins)

Every `.taut` module uses canonical OOP `impl Type` style (`AGENTS.md` §3), makes zero
`StdIntrinsic` calls (`H10`), zero `std.encoding.json` / `std.crypto` / `std.os.fs` /
`std.os.process` / `std.net` imports (`H16`, `H24`), and achieves **100% proof coverage**
(`LOCKED_100`, `ffi_max=0`).

| Module | Responsibility |
|---|---|
| `types.taut` | Zero-cost nominal IDs (`VarId`, `TermId`, `ClassId`, `RowIdx`, `LevelVal`, `LevelId`, `FVarId`, `CertVerdict`), `@ffi.repr(UInt8)` tag enums, `KernelErr` / `CheckResult`, overflow-checked `I64Math`, and pinned `receipt_sha256_len_valid` |
| `farkas.taut` | Exact checked-`i64` & `i128` wire Farkas linear-arithmetic UNSAT certificate checker (`w_i >= 0`, `sum w_i * a_ij == 0`, `sum w_i * c_i < 0`, fail-closed on overflow/residuals/negative weights) |
| `euf.taut` | Ground term parser, union-find forest (`ClassId`), fixed-point congruence closure, and explicit step-by-step EUF proof verifier (`AssertEq`, `Refl`, `Sym`, `Trans`, `Cong`, `ContraDiseq`) |
| `bv_bounds.taut` | Exact `BigInt` (`i128`-bounded) bitvector interval/bit-width/mask soundness checker (`Add`, `Sub`, `Mul`, `BitAnd`, `BitOr`, `Shl`, `Shr`, `Sext`, `require_no_wrap`, `[forbid_lo, forbid_hi]`) |
| `dep_level.taut` | Arena-based universe levels (`Zero`, `Succ`, `Max`, `IMax`, `Param`), full Lean 4 universe normalization, sound & complete bounded `leq`/`eq_norm`, and pinned non-subsingleton `Prop` large-elimination guard |
| `dep_kernel.taut` | Flat arena-based De Bruijn terms (`Sort`, `BVar`, `FVar`, `Const`, `App`, `Lam`, `Pi`, `Let`, `Ind`, `Ctor`, `Rec`, `Fix`) with capture-avoiding `shift`, `subst`, `abstract_fvar`, and `subst_levels` |
| `dep_guard.taut` | Structural termination checker (`DepFixGuard`) tracking strictly smaller inductive subterms across recursor minor premises and forbidding unapplied `Fix` escapes |
| `dep_inductive.taut` | Indexed inductive family verifier, strict positivity checker, non-subsingleton `Prop` large-elimination guard, and automatic recursor (`I.rec`) generator |
| `dep_check.taut` | Fuel-bounded WHNF (`beta`/`delta`/`iota`/`zeta`, guarded `Fix`), definitional equality (`is_def_eq` with `eta` + proof irrelevance in `Prop`), fail-closed bidirectional `infer_type`/`check_type`, and `DepAxiomPolicy` |
| `main.taut` | Minimal zero-JSON/zero-FS core CLI (`taut-kernel --self-test` and `taut-kernel --help`) |
| `kernel_test.taut` + `dep_soundness_test.taut` | Core mathematical positive proofs & adversarial soundness (`K1`–`K6`, `K8`) negative controls |
| `proofs/lean4/` | Auto-exported `TautSpecDefs.lean` + machine-checked `TautKernelMetatheory.lean` (`Lean 4 v4.36.0`, **0 `sorry`**, **0 custom axioms**) |

## Quickstart & Verification

```bash
# 1. Verify 100% full proof coverage & Lean 4 token-hash pins (16/16)
taut check --proof-coverage --require-full-coverage packages/taut-kernel
taut verify-proofs --pins packages/taut-kernel/proofs/pins.txt --root packages/taut-kernel

# 2. Run pure mathematical TCB test suites on Kova
taut test --backend kova packages/taut-kernel/kernel_test.taut
taut test --backend kova packages/taut-kernel/dep_soundness_test.taut

# 3. Verify Lean 4 metatheory (0 sorry, standard axioms only)
cd packages/taut-kernel/proofs/lean4 && lake build && lake setup-file TautKernelMetatheory.lean
```
