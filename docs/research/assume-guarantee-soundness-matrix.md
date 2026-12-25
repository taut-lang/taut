# Assume-Guarantee Soundness Matrix (`packages/taut-compiler/verify/`)

**Status**: Authoritative Engineering & Formal Soundness Audit  
**Scope**: Pure-Taut Verifier (`tautc-pure`, `packages/taut-compiler/verify/`) — shifting from **100% Proof Coverage** to **End-to-End Formal Soundness**  
**Milestone F1 Status**: `Finite[Float32/64]` & `UnitInterval[Float32/64]` are **VERIFIED (F1)** end-to-end across all 6 boundaries (`B1`–`B6`) + cross-module `--emit-sig` separate checking + MIR/KBC `nnan`/`ninf` backend audit, backed by pure-integer IEEE-754 abstract interpretation, 13 mechanized Lean 4.36.0 theorems (`0 sorry`, `26` `#print axioms`-checked metatheorems in `VerifyMetatheory.lean`), and Soundness Fuzzer Family 7 (`0` false greens across 92 adversarial/positive float cases).

---

## 1. Executive Summary

Every fact that the verifier **assumes** into `L0Env` (parameter types, record invariants, narrow integer widths, container element bounds, callee `ensures`, MVS independence, and `@linear` typestates) MUST be **guaranteed** at every introduction boundary where a value of that type or state can be constructed, mutated, or passed.

An **Assume-Without-Guarantee asymmetry** creates a **False Green**: the verifier certifies `ok = true` with 0 unproved obligations (and may even emit a `taut-kernel` Farkas/BV certificate derived from the unguarded assumption!), while the compiled Kova binary can violate `ensures`, silently truncate values, or trap at runtime.

### Legend
| Marker | Meaning |
|---|---|
| `ENFORCED` | Already enforced prior to this PR (verified by audit + adversarial tests). |
| `FIXED IN THIS PR` | Assume-Without-Guarantee hole discovered by audit / fuzzer and closed fail-closed in the baseline AG soundness PR. |
| `VERIFIED (F1)` | IEEE-754 `Finite[Float32/64]` & `UnitInterval[Float32/64]` soundness verified end-to-end across all 6 boundaries + cross-module `--emit-sig` + MIR/KBC `nnan`/`ninf` audit (Milestone F1). |
| `N/A` | Boundary does not apply to this assumption class. |
| `GAP (file:line)` | Known remaining gap with exact source coordinates. |

---

## 2. Complete Assume-Guarantee Symmetry Matrix (All 5 Introduction Boundaries + Container/Cast Sites)

The **5 canonical introduction boundaries** audited for every assumption seeded into `L0Env`:
1. **B1 — `let`/`var` Binding**: `let x T = expr` / `var x T = expr`
2. **B2 — Reassignment**: `x = expr`, compound assignment (`x -= k`, `x += k`), and `inout` parameter mutation
3. **B3 — Return / Tail**: `return expr` and implicit function tail expression against declared return type
4. **B4 — Call-Site Arg**: `callee(arg)`, `obj.method(arg)`, and nominal `Type.from(arg)`
5. **B5 — Record Construction & Field Mutation**: `Rec { field = expr }`, `r.field = expr`, and record-`where` escape on `return`/call/`let`-copy/assign/`push`
6. **B6 — Container Element Writes & Checked Casts**: `[e0, e1]`, `[e; n]`, `List.filled(n, v)`, `xs.push(v)`, `xs[i] = v`, and checked `.as(T)`

| # | Assumption Seeded Into `L0Env` (Exact Seed Sites) | B1: `let`/`var` | B2: Reassign / `inout` | B3: `return` / Tail | B4: Call Arg / `.from` | B5: `Rec { f }` & `r.f =` | B6: Container / `.as(T)` | Enforcement Sites (`packages/taut-compiler/verify/`) |
|---|---|---|---|---|---|---|---|---|
| 1 | **`NonNegative[T]`** (`x >= 0` + base `T` width)<br>`l0_checker.taut:630`, `l0_eval_expr.taut:1151`, `l0_eval_stmt.taut:1266` | `FIXED IN THIS PR` | `FIXED IN THIS PR` | `FIXED IN THIS PR` | `FIXED IN THIS PR` | `FIXED IN THIS PR` | `FIXED IN THIS PR` | `l0_loop_invs.taut:1261-1388` (`AgTypeOblig`), `l0_counterexample.taut:704-836,880-896,952-998,1022-1092`, `l0_eval_expr.taut:1150-1208,1268-1292`, `l0_eval_stmt.taut:350,618` |
| 2 | **`Positive[T]`** (`x >= 1` + base `T` width)<br>`l0_checker.taut:632`, `l0_eval_expr.taut:1151`, `l0_eval_stmt.taut:1266` | `FIXED IN THIS PR` | `FIXED IN THIS PR` | `FIXED IN THIS PR` | `FIXED IN THIS PR` | `FIXED IN THIS PR` | `FIXED IN THIS PR` | Same unified `AgTypeOblig` pipeline (rejects `0`, negatives, and base-width overflow with `E0414`/`E0411`) |
| 3 | **`NonZero[T]`** (`x != 0` + base `T` width)<br>`l0_checker.taut:634`, `l0_eval_expr.taut:1165` | `FIXED IN THIS PR` | `FIXED IN THIS PR` | `FIXED IN THIS PR` | `FIXED IN THIS PR` | `FIXED IN THIS PR` | `FIXED IN THIS PR` | `l0_counterexample.taut:768-787` (enforces `iv_div_nonzero` or `env.excludes_const(k, 0)`; closes `safe_div(10, 0)` smuggling) |
| 4 | **Nominal `type Name = Base where P`** (`is_distinct = true`)<br>`l0_checker.taut:621,652`, `l0_ergonomics.taut:1419` | `ENFORCED` (nominal `E0205` + unsat `E0414`) | `ENFORCED` (nominal `E0205` + unsat `E0414`) | `ENFORCED` (nominal `E0205` + unsat `E0414`) | `FIXED IN THIS PR` (`Type.from(...)` full base+bounds+`where`) | `ENFORCED` (nominal `E0205`) | `ENFORCED` (nominal `E0205`) | `resolve.taut:729` (strict nominal isolation), `l0_counterexample.taut:720-730,985-998` (`Type.from` checks narrow base + interval + non-interval `where` e.g. `self != 0`, `self != 80`, unsatisfiable `where`) |
| 5 | **Transparent `alias Name = Base where P`** (`is_distinct = false`)<br>`l0_checker.taut:621,652`, `l0_ergonomics.taut:1419` | `FIXED IN THIS PR` | `FIXED IN THIS PR` | `FIXED IN THIS PR` | `FIXED IN THIS PR` | `FIXED IN THIS PR` | `FIXED IN THIS PR` | `l0_loop_invs.taut:1350-1388` unfolds transparent alias bounds + `where_expr` across all 6 boundaries |
| 6 | **Record `where` Invariants** (`record R { ...; where P }`)<br>`l0_checker.taut:715-746`, `l0_bitvec.taut:658` | `FIXED IN THIS PR` (`let copy = mutated_r`) | `FIXED IN THIS PR` (`r.f = bad` tracked; `inout` exit + mid-escape) | `FIXED IN THIS PR` (mutated record return escape) | `FIXED IN THIS PR` (mutated record call arg + method receiver) | `FIXED IN THIS PR` (literal `lit_env` + nested `o.inner.f = bad`) | `FIXED IN THIS PR` (`xs.push(mutated_r)`, `xs[i] = mutated_r`) | `l0_eval_expr.taut:1293-1438` (`check_record_where_lit` capture-avoiding `lit_env` w/ `$arg:` tags, `bool_facts`, `lin_le`, `rel_le`, `sym_lin`), `l0_counterexample.taut:904-949` (`check_escaped_record_wheres`), `l0_contracts.taut` (`ExMatch` in `verify_pred_expr`), `l0_counterexample.taut:1095-1308` |
| 7 | **Narrow Integer Widths** (`Int8`, `UInt8`, `Int16`, `UInt16`, `Int32`, `UInt32`, `UInt64`, `USize`, `ISize`)<br>`l0_checker.taut:615-629`, `l0_eval_expr.taut:50,212,226,415` | `FIXED IN THIS PR` | `FIXED IN THIS PR` | `FIXED IN THIS PR` | `FIXED IN THIS PR` | `FIXED IN THIS PR` | `FIXED IN THIS PR` (`List[UInt8]` + checked `.as(T)`) | `l0_loop_invs.taut:1330-1388`, `l0_counterexample.taut:704-767,1000-1092` (checked `.as(T)` emits `E0413`; `.wrapping_as(T)` & `wrapping {}` stay explicit; high-bit `UInt64` bitmasks preserved safely when source is already unsigned) |
| 8 | **Arithmetic / Division / Shift Safety** (`I64_MIN / -1`, `I64_MIN % -1`, `/ 0`, `<<`, `>>`, narrow arith)<br>`l0_div_forall.taut:1260-1340`, `l0_eval_expr.taut:40-260` | `ENFORCED` | `ENFORCED` | `ENFORCED` | `ENFORCED` | `ENFORCED` | `FIXED IN THIS PR` (`I64_MIN / -1`, `I64_MIN % -1`, `>>` out-of-range) | `l0_div_forall.taut:1280-1325` (`I64_MIN / -1`, `I64_MIN % -1` -> `E0412`; `>>` shift bounds `[0, bits-1]` -> `E0412`; narrow `<<` & `~a` bounds sound) |
| 9 | **Callee `ensures` & Recursive Summaries**<br>`l0_eval_expr.taut:833,1042`, `l0_div_forall.taut:1357` | `ENFORCED` (via expr eval) | `ENFORCED` | `ENFORCED` (early `return` + tail + `inout`) | `FIXED IN THIS PR` (cycle guard blocks circular `ensures`) | `ENFORCED` | `N/A` | `l0_eval_expr.taut:1210-1248` (`fn_can_reach_target` call-graph DFS), `l0_div_forall.taut:1357-1415` (`eval_callee_ensures_ret` rejects self/mutual recursive cycles & blocks `Interval.bottom()` propagation) |
| 10 | **Container Lengths (`len_map`, `lt_len`, `le_len`, `eq_len`)**<br>`l0_checker.taut:747-756`, `l0_eval_stmt.taut`, `l0_eval_expr.taut:370-420` | `ENFORCED` | `ENFORCED` (`push`/`pop`/`clear` update & invalidate) | `ENFORCED` | `ENFORCED` (callee `requires` + `inout` length transfer) | `ENFORCED` (`r.xs` dotted length tracking) | `ENFORCED` (`xs[i]` Farkas `E0410`) | `l0_eval_expr.taut:340-415`, `l0_loops.taut`, `l0_env.taut` (`E0410`; 0 false greens in Family 4) |
| 11 | **MVS Exclusivity & Value Independence** (`inout` aliasing, copy isolation, branch/loop invalidation)<br>`l0_call_contracts.taut`, `l0_eval_stmt.taut`, `l0_env.taut` | `FIXED IN THIS PR` (`let b = a` copies dotted `a.*` -> `b.*`) | `ENFORCED` (branch/loop field invalidation) | `ENFORCED` | `ENFORCED` (`E0820` overlapping `inout`) | `ENFORCED` | `ENFORCED` | `l0_eval_expr.taut:1130-1143` (copies tracked dotted fields on value copy; `a.x = 99` leaves `b.x` intact), `l0_env.taut:677` (unified `invalidate_var`) |
| 12 | **`Reads` / `Writes` Frame Summaries & Effects**<br>`frame.taut`, `effects.taut`, `l0_checker.taut` | `ENFORCED` | `ENFORCED` | `ENFORCED` | `ENFORCED` | `ENFORCED` | `ENFORCED` | `frame.taut`, `effects.taut`, `l0_call_contracts.taut` (callee frame invalidation on non-pure/mutating calls) |
| 13 | **`@linear` Typestate Obligations (`E0821`) & `@verify.gate` (`E0763`)**<br>`safety_rules.taut:398`, `safety_flow.taut` | `ENFORCED` | `ENFORCED` | `ENFORCED` | `ENFORCED` | `ENFORCED` | `ENFORCED` | `safety_rules.taut:398`, `main.taut:89,299-310` (must-consume & no-double-consume across branches/loops) |
| 14 | **`Finite[Float32/64]` & `UnitInterval[Float32/64]`** (`is_finite(x)` strict `≠ NonNaN`; target-format F32/F64 bounds; `[0.0, 1.0]` interval)<br>`l0_float_finite.taut:133`, `l0_checker.taut:638`, `l0_pred_ext.taut:201,317,461`, `l0_float_domain.taut:1138-1246` | `VERIFIED (F1)` | `VERIFIED (F1)` | `VERIFIED (F1)` | `VERIFIED (F1)` (incl. `--emit-sig` & `mod_a.fn`) | `VERIFIED (F1)` | `VERIFIED (F1)` (`List[Finite[T]]`, `List[UnitInterval[T]]`, checked `.as(Float32)`) | `l0_float_domain.taut`, `l0_float_eval.taut`, `l0_float_finite.taut`, `trait_law_calls.taut` (`method_can_reach_target`, `eval_mod_qual_fn_call`, `copy_record_where_floats`, `expr_may_be_non_reflexive`), `l0_contracts.taut:713`, `l0_container_view.taut:740`, `driver/sig_emit.taut`; see §3 |

### Minor Tracked Non-`Finite` Future Hardening Notes
- **`Map[K, V]` / `Set[T]` generic element refinements**: L0 does **not** currently seed refined value intervals from `Map.get(k)` into `L0Env` (so there is **no** Assume-Without-Guarantee asymmetry today). If `Map.get(k)` later seeds `V`'s refinement interval, `Map.insert(k, v)` / `m[k] = v` MUST simultaneously call `check_ag_oblig` on `v`.
- **Generic type-parameter instantiation (`fn box[T](x T)`)**: When a generic parameter `T` has unsigned trait bounds (`l0_checker.taut:642`), call-site monomorphized instantiation checks should be re-audited whenever bounded generic polymorphism expands beyond scalar traits.

---

## 3. Milestone F1: `Finite[Float32/64]` & `UnitInterval[Float32/64]` End-to-End IEEE-754 Soundness

Milestone F1 closes Row 14 end-to-end across all 6 boundaries (`B1`–`B6`) in Pure Taut (`0` runtime `Float` dependency — 100% deterministic integer 17-digit scientific decimal arithmetic, Wasm32 & Stage-2 self-host safe):

1. **Strict `NonNaN` vs `Finite` Lattice Separation (`l0_float_domain.taut`, `l0_float_eval.taut`, `l0_env_ext.taut`, `l0_scope.taut`, `trait_law_calls.taut`)**:
   - Split `non_nan_vars` (`!x.is_nan()` and IEEE-754 reflexivity `x == x` / `!(x != x)`) cleanly from `finite_vars` (`is_finite(x)`). `is_non_nan_var(x) == is_finite_var(x) || has_non_nan(x)` (`Finite ⇒ NonNaN`, NEVER `NonNaN ⇒ Finite`, eliminating the `+Inf` counterexample across both `!x.is_nan()` and `x == x`!).
   - Closed IEEE-754 NaN-producing reflexivity false greens in `l0_contracts.taut:713`, `trait_law_calls.taut:374-455`, and `l0_container_view.taut:740`: `(a / b) == (a / b)` (`0.0 / 0.0 = NaN`), `(x - x) == (x - x)` / `(a + b) == (a + b)` / `(x * y) == (x * y)` under `!is_nan` (`+Inf - +Inf`, `+Inf + -Inf`, `+Inf * 0.0`), `(a % b) == (a % b)`, pure float calls (`mk_nan() == mk_nan()`), and `List[Float64]` views (`xs[0] == xs[0]`) are all rejected fail-closed, while `Finite + Finite` / `Finite * Finite` remain soundly `NonNaN` (never `NaN`) and `is_finite`/`is_nan`/`is_infinite` are registered as pure observers (`l0_float_eval.taut`) so querying them never clobbers known float facts.
   - Exact soundness across `clone_env`, `join`, `widen`, `invalidate_var`, block scope commit (`commit_float_scope`), record `where` copying (`copy_record_where_floats` incl. `explicit_finite_vars`), `while`-loop / `inout`-callee / conditional mutation invalidation, `if is_finite(x)` / `if !x.is_nan()` / `if x == x` branches, and dominating early-exit guards (`if !is_finite(r) { return ... }`).
2. **Target-Format IEEE-754 Float Literal Rounding & Overflow (`l0_float_domain.taut:53-70,138-532`, `l0_float_finite.taut:108-131`)**:
   - `DecFloat.parse_lit` parses arbitrary decimal/scientific literals in exact 17-digit significance with sticky tail tracking (`has_tail`) against IEEE-754 binary32 RNE overflow (`3.4028235677973366e38`, max finite `3.4028234663852886e38`) and binary64 RNE overflow (`1.7976931348623158e308`, max finite `1.7976931348623157e308`).
   - Rejects `1e40` / `4e38` / `3.5e38` / `1e40f32` in `Float32` / `Finite[Float32]` and `1e309` / `1e400` in `Float64` / `Finite[Float64]`; accepts `±0.0`, subnormals (`1.0e-40f32`, `1e-45f32`), `3.4e38f32`, and `1.7e308` within target format.
3. **Exact Arithmetic Preservation, Cross-Module `--emit-sig`, & Fail-Closed Boundaries (`l0_float_eval.taut`, `l0_float_finite.taut`, `trait_law_calls.taut`, `driver/sig_emit.taut`)**:
   - **Ergonomic plain float arithmetic**: `x + y`, `x - y`, `x * y`, `x / y` on `Finite[T]` produce plain `Float32`/`Float64` with zero spurious errors (`l0_eval_expr.taut`, `l0_loops.taut:1370-1420`, `l0_counterexample.taut:856`).
   - **Automatically preserved (IEEE-754 exact)**: unary `-x`, `x.abs()`, `UnitInterval[T] * UnitInterval[T]` (RNE-closed in `[0.0, 1.0]`), `1.0 - UnitInterval[T]`, bounded Softmax shift (`|x|, |y| <= 1e100 -> y - max(x, y)`), bounded division when BOTH numerator upper bound AND positive denominator lower bound (`|b| >= B_min > 0`) guarantee `|a| / |b| <= MAX_FINITE(target)`, widening `Finite[Float32] -> Finite[Float64]`, and dominating `is_finite(r)` guards.
   - **Fail-closed rejections (`E0411`/`E0413`/`E0414`)**: `!x.is_nan()` / `x == x` (`+Inf`) into `Finite[T]`; `a / b` with `|a| <= 1e100 && |b| <= 1e100 && b != 0` or `b > 0.0` (`1e100 / 1e-300 = +Inf`); Softmax `[-DBL_MAX, +DBL_MAX]` intermediate overflow (`y - max(x, y)` and `(a + b) / 2.0`); unbounded `Finite op Finite` narrowed directly to `Finite`; `else`-branch escape; unbounded `Float64 -> Float32` narrowing; `List[Finite[T]]` / `List[UnitInterval[T]]` & `record` field smuggling; mutually recursive methods (`S.f <-> S.g` blocked by `method_can_reach_target`); module-qualified calls (`eval_mod_qual_fn_call` enforcing `bind_call_args_l0`, `check_call_params_ag`, and `check_callee_requires_clauses`); and cross-module `--emit-sig` separate checking (`SigEmitter.emit_verified_source` + `check_caller_against_sig`, `sig_trait_laws_test.taut`).
4. **MIR / KBC Backend `nnan`/`ninf` Fast-Math Audit (`packages/taut-compiler/mir/` & `driver/pipeline.taut`)**:
   - **Zero unsafe `nnan`/`ninf`/`fast` propagation confirmed**:
     - `packages/taut-compiler/mir/lower_expr.taut:546-573` lowers float binary arithmetic (`+`, `-`, `*`, `/`) strictly to `OpAdd`/`OpSub`/`OpMul`/`OpDiv` with default empty `MirIntMeta` (zero fast-math flags).
     - `packages/taut-compiler/mir/kbc_buf.taut:24-29,821-851` and `packages/taut-compiler/mir/kbc_emit.taut:700-895` define ONLY integer/memory KBC flags (`K_FLAG_NONE=0`, `K_FLAG_NSW=2`, `K_FLAG_NUW=4`, `K_FLAG_OVF=8`, `K_FLAG_NOESCAPE=64`, `K_FLAG_VOLATILE=128`); zero `nnan`/`ninf`/`nsz`/`fast` float flags exist anywhere in MIR or KBC, and every `K_OP_FADD`/`FSUB`/`FMUL`/`FDIV`/`FNEG`/`FEXT`/`FTRUNC`/`SITOFP`/`UITOFP`/`FPTOSI`/`FPTOUI` emits strictly `K_FLAG_NONE`.
     - `packages/taut-compiler/driver/pipeline.taut:645-685` (`build_mir_lower_config`) maps ONLY integer `ProvedSiteKind` flags (`MpfNsw`..`MpfCast`); `VerifiedHir.float_sites` (`l0_checker.taut:1324-1353`) is monotonically tainted (`clean = proved & ~tainted`) and NEVER marks unbounded `Finite op Finite` (`a + b`, `s / m`) as `FsFiniteF32`/`FsFiniteF64`, preventing future LLVM/Kova consumers from ever emitting `nnan`/`ninf` poison from operand finiteness alone.
5. **Mechanized Lean 4.36.0 Theorems (`packages/taut-compiler/verify/proofs/lean4/VerifyMetatheory.lean:411-652`, `0 sorry`, std-only axioms)**:
   - 13 Milestone F1 theorems (`26` `#print axioms`-checked metatheorems in `VerifyMetatheory.lean`): `thm_finite_implies_non_nan`, `thm_non_nan_not_implies_finite_pos_inf`, `thm_neg_preserves_finite`, `thm_unit_interval_mul_closed`, `thm_unit_interval_mul_rne_closed`, `thm_f64_div_overflow_witness` (`(2^53 - 1) * 2^971 < 10^400`), `thm_bounded_div_finite_sound`, `thm_f32_literal_overflow_witness`, `thm_f32_widening_to_f64_sound`, `thm_float_join_sound`, `thm_eq_refl_iff_non_nan_not_finite`, `thm_softmax_dblmax_shift_overflow_witness`, and `thm_ieee_binop_nan_soundness`.

---

## 4. Empirical Soundness Fuzzer Results (`scripts/fuzz_soundness.py`)

We built a deterministic, zero-flakiness differential soundness fuzzer (`scripts/fuzz_soundness.py`) covering **7 adversarial & random families** (including Milestone F1's Family 7: `7_finite_float_ieee754`), compiling every verified-PASS random program with Kova and executing it against an exact Python reference oracle.

### BEFORE vs AFTER (`--seed 20261222 --cases 400`)

| Bug Family | Total Cases | BEFORE: Rejected | BEFORE: **FALSE GREENS** | AFTER: Rejected | AFTER: **FALSE GREENS** | Root Causes Closed |
|---|---:|---:|---:|---:|---:|---|
| `1_refinement_smuggling` (all 5 boundaries + nominal `where` + alias `where` + `record where` + narrow ints + `List[UInt8]`/`List[NonNegative]`) | 248 | 42 | **205** | 247 (+1 valid pos) | **0** | Full 6-boundary `AgTypeOblig` enforcement, `Type.from` base+bounds+`where`, `check_record_where_lit` + `check_escaped_record_wheres`, checked `.as(T)` (`E0413`), `check_list_elem_ag` |
| `2_arith_div_narrow_wrap` | 30 | 23 | **7** | 30 | **0** | `I64_MIN / -1`, `I64_MIN % -1`, unbounded `a / -1`, `a / b` (`b in [-2,-1]`), and `>>` shift bounds `[0, bits-1]` (`E0412`) |
| `3_callee_contract_early_ret` | 16 | 12 | **4** | 16 | **0** | `fn_can_reach_target` call-graph cycle guard blocking self-recursive & mutually-recursive circular `ensures` + blocking `Interval.bottom()` propagation |
| `4_container_bounds_loops` | 12 | 12 | **0** | 12 | **0** | Already sound (`E0410`) |
| `5_mvs_aliasing` | 8 | 8 (1 pos false-reject) | **0** | 7 (+1 valid pos) | **0** | MVS value copy (`let b = a`) copies dotted `a.*` -> `b.*` cleanly |
| `6_random_diff_oracle` (verify -> Kova compile & execute vs Python oracle) | 60 | 15 | **6 LIVE RUNTIME** | 16 (44 executed) | **0** | Closed 4 live runtime `record where` exploits returning `-5` while `ensures result >= 0` verified + 2 live runtime `(x & 511).as(UInt8)` truncations returning `255 != 511` |
| `7_finite_float_ieee754` (NonNaN/`x==x` vs Finite `+Inf`, target-format F32/F64 overflow, `1e100/1e-300`, Softmax `[-DBL_MAX,+DBL_MAX]` overflow, mutation invalidation, NaN reflexivity, mutual method cycles, mod-qualified calls, all 6 boundaries, `UnitInterval`) | 92 | 0 (deferred) | **80** | 80 (+12 valid pos) | **0** | Split `non_nan_vars` vs `finite_vars` (incl. `x == x`), target-format `DecFloat` RNE overflow check, outward-rounded `FloatInterval`, NaN-aware reflexivity + container view gating, `method_can_reach_target`, `eval_mod_qual_fn_call`, full `B1`–`B6` + `--emit-sig` enforcement |
| **TOTAL (`--seed 20261222`)** | **466** | **112** | **302 FALSE GREENS** | **408 (+58 valid)** | **0 FALSE GREENS** | **100% closure (0 false greens, 0 unexpected positive rejects; also 0/466 on secondary `--seed 20261299` with 43 Kova-executed diff cases)** |

### Highlighted Live Runtime False Greens Caught & Killed
1. **Runtime `ensures result >= 0` Violation Returning `-5` (Family 6, 4 cases)**:
   - Pattern: `var s = Span { lo = 0, hi = 10 }; s.lo = 15; read_span(s)` where `Span` declares `where lo <= hi` and `read_span(s)` has `ensures result >= 0 { s.hi - s.lo }`.
   - **BEFORE**: Verifier assumed `s.lo <= s.hi` inside `read_span` without checking `s`'s invariant when the mutated local `s` escaped at the call site. Verifier returned `ok = true` (0 unproved), Kova compiled & ran it, and the binary printed `-5` — violating its own formally "verified" postcondition!
   - **AFTER**: `check_escaped_record_wheres` rejects the escape fail-closed (`E0414`/`E0411`).
2. **Runtime Silent Truncation `255 != 511` via Unproved `.as(UInt8)` (Family 6, 2 cases)**:
   - Pattern: `(x & 511).as(UInt8)` outside `wrapping { ... }`.
   - **BEFORE**: Verifier assumed `.as(UInt8)` always produced `[0, 255]` without proving the operand fit in `[0, 255]`, while Kova truncated `511` to `255` (disagreeing with mathematical integer equality / silent data loss).
   - **AFTER**: `check_proved_as_cast` requires proving target bounds on checked `.as(T)` (`E0413`), directing intentional truncation to explicit `.wrapping_as(T)`.
3. **Container Element Refinement Smuggling (`List[UInt8]`, `List[NonNegative[Int]]`, 5 false greens)**:
   - Pattern: `let xs List[UInt8] = [-1]; xs[0]` (or `[256]`, `xs.push(-1)`, `xs[0] = -1`, `List.filled(2, -1)`, `List[NonNegative[Int]] = [-1]`) with `ensures result >= 0`.
   - **BEFORE**: `ExIndex` seeded `[0, 255]` from element type `UInt8`, while list literals, `.push`, `xs[i] = v`, and `List.filled` never checked elements against `UInt8` / `NonNegative[Int]`!
   - **AFTER**: `check_list_elem_ag` enforces element `AgTypeOblig` at all 5 container-element write sites (`E0414`/`E0411`).

---

## 5. Precision Preservation (Zero False-Positive Regressions on Real Codebases)

Closing 222 soundness holes required pairing fail-closed enforcement with sound precision improvements so real self-hosting code remains 100% green:
1. **Strict Nominal Isolation vs Redundant Re-Checking**: Nominal `type T = Base where P` (`is_distinct = true`) is strictly isolated by `Resolver.types_compatible` (`resolve.taut:729`) and fully verified at `T.from(...)` (`l0_counterexample.taut:985`), preventing false positives when nominal IDs (`CtValId`, `ExprId`, `SkippedCount`) flow through `Option`/`match`.
2. **High-Bit `UInt64`/`USize` Bitmasks**: Signed 64-bit interval tracking treats bit-63-set constants (`0xcbf29ce484222325u64`, `0xFFFFFFFFFFFFFFFFu64`) as `Interval.top()`; `check_ag_oblig` safely accepts already-unsigned sources into `UInt64`/`USize` while still rejecting `-1` or signed `Int` smuggling.
3. **Enum `.tag()`, `~a`, Narrow `<<`, `Bytes[i]`**: `ExField` enum variant type inference (`l0_bitvec.taut`), `.tag()` return bounds, `UnBitNot`, in-range `BinShl`, and `Bytes[i] -> [0, 255]` keep bit-level kernel code 100% proved.
4. **Match-Guarded Record `where` Invariants**: Sound `ExMatch` support in `verify_pred_expr` (`l0_contracts.taut`), `propagate_match_arm_narrow_facts`, `seed_let_bool_match_and_callee_facts`, and `apply_active_bool_implies` (using `refine_env_from_cond_subst`) verify real enum-tagged record invariants like `EndpointCoverageSummary` (`packages/taut-kernel/receipt_coverage.taut`) while rejecting broken enum/field combinations (`E0414`).
5. **Exact 2-Valued Parity Lattice & Constant Modulo**: Sound `Parity` (`Even`/`Odd`/`Unknown`) in `l0_ast_effects.taut`, expression & callee return-type parity inference (`eval_expr_parity` in `l0_loop_narrow.taut` with non-circular recursion guard), and exact constant modulo evaluation (`verify_const_mod_and_parity_pred` in `l0_counterexample.taut`) genuinely verify `alias Odd/Even` (`date-record` `add_odds(3, 5) -> Even` and all 13/13 Wasm32 Playground presets) while rejecting unsound parity claims (`add_odds(3, 4)`, `Odd + Even -> Even`, `Odd + Odd -> Odd`, circular `fake_even`) fail-closed (`E0411`/`E0414`).
6. **Verified Zero Regressions**:
   - All **18/18** `packages/taut-kernel/` modules remain at **100.0% default-ON proof coverage** (`443/443`, `tot_ext == 16`, `tot_need == 0`).
   - All **13/13** Pure-Taut Wasm32 Playground presets (`taut_playground.wasm`, `0` imports, `live_objects=0`), `verify_test.taut`, `float_finite_test.taut` + `soundness_ag_test.taut` (80/80), `playground_test.taut` (5/5), `proof_coverage_test.taut` (`taut-kernel` 18/18 + `TrueS2ToS3Bootstrap`), `borrow_view_test.taut`, and `driver_test.taut` pass with `live=0`.
