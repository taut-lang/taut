# Assume-Guarantee Soundness Matrix (`packages/taut-compiler/verify/`)

**Status**: Authoritative Engineering & Formal Soundness Audit  
**Scope**: Pure-Taut Verifier (`tautc-pure`, `packages/taut-compiler/verify/`) — shifting from **100% Proof Coverage** to **End-to-End Formal Soundness**  
**Deferred Scope**: `Finite[Float]` / `UnitInterval[Float]` are explicitly kept **UNDER RESEARCH — DEFERRED** (documented in §3; semantics intentionally unchanged in this PR).

---

## 1. Executive Summary

Every fact that the verifier **assumes** into `L0Env` (parameter types, record invariants, narrow integer widths, container element bounds, callee `ensures`, MVS independence, and `@linear` typestates) MUST be **guaranteed** at every introduction boundary where a value of that type or state can be constructed, mutated, or passed.

An **Assume-Without-Guarantee asymmetry** creates a **False Green**: the verifier certifies `ok = true` with 0 unproved obligations (and may even emit a `taut-kernel` Farkas/BV certificate derived from the unguarded assumption!), while the compiled Kova binary can violate `ensures`, silently truncate values, or trap at runtime.

### Legend
| Marker | Meaning |
|---|---|
| `ENFORCED` | Already enforced prior to this PR (verified by audit + adversarial tests). |
| `FIXED IN THIS PR` | Assume-Without-Guarantee hole discovered by audit / fuzzer and closed fail-closed in this PR. |
| `UNDER RESEARCH (Finite)` | Explicitly deferred per design decision (`Finite[Float]` / `UnitInterval[Float]` IEEE-754 boundary semantics). |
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
| 14 | **`Finite[Float]` & `UnitInterval[Float]`**<br>`l0_checker.taut:636-637,1033-1075,1346-1368`, `l0_contracts.taut:299,648,699`, `l0_env.taut:45,382-400` | `UNDER RESEARCH (Finite)` | `UNDER RESEARCH (Finite)` | `UNDER RESEARCH (Finite)` | `UNDER RESEARCH (Finite)` | `UNDER RESEARCH (Finite)` | `UNDER RESEARCH (Finite)` | **Intentionally Deferred** — explicitly skipped in `ag_oblig_for_ast_type` (`l0_loop_invs.taut:1335`) and `ag_oblig_for_name_elem` (`l0_loop_invs.taut:1351`); see §3 |

### Minor Tracked Non-`Finite` Future Hardening Notes
- **`Map[K, V]` / `Set[T]` generic element refinements**: L0 does **not** currently seed refined value intervals from `Map.get(k)` into `L0Env` (so there is **no** Assume-Without-Guarantee asymmetry today). If `Map.get(k)` later seeds `V`'s refinement interval, `Map.insert(k, v)` / `m[k] = v` MUST simultaneously call `check_ag_oblig` on `v`.
- **Generic type-parameter instantiation (`fn box[T](x T)`)**: When a generic parameter `T` has unsigned trait bounds (`l0_checker.taut:642`), call-site monomorphized instantiation checks should be re-audited whenever bounded generic polymorphism expands beyond scalar traits.

---

## 3. Explicit Deferred Research Note: `Finite[Float]` & `UnitInterval[Float]`

Per explicit project scope, **`Finite[Float]` and `UnitInterval[Float]` enforcement semantics were NOT modified in this PR** and remain **`UNDER RESEARCH (Finite)`**.

### Exact Current Audit Footprint (As-Is)
1. **Assumed into `L0Env`**:
   - Parameter annotations `Finite[Float]` / `UnitInterval[Float]` seed `active_finite_vars` and `env.add_finite(p.name)` (`packages/taut-compiler/verify/l0_checker.taut:636-637`).
   - Preconditions `requires is_finite(x)`, `x.is_finite()`, and `!x.is_nan()` seed `active_finite_vars` (`l0_checker.taut:1033-1075`).
   - `let`/`assign` propagates finiteness via `expr_is_known_finite` (`l0_checker.taut:1346-1368`, `l0_eval_stmt.taut`), intersecting across control-flow merges (`l0_env.taut:1322,1366`).
2. **Checked today**:
   - Only checked in explicit `ensures` / `assert` clauses (`l0_contracts.taut:299,648,699`).
   - **Not** yet enforced at the 5 type-annotation boundaries (`let x Finite[Float] = 0.0 / 0.0`, `callee(nan)`, `return inf`, `Rec { v = inf }`), nor is `[0.0, 1.0]` interval checking active for `UnitInterval[Float]`.
3. **Why deferred**:
   - IEEE-754 floating-point arithmetic (`+`, `-`, `*`, `/`, `sqrt`, transcendental stdlib functions, rounding modes, subnormals, `-0.0` vs `+0.0`, and interval outward-rounding) requires a dedicated floating-point abstract domain (or explicit constructor/refinement protocol) so sound enforcement does not trigger massive false positives in numerical / ML (`taut-nn`, `taut-ai`) code.
   - `ag_oblig_for_ast_type` (`l0_loop_invs.taut:1335`) and `ag_oblig_for_name_elem` (`l0_loop_invs.taut:1351`) explicitly return `AgTypeOblig.none()` for `Finite` and `UnitInterval` so their behavior is 100% preserved until the floating-point soundness RFC lands.

---

## 4. Empirical Soundness Fuzzer Results (`scripts/fuzz_soundness.py`)

We built a deterministic, zero-flakiness differential soundness fuzzer (`scripts/fuzz_soundness.py`) covering **6 adversarial & random families**, compiling every verified-PASS random program with Kova and executing it against an exact Python reference oracle.

### BEFORE vs AFTER (`--seed 20261222 --cases 350`)

| Bug Family | Total Cases | BEFORE: Rejected | BEFORE: **FALSE GREENS** | AFTER: Rejected | AFTER: **FALSE GREENS** | Root Causes Closed |
|---|---:|---:|---:|---:|---:|---|
| `1_refinement_smuggling` (all 5 boundaries + nominal `where` + alias `where` + `record where` + narrow ints + `List[UInt8]`/`List[NonNegative]`) | 248 | 42 | **205** | 247 (+1 valid pos) | **0** | Full 6-boundary `AgTypeOblig` enforcement, `Type.from` base+bounds+`where`, `check_record_where_lit` + `check_escaped_record_wheres`, checked `.as(T)` (`E0413`), `check_list_elem_ag` |
| `2_arith_div_narrow_wrap` | 30 | 23 | **7** | 30 | **0** | `I64_MIN / -1`, `I64_MIN % -1`, unbounded `a / -1`, `a / b` (`b in [-2,-1]`), and `>>` shift bounds `[0, bits-1]` (`E0412`) |
| `3_callee_contract_early_ret` | 16 | 12 | **4** | 16 | **0** | `fn_can_reach_target` call-graph cycle guard blocking self-recursive & mutually-recursive circular `ensures` + blocking `Interval.bottom()` propagation |
| `4_container_bounds_loops` | 12 | 12 | **0** | 12 | **0** | Already sound (`E0410`) |
| `5_mvs_aliasing` | 8 | 8 (1 pos false-reject) | **0** | 7 (+1 valid pos) | **0** | MVS value copy (`let b = a`) copies dotted `a.*` -> `b.*` cleanly |
| `6_random_diff_oracle` (verify -> Kova compile & execute vs Python oracle) | 60 | 15 | **6 LIVE RUNTIME** | 21 (39 executed) | **0** | Closed 4 live runtime `record where` exploits returning `-5` while `ensures result >= 0` verified + 2 live runtime `(x & 511).as(UInt8)` truncations returning `255 != 511` |
| **TOTAL (`--seed 20261222`)** | **374** | **112** | **222 FALSE GREENS** | **333 (+41 valid)** | **0 FALSE GREENS** | **100% closure (0 false greens, 0 unexpected positive rejects; also 0/374 on secondary `--seed 20261299` with 44 Kova-executed diff cases)** |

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
   - All **13/13** Pure-Taut Wasm32 Playground presets (`taut_playground.wasm`, `0` imports, `live_objects=0`), `verify_test.taut`, `soundness_ag_test.taut` (75/75), `playground_test.taut` (5/5), `proof_coverage_test.taut`, `borrow_view_test.taut`, and `driver_test.taut` (61/61) pass with `live=0`.
