# Taut Formal Verification Best Practices

Taut is designed so everyday engineers write **ordinary, readable code** while the compiler automatically proves safety, business invariants, protocol compliance, and resource protocols — with **zero runtime overhead** and **zero annotation soup**.

---

## 1. The Progressive 3-Layer Mental Model

Most teams stay entirely in **Layer 0** and **Layer 1** and only opt into **Layer 2** for mathematical libraries, lock-free kernels, or consensus cores.

| Layer | Audience | Extra Syntax to Learn | Guarantees Earned |
|---|---|---|---|
| **Layer 0 · Everyday Code** | All developers | **0** | Bounds/overflow/div-zero proofs, memory safety (`live_objects == 0`), automatic private helper purity, automatic loop conservation, automatic structural induction |
| **Layer 1 · Engineering Contracts** | Business & systems developers (~95% of real-world needs) | **4 words**: `where`, `requires`, `ensures`, `assert` (plus `@linear record` & `old(x)`) | Ledger/inventory conservation, strict transaction & state-machine lifecycles, zero-boilerplate `inout self` invariant checks, API Liskov refinement |
| **Layer 2 · Expert Proofs** | Protocol, kernel, and math authors (`import std.proof`) | `ghost`, `by { ... }`, `assert P by { ... }` | Zero-Z3 De Bruijn dependent type kernel, LCF tactics + LSP Live Goal Panel, Iris concurrent separation logic, `--export-lean4`, `--validate-lowering` |

**Golden Rule**: Express domain invariants with **ordinary types** (`record ... where`, `type ... where`, `enum`, `trait`, `@linear record`) instead of inventing domain-specific annotations. Native types compose with generics, refactoring, IDE navigation, and serialization automatically.

---

## 2. Everyday Business & Systems Modeling (Zero Boilerplate)

### 2.1 Conservation Laws with `record ... where` + Automatic `where` Restoration (`D-65`)

For financial ledgers, inventory systems, MES flow balances, or quota pools, declare the conservation law directly on the `record` with `where`. On any mutable (`var` or `inout`) invariant-bearing record, Taut **automatically tracks multi-field mutations** and proves the invariant holds at scope/method exit, early `return`, and any whole-value escape (failing closed with `E0421`/`E0502` if any path breaks conservation):

```taut
pub record Inventory {
    avail Int
    reserved Int
    shipped Int
    total Int
} where avail >= 0 && reserved >= 0 && shipped >= 0 &&
    avail + reserved + shipped == total

impl Inventory {
    pub fn reserve(inout self, qty Int)
        requires qty > 0 && qty <= self.avail
        ensures self.reserved == old(self.reserved) + qty
    {
        self.avail -= qty
        self.reserved += qty
    }

    pub fn ship_reserved(inout self, qty Int)
        requires qty > 0 && qty <= self.reserved
        ensures self.shipped == old(self.shipped) + qty
    {
        self.reserved -= qty
        self.shipped += qty
    }
}
```

### 2.2 Automatic Private Purity & Automatic Induction

- **Private helpers do not need `pure`**: Module-local private `fn`s without side effects or `inout` parameters are automatically inferred pure and can be called directly in `requires`, `ensures`, `where`, `assert`, and `pub pure fn` bodies. Reserve explicit `pub pure fn` for public APIs that promise purity across package boundaries.
- **Automatic well-founded structural induction**: When direct L0/Z3 verification cannot discharge a postcondition involving a structurally decreasing recursive pure function, Taut automatically attempts base+step mathematical induction with zero extra attributes.

```taut
// Private helper: no `pure` keyword required
fn clamp_non_neg(x Int) Int {
    if x < 0 { 0 } else { x }
}

pub pure fn doubled_non_neg(x Int) Int
    ensures result >= 0
{
    clamp_non_neg(x) + clamp_non_neg(x)
}

pub pure fn tri_sum(n Int) Int {
    if n <= 0 { 0 } else { n + tri_sum(n - 1) }
}

// Proved automatically via base+step structural induction
pub fn tri_sum_non_neg(n Int) Int
    requires n >= 0
    ensures tri_sum(n) >= 0
{
    0
}
```

---

## 3. Assertions: `assert P` vs `assert { ...; P }` vs `assert P by { ... }`

Use the simplest form that discharges your goal:

| Form | When to Use | Runtime Cost |
|---|---|---|
| **`assert P`** | ~95% of cases: single-line invariant or sanity fact | Static proof (L0/Z3) |
| **`assert { ...; P }`** | ~4% of cases: forward multi-step derivation with local helper `let`s, intermediate `assert`s, or `reveal(...)` that should stay isolated from the outer Z3 context; the trailing boolean expression is the exported conclusion `P` | **0 bytes** (erased) |
| **`assert P by { ... }` / `by { ... }`** | ~1% of cases: backward tactic proofs (`induction`, `rewrite`) where the solver must know target `P` upfront, or folding a complex proof behind its headline claim `P` | **0 bytes** (erased) |

### Example: Scoped Forward Proof Block `assert { ...; P }`

```taut
pub fn discount_checkout(price Int, rate Int) Int
    requires price >= 0 && price <= 10000
    requires rate >= 0 && rate <= 100
    ensures result >= 0 && result <= price
{
    let final_price = price * (100 - rate) / 100
    assert {
        let keep = 100 - rate
        assert keep >= 0 && keep <= 100
        assert price * keep <= price * 100
        final_price <= price
    }
    final_price
}
```

### Example: Concise Tactic Theorem with `by { ... }` (Opt-In `import std.proof`)

When `ensures` already states the goal, a standalone theorem needs neither `proof fn` nor `ghost fn` — Taut automatically infers it as ghost-only (0-byte erased) and verifies every tactic step through the zero-Z3 De Bruijn kernel:

```taut
import std.proof

pub fn add_zero_right(n Int)
    ensures n + 0 == n
{
    by {
        intro n
        induction n
        refl
        rewrite ih
        refl
    }
}
```

---

## 4. Linear Typestate Best Practices (`Tx` / `FailedTx` / Obligation Tokens)

### 4.1 When to Use RAII `Drop` vs `@linear record`

- **Use `ops.Drop`** when a resource has **one unambiguous default cleanup** on scope exit (e.g., `File.close()`, `TcpStream.close()`, `MutexGuard.unlock()`).
- **Use `@linear record`** when an obligation requires an **explicit business decision on every control-flow path** — no silent drop, no copy, no double-use (`E0821`). Classic examples:
  - Database transactions (`commit` vs `rollback`)
  - Inventory/payment reservation tickets (`confirm` vs `release`)
  - RPC reply capabilities (`reply` exactly once)
  - Two-phase commit (`Tx` -> `PreparedTx` -> `commit`/`abort`)

### 4.2 The `Tx` + `FailedTx` Typestate Pattern (Recommended)

Enforce **all four** real-world transaction invariants strictly at compile time with zero runtime overhead:

1. **Must begin first**: Only `db.begin()` constructs a `Tx`.
2. **Mutual exclusion**: `commit(self)` and `rollback(self)` consume `self` by value — calling `rollback()` after `commit()` (or vice versa, or calling either twice) is rejected with `E0821` (use-after-consume).
3. **Mandatory rollback on SQL error & forbidding commit-after-failure**: Split tainted transactions into a distinct `@linear record FailedTx` that exposes **only `rollback(self)`** (no `commit`, no `exec`), wrapped in `enum TxStep { Continue(Tx), Failed(FailedTx, DbErr) }`.
   - Forgetting `ft.rollback()` — whether returning `Err(err)`, **swallowing the error without returning**, hitting `break`/`continue`, or wildcard-discarding `TxStep.Failed(_, err)` — is rejected with `E0821`.
   - Attempting `ft.commit()` on a failed transaction is rejected as a compile-time type error.
4. **No silent leak across `?`**: Taut rejects `?` early-return propagation while an unconsumed linear handle is already live in scope (`E0821`), forcing explicit rollback before propagating errors.

```taut
pub enum DbErr {
    ConnectFailed
    SqlError(Int)
}

pub record Db {
    id Int
}

@linear pub record Tx {
    conn_id Int
}

// Distinct typestate for tainted transactions: ONLY `rollback(self)` is legal!
@linear pub record FailedTx {
    conn_id Int
}

pub enum TxStep {
    Continue(Tx)
    Failed(FailedTx, DbErr)
}

impl Db {
    pub fn begin(inout self) Result[Tx, DbErr] {
        Ok(Tx { conn_id = self.id })
    }
}

impl Tx {
    pub fn exec(self, sql_code Int) TxStep {
        if sql_code == 0 {
            TxStep.Failed(FailedTx { conn_id = self.conn_id }, DbErr.SqlError(sql_code))
        } else {
            TxStep.Continue(self)
        }
    }

    pub fn commit(self) Result[Int, DbErr] {
        Ok(self.conn_id)
    }

    pub fn rollback(self) {}
}

impl FailedTx {
    pub fn rollback(self) {}
}

pub fn transfer(inout db Db, step1 Int, step2 Int) Result[Int, DbErr] {
    let tx = db.begin()?

    let tx = match tx.exec(step1) {
        TxStep.Continue(next_tx) => next_tx
        TxStep.Failed(ft, err) => {
            ft.rollback()
            return Err(err)
        }
    }

    let tx = match tx.exec(step2) {
        TxStep.Continue(next_tx) => next_tx
        TxStep.Failed(ft, err) => {
            ft.rollback()
            return Err(err)
        }
    }

    tx.commit()
}
```

> **Preventing handle escape**: If you also want to forbid storing a live `Tx` in a long-lived container across requests, wrap `begin`/`commit`/`rollback` in a scoped API (`db.with_tx(...)`) or keep `Tx` non-exported outside your data-access module.

---

## 5. Multi-Repo Distributed Systems Verification (Assume-Guarantee + DST)

Real distributed systems (Order, Inventory, Payment, WMS, MES) live in **independent Git repositories** deployed asynchronously across rolling upgrades — and often talk to heterogenous Go/Java/legacy services. Putting all services into one monolithic model does not scale.

Taut solves this with **Assume-Guarantee Compositional Verification** using zero new language syntax:

```mermaid
flowchart LR
    P["Independent Protocol Package<br/>commerce_protocol/taut.toml<br/>Wire records + Role interfaces + Global DPOR"]
    P -->|"1. Protocol CI:<br/>Source-DPOR + v1/v2 mixed-version check"| G["Global Safety<br/>No oversell / No deadlock / Idempotency"]
    P -->|"2. Service Repo A CI"| A["inventory_service/<br/>impl InventoryRole (Liskov)"]
    P -->|"2. Service Repo B CI"| B["order_service/<br/>impl OrderRole (Liskov)"]
    P -->|"3. Heterogenous boundary"| C["External Go/Java/DB<br/>Serde refinement runtime guard"]
    A --> D["std.testing.sim DST<br/>Seeded drop/dup/partition replay"]
    B --> D
```

### Step 1 · Publish an Independent Protocol Contract Package

Place shared wire messages (`record ... where`) and per-service role contracts (`trait InventoryRole`, `trait OrderRole` with `requires`/`ensures`) in a standalone versioned `taut.toml` package. No service implementation lives here:

```taut
pub record ReserveCmd {
    req_id Int where self > 0
    qty Int where self > 0
}

pub record ReserveAck {
    req_id Int where self > 0
    accepted Bool
    remaining Int where self >= 0
}

pub trait InventoryRole {
    fn handle_reserve(inout self, cmd ReserveCmd) ReserveAck
        requires cmd.qty > 0 && cmd.req_id > 0
        ensures result.remaining >= 0 && result.req_id == cmd.req_id
}
```

### Step 2 · Verify Each Service Repository Independently (`O(sum N)` CI)

Each service repo depends **only** on `commerce_protocol` (zero access to sibling service source code) and implements its role trait:

```taut ignore
import commerce_protocol

impl commerce_protocol.InventoryRole for InventoryService {
    pub fn handle_reserve(inout self, cmd commerce_protocol.ReserveCmd) commerce_protocol.ReserveAck
        requires cmd.qty > 0 && cmd.req_id > 0
        ensures result.remaining >= 0 && result.req_id == cmd.req_id
    {
        // Idempotent handling + local conservation `avail + reserved == total`
        ...
    }
}
```

Taut's built-in **Liskov trait contract verification** proves that each service satisfies its role's **Assume-Guarantee** specification: assuming incoming messages satisfy the protocol precondition (even when duplicated or reordered), the service preserves its internal `where` invariants and guarantees every outgoing reply meets the protocol postcondition.

### Step 3 · Gate Rolling Upgrades with Mixed-Version Source-DPOR

Production outages frequently occur **during rolling upgrades** when `Order(v2)` talks to `Inventory(v1)` (e.g., v2 introduces at-least-once retries before v1 supports idempotency), even though `v1||v1` and `v2||v2` both pass tests.

Run `verify_mixed_version_upgrade` in the protocol package's CI to exhaustively explore all 4 combinations — `v1||v1`, `v2||v2`, `A(v2)||B(v1)`, and `A(v1)||B(v2)` — under drop/duplicate/reorder fault injection via Source-DPOR (`taut_verify::verify_mixed_version_upgrade`).

### Step 4 · Guard Heterogenous Boundaries & Replay Faults with DST (`std.testing.sim`)

- **Heterogenous services (Go/Java/external APIs)**: Derive `@derive(Serialize, Deserialize)` on protocol wire records so incoming untrusted JSON/wire payloads are automatically validated against `where` refinements at deserialization time.
- **Deterministic Simulation Testing (`std/testing/sim.taut`)**: Exercise the exact production service structs under seeded virtual-clock drops, duplicates, variable-latency reordering, and network partitions (`SimCluster.new(seed, SimFaultConfig.custom(drop_pct, dup_pct, max_delay))`, `partition`, `heal`, `step`) inside `taut test`. Any discovered bug reproduces deterministically from its integer seed.

---

## 6. Quick Decision Cheat Sheet

- **Arithmetic / bounds / conservation invariant on a struct?** -> `record ... where` + direct field mutation (`D-65`, automatic restoration verification).
- **Distinct IDs, FDs, pointers, ports, offsets, or word counts?** -> `pub type Name = Int [where ...]` (`D-54`, nominal distinct by default, 0-byte erased) — never bare `Int`; use `pub alias Name = Base [where ...]` only for transparent aliases.
- **C-ABI tags, opcodes, or wire discriminants?** -> `@ffi.repr(UInt8|Int32)` unit `enum` (`D-59`) with `.tag()` / `from_tag(...)`.
- **FFI/runtime struct offsets or zero-alloc C strings?** -> `T.type.size` / `T.type.align` / `T.type.offset_of(field)` / `T.type.name` (`D-76`) and `c"..."` / `b"..."` `.rodata` literals (`D-55`).
- **Helper needed inside `requires`/`ensures`/`where`?** -> Private `fn` (automatically inferred pure; add `pub pure fn` only on exported APIs).
- **Recursive property over natural numbers?** -> Write `ensures` directly (automatic induction fallback).
- **Multi-step proof hint inside a function?** -> `assert { ...; P }` (scoped, 0-byte erased).
- **Resource with one default cleanup?** -> `impl ops.Drop`.
- **Resource requiring explicit decision / strict state order?** -> `@linear record` + typestate (`Tx` / `FailedTx`).
- **Multi-service / multi-repo distributed correctness?** -> Shared protocol package + `impl Role` Liskov check + mixed-version DPOR + `std.testing.sim` DST.
- **Interactive dependent-type proofs, lock-free concurrency, or compiler lowering audit?** -> `import std.proof`, `taut check --export-lean4 <dir>`, `taut build --validate-lowering`.

---

## 6.5. Strong Nominal Typing (`type`), `@ffi.repr` Enums, `@linear record` Typestates & `comptime` Layout

For systems, runtime, compiler, FFI, and domain code, combine four zero-cost Taut primitives so entire bug classes fail at compile time with **0 bytes of runtime overhead**:

1. **Nominal Zero-Cost Handles & Quantities (`type`, `D-54`)**:
   - Never pass bare `Int` for distinct domains such as file descriptors (`Fd`), socket descriptors (`SocketFd`), TCP/UDP ports (`Port`), object header pointers (`ObjPtr`) vs inline payload pointers (`PayloadPtr`), byte offsets (`ArenaOff`) vs 8-byte word counts (`WordCount`), virtual/physical addresses, or register indices.
   - `type Name = Base [where ...]` is nominal distinct by default (use `alias Name = Target [where ...]` for transparent aliases). Pair `type` with `where` invariants so construction (`Type.from(...)` / `Type.try_from(...)`) is statically verified against bounds, and derive only safe traits (`@derive(Eq, Ord, Hash, Display)`; opt into `Add`/`Sub` only for affine counts/offsets, never opaque handles):
   ```taut
   @derive(Eq, Ord, Hash, Display)
   pub type Port = Int where self >= 0 && self <= 65535

   @derive(Eq, Ord, Hash, Add)
   pub type WordCount = Int where self >= 0

   @derive(Eq, Ord, Hash)
   pub type ObjPtr = Int

   @derive(Eq, Ord, Hash)
   pub type PayloadPtr = Int
   ```
   - Pass 4.4 erases every nominal `type` to its raw machine scalar (`i64`, `Ptr[T]`, etc.), imposing **zero boxing, zero indirection, and zero C-ABI change**.
2. **Closed ABI Discriminants (`@ffi.repr` Unit Enums, `D-59`)**:
   - Replace untyped `const TAG_* Int` wire/C-ABI discriminants with `@ffi.repr(UInt8)` / `@ffi.repr(Int32)` unit enums and checked `.tag()` / `Enum.from_tag(raw)` conversions.
3. **Must-Consume Protocol & Resource States (`@linear record`, `E0821`)**:
   - Model transactions, open leases, bump-allocation scopes (`AllocScope`), and capability handoffs as `@linear record` typestates so forgetting cleanup or consuming twice is a compile-time error across every control-flow path (`?`, `break`, `return`).
4. **Compile-Time Layout & Zero-Alloc Static Literals (`D-55`, `D-76`)**:
   - Use `T.type.size`, `T.type.align`, `T.type.offset_of(field)`, and `T.type.name` to pin C/kernel/ABI layouts without magic numbers, and `c"..."` / `b"..."` for static `.rodata` slices with zero heap allocation.

---

## 7. Formal Verification Ceiling: Taut's Intentional Boundary vs. Lean / Mathlib

Taut is a **programming language first** — its formal system exists to verify **100% of Taut's programming constructs** (business invariants, algorithms, protocols, memory/GPU/FFI safety, and compiler lowering) while pushing proof strength as high as possible **without introducing dependent-type/Mathlib complexity** into everyday engineering.

### 7.1 What Taut Covers Completely (Recommended Target Ceiling)

| Domain / Proof Class | Taut Mechanism | Typical Proof Cost | Independent Audit |
|---|---|---|---|
| **1. Everyday Memory & Arithmetic Safety** | Zero-annotation L0+L1 bounds elision, `nsw` overflow, div-by-zero, finite-float, Perceus `live_objects == 0` | **0% annotations** | In-process `FarkasUnsat` kernel |
| **2. Business & Systems Contracts** | `record ... where`, `type ... where`, `requires`/`ensures`/`old()`, auto `where` restoration (`D-65`), scoped `assert { ...; P }`, `@linear record` typestate | **1–3% annotations** | Fail-Closed L0 + Z3/cvc5 `.smt2` |
| **3. Functional Correctness of Recursive Algorithms & Compilers** | Native user-`enum` ADT `declare-datatypes` + path-sensitive structural induction (e.g. `rev(rev xs) == xs`, **Hutton's Razor** compiler correctness, **Insertion Sort** sortedness + multiset count permutation, **$\sqrt{2}$ irrationality**) | **1–2 contract lines + inductive lemma** | Z3/cvc5 `.smt2` + `--export-lean4` |
| **4. Distributed Protocols & Concurrency** | Shared-MIR `StateMachine` BFS + Tarjan-SCC `WF`/`SF` liveness, Assume-Guarantee `trait` Liskov checks, Mixed-Version Source-DPOR, `@lock.lattice` deadlock freedom, `std.testing.sim` DST | **Executable production MIR** | TLC (`--export-tla`) / Quint (`--export-quint`) |
| **5. Hardware, Memory & Schema Contracts** | `@gpu.kernel` `E0842` barrier uniformity & `E0843` disjoint-write proofs, static `Matrix[R, C]` shapes, `@mem.no_heap`/`@mem.fip`/`@mem.arena`, `@evolve.migration` bidirectional lenses | **1 attribute line** | Compile-time Fail-Closed |
| **6. Zero-Z3 Kernel Proofs & Lowering Audit** | Opt-in `import std.proof` De Bruijn dependent kernel + LCF tactics (`intro`, `induction`, `rewrite`, `refl`, `split`, `cases`) + Iris PCM ghost resources + `taut build --validate-lowering` | **Opt-in (`std.proof`)** | Zero-`sorry` **Lean 4.36+** (`taut verify-proofs --solver lean4`) |

### 7.2 Where Taut Deliberately Stops (No Complexity Creep)

To keep syntax small (**36 lexer keywords**), compile times fast, and error diagnostics actionable for ordinary engineers, Taut **intentionally does NOT replicate Lean/Coq/Mathlib** in four areas:

1. **No universe-polymorphic type hierarchies (`Type u : Type (u+1)`) or arbitrary dependent types in runtime code** — runtime values and proofs stay cleanly separated (`where`/`requires`/`ensures` + erased `ghost` + opt-in `std.proof`).
2. **No quotient types, choice axioms, or classical research-mathematics library (Mathlib)** — Taut proves concrete discrete mathematics needed by software (number theory/parity, modular arithmetic, algebraic laws over ADTs/sequences/maps, Iris PCMs), rather than algebraic topology or measure theory.
3. **No custom programmable meta-tactic DSL (Lean `MetaM` / Coq `Ltac2`)** — L0+Z3 discharges ~99% of obligations automatically, and Layer-3 provides a small, fixed, predictable set of structural LCF tactics whose kernel proof terms export 1:1 to Lean 4 with zero `sorry`.
4. **No full CompCert-style mechanized LLVM backend proof** — instead, Taut uses pragmatic **per-compilation translation validation** (`taut build --validate-lowering`) to verify AST -> MIR -> LLVM IR equivalence directly on the program being compiled.

> **Rule of Thumb**: If a property is about **your program's data, algorithms, state machines, protocols, memory, concurrency, GPU kernels, or lowering**, Taut aims to prove it natively and fast. If you are formalizing **pure research mathematics** (category theory, manifolds, FLT), use Lean 4 directly — and use `taut check --export-lean4` whenever you want Lean 4's kernel to independently cross-check your Taut proofs.

---

## 8. When to Use Taut Auto-FV vs Static Validators vs Lean 4 (6-Boundary Decision Guide)

Empirical evidence across ~300k+ LOC of production compilers, runtimes, and microkernel OS code (`taut`, `kova`, `p9ir`, `gantry`, `carve`, `pivot`, `keel`, `wasmvm`) and the [2026-12-13 verification study](research/2026-12-13-taut-verification-study/) shows that the strongest assurance comes from matching each obligation to the right tier of the 3-tier verification pyramid:

| Tier | Tooling in Taut / Kova | Best Fit (High-ROI Sweet Spot) | Empirical Track Record |
|---|---|---|---|
| **Tier 1 · Taut Auto-FV (L0 + SMT + Model Check)** | Unified checked overflow (`D-08`), `where` / `requires` / `ensures`, `@linear record`, `@verify.model_check`, exact `QF_BV` bitvector contracts | Bounds/overflow/div-zero safety, ledger/state conservation, bitfield encoder/decoder specs, bounded concurrent protocol exploration (`0` extra proof scripts) | **0 escaped OOB/overflow bugs** across ~180k+ LOC; **122/122** AArch64 encoder mutations refuted (`0 unknown`) |
| **Tier 2 · Always-On Static IR & Machine-Code Validators** | `taut-llvm` `tbaa_verify.rs` + `rc_verify.rs`, `taut-kova` `validate.rs`, Kova Track-C `post_ra_verify` + `emit_clobber_{verify,rv64}.taut`, `build.rs` `kova.h` FFI check | Whole-compilation invariants across compiler lowering, Perceus RC/TBAA hygiene, C-ABI narrow-return extensions, physical-register clobbers, and FFI header drift — zero manual proofs, runs on every build | **Caught 12 real compiler bugs on first run** (`DEF-08`, `DEF-26`, `DEF-27` ×4, `DEF-29` ×6) |
| **Tier 3 · Lean 4 (`--export-lean4` / `@verify.lean`)** | `taut check --export-lean4 <dir>`, `taut verify-proofs --solver lean4`, standalone Lean 4.36+ proofs | Properties crossing any of the **6 boundaries below** where SMT/L0 is incomplete, undecidable, or must be audited under a minimal dependent-type kernel | **0-`sorry`** kernel replay (`propext`, `Quot.sound` only) for compiler metatheory & universal pass soundness |

### The 6 Boundaries Requiring Lean 4 (Rather Than Auto-FV Alone)

Reach for Lean 4 (via `--export-lean4` or `@verify.lean`) whenever your obligation crosses one of these six structural boundaries:

1. **Nonlinear Number Theory & Modular Coprimality (`2^k` / Ring Algebra)**:
   - Multiplicative inverses modulo $2^{64}$, Barrett/Montgomery reduction, CRT, and nonlinear bit/integer identities where SMT solvers hit NIA/BV timeouts or return `unknown`.
2. **Unbounded CFG / Trace / List Structural Induction**:
   - Multi-step execution preservation over arbitrary-length instruction streams, CFG paths, dominator trees, or recursive AST/IR transformations where fixed-fuel unfolding cannot close the induction hypothesis without explicit inductive lemmas.
3. **Higher-Order & Polymorphic Algebraic Laws**:
   - Properties quantified over arbitrary functions, monoids/lattices, comparator orders, or functor/lens laws (`∀ f g xs, map f (map g xs) = map (f ∘ g) xs`) beyond first-order SMT sorts.
4. **Metatheorems Over All Programs (`∀ P`)**:
   - Proving an analyzer, optimizer pass, or decision procedure sound for *every* input program `P` (e.g., AEGraph rewrite soundness, register-allocation preservation, or a 2-point selector completeness theorem) rather than per-program translation validation.
5. **Minimal-TCB Kernel Audit**:
   - High-assurance specifications where even Z3/cvc5 and compiled `bv_decide` executables must be excluded from the trusted computing base — checking explicit proof terms purely inside Lean's small kernel (`propext`, `Quot.sound`).
6. **Impossibility & Lower-Bound Theorems**:
   - Proving that *no* algorithm, schedule, or encoding satisfies a given property (e.g., FLP-style impossibility, non-existence of a collision-free encoding, or $\sqrt{2}$ irrationality beyond bounded counterexample search).

> **Practical Rule**: Keep 95%+ of everyday engineering in **Tier 1 (Taut Auto-FV)**, encode recurring compiler/runtime/ABI bug classes as **Tier 2 always-on static validators** (highest bugs-caught per engineering day), and reserve **Tier 3 (Lean 4)** strictly for the 6 boundaries above — binding Lean theorems directly to Taut source via `--export-lean4` / `@verify.lean` so proof and production code never drift apart.
