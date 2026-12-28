# Layer-3 Proofs P4 & P5a — Common CIC Fragment (`taut-cic-fragment-v1`) & Offline Lean 4 Library Reuse

> **Honest Scope Statement**: This document specifies ONLY the exact versioned common fragment **`taut-cic-fragment-v1` (`schema_version = 1`)** and the offline **`taut-lean-pkg-v1`** library import workflow. Taut does **not** claim "100% Lean 4 isomorphism": constructs outside `taut-cic-fragment-v1` (such as general `Fix`, free variables `FVar`, native `Proj`, `Quot`, reflexive/nested inductives, and non-standard axioms) are rejected fail-closed as `FragOutOfFragment` or `FragForbiddenAxiom`.

---

## 1. P4 — Common CIC Fragment (`taut-cic-fragment-v1`)

### 1.1 Wire Schema & Construct Allowlist (`packages/taut-kernel/fragment_v1.taut`)

`taut-kernel` implements a zero-external-dependency, offline (`env -i PATH=/usr/bin:/bin`) validator and dependent-type replay adapter for `taut-cic-fragment-v1` matching `taut-lean check-fragment` byte-for-byte:

| Envelope / Construct | Status in `taut-cic-fragment-v1` | Notes |
|---|---|---|
| Envelope keys | `format`, `schema_version` (`1`), `decls`, `bundle_sha256`, optional `fixture_id`, `expected`, `category`, `description` | Unknown top-level keys fail closed (`FragBadSchema`); non-`1` version fails (`FragUnsupportedVersion`). |
| Domain-separated digest | `SHA-256("taut-cic-fragment-v1\n" ++ canonical_json(decls))` | Strict RFC-8259 syntax check (no duplicate keys, leading zeros, `-0`, or unpaired UTF-16 surrogates); mismatch fails (`FragTamperedHash`, exit code `2`). |
| Universe levels | `Zero`, `Succ`, `Max`, `IMax`, `Param` | `Param` must be declared in the enclosing declaration's `level_params` (zero duplicates, zero undeclared). |
| Terms | `BVar`, `Sort`, `Const`, `App`, `Lam`, `Pi`, `Let` | `Fix`, `FVar`, `Proj`, `Quot`, `MVar`, `Lit`, or unknown tags fail closed as **`FragOutOfFragment`**. |
| Declarations | `Inductive`, `Def` (`is_theorem: bool`), `Axiom` | Unknown declaration kinds fail closed as `FragOutOfFragment`. |
| Inductives | Single non-reflexive, non-nested, strictly positive inductives | Reflexive (`(I -> ...) -> I`) and nested (`Box I`) inductives fail closed as `FragOutOfFragment`; non-positive inductives fail as `FragNonPositive`; `Prop` large elimination restricted to 0-ctor and 1-ctor Prop-only/indexed-parameter inductives (`FragPropLargeElim`). |
| Axioms | Empty allowlist by default (`--allow-axiom` for explicit standard axioms) | `sorryAx`, `Taut.sorry`, `Lean.ofReduceBool`, `Lean.trustCompiler`, and `ax_sorry` are unconditionally rejected (`FragForbiddenAxiom`). |

### 1.2 Offline CLI & Dual-Kernel Parity (`52/52` Shared Fixtures)

```bash
# Verify the entire shared 52-fixture P4 suite completely offline (zero Z3, zero Lean):
env -i PATH=/usr/bin:/bin taut-kernel verify-fragment <common_fragment_v1_dir> [--verbose] [--json]
```

Parity against `taut-lean check-fragment` on the 52 shared fixtures (`22` positive accept + `30` adversarial negative reject):

| Metric | `taut-kernel verify-fragment` | `taut-lean check-fragment` | Parity |
|---|---|---|---|
| Total shared fixtures | `52` | `52` | Exact |
| Positive fixtures accepted | `22 / 22` | `22 / 22` | Exact (`0` false rejects) |
| Negative fixtures rejected | `30 / 30` | `30 / 30` | Exact (`0` false accepts) |
| Exact `error_kind` mismatches | `0 / 52` | `0 / 52` | **100% exact error-class parity** |

### 1.3 Per-Module Native Replay Parity & Lean CI Decoupling Readiness

`tautc verify-proofs <bundle_dir> --parity [--json]` runs BOTH `--solver kernel` (zero-Lean Pure-Taut kernel) and `--solver taut-lean` against the exact same sealed `manifest.json` and assumption set, asserting identical `ok`, `manifest_ok`, `hashes_ok`, `axioms_clean`, and `obligations_verified` counts (`PARITY_OK` vs fail-closed `PARITY_MISMATCH`).

| Module / Feature Slice | Proof Artifacts & Assumptions | Native `taut-kernel` Offline Replay | Lean CI Decoupling Readiness |
|---|---|---|---|
| **P1** Structural ADT Induction (`theorem_irev_involutive`, `IList`) | `taut-dep-kernel-cert-v1`, `"axioms": []` | **PASS** (`env -i`, zero Lean) | **Decoupled** — `taut-kernel` primary gate |
| **P2** Checked Proof Steps (`assert P by { ... }`, `calc { ... }`, `rw`, `omega`, `bv`, D-80 IEEE-754 `NaN` guard) | `taut-kernel-proof-cert-v1` (`EufUnsat`, `EqualSubst`, `FarkasUnsat`, `BvBoundsUnsat`), `"axioms": []` | **PASS** (`env -i`, zero Lean) | **Decoupled** — `taut-kernel` primary gate |
| **P3** Dependent Inductives, `Nat`, `Fin[N]`, `absurd()`, `AccNat` WF | `taut-dep-kernel-cert-v1`, `"axioms": []` (user `@proof.axiom` explicitly surfaced & rejected under `--strict`) | **PASS** (`env -i`, zero Lean) | **Decoupled** — `taut-kernel` primary gate |
| **P4** Shared Common CIC Fragment (`taut-cic-fragment-v1`, 52 fixtures) | `taut-cic-fragment-v1`, `"axioms": []` | **PASS** (`52/52` exact `error_kind` parity, `env -i`) | **Decoupled** — dual-kernel cross-check only |
| **P5a** Offline Lean Library Reuse (`[lean_deps]` + `import lean.<Mod>`) | `taut-lean-pkg-v1` + `taut-receipt-v1` (`lean_pkg_bindings_sha256`), `"axioms": []` or standard Lean axioms only | **PASS** (`env -i`, zero `lean` binary required at consumer) | **Consumer 100% decoupled from Lean**; Lean required only upstream when authoring/packing a Lean library |
| **Compiler Metatheory Pins** (`proofs/lean4/*Metatheory.lean`, `CoreTautSoundness.lean`) | Lean 4 `lake build` (`v4.36.0`) | Retained as external Lean 4 metatheory assurance | **Retained in Lean CI** (out-of-fragment tactics / Mathlib-style metatheory) |

---

## 2. P5a — Offline Lean 4 Library Reuse (`[lean_deps]` + `import lean.<Mod>`)

### 2.1 End-to-End Offline Chain of Custody

1. **Upstream Pack (once, where Lean 4 exports exist)**:
   `taut-lean pack-lib <export.ndjson> --pkg <name> --version <ver> --out <dir> --strict`
   emits `lean-pkg.json`, `export.ndjson`, `stubs/*.taut`, and `taut_lean_dep.toml` sealed with:
   - per-declaration `decl_sha256` (`taut-lean-decl-v1`),
   - stub archive `stubs_sha256` (`taut-lean-stubs-v1`),
   - raw export `export_sha256`, and
   - canonical manifest `bundle_sha256` (`taut-lean-pkg-manifest-v1`).
2. **Consumer Manifest & Lockfile (`taut.toml` + `taut.lock`)**:
   ```toml
   [lean_deps.my_arith]
   version = "0.1.0"
   path = "./lean_pkgs/my_arith"
   export_sha256 = "<64-hex>"
   stubs_sha256 = "<64-hex>"
   bundle_sha256 = "<64-hex>"
   strict_mode = true
   modules = ["my_arith", "myarith"]
   ```
   Optional `[[lean_package]]` pins in `taut.lock` are cross-checked fail-closed against `taut.toml` by `loader.DepResolver.resolve_lean_dep_root`.
3. **Consumer Taut Source (strictly isolated behind `import std.proof`)**:
   ```taut ignore
   import std.proof
   import lean.my_arith

   proof fn thm_uses_lean(n Int)
       requires n >= 0
       ensures (n + 0) == n
   {
       my_arith.add_zero(n)
   }
   ```
   Imported Lean theorems can be called directly in `proof fn`, inside `assert P by { ... }`, inside `rw(...)`, and inside `calc { ... }`. All `import lean.<Mod>` declarations and proof functions erase to **0 bytes / 0 symbols** in runtime MIR/KBC (`Layer3ReceiptHelper.erase_proof_decls_for_mir`).
4. **Offline Verification & Receipt Sealing (`tautc` + `taut-kernel`)**:
   - `taut-kernel` (`LeanPkgAuditor.verify_in_memory` / `taut-kernel verify-lean-pkg <pkg-dir> --strict`) re-verifies `export_sha256`, `stubs_sha256`, every `decl_sha256`, `bundle_sha256`, pin digests, deep `export.ndjson` axiom/unsafe transitive closure (rejecting `sorryAx`, `unsafe`, `Lean.trustCompiler`, and custom axioms; allowing only standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`), and replays common-fragment declarations through `DepKernel`.
   - `tautc check --receipt-out <receipt.json>` embeds verified `lean_pkg_bindings` (with `pkg_name`, `module_path`, `lean_name`, `taut_name`, `taut_sig`, `axioms`, `decl_sha256`, `bundle_sha256`, `export_sha256`, `stubs_sha256`, `used_by`) sealed by `lean_pkg_bindings_sha256` and outer `receipt_sha256`.
   - `env -i PATH=/usr/bin:/bin taut-kernel verify <receipt.json> --strict` re-verifies the entire receipt chain completely offline with zero Lean toolchain installed.

### 2.2 Mandatory FTDD Negative Controls

| Control | Adversarial Input | Required Outcome |
|---|---|---|
| **(a) Tampered SHA-256** | Mutated `bundle_sha256`, `export.ndjson`, `stubs/*.taut`, or `taut.lock` pin | **REJECTED fail-closed** (`E0751` / `Tampered`, exit code `2` in `taut-kernel`) |
| **(b) `sorry` / Custom Axiom Taint** | `sorryAx` or non-standard `axiom` in `export.ndjson` or `lean_pkg_bindings` | **REJECTED fail-closed** (`E0751` / `Tampered`; blocks verified receipt) |
| **(c) Missing `import std.proof`** | `import lean.<Mod>` without `import std.proof` | **REJECTED** (`E0750`) |
| **(d) Type / Conclusion Mismatch & Runtime Leak** | Wrong argument type (`Text` for `Int`), mismatched `ensures`, or calling Lean theorem from runtime `fn` | **REJECTED** (`E0201` / `E0411` / `E0703`) |
| **(e) Zero Impact on Ordinary Taut** | Regular Taut code without `import std.proof` | **100% unaffected** (`0` syntax, diagnostic, cache, or runtime KBC diff) |
