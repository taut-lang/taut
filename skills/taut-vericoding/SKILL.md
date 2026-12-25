# Taut Vericoding & 100% Formal Coverage Skill (`taut-vericoding`)

Best practices for achieving **100% formal proof coverage**, **non-vacuous specifications**, and fast, stable verification in Taut v0.8.0.

## Progressive Verification Ladder (L0 -> L1 -> L2 -> L3)
1. **L0Fast (`<1ms`, zero Z3, `taut_kernel` certified)**: Intervals, difference bounds, known-bits (`BvBoundsUnsat`), `FarkasUnsat`, `EufUnsat`, IEEE-754 finite intervals, `Wrapping`/`Saturating`/`ModInt`, and `pack_bits` invertibility. Keep `where`/`requires` tight so ~95%+ of obligations discharge in L0Fast.
2. **L1 SMT (Z3 / cvc5, fail-closed)**: Nonlinear arithmetic, cross-field invariants, `old(self.f)`, and complex path conditions. Never weaken specs to silence an error; inspect the counterexample (`--emit-cex-test`) and fix the implementation or invariant.
3. **L2 Ghost & Model Checking (0-byte runtime erasure)**: `ghost pure fn`, `GhostSeq`/`GhostMap`, `@verify.opaque` + scoped `reveal(fn)`, and `@verify.model_check` (`tautc modelcheck <file.taut>`, fails closed `Unknown` on bound exhaustion). Ghost data can never influence runtime flow (`E0703`).
4. **L3 Dependent Proofs & Lean 4 (`import std.proof` / `@verify.lean`)**: Use `import std.proof` (`E0750` if omitted) with `assert P by { ... }` (`D-85`; standalone `by { ... }` is retired `E0459`), or bind external zero-`sorry` Lean 4.36.0 theorems via `@verify.lean("proofs/File.lean#thm")`. Audit exported bundles with `tautc verify-proofs <dir> --solver kernel|taut-lean|lean4`.

## Writing Effective, Non-Vacuous Specifications
- **Avoid vacuous specs**: NEVER write `ensures true`, `ensures result == result`, or unsatisfiable `requires false`. Always bind outputs relationally to inputs (`ensures result >= a && result >= b && (result == a || result == b)`).
- **Test spec strength with `--spec-mutate`**: Mutation testing mutates function bodies and fails if your `ensures` contract still accepts broken mutants!
- **Canonical D-85 formal syntax**: Use block quantifiers `forall i in 0..n { P(i) }`, `exists x Int { P(x) }`, logical implication `==>`, and `assert P by { ... }`. Never use colon quantifiers or standalone `by { ... }` (`E0459`).
- **Loop proofs**: Supply tight `invariant` (preserving entry, step, and postcondition) plus `decreases` (strictly decreasing non-negative measure) on every non-trivial `while` loop.

## CLI Playbook for 100% Formal Coverage & Diagnostics
```bash
# 1. Default-ON 100% proof coverage (fails closed on any NeedsProofOrSpec or vacuous 0/0)
tautc check --proof-coverage <file|pkg>
tautc check --proof-coverage-json --proof-coverage-out cov.json <file>

# 2. Prove specs are non-vacuous & lock them against silent weakening
tautc check --spec-mutate [--spec-mutate-fn <name>] <file>
tautc check --write-spec-lock specs.lock.json <file>
tautc check --lock-specs specs.lock.json <file>

# 3. Three-surface receipt, differential oracle & PCC dual-solver replay
tautc check --three-surface-receipt --spec-receipt receipt.json <file>
tautc check --diff-oracle [--diff-oracle-fn <name>] <file>
tautc check --verify-pcc --pcc-solver taut-lean <file>

# 4. Model checking & 3-solver Lean 4 proof export/audit
tautc modelcheck [--json] <protocol.taut>
tautc check --export-lean4 lean_out/ <file>
tautc verify-proofs lean_out/ --solver kernel|taut-lean|lean4

# 5. Diagnose slow verifications (watchdog is ON by default!)
tautc check --profile-slow-fns 15 --profile-json prof.json <file|pkg>
tautc check --slow-fn-ms 1000 --verify-timeout 30000 --z3-rlimit 500000 --max-z3-per-fn 8 <file>
```

## Verified Proof Patterns (CI-Verified)

### 1. Non-Vacuous Contract + Loop `invariant` + `decreases`
```taut
@verify.checkfree
pub pure fn clamp_range(x Int, lo Int, hi Int) Int
    requires lo <= hi
    ensures result >= lo && result <= hi
    ensures (x < lo ==> result == lo) && (x > hi ==> result == hi)
{
    if x < lo {
        lo
    } else if x > hi {
        hi
    } else {
        x
    }
}

@verify.checkfree
pub pure fn count_positive_capped(xs List[Int]) Int
    ensures result >= 0 && result <= 64
{
    var i = 0
    var count = 0
    while i < len(xs) && count < 64
        invariant i >= 0 && i <= len(xs) && count >= 0 && count <= 64
        decreases len(xs) - i
    {
        if xs[i] > 0 {
            count = count + 1
        }
        i = i + 1
    }
    count
}
```

### 2. Record Conservation Law (`where` + `old(...)` + Auto Restoration `D-65`)
```taut
pub record Ledger {
    acct  Int
    avail NonNegative[Int]
    held  NonNegative[Int]
}

impl Ledger {
    pub pure fn new(acct Int, avail Int) Ledger
        requires avail >= 0 && avail <= 1000000
        ensures result.avail == avail && result.held == 0 && result.acct == acct
    {
        Ledger { acct = acct, avail = avail, held = 0 }
    }

    pub fn reserve(inout self, qty Positive[Int])
        requires qty <= self.avail && self.held <= 1000000 && qty <= 1000000
        ensures self.avail == old(self.avail) - qty
        ensures self.held == old(self.held) + qty
        ensures self.acct == old(self.acct)
    {
        self.avail = self.avail - qty
        self.held = self.held + qty
    }
}
```

### 3. Law-Carrying Traits (`@verify.law`, `D-82` Slice 1)
```taut
pub trait KeyEq {
    pure fn keq(self, other Self) Bool

    @verify.law
    pure fn law_refl(a Self) Bool
        ensures a.keq(a) == true
}

pub record Tag {
    pub id Int
}

impl KeyEq for Tag {
    pub pure fn keq(self, other Tag) Bool {
        self.id == other.id
    }
}
```

### 4. Canonical D-85 `assert P by { ... }` & `==>`
```taut
pub pure fn bounded_margin(cap Int, used Int) Int
    requires cap >= 0 && cap <= 10000 && used >= 0 && used <= cap
    ensures result >= 0 && result <= cap
    ensures used == cap ==> result == 0
{
    let rem = cap - used
    assert rem >= 0 && rem <= cap by {
        assert used <= cap
    }
    rem
}
```
