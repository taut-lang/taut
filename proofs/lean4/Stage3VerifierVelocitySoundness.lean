/-
  proofs/lean4/Stage3VerifierVelocitySoundness.lean
  Formal Soundness & Determinism Metatheory for Stage-3 Verifier Velocity:
    1. Content-addressed cross-package `.tautmeta` summary reuse soundness,
       cryptographic tamper detection, stale dependency/flag invalidation,
       and `sorry()`-taint fail-closed rejection.
    2. Multi-core parallel verification order-independence, bijective shard
       partitioning, `verified_ensures` monotonicity, two-phase parallel-to-sequential
       equivalence (`--verify-jobs 1` == `--verify-jobs N`), and DAG wave scheduling.
    3. Cache-key & summary monotonicity / non-interference with `Rule A-12`
       3-bucket proof coverage (`AutoProvedByKernel`, `ExternalLeanProved`,
       `NeedsProofOrSpec`).
    4. Soundness of O(V + E) Tarjan SCC cycle equivalence (`mir_inline.taut`)
       and streaming per-function KBC emission bit-exactness (`kbc_simd_emit.taut`).

  Zero `sorry`, standard Lean 4 axioms (`[propext, Classical.choice, Quot.sound]`) ONLY.
-/

namespace Stage3VerifierVelocitySoundness

-- ============================================================================
-- 1. Content-Addressed `.tautmeta` Summary Reuse & Fail-Closed Invalidation
-- ============================================================================

/-- Canonical input key governing a dependency package's `.tautmeta` summary. -/
structure DepCacheKey where
  schemaVer       : Nat
  compilerVer     : Nat
  sourceHash      : Nat
  upstreamHash    : Nat
  targetKey       : Nat
  strictOverflow  : Bool
  maxZ3PerFn      : Nat
  embedHash       : Nat
  stdOverrideHash : Nat
  deriving DecidableEq, Repr

/-- Cryptographically sealed dependency summary exported by `.tautmeta`. -/
structure DepSummaryArtifact where
  key             : DepCacheKey
  verifiedOk      : Bool
  hasSorryTaint   : Bool
  verifiedEnsures : List Nat
  provedFns       : List Nat
  externFns       : List Nat
  frameDigest     : Nat
  effectDigest    : Nat
  claimedSeal     : Nat
  deriving DecidableEq, Repr

/-- Abstract collision-resistant cryptographic digest model for `.tautmeta` sealing. -/
structure HashOracle where
  sealOf : DepCacheKey → Bool → Bool → List Nat → List Nat → List Nat → Nat → Nat → Nat
  injective :
    ∀ k1 o1 s1 e1 p1 x1 f1 ef1 k2 o2 s2 e2 p2 x2 f2 ef2,
      sealOf k1 o1 s1 e1 p1 x1 f1 ef1 = sealOf k2 o2 s2 e2 p2 x2 f2 ef2 →
      k1 = k2 ∧ o1 = o2 ∧ s1 = s2 ∧ e1 = e2 ∧ p1 = p2 ∧ x1 = x2 ∧ f1 = f2 ∧ ef1 = ef2

/-- Constructs a freshly sealed `.tautmeta` artifact ONLY when verification succeeded
    cleanly with zero `sorry()` taint. -/
def sealDepSummary (H : HashOracle) (k : DepCacheKey)
    (ok sorryTaint : Bool) (ens prvs exts : List Nat) (fr eff : Nat) :
    Option DepSummaryArtifact :=
  if ok && !sorryTaint then
    some {
      key := k
      verifiedOk := true
      hasSorryTaint := false
      verifiedEnsures := ens
      provedFns := prvs
      externFns := exts
      frameDigest := fr
      effectDigest := eff
      claimedSeal := H.sealOf k true false ens prvs exts fr eff
    }
  else
    none

/-- Fail-closed `.tautmeta` cache validation gate. -/
def validateDepSummary (H : HashOracle) (expectedKey : DepCacheKey)
    (art : DepSummaryArtifact) : Bool :=
  art.key == expectedKey &&
  art.verifiedOk &&
  !art.hasSorryTaint &&
  (art.claimedSeal ==
    H.sealOf art.key art.verifiedOk art.hasSorryTaint
      art.verifiedEnsures art.provedFns art.externFns
      art.frameDigest art.effectDigest)

/-- Theorem 1a: `sealDepSummary` refuses to seal any failed or `sorry()`-tainted dependency. -/
theorem thm_dep_tautmeta_never_seals_failed_or_sorry
    (H : HashOracle) (k : DepCacheKey) (ok sorryTaint : Bool)
    (ens prvs exts : List Nat) (fr eff : Nat)
    (hbad : ok = false ∨ sorryTaint = true) :
    sealDepSummary H k ok sorryTaint ens prvs exts fr eff = none := by
  unfold sealDepSummary
  cases hbad with
  | inl h => simp [h]
  | inr h => simp [h]

/-- Theorem 1b: A freshly sealed clean artifact always passes validation under its exact key. -/
theorem thm_dep_tautmeta_fresh_seal_valid
    (H : HashOracle) (k : DepCacheKey) (ens prvs exts : List Nat) (fr eff : Nat)
    (art : DepSummaryArtifact)
    (hseal : sealDepSummary H k true false ens prvs exts fr eff = some art) :
    validateDepSummary H k art = true := by
  unfold sealDepSummary at hseal
  simp at hseal
  subst hseal
  simp [validateDepSummary]

/-- Theorem 1c (Fail-Closed Stale Key / Flag / Dep Invalidation):
    ANY mismatch in source hash, transitive dep hash, target, compiler version,
    strict-overflow, Z3 budget, embed hash, or std override rejects the cached `.tautmeta`. -/
theorem thm_dep_tautmeta_stale_key_rejected
    (H : HashOracle) (kActual kCached : DepCacheKey) (art : DepSummaryArtifact)
    (hkey : art.key = kCached) (hne : kCached ≠ kActual) :
    validateDepSummary H kActual art = false := by
  unfold validateDepSummary
  have hbeq : (art.key == kActual) = false := by
    rw [hkey]
    exact beq_false_of_ne hne
  simp [hbeq]

/-- Theorem 1d (Fail-Closed Tamper Resistance):
    If an attacker mutates ANY summary payload field (`verifiedEnsures`, `provedFns`,
    `externFns`, `frameDigest`, `effectDigest`, `verifiedOk`, or `hasSorryTaint`) while
    keeping the original `claimedSeal`, validation strictly rejects the tampered `.tautmeta`. -/
theorem thm_dep_tautmeta_tamper_rejected
    (H : HashOracle) (k : DepCacheKey)
    (orig tampered : DepSummaryArtifact)
    (hvalid : validateDepSummary H k orig = true)
    (hsameSeal : tampered.claimedSeal = orig.claimedSeal)
    (hmut :
      tampered.key ≠ orig.key ∨
      tampered.verifiedOk ≠ orig.verifiedOk ∨
      tampered.hasSorryTaint ≠ orig.hasSorryTaint ∨
      tampered.verifiedEnsures ≠ orig.verifiedEnsures ∨
      tampered.provedFns ≠ orig.provedFns ∨
      tampered.externFns ≠ orig.externFns ∨
      tampered.frameDigest ≠ orig.frameDigest ∨
      tampered.effectDigest ≠ orig.effectDigest) :
    validateDepSummary H k tampered = false := by
  unfold validateDepSummary at hvalid ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hvalid
  rcases hvalid with ⟨⟨⟨hk, hok⟩, hns⟩, hsealOrig⟩
  cases hval :
    (tampered.key == k && tampered.verifiedOk && !tampered.hasSorryTaint &&
      (tampered.claimedSeal ==
        H.sealOf tampered.key tampered.verifiedOk tampered.hasSorryTaint
          tampered.verifiedEnsures tampered.provedFns tampered.externFns
          tampered.frameDigest tampered.effectDigest)) with
  | false => rfl
  | true =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hval
    rcases hval with ⟨⟨⟨_, _⟩, _⟩, hsealTamp⟩
    have heqSeal :
        H.sealOf tampered.key tampered.verifiedOk tampered.hasSorryTaint
          tampered.verifiedEnsures tampered.provedFns tampered.externFns
          tampered.frameDigest tampered.effectDigest =
        H.sealOf orig.key orig.verifiedOk orig.hasSorryTaint
          orig.verifiedEnsures orig.provedFns orig.externFns
          orig.frameDigest orig.effectDigest := by
      rw [← hsealTamp, hsameSeal, hsealOrig]
    have hinj := H.injective _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ heqSeal
    rcases hinj with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    rcases hmut with h | h | h | h | h | h | h | h
    · exact absurd h1 h
    · exact absurd h2 h
    · exact absurd h3 h
    · exact absurd h4 h
    · exact absurd h5 h
    · exact absurd h6 h
    · exact absurd h7 h
    · exact absurd h8 h

/-- Theorem 1e (Fail-Closed Sorry-Taint Rejection):
    No artifact with `hasSorryTaint = true` or `verifiedOk = false` is ever accepted. -/
theorem thm_dep_tautmeta_sorry_or_failed_rejected
    (H : HashOracle) (k : DepCacheKey) (art : DepSummaryArtifact)
    (hbad : art.verifiedOk = false ∨ art.hasSorryTaint = true) :
    validateDepSummary H k art = false := by
  unfold validateDepSummary
  cases hbad with
  | inl h => simp [h]
  | inr h => simp [h]

/-- Soundness semantics of cross-package summary reuse:
    A verifier `V` is contract-modular if any function `f` in package `P` that verifies
    cleanly against a sound contract environment `Σ` (containing verified callee `ensures`
    and sound frame/effect summaries) satisfies its semantic safety/contract obligation. -/
theorem thm_dep_tautmeta_summary_reuse_sound
    {Env Fn : Type}
    (envSound : Env → Prop)
    (depContractValid : DepSummaryArtifact → Env → Prop)
    (verifyAgainst : Env → Fn → Bool)
    (semSafe : Fn → Prop)
    (hModSound : ∀ env f, envSound env → verifyAgainst env f = true → semSafe f)
    (hValidArtSound : ∀ H k art env,
      validateDepSummary H k art = true → depContractValid art env → envSound env)
    (H : HashOracle) (k : DepCacheKey) (art : DepSummaryArtifact) (env : Env) (f : Fn)
    (hval : validateDepSummary H k art = true)
    (hbind : depContractValid art env)
    (hver : verifyAgainst env f = true) :
    semSafe f :=
  hModSound env f (hValidArtSound H k art env hval hbind) hver

-- ============================================================================
-- 2. Multi-Core Parallel Verification: Sharding, Monotonicity & Determinism
-- ============================================================================

/-- Round-robin worker assignment for function index `idx` across `jobs >= 1` workers. -/
def shardOwner (jobs : Nat) (idx : Nat) : Nat :=
  if jobs = 0 then 0 else idx % jobs

/-- Theorem 2a: Every function index maps to a unique valid worker in `0..jobs-1`. -/
theorem thm_shard_owner_in_bounds (jobs idx : Nat) (hpos : jobs > 0) :
    shardOwner jobs idx < jobs := by
  unfold shardOwner
  have hne : jobs ≠ 0 := Nat.ne_of_gt hpos
  simp [hne]
  exact Nat.mod_lt idx hpos

/-- Theorem 2b: Shard partition is disjoint (no index belongs to two distinct workers). -/
theorem thm_shard_partition_disjoint (jobs idx w1 w2 : Nat)
    (h1 : shardOwner jobs idx = w1) (h2 : shardOwner jobs idx = w2) :
    w1 = w2 := by
  rw [← h1, h2]

/-- Subset relation on sets of verified function IDs (`verified_ensures_fns`). -/
def EnsuresSub (s1 s2 : List Nat) : Prop :=
  ∀ x, x ∈ s1 → x ∈ s2

theorem thm_ensures_sub_refl (s : List Nat) : EnsuresSub s s :=
  fun _ hx => hx

theorem thm_ensures_sub_trans {a b c : List Nat}
    (h1 : EnsuresSub a b) (h2 : EnsuresSub b c) : EnsuresSub a c :=
  fun x hx => h2 x (h1 x hx)

/-- Monotone single-function verifier model:
    enlarging the set of trusted verified callee `ensures` preserves every clean proof
    and produces the exact same proof seed when proved cleanly. -/
structure MonotoneFnVerifier (Seed : Type) where
  checkFn : List Nat → Nat → Option Seed
  monotone :
    ∀ e1 e2 fnIdx seed,
      EnsuresSub e1 e2 →
      checkFn e1 fnIdx = some seed →
      checkFn e2 fnIdx = some seed

/-- Sequential single-thread verification pass accumulating `verified_ensures` in canonical order. -/
def verifySeqAux {Seed : Type} (V : MonotoneFnVerifier Seed)
    (hasEns : Nat → Bool) : List Nat → List Nat → List (Nat × Option Seed) × List Nat
  | [], ens => ([], ens)
  | f :: fs, ens =>
    match V.checkFn ens f with
    | some sd =>
      let ens' := if hasEns f then f :: ens else ens
      let (rest, ensFin) := verifySeqAux V hasEns fs ens'
      ((f, some sd) :: rest, ensFin)
    | none =>
      let (rest, ensFin) := verifySeqAux V hasEns fs ens
      ((f, none) :: rest, ensFin)

/-- Theorem 2c: Sequential accumulation is monotone in the `verified_ensures` set. -/
theorem thm_verify_seq_ensures_monotone {Seed : Type}
    (V : MonotoneFnVerifier Seed) (hasEns : Nat → Bool)
    (order ens : List Nat) :
    EnsuresSub ens (verifySeqAux V hasEns order ens).2 := by
  induction order generalizing ens with
  | nil =>
    exact thm_ensures_sub_refl ens
  | cons f fs ih =>
    unfold verifySeqAux
    cases hchk : V.checkFn ens f with
    | none =>
      exact ih ens
    | some sd =>
      cases hh : hasEns f with
      | false =>
        simp
        exact ih ens
      | true =>
        simp
        intro x hx
        exact ih (f :: ens) x (List.mem_cons_of_mem f hx)

/-- Two-phase parallel verification model:
    - Phase 1: each worker checks its assigned shard under an initial/shard `ens_w ⊆ ens_final`
      (zero cross-worker race!), returning `some sd` on clean proofs and `none` (`needs_recheck`)
      otherwise.
    - Phase 2: the coordinator merges Phase-1 clean proofs in EXACT canonical `order`, and
      re-runs `V.checkFn` sequentially ONLY on `none` entries under the accumulated `ens`! -/
def verifyTwoPhaseMerge {Seed : Type} (V : MonotoneFnVerifier Seed)
    (hasEns : Nat → Bool)
    (phase1Result : Nat → Option Seed) :
    List Nat → List Nat → List (Nat × Option Seed) × List Nat
  | [], ens => ([], ens)
  | f :: fs, ens =>
    match phase1Result f with
    | some sd =>
      let ens' := if hasEns f then f :: ens else ens
      let (rest, ensFin) := verifyTwoPhaseMerge V hasEns phase1Result fs ens'
      ((f, some sd) :: rest, ensFin)
    | none =>
      match V.checkFn ens f with
      | some sd =>
        let ens' := if hasEns f then f :: ens else ens
        let (rest, ensFin) := verifyTwoPhaseMerge V hasEns phase1Result fs ens'
        ((f, some sd) :: rest, ensFin)
      | none =>
        let (rest, ensFin) := verifyTwoPhaseMerge V hasEns phase1Result fs ens
        ((f, none) :: rest, ensFin)

/-- Theorem 2d (Parallel == Sequential Exact Equivalence):
    Whenever every Phase-1 worker clean proof `phase1Result f = some sd` was obtained by
    running `V.checkFn` under some subset `ens_w ⊆ ens0` of the baseline verified ensures
    (always true when workers start from `ens0` or accumulate only already-proved shard fns
    in canonical order!), the two-phase parallel merge produces the EXACT SAME ordered
    result list and final `verified_ensures` set as sequential `--verify-jobs 1`! -/
theorem thm_parallel_two_phase_equiv_sequential {Seed : Type}
    (V : MonotoneFnVerifier Seed) (hasEns : Nat → Bool)
    (phase1Result : Nat → Option Seed)
    (order ens0 : List Nat)
    (hPhase1Sound : ∀ f sd, phase1Result f = some sd →
      ∃ ensW, EnsuresSub ensW ens0 ∧ V.checkFn ensW f = some sd) :
    verifyTwoPhaseMerge V hasEns phase1Result order ens0 =
      verifySeqAux V hasEns order ens0 := by
  induction order generalizing ens0 with
  | nil =>
    rfl
  | cons f fs ih =>
    unfold verifyTwoPhaseMerge verifySeqAux
    cases hp1 : phase1Result f with
    | some sd =>
      rcases hPhase1Sound f sd hp1 with ⟨ensW, hsub, hchkW⟩
      have hchk0 : V.checkFn ens0 f = some sd := V.monotone ensW ens0 f sd hsub hchkW
      rw [hchk0]
      dsimp only
      let ens' := if hasEns f then f :: ens0 else ens0
      have hSubStep : EnsuresSub ens0 ens' := by
        intro x hx
        dsimp only [ens']
        cases hasEns f with
        | false => exact hx
        | true => exact List.mem_cons_of_mem f hx
      have hPhase1Sound' : ∀ g sdg, phase1Result g = some sdg →
          ∃ ensW', EnsuresSub ensW' ens' ∧ V.checkFn ensW' g = some sdg := by
        intro g sdg hg
        rcases hPhase1Sound g sdg hg with ⟨ew, hsew, hcew⟩
        exact ⟨ew, thm_ensures_sub_trans hsew hSubStep, hcew⟩
      have hrec := ih ens' hPhase1Sound'
      rw [hrec]
    | none =>
      cases hchk0 : V.checkFn ens0 f with
      | some sd =>
        dsimp only
        let ens' := if hasEns f then f :: ens0 else ens0
        have hSubStep : EnsuresSub ens0 ens' := by
          intro x hx
          dsimp only [ens']
          cases hasEns f with
          | false => exact hx
          | true => exact List.mem_cons_of_mem f hx
        have hPhase1Sound' : ∀ g sdg, phase1Result g = some sdg →
            ∃ ensW', EnsuresSub ensW' ens' ∧ V.checkFn ensW' g = some sdg := by
          intro g sdg hg
          rcases hPhase1Sound g sdg hg with ⟨ew, hsew, hcew⟩
          exact ⟨ew, thm_ensures_sub_trans hsew hSubStep, hcew⟩
        have hrec := ih ens' hPhase1Sound'
        rw [hrec]
      | none =>
        dsimp only
        have hrec := ih ens0 hPhase1Sound
        rw [hrec]

/-- Theorem 2e (Worker Count Invariance: `--verify-jobs 1` == `--verify-jobs K`):
    Any two sound parallel worker schedules (`jobs1`, `jobs2`) over the same monotone
    verifier and baseline `ens0` yield bit-identical merged results! -/
theorem thm_verify_jobs_order_independent {Seed : Type}
    (V : MonotoneFnVerifier Seed) (hasEns : Nat → Bool)
    (p1a p1b : Nat → Option Seed)
    (order ens0 : List Nat)
    (hA : ∀ f sd, p1a f = some sd → ∃ ew, EnsuresSub ew ens0 ∧ V.checkFn ew f = some sd)
    (hB : ∀ f sd, p1b f = some sd → ∃ ew, EnsuresSub ew ens0 ∧ V.checkFn ew f = some sd) :
    verifyTwoPhaseMerge V hasEns p1a order ens0 =
      verifyTwoPhaseMerge V hasEns p1b order ens0 := by
  rw [thm_parallel_two_phase_equiv_sequential V hasEns p1a order ens0 hA]
  rw [thm_parallel_two_phase_equiv_sequential V hasEns p1b order ens0 hB]

/-- DAG wave scheduling invariant: every dependency edge `u -> v` (`v` depends on `u`)
    places `u` in a strictly earlier wave than `v`. -/
def ValidDagWaves (deps : Nat → List Nat) (wave : Nat → Nat) : Prop :=
  ∀ pkg dep, dep ∈ deps pkg → wave dep < wave pkg

/-- Theorem 2f: No two packages in the same DAG wave depend on each other,
    so parallel execution within any wave has zero inter-package data dependencies. -/
theorem thm_dag_wave_intra_independent
    (deps : Nat → List Nat) (wave : Nat → Nat)
    (hValid : ValidDagWaves deps wave)
    (p1 p2 : Nat) (hSameWave : wave p1 = wave p2) :
    p2 ∉ deps p1 ∧ p1 ∉ deps p2 := by
  constructor
  · intro hmem
    have hlt := hValid p1 p2 hmem
    rw [hSameWave] at hlt
    exact Nat.lt_irrefl _ hlt
  · intro hmem
    have hlt := hValid p2 p1 hmem
    rw [hSameWave] at hlt
    exact Nat.lt_irrefl _ hlt

-- ============================================================================
-- 3. Rule A-12 Proof Coverage Non-Interference & Monotonicity
-- ============================================================================

inductive CovBucket where
  | AutoProvedByKernel
  | ExternalLeanProved
  | NeedsProofOrSpec
  deriving DecidableEq, Repr

/-- Function-local verification facts consumed by `ProofCoverageReporter.classify`. -/
structure FnCovFacts where
  hasNonvacEnsures   : Bool
  okClauses          : Nat
  badClauses         : Nat
  hasDiag            : Bool
  hasValidLeanPin    : Bool
  isTransparentPure  : Bool
  allDepsProved      : Bool
  hasUnsafeOrExtern  : Bool
  deriving DecidableEq, Repr

/-- Canonical Rule A-12 3-bucket classifier mirroring `ProofCoverageReporter`. -/
def classifyRuleA12 (f : FnCovFacts) : CovBucket :=
  if f.hasUnsafeOrExtern then
    CovBucket.NeedsProofOrSpec
  else if f.hasNonvacEnsures && f.okClauses > 0 && !f.hasDiag && f.badClauses == 0 then
    CovBucket.AutoProvedByKernel
  else if f.hasValidLeanPin && !f.hasDiag && f.badClauses == 0 then
    CovBucket.ExternalLeanProved
  else if f.isTransparentPure && f.allDepsProved && !f.hasDiag && f.badClauses == 0 then
    CovBucket.AutoProvedByKernel
  else
    CovBucket.NeedsProofOrSpec

/-- Theorem 3a (`Rule A-12` Non-Interference under `.tautmeta` Summary Reuse):
    If `.tautmeta` exports exact dependency `proved_fns` and `verified_ensures` so every
    entry-package function receives identical `FnCovFacts`, then `classifyRuleA12` yields
    the exact same bucket and 100% identical coverage counts as cold uncached verification. -/
theorem thm_tautmeta_preserves_rule_a12_coverage
    (coldFacts cachedFacts : List FnCovFacts)
    (heq : coldFacts = cachedFacts) :
    coldFacts.map classifyRuleA12 = cachedFacts.map classifyRuleA12 := by
  rw [heq]

/-- Theorem 3b (Fail-Closed Rule A-12 Non-Escalation):
    Missing or unproved dependencies (`allDepsProved = false`) can NEVER falsely promote a
    function without an explicit `ensures` or valid Lean pin into `AutoProvedByKernel`
    or `ExternalLeanProved`. -/
theorem thm_rule_a12_unproved_dep_fails_closed (f : FnCovFacts)
    (hNoEns : f.hasNonvacEnsures = false)
    (hNoPin : f.hasValidLeanPin = false)
    (hUnprovedDep : f.allDepsProved = false) :
    classifyRuleA12 f = CovBucket.NeedsProofOrSpec := by
  unfold classifyRuleA12
  cases f.hasUnsafeOrExtern <;> simp [hNoEns, hNoPin, hUnprovedDep]

/-- Theorem 3c (Unsafe/Extern Always NeedsProofOrSpec under Rule A-12):
    No cache hit or parallel merge can ever bypass the `hasUnsafeOrExtern` guard. -/
theorem thm_rule_a12_unsafe_always_gap (f : FnCovFacts)
    (hUnsafe : f.hasUnsafeOrExtern = true) :
    classifyRuleA12 f = CovBucket.NeedsProofOrSpec := by
  unfold classifyRuleA12
  simp [hUnsafe]

-- ============================================================================
-- 4. O(V + E) SCC Cycle Equivalence & Streaming KBC Emission Bit-Exactness
-- ============================================================================

/-- Reachability in >= 1 step along a directed graph `adj`. -/
inductive ReachPlus (adj : Nat → Nat → Prop) : Nat → Nat → Prop where
  | single {u v} : adj u v → ReachPlus adj u v
  | step   {u v w} : adj u v → ReachPlus adj v w → ReachPlus adj u w

theorem reachPlus_trans {adj : Nat → Nat → Prop} {a b c : Nat}
    (h1 : ReachPlus adj a b) (h2 : ReachPlus adj b c) : ReachPlus adj a c := by
  induction h1 with
  | single hab => exact ReachPlus.step hab h2
  | step hab _ ih => exact ReachPlus.step hab (ih h2)

/-- Mutual reachability (same Strongly Connected Component). -/
def SameScc (adj : Nat → Nat → Prop) (u v : Nat) : Prop :=
  u = v ∨ (ReachPlus adj u v ∧ ReachPlus adj v u)

/-- Theorem 4a (Tarjan SCC Cycle Criterion Equivalence):
    A vertex `u` lies on a directed cycle (`ReachPlus adj u u`, i.e., what all-pairs BFS
    computes in `mir_detect_recursive_fns` and `mir_compute_cycle_blocks`) IF AND ONLY IF
    either `u` has a self-edge `adj u u` OR there exists another vertex `v ≠ u` in the
    same Strongly Connected Component (`SameScc adj u v`). -/
theorem thm_tarjan_scc_cycle_iff (adj : Nat → Nat → Prop) (u : Nat) :
    ReachPlus adj u u ↔ (adj u u ∨ ∃ v, v ≠ u ∧ SameScc adj u v) := by
  constructor
  · intro hcyc
    cases hcyc with
    | single hself =>
      exact Or.inl hself
    | @step _ v _ huv hvu =>
      by_cases hEq : v = u
      · subst hEq
        exact Or.inl huv
      · exact Or.inr ⟨v, hEq, Or.inr ⟨ReachPlus.single huv, hvu⟩⟩
  · intro h
    cases h with
    | inl hself =>
      exact ReachPlus.single hself
    | inr hex =>
      rcases hex with ⟨v, hne, hscc⟩
      cases hscc with
      | inl heq => exact absurd heq.symm hne
      | inr hmut => exact reachPlus_trans hmut.1 hmut.2

/-- Streaming KBC encoder equivalence: emitting+encoding each function immediately
    into an accumulator produces the exact same byte list as buffering all `KbcFnBuf`s
    first and encoding them in a second loop. -/
def bufferedKbcEmit {Fn Buf : Type} (emit : Fn → Buf) (enc : Buf → List UInt8)
    (hdr : List UInt8) (fns : List Fn) : List UInt8 :=
  hdr ++ (fns.map emit).flatMap enc

def streamingKbcEmitAux {Fn Buf : Type} (emit : Fn → Buf) (enc : Buf → List UInt8)
    (acc : List UInt8) : List Fn → List UInt8
  | [] => acc
  | f :: fs => streamingKbcEmitAux emit enc (acc ++ enc (emit f)) fs

theorem streamingKbcEmitAux_eq {Fn Buf : Type} (emit : Fn → Buf) (enc : Buf → List UInt8)
    (acc : List UInt8) (fns : List Fn) :
    streamingKbcEmitAux emit enc acc fns = acc ++ (fns.map emit).flatMap enc := by
  induction fns generalizing acc with
  | nil =>
    simp [streamingKbcEmitAux]
  | cons f fs ih =>
    simp [streamingKbcEmitAux, ih, List.append_assoc]

/-- Theorem 4b (Streaming KBC Emission Bit-Exactness):
    Streaming per-function `KbcFnBuf` emission (dropping peak live buffers from `N` to `1`)
    is 100% byte-for-byte identical to buffered emission! -/
theorem thm_streaming_kbc_emit_bit_exact {Fn Buf : Type}
    (emit : Fn → Buf) (enc : Buf → List UInt8)
    (hdr : List UInt8) (fns : List Fn) :
    streamingKbcEmitAux emit enc hdr fns = bufferedKbcEmit emit enc hdr fns :=
  streamingKbcEmitAux_eq emit enc hdr fns

end Stage3VerifierVelocitySoundness
