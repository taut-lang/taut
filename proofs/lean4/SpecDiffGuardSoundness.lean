/-
  Taut PR Diff Spec-Strength Non-Regression Guard (`tautc check --diff-spec-guard`) —
  Mechanized Lean 4 Soundness, Refinement Preorder, Vacuity & Fail-Closed Metatheory
  ==================================================================================
  Machine-checked in Lean 4.36.0 with ZERO `sorry`, ZERO `admit`, and ZERO custom axioms
  (standard axioms `[propext, Classical.choice, Quot.sound]` only).

  Formalizes the 5 fail-closed non-regression rules implemented in
  `packages/taut-compiler/verify/spec_diff_guard.taut`:
    - `EnsuresWeakened`: `head_ensures` (under non-vacuous `base_requires`) must imply `base_ensures`
    - `RequiresStrengthened`: `base_requires` must imply `head_requires`
    - `ContractDropped`: dropping `ensures`, `@verify.checkfree`, `@mem.no_heap`, `@mem.no_rc`,
      `@verify.lean`, or `pure` fails closed
    - `VacuousOrTrivialSpec`: newly introduced `requires false`, contradictory preconditions,
      `ensures true`, or `x == x` tautologies fail closed (`ScopeAudit`/`Refuto`)
    - `TrustBoundaryExpanded`: increasing `unsafe`, `@verify.assume`, or `@allow` fails closed
    - Documented Escape Hatch Auditability: an empty/undocumented escape never waives any violation,
      and every documented waiver is strictly counted in the audited escape ledger.

  License: MIT (Copyright (c) 2026 cpunion)
-/

namespace SpecDiffGuardSoundness

-- =========================================================================
-- Part 1: Semantic Spec Refinement Preorder & Liskov/Hoare Substitutability
-- =========================================================================

structure SemSpec (State Val : Type) where
  pre          : State → Prop
  post         : State → Val → Prop
  hasEnsures   : Bool
  hasCheckfree : Bool
  hasNoHeap    : Bool
  hasNoRc      : Bool
  hasLean      : Bool
  isPure       : Bool
  unsafeCount  : Nat
  assumeCount  : Nat
  allowCount   : Nat

def boolImplies (a b : Bool) : Prop := a = true → b = true

/-- Semantic behavioral subtyping / spec-strength refinement (`base ⊑ head`). -/
def specRefines {State Val : Type} (base head : SemSpec State Val) : Prop :=
  (∀ s, base.pre s → head.pre s) ∧
  (∀ s r, base.pre s → head.post s r → base.post s r) ∧
  boolImplies base.hasEnsures head.hasEnsures ∧
  boolImplies base.hasCheckfree head.hasCheckfree ∧
  boolImplies base.hasNoHeap head.hasNoHeap ∧
  boolImplies base.hasNoRc head.hasNoRc ∧
  boolImplies base.hasLean head.hasLean ∧
  boolImplies base.isPure head.isPure ∧
  head.unsafeCount ≤ base.unsafeCount ∧
  head.assumeCount ≤ base.assumeCount ∧
  head.allowCount ≤ base.allowCount

/-- Hoare partial correctness of an implementation `implFn` against `spec`. -/
def hoareValid {State Val : Type} (implFn : State → Val) (spec : SemSpec State Val) : Prop :=
  ∀ s, spec.pre s → spec.post s (implFn s)

/-- Theorem 1: Spec refinement is reflexive (`s ⊑ s`). -/
theorem thm_refines_refl {State Val : Type} (s : SemSpec State Val) :
    specRefines s s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ h; exact h
  · intro _ _ _ h; exact h
  · intro h; exact h
  · intro h; exact h
  · intro h; exact h
  · intro h; exact h
  · intro h; exact h
  · intro h; exact h
  · exact Nat.le_refl _
  · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- Theorem 2: Spec refinement is transitive (`s1 ⊑ s2 ∧ s2 ⊑ s3 → s1 ⊑ s3`). -/
theorem thm_refines_trans {State Val : Type} {s1 s2 s3 : SemSpec State Val}
    (h12 : specRefines s1 s2) (h23 : specRefines s2 s3) :
    specRefines s1 s3 := by
  rcases h12 with ⟨hp12, hq12, he12, hcf12, hnh12, hnr12, hl12, hpu12, hu12, ha12, hal12⟩
  rcases h23 with ⟨hp23, hq23, he23, hcf23, hnh23, hnr23, hl23, hpu23, hu23, ha23, hal23⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs; exact hp23 s (hp12 s hs)
  · intro s r hs hpost3
    exact hq12 s r hs (hq23 s r (hp12 s hs) hpost3)
  · intro h; exact he23 (he12 h)
  · intro h; exact hcf23 (hcf12 h)
  · intro h; exact hnh23 (hnh12 h)
  · intro h; exact hnr23 (hnr12 h)
  · intro h; exact hl23 (hl12 h)
  · intro h; exact hpu23 (hpu12 h)
  · exact Nat.le_trans hu23 hu12
  · exact Nat.le_trans ha23 ha12
  · exact Nat.le_trans hal23 hal12

/-- Theorem 3: Refinement preserves caller precondition safety (contravariance). -/
theorem thm_refines_preserves_caller_pre {State Val : Type} {base head : SemSpec State Val}
    (href : specRefines base head) (s : State) (hpre : base.pre s) :
    head.pre s :=
  href.1 s hpre

/-- Theorem 4: Refinement preserves callee postcondition guarantees (covariance under base.pre). -/
theorem thm_refines_preserves_callee_post {State Val : Type} {base head : SemSpec State Val}
    (href : specRefines base head) (s : State) (r : Val)
    (hpre : base.pre s) (hpost : head.post s r) :
    base.post s r :=
  href.2.1 s r hpre hpost

/-- Theorem 5: Liskov/Hoare substitutability — any implementation verified against `head`
    automatically satisfies `base` whenever `base ⊑ head`. -/
theorem thm_refines_hoare_substitution {State Val : Type} {base head : SemSpec State Val}
    {implFn : State → Val}
    (href : specRefines base head) (hvalid : hoareValid implFn head) :
    hoareValid implFn base := by
  intro s hpre
  have hpre' : head.pre s := href.1 s hpre
  have hpost' : head.post s (implFn s) := hvalid s hpre'
  exact href.2.1 s (implFn s) hpre hpost'

/-- Theorem 6: Strengthening `ensures` by conjoining an extra postcondition always refines `base`. -/
theorem thm_refines_strengthen_ensures_conj {State Val : Type}
    (base : SemSpec State Val) (extra : State → Val → Prop) :
    specRefines base { base with
      post := fun s r => base.post s r ∧ extra s r
      hasEnsures := true
    } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ h; exact h
  · intro _ _ _ h; exact h.1
  · intro _; rfl
  · intro h; exact h
  · intro h; exact h
  · intro h; exact h
  · intro h; exact h
  · intro h; exact h
  · exact Nat.le_refl _
  · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- Theorem 7: Weakening `requires` by disjunction (or dropping a conjunct) always refines `base`. -/
theorem thm_refines_weaken_requires_disj {State Val : Type}
    (base : SemSpec State Val) (extra : State → Prop) :
    specRefines base { base with pre := fun s => base.pre s ∨ extra s } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ h; exact Or.inl h
  · intro _ _ _ h; exact h
  · intro h; exact h
  · intro h; exact h
  · intro h; exact h
  · intro h; exact h
  · intro h; exact h
  · intro h; exact h
  · exact Nat.le_refl _
  · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- Theorem 8: Reducing trust-boundary counts (removing `unsafe`/`assume`/`allow`) always refines `base`. -/
theorem thm_refines_reduce_trust_boundary {State Val : Type}
    (base : SemSpec State Val) (u a l : Nat)
    (hu : u ≤ base.unsafeCount) (ha : a ≤ base.assumeCount) (hl : l ≤ base.allowCount) :
    specRefines base { base with unsafeCount := u, assumeCount := a, allowCount := l } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hu, ha, hl⟩
  · intro _ h; exact h
  · intro _ _ _ h; exact h
  · intro h; exact h
  · intro h; exact h
  · intro h; exact h
  · intro h; exact h
  · intro h; exact h
  · intro h; exact h

-- =========================================================================
-- Part 2: Executable Algebraic/Interval/Farkas Implication Prover & Soundness
-- =========================================================================

/-- Core normalized specification predicates mirroring `SpecAtom` in `spec_diff_guard.taut`. -/
inductive SpecPred : Type where
  | litTrue
  | litFalse
  | ge     (v : String) (c : Int)            -- v ≥ c
  | gt     (v : String) (c : Int)            -- v > c
  | le     (v : String) (c : Int)            -- v ≤ c
  | lt     (v : String) (c : Int)            -- v < c
  | eq     (v : String) (c : Int)            -- v = c
  | ne     (v : String) (c : Int)            -- v ≠ c
  | diffLe (x y : String) (c : Int)          -- x - y ≤ c
  | reflEq (v : String)                      -- v = v (trivial tautology)
  | reflNe (v : String)                      -- v ≠ v (vacuous contradiction)
  | opaque (tag : String)                    -- uninterpreted predicate
  deriving DecidableEq, Repr

/-- Exact mathematical-integer semantics of `SpecPred` under variable & opaque-predicate valuation. -/
def evalPred (env : String → Int) (opEnv : String → Prop) : SpecPred → Prop
  | .litTrue      => True
  | .litFalse     => False
  | .ge v c       => env v ≥ c
  | .gt v c       => env v > c
  | .le v c       => env v ≤ c
  | .lt v c       => env v < c
  | .eq v c       => env v = c
  | .ne v c       => env v ≠ c
  | .diffLe x y c => env x - env y ≤ c
  | .reflEq v     => env v = env v
  | .reflNe v     => env v ≠ env v
  | .opaque t     => opEnv t

def evalAll (env : String → Int) (opEnv : String → Prop) (ps : List SpecPred) : Prop :=
  ∀ p ∈ ps, evalPred env opEnv p

/-- Decidable single-premise algebraic/interval implication checker. -/
def impliesSingle (p q : SpecPred) : Bool :=
  if p == q then true
  else match p, q with
  | _, .litTrue => true
  | _, .reflEq _ => true
  | .litFalse, _ => true
  | .reflNe _, _ => true
  | .ge v1 c1, .ge v2 c2 => v1 == v2 && decide (c1 ≥ c2)
  | .ge v1 c1, .gt v2 c2 => v1 == v2 && decide (c1 > c2)
  | .ge v1 c1, .ne v2 c2 => v1 == v2 && decide (c1 > c2)
  | .gt v1 c1, .gt v2 c2 => v1 == v2 && decide (c1 ≥ c2)
  | .gt v1 c1, .ge v2 c2 => v1 == v2 && decide (c1 + 1 ≥ c2)
  | .gt v1 c1, .ne v2 c2 => v1 == v2 && decide (c1 ≥ c2)
  | .le v1 c1, .le v2 c2 => v1 == v2 && decide (c1 ≤ c2)
  | .le v1 c1, .lt v2 c2 => v1 == v2 && decide (c1 < c2)
  | .le v1 c1, .ne v2 c2 => v1 == v2 && decide (c1 < c2)
  | .lt v1 c1, .lt v2 c2 => v1 == v2 && decide (c1 ≤ c2)
  | .lt v1 c1, .le v2 c2 => v1 == v2 && decide (c1 - 1 ≤ c2)
  | .lt v1 c1, .ne v2 c2 => v1 == v2 && decide (c1 ≤ c2)
  | .eq v1 c1, .ge v2 c2 => v1 == v2 && decide (c1 ≥ c2)
  | .eq v1 c1, .gt v2 c2 => v1 == v2 && decide (c1 > c2)
  | .eq v1 c1, .le v2 c2 => v1 == v2 && decide (c1 ≤ c2)
  | .eq v1 c1, .lt v2 c2 => v1 == v2 && decide (c1 < c2)
  | .eq v1 c1, .ne v2 c2 => v1 == v2 && decide (c1 ≠ c2)
  | .diffLe x1 y1 c1, .diffLe x2 y2 c2 => x1 == x2 && y1 == y2 && decide (c1 ≤ c2)
  | _, _ => false

/-- Decidable 2-premise Farkas / Fourier-Motzkin linear combination rule. -/
def impliesPair (p1 p2 q : SpecPred) : Bool :=
  match p1, p2, q with
  -- (x - y ≤ c1) ∧ (y - z ≤ c2) ⟹ x - z ≤ c3  when c1 + c2 ≤ c3
  | .diffLe x1 y1 c1, .diffLe y2 z2 c2, .diffLe xq zq cq =>
      x1 == xq && y1 == y2 && z2 == zq && decide (c1 + c2 ≤ cq)
  -- (x - y ≤ c1) ∧ (y ≤ c2) ⟹ x ≤ c3  when c1 + c2 ≤ c3
  | .diffLe x1 y1 c1, .le y2 c2, .le xq cq =>
      x1 == xq && y1 == y2 && decide (c1 + c2 ≤ cq)
  -- (y - x ≤ c1) ∧ (y ≥ c2) ⟹ x ≥ c3  when c2 - c1 ≥ c3
  | .diffLe y1 x1 c1, .ge y2 c2, .ge xq cq =>
      x1 == xq && y1 == y2 && decide (c2 - c1 ≥ cq)
  -- (x - y ≤ c1) ∧ (y = c2) ⟹ x ≤ c3  when c1 + c2 ≤ c3
  | .diffLe x1 y1 c1, .eq y2 c2, .le xq cq =>
      x1 == xq && y1 == y2 && decide (c1 + c2 ≤ cq)
  -- (y - x ≤ c1) ∧ (y = c2) ⟹ x ≥ c3  when c2 - c1 ≥ c3
  | .diffLe y1 x1 c1, .eq y2 c2, .ge xq cq =>
      x1 == xq && y1 == y2 && decide (c2 - c1 ≥ cq)
  | _, _, _ => false

/-- Discharges a single goal `q` from a conjunction list `ps` via single or 2-premise Farkas rules. -/
def impliesGoal (ps : List SpecPred) (q : SpecPred) : Bool :=
  match q with
  | .litTrue  => true
  | .reflEq _ => true
  | _ =>
    ps.any (fun p => impliesSingle p q) ||
    ps.any (fun p1 => ps.any (fun p2 => impliesPair p1 p2 q))

/-- Discharges every goal in `qs` from premises `ps` (fail-closed if any goal is unproved). -/
def impliesClauseList (ps qs : List SpecPred) : Bool :=
  qs.all (fun q => impliesGoal ps q)

/-- Theorem 9: `impliesSingle` is reflexive on every predicate. -/
theorem thm_implies_single_refl (p : SpecPred) :
    impliesSingle p p = true := by
  simp [impliesSingle]

/-- Theorem 10: Lower-bound strengthening soundness (`v ≥ c1 ∧ c1 ≥ c2 → v ≥ c2`). -/
theorem thm_implies_single_ge_sound (v : String) (c1 c2 : Int)
    (h : impliesSingle (.ge v c1) (.ge v c2) = true) :
    ∀ env opEnv, evalPred env opEnv (.ge v c1) → evalPred env opEnv (.ge v c2) := by
  intro env opEnv hv
  unfold impliesSingle at h
  by_cases heq : SpecPred.ge v c1 == SpecPred.ge v c2
  · have hEq : SpecPred.ge v c1 = SpecPred.ge v c2 := eq_of_beq heq
    cases hEq
    exact hv
  · simp [heq] at h
    simp [evalPred] at hv ⊢
    omega

/-- Theorem 11: Strict-to-nonstrict integer bound soundness (`v > c1 ∧ c1 + 1 ≥ c2 → v ≥ c2`). -/
theorem thm_implies_single_gt_to_ge_sound (v : String) (c1 c2 : Int)
    (h : impliesSingle (.gt v c1) (.ge v c2) = true) :
    ∀ env opEnv, evalPred env opEnv (.gt v c1) → evalPred env opEnv (.ge v c2) := by
  intro env opEnv hv
  simp [impliesSingle] at h
  simp [evalPred] at hv ⊢
  omega

/-- Theorem 12: Upper-bound tightening soundness (`v ≤ c1 ∧ c1 ≤ c2 → v ≤ c2`). -/
theorem thm_implies_single_le_sound (v : String) (c1 c2 : Int)
    (h : impliesSingle (.le v c1) (.le v c2) = true) :
    ∀ env opEnv, evalPred env opEnv (.le v c1) → evalPred env opEnv (.le v c2) := by
  intro env opEnv hv
  unfold impliesSingle at h
  by_cases heq : SpecPred.le v c1 == SpecPred.le v c2
  · have hEq : SpecPred.le v c1 = SpecPred.le v c2 := eq_of_beq heq
    cases hEq
    exact hv
  · simp [heq] at h
    simp [evalPred] at hv ⊢
    omega

/-- Theorem 13: Strict upper-bound to non-strict upper-bound soundness (`v < c1 ∧ c1 - 1 ≤ c2 → v ≤ c2`). -/
theorem thm_implies_single_lt_to_le_sound (v : String) (c1 c2 : Int)
    (h : impliesSingle (.lt v c1) (.le v c2) = true) :
    ∀ env opEnv, evalPred env opEnv (.lt v c1) → evalPred env opEnv (.le v c2) := by
  intro env opEnv hv
  simp [impliesSingle] at h
  simp [evalPred] at hv ⊢
  omega

/-- Theorem 14: Relational difference-bound tightening soundness (`x - y ≤ c1 ∧ c1 ≤ c2 → x - y ≤ c2`). -/
theorem thm_implies_single_diff_le_sound (x y : String) (c1 c2 : Int)
    (h : impliesSingle (.diffLe x y c1) (.diffLe x y c2) = true) :
    ∀ env opEnv, evalPred env opEnv (.diffLe x y c1) → evalPred env opEnv (.diffLe x y c2) := by
  intro env opEnv hv
  unfold impliesSingle at h
  by_cases heq : SpecPred.diffLe x y c1 == SpecPred.diffLe x y c2
  · have hEq : SpecPred.diffLe x y c1 = SpecPred.diffLe x y c2 := eq_of_beq heq
    cases hEq
    exact hv
  · simp [heq] at h
    simp [evalPred] at hv ⊢
    omega

/-- Theorem 15: MASTER single-premise implication soundness — EVERY `true` result of
    `impliesSingle` is a valid semantic entailment over all integer environments. -/
theorem thm_implies_single_sound (p q : SpecPred)
    (h : impliesSingle p q = true) :
    ∀ env opEnv, evalPred env opEnv p → evalPred env opEnv q := by
  intro env opEnv hp
  unfold impliesSingle at h
  by_cases heq : (p == q) = true
  · have hEq : p = q := eq_of_beq heq
    subst hEq
    exact hp
  · simp [heq] at h
    cases p <;> cases q <;> simp [evalPred] at hp h ⊢ <;> try omega
    all_goals
      try (rcases h with ⟨h1, h2⟩; subst h1; omega)
    all_goals
      try (rcases h with ⟨⟨h1, h2⟩, h3⟩; subst h1; subst h2; omega)

/-- Theorem 16: MASTER 2-premise Farkas / Fourier-Motzkin combination soundness. -/
theorem thm_implies_pair_sound (p1 p2 q : SpecPred)
    (h : impliesPair p1 p2 q = true) :
    ∀ env opEnv, evalPred env opEnv p1 → evalPred env opEnv p2 → evalPred env opEnv q := by
  intro env opEnv hp1 hp2
  unfold impliesPair at h
  cases p1 <;> cases p2 <;> cases q <;> simp [evalPred] at hp1 hp2 h ⊢
  all_goals
    try (rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; subst h1; subst h2; subst h3; omega)
  all_goals
    try (rcases h with ⟨⟨h1, h2⟩, h3⟩; subst h1; subst h2; omega)

/-- Theorem 17: Single-goal discharge soundness (`impliesGoal ps q = true → ps ⊨ q`). -/
theorem thm_implies_goal_sound (ps : List SpecPred) (q : SpecPred)
    (h : impliesGoal ps q = true) :
    ∀ env opEnv, evalAll env opEnv ps → evalPred env opEnv q := by
  intro env opEnv hall
  cases q with
  | litTrue => trivial
  | reflEq _ => rfl
  | _ =>
    simp [impliesGoal] at h
    rcases h with ⟨p, hpmem, hsp⟩ | ⟨p1, hp1mem, p2, hp2mem, hpp⟩
    · exact thm_implies_single_sound p _ hsp env opEnv (hall p hpmem)
    · exact thm_implies_pair_sound p1 p2 _ hpp env opEnv (hall p1 hp1mem) (hall p2 hp2mem)

/-- Theorem 18: MASTER clause-list implication soundness (`impliesClauseList ps qs = true → ps ⊨ qs`). -/
theorem thm_implies_clause_list_sound (ps qs : List SpecPred)
    (h : impliesClauseList ps qs = true) :
    ∀ env opEnv, evalAll env opEnv ps → evalAll env opEnv qs := by
  intro env opEnv hall q hqmem
  simp [impliesClauseList] at h
  exact thm_implies_goal_sound ps q (h q hqmem) env opEnv hall

/-- Theorem 19: `impliesClauseList` is reflexive (`ps ⟹ ps` always holds). -/
theorem thm_implies_clause_list_refl (ps : List SpecPred) :
    impliesClauseList ps ps = true := by
  simp only [impliesClauseList, List.all_eq_true]
  intro q hq
  cases q with
  | litTrue => rfl
  | reflEq _ => rfl
  | _ =>
    simp only [impliesGoal, Bool.or_eq_true, List.any_eq_true]
    left
    exact ⟨_, hq, thm_implies_single_refl _⟩

/-- Theorem 20: Adding a premise conjunct (strengthening `ensures`) preserves implication monotonically. -/
theorem thm_implies_clause_list_strengthen_premise (p : SpecPred) (ps qs : List SpecPred)
    (h : impliesClauseList ps qs = true) :
    impliesClauseList (p :: ps) qs = true := by
  simp only [impliesClauseList, List.all_eq_true] at h ⊢
  intro q hq
  have hg := h q hq
  cases q with
  | litTrue => rfl
  | reflEq _ => rfl
  | _ =>
    simp only [impliesGoal, Bool.or_eq_true, List.any_eq_true] at hg ⊢
    rcases hg with ⟨r, hr, hsr⟩ | ⟨r1, hr1, r2, hr2, hpr⟩
    · left
      exact ⟨r, List.mem_cons_of_mem p hr, hsr⟩
    · right
      exact ⟨r1, List.mem_cons_of_mem p hr1, r2, List.mem_cons_of_mem p hr2, hpr⟩

/-- Theorem 21: Dropping a conjunct from `requires` (weakening precondition) ALWAYS passes implication. -/
theorem thm_implies_clause_list_weaken_drop_conjunct (extra : SpecPred) (ps : List SpecPred) :
    impliesClauseList (extra :: ps) ps = true :=
  thm_implies_clause_list_strengthen_premise extra ps ps (thm_implies_clause_list_refl ps)

/-- Theorem 22: Concrete positive strengthening witness: `result ≥ 1` implies `result ≥ 0`. -/
theorem thm_concrete_ensures_strengthen_ok :
    impliesClauseList [.ge "result" 1] [.ge "result" 0] = true := by
  rfl

/-- Theorem 23: Concrete negative weakening witness: `result ≥ 0` does NOT imply `result ≥ 1` (fail-closed!). -/
theorem thm_concrete_ensures_weaken_rejected :
    impliesClauseList [.ge "result" 0] [.ge "result" 1] = false := by
  rfl

/-- Theorem 24: Concrete positive/negative `requires` witnesses: `x > 0 ⟹ x ≥ 0` passes, `x ≥ 0 ⇏ x > 0` fails! -/
theorem thm_concrete_requires_weaken_vs_strengthen :
    impliesClauseList [.gt "x" 0] [.ge "x" 0] = true ∧
    impliesClauseList [.ge "x" 0] [.gt "x" 0] = false := by
  exact ⟨rfl, rfl⟩

/-- Theorem 25: Concrete relational Farkas witness: `(result - x ≥ 0) ∧ (x ≥ 1)` (encoded `x - result ≤ 0 ∧ x ≥ 1`)
    implies `result ≥ 1` AND `result ≥ 0`. -/
theorem thm_concrete_farkas_relational_strengthen_ok :
    impliesClauseList [.diffLe "x" "result" 0, .ge "x" 1] [.ge "result" 1, .ge "result" 0] = true := by
  rfl

-- =========================================================================
-- Part 3: Vacuity & Triviality Detection Soundness (`Refuto` / `ScopeAudit`)
-- =========================================================================

def isVacuousAtom : SpecPred → Bool
  | .litFalse => true
  | .reflNe _ => true
  | _         => false

def isContradictoryPair (p1 p2 : SpecPred) : Bool :=
  match p1, p2 with
  | .ge v1 lo, .le v2 hi => v1 == v2 && decide (lo > hi)
  | .ge v1 lo, .lt v2 hi => v1 == v2 && decide (lo ≥ hi)
  | .gt v1 lo, .le v2 hi => v1 == v2 && decide (lo ≥ hi)
  | .gt v1 lo, .lt v2 hi => v1 == v2 && decide (lo + 1 ≥ hi)
  | .eq v1 c1, .eq v2 c2 => v1 == v2 && decide (c1 ≠ c2)
  | .eq v1 c1, .ne v2 c2 => v1 == v2 && decide (c1 = c2)
  | .eq v1 c1, .gt v2 lo => v1 == v2 && decide (c1 ≤ lo)
  | .eq v1 c1, .ge v2 lo => v1 == v2 && decide (c1 < lo)
  | .eq v1 c1, .lt v2 hi => v1 == v2 && decide (c1 ≥ hi)
  | .eq v1 c1, .le v2 hi => v1 == v2 && decide (c1 > hi)
  | _, _                 => false

def isVacuousRequiresList (ps : List SpecPred) : Bool :=
  ps.any isVacuousAtom ||
  ps.any (fun p1 => ps.any (fun p2 => isContradictoryPair p1 p2))

def isTrivialEnsuresAtom : SpecPred → Bool
  | .litTrue  => true
  | .reflEq _ => true
  | _         => false

def hasTrivialEnsuresList (ps : List SpecPred) : Bool :=
  ps.any isTrivialEnsuresAtom

/-- Executable mirror of `spec_diff_vacuity_ok` in `spec_diff_guard.taut`. -/
def specDiffVacuityOk (hasVacReq hasTrivEns : Bool) : Bool :=
  !hasVacReq && !hasTrivEns

/-- Theorem 26: Every atom flagged by `isVacuousAtom` is unsatisfiable in ALL environments. -/
theorem thm_vacuous_atom_unsat (p : SpecPred) (h : isVacuousAtom p = true) :
    ∀ env opEnv, ¬ evalPred env opEnv p := by
  intro env opEnv hp
  cases p <;> simp [isVacuousAtom] at h
  · exact hp
  · exact hp rfl

/-- Theorem 27: Every pair flagged by `isContradictoryPair` is jointly unsatisfiable. -/
theorem thm_contradictory_pair_unsat (p1 p2 : SpecPred) (h : isContradictoryPair p1 p2 = true) :
    ∀ env opEnv, ¬ (evalPred env opEnv p1 ∧ evalPred env opEnv p2) := by
  intro env opEnv ⟨hp1, hp2⟩
  unfold isContradictoryPair at h
  cases p1 <;> cases p2 <;> simp [evalPred] at hp1 hp2 h
  all_goals
    rcases h with ⟨hv, hcmp⟩
    subst hv
    omega

/-- Theorem 28: MASTER vacuity soundness — if `isVacuousRequiresList ps = true`, NO input satisfies `ps`. -/
theorem thm_vacuous_requires_unsat (ps : List SpecPred) (h : isVacuousRequiresList ps = true) :
    ∀ env opEnv, ¬ evalAll env opEnv ps := by
  intro env opEnv hall
  simp only [isVacuousRequiresList, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨p, hp, hvac⟩ | ⟨p1, hp1, p2, hp2, hcon⟩
  · exact thm_vacuous_atom_unsat p hvac env opEnv (hall p hp)
  · exact thm_contradictory_pair_unsat p1 p2 hcon env opEnv ⟨hall p1 hp1, hall p2 hp2⟩

/-- Theorem 29: MASTER trivial-ensures soundness — every atom flagged by `isTrivialEnsuresAtom`
    holds unconditionally for EVERY return value (zero behavioral constraint). -/
theorem thm_trivial_ensures_always_holds (p : SpecPred) (h : isTrivialEnsuresAtom p = true) :
    ∀ env opEnv, evalPred env opEnv p := by
  intro env opEnv
  cases p <;> simp [isTrivialEnsuresAtom] at h
  · trivial
  · rfl

/-- Theorem 30: `specDiffVacuityOk` rejects EVERY vacuous `requires` fail-closed. -/
theorem thm_vacuity_guard_rejects_vacuous_req (triv : Bool) :
    specDiffVacuityOk true triv = false := by
  simp [specDiffVacuityOk]

/-- Theorem 31: `specDiffVacuityOk` rejects EVERY trivial `ensures` fail-closed. -/
theorem thm_vacuity_guard_rejects_trivial_ens (vac : Bool) :
    specDiffVacuityOk vac true = false := by
  cases vac <;> simp [specDiffVacuityOk]

/-- Theorem 32: `specDiffVacuityOk` passes iff NEITHER vacuous `requires` NOR trivial `ensures` exists. -/
theorem thm_vacuity_guard_iff_clean (vac triv : Bool) :
    specDiffVacuityOk vac triv = true ↔ vac = false ∧ triv = false := by
  cases vac <;> cases triv <;> simp [specDiffVacuityOk]

-- =========================================================================
-- Part 4: Contract Preservation, Trust Monotonicity & Fail-Closed Composition
-- =========================================================================

inductive SpecDiffViolationKind : Type where
  | ensuresWeakened
  | requiresStrengthened
  | contractDropped
  | vacuousOrTrivialSpec
  | trustBoundaryExpanded
  deriving DecidableEq, Repr

/-- Executable mirrors of `spec_diff_guard.taut` decision kernels. -/
def specDiffAttrOk (baseHas headHas : Bool) : Bool :=
  !baseHas || headHas

def specDiffContractPreservedOk
    (baseEns headEns baseCf headCf baseNh headNh baseNr headNr baseLean headLean basePure headPure : Bool) : Bool :=
  specDiffAttrOk baseEns headEns &&
  specDiffAttrOk baseCf headCf &&
  specDiffAttrOk baseNh headNh &&
  specDiffAttrOk baseNr headNr &&
  specDiffAttrOk baseLean headLean &&
  specDiffAttrOk basePure headPure

def specDiffTrustOk
    (baseUnsafe headUnsafe baseAssume headAssume baseAllow headAllow : Nat) : Bool :=
  decide (headUnsafe ≤ baseUnsafe ∧ headAssume ≤ baseAssume ∧ headAllow ≤ baseAllow)

def specDiffVerdictOk (ensWeak reqStr dropCnt vacCnt trustCnt : Nat) : Bool :=
  decide (ensWeak = 0 ∧ reqStr = 0 ∧ dropCnt = 0 ∧ vacCnt = 0 ∧ trustCnt = 0)

structure FnSpecModel where
  requires     : List SpecPred
  ensures      : List SpecPred
  hasCheckfree : Bool
  hasNoHeap    : Bool
  hasNoRc      : Bool
  hasLean      : Bool
  isPure       : Bool
  unsafeCount  : Nat
  assumeCount  : Nat
  allowCount   : Nat
  deriving DecidableEq, Repr

def fnHasEnsures (m : FnSpecModel) : Bool := !m.ensures.isEmpty

def newlyIntroducedVacuity (base head : FnSpecModel) : Bool :=
  let newVacReq := isVacuousRequiresList head.requires && !isVacuousRequiresList base.requires
  let newTrivEns := head.ensures.any (fun e => isTrivialEnsuresAtom e && !(base.ensures.contains e))
  newVacReq || newTrivEns

def fnDiffViolations (base head : FnSpecModel) : List SpecDiffViolationKind :=
  let dropViol :=
    if !specDiffContractPreservedOk
        (fnHasEnsures base) (fnHasEnsures head)
        base.hasCheckfree head.hasCheckfree
        base.hasNoHeap head.hasNoHeap
        base.hasNoRc head.hasNoRc
        base.hasLean head.hasLean
        base.isPure head.isPure
    then [SpecDiffViolationKind.contractDropped] else []
  let ensPremises := if isVacuousRequiresList base.requires then head.ensures else base.requires ++ head.ensures
  let ensViol :=
    if fnHasEnsures base && fnHasEnsures head && !impliesClauseList ensPremises base.ensures
    then [SpecDiffViolationKind.ensuresWeakened] else []
  let reqViol :=
    if !impliesClauseList base.requires head.requires
    then [SpecDiffViolationKind.requiresStrengthened] else []
  let vacViol :=
    if newlyIntroducedVacuity base head
    then [SpecDiffViolationKind.vacuousOrTrivialSpec] else []
  let trustViol :=
    if !specDiffTrustOk
        base.unsafeCount head.unsafeCount
        base.assumeCount head.assumeCount
        base.allowCount head.allowCount
    then [SpecDiffViolationKind.trustBoundaryExpanded] else []
  dropViol ++ ensViol ++ reqViol ++ vacViol ++ trustViol

def fnDiffPasses (base head : FnSpecModel) : Bool :=
  (fnDiffViolations base head).isEmpty

/-- Documented escape hatch model: only a non-empty documented reason may waive violations,
    and every waived violation is preserved verbatim in `auditedEscapes`. -/
structure EscapeOutcome where
  unwaived       : List SpecDiffViolationKind
  auditedEscapes : List SpecDiffViolationKind
  deriving DecidableEq, Repr

def applyEscapeHatch (viols : List SpecDiffViolationKind) (hasDocReason : Bool) : EscapeOutcome :=
  if hasDocReason then
    { unwaived := [], auditedEscapes := viols }
  else
    { unwaived := viols, auditedEscapes := [] }

def programDiffViolations (pairs : List (FnSpecModel × FnSpecModel)) : List SpecDiffViolationKind :=
  pairs.flatMap (fun p => fnDiffViolations p.1 p.2)

def programDiffPasses (pairs : List (FnSpecModel × FnSpecModel)) : Bool :=
  (programDiffViolations pairs).isEmpty

def countKind (vs : List SpecDiffViolationKind) (k : SpecDiffViolationKind) : Nat :=
  (vs.filter (fun x => decide (x = k))).length

/-- Theorem 33: Attribute preservation is reflexive and transitive, and rejects ANY drop fail-closed. -/
theorem thm_attr_ok_preorder_and_reject_drop (a b c : Bool) :
    specDiffAttrOk a a = true ∧
    (specDiffAttrOk a b = true → specDiffAttrOk b c = true → specDiffAttrOk a c = true) ∧
    specDiffAttrOk true false = false := by
  cases a <;> cases b <;> cases c <;> simp [specDiffAttrOk]

/-- Theorem 34: Dropping ANY of `ensures`, `@verify.checkfree`, `@mem.no_heap`, `@mem.no_rc`,
    `@verify.lean`, or `pure` causes `specDiffContractPreservedOk` to fail closed. -/
theorem thm_contract_preserved_rejects_any_drop
    (be he bcf hcf bnh hnh bnr hnr bl hl bp hp : Bool)
    (h : (be = true ∧ he = false) ∨ (bcf = true ∧ hcf = false) ∨ (bnh = true ∧ hnh = false) ∨
         (bnr = true ∧ hnr = false) ∨ (bl = true ∧ hl = false) ∨ (bp = true ∧ hp = false)) :
    specDiffContractPreservedOk be he bcf hcf bnh hnh bnr hnr bl hl bp hp = false := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [specDiffContractPreservedOk, specDiffAttrOk]

/-- Theorem 35: Trust-boundary monotonicity is reflexive and transitive. -/
theorem thm_trust_ok_preorder (u1 u2 u3 a1 a2 a3 l1 l2 l3 : Nat) :
    specDiffTrustOk u1 u1 a1 a1 l1 l1 = true ∧
    (specDiffTrustOk u1 u2 a1 a2 l1 l2 = true →
     specDiffTrustOk u2 u3 a2 a3 l2 l3 = true →
     specDiffTrustOk u1 u3 a1 a3 l1 l3 = true) := by
  constructor
  · simp [specDiffTrustOk]
  · intro h12 h23
    simp only [specDiffTrustOk, decide_eq_true_eq] at h12 h23 ⊢
    omega

/-- Theorem 36: Trust-boundary guard rejects ANY expansion in `unsafe`, `@verify.assume`, or `@allow`. -/
theorem thm_trust_rejects_any_expansion (bu hu ba ha bl hl : Nat)
    (h : hu > bu ∨ ha > ba ∨ hl > bl) :
    specDiffTrustOk bu hu ba ha bl hl = false := by
  unfold specDiffTrustOk
  simp only [decide_eq_false_iff_not]
  omega

/-- Theorem 37: Aggregate verdict is fail-closed iff ALL 5 violation counts are 0. -/
theorem thm_verdict_fail_closed_iff (e r d v t : Nat) :
    specDiffVerdictOk e r d v t = true ↔ e = 0 ∧ r = 0 ∧ d = 0 ∧ v = 0 ∧ t = 0 := by
  simp [specDiffVerdictOk]

/-- Theorem 38: Aggregate verdict rejects ANY single positive violation count (0 silent bypasses). -/
theorem thm_verdict_rejects_any_positive (e r d v t : Nat)
    (h : e > 0 ∨ r > 0 ∨ d > 0 ∨ v > 0 ∨ t > 0) :
    specDiffVerdictOk e r d v t = false := by
  unfold specDiffVerdictOk
  simp only [decide_eq_false_iff_not]
  omega

/-- Helper lemma: appending extra premises to the left preserves `impliesClauseList` reflexivity. -/
theorem thm_implies_clause_list_append_left (pref ps : List SpecPred) :
    impliesClauseList (pref ++ ps) ps = true := by
  induction pref with
  | nil => exact thm_implies_clause_list_refl ps
  | cons a rest ih =>
    simpa [List.cons_append] using thm_implies_clause_list_strengthen_premise a (rest ++ ps) ps ih

/-- Theorem 39: Guard reflexivity — comparing any function snapshot with itself produces 0 violations! -/
theorem thm_fn_diff_refl (m : FnSpecModel) :
    fnDiffViolations m m = [] := by
  have hcp : specDiffContractPreservedOk
      (fnHasEnsures m) (fnHasEnsures m)
      m.hasCheckfree m.hasCheckfree
      m.hasNoHeap m.hasNoHeap
      m.hasNoRc m.hasNoRc
      m.hasLean m.hasLean
      m.isPure m.isPure = true := by
    cases fnHasEnsures m <;> cases m.hasCheckfree <;> cases m.hasNoHeap <;>
      cases m.hasNoRc <;> cases m.hasLean <;> cases m.isPure <;>
      rfl
  have htr : specDiffTrustOk
      m.unsafeCount m.unsafeCount
      m.assumeCount m.assumeCount
      m.allowCount m.allowCount = true := by
    simp [specDiffTrustOk]
  have hreq : impliesClauseList m.requires m.requires = true :=
    thm_implies_clause_list_refl m.requires
  have hens : impliesClauseList
      (if isVacuousRequiresList m.requires then m.ensures else m.requires ++ m.ensures)
      m.ensures = true := by
    split
    · exact thm_implies_clause_list_refl m.ensures
    · exact thm_implies_clause_list_append_left m.requires m.ensures
  have hvac : newlyIntroducedVacuity m m = false := by
    unfold newlyIntroducedVacuity
    have h1 : (isVacuousRequiresList m.requires && !isVacuousRequiresList m.requires) = false := by
      cases isVacuousRequiresList m.requires <;> rfl
    simp [h1]
    intro x hx _
    exact hx
  simp [fnDiffViolations, hcp, htr, hreq, hens, hvac]

/-- Theorem 40: Program diff compositionality — diffing `p1 ++ p2` concatenates violations exactly. -/
theorem thm_program_diff_append (p1 p2 : List (FnSpecModel × FnSpecModel)) :
    programDiffViolations (p1 ++ p2) = programDiffViolations p1 ++ programDiffViolations p2 := by
  simp [programDiffViolations, List.flatMap_append]

/-- Theorem 41: Zero false negatives — if ANY function pair in a PR fails the guard,
    the whole PR diff guard MUST fail closed. -/
theorem thm_program_diff_zero_false_negatives (pairs : List (FnSpecModel × FnSpecModel))
    (p : FnSpecModel × FnSpecModel) (hmem : p ∈ pairs) (hbad : fnDiffPasses p.1 p.2 = false) :
    programDiffPasses pairs = false := by
  unfold programDiffPasses programDiffViolations
  unfold fnDiffPasses at hbad
  have hne : fnDiffViolations p.1 p.2 ≠ [] := by
    intro heq
    simp [heq] at hbad
  cases hv : fnDiffViolations p.1 p.2 with
  | nil => exact absurd hv hne
  | cons k ks =>
    have hkmem : k ∈ pairs.flatMap (fun q => fnDiffViolations q.1 q.2) := by
      rw [List.mem_flatMap]
      refine ⟨p, hmem, ?_⟩
      rw [hv]
      simp
    cases hf : pairs.flatMap (fun q => fnDiffViolations q.1 q.2) with
    | nil =>
      rw [hf] at hkmem
      simp at hkmem
    | cons _ _ => rfl

/-- Theorem 42: Program diff soundness — passing guarantees EVERY function pair passed all 5 rules. -/
theorem thm_program_diff_sound_all_fns (pairs : List (FnSpecModel × FnSpecModel))
    (hpass : programDiffPasses pairs = true) :
    ∀ p ∈ pairs, fnDiffPasses p.1 p.2 = true := by
  intro p hmem
  cases hfp : fnDiffPasses p.1 p.2 with
  | true => rfl
  | false =>
    have hfail := thm_program_diff_zero_false_negatives pairs p hmem hfp
    rw [hpass] at hfail
    contradiction

/-- Theorem 43: Exact equivalence between `programDiffPasses` and `specDiffVerdictOk` over all 5 category counts. -/
theorem thm_program_diff_passes_iff_all_five_counts_zero (pairs : List (FnSpecModel × FnSpecModel)) :
    programDiffPasses pairs = true ↔
    specDiffVerdictOk
      (countKind (programDiffViolations pairs) .ensuresWeakened)
      (countKind (programDiffViolations pairs) .requiresStrengthened)
      (countKind (programDiffViolations pairs) .contractDropped)
      (countKind (programDiffViolations pairs) .vacuousOrTrivialSpec)
      (countKind (programDiffViolations pairs) .trustBoundaryExpanded) = true := by
  rw [thm_verdict_fail_closed_iff]
  unfold programDiffPasses
  constructor
  · intro hemp
    have hnil : programDiffViolations pairs = [] := by
      cases h : programDiffViolations pairs with
      | nil => rfl
      | cons _ _ => simp [h] at hemp
    simp [hnil, countKind]
  · intro ⟨h1, h2, h3, h4, h5⟩
    cases h : programDiffViolations pairs with
    | nil => rfl
    | cons k ks =>
      have hcnt : countKind (k :: ks) k > 0 := by
        simp [countKind]
      cases k with
      | ensuresWeakened => rw [h] at h1; omega
      | requiresStrengthened => rw [h] at h2; omega
      | contractDropped => rw [h] at h3; omega
      | vacuousOrTrivialSpec => rw [h] at h4; omega
      | trustBoundaryExpanded => rw [h] at h5; omega

/-- Theorem 44: Escape-hatch auditability & fail-closed undocumented rejection —
    (a) without a documented reason, NO violation is ever waived;
    (b) with a documented reason, EVERY waived violation is preserved verbatim in `auditedEscapes`
        so reviewers can never miss an escape. -/
theorem thm_escape_hatch_fail_closed_and_auditable (viols : List SpecDiffViolationKind) :
    (applyEscapeHatch viols false).unwaived = viols ∧
    (applyEscapeHatch viols true).auditedEscapes = viols ∧
    (viols ≠ [] → (applyEscapeHatch viols true).auditedEscapes.length > 0) := by
  refine ⟨rfl, rfl, ?_⟩
  intro hne
  cases viols with
  | nil => exact absurd rfl hne
  | cons _ _ => simp [applyEscapeHatch]

-- Axiom cleanliness audit (standard axioms ONLY: propext, Classical.choice, Quot.sound)
#print axioms thm_refines_refl
#print axioms thm_refines_trans
#print axioms thm_refines_hoare_substitution
#print axioms thm_implies_single_sound
#print axioms thm_implies_pair_sound
#print axioms thm_implies_clause_list_sound
#print axioms thm_vacuous_requires_unsat
#print axioms thm_trivial_ensures_always_holds
#print axioms thm_fn_diff_refl
#print axioms thm_program_diff_zero_false_negatives
#print axioms thm_program_diff_passes_iff_all_five_counts_zero
#print axioms thm_escape_hatch_fail_closed_and_auditable

end SpecDiffGuardSoundness
