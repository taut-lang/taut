/-
  proofs/lean4/SpecMutateFastFunnelSoundness.lean
  Formal Soundness, Completeness & Anti-Poisoning Metatheory for the
  Anti-Goodhart `--spec-mutate` 4-Stage 20x-100x Fast Funnel (`taut#465`):
    1. Stage-2 Microsecond Concrete / Boundary Witness Refutation Soundness
       (zero false non-equivalence classifications, zero false contract kills,
        equivalence preservation, probe-bank monotonicity).
    2. Weak-Spec Detection Completeness on Sorting (`ElementOverwrite` & `StmtDelete`):
       formal proof that `ElementOverwrite` (`[3, 1, 2] |-> [0, 0, 0]` and general
       `replicate xs.length 0`) satisfies `isSorted /\ lenPreserved` (survives weak
       sort spec -> flagged `WeakSpec`) and FAILS `multisetEq` (killed by strong
       spec -> `Strong`), plus single-element overwrite and `StmtDelete` swap drop.
    3. Stage-4 Content-Addressed Memo Cache Soundness & Anti-Poisoning:
       `SHA-256(fn_body_hash || contract_hash || callee_summary_hash || mutator_version)`
       strict invalidation on ANY 1-field mutation, tamper-seal rejection, plus
       constructive negative controls proving stale-verdict poisoning if `contract_hash`,
       `callee_summary_hash`, or `mutator_version` is omitted.
    4. Monotonic Funnel Conservation & Fail-Closed `SpecStrength` (`Strong` / `Partial` /
       `WeakSpec`) + `--require-strong-specs` gate (zero silent skipping on timeout/error).
    5. Stage-1 Scoped Slicing Non-Interference, Stage-3 Single-Invocation Batched
       Equivalence Conservation (fail-closed on timeout/truncation, `1` vs `N` calls),
       and End-to-End 4-Stage Funnel Zero-False-Strong Theorem.

  Pinned to `leanprover/lean4:v4.36.0`. Zero `sorry`, standard axioms
  (`[propext, Classical.choice, Quot.sound]`) ONLY.
-/

namespace SpecMutateFastFunnelSoundness

-- ============================================================================
-- 1. Stage-2 Microsecond Concrete / Boundary Witness Refutation Soundness
-- ============================================================================

/-- Semantic equivalence of `orig` and `mutFn` over all inputs satisfying precondition `Pre`. -/
def SemEquiv {D R : Type} (Pre : D → Prop) (orig mutFn : D → R) : Prop :=
  ∀ x, Pre x → orig x = mutFn x

/-- Functional specification satisfaction: every valid input satisfies postcondition `Post`. -/
def SatisfiesSpec {D R : Type} (Pre : D → Prop) (Post : D → R → Prop) (f : D → R) : Prop :=
  ∀ x, Pre x → Post x (f x)

/-- Stage-2 deterministic concrete probe pre-filter searching a boundary bank `bank`
    for a single concrete witness `x` satisfying `Pre x` with `orig x != mutFn x`. -/
def concreteDistinguish {D R : Type} [DecidableEq R]
    (preB : D → Bool) (orig mutFn : D → R) : List D → Option D
  | [] => none
  | x :: xs =>
    if preB x && (orig x != mutFn x) then
      some x
    else
      concreteDistinguish preB orig mutFn xs

/-- Stage-2 concrete contract falsifier searching a boundary bank `bank` for a concrete
    input `x` satisfying `Pre x` where `mutFn x` violates `Post`. -/
def concreteFalsify {D R : Type}
    (preB : D → Bool) (postB : D → R → Bool) (mutFn : D → R) : List D → Option D
  | [] => none
  | x :: xs =>
    if preB x && !(postB x (mutFn x)) then
      some x
    else
      concreteFalsify preB postB mutFn xs

/-- Default scalar boundary bank (overflow-safe small + extreme boundaries). -/
def defaultScalarBank : List Int :=
  [0, 1, -1, 2, -2, 7, -7, 1000000, -1000000]

/-- Default small-vector boundary bank covering unsorted, pair, duplicate, empty, singleton. -/
def defaultVectorBank : List (List Int) :=
  [[3, 1, 2], [2, 1], [1, 1, 2], [], [5]]

/-- Theorem 1: Unconditional single-witness refutation of functional equivalence. -/
theorem thm_concrete_witness_refutes_equiv_uncond {D R : Type}
    (orig mutFn : D → R) (h : ∃ x, orig x ≠ mutFn x) :
    ¬ (∀ x, orig x = mutFn x) := by
  intro hall
  rcases h with ⟨x, hne⟩
  exact hne (hall x)

/-- Theorem 2: Preconditioned single-witness refutation of semantic equivalence. -/
theorem thm_concrete_witness_refutes_sem_equiv {D R : Type}
    (Pre : D → Prop) (orig mutFn : D → R) (h : ∃ x, Pre x ∧ orig x ≠ mutFn x) :
    ¬ SemEquiv Pre orig mutFn := by
  intro heq
  rcases h with ⟨x, hpre, hne⟩
  exact hne (heq x hpre)

/-- Theorem 3: Any witness returned by `concreteDistinguish` belongs to the probe bank. -/
theorem thm_stage2_witness_mem_bank {D R : Type} [DecidableEq R]
    (preB : D → Bool) (orig mutFn : D → R) (bank : List D) (w : D)
    (h : concreteDistinguish preB orig mutFn bank = some w) :
    w ∈ bank := by
  induction bank with
  | nil => simp [concreteDistinguish] at h
  | cons x xs ih =>
    unfold concreteDistinguish at h
    split at h
    · injection h with hxw
      subst hxw
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (ih h)

/-- Theorem 4: Any witness returned by `concreteDistinguish` satisfies `preB w = true`
    and `orig w ≠ mutFn w`. -/
theorem thm_stage2_witness_valid {D R : Type} [DecidableEq R]
    (preB : D → Bool) (orig mutFn : D → R) (bank : List D) (w : D)
    (h : concreteDistinguish preB orig mutFn bank = some w) :
    preB w = true ∧ orig w ≠ mutFn w := by
  induction bank with
  | nil => simp [concreteDistinguish] at h
  | cons x xs ih =>
    unfold concreteDistinguish at h
    split at h
    · rename_i hcond
      injection h with hxw
      subst hxw
      simp at hcond
      exact hcond
    · exact ih h

/-- Theorem 5 (Zero False Non-Equivalence Classifications):
    Whenever Stage-2 concrete probing returns `some w`, `orig` and `mutFn` are mathematically
    guaranteed NON-EQUIVALENT under `Pre x := (preB x = true)`. -/
theorem thm_stage2_zero_false_non_equiv {D R : Type} [DecidableEq R]
    (preB : D → Bool) (orig mutFn : D → R) (bank : List D) (w : D)
    (h : concreteDistinguish preB orig mutFn bank = some w) :
    ¬ SemEquiv (fun x => preB x = true) orig mutFn := by
  have hv := thm_stage2_witness_valid preB orig mutFn bank w h
  exact thm_concrete_witness_refutes_sem_equiv (fun x => preB x = true) orig mutFn ⟨w, hv⟩

/-- Theorem 6 (Equivalent Mutants Never Falsely Flagged by Stage 2):
    If `orig` and `mutFn` are semantically equivalent on `Pre`, Stage-2 concrete probing
    MUST return `none` on EVERY probe bank. -/
theorem thm_stage2_equiv_always_none {D R : Type} [DecidableEq R]
    (preB : D → Bool) (orig mutFn : D → R) (bank : List D)
    (heq : SemEquiv (fun x => preB x = true) orig mutFn) :
    concreteDistinguish preB orig mutFn bank = none := by
  cases h : concreteDistinguish preB orig mutFn bank with
  | none => rfl
  | some w =>
    exact absurd heq (thm_stage2_zero_false_non_equiv preB orig mutFn bank w h)

/-- Theorem 7 (Zero False Kills in Concrete Contract Falsification):
    If `concreteFalsify` returns `some w`, `mutFn` mathematically violates `SatisfiesSpec`. -/
theorem thm_stage2_falsify_sound {D R : Type}
    (preB : D → Bool) (postB : D → R → Bool) (mutFn : D → R) (bank : List D) (w : D)
    (h : concreteFalsify preB postB mutFn bank = some w) :
    ¬ SatisfiesSpec (fun x => preB x = true) (fun x r => postB x r = true) mutFn := by
  induction bank with
  | nil => simp [concreteFalsify] at h
  | cons x xs ih =>
    unfold concreteFalsify at h
    split at h
    · rename_i hcond
      injection h with hxw
      subst hxw
      simp at hcond
      intro hsat
      have hp := hsat x hcond.1
      dsimp only at hp
      rw [hcond.2] at hp
      cases hp
    · exact ih h

/-- Theorem 8 (Completeness of Stage 2 on Bank Membership):
    If ANY element `x ∈ bank` distinguishes `orig` and `mutFn` under `Pre`, then
    `concreteDistinguish` is guaranteed to return `some w`. -/
theorem thm_stage2_complete_on_bank {D R : Type} [DecidableEq R]
    (preB : D → Bool) (orig mutFn : D → R) (bank : List D) (x : D)
    (hmem : x ∈ bank) (hpre : preB x = true) (hne : orig x ≠ mutFn x) :
    ∃ w, concreteDistinguish preB orig mutFn bank = some w := by
  induction bank with
  | nil => cases hmem
  | cons y ys ih =>
    unfold concreteDistinguish
    by_cases hcond : (preB y && (orig y != mutFn y)) = true
    · exact ⟨y, by simp [hcond]⟩
    · simp [hcond]
      rcases List.mem_cons.mp hmem with hxy | hys
      · subst hxy
        have htrue : (preB x && (orig x != mutFn x)) = true := by
          simp [hpre, hne]
        exact absurd htrue hcond
      · exact ih hys

/-- Theorem 9 (Probe Bank Monotonicity):
    Extending a probe bank (`bank1 ⊆ bank2`) strictly preserves witness detection. -/
theorem thm_stage2_bank_monotone {D R : Type} [DecidableEq R]
    (preB : D → Bool) (orig mutFn : D → R) (bank1 bank2 : List D)
    (hsub : ∀ x, x ∈ bank1 → x ∈ bank2) (w : D)
    (h1 : concreteDistinguish preB orig mutFn bank1 = some w) :
    ∃ w2, concreteDistinguish preB orig mutFn bank2 = some w2 := by
  have hmem := thm_stage2_witness_mem_bank preB orig mutFn bank1 w h1
  have hv := thm_stage2_witness_valid preB orig mutFn bank1 w h1
  exact thm_stage2_complete_on_bank preB orig mutFn bank2 w (hsub w hmem) hv.1 hv.2

/-- Theorem 10 (Concatenation Short-Circuit Soundness):
    If the prefix bank finds witness `w`, appending additional probes returns `some w`. -/
theorem thm_stage2_append_left_shortcircuit {D R : Type} [DecidableEq R]
    (preB : D → Bool) (orig mutFn : D → R) (b1 b2 : List D) (w : D)
    (h1 : concreteDistinguish preB orig mutFn b1 = some w) :
    concreteDistinguish preB orig mutFn (b1 ++ b2) = some w := by
  induction b1 with
  | nil => simp [concreteDistinguish] at h1
  | cons x xs ih =>
    unfold concreteDistinguish at h1 ⊢
    split at h1
    · rename_i hcond
      simp [hcond]
      injection h1
    · rename_i hcond
      simp [hcond]
      exact ih h1

/-- Theorem 11: Default scalar & vector boundary banks contain critical edge inputs. -/
theorem thm_default_banks_cover_boundaries :
    (0 ∈ defaultScalarBank ∧ 1 ∈ defaultScalarBank ∧ (-1) ∈ defaultScalarBank ∧
      2 ∈ defaultScalarBank ∧ (-2) ∈ defaultScalarBank) ∧
    ([3, 1, 2] ∈ defaultVectorBank ∧ [2, 1] ∈ defaultVectorBank ∧
      [1, 1, 2] ∈ defaultVectorBank ∧ [] ∈ defaultVectorBank ∧ [5] ∈ defaultVectorBank) := by
  simp [defaultScalarBank, defaultVectorBank]

-- ============================================================================
-- 2. Weak-Spec Detection Completeness on Sorting (`ElementOverwrite` & `StmtDelete`)
-- ============================================================================

/-- Executable non-decreasing order check on `List Int`. -/
def isSorted : List Int → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a ≤ b) && isSorted (b :: rest)

/-- Length preservation predicate. -/
def lenPreserved (xs ys : List Int) : Prop :=
  ys.length = xs.length

/-- Multiplicity of integer `v` inside a list `xs`. -/
def countElem (v : Int) : List Int → Nat
  | [] => 0
  | x :: xs => (if x = v then 1 else 0) + countElem v xs

/-- Exact multiset / permutation equivalence: every integer occurs with identical multiplicity. -/
def multisetEq (xs ys : List Int) : Prop :=
  ∀ v, countElem v xs = countElem v ys

/-- Weak sorting specification: sorted + length preserved, OMITTING permutation / multiset! -/
def weakSortSpec (xs ys : List Int) : Prop :=
  isSorted ys = true ∧ lenPreserved xs ys

/-- Strong sorting specification: sorted + length preserved + exact multiset preservation. -/
def strongSortSpec (xs ys : List Int) : Prop :=
  isSorted ys = true ∧ lenPreserved xs ys ∧ multisetEq xs ys

/-- `ElementOverwrite` all-zeros mutant: overwrites every element slot with `0`. -/
def elementOverwriteZero (xs : List Int) : List Int :=
  List.replicate xs.length 0

/-- Single-index `ElementOverwrite` mutant: overwrites `a[i] = 0`. -/
def singleElemOverwriteZero (i : Nat) (xs : List Int) : List Int :=
  xs.set i 0

/-- `StmtDelete` swap-deletion mutant: drops the swap body, leaving `xs` unchanged. -/
def stmtDeleteNoop (xs : List Int) : List Int :=
  xs

/-- Reference insertion sort over `List Int`. -/
def insertInt (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertInt x ys

def refSort : List Int → List Int
  | [] => []
  | x :: xs => insertInt x (refSort xs)

/-- Theorem 12: Any `replicate n 0` list is trivially sorted for all `n : Nat`. -/
theorem thm_replicate_zero_is_sorted (n : Nat) :
    isSorted (List.replicate n 0) = true := by
  induction n with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ m =>
      simp only [List.replicate, isSorted] at ih ⊢
      simpa using ih

/-- Theorem 13: `elementOverwriteZero` preserves list length for every input `xs`. -/
theorem thm_element_overwrite_preserves_len (xs : List Int) :
    lenPreserved xs (elementOverwriteZero xs) := by
  simp [lenPreserved, elementOverwriteZero]

/-- Theorem 14 (All-Zeros Mutant Survives Weak Sort Spec Universally):
    For EVERY input list `xs`, `elementOverwriteZero xs` satisfies `isSorted ∧ lenPreserved`! -/
theorem thm_element_overwrite_satisfies_weak_sort_spec (xs : List Int) :
    weakSortSpec xs (elementOverwriteZero xs) := by
  exact ⟨thm_replicate_zero_is_sorted xs.length, thm_element_overwrite_preserves_len xs⟩

/-- Theorem 15 (Concrete `[3, 1, 2] ↦ [0, 0, 0]` Weak-Spec Survival):
    On `[3, 1, 2]`, `ElementOverwrite` produces `[0, 0, 0]`, which satisfies `weakSortSpec`. -/
theorem thm_element_overwrite_312_satisfies_weak :
    elementOverwriteZero [3, 1, 2] = [0, 0, 0] ∧
    weakSortSpec [3, 1, 2] [0, 0, 0] := by
  refine ⟨rfl, ?_, rfl⟩
  decide

/-- Theorem 16 (Concrete `[3, 1, 2]` Reference Sort Correctness):
    `refSort [3, 1, 2] = [1, 2, 3]` satisfies `strongSortSpec [3, 1, 2] [1, 2, 3]`. -/
theorem thm_ref_sort_312_strong :
    refSort [3, 1, 2] = [1, 2, 3] ∧
    isSorted (refSort [3, 1, 2]) = true ∧
    lenPreserved [3, 1, 2] (refSort [3, 1, 2]) ∧
    multisetEq [3, 1, 2] (refSort [3, 1, 2]) := by
  refine ⟨rfl, by decide, rfl, ?_⟩
  intro v
  simp [refSort, insertInt, countElem]
  omega

/-- Theorem 17 (Stage-2 Distinguishes `ElementOverwrite` on `[3, 1, 2]`):
    `defaultVectorBank` immediately distinguishes `refSort` from `elementOverwriteZero`
    with witness `[3, 1, 2]` (`[1, 2, 3] ≠ [0, 0, 0]`), formally refuting equivalence! -/
theorem thm_stage2_distinguishes_elem_overwrite_on_312 :
    concreteDistinguish (fun _ => true) refSort elementOverwriteZero defaultVectorBank =
      some [3, 1, 2] ∧
    ¬ SemEquiv (fun _ => True) refSort elementOverwriteZero := by
  refine ⟨by decide, ?_⟩
  exact thm_concrete_witness_refutes_sem_equiv (fun _ => True) refSort elementOverwriteZero
    ⟨[3, 1, 2], trivial, by decide⟩

/-- Theorem 18 (Concrete `[3, 1, 2] ↦ [0, 0, 0]` Fails `multisetEq` -> Killed by Strong Spec):
    Multiplicity of `3` is `1` in `[3, 1, 2]` vs `0` in `[0, 0, 0]`, so `strongSortSpec` kills it! -/
theorem thm_element_overwrite_312_fails_multiset_eq :
    ¬ multisetEq [3, 1, 2] [0, 0, 0] ∧
    ¬ strongSortSpec [3, 1, 2] (elementOverwriteZero [3, 1, 2]) := by
  have hne : ¬ multisetEq [3, 1, 2] [0, 0, 0] := by
    intro hm
    have h3 := hm 3
    simp [countElem] at h3
  exact ⟨hne, fun hs => hne hs.2.2⟩

/-- Helper lemma: `countElem v (List.replicate n 0) = 0` for any `v ≠ 0`. -/
theorem thm_count_replicate_zero_nonzero (n : Nat) (v : Int) (hv : v ≠ 0) :
    countElem v (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [List.replicate, countElem, Ne.symm hv, ih]

/-- Helper lemma: if `v ∈ xs`, then `countElem v xs ≥ 1`. -/
theorem thm_count_pos_of_mem (v : Int) (xs : List Int) (hmem : v ∈ xs) :
    countElem v xs ≥ 1 := by
  induction xs with
  | nil => cases hmem
  | cons x rest ih =>
    simp only [countElem]
    rcases List.mem_cons.mp hmem with hvx | hrest
    · subst hvx
      simp
    · have hr := ih hrest
      omega

/-- Theorem 19 (Universal Kill of `ElementOverwrite` by Strong Sort Spec):
    For EVERY list `xs` containing at least one non-zero element, `elementOverwriteZero xs`
    FAILS `strongSortSpec xs` (killed by `multisetEq`)! -/
theorem thm_element_overwrite_fails_strong_sort_spec_general (xs : List Int)
    (h : ∃ v ∈ xs, v ≠ 0) :
    ¬ strongSortSpec xs (elementOverwriteZero xs) := by
  rcases h with ⟨v, hmem, hne0⟩
  intro hstrong
  have hcnt := hstrong.2.2 v
  have hpos := thm_count_pos_of_mem v xs hmem
  have hzero := thm_count_replicate_zero_nonzero xs.length v hne0
  simp only [elementOverwriteZero] at hcnt
  omega

/-- Theorem 20 (Single-Index `ElementOverwrite` `a[0] = 0` on `[2, 1]`):
    Overwriting `a[0] = 0` on sorted `[1, 2]` gives `[0, 2]`, which STILL satisfies
    `weakSortSpec [2, 1] [0, 2]` yet FAILS `strongSortSpec [2, 1] [0, 2]`! -/
theorem thm_single_elem_overwrite_catches_weak_spec :
    singleElemOverwriteZero 0 (refSort [2, 1]) = [0, 2] ∧
    weakSortSpec [2, 1] (singleElemOverwriteZero 0 (refSort [2, 1])) ∧
    ¬ strongSortSpec [2, 1] (singleElemOverwriteZero 0 (refSort [2, 1])) := by
  refine ⟨rfl, ⟨by decide, rfl⟩, ?_⟩
  intro hs
  have h1 := hs.2.2 1
  simp [singleElemOverwriteZero, refSort, insertInt, countElem] at h1

/-- Theorem 21 (`StmtDelete` Swap Deletion Catches Length-Only Sort Spec):
    Deleting the swap statement leaves `[2, 1]` unchanged: satisfies `lenPreserved`,
    distinguished from `refSort [2, 1] = [1, 2]` by Stage-2 bank, and killed once
    `isSorted` is added to the spec! -/
theorem thm_stmt_delete_catches_len_only_and_killed_by_sorted :
    lenPreserved [2, 1] (stmtDeleteNoop [2, 1]) ∧
    isSorted (stmtDeleteNoop [2, 1]) = false ∧
    refSort [2, 1] ≠ stmtDeleteNoop [2, 1] ∧
    ¬ weakSortSpec [2, 1] (stmtDeleteNoop [2, 1]) := by
  refine ⟨rfl, by decide, by decide, ?_⟩
  intro hw
  have hs := hw.1
  simp [stmtDeleteNoop, isSorted] at hs

-- ============================================================================
-- 3. Monotonic Funnel Conservation & Fail-Closed `SpecStrength`
-- ============================================================================

/-- Canonical 7 mutation operators (original 5 + `StmtDelete` + `ElementOverwrite`). -/
inductive MutationOp where
  | boundaryFlip
  | arithOpFlip
  | constPerturb
  | condNegate
  | returnPerturb
  | stmtDelete
  | elementOverwrite
  deriving DecidableEq, Repr

/-- Per-mutant verdict after 4-stage funnel execution. -/
inductive MutantOutcome where
  | killed
  | equivalent
  | survivedNonEquiv
  | unknownFailClosed
  deriving DecidableEq, Repr

/-- Structured specification strength reported alongside `--proof-coverage` / `--spec-mutate`. -/
inductive SpecStrength where
  | strong
  | partialSpec
  | weakSpec
  deriving DecidableEq, Repr

/-- Fail-closed `SpecStrength` classifier:
    - Any `survivedNonEquiv` -> `weakSpec`
    - Else empty OR any `unknownFailClosed` -> `partialSpec` (fail-closed!)
    - Else (non-empty, every mutant `killed` or `equivalent`) -> `strong` -/
def classifySpecStrength (outcomes : List MutantOutcome) : SpecStrength :=
  if outcomes.any (· == MutantOutcome.survivedNonEquiv) then
    SpecStrength.weakSpec
  else if outcomes.isEmpty || outcomes.any (· == MutantOutcome.unknownFailClosed) then
    SpecStrength.partialSpec
  else
    SpecStrength.strong

/-- Fail-closed `--require-strong-specs` policy gate over a module's audited functions. -/
def requireStrongSpecsGate (strengths : List SpecStrength) : Bool :=
  !strengths.isEmpty && strengths.all (· == SpecStrength.strong)

/-- Theorem 22: `Strong` verdict requires at least one evaluated mutant. -/
theorem thm_strong_requires_nonempty (outcomes : List MutantOutcome)
    (hs : classifySpecStrength outcomes = SpecStrength.strong) :
    outcomes ≠ [] := by
  intro hemp
  subst hemp
  simp [classifySpecStrength] at hs

/-- Theorem 23: `Strong` verdict guarantees ZERO unkilled non-equivalent mutants. -/
theorem thm_strong_zero_survived_non_equiv (outcomes : List MutantOutcome)
    (hs : classifySpecStrength outcomes = SpecStrength.strong) :
    ∀ m ∈ outcomes, m ≠ MutantOutcome.survivedNonEquiv := by
  unfold classifySpecStrength at hs
  split at hs
  · cases hs
  · rename_i hnoWeak
    intro m hm hEq
    subst hEq
    have hany : outcomes.any (· == MutantOutcome.survivedNonEquiv) = true := by
      exact List.any_eq_true.mpr ⟨MutantOutcome.survivedNonEquiv, hm, by decide⟩
    exact hnoWeak hany

/-- Theorem 24 (Fail-Closed No Silent Skipping on Timeout/Error):
    `Strong` verdict guarantees ZERO `unknownFailClosed` mutants. -/
theorem thm_strong_zero_unknown_fail_closed (outcomes : List MutantOutcome)
    (hs : classifySpecStrength outcomes = SpecStrength.strong) :
    ∀ m ∈ outcomes, m ≠ MutantOutcome.unknownFailClosed := by
  unfold classifySpecStrength at hs
  split at hs
  · cases hs
  · split at hs
    · cases hs
    · rename_i _ hnoUnk
      intro m hm hEq
      subst hEq
      have hany : (outcomes.isEmpty || outcomes.any (· == MutantOutcome.unknownFailClosed)) = true := by
        apply Bool.or_eq_true_iff.mpr
        right
        exact List.any_eq_true.mpr ⟨MutantOutcome.unknownFailClosed, hm, by decide⟩
      exact hnoUnk hany

/-- Theorem 25 (Complete Characterization of `Strong`):
    `classifySpecStrength outcomes = .strong` implies EVERY mutant is `killed` or `equivalent`. -/
theorem thm_strong_every_mutant_killed_or_equiv (outcomes : List MutantOutcome)
    (hs : classifySpecStrength outcomes = SpecStrength.strong) :
    ∀ m ∈ outcomes, m = MutantOutcome.killed ∨ m = MutantOutcome.equivalent := by
  intro m hm
  have h1 := thm_strong_zero_survived_non_equiv outcomes hs m hm
  have h2 := thm_strong_zero_unknown_fail_closed outcomes hs m hm
  cases m with
  | killed => exact Or.inl rfl
  | equivalent => exact Or.inr rfl
  | survivedNonEquiv => exact absurd rfl h1
  | unknownFailClosed => exact absurd rfl h2

/-- Theorem 26 (Any Weak Survivor Forces `WeakSpec`):
    Even if many mutants are killed, a single surviving `ElementOverwrite` / `StmtDelete`
    mutant forces `classifySpecStrength outcomes = .weakSpec`! -/
theorem thm_any_weak_survivor_forces_weak_spec (outcomes : List MutantOutcome)
    (hmem : MutantOutcome.survivedNonEquiv ∈ outcomes) :
    classifySpecStrength outcomes = SpecStrength.weakSpec := by
  unfold classifySpecStrength
  have hany : outcomes.any (· == MutantOutcome.survivedNonEquiv) = true :=
    List.any_eq_true.mpr ⟨MutantOutcome.survivedNonEquiv, hmem, by decide⟩
  simp [hany]

/-- Theorem 27 (Fail-Closed Unknown Prevents `Strong`):
    Any timeout/error (`unknownFailClosed`) strictly prevents a `Strong` verdict. -/
theorem thm_any_unknown_prevents_strong (outcomes : List MutantOutcome)
    (hmem : MutantOutcome.unknownFailClosed ∈ outcomes) :
    classifySpecStrength outcomes ≠ SpecStrength.strong := by
  intro hs
  exact thm_strong_zero_unknown_fail_closed outcomes hs MutantOutcome.unknownFailClosed hmem rfl

/-- Theorem 28 (Unknown Without Weak Survivor Yields `Partial`):
    When no non-equivalent mutant survived, an `unknownFailClosed` outcome yields `partialSpec`. -/
theorem thm_unknown_without_weak_yields_partial (outcomes : List MutantOutcome)
    (hnoweak : MutantOutcome.survivedNonEquiv ∉ outcomes)
    (hunk : MutantOutcome.unknownFailClosed ∈ outcomes) :
    classifySpecStrength outcomes = SpecStrength.partialSpec := by
  unfold classifySpecStrength
  have hnw : outcomes.any (· == MutantOutcome.survivedNonEquiv) = false := by
    cases h : outcomes.any (· == MutantOutcome.survivedNonEquiv) with
    | false => rfl
    | true =>
      rcases List.any_eq_true.mp h with ⟨m, hm, heq⟩
      have hme : m = MutantOutcome.survivedNonEquiv := by simpa using heq
      subst hme
      exact absurd hm hnoweak
  have hu : outcomes.any (· == MutantOutcome.unknownFailClosed) = true :=
    List.any_eq_true.mpr ⟨MutantOutcome.unknownFailClosed, hunk, by decide⟩
  simp [hnw, hu]

/-- Theorem 29: Empty outcome list fails closed to `partialSpec` (never `strong`). -/
theorem thm_empty_outcomes_partial :
    classifySpecStrength [] = SpecStrength.partialSpec := rfl

/-- Theorem 30 (Monotonicity Under Adding Stronger Operators):
    Adding `ElementOverwrite` or `StmtDelete` mutants (`extra`) to an already-audited
    outcome list can NEVER turn `weakSpec` into `strong` or `partialSpec`! -/
theorem thm_funnel_monotone_weak_sticky (base extra : List MutantOutcome)
    (hw : classifySpecStrength base = SpecStrength.weakSpec) :
    classifySpecStrength (base ++ extra) = SpecStrength.weakSpec := by
  unfold classifySpecStrength at hw
  split at hw
  · rename_i hany
    rcases List.any_eq_true.mp hany with ⟨m, hm, heq⟩
    have hme : m = MutantOutcome.survivedNonEquiv := by simpa using heq
    subst hme
    exact thm_any_weak_survivor_forces_weak_spec (base ++ extra) (List.mem_append_left extra hm)
  · split at hw <;> cases hw

/-- Theorem 31 (Adding Surviving `ElementOverwrite` Degrades `Strong` to `WeakSpec`):
    A permutation-free sort spec whose old 5 operators all passed is caught as `WeakSpec`
    as soon as `ElementOverwrite` survives! -/
theorem thm_adding_surviving_elem_overwrite_catches_weak_sort
    (base : List MutantOutcome) :
    classifySpecStrength (base ++ [MutantOutcome.survivedNonEquiv]) = SpecStrength.weakSpec := by
  apply thm_any_weak_survivor_forces_weak_spec
  exact List.mem_append_right base List.mem_cons_self

/-- Theorem 32 (Adding Timed-Out/Unknown Mutant Degrades `Strong` to Non-Strong):
    Appending an `unknownFailClosed` outcome prevents `Strong`. -/
theorem thm_adding_unknown_degrades_strong (base : List MutantOutcome) :
    classifySpecStrength (base ++ [MutantOutcome.unknownFailClosed]) ≠ SpecStrength.strong := by
  apply thm_any_unknown_prevents_strong
  exact List.mem_append_right base List.mem_cons_self

/-- Theorem 33 (`--require-strong-specs` Fail-Closed Gate Characterization):
    `requireStrongSpecsGate` passes iff the list is non-empty and EVERY function is `Strong`
    (strictly rejecting `weakSpec`, `partialSpec`, and empty lists). -/
theorem thm_require_strong_gate_iff (strengths : List SpecStrength) :
    requireStrongSpecsGate strengths = true ↔
      (strengths ≠ [] ∧ ∀ s ∈ strengths, s = SpecStrength.strong) := by
  unfold requireStrongSpecsGate
  constructor
  · intro h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true, beq_iff_eq] at h
    exact h
  · intro ⟨hne, hall⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true, beq_iff_eq]
    exact ⟨hne, hall⟩

/-- Theorem 34 (Concrete End-to-End Sorting Verdict Separation):
    Weak sort (`[killed, killed, survivedNonEquiv]`) classifies as `weakSpec` and fails
    `--require-strong-specs`, while strong sort (`[killed, killed, equivalent, killed]`)
    classifies as `strong` and passes `--require-strong-specs`. -/
theorem thm_weak_vs_strong_sort_verdict_separation :
    classifySpecStrength [.killed, .killed, .survivedNonEquiv] = .weakSpec ∧
    requireStrongSpecsGate [classifySpecStrength [.killed, .killed, .survivedNonEquiv]] = false ∧
    classifySpecStrength [.killed, .killed, .equivalent, .killed] = .strong ∧
    requireStrongSpecsGate [classifySpecStrength [.killed, .killed, .equivalent, .killed]] = true := by
  decide

-- ============================================================================
-- 4. Stage-4 Content-Addressed Memo Cache Soundness & Anti-Poisoning
-- ============================================================================

/-- Exact 4-component Stage-4 content-addressed cache key:
    `SHA-256(fn_body_hash || contract_hash || callee_summary_hash || mutator_version)`. -/
structure FunnelCacheKey where
  fnBodyHash        : Nat
  contractHash      : Nat
  calleeSummaryHash : Nat
  mutatorVersion    : Nat
  deriving DecidableEq, Repr

/-- Sealed memo-cache entry storing key digest, cached verdict, and tamper seal. -/
structure FunnelCacheEntry where
  keyDigest : Nat
  strength  : SpecStrength
  entrySeal : Nat
  deriving DecidableEq, Repr

/-- Collision-resistant SHA-256 oracle model for key hashing and entry sealing. -/
structure FunnelHashOracle where
  hashKey  : Nat → Nat → Nat → Nat → Nat
  hashSeal : Nat → SpecStrength → Nat
  keyInj :
    ∀ b1 c1 s1 v1 b2 c2 s2 v2,
      hashKey b1 c1 s1 v1 = hashKey b2 c2 s2 v2 →
      b1 = b2 ∧ c1 = c2 ∧ s1 = s2 ∧ v1 = v2
  sealInj :
    ∀ k1 r1 k2 r2,
      hashSeal k1 r1 = hashSeal k2 r2 →
      k1 = k2 ∧ r1 = r2

def computeKeyDigest (H : FunnelHashOracle) (k : FunnelCacheKey) : Nat :=
  H.hashKey k.fnBodyHash k.contractHash k.calleeSummaryHash k.mutatorVersion

def storeCacheEntry (H : FunnelHashOracle) (k : FunnelCacheKey)
    (strength : SpecStrength) : FunnelCacheEntry :=
  let kd := computeKeyDigest H k
  { keyDigest := kd, strength := strength, entrySeal := H.hashSeal kd strength }

/-- Fail-closed Stage-4 cache lookup verifying BOTH key digest AND entry tamper seal. -/
def lookupCacheEntry (H : FunnelHashOracle) (expected : FunnelCacheKey)
    (entry : FunnelCacheEntry) : Option SpecStrength :=
  let kd := computeKeyDigest H expected
  if entry.keyDigest == kd && entry.entrySeal == H.hashSeal kd entry.strength then
    some entry.strength
  else
    none

/-- Theorem 35 (Exact Cache Hit Round-Trip — `0` Re-Evaluations):
    Looking up a freshly stored entry under its exact key returns the exact cached verdict. -/
theorem thm_cache_hit_exact_key (H : FunnelHashOracle) (k : FunnelCacheKey) (s : SpecStrength) :
    lookupCacheEntry H k (storeCacheEntry H k s) = some s := by
  simp [lookupCacheEntry, storeCacheEntry]

/-- Theorem 36 (Key Digest Injectivity Across All 4 Components):
    Distinct `FunnelCacheKey`s ALWAYS produce distinct digests under `H`. -/
theorem thm_cache_key_digest_injective (H : FunnelHashOracle)
    (k1 k2 : FunnelCacheKey) (hne : k1 ≠ k2) :
    computeKeyDigest H k1 ≠ computeKeyDigest H k2 := by
  intro heq
  have ⟨hb, hc, hs, hv⟩ := H.keyInj _ _ _ _ _ _ _ _ heq
  apply hne
  cases k1; cases k2
  simp_all

/-- Theorem 37 (Body Mutation Strictly Invalidates Cache):
    Changing `fnBodyHash` invalidates any cached verdict fail-closed (`none`). -/
theorem thm_cache_invalidated_on_body_change (H : FunnelHashOracle)
    (kOld kNew : FunnelCacheKey) (s : SpecStrength)
    (hdiff : kOld.fnBodyHash ≠ kNew.fnBodyHash) :
    lookupCacheEntry H kNew (storeCacheEntry H kOld s) = none := by
  have hne : kOld ≠ kNew := fun heq => hdiff (congrArg FunnelCacheKey.fnBodyHash heq)
  have hkd : computeKeyDigest H kOld ≠ computeKeyDigest H kNew :=
    thm_cache_key_digest_injective H kOld kNew hne
  simp [lookupCacheEntry, storeCacheEntry, hkd]

/-- Theorem 38 (Contract Mutation Strictly Invalidates Cache):
    Changing `contractHash` (e.g. weakening `ensures`) invalidates any cached verdict! -/
theorem thm_cache_invalidated_on_contract_change (H : FunnelHashOracle)
    (kOld kNew : FunnelCacheKey) (s : SpecStrength)
    (hdiff : kOld.contractHash ≠ kNew.contractHash) :
    lookupCacheEntry H kNew (storeCacheEntry H kOld s) = none := by
  have hne : kOld ≠ kNew := fun heq => hdiff (congrArg FunnelCacheKey.contractHash heq)
  have hkd : computeKeyDigest H kOld ≠ computeKeyDigest H kNew :=
    thm_cache_key_digest_injective H kOld kNew hne
  simp [lookupCacheEntry, storeCacheEntry, hkd]

/-- Theorem 39 (Callee Summary Mutation Strictly Invalidates Cache):
    Changing `calleeSummaryHash` invalidates any cached caller verdict! -/
theorem thm_cache_invalidated_on_callee_summary_change (H : FunnelHashOracle)
    (kOld kNew : FunnelCacheKey) (s : SpecStrength)
    (hdiff : kOld.calleeSummaryHash ≠ kNew.calleeSummaryHash) :
    lookupCacheEntry H kNew (storeCacheEntry H kOld s) = none := by
  have hne : kOld ≠ kNew := fun heq => hdiff (congrArg FunnelCacheKey.calleeSummaryHash heq)
  have hkd : computeKeyDigest H kOld ≠ computeKeyDigest H kNew :=
    thm_cache_key_digest_injective H kOld kNew hne
  simp [lookupCacheEntry, storeCacheEntry, hkd]

/-- Theorem 40 (Mutator Version Upgrade Strictly Invalidates Cache):
    Upgrading `mutatorVersion` (e.g. adding `StmtDelete` / `ElementOverwrite`) strictly
    invalidates all prior cached verdicts! -/
theorem thm_cache_invalidated_on_mutator_version_change (H : FunnelHashOracle)
    (kOld kNew : FunnelCacheKey) (s : SpecStrength)
    (hdiff : kOld.mutatorVersion ≠ kNew.mutatorVersion) :
    lookupCacheEntry H kNew (storeCacheEntry H kOld s) = none := by
  have hne : kOld ≠ kNew := fun heq => hdiff (congrArg FunnelCacheKey.mutatorVersion heq)
  have hkd : computeKeyDigest H kOld ≠ computeKeyDigest H kNew :=
    thm_cache_key_digest_injective H kOld kNew hne
  simp [lookupCacheEntry, storeCacheEntry, hkd]

/-- Theorem 41 (Tamper-Seal Anti-Forgery):
    Mutating a cached entry's verdict (e.g., forging `weakSpec` -> `strong`) without a valid
    seal is ALWAYS rejected (`none`)! -/
theorem thm_cache_rejects_tampered_verdict (H : FunnelHashOracle)
    (k : FunnelCacheKey) (sReal sForged : SpecStrength) (hne : sReal ≠ sForged) :
    let orig := storeCacheEntry H k sReal
    let forged : FunnelCacheEntry := { orig with strength := sForged }
    lookupCacheEntry H k forged = none := by
  intro orig forged
  have hseal : H.hashSeal (computeKeyDigest H k) sReal ≠
      H.hashSeal (computeKeyDigest H k) sForged := by
    intro heq
    exact hne (H.sealInj _ _ _ _ heq).2
  simp [lookupCacheEntry, forged, orig, storeCacheEntry, hseal]

/-- Defective cache key omitting `contractHash` (for formal negative control). -/
structure BadKeyNoContract where
  fnBodyHash        : Nat
  calleeSummaryHash : Nat
  mutatorVersion    : Nat
  deriving DecidableEq, Repr

def projectBadNoContract (k : FunnelCacheKey) : BadKeyNoContract :=
  { fnBodyHash := k.fnBodyHash, calleeSummaryHash := k.calleeSummaryHash, mutatorVersion := k.mutatorVersion }

/-- Theorem 42 (NEGATIVE CONTROL — Omitting `contract_hash` Causes Stale-Verdict Poisoning):
    Constructively exhibits a strong-spec function and its weakened-contract twin whose
    keys collide if `contract_hash` is omitted, proving stale `Strong` cache poisoning! -/
theorem thm_neg_ctrl_omitting_contract_hash_allows_poisoning :
    ∃ (kStrong kWeak : FunnelCacheKey),
      kStrong.contractHash ≠ kWeak.contractHash ∧
      projectBadNoContract kStrong = projectBadNoContract kWeak := by
  refine ⟨
    { fnBodyHash := 101, contractHash := 200, calleeSummaryHash := 300, mutatorVersion := 2 },
    { fnBodyHash := 101, contractHash := 999, calleeSummaryHash := 300, mutatorVersion := 2 },
    by decide, rfl⟩

/-- Defective cache key omitting `calleeSummaryHash` (for formal negative control). -/
structure BadKeyNoCallee where
  fnBodyHash     : Nat
  contractHash   : Nat
  mutatorVersion : Nat
  deriving DecidableEq, Repr

def projectBadNoCallee (k : FunnelCacheKey) : BadKeyNoCallee :=
  { fnBodyHash := k.fnBodyHash, contractHash := k.contractHash, mutatorVersion := k.mutatorVersion }

/-- Theorem 43 (NEGATIVE CONTROL — Omitting `callee_summary_hash` Allows Stale Poisoning). -/
theorem thm_neg_ctrl_omitting_callee_hash_allows_poisoning :
    ∃ (kOld kNew : FunnelCacheKey),
      kOld.calleeSummaryHash ≠ kNew.calleeSummaryHash ∧
      projectBadNoCallee kOld = projectBadNoCallee kNew := by
  refine ⟨
    { fnBodyHash := 101, contractHash := 200, calleeSummaryHash := 300, mutatorVersion := 2 },
    { fnBodyHash := 101, contractHash := 200, calleeSummaryHash := 777, mutatorVersion := 2 },
    by decide, rfl⟩

/-- Defective cache key omitting `mutatorVersion` (for formal negative control). -/
structure BadKeyNoMutatorVer where
  fnBodyHash        : Nat
  contractHash      : Nat
  calleeSummaryHash : Nat
  deriving DecidableEq, Repr

def projectBadNoMutatorVer (k : FunnelCacheKey) : BadKeyNoMutatorVer :=
  { fnBodyHash := k.fnBodyHash, contractHash := k.contractHash, calleeSummaryHash := k.calleeSummaryHash }

/-- Theorem 44 (NEGATIVE CONTROL — Omitting `mutator_version` Allows Stale Poisoning). -/
theorem thm_neg_ctrl_omitting_mutator_version_allows_poisoning :
    ∃ (kV1 kV2 : FunnelCacheKey),
      kV1.mutatorVersion ≠ kV2.mutatorVersion ∧
      projectBadNoMutatorVer kV1 = projectBadNoMutatorVer kV2 := by
  refine ⟨
    { fnBodyHash := 101, contractHash := 200, calleeSummaryHash := 300, mutatorVersion := 1 },
    { fnBodyHash := 101, contractHash := 200, calleeSummaryHash := 300, mutatorVersion := 2 },
    by decide, rfl⟩

-- ============================================================================
-- 5. Stage-1 Scoping, Stage-3 Batched Equivalence & End-to-End 4-Stage Soundness
-- ============================================================================

/-- Stage-1 scoped environment: maps function IDs to semantic bodies. -/
def FnEnv (Val : Type) := Nat → Val

/-- Mutating target function `targetId` in-memory leaves every unrelated sibling `g ≠ targetId`
    completely untouched (`0` re-parse / `0` re-verify of siblings). -/
def mutateSingleFn {Val : Type} (env : FnEnv Val) (targetId : Nat) (mutBody : Val) : FnEnv Val :=
  fun id => if id = targetId then mutBody else env id

/-- Theorem 45 (Stage-1 Scoped Mutation Non-Interference):
    Mutating `targetId` in memory preserves every unrelated sibling function `sib ≠ targetId`. -/
theorem thm_stage1_scoped_mutation_preserves_siblings {Val : Type}
    (env : FnEnv Val) (targetId sib : Nat) (mutBody : Val) (hne : sib ≠ targetId) :
    mutateSingleFn env targetId mutBody sib = env sib := by
  simp [mutateSingleFn, hne]

/-- Theorem 46 (Stage-1 Scoped Mutation Targets Exact Function):
    Evaluating `targetId` in the mutated environment reads `mutBody`. -/
theorem thm_stage1_scoped_mutation_updates_target {Val : Type}
    (env : FnEnv Val) (targetId : Nat) (mutBody : Val) :
    mutateSingleFn env targetId mutBody targetId = mutBody := by
  simp [mutateSingleFn]

/-- Stage-3 single-invocation batched equivalence filter:
    - If batch solver fails/times out (`none`) or returns mismatched count, EVERY survivor
      maps fail-closed to `unknownFailClosed` (ZERO silent `killed` or `equivalent`!).
    - Otherwise, `true` -> `equivalent`, `false` -> `survivedNonEquiv`. -/
def runStage3BatchEquiv (survivors : List Nat)
    (batchOracle : List Nat → Option (List Bool)) : List MutantOutcome :=
  if survivors.isEmpty then
    []
  else
    match batchOracle survivors with
    | none => List.replicate survivors.length MutantOutcome.unknownFailClosed
    | some flags =>
      if flags.length = survivors.length then
        flags.map (fun isEq => if isEq then MutantOutcome.equivalent else MutantOutcome.survivedNonEquiv)
      else
        List.replicate survivors.length MutantOutcome.unknownFailClosed

/-- Sequential per-mutant equivalence filter invoking `singleOracle` `N` times. -/
def runSequentialEquiv (survivors : List Nat) (singleOracle : Nat → Bool) : List MutantOutcome :=
  survivors.map (fun mid => if singleOracle mid then MutantOutcome.equivalent else MutantOutcome.survivedNonEquiv)

/-- Subprocess invocation count for Stage-3 batch (`0` if empty, `1` if non-empty). -/
def stage3BatchInvocations (survivors : List Nat) : Nat :=
  if survivors.isEmpty then 0 else 1

/-- Theorem 47 (Stage-3 Fail-Closed on Subprocess Error/Timeout):
    When `batchOracle` returns `none`, EVERY survivor becomes `unknownFailClosed` and
    non-empty batches can NEVER yield `SpecStrength.strong`! -/
theorem thm_stage3_batch_error_fail_closed (survivors : List Nat)
    (batchOracle : List Nat → Option (List Bool))
    (hne : survivors ≠ []) (herr : batchOracle survivors = none) :
    runStage3BatchEquiv survivors batchOracle =
      List.replicate survivors.length MutantOutcome.unknownFailClosed ∧
    classifySpecStrength (runStage3BatchEquiv survivors batchOracle) ≠ SpecStrength.strong := by
  have his : survivors.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  have hres : runStage3BatchEquiv survivors batchOracle =
      List.replicate survivors.length MutantOutcome.unknownFailClosed := by
    simp [runStage3BatchEquiv, his, herr]
  refine ⟨hres, ?_⟩
  rw [hres]
  apply thm_any_unknown_prevents_strong
  cases hsurv : survivors with
  | nil => exact absurd hsurv hne
  | cons x xs =>
    exact List.mem_replicate.mpr ⟨Nat.succ_ne_zero xs.length, rfl⟩

/-- Theorem 48 (Stage-3 Fail-Closed on Truncated/Mismatched Batch Response):
    If `batchOracle` returns fewer (or more) verdicts than `survivors.length`, EVERY
    survivor maps fail-closed to `unknownFailClosed`! -/
theorem thm_stage3_batch_truncated_fail_closed (survivors : List Nat) (flags : List Bool)
    (batchOracle : List Nat → Option (List Bool))
    (hne : survivors ≠ []) (hres : batchOracle survivors = some flags)
    (hlen : flags.length ≠ survivors.length) :
    runStage3BatchEquiv survivors batchOracle =
      List.replicate survivors.length MutantOutcome.unknownFailClosed := by
  have his : survivors.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  simp [runStage3BatchEquiv, his, hres, hlen]

/-- Theorem 49 (Stage-3 Batched Equivalence Exact Conservation vs Sequential):
    When `batchOracle` returns `some (survivors.map singleOracle)`, the single-invocation
    batch output is bit-for-bit identical to `N` sequential subprocess invocations! -/
theorem thm_stage3_batch_equals_sequential (survivors : List Nat)
    (singleOracle : Nat → Bool)
    (batchOracle : List Nat → Option (List Bool))
    (hmatch : batchOracle survivors = some (survivors.map singleOracle)) :
    runStage3BatchEquiv survivors batchOracle = runSequentialEquiv survivors singleOracle := by
  cases survivors with
  | nil => simp [runStage3BatchEquiv, runSequentialEquiv]
  | cons x xs =>
    simp [runStage3BatchEquiv, runSequentialEquiv, hmatch, List.map_map, Function.comp_def]

/-- Theorem 50 (Stage-3 Single-Invocation Subprocess Bound):
    For any `N ≥ 1` ambiguous survivors, Stage 3 spawns exactly `1 ≤ N` invocation
    (and `0` invocations when Stage-2 concrete witnesses already resolved every survivor!). -/
theorem thm_stage3_single_invocation_bound (survivors : List Nat) :
    stage3BatchInvocations survivors ≤ survivors.length ∧
    (survivors ≠ [] → stage3BatchInvocations survivors = 1) ∧
    (survivors = [] → stage3BatchInvocations survivors = 0) := by
  cases survivors with
  | nil => simp [stage3BatchInvocations]
  | cons x xs => simp [stage3BatchInvocations]

/-- End-to-end 4-stage funnel result combining Stage-1/2 kills, Stage-2 concrete
    non-equivalence witnesses, and Stage-3 batched equivalence outcomes. -/
def assembleFunnelOutcomes
    (killedCount stage2WeakWitnesses : Nat)
    (stage3Outcomes : List MutantOutcome) : List MutantOutcome :=
  List.replicate killedCount MutantOutcome.killed ++
  List.replicate stage2WeakWitnesses MutantOutcome.survivedNonEquiv ++
  stage3Outcomes

/-- Theorem 51 (End-to-End 4-Stage Funnel Zero-False-Strong Conservation):
    If the assembled 4-stage funnel classifies a function as `SpecStrength.strong`, then:
    (1) Stage-2 found ZERO concrete non-equivalent weak-spec witnesses (`stage2WeakWitnesses = 0`),
    (2) Stage-3 had ZERO non-equivalent survivors AND ZERO fail-closed timeouts/errors, and
    (3) at least one mutant was actively killed or proved equivalent! -/
theorem thm_4stage_funnel_strong_conservation
    (killedCount stage2WeakWitnesses : Nat) (stage3Outcomes : List MutantOutcome)
    (hs : classifySpecStrength
      (assembleFunnelOutcomes killedCount stage2WeakWitnesses stage3Outcomes) =
      SpecStrength.strong) :
    stage2WeakWitnesses = 0 ∧
    (∀ m ∈ stage3Outcomes, m = MutantOutcome.killed ∨ m = MutantOutcome.equivalent) ∧
    (killedCount > 0 ∨ stage3Outcomes ≠ []) := by
  have hnoweak := thm_strong_zero_survived_non_equiv _ hs
  have hall := thm_strong_every_mutant_killed_or_equiv _ hs
  have hne := thm_strong_requires_nonempty _ hs
  have hw0 : stage2WeakWitnesses = 0 := by
    cases stage2WeakWitnesses with
    | zero => rfl
    | succ k =>
      exfalso
      have hmem : MutantOutcome.survivedNonEquiv ∈
          assembleFunnelOutcomes killedCount (k + 1) stage3Outcomes := by
        unfold assembleFunnelOutcomes
        apply List.mem_append_left
        apply List.mem_append_right
        exact List.mem_replicate.mpr ⟨Nat.succ_ne_zero k, rfl⟩
      exact hnoweak MutantOutcome.survivedNonEquiv hmem rfl
  refine ⟨hw0, ?_, ?_⟩
  · intro m hm
    apply hall m
    unfold assembleFunnelOutcomes
    exact List.mem_append_right _ hm
  · cases killedCount with
    | succ k => exact Or.inl (Nat.succ_pos k)
    | zero =>
      right
      intro hs3
      apply hne
      simp [assembleFunnelOutcomes, hw0, hs3]

/-- Theorem 52 (End-to-End Stage-2 Concrete Witness Immediately Forces `WeakSpec`
    with Zero Stage-3 Calls Needed):
    Whenever Stage-2 finds >= 1 concrete non-equivalent witness (e.g., `ElementOverwrite`
    on `[3, 1, 2]`), the funnel verdict is guaranteed `WeakSpec` regardless of `killedCount`
    or `stage3Outcomes`! -/
theorem thm_4stage_funnel_stage2_witness_forces_weak
    (killedCount stage2WeakWitnesses : Nat) (stage3Outcomes : List MutantOutcome)
    (hw : stage2WeakWitnesses ≥ 1) :
    classifySpecStrength
      (assembleFunnelOutcomes killedCount stage2WeakWitnesses stage3Outcomes) =
      SpecStrength.weakSpec := by
  apply thm_any_weak_survivor_forces_weak_spec
  unfold assembleFunnelOutcomes
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_replicate.mpr ⟨Nat.ne_of_gt hw, rfl⟩

end SpecMutateFastFunnelSoundness
