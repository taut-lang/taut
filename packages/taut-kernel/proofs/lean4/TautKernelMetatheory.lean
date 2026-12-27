import TautSpecDefs

open main

/-!
# Taut Pure-Taut Proof Kernel Metatheory (`packages/taut-kernel/proofs/lean4/TautKernelMetatheory.lean`)

Machine-checked Lean 4 (`v4.36.0`, zero Mathlib, `0 sorry`, standard axioms only) soundness
metatheory bridging directly to `TautSpecDefs` (auto-exported verbatim from `packages/taut-kernel/`):

1. **Checked 64-bit Arithmetic Safety** (`thm_i64_add_safe_sound`, `thm_i64_sub_safe_sound`).
2. **Farkas Linear-Arithmetic UNSAT Soundness**:
   - 1-variable concrete bridge to `TautSpecDefs.farkas_1var_2row_valid`,
   - Arbitrary-row 1-variable `List Int` Farkas theorem (`thm_farkas_list_1var_sound`),
   - General arbitrary-row, arbitrary-variable matrix Farkas theorem (`thm_farkas_matrix_sound`).
3. **EUF Congruence Closure Soundness** (`thm_euf_congruence_arity_sound`, `thm_euf_congruence_sound`,
   `thm_euf_diseq_contradiction`).
4. **Exact Bitvector-Bounds & Bit-Mask Soundness**:
   - Bridges to `bv_valid_width`, `bv_interval_within_domain`, `bv_intervals_disjoint`, `bv_shift_range_valid`,
   - Non-overflow proofs for `Add`, `Sub`, `Shl`, `Shr`,
   - `BitVec 64` mask monotonicity & disjoint-mask zeroing (`thm_bv_bitand_disjoint_masks_zero`,
     `thm_bv_bitor_lower_sound`, `thm_bv_bitor_mask_upper_sound`).
5. **De Bruijn Dependent Type Kernel Metatheory**:
   - Universe level preorder (`thm_klevel_leq_refl`, `thm_klevel_leq_trans`, `thm_klevel_succ_strict`),
   - Impredicative `IMax` (`thm_dep_level_imax_zero_right`),
   - Non-subsingleton `Prop` large-elimination rejection (`thm_prop_non_subsingleton_rejects_large_elim`),
   - Capture-avoiding De Bruijn `shift` identity (`shift t c 0 = t`), composition
     (`shift (shift t c d1) c d2 = shift t c (d1 + d2)`), and `subst` variable laws across all 12 term forms!
-/

namespace TautKernelMetatheory

-- =========================================================================
-- 1. Checked 64-bit Signed Arithmetic Pins (`types.taut`)
-- =========================================================================

theorem thm_i64_add_safe_sound (a b : Int)
    (ha : -9223372036854775808 ≤ a ∧ a ≤ 9223372036854775807)
    (hb : -9223372036854775808 ≤ b ∧ b ≤ 9223372036854775807)
    (hsafe : kernel_i64_add_safe a b = true) :
    -9223372036854775808 ≤ a + b ∧ a + b ≤ 9223372036854775807 := by
  unfold kernel_i64_add_safe at hsafe
  split at hsafe
  · have : a ≤ 9223372036854775807 - b := by simpa [decide_eq_true_eq] using hsafe
    omega
  · split at hsafe
    · have : a ≥ -9223372036854775807 - 1 - b := by simpa [decide_eq_true_eq] using hsafe
      omega
    · omega

theorem thm_i64_sub_safe_sound (a b : Int)
    (ha : -9223372036854775808 ≤ a ∧ a ≤ 9223372036854775807)
    (hb : -9223372036854775808 ≤ b ∧ b ≤ 9223372036854775807)
    (hsafe : kernel_i64_sub_safe a b = true) :
    -9223372036854775808 ≤ a - b ∧ a - b ≤ 9223372036854775807 := by
  unfold kernel_i64_sub_safe at hsafe
  split at hsafe
  · have : a ≤ 9223372036854775807 + b := by simpa [decide_eq_true_eq] using hsafe
    omega
  · split at hsafe
    · have : a ≥ -9223372036854775807 - 1 + b := by simpa [decide_eq_true_eq] using hsafe
      omega
    · omega

-- =========================================================================
-- 2. Farkas Linear-Arithmetic UNSAT Soundness (`farkas.taut`)
-- =========================================================================

theorem thm_farkas_weight_nonneg (w : Int) :
    farkas_weight_nonneg w = true ↔ w ≥ 0 := by
  unfold farkas_weight_nonneg
  simp [decide_eq_true_eq]

theorem thm_farkas_rhs_contradiction (rhs_sum : Int) :
    farkas_rhs_contradiction rhs_sum = true ↔ rhs_sum < 0 := by
  unfold farkas_rhs_contradiction
  simp [decide_eq_true_eq]

theorem thm_farkas_summary_sound (all_nonneg : Bool) (nz : Int) (rhs_sum : Int) :
    farkas_summary_valid all_nonneg nz rhs_sum = true ↔
      (all_nonneg = true ∧ nz = 0 ∧ rhs_sum < 0) := by
  unfold farkas_summary_valid farkas_rhs_contradiction
  simp [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc]

private theorem int_mul_le_mul_of_nonneg_left {w u v : Int} (hw : 0 ≤ w) (huv : u ≤ v) :
    w * u ≤ w * v := by
  have hdiff : 0 ≤ v - u := by omega
  have hprod : 0 ≤ w * (v - u) := Int.mul_nonneg hw hdiff
  have hexp : w * (v - u) = w * v - w * u := Int.mul_sub w v u
  omega

theorem thm_farkas_1var_2row_sound (a1 b1 a2 b2 w1 w2 x : Int)
    (hvalid : farkas_1var_2row_valid a1 b1 a2 b2 w1 w2 = true) :
    ¬(a1 * x ≤ b1 ∧ a2 * x ≤ b2) := by
  unfold farkas_1var_2row_valid at hvalid
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hvalid
  rcases hvalid with ⟨⟨⟨⟨hw1, hw2⟩, _⟩, hcancel⟩, hrhs⟩
  intro ⟨h1, h2⟩
  have hm1 : w1 * (a1 * x) ≤ w1 * b1 := int_mul_le_mul_of_nonneg_left hw1 h1
  have hm2 : w2 * (a2 * x) ≤ w2 * b2 := int_mul_le_mul_of_nonneg_left hw2 h2
  have hassoc1 : w1 * (a1 * x) = (w1 * a1) * x := (Int.mul_assoc w1 a1 x).symm
  have hassoc2 : w2 * (a2 * x) = (w2 * a2) * x := (Int.mul_assoc w2 a2 x).symm
  have hsum : (w1 * a1 + w2 * a2) * x = (w1 * a1) * x + (w2 * a2) * x :=
    Int.add_mul (w1 * a1) (w2 * a2) x
  rw [hcancel, Int.zero_mul] at hsum
  omega

/-- Exact integer inner product `∑ w_i * v_i`. -/
def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | w :: ws, v :: vs => w * v + dotInt ws vs

theorem dotInt_scale_right (w a : List Int) (x : Int) :
    dotInt w (a.map (· * x)) = dotInt w a * x := by
  induction w generalizing a with
  | nil => simp [dotInt]
  | cons w0 ws ih =>
    cases a with
    | nil => simp [dotInt]
    | cons a0 as =>
      simp only [List.map_cons, dotInt]
      rw [ih as, Int.add_mul, Int.mul_assoc]

/-- Pointwise binary relation lifted to equal-length lists (zero-Mathlib). -/
inductive AllPairs {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : AllPairs R [] []
  | cons {a b as bs} : R a b → AllPairs R as bs → AllPairs R (a :: as) (b :: bs)

theorem dotInt_le_of_nonneg_weights (w lhs rhs : List Int)
    (hw : ∀ x ∈ w, 0 ≤ x)
    (hle : AllPairs (· ≤ ·) lhs rhs) :
    dotInt w lhs ≤ dotInt w rhs := by
  induction w generalizing lhs rhs with
  | nil => simp [dotInt]
  | cons w0 ws ih =>
    cases hle with
    | nil => simp [dotInt]
    | cons hhead htail =>
      simp only [dotInt]
      have hw0 : 0 ≤ w0 := hw w0 (List.Mem.head ws)
      have hws : ∀ x ∈ ws, 0 ≤ x := fun x hx => hw x (List.Mem.tail w0 hx)
      have h1 : w0 * _ ≤ w0 * _ := int_mul_le_mul_of_nonneg_left hw0 hhead
      have h2 : dotInt ws _ ≤ dotInt ws _ := ih _ _ hws htail
      omega

/-- Arbitrary-row 1-variable Farkas UNSAT soundness theorem:
    if `w_i ≥ 0`, `∑ w_i * a_i = 0`, and `∑ w_i * b_i < 0`, then no `x : Int`
    satisfies `a_i * x ≤ b_i` for every row `i`. -/
theorem thm_farkas_list_1var_sound (w a b : List Int) (x : Int)
    (hw : ∀ wi ∈ w, 0 ≤ wi)
    (hcancel : dotInt w a = 0)
    (hrhs : dotInt w b < 0) :
    ¬ AllPairs (· ≤ ·) (a.map (· * x)) b := by
  intro hsat
  have hcomb : dotInt w (a.map (· * x)) ≤ dotInt w b :=
    dotInt_le_of_nonneg_weights w (a.map (· * x)) b hw hsat
  rw [dotInt_scale_right, hcancel, Int.zero_mul] at hcomb
  omega

/-- General multi-variable matrix linear combination: `∑_i w_i * (a_i · x)`. -/
def evalRows (rows : List (List Int)) (x : List Int) : List Int :=
  rows.map (fun r => dotInt r x)

/-- Weighted vector sum `∑_i w_i * r_i` computed entrywise. -/
def vecAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: vecAdd xs ys

def vecScale (w : Int) (v : List Int) : List Int :=
  v.map (w * ·)

def weightedRowSum : List Int → List (List Int) → List Int
  | [], _ => []
  | _, [] => []
  | w :: ws, r :: rs => vecAdd (vecScale w r) (weightedRowSum ws rs)

theorem dotInt_vecAdd (u v x : List Int) :
    dotInt (vecAdd u v) x = dotInt u x + dotInt v x := by
  induction u generalizing v x with
  | nil => simp [vecAdd, dotInt]
  | cons u0 us ih =>
    cases v with
    | nil => simp [vecAdd, dotInt]
    | cons v0 vs =>
      cases x with
      | nil => simp [vecAdd, dotInt]
      | cons x0 xs =>
        simp only [vecAdd, dotInt]
        rw [ih vs xs, Int.add_mul]
        omega

theorem dotInt_vecScale (w : Int) (v x : List Int) :
    dotInt (vecScale w v) x = w * dotInt v x := by
  induction v generalizing x with
  | nil => simp [vecScale, dotInt]
  | cons v0 vs ih =>
    cases x with
    | nil => simp [vecScale, dotInt]
    | cons x0 xs =>
      change w * v0 * x0 + dotInt (vecScale w vs) xs = w * (v0 * x0 + dotInt vs xs)
      rw [ih xs, Int.mul_add, Int.mul_assoc]

theorem dotInt_evalRows_eq_weightedRowSum (w : List Int) (rows : List (List Int)) (x : List Int) :
    dotInt w (evalRows rows x) = dotInt (weightedRowSum w rows) x := by
  induction w generalizing rows with
  | nil => simp [weightedRowSum, dotInt]
  | cons w0 ws ih =>
    cases rows with
    | nil => simp [evalRows, weightedRowSum, dotInt]
    | cons r0 rs =>
      change w0 * dotInt r0 x + dotInt ws (evalRows rs x) =
        dotInt (vecAdd (vecScale w0 r0) (weightedRowSum ws rs)) x
      rw [dotInt_vecAdd, dotInt_vecScale, ← ih rs]

theorem dotInt_all_zeros (v x : List Int) (hz : ∀ c ∈ v, c = 0) :
    dotInt v x = 0 := by
  induction v generalizing x with
  | nil => simp [dotInt]
  | cons v0 vs ih =>
    cases x with
    | nil => simp [dotInt]
    | cons x0 xs =>
      simp only [dotInt]
      have hv0 : v0 = 0 := hz v0 (List.Mem.head vs)
      have hvs : ∀ c ∈ vs, c = 0 := fun c hc => hz c (List.Mem.tail v0 hc)
      rw [hv0, Int.zero_mul, ih xs hvs]
      omega

/-- General arbitrary-row, arbitrary-variable Matrix Farkas UNSAT Soundness Theorem:
    if `w_i ≥ 0`, every variable's combined coefficient cancels to `0`, and `∑ w_i * rhs_i < 0`,
    then NO assignment vector `x : List Int` satisfies `row_i · x ≤ rhs_i` for all `i`. -/
theorem thm_farkas_matrix_sound (w : List Int) (rows : List (List Int)) (rhs x : List Int)
    (hw : ∀ wi ∈ w, 0 ≤ wi)
    (hcancel : ∀ c ∈ weightedRowSum w rows, c = 0)
    (hrhs : dotInt w rhs < 0) :
    ¬ AllPairs (· ≤ ·) (evalRows rows x) rhs := by
  intro hsat
  have hcomb : dotInt w (evalRows rows x) ≤ dotInt w rhs :=
    dotInt_le_of_nonneg_weights w (evalRows rows x) rhs hw hsat
  rw [dotInt_evalRows_eq_weightedRowSum, dotInt_all_zeros _ x hcancel] at hcomb
  omega

-- =========================================================================
-- 2b. End-to-End Production Farkas Checker Correspondence
--     (Decoding + VarMap + Premise Binding + Checked i64/i128 + Matrix Reuse)
-- =========================================================================

/-- Closed signed integer range predicate `[lo, hi]` for checked finite arithmetic. -/
def inIntRange (lo hi v : Int) : Bool :=
  decide (lo ≤ v ∧ v ≤ hi)

/-- Overflow-checked finite integer addition: returns `some (a + b)` iff in `[lo, hi]`, else `none`. -/
def checkedAdd (lo hi a b : Int) : Option Int :=
  if inIntRange lo hi (a + b) then some (a + b) else none

/-- Overflow-checked finite integer multiplication: returns `some (a * b)` iff in `[lo, hi]`, else `none`. -/
def checkedMul (lo hi a b : Int) : Option Int :=
  if inIntRange lo hi (a * b) then some (a * b) else none

def I64_MIN : Int := -9223372036854775808
def I64_MAX : Int := 9223372036854775807
def I128_MIN : Int := -170141183460469231731687303715884105728
def I128_MAX : Int := 170141183460469231731687303715884105727

theorem thm_checkedAdd_sound {lo hi a b v : Int}
    (h : checkedAdd lo hi a b = some v) :
    v = a + b ∧ lo ≤ v ∧ v ≤ hi := by
  unfold checkedAdd inIntRange at h
  split at h
  · rename_i hr
    injection h with hv
    subst hv
    have hrange := of_decide_eq_true hr
    exact ⟨rfl, hrange.1, hrange.2⟩
  · cases h

theorem thm_checkedMul_sound {lo hi a b v : Int}
    (h : checkedMul lo hi a b = some v) :
    v = a * b ∧ lo ≤ v ∧ v ≤ hi := by
  unfold checkedMul inIntRange at h
  split at h
  · rename_i hr
    injection h with hv
    subst hv
    have hrange := of_decide_eq_true hr
    exact ⟨rfl, hrange.1, hrange.2⟩
  · cases h

theorem thm_i64_checkedAdd_of_kernel_safe {a b : Int}
    (ha : I64_MIN ≤ a ∧ a ≤ I64_MAX)
    (hb : I64_MIN ≤ b ∧ b ≤ I64_MAX)
    (hsafe : kernel_i64_add_safe a b = true) :
    checkedAdd I64_MIN I64_MAX a b = some (a + b) := by
  have hbounds := thm_i64_add_safe_sound a b ha hb hsafe
  unfold checkedAdd inIntRange I64_MIN I64_MAX
  simp [hbounds]

/-- Sparse named linear term `coeff * varName` (mirrors `FarkasTerm` & Rust `proof_kernel`). -/
structure ProdFarkasTerm where
  varName : String
  coeff   : Int
  deriving DecidableEq

/-- Sparse linear inequality `∑ (t.coeff * env t.varName) ≤ rhs` (mirrors `FarkasRow`). -/
structure ProdFarkasRow where
  terms : List ProdFarkasTerm
  rhs   : Int
  deriving DecidableEq

/-- Production Farkas certificate `(rows, weights)` (mirrors `FarkasCert`). -/
structure ProdFarkasCert where
  rows    : List ProdFarkasRow
  weights : List Int
  deriving DecidableEq

/-- Fail-closed verdict for the production Farkas checker. -/
inductive ProdFarkasVerdict where
  | certified
  | uncertified (reason : String)
  deriving DecidableEq

/-- Exact mathematical evaluation of sparse linear terms under `env : String → Int`. -/
def evalProdTerms (terms : List ProdFarkasTerm) (env : String → Int) : Int :=
  match terms with
  | [] => 0
  | t :: ts => t.coeff * env t.varName + evalProdTerms ts env

/-- Semantic satisfaction of a sparse linear inequality under `env`. -/
def holdsProdRow (row : ProdFarkasRow) (env : String → Int) : Prop :=
  evalProdTerms row.terms env ≤ row.rhs

/-- Premise-to-row binding predicate: `r ∈ premises ∪ {negGoal}`. -/
def rowAllowed (premises : List ProdFarkasRow) (negGoal : Option ProdFarkasRow)
    (r : ProdFarkasRow) : Bool :=
  premises.contains r || (match negGoal with | some ng => decide (r = ng) | none => false)

/-- Row well-formedness: every term carries a non-empty variable name. -/
def rowWellFormed (r : ProdFarkasRow) : Bool :=
  r.terms.all (fun t => !t.varName.isEmpty)

/-- Zero-Mathlib duplicate-free list predicate for the decoded `varMap` column table. -/
inductive NoDupList {α : Type} : List α → Prop where
  | nil : NoDupList []
  | cons {a : α} {as : List α} : a ∉ as → NoDupList as → NoDupList (a :: as)

/-- Insert `v` into `vars` preserving duplicate-freedom (`varMap` construction). -/
def insertVarUnique (vars : List String) (v : String) : List String :=
  if vars.contains v then vars else v :: vars

def collectRowVars (row : ProdFarkasRow) (acc : List String) : List String :=
  row.terms.foldl (fun vs t => insertVarUnique vs t.varName) acc

def collectCertVars (rows : List ProdFarkasRow) : List String :=
  rows.foldl (fun vs r => collectRowVars r vs) []

/-- Exact total coefficient of variable `v` in a sparse term list. -/
def termsVarCoeff (terms : List ProdFarkasTerm) (v : String) : Int :=
  match terms with
  | [] => 0
  | t :: ts => (if t.varName == v then t.coeff else 0) + termsVarCoeff ts v

def rowVarCoeff (row : ProdFarkasRow) (v : String) : Int :=
  termsVarCoeff row.terms v

/-- Dense matrix row projection along `vars` (`varMap` column order). -/
def encodeDenseRow (vars : List String) (row : ProdFarkasRow) : List Int :=
  vars.map (rowVarCoeff row)

/-- Lookup in the sparse association-list accumulator (0 when absent). -/
def accumLookup (acc : List (String × Int)) (v : String) : Int :=
  match acc with
  | [] => 0
  | (k, val) :: rest => if k == v then val else accumLookup rest v

/-- Overflow-checked update of variable `v` by `delta` in the sparse accumulator. -/
def checkedAccumAdd (lo hi : Int) (v : String) (delta : Int)
    (acc : List (String × Int)) : Option (List (String × Int)) :=
  match acc with
  | [] =>
    if inIntRange lo hi delta then some [(v, delta)] else none
  | (k, val) :: rest =>
    if k == v then
      match checkedAdd lo hi val delta with
      | some nextVal => some ((k, nextVal) :: rest)
      | none => none
    else
      match checkedAccumAdd lo hi v delta rest with
      | some rest' => some ((k, val) :: rest')
      | none => none

/-- Overflow-checked accumulation of all terms in one row scaled by `w`. -/
def checkedAccumTerms (lo hi w : Int) (terms : List ProdFarkasTerm)
    (acc : List (String × Int)) : Option (List (String × Int)) :=
  match terms with
  | [] => some acc
  | t :: ts =>
    match checkedMul lo hi w t.coeff with
    | none => none
    | some wc =>
      match checkedAccumAdd lo hi t.varName wc acc with
      | none => none
      | some acc1 => checkedAccumTerms lo hi w ts acc1

/-- Overflow-checked accumulation across all `(row, weight)` pairs (mirrors `FarkasChecker.verify`
    and `taut-prove::proof_kernel::KernelRule::FarkasUnsat`). -/
def checkedAccumRows (lo hi : Int) (rows : List ProdFarkasRow) (weights : List Int)
    (acc : List (String × Int)) (rhsSum : Int) :
    Option (List (String × Int) × Int) :=
  match rows, weights with
  | [], [] => some (acc, rhsSum)
  | r :: rs, w :: ws =>
    if !farkas_weight_nonneg w then
      none
    else
      match checkedMul lo hi w r.rhs with
      | none => none
      | some wr =>
        match checkedAdd lo hi rhsSum wr with
        | none => none
        | some rhs1 =>
          match checkedAccumTerms lo hi w r.terms acc with
          | none => none
          | some acc1 => checkedAccumRows lo hi rs ws acc1 rhs1
  | _, _ => none

/-- Full executable production Farkas certificate checker parameterized by signed integer bounds `[lo, hi]`. -/
def checkProdFarkasCert (lo hi : Int)
    (premises : List ProdFarkasRow) (negGoal : Option ProdFarkasRow)
    (cert : ProdFarkasCert) : ProdFarkasVerdict :=
  if cert.rows.isEmpty then
    .uncertified "empty_rows"
  else if cert.rows.length != cert.weights.length then
    .uncertified "dimension_mismatch"
  else if !cert.rows.all (rowAllowed premises negGoal) then
    .uncertified "unbound_foreign_row"
  else if !cert.rows.all rowWellFormed then
    .uncertified "empty_var_name"
  else
    match checkedAccumRows lo hi cert.rows cert.weights [] 0 with
    | none => .uncertified "negative_weight_or_overflow"
    | some (acc, rhsSum) =>
      if !acc.all (fun p => p.2 == 0) then
        .uncertified "nonzero_residual"
      else if !farkas_rhs_contradiction rhsSum then
        .uncertified "rhs_nonnegative"
      else
        .certified

/-- Checked 64-bit production specialization (matches `packages/taut-kernel/farkas.taut`). -/
def checkProdFarkasCertI64 := checkProdFarkasCert I64_MIN I64_MAX

/-- Checked 128-bit production specialization (matches `crates/taut-prove/src/proof_kernel.rs`). -/
def checkProdFarkasCertI128 := checkProdFarkasCert I128_MIN I128_MAX

private theorem insertVarUnique_nodup {vars : List String} {v : String}
    (hnd : NoDupList vars) : NoDupList (insertVarUnique vars v) := by
  unfold insertVarUnique
  split
  · exact hnd
  · rename_i hnc
    refine NoDupList.cons ?_ hnd
    intro hmem
    exact hnc (List.contains_iff_mem.mpr hmem)

private theorem insertVarUnique_mem_self (vars : List String) (v : String) :
    v ∈ insertVarUnique vars v := by
  unfold insertVarUnique
  split
  · rename_i hc
    exact List.contains_iff_mem.mp hc
  · exact List.Mem.head vars

private theorem insertVarUnique_mem_of_mem {vars : List String} {v u : String}
    (hu : u ∈ vars) : u ∈ insertVarUnique vars v := by
  unfold insertVarUnique
  split
  · exact hu
  · exact List.Mem.tail v hu

private theorem foldl_insertVar_nodup (terms : List ProdFarkasTerm) (acc : List String)
    (hnd : NoDupList acc) :
    NoDupList (terms.foldl (fun vs t => insertVarUnique vs t.varName) acc) := by
  induction terms generalizing acc with
  | nil => exact hnd
  | cons t ts ih =>
    simp only [List.foldl_cons]
    exact ih _ (insertVarUnique_nodup hnd)

private theorem foldl_insertVar_mono (terms : List ProdFarkasTerm) (acc : List String) {u : String}
    (hu : u ∈ acc) :
    u ∈ terms.foldl (fun vs t => insertVarUnique vs t.varName) acc := by
  induction terms generalizing acc with
  | nil => exact hu
  | cons t ts ih =>
    simp only [List.foldl_cons]
    exact ih _ (insertVarUnique_mem_of_mem hu)

private theorem foldl_insertVar_mem (terms : List ProdFarkasTerm) (acc : List String)
    {t : ProdFarkasTerm} (ht : t ∈ terms) :
    t.varName ∈ terms.foldl (fun vs t => insertVarUnique vs t.varName) acc := by
  induction terms generalizing acc with
  | nil => cases ht
  | cons t0 ts ih =>
    simp only [List.foldl_cons]
    cases ht with
    | head => exact foldl_insertVar_mono ts _ (insertVarUnique_mem_self acc t.varName)
    | tail _ hmem => exact ih _ hmem

private theorem foldl_collectRows_nodup (rows : List ProdFarkasRow) (acc : List String)
    (hnd : NoDupList acc) :
    NoDupList (rows.foldl (fun vs r => collectRowVars r vs) acc) := by
  induction rows generalizing acc with
  | nil => exact hnd
  | cons r rs ih =>
    simp only [List.foldl_cons]
    exact ih _ (foldl_insertVar_nodup r.terms acc hnd)

private theorem foldl_collectRows_mono (rows : List ProdFarkasRow) (acc : List String) {u : String}
    (hu : u ∈ acc) :
    u ∈ rows.foldl (fun vs r => collectRowVars r vs) acc := by
  induction rows generalizing acc with
  | nil => exact hu
  | cons r rs ih =>
    simp only [List.foldl_cons]
    exact ih _ (foldl_insertVar_mono r.terms acc hu)

private theorem foldl_collectRows_mem (rows : List ProdFarkasRow) (acc : List String)
    {r : ProdFarkasRow} (hr : r ∈ rows) {t : ProdFarkasTerm} (ht : t ∈ r.terms) :
    t.varName ∈ rows.foldl (fun vs r => collectRowVars r vs) acc := by
  induction rows generalizing acc with
  | nil => cases hr
  | cons r0 rs ih =>
    simp only [List.foldl_cons]
    cases hr with
    | head => exact foldl_collectRows_mono rs _ (foldl_insertVar_mem r.terms acc ht)
    | tail _ hmem => exact ih _ hmem

private theorem dotInt_indicator_not_mem (vars : List String) (name : String) (coeff : Int)
    (env : String → Int) (hnm : name ∉ vars) :
    dotInt (vars.map (fun v => if name == v then coeff else 0)) (vars.map env) = 0 := by
  induction vars with
  | nil => simp [dotInt]
  | cons v0 vs ih =>
    simp only [List.map_cons, dotInt]
    have hne : (name == v0) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      subst heq
      exact hnm (List.Mem.head vs)
    have hnm' : name ∉ vs := fun hm => hnm (List.Mem.tail v0 hm)
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_mul, Int.zero_add]
    exact ih hnm'

private theorem dotInt_indicator_mem (vars : List String) (name : String) (coeff : Int)
    (env : String → Int) (hnd : NoDupList vars) (hmem : name ∈ vars) :
    dotInt (vars.map (fun v => if name == v then coeff else 0)) (vars.map env) = coeff * env name := by
  induction hnd with
  | nil => cases hmem
  | @cons v0 vs hnot _ ih =>
    simp only [List.map_cons, dotInt]
    cases hmem with
    | head =>
      have hrest := dotInt_indicator_not_mem vs name coeff env hnot
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [hrest]
      omega
    | tail _ hmem' =>
      have hne : (name == v0) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        subst heq
        exact hnot hmem'
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_mul, Int.zero_add]
      exact ih hmem'

private theorem vecAdd_nil_right (xs : List Int) : vecAdd xs [] = xs := by
  cases xs <;> rfl

private theorem vecAdd_map_same {α : Type} (xs : List α) (f g : α → Int) :
    vecAdd (xs.map f) (xs.map g) = xs.map (fun x => f x + g x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [vecAdd, ih]

private theorem vecScale_map_same {α : Type} (w : Int) (xs : List α) (f : α → Int) :
    vecScale w (xs.map f) = xs.map (fun x => w * f x) := by
  induction xs with
  | nil => rfl
  | cons x xs _ => simp [vecScale]

private theorem evalProdTerms_eq_dotInt_encode (vars : List String) (terms : List ProdFarkasTerm)
    (env : String → Int) (hnd : NoDupList vars) (hcov : ∀ t ∈ terms, t.varName ∈ vars) :
    evalProdTerms terms env = dotInt (vars.map (termsVarCoeff terms)) (vars.map env) := by
  induction terms with
  | nil =>
    have hz : ∀ c ∈ vars.map (termsVarCoeff []), c = 0 := by
      intro c hc
      rcases List.mem_map.mp hc with ⟨v, _, rfl⟩
      rfl
    simp [evalProdTerms, dotInt_all_zeros _ _ hz]
  | cons t ts ih =>
    have hcov_t : t.varName ∈ vars := hcov t (List.Mem.head ts)
    have hcov_ts : ∀ t' ∈ ts, t'.varName ∈ vars := fun t' ht' => hcov t' (List.Mem.tail t ht')
    have hmap :
        vars.map (termsVarCoeff (t :: ts)) =
          vecAdd (vars.map (fun v => if t.varName == v then t.coeff else 0))
                 (vars.map (termsVarCoeff ts)) := by
      rw [vecAdd_map_same]
      rfl
    rw [hmap, dotInt_vecAdd, dotInt_indicator_mem vars t.varName t.coeff env hnd hcov_t, ← ih hcov_ts]
    rfl

private theorem checkedAccumAdd_lookup (lo hi : Int) (v : String) (delta : Int)
    (acc acc' : List (String × Int))
    (h : checkedAccumAdd lo hi v delta acc = some acc') :
    ∀ u, accumLookup acc' u = (if v == u then delta else 0) + accumLookup acc u := by
  induction acc generalizing acc' with
  | nil =>
    unfold checkedAccumAdd at h
    split at h
    · injection h with hacc
      subst hacc
      intro u
      simp [accumLookup]
    · cases h
  | cons kv rest ih =>
    rcases kv with ⟨k, val⟩
    unfold checkedAccumAdd at h
    split at h
    · rename_i hkv
      cases hadd : checkedAdd lo hi val delta with
      | none => simp [hadd] at h
      | some nextVal =>
        simp [hadd] at h
        subst h
        have hsum := (thm_checkedAdd_sound hadd).1
        have hkeq : k = v := beq_iff_eq.mp hkv
        subst hkeq
        intro u
        simp only [accumLookup]
        by_cases hku : (k == u) = true
        · simp [hku, hsum]; omega
        · have hku' : (k == u) = false := Bool.eq_false_iff.mpr hku
          simp [hku']
    · rename_i hknv
      cases hrec : checkedAccumAdd lo hi v delta rest with
      | none => simp [hrec] at h
      | some rest' =>
        simp [hrec] at h
        subst h
        have hih := ih rest' hrec
        intro u
        simp only [accumLookup]
        by_cases hku : (k == u) = true
        · have hvu : (v == u) = false := by
            rw [beq_eq_false_iff_ne]
            intro hveq
            have hkeq : k = u := beq_iff_eq.mp hku
            exact hknv (beq_iff_eq.mpr (hkeq.trans hveq.symm))
          simp [hku, hvu]
        · have hku' : (k == u) = false := Bool.eq_false_iff.mpr hku
          simp [hku', hih u]

private theorem checkedAccumTerms_lookup (lo hi w : Int) (terms : List ProdFarkasTerm)
    (acc acc' : List (String × Int))
    (h : checkedAccumTerms lo hi w terms acc = some acc') :
    ∀ u, accumLookup acc' u = w * termsVarCoeff terms u + accumLookup acc u := by
  induction terms generalizing acc acc' with
  | nil =>
    unfold checkedAccumTerms at h
    injection h with heq
    subst heq
    intro u
    simp [termsVarCoeff]
  | cons t ts ih =>
    unfold checkedAccumTerms at h
    cases hmul : checkedMul lo hi w t.coeff with
    | none => simp [hmul] at h
    | some wc =>
      simp only [hmul] at h
      cases hadd : checkedAccumAdd lo hi t.varName wc acc with
      | none => simp [hadd] at h
      | some acc1 =>
        simp only [hadd] at h
        have hwc := (thm_checkedMul_sound hmul).1
        have h1 := checkedAccumAdd_lookup lo hi t.varName wc acc acc1 hadd
        have h2 := ih acc1 acc' h
        intro u
        rw [h2 u, h1 u, hwc]
        simp only [termsVarCoeff]
        by_cases htu : (t.varName == u) = true
        · simp [htu, Int.mul_add]; omega
        · have htu' : (t.varName == u) = false := Bool.eq_false_iff.mpr htu
          simp [htu']

private theorem checkedAccumRows_sound (lo hi : Int) (rows : List ProdFarkasRow)
    (weights : List Int) (acc : List (String × Int)) (rhsSum : Int)
    (acc' : List (String × Int)) (rhsFinal : Int)
    (h : checkedAccumRows lo hi rows weights acc rhsSum = some (acc', rhsFinal)) :
    rows.length = weights.length ∧
    (∀ wi ∈ weights, 0 ≤ wi) ∧
    rhsFinal = rhsSum + dotInt weights (rows.map ProdFarkasRow.rhs) ∧
    (∀ u, accumLookup acc' u = dotInt weights (rows.map (fun r => rowVarCoeff r u)) + accumLookup acc u) := by
  induction rows generalizing weights acc rhsSum acc' rhsFinal with
  | nil =>
    cases weights with
    | nil =>
      unfold checkedAccumRows at h
      injection h with hp
      injection hp with ha hr
      subst ha; subst hr
      refine ⟨rfl, ?_, by simp [dotInt], ?_⟩
      · intro wi hwi; cases hwi
      · intro u; simp [dotInt]
    | cons _ _ =>
      unfold checkedAccumRows at h
      cases h
  | cons r rs ih =>
    cases weights with
    | nil =>
      unfold checkedAccumRows at h
      cases h
    | cons w ws =>
      unfold checkedAccumRows at h
      by_cases hw : farkas_weight_nonneg w = true
      · simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hmul : checkedMul lo hi w r.rhs with
        | none => simp [hmul] at h
        | some wr =>
          simp only [hmul] at h
          cases hadd : checkedAdd lo hi rhsSum wr with
          | none => simp [hadd] at h
          | some rhs1 =>
            simp only [hadd] at h
            cases hterms : checkedAccumTerms lo hi w r.terms acc with
            | none => simp [hterms] at h
            | some acc1 =>
              simp only [hterms] at h
              have hw0 : 0 ≤ w := (thm_farkas_weight_nonneg w).mp hw
              have hwr := (thm_checkedMul_sound hmul).1
              have hr1 := (thm_checkedAdd_sound hadd).1
              have hacc1 := checkedAccumTerms_lookup lo hi w r.terms acc acc1 hterms
              rcases ih ws acc1 rhs1 acc' rhsFinal h with ⟨hlen, hws, hrhs_tail, hacc_tail⟩
              refine ⟨by simp [hlen], ?_, ?_, ?_⟩
              · intro wi hwi
                cases hwi with
                | head => exact hw0
                | tail _ hm => exact hws wi hm
              · simp only [List.map_cons, dotInt]
                omega
              · intro u
                simp only [List.map_cons, dotInt]
                rw [hacc_tail u, hacc1 u]
                change dotInt ws (List.map (fun r => rowVarCoeff r u) rs) +
                    (w * rowVarCoeff r u + accumLookup acc u) =
                  w * rowVarCoeff r u + dotInt ws (List.map (fun r => rowVarCoeff r u) rs) +
                    accumLookup acc u
                omega
      · have hwf : farkas_weight_nonneg w = false := Bool.eq_false_iff.mpr hw
        simp [hwf] at h

private theorem accumLookup_zero_of_all_zero (acc : List (String × Int))
    (hall : acc.all (fun p => p.2 == 0) = true) :
    ∀ u, accumLookup acc u = 0 := by
  induction acc with
  | nil => intro u; rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, val⟩
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hall
    rcases hall with ⟨hval, hrest⟩
    intro u
    simp only [accumLookup]
    split
    · exact hval
    · exact ih hrest u

private theorem weightedRowSum_encodeDenseRows_eq (vars : List String)
    (ws : List Int) (rs : List ProdFarkasRow)
    (hlen : ws.length = rs.length) (hne : ws ≠ []) :
    weightedRowSum ws (rs.map (encodeDenseRow vars)) =
      vars.map (fun v => dotInt ws (rs.map (fun r => rowVarCoeff r v))) := by
  induction ws generalizing rs with
  | nil => exact absurd rfl hne
  | cons w ws ih =>
    cases rs with
    | nil => simp at hlen
    | cons r rs =>
      cases ws with
      | nil =>
        cases rs with
        | nil =>
          simp only [List.map_cons, List.map_nil, weightedRowSum, encodeDenseRow,
            vecScale_map_same, dotInt]
          rw [vecAdd_nil_right]
          apply List.map_congr_left
          intro v _
          omega
        | cons _ _ => simp at hlen
      | cons w2 ws2 =>
        have hlen' : (w2 :: ws2).length = rs.length := by simpa using hlen
        have hih := ih rs hlen' (by simp)
        simp only [List.map_cons, weightedRowSum]
        rw [hih, encodeDenseRow, vecScale_map_same, vecAdd_map_same]
        apply List.map_congr_left
        intro v _
        simp [dotInt]

private theorem allPairs_evalRows_of_holds (vars : List String) (rows : List ProdFarkasRow)
    (env : String → Int)
    (hnd : NoDupList vars)
    (hcov : ∀ r ∈ rows, ∀ t ∈ r.terms, t.varName ∈ vars)
    (hsat : ∀ r ∈ rows, holdsProdRow r env) :
    AllPairs (· ≤ ·) (evalRows (rows.map (encodeDenseRow vars)) (vars.map env))
      (rows.map ProdFarkasRow.rhs) := by
  induction rows with
  | nil => exact AllPairs.nil
  | cons r rs ih =>
    simp only [List.map_cons, evalRows]
    refine AllPairs.cons ?_ ?_
    · have hr_sat : evalProdTerms r.terms env ≤ r.rhs := hsat r (List.Mem.head rs)
      have hr_cov : ∀ t ∈ r.terms, t.varName ∈ vars := hcov r (List.Mem.head rs)
      have heq := evalProdTerms_eq_dotInt_encode vars r.terms env hnd hr_cov
      show dotInt (encodeDenseRow vars r) (vars.map env) ≤ r.rhs
      unfold encodeDenseRow rowVarCoeff
      rw [← heq]
      exact hr_sat
    · exact ih
        (fun r' hr' => hcov r' (List.Mem.tail r hr'))
        (fun r' hr' => hsat r' (List.Mem.tail r hr'))

/-- Core Production Farkas Soundness (reusing `thm_farkas_matrix_sound` directly):
    whenever `checkProdFarkasCert` returns `.certified`, NO environment `env : String → Int`
    can simultaneously satisfy every row in `premises ∪ {negGoal}`. -/
theorem thm_prod_farkas_core_unsat (lo hi : Int)
    (premises : List ProdFarkasRow) (negGoal : Option ProdFarkasRow)
    (cert : ProdFarkasCert) (env : String → Int)
    (hcert : checkProdFarkasCert lo hi premises negGoal cert = .certified)
    (hprem : ∀ p ∈ premises, holdsProdRow p env)
    (hneg : ∀ ng, negGoal = some ng → holdsProdRow ng env) :
    False := by
  unfold checkProdFarkasCert at hcert
  split at hcert; · cases hcert
  rename_i hnonempty
  split at hcert; · cases hcert
  rename_i hlen_ne
  split at hcert; · cases hcert
  rename_i hbound_not
  split at hcert; · cases hcert
  rename_i hwf_not
  cases hacc : checkedAccumRows lo hi cert.rows cert.weights [] 0 with
  | none => simp [hacc] at hcert
  | some pair =>
    rcases pair with ⟨acc, rhsSum⟩
    simp only [hacc] at hcert
    split at hcert; · cases hcert
    rename_i hres_not
    split at hcert; · cases hcert
    rename_i hrhs_not
    have hall_bound : cert.rows.all (rowAllowed premises negGoal) = true := by
      cases h : cert.rows.all (rowAllowed premises negGoal)
      · exact absurd (by simp [h]) hbound_not
      · rfl
    have hall_zero : acc.all (fun p => p.2 == 0) = true := by
      cases h : acc.all (fun p => p.2 == 0)
      · exact absurd (by simp [h]) hres_not
      · rfl
    have hrhs_neg_bool : farkas_rhs_contradiction rhsSum = true := by
      cases h : farkas_rhs_contradiction rhsSum
      · exact absurd (by simp [h]) hrhs_not
      · rfl
    rcases checkedAccumRows_sound lo hi cert.rows cert.weights [] 0 acc rhsSum hacc with
      ⟨hlen, hw, hrhs_eq, hacc_eq⟩
    have hrhs_lt : dotInt cert.weights (cert.rows.map ProdFarkasRow.rhs) < 0 := by
      have hlt : rhsSum < 0 := (thm_farkas_rhs_contradiction rhsSum).mp hrhs_neg_bool
      omega
    have hweights_ne : cert.weights ≠ [] := by
      intro hw_nil
      rw [hw_nil] at hlen
      cases hrows : cert.rows with
      | nil => exact hnonempty (by simp [hrows])
      | cons _ _ => simp [hrows] at hlen
    let vars := collectCertVars cert.rows
    have hnd : NoDupList vars := foldl_collectRows_nodup cert.rows [] NoDupList.nil
    have hcov : ∀ r ∈ cert.rows, ∀ t ∈ r.terms, t.varName ∈ vars :=
      fun r hr t ht => foldl_collectRows_mem cert.rows [] hr ht
    have hcol_zero : ∀ u, dotInt cert.weights (cert.rows.map (fun r => rowVarCoeff r u)) = 0 := by
      intro u
      have hz := accumLookup_zero_of_all_zero acc hall_zero u
      have heq := hacc_eq u
      simp only [accumLookup] at heq
      omega
    have hcancel : ∀ c ∈ weightedRowSum cert.weights (cert.rows.map (encodeDenseRow vars)), c = 0 := by
      rw [weightedRowSum_encodeDenseRows_eq vars cert.weights cert.rows hlen.symm hweights_ne]
      intro c hc
      rcases List.mem_map.mp hc with ⟨v, _, rfl⟩
      exact hcol_zero v
    have hcert_sat : ∀ r ∈ cert.rows, holdsProdRow r env := by
      intro r hr
      have hall := List.all_eq_true.mp hall_bound r hr
      unfold rowAllowed at hall
      rw [Bool.or_eq_true] at hall
      cases hall with
      | inl hpm => exact hprem r (List.contains_iff_mem.mp hpm)
      | inr hng =>
        cases hopt : negGoal with
        | none => simp [hopt] at hng
        | some ng =>
          simp only [hopt, decide_eq_true_eq] at hng
          subst hng
          exact hneg r hopt
    have hsat_pairs := allPairs_evalRows_of_holds vars cert.rows env hnd hcov hcert_sat
    exact thm_farkas_matrix_sound
      cert.weights
      (cert.rows.map (encodeDenseRow vars))
      (cert.rows.map ProdFarkasRow.rhs)
      (vars.map env)
      hw hcancel hrhs_lt hsat_pairs

/-- Main End-to-End Production Farkas Checker Soundness Theorem (Goal Refutation Branch):
    if `checkProdFarkasCert` accepts a certificate bound to `premises ∪ {negGoal}`, then for
    EVERY integer environment `env : String → Int` satisfying all `premises`, `negGoal` is FALSE
    (equivalently, the obligation's goal holds). -/
theorem thm_prod_farkas_checker_sound (lo hi : Int)
    (premises : List ProdFarkasRow) (negGoal : ProdFarkasRow)
    (cert : ProdFarkasCert) (env : String → Int)
    (hcert : checkProdFarkasCert lo hi premises (some negGoal) cert = .certified)
    (hprem : ∀ p ∈ premises, holdsProdRow p env) :
    ¬ holdsProdRow negGoal env := by
  intro hng
  exact thm_prod_farkas_core_unsat lo hi premises (some negGoal) cert env hcert hprem
    (fun _ heq => by injection heq with h; subst h; exact hng)

/-- Contradiction Branch Specialization (`negGoal = none`):
    if `checkProdFarkasCert` accepts a certificate bound solely to `premises`, then `premises`
    are unsatisfiable over `String → Int`. -/
theorem thm_prod_farkas_unsat_sound (lo hi : Int)
    (premises : List ProdFarkasRow) (cert : ProdFarkasCert) (env : String → Int)
    (hcert : checkProdFarkasCert lo hi premises none cert = .certified) :
    ¬ (∀ p ∈ premises, holdsProdRow p env) := by
  intro hprem
  exact thm_prod_farkas_core_unsat lo hi premises none cert env hcert hprem
    (fun _ heq => by cases heq)

/-- Concrete `i64` production checker soundness (`packages/taut-kernel/farkas.taut`). -/
theorem thm_prod_farkas_i64_sound
    (premises : List ProdFarkasRow) (negGoal : ProdFarkasRow)
    (cert : ProdFarkasCert) (env : String → Int)
    (hcert : checkProdFarkasCertI64 premises (some negGoal) cert = .certified)
    (hprem : ∀ p ∈ premises, holdsProdRow p env) :
    ¬ holdsProdRow negGoal env :=
  thm_prod_farkas_checker_sound I64_MIN I64_MAX premises negGoal cert env hcert hprem

/-- Concrete `i128` production checker soundness (`crates/taut-prove/src/proof_kernel.rs`). -/
theorem thm_prod_farkas_i128_sound
    (premises : List ProdFarkasRow) (negGoal : ProdFarkasRow)
    (cert : ProdFarkasCert) (env : String → Int)
    (hcert : checkProdFarkasCertI128 premises (some negGoal) cert = .certified)
    (hprem : ∀ p ∈ premises, holdsProdRow p env) :
    ¬ holdsProdRow negGoal env :=
  thm_prod_farkas_checker_sound I128_MIN I128_MAX premises negGoal cert env hcert hprem

-- Negative-Control Theorems (Fail-Closed Rejection Witnesses)

private def ncRowP1 : ProdFarkasRow :=
  { terms := [{ varName := "x", coeff := 1 }, { varName := "y", coeff := -1 }], rhs := 3 }

private def ncRowP2 : ProdFarkasRow :=
  { terms := [{ varName := "y", coeff := 1 }], rhs := 2 }

private def ncRowNegGoal : ProdFarkasRow :=
  { terms := [{ varName := "x", coeff := -1 }], rhs := -6 }

private def ncRowForged : ProdFarkasRow :=
  { terms := [{ varName := "x", coeff := -1 }], rhs := -10 }

theorem thm_prod_farkas_rejects_foreign_row :
    checkProdFarkasCertI64 [ncRowP1, ncRowP2] (some ncRowNegGoal)
      { rows := [ncRowP1, ncRowP2, ncRowForged], weights := [1, 1, 1] } ≠ .certified := by
  decide

theorem thm_prod_farkas_rejects_negative_weight :
    checkProdFarkasCertI64 [ncRowP1, ncRowP2] (some ncRowNegGoal)
      { rows := [ncRowP1, ncRowP2, ncRowNegGoal], weights := [-1, 1, 1] } ≠ .certified := by
  decide

theorem thm_prod_farkas_rejects_nonzero_residual :
    checkProdFarkasCertI64 [ncRowP1, ncRowP2] (some ncRowNegGoal)
      { rows := [ncRowP1, ncRowP2, ncRowNegGoal], weights := [2, 1, 1] } ≠ .certified := by
  decide

theorem thm_prod_farkas_rejects_i64_overflow :
    let r1 : ProdFarkasRow := { terms := [{ varName := "x", coeff := I64_MAX }], rhs := -1 }
    let r2 : ProdFarkasRow := { terms := [{ varName := "x", coeff := -I64_MAX }], rhs := -1 }
    checkProdFarkasCertI64 [r1, r2] none { rows := [r1, r2], weights := [2, 2] } ≠ .certified := by
  decide

-- =========================================================================
-- 2c. Narrow Slice S-3a: Wire Column-Mapped Decoding + Bijection
--     + Checked i64/i128 Overflow Guards → `thm_farkas_matrix_sound`
-- =========================================================================

structure WireFarkasTerm where
  colIdx : Int
  coeff : Int
  deriving DecidableEq
structure WireFarkasRow where
  terms : List WireFarkasTerm
  rhs : Int
  deriving DecidableEq
structure WireFarkasCert where
  colTable : List String
  rows : List WireFarkasRow
  weights : List Int
  deriving DecidableEq

def listNoDupBool : List String → Bool | [] => true | x :: xs => !xs.contains x && listNoDupBool xs
def colTableValid (cols : List String) : Bool := !cols.isEmpty && cols.all (fun s => !s.isEmpty) && listNoDupBool cols
def lookupCol (cols : List String) (idx : Int) : Option String :=
  if h0 : 0 ≤ idx then if hk : idx.toNat < cols.length then some cols[idx.toNat] else none else none
def decodeWireTerm (cols : List String) (t : WireFarkasTerm) : Option ProdFarkasTerm :=
  (lookupCol cols t.colIdx).map (fun name => { varName := name, coeff := t.coeff })
def decodeWireRow (cols : List String) (r : WireFarkasRow) : Option ProdFarkasRow :=
  (r.terms.mapM (decodeWireTerm cols)).map (fun pts => { terms := pts, rhs := r.rhs })
def decodeWireFarkasCert (wire : WireFarkasCert) : Option ProdFarkasCert :=
  if !colTableValid wire.colTable || wire.rows.isEmpty || wire.rows.length != wire.weights.length then none
  else (wire.rows.mapM (decodeWireRow wire.colTable)).map (fun prows => { rows := prows, weights := wire.weights })
def wireInputsInRange (lo hi : Int) (wire : WireFarkasCert) : Bool :=
  wire.weights.all (inIntRange lo hi) && wire.rows.all (fun r => inIntRange lo hi r.rhs && r.terms.all (fun t => inIntRange lo hi t.coeff))

def acceptWireFarkasCert (lo hi : Int) (premises : List ProdFarkasRow) (negGoal : Option ProdFarkasRow)
    (wire : WireFarkasCert) : ProdFarkasVerdict :=
  if !colTableValid wire.colTable then .uncertified "invalid_col_table"
  else if !wireInputsInRange lo hi wire then .uncertified "input_out_of_range"
  else if !wire.weights.any (fun w => decide (w > 0)) then .uncertified "weights_all_zero"
  else match decodeWireFarkasCert wire with
    | none => .uncertified "wire_decode_oob_or_mismatch"
    | some cert => checkProdFarkasCert lo hi premises negGoal cert

def acceptWireFarkasCertI64 := acceptWireFarkasCert I64_MIN I64_MAX
def acceptWireFarkasCertI128 := acceptWireFarkasCert I128_MIN I128_MAX
def acceptWireFarkasUnbound (lo hi : Int) (wire : WireFarkasCert) : Bool :=
  match decodeWireFarkasCert wire with | none => false | some cert => acceptWireFarkasCert lo hi cert.rows none wire == .certified

private theorem listNoDupBool_nodup : ∀ xs, listNoDupBool xs = true → NoDupList xs
  | [], _ => NoDupList.nil
  | x :: xs, h => by simp [listNoDupBool] at h; exact NoDupList.cons h.1 (listNoDupBool_nodup xs h.2)

theorem thm_colTableValid_nodup (cols : List String) (h : colTableValid cols = true) : NoDupList cols :=
  listNoDupBool_nodup cols (by unfold colTableValid at h; simp only [Bool.and_eq_true] at h; exact h.2)

private theorem nodup_getElem_inj : ∀ {cols : List String}, NoDupList cols →
    ∀ i j (hi : i < cols.length) (hj : j < cols.length), cols[i] = cols[j] → i = j
  | [], .nil, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, .cons _ _, 0, 0, _, _, _ => rfl
  | _ :: _, .cons hnot _, 0, _ + 1, _, hj, heq => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact absurd (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)) hnot
  | _ :: _, .cons hnot _, _ + 1, 0, hi, _, heq => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact absurd (heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)) hnot
  | _ :: _, .cons _ hnd, _ + 1, _ + 1, hi, hj, heq => by
    simp only [List.getElem_cons_succ] at heq
    exact congrArg Nat.succ (nodup_getElem_inj hnd _ _ (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

theorem thm_colIdx_bijection_injective (cols : List String) (hv : colTableValid cols = true)
    (i j : Int) (s : String) (hi : lookupCol cols i = some s) (hj : lookupCol cols j = some s) : i = j := by
  unfold lookupCol at hi hj
  repeat (first | (split at hi <;> try cases hi) | (split at hj <;> try cases hj))
  injection hj with heq; have := nodup_getElem_inj (thm_colTableValid_nodup cols hv) j.toNat i.toNat ‹_› ‹_› heq; omega

theorem thm_colIdx_bijection_surjective (cols : List String) (s : String) (hm : s ∈ cols) :
    ∃ idx : Int, 0 ≤ idx ∧ idx < cols.length ∧ lookupCol cols idx = some s := by
  induction cols with
  | nil => cases hm
  | cons c cs ih =>
    cases hm with
    | head => exact ⟨0, by omega, by simp, by simp [lookupCol]⟩
    | tail _ h =>
      rcases ih h with ⟨idx, h0, hlt, hlu⟩
      refine ⟨idx + 1, by omega, by simp; omega, ?_⟩
      unfold lookupCol at hlu ⊢
      have hlt_n : idx.toNat < cs.length := by omega
      simp only [h0, hlt_n, ↓reduceDIte] at hlu
      simp only [show 0 ≤ idx + 1 by omega, show (idx + 1).toNat = idx.toNat + 1 by omega, show idx.toNat + 1 < (c :: cs).length by simp; omega, ↓reduceDIte, List.getElem_cons_succ, hlu]

private theorem lookupCol_mem {cols : List String} {idx : Int} {s : String} (h : lookupCol cols idx = some s) : s ∈ cols := by
  unfold lookupCol at h; repeat (split at h <;> try cases h)
  exact List.getElem_mem ‹_›

private theorem decodeWireTerms_cov (cols : List String) : ∀ {wts : List WireFarkasTerm} {pts : List ProdFarkasTerm},
    wts.mapM (decodeWireTerm cols) = some pts → ∀ pt ∈ pts, pt.varName ∈ cols
  | [], _, h => by simp at h; subst h; intro _ hp; cases hp
  | wt :: wts, _, h => by
    simp only [List.mapM_cons] at h
    cases h0 : decodeWireTerm cols wt <;> cases hts : wts.mapM (decodeWireTerm cols) <;> simp [h0, hts] at h
    subst h; intro pt hp; cases hp with
    | head => unfold decodeWireTerm at h0; cases hlu : lookupCol cols wt.colIdx <;> simp [hlu] at h0; subst h0; exact lookupCol_mem hlu
    | tail _ hm => exact decodeWireTerms_cov cols hts pt hm

private theorem decodeWireRows_cov (cols : List String) : ∀ {wrs : List WireFarkasRow} {prs : List ProdFarkasRow},
    wrs.mapM (decodeWireRow cols) = some prs → ∀ pr ∈ prs, ∀ pt ∈ pr.terms, pt.varName ∈ cols
  | [], _, h => by simp at h; subst h; intro _ hp; cases hp
  | wr :: wrs, _, h => by
    simp only [List.mapM_cons] at h
    cases h0 : decodeWireRow cols wr <;> cases hrs : wrs.mapM (decodeWireRow cols) <;> simp [h0, hrs] at h
    subst h; intro pr hp; cases hp with
    | head => unfold decodeWireRow at h0; cases ht : wr.terms.mapM (decodeWireTerm cols) <;> simp [ht] at h0; subst h0; exact decodeWireTerms_cov cols ht
    | tail _ hm => exact decodeWireRows_cov cols hrs pr hm

/-- End-to-End Wire Farkas → `thm_farkas_matrix_sound` Correspondence Theorem. -/
theorem thm_wire_farkas_matrix_correspondence (lo hi : Int)
    (premises : List ProdFarkasRow) (negGoal : Option ProdFarkasRow) (wire : WireFarkasCert)
    (hacc : acceptWireFarkasCert lo hi premises negGoal wire = .certified) :
    ∃ cert : ProdFarkasCert,
      decodeWireFarkasCert wire = some cert ∧ NoDupList wire.colTable ∧
      (∀ r ∈ cert.rows, ∀ t ∈ r.terms, t.varName ∈ wire.colTable) ∧
      (∀ r ∈ cert.rows, rowAllowed premises negGoal r = true) ∧
      (∀ wi ∈ cert.weights, 0 ≤ wi) ∧ (∃ wi ∈ cert.weights, 0 < wi) ∧
      (∀ c ∈ weightedRowSum cert.weights (cert.rows.map (encodeDenseRow wire.colTable)), c = 0) ∧
      dotInt cert.weights (cert.rows.map ProdFarkasRow.rhs) < 0 := by
  unfold acceptWireFarkasCert at hacc
  (split at hacc <;> try cases hacc); (split at hacc <;> try cases hacc); (split at hacc <;> try cases hacc)
  rename_i hcol_n _ hpos_n
  have hcol : colTableValid wire.colTable = true := Bool.of_not_eq_false (by simpa using hcol_n)
  have hpos_b : wire.weights.any (fun w => decide (w > 0)) = true := Bool.of_not_eq_false (by simpa using hpos_n)
  cases hdec : decodeWireFarkasCert wire with
  | none => simp [hdec] at hacc
  | some cert =>
    simp only [hdec] at hacc; have hdec_body := hdec; unfold decodeWireFarkasCert at hdec_body
    split at hdec_body <;> try cases hdec_body
    cases hdr : wire.rows.mapM (decodeWireRow wire.colTable) with
    | none => simp [hdr] at hdec_body
    | some prows =>
      simp [hdr] at hdec_body; subst hdec_body
      rcases List.any_eq_true.mp hpos_b with ⟨w0, hw0_m, hw0_p⟩
      unfold checkProdFarkasCert at hacc
      (split at hacc <;> try cases hacc); (split at hacc <;> try cases hacc); (split at hacc <;> try cases hacc); (split at hacc <;> try cases hacc)
      rename_i hne _ hbd_n _
      cases hrows : checkedAccumRows lo hi prows wire.weights [] 0 with
      | none => simp [hrows] at hacc
      | some pair =>
        rcases pair with ⟨acc, rhsSum⟩; simp only [hrows] at hacc
        (split at hacc <;> try cases hacc); (split at hacc <;> try cases hacc)
        rename_i hres_n hrhs_n
        have hbd : prows.all (rowAllowed premises negGoal) = true := Bool.of_not_eq_false (by simpa using hbd_n)
        have hres : acc.all (fun p => p.2 == 0) = true := Bool.of_not_eq_false (by simpa using hres_n)
        have hrhs : farkas_rhs_contradiction rhsSum = true := Bool.of_not_eq_false (by simpa using hrhs_n)
        rcases checkedAccumRows_sound lo hi prows wire.weights [] 0 acc rhsSum hrows with ⟨hlen, hw, hrhs_eq, hacc_eq⟩
        have hrhs_lt : dotInt wire.weights (prows.map ProdFarkasRow.rhs) < 0 := by have := (thm_farkas_rhs_contradiction rhsSum).mp hrhs; omega
        have hw_ne : wire.weights ≠ [] := fun h => by rw [h] at hlen; cases prows <;> simp at hne hlen
        have hcancel : ∀ c ∈ weightedRowSum wire.weights (prows.map (encodeDenseRow wire.colTable)), c = 0 := by
          rw [weightedRowSum_encodeDenseRows_eq wire.colTable wire.weights prows hlen.symm hw_ne]
          intro c hc; rcases List.mem_map.mp hc with ⟨v, _, rfl⟩
          have hz := accumLookup_zero_of_all_zero acc hres v; have he := hacc_eq v; simp only [accumLookup] at he; omega
        exact ⟨{ rows := prows, weights := wire.weights }, rfl, thm_colTableValid_nodup _ hcol,
          decodeWireRows_cov wire.colTable hdr, List.all_eq_true.mp hbd,
          hw, ⟨w0, hw0_m, of_decide_eq_true hw0_p⟩, hcancel, hrhs_lt⟩

theorem thm_wire_farkas_accept_unsat (lo hi : Int) (premises : List ProdFarkasRow) (negGoal : Option ProdFarkasRow)
    (wire : WireFarkasCert) (env : String → Int)
    (hacc : acceptWireFarkasCert lo hi premises negGoal wire = .certified)
    (hprem : ∀ p ∈ premises, holdsProdRow p env) (hneg : ∀ ng, negGoal = some ng → holdsProdRow ng env) : False := by
  rcases thm_wire_farkas_matrix_correspondence lo hi premises negGoal wire hacc with ⟨cert, _, hnd, hcov, hbound, hw, _, hcancel, hrhs_lt⟩
  have hcert_sat : ∀ r ∈ cert.rows, holdsProdRow r env := by
    intro r hr; have hall := hbound r hr; unfold rowAllowed at hall; rw [Bool.or_eq_true] at hall
    cases hall with
    | inl hp => exact hprem r (List.contains_iff_mem.mp hp)
    | inr hn => cases hopt : negGoal with | none => simp [hopt] at hn | some ng => simp only [hopt, decide_eq_true_eq] at hn; subst hn; exact hneg r hopt
  exact thm_farkas_matrix_sound cert.weights (cert.rows.map (encodeDenseRow wire.colTable))
    (cert.rows.map ProdFarkasRow.rhs) (wire.colTable.map env) hw hcancel hrhs_lt
    (allPairs_evalRows_of_holds wire.colTable cert.rows env hnd hcov hcert_sat)

theorem thm_wire_farkas_i64_sound (premises : List ProdFarkasRow) (negGoal : ProdFarkasRow) (wire : WireFarkasCert) (env : String → Int)
    (hacc : acceptWireFarkasCertI64 premises (some negGoal) wire = .certified) (hprem : ∀ p ∈ premises, holdsProdRow p env) : ¬ holdsProdRow negGoal env :=
  fun hng => thm_wire_farkas_accept_unsat I64_MIN I64_MAX premises (some negGoal) wire env hacc hprem (fun _ h => by injection h with e; subst e; exact hng)

theorem thm_wire_farkas_i128_sound (premises : List ProdFarkasRow) (negGoal : ProdFarkasRow) (wire : WireFarkasCert) (env : String → Int)
    (hacc : acceptWireFarkasCertI128 premises (some negGoal) wire = .certified) (hprem : ∀ p ∈ premises, holdsProdRow p env) : ¬ holdsProdRow negGoal env :=
  fun hng => thm_wire_farkas_accept_unsat I128_MIN I128_MAX premises (some negGoal) wire env hacc hprem (fun _ h => by injection h with e; subst e; exact hng)

private def ncWireP1 : WireFarkasRow := { terms := [{ colIdx := 0, coeff := 1 }, { colIdx := 1, coeff := -1 }], rhs := 3 }
private def ncWireP2 : WireFarkasRow := { terms := [{ colIdx := 1, coeff := 1 }], rhs := 2 }
private def ncWireNegGoal : WireFarkasRow := { terms := [{ colIdx := 0, coeff := -1 }], rhs := -6 }
theorem thm_wire_farkas_controls :
    acceptWireFarkasCertI64 [ncRowP1, ncRowP2] (some ncRowNegGoal) { colTable := ["x", "y"], rows := [ncWireP1, ncWireP2, ncWireNegGoal], weights := [1, 1, 1] } = .certified ∧
    acceptWireFarkasCertI64 [ncRowP1, ncRowP2] (some ncRowNegGoal) { colTable := ["x", "y"], rows := [{ terms := [{ colIdx := -1, coeff := 1 }], rhs := -1 }], weights := [1] } ≠ .certified ∧
    acceptWireFarkasCertI64 [ncRowP1, ncRowP2] (some ncRowNegGoal) { colTable := ["x", "y"], rows := [{ terms := [{ colIdx := 2, coeff := 1 }], rhs := -1 }], weights := [1] } ≠ .certified ∧
    acceptWireFarkasCertI64 [ncRowP1, ncRowP2] (some ncRowNegGoal) { colTable := ["x", "x"], rows := [ncWireP1, ncWireP2, ncWireNegGoal], weights := [1, 1, 1] } ≠ .certified ∧
    acceptWireFarkasCertI64 [ncRowP1, ncRowP2] (some ncRowNegGoal) { colTable := ["x", "y"], rows := [ncWireP1, ncWireP2, ncWireNegGoal], weights := [-1, 1, 1] } ≠ .certified ∧
    acceptWireFarkasCertI64 [ncRowP1, ncRowP2] (some ncRowNegGoal) { colTable := ["x", "y"], rows := [ncWireP1, ncWireP2, ncWireNegGoal], weights := [0, 0, 0] } ≠ .certified ∧
    acceptWireFarkasCertI64 [{ terms := [{ varName := "x", coeff := I64_MAX }], rhs := -1 }, { terms := [{ varName := "x", coeff := -I64_MAX }], rhs := -1 }] none { colTable := ["x"], rows := [{ terms := [{ colIdx := 0, coeff := I64_MAX }], rhs := -1 }, { terms := [{ colIdx := 0, coeff := -I64_MAX }], rhs := -1 }], weights := [2, 2] } ≠ .certified ∧
    acceptWireFarkasCertI128 [{ terms := [{ varName := "x", coeff := I128_MAX }], rhs := -1 }, { terms := [{ varName := "x", coeff := -I128_MAX }], rhs := -1 }] none { colTable := ["x"], rows := [{ terms := [{ colIdx := 0, coeff := I128_MAX }], rhs := -1 }, { terms := [{ colIdx := 0, coeff := -I128_MAX }], rhs := -1 }], weights := [2, 2] } ≠ .certified := by decide

-- =========================================================================
-- 3. EUF Congruence Closure Soundness (`euf.taut`)
-- =========================================================================

theorem thm_euf_congruence_arity_sound (same_sym : Bool) (a b : Int) :
    euf_congruence_arity_ok same_sym a b = true ↔ (same_sym = true ∧ a > 0 ∧ a = b) := by
  unfold euf_congruence_arity_ok
  simp [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc]

/-- Ground first-order EUF term for semantic model interpretation. -/
inductive GroundTerm where
  | app (sym : String) (args : List GroundTerm)

def evalGround {D : Type} (interp : String → List D → D) : GroundTerm → D
  | .app sym args => interp sym (evalGroundList interp args)
where
  evalGroundList {D : Type} (interp : String → List D → D) : List GroundTerm → List D
    | [] => []
    | t :: ts => evalGround interp t :: evalGroundList interp ts

theorem thm_euf_congruence_sound {D : Type} (interp : String → List D → D)
    (f g : String) (as bs : List GroundTerm)
    (hsym : f = g)
    (hargs : AllPairs (fun a b => evalGround interp a = evalGround interp b) as bs) :
    evalGround interp (.app f as) = evalGround interp (.app g bs) := by
  subst hsym
  simp only [evalGround]
  congr 1
  induction hargs with
  | nil => rfl
  | cons hhead _ ih =>
    simp only [evalGround.evalGroundList, hhead, ih]

theorem thm_euf_diseq_contradiction {D : Type} (interp : String → List D → D)
    (u v : GroundTerm)
    (heq : evalGround interp u = evalGround interp v) :
    ¬(evalGround interp u ≠ evalGround interp v) := by
  intro hne
  exact hne heq

-- =========================================================================
-- 4. Exact Bitvector-Bounds & Bit-Mask Soundness (`bv_bounds.taut`)
-- =========================================================================

theorem thm_bv_valid_width_pos (bits : Int)
    (h : bv_valid_width bits = true) : 8 ≤ bits ∧ bits ≤ 64 := by
  unfold bv_valid_width at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  omega

theorem thm_bv_interval_within_domain (lo hi dom_lo dom_hi x : Int)
    (h : bv_interval_within_domain lo hi dom_lo dom_hi = true)
    (hx : lo ≤ x ∧ x ≤ hi) : dom_lo ≤ x ∧ x ≤ dom_hi := by
  unfold bv_interval_within_domain at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  omega

theorem thm_bv_intervals_disjoint_sound (lo hi fl fh x : Int)
    (h : bv_intervals_disjoint lo hi fl fh = true)
    (hx : lo ≤ x ∧ x ≤ hi) : ¬(fl ≤ x ∧ x ≤ fh) := by
  unfold bv_intervals_disjoint at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  omega

theorem thm_bv_shift_range_valid (s_lo s_hi bits s : Int)
    (h : bv_shift_range_valid s_lo s_hi bits = true)
    (hs : s_lo ≤ s ∧ s ≤ s_hi) : 0 ≤ s ∧ s < bits ∧ bits ≤ 64 := by
  unfold bv_shift_range_valid bv_valid_width at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  omega

theorem thm_bv_add_no_wrap_sound (a b a_lo a_hi b_lo b_hi dom_lo dom_hi : Int)
    (ha : a_lo ≤ a ∧ a ≤ a_hi) (hb : b_lo ≤ b ∧ b ≤ b_hi)
    (hlo : dom_lo ≤ a_lo + b_lo) (hhi : a_hi + b_hi ≤ dom_hi) :
    dom_lo ≤ a + b ∧ a + b ≤ dom_hi := by
  omega

theorem thm_bv_sub_no_wrap_sound (a b a_lo a_hi b_lo b_hi dom_lo dom_hi : Int)
    (ha : a_lo ≤ a ∧ a ≤ a_hi) (hb : b_lo ≤ b ∧ b ≤ b_hi)
    (hlo : dom_lo ≤ a_lo - b_hi) (hhi : a_hi - b_lo ≤ dom_hi) :
    dom_lo ≤ a - b ∧ a - b ≤ dom_hi := by
  omega

theorem thm_bv_bitand_disjoint_masks_zero (a b m1 m2 : BitVec 64)
    (ha : a &&& m1 = a) (hb : b &&& m2 = b) (hdisj : m1 &&& m2 = 0) :
    a &&& b = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hia : (a &&& m1).getLsbD i = a.getLsbD i := congrArg (fun v => v.getLsbD i) ha
  have hib : (b &&& m2).getLsbD i = b.getLsbD i := congrArg (fun v => v.getLsbD i) hb
  have hid : (m1 &&& m2).getLsbD i = (0 : BitVec 64).getLsbD i := congrArg (fun v => v.getLsbD i) hdisj
  simp only [BitVec.getLsbD_and] at hia hib hid ⊢
  cases h1 : a.getLsbD i <;> cases h2 : b.getLsbD i <;>
    cases hm1 : m1.getLsbD i <;> cases hm2 : m2.getLsbD i <;>
    simp_all

theorem thm_bv_bitor_mask_closed (a b m1 m2 : BitVec 64)
    (ha : a &&& m1 = a) (hb : b &&& m2 = b) :
    (a ||| b) &&& (m1 ||| m2) = a ||| b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hia : (a &&& m1).getLsbD i = a.getLsbD i := congrArg (fun v => v.getLsbD i) ha
  have hib : (b &&& m2).getLsbD i = b.getLsbD i := congrArg (fun v => v.getLsbD i) hb
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] at hia hib ⊢
  cases h1 : a.getLsbD i <;> cases h2 : b.getLsbD i <;>
    cases hm1 : m1.getLsbD i <;> cases hm2 : m2.getLsbD i <;>
    simp_all

theorem thm_bv_shl_nat_monotone (a a_lo a_hi s s_lo s_hi : Nat)
    (ha : a_lo ≤ a ∧ a ≤ a_hi) (hs : s_lo ≤ s ∧ s ≤ s_hi) :
    a_lo * 2 ^ s_lo ≤ a * 2 ^ s ∧ a * 2 ^ s ≤ a_hi * 2 ^ s_hi := by
  have hp1 : 2 ^ s_lo ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs.1
  have hp2 : 2 ^ s ≤ 2 ^ s_hi := Nat.pow_le_pow_right (by omega) hs.2
  exact ⟨Nat.mul_le_mul ha.1 hp1, Nat.mul_le_mul ha.2 hp2⟩

theorem thm_bv_shr_nat_monotone (a a_lo a_hi s s_lo s_hi : Nat)
    (ha : a_lo ≤ a ∧ a ≤ a_hi) (hs : s_lo ≤ s ∧ s ≤ s_hi) :
    a_lo / 2 ^ s_hi ≤ a / 2 ^ s ∧ a / 2 ^ s ≤ a_hi / 2 ^ s_lo := by
  have hpos_s : 0 < 2 ^ s := Nat.pow_pos (by omega)
  have hpos_lo : 0 < 2 ^ s_lo := Nat.pow_pos (by omega)
  have hp1 : 2 ^ s ≤ 2 ^ s_hi := Nat.pow_le_pow_right (by omega) hs.2
  have hp2 : 2 ^ s_lo ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs.1
  constructor
  · exact Nat.le_trans (Nat.div_le_div_left hp1 hpos_s) (Nat.div_le_div_right ha.1)
  · exact Nat.le_trans (Nat.div_le_div_right ha.2) (Nat.div_le_div_left hp2 hpos_lo)

-- =========================================================================
-- 5. De Bruijn Dependent Type Kernel Metatheory (`dep_level.taut`, `dep_kernel.taut`)
-- =========================================================================

theorem thm_dep_shift_bvar_zero_id (idx cutoff : Int) :
    dep_shift_bvar_index idx cutoff 0 = idx := by
  unfold dep_shift_bvar_index
  split <;> omega

theorem thm_dep_level_nat_leq_refl (a : Int) :
    dep_level_nat_leq a a = true := by
  unfold dep_level_nat_leq
  simp

theorem thm_dep_level_nat_leq_trans (a b c : Int)
    (hab : dep_level_nat_leq a b = true)
    (hbc : dep_level_nat_leq b c = true) :
    dep_level_nat_leq a c = true := by
  unfold dep_level_nat_leq at *
  simp only [decide_eq_true_eq] at *
  omega

theorem thm_dep_level_imax_zero_right (a : Int) :
    dep_level_imax_nat a 0 = 0 := by
  unfold dep_level_imax_nat
  simp

theorem thm_prop_non_subsingleton_rejects_large_elim (ctor_count non_prop_fields : Int)
    (hge2 : ctor_count ≥ 2) :
    dep_prop_large_elim_allowed true ctor_count non_prop_fields = false := by
  unfold dep_prop_large_elim_allowed
  have h1 : (ctor_count == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  have h2 : (ctor_count == 1) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp [h1, h2]

theorem thm_prop_non_prop_field_rejects_large_elim (non_prop_fields : Int)
    (hpos : non_prop_fields ≥ 1) :
    dep_prop_large_elim_allowed true 1 non_prop_fields = false := by
  unfold dep_prop_large_elim_allowed
  have h : (non_prop_fields == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp [h]

theorem thm_prop_false_subsingleton_allows_large_elim :
    dep_prop_large_elim_allowed true 0 0 = true := by
  rfl

/-- Semantic universe level syntax mirroring `LevelArena` (`dep_level.taut`). -/
inductive KLevel where
  | zero
  | succ (u : KLevel)
  | max (u v : KLevel)
  | imax (u v : KLevel)
  | param (name : String)
  deriving DecidableEq

def KLevel.eval (env : String → Nat) : KLevel → Nat
  | .zero => 0
  | .succ u => u.eval env + 1
  | .max u v => Nat.max (u.eval env) (v.eval env)
  | .imax u v => if v.eval env = 0 then 0 else Nat.max (u.eval env) (v.eval env)
  | .param s => env s

def KLevel.leqSem (u v : KLevel) : Prop :=
  ∀ env, u.eval env ≤ v.eval env

theorem thm_klevel_leq_refl (u : KLevel) : KLevel.leqSem u u :=
  fun _ => Nat.le_refl _

theorem thm_klevel_leq_trans (u v w : KLevel)
    (h1 : KLevel.leqSem u v) (h2 : KLevel.leqSem v w) :
    KLevel.leqSem u w :=
  fun env => Nat.le_trans (h1 env) (h2 env)

theorem thm_klevel_succ_strict (u : KLevel) : ¬ KLevel.leqSem (.succ u) u := by
  intro h
  have h0 := h (fun _ => 0)
  simp only [KLevel.eval] at h0
  omega

theorem thm_klevel_imax_zero (u : KLevel) :
    ∀ env, (KLevel.imax u .zero).eval env = 0 := by
  intro env
  simp [KLevel.eval]

/-- Semantic substitution of a single universe parameter `p := repl` mirroring `LevelArena.subst_params`. -/
def KLevel.substParam : KLevel → String → KLevel → KLevel
  | .zero, _, _ => .zero
  | .succ u, p, repl => .succ (u.substParam p repl)
  | .max u v, p, repl => .max (u.substParam p repl) (v.substParam p repl)
  | .imax u v, p, repl => .imax (u.substParam p repl) (v.substParam p repl)
  | .param s, p, repl => if s = p then repl else .param s

theorem thm_klevel_eval_substParam (u repl : KLevel) (p : String) (env : String → Nat) :
    (u.substParam p repl).eval env = u.eval (fun s => if s = p then repl.eval env else env s) := by
  induction u with
  | zero => rfl
  | succ a iha => simp [KLevel.substParam, KLevel.eval, iha]
  | max a b iha ihb => simp [KLevel.substParam, KLevel.eval, iha, ihb]
  | imax a b iha ihb => simp [KLevel.substParam, KLevel.eval, iha, ihb]
  | param s =>
    by_cases h : s = p <;> simp [KLevel.substParam, KLevel.eval, h]

/-- Exact universe normalization laws proved sound for `LevelArena.normalize` & `LevelArena.leq_core`. -/
theorem thm_klevel_succ_max_dist (a b : KLevel) :
    ∀ env, (KLevel.succ (.max a b)).eval env = (KLevel.max (.succ a) (.succ b)).eval env := by
  intro env
  simp only [KLevel.eval, Nat.max_def]
  split <;> split <;> omega

theorem thm_klevel_imax_zero_left (b : KLevel) :
    ∀ env, (KLevel.imax .zero b).eval env = b.eval env := by
  intro env
  simp only [KLevel.eval, Nat.max_def]
  repeat' (split <;> try omega)

theorem thm_klevel_imax_dist_max_right (a b c : KLevel) :
    ∀ env, (KLevel.imax a (.max b c)).eval env = (KLevel.max (.imax a b) (.imax a c)).eval env := by
  intro env
  simp only [KLevel.eval, Nat.max_def]
  repeat' (split <;> try omega)

theorem thm_klevel_imax_dist_max_left (a b c : KLevel) :
    ∀ env, (KLevel.imax (.max a b) c).eval env = (KLevel.max (.imax a c) (.imax b c)).eval env := by
  intro env
  simp only [KLevel.eval, Nat.max_def]
  repeat' (split <;> try omega)

theorem thm_klevel_imax_assoc (a b c : KLevel) :
    ∀ env, (KLevel.imax a (.imax b c)).eval env = (KLevel.imax (.max a b) c).eval env := by
  intro env
  simp only [KLevel.eval, Nat.max_def]
  repeat' (split <;> try omega)

theorem thm_klevel_leq_imax_right (a b1 b2 : KLevel) (h : KLevel.leqSem a b2) :
    KLevel.leqSem a (.imax b1 b2) := by
  intro env
  have h2 := h env
  simp only [KLevel.eval, Nat.max_def]
  repeat' (split <;> try omega)

/-- Exact soundness & completeness of `p = 0` vs `p = Succ p` case-splitting in `LevelArena.leq_core`. -/
theorem thm_klevel_case_split_iff (a b : KLevel) (p : String) :
    KLevel.leqSem a b ↔
      (KLevel.leqSem (a.substParam p .zero) (b.substParam p .zero) ∧
       KLevel.leqSem (a.substParam p (.succ (.param p))) (b.substParam p (.succ (.param p)))) := by
  constructor
  · intro h
    constructor
    · intro env
      rw [thm_klevel_eval_substParam, thm_klevel_eval_substParam]
      exact h _
    · intro env
      rw [thm_klevel_eval_substParam, thm_klevel_eval_substParam]
      exact h _
  · rintro ⟨h0, h1⟩ env
    cases hp : env p with
    | zero =>
      have hspec := h0 env
      rw [thm_klevel_eval_substParam, thm_klevel_eval_substParam] at hspec
      have heq : (fun s => if s = p then KLevel.zero.eval env else env s) = env := by
        funext s
        split
        · rename_i hs; subst hs; simp [KLevel.eval, hp]
        · rfl
      simpa [heq] using hspec
    | succ k =>
      let env' : String → Nat := fun s => if s = p then k else env s
      have hspec := h1 env'
      rw [thm_klevel_eval_substParam, thm_klevel_eval_substParam] at hspec
      have heq : (fun s => if s = p then (KLevel.succ (.param p)).eval env' else env' s) = env := by
        funext s
        split
        · rename_i hs; subst hs; simp [KLevel.eval, env', hp]
        · rename_i hs; simp [env', hs]
      simpa [heq] using hspec

/-- Semantic mirror of `LevelArena.is_definitely_zero` (`K1` / `K6` soundness guard). -/
def KLevel.isDefinitelyZero : KLevel → Bool
  | .zero => true
  | .succ _ => false
  | .param _ => false
  | .max u v => u.isDefinitelyZero && v.isDefinitelyZero
  | .imax _ v => v.isDefinitelyZero

/-- Semantic mirror of `LevelArena.is_definitely_nonzero` (DEF-160 / `K1` large-elim guard). -/
def KLevel.isDefinitelyNonZero : KLevel → Bool
  | .zero => false
  | .succ _ => true
  | .param _ => false
  | .max u v => u.isDefinitelyNonZero || v.isDefinitelyNonZero
  | .imax _ v => v.isDefinitelyNonZero

/-- Soundness of `is_definitely_zero`: only levels evaluating to `0` (`Prop`) under ALL
    universe assignments return `true`. -/
theorem thm_klevel_definitely_zero_sound (u : KLevel)
    (h : u.isDefinitelyZero = true) :
    ∀ env, u.eval env = 0 := by
  induction u with
  | zero => intro _; rfl
  | succ _ => simp [KLevel.isDefinitelyZero] at h
  | param _ => simp [KLevel.isDefinitelyZero] at h
  | max a b iha ihb =>
    simp only [KLevel.isDefinitelyZero, Bool.and_eq_true] at h
    intro env
    simp [KLevel.eval, iha h.1 env, ihb h.2 env]
  | imax a b _ ihb =>
    simp only [KLevel.isDefinitelyZero] at h
    intro env
    simp [KLevel.eval, ihb h env]

/-- Soundness of `is_definitely_nonzero`: every level returning `true` evaluates strictly `> 0`
    under ALL universe assignments. -/
theorem thm_klevel_definitely_nonzero_sound (u : KLevel)
    (h : u.isDefinitelyNonZero = true) :
    ∀ env, u.eval env > 0 := by
  induction u with
  | zero => simp [KLevel.isDefinitelyNonZero] at h
  | succ _ => intro env; simp [KLevel.eval]
  | param _ => simp [KLevel.isDefinitelyNonZero] at h
  | max a b iha ihb =>
    simp only [KLevel.isDefinitelyNonZero, Bool.or_eq_true] at h
    intro env
    simp only [KLevel.eval]
    cases h with
    | inl ha => exact Nat.lt_of_lt_of_le (iha ha env) (Nat.le_max_left _ _)
    | inr hb => exact Nat.lt_of_lt_of_le (ihb hb env) (Nat.le_max_right _ _)
  | imax a b _ ihb =>
    simp only [KLevel.isDefinitelyNonZero] at h
    intro env
    have hb := ihb h env
    simp only [KLevel.eval]
    have hne : b.eval env ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    exact Nat.lt_of_lt_of_le hb (Nat.le_max_right _ _)

/-- `K1` Witness Theorem: `Param("u")` and `IMax(u, Param("v"))` are NEVER definitely zero,
    and `Type 0` (`Sort 1`, whose sort is `2`) violates predicativity in `Sort u` at `u = 1`. -/
theorem thm_k1_sort_u_field_type0_unsound (u : String) :
    (KLevel.param u).isDefinitelyZero = false ∧
    (KLevel.imax (KLevel.param u) (KLevel.param "v")).isDefinitelyZero = false ∧
    ¬ KLevel.leqSem (.succ (.succ .zero)) (.param u) := by
  refine ⟨rfl, rfl, ?_⟩
  intro hleq
  have h1 := hleq (fun _ => 1)
  simp only [KLevel.eval] at h1
  omega

/-- Semantic mirror of `LevelArena.all_params_defined` (`K2` universe parameter closure). -/
def KLevel.allParamsDefined (lps : List String) : KLevel → Bool
  | .zero => true
  | .param s => lps.contains s
  | .succ u => u.allParamsDefined lps
  | .max u v => u.allParamsDefined lps && v.allParamsDefined lps
  | .imax u v => u.allParamsDefined lps && v.allParamsDefined lps

/-- `K2` Closure Invariance Theorem: if `allParamsDefined lps u = true`, then `u.eval`
    depends ONLY on assignments to parameters declared in `lps`. -/
theorem thm_k2_klevel_all_params_defined_env_irrel (lps : List String) (u : KLevel)
    (hdef : u.allParamsDefined lps = true)
    (env1 env2 : String → Nat)
    (hagree : ∀ p ∈ lps, env1 p = env2 p) :
    u.eval env1 = u.eval env2 := by
  induction u with
  | zero => rfl
  | param s =>
    simp only [KLevel.allParamsDefined] at hdef
    have hmem : s ∈ lps := List.contains_iff_mem.mp hdef
    exact hagree s hmem
  | succ a iha =>
    simp only [KLevel.allParamsDefined] at hdef
    simp only [KLevel.eval, iha hdef]
  | max a b iha ihb =>
    simp only [KLevel.allParamsDefined, Bool.and_eq_true] at hdef
    simp only [KLevel.eval, iha hdef.1, ihb hdef.2]
  | imax a b iha ihb =>
    simp only [KLevel.allParamsDefined, Bool.and_eq_true] at hdef
    simp only [KLevel.eval, iha hdef.1, ihb hdef.2]

/-- `K6` Soundness Theorem: `Type 0` (`Succ Zero`) and `Sort u` (`Param u`) fail
    `isDefinitelyZero`, so non-`Prop` definitions are rejected when `is_theorem = true`. -/
theorem thm_k6_non_prop_theorem_rejected (u : String) :
    (KLevel.succ .zero).isDefinitelyZero = false ∧
    (KLevel.param u).isDefinitelyZero = false :=
  ⟨rfl, rfl⟩

/-- `K5` Strict No-Sorry Axiom Policy Theorem: mirrors `dep_axiom_policy_permits`. -/
def depAxiomPolicyPermits (strictNoSorry isForbidden inAllowlist : Bool) : Bool :=
  !(strictNoSorry && isForbidden) && inAllowlist

theorem thm_k5_strict_no_sorry_never_permits_forbidden (inAllowlist : Bool) :
    depAxiomPolicyPermits true true inAllowlist = false := by
  rfl

theorem thm_k5_empty_allowlist_rejects_all (strictNoSorry isForbidden : Bool) :
    depAxiomPolicyPermits strictNoSorry isForbidden false = false := by
  cases strictNoSorry <;> cases isForbidden <;> rfl

/-- Full 12-constructor De Bruijn dependent term AST mirroring `TermTag` (`dep_kernel.taut`). -/
inductive KTerm where
  | sort (u : KLevel)
  | bvar (idx : Nat)
  | fvar (id : Nat)
  | const (name : String) (ls : List KLevel)
  | app (f a : KTerm)
  | lam (name : String) (ty body : KTerm)
  | pi (name : String) (ty body : KTerm)
  | letE (name : String) (ty val body : KTerm)
  | ind (name : String) (ls : List KLevel)
  | ctor (name : String) (ls : List KLevel)
  | recE (name : String) (ls : List KLevel)
  | fixE (name : String) (rec_arg : Nat) (ty body : KTerm)
  deriving DecidableEq

/-- Capture-avoiding De Bruijn `shift` (`lift`) mirroring `TermArena.shift`. -/
def KTerm.shift (t : KTerm) (cutoff delta : Nat) : KTerm :=
  match t with
  | .sort u => .sort u
  | .bvar i => .bvar (if i ≥ cutoff then i + delta else i)
  | .fvar id => .fvar id
  | .const n ls => .const n ls
  | .app f a => .app (f.shift cutoff delta) (a.shift cutoff delta)
  | .lam n ty bd => .lam n (ty.shift cutoff delta) (bd.shift (cutoff + 1) delta)
  | .pi n ty bd => .pi n (ty.shift cutoff delta) (bd.shift (cutoff + 1) delta)
  | .letE n ty v bd => .letE n (ty.shift cutoff delta) (v.shift cutoff delta) (bd.shift (cutoff + 1) delta)
  | .ind n ls => .ind n ls
  | .ctor n ls => .ctor n ls
  | .recE n ls => .recE n ls
  | .fixE n ra ty bd => .fixE n ra (ty.shift cutoff delta) (bd.shift (cutoff + 1) delta)

/-- Capture-avoiding De Bruijn `subst` (`instantiate_at`) mirroring `TermArena.subst`. -/
def KTerm.subst (t : KTerm) (target : Nat) (repl : KTerm) : KTerm :=
  match t with
  | .sort u => .sort u
  | .bvar i =>
    if i = target then repl.shift 0 target
    else if i > target then .bvar (i - 1)
    else .bvar i
  | .fvar id => .fvar id
  | .const n ls => .const n ls
  | .app f a => .app (f.subst target repl) (a.subst target repl)
  | .lam n ty bd => .lam n (ty.subst target repl) (bd.subst (target + 1) repl)
  | .pi n ty bd => .pi n (ty.subst target repl) (bd.subst (target + 1) repl)
  | .letE n ty v bd => .letE n (ty.subst target repl) (v.subst target repl) (bd.subst (target + 1) repl)
  | .ind n ls => .ind n ls
  | .ctor n ls => .ctor n ls
  | .recE n ls => .recE n ls
  | .fixE n ra ty bd => .fixE n ra (ty.subst target repl) (bd.subst (target + 1) repl)

/-- Core De Bruijn Shift Identity Theorem: `shift t c 0 = t` for ALL 12 term constructors! -/
theorem thm_kterm_shift_zero (t : KTerm) (cutoff : Nat) :
    t.shift cutoff 0 = t := by
  induction t generalizing cutoff with
  | sort _ => rfl
  | bvar i =>
    simp only [KTerm.shift]
    split <;> simp
  | fvar _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => simp [KTerm.shift, ihf, iha]
  | lam n ty bd iht ihb => simp [KTerm.shift, iht, ihb]
  | pi n ty bd iht ihb => simp [KTerm.shift, iht, ihb]
  | letE n ty v bd iht ihv ihb => simp [KTerm.shift, iht, ihv, ihb]
  | ind _ _ => rfl
  | ctor _ _ => rfl
  | recE _ _ => rfl
  | fixE n ra ty bd iht ihb => simp [KTerm.shift, iht, ihb]

/-- Core De Bruijn Shift Composition Theorem: `shift (shift t c d1) c d2 = shift t c (d1 + d2)`. -/
theorem thm_kterm_shift_add (t : KTerm) (cutoff d1 d2 : Nat) :
    (t.shift cutoff d1).shift cutoff d2 = t.shift cutoff (d1 + d2) := by
  induction t generalizing cutoff with
  | sort _ => rfl
  | bvar i =>
    simp only [KTerm.shift]
    by_cases h : i ≥ cutoff
    · have h2 : i + d1 ≥ cutoff := by omega
      simp [h, h2, Nat.add_assoc]
    · simp [h]
  | fvar _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => simp [KTerm.shift, ihf, iha]
  | lam n ty bd iht ihb => simp [KTerm.shift, iht, ihb]
  | pi n ty bd iht ihb => simp [KTerm.shift, iht, ihb]
  | letE n ty v bd iht ihv ihb => simp [KTerm.shift, iht, ihv, ihb]
  | ind _ _ => rfl
  | ctor _ _ => rfl
  | recE _ _ => rfl
  | fixE n ra ty bd iht ihb => simp [KTerm.shift, iht, ihb]

theorem thm_kterm_subst_bvar_hit (k : Nat) (r : KTerm) :
    (KTerm.bvar k).subst k r = r.shift 0 k := by
  simp [KTerm.subst]

theorem thm_kterm_subst_bvar_lt (i k : Nat) (r : KTerm) (h : i < k) :
    (KTerm.bvar i).subst k r = .bvar i := by
  have hne : i ≠ k := by omega
  have hngt : ¬(i > k) := by omega
  simp [KTerm.subst, hne, hngt]

theorem thm_kterm_subst_bvar_gt (i k : Nat) (r : KTerm) (h : i > k) :
    (KTerm.bvar i).subst k r = .bvar (i - 1) := by
  have hne : i ≠ k := by omega
  simp [KTerm.subst, hne, h]

-- =========================================================================
-- 6. Receipt SHA-256 Digest Length Pin (`receipt.taut`)
-- =========================================================================

theorem thm_receipt_sha256_len (n : Int) :
    receipt_sha256_len_valid n = true ↔ n = 64 := by
  unfold receipt_sha256_len_valid
  simp [beq_iff_eq]

end TautKernelMetatheory

open TautKernelMetatheory
