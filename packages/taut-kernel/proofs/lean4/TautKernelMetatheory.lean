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

-- =========================================================================
-- 7. Layer-3 P1: Transitive `sorry()` Taint Monoid / Lattice & Fail-Closed
--    Cache, Trap-Elision, and Receipt Blocking (`sorry_taint.taut`, `receipt_dep_bind.taut`)
-- =========================================================================

/-- Binary taint semilattice / commutative idempotent monoid (`clean ≤ tainted`). -/
inductive TaintLevel where
  | clean
  | tainted
  deriving DecidableEq

def TaintLevel.join : TaintLevel → TaintLevel → TaintLevel
  | .clean, .clean => .clean
  | _, _ => .tainted

def TaintLevel.le : TaintLevel → TaintLevel → Prop
  | .clean, _ => True
  | .tainted, .tainted => True
  | .tainted, .clean => False

/-- Reflexive-transitive call/reference dependency closure (`B` depends on `A`). -/
inductive DependsStar {F : Type} (dep : F → F → Prop) : F → F → Prop where
  | refl (x : F) : DependsStar dep x x
  | step {x y z : F} : dep x y → DependsStar dep y z → DependsStar dep x z

/-- Iterative `k`-round fixed-point taint propagation mirroring `SorryTaintAnalyzer.analyze_program`. -/
def taintIter {F : Type} (dep : F → F → Prop) (direct : F → Prop) : Nat → F → Prop
  | 0, f => direct f
  | k + 1, f => taintIter dep direct k f ∨ ∃ g, dep f g ∧ taintIter dep direct k g

/-- Exact receipt verdict lattice mirroring `ReceiptVerdict` (`receipt_dep_bind.taut`). -/
inductive ReceiptVerdictM where
  | provedClean
  | provedWithAssumptions
  | taintedVerdict
  | failedVerdict
  deriving DecidableEq

def ReceiptVerdictM.claimsProved : ReceiptVerdictM → Bool
  | .provedClean | .provedWithAssumptions => true
  | .taintedVerdict | .failedVerdict => false

def cacheMayInsert (t : TaintLevel) : Bool := t == .clean
def cacheWarmLookup (entryTaint : TaintLevel) (upstreamAllClean : Bool) : Option TaintLevel :=
  if entryTaint == .clean && upstreamAllClean then some .clean else none
def backendElisionAllowed (t : TaintLevel) : Bool := t == .clean
def fnMayTrapEffective (rawMayTrap : Bool) (t : TaintLevel) : Bool := rawMayTrap || (t == .tainted)

/-- Exact mirror of `ReceiptDepBindAuditor.audit_dep_bindings_and_sorry`. -/
def auditReceiptSorryGate (hasSorry taintedBySorry taintReasonSorry : Bool)
    (verdict : ReceiptVerdictM) (depKernelCerts depBindLen leanPkgBindLen : Nat) : Bool :=
  let anySorry := hasSorry || taintedBySorry || taintReasonSorry
  if anySorry then
    !verdict.claimsProved && decide (depKernelCerts = 0) &&
      decide (depBindLen = 0) && decide (leanPkgBindLen = 0)
  else
    decide (depBindLen = depKernelCerts)

theorem thm_taint_join_comm (a b : TaintLevel) :
    a.join b = b.join a := by
  cases a <;> cases b <;> rfl

theorem thm_taint_join_assoc (a b c : TaintLevel) :
    (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem thm_taint_join_idem (a : TaintLevel) :
    a.join a = a := by
  cases a <;> rfl

theorem thm_taint_clean_identity (a : TaintLevel) :
    TaintLevel.clean.join a = a ∧ a.join .clean = a := by
  cases a <;> exact ⟨rfl, rfl⟩

theorem thm_taint_tainted_absorbing (a : TaintLevel) :
    TaintLevel.tainted.join a = .tainted ∧ a.join .tainted = .tainted := by
  cases a <;> exact ⟨rfl, rfl⟩

theorem thm_taint_le_refl (a : TaintLevel) : a.le a := by
  cases a <;> trivial

theorem thm_taint_le_antisymm (a b : TaintLevel) (h1 : a.le b) (h2 : b.le a) : a = b := by
  cases a <;> cases b
  · rfl
  · exact False.elim h2
  · exact False.elim h1
  · rfl

theorem thm_taint_le_trans (a b c : TaintLevel) (h1 : a.le b) (h2 : b.le c) : a.le c := by
  cases a <;> cases b <;> cases c <;> first | trivial | cases h1 | cases h2

theorem thm_taint_join_lub (a b u : TaintLevel) :
    (a.le (a.join b) ∧ b.le (a.join b)) ∧
    (a.le u → b.le u → (a.join b).le u) := by
  cases a <;> cases b <;> cases u <;> simp [TaintLevel.join, TaintLevel.le]

theorem thm_taint_join_monotone (a1 a2 b1 b2 : TaintLevel)
    (ha : a1.le a2) (hb : b1.le b2) : (a1.join b1).le (a2.join b2) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    first | trivial | cases ha | cases hb

theorem thm_sorry_taint_one_hop {F : Type} (dep : F → F → Prop) (direct : F → Prop)
    (k : Nat) (a b : F) (hta : taintIter dep direct k a) (hdep : dep b a) :
    taintIter dep direct (k + 1) b :=
  Or.inr ⟨a, hdep, hta⟩

theorem thm_sorry_taint_iter_monotone {F : Type} (dep : F → F → Prop) (direct : F → Prop)
    (k : Nat) (f : F) (h : taintIter dep direct k f) :
    taintIter dep direct (k + 1) f :=
  Or.inl h

/-- Multi-hop transitive taint closure: if `A` has `sorry()` and `B` transitively depends on `A`
    (`DependsStar dep B A`), then `B` is guaranteed tainted in finite rounds! -/
theorem thm_sorry_taint_multi_hop_star {F : Type} (dep : F → F → Prop) (direct : F → Prop)
    {a b : F} (hpath : DependsStar dep b a) (ha : direct a) :
    ∃ k, taintIter dep direct k b := by
  induction hpath with
  | refl => exact ⟨0, ha⟩
  | step hxy _ ih =>
    rcases ih ha with ⟨k, hk⟩
    exact ⟨k + 1, Or.inr ⟨_, hxy, hk⟩⟩

/-- Soundness of fixed-point taint propagation: every tainted node has a real transitive path
    to some direct `sorry()` site (zero phantom taint!). -/
theorem thm_sorry_taint_iter_sound {F : Type} (dep : F → F → Prop) (direct : F → Prop)
    (k : Nat) (f : F) (ht : taintIter dep direct k f) :
    ∃ s, DependsStar dep f s ∧ direct s := by
  induction k generalizing f with
  | zero => exact ⟨f, .refl f, ht⟩
  | succ n ih =>
    cases ht with
    | inl hprev => exact ih f hprev
    | inr hstep =>
      rcases hstep with ⟨g, hfg, htg⟩
      rcases ih g htg with ⟨s, hgs, hs⟩
      exact ⟨s, .step hfg hgs, hs⟩

theorem thm_sorry_clean_direct_implies_all_clean {F : Type} (dep : F → F → Prop)
    (k : Nat) (f : F) :
    ¬ taintIter dep (fun _ => False) k f := by
  intro ht
  rcases thm_sorry_taint_iter_sound dep (fun _ => False) k f ht with ⟨_, _, hf⟩
  exact hf

/-- Cold-cache admission blocking: a `tainted` function is NEVER inserted into the clean proof cache! -/
theorem thm_sorry_blocks_cache_insert (t : TaintLevel) :
    cacheMayInsert .tainted = false ∧ (cacheMayInsert t = true ↔ t = .clean) := by
  cases t <;> simp [cacheMayInsert]

/-- Warm-cache invalidation soundness: if ANY upstream dependency becomes `sorry()`-tainted
    (`upstreamAllClean = false`), warm cache lookup strictly rejects the stale entry (`none`)! -/
theorem thm_sorry_warm_cache_invalidated_on_upstream_taint (t : TaintLevel) :
    cacheWarmLookup t false = none ∧ cacheWarmLookup .tainted true = none := by
  cases t <;> exact ⟨rfl, rfl⟩

/-- Cold & warm cache parity under taint: neither cold insertion nor warm reuse can produce `.clean`
    when a declaration or its dependency is tainted. -/
theorem thm_sorry_cold_warm_parity_tainted (upClean : Bool) :
    cacheMayInsert .tainted = false ∧ cacheWarmLookup .tainted upClean = none := by
  cases upClean <;> exact ⟨rfl, rfl⟩

/-- Backend trap-elision blocking: any `sorry()`-tainted function strictly blocks ALL safety-check
    elision (`backendElisionAllowed = false`) and forces `may_trap = true`! -/
theorem thm_sorry_blocks_trap_elision_and_forces_may_trap (rawMayTrap : Bool) :
    backendElisionAllowed .tainted = false ∧ fnMayTrapEffective rawMayTrap .tainted = true := by
  cases rawMayTrap <;> exact ⟨rfl, rfl⟩

/-- Negative control (3-hop chain `0 -> 1 -> 2` with `sorry()` in `2`):
    `0` is transitively tainted in round 2 and MUST have trap elision disabled! -/
theorem thm_sorry_3hop_chain_blocks_root_elision_counterexample :
    let dep : Nat → Nat → Prop := fun a b => (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)
    let direct : Nat → Prop := fun x => x = 2
    taintIter dep direct 2 0 ∧ backendElisionAllowed .tainted = false := by
  refine ⟨?_, rfl⟩
  exact Or.inr ⟨1, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨2, Or.inr ⟨rfl, rfl⟩, rfl⟩⟩

/-- Receipt gate blocking: ANY `sorry()` indicator strictly blocks `PROVED_CLEAN`,
    `PROVED_WITH_ASSUMPTIONS`, positive `dep_kernel_certs`, `dep_kernel_bindings`, and `lean_pkg_bindings`! -/
theorem thm_sorry_blocks_proved_clean_and_dep_certs
    (hasS taintS reasonS : Bool) (hor : (hasS || taintS || reasonS) = true)
    (v : ReceiptVerdictM) (dc db lp : Nat)
    (hok : auditReceiptSorryGate hasS taintS reasonS v dc db lp = true) :
    v.claimsProved = false ∧ dc = 0 ∧ db = 0 ∧ lp = 0 := by
  unfold auditReceiptSorryGate at hok
  dsimp only at hok
  simp only [hor, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
  exact ⟨hok.1.1.1, hok.1.1.2, hok.1.2, hok.2⟩

/-- Explicit forged-receipt negative controls under `sorry()` taint (all 4 bypass attempts fail closed!). -/
theorem thm_sorry_forged_receipt_negative_controls :
    auditReceiptSorryGate true false false .provedClean 0 0 0 = false ∧
    auditReceiptSorryGate false true false .provedWithAssumptions 0 0 0 = false ∧
    auditReceiptSorryGate false true false .taintedVerdict 1 1 0 = false ∧
    auditReceiptSorryGate false false true .taintedVerdict 0 0 1 = false := by
  decide

-- =========================================================================
-- 8. Layer-3 P1/P4/P5a: `dep_kernel_certs` & SHA-256 Bundle Seal Tamper
--    Rejection (`receipt_dep_bind.taut`, `lean_pkg_receipt.taut`)
-- =========================================================================

def isLowerHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

def isValidSha256Hex (s : String) : Bool :=
  decide (s.toList.length = 64) && s.toList.all isLowerHexChar

structure DepBindEntry where
  declName  : String
  goal      : String
  usedDeps  : List String
  bundleSha : String
  declCount : Nat
  deriving DecidableEq

def depEntryWellFormed (e : DepBindEntry) : Bool :=
  !e.declName.isEmpty && !e.goal.isEmpty && isValidSha256Hex e.bundleSha && decide (e.declCount ≥ 1)

def depBindingsNoDupDecls (entries : List DepBindEntry) : Bool :=
  listNoDupBool (entries.map DepBindEntry.declName)

def depBindingsCanonValid (entries : List DepBindEntry) : Bool :=
  !entries.isEmpty && depBindingsNoDupDecls entries && entries.all depEntryWellFormed

/-- Bidirectional cryptographic seal gate mirroring `ReceiptDepBindAuditor.verify_dep_bindings_seal`. -/
def verifyDepSealBidirectional (hasBindings bindingsNonEmpty hasSeal sealHexValid canonOk sealMatches : Bool) : Bool :=
  if !hasBindings then !hasSeal
  else if !bindingsNonEmpty then !hasSeal
  else hasSeal && sealHexValid && canonOk && sealMatches

/-- Offline dependency closure replay gate: every `d ∈ e.usedDeps` MUST exist in verified `presentDecls`. -/
def replayDepBundle (presentDecls : List String) (entries : List DepBindEntry) : Bool :=
  depBindingsCanonValid entries &&
    entries.all (fun e => e.usedDeps.all (fun d => presentDecls.contains d))

/-- Single-bit flip operator on serialized canonical byte/bit stream `List Bool`. -/
def flipBit : List Bool → Nat → List Bool
  | [], _ => []
  | b :: bs, 0 => (!b) :: bs
  | b :: bs, n + 1 => b :: flipBit bs n

/-- Standard Lean 4 axioms permitted in P5a `lean_pkg_bindings` (never `sorryAx` or custom axioms!). -/
def isStandardLeanAxiom (ax : String) : Bool :=
  ax == "propext" || ax == "Classical.choice" || ax == "Quot.sound"

/-- Exact mirror of `lean_pkg_bindings` axiom audit in `receipt_dep_bind.taut`. -/
def auditLeanPkgAxioms (verdict : ReceiptVerdictM) (pkgAxioms topAxioms : List String)
    (hasTopAxioms : Bool) : Bool :=
  pkgAxioms.all (fun ax =>
    isStandardLeanAxiom ax &&
    (verdict != .provedClean) &&
    (!hasTopAxioms || topAxioms.contains ax))

theorem thm_dep_seal_rejects_bindings_without_sha (sv co sm : Bool) :
    verifyDepSealBidirectional true true false sv co sm = false := by
  simp [verifyDepSealBidirectional]

theorem thm_dep_seal_rejects_sha_without_bindings (bn sv co sm : Bool) :
    verifyDepSealBidirectional false bn true sv co sm = false := by
  simp [verifyDepSealBidirectional]

theorem thm_dep_seal_rejects_sha_with_empty_bindings (sv co sm : Bool) :
    verifyDepSealBidirectional true false true sv co sm = false := by
  simp [verifyDepSealBidirectional]

theorem thm_dep_seal_rejects_malformed_hex_sha :
    isValidSha256Hex "abcd" = false ∧
    isValidSha256Hex "0123456789abcdef0123456789abcdef0123456789abcdef0123456789ABCDE0" = false ∧
    isValidSha256Hex "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdeg" = false ∧
    isValidSha256Hex "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef" = true := by
  decide

theorem thm_dep_seal_rejects_digest_mismatch (sv co : Bool) :
    verifyDepSealBidirectional true true true sv co false = false := by
  simp [verifyDepSealBidirectional]

theorem thm_dep_seal_accepts_iff_all_guards_hold (hs sv co sm : Bool) :
    verifyDepSealBidirectional true true hs sv co sm = true ↔
      (hs = true ∧ sv = true ∧ co = true ∧ sm = true) := by
  cases hs <;> cases sv <;> cases co <;> cases sm <;> decide

/-- Negative control: vacuous `decl_count = 0` entry is strictly rejected! -/
theorem thm_dep_entry_rejects_zero_decl_count (d g sha : String) (deps : List String) :
    depEntryWellFormed { declName := d, goal := g, usedDeps := deps, bundleSha := sha, declCount := 0 } = false := by
  simp [depEntryWellFormed]

/-- Negative control: blank `declaration` or blank `goal` is strictly rejected! -/
theorem thm_dep_entry_rejects_blank_decl_or_goal (s sha : String) (deps : List String) (cnt : Nat) :
    depEntryWellFormed { declName := "", goal := s, usedDeps := deps, bundleSha := sha, declCount := cnt } = false ∧
    depEntryWellFormed { declName := s, goal := "", usedDeps := deps, bundleSha := sha, declCount := cnt } = false := by
  simp [depEntryWellFormed]

/-- Negative control: duplicate declaration names in `dep_kernel_bindings` are strictly rejected! -/
theorem thm_dep_bindings_rejects_duplicate_decl :
    let sha := "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
    let e : DepBindEntry := { declName := "thm_a", goal := "x == x", usedDeps := [], bundleSha := sha, declCount := 1 }
    depBindingsCanonValid [e, e] = false := by
  decide

/-- Negative control: mismatch between `dep_kernel_bindings.length` and `proof_summary.dep_kernel_certs` fails closed! -/
theorem thm_dep_certs_length_mismatch_rejected (db dc : Nat) (hne : db ≠ dc) :
    auditReceiptSorryGate false false false .provedClean dc db 0 = false := by
  unfold auditReceiptSorryGate
  simp [hne]

/-- Flipping any in-bounds bit strictly mutates the serialized payload (`flipBit bits pos ≠ bits`). -/
theorem thm_bitflip_strictly_changes_payload (bits : List Bool) (pos : Nat) (h : pos < bits.length) :
    flipBit bits pos ≠ bits := by
  induction bits generalizing pos with
  | nil => cases h
  | cons b bs ih =>
    cases pos with
    | zero =>
      simp only [flipBit]
      intro heq
      injection heq with hb _
      cases b <;> cases hb
    | succ k =>
      simp only [flipBit]
      intro heq
      injection heq with _ htail
      exact ih k (Nat.lt_of_succ_lt_succ h) htail

theorem thm_bitflip_involutive (bits : List Bool) (pos : Nat) :
    flipBit (flipBit bits pos) pos = bits := by
  induction bits generalizing pos with
  | nil => rfl
  | cons b bs ih =>
    cases pos with
    | zero => cases b <;> rfl
    | succ k => simp [flipBit, ih k]

/-- Core 1-Bit Tamper Rejection Theorem: under any collision-resistant SHA-256 digest function `H`,
    flipping ANY single bit `pos < payload.length` strictly invalidates the sealed digest! -/
theorem thm_sha256_1bit_flip_invalidates_seal (H : List Bool → String)
    (hCollFree : ∀ x y, x ≠ y → H x ≠ H y)
    (payload : List Bool) (pos : Nat) (hpos : pos < payload.length) :
    H (flipBit payload pos) ≠ H payload ∧
    verifyDepSealBidirectional true true true true true (decide (H (flipBit payload pos) = H payload)) = false := by
  have hne := hCollFree (flipBit payload pos) payload (thm_bitflip_strictly_changes_payload payload pos hpos)
  refine ⟨hne, ?_⟩
  simp [verifyDepSealBidirectional, hne]

/-- Mutating a binding's `goal` string strictly invalidates any collision-resistant canonical seal! -/
theorem thm_goal_mutation_invalidates_seal (H : DepBindEntry → String)
    (hCollFree : ∀ x y, x ≠ y → H x ≠ H y)
    (d g1 g2 sha : String) (deps : List String) (cnt : Nat) (hne : g1 ≠ g2) :
    H { declName := d, goal := g1, usedDeps := deps, bundleSha := sha, declCount := cnt } ≠
    H { declName := d, goal := g2, usedDeps := deps, bundleSha := sha, declCount := cnt } := by
  apply hCollFree
  intro heq
  injection heq with _ hg
  exact hne hg

/-- Offline Replay Completeness Invariant: `replayDepBundle` accepts ONLY when every `d ∈ e.usedDeps`
    is present in `presentDecls`! -/
theorem thm_replay_requires_every_used_dep (present : List String) (entries : List DepBindEntry)
    (hok : replayDepBundle present entries = true) :
    ∀ e ∈ entries, ∀ d ∈ e.usedDeps, d ∈ present := by
  unfold replayDepBundle at hok
  simp only [Bool.and_eq_true, List.all_eq_true] at hok
  intro e he d hd
  exact List.contains_iff_mem.mp (hok.2 e he d hd)

/-- Negative control: removing ANY required dependency lemma `L` from `presentDecls` breaks offline replay! -/
theorem thm_replay_missing_dep_lemma_rejected_negative :
    let sha := "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
    let e : DepBindEntry :=
      { declName := "thm_main", goal := "a == c", usedDeps := ["lemma_ab", "lemma_bc"],
        bundleSha := sha, declCount := 2 }
    replayDepBundle ["lemma_ab"] [e] = false := by
  decide

theorem thm_replay_complete_deps_accepted :
    let sha := "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
    let e : DepBindEntry :=
      { declName := "thm_main", goal := "a == c", usedDeps := ["lemma_ab", "lemma_bc"],
        bundleSha := sha, declCount := 2 }
    replayDepBundle ["lemma_ab", "lemma_bc"] [e] = true := by
  decide

/-- Negative control (P5a): non-standard or `sorryAx` axiom in `lean_pkg_bindings` is strictly rejected! -/
theorem thm_lean_pkg_forbids_nonstandard_axiom_negative :
    auditLeanPkgAxioms .provedWithAssumptions ["sorryAx"] ["sorryAx"] true = false ∧
    auditLeanPkgAxioms .provedWithAssumptions ["my_custom_axiom"] ["my_custom_axiom"] true = false := by
  decide

/-- Negative control (P5a): `PROVED_CLEAN` contradicts ANY Lean axiom in `lean_pkg_bindings`! -/
theorem thm_lean_pkg_proved_clean_rejects_any_axiom_negative :
    auditLeanPkgAxioms .provedClean ["Classical.choice"] ["Classical.choice"] true = false ∧
    auditLeanPkgAxioms .provedClean ["propext"] ["propext"] true = false := by
  decide

/-- Negative control (P5a): omitting a `lean_pkg_bindings` axiom from top-level `axioms` fails closed! -/
theorem thm_lean_pkg_omitted_top_axiom_rejected_negative :
    auditLeanPkgAxioms .provedWithAssumptions ["propext", "Classical.choice"] ["propext"] true = false ∧
    auditLeanPkgAxioms .provedWithAssumptions ["propext", "Classical.choice"] ["propext", "Classical.choice"] true = true := by
  decide

-- =========================================================================
-- 9. Layer-3 P3: Unbounded Inductive `Nat` & Checked `D-08` Machine `Int`
--    Bridge (`dep_p3_nat_bridge.taut`, `dep_p3_prelude.taut`)
-- =========================================================================

/-- Peano inductive unbounded `Nat` (`Nat.zero` / `Nat.succ`). -/
inductive PNat where
  | zero
  | succ (n : PNat)
  deriving DecidableEq

def PNat.toNat : PNat → Nat
  | .zero => 0
  | .succ n => n.toNat + 1

def PNat.ofNat : Nat → PNat
  | 0 => .zero
  | n + 1 => .succ (PNat.ofNat n)

def PNat.add : PNat → PNat → PNat
  | a, .zero => a
  | a, .succ b => .succ (PNat.add a b)

def PNat.pred : PNat → PNat
  | .zero => .zero
  | .succ n => n

/-- Exact truncated natural subtraction (`0 - 1 = 0`). -/
def PNat.sub : PNat → PNat → PNat
  | a, .zero => a
  | a, .succ b => (PNat.sub a b).pred

/-- Bounded D-08 machine integer widths (`dep_p3_nat_bridge.taut`). -/
inductive D08IntTy where
  | i8 | u8 | i16 | u16 | i32 | u32 | i64 | u64
  deriving DecidableEq

def d08MaxVal : D08IntTy → Nat
  | .i8  => 127
  | .u8  => 255
  | .i16 => 32767
  | .u16 => 65535
  | .i32 => 2147483647
  | .u32 => 4294967295
  | .i64 => 9223372036854775807
  | .u64 => 18446744073709551615

/-- Checked bridge from unbounded `PNat` to bounded D-08 machine integer (`Nat.to_int_checked`). -/
def natToD08Checked (ty : D08IntTy) (p : PNat) : Option Int :=
  if p.toNat ≤ d08MaxVal ty then some (p.toNat : Int) else none

/-- Symbolic upper-bound constants mirroring `DepP3NatBridge.sym_ub_satisfies_target`. -/
inductive SymUbTag where
  | symI8 | symU8 | symI16 | symU16 | symI32 | symU32 | symI64 | symU64
  deriving DecidableEq

def symUbMax : SymUbTag → Nat
  | .symI8  => 127
  | .symU8  => 255
  | .symI16 => 32767
  | .symU16 => 65535
  | .symI32 => 2147483647
  | .symU32 => 4294967295
  | .symI64 => 9223372036854775807
  | .symU64 => 18446744073709551615

def symUbSatisfiesTarget (sym : SymUbTag) (ty : D08IntTy) : Bool :=
  match sym with
  | .symI8  => true
  | .symU8  => ty != .i8
  | .symI16 => ty != .i8 && ty != .u8
  | .symU16 => ty != .i8 && ty != .u8 && ty != .i16
  | .symI32 => ty != .i8 && ty != .u8 && ty != .i16 && ty != .u16
  | .symU32 => ty != .i8 && ty != .u8 && ty != .i16 && ty != .u16 && ty != .i32
  | .symI64 => ty == .i64 || ty == .u64
  | .symU64 => ty == .u64

theorem thm_pnat_zero_ne_succ (n : PNat) : PNat.zero ≠ PNat.succ n := by
  intro h; cases h

theorem thm_pnat_succ_inj (m n : PNat) (h : PNat.succ m = PNat.succ n) : m = n := by
  injection h

theorem thm_pnat_toNat_ofNat_id (n : Nat) : (PNat.ofNat n).toNat = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [PNat.ofNat, PNat.toNat, ih]

theorem thm_pnat_ofNat_toNat_id (p : PNat) : PNat.ofNat p.toNat = p := by
  induction p with
  | zero => rfl
  | succ k ih => simp [PNat.toNat, PNat.ofNat, ih]

/-- Core truncated subtraction pin: `0 - 1 = 0` on inductive `Nat` (NEVER `-1`!). -/
theorem thm_pnat_sub_zero_one_eq_zero :
    PNat.sub .zero (.succ .zero) = .zero := rfl

theorem thm_pnat_sub_zero_left (b : PNat) :
    PNat.sub .zero b = .zero := by
  induction b with
  | zero => rfl
  | succ k ih => simp [PNat.sub, ih, PNat.pred]

theorem thm_pnat_sub_zero_right (a : PNat) :
    PNat.sub a .zero = a := rfl

theorem thm_pnat_toNat_add (a b : PNat) :
    (PNat.add a b).toNat = a.toNat + b.toNat := by
  induction b with
  | zero => rfl
  | succ k ih => simp [PNat.add, PNat.toNat, ih]; omega

private theorem pnat_toNat_pred (a : PNat) : a.pred.toNat = a.toNat - 1 := by
  cases a with
  | zero => rfl
  | succ k => simp [PNat.pred, PNat.toNat]

theorem thm_pnat_toNat_sub (a b : PNat) :
    (PNat.sub a b).toNat = a.toNat - b.toNat := by
  induction b with
  | zero => simp [PNat.sub, PNat.toNat]
  | succ k ih =>
    simp only [PNat.sub, pnat_toNat_pred, ih, PNat.toNat]
    omega

theorem thm_pnat_sub_self_zero (a : PNat) :
    PNat.sub a a = .zero := by
  have h : (PNat.sub a a).toNat = 0 := by rw [thm_pnat_toNat_sub]; omega
  have h2 := congrArg PNat.ofNat h
  rw [thm_pnat_ofNat_toNat_id] at h2
  exact h2

theorem thm_pnat_sub_eq_zero_of_le (a b : PNat) (hle : a.toNat ≤ b.toNat) :
    PNat.sub a b = .zero := by
  have h : (PNat.sub a b).toNat = 0 := by rw [thm_pnat_toNat_sub]; omega
  have h2 := congrArg PNat.ofNat h
  rw [thm_pnat_ofNat_toNat_id] at h2
  exact h2

theorem thm_pnat_sub_add_cancel_of_ge (a b : PNat) (hge : b.toNat ≤ a.toNat) :
    PNat.add (PNat.sub a b) b = a := by
  have h : (PNat.add (PNat.sub a b) b).toNat = a.toNat := by
    rw [thm_pnat_toNat_add, thm_pnat_toNat_sub]; omega
  have h2 := congrArg PNat.ofNat h
  rw [thm_pnat_ofNat_toNat_id, thm_pnat_ofNat_toNat_id] at h2
  exact h2

theorem thm_pnat_always_nonneg_int (p : PNat) : (0 : Int) ≤ (p.toNat : Int) := by
  omega

/-- Negative control: NO unbounded `Nat` value can ever equal `-1` (so `0 - 1 == -1` is rejected!). -/
theorem thm_pnat_never_neg_one_negative (p : PNat) : (p.toNat : Int) ≠ -1 := by
  omega

/-- Negative control (unguarded `decreases` on `Nat`): at `n = 0`, `0 - 1 = 0` is NOT strictly
    smaller than `0`, proving `n > 0` guard is mandatory for well-founded recursion! -/
theorem thm_pnat_unguarded_sub1_nondecreasing_counterexample :
    ¬ ((PNat.sub .zero (.succ .zero)).toNat < PNat.zero.toNat) := by
  decide

theorem thm_pnat_guarded_sub_strictly_decreases (n k : PNat) (hn : n.toNat > 0) (hk : k.toNat ≥ 1) :
    (PNat.sub n k).toNat < n.toNat := by
  rw [thm_pnat_toNat_sub]
  omega

/-- D-08 Bridge Soundness: `natToD08Checked ty p = some v` guarantees exact lossless value in `[0, d08MaxVal ty]`. -/
theorem thm_d08_checked_bridge_sound (ty : D08IntTy) (p : PNat) (v : Int)
    (h : natToD08Checked ty p = some v) :
    v = (p.toNat : Int) ∧ 0 ≤ v ∧ v ≤ (d08MaxVal ty : Int) := by
  unfold natToD08Checked at h
  split at h
  · injection h with hv
    subst hv
    omega
  · cases h

theorem thm_d08_checked_bridge_complete_iff (ty : D08IntTy) (p : PNat) :
    (natToD08Checked ty p).isSome = true ↔ p.toNat ≤ d08MaxVal ty := by
  unfold natToD08Checked
  split <;> simp [*]

/-- Negative control: overflowing `Nat` values fail closed (`none`) across `Int8`, `UInt8`, `Int64`, `UInt64`! -/
theorem thm_d08_bridge_overflow_rejected_negative :
    natToD08Checked .i8 (PNat.ofNat 128) = none ∧
    natToD08Checked .u8 (PNat.ofNat 256) = none ∧
    natToD08Checked .i64 (PNat.ofNat (d08MaxVal .i64 + 1)) = none ∧
    natToD08Checked .u64 (PNat.ofNat (d08MaxVal .u64 + 1)) = none ∧
    natToD08Checked .i8 (PNat.ofNat 127) = some 127 ∧
    natToD08Checked .u8 (PNat.ofNat 255) = some 255 := by
  simp only [natToD08Checked, thm_pnat_toNat_ofNat_id, d08MaxVal]
  decide

/-- Negative control (Unboundedness vs Fixed-Width Crossing):
    for EVERY D-08 machine integer type `ty`, there exists an unbounded `Nat` (`d08MaxVal ty + 1`)
    that overflows `ty` — proving unchecked `Nat -> Int` coercion is universally UNSOUND! -/
theorem thm_d08_unbounded_crossing_requires_evidence (ty : D08IntTy) :
    ∃ p : PNat, p.toNat = d08MaxVal ty + 1 ∧ natToD08Checked ty p = none := by
  refine ⟨PNat.ofNat (d08MaxVal ty + 1), thm_pnat_toNat_ofNat_id _, ?_⟩
  unfold natToD08Checked
  rw [thm_pnat_toNat_ofNat_id]
  have h : ¬(d08MaxVal ty + 1 ≤ d08MaxVal ty) := by omega
  simp [h]

/-- Exact Soundness of `DepP3NatBridge.sym_ub_satisfies_target` across ALL 8×8 `(SymUbTag, D08IntTy)` pairs! -/
theorem thm_d08_sym_ub_hierarchy_sound (sym : SymUbTag) (ty : D08IntTy) :
    symUbSatisfiesTarget sym ty = true ↔ symUbMax sym ≤ d08MaxVal ty := by
  cases sym <;> cases ty <;> decide

/-- Negative control: `INT64_MAX` bound does NOT satisfy `Int32` or `UInt32` crossing! -/
theorem thm_d08_i64_max_not_fit_i32_negative :
    symUbSatisfiesTarget .symI64 .i32 = false ∧ symUbSatisfiesTarget .symI64 .u32 = false := by
  decide

-- =========================================================================
-- 10. Layer-3 P3: `Fin[N]` Bounds Invariant & Replayable Omitted-Branch
--     Elimination (`dep_p3_exec.taut`, `dep_p3_prelude.taut`)
-- =========================================================================

/-- Bounded natural index `Fin[N]` carrying explicit proof `val < n`. -/
structure PFin (n : Nat) where
  val   : Nat
  isLt  : val < n

def PFin.elim0 {R : Type} (f : PFin 0) : R :=
  False.elim (Nat.not_lt_zero f.val f.isLt)

/-- Replayable `Eq.rec` + `Fin.elim0` witness mirroring `dep_p3_exec.taut` (`p3_omit_*_FinEq0`). -/
def PFin.elimEqZero {R : Type} {n : Nat} (h : n = 0) (f : PFin n) : R :=
  PFin.elim0 (h ▸ f)

def PFin.succLift {n : Nat} (f : PFin n) : PFin (n + 1) :=
  ⟨f.val, Nat.lt_succ_of_lt f.isLt⟩

def PFin.weaken {n m : Nat} (hle : n ≤ m) (f : PFin n) : PFin m :=
  ⟨f.val, Nat.lt_of_lt_of_le f.isLt hle⟩

/-- Exact mirror of `exec_omitted_match` Case A (`Fin[N]` branch omission gate). -/
def execOmitFinCheck (coveredMk : Bool) (nVal : Option Nat) (hasZeroHyp : Bool) : Bool :=
  if coveredMk then true
  else match nVal with
    | some 0 => true
    | _ => hasZeroHyp

/-- Exact mirror of `p3_prove_nat_ne_false` index disjointness check (Case B indexed families). -/
def natIdxDisjoint (ctorIdx scrutIdx : Nat) : Bool :=
  decide (ctorIdx ≠ scrutIdx)

theorem thm_pfin_bounds_invariant (n : Nat) (f : PFin n) : f.val < n := f.isLt

theorem thm_pfin_zero_empty (f : PFin 0) : False :=
  Nat.not_lt_zero f.val f.isLt

theorem thm_pfin_elim0_any_target (R : Type) (f : PFin 0) : Nonempty R :=
  ⟨PFin.elim0 f⟩

theorem thm_pfin_elim_eq_zero_transport (R : Type) (n : Nat) (h : n = 0) (f : PFin n) : Nonempty R :=
  ⟨PFin.elimEqZero h f⟩

theorem thm_pfin_pos_inhabited (n : Nat) (h : n > 0) : Nonempty (PFin n) :=
  ⟨⟨0, h⟩⟩

/-- NEGATIVE CONTROL (`Fin[1]` non-empty rejection):
    `Fin[1]` IS inhabited (`0 < 1`), so omitting `Fin.mk` on `Fin[1]` MUST be rejected fail-closed! -/
theorem thm_pfin_1_inhabited_rejects_omission_negative :
    Nonempty (PFin 1) ∧ ¬(PFin 1 → False) ∧ execOmitFinCheck false (some 1) false = false := by
  refine ⟨⟨⟨0, by decide⟩⟩, ?_, rfl⟩
  intro h
  exact h ⟨0, by decide⟩

/-- Negative control: for EVERY positive `k + 1`, `Fin[k + 1]` is inhabited and omission fails closed! -/
theorem thm_pfin_succ_n_rejects_omission_negative (k : Nat) :
    ¬(PFin (k + 1) → False) ∧ execOmitFinCheck false (some (k + 1)) false = false := by
  refine ⟨fun h => h ⟨0, Nat.zero_lt_succ k⟩, rfl⟩

/-- Negative control: symbolic `Fin[n]` without a `n == 0` hypothesis fails closed! -/
theorem thm_pfin_symbolic_without_zero_hyp_rejected_negative :
    execOmitFinCheck false none false = false ∧ ∃ n : Nat, Nonempty (PFin n) :=
  ⟨rfl, 1, ⟨⟨0, by decide⟩⟩⟩

theorem thm_pfin_covered_mk_always_accepted (nOpt : Option Nat) (hasH : Bool) :
    execOmitFinCheck true nOpt hasH = true := rfl

theorem thm_pfin_zero_or_hyp_accepted :
    execOmitFinCheck false (some 0) false = true ∧
    execOmitFinCheck false none true = true := ⟨rfl, rfl⟩

theorem thm_pfin_eq_iff_val_eq (n : Nat) (x y : PFin n) :
    x = y ↔ x.val = y.val := by
  cases x; cases y
  constructor
  · intro h; injection h
  · intro h; simp only at h; subst h; rfl

theorem thm_pfin_1_subsingleton (x y : PFin 1) : x = y := by
  rw [thm_pfin_eq_iff_val_eq]
  have hx := x.isLt
  have hy := y.isLt
  omega

theorem thm_pfin_succ_lift_preserves_val (n : Nat) (f : PFin n) :
    f.succLift.val = f.val ∧ f.succLift.val < n + 1 :=
  ⟨rfl, f.succLift.isLt⟩

theorem thm_pfin_weaken_bound_preserves_val (n m : Nat) (hle : n ≤ m) (f : PFin n) :
    (f.weaken hle).val = f.val ∧ (f.weaken hle).val < m :=
  ⟨rfl, (f.weaken hle).isLt⟩

/-- Exact `Fin[N]` → D-08 bridge theorem: whenever `n ≤ d08MaxVal ty`, every `f : Fin[n]`
    crosses cleanly to D-08 `ty` via `natToD08Checked` with zero overflow! -/
theorem thm_pfin_bridge_to_d08_safe (ty : D08IntTy) (n : Nat) (hle : n ≤ d08MaxVal ty) (f : PFin n) :
    f.val < d08MaxVal ty ∧ natToD08Checked ty (PNat.ofNat f.val) = some (f.val : Int) := by
  have hlt : f.val < d08MaxVal ty := Nat.lt_of_lt_of_le f.isLt hle
  refine ⟨hlt, ?_⟩
  unfold natToD08Checked
  rw [thm_pnat_toNat_ofNat_id]
  have hle' : f.val ≤ d08MaxVal ty := Nat.le_of_lt hlt
  simp [hle']

/-- Replayable indexed-family witness: `0 = k + 1 → False` (omitting `VNil` on `Vec[T, k+1]`). -/
theorem thm_idx_family_zero_vs_succ_impossible (k : Nat) (h : 0 = k + 1) : False :=
  Nat.noConfusion h

/-- Replayable indexed-family witness: `k + 1 = 0 → False` (omitting `VCons` on `Vec[T, 0]`). -/
theorem thm_idx_family_succ_vs_zero_impossible (k : Nat) (h : k + 1 = 0) : False :=
  Nat.noConfusion h

theorem thm_idx_family_succ_peel_sound (a b : Nat) (h : a + 1 = b + 1) : a = b := by
  omega

theorem thm_idx_family_offset_shift_impossible (k d : Nat) (hd : d ≥ 1) : k ≠ k + d := by
  omega

/-- Negative control: a constructor whose return index equals the scrutinee index `k` is reachable
    (`natIdxDisjoint k k = false`) and MUST NOT be omitted! -/
theorem thm_idx_family_reachable_ctor_rejected_negative (k : Nat) :
    natIdxDisjoint k k = false := by
  simp [natIdxDisjoint]

/-- Indexed-family omitted-branch exhaustiveness soundness:
    if every constructor `c ∉ covered` has return index `ctorIdx c ≠ scrutIdx`, then ANY value
    whose constructor `c` satisfies `ctorIdx c = scrutIdx` MUST be in `covered`! -/
theorem thm_idx_family_omitted_exhaustiveness_sound {C : Type} [DecidableEq C]
    (covered : List C) (ctorIdx : C → Nat) (scrutIdx : Nat)
    (homit : ∀ c, c ∉ covered → natIdxDisjoint (ctorIdx c) scrutIdx = true)
    (c : C) (hmatch : ctorIdx c = scrutIdx) : c ∈ covered := by
  by_cases hc : c ∈ covered
  · exact hc
  · have hdisj := homit c hc
    unfold natIdxDisjoint at hdisj
    have hne : ctorIdx c ≠ scrutIdx := of_decide_eq_true hdisj
    exact absurd hmatch hne

-- =========================================================================
-- 11. Layer-3 P2: `calc { ... }` Equality-Chain Transitivity & Strict
--     IEEE-754 `==` Non-Reflexivity on `NaN` (`proof_steps.taut`, `proof_steps_solvers.taut`)
-- =========================================================================

inductive CalcOp where
  | opEq | opLt | opLe | opNe
  deriving DecidableEq

structure CalcEdge (α : Type) where
  lhs : α
  rhs : α
  op  : CalcOp
  deriving DecidableEq

inductive CalcCheckOutcome where
  | ok
  | errEmpty
  | errNonEqEdge (idx : Nat)
  | errFailedEdge (idx : Nat)
  deriving DecidableEq

/-- Exact executable checker for `calc` chains mirroring `p2_check_calc_edges` (`proof_steps.taut`). -/
def checkCalcEdgesAux {α : Type} (edgeValid : α → α → Bool) :
    Nat → List (CalcEdge α) → CalcCheckOutcome
  | _, [] => .ok
  | idx, e :: es =>
    if e.op != .opEq then .errNonEqEdge idx
    else if !edgeValid e.lhs e.rhs then .errFailedEdge idx
    else checkCalcEdgesAux edgeValid (idx + 1) es

def checkCalcChain {α : Type} (edgeValid : α → α → Bool) (edges : List (CalcEdge α)) : CalcCheckOutcome :=
  if edges.isEmpty then .errEmpty else checkCalcEdgesAux edgeValid 0 edges

/-- Connected chain predicate: every adjacent edge shares its endpoint (`e_i.rhs = e_{i+1}.lhs`),
    with overall chain endpoints `(first, last)`. -/
inductive CalcConnected {α : Type} (R : α → α → Prop) : α → α → List (CalcEdge α) → Prop where
  | single {a b : α} : R a b → CalcConnected R a b [{ lhs := a, rhs := b, op := .opEq }]
  | cons {a b c : α} {rest : List (CalcEdge α)} :
      R a b → CalcConnected R b c rest →
      CalcConnected R a c ({ lhs := a, rhs := b, op := .opEq } :: rest)

/-- Type compatibility gate mirroring `p2_check_calc_edge_types`. -/
inductive CalcTyKind where
  | cInt | cFloat32 | cFloat64 | cBool | cEnum (n : String) | cRecord (n : String)
  deriving DecidableEq

def calcEdgeTypesCompatible (lt rt : CalcTyKind) : Bool :=
  decide (lt = rt)

/-- Exact IEEE-754 binary64 semantic value model separating `NaN` payloads, signed zeros,
    `±Inf`, and ordered non-zero finite magnitudes. -/
inductive Ieee64Val where
  | nan (payload : Nat)
  | negInf
  | negFin (mag : Nat) (hpos : mag > 0)
  | negZero
  | posZero
  | posFin (mag : Nat) (hpos : mag > 0)
  | posInf
  deriving DecidableEq

def Ieee64Val.isNonNaN : Ieee64Val → Bool
  | .nan _ => false
  | _ => true

def Ieee64Val.isNegSign : Ieee64Val → Bool
  | .negInf | .negFin _ _ | .negZero => true
  | _ => false

/-- Exact IEEE-754 `==` predicate (`NaN == x = false`, `+0.0 == -0.0 = true`). -/
def ieee64Eq (a b : Ieee64Val) : Bool :=
  match a, b with
  | .nan _, _ | _, .nan _ => false
  | .posZero, .posZero | .negZero, .negZero | .posZero, .negZero | .negZero, .posZero => true
  | .posInf, .posInf | .negInf, .negInf => true
  | .posFin ma _, .posFin mb _ => decide (ma = mb)
  | .negFin ma _, .negFin mb _ => decide (ma = mb)
  | _, _ => false

/-- Exact mirror of `L0Verifier.p2_check_refl_sound` (`D-80` IEEE-754 reflexivity gate). -/
def rflAllowedGate (isFloat isKnownNonNaN isNonEqPartialEq : Bool) : Bool :=
  (!isFloat || isKnownNonNaN) && !isNonEqPartialEq

/-- Core `calc` General Transitive Relation Soundness Theorem (arbitrary chain length `n ≥ 1`). -/
theorem thm_calc_rel_chain_transitive {α : Type} (R : α → α → Prop)
    (htrans : ∀ x y z, R x y → R y z → R x z)
    {a b : α} {edges : List (CalcEdge α)}
    (hc : CalcConnected R a b edges) : R a b := by
  induction hc with
  | single h => exact h
  | cons hab _ ih => exact htrans _ _ _ hab ih

/-- Core `calc` Equality-Chain Transitivity Theorem (`a_0 == a_1 == ... == a_n → a_0 = a_n`). -/
theorem thm_calc_eq_chain_transitive {α : Type} {a b : α} {edges : List (CalcEdge α)}
    (hc : CalcConnected Eq a b edges) : a = b :=
  thm_calc_rel_chain_transitive Eq (fun _ _ _ h1 h2 => h1.trans h2) hc

theorem thm_calc_two_chains_compose {α : Type} {a b c : α} {e1 e2 : List (CalcEdge α)}
    (h1 : CalcConnected Eq a b e1) (h2 : CalcConnected Eq b c e2) : a = c :=
  (thm_calc_eq_chain_transitive h1).trans (thm_calc_eq_chain_transitive h2)

/-- Negative control: empty `calc { }` block is strictly rejected! -/
theorem thm_calc_empty_chain_rejected_negative {α : Type} (ev : α → α → Bool) :
    checkCalcChain ev [] = .errEmpty := rfl

/-- Negative control: non-`==` operator (`<`, `<=`, `!=`) in v1 `calc` is strictly rejected with edge index! -/
theorem thm_calc_non_eq_edge_rejected_negative :
    let ev : Int → Int → Bool := fun a b => a == b
    checkCalcChain ev [{ lhs := 1, rhs := 2, op := .opLt }] = .errNonEqEdge 0 ∧
    checkCalcChain ev [{ lhs := 1, rhs := 1, op := .opEq }, { lhs := 1, rhs := 2, op := .opLe }] = .errNonEqEdge 1 ∧
    checkCalcChain ev [{ lhs := 1, rhs := 2, op := .opNe }] = .errNonEqEdge 0 := by
  decide

/-- Exact failing-edge localization: if edge 0 succeeds and edge 1 fails, `checkCalcChain` reports `.errFailedEdge 1`. -/
theorem thm_calc_failing_edge_localized :
    let ev : Int → Int → Bool := fun a b => a == b
    checkCalcChain ev [{ lhs := 3, rhs := 3, op := .opEq }, { lhs := 3, rhs := 4, op := .opEq }] = .errFailedEdge 1 ∧
    checkCalcChain ev [{ lhs := 3, rhs := 3, op := .opEq }, { lhs := 3, rhs := 3, op := .opEq }] = .ok := by
  decide

/-- Negative control: incompatible types in a `calc` edge (`Int vs Float64`, `Float32 vs Float64`,
    mismatched enums/records) fail closed! -/
theorem thm_calc_edge_type_mismatch_rejected_negative :
    calcEdgeTypesCompatible .cInt .cFloat64 = false ∧
    calcEdgeTypesCompatible .cFloat32 .cFloat64 = false ∧
    calcEdgeTypesCompatible (.cEnum "A") (.cEnum "B") = false ∧
    calcEdgeTypesCompatible (.cRecord "R1") (.cRecord "R2") = false := by
  decide

/-- STRICT IEEE-754 `==` NON-REFLEXIVITY ON `NaN`: `NaN == NaN` is FALSE (`¬∀ x, x == x`)! -/
theorem thm_ieee64_eq_nan_irrefl (p q : Nat) :
    ieee64Eq (.nan p) (.nan q) = false ∧ ¬(∀ x : Ieee64Val, ieee64Eq x x = true) := by
  refine ⟨rfl, ?_⟩
  intro hall
  have h := hall (.nan 0)
  cases h

theorem thm_ieee64_eq_nan_left_false (p : Nat) (b : Ieee64Val) :
    ieee64Eq (.nan p) b = false := by
  cases b <;> rfl

theorem thm_ieee64_eq_nan_right_false (a : Ieee64Val) (p : Nat) :
    ieee64Eq a (.nan p) = false := by
  cases a <;> rfl

/-- Exact Reflexivity Characterization: `ieee64Eq x x = true ↔ x.isNonNaN = true`! -/
theorem thm_ieee64_eq_refl_iff_non_nan (x : Ieee64Val) :
    ieee64Eq x x = true ↔ x.isNonNaN = true := by
  cases x <;> simp [ieee64Eq, Ieee64Val.isNonNaN]

theorem thm_ieee64_eq_symm (a b : Ieee64Val) :
    ieee64Eq a b = ieee64Eq b a := by
  cases a <;> cases b <;> simp [ieee64Eq]
  · constructor <;> exact Eq.symm
  · constructor <;> exact Eq.symm

theorem thm_ieee64_eq_trans (a b c : Ieee64Val)
    (hab : ieee64Eq a b = true) (hbc : ieee64Eq b c = true) :
    ieee64Eq a c = true := by
  cases a <;> cases b <;> cases c <;> simp [ieee64Eq] at hab hbc ⊢ <;> omega

theorem thm_ieee64_eq_signed_zeros_true :
    ieee64Eq .posZero .negZero = true ∧ ieee64Eq .negZero .posZero = true :=
  ⟨rfl, rfl⟩

/-- Negative control: IEEE-754 `==` is NOT Leibniz substitutivity (`+0.0 == -0.0` yet opposite sign bits)! -/
theorem thm_ieee64_eq_not_leibniz_counterexample :
    ieee64Eq .posZero .negZero = true ∧
    Ieee64Val.posZero.isNegSign = false ∧
    Ieee64Val.negZero.isNegSign = true ∧
    Ieee64Val.posZero.isNegSign ≠ Ieee64Val.negZero.isNegSign := by
  decide

/-- NEGATIVE CONTROL (`D-80` `rfl()` Gate):
    `rfl()` on arbitrary unconstrained IEEE-754 float `==` MUST be rejected fail-closed! -/
theorem thm_rfl_gate_rejects_unconstrained_float_negative (nonEq : Bool) :
    rflAllowedGate true false nonEq = false := by
  cases nonEq <;> rfl

/-- Negative control: non-`Eq` `PartialEq` type parameters also reject `rfl()` fail-closed! -/
theorem thm_rfl_gate_rejects_non_eq_partial_eq_negative (isFlt isNN : Bool) :
    rflAllowedGate isFlt isNN true = false := by
  cases isFlt <;> cases isNN <;> rfl

/-- Positive soundness: when `x` is proved non-NaN (`Finite[Float]` / `!x.is_nan()`), `rfl()` is sound! -/
theorem thm_rfl_gate_accepts_proved_non_nan_float (x : Ieee64Val) (hnn : x.isNonNaN = true) :
    rflAllowedGate true true false = true ∧ ieee64Eq x x = true :=
  ⟨rfl, (thm_ieee64_eq_refl_iff_non_nan x).mpr hnn⟩

theorem thm_rfl_gate_accepts_int_and_nat (x : Int) (n : PNat) :
    rflAllowedGate false false false = true ∧ x = x ∧ n = n :=
  ⟨rfl, rfl, rfl⟩

/-- End-to-end IEEE-754 `calc` chain soundness:
    if a non-empty connected `calc` chain satisfies `ieee64Eq` on every edge, then
    `ieee64Eq first last = true` AND BOTH endpoints are proved `NonNaN` (no `NaN` can slip into a valid chain)! -/
theorem thm_calc_ieee64_chain_sound_and_non_nan {a b : Ieee64Val} {edges : List (CalcEdge Ieee64Val)}
    (hc : CalcConnected (fun x y => ieee64Eq x y = true) a b edges) :
    ieee64Eq a b = true ∧ a.isNonNaN = true ∧ b.isNonNaN = true := by
  have hab : ieee64Eq a b = true := thm_calc_rel_chain_transitive _ thm_ieee64_eq_trans hc
  refine ⟨hab, ?_, ?_⟩
  · cases a <;> first | rfl | (rw [thm_ieee64_eq_nan_left_false] at hab; cases hab)
  · cases b <;> first | rfl | (rw [thm_ieee64_eq_nan_right_false] at hab; cases hab)

-- =========================================================================
-- Mandatory `#print axioms` Audit for ALL 105 New Layer-3 P1–P5a Theorems
-- =========================================================================
#print axioms thm_taint_join_comm
#print axioms thm_taint_join_assoc
#print axioms thm_taint_join_idem
#print axioms thm_taint_clean_identity
#print axioms thm_taint_tainted_absorbing
#print axioms thm_taint_le_refl
#print axioms thm_taint_le_antisymm
#print axioms thm_taint_le_trans
#print axioms thm_taint_join_lub
#print axioms thm_taint_join_monotone
#print axioms thm_sorry_taint_one_hop
#print axioms thm_sorry_taint_iter_monotone
#print axioms thm_sorry_taint_multi_hop_star
#print axioms thm_sorry_taint_iter_sound
#print axioms thm_sorry_clean_direct_implies_all_clean
#print axioms thm_sorry_blocks_cache_insert
#print axioms thm_sorry_warm_cache_invalidated_on_upstream_taint
#print axioms thm_sorry_cold_warm_parity_tainted
#print axioms thm_sorry_blocks_trap_elision_and_forces_may_trap
#print axioms thm_sorry_3hop_chain_blocks_root_elision_counterexample
#print axioms thm_sorry_blocks_proved_clean_and_dep_certs
#print axioms thm_sorry_forged_receipt_negative_controls
#print axioms thm_dep_seal_rejects_bindings_without_sha
#print axioms thm_dep_seal_rejects_sha_without_bindings
#print axioms thm_dep_seal_rejects_sha_with_empty_bindings
#print axioms thm_dep_seal_rejects_malformed_hex_sha
#print axioms thm_dep_seal_rejects_digest_mismatch
#print axioms thm_dep_seal_accepts_iff_all_guards_hold
#print axioms thm_dep_entry_rejects_zero_decl_count
#print axioms thm_dep_entry_rejects_blank_decl_or_goal
#print axioms thm_dep_bindings_rejects_duplicate_decl
#print axioms thm_dep_certs_length_mismatch_rejected
#print axioms thm_bitflip_strictly_changes_payload
#print axioms thm_bitflip_involutive
#print axioms thm_sha256_1bit_flip_invalidates_seal
#print axioms thm_goal_mutation_invalidates_seal
#print axioms thm_replay_requires_every_used_dep
#print axioms thm_replay_missing_dep_lemma_rejected_negative
#print axioms thm_replay_complete_deps_accepted
#print axioms thm_lean_pkg_forbids_nonstandard_axiom_negative
#print axioms thm_lean_pkg_proved_clean_rejects_any_axiom_negative
#print axioms thm_lean_pkg_omitted_top_axiom_rejected_negative
#print axioms thm_pnat_zero_ne_succ
#print axioms thm_pnat_succ_inj
#print axioms thm_pnat_toNat_ofNat_id
#print axioms thm_pnat_ofNat_toNat_id
#print axioms thm_pnat_sub_zero_one_eq_zero
#print axioms thm_pnat_sub_zero_left
#print axioms thm_pnat_sub_zero_right
#print axioms thm_pnat_toNat_add
#print axioms thm_pnat_toNat_sub
#print axioms thm_pnat_sub_self_zero
#print axioms thm_pnat_sub_eq_zero_of_le
#print axioms thm_pnat_sub_add_cancel_of_ge
#print axioms thm_pnat_always_nonneg_int
#print axioms thm_pnat_never_neg_one_negative
#print axioms thm_pnat_unguarded_sub1_nondecreasing_counterexample
#print axioms thm_pnat_guarded_sub_strictly_decreases
#print axioms thm_d08_checked_bridge_sound
#print axioms thm_d08_checked_bridge_complete_iff
#print axioms thm_d08_bridge_overflow_rejected_negative
#print axioms thm_d08_unbounded_crossing_requires_evidence
#print axioms thm_d08_sym_ub_hierarchy_sound
#print axioms thm_d08_i64_max_not_fit_i32_negative
#print axioms thm_pfin_bounds_invariant
#print axioms thm_pfin_zero_empty
#print axioms thm_pfin_elim0_any_target
#print axioms thm_pfin_elim_eq_zero_transport
#print axioms thm_pfin_pos_inhabited
#print axioms thm_pfin_1_inhabited_rejects_omission_negative
#print axioms thm_pfin_succ_n_rejects_omission_negative
#print axioms thm_pfin_symbolic_without_zero_hyp_rejected_negative
#print axioms thm_pfin_covered_mk_always_accepted
#print axioms thm_pfin_zero_or_hyp_accepted
#print axioms thm_pfin_eq_iff_val_eq
#print axioms thm_pfin_1_subsingleton
#print axioms thm_pfin_succ_lift_preserves_val
#print axioms thm_pfin_weaken_bound_preserves_val
#print axioms thm_pfin_bridge_to_d08_safe
#print axioms thm_idx_family_zero_vs_succ_impossible
#print axioms thm_idx_family_succ_vs_zero_impossible
#print axioms thm_idx_family_succ_peel_sound
#print axioms thm_idx_family_offset_shift_impossible
#print axioms thm_idx_family_reachable_ctor_rejected_negative
#print axioms thm_idx_family_omitted_exhaustiveness_sound
#print axioms thm_calc_rel_chain_transitive
#print axioms thm_calc_eq_chain_transitive
#print axioms thm_calc_two_chains_compose
#print axioms thm_calc_empty_chain_rejected_negative
#print axioms thm_calc_non_eq_edge_rejected_negative
#print axioms thm_calc_failing_edge_localized
#print axioms thm_calc_edge_type_mismatch_rejected_negative
#print axioms thm_ieee64_eq_nan_irrefl
#print axioms thm_ieee64_eq_nan_left_false
#print axioms thm_ieee64_eq_nan_right_false
#print axioms thm_ieee64_eq_refl_iff_non_nan
#print axioms thm_ieee64_eq_symm
#print axioms thm_ieee64_eq_trans
#print axioms thm_ieee64_eq_signed_zeros_true
#print axioms thm_ieee64_eq_not_leibniz_counterexample
#print axioms thm_rfl_gate_rejects_unconstrained_float_negative
#print axioms thm_rfl_gate_rejects_non_eq_partial_eq_negative
#print axioms thm_rfl_gate_accepts_proved_non_nan_float
#print axioms thm_rfl_gate_accepts_int_and_nat
#print axioms thm_calc_ieee64_chain_sound_and_non_nan

end TautKernelMetatheory

open TautKernelMetatheory
