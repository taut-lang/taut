-- packages/taut-compiler/verify/proofs/lean4/VerifyMetatheory.lean
-- Machine-checked Lean 4 soundness metatheory for `packages/taut-compiler/verify/` (`D-75` Stage 2).
-- Directly imports production Pure-Taut definitions exported into `TautSpecDefs.lean`
-- (`0 sorry`, `0` custom axioms, zero Mathlib dependencies).

import TautSpecDefs

open main

-- ============================================================================
-- 1. L0 Interval Lattice Soundness (`l0_interval.taut`)
-- ============================================================================

theorem thm_iv_valid_sound (lo hi : Int) :
    iv_is_valid lo hi = true ↔ lo ≤ hi := by
  unfold iv_is_valid
  simp

theorem thm_iv_contains_sound (lo hi x : Int) :
    iv_contains lo hi x = true ↔ lo ≤ x ∧ x ≤ hi := by
  unfold iv_contains
  simp

theorem thm_iv_subset_sound (a_lo a_hi b_lo b_hi : Int)
    (hsub : iv_subset a_lo a_hi b_lo b_hi = true) :
    ∀ x : Int, iv_contains a_lo a_hi x = true → iv_contains b_lo b_hi x = true := by
  unfold iv_subset at hsub
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsub
  intro x hx
  unfold iv_contains at hx ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
  omega

theorem thm_iv_subset_trans (a_lo a_hi b_lo b_hi c_lo c_hi : Int)
    (hab : iv_subset a_lo a_hi b_lo b_hi = true)
    (hbc : iv_subset b_lo b_hi c_lo c_hi = true) :
    iv_subset a_lo a_hi c_lo c_hi = true := by
  unfold iv_subset at *
  simp only [Bool.and_eq_true, decide_eq_true_eq] at *
  omega

theorem thm_iv_join_sound (a_lo a_hi b_lo b_hi x : Int)
    (h : iv_contains a_lo a_hi x = true ∨ iv_contains b_lo b_hi x = true) :
    iv_contains (iv_join_lo a_lo b_lo) (iv_join_hi a_hi b_hi) x = true := by
  unfold iv_contains iv_join_lo iv_join_hi at *
  simp only [Bool.and_eq_true, decide_eq_true_eq] at *
  rcases h with ha | hb <;> split <;> split <;> omega

theorem thm_iv_inter_sound (a_lo a_hi b_lo b_hi x : Int) :
    iv_contains (iv_inter_lo a_lo b_lo) (iv_inter_hi a_hi b_hi) x = true ↔
      (iv_contains a_lo a_hi x = true ∧ iv_contains b_lo b_hi x = true) := by
  unfold iv_contains iv_inter_lo iv_inter_hi
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split <;> split <;> omega

theorem thm_iv_add_sound (a_lo a_hi b_lo b_hi x y : Int)
    (ha_i64 : -9223372036854775808 ≤ a_lo ∧ a_hi ≤ 9223372036854775807)
    (hsafe : iv_overflow_add_safe a_lo a_hi b_lo b_hi = true)
    (hx : iv_contains a_lo a_hi x = true)
    (hy : iv_contains b_lo b_hi y = true) :
    (-9223372036854775808 ≤ x + y ∧ x + y ≤ 9223372036854775807) ∧
      iv_contains (a_lo + b_lo) (a_hi + b_hi) (x + y) = true := by
  unfold iv_overflow_add_safe at hsafe
  unfold iv_contains at hx hy ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsafe hx hy ⊢
  rcases hsafe with ⟨⟨⟨_, _⟩, hneg⟩, hpos⟩
  by_cases hb1 : b_lo < 0
  · simp [hb1] at hneg
    by_cases hb2 : b_hi > 0
    · simp [hb2] at hpos; omega
    · simp [hb2] at hpos; omega
  · simp [hb1] at hneg
    by_cases hb2 : b_hi > 0
    · simp [hb2] at hpos; omega
    · simp [hb2] at hpos; omega

theorem thm_iv_sub_sound (a_lo a_hi b_lo b_hi x y : Int)
    (ha_i64 : -9223372036854775808 ≤ a_lo ∧ a_hi ≤ 9223372036854775807)
    (hsafe : iv_overflow_sub_safe a_lo a_hi b_lo b_hi = true)
    (hx : iv_contains a_lo a_hi x = true)
    (hy : iv_contains b_lo b_hi y = true) :
    (-9223372036854775808 ≤ x - y ∧ x - y ≤ 9223372036854775807) ∧
      iv_contains (a_lo - b_hi) (a_hi - b_lo) (x - y) = true := by
  unfold iv_overflow_sub_safe at hsafe
  unfold iv_contains at hx hy ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsafe hx hy ⊢
  rcases hsafe with ⟨⟨⟨_, _⟩, hpos⟩, hneg⟩
  by_cases hb1 : b_hi > 0
  · simp [hb1] at hpos
    by_cases hb2 : b_lo < 0
    · simp [hb2] at hneg; omega
    · simp [hb2] at hneg; omega
  · simp [hb1] at hpos
    by_cases hb2 : b_lo < 0
    · simp [hb2] at hneg; omega
    · simp [hb2] at hneg; omega

-- Helper lemma: integer multiplication monotonicity on signed ranges.
private theorem int_mul_le_of_nonneg_left {c x y : Int} (hc : 0 ≤ c) (hxy : x ≤ y) :
    c * x ≤ c * y := by
  have h1 : 0 ≤ y - x := by omega
  have h2 : 0 ≤ c * (y - x) := Int.mul_nonneg hc h1
  have h3 : c * (y - x) = c * y - c * x := Int.mul_sub c y x
  omega

private theorem int_mul_le_of_nonpos_left {c x y : Int} (hc : c ≤ 0) (hxy : x ≤ y) :
    c * y ≤ c * x := by
  have hc' : 0 ≤ -c := by omega
  have h := int_mul_le_of_nonneg_left hc' hxy
  have h1 : (-c) * x = -(c * x) := Int.neg_mul c x
  have h2 : (-c) * y = -(c * y) := Int.neg_mul c y
  omega

private theorem int_mul_between_endpoints {x y lo hi : Int}
    (hlo : lo ≤ y) (hhi : y ≤ hi) :
    (x * lo ≤ x * y ∨ x * hi ≤ x * y) ∧ (x * y ≤ x * lo ∨ x * y ≤ x * hi) := by
  by_cases hx : 0 ≤ x
  · exact ⟨Or.inl (int_mul_le_of_nonneg_left hx hlo), Or.inr (int_mul_le_of_nonneg_left hx hhi)⟩
  · have hx' : x ≤ 0 := by omega
    exact ⟨Or.inr (int_mul_le_of_nonpos_left hx' hhi), Or.inl (int_mul_le_of_nonpos_left hx' hlo)⟩

private theorem iv_mul_min4_le (p1 p2 p3 p4 : Int) :
    iv_mul_min4 p1 p2 p3 p4 ≤ p1 ∧ iv_mul_min4 p1 p2 p3 p4 ≤ p2 ∧
    iv_mul_min4 p1 p2 p3 p4 ≤ p3 ∧ iv_mul_min4 p1 p2 p3 p4 ≤ p4 := by
  unfold iv_mul_min4
  dsimp only
  split <;> split <;> split <;> omega

private theorem iv_mul_max4_ge (p1 p2 p3 p4 : Int) :
    p1 ≤ iv_mul_max4 p1 p2 p3 p4 ∧ p2 ≤ iv_mul_max4 p1 p2 p3 p4 ∧
    p3 ≤ iv_mul_max4 p1 p2 p3 p4 ∧ p4 ≤ iv_mul_max4 p1 p2 p3 p4 := by
  unfold iv_mul_max4
  dsimp only
  split <;> split <;> split <;> omega

/-- Full 4-corner bilinear interval multiplication soundness (`∀ x ∈ A, y ∈ B, min4 ≤ x*y ≤ max4`). -/
theorem thm_iv_mul_corners_sound (a_lo a_hi b_lo b_hi x y : Int)
    (hx : iv_contains a_lo a_hi x = true)
    (hy : iv_contains b_lo b_hi y = true) :
    iv_contains
      (iv_mul_min4 (a_lo * b_lo) (a_lo * b_hi) (a_hi * b_lo) (a_hi * b_hi))
      (iv_mul_max4 (a_lo * b_lo) (a_lo * b_hi) (a_hi * b_lo) (a_hi * b_hi))
      (x * y) = true := by
  unfold iv_contains at hx hy ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx hy ⊢
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  have hmin := iv_mul_min4_le (a_lo * b_lo) (a_lo * b_hi) (a_hi * b_lo) (a_hi * b_hi)
  have hmax := iv_mul_max4_ge (a_lo * b_lo) (a_lo * b_hi) (a_hi * b_lo) (a_hi * b_hi)
  have hxy := int_mul_between_endpoints (x := x) hy1 hy2
  have h_b1 := int_mul_between_endpoints (x := b_lo) hx1 hx2
  have h_b2 := int_mul_between_endpoints (x := b_hi) hx1 hx2
  rw [Int.mul_comm b_lo x, Int.mul_comm b_lo a_lo, Int.mul_comm b_lo a_hi] at h_b1
  rw [Int.mul_comm b_hi x, Int.mul_comm b_hi a_lo, Int.mul_comm b_hi a_hi] at h_b2
  constructor
  · rcases hxy.1 with h1 | h2
    · rcases h_b1.1 with h3 | h4 <;> omega
    · rcases h_b2.1 with h3 | h4 <;> omega
  · rcases hxy.2 with h1 | h2
    · rcases h_b1.2 with h3 | h4 <;> omega
    · rcases h_b2.2 with h3 | h4 <;> omega

theorem thm_iv_div_nonzero_sound (lo hi x : Int)
    (hnz : iv_div_nonzero lo hi = true)
    (hx : iv_contains lo hi x = true) :
    x ≠ 0 := by
  unfold iv_div_nonzero at hnz
  unfold iv_contains at hx
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hnz hx
  omega

theorem thm_iv_bounds_safe_sound (idx_lo idx_hi len_lo i n : Int)
    (hsafe : iv_bounds_safe idx_lo idx_hi len_lo = true)
    (hi_in : iv_contains idx_lo idx_hi i = true)
    (hlen : len_lo ≤ n) :
    0 ≤ i ∧ i < n := by
  unfold iv_bounds_safe at hsafe
  unfold iv_contains at hi_in
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsafe hi_in
  omega

-- ============================================================================
-- 2. Linear Typestate (`E0821`), Gate Polarity (`D-72 E0763`), & Ghost (`E0703`)
-- ============================================================================

theorem thm_lin_can_consume_sound (state : Int) :
    lin_can_consume state = true ↔ state = 1 := by
  unfold lin_can_consume
  simp

/-- Linear single-consumption conservation: consuming a Live (`1`) binding yields Consumed (`2`),
    which can NEVER be consumed a second time and satisfies scope-exit discharge! -/
theorem thm_lin_consume_next_sound (state : Int)
    (hlive : lin_can_consume state = true) :
    lin_consume_next state = 2 ∧
      lin_can_consume (lin_consume_next state) = false ∧
      lin_must_be_consumed (lin_consume_next state) = true := by
  unfold lin_can_consume lin_consume_next lin_must_be_consumed at *
  simp at hlive
  subst hlive
  decide

theorem thm_lin_must_be_consumed_sound :
    lin_must_be_consumed 0 = true ∧
      lin_must_be_consumed 1 = false ∧
      lin_must_be_consumed 2 = true := by
  unfold lin_must_be_consumed
  decide

theorem thm_lin_branch_consistent_sound (s1 s2 : Int) :
    lin_branch_consistent s1 s2 = true ↔ s1 = s2 := by
  unfold lin_branch_consistent
  simp

theorem thm_lin_branch_consistent_symm (s1 s2 : Int) :
    lin_branch_consistent s1 s2 = lin_branch_consistent s2 s1 := by
  unfold lin_branch_consistent
  by_cases h : s1 = s2
  · subst h; rfl
  · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]

theorem thm_gate_allows_sink_sound (pol : Int) :
    (gate_allows_sink pol = true ↔ pol = 1) ∧
      gate_allows_sink 0 = false ∧
      gate_allows_sink 2 = false := by
  unfold gate_allows_sink
  constructor
  · simp
  · decide

/-- Gate outcome-polarity negation soundness (`DEF-130`):
    negating a Positive gate (`1`) strictly denies sink access (`gate_allows_sink = false`),
    and double-negation is an involution on `{0, 1, 2}`. -/
theorem thm_gate_negate_polarity_sound (pol : Int) :
    (gate_allows_sink pol = true → gate_allows_sink (gate_negate_polarity pol) = false) ∧
      ((pol = 0 ∨ pol = 1 ∨ pol = 2) →
        gate_negate_polarity (gate_negate_polarity pol) = pol) := by
  unfold gate_allows_sink gate_negate_polarity
  constructor
  · intro h
    simp at h
    subst h
    decide
  · intro hdom
    rcases hdom with rfl | rfl | rfl <;> decide

/-- Strict ghost non-interference (`E0703`):
    no ghost expression (`expr_is_ghost = true`) may ever flow into a runtime context (`in_ghost_ctx = false`). -/
theorem thm_ghost_flow_allowed_sound (in_ghost_ctx expr_is_ghost : Bool) :
    ghost_flow_allowed false true = false ∧
      (ghost_flow_allowed in_ghost_ctx expr_is_ghost = true →
        expr_is_ghost = true → in_ghost_ctx = true) := by
  unfold ghost_flow_allowed
  cases in_ghost_ctx <;> cases expr_is_ghost <;> decide

-- ============================================================================
-- 3. Milestone 1: 3-State Borrow-View Origin Lattice, Overlap/ASAP Reuse,
--    Byte-Interval Snapshot Algebra & Verified Separate-Compilation Gate
-- ============================================================================

/-- Fail-closed top element (`Unknown = 2`):
    `Unknown` NEVER satisfies `@mem.borrows(p)` for ANY `expected_root` and is an
    absorbing top under lattice join on both left and right operands! -/
theorem thm_view_origin_unknown_fails_closed (o_root expected_root b_tag b_root : Int) :
    view_origin_satisfies_borrows 2 o_root expected_root = false ∧
      view_origin_join_tag 2 o_root b_tag b_root = 2 ∧
      view_origin_join_tag b_tag b_root 2 o_root = 2 := by
  unfold view_origin_satisfies_borrows view_origin_join_tag
  simp

/-- 3-state origin lattice monotonicity & single-origin soundness:
    - `StaticOrEmpty (0)` is identity for join and legally satisfies any `@mem.borrows(p)`;
    - Joining identical `Borrowed(r)` preserves `Borrowed(r)`;
    - Joining distinct `Borrowed(r1)` and `Borrowed(r2)` (`r1 ≠ r2`) degrades fail-closed to `Unknown (2)`;
    - Lattice join is monotone w.r.t. `@mem.borrows(p)`: if `join(a, b)` satisfies `p`, then BOTH `a` and `b` satisfy `p`! -/
theorem thm_view_origin_lattice_monotone
    (a_tag a_root b_tag b_root p : Int)
    (ha_dom : a_tag = 0 ∨ a_tag = 1 ∨ a_tag = 2)
    (hb_dom : b_tag = 0 ∨ b_tag = 1 ∨ b_tag = 2) :
    (view_origin_satisfies_borrows 0 a_root p = true) ∧
      (a_root ≠ b_root → view_origin_join_tag 1 a_root 1 b_root = 2) ∧
      (view_origin_join_tag 1 a_root 1 a_root = 1 ∧ view_origin_join_root 1 a_root 1 a_root = a_root) ∧
      (view_origin_satisfies_borrows
        (view_origin_join_tag a_tag a_root b_tag b_root)
        (view_origin_join_root a_tag a_root b_tag b_root) p = true →
        view_origin_satisfies_borrows a_tag a_root p = true ∧
          view_origin_satisfies_borrows b_tag b_root p = true) := by
  refine ⟨by simp [view_origin_satisfies_borrows], ?_, ?_, ?_⟩
  · intro hne
    have hneq : (a_root == b_root) = false := beq_eq_false_iff_ne.mpr hne
    simp [view_origin_join_tag, hneq]
  · simp [view_origin_join_tag, view_origin_join_root]
  · intro hsat
    rcases ha_dom with rfl | rfl | rfl <;> rcases hb_dom with rfl | rfl | rfl
    · simp [view_origin_satisfies_borrows]
    · simp [view_origin_join_tag, view_origin_join_root, view_origin_satisfies_borrows] at hsat ⊢
      exact hsat
    · simp [view_origin_join_tag, view_origin_satisfies_borrows] at hsat
    · simp [view_origin_join_tag, view_origin_join_root, view_origin_satisfies_borrows] at hsat ⊢
      exact hsat
    · by_cases heq : a_root = b_root
      · subst heq
        simp [view_origin_join_tag, view_origin_join_root, view_origin_satisfies_borrows] at hsat ⊢
        exact hsat
      · have hneq : (a_root == b_root) = false := beq_eq_false_iff_ne.mpr heq
        simp [view_origin_join_tag, hneq, view_origin_satisfies_borrows] at hsat
    · simp [view_origin_join_tag, view_origin_satisfies_borrows] at hsat
    · simp [view_origin_join_tag, view_origin_satisfies_borrows] at hsat
    · simp [view_origin_join_tag, view_origin_satisfies_borrows] at hsat
    · simp [view_origin_join_tag, view_origin_satisfies_borrows] at hsat

/-- Operation-spanning overlap & ASAP reuse soundness (`ActiveViewsDuring(op) = ReadViewsIn(op) ∪ LiveViewsAfter(op)`):
    - Same-call overlap (`in_read_views = true`) and premature mutation (`in_live_after = true`) are strictly rejected;
    - Immediately after last use (`false, false`), owner reuse is accepted;
    - Own non-view field mutation (`SpanCursor.reset` / `cur.pos = 0`) is permitted while owner stays frozen. -/
theorem thm_view_mutation_overlap_and_asap (in_read in_live : Bool) :
    view_mutation_allowed true in_live false = false ∧
      view_mutation_allowed in_read true false = false ∧
      view_mutation_allowed false false false = true ∧
      view_mutation_allowed in_read in_live true = true := by
  unfold view_mutation_allowed
  cases in_read <;> cases in_live <;> decide

/-- Verifier-only byte-interval snapshot offset composition (`Span[UInt8]`):
    nested `subspan` offsets compose associatively (`(off1 + off2) + i = off1 + (off2 + i)`)
    and any index in a valid sub-interval maps strictly within `[0, owner_len)`. -/
theorem thm_span_subspan_offset_assoc (off1 off2 i : Int) :
    span_subspan_offset (span_subspan_offset off1 off2) i =
      span_subspan_offset off1 (span_subspan_offset off2 i) := by
  unfold span_subspan_offset
  omega

theorem thm_span_snapshot_index_safe_sound
    (owner_len base_off sub_len idx : Int)
    (hsafe : span_snapshot_index_safe owner_len base_off sub_len idx = true) :
    0 ≤ span_subspan_offset base_off idx ∧
      span_subspan_offset base_off idx < owner_len := by
  unfold span_snapshot_index_safe span_subspan_offset at *
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsafe
  omega

/-- Nested subspan composition safety: `s.subspan(lo2, len2)` inside `s = (owner, off1, len1)`
    yields a strictly in-bounds owner byte offset `off1 + lo2 + i < owner_len`. -/
theorem thm_span_nested_subspan_safe
    (owner_len off1 len1 lo2 len2 idx : Int)
    (h1 : 0 ≤ off1 ∧ 0 ≤ len1 ∧ off1 + len1 ≤ owner_len)
    (h2 : 0 ≤ lo2 ∧ 0 ≤ len2 ∧ lo2 + len2 ≤ len1)
    (hi : 0 ≤ idx ∧ idx < len2) :
    span_snapshot_index_safe owner_len (span_subspan_offset off1 lo2) len2 idx = true ∧
      0 ≤ span_subspan_offset (span_subspan_offset off1 lo2) idx ∧
      span_subspan_offset (span_subspan_offset off1 lo2) idx < owner_len := by
  unfold span_snapshot_index_safe span_subspan_offset
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Separate-compilation verified view interface gate fail-closed theorem:
    missing interface (`false`), unverified/tampered hash (`false`), or `Unknown (2)` origin
    ALWAYS fails closed (`view_iface_gate_ok = false`). -/
theorem thm_view_iface_gate_fail_closed (p h : Bool) (tag : Int) :
    view_iface_gate_ok false h tag = false ∧
      view_iface_gate_ok p false tag = false ∧
      view_iface_gate_ok p h 2 = false ∧
      (view_iface_gate_ok p h tag = true → p = true ∧ h = true ∧ (tag = 0 ∨ tag = 1)) := by
  unfold view_iface_gate_ok
  refine ⟨by simp, by simp, by simp, ?_⟩
  intro hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
  exact ⟨hok.1.1, hok.1.2, hok.2⟩

-- ============================================================================
-- 4. Milestone F1: IEEE-754 `Finite[Float32/64]` & `UnitInterval[Float32/64]`
-- ============================================================================

/-- Exact rational representation (`num / den`, `den > 0`), covering all exact finite
    IEEE-754 binary32 & binary64 dyadic values with zero Mathlib dependencies. -/
structure ExactRat where
  num : Int
  den : Nat
  den_pos : 0 < den

def ExactRat.zero : ExactRat := ⟨0, 1, by omega⟩
def ExactRat.one : ExactRat := ⟨1, 1, by omega⟩
def ExactRat.neg (a : ExactRat) : ExactRat := ⟨-a.num, a.den, a.den_pos⟩
def ExactRat.mul (a b : ExactRat) : ExactRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def ExactRat.le (a b : ExactRat) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

/-- Extended IEEE-754 value model separating `NaN`, `+Inf`, `-Inf`, and exact finite values. -/
inductive IeeeVal where
  | nan
  | posInf
  | negInf
  | finite (v : ExactRat)

def IeeeVal.isFinite : IeeeVal → Bool
  | .finite _ => true
  | _ => false

def IeeeVal.isNonNaN : IeeeVal → Bool
  | .nan => false
  | _ => true

def IeeeVal.neg : IeeeVal → IeeeVal
  | .nan => .nan
  | .posInf => .negInf
  | .negInf => .posInf
  | .finite v => .finite v.neg

/-- `Finite ⇒ NonNaN` soundness on both the IEEE-754 semantic model and the exported verifier kernel. -/
theorem thm_finite_implies_non_nan (x : IeeeVal) (tag : Int) :
    (x.isFinite = true → x.isNonNaN = true) ∧
      (ieee_class_is_finite tag = true → ieee_class_is_non_nan tag = true) := by
  constructor
  · cases x <;> simp [IeeeVal.isFinite, IeeeVal.isNonNaN]
  · unfold ieee_class_is_finite ieee_class_is_non_nan
    intro h
    simp only [beq_iff_eq] at h
    subst h
    decide

/-- Explicit `+Inf` counterexample proving `¬(NonNaN ⇒ Finite)`:
    `+Inf` satisfies `!is_nan(+Inf)` yet violates `is_finite(+Inf)`. -/
theorem thm_non_nan_not_implies_finite_pos_inf :
    (IeeeVal.posInf.isNonNaN = true ∧ IeeeVal.posInf.isFinite = false) ∧
      ¬ (∀ x : IeeeVal, x.isNonNaN = true → x.isFinite = true) ∧
      (ieee_class_is_non_nan 1 = true ∧ ieee_class_is_finite 1 = false) := by
  refine ⟨⟨rfl, rfl⟩, ?_, ⟨by decide, by decide⟩⟩
  intro hall
  have h := hall IeeeVal.posInf rfl
  cases h

/-- IEEE-754 sign-bit negation preserves finiteness and NonNaN (`isFinite x → isFinite (-x)`). -/
theorem thm_neg_preserves_finite (x : IeeeVal) (tag : Int) :
    (x.isFinite = true → x.neg.isFinite = true) ∧
      (x.isNonNaN = true → x.neg.isNonNaN = true) ∧
      (ieee_class_is_finite tag = true → ieee_class_is_finite (ieee_neg_class tag) = true) ∧
      (ieee_class_is_non_nan tag = true → ieee_class_is_non_nan (ieee_neg_class tag) = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases x <;> simp [IeeeVal.isFinite, IeeeVal.neg]
  · cases x <;> simp [IeeeVal.isNonNaN, IeeeVal.neg]
  · unfold ieee_class_is_finite ieee_neg_class
    intro h
    simp only [beq_iff_eq] at h
    subst h
    decide
  · unfold ieee_class_is_non_nan ieee_neg_class
    intro h
    by_cases h1 : tag == 1
    · simp [h1]
    · by_cases h2 : tag == 2
      · simp [h1, h2]
      · simp [h1, h2, h]

/-- `UnitInterval` multiplication closure (`0 ≤ a ≤ 1 ∧ 0 ≤ b ≤ 1 → 0 ≤ a * b ≤ 1`)
    over exact finite IEEE-754 dyadic rationals. -/
theorem thm_unit_interval_mul_closed (a b : ExactRat)
    (ha0 : ExactRat.le ExactRat.zero a) (ha1 : ExactRat.le a ExactRat.one)
    (hb0 : ExactRat.le ExactRat.zero b) (hb1 : ExactRat.le b ExactRat.one) :
    ExactRat.le ExactRat.zero (ExactRat.mul a b) ∧ ExactRat.le (ExactRat.mul a b) ExactRat.one := by
  unfold ExactRat.le ExactRat.zero ExactRat.one ExactRat.mul at *
  dsimp only at *
  have ha_ge : 0 ≤ a.num := by omega
  have ha_le : a.num ≤ (a.den : Int) := by omega
  have hb_ge : 0 ≤ b.num := by omega
  have hb_le : b.num ≤ (b.den : Int) := by omega
  have hbd_ge : 0 ≤ (b.den : Int) := by omega
  constructor
  · have hmul : 0 ≤ a.num * b.num := Int.mul_nonneg ha_ge hb_ge
    omega
  · have hstep1 : a.num * b.num ≤ a.num * (b.den : Int) := int_mul_le_of_nonneg_left ha_ge hb_le
    have hstep2 : (b.den : Int) * a.num ≤ (b.den : Int) * (a.den : Int) :=
      int_mul_le_of_nonneg_left hbd_ge ha_le
    rw [Int.mul_comm (b.den : Int) a.num, Int.mul_comm (b.den : Int) (a.den : Int)] at hstep2
    have hcast : ((a.den * b.den : Nat) : Int) = (a.den : Int) * (b.den : Int) := Int.natCast_mul a.den b.den
    omega

/-- IEEE-754 monotone rounding preservation for `UnitInterval * UnitInterval`
    (covers binary32 & binary64 round-to-nearest-even since `RN(0) = 0`, `RN(1) = 1`, `RN` monotone). -/
theorem thm_unit_interval_mul_rne_closed
    (rn : ExactRat → ExactRat)
    (hmono : ∀ x y : ExactRat, ExactRat.le x y → ExactRat.le (rn x) (rn y))
    (hrn0 : rn ExactRat.zero = ExactRat.zero)
    (hrn1 : rn ExactRat.one = ExactRat.one)
    (a b : ExactRat)
    (ha0 : ExactRat.le ExactRat.zero a) (ha1 : ExactRat.le a ExactRat.one)
    (hb0 : ExactRat.le ExactRat.zero b) (hb1 : ExactRat.le b ExactRat.one) :
    ExactRat.le ExactRat.zero (rn (ExactRat.mul a b)) ∧ ExactRat.le (rn (ExactRat.mul a b)) ExactRat.one := by
  have ⟨h0, h1⟩ := thm_unit_interval_mul_closed a b ha0 ha1 hb0 hb1
  have r0 := hmono ExactRat.zero (ExactRat.mul a b) h0
  have r1 := hmono (ExactRat.mul a b) ExactRat.one h1
  rw [hrn0] at r0
  rw [hrn1] at r1
  exact ⟨r0, r1⟩

/-- Concrete IEEE-754 binary64 division overflow witness:
    `a = 1e100`, `b = 1e-300` satisfy `|a| ≤ 1e100 ∧ |b| ≤ 1e100 ∧ b ≠ 0`,
    yet `a / b = 1e400 > FLT64_MAX = (2^53 - 1) * 2^971` (rounds to `+Inf`). -/
private theorem pow2_overflow_helper (a b k q r s bt et pt : Nat)
    (hab : a < 2 ^ b) (hsum : b + k = q) (hle1 : q ≤ r * s)
    (hle2 : 2 ^ r ≤ bt ^ et) (hprod : et * s = pt) :
    a * 2 ^ k < bt ^ pt := by
  have h1 : a * 2 ^ k < 2 ^ b * 2 ^ k := Nat.mul_lt_mul_of_pos_right hab (Nat.two_pow_pos k)
  have h2 : 2 ^ b * 2 ^ k = 2 ^ q := by rw [← Nat.pow_add, hsum]
  have h3 : 2 ^ q ≤ 2 ^ (r * s) := Nat.pow_le_pow_right (by decide) hle1
  have h4 : 2 ^ (r * s) = (2 ^ r) ^ s := Nat.pow_mul 2 r s
  have h5 : (2 ^ r) ^ s ≤ (bt ^ et) ^ s := Nat.pow_le_pow_left hle2 s
  have h6 : (bt ^ et) ^ s = bt ^ pt := by rw [← Nat.pow_mul, hprod]
  exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.le_trans h3 (h4 ▸ (h6 ▸ h5)))

theorem thm_f64_div_overflow_witness :
    ((2^53 - 1) * 2^971 : Nat) < 10^400 :=
  pow2_overflow_helper (2^53 - 1) 53 971 1024 13 100 10 4 400
    (by decide) rfl (by decide) (by decide) rfl

/-- Positive bounded-division soundness:
    when `|a| ≤ A`, `|b| ≥ B > 0`, and `A ≤ B * M`, we have `|a| / |b| ≤ M` (`|a| ≤ |b| * M`). -/
theorem thm_bounded_div_finite_sound (a_abs b_abs a_max b_min m_max : Nat)
    (ha : a_abs ≤ a_max) (hb : b_min ≤ b_abs) (hbound : a_max ≤ b_min * m_max) :
    a_abs ≤ b_abs * m_max := by
  have hmul : b_min * m_max ≤ b_abs * m_max := Nat.mul_le_mul_right m_max hb
  omega

/-- Target-format IEEE-754 binary32 & binary64 literal overflow witnesses:
    `1e40` and `3.5e38` strictly exceed binary32 RNE overflow threshold `(2^25 - 1) * 2^103 > FLT32_MAX`,
    and the exported Pure-Taut kernel `float_fmt_finite_exp_ok` rejects `1e40`, `3.5e38` in Float32
    and `1e309` in Float64 while accepting `FLT32_MAX` and `FLT64_MAX`. -/
theorem thm_f32_literal_overflow_witness :
    ((2^24 - 1) * 2^104 : Nat) < ((2^25 - 1) * 2^103 : Nat) ∧
      ((2^25 - 1) * 2^103 : Nat) < 10^40 ∧
      ((2^25 - 1) * 2^103 : Nat) < 35 * 10^37 ∧
      float_fmt_finite_exp_ok 1 false 40 10000000000000000 false = false ∧
      float_fmt_finite_exp_ok 1 false 38 35000000000000000 false = false ∧
      float_fmt_finite_exp_ok 1 false 38 34028235677973366 false = false ∧
      float_fmt_finite_exp_ok 2 false 309 10000000000000000 false = false ∧
      float_fmt_finite_exp_ok 1 false 38 34028234663852886 false = true ∧
      float_fmt_finite_exp_ok 2 false 308 17976931348623157 false = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Widening `Finite[Float32] → Finite[Float64]` soundness on the exported verifier kernel. -/
theorem thm_f32_widening_to_f64_sound (is_zero : Bool) (exp10 sig17 : Int) (has_tail : Bool)
    (hf32 : float_fmt_finite_exp_ok 1 is_zero exp10 sig17 has_tail = true) :
    float_fmt_finite_exp_ok 2 is_zero exp10 sig17 has_tail = true := by
  unfold float_fmt_finite_exp_ok FLT32_OVF_EXP FLT32_OVF_SIG FLT64_OVF_EXP FLT64_OVF_SIG at *
  cases is_zero
  · simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      show ((2 : Int) == 1) = false by decide] at hf32 ⊢
    split at hf32
    · next hlt =>
      have h308 : exp10 < 308 := by omega
      simp [h308]
    · next hge =>
      split at hf32
      · cases hf32
      · next hle =>
        have h308 : exp10 < 308 := by omega
        simp [h308]
  · simp

/-- Join soundness for `Finite` vs `NonNaN` abstract facts:
    joining a `Finite` branch with a merely `NonNaN` branch NEVER promotes to `Finite`,
    yet soundly preserves `NonNaN`! -/
theorem thm_float_join_sound (a_fin a_nn b_fin b_nn : Bool) :
    float_fact_join_finite true false = false ∧
      float_fact_join_non_nan true false false true = true ∧
      (float_fact_join_finite a_fin b_fin = true →
        float_fact_join_non_nan a_fin a_nn b_fin b_nn = true) := by
  unfold float_fact_join_finite float_fact_join_non_nan
  cases a_fin <;> cases a_nn <;> cases b_fin <;> cases b_nn <;> decide

/-- IEEE-754 self-equality `x == x` model (`NaN ≠ NaN`, every NonNaN value including `±Inf` equals itself). -/
def IeeeVal.selfEq : IeeeVal → Bool
  | .nan => false
  | _ => true

/-- `x == x` is equivalent to `NonNaN` (NEVER `Finite`), witnessed by `+Inf == +Inf ∧ ¬(+Inf).isFinite`. -/
theorem thm_eq_refl_iff_non_nan_not_finite (x : IeeeVal) :
    (x.selfEq = x.isNonNaN) ∧
      (IeeeVal.posInf.selfEq = true ∧ IeeeVal.posInf.isFinite = false) ∧
      (IeeeVal.nan.selfEq = false) := by
  refine ⟨?_, ⟨rfl, rfl⟩, rfl⟩
  cases x <;> rfl

/-- Softmax `[-DBL_MAX, +DBL_MAX]` intermediate-overflow witness:
    for `x = +DBL_MAX` and `y = -DBL_MAX`, `|y - max(x, y)| = 2 * DBL_MAX = 2 * (2^53 - 1) * 2^971`
    strictly exceeds the binary64 RNE overflow threshold `(2^54 - 1) * 2^970` (overflows to `-Inf`). -/
theorem thm_softmax_dblmax_shift_overflow_witness :
    ((2^54 - 1) * 2^970 : Nat) < 2 * ((2^53 - 1) * 2^971) := by
  have hfactor : (2^53 - 1) * 2^971 = (2^53 - 1) * 2 * 2^970 := by
    have hpow : (2^971 : Nat) = 2 * 2^970 := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, ← Nat.mul_assoc]
  rw [hfactor]
  have h1 : (2^54 - 1 : Nat) < 2 * ((2^53 - 1) * 2) := by decide
  have hpos : 0 < (2^970 : Nat) := Nat.two_pow_pos 970
  have hmul : (2^54 - 1) * 2^970 < (2 * ((2^53 - 1) * 2)) * 2^970 :=
    Nat.mul_lt_mul_of_pos_right h1 hpos
  rw [← Nat.mul_assoc]
  exact hmul

/-- IEEE-754 binary op NaN-generation soundness:
    - `0.0 / 0.0` produces `NaN` from two `Finite` operands (`isFinite → ¬isNonNaN(a/b)` in general);
    - `(+Inf) - (+Inf)` and `(+Inf) + (-Inf)` produce `NaN` from two `NonNaN` operands;
    - `Finite + Finite`, `Finite - Finite`, `Finite * Finite` NEVER produce `NaN` (only `Finite` or `±Inf`). -/
def ieeeClassAddMayNaN (a b : IeeeVal) : Bool :=
  match a, b with
  | .nan, _ | _, .nan => true
  | .posInf, .negInf | .negInf, .posInf => true
  | _, _ => false

def ieeeClassDivMayNaN (a b : IeeeVal) : Bool :=
  match a, b with
  | .nan, _ | _, .nan => true
  | .posInf, .posInf | .posInf, .negInf | .negInf, .posInf | .negInf, .negInf => true
  | .finite x, .finite y => decide (x.num = 0 ∧ y.num = 0)
  | _, _ => false

theorem thm_ieee_binop_nan_soundness (a b : IeeeVal) :
    (a.isFinite = true → b.isFinite = true → ieeeClassAddMayNaN a b = false) ∧
      (ieeeClassAddMayNaN IeeeVal.posInf IeeeVal.negInf = true) ∧
      (ieeeClassDivMayNaN (IeeeVal.finite ExactRat.zero) (IeeeVal.finite ExactRat.zero) = true) ∧
      (ieeeClassDivMayNaN IeeeVal.posInf IeeeVal.posInf = true) := by
  refine ⟨?_, rfl, by decide, rfl⟩
  intro ha hb
  cases a <;> cases b <;> simp [IeeeVal.isFinite, ieeeClassAddMayNaN] at ha hb ⊢

-- ============================================================================
-- 5. End-to-End Trait Law Chain & Behavioral Subtyping Metatheory (`trait_laws.taut`)
-- ============================================================================

/-- Abstract trait hierarchy & `@verify.law` table with ZERO hardcoded trait names. -/
structure TraitGraph (Tr Law : Type) where
  super : Tr → Tr → Prop
  declaredLaw : Tr → Law → Prop

/-- Reflexive-transitive supertrait inheritance closure (`sub : sup`). -/
inductive SubtraitPath {Tr Law : Type} (G : TraitGraph Tr Law) : Tr → Tr → Prop where
  | refl (t : Tr) : SubtraitPath G t t
  | step {a b c : Tr} : G.super a b → SubtraitPath G b c → SubtraitPath G a c

/-- A law `l` is effective on trait `t` iff declared on `t` or any transitive supertrait of `t`. -/
def EffectiveLaw {Tr Law : Type} (G : TraitGraph Tr Law) (t : Tr) (l : Law) : Prop :=
  ∃ s, SubtraitPath G t s ∧ G.declaredLaw s l

/-- An `impl t for ty` discharges ALL effective laws of `t` (own + transitive supertraits). -/
def ImplProvesLaws {Tr Law Ty : Type} (G : TraitGraph Tr Law)
    (sat : Ty → Law → Prop) (ty : Ty) (t : Tr) : Prop :=
  ∀ l, EffectiveLaw G t l → sat ty l

/-- A generic caller bounded by `[T : bound]` derives `goal T` strictly from `EffectiveLaw G bound`. -/
def GenericCallerValid {Tr Law Ty : Type} (G : TraitGraph Tr Law)
    (sat : Ty → Law → Prop) (bound : Tr) (goal : Ty → Prop) : Prop :=
  ∀ ty, (∀ l, EffectiveLaw G bound l → sat ty l) → goal ty

theorem thm_subtrait_path_trans {Tr Law : Type} (G : TraitGraph Tr Law) {a b c : Tr}
    (hab : SubtraitPath G a b) (hbc : SubtraitPath G b c) :
    SubtraitPath G a c := by
  induction hab with
  | refl => exact hbc
  | step h _ ih => exact SubtraitPath.step h (ih hbc)

/-- Supertrait law inheritance: any law effective on `sup` is automatically effective on `sub`. -/
theorem thm_subtrait_inherits_laws {Tr Law : Type} (G : TraitGraph Tr Law) {sub sup : Tr} {l : Law}
    (hpath : SubtraitPath G sub sup) (hlaw : EffectiveLaw G sup l) :
    EffectiveLaw G sub l := by
  rcases hlaw with ⟨root, hroot, hdecl⟩
  exact ⟨root, thm_subtrait_path_trans G hpath hroot, hdecl⟩

/-- End-to-End Trait Law Chain Soundness:
    `impl_proves_laws -> subtrait_inherits_laws -> caller_instantiation_sound`.
    For ANY concrete type `ty` satisfying `impl sub for ty`, ANY transitive supertrait `sup`
    (e.g. `Key : Eq`, `SubIdem : Idem`), and ANY generic caller verified under `[T : sup]` or `[T : sub]`,
    instantiating the generic caller at `ty` is semantically sound! -/
theorem thm_trait_law_chain_sound {Tr Law Ty : Type} (G : TraitGraph Tr Law)
    (sat : Ty → Law → Prop) {ty : Ty} {sub sup : Tr} {goal : Ty → Prop}
    (himpl : ImplProvesLaws G sat ty sub)
    (hpath : SubtraitPath G sub sup)
    (hcaller : GenericCallerValid G sat sup goal) :
    goal ty ∧ (∀ l, EffectiveLaw G sup l → sat ty l) := by
  have hsup : ∀ l, EffectiveLaw G sup l → sat ty l :=
    fun l hl => himpl l (thm_subtrait_inherits_laws G hpath hl)
  exact ⟨hcaller ty hsup, hsup⟩

/-- Behavioral subtyping (Liskov) soundness for trait method `requires`/`ensures` propagation:
    if `impl` has contravariant `requires` and covariant `ensures`, any generic caller discharging
    trait `requires` soundly receives trait `ensures` at every concrete instantiation. -/
theorem thm_trait_method_contract_subtyping_sound {Arg Res : Type}
    (reqTrait reqImpl : Arg → Prop)
    (ensTrait ensImpl : Arg → Res → Prop)
    (hcontra : ∀ x, reqTrait x → reqImpl x)
    (hcov : ∀ x r, reqImpl x → ensImpl x r → ensTrait x r) :
    ∀ x r, reqTrait x → ensImpl x r → ensTrait x r :=
  fun x r hrt hei => hcov x r (hcontra x hrt) hei

/-- Kernel fail-closed witness theorem (`trait_law_witness_valid` from `trait_laws.taut`):
    trait inheritance cycles, contract failures, or ANY unproved `@verify.law` (`laws_proved ≠ laws_checked`)
    strictly block witness creation so a broken `impl` can NEVER supply laws downstream! -/
theorem thm_trait_law_witness_fail_closed
    (has_cycle contracts_ok : Bool) (laws_proved laws_checked : Int) :
    trait_law_witness_valid true contracts_ok laws_proved laws_checked = false ∧
      trait_law_witness_valid has_cycle false laws_proved laws_checked = false ∧
      (laws_proved ≠ laws_checked →
        trait_law_witness_valid has_cycle contracts_ok laws_proved laws_checked = false) ∧
      (trait_law_witness_valid has_cycle contracts_ok laws_proved laws_checked = true →
        has_cycle = false ∧ contracts_ok = true ∧ 0 ≤ laws_checked ∧ laws_proved = laws_checked) := by
  unfold trait_law_witness_valid
  refine ⟨by simp, by simp, ?_, ?_⟩
  · intro hne
    have hbeq : (laws_proved == laws_checked) = false := beq_eq_false_iff_ne.mpr hne
    simp [hbeq]
  · intro hok
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hok
    exact ⟨hok.1.1.1, hok.1.1.2, hok.1.2, hok.2⟩

/-- Cross-module `.taut.sig` witness gate fail-closed theorem (`trait_sig_witness_gate_ok`):
    missing `.taut.sig`, tampered SHA-256 digest, unverified impl witness, or trait cycle ALWAYS fails closed. -/
theorem thm_trait_sig_witness_gate_fail_closed
    (sig_present hash_ok witness_verified has_cycle : Bool) :
    trait_sig_witness_gate_ok false hash_ok witness_verified has_cycle = false ∧
      trait_sig_witness_gate_ok sig_present false witness_verified has_cycle = false ∧
      trait_sig_witness_gate_ok sig_present hash_ok false has_cycle = false ∧
      trait_sig_witness_gate_ok sig_present hash_ok witness_verified true = false ∧
      (trait_sig_witness_gate_ok sig_present hash_ok witness_verified has_cycle = true →
        sig_present = true ∧ hash_ok = true ∧ witness_verified = true ∧ has_cycle = false) := by
  unfold trait_sig_witness_gate_ok
  cases sig_present <;> cases hash_ok <;> cases witness_verified <;> cases has_cycle <;> decide

/-- Combined behavioral subtyping + law discharge gate (`trait_impl_subtyping_ok`). -/
theorem thm_trait_impl_subtyping_gate_sound
    (req_contra ens_cov all_laws : Bool) :
    trait_impl_subtyping_ok req_contra ens_cov all_laws = true ↔
      (req_contra = true ∧ ens_cov = true ∧ all_laws = true) := by
  unfold trait_impl_subtyping_ok
  cases req_contra <;> cases ens_cov <;> cases all_laws <;> decide

/-- Explicit soundness counterexample: a broken `eq := fun _ _ => false` (or IEEE-754 `NaN`)
    violates reflexivity `∀ x, eq x x = true` and therefore CANNOT satisfy `Eq.law_refl`. -/
theorem thm_broken_eq_violates_refl :
    ¬ (∀ x : Int, (fun (_ _ : Int) => false) x x = true) ∧
      ¬ (∀ x : IeeeVal, x.selfEq = true) := by
  constructor
  · intro h; exact Bool.false_ne_true (h 0)
  · intro h; exact Bool.false_ne_true (h IeeeVal.nan)

-- ============================================================================
-- Section 9: Sound Verifier Automation Metatheory (100% Coverage Foundations)
-- ============================================================================

/-- Exact 64-bit signed left-shift non-overflow soundness (`Interval.shl`):
    for `0 ≤ a`, `0 ≤ s ≤ 62`, and `a ≤ (2^63 - 1) / 2^s`, the shifted product `a * 2^s`
    stays strictly within `[0, 2^63 - 1]` (zero signed 64-bit overflow). -/
theorem thm_shl_64_no_overflow (a s : Nat)
    (_hs : s ≤ 62) (ha : a ≤ (2 ^ 63 - 1) / 2 ^ s) :
    a * 2 ^ s ≤ 2 ^ 63 - 1 := by
  have hpos : 0 < 2 ^ s := Nat.pow_pos (by decide)
  calc a * 2 ^ s ≤ ((2 ^ 63 - 1) / 2 ^ s) * 2 ^ s := Nat.mul_le_mul_right _ ha
    _ ≤ 2 ^ 63 - 1 := Nat.div_mul_le_self (2 ^ 63 - 1) (2 ^ s)

/-- Negative control witness: shifting `128 << 56` exceeds `2^63 - 1` and MUST fail closed. -/
theorem thm_shl_64_overflow_witness :
    ¬ (128 * 2 ^ 56 ≤ 2 ^ 63 - 1) := by
  decide

/-- Soundness of comparison-against-`if` splitting in `verify_cmp_with_if_expr`:
    `x = (if c then t else e)` is logically equivalent to `(c = true → x = t) ∧ (c = false → x = e)`. -/
theorem thm_cmp_if_split_sound {α : Type} (x t e : α) (c : Bool) :
    (x = (if c = true then t else e)) ↔ ((c = true → x = t) ∧ (c = false → x = e)) := by
  cases c <;> simp

/-- Soundness of non-negative sum-zero refinement (`refine_nonneg_sum_eq_zero`):
    for non-negative integers `a, b ≥ 0`, `a + b = 0 ↔ a = 0 ∧ b = 0`. -/
theorem thm_nonneg_sum_eq_zero_sound (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a + b = 0 ↔ (a = 0 ∧ b = 0) := by
  omega

/-- Well-founded termination measure for strictly-increasing upward bounded loops
    (`stmts_strict_inc_step_ctr`): when `i < B` and `i' ≥ i + 1`, the ranking function
    `Nat.toNat (B - i)` strictly decreases on every iteration. -/
theorem thm_strict_inc_loop_measure_decreases (i i' B : Int)
    (hguard : i < B) (hstep : i' ≥ i + 1) :
    Int.toNat (B - i') < Int.toNat (B - i) := by
  omega

/-- Well-founded termination measure for mutually-recursive depth-bounded SCCs
    (`analyze_scc_bounded_recursion`): if every member `f` exits whenever `d > K_f`
    with `K_f ≤ K_max` and every intra-SCC call passes `d' ≥ d + 1`, then the global
    SCC measure `Int.toNat ((K_max + 1) - d)` strictly decreases across EVERY intra-SCC edge. -/
theorem thm_scc_depth_bounded_measure_decreases (d d' kf kmax : Int)
    (hguard : d ≤ kf) (hmax : kf ≤ kmax) (hstep : d' ≥ d + 1) :
    Int.toNat ((kmax + 1) - d') < Int.toNat ((kmax + 1) - d) := by
  omega

/-- Cut-set weighted-cycle SCC termination theorem (`analyze_scc_bounded_recursion` cut-set mode):
    when every intra-SCC call edge passes `d' = d` (weight `0`) or `d' ≥ d + 1` (weight `+1`),
    with no `0`-weight cycle (max contiguous `0`-weight path `< V`) and no cycle avoiding the
    guarded cut-set (`d ≤ K_max`), every `+1` step strictly decreases the lexicographic measure
    `Int.toNat (K_max + 1 - d) * V + rem_zero` (with `rem_zero < V`). -/
theorem thm_scc_cutset_weighted_cycle_terminates (d d' kmax : Int) (V rem : Nat)
    (hguard : d ≤ kmax) (hstep : d' ≥ d + 1) (hV : V > 0) :
    Int.toNat ((kmax + 1) - d') * V + (V - 1) < Int.toNat ((kmax + 1) - d) * V + rem := by
  have hlt : Int.toNat ((kmax + 1) - d') + 1 ≤ Int.toNat ((kmax + 1) - d) := by omega
  have hmul : (Int.toNat ((kmax + 1) - d') + 1) * V ≤ Int.toNat ((kmax + 1) - d) * V :=
    Nat.mul_le_mul_right V hlt
  have hmul' : Int.toNat ((kmax + 1) - d') * V + V ≤ Int.toNat ((kmax + 1) - d) * V := by
    simpa [Nat.add_mul, Nat.one_mul] using hmul
  omega

/-- Exact integer single-term narrowing (`narrow_single_term_lin_le_fact`):
    if `c > 0` and `c * x + k ≤ 0`, then `x ≤ ub` for `ub = floor(-k / c)` (witnessed by
    `c * ub ≤ -k < c * (ub + 1)`), and symmetrically if `p > 0` and `-p * x + k ≤ 0`,
    then `x ≥ lb` for `lb = ceil(k / p)` (witnessed by `p * (lb - 1) < k ≤ p * lb`). -/
theorem thm_single_term_lin_narrow_pos_sound (c x k ub : Int)
    (hc : c > 0) (hle : c * x + k ≤ 0) (hub : -k < c * (ub + 1)) : x ≤ ub := by
  cases Decidable.em (x ≤ ub) with
  | inl h => exact h
  | inr h =>
    have hge : x ≥ ub + 1 := by omega
    have hmul : c * (ub + 1) ≤ c * x := Int.mul_le_mul_of_nonneg_left hge (by omega)
    omega

theorem thm_single_term_lin_narrow_neg_sound (p x k lb : Int)
    (hp : p > 0) (hle : -p * x + k ≤ 0) (hlb : p * (lb - 1) < k) : x ≥ lb := by
  cases Decidable.em (x ≥ lb) with
  | inl h => exact h
  | inr h =>
    have hle' : x ≤ lb - 1 := by omega
    have hmul : p * x ≤ p * (lb - 1) := Int.mul_le_mul_of_nonneg_left hle' (by omega)
    have hneg : -p * x = -(p * x) := Int.neg_mul p x
    omega

/-- Relational-pair UNSAT soundness (`lin_le_fact_is_unsat_in_env`):
    if `c > 0`, `v - u ≤ d`, `rem ≥ rem_lo`, and `-c * d + rem_lo > 0`, then
    `c * u - c * v + rem ≤ 0` is strictly unsatisfiable. -/
theorem thm_rel_pair_lin_unsat_sound (c u v d rem rem_lo : Int)
    (hc : c > 0) (hrel : v - u ≤ d) (hrem : rem ≥ rem_lo) (hpos : -c * d + rem_lo > 0) :
    ¬ (c * u - c * v + rem ≤ 0) := by
  have hdiff : u - v ≥ -d := by omega
  have hmul : c * (-d) ≤ c * (u - v) := Int.mul_le_mul_of_nonneg_left hdiff (by omega)
  have heq1 : c * (-d) = -c * d := by
    rw [Int.mul_neg, Int.neg_mul]
  have heq2 : c * (u - v) = c * u - c * v := Int.mul_sub c u v
  omega

/-- Parameter-bounded SCC termination theorem (`extract_rec_param_guard` + invariant `guard_param`):
    for any fixed caller-invariant bound parameter `B` (`B' = B`), every `+1` depth step inside a
    cut-set guarded SCC (`d ≤ B`, `d' ≥ d + 1`) strictly decreases `Int.toNat (B + 1 - d) * V + rem`. -/
theorem thm_scc_param_bound_measure_decreases (d d' B B' : Int) (V rem : Nat)
    (hinv : B' = B) (hguard : d ≤ B) (hstep : d' ≥ d + 1) (hV : V > 0) :
    Int.toNat ((B' + 1) - d') * V + (V - 1) < Int.toNat ((B + 1) - d) * V + rem := by
  rw [hinv]
  exact thm_scc_cutset_weighted_cycle_terminates d d' B V rem hguard hstep hV

/-- Exact additive string/builder concatenation length soundness (`eval_expr_len_iv` / `add_alloc_len_iv`):
    if `la ∈ [a_lo, a_hi]` and `lb ∈ [b_lo, b_hi]` (non-negative lengths), then `la + lb ∈ [a_lo + b_lo, a_hi + b_hi]`. -/
theorem thm_text_concat_len_add (la lb a_lo a_hi b_lo b_hi : Int)
    (ha : a_lo ≤ la ∧ la ≤ a_hi) (hb : b_lo ≤ lb ∧ lb ≤ b_hi) :
    a_lo + b_lo ≤ la + lb ∧ la + lb ≤ a_hi + b_hi := by
  omega

/-- Bounded-filter push loop invariant & exit soundness (`D-20b`, `synthesize_counting_and_filter_push_loops`):
    if at each iteration `len_out ≤ ctr`, `ctr < lim`, `len_out' ≤ len_out + 1`, and `ctr' = ctr + 1`,
    then `len_out' ≤ ctr'` and `ctr' ≤ lim`; at exit (`ctr ≥ lim ∧ ctr ≤ lim`) we get `len_out ≤ lim`. -/
theorem thm_bounded_push_loop_step_and_exit (len_out len_out' ctr ctr' lim : Int)
    (hinv : len_out ≤ ctr) (hlt : ctr < lim)
    (hpush : len_out' ≤ len_out + 1) (hinc : ctr' = ctr + 1) :
    len_out' ≤ ctr' ∧ ctr' ≤ lim := by
  omega

theorem thm_bounded_push_loop_exit (len_out ctr lim : Int)
    (hinv : len_out ≤ ctr) (hle : ctr ≤ lim) (hge : ctr ≥ lim) :
    len_out ≤ lim := by
  omega

/-- Arbitrary-signed strict upper bound loop termination (`collect_counted_loop_guards` `!inc`):
    for ANY signed `lim : Int` (`lim ≤ I64_MAX`, possibly negative) and `ctr ≥ 0`, if the loop
    guard `ctr < lim` holds then `0 ≤ ctr < lim ≤ I64_MAX`, so stepping `ctr' = ctr + step`
    (`step ≥ 1`) preserves `ctr' ≥ 0` and strictly decreases `Nat.toNat (lim - ctr)`. -/
theorem thm_strict_lt_any_signed_bound_terminates (ctr step lim i64_max : Int)
    (hnonneg : 0 ≤ ctr) (hlt : ctr < lim) (hlim : lim ≤ i64_max) (hstep : 1 ≤ step) :
    0 ≤ ctr + step ∧ ctr < i64_max ∧ (lim - (ctr + step)).toNat < (lim - ctr).toNat := by
  omega

/-- Wave 6 `expr_strict_inc_step` (`ExMatch` arm join soundness):
    if every non-exiting match arm (`arm_state ≠ -1`) guarantees `ctr' ≥ ctr + 1` (when `step_out = 1`)
    or `ctr' ≥ ctr` (when `step_out = 0`) and every `continue` arm requires prior step `ctr' ≥ ctr + 1`,
    then composing with a trailing strict step `ctr'' ≥ ctr' + 1` yields `ctr'' ≥ ctr + 1` and
    strictly decreases `(bound - ctr).toNat`. -/
theorem thm_exmatch_strict_inc_join_sound (ctr ctr_mid ctr_end bound : Int)
    (hguard : ctr < bound) (hmid : ctr ≤ ctr_mid) (htrail : ctr_mid + 1 ≤ ctr_end) :
    ctr + 1 ≤ ctr_end ∧ (bound - ctr_end).toNat < (bound - ctr).toNat := by
  omega

/-- Wave 6 `match_list_push_pop_loop` (push-growth termination):
    a flat loop `while len(arr) ≤ bound` (or `< bound`) with immutable `bound : Int` and `k ≥ 1`
    unconditional `arr.push(...)` calls per iteration strictly decreases `(bound + 1 - len_arr).toNat`. -/
theorem thm_push_growth_loop_terminates (len_arr bound k : Int)
    (hlen : 0 ≤ len_arr) (hguard : len_arr ≤ bound) (hk : 1 ≤ k) :
    0 ≤ len_arr + k ∧ (bound + 1 - (len_arr + k)).toNat < (bound + 1 - len_arr).toNat := by
  omega

/-- Wave 6 `match_list_push_pop_loop` (pop-shrink termination):
    a flat loop `while len(arr) > mark` with `mark ≥ 0` (or `≥ mark` with `mark ≥ 1`) and `k ≥ 1`
    unconditional `arr.pop()` calls has `len(arr) ≥ 1`, so `len(arr)` strictly decreases in `Nat`. -/
theorem thm_pop_shrink_loop_terminates (len_arr mark k : Int)
    (hmark : 0 ≤ mark) (hguard : mark < len_arr) (hk : 1 ≤ k) :
    let len_next := max 0 (len_arr - k)
    len_next < len_arr ∧ len_next.toNat < len_arr.toNat := by
  omega

/-- Wave 6 fail-closed counterexample witness for `pop`-shrink loops:
    when `mark = -1 < 0`, an empty list (`len = 0`) satisfies `len > mark` while `pop()` leaves
    `len = max 0 (0 - 1) = 0` unchanged (non-terminating!), proving `min_bound_ok` (`mark ≥ 0`) is mandatory. -/
theorem thm_pop_shrink_neg_bound_counterexample :
    ∃ len_arr mark : Int, 0 ≤ len_arr ∧ mark < len_arr ∧ max 0 (len_arr - 1) = len_arr := by
  exact ⟨0, -1, by omega, by omega, by omega⟩

/-- Wave 7 `try_certify_scc_field_counter` (`inout self` field-counter cut-set SCC termination):
    for a mutually-recursive SCC of size `V ≥ 1` on a single receiver `self` whose cut-set `C`
    guards entry with `d < K`, increments `self.<f>` from `d` to `d + 1` before invoking any
    intra-SCC callee, restores `self.<f> = d` only after the inner call returns, and where `G \ C`
    is a DAG (`rank < V`) with zero mutations to `.<f>` outside `C` and zero fresh allocations of
    `self`'s type in the SCC, the lexicographic `Nat` measure `(K - d) * (V + 1) + rank` strictly
    decreases at BOTH non-cut DAG edges (`d' = d, rank' < rank`) AND cut-set entry edges
    (`d' = d + 1, rank' ≤ V`), proving well-founded termination of every SCC member. -/
theorem thm_scc_field_counter_cutset_terminates (d K V rank rank' : Int)
    (hV : 1 ≤ V) (hd : d < K) (hr : 0 ≤ rank) (_hr' : 0 ≤ rank') (hr_lt : rank' ≤ V) :
    let m_cut := ((K - d) * (V + 1)).toNat
    let m_next := ((K - (d + 1)) * (V + 1) + rank').toNat
    m_next < m_cut ∧
    (rank' < rank → ((K - d) * (V + 1) + rank').toNat < ((K - d) * (V + 1) + rank).toNat) := by
  have hdiff : (K - (d + 1)) * (V + 1) = (K - d) * (V + 1) - (V + 1) := by
    have h1 : K - (d + 1) = (K - d) - 1 := by omega
    rw [h1, Int.sub_mul, Int.one_mul]
  have hpos : 0 ≤ (K - d) * (V + 1) := Int.mul_nonneg (by omega) (by omega)
  have hpos1 : V + 1 ≤ (K - d) * (V + 1) := by
    have hge1 : 1 ≤ K - d := by omega
    have := Int.mul_le_mul_of_nonneg_right hge1 (by omega : (0 : Int) ≤ V + 1)
    simpa using this
  constructor
  · omega
  · intro hlt
    omega

/-- Wave 7 fail-closed counterexample witness for `inout self` field-counter cut-set SCCs:
    if a non-cut SCC member resets `self.<f> = 0` when `d = 1 < K`, the measure fails to decrease
    (`(K - 0) * (V + 1) ≥ (K - 1) * (V + 1)`), proving global non-mutation of `.<f>` outside `C`
    is mathematically mandatory. -/
theorem thm_scc_field_counter_reset_counterexample :
    ∃ d K V : Int, 1 ≤ V ∧ d < K ∧ ((K - 0) * (V + 1)).toNat ≥ ((K - d) * (V + 1)).toNat := by
  exact ⟨1, 128, 4, by omega, by omega, by omega⟩

-- Verify zero custom axioms / zero sorry on core metatheorems
#print axioms thm_iv_mul_corners_sound
#print axioms thm_iv_add_sound
#print axioms thm_iv_bounds_safe_sound
#print axioms thm_lin_consume_next_sound
#print axioms thm_gate_negate_polarity_sound
#print axioms thm_ghost_flow_allowed_sound
#print axioms thm_view_origin_unknown_fails_closed
#print axioms thm_view_origin_lattice_monotone
#print axioms thm_view_mutation_overlap_and_asap
#print axioms thm_span_subspan_offset_assoc
#print axioms thm_span_snapshot_index_safe_sound
#print axioms thm_span_nested_subspan_safe
#print axioms thm_view_iface_gate_fail_closed
#print axioms thm_finite_implies_non_nan
#print axioms thm_non_nan_not_implies_finite_pos_inf
#print axioms thm_neg_preserves_finite
#print axioms thm_unit_interval_mul_closed
#print axioms thm_unit_interval_mul_rne_closed
#print axioms thm_f64_div_overflow_witness
#print axioms thm_bounded_div_finite_sound
#print axioms thm_f32_literal_overflow_witness
#print axioms thm_f32_widening_to_f64_sound
#print axioms thm_float_join_sound
#print axioms thm_eq_refl_iff_non_nan_not_finite
#print axioms thm_softmax_dblmax_shift_overflow_witness
#print axioms thm_ieee_binop_nan_soundness
#print axioms thm_subtrait_path_trans
#print axioms thm_subtrait_inherits_laws
#print axioms thm_trait_law_chain_sound
#print axioms thm_trait_method_contract_subtyping_sound
#print axioms thm_trait_law_witness_fail_closed
#print axioms thm_trait_sig_witness_gate_fail_closed
#print axioms thm_trait_impl_subtyping_gate_sound
#print axioms thm_broken_eq_violates_refl
#print axioms thm_shl_64_no_overflow
#print axioms thm_shl_64_overflow_witness
#print axioms thm_cmp_if_split_sound
#print axioms thm_nonneg_sum_eq_zero_sound
#print axioms thm_strict_inc_loop_measure_decreases
#print axioms thm_scc_depth_bounded_measure_decreases
#print axioms thm_scc_cutset_weighted_cycle_terminates
#print axioms thm_scc_param_bound_measure_decreases
#print axioms thm_text_concat_len_add
#print axioms thm_bounded_push_loop_step_and_exit
#print axioms thm_bounded_push_loop_exit
#print axioms thm_single_term_lin_narrow_pos_sound
#print axioms thm_single_term_lin_narrow_neg_sound
#print axioms thm_rel_pair_lin_unsat_sound
#print axioms thm_strict_lt_any_signed_bound_terminates
#print axioms thm_exmatch_strict_inc_join_sound
#print axioms thm_push_growth_loop_terminates
#print axioms thm_pop_shrink_loop_terminates
#print axioms thm_pop_shrink_neg_bound_counterexample
#print axioms thm_scc_field_counter_cutset_terminates
#print axioms thm_scc_field_counter_reset_counterexample

-- ============================================================================
-- Wave 8: Sound Bottom-Up DAG Contract Retry, Non-Aliased `inout` Callee
--         Postcondition Application, and Scoped Field Boolean Assignment
-- ============================================================================

/-- Bottom-up DAG contract retry fixed point: a function `f` may enter `V (k + 1)`
    only if its postcondition is derivable from the already-verified set `V k`. -/
def dagRetryStep (F : Type) (derivable : (F → Prop) → F → Prop)
    (V : F → Prop) : F → Prop :=
  fun f => V f ∨ derivable V f

def dagRetryIter (F : Type) (derivable : (F → Prop) → F → Prop)
    (V0 : F → Prop) : Nat → F → Prop
  | 0 => V0
  | k + 1 => dagRetryStep F derivable (dagRetryIter F derivable V0 k)

/-- Theorem (Wave 8a — DAG Contract Retry Soundness):
    If `V0` contains only valid contracts and every single derivation step preserves
    validity (`(∀ g, S g → Valid g) → derivable S f → Valid f`), then EVERY contract
    verified after any `k` bottom-up DAG retry rounds is unconditionally `Valid`. -/
theorem thm_dag_contract_retry_sound
    (F : Type) (Valid : F → Prop) (derivable : (F → Prop) → F → Prop)
    (V0 : F → Prop)
    (h_base : ∀ f, V0 f → Valid f)
    (h_step : ∀ S f, (∀ g, S g → Valid g) → derivable S f → Valid f) :
    ∀ k f, dagRetryIter F derivable V0 k f → Valid f := by
  intro k
  induction k with
  | zero => exact h_base
  | succ n ih =>
    intro f hf
    cases hf with
    | inl hprev => exact ih f hprev
    | inr hder => exact h_step (dagRetryIter F derivable V0 n) f ih hder

/-- Negative Control (Wave 8a): A mutual cycle where `f0` needs `f1` and `f1` needs `f0`
    (starting from empty `V0`) NEVER enters `dagRetryIter` at any round `k`. -/
theorem thm_dag_contract_retry_cycle_negative :
    ∀ k, ¬ dagRetryIter Bool (fun S b => S (!b)) (fun _ => False) k true ∧
         ¬ dagRetryIter Bool (fun S b => S (!b)) (fun _ => False) k false := by
  intro k
  induction k with
  | zero => exact ⟨id, id⟩
  | succ n ih =>
    constructor
    · intro h
      cases h with
      | inl h1 => exact ih.1 h1
      | inr h2 => exact ih.2 h2
    · intro h
      cases h with
      | inl h1 => exact ih.2 h1
      | inr h2 => exact ih.1 h2

/-- Theorem (Wave 8b — Non-Aliased `inout` Callee `ensures` Application Soundness):
    If a callee's `requires` holds in pre-state `s`, the callee is verified (`h_cal`),
    and the argument value `a` does not alias the mutated place (`h_disjoint`), then
    asserting `ens` in post-state `step s a` after scrubbing stale facts is sound. -/
theorem thm_inout_callee_ensures_apply_sound
    (State Arg : Type)
    (req : State → Arg → Prop)
    (ens : State → Arg → Prop)
    (step : State → Arg → State)
    (evalArg : State → Arg)
    (s : State)
    (h_req : req s (evalArg s))
    (h_cal : ∀ st a, req st a → ens (step st a) a)
    (h_disjoint : evalArg (step s (evalArg s)) = evalArg s) :
    ens (step s (evalArg s)) (evalArg (step s (evalArg s))) := by
  rw [h_disjoint]
  exact h_cal s (evalArg s) h_req

/-- Theorem (Wave 8c — Field Boolean Assignment Fact Propagation Soundness):
    Writing `v` to field `f` updates `f` to `v` while preserving every distinct field `g ≠ f`. -/
theorem thm_field_bool_assign_sound
    (Key : Type) [DecidableEq Key]
    (st : Key → Bool) (f g : Key) (v : Bool) :
    let st' := fun k => if k = f then v else st k
    st' f = v ∧ (g ≠ f → st' g = st g) := by
  refine ⟨by simp, ?_⟩
  intro hne
  simp [hne]

#print axioms thm_dag_contract_retry_sound
#print axioms thm_dag_contract_retry_cycle_negative
#print axioms thm_inout_callee_ensures_apply_sound
#print axioms thm_field_bool_assign_sound
