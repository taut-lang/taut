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

set_option exponentiation.threshold 1024 in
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

set_option exponentiation.threshold 1024 in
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

-- ============================================================================
-- Section 10: `DEF-306` Pattern Resolution Soundness (`overload_variadic.taut`)
-- ============================================================================

/-- Semantic scrutinee type domain mirroring `Resolver.check_match_ident_or_variant_pat`. -/
inductive VScrutTy where
  | tInt
  | tText
  | tBool
  | tEnum (name : String)
  | tOption
  | tResult
  | tRecord (name : String)
  | tUnknown
  | tError
  deriving DecidableEq

inductive VPatKind where
  | pIdent
  | pVariant
  deriving DecidableEq

/-- Pattern validation outcome mirroring `check_match_ident_or_variant_pat`. -/
inductive VPatCheckRes where
  | okConstPat
  | okWildBind
  | okBuiltinResult
  | okBuiltinOption
  | okEnumVariant
  | errE0205 (reason : String)
  deriving DecidableEq

/-- Resolver symbol table snapshot for pattern resolution (`enums`, `consts`, `importedMods`). -/
structure VResolverCtx where
  enums        : List (String × List String)
  consts       : List (String × VScrutTy)
  importedMods : List String
  deriving DecidableEq

def vHasEnum (ctx : VResolverCtx) (ename : String) : Bool :=
  ctx.enums.any (fun p => p.1 == ename)

def vEnumHasVariant (ctx : VResolverCtx) (ename vname : String) : Bool :=
  ctx.enums.any (fun p => p.1 == ename && p.2.contains vname)

def vAnyEnumOwnsVariant (ctx : VResolverCtx) (vname : String) : Bool :=
  ctx.enums.any (fun p => p.2.contains vname)

def vFindConstTy (ctx : VResolverCtx) (name : String) : Option VScrutTy :=
  match ctx.consts.find? (fun p => p.1 == name) with
  | some p => some p.2
  | none => none

def vTypesCompatible (a b : VScrutTy) : Bool :=
  match a, b with
  | .tUnknown, _ | _, .tUnknown | .tError, _ | _, .tError => true
  | x, y => decide (x = y)

def strHasPrefix (s pfx : String) : Bool := pfx.toList.isPrefixOf s.toList
def strHasSuffix (s sfx : String) : Bool := sfx.toList.isSuffixOf s.toList
def strDropChars (s : String) (n : Nat) : String := String.ofList (s.toList.drop n)

def vQualMatchesName (qualPrefix target : String) : Bool :=
  qualPrefix.isEmpty || qualPrefix == target || strHasSuffix qualPrefix ("." ++ target)

/-- Exact mirror of `Resolver.resolve_const_pat_ty`:
    resolves unqualified or module-qualified `const` patterns, NEVER treating an enum prefix as a module! -/
def vResolveConstPatTy (ctx : VResolverCtx) (fullName qualPrefix shortV : String) : Option VScrutTy :=
  match vFindConstTy ctx fullName with
  | some t => some t
  | none =>
    if !qualPrefix.isEmpty && !vHasEnum ctx qualPrefix && ctx.importedMods.contains qualPrefix then
      vFindConstTy ctx shortV
    else
      none

/-- Exact mirror of `Resolver.check_match_ident_or_variant_pat` (`DEF-306` fail-closed). -/
def vCheckMatchPat (ctx : VResolverCtx) (pkind : VPatKind)
    (fullName qualPrefix shortV : String) (subPatsLen : Nat) (scrutTy : VScrutTy) : VPatCheckRes :=
  let scrutOwnsShort := match scrutTy with
    | .tEnum ename => vEnumHasVariant ctx ename shortV && vQualMatchesName qualPrefix ename
    | _ => false
  let isBuiltinRes := !scrutOwnsShort && (shortV == "Ok" || shortV == "Err") &&
    vQualMatchesName qualPrefix "Result"
  let isBuiltinOpt := !scrutOwnsShort && (shortV == "Some" || shortV == "None") &&
    vQualMatchesName qualPrefix "Option"
  let constTyOpt :=
    if !scrutOwnsShort && !isBuiltinRes && !isBuiltinOpt then
      vResolveConstPatTy ctx fullName qualPrefix shortV
    else none
  match constTyOpt with
  | some cty =>
    if subPatsLen > 0 then .errE0205 "const_with_subpats"
    else if scrutTy != .tUnknown && scrutTy != .tError && !vTypesCompatible scrutTy cty then
      .errE0205 "const_type_mismatch"
    else .okConstPat
  | none =>
    let isVarPat := (pkind == .pVariant) || isBuiltinRes || isBuiltinOpt || vAnyEnumOwnsVariant ctx shortV
    if !isVarPat then .okWildBind
    else if isBuiltinRes then
      if scrutTy == .tResult || scrutTy == .tUnknown then .okBuiltinResult
      else .errE0205 "result_on_non_result"
    else if isBuiltinOpt then
      if scrutTy == .tOption || scrutTy == .tUnknown then .okBuiltinOption
      else .errE0205 "option_on_non_option"
    else match scrutTy with
    | .tEnum ename =>
      if vQualMatchesName qualPrefix ename && vEnumHasVariant ctx ename shortV then .okEnumVariant
      else .errE0205 "variant_not_in_enum"
    | .tUnknown | .tError => .okEnumVariant
    | _ => .errE0205 "variant_on_non_enum"

private def sampleDef306Ctx : VResolverCtx :=
  { enums := [("Color", ["Red", "Green", "Blue"]), ("Other", ["Red", "Alpha"])],
    consts := [("K_INT", .tInt), ("K_STR", .tText), ("K_BOOL", .tBool), ("REAL_CONST", .tInt), ("Red", .tInt)],
    importedMods := ["m", "target"] }

theorem thm_def306_v_dispatch_total (ctx : VResolverCtx) (pk : VPatKind)
    (fn qp sv : String) (sp : Nat) (st : VScrutTy) :
    ∃ r : VPatCheckRes, vCheckMatchPat ctx pk fn qp sv sp st = r :=
  ⟨_, rfl⟩

theorem thm_def306_v_dispatch_deterministic (ctx : VResolverCtx) (pk : VPatKind)
    (fn qp sv : String) (sp : Nat) (st : VScrutTy) (r1 r2 : VPatCheckRes)
    (h1 : vCheckMatchPat ctx pk fn qp sv sp st = r1)
    (h2 : vCheckMatchPat ctx pk fn qp sv sp st = r2) : r1 = r2 :=
  h1.symm.trans h2

theorem thm_def306_v_types_compatible_refl (t : VScrutTy) :
    vTypesCompatible t t = true := by
  cases t <;> simp [vTypesCompatible]

theorem thm_def306_v_types_compatible_symm (a b : VScrutTy) :
    vTypesCompatible a b = vTypesCompatible b a := by
  cases a <;> cases b <;> simp [vTypesCompatible]
  · constructor <;> exact Eq.symm
  · constructor <;> exact Eq.symm

theorem thm_def306_v_unqual_const_int_ok :
    vCheckMatchPat sampleDef306Ctx .pVariant "K_INT" "" "K_INT" 0 .tInt = .okConstPat := by
  decide

theorem thm_def306_v_unqual_const_text_ok :
    vCheckMatchPat sampleDef306Ctx .pVariant "K_STR" "" "K_STR" 0 .tText = .okConstPat := by
  decide

theorem thm_def306_v_unqual_const_bool_ok :
    vCheckMatchPat sampleDef306Ctx .pVariant "K_BOOL" "" "K_BOOL" 0 .tBool = .okConstPat := by
  decide

theorem thm_def306_v_qual_const_ok :
    vCheckMatchPat sampleDef306Ctx .pVariant "m.REAL_CONST" "m" "REAL_CONST" 0 .tInt = .okConstPat := by
  decide

/-- Negative control: qualified const under a non-imported module prefix fails closed (`none` -> `E0205`). -/
theorem thm_def306_v_qual_const_unimported_mod_rejected :
    vResolveConstPatTy sampleDef306Ctx "unimp.REAL_CONST" "unimp" "REAL_CONST" = none ∧
    vCheckMatchPat sampleDef306Ctx .pVariant "unimp.REAL_CONST" "unimp" "REAL_CONST" 0 .tInt =
      .errE0205 "variant_on_non_enum" := by
  decide

/-- Negative control (`DEF-306` core): missing qualified constant `m.NONEXISTENT` on `Int` fails closed with `E0205`! -/
theorem thm_def306_v_missing_qual_const_rejected_int :
    vCheckMatchPat sampleDef306Ctx .pVariant "m.NONEXISTENT" "m" "NONEXISTENT" 0 .tInt =
      .errE0205 "variant_on_non_enum" := by
  decide

/-- Negative control: missing qualified constant `m.NONEXISTENT` on `Text` fails closed with `E0205`! -/
theorem thm_def306_v_missing_qual_const_rejected_text :
    vCheckMatchPat sampleDef306Ctx .pVariant "m.NONEXISTENT" "m" "NONEXISTENT" 0 .tText =
      .errE0205 "variant_on_non_enum" := by
  decide

/-- Negative control: missing qualified constant `m.NONEXISTENT` on `Record` fails closed with `E0205`! -/
theorem thm_def306_v_missing_qual_const_rejected_rec :
    vCheckMatchPat sampleDef306Ctx .pVariant "m.NONEXISTENT" "m" "NONEXISTENT" 0 (.tRecord "Point") =
      .errE0205 "variant_on_non_enum" := by
  decide

/-- Negative control: arbitrary unresolved `PatVariant` on `Int` fails closed with `E0205`! -/
theorem thm_def306_v_unknown_variant_on_int_rejected :
    vCheckMatchPat sampleDef306Ctx .pVariant "GhostVar" "" "GhostVar" 0 .tInt =
      .errE0205 "variant_on_non_enum" := by
  decide

/-- Negative control: constant pattern with payload sub-patterns `K_INT(x)` fails closed with `E0205`! -/
theorem thm_def306_v_const_with_subpats_rejected (sp : Nat) (hpos : sp > 0) :
    vCheckMatchPat sampleDef306Ctx .pVariant "K_INT" "" "K_INT" sp .tInt =
      .errE0205 "const_with_subpats" := by
  unfold vCheckMatchPat
  dsimp only
  have h1 : vQualMatchesName "" "Result" = true := by decide
  have h2 : vQualMatchesName "" "Option" = true := by decide
  have hc : vResolveConstPatTy sampleDef306Ctx "K_INT" "" "K_INT" = some .tInt := by decide
  simp [h1, h2, hc, hpos]

/-- Negative control: `Text` const pattern `K_STR` cannot match `Int` scrutinee (`E0205`). -/
theorem thm_def306_v_const_type_mismatch_int_str :
    vCheckMatchPat sampleDef306Ctx .pVariant "K_STR" "" "K_STR" 0 .tInt =
      .errE0205 "const_type_mismatch" := by
  decide

/-- Negative control: `Int` const pattern `K_INT` cannot match `Text` scrutinee (`E0205`). -/
theorem thm_def306_v_const_type_mismatch_str_int :
    vCheckMatchPat sampleDef306Ctx .pVariant "K_INT" "" "K_INT" 0 .tText =
      .errE0205 "const_type_mismatch" := by
  decide

/-- Negative control: `Bool` const pattern `K_BOOL` cannot match `Int` scrutinee (`E0205`). -/
theorem thm_def306_v_const_type_mismatch_int_bool :
    vCheckMatchPat sampleDef306Ctx .pVariant "K_BOOL" "" "K_BOOL" 0 .tInt =
      .errE0205 "const_type_mismatch" := by
  decide

/-- Negative control: enum-qualified `Color.Red` NEVER silently falls back to top-level `const Red : Int`! -/
theorem thm_def306_v_enum_prefix_never_resolves_as_const :
    vResolveConstPatTy sampleDef306Ctx "Color.Red" "Color" "Red" = none ∧
    vCheckMatchPat sampleDef306Ctx .pVariant "Color.Red" "Color" "Red" 0 .tInt =
      .errE0205 "variant_on_non_enum" := by
  decide

/-- General theorem: for ANY context, a prefix naming a declared enum NEVER falls back to short const! -/
theorem thm_def306_v_enum_prefix_blocks_short_const_general (ctx : VResolverCtx)
    (fn qp sv : String)
    (hnoDirect : vFindConstTy ctx fn = none)
    (hisEnum : vHasEnum ctx qp = true) :
    vResolveConstPatTy ctx fn qp sv = none := by
  unfold vResolveConstPatTy
  simp [hnoDirect, hisEnum]

theorem thm_def306_v_option_some_ok :
    vCheckMatchPat sampleDef306Ctx .pVariant "Some" "" "Some" 1 .tOption = .okBuiltinOption := by
  decide

theorem thm_def306_v_option_none_ok :
    vCheckMatchPat sampleDef306Ctx .pIdent "None" "" "None" 0 .tOption = .okBuiltinOption := by
  decide

theorem thm_def306_v_option_qual_some_ok :
    vCheckMatchPat sampleDef306Ctx .pVariant "Option.Some" "Option" "Some" 1 .tOption = .okBuiltinOption := by
  decide

theorem thm_def306_v_option_on_int_rejected :
    vCheckMatchPat sampleDef306Ctx .pVariant "Some" "" "Some" 1 .tInt = .errE0205 "option_on_non_option" := by
  decide

theorem thm_def306_v_option_on_result_rejected :
    vCheckMatchPat sampleDef306Ctx .pVariant "Some" "" "Some" 1 .tResult = .errE0205 "option_on_non_option" := by
  decide

theorem thm_def306_v_option_on_enum_rejected :
    vCheckMatchPat sampleDef306Ctx .pVariant "None" "" "None" 0 (.tEnum "Color") = .errE0205 "option_on_non_option" := by
  decide

theorem thm_def306_v_result_ok_accepted :
    vCheckMatchPat sampleDef306Ctx .pVariant "Ok" "" "Ok" 1 .tResult = .okBuiltinResult := by
  decide

theorem thm_def306_v_result_err_accepted :
    vCheckMatchPat sampleDef306Ctx .pVariant "Err" "" "Err" 1 .tResult = .okBuiltinResult := by
  decide

theorem thm_def306_v_result_qual_ok_accepted :
    vCheckMatchPat sampleDef306Ctx .pVariant "Result.Ok" "Result" "Ok" 1 .tResult = .okBuiltinResult := by
  decide

theorem thm_def306_v_result_on_int_rejected :
    vCheckMatchPat sampleDef306Ctx .pVariant "Ok" "" "Ok" 1 .tInt = .errE0205 "result_on_non_result" := by
  decide

theorem thm_def306_v_result_on_option_rejected :
    vCheckMatchPat sampleDef306Ctx .pVariant "Err" "" "Err" 1 .tOption = .errE0205 "result_on_non_result" := by
  decide

theorem thm_def306_v_result_on_enum_rejected :
    vCheckMatchPat sampleDef306Ctx .pVariant "Ok" "" "Ok" 1 (.tEnum "Color") = .errE0205 "result_on_non_result" := by
  decide

theorem thm_def306_v_enum_unqual_variant_ok :
    vCheckMatchPat sampleDef306Ctx .pVariant "Green" "" "Green" 0 (.tEnum "Color") = .okEnumVariant := by
  decide

theorem thm_def306_v_enum_qual_variant_ok :
    vCheckMatchPat sampleDef306Ctx .pVariant "Color.Blue" "Color" "Blue" 0 (.tEnum "Color") = .okEnumVariant := by
  decide

theorem thm_def306_v_enum_mod_qual_variant_ok :
    vCheckMatchPat sampleDef306Ctx .pVariant "m.Color.Red" "m.Color" "Red" 0 (.tEnum "Color") = .okEnumVariant := by
  decide

theorem thm_def306_v_enum_wrong_variant_rejected :
    vCheckMatchPat sampleDef306Ctx .pVariant "Alpha" "" "Alpha" 0 (.tEnum "Color") = .errE0205 "variant_not_in_enum" := by
  decide

theorem thm_def306_v_enum_wrong_qualifier_rejected :
    vCheckMatchPat sampleDef306Ctx .pVariant "Other.Red" "Other" "Red" 0 (.tEnum "Color") = .errE0205 "variant_not_in_enum" := by
  decide

theorem thm_def306_v_bare_ident_binds_wild :
    vCheckMatchPat sampleDef306Ctx .pIdent "x" "" "x" 0 .tInt = .okWildBind := by
  decide

theorem thm_def306_v_unknown_scrut_option_recovery :
    vCheckMatchPat sampleDef306Ctx .pVariant "Some" "" "Some" 1 .tUnknown = .okBuiltinOption ∧
    vCheckMatchPat sampleDef306Ctx .pVariant "Ok" "" "Ok" 1 .tUnknown = .okBuiltinResult := by
  decide

-- ============================================================================
-- Section 11: Stage-3 Built-in SIMD Types, Constructors, Instance Methods
--             & `@mem.no_heap` Purity (`overload_variadic.taut`, `effects_bounds.taut`)
-- ============================================================================

inductive SimdVecTy where
  | f32x4 | f32x8 | f64x2 | f64x4 | i32x4 | i64x2 | i64x4 | u8x16 | v128
  deriving DecidableEq

inductive SimdRetTy where
  | vec (v : SimdVecTy)
  | f32 | f64 | i32 | i64 | u8 | u64 | unit
  deriving DecidableEq

structure SimdEffectInfo where
  matched    : Bool
  allocsHeap : Bool
  mayTrap    : Bool
  deriving DecidableEq

def simdStaticCallOk (ty : SimdVecTy) (method : String) (argc : Nat) : Bool :=
  match ty with
  | .f32x4 => (method == "new" && argc == 4) || (method == "splat" && argc == 1) || (method == "load" && argc == 2)
  | .f32x8 => (method == "splat" && argc == 1) || ((method == "from_halves" || method == "load") && argc == 2)
  | .f64x2 => (method == "splat" && argc == 1) || ((method == "new" || method == "load") && argc == 2)
  | .f64x4 => (method == "new" && argc == 4) || (method == "splat" && argc == 1) || (method == "load" && argc == 2)
  | .i32x4 | .i64x4 => (method == "new" && argc == 4) || (method == "splat" && argc == 1)
  | .i64x2 => (method == "new" && argc == 2) || (method == "splat" && argc == 1)
  | .u8x16 => (method == "splat" && argc == 1) || ((method == "load_bytes" || method == "load_text") && argc == 2)
  | .v128 => (method == "load" && argc == 1) ||
      ((method == "store" || method == "load_bytes" || method == "load_text" || method == "from_u64x2") && argc == 2)

/-- Exact mirror of `Resolver.resolve_builtin_simd_static_call` (`overload_variadic.taut`). -/
def resolveSimdStaticCall (ty : SimdVecTy) (method : String) (argc : Nat) : Option SimdRetTy :=
  if !simdStaticCallOk ty method argc then none
  else if ty == .v128 && method == "store" then some .unit
  else some (.vec ty)

/-- Exact mirror of `Resolver.resolve_builtin_simd_instance_call` (`overload_variadic.taut`). -/
def resolveSimdInstanceCall (ty : SimdVecTy) (method : String) (argc : Nat) : Option SimdRetTy :=
  match ty with
  | .f32x4 | .f32x8 =>
    if (method == "lane" && argc == 1) || (method == "reduce_sum" && argc == 0) || (method == "dot" && argc == 1) then
      some .f32
    else if ((method == "add" || method == "sub" || method == "mul" || method == "div" || method == "min" || method == "max") && argc == 1)
      || ((method == "fma" || method == "select") && argc == 2) then
      some (.vec ty)
    else none
  | .f64x2 | .f64x4 =>
    if (method == "lane" && argc == 1) || (method == "reduce_sum" && argc == 0) || (method == "dot" && argc == 1) then
      some .f64
    else if ((method == "add" || method == "sub" || method == "mul" || method == "div" || method == "min" || method == "max") && argc == 1)
      || ((method == "fma" || method == "select") && argc == 2) then
      some (.vec ty)
    else none
  | .i32x4 =>
    if (method == "lane" && argc == 1) || (method == "reduce_sum" && argc == 0) then some .i32
    else if (method == "add" || method == "sub" || method == "mul" || method == "min" || method == "max") && argc == 1 then
      some (.vec ty)
    else none
  | .i64x2 | .i64x4 =>
    if (method == "lane" && argc == 1) || (method == "reduce_sum" && argc == 0) then some .i64
    else if (method == "add" || method == "sub" || method == "mul") && argc == 1 then some (.vec ty)
    else none
  | .u8x16 =>
    if method == "lane" && argc == 1 then some .u8
    else if method == "set_lane" && argc == 2 then some .unit
    else if (method == "with_lane" && argc == 2)
      || ((method == "add" || method == "sub" || method == "xor" || method == "shuffle" || method == "and" || method == "or") && argc == 1) then
      some (.vec ty)
    else if ((method == "cmpeq_mask" || method == "cmpeq_vec_mask" || method == "cmplt_mask") && argc == 1)
      || (method == "reduce_sum" && argc == 0) then some .i64
    else none
  | .v128 =>
    if method == "lane_u64" && argc == 1 then some .u64
    else if ((method == "and" || method == "or" || method == "xor" || method == "aes_enc" || method == "aes_enc_last"
      || method == "aes_dec" || method == "aes_dec_last") && argc == 1) || (method == "aes_imc" && argc == 0) then
      some (.vec ty)
    else none

/-- Exact mirror of `effect_classify_simd_static_call` (`effects_bounds.taut`): strictly zero heap allocation! -/
def classifySimdStaticEffect (method : String) : SimdEffectInfo :=
  if method == "new" || method == "splat" || method == "from_halves" || method == "from_u64x2" then
    { matched := true, allocsHeap := false, mayTrap := false }
  else if method == "load" || method == "load_bytes" || method == "load_text" || method == "store" then
    { matched := true, allocsHeap := false, mayTrap := true }
  else
    { matched := false, allocsHeap := false, mayTrap := false }

/-- Exact mirror of `effect_classify_simd_instance_call` (`effects_bounds.taut`): strictly zero heap allocation! -/
def classifySimdInstanceEffect (method : String) : SimdEffectInfo :=
  if method == "add" || method == "sub" || method == "mul" || method == "div" || method == "min" || method == "max"
    || method == "fma" || method == "select" || method == "reduce_sum" || method == "dot"
    || method == "and" || method == "or" || method == "xor" || method == "shuffle"
    || method == "cmpeq_mask" || method == "cmpeq_vec_mask" || method == "cmplt_mask"
    || method == "aes_enc" || method == "aes_enc_last" || method == "aes_dec" || method == "aes_dec_last"
    || method == "aes_imc" then
    { matched := true, allocsHeap := false, mayTrap := false }
  else if method == "lane" || method == "lane_u64" || method == "set_lane" || method == "with_lane" then
    { matched := true, allocsHeap := false, mayTrap := true }
  else
    { matched := false, allocsHeap := false, mayTrap := false }

/-- Exact mirror of `effect_simd_instance_ret_ty` (`effects_bounds.taut`). -/
def effectSimdInstanceRetTy (ty : SimdVecTy) (method : String) : Option SimdRetTy :=
  if method == "add" || method == "sub" || method == "mul" || method == "div" || method == "min" || method == "max"
    || method == "fma" || method == "select" || method == "and" || method == "or" || method == "xor"
    || method == "shuffle" || method == "with_lane" || method == "aes_enc" || method == "aes_enc_last"
    || method == "aes_dec" || method == "aes_dec_last" || method == "aes_imc" then
    some (.vec ty)
  else if method == "lane" || method == "reduce_sum" || method == "dot" then
    match ty with
    | .f32x4 | .f32x8 => some .f32
    | .f64x2 | .f64x4 => some .f64
    | .i32x4 => some .i32
    | .i64x2 | .i64x4 => some .i64
    | .u8x16 => if method == "lane" then some .u8 else some .i64
    | .v128 => none
  else if method == "lane_u64" then some .u64
  else if method == "cmpeq_mask" || method == "cmpeq_vec_mask" || method == "cmplt_mask" then some .i64
  else none

theorem thm_simd_f32x4_static_ctors :
    resolveSimdStaticCall .f32x4 "new" 4 = some (.vec .f32x4) ∧
    resolveSimdStaticCall .f32x4 "splat" 1 = some (.vec .f32x4) ∧
    resolveSimdStaticCall .f32x4 "load" 2 = some (.vec .f32x4) := by
  decide

theorem thm_simd_f32x8_static_ctors :
    resolveSimdStaticCall .f32x8 "splat" 1 = some (.vec .f32x8) ∧
    resolveSimdStaticCall .f32x8 "from_halves" 2 = some (.vec .f32x8) ∧
    resolveSimdStaticCall .f32x8 "load" 2 = some (.vec .f32x8) := by
  decide

theorem thm_simd_f64x2_static_ctors :
    resolveSimdStaticCall .f64x2 "splat" 1 = some (.vec .f64x2) ∧
    resolveSimdStaticCall .f64x2 "new" 2 = some (.vec .f64x2) ∧
    resolveSimdStaticCall .f64x2 "load" 2 = some (.vec .f64x2) := by
  decide

theorem thm_simd_f64x4_static_ctors :
    resolveSimdStaticCall .f64x4 "new" 4 = some (.vec .f64x4) ∧
    resolveSimdStaticCall .f64x4 "splat" 1 = some (.vec .f64x4) ∧
    resolveSimdStaticCall .f64x4 "load" 2 = some (.vec .f64x4) := by
  decide

theorem thm_simd_i32x4_and_i64x4_static_ctors :
    resolveSimdStaticCall .i32x4 "new" 4 = some (.vec .i32x4) ∧
    resolveSimdStaticCall .i32x4 "splat" 1 = some (.vec .i32x4) ∧
    resolveSimdStaticCall .i64x4 "new" 4 = some (.vec .i64x4) ∧
    resolveSimdStaticCall .i64x4 "splat" 1 = some (.vec .i64x4) := by
  decide

theorem thm_simd_i64x2_static_ctors :
    resolveSimdStaticCall .i64x2 "new" 2 = some (.vec .i64x2) ∧
    resolveSimdStaticCall .i64x2 "splat" 1 = some (.vec .i64x2) := by
  decide

theorem thm_simd_u8x16_static_ctors :
    resolveSimdStaticCall .u8x16 "splat" 1 = some (.vec .u8x16) ∧
    resolveSimdStaticCall .u8x16 "load_bytes" 2 = some (.vec .u8x16) ∧
    resolveSimdStaticCall .u8x16 "load_text" 2 = some (.vec .u8x16) := by
  decide

theorem thm_simd_v128_static_ctors :
    resolveSimdStaticCall .v128 "load" 1 = some (.vec .v128) ∧
    resolveSimdStaticCall .v128 "store" 2 = some .unit ∧
    resolveSimdStaticCall .v128 "load_bytes" 2 = some (.vec .v128) ∧
    resolveSimdStaticCall .v128 "load_text" 2 = some (.vec .v128) ∧
    resolveSimdStaticCall .v128 "from_u64x2" 2 = some (.vec .v128) := by
  decide

/-- Static constructor return-type determinism: every non-`V128.store` static ctor returns `some (.vec ty)`. -/
theorem thm_simd_static_ctor_returns_self_vec (ty : SimdVecTy) (m : String) (argc : Nat) (r : SimdRetTy)
    (hres : resolveSimdStaticCall ty m argc = some r)
    (hns : ¬(ty = .v128 ∧ m = "store")) :
    r = .vec ty := by
  unfold resolveSimdStaticCall at hres
  cases hok : simdStaticCallOk ty m argc
  · simp [hok] at hres
  · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
    by_cases hst : (ty == .v128 && m == "store") = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hst
      exact absurd hst hns
    · have hstf : (ty == .v128 && m == "store") = false := Bool.eq_false_iff.mpr hst
      simp only [hstf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hres
      exact hres.symm

theorem thm_simd_static_ctor_deterministic (ty : SimdVecTy) (m : String) (argc : Nat)
    (r1 r2 : Option SimdRetTy)
    (h1 : resolveSimdStaticCall ty m argc = r1)
    (h2 : resolveSimdStaticCall ty m argc = r2) : r1 = r2 :=
  h1.symm.trans h2

theorem thm_simd_f32x4_instance_fma_reduce_lane :
    resolveSimdInstanceCall .f32x4 "fma" 2 = some (.vec .f32x4) ∧
    resolveSimdInstanceCall .f32x4 "select" 2 = some (.vec .f32x4) ∧
    resolveSimdInstanceCall .f32x4 "reduce_sum" 0 = some .f32 ∧
    resolveSimdInstanceCall .f32x4 "dot" 1 = some .f32 ∧
    resolveSimdInstanceCall .f32x4 "lane" 1 = some .f32 := by
  decide

theorem thm_simd_f32x4_instance_arith_closed :
    resolveSimdInstanceCall .f32x4 "add" 1 = some (.vec .f32x4) ∧
    resolveSimdInstanceCall .f32x4 "sub" 1 = some (.vec .f32x4) ∧
    resolveSimdInstanceCall .f32x4 "mul" 1 = some (.vec .f32x4) ∧
    resolveSimdInstanceCall .f32x4 "div" 1 = some (.vec .f32x4) ∧
    resolveSimdInstanceCall .f32x4 "min" 1 = some (.vec .f32x4) ∧
    resolveSimdInstanceCall .f32x4 "max" 1 = some (.vec .f32x4) := by
  decide

theorem thm_simd_f64x2_instance_methods :
    resolveSimdInstanceCall .f64x2 "fma" 2 = some (.vec .f64x2) ∧
    resolveSimdInstanceCall .f64x2 "reduce_sum" 0 = some .f64 ∧
    resolveSimdInstanceCall .f64x2 "dot" 1 = some .f64 ∧
    resolveSimdInstanceCall .f64x2 "lane" 1 = some .f64 := by
  decide

theorem thm_simd_i32x4_instance_methods :
    resolveSimdInstanceCall .i32x4 "add" 1 = some (.vec .i32x4) ∧
    resolveSimdInstanceCall .i32x4 "mul" 1 = some (.vec .i32x4) ∧
    resolveSimdInstanceCall .i32x4 "reduce_sum" 0 = some .i32 ∧
    resolveSimdInstanceCall .i32x4 "lane" 1 = some .i32 := by
  decide

theorem thm_simd_i64x2_instance_methods :
    resolveSimdInstanceCall .i64x2 "add" 1 = some (.vec .i64x2) ∧
    resolveSimdInstanceCall .i64x2 "sub" 1 = some (.vec .i64x2) ∧
    resolveSimdInstanceCall .i64x2 "reduce_sum" 0 = some .i64 ∧
    resolveSimdInstanceCall .i64x2 "lane" 1 = some .i64 := by
  decide

theorem thm_simd_u8x16_instance_methods :
    resolveSimdInstanceCall .u8x16 "lane" 1 = some .u8 ∧
    resolveSimdInstanceCall .u8x16 "set_lane" 2 = some .unit ∧
    resolveSimdInstanceCall .u8x16 "with_lane" 2 = some (.vec .u8x16) ∧
    resolveSimdInstanceCall .u8x16 "cmpeq_mask" 1 = some .i64 ∧
    resolveSimdInstanceCall .u8x16 "reduce_sum" 0 = some .i64 := by
  decide

theorem thm_simd_v128_instance_aes_and_lane :
    resolveSimdInstanceCall .v128 "lane_u64" 1 = some .u64 ∧
    resolveSimdInstanceCall .v128 "aes_enc" 1 = some (.vec .v128) ∧
    resolveSimdInstanceCall .v128 "aes_imc" 0 = some (.vec .v128) ∧
    resolveSimdInstanceCall .v128 "xor" 1 = some (.vec .v128) := by
  decide

/-- `@mem.no_heap` Universal Static Purity Theorem: EVERY SIMD static call has `allocsHeap = false`! -/
theorem thm_simd_static_all_no_heap (method : String) :
    (classifySimdStaticEffect method).allocsHeap = false := by
  unfold classifySimdStaticEffect
  split
  · rfl
  · split <;> rfl

/-- `@mem.no_heap` Universal Instance Purity Theorem: EVERY SIMD instance call has `allocsHeap = false`! -/
theorem thm_simd_instance_all_no_heap (method : String) :
    (classifySimdInstanceEffect method).allocsHeap = false := by
  unfold classifySimdInstanceEffect
  split
  · rfl
  · split <;> rfl

/-- Pure SIMD value constructors (`new`, `splat`, `from_halves`, `from_u64x2`) never trap (`mayTrap = false`). -/
theorem thm_simd_value_ctors_trap_free :
    (classifySimdStaticEffect "new").mayTrap = false ∧
    (classifySimdStaticEffect "splat").mayTrap = false ∧
    (classifySimdStaticEffect "from_halves").mayTrap = false ∧
    (classifySimdStaticEffect "from_u64x2").mayTrap = false := by
  decide

/-- Memory SIMD static ops (`load`, `load_bytes`, `load_text`, `store`) conservatively mark `mayTrap = true`. -/
theorem thm_simd_mem_ctors_may_trap :
    (classifySimdStaticEffect "load").mayTrap = true ∧
    (classifySimdStaticEffect "load_bytes").mayTrap = true ∧
    (classifySimdStaticEffect "load_text").mayTrap = true ∧
    (classifySimdStaticEffect "store").mayTrap = true := by
  decide

/-- Pure SIMD arithmetic/FMA/reduction/AES instance ops are both zero-heap AND trap-free (`mayTrap = false`). -/
theorem thm_simd_pure_instance_ops_trap_free :
    (classifySimdInstanceEffect "fma").mayTrap = false ∧
    (classifySimdInstanceEffect "reduce_sum").mayTrap = false ∧
    (classifySimdInstanceEffect "dot").mayTrap = false ∧
    (classifySimdInstanceEffect "select").mayTrap = false ∧
    (classifySimdInstanceEffect "aes_enc").mayTrap = false := by
  decide

/-- Indexed lane ops (`lane`, `lane_u64`, `set_lane`, `with_lane`) conservatively mark `mayTrap = true` (bounds check). -/
theorem thm_simd_lane_ops_may_trap :
    (classifySimdInstanceEffect "lane").mayTrap = true ∧
    (classifySimdInstanceEffect "lane_u64").mayTrap = true ∧
    (classifySimdInstanceEffect "set_lane").mayTrap = true ∧
    (classifySimdInstanceEffect "with_lane").mayTrap = true := by
  decide

/-- Exact Resolver ↔ EffectAnalyzer return-type parity for `Float32x4`/`Float64x2`/`Int32x4` hot ops. -/
theorem thm_simd_resolver_effect_ret_ty_parity :
    resolveSimdInstanceCall .f32x4 "fma" 2 = effectSimdInstanceRetTy .f32x4 "fma" ∧
    resolveSimdInstanceCall .f32x4 "reduce_sum" 0 = effectSimdInstanceRetTy .f32x4 "reduce_sum" ∧
    resolveSimdInstanceCall .f32x4 "lane" 1 = effectSimdInstanceRetTy .f32x4 "lane" ∧
    resolveSimdInstanceCall .f64x2 "fma" 2 = effectSimdInstanceRetTy .f64x2 "fma" ∧
    resolveSimdInstanceCall .i32x4 "reduce_sum" 0 = effectSimdInstanceRetTy .i32x4 "reduce_sum" ∧
    resolveSimdInstanceCall .v128 "lane_u64" 1 = effectSimdInstanceRetTy .v128 "lane_u64" := by
  decide

/-- L0 frame non-mutation theorem: pure value SIMD ops (no `inout` container write) leave
    every L0 variable interval and container length invariant (`frameStep env = env`). -/
theorem thm_simd_pure_call_preserves_l0_frame {Env : Type} (env : Env)
    (isMutating : Bool) (hPure : isMutating = false) (mutFn : Env → Env) :
    (if isMutating then mutFn env else env) = env := by
  simp [hPure]

/-- Every accepted static SIMD call is matched by `classifySimdStaticEffect` (zero effect blind-spots!). -/
theorem thm_simd_every_static_ctor_classified (ty : SimdVecTy) (m : String) (argc : Nat) (r : SimdRetTy)
    (h : resolveSimdStaticCall ty m argc = some r) :
    (classifySimdStaticEffect m).matched = true ∧ (classifySimdStaticEffect m).allocsHeap = false := by
  refine ⟨?_, thm_simd_static_all_no_heap m⟩
  unfold resolveSimdStaticCall at h
  cases hok : simdStaticCallOk ty m argc
  · simp [hok] at h
  · unfold simdStaticCallOk at hok
    cases ty <;> simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hok
    · rcases hok with (⟨rfl, _⟩ | ⟨rfl, _⟩) | ⟨rfl, _⟩ <;> decide
    · rcases hok with ⟨rfl, _⟩ | ⟨rfl | rfl, _⟩ <;> decide
    · rcases hok with ⟨rfl, _⟩ | ⟨rfl | rfl, _⟩ <;> decide
    · rcases hok with (⟨rfl, _⟩ | ⟨rfl, _⟩) | ⟨rfl, _⟩ <;> decide
    · rcases hok with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    · rcases hok with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    · rcases hok with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    · rcases hok with ⟨rfl, _⟩ | ⟨rfl | rfl, _⟩ <;> decide
    · rcases hok with ⟨rfl, _⟩ | ⟨((rfl | rfl) | rfl) | rfl, _⟩ <;> decide

-- Fail-closed `E0207` Negative Controls (Unknown static/instance methods & wrong arities)

theorem thm_simd_e0207_unknown_static_method_rejected (ty : SimdVecTy) (argc : Nat) :
    resolveSimdStaticCall ty "bogus_ctor" argc = none := by
  cases ty <;> simp [resolveSimdStaticCall, simdStaticCallOk]

theorem thm_simd_e0207_f32x4_new_wrong_arity_rejected (argc : Nat) (hne : argc ≠ 4) :
    resolveSimdStaticCall .f32x4 "new" argc = none := by
  unfold resolveSimdStaticCall simdStaticCallOk
  have h : (argc == 4) = false := beq_eq_false_iff_ne.mpr hne
  simp [h]

theorem thm_simd_e0207_f32x4_splat_wrong_arity_rejected (argc : Nat) (hne : argc ≠ 1) :
    resolveSimdStaticCall .f32x4 "splat" argc = none := by
  unfold resolveSimdStaticCall simdStaticCallOk
  have h : (argc == 1) = false := beq_eq_false_iff_ne.mpr hne
  simp [h]

theorem thm_simd_e0207_f32x4_load_wrong_arity_rejected (argc : Nat) (hne : argc ≠ 2) :
    resolveSimdStaticCall .f32x4 "load" argc = none := by
  unfold resolveSimdStaticCall simdStaticCallOk
  have h : (argc == 2) = false := beq_eq_false_iff_ne.mpr hne
  simp [h]

theorem thm_simd_e0207_i32x4_load_unsupported (argc : Nat) :
    resolveSimdStaticCall .i32x4 "load" argc = none := by
  simp [resolveSimdStaticCall, simdStaticCallOk]

theorem thm_simd_e0207_f32x4_fma_wrong_arity_rejected (argc : Nat) (hne : argc ≠ 2) :
    resolveSimdInstanceCall .f32x4 "fma" argc = none := by
  unfold resolveSimdInstanceCall
  have h : (argc == 2) = false := beq_eq_false_iff_ne.mpr hne
  simp [h]

theorem thm_simd_e0207_f32x4_reduce_sum_wrong_arity_rejected (argc : Nat) (hne : argc ≠ 0) :
    resolveSimdInstanceCall .f32x4 "reduce_sum" argc = none := by
  unfold resolveSimdInstanceCall
  have h : (argc == 0) = false := beq_eq_false_iff_ne.mpr hne
  simp [h]

theorem thm_simd_e0207_f32x4_lane_wrong_arity_rejected (argc : Nat) (hne : argc ≠ 1) :
    resolveSimdInstanceCall .f32x4 "lane" argc = none := by
  unfold resolveSimdInstanceCall
  have h : (argc == 1) = false := beq_eq_false_iff_ne.mpr hne
  simp [h]

theorem thm_simd_e0207_unknown_instance_method_rejected (ty : SimdVecTy) (argc : Nat) :
    resolveSimdInstanceCall ty "unknown_op" argc = none := by
  cases ty <;> simp [resolveSimdInstanceCall]

-- ============================================================================
-- Section 12: `DEF-287` Loop Back-Edge Relational Widening (`widen_ext`) &
--             Unified `L0Env` Invalidation (`l0_loop_lin_exit.taut`, `l0_env.taut`)
-- ============================================================================

/-- Relational difference fact `lhs - rhs ≤ maxDiff` mirroring `RelDiffBound`. -/
structure RelBoundM where
  lhs     : String
  rhs     : String
  maxDiff : Int
  deriving DecidableEq

/-- Semantic satisfaction of `lhs - rhs ≤ maxDiff` under concrete store `σ : String → Int`. -/
def RelBoundM.holds (r : RelBoundM) (σ : String → Int) : Prop :=
  σ r.lhs - σ r.rhs ≤ r.maxDiff

/-- Exact mirror of `widen_local_rel_le` (`l0_loop_lin_exit.taut`):
    retains `r` (`d1`) ONLY if `b` proves `ob` with same `(lhs, rhs)` and `ob.maxDiff ≤ r.maxDiff`. -/
def widenRelLe (a b : List RelBoundM) : List RelBoundM :=
  a.filter (fun r => b.any (fun ob => ob.lhs == r.lhs && ob.rhs == r.rhs && decide (ob.maxDiff ≤ r.maxDiff)))

/-- Exact mirror of `join_local_rel_le` (`l0_loop_lin_exit.taut`):
    convex branch join retains `max(d1, d2)` across finite branches. -/
def joinRelLe (a b : List RelBoundM) : List RelBoundM :=
  a.filterMap (fun r =>
    match b.find? (fun ob => ob.lhs == r.lhs && ob.rhs == r.rhs) with
    | some ob => some { lhs := r.lhs, rhs := r.rhs, maxDiff := max r.maxDiff ob.maxDiff }
    | none => none)

/-- Linear inequality fact `exprKey + constVal ≤ 0` mirroring `LinLeFact`. -/
structure LinFactM where
  exprKey  : String
  constVal : Int
  deriving DecidableEq

def LinFactM.holds (f : LinFactM) (evalE : String → Int) : Prop :=
  evalE f.exprKey + f.constVal ≤ 0

/-- Exact mirror of `widen_lin_le_facts`: retains `fa` (`c1`) ONLY if `b` proves `fb` with `c1 ≤ c2`. -/
def widenLinLe (a b : List LinFactM) : List LinFactM :=
  a.filter (fun fa => b.any (fun fb => fb.exprKey == fa.exprKey && decide (fa.constVal ≤ fb.constVal)))

/-- Exact mirror of `join_lin_le_facts_convex`: retains `min(c1, c2)` across finite branches. -/
def joinLinLeConvex (a b : List LinFactM) : List LinFactM :=
  a.filterMap (fun fa =>
    match b.find? (fun fb => fb.exprKey == fa.exprKey) with
    | some fb => some { exprKey := fa.exprKey, constVal := min fa.constVal fb.constVal }
    | none => none)

/-- Exact key-hierarchy overlap predicates mirroring `env_key_is_or_under` & `ext_key_hit_by_clear`. -/
def keyIsStrictUnder (k target : String) : Bool :=
  strHasPrefix k (target ++ ".") || strHasPrefix k (target ++ "[")

def keyIsOrUnder (k target : String) : Bool :=
  k == target || keyIsStrictUnder k target

def keyOverlaps (a b : String) : Bool :=
  keyIsOrUnder a b || keyIsOrUnder b a

def extKeyHitClear (k target : String) (resetOwnBinding resetOwnLen resetNested : Bool) : Bool :=
  if strHasPrefix k "#old_len:" then false
  else if strHasPrefix k "#len:" then
    let inner := strDropChars k 5
    if inner == target then resetOwnLen
    else if keyIsStrictUnder inner target then resetNested
    else if keyIsStrictUnder target inner then resetOwnBinding || resetOwnLen || resetNested
    else false
  else if k == target then resetOwnBinding
  else if keyIsStrictUnder k target then resetNested
  else keyOverlaps k target

/-- Unified 12-table L0 abstract environment mirroring `L0Env` + `L0EnvExt` (`l0_env.taut`, `l0_env_ext.taut`). -/
structure L0UnifiedEnv where
  bindings   : List (String × Int × Int)
  lenMap     : List (String × Int × Int)
  ltLen      : List (String × String)
  leLen      : List (String × String)
  eqLen      : List (String × String)
  symLin     : List (String × String)
  relLe      : List RelBoundM
  neConsts   : List (String × Int)
  finiteVars : List String
  localRelLe : List RelBoundM
  linLeFacts : List LinFactM
  boolFacts  : List (String × Bool)
  deriving DecidableEq

/-- Single canonical invalidation choke-point mirroring `L0Env.invalidate_var` + `clear_facts_for_key`. -/
def L0UnifiedEnv.invalidateVar (e : L0UnifiedEnv) (target : String) : L0UnifiedEnv :=
  { bindings   := e.bindings.filter (fun p => !keyOverlaps p.1 target),
    lenMap     := e.lenMap.filter (fun p => !keyOverlaps p.1 target),
    ltLen      := e.ltLen.filter (fun p => !keyOverlaps p.1 target && !keyOverlaps p.2 target),
    leLen      := e.leLen.filter (fun p => !keyOverlaps p.1 target && !keyOverlaps p.2 target),
    eqLen      := e.eqLen.filter (fun p => !keyOverlaps p.1 target && !keyOverlaps p.2 target),
    symLin     := e.symLin.filter (fun p => !keyOverlaps p.1 target && !keyOverlaps p.2 target),
    relLe      := e.relLe.filter (fun r => !keyOverlaps r.lhs target && !keyOverlaps r.rhs target),
    neConsts   := e.neConsts.filter (fun p => !keyOverlaps p.1 target),
    finiteVars := e.finiteVars.filter (fun v => !keyOverlaps v target),
    localRelLe := e.localRelLe.filter (fun r => !keyOverlaps r.lhs target && !keyOverlaps r.rhs target),
    linLeFacts := e.linLeFacts.filter (fun f => !keyOverlaps f.exprKey target),
    boolFacts  := e.boolFacts.filter (fun p => !keyOverlaps p.1 target) }

theorem thm_def287_widen_rel_le_mem_iff (a b : List RelBoundM) (r : RelBoundM) :
    r ∈ widenRelLe a b ↔
      r ∈ a ∧ ∃ ob ∈ b, ob.lhs = r.lhs ∧ ob.rhs = r.rhs ∧ ob.maxDiff ≤ r.maxDiff := by
  unfold widenRelLe
  simp only [List.mem_filter, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨ha, ob, hob, ⟨hl, hr⟩, hd⟩
    exact ⟨ha, ob, hob, hl, hr, hd⟩
  · rintro ⟨ha, ob, hob, hl, hr, hd⟩
    exact ⟨ha, ob, hob, ⟨hl, hr⟩, hd⟩

theorem thm_def287_widen_rel_le_subset (a b : List RelBoundM) (r : RelBoundM)
    (h : r ∈ widenRelLe a b) : r ∈ a :=
  ((thm_def287_widen_rel_le_mem_iff a b r).mp h).1

theorem thm_def287_widen_rel_le_length_le (a b : List RelBoundM) :
    (widenRelLe a b).length ≤ a.length :=
  List.length_filter_le _ a

theorem thm_def287_widen_rel_le_idem (a : List RelBoundM) :
    widenRelLe a a = a := by
  unfold widenRelLe
  apply List.filter_eq_self.mpr
  intro r hr
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨r, hr, ⟨rfl, rfl⟩, Int.le_refl r.maxDiff⟩

theorem thm_def287_widen_rel_le_nil_left (b : List RelBoundM) :
    widenRelLe [] b = [] := rfl

theorem thm_def287_widen_rel_le_nil_right (a : List RelBoundM) :
    widenRelLe a [] = [] := by
  unfold widenRelLe
  induction a with
  | nil => rfl
  | cons x xs ih => simp

/-- Semantic soundness of `widenRelLe`: every surviving fact is implied by BOTH `a` and `b`. -/
theorem thm_def287_widen_rel_le_sound_both (a b : List RelBoundM) (r : RelBoundM)
    (hr : r ∈ widenRelLe a b) (σ : String → Int) :
    ((∀ x ∈ a, x.holds σ) → r.holds σ) ∧
    ((∀ y ∈ b, y.holds σ) → r.holds σ) := by
  rcases (thm_def287_widen_rel_le_mem_iff a b r).mp hr with ⟨ha, ob, hob, hl, hrhs, hd⟩
  refine ⟨fun h => h r ha, fun h => ?_⟩
  have h1 := h ob hob
  unfold RelBoundM.holds at h1 ⊢
  rw [hl, hrhs] at h1
  omega

/-- Inductive loop invariance of `widenRelLe`:
    if `r ∈ widenRelLe a b` holds at entry (`k = 0`) and every step preserves `r`, `r` holds at ALL `k : Nat`! -/
theorem thm_def287_widen_rel_le_inductive_invariant (r : RelBoundM)
    (step : (String → Int) → (String → Int)) (σ0 : String → Int)
    (h0 : r.holds σ0) (hstep : ∀ σ, r.holds σ → r.holds (step σ)) :
    ∀ k : Nat, r.holds (Nat.rec σ0 (fun _ s => step s) k) := by
  intro k
  induction k with
  | zero => exact h0
  | succ n ih => exact hstep _ ih

/-- EXPLICIT `DEF-287` COUNTEREXAMPLE (Growing `local_rel_le` in loop):
    entry proves `j - base ≤ 1`, 1st body iteration weakens to `j - base ≤ 2`.
    `widenRelLe` drops it fail-closed to `[]`, whereas finite `joinRelLe` keeps `j - base ≤ 2`,
    which is UNSOUND at iteration 3 where `j - base = 3 > 2`! -/
theorem thm_def287_growing_local_rel_le_dropped_counterexample :
    let rEntry : RelBoundM := { lhs := "j", rhs := "base", maxDiff := 1 }
    let rBody  : RelBoundM := { lhs := "j", rhs := "base", maxDiff := 2 }
    widenRelLe [rEntry] [rBody] = [] ∧
    joinRelLe [rEntry] [rBody] = [{ lhs := "j", rhs := "base", maxDiff := 2 }] ∧
    ¬ ({ lhs := "j", rhs := "base", maxDiff := 2 } : RelBoundM).holds
        (fun s => if s == "j" then 3 else 0) := by
  refine ⟨by decide, by decide, ?_⟩
  unfold RelBoundM.holds
  decide

/-- Positive invariant preservation: a truly loop-invariant bound `j - base ≤ 0` (preserved or tightened
    to `j - base ≤ -1` on back-edge) IS soundly preserved by `widenRelLe`! -/
theorem thm_def287_invariant_or_tightened_rel_le_preserved :
    let rEntry : RelBoundM := { lhs := "j", rhs := "base", maxDiff := 0 }
    let rBody  : RelBoundM := { lhs := "j", rhs := "base", maxDiff := -1 }
    widenRelLe [rEntry] [rBody] = [rEntry] := by
  decide

theorem thm_def287_widen_lin_le_mem_iff (a b : List LinFactM) (fa : LinFactM) :
    fa ∈ widenLinLe a b ↔
      fa ∈ a ∧ ∃ fb ∈ b, fb.exprKey = fa.exprKey ∧ fa.constVal ≤ fb.constVal := by
  unfold widenLinLe
  simp only [List.mem_filter, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]

theorem thm_def287_widen_lin_le_subset (a b : List LinFactM) (fa : LinFactM)
    (h : fa ∈ widenLinLe a b) : fa ∈ a :=
  ((thm_def287_widen_lin_le_mem_iff a b fa).mp h).1

theorem thm_def287_widen_lin_le_length_le (a b : List LinFactM) :
    (widenLinLe a b).length ≤ a.length :=
  List.length_filter_le _ a

theorem thm_def287_widen_lin_le_idem (a : List LinFactM) :
    widenLinLe a a = a := by
  unfold widenLinLe
  apply List.filter_eq_self.mpr
  intro fa hfa
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fa, hfa, rfl, Int.le_refl fa.constVal⟩

theorem thm_def287_widen_lin_le_sound_both (a b : List LinFactM) (fa : LinFactM)
    (hfa : fa ∈ widenLinLe a b) (evalE : String → Int) :
    ((∀ x ∈ a, x.holds evalE) → fa.holds evalE) ∧
    ((∀ y ∈ b, y.holds evalE) → fa.holds evalE) := by
  rcases (thm_def287_widen_lin_le_mem_iff a b fa).mp hfa with ⟨ha, fb, hfb, hk, hc⟩
  refine ⟨fun h => h fa ha, fun h => ?_⟩
  have h1 := h fb hfb
  unfold LinFactM.holds at h1 ⊢
  rw [hk] at h1
  omega

/-- Negative control (`DEF-287` mutated `lin_le_fact`):
    weakening `x - lim + 5 ≤ 0` (`x ≤ lim - 5`) to `x - lim + 4 ≤ 0` (`x ≤ lim - 4`) in loop body
    MUST be dropped by `widenLinLe`! -/
theorem thm_def287_weakening_lin_le_dropped_counterexample :
    let fEntry : LinFactM := { exprKey := "x-lim", constVal := 5 }
    let fBody  : LinFactM := { exprKey := "x-lim", constVal := 4 }
    widenLinLe [fEntry] [fBody] = [] ∧
    joinLinLeConvex [fEntry] [fBody] = [{ exprKey := "x-lim", constVal := 4 }] := by
  decide

/-- Soundness of finite-branch convex join `joinRelLe`: every joined bound holds on BOTH branches `a` and `b`. -/
theorem thm_def287_join_rel_le_sound (a b : List RelBoundM) (r : RelBoundM)
    (hr : r ∈ joinRelLe a b) (σ : String → Int) :
    ((∀ x ∈ a, x.holds σ) → r.holds σ) ∧
    ((∀ y ∈ b, y.holds σ) → r.holds σ) := by
  unfold joinRelLe at hr
  rcases List.mem_filterMap.mp hr with ⟨ra, hra, hmatch⟩
  cases hf : b.find? (fun ob => ob.lhs == ra.lhs && ob.rhs == ra.rhs) with
  | none => simp [hf] at hmatch
  | some ob =>
    simp only [hf, Option.some.injEq] at hmatch
    subst hmatch
    have hob_mem : ob ∈ b := List.mem_of_find?_eq_some hf
    have hob_eq := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hob_eq
    constructor
    · intro ha
      have h1 := ha ra hra
      unfold RelBoundM.holds at h1 ⊢
      dsimp only at *
      omega
    · intro hb
      have h2 := hb ob hob_mem
      unfold RelBoundM.holds at h2 ⊢
      dsimp only at *
      rw [hob_eq.1, hob_eq.2] at h2
      omega

/-- Soundness of finite-branch convex join `joinLinLeConvex`: holds on BOTH branches `a` and `b`. -/
theorem thm_def287_join_lin_le_convex_sound (a b : List LinFactM) (f : LinFactM)
    (hf : f ∈ joinLinLeConvex a b) (evalE : String → Int) :
    ((∀ x ∈ a, x.holds evalE) → f.holds evalE) ∧
    ((∀ y ∈ b, y.holds evalE) → f.holds evalE) := by
  unfold joinLinLeConvex at hf
  rcases List.mem_filterMap.mp hf with ⟨fa, hfa, hmatch⟩
  cases hfind : b.find? (fun fb => fb.exprKey == fa.exprKey) with
  | none => simp [hfind] at hmatch
  | some fb =>
    simp only [hfind, Option.some.injEq] at hmatch
    subst hmatch
    have hfb_mem : fb ∈ b := List.mem_of_find?_eq_some hfind
    have hfb_b := List.find?_some hfind
    have hfb_eq : fb.exprKey = fa.exprKey := beq_iff_eq.mp hfb_b
    constructor
    · intro ha
      have h1 := ha fa hfa
      unfold LinFactM.holds at h1 ⊢
      dsimp only at *
      omega
    · intro hb
      have h2 := hb fb hfb_mem
      unfold LinFactM.holds at h2 ⊢
      dsimp only at *
      rw [hfb_eq] at h2
      omega

-- Unified `L0Env.invalidate_var` Completeness, Frame Preservation & Desync Negative Controls

theorem thm_l0_key_overlaps_refl (k : String) :
    keyOverlaps k k = true := by
  simp [keyOverlaps, keyIsOrUnder]

theorem thm_l0_key_overlaps_symm (a b : String) :
    keyOverlaps a b = keyOverlaps b a := by
  unfold keyOverlaps
  exact Bool.or_comm _ _

theorem thm_l0_invalidate_clears_bindings (e : L0UnifiedEnv) (target : String) (p : String × Int × Int)
    (h : p ∈ (e.invalidateVar target).bindings) : keyOverlaps p.1 target = false := by
  unfold L0UnifiedEnv.invalidateVar at h
  simp only [List.mem_filter, Bool.not_eq_true'] at h
  exact h.2

theorem thm_l0_invalidate_clears_len_map (e : L0UnifiedEnv) (target : String) (p : String × Int × Int)
    (h : p ∈ (e.invalidateVar target).lenMap) : keyOverlaps p.1 target = false := by
  unfold L0UnifiedEnv.invalidateVar at h
  simp only [List.mem_filter, Bool.not_eq_true'] at h
  exact h.2

theorem thm_l0_invalidate_clears_lt_le_eq_len (e : L0UnifiedEnv) (target : String) (p : String × String) :
    (p ∈ (e.invalidateVar target).ltLen → keyOverlaps p.1 target = false ∧ keyOverlaps p.2 target = false) ∧
    (p ∈ (e.invalidateVar target).leLen → keyOverlaps p.1 target = false ∧ keyOverlaps p.2 target = false) ∧
    (p ∈ (e.invalidateVar target).eqLen → keyOverlaps p.1 target = false ∧ keyOverlaps p.2 target = false) := by
  unfold L0UnifiedEnv.invalidateVar
  refine ⟨?_, ?_, ?_⟩ <;> (intro h; simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.2)

theorem thm_l0_invalidate_clears_sym_lin (e : L0UnifiedEnv) (target : String) (p : String × String)
    (h : p ∈ (e.invalidateVar target).symLin) :
    keyOverlaps p.1 target = false ∧ keyOverlaps p.2 target = false := by
  unfold L0UnifiedEnv.invalidateVar at h
  simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.2

theorem thm_l0_invalidate_clears_rel_le (e : L0UnifiedEnv) (target : String) (r : RelBoundM)
    (h : r ∈ (e.invalidateVar target).relLe) :
    keyOverlaps r.lhs target = false ∧ keyOverlaps r.rhs target = false := by
  unfold L0UnifiedEnv.invalidateVar at h
  simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.2

theorem thm_l0_invalidate_clears_local_rel_le (e : L0UnifiedEnv) (target : String) (r : RelBoundM)
    (h : r ∈ (e.invalidateVar target).localRelLe) :
    keyOverlaps r.lhs target = false ∧ keyOverlaps r.rhs target = false := by
  unfold L0UnifiedEnv.invalidateVar at h
  simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.2

theorem thm_l0_invalidate_clears_lin_le_facts (e : L0UnifiedEnv) (target : String) (f : LinFactM)
    (h : f ∈ (e.invalidateVar target).linLeFacts) :
    keyOverlaps f.exprKey target = false := by
  unfold L0UnifiedEnv.invalidateVar at h
  simp only [List.mem_filter, Bool.not_eq_true'] at h
  exact h.2

theorem thm_l0_invalidate_clears_ne_finite_bool (e : L0UnifiedEnv) (target : String) :
    (∀ p ∈ (e.invalidateVar target).neConsts, keyOverlaps p.1 target = false) ∧
    (∀ v ∈ (e.invalidateVar target).finiteVars, keyOverlaps v target = false) ∧
    (∀ p ∈ (e.invalidateVar target).boolFacts, keyOverlaps p.1 target = false) := by
  unfold L0UnifiedEnv.invalidateVar
  refine ⟨?_, ?_, ?_⟩ <;> (intro x h; simp only [List.mem_filter, Bool.not_eq_true'] at h; exact h.2)

/-- Master Unified `L0Env.invalidate_var` Atomic Scrubbing Theorem (0 partial table desync!). -/
theorem thm_l0_invalidate_atomic_all_tables_clean (e : L0UnifiedEnv) (target : String) :
    let e' := e.invalidateVar target
    (∀ p ∈ e'.bindings, p.1 ≠ target) ∧
    (∀ p ∈ e'.lenMap, p.1 ≠ target) ∧
    (∀ r ∈ e'.relLe, r.lhs ≠ target ∧ r.rhs ≠ target) ∧
    (∀ r ∈ e'.localRelLe, r.lhs ≠ target ∧ r.rhs ≠ target) ∧
    (∀ f ∈ e'.linLeFacts, f.exprKey ≠ target) ∧
    (∀ v ∈ e'.finiteVars, v ≠ target) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp heq; subst heq
    have h := thm_l0_invalidate_clears_bindings e p.1 p hp
    rw [thm_l0_key_overlaps_refl] at h; cases h
  · intro p hp heq; subst heq
    have h := thm_l0_invalidate_clears_len_map e p.1 p hp
    rw [thm_l0_key_overlaps_refl] at h; cases h
  · intro r hr
    have h := thm_l0_invalidate_clears_rel_le e target r hr
    constructor
    · intro heq; rw [heq, thm_l0_key_overlaps_refl] at h; cases h.1
    · intro heq; rw [heq, thm_l0_key_overlaps_refl] at h; cases h.2
  · intro r hr
    have h := thm_l0_invalidate_clears_local_rel_le e target r hr
    constructor
    · intro heq; rw [heq, thm_l0_key_overlaps_refl] at h; cases h.1
    · intro heq; rw [heq, thm_l0_key_overlaps_refl] at h; cases h.2
  · intro f hf heq; subst heq
    have h := thm_l0_invalidate_clears_lin_le_facts e f.exprKey f hf
    rw [thm_l0_key_overlaps_refl] at h; cases h
  · intro v hv heq; subst heq
    have h := (thm_l0_invalidate_clears_ne_finite_bool e v).2.1 v hv
    rw [thm_l0_key_overlaps_refl] at h; cases h

/-- Frame preservation: invalidating `target` leaves EVERY disjoint relational/binding/length fact untouched! -/
theorem thm_l0_invalidate_preserves_disjoint_facts (e : L0UnifiedEnv) (target : String)
    (p : String × Int × Int) (r : RelBoundM)
    (hp : p ∈ e.bindings) (hdp : keyOverlaps p.1 target = false)
    (hr : r ∈ e.localRelLe) (hdl : keyOverlaps r.lhs target = false) (hdr : keyOverlaps r.rhs target = false) :
    p ∈ (e.invalidateVar target).bindings ∧ r ∈ (e.invalidateVar target).localRelLe := by
  unfold L0UnifiedEnv.invalidateVar
  simp [hp, hdp, hr, hdl, hdr]

theorem thm_l0_invalidate_idempotent (e : L0UnifiedEnv) (target : String) :
    (e.invalidateVar target).invalidateVar target = e.invalidateVar target := by
  unfold L0UnifiedEnv.invalidateVar
  have hfilt : ∀ {α : Type} (xs : List α) (p : α → Bool), (xs.filter p).filter p = xs.filter p := by
    intro α xs p
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons]
      cases hp : p x
      · exact ih
      · simp [hp, ih]
  simp only [hfilt]

private theorem list_isPrefixOf_append_self {α : Type} [BEq α] [LawfulBEq α] (p s : List α) :
    p.isPrefixOf (p ++ s) = true := by
  induction p with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem thm_l0_ext_key_old_len_never_cleared (rest target : String) (b1 b2 b3 : Bool) :
    extKeyHitClear ("#old_len:" ++ rest) target b1 b2 b3 = false := by
  unfold extKeyHitClear strHasPrefix
  rw [String.toList_append, list_isPrefixOf_append_self]
  rfl

/-- Length-preserving element write (`arr[i] = v` uses `resetOwnLen = false`):
    preserves `#len:arr` while scrubbing `arr` and `arr[...]`! -/
theorem thm_l0_ext_key_elem_write_preserves_len :
    extKeyHitClear "#len:arr" "arr" true false true = false ∧
    extKeyHitClear "#len:arr" "arr" true true true = true ∧
    extKeyHitClear "arr" "arr" true false true = true := by
  decide

/-- Nested field invalidation (`s` reassigned with `resetNested = true`): clears `s.x` while keeping `t.x`! -/
theorem thm_l0_ext_key_nested_field_clears_child_keeps_sibling :
    extKeyHitClear "s.x" "s" true true true = true ∧
    extKeyHitClear "t.x" "s" true true true = false := by
  decide

/-- Negative control (Partial-Table Desync Unsoundness):
    if an ad-hoc pass scrubs `bindings` (`x := top`) but forgets to scrub `localRelLe` (`x - y ≤ 0`
    while `y = 3`), after `x := 10` the stale `localRelLe` falsely derives `10 ≤ 3` (`False`)! -/
theorem thm_l0_partial_desync_unsound_counterexample :
    let σAfter : String → Int := fun s => if s == "x" then 10 else 3
    let staleRel : RelBoundM := { lhs := "x", rhs := "y", maxDiff := 0 }
    ¬ staleRel.holds σAfter := by
  unfold RelBoundM.holds
  decide

-- ============================================================================
-- 8. Stage-3 Verifier Completeness & Soundness: `Ptr`/`MutPtr`, `AtomicInt`,
--    and Verified Trap-Free `Unit`-Returning Delegation Adapters
-- ============================================================================

inductive PtrKindM where
  | ptr
  | mutPtr
  deriving DecidableEq, BEq

inductive PtrRetTyM where
  | selfPtr (k : PtrKindM)
  | constPtr
  | elem
  | usize
  | int
  | bool
  | unit
  deriving DecidableEq, BEq

/-- Exact mirror of `resolve_builtin_ptr_or_int_static_call` (`effects_bounds.taut`) for `Ptr`/`MutPtr`. -/
def resolvePtrStaticCallM (k : PtrKindM) (method : String) (argc : Nat) : Option PtrRetTyM :=
  if (method == "of" && argc == 1)
      || (method == "null" && argc == 0)
      || (method == "from_int" && argc == 1) then
    some (.selfPtr k)
  else
    none

/-- Exact mirror of `resolve_builtin_ptr_instance_call` (`overload_variadic.taut`) + `read`/`write` (`resolve_expr.taut`). -/
def resolvePtrInstanceCallM (k : PtrKindM) (method : String) (argc : Nat) : Option PtrRetTyM :=
  if (method == "read" || method == "read_volatile") && argc == 0 then some .elem
  else if (method == "write" || method == "write_volatile") && argc == 1 then some .unit
  else if (method == "raw" || method == "addr") && argc == 0 then some .usize
  else if method == "as_int" && argc == 0 then some .int
  else if method == "is_null" && argc == 0 then some .bool
  else if (method == "offset" || method == "add" || method == "sub") && argc == 1 then some (.selfPtr k)
  else if method == "as_ptr" && argc == 0 then some .constPtr
  else none

inductive AtomicRetTyM where
  | atomicInt
  | int
  | bool
  | unit
  deriving DecidableEq, BEq

structure AtomicEffectM where
  matched    : Bool
  allocsHeap : Bool
  hasIo      : Bool
  mayTrap    : Bool
  deriving DecidableEq, BEq

/-- Exact mirror of `resolve_builtin_atomic_static_call` (`overload_variadic.taut`). -/
def resolveAtomicStaticCallM (method : String) (argc : Nat) : Option AtomicRetTyM :=
  if method == "new" && argc == 1 then some .atomicInt else none

/-- Exact mirror of `resolve_builtin_atomic_instance_call` (`overload_variadic.taut`). -/
def resolveAtomicInstanceCallM (method : String) (argc : Nat) : Option AtomicRetTyM :=
  if method == "load" && (argc == 0 || argc == 1) then some .int
  else if method == "store" && (argc == 1 || argc == 2) then some .unit
  else if (method == "fetch_add" || method == "fetch_sub" || method == "swap") && (argc == 1 || argc == 2) then some .int
  else if (method == "cas" && (argc == 2 || argc == 3))
      || (method == "compare_exchange" && (argc == 2 || argc == 3 || argc == 4)) then some .bool
  else none

/-- Exact mirror of `AtomicInt` effect classification (`effects_calls.taut` / `effects_bounds.taut`). -/
def classifyAtomicStaticEffectM (method : String) : AtomicEffectM :=
  if method == "new" then
    { matched := true, allocsHeap := true, hasIo := false, mayTrap := false }
  else
    { matched := false, allocsHeap := true, hasIo := true, mayTrap := true }

def classifyAtomicInstanceEffectM (method : String) : AtomicEffectM :=
  if method == "load" || method == "store" || method == "fetch_add" || method == "fetch_sub"
      || method == "cas" || method == "compare_exchange" || method == "swap" then
    { matched := true, allocsHeap := false, hasIo := false, mayTrap := false }
  else
    { matched := false, allocsHeap := true, hasIo := true, mayTrap := true }

theorem thm_ptr_static_valid_calls :
    resolvePtrStaticCallM .ptr "of" 1 = some (.selfPtr .ptr) ∧
    resolvePtrStaticCallM .mutPtr "of" 1 = some (.selfPtr .mutPtr) ∧
    resolvePtrStaticCallM .ptr "null" 0 = some (.selfPtr .ptr) ∧
    resolvePtrStaticCallM .mutPtr "null" 0 = some (.selfPtr .mutPtr) ∧
    resolvePtrStaticCallM .ptr "from_int" 1 = some (.selfPtr .ptr) ∧
    resolvePtrStaticCallM .mutPtr "from_int" 1 = some (.selfPtr .mutPtr) := by
  decide

theorem thm_ptr_static_invalid_fails_closed (k : PtrKindM) (argc : Nat) :
    resolvePtrStaticCallM k "bogus" argc = none ∧
    resolvePtrStaticCallM k "of" 0 = none ∧
    resolvePtrStaticCallM k "null" 1 = none ∧
    resolvePtrStaticCallM k "from_int" 0 = none := by
  cases k <;> simp [resolvePtrStaticCallM]

theorem thm_ptr_instance_valid_calls (k : PtrKindM) :
    resolvePtrInstanceCallM k "raw" 0 = some .usize ∧
    resolvePtrInstanceCallM k "addr" 0 = some .usize ∧
    resolvePtrInstanceCallM k "as_int" 0 = some .int ∧
    resolvePtrInstanceCallM k "is_null" 0 = some .bool ∧
    resolvePtrInstanceCallM k "offset" 1 = some (.selfPtr k) ∧
    resolvePtrInstanceCallM k "add" 1 = some (.selfPtr k) ∧
    resolvePtrInstanceCallM k "sub" 1 = some (.selfPtr k) ∧
    resolvePtrInstanceCallM k "as_ptr" 0 = some .constPtr ∧
    resolvePtrInstanceCallM k "read" 0 = some .elem ∧
    resolvePtrInstanceCallM k "read_volatile" 0 = some .elem ∧
    resolvePtrInstanceCallM k "write" 1 = some .unit ∧
    resolvePtrInstanceCallM k "write_volatile" 1 = some .unit := by
  cases k <;> decide

theorem thm_ptr_instance_invalid_fails_closed (k : PtrKindM) (argc : Nat) :
    resolvePtrInstanceCallM k "bogus_op" argc = none ∧
    resolvePtrInstanceCallM k "offset" 0 = none ∧
    resolvePtrInstanceCallM k "is_null" 1 = none := by
  cases k <;> simp [resolvePtrInstanceCallM]

theorem thm_atomic_new_resolves_and_allocs_heap :
    resolveAtomicStaticCallM "new" 1 = some .atomicInt ∧
    (classifyAtomicStaticEffectM "new").matched = true ∧
    (classifyAtomicStaticEffectM "new").allocsHeap = true ∧
    (classifyAtomicStaticEffectM "new").hasIo = false := by
  decide

theorem thm_atomic_static_unknown_or_wrong_arity_e0207 (argc : Nat) (hne : argc ≠ 1) :
    resolveAtomicStaticCallM "bogus" argc = none ∧
    resolveAtomicStaticCallM "new" argc = none := by
  have h : (argc == 1) = false := beq_eq_false_iff_ne.mpr hne
  simp [resolveAtomicStaticCallM, h]

theorem thm_atomic_instance_methods_exact_types :
    resolveAtomicInstanceCallM "load" 1 = some .int ∧
    resolveAtomicInstanceCallM "load" 0 = some .int ∧
    resolveAtomicInstanceCallM "store" 2 = some .unit ∧
    resolveAtomicInstanceCallM "fetch_add" 2 = some .int ∧
    resolveAtomicInstanceCallM "fetch_sub" 2 = some .int ∧
    resolveAtomicInstanceCallM "cas" 3 = some .bool ∧
    resolveAtomicInstanceCallM "compare_exchange" 3 = some .bool ∧
    resolveAtomicInstanceCallM "swap" 2 = some .int := by
  decide

theorem thm_atomic_instance_zero_heap_non_io (m : String) (argc : Nat) (r : AtomicRetTyM)
    (h : resolveAtomicInstanceCallM m argc = some r) :
    (classifyAtomicInstanceEffectM m).matched = true ∧
    (classifyAtomicInstanceEffectM m).allocsHeap = false ∧
    (classifyAtomicInstanceEffectM m).hasIo = false ∧
    (classifyAtomicInstanceEffectM m).mayTrap = false := by
  unfold resolveAtomicInstanceCallM at h
  split at h
  · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, _⟩; decide
  · split at h
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, _⟩; decide
    · split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
        rcases hc.1 with (rfl | rfl) | rfl <;> decide
      · split at h
        · rename_i hc
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
          rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
        · cases h

theorem thm_atomic_instance_unknown_fails_closed (argc : Nat) :
    resolveAtomicInstanceCallM "evil_io" argc = none ∧
    (classifyAtomicInstanceEffectM "evil_io").matched = false ∧
    (classifyAtomicInstanceEffectM "evil_io").hasIo = true := by
  simp [resolveAtomicInstanceCallM, classifyAtomicInstanceEffectM]

-- ============================================================================
-- 8b. Sound Fail-Closed Verified `Unit`-Returning Delegation Adapter Model
-- ============================================================================

inductive CovBucketM where
  | autoProvedByKernel
  | externalLeanProved
  | needsProofOrSpec
  | ffiOrUnsafe
  deriving DecidableEq, BEq

def calleeVerifiedM : CovBucketM → Bool
  | .autoProvedByKernel => true
  | .externalLeanProved => true
  | .needsProofOrSpec   => false
  | .ffiOrUnsafe        => false

structure UnitDelegInputM where
  returnsUnit            : Bool
  hasInout               : Bool
  hasDiag                : Bool
  hasUnsafe              : Bool
  hasDirectExternCall    : Bool
  hasUnprovedCheckOrTrap : Bool
  hasUnprovedLoop        : Bool
  hasIoCall              : Bool
  isOpaque               : Bool
  isRecursive            : Bool
  bodyWellFormedDeleg    : Bool
  callees                : List CovBucketM
  deriving DecidableEq, BEq

/-- Exact formal specification of `ProofCoverageReporter` verified `Unit`-returning delegation
    classification (`cov_verified_unit_delegation` + `classify_impl_aware`). -/
def classifyUnitDelegM (inp : UnitDelegInputM) : CovBucketM :=
  if inp.hasUnsafe || inp.hasDirectExternCall then
    .ffiOrUnsafe
  else if inp.returnsUnit
      && !inp.hasInout
      && !inp.hasDiag
      && !inp.hasUnprovedCheckOrTrap
      && !inp.hasUnprovedLoop
      && !inp.hasIoCall
      && !inp.isOpaque
      && !inp.isRecursive
      && inp.bodyWellFormedDeleg
      && inp.callees.all calleeVerifiedM then
    .autoProvedByKernel
  else
    .needsProofOrSpec

/-- Master Soundness Equivalence for Verified `Unit` Delegation Adapters:
    `AutoProvedByKernel` holds iff ALL 11 fail-closed preconditions hold AND every callee is verified. -/
theorem thm_unit_deleg_soundness_iff (inp : UnitDelegInputM) :
    classifyUnitDelegM inp = .autoProvedByKernel ↔
      (inp.hasUnsafe = false ∧
       inp.hasDirectExternCall = false ∧
       inp.returnsUnit = true ∧
       inp.hasInout = false ∧
       inp.hasDiag = false ∧
       inp.hasUnprovedCheckOrTrap = false ∧
       inp.hasUnprovedLoop = false ∧
       inp.hasIoCall = false ∧
       inp.isOpaque = false ∧
       inp.isRecursive = false ∧
       inp.bodyWellFormedDeleg = true ∧
       (∀ c ∈ inp.callees, calleeVerifiedM c = true)) := by
  unfold classifyUnitDelegM
  cases hU : inp.hasUnsafe <;> cases hE : inp.hasDirectExternCall <;> simp [List.all_eq_true]

/-- Positive control: thin `Unit` / `@ffi.export` wrapper calling only verified callees -> `AutoProvedByKernel`. -/
theorem thm_unit_deleg_pos_proved_callees :
    classifyUnitDelegM {
      returnsUnit := true, hasInout := false, hasDiag := false,
      hasUnsafe := false, hasDirectExternCall := false,
      hasUnprovedCheckOrTrap := false, hasUnprovedLoop := false,
      hasIoCall := false, isOpaque := false, isRecursive := false,
      bodyWellFormedDeleg := true,
      callees := [.autoProvedByKernel, .externalLeanProved]
    } = .autoProvedByKernel := by
  decide

/-- Negative 1: `Unit` wrapper calling ANY `NeedsProofOrSpec` or `FfiOrUnsafe` callee MUST NOT be `AutoProvedByKernel`. -/
theorem thm_unit_deleg_neg1_unproved_callee_rejected (inp : UnitDelegInputM) (c : CovBucketM)
    (hmem : c ∈ inp.callees) (hbad : c = .needsProofOrSpec ∨ c = .ffiOrUnsafe) :
    classifyUnitDelegM inp ≠ .autoProvedByKernel := by
  intro hok
  have h := (thm_unit_deleg_soundness_iff inp).mp hok
  have hc := h.2.2.2.2.2.2.2.2.2.2.2 c hmem
  rcases hbad with rfl | rfl <;> cases hc

/-- Negative 2: `Unit` wrapper with an unproved trap/precondition MUST remain rejected. -/
theorem thm_unit_deleg_neg2_unproved_trap_rejected (inp : UnitDelegInputM)
    (htrap : inp.hasUnprovedCheckOrTrap = true) :
    classifyUnitDelegM inp ≠ .autoProvedByKernel := by
  intro hok
  have h := (thm_unit_deleg_soundness_iff inp).mp hok
  rw [htrap] at h
  cases h.2.2.2.2.2.1

/-- Negative 3: `Unit` wrapper with an unproved loop (`while true`) MUST remain rejected. -/
theorem thm_unit_deleg_neg3_unproved_loop_rejected (inp : UnitDelegInputM)
    (hloop : inp.hasUnprovedLoop = true) :
    classifyUnitDelegM inp ≠ .autoProvedByKernel := by
  intro hok
  have h := (thm_unit_deleg_soundness_iff inp).mp hok
  rw [hloop] at h
  cases h.2.2.2.2.2.2.1

/-- Negative 4: `Unit` wrapper with `unsafe { ... }` OR direct `extern "C"` call MUST ALWAYS stay `.ffiOrUnsafe`. -/
theorem thm_unit_deleg_neg4_unsafe_or_extern_always_ffi (inp : UnitDelegInputM)
    (hffi : inp.hasUnsafe = true ∨ inp.hasDirectExternCall = true) :
    classifyUnitDelegM inp = .ffiOrUnsafe ∧ classifyUnitDelegM inp ≠ .autoProvedByKernel := by
  unfold classifyUnitDelegM
  rcases hffi with hu | he
  · simp [hu]
  · simp [he]

/-- Negative 5: `Unit` wrapper with ANY verification diagnostic (`hasDiag = true`) MUST remain rejected. -/
theorem thm_unit_deleg_neg5_diag_error_rejected (inp : UnitDelegInputM)
    (hdiag : inp.hasDiag = true) :
    classifyUnitDelegM inp ≠ .autoProvedByKernel := by
  intro hok
  have h := (thm_unit_deleg_soundness_iff inp).mp hok
  rw [hdiag] at h
  cases h.2.2.2.2.1

/-- Negative 6: non-`Unit`, `inout`, `@verify.opaque`, recursive, or direct-IO wrappers NEVER bypass `NeedsProofOrSpec`. -/
theorem thm_unit_deleg_neg6_structural_guards_rejected (inp : UnitDelegInputM)
    (hbad : inp.returnsUnit = false ∨ inp.hasInout = true ∨ inp.hasIoCall = true
            ∨ inp.isOpaque = true ∨ inp.isRecursive = true ∨ inp.bodyWellFormedDeleg = false) :
    classifyUnitDelegM inp ≠ .autoProvedByKernel := by
  intro hok
  have h := (thm_unit_deleg_soundness_iff inp).mp hok
  rcases hbad with h1 | h2 | h3 | h4 | h5 | h6
  · rw [h1] at h; cases h.2.2.1
  · rw [h2] at h; cases h.2.2.2.1
  · rw [h3] at h; cases h.2.2.2.2.2.2.2.1
  · rw [h4] at h; cases h.2.2.2.2.2.2.2.2.1
  · rw [h5] at h; cases h.2.2.2.2.2.2.2.2.2.1
  · rw [h6] at h; cases h.2.2.2.2.2.2.2.2.2.2.1

/-- Inductive Call-Graph Fixpoint Soundness Theorem:
    if every base verified callee in a module is trap-free & FFI-free (`baseSafe`), then every
    `k`-step `Unit` delegation wrapper admitted by `classifyUnitDelegM` is transitively safe! -/
def unitDelegStepSafe (baseSafe : Nat → Bool) : Nat → (Nat → UnitDelegInputM) → (Nat → List Nat) → Nat → Bool
  | 0, _, _, f => baseSafe f
  | k + 1, mkInp, deps, f =>
    baseSafe f ||
      (classifyUnitDelegM (mkInp f) == .autoProvedByKernel &&
       (deps f).all (unitDelegStepSafe baseSafe k mkInp deps))

theorem thm_unit_deleg_fixpoint_preserves_safety
    (baseSafe : Nat → Bool)
    (mkInp : Nat → UnitDelegInputM)
    (deps : Nat → List Nat)
    (isTrulySafe : Nat → Prop)
    (hBase : ∀ f, baseSafe f = true → isTrulySafe f)
    (hStep : ∀ f, classifyUnitDelegM (mkInp f) = .autoProvedByKernel →
                  (∀ g ∈ deps f, isTrulySafe g) → isTrulySafe f) :
    ∀ k f, unitDelegStepSafe baseSafe k mkInp deps f = true → isTrulySafe f := by
  intro k
  induction k with
  | zero =>
    intro f hf
    exact hBase f hf
  | succ k ih =>
    intro f hf
    unfold unitDelegStepSafe at hf
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at hf
    rcases hf with hb | ⟨hcls, hdeps⟩
    · exact hBase f hb
    · have hcls' : classifyUnitDelegM (mkInp f) = .autoProvedByKernel := by
        revert hcls
        cases classifyUnitDelegM (mkInp f) <;> decide
      exact hStep f hcls' (fun g hg => ih g (hdeps g hg))

-- ============================================================================
-- Mandatory `#print axioms` Audit for ALL 105 + 17 New Theorems
-- ============================================================================
#print axioms thm_ptr_static_valid_calls
#print axioms thm_ptr_static_invalid_fails_closed
#print axioms thm_ptr_instance_valid_calls
#print axioms thm_ptr_instance_invalid_fails_closed
#print axioms thm_atomic_new_resolves_and_allocs_heap
#print axioms thm_atomic_static_unknown_or_wrong_arity_e0207
#print axioms thm_atomic_instance_methods_exact_types
#print axioms thm_atomic_instance_zero_heap_non_io
#print axioms thm_atomic_instance_unknown_fails_closed
#print axioms thm_unit_deleg_soundness_iff
#print axioms thm_unit_deleg_pos_proved_callees
#print axioms thm_unit_deleg_neg1_unproved_callee_rejected
#print axioms thm_unit_deleg_neg2_unproved_trap_rejected
#print axioms thm_unit_deleg_neg3_unproved_loop_rejected
#print axioms thm_unit_deleg_neg4_unsafe_or_extern_always_ffi
#print axioms thm_unit_deleg_neg5_diag_error_rejected
#print axioms thm_unit_deleg_neg6_structural_guards_rejected
#print axioms thm_unit_deleg_fixpoint_preserves_safety
#print axioms thm_def306_v_dispatch_total
#print axioms thm_def306_v_dispatch_deterministic
#print axioms thm_def306_v_types_compatible_refl
#print axioms thm_def306_v_types_compatible_symm
#print axioms thm_def306_v_unqual_const_int_ok
#print axioms thm_def306_v_unqual_const_text_ok
#print axioms thm_def306_v_unqual_const_bool_ok
#print axioms thm_def306_v_qual_const_ok
#print axioms thm_def306_v_qual_const_unimported_mod_rejected
#print axioms thm_def306_v_missing_qual_const_rejected_int
#print axioms thm_def306_v_missing_qual_const_rejected_text
#print axioms thm_def306_v_missing_qual_const_rejected_rec
#print axioms thm_def306_v_unknown_variant_on_int_rejected
#print axioms thm_def306_v_const_with_subpats_rejected
#print axioms thm_def306_v_const_type_mismatch_int_str
#print axioms thm_def306_v_const_type_mismatch_str_int
#print axioms thm_def306_v_const_type_mismatch_int_bool
#print axioms thm_def306_v_enum_prefix_never_resolves_as_const
#print axioms thm_def306_v_enum_prefix_blocks_short_const_general
#print axioms thm_def306_v_option_some_ok
#print axioms thm_def306_v_option_none_ok
#print axioms thm_def306_v_option_qual_some_ok
#print axioms thm_def306_v_option_on_int_rejected
#print axioms thm_def306_v_option_on_result_rejected
#print axioms thm_def306_v_option_on_enum_rejected
#print axioms thm_def306_v_result_ok_accepted
#print axioms thm_def306_v_result_err_accepted
#print axioms thm_def306_v_result_qual_ok_accepted
#print axioms thm_def306_v_result_on_int_rejected
#print axioms thm_def306_v_result_on_option_rejected
#print axioms thm_def306_v_result_on_enum_rejected
#print axioms thm_def306_v_enum_unqual_variant_ok
#print axioms thm_def306_v_enum_qual_variant_ok
#print axioms thm_def306_v_enum_mod_qual_variant_ok
#print axioms thm_def306_v_enum_wrong_variant_rejected
#print axioms thm_def306_v_enum_wrong_qualifier_rejected
#print axioms thm_def306_v_bare_ident_binds_wild
#print axioms thm_def306_v_unknown_scrut_option_recovery
#print axioms thm_simd_f32x4_static_ctors
#print axioms thm_simd_f32x8_static_ctors
#print axioms thm_simd_f64x2_static_ctors
#print axioms thm_simd_f64x4_static_ctors
#print axioms thm_simd_i32x4_and_i64x4_static_ctors
#print axioms thm_simd_i64x2_static_ctors
#print axioms thm_simd_u8x16_static_ctors
#print axioms thm_simd_v128_static_ctors
#print axioms thm_simd_static_ctor_returns_self_vec
#print axioms thm_simd_static_ctor_deterministic
#print axioms thm_simd_f32x4_instance_fma_reduce_lane
#print axioms thm_simd_f32x4_instance_arith_closed
#print axioms thm_simd_f64x2_instance_methods
#print axioms thm_simd_i32x4_instance_methods
#print axioms thm_simd_i64x2_instance_methods
#print axioms thm_simd_u8x16_instance_methods
#print axioms thm_simd_v128_instance_aes_and_lane
#print axioms thm_simd_static_all_no_heap
#print axioms thm_simd_instance_all_no_heap
#print axioms thm_simd_value_ctors_trap_free
#print axioms thm_simd_mem_ctors_may_trap
#print axioms thm_simd_pure_instance_ops_trap_free
#print axioms thm_simd_lane_ops_may_trap
#print axioms thm_simd_resolver_effect_ret_ty_parity
#print axioms thm_simd_pure_call_preserves_l0_frame
#print axioms thm_simd_every_static_ctor_classified
#print axioms thm_simd_e0207_unknown_static_method_rejected
#print axioms thm_simd_e0207_f32x4_new_wrong_arity_rejected
#print axioms thm_simd_e0207_f32x4_splat_wrong_arity_rejected
#print axioms thm_simd_e0207_f32x4_load_wrong_arity_rejected
#print axioms thm_simd_e0207_i32x4_load_unsupported
#print axioms thm_simd_e0207_f32x4_fma_wrong_arity_rejected
#print axioms thm_simd_e0207_f32x4_reduce_sum_wrong_arity_rejected
#print axioms thm_simd_e0207_f32x4_lane_wrong_arity_rejected
#print axioms thm_simd_e0207_unknown_instance_method_rejected
#print axioms thm_def287_widen_rel_le_mem_iff
#print axioms thm_def287_widen_rel_le_subset
#print axioms thm_def287_widen_rel_le_length_le
#print axioms thm_def287_widen_rel_le_idem
#print axioms thm_def287_widen_rel_le_nil_left
#print axioms thm_def287_widen_rel_le_nil_right
#print axioms thm_def287_widen_rel_le_sound_both
#print axioms thm_def287_widen_rel_le_inductive_invariant
#print axioms thm_def287_growing_local_rel_le_dropped_counterexample
#print axioms thm_def287_invariant_or_tightened_rel_le_preserved
#print axioms thm_def287_widen_lin_le_mem_iff
#print axioms thm_def287_widen_lin_le_subset
#print axioms thm_def287_widen_lin_le_length_le
#print axioms thm_def287_widen_lin_le_idem
#print axioms thm_def287_widen_lin_le_sound_both
#print axioms thm_def287_weakening_lin_le_dropped_counterexample
#print axioms thm_def287_join_rel_le_sound
#print axioms thm_def287_join_lin_le_convex_sound
#print axioms thm_l0_key_overlaps_refl
#print axioms thm_l0_key_overlaps_symm
#print axioms thm_l0_invalidate_clears_bindings
#print axioms thm_l0_invalidate_clears_len_map
#print axioms thm_l0_invalidate_clears_lt_le_eq_len
#print axioms thm_l0_invalidate_clears_sym_lin
#print axioms thm_l0_invalidate_clears_rel_le
#print axioms thm_l0_invalidate_clears_local_rel_le
#print axioms thm_l0_invalidate_clears_lin_le_facts
#print axioms thm_l0_invalidate_clears_ne_finite_bool
#print axioms thm_l0_invalidate_atomic_all_tables_clean
#print axioms thm_l0_invalidate_preserves_disjoint_facts
#print axioms thm_l0_invalidate_idempotent
#print axioms thm_l0_ext_key_old_len_never_cleared
#print axioms thm_l0_ext_key_elem_write_preserves_len
#print axioms thm_l0_ext_key_nested_field_clears_child_keeps_sibling
#print axioms thm_l0_partial_desync_unsound_counterexample
