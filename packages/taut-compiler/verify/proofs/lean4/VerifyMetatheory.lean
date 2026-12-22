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
