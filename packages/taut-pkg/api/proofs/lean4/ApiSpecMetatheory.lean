-- packages/taut-pkg/api/proofs/lean4/ApiSpecMetatheory.lean
-- Formal Lean 4 Metatheory for Taut D-70 Frozen Stdlib API Compatibility & Liskov Subtyping
-- (0 sorry, 0 axioms, standalone Lean 4 v4.36.0).

import TautSpecDefs

open TautApiSpec

/-- Reflexivity of `(major, minor, patch)` lexicographical ordering. -/
theorem thm_api_version_ge_refl (maj min pat : Int) :
    api_version_ge maj min pat maj min pat = true := by
  simp [api_version_ge]

/-- Transitivity of `(major, minor, patch)` lexicographical ordering. -/
theorem thm_api_version_ge_trans
    (ma na pa mb nb pb mc nc pc : Int)
    (h1 : api_version_ge ma na pa mb nb pb = true)
    (h2 : api_version_ge mb nb pb mc nc pc = true) :
    api_version_ge ma na pa mc nc pc = true := by
  simp only [api_version_ge, decide_eq_true_eq] at h1 h2 ⊢
  omega

/-- Reflexivity of 5-flag behavioral guarantee compatibility. -/
theorem thm_api_guarantees_compatible_refl (p nh nc a u : Bool) :
    api_guarantees_compatible p nh nc a u p nh nc a u = true := by
  cases p <;> cases nh <;> cases nc <;> cases a <;> cases u <;> rfl

/-- Transitivity of 5-flag behavioral guarantee compatibility across consecutive releases. -/
theorem thm_api_guarantees_compatible_trans
    (p1 nh1 nc1 a1 u1 p2 nh2 nc2 a2 u2 p3 nh3 nc3 a3 u3 : Bool)
    (h1 : api_guarantees_compatible p1 nh1 nc1 a1 u1 p2 nh2 nc2 a2 u2 = true)
    (h2 : api_guarantees_compatible p2 nh2 nc2 a2 u2 p3 nh3 nc3 a3 u3 = true) :
    api_guarantees_compatible p1 nh1 nc1 a1 u1 p3 nh3 nc3 a3 u3 = true := by
  simp only [api_guarantees_compatible, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h1 h2 ⊢
  rcases h1 with ⟨⟨⟨⟨hp1, hnh1⟩, hnc1⟩, ha1⟩, hu1⟩
  rcases h2 with ⟨⟨⟨⟨hp2, hnh2⟩, hnc2⟩, ha2⟩, hu2⟩
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · cases p1 <;> cases p2 <;> cases p3 <;> simp_all
  · cases nh1 <;> cases nh2 <;> cases nh3 <;> simp_all
  · cases nc1 <;> cases nc2 <;> cases nc3 <;> simp_all
  · exact ha1.trans ha2
  · cases u1 <;> cases u2 <;> cases u3 <;> simp_all

/-- Reflexivity of generic/parameter arity compatibility. -/
theorem thm_api_arity_compatible_refl (n : Int) :
    api_arity_compatible n n = true := by
  simp [api_arity_compatible]

/-- Transitivity of generic/parameter arity compatibility. -/
theorem thm_api_arity_compatible_trans (a b c : Int)
    (h1 : api_arity_compatible a b = true)
    (h2 : api_arity_compatible b c = true) :
    api_arity_compatible a c = true := by
  simp only [api_arity_compatible, decide_eq_true_eq] at h1 h2 ⊢
  omega

/-- Reflexivity of public visibility compatibility. -/
theorem thm_api_visibility_compatible_refl (v : Bool) :
    api_visibility_compatible v v = true := by
  cases v <;> rfl

/-- Transitivity of public visibility compatibility (widening private -> pub is safe; narrowing is forbidden). -/
theorem thm_api_visibility_compatible_trans (v1 v2 v3 : Bool)
    (h1 : api_visibility_compatible v1 v2 = true)
    (h2 : api_visibility_compatible v2 v3 = true) :
    api_visibility_compatible v1 v3 = true := by
  cases v1 <;> cases v2 <;> cases v3 <;> simp_all [api_visibility_compatible]

/-- Reflexivity of Liskov interval inclusion `[lo, hi] ⊆ [lo, hi]`. -/
theorem thm_api_liskov_interval_refl (lo hi : Int) :
    api_liskov_interval_implies lo hi lo hi = true := by
  simp [api_liskov_interval_implies]

/-- Transitivity of Liskov interval inclusion `[lo1, hi1] ⊆ [lo2, hi2] ⊆ [lo3, hi3]`. -/
theorem thm_api_liskov_interval_trans
    (lo1 hi1 lo2 hi2 lo3 hi3 : Int)
    (h1 : api_liskov_interval_implies lo1 hi1 lo2 hi2 = true)
    (h2 : api_liskov_interval_implies lo2 hi2 lo3 hi3 = true) :
    api_liskov_interval_implies lo1 hi1 lo3 hi3 = true := by
  simp only [api_liskov_interval_implies, decide_eq_true_eq] at h1 h2 ⊢
  omega

/-- Transitivity and semantic soundness of lower-bound Liskov entailment. -/
theorem thm_api_liskov_lower_bound_trans (c1 c2 c3 : Int)
    (h1 : api_liskov_lower_bound_implies c1 c2 = true)
    (h2 : api_liskov_lower_bound_implies c2 c3 = true) :
    api_liskov_lower_bound_implies c1 c3 = true := by
  simp only [api_liskov_lower_bound_implies, decide_eq_true_eq] at h1 h2 ⊢
  omega

theorem thm_api_liskov_lower_bound_sound (x old_c new_c : Int)
    (h_imp : api_liskov_lower_bound_implies old_c new_c = true)
    (hx : x ≥ old_c) : x ≥ new_c := by
  simp only [api_liskov_lower_bound_implies, decide_eq_true_eq] at h_imp
  omega

/-- Transitivity and semantic soundness of upper-bound Liskov entailment. -/
theorem thm_api_liskov_upper_bound_trans (c1 c2 c3 : Int)
    (h1 : api_liskov_upper_bound_implies c1 c2 = true)
    (h2 : api_liskov_upper_bound_implies c2 c3 = true) :
    api_liskov_upper_bound_implies c1 c3 = true := by
  simp only [api_liskov_upper_bound_implies, decide_eq_true_eq] at h1 h2 ⊢
  omega

theorem thm_api_liskov_upper_bound_sound (x old_c new_c : Int)
    (h_imp : api_liskov_upper_bound_implies old_c new_c = true)
    (hx : x ≤ old_c) : x ≤ new_c := by
  simp only [api_liskov_upper_bound_implies, decide_eq_true_eq] at h_imp
  omega

/-- Soundness of combined Liskov contract check: passes iff both contravariant req and covariant ens hold. -/
theorem thm_api_contract_liskov_sound (req_ok ens_ok : Bool) :
    api_contract_liskov_ok req_ok ens_ok = true ↔ (req_ok = true ∧ ens_ok = true) := by
  cases req_ok <;> cases ens_ok <;> simp [api_contract_liskov_ok]

/-- Exact breaking-change tag classification (`1..=13` are breaking; `0` compatible and `14` added are non-breaking). -/
theorem thm_api_diff_is_breaking_bounds (tag : Int) :
    api_diff_is_breaking tag = true ↔ (tag ≥ 1 ∧ tag ≤ 13) := by
  simp [api_diff_is_breaking]

theorem thm_api_diff_nonbreaking_tags :
    api_diff_is_breaking 0 = false ∧ api_diff_is_breaking 14 = false := by
  decide

/-- Breaking-change monotonicity of the strict D-70 release gate:
    adding more breaking violations, unregistered symbols, or missing `#<id>` tags
    can never turn a failing gate into a passing gate. -/
theorem thm_api_strict_gate_monotone
    (b1 u1 m1 b2 u2 m2 : Int)
    (hb1 : b1 ≥ 0) (hu1 : u1 ≥ 0) (hm1 : m1 ≥ 0)
    (hb : b1 ≤ b2) (hu : u1 ≤ u2) (hm : m1 ≤ m2)
    (h_ok2 : api_strict_gate_ok b2 u2 m2 = true) :
    api_strict_gate_ok b1 u1 m1 = true := by
  simp only [api_strict_gate_ok, decide_eq_true_eq] at h_ok2 ⊢
  omega
