-- packages/taut-pkg/api/proofs/lean4/TautSpecDefs.lean
-- Standalone zero-Mathlib Lean 4 definitions mirroring the 10 pinned pure spec kernels
-- in `packages/taut-pkg/api/compat_spec.taut` (`D-70` API compatibility & Liskov subtyping).

namespace TautApiSpec

def api_version_ge (maj_a min_a pat_a maj_b min_b pat_b : Int) : Bool :=
  decide (maj_a > maj_b ∨ (maj_a = maj_b ∧ (min_a > min_b ∨ (min_a = min_b ∧ pat_a ≥ pat_b))))

def api_guarantees_compatible
    (old_pure old_no_heap old_no_cow old_async old_unsafe : Bool)
    (new_pure new_no_heap new_no_cow new_async new_unsafe : Bool) : Bool :=
  (!old_pure || new_pure)
    && (!old_no_heap || new_no_heap)
    && (!old_no_cow || new_no_cow)
    && (old_async == new_async)
    && (old_unsafe || !new_unsafe)

def api_arity_compatible (old_arity new_arity : Int) : Bool :=
  decide (old_arity = new_arity)

def api_visibility_compatible (old_is_pub new_is_pub : Bool) : Bool :=
  !old_is_pub || new_is_pub

def api_liskov_interval_implies (old_lo old_hi new_lo new_hi : Int) : Bool :=
  decide (old_lo ≥ new_lo ∧ old_hi ≤ new_hi)

def api_liskov_lower_bound_implies (old_c new_c : Int) : Bool :=
  decide (old_c ≥ new_c)

def api_liskov_upper_bound_implies (old_c new_c : Int) : Bool :=
  decide (old_c ≤ new_c)

def api_contract_liskov_ok (req_entails ens_entails : Bool) : Bool :=
  req_entails && ens_entails

def api_diff_is_breaking (kind_tag : Int) : Bool :=
  decide (kind_tag ≥ 1 ∧ kind_tag ≤ 13)

def api_strict_gate_ok (breaking_count unregistered_count missing_tags : Int) : Bool :=
  decide (breaking_count = 0 ∧ unregistered_count = 0 ∧ missing_tags = 0)

end TautApiSpec
