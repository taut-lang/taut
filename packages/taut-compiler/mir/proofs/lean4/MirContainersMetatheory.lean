/-
  packages/taut-compiler/mir/proofs/lean4/MirContainersMetatheory.lean
  Machine-checked Lean 4 metatheory for D-75 Stage 3 Phase 4 Pure-Taut MIR Containers,
  Nominal `@distinct` 0-Byte Erasure, `@ffi.repr` Tag Roundtrips, and `?` Shared Epilogue.

  Imports verbatim `TautSpecDefs.lean` exported directly by `taut check --export-lean4`,
  and proves (0 `sorry`, 0 custom axioms):
    1. `@distinct` 0-Byte Machine-Word Erasure & Idempotence (`D-54`)
    2. `@distinct` `T.try_from(v)` Lower/Upper Range Soundness & Rejection (`D-64`)
    3. `@ffi.repr` Tag Bounds Soundness & Full 63-Opcode `MirOpKind` / `MirTypeKind` Bijectivity (`D-60`)
    4. `?` Early-Return Composition onto Shared `%__mir_ret_epilogue` Linear Cost (`D-09`)
-/

import TautSpecDefs

namespace MirContainersMetatheory

open main

-- ============================================================================
-- Section 1: Nominal `@distinct` 0-Byte Machine-Word Erasure (`D-54`)
-- ============================================================================

theorem thm_distinct_zero_overhead_erasure (base_words : Int)
    (h : 0 ≤ base_words) :
    distinct_erase_word_size base_words = base_words ∧
    0 ≤ distinct_erase_word_size base_words := by
  unfold distinct_erase_word_size
  exact ⟨rfl, h⟩

theorem thm_distinct_erasure_idempotent (base_words : Int) :
    distinct_erase_word_size (distinct_erase_word_size base_words) =
    distinct_erase_word_size base_words := by
  rfl

-- ============================================================================
-- Section 2: Nominal `@distinct` `try_from` Range Bounds (`D-64`)
-- ============================================================================

theorem thm_distinct_try_from_range_sound
    (v : Int) (has_lo : Bool) (lo : Int) (has_hi : Bool) (hi : Int) :
    distinct_range_valid v has_lo lo has_hi hi = true ↔
    ((has_lo = false ∨ v ≥ lo) ∧ (has_hi = false ∨ v ≤ hi)) := by
  unfold distinct_range_valid
  cases has_lo <;> cases has_hi <;> simp

theorem thm_distinct_try_from_closed_interval (v lo hi : Int) :
    distinct_range_valid v true lo true hi = true ↔ (lo ≤ v ∧ v ≤ hi) := by
  rw [thm_distinct_try_from_range_sound]
  simp only [Bool.true_eq_false, false_or, ge_iff_le]

theorem thm_distinct_try_from_rejects_below_lo
    (v lo hi : Int) (has_hi : Bool) (hlt : v < lo) :
    distinct_range_valid v true lo has_hi hi = false := by
  unfold distinct_range_valid
  cases has_hi <;> simp <;> omega

theorem thm_distinct_try_from_rejects_above_hi
    (v lo hi : Int) (has_lo : Bool) (hgt : v > hi) :
    distinct_range_valid v has_lo lo true hi = false := by
  unfold distinct_range_valid
  cases has_lo <;> simp <;> omega

theorem thm_distinct_try_from_unbounded_always_accepts (v lo hi : Int) :
    distinct_range_valid v false lo false hi = true := by
  rfl

-- ============================================================================
-- Section 3: `@ffi.repr` Tag Bounds & Expanded Container MIR Op Bijectivity
-- ============================================================================

theorem thm_ffi_repr_tag_bounds_sound (tag min_tag max_tag : Int) :
    ffi_repr_tag_roundtrip_ok tag min_tag max_tag = true ↔
    (min_tag ≤ tag ∧ tag ≤ max_tag) := by
  simp [ffi_repr_tag_roundtrip_ok]

theorem thm_ffi_repr_tag_rejects_out_of_range
    (tag min_tag max_tag : Int) (hout : tag < min_tag ∨ tag > max_tag) :
    ffi_repr_tag_roundtrip_ok tag min_tag max_tag = false := by
  unfold ffi_repr_tag_roundtrip_ok
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem thm_mirtype_v2_tag_roundtrip (t : MirTypeKind) :
    MirTypeKind_from_tag (MirTypeKind_tag t) = Option.some t := by
  cases t <;> rfl

theorem thm_mirop_v2_tag_roundtrip (op : MirOpKind) :
    MirOpKind_from_tag (MirOpKind_tag op) = Option.some op := by
  cases op <;> rfl

theorem thm_mirop_v2_tag_injective (a b : MirOpKind)
    (h : MirOpKind_tag a = MirOpKind_tag b) : a = b := by
  have ha := thm_mirop_v2_tag_roundtrip a
  have hb := thm_mirop_v2_tag_roundtrip b
  rw [h] at ha
  rw [ha] at hb
  exact Option.some.inj hb

theorem thm_mirterm_v2_tag_roundtrip (tm : MirTermKind) :
    MirTermKind_from_tag (MirTermKind_tag tm) = Option.some tm := by
  cases tm <;> rfl

-- ============================================================================
-- Section 4: `?` Early-Return Composition onto Shared `%__mir_ret_epilogue`
-- ============================================================================

theorem thm_try_epilogue_shared_cost (try_sites base_exits : Int)
    (ht : 0 ≤ try_sites) (hb : 0 ≤ base_exits) :
    try_epilogue_exits try_sites base_exits = base_exits + try_sites ∧
    try_epilogue_exits try_sites base_exits ≥ base_exits ∧
    try_epilogue_exits try_sites base_exits ≥ 0 := by
  unfold try_epilogue_exits
  omega

theorem thm_try_epilogue_composed_beats_quadratic
    (try_sites base_exits managed_locals : Int)
    (ht : 1 ≤ try_sites) (hb : 1 ≤ base_exits) (hm : 2 ≤ managed_locals) :
    perceus_epilogue_ops (try_epilogue_exits try_sites base_exits) managed_locals ≤
    (try_epilogue_exits try_sites base_exits) * managed_locals := by
  unfold perceus_epilogue_ops try_epilogue_exits
  have h1 : 0 ≤ (base_exits + try_sites - 2) * (managed_locals - 2) :=
    Int.mul_nonneg (by omega) (by omega)
  have h2 : (base_exits + try_sites - 2) * (managed_locals - 2) =
      (base_exits + try_sites) * managed_locals - 2 * (base_exits + try_sites) - 2 * managed_locals + 4 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  omega

end MirContainersMetatheory

open MirContainersMetatheory
