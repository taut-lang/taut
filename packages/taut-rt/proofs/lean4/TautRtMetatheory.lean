/-
  Taut Pure-Taut Runtime Metatheory (`packages/taut-rt/proofs/lean4/TautRtMetatheory.lean`)
  =========================================================================================
  Imports the verbatim `TautSpecDefs.lean` exported directly from
  `packages/taut-rt/proofs/rt_specs.taut` via `taut check --export-lean4`,
  and machine-checks 57 theorems (0 `sorry`, 0 custom axioms, 0 Mathlib):

    1. Perceus TautObj layout, `align64`, `DEF-59` over-aligned cstruct, RC/immortal & ASan freelist (20)
    2. Channel ring-buffer wrapping, modular equivalence, conservation & `select_n` fairness (12)
    3. Arena slab capacity, `align8`, scoped bump allocator bounds & nesting depth (11)
    4. Linux `x86_64` / `aarch64` 13-syscall table bijection, right-inverse, injectivity & dispatch (10)
    5. Stackless async M:N preemption decision kernel (`DEF-144` main-helper thrash prevention) (4)
-/

import TautSpecDefs

set_option linter.unusedVariables false

open rt_specs

-- =========================================================================
-- 1. Perceus Header Layout, Align64, DEF-59 CStruct & RC/Immortal Arithmetic
-- =========================================================================

theorem thm_align64_ge_and_mod (n : Int) (hn : 0 ≤ n) :
    n ≤ spec_align64 n ∧ spec_align64 n ≤ n + 63 ∧ spec_align64 n % 64 = 0 := by
  dsimp only [spec_align64]
  omega

theorem thm_align64_idempotent (n : Int) (hn : 0 ≤ n) :
    spec_align64 (spec_align64 n) = spec_align64 n := by
  dsimp only [spec_align64]
  omega

theorem thm_align64_monotone (a b : Int) (ha : 0 ≤ a) (hab : a ≤ b) :
    spec_align64 a ≤ spec_align64 b := by
  dsimp only [spec_align64]
  omega

theorem thm_align64_zero : spec_align64 0 = 0 := by
  decide

theorem thm_taut_obj_bytes_header (w : Int) (hw : 0 ≤ w) :
    spec_taut_obj_bytes w = 40 + w * 8 ∧ 40 ≤ spec_taut_obj_bytes w := by
  dsimp only [spec_taut_obj_bytes]
  omega

theorem thm_taut_obj_bytes_mod8 (w : Int) :
    spec_taut_obj_bytes w % 8 = 0 := by
  dsimp only [spec_taut_obj_bytes]
  omega

theorem thm_taut_obj_bytes_injective (a b : Int)
    (h : spec_taut_obj_bytes a = spec_taut_obj_bytes b) : a = b := by
  dsimp only [spec_taut_obj_bytes] at h
  omega

theorem thm_taut_obj_bytes_strict_mono (a b : Int) (hab : a < b) :
    spec_taut_obj_bytes a < spec_taut_obj_bytes b := by
  dsimp only [spec_taut_obj_bytes]
  omega

theorem thm_cstruct_aligned_words_room (bs align : Int) (hbs : 0 ≤ bs)
    (halign : align = 8 ∨ align = 16 ∨ align = 32 ∨ align = 64) :
    1 ≤ spec_cstruct_aligned_words bs align ∧ spec_cstruct_aligned_words bs align * 8 ≥ bs := by
  dsimp only [spec_cstruct_aligned_words]
  rcases halign with rfl | rfl | rfl | rfl <;> split <;> omega

theorem thm_cstruct_def59_overaligned_slack (bs align : Int) (hbs : 0 ≤ bs)
    (halign : align = 16 ∨ align = 32 ∨ align = 64) :
    spec_cstruct_aligned_words bs align * 8 ≥ bs + align := by
  dsimp only [spec_cstruct_aligned_words]
  rcases halign with rfl | rfl | rfl <;> split <;> omega

theorem thm_rc_special_disjoint_live (rc : Int) :
    (spec_rc_is_special rc = true) ↔ rc < 0 := by
  dsimp only [spec_rc_is_special]
  simp

theorem thm_rc_immortal_is_special (rc : Int)
    (h : spec_rc_is_immortal rc = true) :
    spec_rc_is_special rc = true ∧ rc = -3 := by
  dsimp only [spec_rc_is_immortal, spec_rc_is_special] at *
  simp at *
  omega

theorem thm_rc_unique_not_special (rc : Int)
    (h : spec_rc_is_unique rc = true) :
    spec_rc_is_special rc = false ∧ spec_rc_is_immortal rc = false ∧ rc = 1 := by
  dsimp only [spec_rc_is_unique, spec_rc_is_special, spec_rc_is_immortal] at *
  simp at *
  omega

theorem thm_rc_inc_preserves_immortal (rc : Int) :
    (rc ≤ 0 → spec_rc_after_inc rc = rc) ∧ (rc > 0 → spec_rc_after_inc rc = rc + 1) := by
  dsimp only [spec_rc_after_inc]
  split <;> omega

theorem thm_rc_dec_preserves_immortal (rc : Int) :
    (rc ≤ 0 → spec_rc_after_dec rc = rc) ∧ (rc > 0 → spec_rc_after_dec rc = rc - 1) := by
  dsimp only [spec_rc_after_dec]
  split <;> omega

theorem thm_rc_inc_dec_roundtrip (rc : Int) (h : rc > 0) :
    spec_rc_after_dec (spec_rc_after_inc rc) = rc := by
  dsimp only [spec_rc_after_inc, spec_rc_after_dec]
  repeat (first | split | omega)

theorem thm_rc_freeze_idempotent (rc : Int) :
    spec_rc_freeze_immortal (spec_rc_freeze_immortal rc) = spec_rc_freeze_immortal rc
      ∧ (rc > 0 → spec_rc_freeze_immortal rc = -3) := by
  dsimp only [spec_rc_freeze_immortal]
  repeat (first | split | omega)

theorem thm_rc_freeze_absorbs_inc_dec (rc : Int) (h : rc > 0) :
    spec_rc_after_inc (spec_rc_freeze_immortal rc) = -3
      ∧ spec_rc_after_dec (spec_rc_freeze_immortal rc) = -3 := by
  dsimp only [spec_rc_freeze_immortal, spec_rc_after_inc, spec_rc_after_dec]
  repeat (first | split | omega)

theorem thm_freelist_asan_disabled (cap is_asan len pad : Int) :
    (is_asan ≠ 0 → spec_freelist_eligible cap is_asan len pad = 0)
      ∧ (pad ≠ 0 → spec_freelist_eligible cap is_asan len pad = 0)
      ∧ (len ≥ 512 → spec_freelist_eligible cap is_asan len pad = 0) := by
  dsimp only [spec_freelist_eligible]
  repeat (first | split | omega)

theorem thm_freelist_cap_range_necessary (cap is_asan len pad : Int)
    (h : spec_freelist_eligible cap is_asan len pad = 1) :
    is_asan = 0 ∧ pad = 0 ∧ 1 ≤ cap ∧ cap ≤ 16 ∧ len < 512 := by
  dsimp only [spec_freelist_eligible] at h
  split at h
  · omega
  · split at h
    · omega
    · split at h
      · omega
      · omega

-- =========================================================================
-- 2. Channel Ring-Buffer Wrapping, Conservation & `select_n` Fairness
-- =========================================================================

theorem thm_ring_next_in_bounds (idx cap : Int) (hc : 1 ≤ cap) (hi : 0 ≤ idx ∧ idx < cap) :
    0 ≤ spec_ring_next idx cap ∧ spec_ring_next idx cap < cap := by
  dsimp only [spec_ring_next]
  split <;> omega

theorem thm_ring_next_injective (i j cap : Int) (hc : 1 ≤ cap)
    (hi : 0 ≤ i ∧ i < cap) (hj : 0 ≤ j ∧ j < cap)
    (heq : spec_ring_next i cap = spec_ring_next j cap) : i = j := by
  dsimp only [spec_ring_next] at heq
  split at heq <;> split at heq <;> omega

theorem thm_ring_next_wraps_at_last (cap : Int) (hc : 1 ≤ cap) :
    spec_ring_next (cap - 1) cap = 0 := by
  dsimp only [spec_ring_next]
  split <;> omega

theorem thm_ring_advance_in_bounds (idx step cap : Int)
    (hc : 1 ≤ cap) (hi : 0 ≤ idx ∧ idx < cap) (hs : 0 ≤ step ∧ step < cap) :
    0 ≤ spec_ring_advance idx step cap ∧ spec_ring_advance idx step cap < cap := by
  dsimp only [spec_ring_advance]
  split <;> omega

theorem thm_ring_advance_zero (idx cap : Int) (hi : 0 ≤ idx ∧ idx < cap) :
    spec_ring_advance idx 0 cap = idx := by
  dsimp only [spec_ring_advance]
  split <;> omega

theorem thm_ring_advance_one_eq_next (idx cap : Int) (hc : 2 ≤ cap) (hi : 0 ≤ idx ∧ idx < cap) :
    spec_ring_advance idx 1 cap = spec_ring_next idx cap := by
  dsimp only [spec_ring_advance, spec_ring_next]
  split <;> split <;> omega

theorem thm_ring_advance_mod_equiv (idx step cap : Int)
    (hc : 1 ≤ cap) (hi : 0 ≤ idx ∧ idx < cap) (hs : 0 ≤ step ∧ step < cap) :
    spec_ring_advance idx step cap = (idx + step) % cap := by
  dsimp only [spec_ring_advance]
  split
  · have h1 : idx + step = (idx + step - cap) + cap := by omega
    rw [h1, Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]

theorem thm_chan_free_slots_conservation (cap len : Int) (hc : 1 ≤ cap) (hl : 0 ≤ len ∧ len ≤ cap) :
    0 ≤ spec_chan_free_slots cap len
      ∧ spec_chan_free_slots cap len ≤ cap
      ∧ spec_chan_free_slots cap len + len = cap := by
  dsimp only [spec_chan_free_slots]
  omega

theorem thm_chan_enqueue_requires_open_and_room (closed cap len : Int)
    (hc : 1 ≤ cap) (hl : 0 ≤ len ∧ len ≤ cap) :
    (closed ≠ 0 → spec_chan_can_enqueue closed cap len = 0)
      ∧ (len = cap → spec_chan_can_enqueue closed cap len = 0) := by
  dsimp only [spec_chan_can_enqueue]
  repeat (first | split | omega)

theorem thm_chan_enqueue_iff_free_slots_pos (cap len : Int)
    (hc : 1 ≤ cap) (hl : 0 ≤ len ∧ len ≤ cap) :
    spec_chan_can_enqueue 0 cap len = 1 ↔ spec_chan_free_slots cap len > 0 := by
  dsimp only [spec_chan_can_enqueue, spec_chan_free_slots]
  constructor <;> intro h
  · split at h
    · omega
    · split at h <;> omega
  · split
    · omega
    · split <;> omega

theorem thm_select_slot_in_bounds (start offset count : Int)
    (hc : 1 ≤ count) (hs : 0 ≤ start ∧ start < count) (ho : 0 ≤ offset ∧ offset < count) :
    0 ≤ spec_select_slot start offset count ∧ spec_select_slot start offset count < count := by
  dsimp only [spec_select_slot]
  split <;> omega

theorem thm_select_slot_injective_in_offset (start k1 k2 count : Int)
    (hc : 1 ≤ count) (hs : 0 ≤ start ∧ start < count)
    (hk1 : 0 ≤ k1 ∧ k1 < count) (hk2 : 0 ≤ k2 ∧ k2 < count)
    (heq : spec_select_slot start k1 count = spec_select_slot start k2 count) : k1 = k2 := by
  dsimp only [spec_select_slot] at heq
  split at heq <;> split at heq <;> omega

-- =========================================================================
-- 3. Arena Slab Capacity, Alignment & Scoped Bump Allocator Bounds
-- =========================================================================

theorem thm_align8_ge_and_mod (n : Int) (hn : 0 ≤ n) :
    n ≤ spec_align8 n ∧ spec_align8 n ≤ n + 7 ∧ spec_align8 n % 8 = 0 := by
  dsimp only [spec_align8]
  omega

theorem thm_align8_idempotent (n : Int) (hn : 0 ≤ n) :
    spec_align8 (spec_align8 n) = spec_align8 n := by
  dsimp only [spec_align8]
  omega

theorem thm_align8_le_align64 (n : Int) (hn : 0 ≤ n) :
    spec_align8 n ≤ spec_align64 n := by
  dsimp only [spec_align8, spec_align64]
  omega

theorem thm_arena_slab_cap_bounds (req : Int) (hr : 0 ≤ req) :
    65536 ≤ spec_arena_slab_cap req ∧ req ≤ spec_arena_slab_cap req := by
  dsimp only [spec_arena_slab_cap]
  split <;> omega

theorem thm_arena_slab_cap_idempotent (req : Int) :
    spec_arena_slab_cap (spec_arena_slab_cap req) = spec_arena_slab_cap req := by
  dsimp only [spec_arena_slab_cap]
  repeat (first | split | omega)

theorem thm_arena_slab_cap_monotone (a b : Int) (hab : a ≤ b) :
    spec_arena_slab_cap a ≤ spec_arena_slab_cap b := by
  dsimp only [spec_arena_slab_cap]
  repeat (first | split | omega)

theorem thm_scope_alloc_cap_aligned (req : Int) (hr : 0 ≤ req) :
    4096 ≤ spec_scope_alloc_cap req
      ∧ req ≤ spec_scope_alloc_cap req
      ∧ spec_scope_alloc_cap req % 8 = 0 := by
  dsimp only [spec_scope_alloc_cap]
  split <;> omega

theorem thm_scope_alloc_cap_idempotent (req : Int) (hr : 0 ≤ req) :
    spec_scope_alloc_cap (spec_scope_alloc_cap req) = spec_scope_alloc_cap req := by
  dsimp only [spec_scope_alloc_cap]
  repeat (first | split | omega)

theorem thm_arena_has_room_no_overflow (used cap req : Int)
    (hu : 0 ≤ used ∧ used ≤ cap) (hr : 0 ≤ req) :
    spec_arena_has_room used cap req = 1 ↔ used + req ≤ cap := by
  dsimp only [spec_arena_has_room]
  split <;> omega

theorem thm_arena_has_room_monotone_req (used cap r1 r2 : Int)
    (hr : r1 ≤ r2) (h : spec_arena_has_room used cap r2 = 1) :
    spec_arena_has_room used cap r1 = 1 := by
  dsimp only [spec_arena_has_room] at *
  split at h
  · split <;> omega
  · omega

theorem thm_arena_next_depth_bounded (depth : Int) (hd : 0 ≤ depth ∧ depth < 64) :
    1 ≤ spec_arena_next_depth depth
      ∧ spec_arena_next_depth depth ≤ 64
      ∧ spec_arena_next_depth depth = depth + 1 := by
  dsimp only [spec_arena_next_depth]
  omega

-- =========================================================================
-- 4. Linux `x86_64` & `aarch64` 13-Syscall Table Bijection & Validity
-- =========================================================================

theorem thm_linux_x86_64_valid_range (op : Int) (hop : 0 ≤ op ∧ op ≤ 12) :
    0 ≤ spec_linux_sys_x86_64 op ∧ spec_linux_sys_x86_64 op ≤ 512 := by
  dsimp only [spec_linux_sys_x86_64]
  repeat (first | split | omega)

theorem thm_linux_aarch64_valid_range (op : Int) (hop : 0 ≤ op ∧ op ≤ 12) :
    0 ≤ spec_linux_sys_aarch64 op ∧ spec_linux_sys_aarch64 op ≤ 512 := by
  dsimp only [spec_linux_sys_aarch64]
  repeat (first | split | omega)

theorem thm_linux_x86_64_bijection (op : Int) (hop : 0 ≤ op ∧ op ≤ 12) :
    spec_linux_x86_64_to_op (spec_linux_sys_x86_64 op) = op := by
  have hcases :
      op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6
        ∨ op = 7 ∨ op = 8 ∨ op = 9 ∨ op = 10 ∨ op = 11 ∨ op = 12 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem thm_linux_aarch64_bijection (op : Int) (hop : 0 ≤ op ∧ op ≤ 12) :
    spec_linux_aarch64_to_op (spec_linux_sys_aarch64 op) = op := by
  have hcases :
      op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6
        ∨ op = 7 ∨ op = 8 ∨ op = 9 ∨ op = 10 ∨ op = 11 ∨ op = 12 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem thm_linux_x86_64_right_inv (nr : Int) (h : 0 ≤ spec_linux_x86_64_to_op nr) :
    spec_linux_sys_x86_64 (spec_linux_x86_64_to_op nr) = nr := by
  dsimp only [spec_linux_x86_64_to_op, spec_linux_sys_x86_64] at h ⊢
  repeat (first | omega | split at h | split | decide)

theorem thm_linux_aarch64_right_inv (nr : Int) (h : 0 ≤ spec_linux_aarch64_to_op nr) :
    spec_linux_sys_aarch64 (spec_linux_aarch64_to_op nr) = nr := by
  dsimp only [spec_linux_aarch64_to_op, spec_linux_sys_aarch64] at h ⊢
  repeat (first | omega | split at h | split | decide)

theorem thm_linux_x86_64_injective (a b : Int)
    (ha : 0 ≤ a ∧ a ≤ 12) (hb : 0 ≤ b ∧ b ≤ 12)
    (heq : spec_linux_sys_x86_64 a = spec_linux_sys_x86_64 b) : a = b := by
  have h1 := thm_linux_x86_64_bijection a ha
  have h2 := thm_linux_x86_64_bijection b hb
  rw [heq] at h1
  omega

theorem thm_linux_aarch64_injective (a b : Int)
    (ha : 0 ≤ a ∧ a ≤ 12) (hb : 0 ≤ b ∧ b ≤ 12)
    (heq : spec_linux_sys_aarch64 a = spec_linux_sys_aarch64 b) : a = b := by
  have h1 := thm_linux_aarch64_bijection a ha
  have h2 := thm_linux_aarch64_bijection b hb
  rw [heq] at h1
  omega

theorem thm_linux_dispatch_valid (arch op : Int)
    (harch : arch = 0 ∨ arch = 1) (hop : 0 ≤ op ∧ op ≤ 12) :
    0 ≤ spec_linux_sys_dispatch arch op ∧ spec_linux_sys_dispatch arch op ≤ 512 := by
  dsimp only [spec_linux_sys_dispatch]
  rcases harch with rfl | rfl
  · simp [thm_linux_x86_64_valid_range op hop]
  · simp [thm_linux_aarch64_valid_range op hop]

theorem thm_linux_dispatch_injective_per_arch (arch a b : Int)
    (harch : arch = 0 ∨ arch = 1) (ha : 0 ≤ a ∧ a ≤ 12) (hb : 0 ≤ b ∧ b ≤ 12)
    (heq : spec_linux_sys_dispatch arch a = spec_linux_sys_dispatch arch b) : a = b := by
  dsimp only [spec_linux_sys_dispatch] at heq
  rcases harch with rfl | rfl
  · simp at heq
    exact thm_linux_x86_64_injective a b ha hb heq
  · simp at heq
    exact thm_linux_aarch64_injective a b ha hb heq

-- =========================================================================
-- 5. M:N Async Preemption & Main-Helper Anti-Thrashing (`DEF-144`)
-- =========================================================================

theorem thm_def144_async_should_preempt_sound (has_p : Bool) (p_flag : Int) (is_main : Bool) :
    let r := rt_async_should_preempt_spec has_p p_flag is_main
    (r = 0 ∨ r = 1)
      ∧ ((has_p = false ∧ is_main = true) → r = 0)
      ∧ ((has_p = false ∧ is_main = false) → r = 1)
      ∧ ((has_p = true ∧ p_flag ≠ 0) → r = 1)
      ∧ ((has_p = true ∧ p_flag = 0) → r = 0) := by
  cases has_p <;> cases is_main <;> dsimp only [rt_async_should_preempt_spec] <;> by_cases h : p_flag = 0 <;> simp [h]

theorem thm_def144_main_helper_never_thrashes (p_flag : Int) :
    rt_async_should_preempt_spec false p_flag true = 0 := by
  rfl

theorem thm_def144_detached_worker_always_yields (p_flag : Int) :
    rt_async_should_preempt_spec false p_flag false = 1 := by
  rfl

theorem thm_def144_worker_with_p_iff_flag (p_flag : Int) (is_main : Bool) :
    rt_async_should_preempt_spec true p_flag is_main = 1 ↔ p_flag ≠ 0 := by
  dsimp only [rt_async_should_preempt_spec]
  by_cases h : p_flag = 0 <;> simp [h]
