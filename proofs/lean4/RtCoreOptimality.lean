/-
  Taut Verified Runtime Microkernel (`packages/taut-rt-core/`) — Optimality & Equivalence Proofs
  ==============================================================================================
  Machine-checked in Lean 4 (v4.36.0) with ZERO `sorry`, ZERO Mathlib, and ZERO custom axioms.

  Establishes four core theorems (plus supporting exact-equivalence lemmas) backing Phase 4.1
  Pilot 2 (`packages/taut-rt-core/`, `packages/taut-rt/sync/rt_sync_abi.taut`, and
  `crates/taut-rt-src/c/taut_rt_core_gen.h`):

    1. `rt_core_ring_batch_take_equiv_unique` (+ `rt_core_ring_batch_take_narrow_equiv`
       + `rt_core_ring_batch_take_narrow_unsound_on_wide`):
       Proves exact semantic equivalence and uniqueness of `taut_rt_core_ring_batch_take` on
       the wide domain `1 <= max_batch <= 256` (preserving exact `(16, 32, 8)` thresholds),
       proves why eliminating the steal-path `avail < m0` upper clamp is sound on the narrow
       domain `1 <= max_batch <= 32` (`sync_sched_batch_take`), and provides the concrete
       wide-domain counterexample (`avail = 32, is_steal = 1, max_batch = 33, priv_count = 0`)
       showing why narrow deletion is unsound when `max_batch > 32`.
    2. `rt_core_arena_align_up_bitwise_mod_equiv`:
       Bridges 64-bit two's-complement bitmask arithmetic `((u + m) &&& ~~~m)` to exact
       modulo alignment `r % (m + 1) = 0`, tight bounds `u <= r <= u + m`, bitmask zeroing
       `(r &&& m) = 0`, equivalence with the original 4-way `%` implementation, and
       uniqueness of the multiple of `m + 1` in `[u, u + m]` for `m ∈ {7, 15, 31, 63}`.
    3. `rt_core_list_shrink_dead_branch_elim`:
       Proves `c > 32 ∧ 4 * l < c → c / 2 ≥ l ∧ c / 2 = c >>> 1` (both `Nat` logical shift
       and 64-bit signed `BitVec.sshiftRight 1`) and full equivalence of `taut_rt_core_list_shrink_cap`.
    4. `rt_core_checked_alloc_no_upper_overflow`:
       Proves `0 ≤ h ≤ 1024 ∧ 1 ≤ e ≤ 64 ∧ 0 ≤ n ≤ 1073741800 → h + n * e ≤ 68719476736`
       and full equivalence of `taut_rt_core_checked_alloc_bytes` after removing the dead upper check.

  License: MIT (Copyright (c) 2026 cpunion)
-/

namespace RtCoreOptimality

-- =========================================================================
-- 1. Chase-Lev / SPMC `ring_batch_take` Wide Equivalence, Uniqueness,
--    Narrow-Domain Clamp Elimination & Wide-Domain Counterexample
-- =========================================================================

def orig_ring_batch_take (avail is_steal max_batch priv_count : Int) : Int :=
  let raw :=
    if avail = 1 then
      1
    else if is_steal ≠ 0 then
      if avail ≥ 32 then
        max_batch
      else if avail > 16 then
        if max_batch < 8 then max_batch else 8
      else
        1
    else if avail > max_batch then
      max_batch
    else
      avail
  let free_priv := max_batch - priv_count
  let capped := if raw - 1 > free_priv then free_priv + 1 else raw
  let bounded := if capped > avail then avail else capped
  if bounded < 1 then 1 else bounded

def opt_ring_batch_take (avail is_steal max_batch priv_count : Int) : Int :=
  let cap := (max_batch - priv_count) + 1
  let m0 := if cap < max_batch then cap else max_batch
  let limit := if avail < m0 then avail else m0
  if is_steal ≠ 0 ∧ avail < 32 then
    if avail ≤ 16 then
      1
    else if limit < 8 then
      limit
    else
      8
  else
    limit

def narrow_ring_batch_take (avail is_steal max_batch priv_count : Int) : Int :=
  let cap := (max_batch - priv_count) + 1
  let m0 := if cap < max_batch then cap else max_batch
  if is_steal ≠ 0 then
    if avail ≥ 32 then
      m0
    else if avail > 16 then
      if m0 < 8 then m0 else 8
    else
      1
  else if avail < m0 then
    avail
  else
    m0

/-- Exact 3-regime `@verify.unique_result` piecewise specification of `ring_batch_take`. -/
def ring_batch_take_spec (avail is_steal max_batch priv_count result : Int) : Prop :=
  ((is_steal ≠ 0 ∧ avail ≤ 16) → result = 1) ∧
  ((is_steal ≠ 0 ∧ avail > 16 ∧ avail < 32) →
    result =
      (if max_batch < 8 then
        if max_batch ≤ (max_batch - priv_count + 1) then max_batch else max_batch - priv_count + 1
      else
        if 8 ≤ (max_batch - priv_count + 1) then 8 else max_batch - priv_count + 1)) ∧
  ((is_steal = 0 ∨ avail ≥ 32) →
    result =
      (if avail ≤ max_batch then
        if avail ≤ (max_batch - priv_count + 1) then avail else max_batch - priv_count + 1
      else
        if max_batch ≤ (max_batch - priv_count + 1) then max_batch else max_batch - priv_count + 1))

theorem rt_core_ring_batch_take_equiv_unique
    (avail is_steal max_batch priv_count : Int)
    (h_avail : 1 ≤ avail ∧ avail ≤ 65536)
    (h_max : 1 ≤ max_batch ∧ max_batch ≤ 256)
    (h_priv : 0 ≤ priv_count ∧ priv_count ≤ max_batch) :
    opt_ring_batch_take avail is_steal max_batch priv_count =
      orig_ring_batch_take avail is_steal max_batch priv_count ∧
    ring_batch_take_spec avail is_steal max_batch priv_count
      (opt_ring_batch_take avail is_steal max_batch priv_count) ∧
    (∀ r1 r2 : Int,
      ring_batch_take_spec avail is_steal max_batch priv_count r1 →
      ring_batch_take_spec avail is_steal max_batch priv_count r2 →
      r1 = r2) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold opt_ring_batch_take orig_ring_batch_take
    dsimp only
    by_cases hs : is_steal = 0 <;> simp only [hs, ne_eq, not_true_eq_false, not_false_eq_true, false_and, true_and, ite_true, ite_false] <;>
      repeat (first | omega | split)
  · unfold opt_ring_batch_take ring_batch_take_spec
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro h
      repeat (first | omega | split)
    · intro h
      repeat (first | omega | split)
    · intro h
      repeat (first | omega | split)
  · intro r1 r2 h1 h2
    unfold ring_batch_take_spec at h1 h2
    by_cases hs : is_steal = 0
    · have e1 := h1.2.2 (Or.inl hs)
      have e2 := h2.2.2 (Or.inl hs)
      omega
    · by_cases h16 : avail ≤ 16
      · have e1 := h1.1 ⟨hs, h16⟩
        have e2 := h2.1 ⟨hs, h16⟩
        omega
      · by_cases h32 : avail < 32
        · have e1 := h1.2.1 ⟨hs, by omega, h32⟩
          have e2 := h2.2.1 ⟨hs, by omega, h32⟩
          omega
        · have e1 := h1.2.2 (Or.inr (by omega))
          have e2 := h2.2.2 (Or.inr (by omega))
          omega

theorem rt_core_ring_batch_take_narrow_equiv
    (avail is_steal max_batch priv_count : Int)
    (h_avail : 1 ≤ avail ∧ avail ≤ 65536)
    (h_max : 1 ≤ max_batch ∧ max_batch ≤ 32)
    (h_priv : 0 ≤ priv_count ∧ priv_count ≤ max_batch) :
    narrow_ring_batch_take avail is_steal max_batch priv_count =
      orig_ring_batch_take avail is_steal max_batch priv_count ∧
    narrow_ring_batch_take avail is_steal max_batch priv_count =
      opt_ring_batch_take avail is_steal max_batch priv_count := by
  have hwide :=
    (rt_core_ring_batch_take_equiv_unique avail is_steal max_batch priv_count
      h_avail ⟨h_max.1, by omega⟩ h_priv).1
  suffices h :
      narrow_ring_batch_take avail is_steal max_batch priv_count =
        opt_ring_batch_take avail is_steal max_batch priv_count by
    exact ⟨h.trans hwide, h⟩
  unfold narrow_ring_batch_take opt_ring_batch_take
  dsimp only
  by_cases hs : is_steal = 0 <;>
    simp only [hs, ne_eq, not_true_eq_false, not_false_eq_true, false_and, true_and, ite_true, ite_false] <;>
    repeat (first | omega | split)

/-- Counterexample proving why narrow upper-clamp deletion is UNSOUND on the wide `max_batch <= 256` domain. -/
theorem rt_core_ring_batch_take_narrow_unsound_on_wide :
    narrow_ring_batch_take 32 1 33 0 = 33 ∧
    orig_ring_batch_take 32 1 33 0 = 32 ∧
    opt_ring_batch_take 32 1 33 0 = 32 ∧
    narrow_ring_batch_take 32 1 33 0 ≠ orig_ring_batch_take 32 1 33 0 := by
  decide

-- =========================================================================
-- 2. Arena Bump Alignment: 64-Bit Bitmask `(u + m) & ~m` <-> Modulo Equivalence & Uniqueness
-- =========================================================================

def tautAlignUpBitwise (u m : Int) : Int :=
  (BitVec.ofInt 64 (u + m) &&& ~~~(BitVec.ofInt 64 m)).toInt

def tautBand64 (a b : Int) : Int :=
  (BitVec.ofInt 64 a &&& BitVec.ofInt 64 b).toInt

def orig_arena_align_up (u m : Int) : Int :=
  if m = 7 then
    let rem := u % 8
    if rem = 0 then u else u + (8 - rem)
  else if m = 15 then
    let rem := u % 16
    if rem = 0 then u else u + (16 - rem)
  else if m = 31 then
    let rem := u % 32
    if rem = 0 then u else u + (32 - rem)
  else
    let rem := u % 64
    if rem = 0 then u else u + (64 - rem)

private theorem bv64_align_up_pow2 (k : Nat) (hk : 1 ≤ k ∧ k ≤ 6) (x : Nat) (hx : x < 2 ^ 62) :
    let m : Nat := 2 ^ k - 1
    let r : BitVec 64 := BitVec.ofNat 64 x &&& ~~~(BitVec.ofNat 64 m)
    r.toNat = (x / 2 ^ k) * 2 ^ k ∧
    r.toNat < 2 ^ 63 ∧
    (r &&& BitVec.ofNat 64 m) = 0#64 := by
  intro m r
  have hm_lt : m < 2 ^ 64 := by
    have : 2 ^ k ≤ 64 := by
      have : k ≤ 6 := hk.2
      match k with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide
    omega
  have hr_eq : r = BitVec.ofNat 64 ((x / 2 ^ k) * 2 ^ k) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [r, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hi, decide_true]
    have hdiv_bit : (((x / 2 ^ k) * 2 ^ k).testBit i) = (decide (k ≤ i) && x.testBit i) := by
      rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      by_cases hki : k ≤ i
      · simp [hki, Nat.testBit_div_two_pow]
      · simp [hki]
    have hm_bit : m.testBit i = decide (i < k) := by
      have h1 : m = 2 ^ k - 1 := rfl
      rw [h1, Nat.testBit_two_pow_sub_one]
    rw [hdiv_bit, hm_bit]
    by_cases hki : k ≤ i
    · have hnot : ¬ (i < k) := by omega
      simp [hki, hnot]
    · have hlt : i < k := by omega
      simp [hki, hlt]
  have hval_lt : (x / 2 ^ k) * 2 ^ k < 2 ^ 63 := by
    have hle : (x / 2 ^ k) * 2 ^ k ≤ x := Nat.div_mul_le_self x (2 ^ k)
    omega
  have hval_lt64 : (x / 2 ^ k) * 2 ^ k < 2 ^ 64 := by omega
  have hr_toNat : r.toNat = (x / 2 ^ k) * 2 ^ k := by
    rw [hr_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hval_lt64]
  refine ⟨hr_toNat, by omega, ?_⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [r, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true]
  cases (BitVec.ofNat 64 m).getLsbD i <;> simp

private theorem align_up_pow2_int (k : Nat) (hk : 1 ≤ k ∧ k ≤ 6) (u : Int)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1073741824) :
    let m : Int := ((2 ^ k - 1 : Nat) : Int)
    let r : Int := tautAlignUpBitwise u m
    r % (m + 1) = 0 ∧
    u ≤ r ∧
    r ≤ u + m ∧
    tautBand64 r m = 0 ∧
    r = ((u + m) / (m + 1)) * (m + 1) ∧
    (∀ y : Int, u ≤ y ∧ y ≤ u + m ∧ y % (m + 1) = 0 → y = r) := by
  intro m r
  have hpow_le : 2 ^ k ≤ 64 := by
    match k, hk with
    | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => decide
  have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hm_nonneg : 0 ≤ m := by omega
  have hx_nonneg : 0 ≤ u + m := by omega
  have hx_nat_lt : (u + m).toNat < 2 ^ 62 := by omega
  have hbv := bv64_align_up_pow2 k hk (u + m).toNat hx_nat_lt
  have hof_x : BitVec.ofInt 64 (u + m) = BitVec.ofNat 64 (u + m).toNat := by
    have : u + m = ((u + m).toNat : Int) := by omega
    rw [this]; rfl
  have hof_m : BitVec.ofInt 64 m = BitVec.ofNat 64 (2 ^ k - 1) := rfl
  have hr_nat : r = ((((u + m).toNat / 2 ^ k) * 2 ^ k : Nat) : Int) := by
    dsimp only [r, tautAlignUpBitwise]
    rw [hof_x, hof_m, BitVec.toInt_eq_toNat_of_lt (by have := hbv.2.1; omega)]
    exact congrArg Int.ofNat hbv.1
  have hr_div : r = ((u + m) / (m + 1)) * (m + 1) := by
    rw [hr_nat]
    have hmp : m + 1 = ((2 ^ k : Nat) : Int) := by omega
    have hux : u + m = ((u + m).toNat : Int) := by omega
    rw [hmp, hux]
    have h1 : (((u + m).toNat : Int) / ((2 ^ k : Nat) : Int)) = (((u + m).toNat / 2 ^ k : Nat) : Int) := rfl
    rw [h1]
    rfl
  have hmod : r % (m + 1) = 0 := by
    rw [hr_div]
    exact Int.mul_emod_left _ _
  have hlo : u ≤ r := by
    rw [hr_div]
    have hdm : (m + 1) * ((u + m) / (m + 1)) + (u + m) % (m + 1) = u + m :=
      Int.mul_ediv_add_emod (u + m) (m + 1)
    have hcomm : ((u + m) / (m + 1)) * (m + 1) = (m + 1) * ((u + m) / (m + 1)) := Int.mul_comm _ _
    have hrem : (u + m) % (m + 1) < m + 1 := Int.emod_lt_of_pos (u + m) (by omega)
    omega
  have hhi : r ≤ u + m := by
    rw [hr_div]
    have hdm : (m + 1) * ((u + m) / (m + 1)) + (u + m) % (m + 1) = u + m :=
      Int.mul_ediv_add_emod (u + m) (m + 1)
    have hcomm : ((u + m) / (m + 1)) * (m + 1) = (m + 1) * ((u + m) / (m + 1)) := Int.mul_comm _ _
    have hrem0 : 0 ≤ (u + m) % (m + 1) := Int.emod_nonneg (u + m) (by omega)
    omega
  have hband : tautBand64 r m = 0 := by
    dsimp only [tautBand64]
    have hof_r : BitVec.ofInt 64 r = BitVec.ofNat 64 (u + m).toNat &&& ~~~(BitVec.ofNat 64 (2 ^ k - 1)) := by
      dsimp only [r, tautAlignUpBitwise]
      rw [BitVec.ofInt_toInt, hof_x, hof_m]
    rw [hof_r, hof_m, hbv.2.2]
    rfl
  refine ⟨hmod, hlo, hhi, hband, hr_div, ?_⟩
  intro y ⟨hy_lo, hy_hi, hy_mod⟩
  have hq_r : r = (m + 1) * (r / (m + 1)) := by
    have := Int.mul_ediv_add_emod r (m + 1)
    omega
  have hq_y : y = (m + 1) * (y / (m + 1)) := by
    have := Int.mul_ediv_add_emod y (m + 1)
    omega
  have hdiff : (m + 1) * (y / (m + 1) - r / (m + 1)) = y - r := by
    rw [Int.mul_sub, ← hq_y, ← hq_r]
  have hq_eq : y / (m + 1) = r / (m + 1) := by
    by_cases heq : y / (m + 1) = r / (m + 1)
    · exact heq
    · rcases Int.lt_or_gt_of_ne heq with hlt | hgt
      · have h1 : y / (m + 1) - r / (m + 1) ≤ -1 := by omega
        have h2 : (m + 1) * (y / (m + 1) - r / (m + 1)) ≤ (m + 1) * (-1) :=
          Int.mul_le_mul_of_nonneg_left h1 (by omega)
        omega
      · have h1 : 1 ≤ y / (m + 1) - r / (m + 1) := by omega
        have h2 : (m + 1) * 1 ≤ (m + 1) * (y / (m + 1) - r / (m + 1)) :=
          Int.mul_le_mul_of_nonneg_left h1 (by omega)
        omega
  rw [hq_y, hq_eq, ← hq_r]

theorem rt_core_arena_align_up_bitwise_mod_equiv
    (u m : Int)
    (hu : 0 ≤ u ∧ u ≤ 1073741824)
    (hm : m = 7 ∨ m = 15 ∨ m = 31 ∨ m = 63) :
    let r := tautAlignUpBitwise u m
    r % (m + 1) = 0 ∧
    u ≤ r ∧
    r ≤ u + m ∧
    tautBand64 r m = 0 ∧
    r = orig_arena_align_up u m ∧
    (∀ y : Int, u ≤ y ∧ y ≤ u + m ∧ y % (m + 1) = 0 → y = r) := by
  intro r
  rcases hm with rfl | rfl | rfl | rfl
  · have h := align_up_pow2_int 3 ⟨by omega, by omega⟩ u hu.1 hu.2
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_, h.2.2.2.2.2⟩
    have horig : u ≤ orig_arena_align_up u 7 ∧ orig_arena_align_up u 7 ≤ u + 7 ∧ orig_arena_align_up u 7 % 8 = 0 := by
      unfold orig_arena_align_up; dsimp only; split <;> omega
    exact (h.2.2.2.2.2 (orig_arena_align_up u 7) horig).symm
  · have h := align_up_pow2_int 4 ⟨by omega, by omega⟩ u hu.1 hu.2
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_, h.2.2.2.2.2⟩
    have horig : u ≤ orig_arena_align_up u 15 ∧ orig_arena_align_up u 15 ≤ u + 15 ∧ orig_arena_align_up u 15 % 16 = 0 := by
      unfold orig_arena_align_up; dsimp only; split <;> omega
    exact (h.2.2.2.2.2 (orig_arena_align_up u 15) horig).symm
  · have h := align_up_pow2_int 5 ⟨by omega, by omega⟩ u hu.1 hu.2
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_, h.2.2.2.2.2⟩
    have horig : u ≤ orig_arena_align_up u 31 ∧ orig_arena_align_up u 31 ≤ u + 31 ∧ orig_arena_align_up u 31 % 32 = 0 := by
      unfold orig_arena_align_up; dsimp only; split <;> omega
    exact (h.2.2.2.2.2 (orig_arena_align_up u 31) horig).symm
  · have h := align_up_pow2_int 6 ⟨by omega, by omega⟩ u hu.1 hu.2
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_, h.2.2.2.2.2⟩
    have horig : u ≤ orig_arena_align_up u 63 ∧ orig_arena_align_up u 63 ≤ u + 63 ∧ orig_arena_align_up u 63 % 64 = 0 := by
      unfold orig_arena_align_up; dsimp only; split <;> omega
    exact (h.2.2.2.2.2 (orig_arena_align_up u 63) horig).symm

-- =========================================================================
-- 3. `list_shrink_cap`: Dead `half < old_len` Branch Elimination & `>> 1` Equivalence
-- =========================================================================

def tautShr1 (c : Int) : Int :=
  ((BitVec.ofInt 64 c).sshiftRight 1).toInt

def orig_list_shrink_cap (l c : Int) : Int :=
  if c > 32 ∧ l * 4 < c then
    let half := c / 2
    if half < l then l else half
  else
    c

def opt_list_shrink_cap (l c : Int) : Int :=
  if c > 32 ∧ l * 4 < c then
    tautShr1 c
  else
    c

private theorem tautShr1_eq_div2 (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ 63) :
    c / 2 = tautShr1 c := by
  dsimp only [tautShr1]
  have hof : BitVec.ofInt 64 c = BitVec.ofNat 64 c.toNat := by
    have : c = (c.toNat : Int) := by omega
    rw [this]; rfl
  rw [hof, BitVec.sshiftRight_eq]
  have htoInt_c : (BitVec.ofNat 64 c.toNat).toInt = c := by
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [htoInt_c]
  have hshift : c >>> 1 = c / 2 := by
    have hc_eq : c = (c.toNat : Int) := by omega
    rw [hc_eq]
    change (((c.toNat >>> 1 : Nat) : Int)) = ((c.toNat / 2 : Nat) : Int)
    rw [Nat.shiftRight_eq_div_pow]
  rw [hshift]
  have hdiv_of : BitVec.ofInt 64 (c / 2) = BitVec.ofNat 64 (c / 2).toNat := by
    have : c / 2 = ((c / 2).toNat : Int) := by omega
    rw [this]; rfl
  rw [hdiv_of, BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem rt_core_list_shrink_dead_branch_elim
    (l c : Int)
    (_hl : 0 ≤ l)
    (hc : c ≤ 268435456)
    (hcond : c > 32 ∧ 4 * l < c) :
    c / 2 ≥ l ∧
    c / 2 = tautShr1 c ∧
    c.toNat / 2 = c.toNat >>> 1 ∧
    opt_list_shrink_cap l c = orig_list_shrink_cap l c := by
  have hshr : c / 2 = tautShr1 c := tautShr1_eq_div2 c (by omega) (by omega)
  have hge : c / 2 ≥ l := by omega
  have hnat : c.toNat / 2 = c.toNat >>> 1 := by
    rw [Nat.shiftRight_eq_div_pow]
  refine ⟨hge, hshr, hnat, ?_⟩
  unfold opt_list_shrink_cap orig_list_shrink_cap
  dsimp only
  have hc' : c > 32 ∧ l * 4 < c := by omega
  simp only [hc', and_self, ite_true]
  split <;> omega

-- =========================================================================
-- 4. `checked_alloc_bytes`: Proved-Dead Upper Overflow Branch Elimination
-- =========================================================================

def orig_checked_alloc_bytes (h n e : Int) : Int :=
  if n < 0 ∨ n > 1073741800 then
    -1
  else
    let total := h + n * e
    if total > 68719476736 then -1 else total

def opt_checked_alloc_bytes (h n e : Int) : Int :=
  if n < 0 ∨ n > 1073741800 then
    -1
  else
    h + n * e

theorem rt_core_checked_alloc_no_upper_overflow
    (h e n : Int)
    (hh : 0 ≤ h ∧ h ≤ 1024)
    (he : 1 ≤ e ∧ e ≤ 64)
    (hn : 0 ≤ n ∧ n ≤ 1073741800) :
    h + n * e ≤ 68719476736 ∧
    opt_checked_alloc_bytes h n e = orig_checked_alloc_bytes h n e := by
  have hmul : n * e ≤ 1073741800 * 64 := by
    have h1 : n * e ≤ 1073741800 * e := Int.mul_le_mul_of_nonneg_right hn.2 (by omega)
    have h2 : 1073741800 * e ≤ 1073741800 * 64 := Int.mul_le_mul_of_nonneg_left he.2 (by omega)
    omega
  have hbound : h + n * e ≤ 68719476736 := by omega
  refine ⟨hbound, ?_⟩
  unfold opt_checked_alloc_bytes orig_checked_alloc_bytes
  have hok : ¬ (n < 0 ∨ n > 1073741800) := by omega
  simp only [hok, ite_false]
  split <;> omega

theorem rt_core_checked_alloc_full_equiv
    (h e n : Int)
    (hh : 0 ≤ h ∧ h ≤ 1024)
    (he : 1 ≤ e ∧ e ≤ 64) :
    opt_checked_alloc_bytes h n e = orig_checked_alloc_bytes h n e := by
  by_cases hbad : n < 0 ∨ n > 1073741800
  · unfold opt_checked_alloc_bytes orig_checked_alloc_bytes
    simp [hbad]
  · exact (rt_core_checked_alloc_no_upper_overflow h e n hh he (by omega)).2

-- =========================================================================
-- 5. `next_list_cap`: Clamped Doubling Equivalence
-- =========================================================================

def orig_next_list_cap (cur_cap min_needed : Int) : Int :=
  let doubled := if cur_cap ≥ 134217728 then 268435456 else cur_cap * 2
  let grown := if doubled < min_needed then min_needed else doubled
  if grown < 8 then 8 else grown

def opt_next_list_cap (cur_cap min_needed : Int) : Int :=
  let clamped := if cur_cap < 134217728 then cur_cap else 134217728
  let doubled := clamped + clamped
  let grown := if doubled < min_needed then min_needed else doubled
  if grown < 8 then 8 else grown

theorem rt_core_next_list_cap_equiv
    (cur_cap min_needed : Int)
    (hc : 0 ≤ cur_cap ∧ cur_cap ≤ 268435456)
    (hm : 1 ≤ min_needed ∧ min_needed ≤ 268435456) :
    opt_next_list_cap cur_cap min_needed = orig_next_list_cap cur_cap min_needed := by
  unfold opt_next_list_cap orig_next_list_cap
  dsimp only
  repeat (first | omega | split)

end RtCoreOptimality

#print axioms RtCoreOptimality.rt_core_ring_batch_take_equiv_unique
#print axioms RtCoreOptimality.rt_core_ring_batch_take_narrow_equiv
#print axioms RtCoreOptimality.rt_core_ring_batch_take_narrow_unsound_on_wide
#print axioms RtCoreOptimality.rt_core_arena_align_up_bitwise_mod_equiv
#print axioms RtCoreOptimality.rt_core_list_shrink_dead_branch_elim
#print axioms RtCoreOptimality.rt_core_checked_alloc_no_upper_overflow
#print axioms RtCoreOptimality.rt_core_checked_alloc_full_equiv
#print axioms RtCoreOptimality.rt_core_next_list_cap_equiv
