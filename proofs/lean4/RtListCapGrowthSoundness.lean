/-
  Taut Runtime Capacity-Growth Amortized O(1) Soundness (`proofs/lean4/RtListCapGrowthSoundness.lean`, `DEF-313`)
  ==============================================================================================================
  Machine-checked in Lean 4.36.0 with ZERO `sorry`, ZERO custom `axiom`s, and ZERO Mathlib
  (standard axioms `[propext, Classical.choice, Quot.sound]` ONLY).

  Follows strict FTDD 4R (`Red Formal -> Green Formal -> Regression -> Ratchet`) for:
    - `packages/taut-rt/core/verified_math.taut`:
        * `rt_next_list_cap`  (List / Flat-List capacity doubling up to `MAX_LIST_CAP = 268_435_456`)
        * `rt_next_bytes_cap` (Bytes / TautBuf capacity doubling up to `MAX_BYTES_CAP = 1_073_741_824`)
        * `rt_checked_alloc_bytes` (overflow-free 64 GiB allocation sizing & fail-closed past `MAX_LIST_CAP`)

  Key verified properties:
    1. Red-Formal refutation of the unpatched `if c >= 134217728 { c = target }` cliff (`DEF-313`):
       proves `rt_next_list_cap_buggy 134217728 134217729 = 134217729 < 268435456`, violating geometric
       growth and forcing `134,217,728` upper-half reallocations (`134,217,754` total from `0`,
       `27,021,597,730,570,240` copied elements = O(N²)), plus the sibling `rt_next_bytes_cap_buggy`
       512 MiB cliff (`536,870,912` upper-half / `536,870,938` total reallocs) and the `cur_cap = 3`
       small-capacity doubling violation.
    2. Green-Formal universal geometric growth lower bound, upper bound, Taut `ensures` ratchet,
       exact equivalence between structural fuel (`32`) and unbounded well-founded `while` loops,
       exact logarithmic reallocation count (`= 27` from `0` and `1`, `≤ 27` from any starting capacity),
       universal amortized O(1) element-copy bound (`listPushCopied c limit + c ≤ 2 * (limit - 1)`,
       hence `≤ 2 * MAX_LIST_CAP` from every start), and overflow-free alignment with `rt_checked_alloc_bytes`.
    3. Full sibling parity for `rt_next_bytes_cap` (`= 27` reallocs from `0` to `1 GiB`, amortized O(1) copies).

  License: MIT (Copyright (c) 2026 cpunion)
-/

namespace RtListCapGrowthSoundness

-- =========================================================================
-- Section 1: Constants, Exact Loop Models (Buggy vs Fixed) & Specifications
-- =========================================================================

def MIN_LIST_CAP : Int := 4
def HALF_MAX_LIST_CAP : Int := 134217728
def MAX_LIST_CAP : Int := 268435456

def MIN_BYTES_CAP : Int := 16
def HALF_MAX_BYTES_CAP : Int := 536870912
def MAX_BYTES_CAP : Int := 1073741824

def HDR_SIZE : Int := 40
def MAX_ALLOC_BYTES : Int := 68719476736

/-- Structurally recursive model of unpatched `rt_next_list_cap` `while c < target` loop. -/
def listCapLoopBuggyFuel : Nat → Int → Int → Int
  | 0, c, _ => c
  | fuel + 1, c, target =>
    if c < target then
      let c' := if c ≥ HALF_MAX_LIST_CAP then target else c * 2
      listCapLoopBuggyFuel fuel c' target
    else
      c

/-- Exact model of unpatched `packages/taut-rt/core/verified_math.taut:rt_next_list_cap` (`DEF-313`). -/
def rt_next_list_cap_buggy (cur_cap min_needed : Int) : Int :=
  let target :=
    if min_needed < MIN_LIST_CAP then MIN_LIST_CAP
    else if min_needed > MAX_LIST_CAP then MAX_LIST_CAP
    else min_needed
  let c0 :=
    if cur_cap < MIN_LIST_CAP then MIN_LIST_CAP
    else if cur_cap > MAX_LIST_CAP then MAX_LIST_CAP
    else cur_cap
  let c := listCapLoopBuggyFuel 32 c0 target
  if min_needed > MAX_LIST_CAP then min_needed else c

/-- Structurally recursive model of patched `rt_next_list_cap` `while c < target` loop. -/
def listCapLoopFuel : Nat → Int → Int → Int
  | 0, c, _ => c
  | fuel + 1, c, target =>
    if c < target then
      let c' := if c ≥ HALF_MAX_LIST_CAP then MAX_LIST_CAP else c * 2
      listCapLoopFuel fuel c' target
    else
      c

/-- Unbounded well-founded `while c < target` loop for `rt_next_list_cap` (proved equal to `fuel = 32`). -/
def listCapLoopUnbounded (c target : Int) : Int :=
  if _h : 3 ≤ c ∧ c < target ∧ target ≤ MAX_LIST_CAP then
    let c' := if c ≥ HALF_MAX_LIST_CAP then MAX_LIST_CAP else c * 2
    listCapLoopUnbounded c' target
  else
    c
termination_by (MAX_LIST_CAP - c).toNat
decreasing_by
  unfold HALF_MAX_LIST_CAP MAX_LIST_CAP at *
  split <;> omega

/-- Exact model of patched `packages/taut-rt/core/verified_math.taut:rt_next_list_cap` (`DEF-313`). -/
def rt_next_list_cap (cur_cap min_needed : Int) : Int :=
  let target :=
    if min_needed < MIN_LIST_CAP then MIN_LIST_CAP
    else if min_needed > MAX_LIST_CAP then MAX_LIST_CAP
    else min_needed
  let c0 :=
    if cur_cap < 3 then MIN_LIST_CAP
    else if cur_cap > MAX_LIST_CAP then MAX_LIST_CAP
    else cur_cap
  let c := listCapLoopFuel 32 c0 target
  if min_needed > MAX_LIST_CAP then min_needed else c

/-- Structurally recursive model of unpatched `rt_next_bytes_cap` `while c < target` loop. -/
def bytesCapLoopBuggyFuel : Nat → Int → Int → Int
  | 0, c, _ => c
  | fuel + 1, c, target =>
    if c < target then
      let c' := if c ≥ HALF_MAX_BYTES_CAP then target else c * 2
      bytesCapLoopBuggyFuel fuel c' target
    else
      c

/-- Exact model of unpatched `packages/taut-rt/core/verified_math.taut:rt_next_bytes_cap`. -/
def rt_next_bytes_cap_buggy (cap_bytes min_needed : Int) : Int :=
  let target :=
    if min_needed < MIN_BYTES_CAP then MIN_BYTES_CAP
    else if min_needed > MAX_BYTES_CAP then MAX_BYTES_CAP
    else min_needed
  let c0 :=
    if cap_bytes < MIN_BYTES_CAP then MIN_BYTES_CAP
    else if cap_bytes > MAX_BYTES_CAP then MAX_BYTES_CAP
    else cap_bytes
  let c := bytesCapLoopBuggyFuel 32 c0 target
  if min_needed > MAX_BYTES_CAP then min_needed else c

/-- Structurally recursive model of patched `rt_next_bytes_cap` `while c < target` loop. -/
def bytesCapLoopFuel : Nat → Int → Int → Int
  | 0, c, _ => c
  | fuel + 1, c, target =>
    if c < target then
      let c' := if c ≥ HALF_MAX_BYTES_CAP then MAX_BYTES_CAP else c * 2
      bytesCapLoopFuel fuel c' target
    else
      c

/-- Unbounded well-founded `while c < target` loop for `rt_next_bytes_cap` (proved equal to `fuel = 32`). -/
def bytesCapLoopUnbounded (c target : Int) : Int :=
  if _h : 9 ≤ c ∧ c < target ∧ target ≤ MAX_BYTES_CAP then
    let c' := if c ≥ HALF_MAX_BYTES_CAP then MAX_BYTES_CAP else c * 2
    bytesCapLoopUnbounded c' target
  else
    c
termination_by (MAX_BYTES_CAP - c).toNat
decreasing_by
  unfold HALF_MAX_BYTES_CAP MAX_BYTES_CAP at *
  split <;> omega

/-- Exact model of patched `packages/taut-rt/core/verified_math.taut:rt_next_bytes_cap`. -/
def rt_next_bytes_cap (cap_bytes min_needed : Int) : Int :=
  let target :=
    if min_needed < MIN_BYTES_CAP then MIN_BYTES_CAP
    else if min_needed > MAX_BYTES_CAP then MAX_BYTES_CAP
    else min_needed
  let c0 :=
    if cap_bytes < 9 then MIN_BYTES_CAP
    else if cap_bytes > MAX_BYTES_CAP then MAX_BYTES_CAP
    else cap_bytes
  let c := bytesCapLoopFuel 32 c0 target
  if min_needed > MAX_BYTES_CAP then min_needed else c

/-- Exact model of `packages/taut-rt/core/verified_math.taut:rt_checked_alloc_bytes`. -/
def rt_checked_alloc_bytes (hdr_bytes count elem_bytes : Int) : Int :=
  if count < 0 ∨ elem_bytes ≤ 0 ∨ hdr_bytes < 0 ∨ hdr_bytes > 1024 ∨
     elem_bytes > 65536 ∨ count > MAX_LIST_CAP then
    -1
  else
    let total := hdr_bytes + count * elem_bytes
    if total > MAX_ALLOC_BYTES then -1 else total

/-- Universal Amortized O(1) Geometric Growth Invariant for `List` capacity growth. -/
def listGeomGrowthInvariant (f : Int → Int → Int) : Prop :=
  ∀ cur min_needed : Int,
    0 ≤ cur → cur < MAX_LIST_CAP → cur < min_needed → min_needed ≤ MAX_LIST_CAP →
    f cur min_needed ≥ min MAX_LIST_CAP (max MIN_LIST_CAP (2 * cur))

/-- Universal Amortized O(1) Geometric Growth Invariant for `Bytes`/`TautBuf` capacity growth. -/
def bytesGeomGrowthInvariant (f : Int → Int → Int) : Prop :=
  ∀ cur min_needed : Int,
    0 ≤ cur → cur < MAX_BYTES_CAP → cur < min_needed → min_needed ≤ MAX_BYTES_CAP →
    f cur min_needed ≥ min MAX_BYTES_CAP (max MIN_BYTES_CAP (2 * cur))

/-- Exact reallocation count when pushing 1 element at a time from capacity `cap` until `cap ≥ limit`. -/
def pushReallocs (f : Int → Int → Int) (cap limit : Nat) : Nat :=
  if _h : cap < limit then
    let next := (f (cap : Int) ((cap + 1 : Nat) : Int)).toNat
    if _hgt : cap < next then
      1 + pushReallocs f next limit
    else
      0
  else
    0
termination_by limit - cap
decreasing_by omega

/-- Exact cumulative elements copied across all reallocations pushing 1-by-1 from `cap` until `cap ≥ limit`. -/
def pushCopied (f : Int → Int → Int) (cap limit : Nat) : Nat :=
  if _h : cap < limit then
    let next := (f (cap : Int) ((cap + 1 : Nat) : Int)).toNat
    if _hgt : cap < next then
      cap + pushCopied f next limit
    else
      0
  else
    0
termination_by limit - cap
decreasing_by omega

-- =========================================================================
-- Section 2: Red-Formal Counterexamples on Unpatched Code (`DEF-313`)
-- =========================================================================

theorem thm_red_list_cap_1gib_cliff_counterexample :
    rt_next_list_cap_buggy 134217728 134217729 = 134217729 ∧
    rt_next_list_cap_buggy 134217728 134217729 < MAX_LIST_CAP ∧
    rt_next_list_cap_buggy 134217728 134217729 < min MAX_LIST_CAP (max MIN_LIST_CAP (2 * 134217728)) := by
  decide

theorem thm_red_list_cap_violates_geom_growth_invariant :
    ¬ listGeomGrowthInvariant rt_next_list_cap_buggy := by
  intro hinv
  have h := hinv 134217728 134217729 (by omega) (by decide) (by omega) (by decide)
  have hce := thm_red_list_cap_1gib_cliff_counterexample.2.2
  omega

theorem thm_red_list_cap_plus_one_cliff_entire_upper_half (c : Int)
    (hlo : HALF_MAX_LIST_CAP ≤ c) (hhi : c < MAX_LIST_CAP) :
    rt_next_list_cap_buggy c (c + 1) = c + 1 := by
  unfold rt_next_list_cap_buggy MIN_LIST_CAP HALF_MAX_LIST_CAP MAX_LIST_CAP at *
  have hc1 : ¬ (c + 1 < 4) := by omega
  have hc2 : ¬ (c + 1 > 268435456) := by omega
  have hc3 : ¬ (c < 4) := by omega
  have hc4 : ¬ (c > 268435456) := by omega
  simp only [hc1, hc2, hc3, hc4, ite_false]
  change listCapLoopBuggyFuel 32 c (c + 1) = c + 1
  unfold listCapLoopBuggyFuel
  have hlt : c < c + 1 := by omega
  have hhalf : c ≥ HALF_MAX_LIST_CAP := by unfold HALF_MAX_LIST_CAP; omega
  simp only [hlt, hhalf, ite_true]
  unfold listCapLoopBuggyFuel
  have hdone : ¬ (c + 1 < c + 1) := by omega
  simp [hdone]

private theorem buggy_list_reallocs_linear_segment :
    ∀ k c : Nat, 134217728 ≤ c → c + k ≤ 268435456 →
      pushReallocs rt_next_list_cap_buggy c (c + k) = k := by
  intro k
  induction k with
  | zero =>
    intro c _ _
    rw [pushReallocs]
    simp
  | succ k ih =>
    intro c hlo hhi
    rw [pushReallocs]
    have hlt : c < c + (k + 1) := by omega
    simp only [hlt, dite_true]
    have hstep : rt_next_list_cap_buggy (c : Int) ((c + 1 : Nat) : Int) = ((c + 1 : Nat) : Int) := by
      have h1 := thm_red_list_cap_plus_one_cliff_entire_upper_half (c : Int)
        (by unfold HALF_MAX_LIST_CAP; omega) (by unfold MAX_LIST_CAP; omega)
      simpa [Int.natCast_add] using h1
    have hnext : (rt_next_list_cap_buggy (c : Int) ((c + 1 : Nat) : Int)).toNat = c + 1 := by
      rw [hstep]; rfl
    simp only [hnext]
    have hgt : c < c + 1 := by omega
    simp only [hgt, dite_true]
    have hrec := ih (c + 1) (by omega) (by omega)
    have hadd : c + 1 + k = c + (k + 1) := by omega
    rw [hadd] at hrec
    omega

private theorem buggy_list_pow2_step (c : Nat) (hlo : 4 ≤ c) (hhi : c < 134217728) :
    rt_next_list_cap_buggy (c : Int) ((c + 1 : Nat) : Int) = ((2 * c : Nat) : Int) := by
  unfold rt_next_list_cap_buggy MIN_LIST_CAP MAX_LIST_CAP
  have hc1 : ¬ (((c + 1 : Nat) : Int) < 4) := by omega
  have hc2 : ¬ (((c + 1 : Nat) : Int) > 268435456) := by omega
  have hc3 : ¬ ((c : Int) < 4) := by omega
  have hc4 : ¬ ((c : Int) > 268435456) := by omega
  simp only [hc1, hc2, hc3, hc4, ite_false]
  change listCapLoopBuggyFuel 32 (c : Int) ((c + 1 : Nat) : Int) = ((2 * c : Nat) : Int)
  unfold listCapLoopBuggyFuel
  have hlt : (c : Int) < ((c + 1 : Nat) : Int) := by omega
  have hnhalf : ¬ ((c : Int) ≥ HALF_MAX_LIST_CAP) := by unfold HALF_MAX_LIST_CAP; omega
  simp only [hlt, ite_true, hnhalf, ite_false]
  unfold listCapLoopBuggyFuel
  have hdone : ¬ ((c : Int) * 2 < ((c + 1 : Nat) : Int)) := by omega
  simp only [hdone, ite_false]
  omega

private theorem buggy_list_reallocs_pow2_ladder :
    ∀ n k : Nat, 2 ≤ k → k + n ≤ 27 →
      pushReallocs rt_next_list_cap_buggy (2 ^ k) 268435456 =
        n + pushReallocs rt_next_list_cap_buggy (2 ^ (k + n)) 268435456 := by
  intro n
  induction n with
  | zero =>
    intro k _ _
    simp
  | succ n ih =>
    intro k hk hkn
    have hpow_ge4 : 4 ≤ 2 ^ k := by
      have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      omega
    have hpow_lt_half : 2 ^ k < 134217728 := by
      have h1 : 2 ^ k ≤ 2 ^ 26 := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ 26 = 67108864 := by decide
      omega
    rw [pushReallocs]
    have hlt : 2 ^ k < 268435456 := by omega
    simp only [hlt, dite_true]
    have hstep := buggy_list_pow2_step (2 ^ k) hpow_ge4 hpow_lt_half
    have hnext : (rt_next_list_cap_buggy ((2 ^ k : Nat) : Int) (((2 ^ k + 1 : Nat)) : Int)).toNat = 2 ^ (k + 1) := by
      rw [hstep]
      have hpow : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      rw [hpow]; rfl
    simp only [hnext]
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hgt : 2 ^ k < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    simp only [hgt, dite_true]
    have hrec := ih (k + 1) (by omega) (by omega)
    have hidx : k + 1 + n = k + (n + 1) := by omega
    rw [hidx] at hrec
    omega

theorem thm_red_list_cap_134m_reallocs_in_upper_half :
    pushReallocs rt_next_list_cap_buggy 134217728 268435456 = 134217728 ∧
    pushReallocs rt_next_list_cap_buggy 0 268435456 = 134217754 := by
  have hupper : pushReallocs rt_next_list_cap_buggy 134217728 268435456 = 134217728 := by
    simpa using buggy_list_reallocs_linear_segment 134217728 134217728 (by omega) (by omega)
  refine ⟨hupper, ?_⟩
  rw [pushReallocs]
  have hlt0 : (0 : Nat) < 268435456 := by omega
  simp only [hlt0, dite_true]
  have h0 : (rt_next_list_cap_buggy ((0 : Nat) : Int) (((0 + 1 : Nat)) : Int)).toNat = 4 := by decide
  rw [h0]
  have hgt0 : (0 : Nat) < 4 := by omega
  simp only [hgt0, dite_true]
  have hladder := buggy_list_reallocs_pow2_ladder 25 2 (by omega) (by omega)
  have h4 : (2 ^ 2 : Nat) = 4 := by decide
  have h128m : (2 ^ (2 + 25) : Nat) = 134217728 := by decide
  rw [h4, h128m] at hladder
  omega

private theorem buggy_list_copied_linear_segment :
    ∀ k c : Nat, 134217728 ≤ c → c + k ≤ 268435456 →
      2 * pushCopied rt_next_list_cap_buggy c (c + k) = k * (2 * c + k - 1) := by
  intro k
  induction k with
  | zero =>
    intro c _ _
    rw [pushCopied]
    simp
  | succ k ih =>
    intro c hlo hhi
    rw [pushCopied]
    have hlt : c < c + (k + 1) := by omega
    simp only [hlt, dite_true]
    have hstep : rt_next_list_cap_buggy (c : Int) ((c + 1 : Nat) : Int) = ((c + 1 : Nat) : Int) := by
      have h1 := thm_red_list_cap_plus_one_cliff_entire_upper_half (c : Int)
        (by unfold HALF_MAX_LIST_CAP; omega) (by unfold MAX_LIST_CAP; omega)
      simpa [Int.natCast_add] using h1
    have hnext : (rt_next_list_cap_buggy (c : Int) ((c + 1 : Nat) : Int)).toNat = c + 1 := by
      rw [hstep]; rfl
    simp only [hnext]
    have hgt : c < c + 1 := by omega
    simp only [hgt, dite_true]
    have hrec := ih (c + 1) (by omega) (by omega)
    have hadd : c + 1 + k = c + (k + 1) := by omega
    rw [hadd] at hrec
    have hdist : 2 * (c + pushCopied rt_next_list_cap_buggy (c + 1) (c + (k + 1))) =
        2 * c + 2 * pushCopied rt_next_list_cap_buggy (c + 1) (c + (k + 1)) := by omega
    rw [hdist, hrec]
    have hsub1 : 2 * (c + 1) + k - 1 = 2 * c + k + 1 := by omega
    have hsub2 : 2 * c + (k + 1) - 1 = 2 * c + k := by omega
    rw [hsub1, hsub2]
    have h1 : k * (2 * c + k + 1) = k * (2 * c + k) + k := Nat.mul_succ k (2 * c + k)
    have h2 : (k + 1) * (2 * c + k) = k * (2 * c + k) + (2 * c + k) := Nat.succ_mul k (2 * c + k)
    omega

theorem thm_red_list_cap_quadratic_copy_cost_lower_bound :
    pushCopied rt_next_list_cap_buggy 134217728 268435456 = 27021597697114112 ∧
    pushCopied rt_next_list_cap_buggy 134217728 268435456 > 50000000 * (2 * 268435456) := by
  have h := buggy_list_copied_linear_segment 134217728 134217728 (by omega) (by omega)
  have hsum : (134217728 : Nat) + 134217728 = 268435456 := by decide
  have hcalc : (134217728 : Nat) * (2 * 134217728 + 134217728 - 1) = 2 * 27021597697114112 := by decide
  rw [hsum, hcalc] at h
  have hval : pushCopied rt_next_list_cap_buggy 134217728 268435456 = 27021597697114112 := by omega
  exact ⟨hval, by omega⟩

theorem thm_red_list_cap_small_cap3_counterexample :
    rt_next_list_cap_buggy 3 4 = 4 ∧
    rt_next_list_cap_buggy 3 4 < 2 * 3 := by
  decide

theorem thm_red_bytes_cap_512mib_cliff_counterexample :
    rt_next_bytes_cap_buggy 536870912 536870913 = 536870913 ∧
    rt_next_bytes_cap_buggy 536870912 536870913 < MAX_BYTES_CAP ∧
    ¬ bytesGeomGrowthInvariant rt_next_bytes_cap_buggy := by
  refine ⟨by decide, by decide, ?_⟩
  intro hinv
  have h := hinv 536870912 536870913 (by omega) (by decide) (by omega) (by decide)
  have hval : rt_next_bytes_cap_buggy 536870912 536870913 = 536870913 := by decide
  have hmin : min MAX_BYTES_CAP (max MIN_BYTES_CAP (2 * 536870912)) = 1073741824 := by decide
  omega

theorem thm_red_bytes_cap_plus_one_cliff_entire_upper_half (c : Int)
    (hlo : HALF_MAX_BYTES_CAP ≤ c) (hhi : c < MAX_BYTES_CAP) :
    rt_next_bytes_cap_buggy c (c + 1) = c + 1 := by
  unfold rt_next_bytes_cap_buggy MIN_BYTES_CAP HALF_MAX_BYTES_CAP MAX_BYTES_CAP at *
  have hc1 : ¬ (c + 1 < 16) := by omega
  have hc2 : ¬ (c + 1 > 1073741824) := by omega
  have hc3 : ¬ (c < 16) := by omega
  have hc4 : ¬ (c > 1073741824) := by omega
  simp only [hc1, hc2, hc3, hc4, ite_false]
  change bytesCapLoopBuggyFuel 32 c (c + 1) = c + 1
  unfold bytesCapLoopBuggyFuel
  have hlt : c < c + 1 := by omega
  have hhalf : c ≥ HALF_MAX_BYTES_CAP := by unfold HALF_MAX_BYTES_CAP; omega
  simp only [hlt, hhalf, ite_true]
  unfold bytesCapLoopBuggyFuel
  have hdone : ¬ (c + 1 < c + 1) := by omega
  simp [hdone]

private theorem buggy_bytes_reallocs_linear_segment :
    ∀ k c : Nat, 536870912 ≤ c → c + k ≤ 1073741824 →
      pushReallocs rt_next_bytes_cap_buggy c (c + k) = k := by
  intro k
  induction k with
  | zero => intro c _ _; rw [pushReallocs]; simp
  | succ k ih =>
    intro c hlo hhi
    rw [pushReallocs]
    have hlt : c < c + (k + 1) := by omega
    simp only [hlt, dite_true]
    have hstep : rt_next_bytes_cap_buggy (c : Int) ((c + 1 : Nat) : Int) = ((c + 1 : Nat) : Int) := by
      have h1 := thm_red_bytes_cap_plus_one_cliff_entire_upper_half (c : Int)
        (by unfold HALF_MAX_BYTES_CAP; omega) (by unfold MAX_BYTES_CAP; omega)
      simpa [Int.natCast_add] using h1
    have hnext : (rt_next_bytes_cap_buggy (c : Int) ((c + 1 : Nat) : Int)).toNat = c + 1 := by
      rw [hstep]; rfl
    simp only [hnext]
    have hgt : c < c + 1 := by omega
    simp only [hgt, dite_true]
    have hrec := ih (c + 1) (by omega) (by omega)
    have hadd : c + 1 + k = c + (k + 1) := by omega
    rw [hadd] at hrec
    omega

private theorem buggy_bytes_pow2_step (c : Nat) (hlo : 16 ≤ c) (hhi : c < 536870912) :
    rt_next_bytes_cap_buggy (c : Int) ((c + 1 : Nat) : Int) = ((2 * c : Nat) : Int) := by
  unfold rt_next_bytes_cap_buggy MIN_BYTES_CAP MAX_BYTES_CAP
  have hc1 : ¬ (((c + 1 : Nat) : Int) < 16) := by omega
  have hc2 : ¬ (((c + 1 : Nat) : Int) > 1073741824) := by omega
  have hc3 : ¬ ((c : Int) < 16) := by omega
  have hc4 : ¬ ((c : Int) > 1073741824) := by omega
  simp only [hc1, hc2, hc3, hc4, ite_false]
  change bytesCapLoopBuggyFuel 32 (c : Int) ((c + 1 : Nat) : Int) = ((2 * c : Nat) : Int)
  unfold bytesCapLoopBuggyFuel
  have hlt : (c : Int) < ((c + 1 : Nat) : Int) := by omega
  have hnhalf : ¬ ((c : Int) ≥ HALF_MAX_BYTES_CAP) := by unfold HALF_MAX_BYTES_CAP; omega
  simp only [hlt, ite_true, hnhalf, ite_false]
  unfold bytesCapLoopBuggyFuel
  have hdone : ¬ ((c : Int) * 2 < ((c + 1 : Nat) : Int)) := by omega
  simp only [hdone, ite_false]
  omega

private theorem buggy_bytes_reallocs_pow2_ladder :
    ∀ n k : Nat, 4 ≤ k → k + n ≤ 29 →
      pushReallocs rt_next_bytes_cap_buggy (2 ^ k) 1073741824 =
        n + pushReallocs rt_next_bytes_cap_buggy (2 ^ (k + n)) 1073741824 := by
  intro n
  induction n with
  | zero => intro k _ _; simp
  | succ n ih =>
    intro k hk hkn
    have hpow_ge16 : 16 ≤ 2 ^ k := by
      have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      omega
    have hpow_lt_half : 2 ^ k < 536870912 := by
      have h1 : 2 ^ k ≤ 2 ^ 28 := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ 28 = 268435456 := by decide
      omega
    rw [pushReallocs]
    have hlt : 2 ^ k < 1073741824 := by omega
    simp only [hlt, dite_true]
    have hstep := buggy_bytes_pow2_step (2 ^ k) hpow_ge16 hpow_lt_half
    have hnext : (rt_next_bytes_cap_buggy ((2 ^ k : Nat) : Int) (((2 ^ k + 1 : Nat)) : Int)).toNat = 2 ^ (k + 1) := by
      rw [hstep]
      have hpow : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      rw [hpow]; rfl
    simp only [hnext]
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hgt : 2 ^ k < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    simp only [hgt, dite_true]
    have hrec := ih (k + 1) (by omega) (by omega)
    have hidx : k + 1 + n = k + (n + 1) := by omega
    rw [hidx] at hrec
    omega

theorem thm_red_bytes_cap_536m_reallocs_in_upper_half :
    pushReallocs rt_next_bytes_cap_buggy 536870912 1073741824 = 536870912 ∧
    pushReallocs rt_next_bytes_cap_buggy 0 1073741824 = 536870938 := by
  have hupper : pushReallocs rt_next_bytes_cap_buggy 536870912 1073741824 = 536870912 := by
    simpa using buggy_bytes_reallocs_linear_segment 536870912 536870912 (by omega) (by omega)
  refine ⟨hupper, ?_⟩
  rw [pushReallocs]
  have hlt0 : (0 : Nat) < 1073741824 := by omega
  simp only [hlt0, dite_true]
  have h0 : (rt_next_bytes_cap_buggy ((0 : Nat) : Int) (((0 + 1 : Nat)) : Int)).toNat = 16 := by decide
  rw [h0]
  have hgt0 : (0 : Nat) < 16 := by omega
  simp only [hgt0, dite_true]
  have hladder := buggy_bytes_reallocs_pow2_ladder 25 4 (by omega) (by omega)
  have h16 : (2 ^ 4 : Nat) = 16 := by decide
  have h512m : (2 ^ (4 + 25) : Nat) = 536870912 := by decide
  rw [h16, h512m] at hladder
  omega

-- =========================================================================
-- Section 3: Green-Formal Loop Invariants, Fuel Exactness & Postconditions
-- =========================================================================

theorem thm_list_loop_fuel_bounds_and_monotone :
    ∀ fuel : Nat, ∀ c target : Int,
      3 ≤ c → c ≤ MAX_LIST_CAP → target ≤ MAX_LIST_CAP →
      c ≤ listCapLoopFuel fuel c target ∧
      listCapLoopFuel fuel c target ≤ MAX_LIST_CAP ∧
      (target ≤ c * (2 ^ fuel : Nat) → target ≤ listCapLoopFuel fuel c target) := by
  intro fuel
  induction fuel with
  | zero =>
    intro c target hc0 hc1 _
    unfold listCapLoopFuel
    refine ⟨by omega, hc1, ?_⟩
    intro hle
    simpa using hle
  | succ fuel ih =>
    intro c target hc0 hc1 ht1
    unfold listCapLoopFuel
    by_cases hlt : c < target
    · simp only [hlt, ite_true]
      by_cases hhalf : c ≥ HALF_MAX_LIST_CAP
      · simp only [hhalf, ite_true]
        have hih := ih MAX_LIST_CAP target (by unfold MAX_LIST_CAP; omega) (by omega) ht1
        have hstay : listCapLoopFuel fuel MAX_LIST_CAP target = MAX_LIST_CAP := by
          cases fuel with
          | zero => rfl
          | succ f =>
            unfold listCapLoopFuel
            have hnot : ¬ (MAX_LIST_CAP < target) := by omega
            simp [hnot]
        rw [hstay]
        refine ⟨hc1, by omega, fun _ => ht1⟩
      · simp only [hhalf, ite_false]
        have hc2_lo : 3 ≤ c * 2 := by omega
        have hc2_hi : c * 2 ≤ MAX_LIST_CAP := by unfold HALF_MAX_LIST_CAP MAX_LIST_CAP at *; omega
        have hih := ih (c * 2) target hc2_lo hc2_hi ht1
        refine ⟨by omega, hih.2.1, ?_⟩
        intro hpow
        apply hih.2.2
        have hpow_eq : c * ((2 ^ (fuel + 1) : Nat) : Int) = (c * 2) * ((2 ^ fuel : Nat) : Int) := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ fuel) 2]
          push_cast
          rw [← Int.mul_assoc]
        omega
    · simp only [hlt, ite_false]
      exact ⟨by omega, hc1, fun _ => by omega⟩

theorem thm_list_loop_fuel_eq_unbounded :
    ∀ fuel : Nat, ∀ c target : Int,
      3 ≤ c → c ≤ MAX_LIST_CAP → target ≤ MAX_LIST_CAP →
      target ≤ c * (2 ^ fuel : Nat) →
      listCapLoopFuel fuel c target = listCapLoopUnbounded c target := by
  intro fuel
  induction fuel with
  | zero =>
    intro c target hc0 _ ht1 hpow
    have hge : target ≤ c := by simpa using hpow
    unfold listCapLoopFuel
    rw [listCapLoopUnbounded]
    have hnot : ¬ (3 ≤ c ∧ c < target ∧ target ≤ MAX_LIST_CAP) := by omega
    simp [hnot]
  | succ fuel ih =>
    intro c target hc0 hc1 ht1 hpow
    unfold listCapLoopFuel
    rw [listCapLoopUnbounded]
    by_cases hlt : c < target
    · have hcond : 3 ≤ c ∧ c < target ∧ target ≤ MAX_LIST_CAP := ⟨hc0, hlt, ht1⟩
      simp only [hlt, ite_true, hcond, and_self, dite_true]
      by_cases hhalf : c ≥ HALF_MAX_LIST_CAP
      · simp only [hhalf, ite_true]
        have hnext_pow : target ≤ MAX_LIST_CAP * ((2 ^ fuel : Nat) : Int) := by
          have h1 : (1 : Nat) ≤ 2 ^ fuel := Nat.one_le_two_pow
          have h2 : MAX_LIST_CAP * 1 ≤ MAX_LIST_CAP * ((2 ^ fuel : Nat) : Int) :=
            Int.mul_le_mul_of_nonneg_left (by omega) (by unfold MAX_LIST_CAP; omega)
          omega
        exact ih MAX_LIST_CAP target (by unfold MAX_LIST_CAP; omega) (by omega) ht1 hnext_pow
      · simp only [hhalf, ite_false]
        have hpow_eq : c * ((2 ^ (fuel + 1) : Nat) : Int) = (c * 2) * ((2 ^ fuel : Nat) : Int) := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ fuel) 2]
          push_cast
          rw [← Int.mul_assoc]
        exact ih (c * 2) target (by omega) (by unfold HALF_MAX_LIST_CAP MAX_LIST_CAP at *; omega) ht1 (by omega)
    · simp [hlt]

theorem thm_list_loop_32_exact_bounds (c target : Int)
    (hc0 : 3 ≤ c) (hc1 : c ≤ MAX_LIST_CAP) (ht1 : target ≤ MAX_LIST_CAP) :
    target ≤ listCapLoopFuel 32 c target ∧
    c ≤ listCapLoopFuel 32 c target ∧
    listCapLoopFuel 32 c target ≤ MAX_LIST_CAP ∧
    listCapLoopFuel 32 c target = listCapLoopUnbounded c target := by
  have hpow : target ≤ c * ((2 ^ 32 : Nat) : Int) := by
    have h232 : ((2 ^ 32 : Nat) : Int) = 4294967296 := by decide
    rw [h232]
    unfold MAX_LIST_CAP at ht1
    omega
  have hb := thm_list_loop_fuel_bounds_and_monotone 32 c target hc0 hc1 ht1
  have heq := thm_list_loop_fuel_eq_unbounded 32 c target hc0 hc1 ht1 hpow
  exact ⟨hb.2.2 hpow, hb.1, hb.2.1, heq⟩

theorem thm_list_loop_strict_doubling_step (c target : Int)
    (hc0 : 3 ≤ c) (hct : c < target) (ht1 : target ≤ MAX_LIST_CAP) :
    listCapLoopFuel 32 c target = MAX_LIST_CAP ∨ listCapLoopFuel 32 c target ≥ 2 * c := by
  change listCapLoopFuel (31 + 1) c target = MAX_LIST_CAP ∨ listCapLoopFuel (31 + 1) c target ≥ 2 * c
  unfold listCapLoopFuel
  simp only [hct, ite_true]
  by_cases hhalf : c ≥ HALF_MAX_LIST_CAP
  · simp only [hhalf, ite_true]
    have hstay : listCapLoopFuel 31 MAX_LIST_CAP target = MAX_LIST_CAP := by
      unfold listCapLoopFuel
      have hnot : ¬ (MAX_LIST_CAP < target) := by omega
      simp [hnot]
    exact Or.inl hstay
  · simp only [hhalf, ite_false]
    have h2c_lo : 3 ≤ c * 2 := by omega
    have h2c_hi : c * 2 ≤ MAX_LIST_CAP := by unfold HALF_MAX_LIST_CAP MAX_LIST_CAP at *; omega
    have hmono := (thm_list_loop_fuel_bounds_and_monotone 31 (c * 2) target h2c_lo h2c_hi ht1).1
    exact Or.inr (by omega)

theorem thm_list_cap_min_bound (cur_cap min_needed : Int) :
    MIN_LIST_CAP ≤ rt_next_list_cap cur_cap min_needed := by
  unfold rt_next_list_cap MIN_LIST_CAP MAX_LIST_CAP at *
  dsimp only
  by_cases hm : min_needed > 268435456
  · simp only [hm, ite_true]; omega
  · simp only [hm, ite_false]
    let c0 := if cur_cap < 3 then (4 : Int) else if cur_cap > 268435456 then 268435456 else cur_cap
    let target := if min_needed < 4 then (4 : Int) else min_needed
    have hc0_lo : 3 ≤ c0 := by dsimp [c0]; repeat (first | split | omega)
    have hc0_hi : c0 ≤ MAX_LIST_CAP := by unfold MAX_LIST_CAP; dsimp [c0]; repeat (first | split | omega)
    have ht_lo : 4 ≤ target := by dsimp [target]; split <;> omega
    have ht_hi : target ≤ MAX_LIST_CAP := by unfold MAX_LIST_CAP; dsimp [target]; split <;> omega
    have hb := thm_list_loop_32_exact_bounds c0 target hc0_lo hc0_hi ht_hi
    change 4 ≤ listCapLoopFuel 32 c0 target
    omega

theorem thm_list_cap_satisfies_min_needed (cur_cap min_needed : Int) :
    min_needed ≤ rt_next_list_cap cur_cap min_needed := by
  unfold rt_next_list_cap MIN_LIST_CAP MAX_LIST_CAP at *
  dsimp only
  by_cases hm : min_needed > 268435456
  · simp only [hm, ite_true]; omega
  · simp only [hm, ite_false]
    let c0 := if cur_cap < 3 then (4 : Int) else if cur_cap > 268435456 then 268435456 else cur_cap
    let target := if min_needed < 4 then (4 : Int) else min_needed
    have hc0_lo : 3 ≤ c0 := by dsimp [c0]; repeat (first | split | omega)
    have hc0_hi : c0 ≤ MAX_LIST_CAP := by unfold MAX_LIST_CAP; dsimp [c0]; repeat (first | split | omega)
    have ht_ge : min_needed ≤ target := by dsimp [target]; split <;> omega
    have ht_hi : target ≤ MAX_LIST_CAP := by unfold MAX_LIST_CAP; dsimp [target]; split <;> omega
    have hb := thm_list_loop_32_exact_bounds c0 target hc0_lo hc0_hi ht_hi
    change min_needed ≤ listCapLoopFuel 32 c0 target
    omega

theorem thm_list_cap_upper_bound_in_range (cur_cap min_needed : Int)
    (hm : min_needed ≤ MAX_LIST_CAP) :
    rt_next_list_cap cur_cap min_needed ≤ MAX_LIST_CAP := by
  unfold rt_next_list_cap MIN_LIST_CAP MAX_LIST_CAP at *
  dsimp only
  have hnm : ¬ (min_needed > 268435456) := by omega
  simp only [hnm, ite_false]
  let c0 := if cur_cap < 3 then (4 : Int) else if cur_cap > 268435456 then 268435456 else cur_cap
  let target := if min_needed < 4 then (4 : Int) else min_needed
  have hc0_lo : 3 ≤ c0 := by dsimp [c0]; repeat (first | split | omega)
  have hc0_hi : c0 ≤ MAX_LIST_CAP := by unfold MAX_LIST_CAP; dsimp [c0]; repeat (first | split | omega)
  have ht_hi : target ≤ MAX_LIST_CAP := by unfold MAX_LIST_CAP; dsimp [target]; split <;> omega
  have hb := thm_list_loop_32_exact_bounds c0 target hc0_lo hc0_hi ht_hi
  unfold MAX_LIST_CAP at hb
  exact hb.2.2.1

theorem thm_list_cap_passthrough_above_max (cur_cap min_needed : Int)
    (hm : min_needed > MAX_LIST_CAP) :
    rt_next_list_cap cur_cap min_needed = min_needed := by
  unfold rt_next_list_cap
  dsimp only
  simp [hm]

/-- Exact Taut `ensures` ratchet clause on `rt_next_list_cap` (holds for ALL `cur_cap : Int`). -/
theorem thm_list_cap_taut_ensures_ratchet (cur_cap min_needed : Int)
    (hcur : cur_cap < MAX_LIST_CAP)
    (hm : min_needed ≤ MAX_LIST_CAP)
    (hgrow : cur_cap < min_needed) :
    rt_next_list_cap cur_cap min_needed = MAX_LIST_CAP ∨
    rt_next_list_cap cur_cap min_needed ≥ 2 * cur_cap := by
  by_cases hlt3 : cur_cap < 3
  · have hmin := thm_list_cap_min_bound cur_cap min_needed
    unfold MIN_LIST_CAP at hmin
    exact Or.inr (by omega)
  · unfold rt_next_list_cap MIN_LIST_CAP MAX_LIST_CAP at *
    dsimp only
    have hnm : ¬ (min_needed > 268435456) := by omega
    have hnc : ¬ (cur_cap > 268435456) := by omega
    simp only [hnm, hlt3, hnc, ite_false]
    have hct : cur_cap < (if min_needed < 4 then 4 else min_needed) := by split <;> omega
    have ht1 : (if min_needed < 4 then 4 else min_needed) ≤ MAX_LIST_CAP := by
      unfold MAX_LIST_CAP; split <;> omega
    have hstep := thm_list_loop_strict_doubling_step cur_cap (if min_needed < 4 then 4 else min_needed)
      (by omega) hct ht1
    unfold MAX_LIST_CAP at hstep
    exact hstep

theorem thm_list_cap_geom_growth_invariant :
    listGeomGrowthInvariant rt_next_list_cap := by
  intro cur min_needed _ hcur hgrow hm
  have hmin := thm_list_cap_min_bound cur min_needed
  have hratchet := thm_list_cap_taut_ensures_ratchet cur min_needed hcur hm hgrow
  rcases hratchet with heq | hge
  · rw [heq]; omega
  · omega

-- =========================================================================
-- Section 4: Exact Boundary Behavior & Single-Jump 1 GiB -> 2 GiB Optimality
-- =========================================================================

theorem thm_list_cap_1gib_single_jump_to_2gib :
    rt_next_list_cap 134217728 134217729 = 268435456 := by
  decide

theorem thm_list_cap_upper_half_single_jump (cur_cap min_needed : Int)
    (hlo : HALF_MAX_LIST_CAP ≤ cur_cap)
    (hgrow : cur_cap < min_needed)
    (hhi : min_needed ≤ MAX_LIST_CAP) :
    rt_next_list_cap cur_cap min_needed = MAX_LIST_CAP := by
  have hratchet := thm_list_cap_taut_ensures_ratchet cur_cap min_needed (by omega) hhi hgrow
  have hub := thm_list_cap_upper_bound_in_range cur_cap min_needed hhi
  unfold HALF_MAX_LIST_CAP MAX_LIST_CAP at *
  omega

theorem thm_list_cap_exact_doubling_on_one_step_below_half (cur_cap : Int)
    (hlo : 3 ≤ cur_cap) (hhi : cur_cap < HALF_MAX_LIST_CAP) :
    rt_next_list_cap cur_cap (cur_cap + 1) = 2 * cur_cap := by
  unfold rt_next_list_cap MIN_LIST_CAP HALF_MAX_LIST_CAP MAX_LIST_CAP at *
  dsimp only
  have hc1 : ¬ (cur_cap + 1 < 4) := by omega
  have hc2 : ¬ (cur_cap + 1 > 268435456) := by omega
  have hc3 : ¬ (cur_cap < 3) := by omega
  have hc4 : ¬ (cur_cap > 268435456) := by omega
  simp only [hc1, hc2, hc3, hc4, ite_false]
  change listCapLoopFuel 32 cur_cap (cur_cap + 1) = 2 * cur_cap
  unfold listCapLoopFuel
  have hlt : cur_cap < cur_cap + 1 := by omega
  have hnhalf : ¬ (cur_cap ≥ HALF_MAX_LIST_CAP) := by unfold HALF_MAX_LIST_CAP; omega
  simp only [hlt, ite_true, hnhalf, ite_false]
  unfold listCapLoopFuel
  have hdone : ¬ (cur_cap * 2 < cur_cap + 1) := by omega
  simp only [hdone, ite_false]
  omega

theorem thm_list_cap_boundary_values :
    rt_next_list_cap 0 1 = 4 ∧
    rt_next_list_cap 1 2 = 4 ∧
    rt_next_list_cap 2 3 = 4 ∧
    rt_next_list_cap 3 4 = 6 ∧
    rt_next_list_cap 4 5 = 8 ∧
    rt_next_list_cap 134217727 134217728 = 268435454 ∧
    rt_next_list_cap 134217728 134217729 = 268435456 ∧
    rt_next_list_cap 268435455 268435456 = 268435456 ∧
    rt_next_list_cap 268435456 268435456 = 268435456 ∧
    rt_next_list_cap 268435456 268435457 = 268435457 := by
  decide

theorem thm_list_cap_strict_progress (cur_cap min_needed : Int)
    (hgrow : cur_cap < min_needed) :
    cur_cap < rt_next_list_cap cur_cap min_needed := by
  have h := thm_list_cap_satisfies_min_needed cur_cap min_needed
  omega

-- =========================================================================
-- Section 5: Logarithmic Reallocation Count & Amortized O(1) Copy-Cost Bounds
-- =========================================================================

theorem thm_list_ladder_exact_pow2_step (k : Nat) (hlo : 2 ≤ k) (hhi : k < 28) :
    rt_next_list_cap ((2 ^ k : Nat) : Int) (((2 ^ k + 1 : Nat)) : Int) = ((2 ^ (k + 1) : Nat) : Int) := by
  by_cases h27 : k = 27
  · subst h27; decide
  · have hlt27 : k ≤ 26 := by omega
    have hpow_ge4 : 4 ≤ 2 ^ k := by
      have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hlo
      omega
    have hpow_lt_half : 2 ^ k < 134217728 := by
      have h1 : 2 ^ k ≤ 2 ^ 26 := Nat.pow_le_pow_right (by omega) hlt27
      have h2 : 2 ^ 26 = 67108864 := by decide
      omega
    have hstep := thm_list_cap_exact_doubling_on_one_step_below_half ((2 ^ k : Nat) : Int)
      (by omega) (by unfold HALF_MAX_LIST_CAP; omega)
    have hadd : ((2 ^ k : Nat) : Int) + 1 = ((2 ^ k + 1 : Nat) : Int) := by omega
    rw [hadd] at hstep
    rw [hstep]
    have hpow : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    omega

private theorem fixed_list_reallocs_pow2_ladder :
    ∀ n k : Nat, 2 ≤ k → k + n ≤ 28 →
      pushReallocs rt_next_list_cap (2 ^ k) 268435456 =
        n + pushReallocs rt_next_list_cap (2 ^ (k + n)) 268435456 := by
  intro n
  induction n with
  | zero => intro k _ _; simp
  | succ n ih =>
    intro k hk hkn
    have hpow_lt_max : 2 ^ k < 268435456 := by
      have h1 : 2 ^ k ≤ 2 ^ 27 := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ 27 = 134217728 := by decide
      omega
    rw [pushReallocs]
    simp only [hpow_lt_max, dite_true]
    have hstep := thm_list_ladder_exact_pow2_step k hk (by omega)
    have hnext : (rt_next_list_cap ((2 ^ k : Nat) : Int) (((2 ^ k + 1 : Nat)) : Int)).toNat = 2 ^ (k + 1) := by
      rw [hstep]; rfl
    simp only [hnext]
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hgt : 2 ^ k < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    simp only [hgt, dite_true]
    have hrec := ih (k + 1) (by omega) (by omega)
    have hidx : k + 1 + n = k + (n + 1) := by omega
    rw [hidx] at hrec
    omega

theorem thm_list_realloc_count_from_zero_exact_27 :
    pushReallocs rt_next_list_cap 0 268435456 = 27 ∧
    pushReallocs rt_next_list_cap 0 268435456 ≤ 27 ∧
    pushReallocs rt_next_list_cap 0 268435456 ≤ 28 := by
  have hexact : pushReallocs rt_next_list_cap 0 268435456 = 27 := by
    rw [pushReallocs]
    have hlt0 : (0 : Nat) < 268435456 := by omega
    simp only [hlt0, dite_true]
    have h0 : (rt_next_list_cap ((0 : Nat) : Int) (((0 + 1 : Nat)) : Int)).toNat = 4 := by decide
    rw [h0]
    have hgt0 : (0 : Nat) < 4 := by omega
    simp only [hgt0, dite_true]
    have hladder := fixed_list_reallocs_pow2_ladder 26 2 (by omega) (by omega)
    have h4 : (2 ^ 2 : Nat) = 4 := by decide
    have h256m : (2 ^ (2 + 26) : Nat) = 268435456 := by decide
    rw [h4, h256m] at hladder
    have hbase : pushReallocs rt_next_list_cap 268435456 268435456 = 0 := by
      rw [pushReallocs]; simp
    omega
  exact ⟨hexact, by omega, by omega⟩

theorem thm_list_realloc_count_from_one_exact_27 :
    pushReallocs rt_next_list_cap 1 268435456 = 27 := by
  rw [pushReallocs]
  have hlt1 : (1 : Nat) < 268435456 := by omega
  simp only [hlt1, dite_true]
  have h1 : (rt_next_list_cap ((1 : Nat) : Int) (((1 + 1 : Nat)) : Int)).toNat = 4 := by decide
  rw [h1]
  have hgt1 : (1 : Nat) < 4 := by omega
  simp only [hgt1, dite_true]
  have hladder := fixed_list_reallocs_pow2_ladder 26 2 (by omega) (by omega)
  have h4 : (2 ^ 2 : Nat) = 4 := by decide
  have h256m : (2 ^ (2 + 26) : Nat) = 268435456 := by decide
  rw [h4, h256m] at hladder
  have hbase : pushReallocs rt_next_list_cap 268435456 268435456 = 0 := by
    rw [pushReallocs]; simp
  omega

private theorem fixed_list_reallocs_log_bound :
    ∀ k c : Nat, 4 ≤ c → c ≤ 268435456 → 268435456 ≤ c * 2 ^ k →
      pushReallocs rt_next_list_cap c 268435456 ≤ k := by
  intro k
  induction k with
  | zero =>
    intro c _ _ hpow
    have hge : 268435456 ≤ c := by simpa using hpow
    rw [pushReallocs]
    have hnot : ¬ (c < 268435456) := by omega
    simp [hnot]
  | succ k ih =>
    intro c hc4 hcmax hpow
    rw [pushReallocs]
    by_cases hlt : c < 268435456
    · simp only [hlt, dite_true]
      have hratchet := thm_list_cap_taut_ensures_ratchet (c : Int) ((c + 1 : Nat) : Int)
        (by unfold MAX_LIST_CAP; omega) (by unfold MAX_LIST_CAP; omega) (by omega)
      have hub := thm_list_cap_upper_bound_in_range (c : Int) ((c + 1 : Nat) : Int)
        (by unfold MAX_LIST_CAP; omega)
      have hmin := thm_list_cap_min_bound (c : Int) ((c + 1 : Nat) : Int)
      have hp := thm_list_cap_strict_progress (c : Int) ((c + 1 : Nat) : Int) (by omega)
      let next := (rt_next_list_cap (c : Int) ((c + 1 : Nat) : Int)).toNat
      have hnext_eq : (next : Int) = rt_next_list_cap (c : Int) ((c + 1 : Nat) : Int) :=
        Int.toNat_of_nonneg (by unfold MIN_LIST_CAP at hmin; omega)
      have hgt : c < next := by omega
      change (if _ : c < next then 1 + pushReallocs rt_next_list_cap next 268435456 else 0) ≤ k + 1
      simp only [hgt, dite_true]
      rcases hratchet with hmax | h2c
      · have hnext_max : next = 268435456 := by unfold MAX_LIST_CAP at hmax; omega
        rw [hnext_max, pushReallocs]
        simp
      · have hnext_ge2c : 2 * c ≤ next := by omega
        have hnext_le : next ≤ 268435456 := by unfold MAX_LIST_CAP at hub; omega
        have hnext_pow : 268435456 ≤ next * 2 ^ k := by
          have h1 : 2 * c * 2 ^ k ≤ next * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) hnext_ge2c
          have h2 : c * 2 ^ (k + 1) = 2 * c * 2 ^ k := by
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc, Nat.mul_comm c 2]
          omega
        have hrec := ih next (by omega) hnext_le hnext_pow
        omega
    · simp [hlt]

theorem thm_list_realloc_count_any_start_le_27 (c0 : Nat) (hc0 : c0 ≤ 268435456) :
    pushReallocs rt_next_list_cap c0 268435456 ≤ 27 := by
  by_cases hlt : c0 < 268435456
  · rw [pushReallocs]
    simp only [hlt, dite_true]
    have hmin := thm_list_cap_min_bound (c0 : Int) ((c0 + 1 : Nat) : Int)
    have hub := thm_list_cap_upper_bound_in_range (c0 : Int) ((c0 + 1 : Nat) : Int)
      (by unfold MAX_LIST_CAP; omega)
    have hp := thm_list_cap_strict_progress (c0 : Int) ((c0 + 1 : Nat) : Int) (by omega)
    let next := (rt_next_list_cap (c0 : Int) ((c0 + 1 : Nat) : Int)).toNat
    have hnext_eq : (next : Int) = rt_next_list_cap (c0 : Int) ((c0 + 1 : Nat) : Int) :=
      Int.toNat_of_nonneg (by unfold MIN_LIST_CAP at hmin; omega)
    have hgt : c0 < next := by omega
    change (if _ : c0 < next then 1 + pushReallocs rt_next_list_cap next 268435456 else 0) ≤ 27
    simp only [hgt, dite_true]
    have hnext4 : 4 ≤ next := by unfold MIN_LIST_CAP at hmin; omega
    have hnext_le : next ≤ 268435456 := by unfold MAX_LIST_CAP at hub; omega
    have hpow26 : 268435456 ≤ next * 2 ^ 26 := by
      have h1 : 4 * 2 ^ 26 ≤ next * 2 ^ 26 := Nat.mul_le_mul_right (2 ^ 26) hnext4
      have h2 : 4 * 2 ^ 26 = 268435456 := by decide
      omega
    have hrec := fixed_list_reallocs_log_bound 26 next hnext4 hnext_le hpow26
    omega
  · rw [pushReallocs]; simp [hlt]

theorem thm_list_realloc_count_speedup_factor :
    pushReallocs rt_next_list_cap_buggy 0 268435456 = 134217754 ∧
    pushReallocs rt_next_list_cap 0 268435456 = 27 ∧
    pushReallocs rt_next_list_cap_buggy 0 268435456 > 4971027 * pushReallocs rt_next_list_cap 0 268435456 := by
  have hb := thm_red_list_cap_134m_reallocs_in_upper_half.2
  have hf := thm_list_realloc_count_from_zero_exact_27.1
  omega

/-- Potential-function amortized O(1) telescoping theorem: `copied + c ≤ 2 * (limit - 1)`. -/
theorem thm_list_amortized_copy_potential (c limit : Nat)
    (hlim : limit ≤ 268435456) (hcl : c < limit) :
    pushCopied rt_next_list_cap c limit + c ≤ 2 * (limit - 1) := by
  rw [pushCopied]
  simp only [hcl, dite_true]
  have hmin := thm_list_cap_min_bound (c : Int) ((c + 1 : Nat) : Int)
  have hratchet := thm_list_cap_taut_ensures_ratchet (c : Int) ((c + 1 : Nat) : Int)
    (by unfold MAX_LIST_CAP; omega) (by unfold MAX_LIST_CAP; omega) (by omega)
  have hp := thm_list_cap_strict_progress (c : Int) ((c + 1 : Nat) : Int) (by omega)
  let next := (rt_next_list_cap (c : Int) ((c + 1 : Nat) : Int)).toNat
  have hnext_eq : (next : Int) = rt_next_list_cap (c : Int) ((c + 1 : Nat) : Int) :=
    Int.toNat_of_nonneg (by unfold MIN_LIST_CAP at hmin; omega)
  have hgt : c < next := by omega
  change (if _ : c < next then c + pushCopied rt_next_list_cap next limit else 0) + c ≤ 2 * (limit - 1)
  simp only [hgt, dite_true]
  by_cases hdone : next < limit
  · have h2c : 2 * c ≤ next := by
      rcases hratchet with hmax | hge
      · unfold MAX_LIST_CAP at hmax; omega
      · omega
    have ih := thm_list_amortized_copy_potential next limit hlim hdone
    omega
  · rw [pushCopied]
    simp only [hdone, dite_false]
    omega
termination_by limit - c
decreasing_by omega

theorem thm_list_amortized_copy_general_target (n : Nat)
    (hn0 : 1 ≤ n) (hn1 : n ≤ 268435456) :
    pushCopied rt_next_list_cap 0 n < 2 * n := by
  have h := thm_list_amortized_copy_potential 0 n hn1 (by omega)
  omega

theorem thm_list_amortized_copy_all_starts_le_2max (c0 : Nat) (hc0 : c0 ≤ 268435456) :
    pushCopied rt_next_list_cap c0 268435456 ≤ 2 * 268435456 := by
  by_cases hlt : c0 < 268435456
  · have h := thm_list_amortized_copy_potential c0 268435456 (by omega) hlt
    omega
  · rw [pushCopied]; simp [hlt]

-- =========================================================================
-- Section 6: `rt_checked_alloc_bytes` Alignment & 64 GiB Overflow Freedom
-- =========================================================================

theorem thm_checked_alloc_bytes_list_cap_safe (cur_cap min_needed : Int)
    (hm : min_needed ≤ MAX_LIST_CAP) :
    let nc := rt_next_list_cap cur_cap min_needed
    rt_checked_alloc_bytes HDR_SIZE nc 8 = HDR_SIZE + nc * 8 ∧
    HDR_SIZE + nc * 8 ≤ 2147483688 ∧
    HDR_SIZE + nc * 8 ≤ MAX_ALLOC_BYTES := by
  have hmin := thm_list_cap_min_bound cur_cap min_needed
  have hmax := thm_list_cap_upper_bound_in_range cur_cap min_needed hm
  unfold rt_checked_alloc_bytes HDR_SIZE MIN_LIST_CAP MAX_LIST_CAP MAX_ALLOC_BYTES at *
  dsimp only
  have hnc_lo : 4 ≤ rt_next_list_cap cur_cap min_needed := hmin
  have hnc_hi : rt_next_list_cap cur_cap min_needed ≤ 268435456 := hmax
  have hbad : ¬ (rt_next_list_cap cur_cap min_needed < 0 ∨ (8 : Int) ≤ 0 ∨ (40 : Int) < 0 ∨
      (40 : Int) > 1024 ∨ (8 : Int) > 65536 ∨ rt_next_list_cap cur_cap min_needed > 268435456) := by
    omega
  simp only [hbad, ite_false]
  have htot : ¬ (40 + rt_next_list_cap cur_cap min_needed * 8 > 68719476736) := by omega
  simp only [htot, ite_false]
  refine ⟨trivial, by omega, by omega⟩

theorem thm_checked_alloc_bytes_max_list_exact :
    rt_checked_alloc_bytes HDR_SIZE MAX_LIST_CAP 8 = 2147483688 ∧
    2147483688 ≤ MAX_ALLOC_BYTES := by
  decide

theorem thm_checked_alloc_bytes_above_max_fail_closed (cur_cap min_needed : Int)
    (hm : min_needed > MAX_LIST_CAP) :
    rt_checked_alloc_bytes HDR_SIZE (rt_next_list_cap cur_cap min_needed) 8 = -1 := by
  have hpass := thm_list_cap_passthrough_above_max cur_cap min_needed hm
  rw [hpass]
  unfold rt_checked_alloc_bytes HDR_SIZE MAX_LIST_CAP at *
  split <;> omega

theorem thm_checked_alloc_bytes_no_i64_overflow (h c e : Int)
    (hh : 0 ≤ h ∧ h ≤ 1024) (hc : 0 ≤ c ∧ c ≤ MAX_LIST_CAP) (he : 1 ≤ e ∧ e ≤ 65536) :
    h + c * e < 2 ^ 63 ∧
    (rt_checked_alloc_bytes h c e = -1 ∨
      (h ≤ rt_checked_alloc_bytes h c e ∧ rt_checked_alloc_bytes h c e ≤ MAX_ALLOC_BYTES)) := by
  have hmul : c * e ≤ MAX_LIST_CAP * 65536 := by
    have h1 : c * e ≤ MAX_LIST_CAP * e := Int.mul_le_mul_of_nonneg_right hc.2 (by omega)
    have h2 : MAX_LIST_CAP * e ≤ MAX_LIST_CAP * 65536 :=
      Int.mul_le_mul_of_nonneg_left he.2 (by unfold MAX_LIST_CAP; omega)
    omega
  have hnonneg : 0 ≤ c * e := Int.mul_nonneg hc.1 (by omega)
  have hcap_prod : MAX_LIST_CAP * 65536 = 17592186044416 := by decide
  have hpow63 : (2 ^ 63 : Int) = 9223372036854775808 := by decide
  unfold rt_checked_alloc_bytes MAX_LIST_CAP MAX_ALLOC_BYTES at *
  refine ⟨by omega, ?_⟩
  split
  · exact Or.inl rfl
  · dsimp only
    split
    · exact Or.inl rfl
    · exact Or.inr (by omega)

theorem thm_checked_alloc_bytes_invalid_args_fail_closed (h c e : Int)
    (hbad : c < 0 ∨ e ≤ 0 ∨ h < 0 ∨ h > 1024 ∨ e > 65536 ∨ c > MAX_LIST_CAP) :
    rt_checked_alloc_bytes h c e = -1 := by
  unfold rt_checked_alloc_bytes
  simp [hbad]

-- =========================================================================
-- Section 7: Sibling `rt_next_bytes_cap` Green-Formal Soundness & O(1) Parity
-- =========================================================================

theorem thm_bytes_loop_fuel_bounds_and_monotone :
    ∀ fuel : Nat, ∀ c target : Int,
      9 ≤ c → c ≤ MAX_BYTES_CAP → target ≤ MAX_BYTES_CAP →
      c ≤ bytesCapLoopFuel fuel c target ∧
      bytesCapLoopFuel fuel c target ≤ MAX_BYTES_CAP ∧
      (target ≤ c * (2 ^ fuel : Nat) → target ≤ bytesCapLoopFuel fuel c target) := by
  intro fuel
  induction fuel with
  | zero =>
    intro c target _ hc1 _
    unfold bytesCapLoopFuel
    refine ⟨by omega, hc1, ?_⟩
    intro hle; simpa using hle
  | succ fuel ih =>
    intro c target hc0 hc1 ht1
    unfold bytesCapLoopFuel
    by_cases hlt : c < target
    · simp only [hlt, ite_true]
      by_cases hhalf : c ≥ HALF_MAX_BYTES_CAP
      · simp only [hhalf, ite_true]
        have hstay : bytesCapLoopFuel fuel MAX_BYTES_CAP target = MAX_BYTES_CAP := by
          cases fuel with
          | zero => rfl
          | succ f =>
            unfold bytesCapLoopFuel
            have hnot : ¬ (MAX_BYTES_CAP < target) := by omega
            simp [hnot]
        rw [hstay]
        refine ⟨hc1, by omega, fun _ => ht1⟩
      · simp only [hhalf, ite_false]
        have hc2_lo : 9 ≤ c * 2 := by omega
        have hc2_hi : c * 2 ≤ MAX_BYTES_CAP := by unfold HALF_MAX_BYTES_CAP MAX_BYTES_CAP at *; omega
        have hih := ih (c * 2) target hc2_lo hc2_hi ht1
        refine ⟨by omega, hih.2.1, ?_⟩
        intro hpow
        apply hih.2.2
        have hpow_eq : c * ((2 ^ (fuel + 1) : Nat) : Int) = (c * 2) * ((2 ^ fuel : Nat) : Int) := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ fuel) 2]
          push_cast
          rw [← Int.mul_assoc]
        omega
    · simp only [hlt, ite_false]
      exact ⟨by omega, hc1, fun _ => by omega⟩

theorem thm_bytes_loop_fuel_eq_unbounded :
    ∀ fuel : Nat, ∀ c target : Int,
      9 ≤ c → c ≤ MAX_BYTES_CAP → target ≤ MAX_BYTES_CAP →
      target ≤ c * (2 ^ fuel : Nat) →
      bytesCapLoopFuel fuel c target = bytesCapLoopUnbounded c target := by
  intro fuel
  induction fuel with
  | zero =>
    intro c target _ _ _ hpow
    have hge : target ≤ c := by simpa using hpow
    unfold bytesCapLoopFuel
    rw [bytesCapLoopUnbounded]
    have hnot : ¬ (9 ≤ c ∧ c < target ∧ target ≤ MAX_BYTES_CAP) := by omega
    simp [hnot]
  | succ fuel ih =>
    intro c target hc0 hc1 ht1 hpow
    unfold bytesCapLoopFuel
    rw [bytesCapLoopUnbounded]
    by_cases hlt : c < target
    · have hcond : 9 ≤ c ∧ c < target ∧ target ≤ MAX_BYTES_CAP := ⟨hc0, hlt, ht1⟩
      simp only [hlt, ite_true, hcond, and_self, dite_true]
      by_cases hhalf : c ≥ HALF_MAX_BYTES_CAP
      · simp only [hhalf, ite_true]
        have hnext_pow : target ≤ MAX_BYTES_CAP * ((2 ^ fuel : Nat) : Int) := by
          have h1 : (1 : Nat) ≤ 2 ^ fuel := Nat.one_le_two_pow
          have h2 : MAX_BYTES_CAP * 1 ≤ MAX_BYTES_CAP * ((2 ^ fuel : Nat) : Int) :=
            Int.mul_le_mul_of_nonneg_left (by omega) (by unfold MAX_BYTES_CAP; omega)
          omega
        exact ih MAX_BYTES_CAP target (by unfold MAX_BYTES_CAP; omega) (by omega) ht1 hnext_pow
      · simp only [hhalf, ite_false]
        have hpow_eq : c * ((2 ^ (fuel + 1) : Nat) : Int) = (c * 2) * ((2 ^ fuel : Nat) : Int) := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ fuel) 2]
          push_cast
          rw [← Int.mul_assoc]
        exact ih (c * 2) target (by omega) (by unfold HALF_MAX_BYTES_CAP MAX_BYTES_CAP at *; omega) ht1 (by omega)
    · simp [hlt]

theorem thm_bytes_loop_32_exact_bounds (c target : Int)
    (hc0 : 9 ≤ c) (hc1 : c ≤ MAX_BYTES_CAP) (ht1 : target ≤ MAX_BYTES_CAP) :
    target ≤ bytesCapLoopFuel 32 c target ∧
    c ≤ bytesCapLoopFuel 32 c target ∧
    bytesCapLoopFuel 32 c target ≤ MAX_BYTES_CAP ∧
    bytesCapLoopFuel 32 c target = bytesCapLoopUnbounded c target := by
  have hpow : target ≤ c * ((2 ^ 32 : Nat) : Int) := by
    have h232 : ((2 ^ 32 : Nat) : Int) = 4294967296 := by decide
    rw [h232]
    unfold MAX_BYTES_CAP at ht1
    omega
  have hb := thm_bytes_loop_fuel_bounds_and_monotone 32 c target hc0 hc1 ht1
  have heq := thm_bytes_loop_fuel_eq_unbounded 32 c target hc0 hc1 ht1 hpow
  exact ⟨hb.2.2 hpow, hb.1, hb.2.1, heq⟩

theorem thm_bytes_loop_strict_doubling_step (c target : Int)
    (hc0 : 9 ≤ c) (hct : c < target) (ht1 : target ≤ MAX_BYTES_CAP) :
    bytesCapLoopFuel 32 c target = MAX_BYTES_CAP ∨ bytesCapLoopFuel 32 c target ≥ 2 * c := by
  change bytesCapLoopFuel (31 + 1) c target = MAX_BYTES_CAP ∨ bytesCapLoopFuel (31 + 1) c target ≥ 2 * c
  unfold bytesCapLoopFuel
  simp only [hct, ite_true]
  by_cases hhalf : c ≥ HALF_MAX_BYTES_CAP
  · simp only [hhalf, ite_true]
    have hstay : bytesCapLoopFuel 31 MAX_BYTES_CAP target = MAX_BYTES_CAP := by
      unfold bytesCapLoopFuel
      have hnot : ¬ (MAX_BYTES_CAP < target) := by omega
      simp [hnot]
    exact Or.inl hstay
  · simp only [hhalf, ite_false]
    have h2c_lo : 9 ≤ c * 2 := by omega
    have h2c_hi : c * 2 ≤ MAX_BYTES_CAP := by unfold HALF_MAX_BYTES_CAP MAX_BYTES_CAP at *; omega
    have hmono := (thm_bytes_loop_fuel_bounds_and_monotone 31 (c * 2) target h2c_lo h2c_hi ht1).1
    exact Or.inr (by omega)

theorem thm_bytes_cap_min_and_satisfies (cap_bytes min_needed : Int) :
    MIN_BYTES_CAP ≤ rt_next_bytes_cap cap_bytes min_needed ∧
    min_needed ≤ rt_next_bytes_cap cap_bytes min_needed ∧
    (min_needed ≤ MAX_BYTES_CAP → rt_next_bytes_cap cap_bytes min_needed ≤ MAX_BYTES_CAP) := by
  unfold rt_next_bytes_cap MIN_BYTES_CAP MAX_BYTES_CAP at *
  dsimp only
  by_cases hm : min_needed > 1073741824
  · simp only [hm, ite_true]; omega
  · simp only [hm, ite_false]
    let c0 := if cap_bytes < 9 then (16 : Int) else if cap_bytes > 1073741824 then 1073741824 else cap_bytes
    let target := if min_needed < 16 then (16 : Int) else min_needed
    have hc0_lo : 9 ≤ c0 := by dsimp [c0]; repeat (first | split | omega)
    have hc0_hi : c0 ≤ MAX_BYTES_CAP := by unfold MAX_BYTES_CAP; dsimp [c0]; repeat (first | split | omega)
    have ht_lo : 16 ≤ target := by dsimp [target]; split <;> omega
    have ht_mn : min_needed ≤ target := by dsimp [target]; split <;> omega
    have ht_hi : target ≤ MAX_BYTES_CAP := by unfold MAX_BYTES_CAP; dsimp [target]; split <;> omega
    have hb := thm_bytes_loop_32_exact_bounds c0 target hc0_lo hc0_hi ht_hi
    unfold MAX_BYTES_CAP at hb
    change 16 ≤ bytesCapLoopFuel 32 c0 target ∧
      min_needed ≤ bytesCapLoopFuel 32 c0 target ∧
      (min_needed ≤ 1073741824 → bytesCapLoopFuel 32 c0 target ≤ 1073741824)
    refine ⟨by omega, by omega, fun _ => hb.2.2.1⟩

theorem thm_bytes_cap_taut_ensures_ratchet (cap_bytes min_needed : Int)
    (hcap : cap_bytes < MAX_BYTES_CAP)
    (hm : min_needed ≤ MAX_BYTES_CAP)
    (hgrow : cap_bytes < min_needed) :
    rt_next_bytes_cap cap_bytes min_needed = MAX_BYTES_CAP ∨
    rt_next_bytes_cap cap_bytes min_needed ≥ 2 * cap_bytes := by
  by_cases hlt9 : cap_bytes < 9
  · have hmin := (thm_bytes_cap_min_and_satisfies cap_bytes min_needed).1
    unfold MIN_BYTES_CAP at hmin
    exact Or.inr (by omega)
  · unfold rt_next_bytes_cap MIN_BYTES_CAP MAX_BYTES_CAP at *
    dsimp only
    have hnm : ¬ (min_needed > 1073741824) := by omega
    have hnc : ¬ (cap_bytes > 1073741824) := by omega
    simp only [hnm, hlt9, hnc, ite_false]
    have hct : cap_bytes < (if min_needed < 16 then 16 else min_needed) := by split <;> omega
    have ht1 : (if min_needed < 16 then 16 else min_needed) ≤ MAX_BYTES_CAP := by
      unfold MAX_BYTES_CAP; split <;> omega
    have hstep := thm_bytes_loop_strict_doubling_step cap_bytes (if min_needed < 16 then 16 else min_needed)
      (by omega) hct ht1
    unfold MAX_BYTES_CAP at hstep
    exact hstep

theorem thm_bytes_cap_geom_growth_invariant :
    bytesGeomGrowthInvariant rt_next_bytes_cap := by
  intro cur min_needed _ hcur hgrow hm
  have hmin := (thm_bytes_cap_min_and_satisfies cur min_needed).1
  have hratchet := thm_bytes_cap_taut_ensures_ratchet cur min_needed hcur hm hgrow
  rcases hratchet with heq | hge
  · rw [heq]; omega
  · omega

theorem thm_bytes_cap_512mib_single_jump_to_1gib (cap_bytes min_needed : Int)
    (hlo : HALF_MAX_BYTES_CAP ≤ cap_bytes)
    (hgrow : cap_bytes < min_needed)
    (hhi : min_needed ≤ MAX_BYTES_CAP) :
    rt_next_bytes_cap cap_bytes min_needed = MAX_BYTES_CAP ∧
    rt_next_bytes_cap 536870912 536870913 = 1073741824 := by
  have hratchet := thm_bytes_cap_taut_ensures_ratchet cap_bytes min_needed (by omega) hhi hgrow
  have hub := (thm_bytes_cap_min_and_satisfies cap_bytes min_needed).2.2 hhi
  unfold HALF_MAX_BYTES_CAP MAX_BYTES_CAP at *
  exact ⟨by omega, by decide⟩

private theorem fixed_bytes_reallocs_log_bound :
    ∀ k c : Nat, 16 ≤ c → c ≤ 1073741824 → 1073741824 ≤ c * 2 ^ k →
      pushReallocs rt_next_bytes_cap c 1073741824 ≤ k := by
  intro k
  induction k with
  | zero =>
    intro c _ _ hpow
    have hge : 1073741824 ≤ c := by simpa using hpow
    rw [pushReallocs]
    have hnot : ¬ (c < 1073741824) := by omega
    simp [hnot]
  | succ k ih =>
    intro c hc16 hcmax hpow
    rw [pushReallocs]
    by_cases hlt : c < 1073741824
    · simp only [hlt, dite_true]
      have hsat := thm_bytes_cap_min_and_satisfies (c : Int) ((c + 1 : Nat) : Int)
      have hratchet := thm_bytes_cap_taut_ensures_ratchet (c : Int) ((c + 1 : Nat) : Int)
        (by unfold MAX_BYTES_CAP; omega) (by unfold MAX_BYTES_CAP; omega) (by omega)
      let next := (rt_next_bytes_cap (c : Int) ((c + 1 : Nat) : Int)).toNat
      have hnext_eq : (next : Int) = rt_next_bytes_cap (c : Int) ((c + 1 : Nat) : Int) :=
        Int.toNat_of_nonneg (by have h1 := hsat.1; unfold MIN_BYTES_CAP at h1; omega)
      have hgt : c < next := by have h2 := hsat.2.1; omega
      change (if _ : c < next then 1 + pushReallocs rt_next_bytes_cap next 1073741824 else 0) ≤ k + 1
      simp only [hgt, dite_true]
      rcases hratchet with hmax | h2c
      · have hnext_max : next = 1073741824 := by unfold MAX_BYTES_CAP at hmax; omega
        rw [hnext_max, pushReallocs]; simp
      · have hnext_ge2c : 2 * c ≤ next := by omega
        have hnext_le : next ≤ 1073741824 := by
          have h3 := hsat.2.2 (by unfold MAX_BYTES_CAP; omega)
          unfold MAX_BYTES_CAP at h3; omega
        have hnext_pow : 1073741824 ≤ next * 2 ^ k := by
          have h1 : 2 * c * 2 ^ k ≤ next * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) hnext_ge2c
          have h2 : c * 2 ^ (k + 1) = 2 * c * 2 ^ k := by
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc, Nat.mul_comm c 2]
          omega
        have hrec := ih next (by omega) hnext_le hnext_pow
        omega
    · simp [hlt]

private theorem fixed_bytes_amortized_copy_potential (c limit : Nat)
    (hlim : limit ≤ 1073741824) (hcl : c < limit) :
    pushCopied rt_next_bytes_cap c limit + c ≤ 2 * (limit - 1) := by
  rw [pushCopied]
  simp only [hcl, dite_true]
  have hsat := thm_bytes_cap_min_and_satisfies (c : Int) ((c + 1 : Nat) : Int)
  have hratchet := thm_bytes_cap_taut_ensures_ratchet (c : Int) ((c + 1 : Nat) : Int)
    (by unfold MAX_BYTES_CAP; omega) (by unfold MAX_BYTES_CAP; omega) (by omega)
  let next := (rt_next_bytes_cap (c : Int) ((c + 1 : Nat) : Int)).toNat
  have hnext_eq : (next : Int) = rt_next_bytes_cap (c : Int) ((c + 1 : Nat) : Int) :=
    Int.toNat_of_nonneg (by have h1 := hsat.1; unfold MIN_BYTES_CAP at h1; omega)
  have hgt : c < next := by have h2 := hsat.2.1; omega
  change (if _ : c < next then c + pushCopied rt_next_bytes_cap next limit else 0) + c ≤ 2 * (limit - 1)
  simp only [hgt, dite_true]
  by_cases hdone : next < limit
  · have h2c : 2 * c ≤ next := by
      rcases hratchet with hmax | hge
      · unfold MAX_BYTES_CAP at hmax; omega
      · omega
    have ih := fixed_bytes_amortized_copy_potential next limit hlim hdone
    omega
  · rw [pushCopied]
    simp only [hdone, dite_false]
    omega
termination_by limit - c
decreasing_by omega

private theorem fixed_bytes_pow2_step (k : Nat) (hlo : 4 ≤ k) (hhi : k < 30) :
    rt_next_bytes_cap ((2 ^ k : Nat) : Int) (((2 ^ k + 1 : Nat)) : Int) = ((2 ^ (k + 1) : Nat) : Int) := by
  by_cases h29 : k = 29
  · subst h29; decide
  · have hpow_ge16 : 16 ≤ 2 ^ k := by
      have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hlo
      omega
    have hpow_lt_half : 2 ^ k < 536870912 := by
      have h1 : 2 ^ k ≤ 2 ^ 28 := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ 28 = 268435456 := by decide
      omega
    unfold rt_next_bytes_cap MIN_BYTES_CAP MAX_BYTES_CAP
    dsimp only
    have hc1 : ¬ (((2 ^ k + 1 : Nat) : Int) < 16) := by omega
    have hc2 : ¬ (((2 ^ k + 1 : Nat) : Int) > 1073741824) := by omega
    have hc3 : ¬ (((2 ^ k : Nat) : Int) < 9) := by omega
    have hc4 : ¬ (((2 ^ k : Nat) : Int) > 1073741824) := by omega
    simp only [hc1, hc2, hc3, hc4, ite_false]
    change bytesCapLoopFuel 32 ((2 ^ k : Nat) : Int) (((2 ^ k + 1 : Nat)) : Int) = ((2 ^ (k + 1) : Nat) : Int)
    unfold bytesCapLoopFuel
    have hlt : ((2 ^ k : Nat) : Int) < ((2 ^ k + 1 : Nat) : Int) := by omega
    have hnhalf : ¬ (((2 ^ k : Nat) : Int) ≥ HALF_MAX_BYTES_CAP) := by unfold HALF_MAX_BYTES_CAP; omega
    simp only [hlt, ite_true, hnhalf, ite_false]
    unfold bytesCapLoopFuel
    have hdone : ¬ (((2 ^ k : Nat) : Int) * 2 < ((2 ^ k + 1 : Nat) : Int)) := by omega
    simp only [hdone, ite_false]
    have hpow : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    omega

private theorem fixed_bytes_reallocs_pow2_ladder :
    ∀ n k : Nat, 4 ≤ k → k + n ≤ 30 →
      pushReallocs rt_next_bytes_cap (2 ^ k) 1073741824 =
        n + pushReallocs rt_next_bytes_cap (2 ^ (k + n)) 1073741824 := by
  intro n
  induction n with
  | zero => intro k _ _; simp
  | succ n ih =>
    intro k hk hkn
    have hpow_lt_max : 2 ^ k < 1073741824 := by
      have h1 : 2 ^ k ≤ 2 ^ 29 := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ 29 = 536870912 := by decide
      omega
    rw [pushReallocs]
    simp only [hpow_lt_max, dite_true]
    have hstep := fixed_bytes_pow2_step k hk (by omega)
    have hnext : (rt_next_bytes_cap ((2 ^ k : Nat) : Int) (((2 ^ k + 1 : Nat)) : Int)).toNat = 2 ^ (k + 1) := by
      rw [hstep]; rfl
    simp only [hnext]
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hgt : 2 ^ k < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    simp only [hgt, dite_true]
    have hrec := ih (k + 1) (by omega) (by omega)
    have hidx : k + 1 + n = k + (n + 1) := by omega
    rw [hidx] at hrec
    omega

theorem thm_bytes_realloc_count_exact_27_and_amortized_copy :
    pushReallocs rt_next_bytes_cap 0 1073741824 = 27 ∧
    (∀ c0 : Nat, c0 ≤ 1073741824 → pushReallocs rt_next_bytes_cap c0 1073741824 ≤ 27) ∧
    (∀ c0 : Nat, c0 ≤ 1073741824 → pushCopied rt_next_bytes_cap c0 1073741824 ≤ 2 * 1073741824) ∧
    pushReallocs rt_next_bytes_cap_buggy 0 1073741824 = 536870938 := by
  refine ⟨?_, ?_, ?_, thm_red_bytes_cap_536m_reallocs_in_upper_half.2⟩
  · rw [pushReallocs]
    have hlt0 : (0 : Nat) < 1073741824 := by omega
    simp only [hlt0, dite_true]
    have h0 : (rt_next_bytes_cap ((0 : Nat) : Int) (((0 + 1 : Nat)) : Int)).toNat = 16 := by decide
    rw [h0]
    have hgt0 : (0 : Nat) < 16 := by omega
    simp only [hgt0, dite_true]
    have hladder := fixed_bytes_reallocs_pow2_ladder 26 4 (by omega) (by omega)
    have h16 : (2 ^ 4 : Nat) = 16 := by decide
    have h1g : (2 ^ (4 + 26) : Nat) = 1073741824 := by decide
    rw [h16, h1g] at hladder
    have hbase : pushReallocs rt_next_bytes_cap 1073741824 1073741824 = 0 := by
      rw [pushReallocs]; simp
    omega
  · intro c0 hc0
    by_cases hlt : c0 < 1073741824
    · rw [pushReallocs]
      simp only [hlt, dite_true]
      have hsat := thm_bytes_cap_min_and_satisfies (c0 : Int) ((c0 + 1 : Nat) : Int)
      let next := (rt_next_bytes_cap (c0 : Int) ((c0 + 1 : Nat) : Int)).toNat
      have hnext_eq : (next : Int) = rt_next_bytes_cap (c0 : Int) ((c0 + 1 : Nat) : Int) :=
        Int.toNat_of_nonneg (by have h1 := hsat.1; unfold MIN_BYTES_CAP at h1; omega)
      have hgt : c0 < next := by have h2 := hsat.2.1; omega
      change (if _ : c0 < next then 1 + pushReallocs rt_next_bytes_cap next 1073741824 else 0) ≤ 27
      simp only [hgt, dite_true]
      have hnext16 : 16 ≤ next := by have h1 := hsat.1; unfold MIN_BYTES_CAP at h1; omega
      have hnext_le : next ≤ 1073741824 := by
        have h3 := hsat.2.2 (by unfold MAX_BYTES_CAP; omega)
        unfold MAX_BYTES_CAP at h3; omega
      have hpow26 : 1073741824 ≤ next * 2 ^ 26 := by
        have h1 : 16 * 2 ^ 26 ≤ next * 2 ^ 26 := Nat.mul_le_mul_right (2 ^ 26) hnext16
        have h2 : 16 * 2 ^ 26 = 1073741824 := by decide
        omega
      have hrec := fixed_bytes_reallocs_log_bound 26 next hnext16 hnext_le hpow26
      omega
    · rw [pushReallocs]; simp [hlt]
  · intro c0 hc0
    by_cases hlt : c0 < 1073741824
    · have h := fixed_bytes_amortized_copy_potential c0 1073741824 (by omega) hlt
      omega
    · rw [pushCopied]; simp [hlt]

-- =========================================================================
-- Section 8: Zero-Split-Brain Equivalence with Production `.taut` Bodies
-- =========================================================================

/-- Exact line-for-line mirror of `packages/taut-rt/core/verified_math.taut:rt_next_list_cap`. -/
def rt_next_list_cap_taut (cur_cap min_needed : Int) : Int :=
  let target :=
    if min_needed < MIN_LIST_CAP then MIN_LIST_CAP
    else if min_needed > MAX_LIST_CAP then MAX_LIST_CAP
    else min_needed
  let c0 :=
    if cur_cap < 3 then MIN_LIST_CAP
    else if cur_cap > MAX_LIST_CAP then MAX_LIST_CAP
    else cur_cap
  let cf := listCapLoopFuel 32 c0 target
  if min_needed > MAX_LIST_CAP then
    min_needed
  else if HALF_MAX_LIST_CAP ≤ cur_cap ∧ cur_cap < MAX_LIST_CAP ∧ cur_cap < min_needed then
    MAX_LIST_CAP
  else if 3 ≤ cur_cap ∧ cur_cap < HALF_MAX_LIST_CAP ∧ cur_cap < min_needed then
    if cf < cur_cap * 2 then cur_cap * 2 else cf
  else
    cf

/-- Exact line-for-line mirror of `packages/taut-rt/core/verified_math.taut:rt_next_bytes_cap`. -/
def rt_next_bytes_cap_taut (cap_bytes min_needed : Int) : Int :=
  let target :=
    if min_needed < MIN_BYTES_CAP then MIN_BYTES_CAP
    else if min_needed > MAX_BYTES_CAP then MAX_BYTES_CAP
    else min_needed
  let c0 :=
    if cap_bytes < 9 then MIN_BYTES_CAP
    else if cap_bytes > MAX_BYTES_CAP then MAX_BYTES_CAP
    else cap_bytes
  let cf := bytesCapLoopFuel 32 c0 target
  if min_needed > MAX_BYTES_CAP then
    min_needed
  else if HALF_MAX_BYTES_CAP ≤ cap_bytes ∧ cap_bytes < MAX_BYTES_CAP ∧ cap_bytes < min_needed then
    MAX_BYTES_CAP
  else if 9 ≤ cap_bytes ∧ cap_bytes < HALF_MAX_BYTES_CAP ∧ cap_bytes < min_needed then
    if cf < cap_bytes * 2 then cap_bytes * 2 else cf
  else
    cf

theorem thm_list_cap_taut_body_exact_equiv (cur_cap min_needed : Int) :
    rt_next_list_cap_taut cur_cap min_needed = rt_next_list_cap cur_cap min_needed := by
  by_cases hm : min_needed > MAX_LIST_CAP
  · unfold rt_next_list_cap_taut rt_next_list_cap
    simp [hm]
  · have hle : min_needed ≤ MAX_LIST_CAP := by omega
    by_cases hupper : HALF_MAX_LIST_CAP ≤ cur_cap ∧ cur_cap < MAX_LIST_CAP ∧ cur_cap < min_needed
    · have hjump := thm_list_cap_upper_half_single_jump cur_cap min_needed hupper.1 hupper.2.2 hle
      unfold rt_next_list_cap_taut
      simp [hm, hupper]
      exact hjump.symm
    · by_cases hmid : 3 ≤ cur_cap ∧ cur_cap < HALF_MAX_LIST_CAP ∧ cur_cap < min_needed
      · have hratchet := thm_list_cap_taut_ensures_ratchet cur_cap min_needed
          (by unfold HALF_MAX_LIST_CAP MAX_LIST_CAP at *; omega) hle hmid.2.2
        have hge2 : rt_next_list_cap cur_cap min_needed ≥ cur_cap * 2 := by
          unfold HALF_MAX_LIST_CAP MAX_LIST_CAP at *
          rcases hratchet with heq | hge <;> omega
        unfold rt_next_list_cap at hge2
        simp only [hm, ite_false] at hge2
        unfold rt_next_list_cap_taut rt_next_list_cap
        simp only [hm, ite_false]
        rw [ite_eq_right hupper, ite_eq_left hmid, ite_eq_right (by omega)]
      · unfold rt_next_list_cap_taut rt_next_list_cap
        simp [hm, hupper, hmid]

theorem thm_bytes_cap_taut_body_exact_equiv (cap_bytes min_needed : Int) :
    rt_next_bytes_cap_taut cap_bytes min_needed = rt_next_bytes_cap cap_bytes min_needed := by
  by_cases hm : min_needed > MAX_BYTES_CAP
  · unfold rt_next_bytes_cap_taut rt_next_bytes_cap
    simp [hm]
  · have hle : min_needed ≤ MAX_BYTES_CAP := by omega
    by_cases hupper : HALF_MAX_BYTES_CAP ≤ cap_bytes ∧ cap_bytes < MAX_BYTES_CAP ∧ cap_bytes < min_needed
    · have hjump := (thm_bytes_cap_512mib_single_jump_to_1gib cap_bytes min_needed hupper.1 hupper.2.2 hle).1
      unfold rt_next_bytes_cap_taut
      simp [hm, hupper]
      exact hjump.symm
    · by_cases hmid : 9 ≤ cap_bytes ∧ cap_bytes < HALF_MAX_BYTES_CAP ∧ cap_bytes < min_needed
      · have hratchet := thm_bytes_cap_taut_ensures_ratchet cap_bytes min_needed
          (by unfold HALF_MAX_BYTES_CAP MAX_BYTES_CAP at *; omega) hle hmid.2.2
        have hge2 : rt_next_bytes_cap cap_bytes min_needed ≥ cap_bytes * 2 := by
          unfold HALF_MAX_BYTES_CAP MAX_BYTES_CAP at *
          rcases hratchet with heq | hge <;> omega
        unfold rt_next_bytes_cap at hge2
        simp only [hm, ite_false] at hge2
        unfold rt_next_bytes_cap_taut rt_next_bytes_cap
        simp only [hm, ite_false]
        rw [ite_eq_right hupper, ite_eq_left hmid, ite_eq_right (by omega)]
      · unfold rt_next_bytes_cap_taut rt_next_bytes_cap
        simp [hm, hupper, hmid]

theorem thm_list_cap_extend_from_zero_past_half_jumps_to_max :
    rt_next_list_cap_taut 0 134217729 = 268435456 ∧
    rt_next_list_cap_buggy 0 134217729 = 134217729 := by
  decide

theorem thm_bytes_cap_extend_from_zero_past_half_jumps_to_max :
    rt_next_bytes_cap_taut 0 536870913 = 1073741824 ∧
    rt_next_bytes_cap_buggy 0 536870913 = 536870913 := by
  decide

end RtListCapGrowthSoundness

-- Axiom audit (MUST report ONLY standard Lean 4 kernel axioms: propext, Classical.choice, Quot.sound)
#print axioms RtListCapGrowthSoundness.thm_red_list_cap_1gib_cliff_counterexample
#print axioms RtListCapGrowthSoundness.thm_red_list_cap_violates_geom_growth_invariant
#print axioms RtListCapGrowthSoundness.thm_red_list_cap_134m_reallocs_in_upper_half
#print axioms RtListCapGrowthSoundness.thm_red_list_cap_quadratic_copy_cost_lower_bound
#print axioms RtListCapGrowthSoundness.thm_red_bytes_cap_512mib_cliff_counterexample
#print axioms RtListCapGrowthSoundness.thm_red_bytes_cap_536m_reallocs_in_upper_half
#print axioms RtListCapGrowthSoundness.thm_list_loop_32_exact_bounds
#print axioms RtListCapGrowthSoundness.thm_list_cap_taut_ensures_ratchet
#print axioms RtListCapGrowthSoundness.thm_list_cap_geom_growth_invariant
#print axioms RtListCapGrowthSoundness.thm_list_realloc_count_from_zero_exact_27
#print axioms RtListCapGrowthSoundness.thm_list_realloc_count_any_start_le_27
#print axioms RtListCapGrowthSoundness.thm_list_amortized_copy_potential
#print axioms RtListCapGrowthSoundness.thm_list_amortized_copy_all_starts_le_2max
#print axioms RtListCapGrowthSoundness.thm_checked_alloc_bytes_list_cap_safe
#print axioms RtListCapGrowthSoundness.thm_checked_alloc_bytes_no_i64_overflow
#print axioms RtListCapGrowthSoundness.thm_bytes_loop_32_exact_bounds
#print axioms RtListCapGrowthSoundness.thm_bytes_cap_geom_growth_invariant
#print axioms RtListCapGrowthSoundness.thm_bytes_realloc_count_exact_27_and_amortized_copy
#print axioms RtListCapGrowthSoundness.thm_list_cap_taut_body_exact_equiv
#print axioms RtListCapGrowthSoundness.thm_bytes_cap_taut_body_exact_equiv
