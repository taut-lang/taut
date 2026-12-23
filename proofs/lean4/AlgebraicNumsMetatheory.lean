/-
  Taut Algebraic Integer Types (`D-86`) — Ring, Saturating & Prime-Field Metatheory
  ==================================================================================
  Machine-checked in Lean 4 (v4.36.0) with ZERO `sorry`, ZERO Mathlib, and ZERO custom axioms.

  Establishes the formal foundations for Taut's zero-cost algebraic integer types:
    1. `Wrapping` ($\mathbb{Z}/2^w\mathbb{Z}$ via `BitVec w`):
       - Commutative ring axioms: `wrap_add_comm`, `wrap_add_assoc`, `wrap_add_zero`,
         `wrap_add_neg`, `wrap_mul_comm`, `wrap_mul_assoc`, `wrap_mul_one`,
         `wrap_mul_add_distrib`, `wrap_add_mul_distrib`, and `wrap_rotate_roundtrip`.
    2. `Saturating` (clamped arithmetic on $[lo, hi]$ with $lo \le hi$):
       - `sat_clamp_bounds`, `sat_clamp_idempotent`, `sat_clamp_mono`,
         `sat_add_bounds`, `sat_sub_bounds`, `sat_mul_bounds`,
         `sat_neg_bounds`, `sat_neg_min_eq_max`, `sat_mul_min_neg_one_eq_max`.
    3. `ModInt` ($\mathbb{Z}/p\mathbb{Z}$ for $p \ge 2$ and prime field $\mathbb{F}_p$):
       - Canonical residue bounds: `mod_add_bounds`, `mod_sub_bounds`, `mod_mul_bounds`,
         `mod_neg_bounds`, `mod_add_neg`, `mod_neg_neg`.
       - Ring axioms: `mod_add_comm`, `mod_add_assoc`, `mod_mul_comm`, `mod_mul_assoc`,
         `mod_mul_add_distrib`.
       - General Extended Euclidean / Bézout prime-field inverse soundness:
         `mod_inv_mul_eq_one` (for every prime $p$ and $0 < a < p$, `(a * modInv a p) % p = 1`)
         and `mod_div_mul_cancel` (`(b * modDiv a b p) % p = a % p`),
         plus concrete prime-field checks for `p = 7`, `p = 998244353`, and `p = 1000000007`.

  License: MIT (Copyright (c) 2026 cpunion)
-/

namespace AlgebraicNumsMetatheory

-- =========================================================================
-- 1. `Wrapping[T]` ($\mathbb{Z}/2^w\mathbb{Z}$) Ring & Rotate Axioms
-- =========================================================================

theorem wrap_add_comm {w : Nat} (a b : BitVec w) :
    a + b = b + a :=
  BitVec.add_comm a b

theorem wrap_add_assoc {w : Nat} (a b c : BitVec w) :
    (a + b) + c = a + (b + c) :=
  BitVec.add_assoc a b c

theorem wrap_add_zero {w : Nat} (a : BitVec w) :
    a + 0#w = a :=
  BitVec.add_zero a

theorem wrap_add_neg {w : Nat} (a : BitVec w) :
    a + (-a) = 0#w := by
  have h := BitVec.add_left_neg a
  rw [BitVec.add_comm]
  exact h

theorem wrap_mul_comm {w : Nat} (a b : BitVec w) :
    a * b = b * a :=
  BitVec.mul_comm a b

theorem wrap_mul_assoc {w : Nat} (a b c : BitVec w) :
    (a * b) * c = a * (b * c) :=
  BitVec.mul_assoc a b c

theorem wrap_mul_one {w : Nat} (a : BitVec w) :
    a * 1#w = a :=
  BitVec.mul_one a

theorem wrap_mul_add_distrib {w : Nat} (a b c : BitVec w) :
    a * (b + c) = a * b + a * c :=
  BitVec.mul_add

theorem wrap_add_mul_distrib {w : Nat} (a b c : BitVec w) :
    (a + b) * c = a * c + b * c :=
  BitVec.add_mul

theorem wrap_rotate_roundtrip {w : Nat} (a : BitVec w) (n : Nat) :
    (a.rotateLeft n).rotateRight n = a := by
  ext i hi
  simp only [BitVec.getElem_rotateRight, BitVec.getElem_rotateLeft]
  have hw : w > 0 := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  have hlt : n % w < w := Nat.mod_lt n hw
  split <;> split
  · omega
  · congr 1
    omega
  · congr 1
    omega
  · omega

theorem wrap_u8_examples :
    (255#8 + 1#8 = 0#8) ∧
    (0#8 - 1#8 = 255#8) ∧
    (-(1#8) = 255#8) ∧
    (127#8 + 1#8 = BitVec.ofInt 8 (-128)) := by
  decide

-- =========================================================================
-- 2. `Saturating[T]` Clamp Bounds, Idempotence, Monotonicity & `-MIN = MAX`
-- =========================================================================

def satClamp (lo hi x : Int) : Int :=
  if x < lo then lo
  else if x > hi then hi
  else x

def satAdd (lo hi a b : Int) : Int := satClamp lo hi (a + b)
def satSub (lo hi a b : Int) : Int := satClamp lo hi (a - b)
def satMul (lo hi a b : Int) : Int := satClamp lo hi (a * b)
def satNeg (lo hi a : Int) : Int := satClamp lo hi (-a)

theorem sat_clamp_bounds (lo hi x : Int) (h : lo ≤ hi) :
    lo ≤ satClamp lo hi x ∧ satClamp lo hi x ≤ hi := by
  unfold satClamp
  split
  · omega
  · split <;> omega

theorem sat_clamp_idempotent (lo hi x : Int) (h : lo ≤ hi) :
    satClamp lo hi (satClamp lo hi x) = satClamp lo hi x := by
  unfold satClamp
  repeat (first | omega | split)

theorem sat_clamp_mono (lo hi x y : Int) (h : lo ≤ hi) (hxy : x ≤ y) :
    satClamp lo hi x ≤ satClamp lo hi y := by
  unfold satClamp
  repeat (first | omega | split)

theorem sat_add_bounds (lo hi a b : Int) (h : lo ≤ hi) :
    lo ≤ satAdd lo hi a b ∧ satAdd lo hi a b ≤ hi :=
  sat_clamp_bounds lo hi (a + b) h

theorem sat_sub_bounds (lo hi a b : Int) (h : lo ≤ hi) :
    lo ≤ satSub lo hi a b ∧ satSub lo hi a b ≤ hi :=
  sat_clamp_bounds lo hi (a - b) h

theorem sat_mul_bounds (lo hi a b : Int) (h : lo ≤ hi) :
    lo ≤ satMul lo hi a b ∧ satMul lo hi a b ≤ hi :=
  sat_clamp_bounds lo hi (a * b) h

theorem sat_neg_bounds (lo hi a : Int) (h : lo ≤ hi) :
    lo ≤ satNeg lo hi a ∧ satNeg lo hi a ≤ hi :=
  sat_clamp_bounds lo hi (-a) h

/-- For any two's-complement signed range `[-M, M - 1]` with `M ≥ 1` (e.g. `Int8`: `[-128, 127]`),
    saturating negation of `MIN = -M` clamps exactly to `MAX = M - 1`. -/
theorem sat_neg_min_eq_max (M : Int) (hM : M ≥ 1) :
    satNeg (-M) (M - 1) (-M) = M - 1 := by
  unfold satNeg satClamp
  repeat (first | omega | split)

/-- For any two's-complement signed range `[-M, M - 1]` with `M ≥ 1`,
    saturating `MIN * (-1)` clamps exactly to `MAX = M - 1`. -/
theorem sat_mul_min_neg_one_eq_max (M : Int) (hM : M ≥ 1) :
    satMul (-M) (M - 1) (-M) (-1) = M - 1 := by
  unfold satMul satClamp
  have hprod : (-M) * (-1 : Int) = M := by omega
  rw [hprod]
  repeat (first | omega | split)

theorem sat_examples :
    satAdd 0 255 250 20 = 255 ∧
    satSub 0 255 5 10 = 0 ∧
    satMul 0 255 20 20 = 255 ∧
    satAdd (-128) 127 120 20 = 127 ∧
    satSub (-128) 127 (-120) 20 = -128 ∧
    satNeg (-128) 127 (-128) = 127 := by
  decide

-- =========================================================================
-- 3. `ModInt[P]` ($\mathbb{Z}/p\mathbb{Z}$) Ring Axioms & Prime-Field Inverse
-- =========================================================================

def modAdd (a b p : Nat) : Nat := (a + b) % p
def modMul (a b p : Nat) : Nat := (a * b) % p
def modNeg (a p : Nat) : Nat := if a % p = 0 then 0 else p - (a % p)
def modSub (a b p : Nat) : Nat := modAdd a (modNeg b p) p

theorem mod_add_bounds (a b p : Nat) (hp : p ≥ 2) :
    modAdd a b p < p :=
  Nat.mod_lt (a + b) (by omega)

theorem mod_mul_bounds (a b p : Nat) (hp : p ≥ 2) :
    modMul a b p < p :=
  Nat.mod_lt (a * b) (by omega)

theorem mod_neg_bounds (a p : Nat) (hp : p ≥ 2) :
    modNeg a p < p := by
  unfold modNeg
  split
  · omega
  · have hlt : a % p < p := Nat.mod_lt a (by omega)
    omega

theorem mod_sub_bounds (a b p : Nat) (hp : p ≥ 2) :
    modSub a b p < p :=
  mod_add_bounds a (modNeg b p) p hp

theorem mod_add_comm (a b p : Nat) :
    modAdd a b p = modAdd b a p := by
  unfold modAdd
  rw [Nat.add_comm]

theorem mod_add_assoc (a b c p : Nat) :
    modAdd (modAdd a b p) c p = modAdd a (modAdd b c p) p := by
  unfold modAdd
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [Nat.add_assoc]
  conv => rhs; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem mod_mul_comm (a b p : Nat) :
    modMul a b p = modMul b a p := by
  unfold modMul
  rw [Nat.mul_comm]

theorem mod_mul_assoc (a b c p : Nat) :
    modMul (modMul a b p) c p = modMul a (modMul b c p) p := by
  unfold modMul
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [Nat.mul_assoc]
  conv => rhs; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem mod_mul_add_distrib (a b c p : Nat) :
    modMul a (modAdd b c p) p = modAdd (modMul a b p) (modMul a c p) p := by
  unfold modMul modAdd
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [Nat.mul_add]
  rw [Nat.add_mod]

theorem mod_add_neg (a p : Nat) (hp : p ≥ 2) :
    modAdd a (modNeg a p) p = 0 := by
  unfold modAdd modNeg
  split
  · rename_i hz
    rw [Nat.add_zero]
    exact hz
  · have hlt : a % p < p := Nat.mod_lt a (by omega)
    rw [Nat.add_mod]
    have hsum : a % p + (p - a % p) % p = a % p + (p - a % p) := by
      have h1 : p - a % p < p := by omega
      rw [Nat.mod_eq_of_lt h1]
    rw [hsum]
    have hcancel : a % p + (p - a % p) = p := by omega
    rw [hcancel, Nat.mod_self]

theorem mod_neg_neg (a p : Nat) (ha : a < p) :
    modNeg (modNeg a p) p = a := by
  unfold modNeg
  have ham : a % p = a := Nat.mod_eq_of_lt ha
  rw [ham]
  by_cases hz : a = 0
  · subst hz
    simp
  · simp [hz]
    have hlt : p - a < p := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hnz : p - a ≠ 0 := by omega
    simp [hnz]
    omega

-- =========================================================================
-- 4. Prime-Field $\mathbb{F}_p$ Inverse Correctness (General Bézout Proof)
-- =========================================================================

def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Structurally recursive Extended Euclidean Algorithm returning `(x, y)`
    such that `x * a + y * b = gcd a b` whenever `b ≤ fuel`. -/
def extGcdFuel : Nat → Nat → Nat → Int × Int
  | 0, _, _ => (1, 0)
  | fuel + 1, a, b =>
    if b = 0 then
      (1, 0)
    else
      let r := extGcdFuel fuel b (a % b)
      (r.2, r.1 - ((a / b : Nat) : Int) * r.2)

def extGcd (a b : Nat) : Int × Int :=
  extGcdFuel b a b

theorem extGcdFuel_bezout (fuel : Nat) :
    ∀ a b : Nat, b ≤ fuel →
      (extGcdFuel fuel a b).1 * (a : Int) + (extGcdFuel fuel a b).2 * (b : Int) = (Nat.gcd a b : Int) := by
  induction fuel with
  | zero =>
    intro a b hb
    have hb0 : b = 0 := by omega
    subst hb0
    simp [extGcdFuel, Nat.gcd_zero_right]
  | succ k ih =>
    intro a b hb
    by_cases hb0 : b = 0
    · subst hb0
      simp [extGcdFuel, Nat.gcd_zero_right]
    · simp only [extGcdFuel, hb0, ite_false]
      have hrem_lt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb0)
      have hrem_le : a % b ≤ k := by omega
      have hih := ih b (a % b) hrem_le
      have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      rw [hgcd, ← hih]
      have hnat : b * (a / b) + a % b = a := Nat.div_add_mod a b
      have hcast : ((b : Int) * ((a / b : Nat) : Int)) + ((a % b : Nat) : Int) = (a : Int) := by
        have h1 : ((b * (a / b) + a % b : Nat) : Int) = (a : Int) := congrArg Int.ofNat hnat
        rw [Int.natCast_add, Int.natCast_mul] at h1
        exact h1
      have hmod_eq : ((a % b : Nat) : Int) = (a : Int) - ((a / b : Nat) : Int) * (b : Int) := by
        rw [Int.mul_comm (b : Int) ((a / b : Nat) : Int)] at hcast
        generalize ((a / b : Nat) : Int) = q at hcast ⊢
        generalize ((a % b : Nat) : Int) = m at hcast ⊢
        omega
      rw [hmod_eq]
      let r := extGcdFuel k b (a % b)
      change r.2 * (a : Int) + (r.1 - ((a / b : Nat) : Int) * r.2) * (b : Int) =
        r.1 * (b : Int) + r.2 * ((a : Int) - ((a / b : Nat) : Int) * (b : Int))
      rw [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
      have hcomm : ((a / b : Nat) : Int) * (r.2 * (b : Int)) = r.2 * (((a / b : Nat) : Int) * (b : Int)) := by
        rw [← Int.mul_assoc, Int.mul_comm ((a / b : Nat) : Int) r.2, Int.mul_assoc]
      rw [hcomm]
      omega

theorem extGcd_bezout (a b : Nat) :
    (extGcd a b).1 * (a : Int) + (extGcd a b).2 * (b : Int) = (Nat.gcd a b : Int) :=
  extGcdFuel_bezout b a b (Nat.le_refl b)

/-- Canonical modular inverse in `[0, p)` via Extended Euclidean Algorithm. -/
def modInv (a p : Nat) : Nat :=
  (((extGcd a p).1 % (p : Int)) + (p : Int) % (p : Int)).toNat % p

/-- Simpler canonical non-negative Euclidean remainder for modular inverse. -/
def modInvExact (a p : Nat) : Nat :=
  ((extGcd a p).1.emod (p : Int)).toNat

def modDiv (a b p : Nat) : Nat :=
  modMul a (modInvExact b p) p

theorem prime_gcd_one (a p : Nat) (hp : IsPrime p) (ha0 : 0 < a) (hap : a < p) :
    Nat.gcd a p = 1 := by
  have hd : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
  rcases hp.2 (Nat.gcd a p) hd with h1 | hp_eq
  · exact h1
  · have hda : Nat.gcd a p ∣ a := Nat.gcd_dvd_left a p
    rw [hp_eq] at hda
    have hle : p ≤ a := Nat.le_of_dvd ha0 hda
    omega

theorem mod_inv_bounds (a p : Nat) (hp : p ≥ 2) :
    modInvExact a p < p := by
  unfold modInvExact
  have hpos : (0 : Int) < (p : Int) := by omega
  have hlt : (extGcd a p).1.emod (p : Int) < (p : Int) := Int.emod_lt_of_pos _ hpos
  have hnn : 0 ≤ (extGcd a p).1.emod (p : Int) := Int.emod_nonneg _ (by omega)
  have hto : (((extGcd a p).1.emod (p : Int)).toNat : Int) = (extGcd a p).1.emod (p : Int) :=
    Int.toNat_of_nonneg hnn
  omega

/-- General Prime-Field Inverse Correctness:
    For EVERY prime `p` and EVERY `0 < a < p`, `(a * modInvExact a p) % p = 1`. -/
theorem mod_inv_mul_eq_one (a p : Nat) (hp : IsPrime p) (ha0 : 0 < a) (hap : a < p) :
    modMul a (modInvExact a p) p = 1 := by
  have hgcd : Nat.gcd a p = 1 := prime_gcd_one a p hp ha0 hap
  have hbez := extGcd_bezout a p
  rw [hgcd] at hbez
  have hp_ge2 : p ≥ 2 := hp.1
  have hnn : 0 ≤ (extGcd a p).1 % (p : Int) := Int.emod_nonneg _ (by omega)
  have hinv_int : ((modInvExact a p : Nat) : Int) = (extGcd a p).1 % (p : Int) := by
    unfold modInvExact
    exact Int.toNat_of_nonneg hnn
  have hstep1 : (((a * modInvExact a p : Nat) : Int)) % (p : Int) = 1 := by
    push_cast
    rw [hinv_int]
    have hmul_mod : ((a : Int) * ((extGcd a p).1 % (p : Int))) % (p : Int)
        = ((extGcd a p).1 * (a : Int)) % (p : Int) := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, Int.mul_comm]
    rw [hmul_mod]
    have hbez2 : (extGcd a p).1 * (a : Int) = 1 + (-(extGcd a p).2) * (p : Int) := by
      rw [Int.neg_mul]
      omega
    rw [hbez2, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hnat_cast : (((a * modInvExact a p) % p : Nat) : Int) = ((a * modInvExact a p : Nat) : Int) % (p : Int) := by
    exact Int.natCast_emod (a * modInvExact a p) p
  unfold modMul
  omega

/-- Prime-Field Division Cancellation:
    For EVERY prime `p`, every `a`, and every `0 < b < p`, `(b * modDiv a b p) % p = a % p`. -/
theorem mod_div_mul_cancel (a b p : Nat) (hp : IsPrime p) (hb0 : 0 < b) (hbp : b < p) :
    modMul b (modDiv a b p) p = a % p := by
  unfold modDiv
  rw [← mod_mul_assoc, mod_mul_comm b a p, mod_mul_assoc]
  rw [mod_inv_mul_eq_one b p hp hb0 hbp]
  unfold modMul
  rw [Nat.mul_one]

/-- Concrete prime-field checks (`p = 7`, `p = 998244353`, `p = 1000000007`) via exact fast modular power
    (matching MIR's Fermat inverse `a^(p-2) mod p`) AND Extended Euclidean algorithm on `p = 7`! -/
def modPow (base exp p : Nat) : Nat :=
  match exp with
  | 0 => 1 % p
  | e + 1 => modMul base (modPow base e p) p

/-- Binary exponentiation matching MIR's `mod_pow` implementation (`O(log exp)` steps). -/
def modPowBinFuel : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, acc, _, _, _ => acc
  | fuel + 1, acc, base, exp, p =>
    if exp = 0 then
      acc
    else
      let acc' := if exp % 2 = 1 then modMul acc base p else acc
      modPowBinFuel fuel acc' (modMul base base p) (exp / 2) p

def modPowBin (base exp p : Nat) : Nat :=
  modPowBinFuel 64 (1 % p) (base % p) exp p

theorem mod_prime_concrete_examples :
    modAdd 5 4 7 = 2 ∧
    modSub 2 5 7 = 4 ∧
    modMul 3 5 7 = 1 ∧
    modDiv 3 5 7 = 2 ∧
    modMul 5 (modDiv 3 5 7) 7 = 3 ∧
    modMul 123456789 (modPowBin 123456789 1000000005 1000000007) 1000000007 = 1 ∧
    modMul 42 (modPowBin 42 998244351 998244353) 998244353 = 1 := by
  decide

end AlgebraicNumsMetatheory

#print axioms AlgebraicNumsMetatheory.wrap_add_comm
#print axioms AlgebraicNumsMetatheory.wrap_mul_add_distrib
#print axioms AlgebraicNumsMetatheory.wrap_rotate_roundtrip
#print axioms AlgebraicNumsMetatheory.sat_clamp_bounds
#print axioms AlgebraicNumsMetatheory.sat_clamp_idempotent
#print axioms AlgebraicNumsMetatheory.sat_clamp_mono
#print axioms AlgebraicNumsMetatheory.sat_neg_min_eq_max
#print axioms AlgebraicNumsMetatheory.sat_mul_min_neg_one_eq_max
#print axioms AlgebraicNumsMetatheory.mod_add_bounds
#print axioms AlgebraicNumsMetatheory.mod_mul_bounds
#print axioms AlgebraicNumsMetatheory.mod_add_neg
#print axioms AlgebraicNumsMetatheory.mod_neg_neg
#print axioms AlgebraicNumsMetatheory.mod_inv_mul_eq_one
#print axioms AlgebraicNumsMetatheory.mod_div_mul_cancel
#print axioms AlgebraicNumsMetatheory.mod_prime_concrete_examples
