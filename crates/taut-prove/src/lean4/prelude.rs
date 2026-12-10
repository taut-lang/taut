//! Lean 4 Prelude definitions (0 `sorry`, 0 Mathlib, 0 `ofReduceBool` / `native_decide`).

pub(super) const LEAN4_CORE_PRELUDE: &str = r#"-- Taut Standard & Ghost Collection Prelude (pure total Lean 4 encodings)
abbrev Bytes := List UInt8
abbrev BytesSlice := List UInt8
abbrev TautGhostMap (K V : Type) := K → V
abbrev TautGhostSet (K : Type) := K → Prop
abbrev TautGhostMultiset (K : Type) := K → Int
abbrev Map (K V : Type) := TautGhostMap K V
abbrev Set (K : Type) := TautGhostSet K
inductive TautResult (T E : Type) where
  | Ok : T → TautResult T E
  | Err : E → TautResult T E
  deriving Inhabited
open TautResult
def tautIdx [Inhabited α] (xs : List α) (i : Int) : α :=
  if i < 0 then default else xs.getD i.toNat default
class TautGet (C : Type) (K : Type) (V : outParam Type) where
  tautGet : C → K → V
instance [Inhabited α] : TautGet (List α) Int α where
  tautGet xs i := tautIdx xs i
instance : TautGet (TautGhostMap K V) K V where
  tautGet m k := m k
export TautGet (tautGet)
def tautMapGet (m : TautGhostMap K V) (k : K) : V := m k
def tautMapInsert [DecidableEq K] (m : TautGhostMap K V) (k : K) (v : V) : TautGhostMap K V :=
  fun x => if x = k then v else m x
def tautSetContains (s : TautGhostSet K) (k : K) : Prop := s k
def tautSetInsert (s : TautGhostSet K) (k : K) : TautGhostSet K := fun x => x = k ∨ s x
def tautSetUnion (a b : TautGhostSet K) : TautGhostSet K := fun x => a x ∨ b x
def tautMsetCount (m : TautGhostMultiset K) (k : K) : Int := m k
def tautWrapAdd (a b : Int) : Int := (BitVec.ofInt 64 a + BitVec.ofInt 64 b).toInt
def tautWrapSub (a b : Int) : Int := (BitVec.ofInt 64 a - BitVec.ofInt 64 b).toInt
def tautWrapMul (a b : Int) : Int := (BitVec.ofInt 64 a * BitVec.ofInt 64 b).toInt

"#;

pub(super) const LEAN4_BITWISE_PRELUDE: &str = r#"-- Taut 64-bit Two's-Complement Bitwise Prelude (0 sorry, 0 Mathlib, pure Lean 4 kernel)
def tautBand (a b : Int) : Int := (BitVec.ofInt 64 a &&& BitVec.ofInt 64 b).toInt
def tautBor  (a b : Int) : Int := (BitVec.ofInt 64 a ||| BitVec.ofInt 64 b).toInt
def tautBxor (a b : Int) : Int := (BitVec.ofInt 64 a ^^^ BitVec.ofInt 64 b).toInt
def tautShl  (a b : Int) : Int := (BitVec.ofInt 64 a <<< b.toNat).toInt
def tautShr  (a b : Int) : Int := ((BitVec.ofInt 64 a).sshiftRight b.toNat).toInt

theorem taut_bv_ofInt_bor (a b : Int) :
    BitVec.ofInt 64 (tautBor a b) = BitVec.ofInt 64 a ||| BitVec.ofInt 64 b := BitVec.ofInt_toInt
theorem taut_bv_ofInt_band (a b : Int) :
    BitVec.ofInt 64 (tautBand a b) = BitVec.ofInt 64 a &&& BitVec.ofInt 64 b := BitVec.ofInt_toInt
theorem taut_bv_ofInt_bxor (a b : Int) :
    BitVec.ofInt 64 (tautBxor a b) = BitVec.ofInt 64 a ^^^ BitVec.ofInt 64 b := BitVec.ofInt_toInt
theorem taut_bv_ofInt_shl (a b : Int) :
    BitVec.ofInt 64 (tautShl a b) = BitVec.ofInt 64 a <<< b.toNat := BitVec.ofInt_toInt
theorem taut_bv_ofInt_shr (a b : Int) :
    BitVec.ofInt 64 (tautShr a b) = (BitVec.ofInt 64 a).sshiftRight b.toNat := BitVec.ofInt_toInt
theorem taut_bv_and_idem (a m : BitVec 64) :
    (a &&& m) &&& m = a &&& m := by
  rw [BitVec.and_assoc, BitVec.and_self]

theorem taut_ofInt_toInt_signed (x : Int) (hx : -((2^63 : Nat) : Int) ≤ x ∧ x < ((2^63 : Nat) : Int)) :
    (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofInt]
  by_cases h0 : 0 ≤ x
  · have : (x % ((2^64 : Nat) : Int)).toNat = x.toNat := by omega
    rw [this]; split <;> omega
  · have : (x % ((2^64 : Nat) : Int)).toNat = (x + ((2^64 : Nat) : Int)).toNat := by omega
    rw [this]; split <;> omega

theorem taut_ofInt_toInt_nonneg (x : Int) (hx : 0 ≤ x ∧ x < ((2^63 : Nat) : Int)) :
    (BitVec.ofInt 64 x).toInt = x :=
  taut_ofInt_toInt_signed x (by omega)

theorem taut_bv_band_eq_int (a m b : Int)
    (hb : 0 ≤ b ∧ b < ((2^63 : Nat) : Int))
    (h : BitVec.ofInt 64 a &&& BitVec.ofInt 64 m = BitVec.ofInt 64 b) :
    tautBand a m = b := by
  dsimp only [tautBand]; rw [h]; exact taut_ofInt_toInt_nonneg b hb

theorem taut_bv_band_eq_band (a m b m2 : Int)
    (h : BitVec.ofInt 64 a &&& BitVec.ofInt 64 m = BitVec.ofInt 64 b &&& BitVec.ofInt 64 m2) :
    tautBand a m = tautBand b m2 := by
  dsimp only [tautBand]; rw [h]

theorem taut_bv_shr_eq_int (a s b : Int)
    (hb : 0 ≤ b ∧ b < ((2^63 : Nat) : Int))
    (h : (BitVec.ofInt 64 a).sshiftRight s.toNat = BitVec.ofInt 64 b) :
    tautShr a s = b := by
  dsimp only [tautShr]; rw [h]; exact taut_ofInt_toInt_nonneg b hb

theorem taut_bv_extract_or (a b m : BitVec 64) (s : Nat) :
    ((a ||| b).sshiftRight s) &&& m = ((a.sshiftRight s) &&& m) ||| ((b.sshiftRight s) &&& m) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_or,
             BitVec.msb_or, show ¬ (64 ≤ i) by omega, decide_false, Bool.not_false, Bool.true_and]
  split
  · cases a.getLsbD (s + i) <;> cases b.getLsbD (s + i) <;> cases m.getLsbD i <;> rfl
  · cases a.msb <;> cases b.msb <;> cases m.getLsbD i <;> rfl

theorem taut_bv_and_or (a b m : BitVec 64) :
    (a ||| b) &&& m = (a &&& m) ||| (b &&& m) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases m.getLsbD i <;> rfl

theorem taut_bv_shr_or (a b : BitVec 64) (s : Nat) :
    (a ||| b).sshiftRight s = a.sshiftRight s ||| b.sshiftRight s := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_or, BitVec.msb_or,
             show ¬ (64 ≤ i) by omega, decide_false, Bool.not_false, Bool.true_and]
  split <;> rfl

theorem taut_bv_getLsbD_ofInt_zero (x : Int) (k i : Nat)
    (hx : 0 ≤ x ∧ x < ((2^k : Nat) : Int)) (hk : k ≤ 63) (hi : k ≤ i) :
    (BitVec.ofInt 64 x).getLsbD i = false := by
  have hmod : (x % ((2^64 : Nat) : Int)).toNat = x.toNat := by
    have : 2^k ≤ 2^63 := Nat.pow_le_pow_right (by omega) hk
    omega
  rw [BitVec.getLsbD, BitVec.toNat_ofInt, hmod]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) hi))

theorem taut_bv_getLsbD_ofInt_sign (x : Int) (k i : Nat)
    (hk : k ≤ 63) (hi : k ≤ i) (hi64 : i < 64)
    (hx : -((2^k : Nat) : Int) ≤ x ∧ x < ((2^k : Nat) : Int)) :
    (BitVec.ofInt 64 x).getLsbD i = decide (x < 0) := by
  have hpow : 2^k ≤ 2^63 := Nat.pow_le_pow_right (by omega) hk
  have hpi : 2^k ≤ 2^i := Nat.pow_le_pow_right (by omega) hi
  have hi2 : 2^i ≤ 2^63 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [BitVec.getLsbD, BitVec.toNat_ofInt]
  by_cases hneg : x < 0
  · simp only [hneg, decide_true]
    have hmod : (x % ((2^64 : Nat) : Int)).toNat = 2^64 - (-x).toNat := by omega
    rw [hmod, Nat.testBit_eq_decide_div_mod_eq]
    have h1 : 2^(64 - i) * 2^i = 2^64 := by rw [← Nat.pow_add]; congr 1; omega
    have h2i : 0 < 2^i := Nat.two_pow_pos i
    have hq : 1 ≤ 2^(64 - i) := Nat.one_le_two_pow
    have hsplit : 2^64 - (-x).toNat = (2^i - (-x).toNat) + 2^i * (2^(64 - i) - 1) := by
      rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm (2^i), h1]; omega
    rw [hsplit, Nat.add_mul_div_left _ _ h2i, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hge2 : 2 ≤ 2^(64 - i) := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ 64 - i by omega)
    have heven : 2^(64 - i) % 2 = 0 := by
      have : 2^(64 - i) = 2 * 2^(64 - i - 1) := by rw [← Nat.pow_succ']; congr 1; omega
      omega
    simp [show (2^(64 - i) - 1) % 2 = 1 by omega]
  · simp only [hneg, decide_false]
    have hmod : (x % ((2^64 : Nat) : Int)).toNat = x.toNat := by omega
    rw [hmod]
    exact Nat.testBit_lt_two_pow (by omega)

theorem taut_sext_roundtrip (x : Int) (s : Nat) (hs : 1 ≤ s ∧ s ≤ 63)
    (hx : -((2^(63 - s) : Nat) : Int) ≤ x ∧ x < ((2^(63 - s) : Nat) : Int)) :
    tautShr (tautShl x (s : Int)) (s : Int) = x := by
  have hpow : 2^(63 - s) ≤ 2^63 := Nat.pow_le_pow_right (by omega) (by omega)
  dsimp only [tautShr]
  rw [taut_bv_ofInt_shl, show ((s : Int)).toNat = s from Int.toNat_natCast s]
  have hbv : ((BitVec.ofInt 64 x <<< s).sshiftRight s) = BitVec.ofInt 64 x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_sshiftRight, show ¬ (64 ≤ i) by omega, decide_false, Bool.not_false, Bool.true_and]
    split
    · next hlt =>
      rw [BitVec.getLsbD_shiftLeft]
      have : ¬ (s + i < s) := by omega
      simp [hlt, this, Nat.add_sub_cancel_left]
    · next hge =>
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft]
      have h63 : (64 - 1 : Nat) < 64 := by omega
      have hns : ¬ ((64 - 1 : Nat) < s) := by omega
      simp only [h63, hns, decide_true, decide_false, Bool.not_false, Bool.true_and]
      rw [taut_bv_getLsbD_ofInt_sign x (63 - s) (64 - 1 - s) (by omega) (by omega) (by omega) hx,
          taut_bv_getLsbD_ofInt_sign x (63 - s) i (by omega) (by omega) hi hx]
  rw [hbv]
  exact taut_ofInt_toInt_signed x (by omega)

theorem taut_bv_mask_getLsbD (w i : Nat) (hw : w ≤ 63) :
    (BitVec.ofInt 64 ((2^w - 1 : Nat) : Int)).getLsbD i = decide (i < w) := by
  have h1 : 1 ≤ 2^w := Nat.one_le_two_pow
  have h63 : 2^w ≤ 2^63 := Nat.pow_le_pow_right (by omega) hw
  have hmod : (((2^w - 1 : Nat) : Int) % ((2^64 : Nat) : Int)).toNat = 2^w - 1 := by omega
  rw [BitVec.getLsbD, BitVec.toNat_ofInt, hmod, Nat.testBit_two_pow_sub_one]

theorem taut_bv_disjoint_hi (x : BitVec 64) (s2 s w : Nat) (hsw : s + w ≤ 63) (hdisj : s + w ≤ s2) :
    ((x <<< s2).sshiftRight s) &&& BitVec.ofInt 64 ((2^w - 1 : Nat) : Int) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_sshiftRight, taut_bv_mask_getLsbD w i (by omega),
             show ¬ (64 ≤ i) by omega, decide_false, Bool.not_false, Bool.true_and]
  by_cases hi : i < w
  · have h64 : s + i < 64 := by omega
    have hns : ¬ (s2 ≤ s + i) := by omega
    simp only [hi, h64, ite_true, BitVec.getLsbD_shiftLeft, hns, decide_true, decide_false,
               Bool.not_false, Bool.true_and, Bool.false_and, BitVec.getLsbD_zero]
    have hlt : s + i < s2 := by omega
    simp [hlt]
  · simp [hi]

theorem taut_bv_disjoint_hi0 (x : BitVec 64) (s2 w : Nat) (hw : w ≤ 63) (hdisj : w ≤ s2) :
    (x <<< s2) &&& BitVec.ofInt 64 ((2^w - 1 : Nat) : Int) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, taut_bv_mask_getLsbD w i hw]
  by_cases hi : i < w
  · have : ¬ (s2 ≤ i) := by omega
    simp [hi, this]
  · simp [hi]

theorem taut_bv_disjoint_lo (x : Int) (k s2 s w : Nat) (hk : k ≤ 63) (hsw : s + w ≤ 63)
    (hx : 0 ≤ x ∧ x < ((2^k : Nat) : Int)) (hdisj : s2 + k ≤ s) :
    ((BitVec.ofInt 64 x <<< s2).sshiftRight s) &&& BitVec.ofInt 64 ((2^w - 1 : Nat) : Int) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_sshiftRight, taut_bv_mask_getLsbD w i (by omega),
             show ¬ (64 ≤ i) by omega, decide_false, Bool.not_false, Bool.true_and]
  by_cases hi : i < w
  · have h64 : s + i < 64 := by omega
    simp only [hi, h64, ite_true, BitVec.getLsbD_shiftLeft]
    by_cases hge : s2 ≤ s + i
    · have hz := taut_bv_getLsbD_ofInt_zero x k (s + i - s2) hx hk (by omega)
      simp only [hz, decide_true, Bool.and_false, Bool.false_and, BitVec.getLsbD_zero]
    · simp [hge]
  · simp [hi]

theorem taut_bv_disjoint_lo0 (x : Int) (k s w : Nat) (hk : k ≤ 63) (hsw : s + w ≤ 63)
    (hx : 0 ≤ x ∧ x < ((2^k : Nat) : Int)) (hdisj : k ≤ s) :
    ((BitVec.ofInt 64 x).sshiftRight s) &&& BitVec.ofInt 64 ((2^w - 1 : Nat) : Int) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_sshiftRight, taut_bv_mask_getLsbD w i (by omega),
             show ¬ (64 ≤ i) by omega, decide_false, Bool.not_false, Bool.true_and]
  by_cases hi : i < w
  · have h64 : s + i < 64 := by omega
    have hz := taut_bv_getLsbD_ofInt_zero x k (s + i) hx hk (by omega)
    simp only [hi, h64, ite_true, hz, decide_true, Bool.false_and, BitVec.getLsbD_zero]
  · simp [hi]

theorem taut_bv_disjoint_lo_masked (x : BitVec 64) (k s2 s w : Nat)
    (hk : k ≤ 63) (hsw : s + w ≤ 63) (hdisj : s2 + k ≤ s) :
    (((x &&& BitVec.ofInt 64 ((2^k - 1 : Nat) : Int)) <<< s2).sshiftRight s) &&&
      BitVec.ofInt 64 ((2^w - 1 : Nat) : Int) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_sshiftRight, taut_bv_mask_getLsbD w i (by omega),
             show ¬ (64 ≤ i) by omega, decide_false, Bool.not_false, Bool.true_and]
  by_cases hi : i < w
  · have h64 : s + i < 64 := by omega
    simp only [hi, h64, ite_true, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, taut_bv_mask_getLsbD k _ hk]
    by_cases hge : s2 ≤ s + i
    · have : ¬ (s + i - s2 < k) := by omega
      simp [this]
    · simp [hge]
  · simp [hi]

theorem taut_bv_disjoint_lo_masked0 (x : BitVec 64) (k s w : Nat)
    (hk : k ≤ 63) (hsw : s + w ≤ 63) (hdisj : k ≤ s) :
    ((x &&& BitVec.ofInt 64 ((2^k - 1 : Nat) : Int)).sshiftRight s) &&&
      BitVec.ofInt 64 ((2^w - 1 : Nat) : Int) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_sshiftRight, taut_bv_mask_getLsbD w i (by omega),
             show ¬ (64 ≤ i) by omega, decide_false, Bool.not_false, Bool.true_and]
  by_cases hi : i < w
  · have h64 : s + i < 64 := by omega
    simp only [hi, h64, ite_true, taut_bv_mask_getLsbD k _ hk]
    have : ¬ (s + i < k) := by omega
    simp [this]
  · simp [hi]

theorem taut_bv_extract_self (x : Int) (s w : Nat) (hsw : s + w ≤ 63)
    (hx : 0 ≤ x ∧ x < ((2^w : Nat) : Int)) :
    ((BitVec.ofInt 64 x <<< s).sshiftRight s) &&& BitVec.ofInt 64 ((2^w - 1 : Nat) : Int) = BitVec.ofInt 64 x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_sshiftRight, taut_bv_mask_getLsbD w i (by omega),
             show ¬ (64 ≤ i) by omega, decide_false, Bool.not_false, Bool.true_and]
  by_cases hi : i < w
  · have h64 : s + i < 64 := by omega
    have hlt : ¬ (s + i < s) := by omega
    simp only [hi, h64, ite_true, BitVec.getLsbD_shiftLeft, hlt, decide_true, decide_false,
               Bool.not_false, Bool.true_and, Bool.and_true, Nat.add_sub_cancel_left]
  · have hz := taut_bv_getLsbD_ofInt_zero x w i hx (by omega) (by omega)
    simp only [hi, decide_false, Bool.and_false, hz]

theorem taut_bv_extract_self0 (x : Int) (w : Nat) (hw : w ≤ 63)
    (hx : 0 ≤ x ∧ x < ((2^w : Nat) : Int)) :
    BitVec.ofInt 64 x &&& BitVec.ofInt 64 ((2^w - 1 : Nat) : Int) = BitVec.ofInt 64 x := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, taut_bv_mask_getLsbD w i hw]
  by_cases hi : i < w
  · simp [hi]
  · have hz := taut_bv_getLsbD_ofInt_zero x w i hx hw (by omega)
    simp only [hi, decide_false, Bool.and_false, hz]

theorem taut_bv_extract_masked (x : BitVec 64) (s w : Nat) (hsw : s + w ≤ 63) :
    (((x &&& BitVec.ofInt 64 ((2^w - 1 : Nat) : Int)) <<< s).sshiftRight s) &&&
      BitVec.ofInt 64 ((2^w - 1 : Nat) : Int) =
      x &&& BitVec.ofInt 64 ((2^w - 1 : Nat) : Int) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_sshiftRight, taut_bv_mask_getLsbD w i (by omega),
             show ¬ (64 ≤ i) by omega, decide_false, Bool.not_false, Bool.true_and]
  by_cases hi : i < w
  · have h64 : s + i < 64 := by omega
    have hlt : ¬ (s + i < s) := by omega
    simp only [hi, h64, ite_true, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, hlt,
               decide_true, decide_false, Bool.not_false, Bool.true_and, Nat.add_sub_cancel_left,
               taut_bv_mask_getLsbD w i (by omega), Bool.and_true]
  · simp [hi]

theorem taut_bv_extract_masked_self (x : Int) (s w : Nat) (hsw : s + w ≤ 63)
    (hx : 0 ≤ x ∧ x < ((2^w : Nat) : Int)) :
    (((BitVec.ofInt 64 x &&& BitVec.ofInt 64 ((2^w - 1 : Nat) : Int)) <<< s).sshiftRight s) &&&
      BitVec.ofInt 64 ((2^w - 1 : Nat) : Int) = BitVec.ofInt 64 x := by
  rw [taut_bv_extract_masked (BitVec.ofInt 64 x) s w hsw]
  exact taut_bv_extract_self0 x w (by omega) hx

theorem tautBand_mask_bounds (x : Int) (k : Nat) (hk : k ≤ 62) :
    0 ≤ tautBand x ((2^k - 1 : Nat) : Int) ∧ tautBand x ((2^k - 1 : Nat) : Int) ≤ ((2^k - 1 : Nat) : Int) := by
  dsimp only [tautBand]
  have hpow : 2^k ≤ 2^62 := Nat.pow_le_pow_right (by omega) hk
  have hpos : 1 ≤ 2^k := Nat.one_le_two_pow
  have hlt : (BitVec.ofInt 64 x &&& BitVec.ofInt 64 ((2^k - 1 : Nat) : Int)).toNat < 2^k := by
    rw [BitVec.toNat_and, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
    have hmod : (((2^k - 1 : Nat) : Int) % ((2^64 : Nat) : Int)).toNat = 2^k - 1 := by omega
    rw [hmod]
    exact Nat.and_lt_two_pow _ (by omega)
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> omega

theorem tautPack_hi_lo (tag payload : Int) (s w : Nat)
    (hs : s + w ≤ 63) (hw : 1 ≤ w)
    (ht : 0 ≤ tag ∧ tag ≤ ((2^w - 1 : Nat) : Int))
    (hp : 0 ≤ payload ∧ payload ≤ ((2^s - 1 : Nat) : Int)) :
    let res := tautBor (tautShl tag (s : Int)) payload
    tautBand (tautShr res (s : Int)) ((2^w - 1 : Nat) : Int) = tag ∧
    tautBand res ((2^s - 1 : Nat) : Int) = payload := by
  have h1w : 1 ≤ 2^w := Nat.one_le_two_pow
  have h1s : 1 ≤ 2^s := Nat.one_le_two_pow
  have h63w : 2^w ≤ 2^63 := Nat.pow_le_pow_right (by omega) (by omega)
  have h63s : 2^s ≤ 2^63 := Nat.pow_le_pow_right (by omega) (by omega)
  dsimp only
  constructor
  · apply taut_bv_band_eq_int _ _ _ (by omega)
    simp only [taut_bv_ofInt_shr, taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_extract_or]
    rw [show ((s : Int)).toNat = s from Int.toNat_natCast s,
        taut_bv_extract_self tag s w hs (by omega),
        taut_bv_disjoint_lo0 payload s s w (by omega) (by omega) (by omega) (by omega)]
    exact BitVec.or_zero
  · apply taut_bv_band_eq_int _ _ _ (by omega)
    simp only [taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_and_or]
    rw [show ((s : Int)).toNat = s from Int.toNat_natCast s,
        taut_bv_disjoint_hi0 (BitVec.ofInt 64 tag) s s (by omega) (by omega),
        taut_bv_extract_self0 payload s (by omega) (by omega)]
    exact BitVec.zero_or

theorem tautPack_shr_hi_lo (tag payload : Int) (s w : Nat)
    (hs : s + w ≤ 63) (hw : 1 ≤ w)
    (ht : 0 ≤ tag ∧ tag ≤ ((2^w - 1 : Nat) : Int))
    (hp : 0 ≤ payload ∧ payload ≤ ((2^s - 1 : Nat) : Int)) :
    tautShr (tautBor (tautShl tag (s : Int)) payload) (s : Int) = tag := by
  have h1w : 1 ≤ 2^w := Nat.one_le_two_pow
  have h1s : 1 ≤ 2^s := Nat.one_le_two_pow
  have h63w : 2^w ≤ 2^63 := Nat.pow_le_pow_right (by omega) (by omega)
  apply taut_bv_shr_eq_int _ _ _ (by omega)
  simp only [taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_shr_or]
  rw [show ((s : Int)).toNat = s from Int.toNat_natCast s]
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_sshiftRight,
             show ¬ (64 ≤ i) by omega, decide_false, Bool.not_false, Bool.true_and]
  have hp_msb : (BitVec.ofInt 64 payload).msb = false := by
    rw [BitVec.msb_eq_getLsbD_last]
    exact taut_bv_getLsbD_ofInt_zero payload s 63 (by omega) (by omega) (by omega)
  have ht_msb : (BitVec.ofInt 64 tag <<< s).msb = false := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft]
    by_cases hlt : 63 < s
    · simp [hlt]
    · have hz := taut_bv_getLsbD_ofInt_zero tag w (63 - s) (by omega) (by omega) (by omega)
      simp [hlt, hz]
  split
  · next h64 =>
    have hpz := taut_bv_getLsbD_ofInt_zero payload s (s + i) (by omega) (by omega) (by omega)
    rw [hpz, Bool.or_false, BitVec.getLsbD_shiftLeft]
    have hlt : ¬ (s + i < s) := by omega
    simp only [h64, hlt, decide_true, decide_false, Bool.not_false, Bool.true_and, Nat.add_sub_cancel_left]
  · next hge =>
    rw [hp_msb, ht_msb, Bool.or_false]
    exact (taut_bv_getLsbD_ofInt_zero tag w i (by omega) (by omega) (by omega)).symm

"#;
