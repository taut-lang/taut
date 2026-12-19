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

pub(super) const LEAN4_SLICE_SET_PRELUDE: &str = r#"-- Taut Sequential Slice Update Prelude (pure Lean 4 kernel, zero Mathlib)
def tautSet (xs : List α) (i : Int) (v : α) : List α :=
  if i < 0 then xs else xs.set i.toNat v

theorem tautSet_length (xs : List α) (i : Int) (v : α) :
    (tautSet xs i v).length = xs.length := by
  unfold tautSet; split <;> simp

theorem tautIdx_tautSet_eq [Inhabited α] (xs : List α) (i : Int) (v : α)
    (h0 : 0 ≤ i) (hlt : i < (xs.length : Int)) :
    tautIdx (tautSet xs i v) i = v := by
  unfold tautSet tautIdx
  have hnn : ¬ (i < 0) := by omega
  have hnat : i.toNat < xs.length := by omega
  simp [hnn, List.getD_eq_getElem?_getD, List.getElem?_set_self hnat]

theorem tautIdx_tautSet_ne [Inhabited α] (xs : List α) (i j : Int) (v : α)
    (h0i : 0 ≤ i) (h0j : 0 ≤ j) (hne : j ≠ i) :
    tautIdx (tautSet xs i v) j = tautIdx xs j := by
  unfold tautSet tautIdx
  have hni : ¬ (i < 0) := by omega
  have hnj : ¬ (j < 0) := by omega
  have hnat : i.toNat ≠ j.toNat := by omega
  simp [hni, hnj, List.getD_eq_getElem?_getD, List.getElem?_set_ne hnat]

def tautListView (xs : List α) : List α := xs

theorem tautIdx_append_left [Inhabited α] (xs : List α) (v : α) (k : Int)
    (h0 : 0 ≤ k) (hlt : k < (xs.length : Int)) :
    tautIdx (xs ++ [v]) k = tautIdx xs k := by
  unfold tautIdx
  have hnn : ¬ (k < 0) := by omega
  have hnat : k.toNat < xs.length := by omega
  simp [hnn, List.getD_eq_getElem?_getD, List.getElem?_append_left hnat]

theorem tautIdx_append_self [Inhabited α] (xs : List α) (v : α) :
    tautIdx (xs ++ [v]) (xs.length : Int) = v := by
  unfold tautIdx
  have hnn : ¬ ((xs.length : Int) < 0) := by omega
  simp [hnn, List.getD_eq_getElem?_getD]

theorem tautIdx_append_eq [Inhabited α] (xs : List α) (v : α) (k : Int)
    (heq : k = (xs.length : Int)) :
    tautIdx (xs ++ [v]) k = v := by
  subst heq
  exact tautIdx_append_self xs v

"#;

pub(super) const LEAN4_BITWISE_PRELUDE: &str = r#"-- Taut 64-bit Two's-Complement Bitwise Prelude (0 sorry, 0 Mathlib, pure Lean 4 kernel)
def tautBand (a b : Int) : Int := (BitVec.ofInt 64 a &&& BitVec.ofInt 64 b).toInt
def tautBor  (a b : Int) : Int := (BitVec.ofInt 64 a ||| BitVec.ofInt 64 b).toInt
def tautBxor (a b : Int) : Int := (BitVec.ofInt 64 a ^^^ BitVec.ofInt 64 b).toInt
def tautShl  (a b : Int) : Int := (BitVec.ofInt 64 a <<< b.toNat).toInt
def tautShr  (a b : Int) : Int := ((BitVec.ofInt 64 a).sshiftRight b.toNat).toInt
def tautUshr (a b : Int) : Int := ((BitVec.ofInt 64 a).ushiftRight b.toNat).toInt
def tautShr32  (a b : Int) : Int := ((BitVec.ofInt 32 a).sshiftRight b.toNat).toInt
def tautUshr32 (a b : Int) : Int := (((BitVec.ofInt 32 a).ushiftRight b.toNat).toNat : Int)

theorem taut_ushr32_bounds (a s : Int) (hs0 : 0 ≤ s) (hs : s ≤ 32) :
    0 ≤ tautUshr32 a s ∧ tautUshr32 a s < ((2 ^ (32 - s.toNat) : Nat) : Int) := by
  dsimp only [tautUshr32]
  have hlt : (BitVec.ofInt 32 a).toNat < 2 ^ 32 := (BitVec.ofInt 32 a).isLt
  have hto : ((BitVec.ofInt 32 a).ushiftRight s.toNat).toNat = (BitVec.ofInt 32 a).toNat / 2 ^ s.toNat := by
    change (BitVec.ofInt 32 a >>> s.toNat).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ 32 = 2 ^ (32 - s.toNat) * 2 ^ s.toNat := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have hdiv : (BitVec.ofInt 32 a).toNat / 2 ^ s.toNat < 2 ^ (32 - s.toNat) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    omega
  rw [hto]
  omega

theorem taut_shr32_bounds (a s : Int) (hs0 : 0 ≤ s) (hs : s ≤ 31) :
    -((2 ^ (31 - s.toNat) : Nat) : Int) ≤ tautShr32 a s ∧
    tautShr32 a s < ((2 ^ (31 - s.toNat) : Nat) : Int) := by
  dsimp only [tautShr32]
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  have hlo : -((2 ^ 31 : Nat) : Int) ≤ (BitVec.ofInt 32 a).toInt := BitVec.le_toInt _
  have hhi : (BitVec.ofInt 32 a).toInt < ((2 ^ 31 : Nat) : Int) := BitVec.toInt_lt
  have hpow : (2 ^ 31 : Nat) = 2 ^ (31 - s.toNat) * 2 ^ s.toNat := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have hpos : (0 : Int) < ((2 ^ s.toNat : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos _)
  have hpow_i : ((2 ^ 31 : Nat) : Int) = ((2 ^ (31 - s.toNat) : Nat) : Int) * ((2 ^ s.toNat : Nat) : Int) := by
    exact_mod_cast hpow
  constructor
  · exact Int.le_ediv_of_mul_le hpos (by rw [Int.neg_mul, ← hpow_i]; exact hlo)
  · exact Int.ediv_lt_of_lt_mul hpos (by rw [← hpow_i]; exact hhi)

theorem taut_ushr64_bounds (a s : Int) (hs1 : 1 ≤ s) (hs : s ≤ 64) :
    0 ≤ tautUshr a s ∧ tautUshr a s < ((2 ^ (64 - s.toNat) : Nat) : Int) := by
  dsimp only [tautUshr]
  rw [BitVec.toInt_eq_toNat_cond]
  have hlt : (BitVec.ofInt 64 a).toNat < 2 ^ 64 := (BitVec.ofInt 64 a).isLt
  have hto : ((BitVec.ofInt 64 a).ushiftRight s.toNat).toNat = (BitVec.ofInt 64 a).toNat / 2 ^ s.toNat := by
    change (BitVec.ofInt 64 a >>> s.toNat).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ 64 = 2 ^ (64 - s.toNat) * 2 ^ s.toNat := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have hdiv : (BitVec.ofInt 64 a).toNat / 2 ^ s.toNat < 2 ^ (64 - s.toNat) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    omega
  have hhalf : 2 ^ (64 - s.toNat) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [hto]
  split <;> omega

theorem taut_shr64_bounds (a s : Int) (hs0 : 0 ≤ s) (hs : s ≤ 63) :
    -((2 ^ (63 - s.toNat) : Nat) : Int) ≤ tautShr a s ∧
    tautShr a s < ((2 ^ (63 - s.toNat) : Nat) : Int) := by
  dsimp only [tautShr]
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  have hlo : -((2 ^ 63 : Nat) : Int) ≤ (BitVec.ofInt 64 a).toInt := BitVec.le_toInt _
  have hhi : (BitVec.ofInt 64 a).toInt < ((2 ^ 63 : Nat) : Int) := BitVec.toInt_lt
  have hpow : (2 ^ 63 : Nat) = 2 ^ (63 - s.toNat) * 2 ^ s.toNat := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have hpos : (0 : Int) < ((2 ^ s.toNat : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos _)
  have hpow_i : ((2 ^ 63 : Nat) : Int) = ((2 ^ (63 - s.toNat) : Nat) : Int) * ((2 ^ s.toNat : Nat) : Int) := by
    exact_mod_cast hpow
  constructor
  · exact Int.le_ediv_of_mul_le hpos (by rw [Int.neg_mul, ← hpow_i]; exact hlo)
  · exact Int.ediv_lt_of_lt_mul hpos (by rw [← hpow_i]; exact hhi)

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
theorem taut_bv_ofInt_ushr (a b : Int) :
    BitVec.ofInt 64 (tautUshr a b) = (BitVec.ofInt 64 a).ushiftRight b.toNat := BitVec.ofInt_toInt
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

theorem taut_bv_ushr_eq_int (a s b : Int)
    (hb : 0 ≤ b ∧ b < ((2^63 : Nat) : Int))
    (h : (BitVec.ofInt 64 a).ushiftRight s.toNat = BitVec.ofInt 64 b) :
    tautUshr a s = b := by
  dsimp only [tautUshr]; rw [h]; exact taut_ofInt_toInt_nonneg b hb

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

theorem tautBor_shl_mask_bounds (hi lo : Int) (s w : Nat) (hsw : s + w ≤ 62)
    (hhi : 0 ≤ hi ∧ hi ≤ ((2^w - 1 : Nat) : Int))
    (hlo : 0 ≤ lo ∧ lo ≤ ((2^s - 1 : Nat) : Int)) :
    0 ≤ tautBor (tautShl hi (s : Int)) lo ∧ tautBor (tautShl hi (s : Int)) lo ≤ ((2^(s + w) - 1 : Nat) : Int) := by
  dsimp only [tautBor]
  rw [taut_bv_ofInt_shl, show ((s : Int)).toNat = s from Int.toNat_natCast s]
  have hpow : 2^(s + w) ≤ 2^62 := Nat.pow_le_pow_right (by omega) hsw
  have h1sw : 1 ≤ 2^(s + w) := Nat.one_le_two_pow
  have h1w : 1 ≤ 2^w := Nat.one_le_two_pow
  have h1s : 1 ≤ 2^s := Nat.one_le_two_pow
  have hlt : (BitVec.ofInt 64 hi <<< s ||| BitVec.ofInt 64 lo).toNat < 2^(s + w) := by
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
    have hm1 : (hi % ((2^64 : Nat) : Int)).toNat = hi.toNat := by
      have : 2^w ≤ 2^62 := Nat.pow_le_pow_right (by omega) (by omega); omega
    have hm2 : (lo % ((2^64 : Nat) : Int)).toNat = lo.toNat := by
      have : 2^s ≤ 2^62 := Nat.pow_le_pow_right (by omega) (by omega); omega
    rw [hm1, hm2, Nat.shiftLeft_eq]
    have hmul : hi.toNat * 2^s < 2^(s + w) := by
      rw [Nat.pow_add, Nat.mul_comm (2^s)]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos s)
    have hmod : hi.toNat * 2^s % 2^64 = hi.toNat * 2^s := Nat.mod_eq_of_lt (by omega)
    have h2s : 2^s ≤ 2^(s + w) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [hmod]
    exact Nat.or_lt_two_pow hmul (by omega)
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

pub(super) const LEAN4_BYTES_PRELUDE: &str = r#"-- Taut Bytes Endian Read/Write Algebraic Prelude (0 sorry, 0 Mathlib, pure Lean 4 kernel)
def bytesLen (b : Bytes) : Int := Int.ofNat b.length
def bytesGetByte (b : Bytes) (i : Nat) : Nat := (b.getD i 0).toNat

theorem bytesGetByte_set_eq (b : Bytes) (i : Nat) (v : UInt8) (hi : i < b.length) :
    bytesGetByte (b.set i v) i = v.toNat := by
  unfold bytesGetByte
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]

theorem bytesGetByte_set_ne (b : Bytes) (i j : Nat) (v : UInt8) (hne : i ≠ j) :
    bytesGetByte (b.set i v) j = bytesGetByte b j := by
  unfold bytesGetByte
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

theorem bytes_tautBand_eq_emod (x : Int) (k : Nat) (hk : k ≤ 62) :
    tautBand x ((2^k - 1 : Nat) : Int) = x % ((2^k : Nat) : Int) := by
  unfold tautBand
  have h1 : 1 ≤ 2^k := Nat.one_le_two_pow
  have h62 : 2^k ≤ 2^62 := Nat.pow_le_pow_right (by omega) hk
  have hm_mod : (((2^k - 1 : Nat) : Int) % ((2^64 : Nat) : Int)).toNat = 2^k - 1 := by omega
  have hand : (BitVec.ofInt 64 x &&& BitVec.ofInt 64 ((2^k - 1 : Nat) : Int)).toNat = (x % ((2^k : Nat) : Int)).toNat := by
    rw [BitVec.toNat_and, BitVec.toNat_ofInt, BitVec.toNat_ofInt, hm_mod, Nat.and_two_pow_sub_one_eq_mod]
    have hdvd : ((2^k : Nat) : Int) ∣ ((2^64 : Nat) : Int) :=
      Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 (by omega))
    have hnn : 0 ≤ x % ((2^64 : Nat) : Int) := Int.emod_nonneg x (by omega)
    have hmod_eq : (x % ((2^64 : Nat) : Int)) % ((2^k : Nat) : Int) = x % ((2^k : Nat) : Int) :=
      Int.emod_emod_of_dvd x hdvd
    have hcast : ((x % ((2^64 : Nat) : Int)).toNat % 2^k : Nat) =
        (((x % ((2^64 : Nat) : Int)) % ((2^k : Nat) : Int))).toNat := by
      have h1' : ((((x % ((2^64 : Nat) : Int)).toNat % 2^k : Nat) : Int)) =
          ((x % ((2^64 : Nat) : Int)) % ((2^k : Nat) : Int)) := by
        rw [Int.natCast_emod, Int.toNat_of_nonneg hnn]
      omega
    rw [hcast, hmod_eq]
  rw [BitVec.toInt_eq_toNat_cond, hand]
  have hlt : (x % ((2^k : Nat) : Int)).toNat < 2^k := by
    have := Int.emod_lt_of_pos x (show (0 : Int) < ((2^k : Nat) : Int) by omega)
    have := Int.emod_nonneg x (show ((2^k : Nat) : Int) ≠ 0 by omega)
    omega
  split <;> omega

theorem bytes_uint8_toNat_ofNat (n : Nat) : (UInt8.ofNat n).toNat = n % 256 :=
  UInt8.toNat_ofNat'

def bytesWriteU16Le (b : Bytes) (off : Int) (x : Int) : Bytes :=
  if 0 ≤ off ∧ off + 2 ≤ Int.ofNat b.length then
    let i := off.toNat
    let u := (x % ((2^16 : Nat) : Int)).toNat
    let b0 := UInt8.ofNat (u % 256)
    let b1 := UInt8.ofNat ((u / 256) % 256)
    (b.set i b0).set (i + 1) b1
  else b

def bytesReadU16Le (b : Bytes) (off : Int) : Int :=
  if 0 ≤ off ∧ off + 2 ≤ Int.ofNat b.length then
    let i := off.toNat
    Int.ofNat (bytesGetByte b i + 256 * bytesGetByte b (i + 1))
  else 0

def bytesWriteU32Le (b : Bytes) (off : Int) (x : Int) : Bytes :=
  if 0 ≤ off ∧ off + 4 ≤ Int.ofNat b.length then
    let i := off.toNat
    let u := (x % ((2^32 : Nat) : Int)).toNat
    let b0 := UInt8.ofNat (u % 256)
    let b1 := UInt8.ofNat ((u / 256) % 256)
    let b2 := UInt8.ofNat ((u / 65536) % 256)
    let b3 := UInt8.ofNat ((u / 16777216) % 256)
    (((b.set i b0).set (i + 1) b1).set (i + 2) b2).set (i + 3) b3
  else b

def bytesReadU32Le (b : Bytes) (off : Int) : Int :=
  if 0 ≤ off ∧ off + 4 ≤ Int.ofNat b.length then
    let i := off.toNat
    Int.ofNat (bytesGetByte b i + 256 * (bytesGetByte b (i + 1) + 256 * (bytesGetByte b (i + 2) + 256 * bytesGetByte b (i + 3))))
  else 0

def bytesWriteU64Le (b : Bytes) (off : Int) (x : Int) : Bytes :=
  if 0 ≤ off ∧ off + 8 ≤ Int.ofNat b.length then
    let i := off.toNat
    let u := (x % ((2^64 : Nat) : Int)).toNat
    let b0 := UInt8.ofNat (u % 256)
    let b1 := UInt8.ofNat ((u / 256) % 256)
    let b2 := UInt8.ofNat ((u / 65536) % 256)
    let b3 := UInt8.ofNat ((u / 16777216) % 256)
    let b4 := UInt8.ofNat ((u / 4294967296) % 256)
    let b5 := UInt8.ofNat ((u / 1099511627776) % 256)
    let b6 := UInt8.ofNat ((u / 281474976710656) % 256)
    let b7 := UInt8.ofNat ((u / 72057594037927936) % 256)
    (((((((b.set i b0).set (i + 1) b1).set (i + 2) b2).set (i + 3) b3).set (i + 4) b4).set (i + 5) b5).set (i + 6) b6).set (i + 7) b7
  else b

def bytesReadU64Le (b : Bytes) (off : Int) : Int :=
  if 0 ≤ off ∧ off + 8 ≤ Int.ofNat b.length then
    let i := off.toNat
    Int.ofNat (bytesGetByte b i + 256 * (bytesGetByte b (i + 1) + 256 * (bytesGetByte b (i + 2) + 256 * (bytesGetByte b (i + 3) + 256 * (bytesGetByte b (i + 4) + 256 * (bytesGetByte b (i + 5) + 256 * (bytesGetByte b (i + 6) + 256 * bytesGetByte b (i + 7))))))))
  else 0

theorem bytesWriteU16Le_length (b : Bytes) (off x : Int) :
    (bytesWriteU16Le b off x).length = b.length := by
  unfold bytesWriteU16Le; split <;> simp [List.length_set]

theorem bytesWriteU32Le_length (b : Bytes) (off x : Int) :
    (bytesWriteU32Le b off x).length = b.length := by
  unfold bytesWriteU32Le; split <;> simp [List.length_set]

theorem bytesWriteU64Le_length (b : Bytes) (off x : Int) :
    (bytesWriteU64Le b off x).length = b.length := by
  unfold bytesWriteU64Le; split <;> simp [List.length_set]

theorem bytesLen_writeU16Le (b : Bytes) (off x : Int) :
    bytesLen (bytesWriteU16Le b off x) = bytesLen b := by
  unfold bytesLen; rw [bytesWriteU16Le_length]

theorem bytesLen_writeU32Le (b : Bytes) (off x : Int) :
    bytesLen (bytesWriteU32Le b off x) = bytesLen b := by
  unfold bytesLen; rw [bytesWriteU32Le_length]

theorem bytesLen_writeU64Le (b : Bytes) (off x : Int) :
    bytesLen (bytesWriteU64Le b off x) = bytesLen b := by
  unfold bytesLen; rw [bytesWriteU64Le_length]

theorem bytesReadU16Le_write_same (b : Bytes) (off x : Int)
    (hlo : 0 ≤ off) (hhi : off + 2 ≤ Int.ofNat b.length) :
    bytesReadU16Le (bytesWriteU16Le b off x) off = x % ((2^16 : Nat) : Int) := by
  unfold bytesReadU16Le bytesWriteU16Le
  have hcond : 0 ≤ off ∧ off + 2 ≤ Int.ofNat b.length := ⟨hlo, hhi⟩
  simp only [hcond, and_self, ↓reduceIte, List.length_set]
  have hlen : off.toNat + 2 ≤ b.length := by simp only [Int.ofNat_eq_natCast] at hhi; omega
  rw [bytesGetByte_set_ne _ _ _ _ (by omega), bytesGetByte_set_eq _ _ _ (by omega),
      bytesGetByte_set_eq _ _ _ (by simp [List.length_set]; omega)]
  simp only [bytes_uint8_toNat_ofNat, Int.ofNat_eq_natCast]
  omega

theorem bytesReadU16Le_write_same_mask (b : Bytes) (off x : Int)
    (hlo : 0 ≤ off) (hhi : off + 2 ≤ Int.ofNat b.length) :
    bytesReadU16Le (bytesWriteU16Le b off x) off = tautBand x 65535 := by
  rw [bytesReadU16Le_write_same b off x hlo hhi]
  exact (bytes_tautBand_eq_emod x 16 (by omega)).symm

theorem bytesReadU16Le_write_same_bounded (b : Bytes) (off x : Int)
    (hlo : 0 ≤ off) (hhi : off + 2 ≤ Int.ofNat b.length)
    (hx : 0 ≤ x ∧ x < ((2^16 : Nat) : Int)) :
    bytesReadU16Le (bytesWriteU16Le b off x) off = x := by
  rw [bytesReadU16Le_write_same b off x hlo hhi]; omega

theorem bytesReadU32Le_write_same (b : Bytes) (off x : Int)
    (hlo : 0 ≤ off) (hhi : off + 4 ≤ Int.ofNat b.length) :
    bytesReadU32Le (bytesWriteU32Le b off x) off = x % ((2^32 : Nat) : Int) := by
  unfold bytesReadU32Le bytesWriteU32Le
  have hcond : 0 ≤ off ∧ off + 4 ≤ Int.ofNat b.length := ⟨hlo, hhi⟩
  simp only [hcond, and_self, ↓reduceIte, List.length_set]
  have hlen : off.toNat + 4 ≤ b.length := by simp only [Int.ofNat_eq_natCast] at hhi; omega
  rw [bytesGetByte_set_ne _ _ _ _ (by omega), bytesGetByte_set_ne _ _ _ _ (by omega),
      bytesGetByte_set_ne _ _ _ _ (by omega), bytesGetByte_set_eq _ _ _ (by omega),
      bytesGetByte_set_ne _ _ _ _ (by omega), bytesGetByte_set_ne _ _ _ _ (by omega),
      bytesGetByte_set_eq _ _ _ (by simp [List.length_set]; omega),
      bytesGetByte_set_ne _ _ _ _ (by omega),
      bytesGetByte_set_eq _ _ _ (by simp [List.length_set]; omega),
      bytesGetByte_set_eq _ _ _ (by simp [List.length_set]; omega)]
  simp only [bytes_uint8_toNat_ofNat, Int.ofNat_eq_natCast]
  omega

theorem bytesReadU32Le_write_same_mask (b : Bytes) (off x : Int)
    (hlo : 0 ≤ off) (hhi : off + 4 ≤ Int.ofNat b.length) :
    bytesReadU32Le (bytesWriteU32Le b off x) off = tautBand x 4294967295 := by
  rw [bytesReadU32Le_write_same b off x hlo hhi]
  exact (bytes_tautBand_eq_emod x 32 (by omega)).symm

theorem bytesReadU32Le_write_same_bounded (b : Bytes) (off x : Int)
    (hlo : 0 ≤ off) (hhi : off + 4 ≤ Int.ofNat b.length)
    (hx : 0 ≤ x ∧ x < ((2^32 : Nat) : Int)) :
    bytesReadU32Le (bytesWriteU32Le b off x) off = x := by
  rw [bytesReadU32Le_write_same b off x hlo hhi]; omega

theorem bytesReadU64Le_write_same (b : Bytes) (off x : Int)
    (hlo : 0 ≤ off) (hhi : off + 8 ≤ Int.ofNat b.length) :
    bytesReadU64Le (bytesWriteU64Le b off x) off = x % ((2^64 : Nat) : Int) := by
  unfold bytesReadU64Le bytesWriteU64Le
  have hcond : 0 ≤ off ∧ off + 8 ≤ Int.ofNat b.length := ⟨hlo, hhi⟩
  simp only [hcond, and_self, ↓reduceIte, List.length_set]
  have hlen : off.toNat + 8 ≤ b.length := by simp only [Int.ofNat_eq_natCast] at hhi; omega
  rw [bytesGetByte_set_ne _ _ _ _ (by omega), bytesGetByte_set_ne _ _ _ _ (by omega),
      bytesGetByte_set_ne _ _ _ _ (by omega), bytesGetByte_set_ne _ _ _ _ (by omega),
      bytesGetByte_set_ne _ _ _ _ (by omega), bytesGetByte_set_ne _ _ _ _ (by omega),
      bytesGetByte_set_ne _ _ _ _ (by omega), bytesGetByte_set_eq _ _ _ (by omega),
      bytesGetByte_set_ne _ _ _ _ (by omega), bytesGetByte_set_ne _ _ _ _ (by omega),
      bytesGetByte_set_ne _ _ _ _ (by omega), bytesGetByte_set_ne _ _ _ _ (by omega),
      bytesGetByte_set_ne _ _ _ _ (by omega), bytesGetByte_set_ne _ _ _ _ (by omega),
      bytesGetByte_set_eq _ _ _ (by simp [List.length_set]; omega),
      bytesGetByte_set_ne _ _ _ _ (by omega), bytesGetByte_set_ne _ _ _ _ (by omega),
      bytesGetByte_set_ne _ _ _ _ (by omega), bytesGetByte_set_ne _ _ _ _ (by omega),
      bytesGetByte_set_ne _ _ _ _ (by omega),
      bytesGetByte_set_eq _ _ _ (by simp [List.length_set]; omega),
      bytesGetByte_set_ne _ _ _ _ (by omega), bytesGetByte_set_ne _ _ _ _ (by omega),
      bytesGetByte_set_ne _ _ _ _ (by omega), bytesGetByte_set_ne _ _ _ _ (by omega),
      bytesGetByte_set_eq _ _ _ (by simp [List.length_set]; omega),
      bytesGetByte_set_ne _ _ _ _ (by omega), bytesGetByte_set_ne _ _ _ _ (by omega),
      bytesGetByte_set_ne _ _ _ _ (by omega),
      bytesGetByte_set_eq _ _ _ (by simp [List.length_set]; omega),
      bytesGetByte_set_ne _ _ _ _ (by omega), bytesGetByte_set_ne _ _ _ _ (by omega),
      bytesGetByte_set_eq _ _ _ (by simp [List.length_set]; omega),
      bytesGetByte_set_ne _ _ _ _ (by omega),
      bytesGetByte_set_eq _ _ _ (by simp [List.length_set]; omega),
      bytesGetByte_set_eq _ _ _ (by simp [List.length_set]; omega)]
  simp only [bytes_uint8_toNat_ofNat, Int.ofNat_eq_natCast]
  omega

theorem bytesReadU64Le_write_same_bounded (b : Bytes) (off x : Int)
    (hlo : 0 ≤ off) (hhi : off + 8 ≤ Int.ofNat b.length)
    (hx : 0 ≤ x ∧ x < ((2^64 : Nat) : Int)) :
    bytesReadU64Le (bytesWriteU64Le b off x) off = x := by
  rw [bytesReadU64Le_write_same b off x hlo hhi]; omega

theorem bytesGetByte_writeU16Le_disjoint (b : Bytes) (off1 x : Int) (j : Nat)
    (hdisj : (j : Int) < off1 ∨ off1 + 2 ≤ (j : Int)) :
    bytesGetByte (bytesWriteU16Le b off1 x) j = bytesGetByte b j := by
  unfold bytesWriteU16Le; split
  · next hc =>
    rw [bytesGetByte_set_ne _ _ _ _ (by omega), bytesGetByte_set_ne _ _ _ _ (by omega)]
  · rfl

theorem bytesGetByte_writeU32Le_disjoint (b : Bytes) (off1 x : Int) (j : Nat)
    (hdisj : (j : Int) < off1 ∨ off1 + 4 ≤ (j : Int)) :
    bytesGetByte (bytesWriteU32Le b off1 x) j = bytesGetByte b j := by
  unfold bytesWriteU32Le; split
  · next hc =>
    rw [bytesGetByte_set_ne _ _ _ _ (by omega), bytesGetByte_set_ne _ _ _ _ (by omega),
        bytesGetByte_set_ne _ _ _ _ (by omega), bytesGetByte_set_ne _ _ _ _ (by omega)]
  · rfl

theorem bytesGetByte_writeU64Le_disjoint (b : Bytes) (off1 x : Int) (j : Nat)
    (hdisj : (j : Int) < off1 ∨ off1 + 8 ≤ (j : Int)) :
    bytesGetByte (bytesWriteU64Le b off1 x) j = bytesGetByte b j := by
  unfold bytesWriteU64Le; split
  · next hc =>
    rw [bytesGetByte_set_ne _ _ _ _ (by omega), bytesGetByte_set_ne _ _ _ _ (by omega),
        bytesGetByte_set_ne _ _ _ _ (by omega), bytesGetByte_set_ne _ _ _ _ (by omega),
        bytesGetByte_set_ne _ _ _ _ (by omega), bytesGetByte_set_ne _ _ _ _ (by omega),
        bytesGetByte_set_ne _ _ _ _ (by omega), bytesGetByte_set_ne _ _ _ _ (by omega)]
  · rfl

theorem bytesReadU16Le_writeU16Le_disjoint (b : Bytes) (off1 off2 x : Int)
    (hdisj : off2 + 2 ≤ off1 ∨ off1 + 2 ≤ off2) :
    bytesReadU16Le (bytesWriteU16Le b off1 x) off2 = bytesReadU16Le b off2 := by
  unfold bytesReadU16Le
  simp only [bytesWriteU16Le_length]
  split
  · next hc =>
    rw [bytesGetByte_writeU16Le_disjoint b off1 x _ (by omega),
        bytesGetByte_writeU16Le_disjoint b off1 x _ (by omega)]
  · rfl

theorem bytesReadU32Le_writeU32Le_disjoint (b : Bytes) (off1 off2 x : Int)
    (hdisj : off2 + 4 ≤ off1 ∨ off1 + 4 ≤ off2) :
    bytesReadU32Le (bytesWriteU32Le b off1 x) off2 = bytesReadU32Le b off2 := by
  unfold bytesReadU32Le
  simp only [bytesWriteU32Le_length]
  split
  · next hc =>
    rw [bytesGetByte_writeU32Le_disjoint b off1 x _ (by omega),
        bytesGetByte_writeU32Le_disjoint b off1 x _ (by omega),
        bytesGetByte_writeU32Le_disjoint b off1 x _ (by omega),
        bytesGetByte_writeU32Le_disjoint b off1 x _ (by omega)]
  · rfl

theorem bytesReadU64Le_writeU64Le_disjoint (b : Bytes) (off1 off2 x : Int)
    (hdisj : off2 + 8 ≤ off1 ∨ off1 + 8 ≤ off2) :
    bytesReadU64Le (bytesWriteU64Le b off1 x) off2 = bytesReadU64Le b off2 := by
  unfold bytesReadU64Le
  simp only [bytesWriteU64Le_length]
  split
  · next hc =>
    rw [bytesGetByte_writeU64Le_disjoint b off1 x _ (by omega),
        bytesGetByte_writeU64Le_disjoint b off1 x _ (by omega),
        bytesGetByte_writeU64Le_disjoint b off1 x _ (by omega),
        bytesGetByte_writeU64Le_disjoint b off1 x _ (by omega),
        bytesGetByte_writeU64Le_disjoint b off1 x _ (by omega),
        bytesGetByte_writeU64Le_disjoint b off1 x _ (by omega),
        bytesGetByte_writeU64Le_disjoint b off1 x _ (by omega),
        bytesGetByte_writeU64Le_disjoint b off1 x _ (by omega)]
  · rfl

theorem bytesReadU16Le_writeU32Le_disjoint (b : Bytes) (off1 off2 x : Int)
    (hdisj : off2 + 2 ≤ off1 ∨ off1 + 4 ≤ off2) :
    bytesReadU16Le (bytesWriteU32Le b off1 x) off2 = bytesReadU16Le b off2 := by
  unfold bytesReadU16Le
  simp only [bytesWriteU32Le_length]
  split
  · next hc =>
    rw [bytesGetByte_writeU32Le_disjoint b off1 x _ (by omega),
        bytesGetByte_writeU32Le_disjoint b off1 x _ (by omega)]
  · rfl

theorem bytesReadU16Le_writeU64Le_disjoint (b : Bytes) (off1 off2 x : Int)
    (hdisj : off2 + 2 ≤ off1 ∨ off1 + 8 ≤ off2) :
    bytesReadU16Le (bytesWriteU64Le b off1 x) off2 = bytesReadU16Le b off2 := by
  unfold bytesReadU16Le
  simp only [bytesWriteU64Le_length]
  split
  · next hc =>
    rw [bytesGetByte_writeU64Le_disjoint b off1 x _ (by omega),
        bytesGetByte_writeU64Le_disjoint b off1 x _ (by omega)]
  · rfl

theorem bytesReadU32Le_writeU16Le_disjoint (b : Bytes) (off1 off2 x : Int)
    (hdisj : off2 + 4 ≤ off1 ∨ off1 + 2 ≤ off2) :
    bytesReadU32Le (bytesWriteU16Le b off1 x) off2 = bytesReadU32Le b off2 := by
  unfold bytesReadU32Le
  simp only [bytesWriteU16Le_length]
  split
  · next hc =>
    rw [bytesGetByte_writeU16Le_disjoint b off1 x _ (by omega),
        bytesGetByte_writeU16Le_disjoint b off1 x _ (by omega),
        bytesGetByte_writeU16Le_disjoint b off1 x _ (by omega),
        bytesGetByte_writeU16Le_disjoint b off1 x _ (by omega)]
  · rfl

theorem bytesReadU32Le_writeU64Le_disjoint (b : Bytes) (off1 off2 x : Int)
    (hdisj : off2 + 4 ≤ off1 ∨ off1 + 8 ≤ off2) :
    bytesReadU32Le (bytesWriteU64Le b off1 x) off2 = bytesReadU32Le b off2 := by
  unfold bytesReadU32Le
  simp only [bytesWriteU64Le_length]
  split
  · next hc =>
    rw [bytesGetByte_writeU64Le_disjoint b off1 x _ (by omega),
        bytesGetByte_writeU64Le_disjoint b off1 x _ (by omega),
        bytesGetByte_writeU64Le_disjoint b off1 x _ (by omega),
        bytesGetByte_writeU64Le_disjoint b off1 x _ (by omega)]
  · rfl

theorem bytesReadU64Le_writeU16Le_disjoint (b : Bytes) (off1 off2 x : Int)
    (hdisj : off2 + 8 ≤ off1 ∨ off1 + 2 ≤ off2) :
    bytesReadU64Le (bytesWriteU16Le b off1 x) off2 = bytesReadU64Le b off2 := by
  unfold bytesReadU64Le
  simp only [bytesWriteU16Le_length]
  split
  · next hc =>
    rw [bytesGetByte_writeU16Le_disjoint b off1 x _ (by omega),
        bytesGetByte_writeU16Le_disjoint b off1 x _ (by omega),
        bytesGetByte_writeU16Le_disjoint b off1 x _ (by omega),
        bytesGetByte_writeU16Le_disjoint b off1 x _ (by omega),
        bytesGetByte_writeU16Le_disjoint b off1 x _ (by omega),
        bytesGetByte_writeU16Le_disjoint b off1 x _ (by omega),
        bytesGetByte_writeU16Le_disjoint b off1 x _ (by omega),
        bytesGetByte_writeU16Le_disjoint b off1 x _ (by omega)]
  · rfl

theorem bytesReadU64Le_writeU32Le_disjoint (b : Bytes) (off1 off2 x : Int)
    (hdisj : off2 + 8 ≤ off1 ∨ off1 + 4 ≤ off2) :
    bytesReadU64Le (bytesWriteU32Le b off1 x) off2 = bytesReadU64Le b off2 := by
  unfold bytesReadU64Le
  simp only [bytesWriteU32Le_length]
  split
  · next hc =>
    rw [bytesGetByte_writeU32Le_disjoint b off1 x _ (by omega),
        bytesGetByte_writeU32Le_disjoint b off1 x _ (by omega),
        bytesGetByte_writeU32Le_disjoint b off1 x _ (by omega),
        bytesGetByte_writeU32Le_disjoint b off1 x _ (by omega),
        bytesGetByte_writeU32Le_disjoint b off1 x _ (by omega),
        bytesGetByte_writeU32Le_disjoint b off1 x _ (by omega),
        bytesGetByte_writeU32Le_disjoint b off1 x _ (by omega),
        bytesGetByte_writeU32Le_disjoint b off1 x _ (by omega)]
  · rfl

"#;

/// Zero-custom-axiom D-80 / Slice-1 typeclass & faithful IEEE-754 float-equality prelude emitted
/// conditionally whenever an exported Lean 4 spec uses `TautUnsignedInt`, `TautEq`, `TautOrd`,
/// `TautBounded`, or `tautFloat*`.
pub(super) const LEAN4_D80_PRELUDE: &str = r#"-- Taut D-80 & @verify.law Formal Typeclasses & Faithful IEEE-754 Float Equality (zero custom axioms)
class TautUnsignedInt (T : Type) extends LE T, LT T, OfNat T 0 where
  nonneg : ∀ (x : T), (0 : T) ≤ x

class TautEq (T : Type) where
  eq : T → T → Bool
  law_refl : ∀ (x : T), eq x x = true
  law_sym : ∀ (x y : T), eq x y = eq y x

class TautOrd (T : Type) extends TautEq T, LE T, LT T where
  cmp : T → T → Int
  law_cmp_eq : ∀ (x y : T), (cmp x y == 0) = TautEq.eq x y

class TautBounded (T : Type) [LE T] [LT T] where
  min_value : T
  max_value : T
  law_bounds : ∀ (x : T), min_value ≤ x ∧ x ≤ max_value

def tautFloatIsFinite (x : Float) : Prop :=
  x.isNaN = false ∧ x.isInf = false

def tautFloatEq (a b : Float) : Prop :=
  a.isNaN = false ∧ b.isNaN = false ∧
    (a = b ∨
      (a.toBits = 0x8000000000000000 ∧ b.toBits = 0) ∨
      (a.toBits = 0 ∧ b.toBits = 0x8000000000000000))

theorem tautFloatEq_refl_of_finite (x : Float) (h : tautFloatIsFinite x) : tautFloatEq x x :=
  ⟨h.1, h.1, Or.inl rfl⟩

theorem tautFloatEq_refl_of_non_nan (x : Float) (h : x.isNaN = false) : tautFloatEq x x :=
  ⟨h, h, Or.inl rfl⟩

def tautFloatEqb (a b : Float) : Bool :=
  !a.isNaN && !b.isNaN &&
    (a.toBits == b.toBits ||
      (a.toBits == 0x8000000000000000 && b.toBits == 0) ||
      (a.toBits == 0 && b.toBits == 0x8000000000000000))

theorem tautFloatEqb_refl_of_non_nan (x : Float) (h : x.isNaN = false) : tautFloatEqb x x = true := by
  simp [tautFloatEqb, h]

theorem tautFloatEqb_refl_of_finite (x : Float) (h : tautFloatIsFinite x) : tautFloatEqb x x = true :=
  tautFloatEqb_refl_of_non_nan x h.1

"#;

use super::{
    LeanRenderCtx, ResolvedTypeDomain, TypeDomainResolver, expr_is_lean_float, sanitize_lean_ident,
    subst_ident_in_expr,
};
use taut_syntax::*;

pub(super) fn tp_has_bound(f: &FnDecl, tp: &str, wanted: &str) -> bool {
    f.type_param_bounds.get(tp).is_some_and(|bs| {
        bs.iter().any(|b| {
            let s = b.rsplit('.').next().unwrap_or(b.as_str());
            s == wanted
        })
    })
}

pub(super) fn tp_has_unsigned_int_bound(f: &FnDecl, tp: &str) -> bool {
    tp_has_bound(f, tp, "UnsignedInt")
}

pub(super) fn append_d80_tp_class_binders(f: &FnDecl, out: &mut Vec<String>) {
    for tp in &f.type_params {
        let san = sanitize_lean_ident(tp);
        let has_uint = tp_has_unsigned_int_bound(f, tp);
        let has_ord = tp_has_bound(f, tp, "Ord");
        let has_eq = tp_has_bound(f, tp, "Eq");
        let has_bounded = tp_has_bound(f, tp, "Bounded");
        let has_other_ord_zero = f.type_param_bounds.get(tp).is_some_and(|bs| {
            bs.iter().any(|b| {
                matches!(
                    b.rsplit('.').next().unwrap_or(b.as_str()),
                    "PartialOrd" | "Zero" | "Numeric" | "Integer" | "Signed" | "SignedInt"
                )
            })
        });
        let mut has_le_lt = false;
        if has_uint {
            out.push(format!("[TautUnsignedInt {}]", san));
            has_le_lt = true;
        } else if has_ord {
            out.push(format!("[TautOrd {}]", san));
            has_le_lt = true;
        } else {
            if has_eq {
                out.push(format!("[TautEq {}]", san));
            }
            if has_other_ord_zero {
                out.push(format!("[LE {}] [LT {}] [OfNat {} 0]", san, san, san));
                has_le_lt = true;
            }
        }
        if has_bounded {
            if !has_le_lt {
                out.push(format!("[LE {}] [LT {}]", san, san));
                has_le_lt = true;
            }
            out.push(format!("[TautBounded {}]", san));
        }
        if has_le_lt && (has_bounded || has_ord || has_uint) {
            out.push(format!(
                "[DecidableRel (· ≤ · : {} → {} → Prop)] [DecidableRel (· < · : {} → {} → Prop)]",
                san, san, san, san
            ));
        }
    }
}

fn expr_uses_div_or_mod(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Binary { op, left, right } => {
            matches!(op, BinOp::Div | BinOp::Mod)
                || expr_uses_div_or_mod(left)
                || expr_uses_div_or_mod(right)
        }
        ExprKind::Unary { expr: inner, .. } => expr_uses_div_or_mod(inner),
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            expr_uses_div_or_mod(cond)
                || then_block.tail.as_deref().is_some_and(expr_uses_div_or_mod)
                || else_branch.as_deref().is_some_and(expr_uses_div_or_mod)
        }
        ExprKind::Block(b) => b.tail.as_deref().is_some_and(expr_uses_div_or_mod),
        _ => false,
    }
}

pub(super) fn build_ret_refinement_expr(ret_dom: &ResolvedTypeDomain, span: Span) -> Option<Expr> {
    if ret_dom.refinements.is_empty() || ret_dom.refinements.iter().any(expr_uses_div_or_mod) {
        return None;
    }
    let mut it = ret_dom.refinements.iter().map(|pred| {
        let s1 = subst_ident_in_expr(pred, "self", "result");
        subst_ident_in_expr(&s1, "value", "result")
    });
    let first = it.next()?;
    Some(it.fold(first, |acc, next| Expr {
        kind: ExprKind::Binary {
            op: BinOp::And,
            left: Box::new(acc),
            right: Box::new(next),
        },
        span,
        id: NodeId::DUMMY,
    }))
}

fn expr_implies_var_finite_or_non_nan(expr: &Expr, var: &str) -> bool {
    match &expr.kind {
        ExprKind::Binary {
            op: BinOp::And,
            left,
            right,
        } => {
            expr_implies_var_finite_or_non_nan(left, var)
                || expr_implies_var_finite_or_non_nan(right, var)
        }
        ExprKind::Call { callee, args } => {
            if let ExprKind::Ident(c) = &callee.kind
                && matches!(c.as_str(), "is_finite" | "float_is_finite")
                && args.len() == 1
                && matches!(&args[0].value.kind, ExprKind::Ident(v) if v == var)
            {
                return true;
            }
            if let ExprKind::Field { target, field } = &callee.kind
                && field == "is_finite"
                && args.is_empty()
                && matches!(&target.kind, ExprKind::Ident(v) if v == var)
            {
                return true;
            }
            false
        }
        ExprKind::Unary {
            op: UnOp::Not,
            expr: inner,
        } => {
            if let ExprKind::Call { callee, args } = &inner.kind {
                if let ExprKind::Ident(c) = &callee.kind
                    && matches!(c.as_str(), "is_nan" | "float_is_nan")
                    && args.len() == 1
                    && matches!(&args[0].value.kind, ExprKind::Ident(v) if v == var)
                {
                    return true;
                }
                if let ExprKind::Field { target, field } = &callee.kind
                    && field == "is_nan"
                    && args.is_empty()
                    && matches!(&target.kind, ExprKind::Ident(v) if v == var)
                {
                    return true;
                }
            }
            false
        }
        _ => false,
    }
}

pub(super) fn try_synth_d80_proof(
    f: &FnDecl,
    goal: &Expr,
    fname: &str,
    emitted_def: bool,
    render_ctx: &LeanRenderCtx<'_>,
    domain_resolver: &TypeDomainResolver,
) -> Option<String> {
    // 1. Generic `T: UnsignedInt` non-negativity (`result >= 0`, `x >= 0`, `x >= T.zero()`, etc.).
    let is_zero_expr = |e: &Expr| -> bool {
        matches!(&e.kind, ExprKind::Int(0))
            || matches!(
                &e.kind,
                ExprKind::Call { callee, args }
                    if args.is_empty()
                        && matches!(&callee.kind, ExprKind::Field { field, .. } if field == "zero")
            )
    };
    if let ExprKind::Binary { op, left, right } = &goal.kind {
        let nonneg_var = match (op, &left.kind, &right.kind) {
            (BinOp::Ge, ExprKind::Ident(v), _) if is_zero_expr(right) => Some(v.as_str()),
            (BinOp::Le, _, ExprKind::Ident(v)) if is_zero_expr(left) => Some(v.as_str()),
            _ => None,
        };
        if let Some(v) = nonneg_var {
            let v_ty = if v == "result" {
                f.ret_ty.as_ref()
            } else {
                f.params.iter().find(|p| p.name == v).map(|p| &p.ty)
            };
            if let Some(ty) = v_ty {
                let dom = domain_resolver.resolve(ty);
                if let TypeExpr::Named { name, args, .. } = &dom.base_ty
                    && args.is_empty()
                    && tp_has_unsigned_int_bound(f, name)
                {
                    if emitted_def {
                        return Some(format!(
                            "by\n  dsimp only [{}]\n  exact TautUnsignedInt.nonneg _",
                            fname
                        ));
                    }
                    return Some("by\n  exact TautUnsignedInt.nonneg _".to_string());
                }
            }
        }
    }

    // 2. Faithful IEEE-754 float reflexivity (`tautFloatEq v v`) ONLY when `v` has an explicit
    //    `Finite`/`UnitInterval`/`is_finite(v)`/`!v.is_nan()` hypothesis in scope.
    if let ExprKind::Binary {
        op: BinOp::Eq,
        left,
        right,
    } = &goal.kind
        && let (ExprKind::Ident(lv), ExprKind::Ident(rv)) = (&left.kind, &right.kind)
        && lv == rv
        && expr_is_lean_float(left, render_ctx)
    {
        let has_finite_hyp = f.requires.iter().any(|r| expr_implies_var_finite_or_non_nan(r, lv))
            || f.params.iter().any(|p| {
                if p.name != *lv {
                    return false;
                }
                let pdom = domain_resolver.resolve(&p.ty);
                pdom.refinements
                    .iter()
                    .any(|r| {
                        let s = subst_ident_in_expr(r, "self", lv);
                        expr_implies_var_finite_or_non_nan(&s, lv)
                    })
                    || p.predicate
                        .as_ref()
                        .is_some_and(|pr| {
                            let s = subst_ident_in_expr(pr, "self", lv);
                            expr_implies_var_finite_or_non_nan(&s, lv)
                        })
            });
        if has_finite_hyp {
            let tactic = "first | exact tautFloatEq_refl_of_finite _ (by assumption) | exact tautFloatEq_refl_of_non_nan _ (by assumption) | exact tautFloatEq_refl_of_finite _ (by simp_all [tautFloatIsFinite])";
            if emitted_def {
                return Some(format!("by\n  dsimp only [{}]\n  {}", fname, tactic));
            }
            return Some(format!("by\n  {}", tactic));
        }
    }

    // 2b. Faithful IEEE-754 Bool float reflexivity (`ensures result == true` for body `v == v`)
    //     ONLY when `v` has an explicit `Finite`/`UnitInterval`/`is_finite(v)`/`!v.is_nan()` hypothesis.
    let goal_is_result_true = matches!(
        &goal.kind,
        ExprKind::Binary { op: BinOp::Eq, left, right }
            if (matches!(&left.kind, ExprKind::Ident(n) if n == "result") && matches!(&right.kind, ExprKind::Bool(true)))
                || (matches!(&right.kind, ExprKind::Ident(n) if n == "result") && matches!(&left.kind, ExprKind::Bool(true)))
    ) || matches!(&goal.kind, ExprKind::Ident(n) if n == "result");
    if emitted_def
        && goal_is_result_true
        && f.body.stmts.is_empty()
        && let Some(tail) = &f.body.tail
        && let ExprKind::Binary {
            op: BinOp::Eq,
            left,
            right,
        } = &tail.kind
        && let (ExprKind::Ident(lv), ExprKind::Ident(rv)) = (&left.kind, &right.kind)
        && lv == rv
        && expr_is_lean_float(left, render_ctx)
    {
        let has_finite_hyp = f.requires.iter().any(|r| expr_implies_var_finite_or_non_nan(r, lv))
            || f.params.iter().any(|p| {
                if p.name != *lv {
                    return false;
                }
                let pdom = domain_resolver.resolve(&p.ty);
                pdom.refinements.iter().any(|r| {
                    let s = subst_ident_in_expr(r, "self", lv);
                    expr_implies_var_finite_or_non_nan(&s, lv)
                }) || p.predicate.as_ref().is_some_and(|pr| {
                    let s = subst_ident_in_expr(pr, "self", lv);
                    expr_implies_var_finite_or_non_nan(&s, lv)
                })
            });
        if has_finite_hyp {
            let tactic = "first | exact tautFloatEqb_refl_of_finite _ (by assumption) | exact tautFloatEqb_refl_of_non_nan _ (by assumption) | exact tautFloatEqb_refl_of_finite _ (by simp_all [tautFloatIsFinite])";
            return Some(format!("by\n  dsimp only [{}]\n  {}", fname, tactic));
        }
    }

    // 3. Direct identity return of a parameter whose refined alias matches the return type
    //    (e.g. `pure fn id_fin(x Finite[Float]) Finite[Float] { x }`).
    if emitted_def
        && f.body.stmts.is_empty()
        && let Some(tail) = &f.body.tail
        && let ExprKind::Ident(pname) = &tail.kind
        && let Some(p) = f.params.iter().find(|p| p.name == *pname)
        && let Some(rt) = &f.ret_ty
    {
        let pdom = domain_resolver.resolve(&p.ty);
        let rdom = domain_resolver.resolve(rt);
        if !rdom.refinements.is_empty()
            && pdom.refinements.len() == rdom.refinements.len()
            && format!("{:?}", pdom.refinements) == format!("{:?}", rdom.refinements)
        {
            return Some(format!("by\n  dsimp only [{}]\n  assumption", fname));
        }
    }

    // 4. Concrete `@verify.law` obligations instantiated for a user `impl Trait for Type`:
    //    unfold the law def first, discharge outer `decide`/`&&`/`==`, then unfold lifted methods
    //    and record `.inv` hypotheses cleanly without breaking `Decidable` instances or emitting
    //    `No goals to be solved`.
    if emitted_def && f.is_verify_law() {
        let mut lifted_methods: Vec<String> = Vec::new();
        let mut seen: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
        seen.insert(fname.to_string());
        let mut inv_names: Vec<String> = Vec::new();
        let mut seen_inv: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
        for p in &f.params {
            if let TypeExpr::Named { name, .. } = &p.ty {
                let short = name.rsplit('.').next().unwrap_or(name.as_str());
                let san_t = sanitize_lean_ident(short);
                for ((tn, _), lifted) in render_ctx.lifted_method_fns {
                    if tn == short {
                        let sl = sanitize_lean_ident(lifted);
                        if seen.insert(sl.clone()) {
                            lifted_methods.push(sl);
                        }
                    }
                }
                let has_rec_inv = render_ctx.layout.is_some_and(|l| {
                    l.records
                        .get(name.as_str())
                        .or_else(|| l.records.get(short))
                        .is_some_and(super::record_has_inv)
                });
                if has_rec_inv && seen_inv.insert(san_t.clone()) {
                    inv_names.push(format!("{}.inv", san_t));
                }
            }
        }
        let mut script = String::from("by\n");
        script.push_str(&format!("  dsimp only [{}]\n", fname));
        script.push_str("  try simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]\n");
        if !lifted_methods.is_empty() {
            script.push_str(&format!(
                "  try simp only [{}]\n",
                lifted_methods.join(", ")
            ));
        }
        for inv in &inv_names {
            script.push_str(&format!("  try simp only [{}] at *\n", inv));
        }
        script.push_str("  try simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]\n");
        script.push_str("  all_goals repeat (first | rfl | omega | constructor | split | simp_all | (apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; constructor <;> intro h <;> simp_all) | exact ⟨by omega, by omega⟩)\n");
        script.push_str("  all_goals (try simp_all <;> try omega)");
        return Some(script);
    }

    // 5. Generic callers bounded by `@verify.law` traits (`Eq`, `Ord`, `Bounded`):
    //    discharge directly via the zero-axiom Lean 4 typeclass laws (`TautEq`, `TautOrd`, `TautBounded`).
    if !f.type_params.is_empty() {
        let has_eq_tp = f
            .type_params
            .iter()
            .any(|tp| tp_has_bound(f, tp, "Eq") || tp_has_bound(f, tp, "Ord"));
        let has_ord_tp = f.type_params.iter().any(|tp| tp_has_bound(f, tp, "Ord"));
        let has_bounded_tp = f.type_params.iter().any(|tp| tp_has_bound(f, tp, "Bounded"));
        if has_eq_tp || has_ord_tp || has_bounded_tp {
            let mut tactics = Vec::new();
            if has_eq_tp {
                tactics.push("exact TautEq.law_refl _");
                tactics.push("exact TautEq.law_sym _ _");
                tactics.push("(simp only [beq_iff_eq]; exact TautEq.law_sym _ _)");
            }
            if has_ord_tp {
                tactics.push("exact TautOrd.law_cmp_eq _ _");
                tactics.push("(simp only [beq_iff_eq]; exact TautOrd.law_cmp_eq _ _)");
            }
            if has_bounded_tp {
                tactics.push("exact TautBounded.law_bounds _");
                tactics.push("exact (TautBounded.law_bounds _).1");
                tactics.push("exact (TautBounded.law_bounds _).2");
                tactics.push(
                    "(simp only [Bool.and_eq_true, decide_eq_true_eq]; exact TautBounded.law_bounds _)",
                );
                tactics.push("(simp only [decide_eq_true_eq]; exact (TautBounded.law_bounds _).1)");
                tactics.push("(simp only [decide_eq_true_eq]; exact (TautBounded.law_bounds _).2)");
            }
            let prefix = if emitted_def {
                format!("by\n  dsimp only [{}]\n  ", fname)
            } else {
                "by\n  ".to_string()
            };
            return Some(format!(
                "{}first | {}",
                prefix,
                tactics.join(" | ")
            ));
        }
    }

    None
}

fn is_lean_native_op_type(tname: &str) -> bool {
    matches!(
        tname,
        "Int"
            | "Int8"
            | "Int16"
            | "Int32"
            | "Int64"
            | "ISize"
            | "UInt8"
            | "Byte"
            | "UInt16"
            | "UInt32"
            | "UInt64"
            | "USize"
            | "Bool"
            | "Text"
            | "Float"
            | "Float32"
            | "Float64"
    )
}

fn subst_self_ty_lean(ty: &TypeExpr, target: &TypeExpr) -> TypeExpr {
    match ty {
        TypeExpr::Named { name, args, version, span } => {
            if name == "Self" && args.is_empty() {
                target.clone()
            } else {
                TypeExpr::Named {
                    name: name.clone(),
                    version: version.clone(),
                    args: args.iter().map(|a| subst_self_ty_lean(a, target)).collect(),
                    span: *span,
                }
            }
        }
        TypeExpr::Tuple(ts, sp) => {
            TypeExpr::Tuple(ts.iter().map(|t| subst_self_ty_lean(t, target)).collect(), *sp)
        }
        TypeExpr::Array { elem, len, span } => TypeExpr::Array {
            elem: Box::new(subst_self_ty_lean(elem, target)),
            len: *len,
            span: *span,
        },
        other => other.clone(),
    }
}

fn rewrite_law_expr_for_lean(
    expr: &Expr,
    target_base: &str,
    target_vars: &std::collections::BTreeSet<String>,
) -> Expr {
    let sp = expr.span;
    let is_target_val = |e: &Expr| -> bool {
        match &e.kind {
            ExprKind::Ident(v) => target_vars.contains(v),
            ExprKind::Call { callee, .. } => {
                if let ExprKind::Field { target, field } = &callee.kind
                    && let ExprKind::Ident(tn) = &target.kind
                    && (tn == target_base || tn == "Self")
                    && matches!(
                        field.as_str(),
                        "min_value" | "max_value" | "zero" | "one" | "default"
                    )
                {
                    return true;
                }
                false
            }
            _ => false,
        }
    };
    let kind = match &expr.kind {
        ExprKind::Ident(s) if s == "Self" => ExprKind::Ident(target_base.to_string()),
        ExprKind::Field { target, field } => ExprKind::Field {
            target: Box::new(rewrite_law_expr_for_lean(target, target_base, target_vars)),
            field: field.clone(),
        },
        ExprKind::Call { callee, args } => ExprKind::Call {
            callee: Box::new(rewrite_law_expr_for_lean(callee, target_base, target_vars)),
            args: args
                .iter()
                .map(|a| CallArg {
                    name: a.name.clone(),
                    value: rewrite_law_expr_for_lean(&a.value, target_base, target_vars),
                })
                .collect(),
        },
        ExprKind::Unary { op, expr: inner } => ExprKind::Unary {
            op: *op,
            expr: Box::new(rewrite_law_expr_for_lean(inner, target_base, target_vars)),
        },
        ExprKind::Binary { op, left, right } => {
            let nl = rewrite_law_expr_for_lean(left, target_base, target_vars);
            let nr = rewrite_law_expr_for_lean(right, target_base, target_vars);
            if !is_lean_native_op_type(target_base) && (is_target_val(&nl) || is_target_val(&nr)) {
                match op {
                    BinOp::Eq => {
                        return Expr::new(
                            ExprKind::Call {
                                callee: Box::new(Expr::new(
                                    ExprKind::Field {
                                        target: Box::new(nl),
                                        field: "eq".to_string(),
                                    },
                                    sp,
                                )),
                                args: vec![CallArg { name: None, value: nr }],
                            },
                            sp,
                        );
                    }
                    BinOp::Ne => {
                        return Expr::new(
                            ExprKind::Unary {
                                op: UnOp::Not,
                                expr: Box::new(Expr::new(
                                    ExprKind::Call {
                                        callee: Box::new(Expr::new(
                                            ExprKind::Field {
                                                target: Box::new(nl),
                                                field: "eq".to_string(),
                                            },
                                            sp,
                                        )),
                                        args: vec![CallArg { name: None, value: nr }],
                                    },
                                    sp,
                                )),
                            },
                            sp,
                        );
                    }
                    BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        let cmp_call = Expr::new(
                            ExprKind::Call {
                                callee: Box::new(Expr::new(
                                    ExprKind::Field {
                                        target: Box::new(nl),
                                        field: "cmp".to_string(),
                                    },
                                    sp,
                                )),
                                args: vec![CallArg { name: None, value: nr }],
                            },
                            sp,
                        );
                        return Expr::new(
                            ExprKind::Binary {
                                op: *op,
                                left: Box::new(cmp_call),
                                right: Box::new(Expr::new(ExprKind::Int(0), sp)),
                            },
                            sp,
                        );
                    }
                    _ => {}
                }
            }
            ExprKind::Binary {
                op: *op,
                left: Box::new(nl),
                right: Box::new(nr),
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => ExprKind::If {
            cond: Box::new(rewrite_law_expr_for_lean(cond, target_base, target_vars)),
            then_block: rewrite_law_block_for_lean(then_block, target_base, target_vars),
            else_branch: else_branch
                .as_deref()
                .map(|eb| Box::new(rewrite_law_expr_for_lean(eb, target_base, target_vars))),
        },
        ExprKind::Block(b) => ExprKind::Block(rewrite_law_block_for_lean(b, target_base, target_vars)),
        other => other.clone(),
    };
    Expr::new(kind, sp)
}

fn rewrite_law_block_for_lean(
    blk: &Block,
    target_base: &str,
    target_vars: &std::collections::BTreeSet<String>,
) -> Block {
    let stmts = blk
        .stmts
        .iter()
        .map(|st| match st {
            Stmt::Let {
                is_mut,
                name,
                ty,
                value,
                span,
            } => Stmt::Let {
                is_mut: *is_mut,
                name: name.clone(),
                ty: ty.clone(),
                value: rewrite_law_expr_for_lean(value, target_base, target_vars),
                span: *span,
            },
            Stmt::Expr {
                expr,
                is_discard,
                span,
            } => Stmt::Expr {
                expr: rewrite_law_expr_for_lean(expr, target_base, target_vars),
                is_discard: *is_discard,
                span: *span,
            },
            Stmt::Return { value, span } => Stmt::Return {
                value: value
                    .as_ref()
                    .map(|v| rewrite_law_expr_for_lean(v, target_base, target_vars)),
                span: *span,
            },
            other => other.clone(),
        })
        .collect();
    Block {
        stmts,
        tail: blk
            .tail
            .as_deref()
            .map(|t| Box::new(rewrite_law_expr_for_lean(t, target_base, target_vars))),
        span: blk.span,
    }
}

/// Synthesizes Lean 4 `FnDecl` obligations for every `@verify.law` method declared by
/// traits implemented in non-std `impl Trait for ConcreteType` blocks.
pub(super) fn collect_trait_law_export_fns(
    program: &Program,
    is_imported_std_fid: &impl Fn(u32) -> bool,
    std_defined_types: &std::collections::BTreeSet<String>,
    user_defined_types: &std::collections::BTreeSet<String>,
) -> Vec<FnDecl> {
    let mut interfaces: std::collections::BTreeMap<String, InterfaceDecl> =
        std::collections::BTreeMap::new();
    for item in taut_syntax::prelude::prelude_items() {
        if let Item::Interface(idecl) = item {
            let short = idecl.name.rsplit('.').next().unwrap_or(idecl.name.as_str());
            interfaces.insert(idecl.name.clone(), idecl.clone());
            interfaces
                .entry(short.to_string())
                .or_insert_with(|| idecl.clone());
        }
    }
    for item in &program.items {
        if let Item::Interface(idecl) = item {
            let short = idecl.name.rsplit('.').next().unwrap_or(idecl.name.as_str());
            interfaces.insert(idecl.name.clone(), idecl.clone());
            interfaces.insert(short.to_string(), idecl.clone());
        }
    }

    let mut out = Vec::new();
    for item in &program.items {
        let Item::Impl(imp) = item else {
            continue;
        };
        if is_imported_std_fid(imp.span.file_id) || !imp.type_params.is_empty() {
            continue;
        }
        let Some(iface_ty) = &imp.interface else {
            continue;
        };
        let iface_raw = iface_ty.display_name();
        let iface_base = iface_raw
            .split('[')
            .next()
            .unwrap_or(iface_raw.as_str())
            .rsplit('.')
            .next()
            .unwrap_or(iface_raw.as_str())
            .to_string();
        let Some(idecl) = interfaces.get(&iface_base) else {
            continue;
        };
        let target_raw = imp.target_ty.display_name();
        let target_base = target_raw
            .split('[')
            .next()
            .unwrap_or("Self")
            .rsplit('.')
            .next()
            .unwrap_or("Self")
            .to_string();
        // Match `pkg_export::collect_package_export_fns`: skip synthetic `@derive` impls for
        // `std/`-defined types (whose `PartialEq.eq` etc. were not lifted as user defs).
        let expanded_from_std = imp.methods.iter().any(|m| {
            let tail_std = m
                .body
                .tail
                .as_ref()
                .and_then(|e| program.node_provenance.get(&e.id))
                .and_then(|p| p.expansion_call_span)
                .is_some_and(|s| is_imported_std_fid(s.file_id));
            let stmt_std = m.body.stmts.iter().any(|st| {
                let e_opt = match st {
                    Stmt::Let { value, .. }
                    | Stmt::LetTuple { value, .. }
                    | Stmt::LetRecord { value, .. }
                    | Stmt::Assign { value, .. }
                    | Stmt::Expr { expr: value, .. } => Some(value),
                    Stmt::Return { value, .. } => value.as_ref(),
                    _ => None,
                };
                e_opt
                    .and_then(|e| program.node_provenance.get(&e.id))
                    .and_then(|p| p.expansion_call_span)
                    .is_some_and(|s| is_imported_std_fid(s.file_id))
            });
            tail_std || stmt_std
        });
        let is_synthetic_std_derive = expanded_from_std
            || (imp.span.file_id == 0
                && std_defined_types.contains(&target_base)
                && !user_defined_types.contains(&target_base)
                && (imp.span.start == 0 || imp.methods.is_empty()));
        if is_synthetic_std_derive {
            continue;
        }
        let target_san = super::sanitize_lean_ident_raw(&target_base);
        let iface_san = super::sanitize_lean_ident_raw(&iface_base);
        for im in &idecl.methods {
            if !im.is_verify_law() {
                continue;
            }
            // `@verify.law` obligations are sealed on the trait: ALWAYS export the trait's
            // canonical law body, NEVER an `impl`-supplied override body.
            let Some(body) = im.default_body.clone() else {
                continue;
            };
            let params: Vec<ParamDecl> = im
                .params
                .iter()
                .map(|p| {
                    let mut cp = p.clone();
                    cp.ty = subst_self_ty_lean(&cp.ty, &imp.target_ty);
                    cp
                })
                .collect();
            let target_vars: std::collections::BTreeSet<String> = params
                .iter()
                .filter(|p| {
                    matches!(&p.ty, TypeExpr::Named { name, .. }
                        if name.rsplit('.').next().unwrap_or(name.as_str()) == target_base)
                })
                .map(|p| p.name.clone())
                .collect();
            let ret_ty = im
                .ret_ty
                .as_ref()
                .map(|rt| subst_self_ty_lean(rt, &imp.target_ty));
            let requires: Vec<Expr> = im
                .requires
                .iter()
                .map(|r| rewrite_law_expr_for_lean(r, &target_base, &target_vars))
                .collect();
            let ensures: Vec<Expr> = im
                .ensures
                .iter()
                .map(|e| rewrite_law_expr_for_lean(e, &target_base, &target_vars))
                .collect();
            let rewritten_body = rewrite_law_block_for_lean(&body, &target_base, &target_vars);
            out.push(FnDecl {
                attrs: im.attrs.clone(),
                is_pub: true,
                is_pub_pkg: false,
                is_pure: true,
                is_ghost: false,
                is_unsafe: false,
                is_async: false,
                is_test: false,
                is_comptime: false,
                name: format!("{}_{}_{}", target_san, iface_san, im.name),
                type_params: Vec::new(),
                type_param_bounds: std::collections::BTreeMap::new(),
                type_param_where: std::collections::BTreeMap::new(),
                params,
                ret_ty,
                effects: Vec::new(),
                requires,
                ensures,
                decreases: Vec::new(),
                body: rewritten_body,
                span: imp.span,
            });
        }
    }
    out
}

/// Flushes every deferred `Record.inv` whose helper `def` dependencies have all been emitted.
pub(super) fn flush_ready_record_invs(
    deferred: &mut Vec<(String, std::collections::BTreeSet<String>, String)>,
    emitted_fn_keys: &std::collections::BTreeSet<String>,
    emitted_record_invs: &mut std::collections::BTreeSet<String>,
    lean: &mut String,
) {
    if deferred.is_empty() {
        return;
    }
    let mut remaining = Vec::with_capacity(deferred.len());
    for (rshort, deps, inv_def) in std::mem::take(deferred) {
        if deps.iter().all(|d| emitted_fn_keys.contains(d)) {
            lean.push_str(&inv_def);
            lean.push('\n');
            emitted_record_invs.insert(rshort);
        } else {
            remaining.push((rshort, deps, inv_def));
        }
    }
    *deferred = remaining;
}

/// Renders a record's `def <Record>.inv (self : <Record>) : Prop := ...` definition from both
/// field-level `where` predicates and record-level `where` clauses, returning `Some((deps, def_str))`
/// when all referenced helper functions are resolvable in `dctx`.
#[allow(clippy::too_many_arguments)]
pub(super) fn build_record_inv_def(
    rec: &RecordDecl,
    short: &str,
    rname: &str,
    tps: &str,
    rec_field_names: &std::collections::BTreeSet<String>,
    overloaded_names: &std::collections::BTreeSet<String>,
    distinct_types: &std::collections::BTreeSet<String>,
    layout: &taut_syntax::layout::LayoutEngine,
    record_field_types: &std::collections::BTreeMap<(String, String), String>,
    fn_ret_types: &std::collections::BTreeMap<String, String>,
    repr_tag_fns: &std::collections::BTreeMap<String, String>,
    repr_from_tag_fns: &std::collections::BTreeMap<String, String>,
    lifted_method_fns: &std::collections::BTreeMap<(String, String), String>,
    enum_variant_sets: &std::collections::BTreeMap<String, std::collections::BTreeSet<String>>,
    known_const_names: &std::collections::BTreeSet<String>,
    known_globals: &std::collections::BTreeSet<String>,
) -> Option<(std::collections::BTreeSet<String>, String)> {
    let mut rec_locals = std::collections::BTreeMap::new();
    rec_locals.insert("self".to_string(), short.to_string());
    let rec_ctx = LeanRenderCtx {
        overloaded: overloaded_names,
        distinct_types,
        layout: Some(layout),
        local_types: &rec_locals,
        record_field_types,
        fn_ret_types,
        repr_tag_fns,
        repr_from_tag_fns,
        lifted_method_fns,
        enum_variant_sets,
        ret_enum_hint: None,
        known_consts: known_const_names,
    };
    let rec_dctx = super::CallDepCtx {
        known_globals,
        overloaded: overloaded_names,
        layout: Some(layout),
        local_types: &rec_locals,
        record_field_types,
        repr_tag_fns,
        repr_from_tag_fns,
        lifted_method_fns,
    };
    let mut rec_dep_locals: std::collections::BTreeSet<String> = rec_field_names.clone();
    rec_dep_locals.insert("self".to_string());
    let mut inv_deps: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    let mut inv_preds: Vec<String> = Vec::new();
    for fld in &rec.fields {
        if let Some(fpred) = &fld.predicate {
            let with_self = subst_ident_in_expr(fpred, "self", &fld.name);
            let prefixed = super::prefix_record_fields_in_expr(&with_self, rec_field_names);
            if !super::collect_expr_call_deps(&prefixed, &rec_dctx, &rec_dep_locals, &mut inv_deps)
            {
                return None;
            }
            inv_preds.push(super::render_lean_expr_with_ctx(&prefixed, true, &rec_ctx));
        }
    }
    for inv in &rec.where_clauses {
        let prefixed = super::prefix_record_fields_in_expr(inv, rec_field_names);
        if !super::collect_expr_call_deps(&prefixed, &rec_dctx, &rec_dep_locals, &mut inv_deps) {
            return None;
        }
        inv_preds.push(super::render_lean_expr_with_ctx(&prefixed, true, &rec_ctx));
    }
    let ty_app = if rec.type_params.is_empty() {
        rname.to_string()
    } else {
        format!(
            "({} {})",
            rname,
            rec.type_params
                .iter()
                .map(|tp| sanitize_lean_ident(tp))
                .collect::<Vec<_>>()
                .join(" ")
        )
    };
    let inv_def = format!(
        "def {}.inv{} (self : {}) : Prop :=\n  {}\n",
        rname,
        tps,
        ty_app,
        inv_preds.join(" ∧ ")
    );
    Some((inv_deps, inv_def))
}
