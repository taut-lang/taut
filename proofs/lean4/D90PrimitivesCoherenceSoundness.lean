/-
  Taut D-90 Short Lowercase Machine Primitives, 4-Rule Machine↔Math Verification,
  Default-ON Anti-Hijacking Coherence Guard & Refuto-Style `requires` Vacuity Soundness
  (`proofs/lean4/D90PrimitivesCoherenceSoundness.lean`)
  ======================================================================================
  Machine-checked in Lean 4 (v4.36.0) with ZERO `sorry`, ZERO `admit`, ZERO Mathlib,
  and ZERO custom axioms (standard kernel axioms `[propext, Classical.choice, Quot.sound]` ONLY).

  Formally certifies the `D-90` Phase 1 language & verification architecture under FTDD 4R:
    - Section 1: Red-Formal Counterexamples — Hijack, Vacuity, Overflow & Ghost Leakage (8 theorems)
    - Section 2: Canonical Machine Scalar Bijection & Exact Bit-Width Semantics (12 theorems)
    - Section 3: Rule 1 — Automatic Type-Range Axioms & Two's-Complement Bounds (10 theorems)
    - Section 4: Rules 2 & 3 — Unbounded ℤ Contracts vs. Bounded Runtime Overflow Bridging (12 theorems)
    - Section 5: Rule 4 — One-Way Lossless Promotion, `E0703` Reverse Barrier & 0-Byte Erasure (10 theorems)
    - Section 6: Default-ON Anti-Hijacking Coherence Guard Soundness (9 theorems)
    - Section 7: Default-ON Refuto-Style `requires` Vacuity & Difference-Graph Refutation (11 theorems)

  Total: 72 zero-sorry machine-checked theorems.
  License: MIT (Copyright (c) 2026 cpunion)
-/

namespace D90PrimitivesCoherenceSoundness

-- ============================================================================
-- Section 1: Red-Formal Counterexamples (Why Unguarded Systems Fail Soundness)
-- ============================================================================

/-- An unguarded literal-coercion table allowing a local `FromIntLit` override (`1 ↦ 0`). -/
structure LocalLitEnv where
  ofNat : Nat → Int

def canonicalLitEnv : LocalLitEnv := ⟨fun n => Int.ofNat n⟩

def hijackedLitEnv : LocalLitEnv := ⟨fun n => if n == 1 then 0 else Int.ofNat n⟩

/-- Red-Formal #1: Without Coherence Guard, local `FromIntLit` hijacking (`1 := 0`) derives `0 = 1`. -/
theorem red_local_from_int_lit_hijack_proves_zero_eq_one :
    hijackedLitEnv.ofNat 0 = hijackedLitEnv.ofNat 1 := by
  rfl

/-- Red-Formal #2: Without Coherence Guard, hijacked `Add` (`add _ _ := 0`) breaks additive identity. -/
theorem red_hijacked_add_breaks_identity :
    let badAdd : Int → Int → Int := fun _ _ => 0
    badAdd 1 0 ≠ 1 := by
  decide

/-- Red-Formal #3: Without `requires` vacuity checking, `x > 10 ∧ x < 5` vacuously proves `False`. -/
theorem red_contradictory_requires_proves_false :
    ∀ x : Int, (x > 10 ∧ x < 5) → False := by
  intro x ⟨h1, h2⟩
  omega

/-- Red-Formal #4: Without Rule-1 range + vacuity checking, `u < 0` on `u8` (`0 ≤ u ≤ 255`) proves `False`. -/
theorem red_unsigned_negative_requires_proves_false :
    ∀ u : Int, (0 ≤ u ∧ u ≤ 255) → u < 0 → False := by
  intro u ⟨h0, _⟩ hneg
  omega

/-- Red-Formal #5: Without Rule-1 `i8` range + vacuity checking, `x > 127` on `i8` proves `False`. -/
theorem red_i8_oob_requires_proves_false :
    ∀ x : Int, (-128 ≤ x ∧ x ≤ 127) → x > 127 → False := by
  intro x ⟨_, hhi⟩ hgt
  omega

/-- Two's-complement signed wrap into `[-2^(w-1), 2^(w-1) - 1]`. -/
def wrapSigned (w : Nat) (z : Int) : Int :=
  let m : Int := Int.ofNat (2 ^ w)
  let half : Int := Int.ofNat (2 ^ (w - 1))
  let r := ((z + half) % m + m) % m
  r - half

/-- Two's-complement unsigned wrap into `[0, 2^w - 1]`. -/
def wrapUnsigned (w : Nat) (z : Int) : Int :=
  let m : Int := Int.ofNat (2 ^ w)
  ((z % m) + m) % m

/-- Red-Formal #6: Unguarded `i8` addition `100 + 50` overflows to `-106 ≠ 150`. -/
theorem red_unguarded_i8_add_overflow :
    wrapSigned 8 (100 + 50) = -106 ∧ wrapSigned 8 (100 + 50) ≠ (100 + 50 : Int) := by
  decide

/-- Red-Formal #7: Unguarded `u8` subtraction `3 - 5` underflows to `254 ≠ -2`. -/
theorem red_unguarded_u8_sub_underflow :
    wrapUnsigned 8 (3 - 5) = 254 ∧ wrapUnsigned 8 (3 - 5) ≠ (3 - 5 : Int) := by
  decide

/-- Red-Formal #8: Unproved narrowing `Nat → u8` truncates `300` to `44 ≠ 300`, violating value fidelity. -/
theorem red_unproved_nat_to_u8_truncates :
    wrapUnsigned 8 300 = 44 ∧ wrapUnsigned 8 300 ≠ (300 : Int) := by
  decide

-- ============================================================================
-- Section 2: Canonical Machine Scalar Bijection & Exact Bit-Width Semantics
-- ============================================================================

/-- Closed canonical machine scalar representation matching `MachineScalarKind` in `verify/math_machine_bridge.taut`. -/
inductive MachineScalar where
  | i8 | i16 | i32 | i64 | isize
  | u8 | u16 | u32 | u64 | usize
  | f16 | bf16 | f32 | f64
  | bool | char
  deriving DecidableEq, Repr

/-- Closed surface primitive type spellings accepted dual-mode in `D-90` Phase 1 (19 lowercase + 19 legacy). -/
inductive SurfaceScalar where
  -- 19 lowercase D-90 short machine primitives (zero new lexer hard keywords)
  | lc_int | lc_i8 | lc_i16 | lc_i32 | lc_i64 | lc_isize
  | lc_u8 | lc_byte | lc_u16 | lc_u32 | lc_u64 | lc_usize
  | lc_float | lc_f16 | lc_bf16 | lc_f32 | lc_f64
  | lc_bool | lc_char
  -- 19 legacy PascalCase dual-accept aliases
  | pc_Int | pc_Int8 | pc_Int16 | pc_Int32 | pc_Int64 | pc_ISize
  | pc_UInt8 | pc_Byte | pc_UInt16 | pc_UInt32 | pc_UInt64 | pc_USize
  | pc_Float | pc_Float16 | pc_BFloat16 | pc_Float32 | pc_Float64
  | pc_Bool | pc_Char
  deriving DecidableEq, Repr

def canonicalizeScalar : SurfaceScalar → MachineScalar
  | .lc_int | .lc_i64 | .pc_Int | .pc_Int64 => .i64
  | .lc_i8 | .pc_Int8 => .i8
  | .lc_i16 | .pc_Int16 => .i16
  | .lc_i32 | .pc_Int32 => .i32
  | .lc_isize | .pc_ISize => .isize
  | .lc_u8 | .lc_byte | .pc_UInt8 | .pc_Byte => .u8
  | .lc_u16 | .pc_UInt16 => .u16
  | .lc_u32 | .pc_UInt32 => .u32
  | .lc_u64 | .pc_UInt64 => .u64
  | .lc_usize | .pc_USize => .usize
  | .lc_float | .lc_f64 | .pc_Float | .pc_Float64 => .f64
  | .lc_f16 | .pc_Float16 => .f16
  | .lc_bf16 | .pc_BFloat16 => .bf16
  | .lc_f32 | .pc_Float32 => .f32
  | .lc_bool | .pc_Bool => .bool
  | .lc_char | .pc_Char => .char

def MachineScalar.toShortSurface : MachineScalar → SurfaceScalar
  | .i8 => .lc_i8
  | .i16 => .lc_i16
  | .i32 => .lc_i32
  | .i64 => .lc_i64
  | .isize => .lc_isize
  | .u8 => .lc_u8
  | .u16 => .lc_u16
  | .u32 => .lc_u32
  | .u64 => .lc_u64
  | .usize => .lc_usize
  | .f16 => .lc_f16
  | .bf16 => .lc_bf16
  | .f32 => .lc_f32
  | .f64 => .lc_f64
  | .bool => .lc_bool
  | .char => .lc_char

def MachineScalar.toLegacySurface : MachineScalar → SurfaceScalar
  | .i8 => .pc_Int8
  | .i16 => .pc_Int16
  | .i32 => .pc_Int32
  | .i64 => .pc_Int64
  | .isize => .pc_ISize
  | .u8 => .pc_UInt8
  | .u16 => .pc_UInt16
  | .u32 => .pc_UInt32
  | .u64 => .pc_UInt64
  | .usize => .pc_USize
  | .f16 => .pc_Float16
  | .bf16 => .pc_BFloat16
  | .f32 => .pc_Float32
  | .f64 => .pc_Float64
  | .bool => .pc_Bool
  | .char => .pc_Char

def MachineScalar.bitWidth (ptrBits : Nat) : MachineScalar → Nat
  | .i8 | .u8 | .bool => 8
  | .i16 | .u16 | .f16 | .bf16 => 16
  | .i32 | .u32 | .f32 | .char => 32
  | .i64 | .u64 | .f64 => 64
  | .isize | .usize => ptrBits

def MachineScalar.isSignedInt : MachineScalar → Bool
  | .i8 | .i16 | .i32 | .i64 | .isize => true
  | _ => false

def MachineScalar.isUnsignedInt : MachineScalar → Bool
  | .u8 | .u16 | .u32 | .u64 | .usize => true
  | _ => false

def MachineScalar.isInt (m : MachineScalar) : Bool :=
  m.isSignedInt || m.isUnsignedInt

def MachineScalar.isFloat : MachineScalar → Bool
  | .f16 | .bf16 | .f32 | .f64 => true
  | _ => false

/-- D-89 `main()` return-type compatibility over canonical machine scalars. -/
def MachineScalar.isValidMainInt : MachineScalar → Bool
  | .i64 | .i32 => true
  | _ => false

theorem canonicalize_short_roundtrip (m : MachineScalar) :
    canonicalizeScalar m.toShortSurface = m := by
  cases m <;> rfl

theorem canonicalize_legacy_roundtrip (m : MachineScalar) :
    canonicalizeScalar m.toLegacySurface = m := by
  cases m <;> rfl

theorem canonicalize_short_eq_legacy (m : MachineScalar) :
    canonicalizeScalar m.toShortSurface = canonicalizeScalar m.toLegacySurface := by
  cases m <;> rfl

theorem canonicalize_surjective (m : MachineScalar) :
    ∃ s : SurfaceScalar, canonicalizeScalar s = m := by
  exact ⟨m.toShortSurface, canonicalize_short_roundtrip m⟩

theorem canonicalize_int_aliases_identical :
    canonicalizeScalar .lc_int = canonicalizeScalar .lc_i64 ∧
    canonicalizeScalar .lc_int = canonicalizeScalar .pc_Int ∧
    canonicalizeScalar .lc_int = canonicalizeScalar .pc_Int64 := by
  exact ⟨rfl, rfl, rfl⟩

theorem canonicalize_byte_aliases_identical :
    canonicalizeScalar .lc_byte = canonicalizeScalar .lc_u8 ∧
    canonicalizeScalar .lc_byte = canonicalizeScalar .pc_Byte ∧
    canonicalizeScalar .lc_byte = canonicalizeScalar .pc_UInt8 := by
  exact ⟨rfl, rfl, rfl⟩

theorem canonicalize_float_aliases_identical :
    canonicalizeScalar .lc_float = canonicalizeScalar .lc_f64 ∧
    canonicalizeScalar .lc_float = canonicalizeScalar .pc_Float ∧
    canonicalizeScalar .lc_float = canonicalizeScalar .pc_Float64 := by
  exact ⟨rfl, rfl, rfl⟩

theorem canonicalize_bool_char_aliases_identical :
    canonicalizeScalar .lc_bool = canonicalizeScalar .pc_Bool ∧
    canonicalizeScalar .lc_char = canonicalizeScalar .pc_Char := by
  exact ⟨rfl, rfl⟩

theorem bitWidth_positive_on_valid_ptr (m : MachineScalar) (ptrBits : Nat)
    (hptr : ptrBits = 32 ∨ ptrBits = 64) :
    m.bitWidth ptrBits > 0 := by
  rcases hptr with rfl | rfl <;> cases m <;> decide

theorem signed_unsigned_float_disjoint (m : MachineScalar) :
    ¬(m.isSignedInt = true ∧ m.isUnsignedInt = true) ∧
    ¬(m.isInt = true ∧ m.isFloat = true) := by
  cases m <;> decide

theorem main_return_parity_int_i64_i32 :
    (canonicalizeScalar .lc_int).isValidMainInt = true ∧
    (canonicalizeScalar .lc_i64).isValidMainInt = true ∧
    (canonicalizeScalar .lc_i32).isValidMainInt = true ∧
    (canonicalizeScalar .lc_isize).isValidMainInt = false ∧
    (canonicalizeScalar .lc_u8).isValidMainInt = false ∧
    (canonicalizeScalar .lc_bool).isValidMainInt = false := by
  decide

theorem zero_overhead_bitwidth_parity (m : MachineScalar) (ptrBits : Nat) :
    (canonicalizeScalar m.toShortSurface).bitWidth ptrBits =
    (canonicalizeScalar m.toLegacySurface).bitWidth ptrBits := by
  rw [canonicalize_short_eq_legacy]

-- ============================================================================
-- Section 3: Rule 1 — Automatic Type-Range Axioms & Exact Two's-Complement Bounds
-- ============================================================================

def signedMin (w : Nat) : Int := -(Int.ofNat (2 ^ (w - 1)))
def signedMax (w : Nat) : Int := Int.ofNat (2 ^ (w - 1)) - 1
def unsignedMax (w : Nat) : Int := Int.ofNat (2 ^ w) - 1

def inSignedRange (w : Nat) (z : Int) : Prop :=
  signedMin w ≤ z ∧ z ≤ signedMax w

def inUnsignedRange (w : Nat) (z : Int) : Prop :=
  0 ≤ z ∧ z ≤ unsignedMax w

/-- Rule-1 exact range bounds `(lo, hi)` for discrete machine scalars under `ptrBits ∈ {32, 64}`. -/
def rule1Range (ptrBits : Nat) : MachineScalar → Option (Int × Int)
  | .i8    => some (signedMin 8, signedMax 8)
  | .i16   => some (signedMin 16, signedMax 16)
  | .i32   => some (signedMin 32, signedMax 32)
  | .i64   => some (signedMin 64, signedMax 64)
  | .isize => some (signedMin ptrBits, signedMax ptrBits)
  | .u8    => some (0, unsignedMax 8)
  | .u16   => some (0, unsignedMax 16)
  | .u32   => some (0, unsignedMax 32)
  | .u64   => some (0, unsignedMax 64)
  | .usize => some (0, unsignedMax ptrBits)
  | .bool  => some (0, 1)
  | .char  => some (0, 0x10FFFF)
  | .f16 | .bf16 | .f32 | .f64 => none

theorem rule1_exact_i8_bounds :
    rule1Range 64 .i8 = some (-128, 127) := by rfl

theorem rule1_exact_u8_bounds :
    rule1Range 64 .u8 = some (0, 255) := by rfl

theorem rule1_exact_i16_u16_bounds :
    rule1Range 64 .i16 = some (-32768, 32767) ∧
    rule1Range 64 .u16 = some (0, 65535) := by
  exact ⟨rfl, rfl⟩

theorem rule1_exact_i32_u32_bounds :
    rule1Range 64 .i32 = some (-2147483648, 2147483647) ∧
    rule1Range 64 .u32 = some (0, 4294967295) := by
  exact ⟨rfl, rfl⟩

theorem rule1_exact_bool_char_bounds :
    rule1Range 64 .bool = some (0, 1) ∧
    rule1Range 64 .char = some (0, 1114111) := by
  exact ⟨rfl, rfl⟩

theorem rule1_nonempty_and_contains_zero (m : MachineScalar) (ptrBits : Nat)
    (hptr : ptrBits = 32 ∨ ptrBits = 64) :
    ∀ lo hi, rule1Range ptrBits m = some (lo, hi) → lo ≤ 0 ∧ 0 ≤ hi ∧ lo ≤ hi := by
  intro lo hi h
  rcases hptr with rfl | rfl <;> cases m <;> simp [rule1Range] at h
  all_goals
    rcases h with ⟨rfl, rfl⟩
    decide

theorem rule1_unsigned_nonneg (m : MachineScalar) (ptrBits : Nat)
    (hptr : ptrBits = 32 ∨ ptrBits = 64) (hu : m.isUnsignedInt = true) :
    ∀ lo hi, rule1Range ptrBits m = some (lo, hi) → lo = 0 := by
  intro lo hi h
  rcases hptr with rfl | rfl <;> cases m <;> simp [MachineScalar.isUnsignedInt] at hu
  all_goals
    simp [rule1Range] at h
    exact h.1.symm

theorem rule1_signed_strictly_neg_lo (m : MachineScalar) (ptrBits : Nat)
    (hptr : ptrBits = 32 ∨ ptrBits = 64) (hs : m.isSignedInt = true) :
    ∀ lo hi, rule1Range ptrBits m = some (lo, hi) → lo < 0 := by
  intro lo hi h
  rcases hptr with rfl | rfl <;> cases m <;> simp [MachineScalar.isSignedInt] at hs
  all_goals
    simp [rule1Range] at h
    rcases h with ⟨rfl, rfl⟩
    decide

theorem rule1_ptr32_subset_ptr64_isize_usize :
    signedMin 64 ≤ signedMin 32 ∧ signedMax 32 ≤ signedMax 64 ∧
    unsignedMax 32 ≤ unsignedMax 64 := by
  decide

theorem rule1_char_subset_u32 :
    (0 : Int) ≤ 0 ∧ (0x10FFFF : Int) ≤ unsignedMax 32 := by
  decide

-- ============================================================================
-- Section 4: Rules 2 & 3 — Unbounded ℤ Contracts vs. Bounded Runtime Overflow Bridging
-- ============================================================================

private theorem pow2_pos_int (k : Nat) : (0 : Int) < Int.ofNat (2 ^ k) := by
  have h : 0 < 2 ^ k := Nat.two_pow_pos k
  simp only [Int.ofNat_eq_natCast]
  omega

private theorem two_pow_pred_add (w : Nat) (hw : w ≥ 1) :
    Int.ofNat (2 ^ (w - 1)) + Int.ofNat (2 ^ (w - 1)) = Int.ofNat (2 ^ w) := by
  have h1 : w = (w - 1) + 1 := by omega
  have h2 : 2 ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by
    conv => lhs; rw [h1, Nat.pow_succ]
    omega
  simp only [Int.ofNat_eq_natCast]
  omega

/-- Fundamental Rule-3 Unsigned Overflow Bridging: whenever `0 ≤ z ≤ 2^w - 1`, wrapping is identity. -/
theorem rule3_unsigned_wrap_exact (w : Nat) (z : Int) (h : inUnsignedRange w z) :
    wrapUnsigned w z = z := by
  unfold wrapUnsigned inUnsignedRange unsignedMax at *
  dsimp only
  have hlo : 0 ≤ z := h.1
  have hhi : z < Int.ofNat (2 ^ w) := by omega
  have hz : z % Int.ofNat (2 ^ w) = z := Int.emod_eq_of_lt hlo hhi
  rw [hz]
  have hadd : (z + Int.ofNat (2 ^ w)) % Int.ofNat (2 ^ w) = z % Int.ofNat (2 ^ w) :=
    Int.add_emod_right z (Int.ofNat (2 ^ w))
  rw [hadd, hz]

/-- Fundamental Rule-3 Signed Overflow Bridging: whenever `-2^(w-1) ≤ z ≤ 2^(w-1)-1`, wrapping is identity. -/
theorem rule3_signed_wrap_exact (w : Nat) (hw : w ≥ 1) (z : Int) (h : inSignedRange w z) :
    wrapSigned w z = z := by
  unfold wrapSigned inSignedRange signedMin signedMax at *
  dsimp only
  have h2 := two_pow_pred_add w hw
  have hlo : 0 ≤ z + Int.ofNat (2 ^ (w - 1)) := by omega
  have hhi : z + Int.ofNat (2 ^ (w - 1)) < Int.ofNat (2 ^ w) := by omega
  have hm : (z + Int.ofNat (2 ^ (w - 1))) % Int.ofNat (2 ^ w) = z + Int.ofNat (2 ^ (w - 1)) :=
    Int.emod_eq_of_lt hlo hhi
  rw [hm]
  have hadd : (z + Int.ofNat (2 ^ (w - 1)) + Int.ofNat (2 ^ w)) % Int.ofNat (2 ^ w) =
      (z + Int.ofNat (2 ^ (w - 1))) % Int.ofNat (2 ^ w) :=
    Int.add_emod_right _ _
  rw [hadd, hm]
  omega

/-- Rule-3 Signed Addition Bridging: L0 mathematical proof `inSignedRange w (a + b)` discharges overflow trap. -/
theorem rule3_signed_add_bridge (w : Nat) (hw : w ≥ 1) (a b : Int)
    (hsafe : inSignedRange w (a + b)) :
    wrapSigned w (a + b) = a + b :=
  rule3_signed_wrap_exact w hw (a + b) hsafe

/-- Rule-3 Signed Subtraction Bridging. -/
theorem rule3_signed_sub_bridge (w : Nat) (hw : w ≥ 1) (a b : Int)
    (hsafe : inSignedRange w (a - b)) :
    wrapSigned w (a - b) = a - b :=
  rule3_signed_wrap_exact w hw (a - b) hsafe

/-- Rule-3 Signed Multiplication Bridging. -/
theorem rule3_signed_mul_bridge (w : Nat) (hw : w ≥ 1) (a b : Int)
    (hsafe : inSignedRange w (a * b)) :
    wrapSigned w (a * b) = a * b :=
  rule3_signed_wrap_exact w hw (a * b) hsafe

/-- Rule-3 Unsigned Addition Bridging. -/
theorem rule3_unsigned_add_bridge (w : Nat) (a b : Int)
    (hsafe : inUnsignedRange w (a + b)) :
    wrapUnsigned w (a + b) = a + b :=
  rule3_unsigned_wrap_exact w (a + b) hsafe

/-- Rule-3 Unsigned Subtraction Bridging (`a ≥ b` + `a ≤ 2^w - 1` discharges underflow). -/
theorem rule3_unsigned_sub_bridge (w : Nat) (a b : Int)
    (ha : inUnsignedRange w a) (hb : inUnsignedRange w b) (hge : a ≥ b) :
    wrapUnsigned w (a - b) = a - b := by
  apply rule3_unsigned_wrap_exact
  unfold inUnsignedRange at *
  omega

/-- Rule-3 Unsigned Multiplication Bridging. -/
theorem rule3_unsigned_mul_bridge (w : Nat) (a b : Int)
    (hsafe : inUnsignedRange w (a * b)) :
    wrapUnsigned w (a * b) = a * b :=
  rule3_unsigned_wrap_exact w (a * b) hsafe

/-- Rule-2 Mathematical ℤ Contract Arithmetic: `(a + b) + c = a + (b + c)` holds unconditionally in ℤ. -/
theorem rule2_contract_arith_assoc_comm (a b c : Int) :
    (a + b) + c = a + (b + c) ∧ a + b = b + a := by
  omega

/-- Rule-2/3 Widening Sum Safety: any two `i8` values sum safely inside `i16` (zero overflow). -/
theorem rule3_i8_sum_fits_i16 (a b : Int)
    (ha : inSignedRange 8 a) (hb : inSignedRange 8 b) :
    inSignedRange 16 (a + b) := by
  unfold inSignedRange signedMin signedMax at *
  have h8 : Int.ofNat (2 ^ (8 - 1)) = 128 := rfl
  have h16 : Int.ofNat (2 ^ (16 - 1)) = 32768 := rfl
  omega

/-- Rule-2/3 Widening Sum Safety: any two `u8` values sum safely inside `u16` (`[0, 510] ⊆ [0, 65535]`). -/
theorem rule3_u8_sum_fits_u16 (a b : Int)
    (ha : inUnsignedRange 8 a) (hb : inUnsignedRange 8 b) :
    inUnsignedRange 16 (a + b) := by
  unfold inUnsignedRange unsignedMax at *
  have h8 : Int.ofNat (2 ^ 8) = 256 := rfl
  have h16 : Int.ofNat (2 ^ 16) = 65536 := rfl
  omega

/-- Rule-2 Exact `wrapping { ... }` BitVec congruence: `wrapUnsigned w` always lands in `[0, 2^w - 1]`. -/
theorem rule2_wrapping_unsigned_in_range (w : Nat) (z : Int) :
    inUnsignedRange w (wrapUnsigned w z) := by
  unfold inUnsignedRange wrapUnsigned unsignedMax
  dsimp only
  have hm : (0 : Int) < Int.ofNat (2 ^ w) := pow2_pos_int w
  have h1 : 0 ≤ ((z % Int.ofNat (2 ^ w)) + Int.ofNat (2 ^ w)) % Int.ofNat (2 ^ w) :=
    Int.emod_nonneg _ (by omega)
  have h2 : ((z % Int.ofNat (2 ^ w)) + Int.ofNat (2 ^ w)) % Int.ofNat (2 ^ w) < Int.ofNat (2 ^ w) :=
    Int.emod_lt_of_pos _ hm
  omega

-- ============================================================================
-- Section 5: Rule 4 — One-Way Lossless Promotion, `E0703` Reverse Barrier & 0-Byte Erasure
-- ============================================================================

/-- Closed 0-byte mathematical ghost type universe matching `MathGhostKind` in `verify/math_machine_bridge.taut`. -/
inductive MathGhostType where
  | mgNat
  | mgMathInt
  | mgRat
  | mgReal
  | mgProp
  deriving DecidableEq, Repr

/-- Unified semantic type kind distinguishing machine scalars from 0-byte math ghost types. -/
inductive ValueTier where
  | machine (m : MachineScalar)
  | mathGhost (g : MathGhostType)
  deriving DecidableEq, Repr

/-- One-way lossless promotion predicate (`Machine → Math` in ghost/proof/contract contexts). -/
def allowsMachineToMath (src : MachineScalar) (dst : MathGhostType) (provedNonNeg : Bool) : Bool :=
  match dst with
  | .mgNat     => src.isUnsignedInt || (src.isSignedInt && provedNonNeg)
  | .mgMathInt => src.isInt
  | .mgRat     => src.isInt || src.isFloat
  | .mgReal    => src.isInt || src.isFloat
  | .mgProp    => src == .bool

/-- Fail-closed runtime boundary gate (`E0703` when false). -/
def canFlowToRuntime (inGhostCtx : Bool) : ValueTier → Bool
  | .machine _   => true
  | .mathGhost _ => inGhostCtx

/-- Runtime byte footprint emitted in MIR/KBC (`0` bytes for every mathematical ghost type). -/
def runtimeByteSize (ptrBits : Nat) : ValueTier → Nat
  | .machine m   => m.bitWidth ptrBits / 8
  | .mathGhost _ => 0

/-- Runtime symbol count emitted in MIR/KBC (`0` symbols for every mathematical ghost type). -/
def runtimeSymbolCount : ValueTier → Nat
  | .machine _   => 1
  | .mathGhost _ => 0

theorem rule4_unsigned_to_nat_always_lossless (m : MachineScalar) (hu : m.isUnsignedInt = true) :
    allowsMachineToMath m .mgNat false = true := by
  simp [allowsMachineToMath, hu]

theorem rule4_signed_to_nat_requires_nonneg_proof (m : MachineScalar) (hs : m.isSignedInt = true) :
    allowsMachineToMath m .mgNat false = false ∧
    allowsMachineToMath m .mgNat true = true := by
  have hu : m.isUnsignedInt = false := by cases m <;> simp_all [MachineScalar.isSignedInt, MachineScalar.isUnsignedInt]
  simp [allowsMachineToMath, hs, hu]

theorem rule4_all_machine_ints_to_math_int_lossless (m : MachineScalar) (hi : m.isInt = true) :
    allowsMachineToMath m .mgMathInt false = true := by
  simp [allowsMachineToMath, hi]

theorem rule4_unsigned_value_nat_roundtrip (w : Nat) (z : Int) (h : inUnsignedRange w z) :
    Int.ofNat z.toNat = z := by
  exact Int.toNat_of_nonneg h.1

theorem rule4_nonneg_signed_value_nat_roundtrip (z : Int) (h : 0 ≤ z) :
    Int.ofNat z.toNat = z := by
  exact Int.toNat_of_nonneg h

theorem rule4_reverse_barrier_rejects_all_math_types_in_runtime (g : MathGhostType) :
    canFlowToRuntime false (.mathGhost g) = false := by
  rfl

theorem rule4_math_types_allowed_in_ghost_ctx (g : MathGhostType) :
    canFlowToRuntime true (.mathGhost g) = true := by
  rfl

theorem rule4_machine_scalars_allowed_in_both_contexts (m : MachineScalar) (g : Bool) :
    canFlowToRuntime g (.machine m) = true := by
  rfl

theorem rule4_math_ghost_zero_bytes_erasure (g : MathGhostType) (ptrBits : Nat) :
    runtimeByteSize ptrBits (.mathGhost g) = 0 := by
  rfl

theorem rule4_math_ghost_zero_symbols_erasure (g : MathGhostType) :
    runtimeSymbolCount (.mathGhost g) = 0 := by
  rfl

-- ============================================================================
-- Section 6: Default-ON Anti-Hijacking Coherence Guard Soundness (`E0506`)
-- ============================================================================

/-- Closed core traits sealed against user/local/orphan overrides on built-in types. -/
inductive SealedTrait where
  | fromIntLit | fromFloatLit
  | eq | partialEq | ord | partialOrd
  | add | sub | mul | div | rem | neg
  | bitAnd | bitOr | bitXor | bitwise
  | zero | one
  deriving DecidableEq, Repr

/-- Target classification for `impl Trait for Target` (`isDistinct = true` for nominal `type Foo = int`). -/
inductive ImplTarget where
  | builtinScalar (s : SurfaceScalar)
  | builtinText
  | builtinUnit
  | builtinMath (g : MathGhostType)
  | transparentAlias (underlying : ImplTarget)
  | nominalDistinct (name : String)
  | userRecord (name : String)
  deriving DecidableEq, Repr

def unwrapTransparentAlias : ImplTarget → ImplTarget
  | .transparentAlias u => unwrapTransparentAlias u
  | other => other

def isSealedTarget : ImplTarget → Bool
  | .builtinScalar _ => true
  | .builtinText => true
  | .builtinUnit => true
  | .builtinMath _ => true
  | .transparentAlias u => isSealedTarget u
  | .nominalDistinct _ => false
  | .userRecord _ => false

/-- Default-ON Coherence Guard (`E0506` when returning `false`). -/
def coherenceAllowsImpl (isSealedTr : Bool) (tgt : ImplTarget) : Bool :=
  !(isSealedTr && isSealedTarget tgt)

/-- Effective literal evaluator when Coherence Guard enforces canonical `FromIntLit`. -/
def guardedLitEval (attemptOverride : Bool) (guardEnabled : Bool) (n : Nat) : Int :=
  if attemptOverride && !guardEnabled then hijackedLitEnv.ofNat n else canonicalLitEnv.ofNat n

theorem coherence_rejects_all_surface_scalars (s : SurfaceScalar) :
    coherenceAllowsImpl true (.builtinScalar s) = false := by
  rfl

theorem coherence_rejects_text_and_unit :
    coherenceAllowsImpl true .builtinText = false ∧
    coherenceAllowsImpl true .builtinUnit = false := by
  exact ⟨rfl, rfl⟩

theorem coherence_rejects_all_math_types (g : MathGhostType) :
    coherenceAllowsImpl true (.builtinMath g) = false := by
  rfl

theorem coherence_rejects_transparent_alias_bypass (t : ImplTarget) (hs : isSealedTarget t = true) :
    coherenceAllowsImpl true (.transparentAlias t) = false := by
  simp [coherenceAllowsImpl, isSealedTarget, hs]

theorem coherence_allows_nominal_distinct_type (nm : String) :
    coherenceAllowsImpl true (.nominalDistinct nm) = true := by
  rfl

theorem coherence_allows_user_record_type (nm : String) :
    coherenceAllowsImpl true (.userRecord nm) = true := by
  rfl

theorem coherence_allows_user_custom_trait_on_builtin (tgt : ImplTarget) :
    coherenceAllowsImpl false tgt = true := by
  rfl

theorem coherence_unwrap_preserves_sealed (t : ImplTarget) :
    isSealedTarget (unwrapTransparentAlias t) = isSealedTarget t := by
  induction t with
  | transparentAlias u ih => simp [unwrapTransparentAlias, isSealedTarget, ih]
  | _ => rfl

/-- Global Literal Non-Confusion Theorem: under Default-ON Coherence Guard, `0 ≠ 1` holds unconditionally. -/
theorem coherence_preserves_zero_ne_one (attemptOverride : Bool) :
    guardedLitEval attemptOverride true 0 ≠ guardedLitEval attemptOverride true 1 := by
  cases attemptOverride <;> decide

-- ============================================================================
-- Section 7: Default-ON Refuto-Style `requires` Vacuity & Difference-Graph Soundness (`E0415`)
-- ============================================================================

/-- Exact interval with optional lower/upper bounds (so `u64` / `Nat` never truncate `hi` at `2^63 - 1`). -/
structure ExactBound where
  hasLo : Bool
  lo    : Int
  hasHi : Bool
  hi    : Int
  deriving DecidableEq, Repr

def ExactBound.sat (b : ExactBound) (v : Int) : Prop :=
  (b.hasLo = true → b.lo ≤ v) ∧ (b.hasHi = true → v ≤ b.hi)

def ExactBound.isEmpty (b : ExactBound) : Bool :=
  b.hasLo && b.hasHi && decide (b.lo > b.hi)

def ExactBound.inter (a b : ExactBound) : ExactBound :=
  let hlo := a.hasLo || b.hasLo
  let lo := if a.hasLo && b.hasLo then max a.lo b.lo else if a.hasLo then a.lo else b.lo
  let hhi := a.hasHi || b.hasHi
  let hi := if a.hasHi && b.hasHi then min a.hi b.hi else if a.hasHi then a.hi else b.hi
  ⟨hlo, lo, hhi, hi⟩

theorem exactBound_empty_unsat (b : ExactBound) (he : b.isEmpty = true) :
    ∀ v : Int, ¬ b.sat v := by
  intro v ⟨hlo, hhi⟩
  unfold ExactBound.isEmpty at he
  cases hl : b.hasLo <;> cases hh : b.hasHi <;> simp [hl, hh] at he
  have h1 := hlo hl
  have h2 := hhi hh
  omega

theorem exactBound_inter_sound (a b : ExactBound) (v : Int)
    (ha : a.sat v) (hb : b.sat v) :
    (a.inter b).sat v := by
  unfold ExactBound.inter ExactBound.sat at *
  rcases ha with ⟨ha1, ha2⟩
  rcases hb with ⟨hb1, hb2⟩
  constructor
  · cases hla : a.hasLo <;> cases hlb : b.hasLo <;> simp
    · exact hb1 hlb
    · exact ha1 hla
    · have h1 := ha1 hla; have h2 := hb1 hlb; omega
  · cases hha : a.hasHi <;> cases hhb : b.hasHi <;> simp
    · exact hb2 hhb
    · exact ha2 hha
    · have h1 := ha2 hha; have h2 := hb2 hhb; omega

theorem vacuity_interval_disjoint_unsat (lo1 hi1 lo2 hi2 : Int)
    (hdisj : hi1 < lo2 ∨ hi2 < lo1) :
    ∀ v : Int, ¬((lo1 ≤ v ∧ v ≤ hi1) ∧ (lo2 ≤ v ∧ v ≤ hi2)) := by
  intro v ⟨⟨_, _⟩, ⟨_, _⟩⟩
  omega

theorem vacuity_eq_distinct_consts_unsat (c1 c2 : Int) (hne : c1 ≠ c2) :
    ∀ v : Int, ¬(v = c1 ∧ v = c2) := by
  intro v ⟨h1, h2⟩
  exact hne (h1.symm.trans h2)

theorem vacuity_u64_exact_bound_honest_hi :
    let u64b : ExactBound := ⟨true, 0, false, 0⟩
    u64b.sat (Int.ofNat (2 ^ 63)) ∧ ¬ u64b.sat (-1) := by
  constructor
  · simp [ExactBound.sat]
  · simp [ExactBound.sat]

theorem vacuity_u64_neg_requires_unsat :
    let u64b : ExactBound := ⟨true, 0, false, 0⟩
    let reqLt0 : ExactBound := ⟨false, 0, true, -1⟩
    (u64b.inter reqLt0).isEmpty = true := by
  decide

theorem vacuity_i8_gt_127_requires_unsat :
    let i8b : ExactBound := ⟨true, -128, true, 127⟩
    let reqGt127 : ExactBound := ⟨true, 128, false, 0⟩
    (i8b.inter reqGt127).isEmpty = true := by
  decide

/-- Difference-constraint edge `u - v ≤ d`. -/
structure DiffEdge where
  src    : Nat
  dst    : Nat
  weight : Int
  deriving DecidableEq, Repr

def DiffEdge.sat (env : Nat → Int) (e : DiffEdge) : Prop :=
  env e.src - env e.dst ≤ e.weight

/-- Telescoping sum along a chain of difference edges `v₀ → v₁ → ... → vₖ`. -/
def pathWeight : List DiffEdge → Int
  | [] => 0
  | e :: es => e.weight + pathWeight es

def validChain : Nat → Nat → List DiffEdge → Prop
  | s, t, [] => s = t
  | s, t, e :: es => e.src = s ∧ validChain e.dst t es

theorem diff_chain_telescope (env : Nat → Int) (s t : Nat) (es : List DiffEdge)
    (hchain : validChain s t es)
    (hsat : ∀ e ∈ es, e.sat env) :
    env s - env t ≤ pathWeight es := by
  induction es generalizing s with
  | nil =>
    simp [validChain] at hchain
    subst hchain
    simp [pathWeight]
  | cons e rest ih =>
    rcases hchain with ⟨hsrc, hrest⟩
    have he : e.sat env := hsat e (List.Mem.head rest)
    have htail : env e.dst - env t ≤ pathWeight rest :=
      ih e.dst hrest (fun x hx => hsat x (List.Mem.tail e hx))
    unfold DiffEdge.sat at he
    rw [hsrc] at he
    simp only [pathWeight]
    omega

/-- Fundamental Bellman-Ford Negative-Cycle Refutation Soundness: any negative cycle proves `False`. -/
theorem vacuity_negative_cycle_unsat (env : Nat → Int) (s : Nat) (es : List DiffEdge)
    (hcyc : validChain s s es)
    (hsat : ∀ e ∈ es, e.sat env)
    (hneg : pathWeight es < 0) :
    False := by
  have htel := diff_chain_telescope env s s es hcyc hsat
  omega

/-- Bound-Propagation Across Difference Edge Soundness (`lo_u > hi_v + d ∧ u - v ≤ d → False`). -/
theorem vacuity_diff_bound_prop_unsat (u v loU hiV d : Int)
    (hu : loU ≤ u) (hv : v ≤ hiV) (hedge : u - v ≤ d) (hcontra : loU > hiV + d) :
    False := by
  omega

/-- Disjunction Honesty: `P ∨ Q` is UNSAT iff BOTH `P` and `Q` are independently UNSAT. -/
theorem vacuity_disj_unsat_iff (P Q : Prop) :
    (¬(P ∨ Q)) ↔ (¬P ∧ ¬Q) := by
  constructor
  · intro h
    exact ⟨fun hp => h (Or.inl hp), fun hq => h (Or.inr hq)⟩
  · intro ⟨hnp, hnq⟩ hpq
    cases hpq with
    | inl hp => exact hnp hp
    | inr hq => exact hnq hq

-- ============================================================================
-- Axiom-Cleanliness Sanity Checks (Standard Lean 4 Kernel Axioms ONLY)
-- ============================================================================

#print axioms red_local_from_int_lit_hijack_proves_zero_eq_one
#print axioms rule3_signed_wrap_exact
#print axioms rule3_unsigned_wrap_exact
#print axioms rule4_reverse_barrier_rejects_all_math_types_in_runtime
#print axioms coherence_preserves_zero_ne_one
#print axioms vacuity_negative_cycle_unsat

end D90PrimitivesCoherenceSoundness
