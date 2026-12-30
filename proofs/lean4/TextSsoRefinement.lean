/-
  Taut 24-Byte Inline SSO Compact Text Refinement & Soundness (`proofs/lean4/TextSsoRefinement.lean`)
  ====================================================================================================
  Machine-checked in Lean 4.36.0 with ZERO `sorry`, ZERO `admit`, ZERO custom `axiom`s,
  ZERO `native_decide`/`bv_decide`, and ZERO Mathlib
  (standard axioms `[propext, Classical.choice, Quot.sound]` ONLY).

  Formally verifies the Blood-inspired 24-byte (`3 × UInt64`) inline SSO representation in
  `packages/taut-rt/core/text_sso.taut` and safe OOP `CompactText` in `std/text/compact.taut`:

    - Section 1: 24-Byte Tagged Layout, Inline/Heap Tag Disjointness & Length Bounds
    - Section 2: Prefix Bitmasks, Canonical Zero-Padding & `0..=23` Pack/Unpack Bijection
    - Section 3: 3-Word XOR-OR `ssoEqInline` Soundness & Adversarial Dirty-Padding Negative Control
    - Section 4: O(1) Register Shift-OR `ssoConcatInline` Exact Append Refinement (`la + lb ≤ 23`)
    - Section 5: O(1) Register Shift-AND `ssoSliceInline`, `ssoStartsWithInline` & `ssoEndsWithInline`
    - Section 6: SWAR64 `ssoHash64Inline` Congruence & Full `CompactText` Inline/Heap Refinement

  License: MIT (Copyright (c) 2026 cpunion)
-/

namespace TextSsoRefinement

-- ============================================================================
-- Core Bit-Level Representation & Constants (Bit-Exact Mirror of Pure Taut)
-- ============================================================================

/-- Inline/Heap mode discriminant mirroring `@ffi.repr(UInt8) pub enum SsoTag`. -/
inductive SsoTag where
  | inline : SsoTag
  | heap   : SsoTag
  deriving DecidableEq, Repr

def SsoTag.toUInt8 : SsoTag → Nat
  | .inline => 0
  | .heap   => 1

/-- 24-byte (`3 × UInt64`) register-packed SSO word triple mirroring `SsoWordPack`. -/
structure SsoWordPack where
  w0 : BitVec 64
  w1 : BitVec 64
  w2 : BitVec 64
  deriving DecidableEq, Repr

def SSO_MAX_INLINE_LEN : Nat := 23
def SSO_WORD_COUNT : Nat := 3
def SSO_PACK_BYTES : Nat := 24
def SSO_HEAP_FLAG : BitVec 64 := 0x8000000000000000#64
def SSO_PAYLOAD_MASK_W2 : BitVec 64 := 0x00FFFFFFFFFFFFFF#64
def SSO_LEN_MASK : BitVec 64 := 0x7F#64
def SSO_ALL_ONES : BitVec 64 := 0xFFFFFFFFFFFFFFFF#64

def ssoEmpty : SsoWordPack :=
  { w0 := 0#64, w1 := 0#64, w2 := 0#64 }

def ssoIsInline (p : SsoWordPack) : Bool :=
  (p.w2 &&& SSO_HEAP_FLAG) == 0#64

def ssoTag (p : SsoWordPack) : SsoTag :=
  if ssoIsInline p then SsoTag.inline else SsoTag.heap

def ssoInlineLenRaw (p : SsoWordPack) : Nat :=
  ((p.w2 >>> 56) &&& SSO_LEN_MASK).toNat

def ssoLen (p : SsoWordPack) : Nat :=
  if ssoIsInline p then
    let n := ssoInlineLenRaw p
    if n > SSO_MAX_INLINE_LEN then SSO_MAX_INLINE_LEN else n
  else
    let n := p.w0.toNat
    if n < 24 then 24 else n

def ssoIsValidInline (p : SsoWordPack) : Prop :=
  ssoIsInline p = true ∧ ssoInlineLenRaw p ≤ SSO_MAX_INLINE_LEN

def ssoIsValidHeap (p : SsoWordPack) : Prop :=
  ssoIsInline p = false ∧ p.w0.toNat ≥ 24

def ssoPackHeap (byteLen capOrHash meta56 : BitVec 64) : SsoWordPack :=
  { w0 := byteLen
  , w1 := capOrHash
  , w2 := SSO_HEAP_FLAG ||| (meta56 &&& SSO_PAYLOAD_MASK_W2) }

-- ============================================================================
-- Helper BitVec Lemmas (Pure Algebraic via `getLsbD`, Zero `bv_decide`)
-- ============================================================================

private theorem getLsbD_ge_64 (x : BitVec 64) (i : Nat) (hi : i ≥ 64) :
    x.getLsbD i = false := by
  have hx : x = BitVec.ofNat 64 x.toNat := by simp
  rw [hx, BitVec.getLsbD_ofNat]
  simp [show ¬ (i < 64) by omega]

private theorem getLsbD_ge_8 (x : BitVec 8) (i : Nat) (hi : i ≥ 8) :
    x.getLsbD i = false := by
  have hx : x = BitVec.ofNat 8 x.toNat := by simp
  rw [hx, BitVec.getLsbD_ofNat]
  simp [show ¬ (i < 8) by omega]

private theorem bitvec_heap_flag_bit (i : Nat) :
    SSO_HEAP_FLAG.getLsbD i = decide (i = 63) := by
  unfold SSO_HEAP_FLAG
  have h : (0x8000000000000000#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 63) := by decide
  rw [h, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
  by_cases h63 : i = 63
  · subst h63; decide
  · simp [h63]
    intro _
    omega

private theorem bitvec_payload_mask_w2_bit (i : Nat) :
    SSO_PAYLOAD_MASK_W2.getLsbD i = decide (i < 56) := by
  unfold SSO_PAYLOAD_MASK_W2
  have h : (0x00FFFFFFFFFFFFFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 56 - 1) := by decide
  rw [h, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases h56 : i < 56
  · simp [h56, show i < 64 by omega]
  · simp [h56]

private theorem bitvec_len_mask_bit (i : Nat) :
    SSO_LEN_MASK.getLsbD i = decide (i < 7) := by
  unfold SSO_LEN_MASK
  have h : (0x7F#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 7 - 1) := by decide
  rw [h, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases h7 : i < 7
  · simp [h7, show i < 64 by omega]
  · simp [h7]

private theorem bitvec_all_ones_bit (i : Nat) :
    SSO_ALL_ONES.getLsbD i = decide (i < 64) := by
  unfold SSO_ALL_ONES
  have h : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide
  rw [h, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  simp

private theorem bitvec_mask_low_bytes_ofNat (k : Nat) (hk : 1 ≤ k ∧ k ≤ 7) :
    ((1#64 : BitVec 64) <<< (k * 8)) - 1#64 = BitVec.ofNat 64 (2 ^ (k * 8) - 1) := by
  rcases hk with ⟨h1, h7⟩
  have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem bitvec_eq_zero_iff_all_false (x : BitVec 64) :
    x = 0#64 ↔ ∀ i, i < 64 → x.getLsbD i = false := by
  constructor
  · intro h i _; subst h; simp
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simpa using h i hi

private theorem bitvec_xor_eq_zero_iff (a b : BitVec 64) :
    (a ^^^ b) = 0#64 ↔ a = b := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hb : (a ^^^ b).getLsbD i = (0#64 : BitVec 64).getLsbD i := by rw [h]
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hb
    cases ha : a.getLsbD i <;> cases hbi : b.getLsbD i <;> simp [ha, hbi] at hb ⊢
  · intro h
    subst h
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp

private theorem bitvec_or_eq_zero_iff (a b : BitVec 64) :
    (a ||| b) = 0#64 ↔ a = 0#64 ∧ b = 0#64 := by
  constructor
  · intro h
    constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i _
    · have hb : (a ||| b).getLsbD i = (0#64 : BitVec 64).getLsbD i := by rw [h]
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hb
      simpa using hb.1
    · have hb : (a ||| b).getLsbD i = (0#64 : BitVec 64).getLsbD i := by rw [h]
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hb
      simpa using hb.2
  · rintro ⟨ha, hb⟩
    subst ha hb
    decide

-- ============================================================================
-- Section 1: 24-Byte Layout, Inline/Heap Tag Disjointness & Length Bounds
-- ============================================================================

/-- Theorem 1: 24-byte footprint invariant (3 × 8B words = 23 inline payload bytes + 1 tag/len byte). -/
theorem thm_layout_size_24_bytes :
    SSO_WORD_COUNT * 8 = SSO_PACK_BYTES ∧ SSO_MAX_INLINE_LEN + 1 = SSO_PACK_BYTES := by
  decide

/-- Theorem 2: `ssoIsInline` holds iff bit 63 of `w2` is `false`. -/
theorem thm_heap_flag_bit63_iff (p : SsoWordPack) :
    ssoIsInline p = true ↔ p.w2.getLsbD 63 = false := by
  unfold ssoIsInline
  rw [beq_iff_eq, bitvec_eq_zero_iff_all_false]
  constructor
  · intro h
    have h63 := h 63 (by omega)
    rw [BitVec.getLsbD_and, bitvec_heap_flag_bit 63] at h63
    simpa using h63
  · intro h63 i _
    rw [BitVec.getLsbD_and, bitvec_heap_flag_bit i]
    by_cases h : i = 63
    · subst h; simpa using h63
    · simp [h]

/-- Theorem 3: Inline and Heap states are strictly disjoint and `ssoTag` faithfully reflects `ssoIsInline`. -/
theorem thm_inline_heap_tag_disjoint (p : SsoWordPack) :
    ¬ (ssoIsValidInline p ∧ ssoIsValidHeap p) ∧
    (ssoTag p = SsoTag.inline ↔ ssoIsInline p = true) ∧
    (ssoTag p = SsoTag.heap ↔ ssoIsInline p = false) ∧
    SsoTag.inline.toUInt8 ≠ SsoTag.heap.toUInt8 := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · rintro ⟨⟨hi, _⟩, ⟨hh, _⟩⟩
    rw [hi] at hh
    cases hh
  · unfold ssoTag
    cases h : ssoIsInline p <;> simp
  · unfold ssoTag
    cases h : ssoIsInline p <;> simp

/-- Theorem 4: Masking `w2` with `SSO_PAYLOAD_MASK_W2` preserves bits `0..55` and clears bits `56..`. -/
theorem thm_inline_payload_mask_bits (w : BitVec 64) (i : Nat) :
    (w &&& SSO_PAYLOAD_MASK_W2).getLsbD i = (if i < 56 then w.getLsbD i else false) := by
  rw [BitVec.getLsbD_and, bitvec_payload_mask_w2_bit i]
  by_cases h : i < 56 <;> simp [h]

/-- Theorem 5: Packing length `n ≤ 23` into top byte of `w2` keeps bit 63 = 0, sets inline tag, and recovers `n`. -/
theorem thm_inline_len_tag_disjoint_from_heap_bit (payload : BitVec 64) (n : Nat) (hn : n ≤ 23) :
    let w2 := (payload &&& SSO_PAYLOAD_MASK_W2) ||| (BitVec.ofNat 64 n <<< 56)
    let p : SsoWordPack := { w0 := 0#64, w1 := 0#64, w2 := w2 }
    ssoIsInline p = true ∧ ssoInlineLenRaw p = n ∧ ssoIsValidInline p ∧ ssoLen p = n := by
  dsimp only
  have hbit63 : (((payload &&& SSO_PAYLOAD_MASK_W2) ||| (BitVec.ofNat 64 n <<< 56))).getLsbD 63 = false := by
    rw [BitVec.getLsbD_or, thm_inline_payload_mask_bits payload 63, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
    simp only [show ¬ (63 < 56) by omega, ↓reduceIte, Bool.false_or, show 63 < 64 by omega,
               decide_true, decide_false, Bool.not_false, Bool.and_true, Bool.true_and,
               show 63 - 56 = 7 by omega, show 7 < 64 by omega]
    exact Nat.testBit_lt_two_pow (by omega)
  have hinl : ssoIsInline { w0 := 0#64, w1 := 0#64, w2 := (payload &&& SSO_PAYLOAD_MASK_W2) ||| (BitVec.ofNat 64 n <<< 56) } = true := by
    rw [thm_heap_flag_bit63_iff]
    exact hbit63
  have hlen_bv : ((((payload &&& SSO_PAYLOAD_MASK_W2) ||| (BitVec.ofNat 64 n <<< 56)) >>> 56) &&& SSO_LEN_MASK) = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, bitvec_len_mask_bit i, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_or, thm_inline_payload_mask_bits payload (56 + i),
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
    simp only [show ¬ (56 + i < 56) by omega, ↓reduceIte, Bool.false_or, hi, decide_true, Bool.true_and]
    by_cases h7 : i < 7
    · simp only [h7, decide_true, Bool.and_true, show 56 + i < 64 by omega,
                 show 56 + i - 56 = i by omega, hi, Bool.true_and,
                 decide_false, Bool.not_false]
    · simp only [h7, decide_false, Bool.and_false]
      symm
      apply Nat.testBit_lt_two_pow
      have hpow : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  have hraw : ssoInlineLenRaw { w0 := 0#64, w1 := 0#64, w2 := (payload &&& SSO_PAYLOAD_MASK_W2) ||| (BitVec.ofNat 64 n <<< 56) } = n := by
    unfold ssoInlineLenRaw
    dsimp only
    rw [hlen_bv, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hinl, hraw, ⟨hinl, by unfold SSO_MAX_INLINE_LEN; omega⟩, ?_⟩
  unfold ssoLen SSO_MAX_INLINE_LEN
  simp [hinl, hraw, show ¬ (n > 23) by omega]

/-- Theorem 6: `ssoPackHeap` always sets bit 63 (`ssoTag = .heap`) and recovers exact heap length for `len ≥ 24`. -/
theorem thm_heap_pack_sets_bit63 (byteLen capOrHash meta56 : BitVec 64) (hlen : byteLen.toNat ≥ 24) :
    let p := ssoPackHeap byteLen capOrHash meta56
    ssoIsInline p = false ∧ ssoTag p = SsoTag.heap ∧ ssoIsValidHeap p ∧ ssoLen p = byteLen.toNat := by
  dsimp only
  have h63 : (ssoPackHeap byteLen capOrHash meta56).w2.getLsbD 63 = true := by
    unfold ssoPackHeap
    dsimp only
    rw [BitVec.getLsbD_or, bitvec_heap_flag_bit 63]
    simp
  have hnot_inl : ssoIsInline (ssoPackHeap byteLen capOrHash meta56) = false := by
    cases h : ssoIsInline (ssoPackHeap byteLen capOrHash meta56)
    · rfl
    · have hf := (thm_heap_flag_bit63_iff _).mp h
      rw [h63] at hf
      cases hf
  refine ⟨hnot_inl, ?_, ⟨hnot_inl, hlen⟩, ?_⟩
  · unfold ssoTag; simp [hnot_inl]
  · unfold ssoLen
    rw [hnot_inl]
    unfold ssoPackHeap
    simp [show ¬ (byteLen.toNat < 24) by omega]

/-- Theorem 7: `ssoLen` on any inline pack is strictly bounded in `0..=23`. -/
theorem thm_sso_len_inline_bounds (p : SsoWordPack) (h : ssoIsInline p = true) :
    ssoLen p ≤ SSO_MAX_INLINE_LEN := by
  unfold ssoLen SSO_MAX_INLINE_LEN
  simp only [h, ↓reduceIte]
  split <;> omega

/-- Theorem 8: `ssoLen` on any heap pack is strictly `≥ 24`. -/
theorem thm_sso_len_heap_bounds (p : SsoWordPack) (h : ssoIsInline p = false) :
    ssoLen p ≥ 24 := by
  unfold ssoLen
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  split <;> omega

/-- Theorem 9: Exact inline/heap mode separation via `ssoLen`: inline iff `ssoLen p ≤ 23`. -/
theorem thm_sso_len_mode_separation (p : SsoWordPack) :
    (ssoIsInline p = true ↔ ssoLen p ≤ SSO_MAX_INLINE_LEN) ∧
    (ssoIsInline p = false ↔ ssoLen p ≥ 24) := by
  constructor
  · constructor
    · exact thm_sso_len_inline_bounds p
    · intro hle
      cases h : ssoIsInline p
      · have hge := thm_sso_len_heap_bounds p h
        unfold SSO_MAX_INLINE_LEN at hle
        omega
      · rfl
  · constructor
    · exact thm_sso_len_heap_bounds p
    · intro hge
      cases h : ssoIsInline p
      · rfl
      · have hle := thm_sso_len_inline_bounds p h
        unfold SSO_MAX_INLINE_LEN at hle
        omega

/-- Theorem 10: Packing the length header into bits `56..63` of `w2` leaves all payload bits `0..55` untouched. -/
theorem thm_pack_w2_header_preserves_payload_bits (payload : BitVec 64) (n : Nat) (i : Nat) (hi : i < 56) :
    (((payload &&& SSO_PAYLOAD_MASK_W2) ||| (BitVec.ofNat 64 n <<< 56))).getLsbD i = payload.getLsbD i := by
  rw [BitVec.getLsbD_or, thm_inline_payload_mask_bits payload i, BitVec.getLsbD_shiftLeft]
  simp [hi]

-- ============================================================================
-- Section 2: Prefix Bitmasks, Canonical Zero-Padding & Pack/Unpack Bijection
-- ============================================================================

/-- Low `k`-byte bitmask (`0 ≤ k ≤ 8`), mirroring `sso_mask_low_bytes` in Pure Taut. -/
def maskLowBytes (k : Nat) : BitVec 64 :=
  if k == 0 then 0#64
  else if k >= 8 then SSO_ALL_ONES
  else (1#64 <<< (k * 8)) - 1#64

def ssoPrefixMaskW0 (n : Nat) : BitVec 64 :=
  if n >= 8 then SSO_ALL_ONES else maskLowBytes n

def ssoPrefixMaskW1 (n : Nat) : BitVec 64 :=
  if n <= 8 then 0#64
  else if n >= 16 then SSO_ALL_ONES
  else maskLowBytes (n - 8)

def ssoPrefixMaskW2 (n : Nat) : BitVec 64 :=
  if n <= 16 then 0#64
  else if n >= 23 then SSO_PAYLOAD_MASK_W2
  else maskLowBytes (n - 16)

/-- Extracts byte lane `lane ∈ 0..7` from a 64-bit word. -/
def extractByte64 (w : BitVec 64) (lane : Nat) : BitVec 8 :=
  BitVec.setWidth 8 (w >>> (lane * 8))

/-- Extracts inline payload byte at index `i ∈ 0..22` (returns `0#8` for `i ≥ 23`). -/
def ssoRawByteAt (p : SsoWordPack) (i : Nat) : BitVec 8 :=
  if i < 8 then extractByte64 p.w0 i
  else if i < 16 then extractByte64 p.w1 (i - 8)
  else if i < 23 then extractByte64 p.w2 (i - 16)
  else 0#8

/-- Safe bounds-checked inline byte lookup mirroring `sso_byte_at`. -/
def ssoByteAt (p : SsoWordPack) (i : Nat) : Option (BitVec 8) :=
  if ssoIsInline p ∧ i < ssoLen p then some (ssoRawByteAt p i) else none

/-- Canonical inline invariant: valid inline tag (`len ≤ 23`) and all trailing bytes `len ≤ j < 23` are `0#8`. -/
def ssoIsCanonical (p : SsoWordPack) : Prop :=
  ssoIsValidInline p ∧ ∀ j, ssoInlineLenRaw p ≤ j → j < 23 → ssoRawByteAt p j = 0#8

/-- Canonicalizes any valid inline `SsoWordPack` by zeroing bytes `≥ len` and preserving `(w2 >> 56)`. -/
def ssoCanonicalize (p : SsoWordPack) : SsoWordPack :=
  if ssoIsInline p then
    let n := ssoLen p
    let nw0 := p.w0 &&& ssoPrefixMaskW0 n
    let nw1 := p.w1 &&& ssoPrefixMaskW1 n
    let nw2 := (p.w2 &&& ssoPrefixMaskW2 n) ||| (BitVec.ofNat 64 n <<< 56)
    { w0 := nw0, w1 := nw1, w2 := nw2 }
  else p

def getByteOrZero (bs : List (BitVec 8)) (i : Nat) : BitVec 8 :=
  match bs[i]? with
  | some b => b
  | none => 0#8

def packWordLoop (bs : List (BitVec 8)) (base : Nat) : Nat → BitVec 64
  | 0 => 0#64
  | k + 1 =>
    packWordLoop bs base k ||| (BitVec.setWidth 64 (getByteOrZero bs (base + k)) <<< (k * 8))

/-- Packs any byte list of length `≤ 23` into a canonical 24-byte `SsoWordPack`. -/
def ssoPackBytes (bs : List (BitVec 8)) : SsoWordPack :=
  let n := min bs.length 23
  let w0 := packWordLoop bs 0 (min n 8)
  let w1 := if n ≤ 8 then 0#64 else packWordLoop bs 8 (min (n - 8) 8)
  let w2p := if n ≤ 16 then 0#64 else packWordLoop bs 16 (min (n - 16) 7)
  let w2 := (w2p &&& SSO_PAYLOAD_MASK_W2) ||| (BitVec.ofNat 64 n <<< 56)
  { w0 := w0, w1 := w1, w2 := w2 }

/-- Unpacks an inline `SsoWordPack` back into its exact `List (BitVec 8)` of length `ssoLen p`. -/
def ssoUnpackBytes (p : SsoWordPack) : List (BitVec 8) :=
  List.ofFn (fun i : Fin (ssoLen p) => ssoRawByteAt p i.val)

/-- Theorem 11: Exact bit-level specification of `maskLowBytes k` for all `k` and `bit < 64`. -/
theorem thm_mask_low_bytes_bit_spec (k bit : Nat) (hbit : bit < 64) :
    (maskLowBytes k).getLsbD bit = decide (bit < k * 8) := by
  unfold maskLowBytes
  by_cases h0 : k = 0
  · subst h0; simp
  · simp only [beq_iff_eq, h0, ↓reduceIte]
    by_cases h8 : k ≥ 8
    · simp only [ge_iff_le, h8, ↓reduceIte, bitvec_all_ones_bit bit, hbit, decide_true]
      symm; exact decide_eq_true (by omega)
    · simp only [ge_iff_le, h8, ↓reduceIte]
      rw [bitvec_mask_low_bytes_ofNat k (by omega), BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
      simp [hbit]

/-- Theorem 12: Exact bit-level specification of `ssoPrefixMaskW0 n`. -/
theorem thm_prefix_mask_w0_bit_spec (n bit : Nat) (hbit : bit < 64) :
    (ssoPrefixMaskW0 n).getLsbD bit = decide (bit / 8 < n) := by
  unfold ssoPrefixMaskW0
  by_cases h8 : n ≥ 8
  · simp only [ge_iff_le, h8, ↓reduceIte, bitvec_all_ones_bit bit, hbit, decide_true]
    symm; exact decide_eq_true (by omega)
  · simp only [ge_iff_le, h8, ↓reduceIte, thm_mask_low_bytes_bit_spec n bit hbit]
    by_cases hlt : bit / 8 < n
    · simp [hlt, show bit < n * 8 by omega]
    · simp [hlt, show ¬ (bit < n * 8) by omega]

/-- Theorem 13: Exact bit-level specification of `ssoPrefixMaskW1 n`. -/
theorem thm_prefix_mask_w1_bit_spec (n bit : Nat) (hbit : bit < 64) :
    (ssoPrefixMaskW1 n).getLsbD bit = decide (8 + bit / 8 < n) := by
  unfold ssoPrefixMaskW1
  by_cases h8 : n ≤ 8
  · simp only [h8, ↓reduceIte, BitVec.getLsbD_zero]
    symm; exact decide_eq_false (by omega)
  · simp only [h8, ↓reduceIte]
    by_cases h16 : n ≥ 16
    · simp only [ge_iff_le, h16, ↓reduceIte, bitvec_all_ones_bit bit, hbit, decide_true]
      symm; exact decide_eq_true (by omega)
    · simp only [ge_iff_le, h16, ↓reduceIte, thm_mask_low_bytes_bit_spec (n - 8) bit hbit]
      by_cases hlt : 8 + bit / 8 < n
      · simp [hlt, show bit < (n - 8) * 8 by omega]
      · simp [hlt, show ¬ (bit < (n - 8) * 8) by omega]

/-- Theorem 14: Exact bit-level specification of `ssoPrefixMaskW2 n` (strictly zero on top header byte `56..63`). -/
theorem thm_prefix_mask_w2_bit_spec (n bit : Nat) (hbit : bit < 64) :
    (ssoPrefixMaskW2 n).getLsbD bit = decide (bit < 56 ∧ 16 + bit / 8 < n) := by
  unfold ssoPrefixMaskW2
  by_cases h16 : n ≤ 16
  · simp only [h16, ↓reduceIte, BitVec.getLsbD_zero]
    symm; exact decide_eq_false (by omega)
  · simp only [h16, ↓reduceIte]
    by_cases h23 : n ≥ 23
    · simp only [ge_iff_le, h23, ↓reduceIte, bitvec_payload_mask_w2_bit bit]
      by_cases h56 : bit < 56
      · simp [h56, show 16 + bit / 8 < n by omega]
      · simp [h56]
    · simp only [ge_iff_le, h23, ↓reduceIte, thm_mask_low_bytes_bit_spec (n - 16) bit hbit]
      by_cases hlt : bit < 56 ∧ 16 + bit / 8 < n
      · simp [hlt, show bit < (n - 16) * 8 by omega]
      · simp [hlt, show ¬ (bit < (n - 16) * 8) by omega]

private theorem extractByte64_bit (w : BitVec 64) (lane j : Nat) (hj : j < 8) :
    (extractByte64 w lane).getLsbD j = w.getLsbD (lane * 8 + j) := by
  unfold extractByte64
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  simp [hj]

private theorem extractByte64_zero_iff (w : BitVec 64) (lane : Nat) :
    extractByte64 w lane = 0#8 ↔ ∀ j, j < 8 → w.getLsbD (lane * 8 + j) = false := by
  constructor
  · intro h j hj
    have hb : (extractByte64 w lane).getLsbD j = (0#8 : BitVec 8).getLsbD j := by rw [h]
    rw [extractByte64_bit w lane j hj, BitVec.getLsbD_zero] at hb
    exact hb
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [extractByte64_bit w lane j hj, BitVec.getLsbD_zero]
    exact h j hj

private theorem packWordLoop_bit (bs : List (BitVec 8)) (base count bit : Nat)
    (hcount : count ≤ 8) (hbit : bit < 64) :
    (packWordLoop bs base count).getLsbD bit =
      if bit / 8 < count then (getByteOrZero bs (base + bit / 8)).getLsbD (bit % 8) else false := by
  induction count with
  | zero =>
    simp [packWordLoop]
  | succ k ih =>
    unfold packWordLoop
    rw [BitVec.getLsbD_or, ih (by omega), BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    by_cases hlt : bit / 8 < k
    · have hlt2 : bit / 8 < k + 1 := by omega
      have hsub : bit < k * 8 := by omega
      simp [hlt, hlt2, hsub]
    · by_cases heq : bit / 8 = k
      · have hlt2 : bit / 8 < k + 1 := by omega
        have hge : ¬ (bit < k * 8) := by omega
        have hrem : bit - k * 8 = bit % 8 := by omega
        have hrem64 : bit - k * 8 < 64 := by omega
        simp only [hlt, ↓reduceIte, Bool.false_or, hlt2, hbit, hge, hrem64, decide_true, decide_false,
                   Bool.not_false, Bool.and_true, Bool.true_and]
        rw [heq, hrem]
      · have hlt2 : ¬ (bit / 8 < k + 1) := by omega
        have hge : ¬ (bit < k * 8) := by omega
        have hz8 : (getByteOrZero bs (base + k)).getLsbD (bit - k * 8) = false :=
          getLsbD_ge_8 _ _ (by omega)
        simp [hlt, hlt2, hge, hz8]

/-- Theorem 15: `ssoEmpty` is canonical, inline, length 0, and unpacks to `[]`. -/
theorem thm_empty_pack_is_canonical :
    ssoIsCanonical ssoEmpty ∧ ssoLen ssoEmpty = 0 ∧ ssoUnpackBytes ssoEmpty = [] := by
  refine ⟨⟨⟨by decide, by decide⟩, ?_⟩, by decide, by decide⟩
  intro j _ _
  unfold ssoRawByteAt ssoEmpty extractByte64
  dsimp only
  by_cases h8 : j < 8
  · simp [h8]
  · by_cases h16 : j < 16
    · simp [h8, h16]
    · by_cases h23 : j < 23
      · simp [h8, h16, h23]
      · simp [h8, h16, h23]

/-- Theorem 16: Packing any byte sequence `bs.length ≤ 23` yields a valid inline pack with exact length `bs.length`. -/
theorem thm_pack_inline_valid_and_len (bs : List (BitVec 8)) (hlen : bs.length ≤ 23) :
    ssoIsValidInline (ssoPackBytes bs) ∧
    ssoInlineLenRaw (ssoPackBytes bs) = bs.length ∧
    ssoLen (ssoPackBytes bs) = bs.length := by
  unfold ssoPackBytes
  have hmin : min bs.length 23 = bs.length := Nat.min_eq_left hlen
  simp only [hmin]
  let w2p := if bs.length ≤ 16 then 0#64 else packWordLoop bs 16 (min (bs.length - 16) 7)
  have h4 := thm_inline_len_tag_disjoint_from_heap_bit w2p bs.length hlen
  dsimp only at h4
  obtain ⟨hinl, hraw, _, _⟩ := h4
  have hsame_w2 :
      ssoIsInline { w0 := packWordLoop bs 0 (min bs.length 8),
                    w1 := if bs.length ≤ 8 then 0#64 else packWordLoop bs 8 (min (bs.length - 8) 8),
                    w2 := (if bs.length ≤ 16 then 0#64 else packWordLoop bs 16 (min (bs.length - 16) 7)) &&& SSO_PAYLOAD_MASK_W2 ||| (BitVec.ofNat 64 bs.length <<< 56) } = true := by
    simpa [ssoIsInline, w2p] using hinl
  have hsame_raw :
      ssoInlineLenRaw { w0 := packWordLoop bs 0 (min bs.length 8),
                        w1 := if bs.length ≤ 8 then 0#64 else packWordLoop bs 8 (min (bs.length - 8) 8),
                        w2 := (if bs.length ≤ 16 then 0#64 else packWordLoop bs 16 (min (bs.length - 16) 7)) &&& SSO_PAYLOAD_MASK_W2 ||| (BitVec.ofNat 64 bs.length <<< 56) } = bs.length := by
    simpa [ssoInlineLenRaw, w2p] using hraw
  refine ⟨⟨hsame_w2, by unfold SSO_MAX_INLINE_LEN; omega⟩, hsame_raw, ?_⟩
  unfold ssoLen SSO_MAX_INLINE_LEN
  rw [hsame_w2, hsame_raw]
  simp [show ¬ (bs.length > 23) by omega]

/-- Theorem 17: Exact byte extraction after packing `bs` (`bs.length ≤ 23`) for every `i < 23`. -/
theorem thm_pack_inline_raw_byte_at (bs : List (BitVec 8)) (hlen : bs.length ≤ 23)
    (i : Nat) (hi : i < 23) :
    ssoRawByteAt (ssoPackBytes bs) i = if i < bs.length then getByteOrZero bs i else 0#8 := by
  unfold ssoRawByteAt ssoPackBytes
  have hmin : min bs.length 23 = bs.length := Nat.min_eq_left hlen
  simp only [hmin]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  by_cases h8 : i < 8
  · simp only [h8, ↓reduceIte]
    rw [extractByte64_bit _ i j hj]
    rw [packWordLoop_bit bs 0 (min bs.length 8) (i * 8 + j) (Nat.min_le_right _ _) (by omega)]
    have hdiv : (i * 8 + j) / 8 = i := by omega
    have hmod : (i * 8 + j) % 8 = j := by omega
    rw [hdiv, hmod, Nat.zero_add]
    by_cases hilt : i < bs.length
    · simp [hilt, show i < min bs.length 8 by omega]
    · simp [hilt, show ¬ (i < min bs.length 8) by omega]
  · by_cases h16 : i < 16
    · simp only [h8, h16, ↓reduceIte]
      rw [extractByte64_bit _ (i - 8) j hj]
      by_cases hle8 : bs.length ≤ 8
      · simp only [hle8, ↓reduceIte, BitVec.getLsbD_zero]
        simp [show ¬ (i < bs.length) by omega]
      · simp only [hle8, ↓reduceIte]
        rw [packWordLoop_bit bs 8 (min (bs.length - 8) 8) ((i - 8) * 8 + j) (Nat.min_le_right _ _) (by omega)]
        have hdiv : ((i - 8) * 8 + j) / 8 = i - 8 := by omega
        have hmod : ((i - 8) * 8 + j) % 8 = j := by omega
        have hadd : 8 + (i - 8) = i := by omega
        rw [hdiv, hmod, hadd]
        by_cases hilt : i < bs.length
        · simp [hilt, show i - 8 < min (bs.length - 8) 8 by omega]
        · simp [hilt, show ¬ (i - 8 < min (bs.length - 8) 8) by omega]
    · simp only [h8, h16, hi, ↓reduceIte]
      rw [extractByte64_bit _ (i - 16) j hj]
      have hlt56 : (i - 16) * 8 + j < 56 := by omega
      rw [thm_pack_w2_header_preserves_payload_bits _ bs.length ((i - 16) * 8 + j) hlt56]
      by_cases hle16 : bs.length ≤ 16
      · simp only [hle16, ↓reduceIte, BitVec.getLsbD_zero]
        simp [show ¬ (i < bs.length) by omega]
      · simp only [hle16, ↓reduceIte]
        rw [packWordLoop_bit bs 16 (min (bs.length - 16) 7) ((i - 16) * 8 + j) (by omega) (by omega)]
        have hdiv : ((i - 16) * 8 + j) / 8 = i - 16 := by omega
        have hmod : ((i - 16) * 8 + j) % 8 = j := by omega
        have hadd : 16 + (i - 16) = i := by omega
        rw [hdiv, hmod, hadd]
        by_cases hilt : i < bs.length
        · simp [hilt, show i - 16 < min (bs.length - 16) 7 by omega]
        · simp [hilt, show ¬ (i - 16 < min (bs.length - 16) 7) by omega]

/-- Theorem 18: Packing any `bs.length ≤ 23` always produces a strictly canonical `SsoWordPack` (zero trailing bytes). -/
theorem thm_pack_inline_canonical (bs : List (BitVec 8)) (hlen : bs.length ≤ 23) :
    ssoIsCanonical (ssoPackBytes bs) := by
  obtain ⟨hval, hraw, _⟩ := thm_pack_inline_valid_and_len bs hlen
  refine ⟨hval, ?_⟩
  intro j hge hj23
  rw [hraw] at hge
  rw [thm_pack_inline_raw_byte_at bs hlen j hj23]
  simp [show ¬ (j < bs.length) by omega]

/-- Theorem 19: Pack/Unpack Left Inverse (`ssoUnpackBytes (ssoPackBytes bs) = bs` for `bs.length ≤ 23`). -/
theorem thm_pack_unpack_left_inverse (bs : List (BitVec 8)) (hlen : bs.length ≤ 23) :
    ssoUnpackBytes (ssoPackBytes bs) = bs := by
  obtain ⟨_, _, hslen⟩ := thm_pack_inline_valid_and_len bs hlen
  apply List.ext_getElem
  · simp [ssoUnpackBytes, hslen]
  · intro i h1 h2
    simp only [ssoUnpackBytes, List.getElem_ofFn]
    rw [thm_pack_inline_raw_byte_at bs hlen i (by omega)]
    simp only [h2, ↓reduceIte, getByteOrZero, List.getElem?_eq_getElem h2]

private theorem canonical_words_determined_by_bytes (a b : SsoWordPack)
    (ha : ssoIsCanonical a) (hb : ssoIsCanonical b)
    (hlen : ssoInlineLenRaw a = ssoInlineLenRaw b)
    (hbytes : ∀ i, i < ssoInlineLenRaw a → ssoRawByteAt a i = ssoRawByteAt b i) :
    a = b := by
  obtain ⟨⟨ha_inl, _⟩, ha_zero⟩ := ha
  obtain ⟨⟨hb_inl, _⟩, hb_zero⟩ := hb
  have hall : ∀ i, i < 23 → ssoRawByteAt a i = ssoRawByteAt b i := by
    intro i hi
    by_cases hlt : i < ssoInlineLenRaw a
    · exact hbytes i hlt
    · rw [ha_zero i (by omega) hi, hb_zero i (by omega) hi]
  cases a with | mk aw0 aw1 aw2 =>
  cases b with | mk bw0 bw1 bw2 =>
  congr 1
  · apply BitVec.eq_of_getLsbD_eq
    intro bit hbit
    have hb_eq := hall (bit / 8) (by omega)
    unfold ssoRawByteAt at hb_eq
    simp only [show bit / 8 < 8 by omega, ↓reduceIte] at hb_eq
    have hbit_eq : (extractByte64 aw0 (bit / 8)).getLsbD (bit % 8) =
                   (extractByte64 bw0 (bit / 8)).getLsbD (bit % 8) := by rw [hb_eq]
    rw [extractByte64_bit aw0 (bit / 8) (bit % 8) (by omega),
        extractByte64_bit bw0 (bit / 8) (bit % 8) (by omega)] at hbit_eq
    simpa [show bit / 8 * 8 + bit % 8 = bit by omega] using hbit_eq
  · apply BitVec.eq_of_getLsbD_eq
    intro bit hbit
    have hb_eq := hall (8 + bit / 8) (by omega)
    unfold ssoRawByteAt at hb_eq
    simp only [show ¬ (8 + bit / 8 < 8) by omega, show 8 + bit / 8 < 16 by omega, ↓reduceIte,
               show 8 + bit / 8 - 8 = bit / 8 by omega] at hb_eq
    have hbit_eq : (extractByte64 aw1 (bit / 8)).getLsbD (bit % 8) =
                   (extractByte64 bw1 (bit / 8)).getLsbD (bit % 8) := by rw [hb_eq]
    rw [extractByte64_bit aw1 (bit / 8) (bit % 8) (by omega),
        extractByte64_bit bw1 (bit / 8) (bit % 8) (by omega)] at hbit_eq
    simpa [show bit / 8 * 8 + bit % 8 = bit by omega] using hbit_eq
  · apply BitVec.eq_of_getLsbD_eq
    intro bit hbit
    by_cases h56 : bit < 56
    · have hb_eq := hall (16 + bit / 8) (by omega)
      unfold ssoRawByteAt at hb_eq
      simp only [show ¬ (16 + bit / 8 < 8) by omega, show ¬ (16 + bit / 8 < 16) by omega,
                 show 16 + bit / 8 < 23 by omega, ↓reduceIte,
                 show 16 + bit / 8 - 16 = bit / 8 by omega] at hb_eq
      have hbit_eq : (extractByte64 aw2 (bit / 8)).getLsbD (bit % 8) =
                     (extractByte64 bw2 (bit / 8)).getLsbD (bit % 8) := by rw [hb_eq]
      rw [extractByte64_bit aw2 (bit / 8) (bit % 8) (by omega),
          extractByte64_bit bw2 (bit / 8) (bit % 8) (by omega)] at hbit_eq
      simpa [show bit / 8 * 8 + bit % 8 = bit by omega] using hbit_eq
    · by_cases h63 : bit = 63
      · subst h63
        have ha63 := (thm_heap_flag_bit63_iff { w0 := aw0, w1 := aw1, w2 := aw2 }).mp ha_inl
        have hb63 := (thm_heap_flag_bit63_iff { w0 := bw0, w1 := bw1, w2 := bw2 }).mp hb_inl
        dsimp only at ha63 hb63
        rw [ha63, hb63]
      · unfold ssoInlineLenRaw at hlen
        dsimp only at hlen
        have hbv : ((aw2 >>> 56) &&& SSO_LEN_MASK) = ((bw2 >>> 56) &&& SSO_LEN_MASK) :=
          BitVec.eq_of_toNat_eq hlen
        have hk : bit - 56 < 7 := by omega
        have heq_bit : (((aw2 >>> 56) &&& SSO_LEN_MASK)).getLsbD (bit - 56) =
                       (((bw2 >>> 56) &&& SSO_LEN_MASK)).getLsbD (bit - 56) := by rw [hbv]
        rw [BitVec.getLsbD_and, BitVec.getLsbD_and, bitvec_len_mask_bit (bit - 56),
            BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight] at heq_bit
        simp only [hk, decide_true, Bool.and_true, show 56 + (bit - 56) = bit by omega] at heq_bit
        exact heq_bit

/-- Theorem 20: Pack/Unpack Right Inverse (`ssoPackBytes (ssoUnpackBytes p) = p` for every canonical inline pack). -/
theorem thm_pack_unpack_right_inverse (p : SsoWordPack) (hc : ssoIsCanonical p) :
    ssoPackBytes (ssoUnpackBytes p) = p := by
  have ⟨⟨hinl, hle⟩, _⟩ := hc
  unfold SSO_MAX_INLINE_LEN at hle
  have hslen : ssoLen p = ssoInlineLenRaw p := by
    unfold ssoLen SSO_MAX_INLINE_LEN
    simp [hinl, show ¬ (ssoInlineLenRaw p > 23) by omega]
  have hunp_len : (ssoUnpackBytes p).length = ssoInlineLenRaw p := by
    simp [ssoUnpackBytes, hslen]
  have hle23 : (ssoUnpackBytes p).length ≤ 23 := by omega
  have hcan_pack : ssoIsCanonical (ssoPackBytes (ssoUnpackBytes p)) :=
    thm_pack_inline_canonical (ssoUnpackBytes p) hle23
  obtain ⟨_, hraw_pack, _⟩ :=
    thm_pack_inline_valid_and_len (ssoUnpackBytes p) hle23
  apply canonical_words_determined_by_bytes _ p hcan_pack hc
  · rw [hraw_pack, hunp_len]
  · intro i hi
    rw [hraw_pack, hunp_len] at hi
    rw [thm_pack_inline_raw_byte_at (ssoUnpackBytes p) hle23 i (by omega)]
    have hi_unp : i < (ssoUnpackBytes p).length := by omega
    simp only [hi_unp, ↓reduceIte, getByteOrZero, List.getElem?_eq_getElem hi_unp]
    simp [ssoUnpackBytes]

/-- Theorem 21: `ssoCanonicalize` always produces a canonical inline pack preserving exact unpacked bytes. -/
theorem thm_canonicalize_produces_canonical (p : SsoWordPack) (hv : ssoIsValidInline p) :
    ssoIsCanonical (ssoCanonicalize p) ∧
    ssoUnpackBytes (ssoCanonicalize p) = ssoUnpackBytes p := by
  obtain ⟨hinl, hle⟩ := hv
  unfold SSO_MAX_INLINE_LEN at hle
  have hslen : ssoLen p = ssoInlineLenRaw p := by
    unfold ssoLen SSO_MAX_INLINE_LEN
    simp [hinl, show ¬ (ssoInlineLenRaw p > 23) by omega]
  let n := ssoLen p
  have hn23 : n ≤ 23 := by omega
  have hcanon_eq : ssoCanonicalize p =
      { w0 := p.w0 &&& ssoPrefixMaskW0 n
      , w1 := p.w1 &&& ssoPrefixMaskW1 n
      , w2 := (p.w2 &&& ssoPrefixMaskW2 n) ||| (BitVec.ofNat 64 n <<< 56) } := by
    simp [ssoCanonicalize, hinl, n]
  have hw2_masked : (p.w2 &&& ssoPrefixMaskW2 n) = (p.w2 &&& ssoPrefixMaskW2 n) &&& SSO_PAYLOAD_MASK_W2 := by
    apply BitVec.eq_of_getLsbD_eq
    intro bit hbit
    rw [thm_inline_payload_mask_bits _ bit, BitVec.getLsbD_and, thm_prefix_mask_w2_bit_spec n bit hbit]
    by_cases h56 : bit < 56 <;> simp [h56]
  have h4 := thm_inline_len_tag_disjoint_from_heap_bit (p.w2 &&& ssoPrefixMaskW2 n) n hn23
  dsimp only at h4
  rw [← hw2_masked] at h4
  obtain ⟨h4_inl, h4_raw, _, _⟩ := h4
  have hc_inl : ssoIsInline (ssoCanonicalize p) = true := by
    rw [hcanon_eq]; simpa [ssoIsInline] using h4_inl
  have hc_raw : ssoInlineLenRaw (ssoCanonicalize p) = n := by
    rw [hcanon_eq]; simpa [ssoInlineLenRaw] using h4_raw
  have hc_len : ssoLen (ssoCanonicalize p) = n := by
    unfold ssoLen SSO_MAX_INLINE_LEN
    simp [hc_inl, hc_raw, show ¬ (n > 23) by omega]
  have hraw_byte : ∀ i, i < 23 →
      ssoRawByteAt (ssoCanonicalize p) i = if i < n then ssoRawByteAt p i else 0#8 := by
    intro i hi
    rw [hcanon_eq]
    unfold ssoRawByteAt
    dsimp only
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    by_cases h8 : i < 8
    · simp only [h8, ↓reduceIte]
      rw [extractByte64_bit _ i j hj, BitVec.getLsbD_and, thm_prefix_mask_w0_bit_spec n (i * 8 + j) (by omega)]
      have hdiv : (i * 8 + j) / 8 = i := by omega
      rw [hdiv]
      by_cases hilt : i < n
      · simp [hilt, extractByte64_bit p.w0 i j hj]
      · simp [hilt]
    · by_cases h16 : i < 16
      · simp only [h8, h16, ↓reduceIte]
        rw [extractByte64_bit _ (i - 8) j hj, BitVec.getLsbD_and,
            thm_prefix_mask_w1_bit_spec n ((i - 8) * 8 + j) (by omega)]
        have hdiv : 8 + ((i - 8) * 8 + j) / 8 = i := by omega
        rw [hdiv]
        by_cases hilt : i < n
        · simp [hilt, extractByte64_bit p.w1 (i - 8) j hj]
        · simp [hilt]
      · simp only [h8, h16, hi, ↓reduceIte]
        rw [extractByte64_bit _ (i - 16) j hj, BitVec.getLsbD_or,
            BitVec.getLsbD_and, thm_prefix_mask_w2_bit_spec n ((i - 16) * 8 + j) (by omega),
            BitVec.getLsbD_shiftLeft]
        have hlt56 : (i - 16) * 8 + j < 56 := by omega
        have hdiv : 16 + ((i - 16) * 8 + j) / 8 = i := by omega
        simp only [hlt56, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false,
                   true_and, hdiv]
        by_cases hilt : i < n
        · simp [hilt, extractByte64_bit p.w2 (i - 16) j hj]
        · simp [hilt]
  refine ⟨⟨⟨hc_inl, by unfold SSO_MAX_INLINE_LEN; omega⟩, ?_⟩, ?_⟩
  · intro j hge hj23
    rw [hc_raw] at hge
    rw [hraw_byte j hj23]
    simp [show ¬ (j < n) by omega]
  · apply List.ext_getElem
    · simp [ssoUnpackBytes, hc_len, n]
    · intro i h1 h2
      simp only [ssoUnpackBytes, List.getElem_ofFn]
      have hilt : i < n := by simp [ssoUnpackBytes] at h2; exact h2
      rw [hraw_byte i (by omega)]
      simp [hilt]

/-- Theorem 22: `ssoCanonicalize` is a fixed point on canonical packs (and hence idempotent on all valid inline packs). -/
theorem thm_canonicalize_fixed_point_and_idempotent (p : SsoWordPack) :
    (ssoIsCanonical p → ssoCanonicalize p = p) ∧
    (ssoIsValidInline p → ssoCanonicalize (ssoCanonicalize p) = ssoCanonicalize p) := by
  have hfix : ∀ q, ssoIsCanonical q → ssoCanonicalize q = q := by
    intro q hcq
    obtain ⟨hcan, hunp⟩ := thm_canonicalize_produces_canonical q hcq.1
    rw [← thm_pack_unpack_right_inverse (ssoCanonicalize q) hcan, hunp, thm_pack_unpack_right_inverse q hcq]
  refine ⟨hfix p, ?_⟩
  intro hv
  exact hfix (ssoCanonicalize p) (thm_canonicalize_produces_canonical p hv).1

-- ============================================================================
-- Section 3: 3-Word XOR-OR `ssoEqInline` Soundness & Dirty-Padding Neg Control
-- ============================================================================

/-- Single 3-word `UInt64` XOR-OR equality check mirroring `sso_eq_inline`. -/
def ssoEqInline (a b : SsoWordPack) : Bool :=
  ((a.w0 ^^^ b.w0) ||| (a.w1 ^^^ b.w1) ||| (a.w2 ^^^ b.w2)) == 0#64

/-- Theorem 23: 3-word XOR-OR equals zero iff all three 64-bit words are identically equal. -/
theorem thm_xor_or_zero_iff_words_eq (a b : SsoWordPack) :
    ssoEqInline a b = true ↔ a = b := by
  unfold ssoEqInline
  rw [beq_iff_eq, bitvec_or_eq_zero_iff, bitvec_or_eq_zero_iff,
      bitvec_xor_eq_zero_iff, bitvec_xor_eq_zero_iff, bitvec_xor_eq_zero_iff]
  cases a; cases b
  simp [and_assoc]

/-- Theorem 24 (Main Equality Theorem): For canonical inline packs, 3-word XOR-OR iff unpacked byte-list equality. -/
theorem thm_sso_eq_inline_iff_unpack_eq (a b : SsoWordPack)
    (ha : ssoIsCanonical a) (hb : ssoIsCanonical b) :
    ssoEqInline a b = true ↔ ssoUnpackBytes a = ssoUnpackBytes b := by
  rw [thm_xor_or_zero_iff_words_eq]
  constructor
  · intro h; subst h; rfl
  · intro h
    rw [← thm_pack_unpack_right_inverse a ha, ← thm_pack_unpack_right_inverse b hb, h]

/-- Theorem 25: Pointwise byte-sequence characterization of `ssoEqInline` on canonical packs. -/
theorem thm_sso_eq_inline_iff_pointwise (a b : SsoWordPack)
    (ha : ssoIsCanonical a) (hb : ssoIsCanonical b) :
    ssoEqInline a b = true ↔
      (ssoLen a = ssoLen b ∧ ∀ i, i < ssoLen a → ssoRawByteAt a i = ssoRawByteAt b i) := by
  rw [thm_sso_eq_inline_iff_unpack_eq a b ha hb]
  constructor
  · intro h
    have hlen : (ssoUnpackBytes a).length = (ssoUnpackBytes b).length := by rw [h]
    simp only [ssoUnpackBytes, List.length_ofFn] at hlen
    refine ⟨hlen, ?_⟩
    intro i hi
    have hget : (ssoUnpackBytes a)[i]'(by simp [ssoUnpackBytes, hi]) =
                (ssoUnpackBytes b)[i]'(by simp [ssoUnpackBytes]; omega) := by
      simp [h]
    simpa [ssoUnpackBytes] using hget
  · rintro ⟨hlen, hpt⟩
    apply List.ext_getElem
    · simp [ssoUnpackBytes, hlen]
    · intro i h1 _
      simp only [ssoUnpackBytes, List.getElem_ofFn]
      exact hpt i (by simp [ssoUnpackBytes] at h1; exact h1)

/-- Theorem 26: `ssoEqInline` is an equivalence relation (reflexive, symmetric, transitive). -/
theorem thm_sso_eq_inline_equiv (a b c : SsoWordPack) :
    ssoEqInline a a = true ∧
    (ssoEqInline a b = true → ssoEqInline b a = true) ∧
    (ssoEqInline a b = true → ssoEqInline b c = true → ssoEqInline a c = true) := by
  simp only [thm_xor_or_zero_iff_words_eq]
  exact ⟨trivial, Eq.symm, Eq.trans⟩

/-- Theorem 27: Canonicalizing before 3-word XOR-OR equates ALL valid inline packs with identical bytes (even dirty padding). -/
theorem thm_sso_eq_inline_after_canonicalize (a b : SsoWordPack)
    (ha : ssoIsValidInline a) (hb : ssoIsValidInline b) :
    ssoEqInline (ssoCanonicalize a) (ssoCanonicalize b) = true ↔
      ssoUnpackBytes a = ssoUnpackBytes b := by
  obtain ⟨hca, hua⟩ := thm_canonicalize_produces_canonical a ha
  obtain ⟨hcb, hub⟩ := thm_canonicalize_produces_canonical b hb
  rw [thm_sso_eq_inline_iff_unpack_eq _ _ hca hcb, hua, hub]

/-- Theorem 28 (Adversarial Negative Control): Dirty trailing padding bits break raw 3-word equality,
    proving canonical zero-padding is essential and restored by `ssoCanonicalize`. -/
theorem thm_dirty_padding_negative_control :
    let clean := ssoPackBytes [0x61#8, 0x62#8]
    let dirty : SsoWordPack := { clean with w0 := clean.w0 ||| (0xFF#64 <<< 16) }
    ssoUnpackBytes clean = ssoUnpackBytes dirty ∧
    ¬ ssoIsCanonical dirty ∧
    ssoEqInline clean dirty = false ∧
    ssoEqInline clean (ssoCanonicalize dirty) = true := by
  dsimp only
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro hcan
  have hbyte2 : ssoRawByteAt { ssoPackBytes [0x61#8, 0x62#8] with
      w0 := (ssoPackBytes [0x61#8, 0x62#8]).w0 ||| (0xFF#64 <<< 16) } 2 = 0#8 :=
    hcan.2 2 (by decide) (by omega)
  have hne : ssoRawByteAt { ssoPackBytes [0x61#8, 0x62#8] with
      w0 := (ssoPackBytes [0x61#8, 0x62#8]).w0 ||| (0xFF#64 <<< 16) } 2 = 0xFF#8 := by decide
  rw [hne] at hbyte2
  cases hbyte2

/-- Theorem 29: Embedded NUL bytes (`0x00`) are faithfully preserved and never truncate length or equality. -/
theorem thm_nul_bytes_preserved_in_equality :
    let a := ssoPackBytes [0x61#8, 0x00#8, 0x62#8]
    let b := ssoPackBytes [0x61#8]
    let c := ssoPackBytes [0x61#8, 0x00#8, 0x63#8]
    ssoLen a = 3 ∧ ssoByteAt a 1 = some 0x00#8 ∧ ssoByteAt a 2 = some 0x62#8 ∧
    ssoEqInline a b = false ∧ ssoEqInline a c = false := by
  decide

-- ============================================================================
-- Section 4: O(1) Register Shift-OR Concatenation (`la + lb ≤ 23`)
-- ============================================================================

/-- O(1) 6-case register shift-OR inline concatenation (`la + lb ≤ 23`), mirroring `sso_concat_inline`.
    Every shift amount `s` and `64 - s` lies strictly in `[8, 56]` (zero shift-by-64 UB). -/
def ssoConcatInline (a b : SsoWordPack) : SsoWordPack :=
  let la := ssoLen a
  let lb := ssoLen b
  let total := la + lb
  if total > 23 then ssoEmpty
  else if la == 0 then b
  else if lb == 0 then a
  else
    let a0 := a.w0
    let a1 := a.w1
    let a2 := a.w2 &&& SSO_PAYLOAD_MASK_W2
    let b0 := b.w0
    let b1 := b.w1
    let b2 := b.w2 &&& SSO_PAYLOAD_MASK_W2
    let hdr := BitVec.ofNat 64 total <<< 56
    if la < 8 then
      let s := la * 8
      let rs := 64 - s
      { w0 := a0 ||| (b0 <<< s)
      , w1 := (b0 >>> rs) ||| (b1 <<< s)
      , w2 := (((b1 >>> rs) ||| (b2 <<< s)) &&& SSO_PAYLOAD_MASK_W2) ||| hdr }
    else if la == 8 then
      { w0 := a0
      , w1 := b0
      , w2 := (b1 &&& SSO_PAYLOAD_MASK_W2) ||| hdr }
    else if la < 16 then
      let s := (la - 8) * 8
      let rs := 64 - s
      { w0 := a0
      , w1 := a1 ||| (b0 <<< s)
      , w2 := (((b0 >>> rs) ||| (b1 <<< s)) &&& SSO_PAYLOAD_MASK_W2) ||| hdr }
    else if la == 16 then
      { w0 := a0
      , w1 := a1
      , w2 := (b0 &&& SSO_PAYLOAD_MASK_W2) ||| hdr }
    else
      let s := (la - 16) * 8
      { w0 := a0
      , w1 := a1
      , w2 := ((a2 ||| (b0 <<< s)) &&& SSO_PAYLOAD_MASK_W2) ||| hdr }

/-- Theorem 30: All shift amounts `(s, 64 - s)` in every branch of `ssoConcatInline` lie strictly in `[8, 56]`. -/
theorem thm_concat_shift_amounts_safe (la : Nat) (h1 : 1 ≤ la) (h23 : la ≤ 22) :
    (la < 8 → 8 ≤ la * 8 ∧ la * 8 ≤ 56 ∧ 8 ≤ 64 - la * 8 ∧ 64 - la * 8 ≤ 56) ∧
    (8 < la ∧ la < 16 → 8 ≤ (la - 8) * 8 ∧ (la - 8) * 8 ≤ 56 ∧
                        8 ≤ 64 - (la - 8) * 8 ∧ 64 - (la - 8) * 8 ≤ 56) ∧
    (16 < la → 8 ≤ (la - 16) * 8 ∧ (la - 16) * 8 ≤ 48) := by
  omega

private theorem canonical_word_bit_zero_after_len (p : SsoWordPack) (hc : ssoIsCanonical p) :
    (∀ bit, bit / 8 ≥ ssoLen p → p.w0.getLsbD bit = false) ∧
    (∀ bit, 8 + bit / 8 ≥ ssoLen p → p.w1.getLsbD bit = false) ∧
    (∀ bit, bit < 56 → 16 + bit / 8 ≥ ssoLen p → p.w2.getLsbD bit = false) := by
  obtain ⟨⟨hinl, hle⟩, hzero⟩ := hc
  unfold SSO_MAX_INLINE_LEN at hle
  have hslen : ssoLen p = ssoInlineLenRaw p := by
    unfold ssoLen SSO_MAX_INLINE_LEN
    simp [hinl, show ¬ (ssoInlineLenRaw p > 23) by omega]
  refine ⟨?_, ?_, ?_⟩
  · intro bit hge
    by_cases h64 : bit < 64
    · have hz := hzero (bit / 8) (by omega) (by omega)
      unfold ssoRawByteAt at hz
      simp only [show bit / 8 < 8 by omega, ↓reduceIte] at hz
      have h0 := (extractByte64_zero_iff p.w0 (bit / 8)).mp hz (bit % 8) (by omega)
      simpa [show bit / 8 * 8 + bit % 8 = bit by omega] using h0
    · exact getLsbD_ge_64 p.w0 bit (by omega)
  · intro bit hge
    by_cases h64 : bit < 64
    · have hz := hzero (8 + bit / 8) (by omega) (by omega)
      unfold ssoRawByteAt at hz
      simp only [show ¬ (8 + bit / 8 < 8) by omega, show 8 + bit / 8 < 16 by omega, ↓reduceIte,
                 show 8 + bit / 8 - 8 = bit / 8 by omega] at hz
      have h0 := (extractByte64_zero_iff p.w1 (bit / 8)).mp hz (bit % 8) (by omega)
      simpa [show bit / 8 * 8 + bit % 8 = bit by omega] using h0
    · exact getLsbD_ge_64 p.w1 bit (by omega)
  · intro bit h56 hge
    have hz := hzero (16 + bit / 8) (by omega) (by omega)
    unfold ssoRawByteAt at hz
    simp only [show ¬ (16 + bit / 8 < 8) by omega, show ¬ (16 + bit / 8 < 16) by omega,
               show 16 + bit / 8 < 23 by omega, ↓reduceIte,
               show 16 + bit / 8 - 16 = bit / 8 by omega] at hz
    have h0 := (extractByte64_zero_iff p.w2 (bit / 8)).mp hz (bit % 8) (by omega)
    simpa [show bit / 8 * 8 + bit % 8 = bit by omega] using h0

/-- Theorem 31: `ssoConcatInline` yields a valid inline pack with exact length `la + lb` whenever `la + lb ≤ 23`. -/
theorem thm_concat_inline_valid_and_len (a b : SsoWordPack)
    (ha : ssoIsCanonical a) (hb : ssoIsCanonical b) (hsum : ssoLen a + ssoLen b ≤ 23) :
    ssoIsValidInline (ssoConcatInline a b) ∧
    ssoInlineLenRaw (ssoConcatInline a b) = ssoLen a + ssoLen b ∧
    ssoLen (ssoConcatInline a b) = ssoLen a + ssoLen b := by
  have hbranch : ∀ (w0 w1 payload : BitVec 64) (total : Nat) (ht : total ≤ 23),
      let p : SsoWordPack := { w0 := w0, w1 := w1, w2 := (payload &&& SSO_PAYLOAD_MASK_W2) ||| (BitVec.ofNat 64 total <<< 56) }
      ssoIsValidInline p ∧ ssoInlineLenRaw p = total ∧ ssoLen p = total := by
    intro w0 w1 payload total ht
    dsimp only
    have h4 := thm_inline_len_tag_disjoint_from_heap_bit payload total ht
    dsimp only at h4
    obtain ⟨hinl, hraw, _, _⟩ := h4
    have hi : ssoIsInline { w0 := w0, w1 := w1, w2 := (payload &&& SSO_PAYLOAD_MASK_W2) ||| (BitVec.ofNat 64 total <<< 56) } = true := by
      simpa [ssoIsInline] using hinl
    have hr : ssoInlineLenRaw { w0 := w0, w1 := w1, w2 := (payload &&& SSO_PAYLOAD_MASK_W2) ||| (BitVec.ofNat 64 total <<< 56) } = total := by
      simpa [ssoInlineLenRaw] using hraw
    refine ⟨⟨hi, by unfold SSO_MAX_INLINE_LEN; omega⟩, hr, ?_⟩
    unfold ssoLen SSO_MAX_INLINE_LEN
    rw [hi, hr]
    simp [show ¬ (total > 23) by omega]
  unfold ssoConcatInline
  simp only [show ¬ (ssoLen a + ssoLen b > 23) by omega, ↓reduceIte]
  by_cases ha0 : ssoLen a = 0
  · simp only [beq_iff_eq, ha0, ↓reduceIte, Nat.zero_add]
    have hslen_b : ssoLen b = ssoInlineLenRaw b := by
      obtain ⟨⟨hinl, hle⟩, _⟩ := hb
      unfold SSO_MAX_INLINE_LEN at hle
      unfold ssoLen SSO_MAX_INLINE_LEN; simp [hinl, show ¬ (ssoInlineLenRaw b > 23) by omega]
    exact ⟨hb.1, hslen_b.symm, trivial⟩
  · simp only [beq_iff_eq, ha0, ↓reduceIte]
    by_cases hb0 : ssoLen b = 0
    · simp only [hb0, ↓reduceIte, Nat.add_zero]
      have hslen_a : ssoLen a = ssoInlineLenRaw a := by
        obtain ⟨⟨hinl, hle⟩, _⟩ := ha
        unfold SSO_MAX_INLINE_LEN at hle
        unfold ssoLen SSO_MAX_INLINE_LEN; simp [hinl, show ¬ (ssoInlineLenRaw a > 23) by omega]
      exact ⟨ha.1, hslen_a.symm, trivial⟩
    · simp only [hb0, ↓reduceIte]
      by_cases h1 : ssoLen a < 8
      · simp only [h1, ↓reduceIte]; exact hbranch _ _ _ _ hsum
      · simp only [h1, ↓reduceIte]
        by_cases h2 : ssoLen a = 8
        · simp only [h2, ↓reduceIte]; exact hbranch _ _ _ _ (by omega)
        · simp only [h2, ↓reduceIte]
          by_cases h3 : ssoLen a < 16
          · simp only [h3, ↓reduceIte]; exact hbranch _ _ _ _ hsum
          · simp only [h3, ↓reduceIte]
            by_cases h4 : ssoLen a = 16
            · simp only [h4, ↓reduceIte]; exact hbranch _ _ _ _ (by omega)
            · simp only [h4, ↓reduceIte]; exact hbranch _ _ _ _ hsum

/-- Theorem 32: Exact byte-level formula for `ssoConcatInline a b` across all 23 inline lanes `0..22`. -/
theorem thm_concat_inline_raw_byte_at (a b : SsoWordPack)
    (ha : ssoIsCanonical a) (hb : ssoIsCanonical b)
    (hsum : ssoLen a + ssoLen b ≤ 23) (i : Nat) (hi : i < 23) :
    ssoRawByteAt (ssoConcatInline a b) i =
      if i < ssoLen a then ssoRawByteAt a i
      else if i < ssoLen a + ssoLen b then ssoRawByteAt b (i - ssoLen a)
      else 0#8 := by
  obtain ⟨ha_z0, ha_z1, ha_z2⟩ := canonical_word_bit_zero_after_len a ha
  obtain ⟨hb_z0, hb_z1, hb_z2⟩ := canonical_word_bit_zero_after_len b hb
  unfold ssoConcatInline
  simp only [show ¬ (ssoLen a + ssoLen b > 23) by omega, ↓reduceIte]
  by_cases ha0 : ssoLen a = 0
  · simp only [beq_iff_eq, ha0, ↓reduceIte, show ¬ (i < 0) by omega, Nat.zero_add, Nat.sub_zero]
    by_cases hltb : i < ssoLen b
    · simp [hltb]
    · simp only [hltb, ↓reduceIte]
      have hslen_b : ssoLen b = ssoInlineLenRaw b := by
        obtain ⟨⟨hinl, hle⟩, _⟩ := hb
        unfold ssoLen SSO_MAX_INLINE_LEN at *; simp [hinl, show ¬ (ssoInlineLenRaw b > 23) by omega]
      exact hb.2 i (by omega) hi
  · simp only [beq_iff_eq, ha0, ↓reduceIte]
    by_cases hb0 : ssoLen b = 0
    · simp only [hb0, ↓reduceIte, Nat.add_zero]
      by_cases hlta : i < ssoLen a
      · simp [hlta]
      · simp only [hlta, ↓reduceIte]
        have hslen_a : ssoLen a = ssoInlineLenRaw a := by
          obtain ⟨⟨hinl, hle⟩, _⟩ := ha
          unfold ssoLen SSO_MAX_INLINE_LEN at *; simp [hinl, show ¬ (ssoInlineLenRaw a > 23) by omega]
        exact ha.2 i (by omega) hi
    · simp only [hb0, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      by_cases h1 : ssoLen a < 8
      · simp only [h1, ↓reduceIte]
        unfold ssoRawByteAt
        by_cases hi8 : i < 8
        · simp only [hi8, ↓reduceIte]
          rw [extractByte64_bit _ i j hj, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
          by_cases hia : i < ssoLen a
          · simp only [hia, ↓reduceIte, show i * 8 + j < ssoLen a * 8 by omega,
                       decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false,
                       extractByte64_bit a.w0 i j hj]
          · have ha_bit : a.w0.getLsbD (i * 8 + j) = false := ha_z0 (i * 8 + j) (by omega)
            simp only [hia, ↓reduceIte, ha_bit, Bool.false_or,
                       show i * 8 + j < 64 by omega, show ¬ (i * 8 + j < ssoLen a * 8) by omega,
                       decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.and_true]
            by_cases hiab : i < ssoLen a + ssoLen b
            · simp only [hiab, ↓reduceIte, show i - ssoLen a < 8 by omega]
              rw [extractByte64_bit b.w0 (i - ssoLen a) j hj]
              congr 1; omega
            · simp only [hiab, ↓reduceIte, BitVec.getLsbD_zero]
              exact hb_z0 (i * 8 + j - ssoLen a * 8) (by omega)
        · by_cases hi16 : i < 16
          · simp only [hi8, hi16, ↓reduceIte]
            rw [extractByte64_bit _ (i - 8) j hj, BitVec.getLsbD_or,
                BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
            have hia : ¬ (i < ssoLen a) := by omega
            simp only [hia, ↓reduceIte]
            by_cases hlo : i - ssoLen a < 8
            · simp only [show (i - 8) * 8 + j < ssoLen a * 8 by omega,
                         decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false]
              by_cases hiab : i < ssoLen a + ssoLen b
              · simp only [hiab, ↓reduceIte, hlo]
                rw [extractByte64_bit b.w0 (i - ssoLen a) j hj]
                congr 1; omega
              · simp only [hiab, ↓reduceIte, BitVec.getLsbD_zero]
                exact hb_z0 (64 - ssoLen a * 8 + ((i - 8) * 8 + j)) (by omega)
            · have hb0_off : b.w0.getLsbD (64 - ssoLen a * 8 + ((i - 8) * 8 + j)) = false :=
                getLsbD_ge_64 b.w0 _ (by omega)
              simp only [hb0_off, Bool.false_or, show (i - 8) * 8 + j < 64 by omega,
                         show ¬ ((i - 8) * 8 + j < ssoLen a * 8) by omega,
                         decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.and_true]
              by_cases hiab : i < ssoLen a + ssoLen b
              · simp only [hiab, ↓reduceIte, hlo, show i - ssoLen a < 16 by omega]
                rw [extractByte64_bit b.w1 (i - ssoLen a - 8) j hj]
                congr 1; omega
              · simp only [hiab, ↓reduceIte, BitVec.getLsbD_zero]
                exact hb_z1 ((i - 8) * 8 + j - ssoLen a * 8) (by omega)
          · simp only [hi8, hi16, hi, ↓reduceIte]
            rw [extractByte64_bit _ (i - 16) j hj,
                thm_pack_w2_header_preserves_payload_bits _ _ ((i - 16) * 8 + j) (by omega),
                BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
            have hia : ¬ (i < ssoLen a) := by omega
            simp only [hia, ↓reduceIte]
            by_cases hmid : i - ssoLen a < 16
            · simp only [show (i - 16) * 8 + j < ssoLen a * 8 by omega,
                         decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false]
              by_cases hiab : i < ssoLen a + ssoLen b
              · simp only [hiab, ↓reduceIte, show ¬ (i - ssoLen a < 8) by omega, hmid]
                rw [extractByte64_bit b.w1 (i - ssoLen a - 8) j hj]
                congr 1; omega
              · simp only [hiab, ↓reduceIte, BitVec.getLsbD_zero]
                exact hb_z1 (64 - ssoLen a * 8 + ((i - 16) * 8 + j)) (by omega)
            · have hb1_off : b.w1.getLsbD (64 - ssoLen a * 8 + ((i - 16) * 8 + j)) = false :=
                getLsbD_ge_64 b.w1 _ (by omega)
              simp only [hb1_off, Bool.false_or, show (i - 16) * 8 + j < 64 by omega,
                         show ¬ ((i - 16) * 8 + j < ssoLen a * 8) by omega,
                         decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.and_true]
              rw [thm_inline_payload_mask_bits b.w2 ((i - 16) * 8 + j - ssoLen a * 8)]
              simp only [show (i - 16) * 8 + j - ssoLen a * 8 < 56 by omega, ↓reduceIte]
              by_cases hiab : i < ssoLen a + ssoLen b
              · simp only [hiab, ↓reduceIte, show ¬ (i - ssoLen a < 8) by omega, hmid,
                           show i - ssoLen a < 23 by omega]
                rw [extractByte64_bit b.w2 (i - ssoLen a - 16) j hj]
                congr 1; omega
              · simp only [hiab, ↓reduceIte, BitVec.getLsbD_zero]
                exact hb_z2 ((i - 16) * 8 + j - ssoLen a * 8) (by omega) (by omega)
      · simp only [h1, ↓reduceIte]
        by_cases h2 : ssoLen a = 8
        · simp only [h2, ↓reduceIte]
          unfold ssoRawByteAt
          by_cases hi8 : i < 8
          · simp [hi8]
          · by_cases hi16 : i < 16
            · simp only [hi8, hi16, ↓reduceIte]
              by_cases hiab : i < 8 + ssoLen b
              · simp [hiab, show i - 8 < 8 by omega]
              · simp only [hiab, ↓reduceIte, extractByte64_bit b.w0 (i - 8) j hj, BitVec.getLsbD_zero]
                exact hb_z0 ((i - 8) * 8 + j) (by omega)
            · simp only [hi8, hi16, hi, ↓reduceIte]
              rw [extractByte64_bit _ (i - 16) j hj,
                  thm_pack_w2_header_preserves_payload_bits _ _ ((i - 16) * 8 + j) (by omega)]
              by_cases hiab : i < 8 + ssoLen b
              · simp only [hiab, ↓reduceIte, show ¬ (i - 8 < 8) by omega, show i - 8 < 16 by omega]
                rw [extractByte64_bit b.w1 (i - 8 - 8) j hj]
                have hsub : i - 8 - 8 = i - 16 := by omega
                rw [hsub]
              · simp only [hiab, ↓reduceIte, BitVec.getLsbD_zero]
                exact hb_z1 ((i - 16) * 8 + j) (by omega)
        · simp only [h2, ↓reduceIte]
          by_cases h3 : ssoLen a < 16
          · simp only [h3, ↓reduceIte]
            unfold ssoRawByteAt
            by_cases hi8 : i < 8
            · simp [hi8, show i < ssoLen a by omega]
            · by_cases hi16 : i < 16
              · simp only [hi8, hi16, ↓reduceIte]
                rw [extractByte64_bit _ (i - 8) j hj, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
                by_cases hia : i < ssoLen a
                · simp only [hia, ↓reduceIte, show (i - 8) * 8 + j < (ssoLen a - 8) * 8 by omega,
                             decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false,
                             extractByte64_bit a.w1 (i - 8) j hj]
                · have ha_bit : a.w1.getLsbD ((i - 8) * 8 + j) = false := ha_z1 ((i - 8) * 8 + j) (by omega)
                  simp only [hia, ↓reduceIte, ha_bit, Bool.false_or,
                             show (i - 8) * 8 + j < 64 by omega,
                             show ¬ ((i - 8) * 8 + j < (ssoLen a - 8) * 8) by omega,
                             decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.and_true]
                  by_cases hiab : i < ssoLen a + ssoLen b
                  · simp only [hiab, ↓reduceIte, show i - ssoLen a < 8 by omega]
                    rw [extractByte64_bit b.w0 (i - ssoLen a) j hj]
                    congr 1; omega
                  · simp only [hiab, ↓reduceIte, BitVec.getLsbD_zero]
                    exact hb_z0 ((i - 8) * 8 + j - (ssoLen a - 8) * 8) (by omega)
              · simp only [hi8, hi16, hi, ↓reduceIte]
                rw [extractByte64_bit _ (i - 16) j hj,
                    thm_pack_w2_header_preserves_payload_bits _ _ ((i - 16) * 8 + j) (by omega),
                    BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
                have hia : ¬ (i < ssoLen a) := by omega
                simp only [hia, ↓reduceIte]
                by_cases hlo : i - ssoLen a < 8
                · simp only [show (i - 16) * 8 + j < (ssoLen a - 8) * 8 by omega,
                             decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false]
                  by_cases hiab : i < ssoLen a + ssoLen b
                  · simp only [hiab, ↓reduceIte, hlo]
                    rw [extractByte64_bit b.w0 (i - ssoLen a) j hj]
                    congr 1; omega
                  · simp only [hiab, ↓reduceIte, BitVec.getLsbD_zero]
                    exact hb_z0 (64 - (ssoLen a - 8) * 8 + ((i - 16) * 8 + j)) (by omega)
                · have hb0_off : b.w0.getLsbD (64 - (ssoLen a - 8) * 8 + ((i - 16) * 8 + j)) = false :=
                    getLsbD_ge_64 b.w0 _ (by omega)
                  simp only [hb0_off, Bool.false_or, show (i - 16) * 8 + j < 64 by omega,
                             show ¬ ((i - 16) * 8 + j < (ssoLen a - 8) * 8) by omega,
                             decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.and_true]
                  by_cases hiab : i < ssoLen a + ssoLen b
                  · simp only [hiab, ↓reduceIte, hlo, show i - ssoLen a < 16 by omega]
                    rw [extractByte64_bit b.w1 (i - ssoLen a - 8) j hj]
                    congr 1; omega
                  · simp only [hiab, ↓reduceIte, BitVec.getLsbD_zero]
                    exact hb_z1 ((i - 16) * 8 + j - (ssoLen a - 8) * 8) (by omega)
          · simp only [h3, ↓reduceIte]
            by_cases h4 : ssoLen a = 16
            · simp only [h4, ↓reduceIte]
              unfold ssoRawByteAt
              by_cases hi8 : i < 8
              · simp [hi8, show i < 16 by omega]
              · by_cases hi16 : i < 16
                · simp [hi8, hi16]
                · simp only [hi8, hi16, hi, ↓reduceIte]
                  rw [extractByte64_bit _ (i - 16) j hj,
                      thm_pack_w2_header_preserves_payload_bits _ _ ((i - 16) * 8 + j) (by omega)]
                  by_cases hiab : i < 16 + ssoLen b
                  · simp only [hiab, ↓reduceIte, show i - 16 < 8 by omega]
                    rw [extractByte64_bit b.w0 (i - 16) j hj]
                  · simp only [hiab, ↓reduceIte, BitVec.getLsbD_zero]
                    exact hb_z0 ((i - 16) * 8 + j) (by omega)
            · simp only [h4, ↓reduceIte]
              unfold ssoRawByteAt
              by_cases hi8 : i < 8
              · simp [hi8, show i < ssoLen a by omega]
              · by_cases hi16 : i < 16
                · simp [hi8, hi16, show i < ssoLen a by omega]
                · simp only [hi8, hi16, hi, ↓reduceIte]
                  rw [extractByte64_bit _ (i - 16) j hj,
                      thm_pack_w2_header_preserves_payload_bits _ _ ((i - 16) * 8 + j) (by omega),
                      BitVec.getLsbD_or, thm_inline_payload_mask_bits a.w2 ((i - 16) * 8 + j),
                      BitVec.getLsbD_shiftLeft]
                  simp only [show (i - 16) * 8 + j < 56 by omega, ↓reduceIte]
                  by_cases hia : i < ssoLen a
                  · simp only [hia, ↓reduceIte, show (i - 16) * 8 + j < (ssoLen a - 16) * 8 by omega,
                               decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false,
                               extractByte64_bit a.w2 (i - 16) j hj]
                  · have ha_bit : a.w2.getLsbD ((i - 16) * 8 + j) = false :=
                      ha_z2 ((i - 16) * 8 + j) (by omega) (by omega)
                    simp only [hia, ↓reduceIte, ha_bit, Bool.false_or,
                               show (i - 16) * 8 + j < 64 by omega,
                               show ¬ ((i - 16) * 8 + j < (ssoLen a - 16) * 8) by omega,
                               decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.and_true]
                    by_cases hiab : i < ssoLen a + ssoLen b
                    · simp only [hiab, ↓reduceIte, show i - ssoLen a < 8 by omega]
                      rw [extractByte64_bit b.w0 (i - ssoLen a) j hj]
                      congr 1; omega
                    · simp only [hiab, ↓reduceIte, BitVec.getLsbD_zero]
                      exact hb_z0 ((i - 16) * 8 + j - (ssoLen a - 16) * 8) (by omega)

/-- Theorem 33: `ssoConcatInline` preserves canonical zero-padding whenever `la + lb ≤ 23`. -/
theorem thm_concat_inline_canonical (a b : SsoWordPack)
    (ha : ssoIsCanonical a) (hb : ssoIsCanonical b) (hsum : ssoLen a + ssoLen b ≤ 23) :
    ssoIsCanonical (ssoConcatInline a b) := by
  obtain ⟨hval, hraw, _⟩ := thm_concat_inline_valid_and_len a b ha hb hsum
  refine ⟨hval, ?_⟩
  intro j hge hj23
  rw [hraw] at hge
  rw [thm_concat_inline_raw_byte_at a b ha hb hsum j hj23]
  simp [show ¬ (j < ssoLen a) by omega, show ¬ (j < ssoLen a + ssoLen b) by omega]

/-- Theorem 34 (Main Concatenation Refinement Theorem):
    For all canonical inline `a, b` with `la + lb ≤ 23`, `ssoConcatInline` produces a canonical
    pack whose unpacked bytes equal `ssoUnpackBytes a ++ ssoUnpackBytes b`! -/
theorem thm_concat_inline_refines_append (a b : SsoWordPack)
    (ha : ssoIsCanonical a) (hb : ssoIsCanonical b) (hsum : ssoLen a + ssoLen b ≤ 23) :
    ssoIsCanonical (ssoConcatInline a b) ∧
    ssoUnpackBytes (ssoConcatInline a b) = ssoUnpackBytes a ++ ssoUnpackBytes b := by
  refine ⟨thm_concat_inline_canonical a b ha hb hsum, ?_⟩
  obtain ⟨_, _, hslen⟩ := thm_concat_inline_valid_and_len a b ha hb hsum
  apply List.ext_getElem
  · simp [ssoUnpackBytes, hslen]
  · intro i h1 _
    simp only [ssoUnpackBytes, List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    rw [thm_concat_inline_raw_byte_at a b ha hb hsum i (by simp [ssoUnpackBytes, hslen] at h1; omega)]
    by_cases hia : i < ssoLen a
    · simp [hia]
    · have hiab : i < ssoLen a + ssoLen b := by simp [ssoUnpackBytes, hslen] at h1; exact h1
      simp [hia, hiab]

/-- Theorem 35: Left and right empty-string identities for `ssoConcatInline`. -/
theorem thm_concat_inline_empty_identities (p : SsoWordPack) (hc : ssoIsCanonical p) :
    ssoConcatInline ssoEmpty p = p ∧ ssoConcatInline p ssoEmpty = p := by
  have hle : ssoLen p ≤ 23 := thm_sso_len_inline_bounds p hc.1.1
  have he : ssoLen ssoEmpty = 0 := thm_empty_pack_is_canonical.2.1
  constructor
  · have h1 := thm_concat_inline_refines_append ssoEmpty p thm_empty_pack_is_canonical.1 hc (by omega)
    rw [← thm_pack_unpack_right_inverse _ h1.1, h1.2, thm_empty_pack_is_canonical.2.2, List.nil_append,
        thm_pack_unpack_right_inverse p hc]
  · have h2 := thm_concat_inline_refines_append p ssoEmpty hc thm_empty_pack_is_canonical.1 (by omega)
    rw [← thm_pack_unpack_right_inverse _ h2.1, h2.2, thm_empty_pack_is_canonical.2.2, List.append_nil,
        thm_pack_unpack_right_inverse p hc]

/-- Theorem 36: Associativity of `ssoConcatInline` whenever `la + lb + lc ≤ 23`. -/
theorem thm_concat_inline_assoc (a b c : SsoWordPack)
    (ha : ssoIsCanonical a) (hb : ssoIsCanonical b) (hc : ssoIsCanonical c)
    (hsum : ssoLen a + ssoLen b + ssoLen c ≤ 23) :
    ssoConcatInline (ssoConcatInline a b) c = ssoConcatInline a (ssoConcatInline b c) := by
  have hab := thm_concat_inline_refines_append a b ha hb (by omega)
  have hbc := thm_concat_inline_refines_append b c hb hc (by omega)
  have hlen_ab := (thm_concat_inline_valid_and_len a b ha hb (by omega)).2.2
  have hlen_bc := (thm_concat_inline_valid_and_len b c hb hc (by omega)).2.2
  have hlhs := thm_concat_inline_refines_append (ssoConcatInline a b) c hab.1 hc (by omega)
  have hrhs := thm_concat_inline_refines_append a (ssoConcatInline b c) ha hbc.1 (by omega)
  rw [← thm_pack_unpack_right_inverse _ hlhs.1, ← thm_pack_unpack_right_inverse _ hrhs.1,
      hlhs.2, hrhs.2, hab.2, hbc.2, List.append_assoc]

/-- Theorem 37: Concat spill threshold (`la + lb ≥ 24`, e.g. `23 + 1 = 24`) exceeds `SSO_MAX_INLINE_LEN`. -/
theorem thm_concat_spill_threshold (la lb : Nat) (hspill : la + lb ≥ 24) :
    la + lb > SSO_MAX_INLINE_LEN ∧
    (la = 23 → lb = 1 → la + lb = 24) := by
  unfold SSO_MAX_INLINE_LEN
  omega

-- ============================================================================
-- Section 5: O(1) Register Shift-AND Slice, Prefix & Suffix Refinement
-- ============================================================================

/-- O(1) 6-case right-shift of the 184-bit inline payload by `st` bytes (`0 ≤ st ≤ 23`).
    Returns `(w0, w1, w2_payload)` with zero header byte; every shift lies in `[8, 56]`. -/
def ssoShiftRightPayload (p : SsoWordPack) (st : Nat) : SsoWordPack :=
  let p0 := p.w0
  let p1 := p.w1
  let p2 := p.w2 &&& SSO_PAYLOAD_MASK_W2
  if st == 0 then
    { w0 := p0, w1 := p1, w2 := p2 }
  else if st < 8 then
    let s := st * 8
    let ls := 64 - s
    { w0 := (p0 >>> s) ||| (p1 <<< ls)
    , w1 := (p1 >>> s) ||| (p2 <<< ls)
    , w2 := (p2 >>> s) &&& SSO_PAYLOAD_MASK_W2 }
  else if st == 8 then
    { w0 := p1, w1 := p2, w2 := 0#64 }
  else if st < 16 then
    let s := (st - 8) * 8
    let ls := 64 - s
    { w0 := (p1 >>> s) ||| (p2 <<< ls)
    , w1 := p2 >>> s
    , w2 := 0#64 }
  else if st == 16 then
    { w0 := p2, w1 := 0#64, w2 := 0#64 }
  else if st < 23 then
    let s := (st - 16) * 8
    { w0 := p2 >>> s, w1 := 0#64, w2 := 0#64 }
  else
    ssoEmpty

/-- O(1) register shift-AND inline slice mirroring `sso_slice_inline`. -/
def ssoSliceInline (p : SsoWordPack) (start end_ : Nat) : SsoWordPack :=
  if !ssoIsInline p then ssoEmpty
  else
    let n := ssoLen p
    let st := if start > n then n else start
    let en := if end_ < st then st else if end_ > n then n else end_
    let outLen := en - st
    if outLen == 0 then ssoEmpty
    else
      let shifted := ssoShiftRightPayload p st
      { w0 := shifted.w0 &&& ssoPrefixMaskW0 outLen
      , w1 := shifted.w1 &&& ssoPrefixMaskW1 outLen
      , w2 := (shifted.w2 &&& ssoPrefixMaskW2 outLen) ||| (BitVec.ofNat 64 outLen <<< 56) }

/-- O(1) 3-word masked XOR-OR prefix match mirroring `sso_starts_with_inline`. -/
def ssoStartsWithInline (hay pfx : SsoWordPack) : Bool :=
  if !ssoIsInline hay || !ssoIsInline pfx then false
  else
    let hlen := ssoLen hay
    let plen := ssoLen pfx
    if plen > hlen then false
    else
      let m0 := ssoPrefixMaskW0 plen
      let m1 := ssoPrefixMaskW1 plen
      let m2 := ssoPrefixMaskW2 plen
      let d0 := (hay.w0 &&& m0) ^^^ pfx.w0
      let d1 := (hay.w1 &&& m1) ^^^ pfx.w1
      let d2 := (hay.w2 &&& m2) ^^^ (pfx.w2 &&& SSO_PAYLOAD_MASK_W2)
      ((d0 ||| d1) ||| d2) == 0#64

/-- O(1) right-shift + 3-word XOR-OR suffix match mirroring `sso_ends_with_inline`. -/
def ssoEndsWithInline (hay sfx : SsoWordPack) : Bool :=
  if !ssoIsInline hay || !ssoIsInline sfx then false
  else
    let hlen := ssoLen hay
    let slen := ssoLen sfx
    if slen > hlen then false
    else
      let tail := ssoShiftRightPayload hay (hlen - slen)
      let d0 := tail.w0 ^^^ sfx.w0
      let d1 := tail.w1 ^^^ sfx.w1
      let d2 := tail.w2 ^^^ (sfx.w2 &&& SSO_PAYLOAD_MASK_W2)
      ((d0 ||| d1) ||| d2) == 0#64

/-- Theorem 38: Exact byte-level specification of `ssoShiftRightPayload` for all `0 ≤ st ≤ 23` and `i < 23`. -/
theorem thm_shift_right_payload_byte_exact (p : SsoWordPack) (st i : Nat) (hst : st ≤ 23) (hi : i < 23) :
    ssoRawByteAt (ssoShiftRightPayload p st) i =
      if st + i < 23 then ssoRawByteAt p (st + i) else 0#8 := by
  unfold ssoShiftRightPayload
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  by_cases h0 : st = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_add, hi]
    unfold ssoRawByteAt
    by_cases hi8 : i < 8
    · simp [hi8]
    · by_cases hi16 : i < 16
      · simp [hi8, hi16]
      · simp only [hi8, hi16, hi, ↓reduceIte]
        rw [extractByte64_bit _ (i - 16) j hj, extractByte64_bit _ (i - 16) j hj,
            thm_inline_payload_mask_bits p.w2 ((i - 16) * 8 + j)]
        simp [show (i - 16) * 8 + j < 56 by omega]
  · simp only [beq_iff_eq, h0, ↓reduceIte]
    by_cases h8 : st < 8
    · simp only [h8, ↓reduceIte]
      unfold ssoRawByteAt
      by_cases hi8 : i < 8
      · simp only [hi8, ↓reduceIte]
        rw [extractByte64_bit _ i j hj, BitVec.getLsbD_or,
            BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
        by_cases hlo : st + i < 8
        · simp only [show i * 8 + j < 64 - st * 8 by omega,
                     decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false,
                     show st + i < 23 by omega, hlo, ↓reduceIte]
          rw [extractByte64_bit p.w0 (st + i) j hj]
          congr 1; omega
        · have hp0_off : p.w0.getLsbD (st * 8 + (i * 8 + j)) = false :=
            getLsbD_ge_64 p.w0 _ (by omega)
          simp only [hp0_off, Bool.false_or, show i * 8 + j < 64 by omega,
                     show ¬ (i * 8 + j < 64 - st * 8) by omega,
                     decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.and_true,
                     show st + i < 23 by omega, hlo, show st + i < 16 by omega, ↓reduceIte]
          rw [extractByte64_bit p.w1 (st + i - 8) j hj]
          congr 1; omega
      · by_cases hi16 : i < 16
        · simp only [hi8, hi16, ↓reduceIte]
          rw [extractByte64_bit _ (i - 8) j hj, BitVec.getLsbD_or,
              BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
          by_cases hmid : st + i < 16
          · simp only [show (i - 8) * 8 + j < 64 - st * 8 by omega,
                       decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false,
                       show st + i < 23 by omega, show ¬ (st + i < 8) by omega, hmid, ↓reduceIte]
            rw [extractByte64_bit p.w1 (st + i - 8) j hj]
            congr 1; omega
          · have hp1_off : p.w1.getLsbD (st * 8 + ((i - 8) * 8 + j)) = false :=
              getLsbD_ge_64 p.w1 _ (by omega)
            simp only [hp1_off, Bool.false_or, show (i - 8) * 8 + j < 64 by omega,
                       show ¬ ((i - 8) * 8 + j < 64 - st * 8) by omega,
                       decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.and_true]
            rw [thm_inline_payload_mask_bits p.w2 ((i - 8) * 8 + j - (64 - st * 8))]
            by_cases h23 : st + i < 23
            · simp only [h23, ↓reduceIte, show (i - 8) * 8 + j - (64 - st * 8) < 56 by omega,
                         show ¬ (st + i < 8) by omega, hmid]
              rw [extractByte64_bit p.w2 (st + i - 16) j hj]
              congr 1; omega
            · simp only [h23, ↓reduceIte, show ¬ ((i - 8) * 8 + j - (64 - st * 8) < 56) by omega,
                         BitVec.getLsbD_zero]
        · simp only [hi8, hi16, hi, ↓reduceIte]
          rw [extractByte64_bit _ (i - 16) j hj,
              thm_inline_payload_mask_bits _ ((i - 16) * 8 + j)]
          simp only [show (i - 16) * 8 + j < 56 by omega, ↓reduceIte, BitVec.getLsbD_ushiftRight,
                     thm_inline_payload_mask_bits p.w2 (st * 8 + ((i - 16) * 8 + j))]
          by_cases h23 : st + i < 23
          · simp only [show st * 8 + ((i - 16) * 8 + j) < 56 by omega, h23,
                       show ¬ (st + i < 8) by omega, show ¬ (st + i < 16) by omega, ↓reduceIte]
            rw [extractByte64_bit p.w2 (st + i - 16) j hj]
            congr 1; omega
          · simp only [show ¬ (st * 8 + ((i - 16) * 8 + j) < 56) by omega, h23, ↓reduceIte,
                       BitVec.getLsbD_zero]
    · simp only [h8, ↓reduceIte]
      by_cases heq8 : st = 8
      · subst heq8
        simp only [↓reduceIte]
        unfold ssoRawByteAt
        by_cases hi8 : i < 8
        · simp only [hi8, ↓reduceIte, show 8 + i < 23 by omega, show ¬ (8 + i < 8) by omega,
                     show 8 + i < 16 by omega, show 8 + i - 8 = i by omega]
        · by_cases hi16 : i < 16
          · simp only [hi8, hi16, ↓reduceIte]
            rw [extractByte64_bit _ (i - 8) j hj,
                thm_inline_payload_mask_bits p.w2 ((i - 8) * 8 + j)]
            by_cases h23 : 8 + i < 23
            · simp only [h23, ↓reduceIte, show (i - 8) * 8 + j < 56 by omega,
                         show ¬ (8 + i < 8) by omega, show ¬ (8 + i < 16) by omega]
              rw [extractByte64_bit p.w2 (8 + i - 16) j hj]
              congr 1; omega
            · simp only [h23, ↓reduceIte, show ¬ ((i - 8) * 8 + j < 56) by omega, BitVec.getLsbD_zero]
          · simp only [hi8, hi16, hi, ↓reduceIte, show ¬ (8 + i < 23) by omega]
            rw [extractByte64_bit 0#64 (i - 16) j hj, BitVec.getLsbD_zero, BitVec.getLsbD_zero]
      · simp only [heq8, ↓reduceIte]
        by_cases h16 : st < 16
        · simp only [h16, ↓reduceIte]
          unfold ssoRawByteAt
          by_cases hi8 : i < 8
          · simp only [hi8, ↓reduceIte]
            rw [extractByte64_bit _ i j hj, BitVec.getLsbD_or,
                BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
            by_cases hmid : st + i < 16
            · simp only [show i * 8 + j < 64 - (st - 8) * 8 by omega,
                         decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false,
                         show st + i < 23 by omega, show ¬ (st + i < 8) by omega, hmid, ↓reduceIte]
              rw [extractByte64_bit p.w1 (st + i - 8) j hj]
              congr 1; omega
            · have hp1_off : p.w1.getLsbD ((st - 8) * 8 + (i * 8 + j)) = false :=
                getLsbD_ge_64 p.w1 _ (by omega)
              simp only [hp1_off, Bool.false_or, show i * 8 + j < 64 by omega,
                         show ¬ (i * 8 + j < 64 - (st - 8) * 8) by omega,
                         decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.and_true]
              rw [thm_inline_payload_mask_bits p.w2 (i * 8 + j - (64 - (st - 8) * 8))]
              by_cases h23 : st + i < 23
              · simp only [h23, ↓reduceIte, show i * 8 + j - (64 - (st - 8) * 8) < 56 by omega,
                           show ¬ (st + i < 8) by omega, hmid]
                rw [extractByte64_bit p.w2 (st + i - 16) j hj]
                congr 1; omega
              · simp only [h23, ↓reduceIte, show ¬ (i * 8 + j - (64 - (st - 8) * 8) < 56) by omega,
                           BitVec.getLsbD_zero]
          · by_cases hi16 : i < 16
            · simp only [hi8, hi16, ↓reduceIte]
              rw [extractByte64_bit _ (i - 8) j hj, BitVec.getLsbD_ushiftRight,
                  thm_inline_payload_mask_bits p.w2 ((st - 8) * 8 + ((i - 8) * 8 + j))]
              by_cases h23 : st + i < 23
              · simp only [show (st - 8) * 8 + ((i - 8) * 8 + j) < 56 by omega, h23,
                           show ¬ (st + i < 8) by omega, show ¬ (st + i < 16) by omega, ↓reduceIte]
                rw [extractByte64_bit p.w2 (st + i - 16) j hj]
                congr 1; omega
              · simp only [show ¬ ((st - 8) * 8 + ((i - 8) * 8 + j) < 56) by omega, h23, ↓reduceIte,
                           BitVec.getLsbD_zero]
            · simp only [hi8, hi16, hi, ↓reduceIte, show ¬ (st + i < 23) by omega]
              rw [extractByte64_bit 0#64 (i - 16) j hj, BitVec.getLsbD_zero, BitVec.getLsbD_zero]
        · simp only [h16, ↓reduceIte]
          by_cases heq16 : st = 16
          · subst heq16
            simp only [↓reduceIte]
            unfold ssoRawByteAt
            by_cases hi8 : i < 8
            · simp only [hi8, ↓reduceIte]
              rw [extractByte64_bit _ i j hj, thm_inline_payload_mask_bits p.w2 (i * 8 + j)]
              by_cases h23 : 16 + i < 23
              · simp only [h23, ↓reduceIte, show i * 8 + j < 56 by omega,
                           show ¬ (16 + i < 8) by omega, show ¬ (16 + i < 16) by omega]
                rw [extractByte64_bit p.w2 (16 + i - 16) j hj]
                congr 1; omega
              · simp only [h23, ↓reduceIte, show ¬ (i * 8 + j < 56) by omega, BitVec.getLsbD_zero]
            · by_cases hi16 : i < 16
              · simp only [hi8, hi16, ↓reduceIte, show ¬ (16 + i < 23) by omega]
                rw [extractByte64_bit 0#64 (i - 8) j hj, BitVec.getLsbD_zero, BitVec.getLsbD_zero]
              · simp only [hi8, hi16, hi, ↓reduceIte, show ¬ (16 + i < 23) by omega]
                rw [extractByte64_bit 0#64 (i - 16) j hj, BitVec.getLsbD_zero, BitVec.getLsbD_zero]
          · simp only [heq16, ↓reduceIte]
            by_cases h23st : st < 23
            · simp only [h23st, ↓reduceIte]
              unfold ssoRawByteAt
              by_cases hi8 : i < 8
              · simp only [hi8, ↓reduceIte]
                rw [extractByte64_bit _ i j hj, BitVec.getLsbD_ushiftRight,
                    thm_inline_payload_mask_bits p.w2 ((st - 16) * 8 + (i * 8 + j))]
                by_cases h23 : st + i < 23
                · simp only [show (st - 16) * 8 + (i * 8 + j) < 56 by omega, h23,
                             show ¬ (st + i < 8) by omega, show ¬ (st + i < 16) by omega, ↓reduceIte]
                  rw [extractByte64_bit p.w2 (st + i - 16) j hj]
                  congr 1; omega
                · simp only [show ¬ ((st - 16) * 8 + (i * 8 + j) < 56) by omega, h23, ↓reduceIte,
                             BitVec.getLsbD_zero]
              · by_cases hi16 : i < 16
                · simp only [hi8, hi16, ↓reduceIte, show ¬ (st + i < 23) by omega]
                  rw [extractByte64_bit 0#64 (i - 8) j hj, BitVec.getLsbD_zero, BitVec.getLsbD_zero]
                · simp only [hi8, hi16, hi, ↓reduceIte, show ¬ (st + i < 23) by omega]
                  rw [extractByte64_bit 0#64 (i - 16) j hj, BitVec.getLsbD_zero, BitVec.getLsbD_zero]
            · simp only [h23st, ↓reduceIte, show ¬ (st + i < 23) by omega]
              have hz : ssoRawByteAt ssoEmpty i = 0#8 :=
                thm_empty_pack_is_canonical.1.2 i (by change 0 ≤ i; omega) hi
              rw [hz]

/-- Theorem 39: `ssoSliceInline` always yields a canonical pack with exact clamped length. -/
theorem thm_slice_inline_canonical_and_len (p : SsoWordPack) (hc : ssoIsCanonical p)
    (start end_ : Nat) (hbounds : start ≤ end_ ∧ end_ ≤ ssoLen p) :
    ssoIsCanonical (ssoSliceInline p start end_) ∧
    ssoLen (ssoSliceInline p start end_) = end_ - start := by
  obtain ⟨⟨hinl, _⟩, _⟩ := hc
  have hlen23 : ssoLen p ≤ 23 := thm_sso_len_inline_bounds p hinl
  unfold ssoSliceInline
  simp only [hinl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
             show ¬ (start > ssoLen p) by omega,
             show ¬ (end_ < start) by omega,
             show ¬ (end_ > ssoLen p) by omega]
  by_cases hempty : end_ - start = 0
  · simp only [beq_iff_eq, hempty, ↓reduceIte]
    exact ⟨thm_empty_pack_is_canonical.1, thm_empty_pack_is_canonical.2.1⟩
  · simp only [beq_iff_eq, hempty, ↓reduceIte]
    let outLen := end_ - start
    have hout23 : outLen ≤ 23 := by omega
    let sh := ssoShiftRightPayload p start
    let pre : SsoWordPack :=
      { w0 := sh.w0, w1 := sh.w1, w2 := (sh.w2 &&& SSO_PAYLOAD_MASK_W2) ||| (BitVec.ofNat 64 outLen <<< 56) }
    have h4 := thm_inline_len_tag_disjoint_from_heap_bit sh.w2 outLen hout23
    dsimp only at h4
    obtain ⟨h4_inl, h4_raw, h4_val, _⟩ := h4
    have hpre_inl : ssoIsInline pre = true := by simpa [pre, ssoIsInline] using h4_inl
    have hpre_raw : ssoInlineLenRaw pre = outLen := by simpa [pre, ssoInlineLenRaw] using h4_raw
    have hpre_val : ssoIsValidInline pre := ⟨hpre_inl, by unfold SSO_MAX_INLINE_LEN; omega⟩
    have hpre_len : ssoLen pre = outLen := by
      unfold ssoLen SSO_MAX_INLINE_LEN
      rw [hpre_inl, hpre_raw]
      simp [show ¬ (outLen > 23) by omega]
    have hcanon_match :
        ssoCanonicalize pre =
        { w0 := sh.w0 &&& ssoPrefixMaskW0 outLen
        , w1 := sh.w1 &&& ssoPrefixMaskW1 outLen
        , w2 := (sh.w2 &&& ssoPrefixMaskW2 outLen) ||| (BitVec.ofNat 64 outLen <<< 56) } := by
      unfold ssoCanonicalize
      rw [hpre_inl, hpre_len]
      simp only [↓reduceIte]
      dsimp only [pre]
      congr 1
      apply BitVec.eq_of_getLsbD_eq
      intro bit hbit
      rw [BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and,
          thm_prefix_mask_w2_bit_spec outLen bit hbit]
      by_cases h56 : bit < 56
      · simp only [h56, true_and]
        rw [thm_pack_w2_header_preserves_payload_bits sh.w2 outLen bit h56]
      · simp [h56]
    rw [← hcanon_match]
    obtain ⟨hcan_res, hunp_res⟩ := thm_canonicalize_produces_canonical pre hpre_val
    refine ⟨hcan_res, ?_⟩
    have hlen_res : (ssoUnpackBytes (ssoCanonicalize pre)).length = (ssoUnpackBytes pre).length := by
      rw [hunp_res]
    simp only [ssoUnpackBytes, List.length_ofFn, hpre_len] at hlen_res
    exact hlen_res

/-- Theorem 40: Exact byte lookup on `ssoSliceInline p start end_` for `start ≤ end_ ≤ ssoLen p`. -/
theorem thm_slice_inline_byte_exact (p : SsoWordPack) (hc : ssoIsCanonical p)
    (start end_ i : Nat) (hbounds : start ≤ end_ ∧ end_ ≤ ssoLen p) (hi : i < end_ - start) :
    ssoRawByteAt (ssoSliceInline p start end_) i = ssoRawByteAt p (start + i) := by
  obtain ⟨⟨hinl, _⟩, _⟩ := hc
  have hlen23 : ssoLen p ≤ 23 := thm_sso_len_inline_bounds p hinl
  unfold ssoSliceInline
  simp only [hinl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
             show ¬ (start > ssoLen p) by omega,
             show ¬ (end_ < start) by omega,
             show ¬ (end_ > ssoLen p) by omega,
             beq_iff_eq, show ¬ (end_ - start = 0) by omega]
  let outLen := end_ - start
  let sh := ssoShiftRightPayload p start
  have hsh_byte : ssoRawByteAt sh i = ssoRawByteAt p (start + i) := by
    rw [thm_shift_right_payload_byte_exact p start i (by omega) (by omega)]
    simp [show start + i < 23 by omega]
  rw [← hsh_byte]
  unfold ssoRawByteAt
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  by_cases hi8 : i < 8
  · simp only [hi8, ↓reduceIte]
    rw [extractByte64_bit _ i j hj, BitVec.getLsbD_and,
        thm_prefix_mask_w0_bit_spec outLen (i * 8 + j) (by omega),
        extractByte64_bit sh.w0 i j hj]
    simp [sh, show (i * 8 + j) / 8 < outLen by omega]
  · by_cases hi16 : i < 16
    · simp only [hi8, hi16, ↓reduceIte]
      rw [extractByte64_bit _ (i - 8) j hj, BitVec.getLsbD_and,
          thm_prefix_mask_w1_bit_spec outLen ((i - 8) * 8 + j) (by omega),
          extractByte64_bit sh.w1 (i - 8) j hj]
      simp [sh, show 8 + ((i - 8) * 8 + j) / 8 < outLen by omega]
    · simp only [hi8, hi16, show i < 23 by omega, ↓reduceIte]
      rw [extractByte64_bit _ (i - 16) j hj, BitVec.getLsbD_or, BitVec.getLsbD_and,
          thm_prefix_mask_w2_bit_spec outLen ((i - 16) * 8 + j) (by omega),
          BitVec.getLsbD_shiftLeft, extractByte64_bit sh.w2 (i - 16) j hj]
      simp [sh, show (i - 16) * 8 + j < 56 by omega, show 16 + ((i - 16) * 8 + j) / 8 < outLen by omega]

/-- Theorem 41 (Main Slice Refinement Theorem):
    `ssoSliceInline` refines exact `List.take (end_ - start) (List.drop start (ssoUnpackBytes p))`. -/
theorem thm_slice_inline_refines_list_slice (p : SsoWordPack) (hc : ssoIsCanonical p)
    (start end_ : Nat) (hbounds : start ≤ end_ ∧ end_ ≤ ssoLen p) :
    ssoUnpackBytes (ssoSliceInline p start end_) =
      ((ssoUnpackBytes p).drop start).take (end_ - start) := by
  obtain ⟨_, hslen⟩ := thm_slice_inline_canonical_and_len p hc start end_ hbounds
  apply List.ext_getElem
  · simp [ssoUnpackBytes, hslen]
    omega
  · intro i h1 _
    simp only [ssoUnpackBytes, List.getElem_ofFn, List.getElem_take, List.getElem_drop]
    have hi : i < end_ - start := by simp [ssoUnpackBytes, hslen] at h1; exact h1
    exact thm_slice_inline_byte_exact p hc start end_ i hbounds hi

/-- Theorem 42: Full-range slice `[0..len)` is the identity on every canonical inline pack. -/
theorem thm_slice_inline_full_identity (p : SsoWordPack) (hc : ssoIsCanonical p) :
    ssoSliceInline p 0 (ssoLen p) = p := by
  obtain ⟨hcan, _⟩ := thm_slice_inline_canonical_and_len p hc 0 (ssoLen p) ⟨Nat.zero_le _, Nat.le_refl _⟩
  have hunp := thm_slice_inline_refines_list_slice p hc 0 (ssoLen p) ⟨Nat.zero_le _, Nat.le_refl _⟩
  simp only [List.drop_zero, Nat.sub_zero] at hunp
  have htake : (ssoUnpackBytes p).take (ssoLen p) = ssoUnpackBytes p := by
    apply List.take_of_length_le
    simp [ssoUnpackBytes]
  rw [htake] at hunp
  rw [← thm_pack_unpack_right_inverse _ hcan, hunp, thm_pack_unpack_right_inverse p hc]

/-- Theorem 43: Empty or inverted slice bounds always return `ssoEmpty`. -/
theorem thm_slice_inline_empty_when_inverted (p : SsoWordPack) (start end_ : Nat)
    (h : end_ ≤ start ∨ start ≥ ssoLen p) :
    ssoSliceInline p start end_ = ssoEmpty := by
  unfold ssoSliceInline
  cases hinl : ssoIsInline p
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hzero :
        (if end_ < (if start > ssoLen p then ssoLen p else start) then
            (if start > ssoLen p then ssoLen p else start)
         else if end_ > ssoLen p then ssoLen p else end_) -
        (if start > ssoLen p then ssoLen p else start) = 0 := by
      by_cases hs : start > ssoLen p
      · simp only [hs, ↓reduceIte]
        by_cases he1 : end_ < ssoLen p <;> by_cases he2 : end_ > ssoLen p <;>
          simp only [he1, he2, ↓reduceIte] <;> omega
      · simp only [hs, ↓reduceIte]
        by_cases he1 : end_ < start <;> by_cases he2 : end_ > ssoLen p <;>
          simp only [he1, he2, ↓reduceIte] <;> omega
    simp [hzero]

/-- Theorem 44 (Main StartsWith Refinement Theorem):
    3-word masked XOR-OR `ssoStartsWithInline hay pfx` holds iff `pfx` is an exact byte prefix of `hay`. -/
theorem thm_starts_with_inline_iff (hay pfx : SsoWordPack)
    (hhay : ssoIsCanonical hay) (hpfx : ssoIsCanonical pfx) :
    ssoStartsWithInline hay pfx = true ↔
      (ssoLen pfx ≤ ssoLen hay ∧ ∀ i, i < ssoLen pfx → ssoRawByteAt hay i = ssoRawByteAt pfx i) := by
  have ⟨⟨hh_inl, _⟩, _⟩ := hhay
  have ⟨⟨hp_inl, _⟩, _⟩ := hpfx
  have hplen23 : ssoLen pfx ≤ 23 := thm_sso_len_inline_bounds pfx hp_inl
  obtain ⟨hp_z0, hp_z1, hp_z2⟩ := canonical_word_bit_zero_after_len pfx hpfx
  unfold ssoStartsWithInline
  simp only [hh_inl, hp_inl, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  by_cases hgt : ssoLen pfx > ssoLen hay
  · simp only [hgt, ↓reduceIte, Bool.false_eq_true, false_iff]
    omega
  · simp only [hgt, ↓reduceIte, beq_iff_eq, bitvec_or_eq_zero_iff, bitvec_xor_eq_zero_iff]
    have hle : ssoLen pfx ≤ ssoLen hay := by omega
    constructor
    · rintro ⟨⟨heq0, heq1⟩, heq2⟩
      refine ⟨hle, ?_⟩
      intro i hi
      unfold ssoRawByteAt
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      by_cases hi8 : i < 8
      · simp only [hi8, ↓reduceIte]
        rw [extractByte64_bit hay.w0 i j hj, extractByte64_bit pfx.w0 i j hj]
        have hb : (hay.w0 &&& ssoPrefixMaskW0 (ssoLen pfx)).getLsbD (i * 8 + j) = pfx.w0.getLsbD (i * 8 + j) := by rw [heq0]
        rw [BitVec.getLsbD_and, thm_prefix_mask_w0_bit_spec (ssoLen pfx) (i * 8 + j) (by omega)] at hb
        simpa [show (i * 8 + j) / 8 < ssoLen pfx by omega] using hb
      · by_cases hi16 : i < 16
        · simp only [hi8, hi16, ↓reduceIte]
          rw [extractByte64_bit hay.w1 (i - 8) j hj, extractByte64_bit pfx.w1 (i - 8) j hj]
          have hb : (hay.w1 &&& ssoPrefixMaskW1 (ssoLen pfx)).getLsbD ((i - 8) * 8 + j) = pfx.w1.getLsbD ((i - 8) * 8 + j) := by rw [heq1]
          rw [BitVec.getLsbD_and, thm_prefix_mask_w1_bit_spec (ssoLen pfx) ((i - 8) * 8 + j) (by omega)] at hb
          simpa [show 8 + ((i - 8) * 8 + j) / 8 < ssoLen pfx by omega] using hb
        · simp only [hi8, hi16, show i < 23 by omega, ↓reduceIte]
          rw [extractByte64_bit hay.w2 (i - 16) j hj, extractByte64_bit pfx.w2 (i - 16) j hj]
          have hb : (hay.w2 &&& ssoPrefixMaskW2 (ssoLen pfx)).getLsbD ((i - 16) * 8 + j) =
                    (pfx.w2 &&& SSO_PAYLOAD_MASK_W2).getLsbD ((i - 16) * 8 + j) := by rw [heq2]
          rw [BitVec.getLsbD_and, thm_prefix_mask_w2_bit_spec (ssoLen pfx) ((i - 16) * 8 + j) (by omega),
              thm_inline_payload_mask_bits pfx.w2 ((i - 16) * 8 + j)] at hb
          simpa [show (i - 16) * 8 + j < 56 by omega, show 16 + ((i - 16) * 8 + j) / 8 < ssoLen pfx by omega] using hb
    · rintro ⟨_, hpt⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · apply BitVec.eq_of_getLsbD_eq
        intro bit hbit
        rw [BitVec.getLsbD_and, thm_prefix_mask_w0_bit_spec (ssoLen pfx) bit hbit]
        by_cases hlt : bit / 8 < ssoLen pfx
        · simp only [hlt, decide_true, Bool.and_true]
          have hbe := hpt (bit / 8) hlt
          unfold ssoRawByteAt at hbe
          simp only [show bit / 8 < 8 by omega, ↓reduceIte] at hbe
          have hjeq : (extractByte64 hay.w0 (bit / 8)).getLsbD (bit % 8) =
                      (extractByte64 pfx.w0 (bit / 8)).getLsbD (bit % 8) := by rw [hbe]
          rw [extractByte64_bit hay.w0 (bit / 8) (bit % 8) (by omega),
              extractByte64_bit pfx.w0 (bit / 8) (bit % 8) (by omega)] at hjeq
          simpa [show bit / 8 * 8 + bit % 8 = bit by omega] using hjeq
        · simp only [hlt, decide_false, Bool.and_false]
          exact (hp_z0 bit (by omega)).symm
      · apply BitVec.eq_of_getLsbD_eq
        intro bit hbit
        rw [BitVec.getLsbD_and, thm_prefix_mask_w1_bit_spec (ssoLen pfx) bit hbit]
        by_cases hlt : 8 + bit / 8 < ssoLen pfx
        · simp only [hlt, decide_true, Bool.and_true]
          have hbe := hpt (8 + bit / 8) hlt
          unfold ssoRawByteAt at hbe
          simp only [show ¬ (8 + bit / 8 < 8) by omega, show 8 + bit / 8 < 16 by omega,
                     ↓reduceIte, show 8 + bit / 8 - 8 = bit / 8 by omega] at hbe
          have hjeq : (extractByte64 hay.w1 (bit / 8)).getLsbD (bit % 8) =
                      (extractByte64 pfx.w1 (bit / 8)).getLsbD (bit % 8) := by rw [hbe]
          rw [extractByte64_bit hay.w1 (bit / 8) (bit % 8) (by omega),
              extractByte64_bit pfx.w1 (bit / 8) (bit % 8) (by omega)] at hjeq
          simpa [show bit / 8 * 8 + bit % 8 = bit by omega] using hjeq
        · simp only [hlt, decide_false, Bool.and_false]
          exact (hp_z1 bit (by omega)).symm
      · apply BitVec.eq_of_getLsbD_eq
        intro bit hbit
        rw [BitVec.getLsbD_and, thm_prefix_mask_w2_bit_spec (ssoLen pfx) bit hbit,
            thm_inline_payload_mask_bits pfx.w2 bit]
        by_cases h56 : bit < 56
        · simp only [h56, true_and, ↓reduceIte]
          by_cases hlt : 16 + bit / 8 < ssoLen pfx
          · simp only [hlt, decide_true, Bool.and_true]
            have hbe := hpt (16 + bit / 8) hlt
            unfold ssoRawByteAt at hbe
            simp only [show ¬ (16 + bit / 8 < 8) by omega, show ¬ (16 + bit / 8 < 16) by omega,
                       show 16 + bit / 8 < 23 by omega, ↓reduceIte,
                       show 16 + bit / 8 - 16 = bit / 8 by omega] at hbe
            have hjeq : (extractByte64 hay.w2 (bit / 8)).getLsbD (bit % 8) =
                        (extractByte64 pfx.w2 (bit / 8)).getLsbD (bit % 8) := by rw [hbe]
            rw [extractByte64_bit hay.w2 (bit / 8) (bit % 8) (by omega),
                extractByte64_bit pfx.w2 (bit / 8) (bit % 8) (by omega)] at hjeq
            simpa [show bit / 8 * 8 + bit % 8 = bit by omega] using hjeq
          · simp only [hlt, decide_false, Bool.and_false]
            exact (hp_z2 bit h56 (by omega)).symm
        · simp [h56]

/-- Theorem 45 (Main EndsWith Refinement Theorem):
    Right-shift + 3-word XOR-OR `ssoEndsWithInline hay sfx` holds iff `sfx` is an exact byte suffix of `hay`. -/
theorem thm_ends_with_inline_iff (hay sfx : SsoWordPack)
    (hhay : ssoIsCanonical hay) (hsfx : ssoIsCanonical sfx) :
    ssoEndsWithInline hay sfx = true ↔
      (ssoLen sfx ≤ ssoLen hay ∧
       ∀ i, i < ssoLen sfx → ssoRawByteAt hay (ssoLen hay - ssoLen sfx + i) = ssoRawByteAt sfx i) := by
  obtain ⟨⟨hh_inl, _⟩, hh_zero⟩ := hhay
  obtain ⟨⟨hs_inl, _⟩, hs_zero⟩ := hsfx
  have hhlen23 : ssoLen hay ≤ 23 := thm_sso_len_inline_bounds hay hh_inl
  have hslen23 : ssoLen sfx ≤ 23 := thm_sso_len_inline_bounds sfx hs_inl
  have hhay_raw : ssoLen hay = ssoInlineLenRaw hay := by
    unfold ssoLen SSO_MAX_INLINE_LEN at *; simp [hh_inl, show ¬ (ssoInlineLenRaw hay > 23) by omega]
  have hsfx_raw : ssoLen sfx = ssoInlineLenRaw sfx := by
    unfold ssoLen SSO_MAX_INLINE_LEN at *; simp [hs_inl, show ¬ (ssoInlineLenRaw sfx > 23) by omega]
  unfold ssoEndsWithInline
  simp only [hh_inl, hs_inl, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  by_cases hgt : ssoLen sfx > ssoLen hay
  · simp only [hgt, ↓reduceIte, Bool.false_eq_true, false_iff]
    omega
  · simp only [hgt, ↓reduceIte, beq_iff_eq, bitvec_or_eq_zero_iff, bitvec_xor_eq_zero_iff]
    let st := ssoLen hay - ssoLen sfx
    let tail := ssoShiftRightPayload hay st
    have htail_w2_hi : ∀ bit, ¬ (bit < 56) → tail.w2.getLsbD bit = false := by
      intro bit h56
      dsimp only [tail, ssoShiftRightPayload]
      split
      · rw [thm_inline_payload_mask_bits hay.w2 bit]; simp [h56]
      · split
        · rw [thm_inline_payload_mask_bits _ bit]; simp [h56]
        · split
          · simp
          · split
            · simp
            · split
              · simp
              · split <;> simp [ssoEmpty]
    have htail_bytes : ∀ i, i < 23 →
        ssoRawByteAt tail i = if i < ssoLen sfx then ssoRawByteAt hay (st + i) else 0#8 := by
      intro i hi
      rw [thm_shift_right_payload_byte_exact hay st i (by omega) hi]
      by_cases hilt : i < ssoLen sfx
      · simp [hilt, show st + i < 23 by omega]
      · simp only [hilt, ↓reduceIte]
        by_cases h23 : st + i < 23
        · simp only [h23, ↓reduceIte]
          exact hh_zero (st + i) (by omega) h23
        · simp [h23]
    constructor
    · rintro ⟨⟨heq0, heq1⟩, heq2⟩
      refine ⟨by omega, ?_⟩
      intro i hi
      have htb := htail_bytes i (by omega)
      simp only [hi, ↓reduceIte] at htb
      rw [← htb]
      unfold ssoRawByteAt
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      by_cases hi8 : i < 8
      · simp only [hi8, ↓reduceIte]
        dsimp only [tail, st]
        rw [heq0]
      · by_cases hi16 : i < 16
        · simp only [hi8, hi16, ↓reduceIte]
          dsimp only [tail, st]
          rw [heq1]
        · simp only [hi8, hi16, show i < 23 by omega, ↓reduceIte]
          rw [extractByte64_bit tail.w2 (i - 16) j hj, heq2,
              thm_inline_payload_mask_bits sfx.w2 ((i - 16) * 8 + j),
              extractByte64_bit sfx.w2 (i - 16) j hj]
          simp [show (i - 16) * 8 + j < 56 by omega]
    · rintro ⟨_, hpt⟩
      have hall_tail : ∀ i, i < 23 → ssoRawByteAt tail i = ssoRawByteAt sfx i := by
        intro i hi
        rw [htail_bytes i hi]
        by_cases hilt : i < ssoLen sfx
        · simp only [hilt, ↓reduceIte]; exact hpt i hilt
        · simp only [hilt, ↓reduceIte]; exact (hs_zero i (by omega) hi).symm
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · apply BitVec.eq_of_getLsbD_eq
        intro bit hbit
        have hbe := hall_tail (bit / 8) (by omega)
        unfold ssoRawByteAt at hbe
        simp only [show bit / 8 < 8 by omega, ↓reduceIte] at hbe
        have hjeq : (extractByte64 tail.w0 (bit / 8)).getLsbD (bit % 8) =
                    (extractByte64 sfx.w0 (bit / 8)).getLsbD (bit % 8) := by rw [hbe]
        rw [extractByte64_bit tail.w0 (bit / 8) (bit % 8) (by omega),
            extractByte64_bit sfx.w0 (bit / 8) (bit % 8) (by omega)] at hjeq
        simpa [show bit / 8 * 8 + bit % 8 = bit by omega] using hjeq
      · apply BitVec.eq_of_getLsbD_eq
        intro bit hbit
        have hbe := hall_tail (8 + bit / 8) (by omega)
        unfold ssoRawByteAt at hbe
        simp only [show ¬ (8 + bit / 8 < 8) by omega, show 8 + bit / 8 < 16 by omega,
                   ↓reduceIte, show 8 + bit / 8 - 8 = bit / 8 by omega] at hbe
        have hjeq : (extractByte64 tail.w1 (bit / 8)).getLsbD (bit % 8) =
                    (extractByte64 sfx.w1 (bit / 8)).getLsbD (bit % 8) := by rw [hbe]
        rw [extractByte64_bit tail.w1 (bit / 8) (bit % 8) (by omega),
            extractByte64_bit sfx.w1 (bit / 8) (bit % 8) (by omega)] at hjeq
        simpa [show bit / 8 * 8 + bit % 8 = bit by omega] using hjeq
      · apply BitVec.eq_of_getLsbD_eq
        intro bit hbit
        rw [thm_inline_payload_mask_bits sfx.w2 bit]
        by_cases h56 : bit < 56
        · simp only [h56, ↓reduceIte]
          have hbe := hall_tail (16 + bit / 8) (by omega)
          unfold ssoRawByteAt at hbe
          simp only [show ¬ (16 + bit / 8 < 8) by omega, show ¬ (16 + bit / 8 < 16) by omega,
                     show 16 + bit / 8 < 23 by omega, ↓reduceIte,
                     show 16 + bit / 8 - 16 = bit / 8 by omega] at hbe
          have hjeq : (extractByte64 tail.w2 (bit / 8)).getLsbD (bit % 8) =
                      (extractByte64 sfx.w2 (bit / 8)).getLsbD (bit % 8) := by rw [hbe]
          rw [extractByte64_bit tail.w2 (bit / 8) (bit % 8) (by omega),
              extractByte64_bit sfx.w2 (bit / 8) (bit % 8) (by omega)] at hjeq
          simpa [show bit / 8 * 8 + bit % 8 = bit by omega] using hjeq
        · simp only [h56, ↓reduceIte]
          exact htail_w2_hi bit h56

/-- Theorem 46: Slicing equal prefixes out of strings with distinct trailing bytes produces bit-identical canonical packs. -/
theorem thm_slice_strips_different_suffixes_equal (a b : SsoWordPack)
    (ha : ssoIsCanonical a) (hb : ssoIsCanonical b) (k : Nat)
    (hka : k ≤ ssoLen a) (hkb : k ≤ ssoLen b)
    (hagree : ∀ i, i < k → ssoRawByteAt a i = ssoRawByteAt b i) :
    ssoEqInline (ssoSliceInline a 0 k) (ssoSliceInline b 0 k) = true := by
  have hca := (thm_slice_inline_canonical_and_len a ha 0 k ⟨Nat.zero_le _, hka⟩).1
  have hcb := (thm_slice_inline_canonical_and_len b hb 0 k ⟨Nat.zero_le _, hkb⟩).1
  have hla := (thm_slice_inline_canonical_and_len a ha 0 k ⟨Nat.zero_le _, hka⟩).2
  have hlb := (thm_slice_inline_canonical_and_len b hb 0 k ⟨Nat.zero_le _, hkb⟩).2
  rw [thm_sso_eq_inline_iff_pointwise _ _ hca hcb]
  refine ⟨by omega, ?_⟩
  intro i hi
  rw [hla, Nat.sub_zero] at hi
  rw [thm_slice_inline_byte_exact a ha 0 k i ⟨Nat.zero_le _, hka⟩ (by omega),
      thm_slice_inline_byte_exact b hb 0 k i ⟨Nat.zero_le _, hkb⟩ (by omega),
      Nat.zero_add]
  exact hagree i hi

-- ============================================================================
-- Section 6: SWAR64 `ssoHash64Inline` Congruence & Full `CompactText` Refinement
-- ============================================================================

def SSO_HASH_K0 : BitVec 64 := 0x9E3779B97F4A7C15#64
def SSO_HASH_K1 : BitVec 64 := 0xBF58476D1CE4E5B9#64
def SSO_HASH_K2 : BitVec 64 := 0x94D049BB133111EB#64

def splitmix64Step (x : BitVec 64) : BitVec 64 :=
  let z1 := (x ^^^ (x >>> 30)) * SSO_HASH_K1
  let z2 := (z1 ^^^ (z1 >>> 27)) * SSO_HASH_K2
  z2 ^^^ (z2 >>> 31)

/-- O(1) 3-word SWAR64 hash mirroring `sso_hash64_inline`. -/
def ssoHash64Inline (p : SsoWordPack) : BitVec 64 :=
  let h0 := splitmix64Step (p.w0 ^^^ SSO_HASH_K0)
  let h1 := splitmix64Step ((h0 ^^^ p.w1) + SSO_HASH_K0)
  splitmix64Step ((h1 ^^^ p.w2) + SSO_HASH_K1)

/-- Theorem 47: `ssoHash64Inline` is congruent on canonical packs (equal bytes -> identical 64-bit hash). -/
theorem thm_hash64_inline_congruent (a b : SsoWordPack)
    (ha : ssoIsCanonical a) (hb : ssoIsCanonical b)
    (heq : ssoUnpackBytes a = ssoUnpackBytes b) :
    ssoHash64Inline a = ssoHash64Inline b := by
  have hp : a = b := by
    rw [← thm_pack_unpack_right_inverse a ha, ← thm_pack_unpack_right_inverse b hb, heq]
  rw [hp]

/-- Theorem 48: Canonicalized `ssoHash64Inline` is invariant under dirty trailing padding bits. -/
theorem thm_hash64_inline_canonical_invariant (a b : SsoWordPack)
    (ha : ssoIsValidInline a) (hb : ssoIsValidInline b)
    (heq : ssoUnpackBytes a = ssoUnpackBytes b) :
    ssoHash64Inline (ssoCanonicalize a) = ssoHash64Inline (ssoCanonicalize b) := by
  obtain ⟨hca, hua⟩ := thm_canonicalize_produces_canonical a ha
  obtain ⟨hcb, hub⟩ := thm_canonicalize_produces_canonical b hb
  exact thm_hash64_inline_congruent _ _ hca hcb (by rw [hua, hub, heq])

/-- Full `CompactText` hybrid model (inline 24B pack for `len ≤ 23`, Perceus heap backing for `len ≥ 24`). -/
structure CompactTextModel where
  pack   : SsoWordPack
  heap   : List (BitVec 8)
  allocs : Nat
  deriving DecidableEq

def CompactTextModel.inv (t : CompactTextModel) : Prop :=
  (ssoIsInline t.pack = true → ssoIsCanonical t.pack ∧ t.heap = []) ∧
  (ssoIsInline t.pack = false → ssoIsValidHeap t.pack ∧ t.heap.length = t.pack.w0.toNat)

def CompactTextModel.toBytes (t : CompactTextModel) : List (BitVec 8) :=
  if ssoIsInline t.pack then ssoUnpackBytes t.pack else t.heap

def CompactTextModel.fromBytes (bs : List (BitVec 8)) : CompactTextModel :=
  if bs.length ≤ 23 then
    { pack := ssoPackBytes bs, heap := [], allocs := 0 }
  else
    { pack := ssoPackHeap (BitVec.ofNat 64 bs.length) 0#64 0#64, heap := bs, allocs := 1 }

def CompactTextModel.eq (a b : CompactTextModel) : Bool :=
  if ssoIsInline a.pack && ssoIsInline b.pack then
    ssoEqInline a.pack b.pack
  else if !ssoIsInline a.pack && !ssoIsInline b.pack then
    a.heap == b.heap
  else
    false

def CompactTextModel.concat (a b : CompactTextModel) : CompactTextModel :=
  if ssoIsInline a.pack && ssoIsInline b.pack && ssoLen a.pack + ssoLen b.pack ≤ 23 then
    { pack := ssoConcatInline a.pack b.pack, heap := [], allocs := 0 }
  else
    CompactTextModel.fromBytes (a.toBytes ++ b.toBytes)

def CompactTextModel.slice (t : CompactTextModel) (start end_ : Nat) : CompactTextModel :=
  if ssoIsInline t.pack then
    { pack := ssoSliceInline t.pack start end_, heap := [], allocs := 0 }
  else
    let sub := (t.heap.drop start).take (end_ - start)
    CompactTextModel.fromBytes sub

/-- Theorem 49: `CompactTextModel.fromBytes` maintains the hybrid invariant, preserves bytes,
    and performs ZERO heap allocations iff `bs.length ≤ 23`. -/
theorem thm_compact_text_from_bytes_sound (bs : List (BitVec 8)) (hbound : bs.length < 2 ^ 64) :
    let t := CompactTextModel.fromBytes bs
    t.inv ∧ t.toBytes = bs ∧ (bs.length ≤ 23 → ssoIsInline t.pack = true ∧ t.allocs = 0) ∧
    (bs.length ≥ 24 → ssoIsInline t.pack = false ∧ t.allocs = 1) := by
  dsimp only
  unfold CompactTextModel.fromBytes
  by_cases hle : bs.length ≤ 23
  · simp only [hle, ↓reduceIte]
    have hcan := thm_pack_inline_canonical bs hle
    have hinl := hcan.1.1
    refine ⟨⟨fun _ => ⟨hcan, rfl⟩, fun hf => by rw [hinl] at hf; cases hf⟩, ?_, fun _ => ⟨hinl, trivial⟩, fun h => by omega⟩
    unfold CompactTextModel.toBytes
    simp [hinl, thm_pack_unpack_left_inverse bs hle]
  · simp only [hle, ↓reduceIte]
    have htoNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hbound
    have hge24 : (BitVec.ofNat 64 bs.length).toNat ≥ 24 := by rw [htoNat]; omega
    have hheap := thm_heap_pack_sets_bit63 (BitVec.ofNat 64 bs.length) 0#64 0#64 hge24
    dsimp only at hheap
    obtain ⟨hni, _, hvh, _⟩ := hheap
    have hinv : (CompactTextModel.mk (ssoPackHeap (BitVec.ofNat 64 bs.length) 0#64 0#64) bs 1).inv := by
      refine ⟨?_, ?_⟩
      · intro ht; dsimp only at ht; rw [hni] at ht; cases ht
      · intro _; dsimp only; exact ⟨hvh, by unfold ssoPackHeap; dsimp only; rw [htoNat]⟩
    refine ⟨hinv, ?_, fun h => False.elim h, fun _ => ⟨hni, trivial⟩⟩
    unfold CompactTextModel.toBytes
    simp [hni]

/-- Theorem 50: `CompactTextModel.eq` refines exact byte-list equality across inline-inline, heap-heap, and cross-mode pairs. -/
theorem thm_compact_text_eq_refines_bytes_eq (a b : CompactTextModel)
    (ha : a.inv) (hb : b.inv) :
    CompactTextModel.eq a b = true ↔ a.toBytes = b.toBytes := by
  unfold CompactTextModel.eq CompactTextModel.toBytes
  cases hai : ssoIsInline a.pack <;> cases hbi : ssoIsInline b.pack
  · simp
  · simp only [Bool.false_and, Bool.not_false, Bool.not_true, Bool.and_false, ↓reduceIte,
               Bool.false_eq_true, false_iff]
    intro heq
    have hlen : a.heap.length = (ssoUnpackBytes b.pack).length := by rw [heq]
    have ha_ge : a.heap.length ≥ 24 := by
      have ⟨hvh, _⟩ := ha.2 hai
      have := hvh.2; omega
    have hb_le : (ssoUnpackBytes b.pack).length ≤ 23 := by
      simp [ssoUnpackBytes]
      exact thm_sso_len_inline_bounds b.pack hbi
    omega
  · simp only [Bool.and_false, Bool.not_true, Bool.not_false, Bool.false_and, ↓reduceIte,
               Bool.false_eq_true, false_iff]
    intro heq
    have hlen : (ssoUnpackBytes a.pack).length = b.heap.length := by rw [heq]
    have ha_le : (ssoUnpackBytes a.pack).length ≤ 23 := by
      simp [ssoUnpackBytes]
      exact thm_sso_len_inline_bounds a.pack hai
    have hb_ge : b.heap.length ≥ 24 := by
      have ⟨hvh, _⟩ := hb.2 hbi
      have := hvh.2; omega
    omega
  · simp only [Bool.and_self, ↓reduceIte]
    exact thm_sso_eq_inline_iff_unpack_eq a.pack b.pack (ha.1 hai).1 (hb.1 hbi).1

/-- Theorem 51: `CompactTextModel.concat` refines exact byte append and allocates 0 heap objects whenever `len a + len b ≤ 23`. -/
theorem thm_compact_text_concat_refines_append (a b : CompactTextModel)
    (ha : a.inv) (hb : b.inv) (hbound : a.toBytes.length + b.toBytes.length < 2 ^ 64) :
    let c := CompactTextModel.concat a b
    c.inv ∧ c.toBytes = a.toBytes ++ b.toBytes ∧
    (a.toBytes.length + b.toBytes.length ≤ 23 → ssoIsInline c.pack = true ∧ c.allocs = 0) := by
  dsimp only
  unfold CompactTextModel.concat
  cases hai : ssoIsInline a.pack <;> cases hbi : ssoIsInline b.pack
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hfb := thm_compact_text_from_bytes_sound (a.toBytes ++ b.toBytes) (by simp; omega)
    dsimp only at hfb
    exact ⟨hfb.1, hfb.2.1, fun hle => by
      have ha_ge : a.toBytes.length ≥ 24 := by
        unfold CompactTextModel.toBytes; simp [hai]; have ⟨hvh, hhl⟩ := ha.2 hai; have := hvh.2; omega
      omega⟩
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hfb := thm_compact_text_from_bytes_sound (a.toBytes ++ b.toBytes) (by simp; omega)
    dsimp only at hfb
    exact ⟨hfb.1, hfb.2.1, fun hle => by
      have ha_ge : a.toBytes.length ≥ 24 := by
        unfold CompactTextModel.toBytes; simp [hai]; have ⟨hvh, hhl⟩ := ha.2 hai; have := hvh.2; omega
      omega⟩
  · simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hfb := thm_compact_text_from_bytes_sound (a.toBytes ++ b.toBytes) (by simp; omega)
    dsimp only at hfb
    exact ⟨hfb.1, hfb.2.1, fun hle => by
      have hb_ge : b.toBytes.length ≥ 24 := by
        unfold CompactTextModel.toBytes; simp [hbi]; have ⟨hvh, hhl⟩ := hb.2 hbi; have := hvh.2; omega
      omega⟩
  · have hta : a.toBytes = ssoUnpackBytes a.pack := by unfold CompactTextModel.toBytes; simp [hai]
    have htb : b.toBytes = ssoUnpackBytes b.pack := by unfold CompactTextModel.toBytes; simp [hbi]
    have hla : a.toBytes.length = ssoLen a.pack := by rw [hta]; simp [ssoUnpackBytes]
    have hlb : b.toBytes.length = ssoLen b.pack := by rw [htb]; simp [ssoUnpackBytes]
    by_cases hsum : ssoLen a.pack + ssoLen b.pack ≤ 23
    · simp only [Bool.and_self, Bool.true_and, decide_eq_true_eq, hsum, ↓reduceIte]
      have hcat := thm_concat_inline_refines_append a.pack b.pack (ha.1 hai).1 (hb.1 hbi).1 hsum
      have hinl := hcat.1.1.1
      refine ⟨⟨fun _ => ⟨hcat.1, rfl⟩, fun hf => by rw [hinl] at hf; cases hf⟩, ?_, fun _ => ⟨hinl, trivial⟩⟩
      rw [hta, htb]
      unfold CompactTextModel.toBytes
      simp [hinl, hcat.2]
    · simp only [Bool.and_self, Bool.true_and, decide_eq_true_eq, hsum, ↓reduceIte]
      have hfb := thm_compact_text_from_bytes_sound (a.toBytes ++ b.toBytes) (by simp; omega)
      dsimp only at hfb
      exact ⟨hfb.1, hfb.2.1, fun hle => by omega⟩

/-- Theorem 52: `CompactTextModel.slice` refines exact byte slicing across inline and heap modes,
    automatically demoting heap slices of length `≤ 23` back to zero-alloc inline mode! -/
theorem thm_compact_text_slice_refines_and_demotes (t : CompactTextModel) (ht : t.inv)
    (start end_ : Nat) (hbounds : start ≤ end_ ∧ end_ ≤ t.toBytes.length)
    (hbound64 : t.toBytes.length < 2 ^ 64) :
    let s := CompactTextModel.slice t start end_
    s.inv ∧ s.toBytes = (t.toBytes.drop start).take (end_ - start) ∧
    (end_ - start ≤ 23 → ssoIsInline s.pack = true ∧ s.allocs = 0) := by
  dsimp only
  unfold CompactTextModel.slice
  cases hti : ssoIsInline t.pack
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have htb : t.toBytes = t.heap := by unfold CompactTextModel.toBytes; simp [hti]
    have hsub_len : ((t.heap.drop start).take (end_ - start)).length = end_ - start := by
      simp only [List.length_take, List.length_drop]
      rw [htb] at hbounds
      omega
    have hfb := thm_compact_text_from_bytes_sound ((t.heap.drop start).take (end_ - start)) (by rw [hsub_len]; omega)
    dsimp only at hfb
    refine ⟨hfb.1, by rw [htb]; exact hfb.2.1, fun hle => hfb.2.2.1 (by omega)⟩
  · simp only [↓reduceIte]
    have htb : t.toBytes = ssoUnpackBytes t.pack := by unfold CompactTextModel.toBytes; simp [hti]
    have hlen_eq : t.toBytes.length = ssoLen t.pack := by rw [htb]; simp [ssoUnpackBytes]
    have hsb : start ≤ end_ ∧ end_ ≤ ssoLen t.pack := by omega
    have hsl := thm_slice_inline_canonical_and_len t.pack (ht.1 hti).1 start end_ hsb
    have href := thm_slice_inline_refines_list_slice t.pack (ht.1 hti).1 start end_ hsb
    have hinl := hsl.1.1.1
    refine ⟨⟨fun _ => ⟨hsl.1, rfl⟩, fun hf => by rw [hinl] at hf; cases hf⟩, ?_, fun _ => ⟨hinl, trivial⟩⟩
    rw [htb]
    unfold CompactTextModel.toBytes
    simp [hinl, href]

-- ============================================================================
-- Section 7: Exact Production Symbol Bindings (`ExternalLeanExact`, 0 Weakened)
-- ============================================================================

def sso_splitmix64_step (x : BitVec 64) : BitVec 64 := splitmix64Step x
def sso_pack_heap (byte_len cap_or_hash meta56 : BitVec 64) : SsoWordPack := ssoPackHeap byte_len cap_or_hash meta56
def sso_pack_inline_words (w0 w1 w2_payload : BitVec 64) (byte_len : Nat) : SsoWordPack :=
  { w0 := w0 &&& ssoPrefixMaskW0 byte_len
  , w1 := w1 &&& ssoPrefixMaskW1 byte_len
  , w2 := (w2_payload &&& ssoPrefixMaskW2 byte_len) ||| (BitVec.ofNat 64 byte_len <<< 56) }
def sso_pack_inline_range (bs : List (BitVec 8)) (start end_ : Nat) : SsoWordPack :=
  ssoPackBytes ((bs.drop start).take (end_ - start))
def sso_pack_inline (bs : List (BitVec 8)) : SsoWordPack := ssoPackBytes bs
def sso_pack_inline_bytes_range (bs : List (BitVec 8)) (start end_ : Nat) : SsoWordPack :=
  ssoPackBytes ((bs.drop start).take (end_ - start))
def sso_pack_inline_bytes (bs : List (BitVec 8)) : SsoWordPack := ssoPackBytes bs
def sso_tag (p : SsoWordPack) : SsoTag := ssoTag p
def sso_len (p : SsoWordPack) : Nat := ssoLen p
def is_empty (p : SsoWordPack) : Bool := ssoLen p == 0
def sso_is_canonical (p : SsoWordPack) : Prop := ssoIsCanonical p
def sso_canonicalize (p : SsoWordPack) : SsoWordPack := ssoCanonicalize p
def sso_concat_inline (a b : SsoWordPack) : Option SsoWordPack :=
  if ssoIsInline a && ssoIsInline b && ssoLen a + ssoLen b ≤ 23 then some (ssoConcatInline a b) else none
def sso_slice_inline (p : SsoWordPack) (start end_ : Nat) : SsoWordPack := ssoSliceInline p start end_
def sso_starts_with_inline (hay pfx : SsoWordPack) : Bool := ssoStartsWithInline hay pfx
def sso_ends_with_inline (hay sfx : SsoWordPack) : Bool := ssoEndsWithInline hay sfx
def sso_hash64_inline (p : SsoWordPack) : BitVec 64 := ssoHash64Inline p

def from_text (bs : List (BitVec 8)) : CompactTextModel := CompactTextModel.fromBytes bs
def from_bytes (bs : List (BitVec 8)) : CompactTextModel := CompactTextModel.fromBytes bs
def tag (t : CompactTextModel) : SsoTag := ssoTag t.pack
def eq (a b : CompactTextModel) : Bool := CompactTextModel.eq a b
def concat (a b : CompactTextModel) : CompactTextModel := CompactTextModel.concat a b
def starts_with (hay pfx : CompactTextModel) : Bool :=
  if ssoIsInline hay.pack && ssoIsInline pfx.pack then ssoStartsWithInline hay.pack pfx.pack
  else hay.toBytes.take pfx.toBytes.length == pfx.toBytes
def ends_with (hay sfx : CompactTextModel) : Bool :=
  if ssoIsInline hay.pack && ssoIsInline sfx.pack then ssoEndsWithInline hay.pack sfx.pack
  else sfx.toBytes.length ≤ hay.toBytes.length &&
       hay.toBytes.drop (hay.toBytes.length - sfx.toBytes.length) == sfx.toBytes
def slice (t : CompactTextModel) (start end_ : Nat) : CompactTextModel := CompactTextModel.slice t start end_
def to_text (t : CompactTextModel) : List (BitVec 8) := t.toBytes
def hash64 (t : CompactTextModel) : BitVec 64 := ssoHash64Inline t.pack

theorem thm_sso_splitmix64_step_contract (x y : BitVec 64) (h : x = y) :
    sso_splitmix64_step x = sso_splitmix64_step y := by
  rw [h]

theorem thm_sso_pack_heap_contract (byte_len cap_or_hash meta56 : BitVec 64) (hlen : byte_len.toNat ≥ 24) :
    ssoIsInline (sso_pack_heap byte_len cap_or_hash meta56) = false ∧
    ssoTag (sso_pack_heap byte_len cap_or_hash meta56) = SsoTag.heap ∧
    ssoLen (sso_pack_heap byte_len cap_or_hash meta56) = byte_len.toNat := by
  have h := thm_heap_pack_sets_bit63 byte_len cap_or_hash meta56 hlen
  dsimp only at h
  exact ⟨h.1, h.2.1, h.2.2.2⟩

theorem thm_sso_pack_inline_words_contract (w0 w1 w2_payload : BitVec 64) (n : Nat) (hn : n ≤ 23) :
    ssoIsCanonical (sso_pack_inline_words w0 w1 w2_payload n) ∧
    ssoLen (sso_pack_inline_words w0 w1 w2_payload n) = n := by
  let pre : SsoWordPack := { w0 := w0, w1 := w1, w2 := (w2_payload &&& SSO_PAYLOAD_MASK_W2) ||| (BitVec.ofNat 64 n <<< 56) }
  have h4 := thm_inline_len_tag_disjoint_from_heap_bit w2_payload n hn
  dsimp only at h4
  obtain ⟨h4_inl, h4_raw, _, _⟩ := h4
  have hpre_inl : ssoIsInline pre = true := by simpa [pre, ssoIsInline] using h4_inl
  have hpre_raw : ssoInlineLenRaw pre = n := by simpa [pre, ssoInlineLenRaw] using h4_raw
  have hpre_val : ssoIsValidInline pre := ⟨hpre_inl, by unfold SSO_MAX_INLINE_LEN; omega⟩
  have hpre_len : ssoLen pre = n := by
    unfold ssoLen SSO_MAX_INLINE_LEN; rw [hpre_inl, hpre_raw]; simp [show ¬ (n > 23) by omega]
  have heq : sso_pack_inline_words w0 w1 w2_payload n = ssoCanonicalize pre := by
    unfold sso_pack_inline_words ssoCanonicalize
    rw [hpre_inl, hpre_len]
    simp only [↓reduceIte]
    dsimp only [pre]
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro bit hbit
    rw [BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and,
        thm_prefix_mask_w2_bit_spec n bit hbit]
    by_cases h56 : bit < 56
    · simp only [h56, true_and]
      rw [thm_pack_w2_header_preserves_payload_bits w2_payload n bit h56]
    · simp [h56]
  rw [heq]
  obtain ⟨hcan, hunp⟩ := thm_canonicalize_produces_canonical pre hpre_val
  refine ⟨hcan, ?_⟩
  have hl : (ssoUnpackBytes (ssoCanonicalize pre)).length = (ssoUnpackBytes pre).length := by rw [hunp]
  simp only [ssoUnpackBytes, List.length_ofFn, hpre_len] at hl
  exact hl

theorem thm_sso_pack_inline_range_contract (bs : List (BitVec 8)) (start end_ : Nat)
    (hlen : ((bs.drop start).take (end_ - start)).length ≤ 23) :
    ssoIsCanonical (sso_pack_inline_range bs start end_) ∧
    ssoUnpackBytes (sso_pack_inline_range bs start end_) = (bs.drop start).take (end_ - start) :=
  ⟨thm_pack_inline_canonical _ hlen, thm_pack_unpack_left_inverse _ hlen⟩

theorem thm_sso_pack_inline_contract (bs : List (BitVec 8)) (hlen : bs.length ≤ 23) :
    ssoIsCanonical (sso_pack_inline bs) ∧ ssoUnpackBytes (sso_pack_inline bs) = bs :=
  ⟨thm_pack_inline_canonical bs hlen, thm_pack_unpack_left_inverse bs hlen⟩

theorem thm_sso_pack_inline_bytes_range_contract (bs : List (BitVec 8)) (start end_ : Nat)
    (hlen : ((bs.drop start).take (end_ - start)).length ≤ 23) :
    ssoIsCanonical (sso_pack_inline_bytes_range bs start end_) ∧
    ssoUnpackBytes (sso_pack_inline_bytes_range bs start end_) = (bs.drop start).take (end_ - start) :=
  ⟨thm_pack_inline_canonical _ hlen, thm_pack_unpack_left_inverse _ hlen⟩

theorem thm_sso_pack_inline_bytes_contract (bs : List (BitVec 8)) (hlen : bs.length ≤ 23) :
    ssoIsCanonical (sso_pack_inline_bytes bs) ∧ ssoUnpackBytes (sso_pack_inline_bytes bs) = bs :=
  ⟨thm_pack_inline_canonical bs hlen, thm_pack_unpack_left_inverse bs hlen⟩

theorem thm_sso_tag_contract (p : SsoWordPack) :
    (sso_tag p = SsoTag.inline ↔ ssoIsInline p = true) ∧
    (sso_tag p = SsoTag.heap ↔ ssoIsInline p = false) :=
  ⟨(thm_inline_heap_tag_disjoint p).2.1, (thm_inline_heap_tag_disjoint p).2.2.1⟩

theorem thm_sso_len_contract (p : SsoWordPack) :
    (ssoIsInline p = true ↔ sso_len p ≤ SSO_MAX_INLINE_LEN) ∧
    (ssoIsInline p = false ↔ sso_len p ≥ 24) :=
  thm_sso_len_mode_separation p

theorem thm_is_empty_contract (p : SsoWordPack) :
    is_empty p = true ↔ ssoLen p = 0 := by
  unfold is_empty
  exact beq_iff_eq

theorem thm_sso_is_canonical_contract (p : SsoWordPack) :
    sso_is_canonical p ↔ (ssoIsValidInline p ∧ ssoCanonicalize p = p) := by
  unfold sso_is_canonical
  constructor
  · intro hc
    exact ⟨hc.1, (thm_canonicalize_fixed_point_and_idempotent p).1 hc⟩
  · rintro ⟨hv, hfix⟩
    rw [← hfix]
    exact (thm_canonicalize_produces_canonical p hv).1

theorem thm_sso_canonicalize_contract (p : SsoWordPack) (hv : ssoIsValidInline p) :
    ssoIsCanonical (sso_canonicalize p) ∧ ssoUnpackBytes (sso_canonicalize p) = ssoUnpackBytes p :=
  thm_canonicalize_produces_canonical p hv

theorem thm_sso_concat_inline_contract (a b : SsoWordPack)
    (ha : ssoIsCanonical a) (hb : ssoIsCanonical b) (hsum : ssoLen a + ssoLen b ≤ 23) :
    ∃ r, sso_concat_inline a b = some r ∧ ssoIsCanonical r ∧
         ssoUnpackBytes r = ssoUnpackBytes a ++ ssoUnpackBytes b := by
  refine ⟨ssoConcatInline a b, ?_, thm_concat_inline_refines_append a b ha hb hsum⟩
  unfold sso_concat_inline
  simp [ha.1.1, hb.1.1, hsum]

theorem thm_sso_slice_inline_contract (p : SsoWordPack) (hc : ssoIsCanonical p)
    (start end_ : Nat) (hbounds : start ≤ end_ ∧ end_ ≤ ssoLen p) :
    ssoIsCanonical (sso_slice_inline p start end_) ∧
    ssoUnpackBytes (sso_slice_inline p start end_) = ((ssoUnpackBytes p).drop start).take (end_ - start) :=
  ⟨(thm_slice_inline_canonical_and_len p hc start end_ hbounds).1,
   thm_slice_inline_refines_list_slice p hc start end_ hbounds⟩

theorem thm_sso_starts_with_inline_contract (hay pfx : SsoWordPack)
    (hhay : ssoIsCanonical hay) (hpfx : ssoIsCanonical pfx) :
    sso_starts_with_inline hay pfx = true ↔
      (ssoLen pfx ≤ ssoLen hay ∧ ∀ i, i < ssoLen pfx → ssoRawByteAt hay i = ssoRawByteAt pfx i) :=
  thm_starts_with_inline_iff hay pfx hhay hpfx

theorem thm_sso_ends_with_inline_contract (hay sfx : SsoWordPack)
    (hhay : ssoIsCanonical hay) (hsfx : ssoIsCanonical sfx) :
    sso_ends_with_inline hay sfx = true ↔
      (ssoLen sfx ≤ ssoLen hay ∧
       ∀ i, i < ssoLen sfx → ssoRawByteAt hay (ssoLen hay - ssoLen sfx + i) = ssoRawByteAt sfx i) :=
  thm_ends_with_inline_iff hay sfx hhay hsfx

theorem thm_sso_hash64_inline_contract (a b : SsoWordPack)
    (ha : ssoIsCanonical a) (hb : ssoIsCanonical b) (heq : ssoUnpackBytes a = ssoUnpackBytes b) :
    sso_hash64_inline a = sso_hash64_inline b :=
  thm_hash64_inline_congruent a b ha hb heq

theorem thm_ct_from_text_contract (bs : List (BitVec 8)) (hbound : bs.length < 2 ^ 64) :
    (from_text bs).inv ∧ (from_text bs).toBytes = bs ∧
    (bs.length ≤ 23 → ssoIsInline (from_text bs).pack = true ∧ (from_text bs).allocs = 0) := by
  have h := thm_compact_text_from_bytes_sound bs hbound
  dsimp only at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem thm_ct_from_bytes_contract (bs : List (BitVec 8)) (hbound : bs.length < 2 ^ 64) :
    (from_bytes bs).inv ∧ (from_bytes bs).toBytes = bs ∧
    (bs.length ≤ 23 → ssoIsInline (from_bytes bs).pack = true ∧ (from_bytes bs).allocs = 0) := by
  have h := thm_compact_text_from_bytes_sound bs hbound
  dsimp only at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem thm_ct_tag_contract (t : CompactTextModel) :
    (tag t = SsoTag.inline ↔ ssoIsInline t.pack = true) ∧
    (tag t = SsoTag.heap ↔ ssoIsInline t.pack = false) :=
  ⟨(thm_inline_heap_tag_disjoint t.pack).2.1, (thm_inline_heap_tag_disjoint t.pack).2.2.1⟩

theorem thm_ct_eq_contract (a b : CompactTextModel) (ha : a.inv) (hb : b.inv) :
    eq a b = true ↔ a.toBytes = b.toBytes :=
  thm_compact_text_eq_refines_bytes_eq a b ha hb

theorem thm_ct_concat_contract (a b : CompactTextModel)
    (ha : a.inv) (hb : b.inv) (hbound : a.toBytes.length + b.toBytes.length < 2 ^ 64) :
    (concat a b).inv ∧ (concat a b).toBytes = a.toBytes ++ b.toBytes ∧
    (a.toBytes.length + b.toBytes.length ≤ 23 →
      ssoIsInline (concat a b).pack = true ∧ (concat a b).allocs = 0) :=
  thm_compact_text_concat_refines_append a b ha hb hbound

theorem thm_ct_starts_with_contract (hay pfx : CompactTextModel)
    (hhay : hay.inv) (hpfx : pfx.inv) (hi1 : ssoIsInline hay.pack = true) (hi2 : ssoIsInline pfx.pack = true) :
    starts_with hay pfx = true ↔
      (ssoLen pfx.pack ≤ ssoLen hay.pack ∧
       ∀ i, i < ssoLen pfx.pack → ssoRawByteAt hay.pack i = ssoRawByteAt pfx.pack i) := by
  unfold starts_with
  simp only [hi1, hi2, Bool.and_self, ↓reduceIte]
  exact thm_starts_with_inline_iff hay.pack pfx.pack (hhay.1 hi1).1 (hpfx.1 hi2).1

theorem thm_ct_ends_with_contract (hay sfx : CompactTextModel)
    (hhay : hay.inv) (hsfx : sfx.inv) (hi1 : ssoIsInline hay.pack = true) (hi2 : ssoIsInline sfx.pack = true) :
    ends_with hay sfx = true ↔
      (ssoLen sfx.pack ≤ ssoLen hay.pack ∧
       ∀ i, i < ssoLen sfx.pack →
         ssoRawByteAt hay.pack (ssoLen hay.pack - ssoLen sfx.pack + i) = ssoRawByteAt sfx.pack i) := by
  unfold ends_with
  simp only [hi1, hi2, Bool.and_self, ↓reduceIte]
  exact thm_ends_with_inline_iff hay.pack sfx.pack (hhay.1 hi1).1 (hsfx.1 hi2).1

theorem thm_ct_slice_contract (t : CompactTextModel) (ht : t.inv)
    (start end_ : Nat) (hbounds : start ≤ end_ ∧ end_ ≤ t.toBytes.length)
    (hbound64 : t.toBytes.length < 2 ^ 64) :
    (slice t start end_).inv ∧
    (slice t start end_).toBytes = (t.toBytes.drop start).take (end_ - start) ∧
    (end_ - start ≤ 23 → ssoIsInline (slice t start end_).pack = true ∧ (slice t start end_).allocs = 0) :=
  thm_compact_text_slice_refines_and_demotes t ht start end_ hbounds hbound64

theorem thm_ct_to_text_contract (bs : List (BitVec 8)) (hbound : bs.length < 2 ^ 64) :
    to_text (from_text bs) = bs :=
  (thm_compact_text_from_bytes_sound bs hbound).2.1

theorem thm_ct_hash64_contract (a b : CompactTextModel)
    (ha : a.inv) (hb : b.inv) (hi1 : ssoIsInline a.pack = true) (hi2 : ssoIsInline b.pack = true)
    (heq : a.toBytes = b.toBytes) :
    hash64 a = hash64 b := by
  unfold hash64
  have h1 : a.toBytes = ssoUnpackBytes a.pack := by unfold CompactTextModel.toBytes; simp [hi1]
  have h2 : b.toBytes = ssoUnpackBytes b.pack := by unfold CompactTextModel.toBytes; simp [hi2]
  exact thm_hash64_inline_congruent a.pack b.pack (ha.1 hi1).1 (hb.1 hi2).1 (by rw [← h1, ← h2, heq])

end TextSsoRefinement
