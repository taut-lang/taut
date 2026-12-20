/-
  Taut Pure-Taut Zero-C11 Runtime Metatheory (`packages/taut-rt/proofs/ZeroCSubwordAtomic.lean`)
  ==============================================================================================
  Standalone Lean 4 proof artifact (complete kernel-checked proofs, standard Lean axioms only, 0 external deps)
  machine-checking the core soundness invariants of `packages/taut-rt/zero_c/`:

    1. Sub-word atomic alignment & no-64-bit-word-boundary-crossing (`subword_atomic_and_mmio.taut`)
    2. 64-bit CAS bitmask preservation, adjacent-bit non-interference & read-after-write (`BitVec 64`)
    3. Exact two's-complement sign extension for signed 8/16/32-bit loads (`BitVec 8/16/32 -> 64`)
    4. Perceus 40-byte `TautObj` header layout, 64B-aligned flat SIMD payload & L1 slab page bounds
    5. Coverage chunked site indexing, OS-TLS trace/JIT-slot bounds & Linux x86_64/aarch64 syscall bijection
-/

namespace ZeroCSubwordAtomic

-- =========================================================================
-- 1. Sub-Word Atomic Alignment & No-Word-Boundary-Crossing
-- =========================================================================

theorem thm_subword_no_boundary_cross (addr width : Nat)
    (hw : width = 1 ∨ width = 2 ∨ width = 4)
    (halign : addr % width = 0) :
    (addr % 8) + width ≤ 8 := by
  rcases hw with rfl | rfl | rfl <;> omega

theorem thm_subword_aligned_base_decomp (addr : Nat) :
    (addr - addr % 8) % 8 = 0 ∧ (addr - addr % 8) + (addr % 8) = addr := by
  omega

theorem thm_subword_bit_range_within_64 (off width : Nat)
    (hw : width = 1 ∨ width = 2 ∨ width = 4)
    (hoff : off < 8)
    (halign : off % width = 0) :
    off * 8 + width * 8 ≤ 64 := by
  rcases hw with rfl | rfl | rfl <;> omega

/-- Enclosing 64-bit word container safety (`AtomicWord64`): for any 8-byte-aligned container
    `base` (`base % 8 = 0`) and valid lane `off + width ≤ 8` with `off % width = 0`, the
    enclosing 8-byte aligned word accessed by `subword_{load,store,cas}_raw` is IDENTICAL to
    `[base, base + 8)` — zero out-of-bounds read/write past the 8-byte container.
    (Note: standalone unpadded 1/2/4-byte C allocations require native sub-word KIR `OpAtomic*`
    lowering in Wave T3 rather than 64-bit word CAS emulation.) -/
theorem thm_subword_within_enclosing_word64 (base off width : Nat)
    (hbase : base % 8 = 0)
    (hw : width = 1 ∨ width = 2 ∨ width = 4)
    (hoff_bound : off + width ≤ 8)
    (hoff_align : off % width = 0) :
    ((base + off) / 8) * 8 = base ∧
    (base + off) % width = 0 ∧
    ((base + off) % 8) + width ≤ 8 := by
  rcases hw with rfl | rfl | rfl <;> omega

-- =========================================================================
-- 2. 64-Bit Word CAS Bitmask Preservation & Read-After-Write (`BitVec 64`)
-- =========================================================================

def laneMask (width : Nat) : BitVec 64 :=
  if width = 1 then 0xFF#64
  else if width = 2 then 0xFFFF#64
  else 0xFFFFFFFF#64

def shiftedMask (off width : Nat) : BitVec 64 :=
  (laneMask width) <<< (off * 8)

def subwordExtract (word : BitVec 64) (off width : Nat) : BitVec 64 :=
  (word >>> (off * 8)) &&& laneMask width

def subwordInsert (word : BitVec 64) (off width : Nat) (val : BitVec 64) : BitVec 64 :=
  (word &&& ~~~(shiftedMask off width)) ||| ((val &&& laneMask width) <<< (off * 8))

private theorem laneMask_getLsbD (width k : Nat)
    (hw : width = 1 ∨ width = 2 ∨ width = 4) (hk : k < 64) :
    (laneMask width).getLsbD k = decide (k < width * 8) := by
  rcases hw with rfl | rfl | rfl <;> (
    unfold laneMask
    have hcases : k < 64 := hk
    revert k
    decide
  )

private theorem shiftedMask_getLsbD (off width k : Nat)
    (hw : width = 1 ∨ width = 2 ∨ width = 4)
    (hoff : off < 8) (_halign : off % width = 0) (hk : k < 64) :
    (shiftedMask off width).getLsbD k = decide (off * 8 ≤ k ∧ k < off * 8 + width * 8) := by
  unfold shiftedMask
  rw [BitVec.getLsbD_shiftLeft]
  have hlt : k < 64 := hk
  by_cases hge : off * 8 ≤ k
  · have hsub : k - off * 8 < 64 := by omega
    rw [laneMask_getLsbD width (k - off * 8) hw hsub]
    simp only [hlt, decide_true, Bool.true_and]
    by_cases hlo : k < off * 8 + width * 8
    · have : k - off * 8 < width * 8 := by omega
      simp [hge, hlo, this]
    · have : ¬(k - off * 8 < width * 8) := by omega
      simp [hge, hlo, this]
  · simp [hge]

theorem thm_subword_mask_preserve_outside (word val : BitVec 64) (off width : Nat)
    (hw : width = 1 ∨ width = 2 ∨ width = 4)
    (hoff : off < 8) (halign : off % width = 0) :
    subwordInsert word off width val &&& ~~~(shiftedMask off width) =
      word &&& ~~~(shiftedMask off width) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  unfold subwordInsert
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hk, decide_true, Bool.true_and]
  rw [shiftedMask_getLsbD off width k hw hoff halign hk]
  by_cases hin : off * 8 ≤ k ∧ k < off * 8 + width * 8
  · simp [hin]
  · simp only [hin, decide_false, Bool.not_false, Bool.and_true]
    rw [BitVec.getLsbD_shiftLeft]
    by_cases hge : off * 8 ≤ k
    · have hsub_lt : k - off * 8 < 64 := by omega
      have hge_w : ¬(k - off * 8 < width * 8) := by omega
      simp [BitVec.getLsbD_and, laneMask_getLsbD width (k - off * 8) hw hsub_lt, hk, hge_w]
    · simp [hge]

theorem thm_subword_adjacent_bit_preserved (word val : BitVec 64) (off width k : Nat)
    (hw : width = 1 ∨ width = 2 ∨ width = 4)
    (hoff : off < 8) (halign : off % width = 0)
    (hk : k < 64)
    (hout : k < off * 8 ∨ off * 8 + width * 8 ≤ k) :
    (subwordInsert word off width val).getLsbD k = word.getLsbD k := by
  unfold subwordInsert
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hk, decide_true, Bool.true_and]
  rw [shiftedMask_getLsbD off width k hw hoff halign hk]
  have hnin : ¬(off * 8 ≤ k ∧ k < off * 8 + width * 8) := by omega
  simp only [hnin, decide_false, Bool.not_false, Bool.and_true]
  rw [BitVec.getLsbD_shiftLeft]
  rcases hout with hlt | hge
  · have : ¬(off * 8 ≤ k) := by omega
    simp [this]
  · have hsub_lt : k - off * 8 < 64 := by omega
    have hge_w : ¬(k - off * 8 < width * 8) := by omega
    simp [BitVec.getLsbD_and, laneMask_getLsbD width (k - off * 8) hw hsub_lt, hk, hge_w]

theorem thm_subword_read_after_write (word val : BitVec 64) (off width : Nat)
    (hw : width = 1 ∨ width = 2 ∨ width = 4)
    (hoff : off < 8) (halign : off % width = 0) :
    subwordExtract (subwordInsert word off width val) off width = val &&& laneMask width := by
  have hbound : off * 8 + width * 8 ≤ 64 := thm_subword_bit_range_within_64 off width hw hoff halign
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  unfold subwordExtract subwordInsert
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, laneMask_getLsbD width k hw hk]
  by_cases hkw : k < width * 8
  · have hsum : off * 8 + k < 64 := by omega
    simp only [hkw, decide_true, Bool.and_true]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hsum, decide_true, Bool.true_and]
    rw [shiftedMask_getLsbD off width (off * 8 + k) hw hoff halign hsum]
    have hin : off * 8 ≤ off * 8 + k ∧ off * 8 + k < off * 8 + width * 8 := by omega
    simp only [hin]
    rw [BitVec.getLsbD_shiftLeft]
    have hge : off * 8 ≤ off * 8 + k := by omega
    have hsub : off * 8 + k - off * 8 = k := by omega
    simp [hsum, hge, hsub, BitVec.getLsbD_and, laneMask_getLsbD width k hw hk, hkw]
  · simp [hkw]

theorem thm_subword_cas_idempotent (word : BitVec 64) (off width : Nat)
    (hw : width = 1 ∨ width = 2 ∨ width = 4)
    (hoff : off < 8) (halign : off % width = 0) :
    subwordInsert word off width (subwordExtract word off width) = word := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  by_cases hin : off * 8 ≤ k ∧ k < off * 8 + width * 8
  · unfold subwordInsert subwordExtract
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hk, decide_true, Bool.true_and]
    rw [shiftedMask_getLsbD off width k hw hoff halign hk]
    simp only [hin]
    rw [BitVec.getLsbD_shiftLeft]
    have hge : off * 8 ≤ k := hin.1
    have hsub_lt : k - off * 8 < 64 := by omega
    have hsub_w : k - off * 8 < width * 8 := by omega
    have hadd : off * 8 + (k - off * 8) = k := by omega
    simp [hk, hge, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      laneMask_getLsbD width (k - off * 8) hw hsub_lt, hsub_w, hadd]
  · exact thm_subword_adjacent_bit_preserved word (subwordExtract word off width) off width k hw hoff halign hk (by omega)

theorem thm_subword_adjacent_byte_disjoint (word val : BitVec 64) (b1 b2 : Nat)
    (hb1 : b1 < 8) (hb2 : b2 < 8) (hne : b1 ≠ b2) :
    subwordExtract (subwordInsert word b1 1 val) b2 1 = subwordExtract word b2 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  unfold subwordExtract
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, laneMask_getLsbD 1 k (Or.inl rfl) hk]
  by_cases hk8 : k < 8
  · have hsum : b2 * 8 + k < 64 := by omega
    have hout : b2 * 8 + k < b1 * 8 ∨ b1 * 8 + 1 * 8 ≤ b2 * 8 + k := by omega
    rw [thm_subword_adjacent_bit_preserved word val b1 1 (b2 * 8 + k) (Or.inl rfl) hb1 (by omega) hsum hout]
  · simp [hk8]

-- =========================================================================
-- 3. Exact Two's-Complement Sign Extension (`Int8`, `Int16`, `Int32` -> 64)
-- =========================================================================

def sextInt (raw half span : Int) : Int :=
  if raw < half then raw else raw - span

theorem thm_sext_range_and_mod (raw half span : Int)
    (hspan : span = 2 * half) (hh : half > 0)
    (hraw : 0 ≤ raw ∧ raw < span) :
    -half ≤ sextInt raw half span ∧ sextInt raw half span < half
      ∧ (sextInt raw half span - raw) % span = 0 := by
  unfold sextInt
  split
  · refine ⟨by omega, by omega, ?_⟩
    simp
  · refine ⟨by omega, by omega, ?_⟩
    have : raw - span - raw = -span := by omega
    rw [this]
    simp

theorem thm_sext8_int_bounds (raw : Int) (h : 0 ≤ raw ∧ raw < 256) :
    -128 ≤ sextInt raw 128 256 ∧ sextInt raw 128 256 ≤ 127 := by
  have := thm_sext_range_and_mod raw 128 256 rfl (by omega) h
  omega

theorem thm_sext16_int_bounds (raw : Int) (h : 0 ≤ raw ∧ raw < 65536) :
    -32768 ≤ sextInt raw 32768 65536 ∧ sextInt raw 32768 65536 ≤ 32767 := by
  have := thm_sext_range_and_mod raw 32768 65536 rfl (by omega) h
  omega

theorem thm_sext32_int_bounds (raw : Int) (h : 0 ≤ raw ∧ raw < 4294967296) :
    -2147483648 ≤ sextInt raw 2147483648 4294967296 ∧ sextInt raw 2147483648 4294967296 ≤ 2147483647 := by
  have := thm_sext_range_and_mod raw 2147483648 4294967296 rfl (by omega) h
  omega

/-- Exact `BitVec` sign-extension equivalence: for any `w`-bit unsigned lane `x : BitVec w`
    (`w ∈ {8, 16, 32}`), `sextInt x.toNat (2^(w-1)) (2^w)` equals `(x.signExtend 64).toInt`. -/
theorem thm_sext_bitvec_exact {w : Nat} (hw : 1 ≤ w ∧ w ≤ 32) (x : BitVec w) :
    sextInt (x.toNat : Int) ((2 ^ (w - 1) : Nat) : Int) ((2 ^ w : Nat) : Int) = (x.signExtend 64).toInt := by
  have hle64 : w ≤ 64 := by omega
  have hsext : (x.signExtend 64).toInt = x.toInt := by
    rw [BitVec.toInt_signExtend_of_le hle64]
  rw [hsext, BitVec.toInt_eq_toNat_cond]
  unfold sextInt
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    cases w with
    | zero => omega
    | succ k => simp [Nat.pow_succ, Nat.mul_comm]
  split <;> split <;> omega

theorem thm_sext8_bitvec_exact (x : BitVec 8) :
    sextInt (x.toNat : Int) 128 256 = (x.signExtend 64).toInt :=
  thm_sext_bitvec_exact ⟨by omega, by omega⟩ x

theorem thm_sext16_bitvec_exact (x : BitVec 16) :
    sextInt (x.toNat : Int) 32768 65536 = (x.signExtend 64).toInt :=
  thm_sext_bitvec_exact ⟨by omega, by omega⟩ x

theorem thm_sext32_bitvec_exact (x : BitVec 32) :
    sextInt (x.toNat : Int) 2147483648 4294967296 = (x.signExtend 64).toInt :=
  thm_sext_bitvec_exact ⟨by omega, by omega⟩ x

-- =========================================================================
-- 4. Perceus `TautObj` 40-Byte Header, 64B SIMD Alignment & L1 Slab Bounds
-- =========================================================================

def flatPadWords (tag : Nat) : Nat :=
  if tag = 17 ∨ tag = 18 ∨ tag = 21 then 3 else 0

def tautObjBytes (tag cap : Nat) : Nat :=
  40 + (cap + flatPadWords tag) * 8

theorem thm_taut_obj_hdr_40_mod8 (tag cap : Nat) :
    40 ≤ tautObjBytes tag cap ∧ tautObjBytes tag cap % 8 = 0 := by
  unfold tautObjBytes
  omega

theorem thm_taut_obj_flat_simd_64b_aligned (base tag : Nat)
    (htag : tag = 17 ∨ tag = 18)
    (hbase : base % 64 = 0) :
    (base + 40 + flatPadWords tag * 8) % 64 = 0 := by
  rcases htag with rfl | rfl <;> (unfold flatPadWords; simp; omega)

theorem thm_taut_obj_no_overflow_i64 (tag cap : Nat) (hcap : cap ≤ 134217728) :
    tautObjBytes tag cap ≤ 1073741888 ∧ tautObjBytes tag cap < 2 ^ 63 := by
  unfold tautObjBytes flatPadWords
  split <;> omega

def slabClassSize (cls : Nat) : Nat :=
  match cls with
  | 0 => 16 | 1 => 24 | 2 => 32 | 3 => 48 | 4 => 64
  | 5 => 80 | 6 => 96 | 7 => 112 | 8 => 128 | 9 => 160
  | 10 => 192 | 11 => 256 | 12 => 320 | 13 => 384 | 14 => 512
  | 15 => 640 | 16 => 768 | 17 => 1024 | 18 => 1536 | _ => 2048

theorem thm_slab_page_blocks_fit (cls : Nat) (hcls : cls < 20) :
    let bs := slabClassSize cls
    bs % 8 = 0 ∧ 16 ≤ bs ∧ bs ≤ 2048
      ∧ 31 ≤ (65536 - 128) / bs
      ∧ 128 + ((65536 - 128) / bs) * bs ≤ 65536 := by
  have hc : cls = 0 ∨ cls = 1 ∨ cls = 2 ∨ cls = 3 ∨ cls = 4 ∨
            cls = 5 ∨ cls = 6 ∨ cls = 7 ∨ cls = 8 ∨ cls = 9 ∨
            cls = 10 ∨ cls = 11 ∨ cls = 12 ∨ cls = 13 ∨ cls = 14 ∨
            cls = 15 ∨ cls = 16 ∨ cls = 17 ∨ cls = 18 ∨ cls = 19 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

-- =========================================================================
-- 5. Coverage Chunked Site Indexing, OS-TLS Bounds & Linux Syscall Bijection
-- =========================================================================

theorem thm_cov_site_roundtrip (site : Nat) (hsite : site < 4194304) :
    site / 1024 < 4096 ∧ site % 1024 < 1024 ∧ (site / 1024) * 1024 + (site % 1024) = site := by
  omega

theorem thm_trace_and_jit_tls_bounds (depth slot : Nat) (hd : depth < 256) (hs : slot < 256) :
    8 + depth * 24 + 24 ≤ 6152
      ∧ 6160 + slot * 8 + 8 ≤ 8208
      ∧ 8208 + slot * 8 + 8 ≤ 10256 := by
  omega

def linuxSysX86 (op : Nat) : Nat :=
  match op with
  | 0 => 0    -- read
  | 1 => 1    -- write
  | 2 => 257  -- openat
  | 3 => 3    -- close
  | 4 => 9    -- mmap
  | 5 => 11   -- munmap
  | 6 => 202  -- futex
  | 7 => 228  -- clock_gettime
  | 8 => 13   -- rt_sigaction
  | _ => 231  -- exit_group

def linuxSysArm64 (op : Nat) : Nat :=
  match op with
  | 0 => 63   -- read
  | 1 => 64   -- write
  | 2 => 56   -- openat
  | 3 => 57   -- close
  | 4 => 222  -- mmap
  | 5 => 215  -- munmap
  | 6 => 98   -- futex
  | 7 => 113  -- clock_gettime
  | 8 => 134  -- rt_sigaction
  | _ => 94   -- exit_group

theorem thm_linux_10_syscall_x86_injective (a b : Nat) (ha : a < 10) (hb : b < 10)
    (heq : linuxSysX86 a = linuxSysX86 b) : a = b := by
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 := by omega
  rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [linuxSysX86]

theorem thm_linux_10_syscall_arm64_injective (a b : Nat) (ha : a < 10) (hb : b < 10)
    (heq : linuxSysArm64 a = linuxSysArm64 b) : a = b := by
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 := by omega
  rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [linuxSysArm64]

end ZeroCSubwordAtomic
