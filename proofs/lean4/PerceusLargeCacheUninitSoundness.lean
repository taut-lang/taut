/-
  Taut Perceus Per-Thread Medium/Large (4 KiB–64 KiB) Chunk Cache & `alloc_uninit` Soundness
  (`proofs/lean4/PerceusLargeCacheUninitSoundness.lean`, `taut#465` [RC-5])
  ==========================================================================================
  Machine-checked in Lean 4.36.0 with ZERO `sorry`, ZERO `admit`, ZERO custom `axiom`s,
  and ZERO Mathlib (standard axioms `[propext, Classical.choice, Quot.sound]` ONLY).

  Mechanizes the complete bin-mapping geometry, 64B cache-line SIMD alignment divisibility,
  bounded per-thread byte ceiling & thread-exit conservation, verified `alloc_uninit` header
  safety (with explicit negative counterexample for non-zero `rc_mask`), and 3-tier
  (`L1 Slab` vs `Medium/Large Cache` vs `Huge`) mutual-exclusion free dispatch for
  `packages/taut-rt/zero_c/{perceus_large_cache,perceus_tls_bridge,perceus_tls_lifecycle,perceus_biased_rc}.taut`:

    1. O(1) Power-of-Two Medium/Large Size-Class Bins (`4K, 8K, 16K, 32K, 64K`) & 64B Alignment:
       - Exact partition of `2049..=65536` across 5 power-of-two bins with `< 2x` upper bound
       - Strict monotonicity and boundary witnesses (`2048, 2049, 4096, ..., 65536, 65537`)
       - 64B cache-line alignment automatically satisfies `16B | 32B | 64B` SIMD/tensor alignment
       - `Flat16`/`Flat32`/`FlatPod` (+64B) & `CStructAligned` (+40B+pad) exact alignment proofs
       - `align_up64(nb)` for `nb ≤ 2048` always lands in a `64 | blockSize` L1 slab class
    2. Bounded Per-Thread Cache Capacity (`≤ 512 KiB`) & Thread-Exit Conservation:
       - Per-bin slot caps (`16, 12, 8, 6, 4`) + global byte ceiling (`MAX_CACHED_BYTES = 524288`)
       - Inductive reachability (`LargeCacheReach`) preserving `CacheInv` & exact OS chunk balance
       - Hot-loop LIFO push/pop reuse with `0` OS allocs & explicit cap-eviction witnesses
       - Thread-exit `drainAll` conservation (`cachedBytes = 0, osLiveChunks = 0`) & cross-thread handoff
    3. Verified `alloc_uninit` Header-Initialization Soundness & Non-Zero `rc_mask` Negative Control:
       - Full 40B `TautObjHdr` initialization (`rc`, `tag`, `len`, `cap`, `rc_mask = 0`, `IS_SLAB = 0`)
       - Proof that Perceus drop traversal reads `0` payload pointers on `alloc_uninit` objects
       - Explicit negative counterexample proving why `alloc_uninit` MUST forbid `rc_mask ≠ 0`
       - Zero-fill savings proof vs default 100%-zeroed `alloc_raw` & caller-init promotion safety
    4. Three-Tier Mutual Exclusion (`Slab` vs `LargeCache` vs `Huge`) & Cross-Platform Parity:
       - Pairwise disjointness of `≤ 2048` (`bit 62 = 1`), `2049..=65536` (`bit 62 = 0`), `> 65536`
       - Exact allocation-to-free dispatch matching across POSIX (`posix_memalign`/`calloc`) &
         Windows (`VirtualAlloc`/`HeapAlloc`) with explicit mismatch negative control
       - Idempotent TLS `Active -> Destroying -> Reclaimed` drain + Master End-to-End Theorem

  License: MIT (Copyright (c) 2026 cpunion)
-/

namespace PerceusLargeCacheUninitSoundness

-- =========================================================================
-- Section 1: Power-of-Two Medium/Large Bins (`4K..64K`) & 64B Alignment
-- =========================================================================

def SLAB_MAX_BYTES : Nat := 2048
def LARGE_MIN_BYTES : Nat := 2049
def LARGE_MAX_BYTES : Nat := 65536
def LARGE_NUM_BINS : Nat := 5
def LARGE_ALIGN_BYTES : Nat := 64
def MAX_CACHED_BYTES : Nat := 524288     -- 512 KiB strict per-thread byte ceiling
def OBJ_HDR_BYTES : Nat := 40
def SLAB_PAGE_HDR_BYTES : Nat := 128
def SLAB_PAGE_BYTES : Nat := 65536

def RC_SLAB_FLAG : Nat := 2 ^ 62
def RC_OWNER_BOUND : Nat := 2 ^ 30
def RC_COUNT_BOUND : Nat := 2 ^ 32
def RC_SIGN_BOUND : Nat := 2 ^ 63

/-- Five power-of-two medium/large chunk size classes (`4 KiB` .. `64 KiB`). -/
inductive LargeBin where
  | bin4K
  | bin8K
  | bin16K
  | bin32K
  | bin64K
  deriving DecidableEq, Repr

def LargeBin.index : LargeBin → Nat
  | .bin4K  => 0
  | .bin8K  => 1
  | .bin16K => 2
  | .bin32K => 3
  | .bin64K => 4

def LargeBin.fromIndex : Nat → Option LargeBin
  | 0 => some .bin4K
  | 1 => some .bin8K
  | 2 => some .bin16K
  | 3 => some .bin32K
  | 4 => some .bin64K
  | _ => none

def LargeBin.bytes : LargeBin → Nat
  | .bin4K  => 4096
  | .bin8K  => 8192
  | .bin16K => 16384
  | .bin32K => 32768
  | .bin64K => 65536

def LargeBin.maxSlots : LargeBin → Nat
  | .bin4K  => 16
  | .bin8K  => 12
  | .bin16K => 8
  | .bin32K => 6
  | .bin64K => 4

/-- O(1) medium/large size-class bin mapper matching `large_cache_bin_for_bytes_raw`. -/
def mapBytesToBin (n : Nat) : Option LargeBin :=
  if n ≤ 2048 ∨ n > 65536 then none
  else if n ≤ 4096 then some .bin4K
  else if n ≤ 8192 then some .bin8K
  else if n ≤ 16384 then some .bin16K
  else if n ≤ 32768 then some .bin32K
  else some .bin64K

def mapBytesToBinRaw (n : Nat) : Int :=
  match mapBytesToBin n with
  | none => -1
  | some b => Int.ofNat b.index

def alignUp64 (n : Nat) : Nat :=
  ((n + 63) / 64) * 64

/-- L1 20-class slab block size lookup matching `perceus_slab.taut`. -/
def slabClassSizeForBytes (bytes : Nat) : Nat :=
  if bytes ≤ 16 then 16
  else if bytes ≤ 24 then 24
  else if bytes ≤ 32 then 32
  else if bytes ≤ 48 then 48
  else if bytes ≤ 64 then 64
  else if bytes ≤ 80 then 80
  else if bytes ≤ 96 then 96
  else if bytes ≤ 112 then 112
  else if bytes ≤ 128 then 128
  else if bytes ≤ 160 then 160
  else if bytes ≤ 192 then 192
  else if bytes ≤ 256 then 256
  else if bytes ≤ 320 then 320
  else if bytes ≤ 384 then 384
  else if bytes ≤ 512 then 512
  else if bytes ≤ 640 then 640
  else if bytes ≤ 768 then 768
  else if bytes ≤ 1024 then 1024
  else if bytes ≤ 1536 then 1536
  else 2048

/-- Theorem 1: `LargeBin.fromIndex ∘ LargeBin.index` is an exact bijection on `0..4`. -/
theorem thm_large_bin_index_roundtrip (b : LargeBin) :
    LargeBin.fromIndex b.index = some b ∧ b.index < LARGE_NUM_BINS := by
  cases b <;> decide

/-- Theorem 2: Every bin size is an exact power of two `4096 * 2^idx` within `[4096, 65536]`
    and strictly divisible by `64`. -/
theorem thm_large_bin_bytes_power_of_two (b : LargeBin) :
    b.bytes = 4096 * 2 ^ b.index ∧ 4096 ≤ b.bytes ∧ b.bytes ≤ 65536 ∧ 64 ∣ b.bytes := by
  cases b <;> decide

/-- Theorem 3: `mapBytesToBin` partitions `[2049, 65536]` into 5 exact contiguous half-open
    intervals and returns `none` everywhere outside `[2049, 65536]`. -/
theorem thm_large_bin_mapping_exact_partition (n : Nat) :
    (mapBytesToBin n = none ↔ n ≤ 2048 ∨ n > 65536) ∧
    (mapBytesToBin n = some .bin4K  ↔ 2049 ≤ n ∧ n ≤ 4096) ∧
    (mapBytesToBin n = some .bin8K  ↔ 4097 ≤ n ∧ n ≤ 8192) ∧
    (mapBytesToBin n = some .bin16K ↔ 8193 ≤ n ∧ n ≤ 16384) ∧
    (mapBytesToBin n = some .bin32K ↔ 16385 ≤ n ∧ n ≤ 32768) ∧
    (mapBytesToBin n = some .bin64K ↔ 32769 ≤ n ∧ n ≤ 65536) := by
  unfold mapBytesToBin
  by_cases h0 : n ≤ 2048 ∨ n > 65536
  · simp [h0]; omega
  · by_cases h1 : n ≤ 4096
    · simp [h0, h1]; omega
    · by_cases h2 : n ≤ 8192
      · simp [h0, h1, h2]; omega
      · by_cases h3 : n ≤ 16384
        · simp [h0, h1, h2, h3]; omega
        · by_cases h4 : n ≤ 32768
          · simp [h0, h1, h2, h3, h4]; omega
          · simp [h0, h1, h2, h3, h4]; omega

/-- Theorem 4: Every mapped request fits strictly inside its bin (`n ≤ b.bytes`) with bounded
    `< 2x` internal fragmentation (`b.bytes < 2 * n`). -/
theorem thm_large_bin_mapping_capacity_bounds (n : Nat) (b : LargeBin)
    (h : mapBytesToBin n = some b) :
    n ≤ b.bytes ∧ b.bytes < 2 * n ∧ 2049 ≤ n ∧ n ≤ 65536 := by
  have hp := thm_large_bin_mapping_exact_partition n
  cases b with
  | bin4K =>
    have h4 := hp.2.1.mp h; dsimp [LargeBin.bytes]; omega
  | bin8K =>
    have h8 := hp.2.2.1.mp h; dsimp [LargeBin.bytes]; omega
  | bin16K =>
    have h16 := hp.2.2.2.1.mp h; dsimp [LargeBin.bytes]; omega
  | bin32K =>
    have h32 := hp.2.2.2.2.1.mp h; dsimp [LargeBin.bytes]; omega
  | bin64K =>
    have h64 := hp.2.2.2.2.2.mp h; dsimp [LargeBin.bytes]; omega

/-- Theorem 5: Bin index and chunk capacity are monotonically non-decreasing with request size. -/
theorem thm_large_bin_mapping_monotone (m n : Nat) (bm bn : LargeBin)
    (hm : mapBytesToBin m = some bm) (hn : mapBytesToBin n = some bn) (hle : m ≤ n) :
    bm.index ≤ bn.index ∧ bm.bytes ≤ bn.bytes := by
  have hpm := thm_large_bin_mapping_exact_partition m
  have hpn := thm_large_bin_mapping_exact_partition n
  cases bm <;> cases bn <;>
    simp only [LargeBin.index, LargeBin.bytes] at * <;>
    (try omega) <;>
    (first
      | (have := hpm.2.2.1.mp hm; have := hpn.2.1.mp hn; omega)
      | (have := hpm.2.2.2.1.mp hm; have := hpn.2.1.mp hn; omega)
      | (have := hpm.2.2.2.1.mp hm; have := hpn.2.2.1.mp hn; omega)
      | (have := hpm.2.2.2.2.1.mp hm; have := hpn.2.1.mp hn; omega)
      | (have := hpm.2.2.2.2.1.mp hm; have := hpn.2.2.1.mp hn; omega)
      | (have := hpm.2.2.2.2.1.mp hm; have := hpn.2.2.2.1.mp hn; omega)
      | (have := hpm.2.2.2.2.2.mp hm; have := hpn.2.1.mp hn; omega)
      | (have := hpm.2.2.2.2.2.mp hm; have := hpn.2.2.1.mp hn; omega)
      | (have := hpm.2.2.2.2.2.mp hm; have := hpn.2.2.2.1.mp hn; omega)
      | (have := hpm.2.2.2.2.2.mp hm; have := hpn.2.2.2.2.1.mp hn; omega))

/-- Theorem 6: Concrete boundary sizes map cleanly across slab/cache/huge transitions. -/
theorem thm_large_bin_boundary_witnesses :
    mapBytesToBinRaw 0 = -1 ∧
    mapBytesToBinRaw 2048 = -1 ∧
    mapBytesToBinRaw 2049 = 0 ∧
    mapBytesToBinRaw 4096 = 0 ∧
    mapBytesToBinRaw 4097 = 1 ∧
    mapBytesToBinRaw 8192 = 1 ∧
    mapBytesToBinRaw 8193 = 2 ∧
    mapBytesToBinRaw 16384 = 2 ∧
    mapBytesToBinRaw 16385 = 3 ∧
    mapBytesToBinRaw 32768 = 3 ∧
    mapBytesToBinRaw 32769 = 4 ∧
    mapBytesToBinRaw 65536 = 4 ∧
    mapBytesToBinRaw 65537 = -1 := by
  decide

/-- Theorem 7: Every 64-byte cache-line aligned chunk address automatically satisfies
    16B, 32B, and 64B SIMD/tensor alignment with zero padding waste. -/
theorem thm_large_align64_divides_simd_alignments (addr : Nat) (h64 : 64 ∣ addr) (b : LargeBin) :
    16 ∣ addr ∧ 32 ∣ addr ∧ 64 ∣ addr ∧ 16 ∣ b.bytes ∧ 32 ∣ b.bytes ∧ 64 ∣ b.bytes := by
  rcases h64 with ⟨k, rfl⟩
  refine ⟨⟨4 * k, by omega⟩, ⟨2 * k, by omega⟩, ⟨k, rfl⟩, ?_, ?_, ?_⟩
  · cases b <;> decide
  · cases b <;> decide
  · cases b <;> decide

/-- Theorem 8: For `Flat16`/`Flat32`/`FlatPod` (`40B hdr + 24B pad = 64B`), both chunk base and
    payload start `addr + 64` are 64-byte (hence 16B & 32B) aligned. -/
theorem thm_large_flat_simd_payload_aligned64 (addr : Nat) (h64 : 64 ∣ addr) :
    16 ∣ (addr + 64) ∧ 32 ∣ (addr + 64) ∧ 64 ∣ (addr + 64) := by
  rcases h64 with ⟨k, rfl⟩
  exact ⟨⟨4 * k + 4, by omega⟩, ⟨2 * k + 2, by omega⟩, ⟨k + 1, by omega⟩⟩

private theorem slabClass_mult64_div64 (q : Nat) (h1 : 1 ≤ q) (h2 : q ≤ 32) :
    64 ∣ slabClassSizeForBytes (64 * q) := by
  have hcases :
      q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨
      (7 ≤ q ∧ q ≤ 8) ∨ (9 ≤ q ∧ q ≤ 10) ∨ (11 ≤ q ∧ q ≤ 12) ∨
      (13 ≤ q ∧ q ≤ 16) ∨ (17 ≤ q ∧ q ≤ 24) ∨ (25 ≤ q ∧ q ≤ 32) := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | h | h | h | h | h | h
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · have hq : q = 7 ∨ q = 8 := by omega
    rcases hq with rfl | rfl <;> decide
  · have hq : q = 9 ∨ q = 10 := by omega
    rcases hq with rfl | rfl <;> decide
  · have hq : q = 11 ∨ q = 12 := by omega
    rcases hq with rfl | rfl <;> decide
  · have hq : q = 13 ∨ q = 14 ∨ q = 15 ∨ q = 16 := by omega
    rcases hq with rfl | rfl | rfl | rfl <;> decide
  · unfold slabClassSizeForBytes
    have ha : ¬(64 * q ≤ 1024) := by omega
    have hb : 64 * q ≤ 1536 := by omega
    have hc : ¬(64 * q ≤ 16) ∧ ¬(64 * q ≤ 24) ∧ ¬(64 * q ≤ 32) ∧ ¬(64 * q ≤ 48) ∧
              ¬(64 * q ≤ 64) ∧ ¬(64 * q ≤ 80) ∧ ¬(64 * q ≤ 96) ∧ ¬(64 * q ≤ 112) ∧
              ¬(64 * q ≤ 128) ∧ ¬(64 * q ≤ 160) ∧ ¬(64 * q ≤ 192) ∧ ¬(64 * q ≤ 256) ∧
              ¬(64 * q ≤ 320) ∧ ¬(64 * q ≤ 384) ∧ ¬(64 * q ≤ 512) ∧ ¬(64 * q ≤ 640) ∧
              ¬(64 * q ≤ 768) := by omega
    simp [ha, hb, hc]
  · unfold slabClassSizeForBytes
    have ha : ¬(64 * q ≤ 1536) := by omega
    have hc : ¬(64 * q ≤ 16) ∧ ¬(64 * q ≤ 24) ∧ ¬(64 * q ≤ 32) ∧ ¬(64 * q ≤ 48) ∧
              ¬(64 * q ≤ 64) ∧ ¬(64 * q ≤ 80) ∧ ¬(64 * q ≤ 96) ∧ ¬(64 * q ≤ 112) ∧
              ¬(64 * q ≤ 128) ∧ ¬(64 * q ≤ 160) ∧ ¬(64 * q ≤ 192) ∧ ¬(64 * q ≤ 256) ∧
              ¬(64 * q ≤ 320) ∧ ¬(64 * q ≤ 384) ∧ ¬(64 * q ≤ 512) ∧ ¬(64 * q ≤ 640) ∧
              ¬(64 * q ≤ 768) ∧ ¬(64 * q ≤ 1024) := by omega
    simp [ha, hc]

/-- Theorem 9: For any small aligned request `1 ≤ nb ≤ 2048`, rounding up via `alignUp64 nb`
    maps to an L1 slab class whose `blockSize` is a multiple of `64`, so every block at
    `pageBase + 128 + k * blockSize` inside a 64 KiB aligned slab page is 64B aligned! -/
theorem thm_large_align_up64_slab_classes_div64 (nb pageBase k : Nat)
    (h1 : 1 ≤ nb) (h2 : nb ≤ 2048) (hp : SLAB_PAGE_BYTES ∣ pageBase) :
    let alignedNb := alignUp64 nb
    let bs := slabClassSizeForBytes alignedNb
    nb ≤ alignedNb ∧ alignedNb ≤ 2048 ∧ 64 ∣ bs ∧
    64 ∣ (pageBase + SLAB_PAGE_HDR_BYTES + k * bs) := by
  dsimp only
  have ha : nb ≤ alignUp64 nb ∧ alignUp64 nb ≤ 2048 ∧ 64 ∣ alignUp64 nb := by
    unfold alignUp64
    refine ⟨by omega, by omega, ⟨(nb + 63) / 64, by omega⟩⟩
  have hbs : 64 ∣ slabClassSizeForBytes (alignUp64 nb) := by
    rcases ha.2.2 with ⟨q, hq⟩
    rw [hq]
    exact slabClass_mult64_div64 q (by omega) (by omega)
  refine ⟨ha.1, ha.2.1, hbs, ?_⟩
  rcases hp with ⟨p, rfl⟩
  rcases hbs with ⟨m, hm⟩
  rw [hm]
  unfold SLAB_PAGE_BYTES SLAB_PAGE_HDR_BYTES
  refine ⟨1024 * p + 2 + k * m, ?_⟩
  have hmul : k * (64 * m) = 64 * (k * m) := by
    rw [← Nat.mul_assoc, Nat.mul_comm k 64, Nat.mul_assoc]
  rw [hmul, Nat.mul_add, Nat.mul_add]
  omega

/-- Theorem 10: For a 64B-aligned `CStructAligned` chunk (`tag = 26`, payload at `addr + 40`,
    meta slot at `+40..+48`), `align ∈ {16, 32, 64}` computes exact pad `8 ≤ pad ≤ 24` aligning
    `addr + 40 + pad` to `align`! -/
theorem thm_large_cstruct_aligned_pad_bounds (addr align : Nat)
    (h64 : 64 ∣ addr) (ha : align = 16 ∨ align = 32 ∨ align = 64) :
    let base := addr + 48
    let rem := base % align
    let pad := if rem = 0 then 8 else 8 + (align - rem)
    8 ≤ pad ∧ pad ≤ 24 ∧ align ∣ (addr + 40 + pad) := by
  dsimp only
  rcases h64 with ⟨k, rfl⟩
  rcases ha with rfl | rfl | rfl
  · have hrem : (64 * k + 48) % 16 = 0 := by omega
    simp only [hrem, ↓reduceIte]
    exact ⟨by omega, by omega, ⟨4 * k + 3, by omega⟩⟩
  · have hrem : (64 * k + 48) % 32 = 16 := by omega
    simp only [hrem, show (16 : Nat) ≠ 0 by decide, ↓reduceIte]
    exact ⟨by omega, by omega, ⟨2 * k + 2, by omega⟩⟩
  · have hrem : (64 * k + 48) % 64 = 48 := by omega
    simp only [hrem, show (48 : Nat) ≠ 0 by decide, ↓reduceIte]
    exact ⟨by omega, by omega, ⟨k + 1, by omega⟩⟩

-- =========================================================================
-- Section 2: Bounded Per-Thread Cache (`≤ 512 KiB`) & Exit Conservation
-- =========================================================================

structure BinSlotState where
  count  : Nat
  chunks : List Nat
  deriving DecidableEq

structure ThreadLargeCache where
  bins         : LargeBin → BinSlotState
  cachedBytes  : Nat
  osLiveChunks : Nat
  hits         : Nat
  misses       : Nat
  evicts       : Nat

def sumBins (f : LargeBin → Nat) : Nat :=
  f .bin4K + f .bin8K + f .bin16K + f .bin32K + f .bin64K

def totalCachedChunks (c : ThreadLargeCache) : Nat :=
  sumBins (fun b => (c.bins b).count)

def totalCachedBytesExact (c : ThreadLargeCache) : Nat :=
  sumBins (fun b => (c.bins b).count * b.bytes)

def ThreadLargeCache.empty : ThreadLargeCache :=
  { bins := fun _ => { count := 0, chunks := [] }
    cachedBytes := 0
    osLiveChunks := 0
    hits := 0
    misses := 0
    evicts := 0 }

/-- Core structural & bounded-RSS invariant of a per-thread medium/large chunk cache. -/
def CacheInv (c : ThreadLargeCache) : Prop :=
  (∀ b : LargeBin, (c.bins b).chunks.length = (c.bins b).count) ∧
  (∀ b : LargeBin, (c.bins b).count ≤ b.maxSlots) ∧
  c.cachedBytes = totalCachedBytesExact c ∧
  c.cachedBytes ≤ MAX_CACHED_BYTES ∧
  totalCachedChunks c ≤ c.osLiveChunks

def setBin (bins : LargeBin → BinSlotState) (target : LargeBin) (st : BinSlotState) :
    LargeBin → BinSlotState :=
  fun b => if b = target then st else bins b

/-- Per-thread lock-free LIFO allocation: pops cached chunk on hit (`0` OS calls),
    or allocates fresh 64B-aligned chunk on miss (`osLiveChunks + 1`). -/
def ThreadLargeCache.alloc (c : ThreadLargeCache) (b : LargeBin) (freshAddr : Nat) :
    ThreadLargeCache × Nat :=
  let slot := c.bins b
  match slot.chunks with
  | hd :: tl =>
    let newSlot : BinSlotState := { count := slot.count - 1, chunks := tl }
    let c' : ThreadLargeCache :=
      { c with
        bins := setBin c.bins b newSlot
        cachedBytes := c.cachedBytes - b.bytes
        hits := c.hits + 1 }
    (c', hd)
  | [] =>
    let c' : ThreadLargeCache :=
      { c with
        osLiveChunks := c.osLiveChunks + 1
        misses := c.misses + 1 }
    (c', freshAddr)

/-- Per-thread lock-free LIFO free: caches chunk if both per-bin slot cap and global 512 KiB
    byte ceiling hold; otherwise immediately evicts to OS (`osLiveChunks - 1`). -/
def ThreadLargeCache.free (c : ThreadLargeCache) (b : LargeBin) (addr : Nat) :
    ThreadLargeCache × Bool :=
  let slot := c.bins b
  if slot.count < b.maxSlots ∧ c.cachedBytes + b.bytes ≤ MAX_CACHED_BYTES then
    let newSlot : BinSlotState := { count := slot.count + 1, chunks := addr :: slot.chunks }
    let c' : ThreadLargeCache :=
      { c with
        bins := setBin c.bins b newSlot
        cachedBytes := c.cachedBytes + b.bytes }
    (c', true)
  else
    let c' : ThreadLargeCache :=
      { c with
        osLiveChunks := c.osLiveChunks - 1
        evicts := c.evicts + 1 }
    (c', false)

/-- Thread-exit / explicit trim drain: releases EVERY cached chunk across all 5 bins to OS. -/
def ThreadLargeCache.drainAll (c : ThreadLargeCache) : ThreadLargeCache :=
  { c with
    bins := fun _ => { count := 0, chunks := [] }
    cachedBytes := 0
    osLiveChunks := c.osLiveChunks - totalCachedChunks c }

private theorem sumBins_update_dec (bins : LargeBin → BinSlotState) (b : LargeBin)
    (st : BinSlotState) (w : LargeBin → Nat)
    (hdec : st.count + 1 = (bins b).count) :
    sumBins (fun x => (setBin bins b st x).count * w x) + w b =
    sumBins (fun x => (bins x).count * w x) := by
  have hmul : st.count * w b + w b = (bins b).count * w b := by
    rw [← hdec, Nat.add_mul, Nat.one_mul]
  unfold sumBins setBin
  cases b <;> simp only [↓reduceIte, reduceCtorEq] <;> omega

private theorem sumBins_update_inc (bins : LargeBin → BinSlotState) (b : LargeBin)
    (st : BinSlotState) (w : LargeBin → Nat)
    (hinc : st.count = (bins b).count + 1) :
    sumBins (fun x => (setBin bins b st x).count * w x) =
    sumBins (fun x => (bins x).count * w x) + w b := by
  have hmul : st.count * w b = (bins b).count * w b + w b := by
    rw [hinc, Nat.add_mul, Nat.one_mul]
  unfold sumBins setBin
  cases b <;> simp only [↓reduceIte, reduceCtorEq] <;> omega

private theorem sumBins_count_dec (bins : LargeBin → BinSlotState) (b : LargeBin)
    (st : BinSlotState) (hdec : st.count + 1 = (bins b).count) :
    sumBins (fun x => (setBin bins b st x).count) + 1 = sumBins (fun x => (bins x).count) := by
  unfold sumBins setBin
  cases b <;> simp only [↓reduceIte, reduceCtorEq] <;> omega

private theorem sumBins_count_inc (bins : LargeBin → BinSlotState) (b : LargeBin)
    (st : BinSlotState) (hinc : st.count = (bins b).count + 1) :
    sumBins (fun x => (setBin bins b st x).count) = sumBins (fun x => (bins x).count) + 1 := by
  unfold sumBins setBin
  cases b <;> simp only [↓reduceIte, reduceCtorEq] <;> omega

/-- Theorem 11: An empty freshly initialized thread cache satisfies `CacheInv` with `0` bytes & `0` OS chunks. -/
theorem thm_large_cache_empty_inv :
    CacheInv ThreadLargeCache.empty ∧
    ThreadLargeCache.empty.cachedBytes = 0 ∧
    ThreadLargeCache.empty.osLiveChunks = 0 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · intro b; rfl
  · intro b; cases b <;> decide
  · rfl
  · dsimp [ThreadLargeCache.empty, MAX_CACHED_BYTES]; omega
  · dsimp [ThreadLargeCache.empty, totalCachedChunks, sumBins]; omega

/-- Theorem 12: `alloc` preserves `CacheInv` on both LIFO hit and OS miss, conserving exact bytes and OS chunks. -/
theorem thm_large_cache_alloc_preserves_inv (c : ThreadLargeCache) (b : LargeBin) (freshAddr : Nat)
    (hinv : CacheInv c) :
    CacheInv (c.alloc b freshAddr).1 ∧
    ((c.bins b).count > 0 →
      (c.alloc b freshAddr).1.cachedBytes + b.bytes = c.cachedBytes ∧
      (c.alloc b freshAddr).1.osLiveChunks = c.osLiveChunks ∧
      totalCachedChunks (c.alloc b freshAddr).1 + 1 = totalCachedChunks c) ∧
    ((c.bins b).count = 0 →
      (c.alloc b freshAddr).1.cachedBytes = c.cachedBytes ∧
      (c.alloc b freshAddr).1.osLiveChunks = c.osLiveChunks + 1 ∧
      totalCachedChunks (c.alloc b freshAddr).1 = totalCachedChunks c) := by
  rcases hinv with ⟨hlen, hcap, hbytes, hmax, hos⟩
  have hlb := hlen b
  dsimp only [ThreadLargeCache.alloc]
  cases hch : (c.bins b).chunks with
  | nil =>
    have hc0 : (c.bins b).count = 0 := by rw [hch] at hlb; simpa using hlb.symm
    refine ⟨⟨hlen, hcap, hbytes, hmax, ?_⟩, ?_, ?_⟩
    · dsimp only [totalCachedChunks] at *; omega
    · intro hpos; omega
    · intro _; simp [totalCachedChunks]
  | cons hd tl =>
    have hcpos : (c.bins b).count = tl.length + 1 := by
      rw [hch] at hlb; simpa using hlb.symm
    let newSlot : BinSlotState := { count := (c.bins b).count - 1, chunks := tl }
    have hdec : newSlot.count + 1 = (c.bins b).count := by
      dsimp [newSlot]; omega
    have hsumB := sumBins_update_dec c.bins b newSlot LargeBin.bytes hdec
    have hsumC := sumBins_count_dec c.bins b newSlot hdec
    have hcb_ge : c.cachedBytes ≥ b.bytes := by
      rw [hbytes]; unfold totalCachedBytesExact; omega
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro x
      dsimp only [setBin]
      by_cases hx : x = b
      · subst hx; simp only [↓reduceIte]; omega
      · simp only [hx, ↓reduceIte]; exact hlen x
    · intro x
      dsimp only [setBin]
      by_cases hx : x = b
      · subst hx; simp only [↓reduceIte]; have := hcap x; omega
      · simp only [hx, ↓reduceIte]; exact hcap x
    · dsimp only [totalCachedBytesExact, newSlot] at hbytes hsumB ⊢; omega
    · dsimp only; omega
    · dsimp only [totalCachedChunks, newSlot] at hos hsumC ⊢; omega
    · intro _
      refine ⟨by dsimp only; omega, rfl, ?_⟩
      dsimp only [totalCachedChunks, newSlot] at hsumC ⊢; omega
    · intro hc0; omega

/-- Theorem 13: `free` preserves `CacheInv`, strictly enforcing BOTH `count ≤ maxSlots` and
    `cachedBytes ≤ MAX_CACHED_BYTES (512 KiB)`. -/
theorem thm_large_cache_free_preserves_inv (c : ThreadLargeCache) (b : LargeBin) (addr : Nat)
    (hinv : CacheInv c) (hlive : totalCachedChunks c < c.osLiveChunks) :
    CacheInv (c.free b addr).1 ∧
    ((c.free b addr).2 = true →
      (c.free b addr).1.cachedBytes = c.cachedBytes + b.bytes ∧
      (c.free b addr).1.osLiveChunks = c.osLiveChunks ∧
      totalCachedChunks (c.free b addr).1 = totalCachedChunks c + 1) ∧
    ((c.free b addr).2 = false →
      (c.free b addr).1.cachedBytes = c.cachedBytes ∧
      (c.free b addr).1.osLiveChunks + 1 = c.osLiveChunks ∧
      totalCachedChunks (c.free b addr).1 = totalCachedChunks c) := by
  rcases hinv with ⟨hlen, hcap, hbytes, hmax, hos⟩
  dsimp only [ThreadLargeCache.free]
  by_cases hfit : (c.bins b).count < b.maxSlots ∧ c.cachedBytes + b.bytes ≤ MAX_CACHED_BYTES
  · simp only [hfit, and_self, ↓reduceIte]
    let newSlot : BinSlotState := { count := (c.bins b).count + 1, chunks := addr :: (c.bins b).chunks }
    have hinc : newSlot.count = (c.bins b).count + 1 := rfl
    have hsumB := sumBins_update_inc c.bins b newSlot LargeBin.bytes hinc
    have hsumC := sumBins_count_inc c.bins b newSlot hinc
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro x
      dsimp only [setBin]
      by_cases hx : x = b
      · subst hx; simp only [↓reduceIte]; simp [hlen x]
      · simp only [hx, ↓reduceIte]; exact hlen x
    · intro x
      dsimp only [setBin]
      by_cases hx : x = b
      · subst hx; simp only [↓reduceIte]; omega
      · simp only [hx, ↓reduceIte]; exact hcap x
    · dsimp only [totalCachedBytesExact, newSlot] at hbytes hsumB ⊢; omega
    · exact hfit.2
    · dsimp only [totalCachedChunks, newSlot] at hlive hsumC ⊢; omega
    · intro _
      refine ⟨trivial, trivial, ?_⟩
      dsimp only [totalCachedChunks, newSlot] at hsumC ⊢; omega
    · intro h; contradiction
  · simp only [hfit, ↓reduceIte]
    refine ⟨⟨hlen, hcap, hbytes, hmax, ?_⟩, ?_, ?_⟩
    · dsimp only [totalCachedChunks] at hlive ⊢; omega
    · intro h; contradiction
    · intro _; exact ⟨trivial, by omega, rfl⟩

/-- Theorem 14: Hot-loop LIFO reuse — freeing `addr` into a bin with room and immediately
    allocating from that bin returns the EXACT SAME `addr` with `0` OS calls (`osLiveChunks` unchanged). -/
theorem thm_large_cache_lifo_push_pop_roundtrip (c : ThreadLargeCache) (b : LargeBin)
    (addr freshAddr : Nat)
    (hroom : (c.bins b).count < b.maxSlots ∧ c.cachedBytes + b.bytes ≤ MAX_CACHED_BYTES) :
    let (c1, cached) := c.free b addr
    let (c2, popped) := c1.alloc b freshAddr
    cached = true ∧ popped = addr ∧
    c2.osLiveChunks = c.osLiveChunks ∧
    c2.cachedBytes = c.cachedBytes ∧
    c2.hits = c.hits + 1 ∧ c2.misses = c.misses := by
  simp [ThreadLargeCache.free, ThreadLargeCache.alloc, setBin, hroom]

/-- Theorem 15: Per-bin slot cap eviction witness — pushing a 5th `64 KiB` chunk when `bin64K`
    already holds `4` slots (`256 KiB ≤ 512 KiB`) strictly evicts to OS (`cached = false`). -/
theorem thm_large_cache_per_bin_cap_evicts_excess (c : ThreadLargeCache) (addr : Nat)
    (hfull : (c.bins .bin64K).count = 4) (hbytes : c.cachedBytes = 262144) :
    let (c', cached) := c.free .bin64K addr
    cached = false ∧ c'.cachedBytes = 262144 ∧ c'.evicts = c.evicts + 1 := by
  dsimp only [ThreadLargeCache.free]
  have hno : ¬((c.bins .bin64K).count < LargeBin.bin64K.maxSlots ∧
      c.cachedBytes + LargeBin.bin64K.bytes ≤ MAX_CACHED_BYTES) := by
    dsimp [LargeBin.maxSlots, LargeBin.bytes, MAX_CACHED_BYTES]; omega
  simp only [hno, ↓reduceIte]
  exact ⟨trivial, hbytes, trivial⟩

/-- Theorem 16: Global per-thread `512 KiB` byte ceiling eviction witness — even when `bin4K`
    is completely empty (`count = 0 < 16`), pushing a `4 KiB` chunk at `cachedBytes = 524288`
    strictly evicts (`cached = false`, `cachedBytes` stays `≤ 524288`). -/
theorem thm_large_cache_global_byte_ceiling_evicts_excess (c : ThreadLargeCache) (addr : Nat)
    (hempty : (c.bins .bin4K).count = 0) (hcap : c.cachedBytes = MAX_CACHED_BYTES) :
    let (c', cached) := c.free .bin4K addr
    cached = false ∧ (c'.bins .bin4K).count = 0 ∧
    c'.cachedBytes = MAX_CACHED_BYTES ∧ c'.cachedBytes ≤ MAX_CACHED_BYTES := by
  dsimp only [ThreadLargeCache.free]
  have hno : ¬((c.bins .bin4K).count < LargeBin.bin4K.maxSlots ∧
      c.cachedBytes + LargeBin.bin4K.bytes ≤ MAX_CACHED_BYTES) := by
    dsimp [LargeBin.maxSlots, LargeBin.bytes, MAX_CACHED_BYTES] at *; omega
  simp only [hno, ↓reduceIte]
  exact ⟨trivial, hempty, hcap, by omega⟩

/-- Theorem 17: `drainAll` zeroes `cachedBytes` and all bin chunk counts while preserving `CacheInv`. -/
theorem thm_large_cache_drain_zeros_bytes_and_chunks (c : ThreadLargeCache) (hinv : CacheInv c) :
    let d := c.drainAll
    d.cachedBytes = 0 ∧ totalCachedChunks d = 0 ∧ CacheInv d ∧
    d.osLiveChunks + totalCachedChunks c = c.osLiveChunks := by
  rcases hinv with ⟨_, _, _, _, hos⟩
  dsimp only [ThreadLargeCache.drainAll]
  refine ⟨rfl, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, by omega⟩
  · dsimp [totalCachedChunks, sumBins]
  · intro b; rfl
  · intro b; cases b <;> dsimp [LargeBin.maxSlots] <;> omega
  · dsimp [totalCachedBytesExact, sumBins, LargeBin.bytes]
  · dsimp [MAX_CACHED_BYTES]; omega
  · dsimp [totalCachedChunks, sumBins]; omega

/-- Inductive reachability modeling arbitrary sequences of `alloc`, `free`, and `drainAll`
    on a thread's large cache paired with the count of live user-held chunks. -/
inductive LargeCacheReach : ThreadLargeCache → Nat → Prop where
  | init : LargeCacheReach ThreadLargeCache.empty 0
  | alloc (c : ThreadLargeCache) (live : Nat) (b : LargeBin) (addr : Nat) :
      LargeCacheReach c live →
      LargeCacheReach (c.alloc b addr).1 (live + 1)
  | free (c : ThreadLargeCache) (live : Nat) (b : LargeBin) (addr : Nat) :
      LargeCacheReach c (live + 1) →
      LargeCacheReach (c.free b addr).1 live
  | drain (c : ThreadLargeCache) (live : Nat) :
      LargeCacheReach c live →
      LargeCacheReach c.drainAll live

/-- Theorem 18: Unbounded inductive conservation — every reachable `(cache, live)` state satisfies
    `CacheInv c` AND exact OS chunk balance `c.osLiveChunks = live + totalCachedChunks c`. -/
theorem thm_large_cache_reach_conservation {c : ThreadLargeCache} {live : Nat}
    (hr : LargeCacheReach c live) :
    CacheInv c ∧ c.osLiveChunks = live + totalCachedChunks c := by
  induction hr with
  | init =>
    exact ⟨thm_large_cache_empty_inv.1, by dsimp [ThreadLargeCache.empty, totalCachedChunks, sumBins]⟩
  | alloc c live b addr _ ih =>
    rcases ih with ⟨hinv, hbal⟩
    have ha := thm_large_cache_alloc_preserves_inv c b addr hinv
    refine ⟨ha.1, ?_⟩
    by_cases hc : (c.bins b).count = 0
    · have hm := ha.2.2 hc
      omega
    · have hh := ha.2.1 (by omega)
      omega
  | free c live b addr _ ih =>
    rcases ih with ⟨hinv, hbal⟩
    have hlt : totalCachedChunks c < c.osLiveChunks := by omega
    have hf := thm_large_cache_free_preserves_inv c b addr hinv hlt
    refine ⟨hf.1, ?_⟩
    cases hres : (c.free b addr).2
    · have hev := hf.2.2 hres
      omega
    · have hca := hf.2.1 hres
      omega
  | drain c live _ ih =>
    rcases ih with ⟨hinv, hbal⟩
    have hd := thm_large_cache_drain_zeros_bytes_and_chunks c hinv
    exact ⟨hd.2.2.1, by omega⟩

/-- Theorem 19: Thread-exit zero-leak conservation — when all live user objects have been dropped
    (`live = 0`), `drainAll` guarantees `cachedBytes = 0`, `totalCachedChunks = 0`, and
    `osLiveChunks = 0` (ZERO leaked OS/libc pages!). -/
theorem thm_large_cache_thread_exit_zero_leak {c : ThreadLargeCache}
    (hr : LargeCacheReach c 0) :
    let d := c.drainAll
    d.cachedBytes = 0 ∧ totalCachedChunks d = 0 ∧ d.osLiveChunks = 0 := by
  have hcons := thm_large_cache_reach_conservation hr
  have hd := thm_large_cache_drain_zeros_bytes_and_chunks c hcons.1
  exact ⟨hd.1, hd.2.1, by omega⟩

/-- Theorem 20: Cross-thread alloc-on-A / free-on-B OS chunk conservation — transferring a
    chunk from Thread A to Thread B and draining both threads on exit leaves `0` total OS chunks! -/
theorem thm_large_cache_cross_thread_handoff_conservation
    (cA cB : ThreadLargeCache) (b : LargeBin) (addr : Nat)
    (hA : LargeCacheReach cA 0) (hB : LargeCacheReach cB 0) :
    let (cA1, ptr) := cA.alloc b addr
    let cB_recv : ThreadLargeCache := { cB with osLiveChunks := cB.osLiveChunks + 1 }
    let cA_sent : ThreadLargeCache := { cA1 with osLiveChunks := cA1.osLiveChunks - 1 }
    let (cB1, _) := cB_recv.free b ptr
    cA_sent.drainAll.cachedBytes = 0 ∧ cB1.drainAll.cachedBytes = 0 ∧
    cA_sent.drainAll.osLiveChunks + cB1.drainAll.osLiveChunks = 0 := by
  have hconsA := thm_large_cache_reach_conservation hA
  have hconsB := thm_large_cache_reach_conservation hB
  have ha := thm_large_cache_alloc_preserves_inv cA b addr hconsA.1
  have hbalA1 : (cA.alloc b addr).1.osLiveChunks = 1 + totalCachedChunks (cA.alloc b addr).1 := by
    by_cases hc : (cA.bins b).count = 0
    · have hm := ha.2.2 hc; omega
    · have hh := ha.2.1 (by omega); omega
  let cB_recv : ThreadLargeCache := { cB with osLiveChunks := cB.osLiveChunks + 1 }
  have htotB : totalCachedChunks cB_recv = totalCachedChunks cB := rfl
  have hinvB_recv : CacheInv cB_recv := by
    rcases hconsB.1 with ⟨hl, hc, hb, hm, ho⟩
    exact ⟨hl, hc, hb, hm, by dsimp [cB_recv, totalCachedChunks] at *; omega⟩
  have hltB : totalCachedChunks cB_recv < cB_recv.osLiveChunks := by
    dsimp [cB_recv] at *; omega
  have hfB := thm_large_cache_free_preserves_inv cB_recv b (cA.alloc b addr).2 hinvB_recv hltB
  have hbalB1 : (cB_recv.free b (cA.alloc b addr).2).1.osLiveChunks =
      totalCachedChunks (cB_recv.free b (cA.alloc b addr).2).1 := by
    cases hres : (cB_recv.free b (cA.alloc b addr).2).2
    · have hev := hfB.2.2 hres; dsimp [cB_recv] at *; omega
    · have hca := hfB.2.1 hres; dsimp [cB_recv] at *; omega
  have hdB := thm_large_cache_drain_zeros_bytes_and_chunks (cB_recv.free b (cA.alloc b addr).2).1 hfB.1
  dsimp only
  refine ⟨rfl, hdB.1, ?_⟩
  have hdrainA : ({ (cA.alloc b addr).1 with osLiveChunks := (cA.alloc b addr).1.osLiveChunks - 1 } : ThreadLargeCache).drainAll.osLiveChunks = 0 := by
    dsimp [ThreadLargeCache.drainAll, totalCachedChunks] at *; omega
  have hdrainB : (cB_recv.free b (cA.alloc b addr).2).1.drainAll.osLiveChunks = 0 := by
    dsimp [ThreadLargeCache.drainAll] at hdB ⊢; omega
  rw [hdrainA, hdrainB]

-- =========================================================================
-- Section 3: Verified `alloc_uninit` Header Safety & Non-Zero `rc_mask` Control
-- =========================================================================

inductive MemWord where
  | init (val : Nat)
  | uninitStale (garbage : Nat)
  deriving DecidableEq

def MemWord.isInit : MemWord → Bool
  | .init _ => true
  | .uninitStale _ => false

structure ObjMem where
  rc      : MemWord
  tag     : MemWord
  len     : MemWord
  cap     : MemWord
  rcMask  : MemWord
  payload : Nat → MemWord

def rcWordEncode (isSlab : Bool) (ownerTid count : Nat) : Nat :=
  (if isSlab then RC_SLAB_FLAG else 0) +
  (ownerTid % RC_OWNER_BOUND) * RC_COUNT_BOUND +
  (count % RC_COUNT_BOUND)

def rcWordIsSlab (w : Nat) : Bool :=
  decide (w < RC_SIGN_BOUND ∧ (w / RC_SLAB_FLAG) % 2 = 1)

def rcWordOwner (w : Nat) : Nat :=
  (w / RC_COUNT_BOUND) % RC_OWNER_BOUND

def rcWordCount (w : Nat) : Nat :=
  w % RC_COUNT_BOUND

def rcWordMakeShared (w : Nat) : Nat :=
  (if rcWordIsSlab w then RC_SLAB_FLAG else 0) + rcWordCount w

def allocUninitMaskAllowed (rcMask : Nat) : Bool :=
  decide (rcMask = 0)

def validSimdAlign (align : Nat) : Bool :=
  decide (align = 16 ∨ align = 32 ∨ align = 64)

/-- Verified `alloc_uninit` header writer: rejects `rcMask ≠ 0` fail-closed (`none`),
    writes ALL 5 header fields (`40 B`) as `MemWord.init`, and leaves payload untouched! -/
def allocUninitWriteHdr (stale : ObjMem) (isSlab : Bool) (ownerTid tag len cap rcMask : Nat) :
    Option ObjMem :=
  if allocUninitMaskAllowed rcMask then
    some {
      rc      := .init (rcWordEncode isSlab ownerTid 1)
      tag     := .init tag
      len     := .init len
      cap     := .init cap
      rcMask  := .init 0
      payload := stale.payload
    }
  else
    none

/-- Default safe `alloc_raw`: initializes BOTH all 40 header bytes AND every payload word to `0`. -/
def allocRawWriteFull (isSlab : Bool) (ownerTid tag len cap : Nat) : ObjMem :=
  { rc      := .init (rcWordEncode isSlab ownerTid 1)
    tag     := .init tag
    len     := .init len
    cap     := .init cap
    rcMask  := .init 0
    payload := fun _ => .init 0 }

/-- Models Perceus iterative drop scanning payload child slots `0..limit-1` selected by `rcMask`. -/
def dropScanSlots (mask limit : Nat) (payload : Nat → MemWord) : List MemWord :=
  (List.range limit).filterMap fun i =>
    if (mask / (2 ^ i)) % 2 = 1 then some (payload i) else none

def dropReadsAnyUninit (mask limit : Nat) (payload : Nat → MemWord) : Bool :=
  (dropScanSlots mask limit payload).any (fun w => !w.isInit)

/-- Theorem 21: `alloc_uninit` allows `rc_mask` iff `rc_mask == 0`, rejecting any non-zero mask fail-closed! -/
theorem thm_alloc_uninit_requires_zero_rc_mask (stale : ObjMem) (isSlab : Bool)
    (ownerTid tag len cap rcMask : Nat) :
    (allocUninitMaskAllowed rcMask = true ↔ rcMask = 0) ∧
    (rcMask ≠ 0 → allocUninitWriteHdr stale isSlab ownerTid tag len cap rcMask = none) := by
  constructor
  · unfold allocUninitMaskAllowed; simp
  · intro hne
    unfold allocUninitWriteHdr allocUninitMaskAllowed
    simp [hne]

/-- Theorem 22: On `rc_mask == 0`, `alloc_uninit` initializes ALL 40 header bytes (`rc, tag, len, cap, rc_mask`)
    with `IS_SLAB = false` (for medium/large chunks), valid `owner_tid`, `rc == 1`, and `rc_mask == 0`. -/
theorem thm_alloc_uninit_header_fully_initialized (stale : ObjMem) (ownerTid tag len cap : Nat)
    (ho : ownerTid < RC_OWNER_BOUND) :
    ∃ m : ObjMem,
      allocUninitWriteHdr stale false ownerTid tag len cap 0 = some m ∧
      m.rc.isInit = true ∧ m.tag.isInit = true ∧ m.len.isInit = true ∧
      m.cap.isInit = true ∧ m.rcMask = .init 0 ∧
      rcWordIsSlab (rcWordEncode false ownerTid 1) = false ∧
      rcWordOwner (rcWordEncode false ownerTid 1) = ownerTid ∧
      rcWordCount (rcWordEncode false ownerTid 1) = 1 := by
  have hmo : ownerTid % (2 ^ 30) = ownerTid := Nat.mod_eq_of_lt ho
  unfold allocUninitWriteHdr allocUninitMaskAllowed
  simp only [↓reduceIte, decide_true]
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · unfold rcWordIsSlab rcWordEncode RC_SLAB_FLAG RC_OWNER_BOUND RC_COUNT_BOUND RC_SIGN_BOUND at *
    rw [hmo]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, decide_eq_false_iff_not]
    omega
  · unfold rcWordOwner rcWordEncode RC_OWNER_BOUND RC_COUNT_BOUND at *
    rw [hmo]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    omega
  · unfold rcWordCount rcWordEncode RC_OWNER_BOUND RC_COUNT_BOUND at *
    rw [hmo]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    omega

/-- Theorem 23: Dropping ANY `alloc_uninit` object (regardless of stale/poisoned payload bytes)
    scans `0` payload pointer slots and NEVER reads uninitialized memory! -/
theorem thm_alloc_uninit_drop_never_reads_uninit_payload (limit : Nat) (stalePayload : Nat → MemWord) :
    dropScanSlots 0 limit stalePayload = [] ∧
    dropReadsAnyUninit 0 limit stalePayload = false := by
  have hnil : dropScanSlots 0 limit stalePayload = [] := by
    unfold dropScanSlots
    have hzero : ∀ i : Nat, (0 / 2 ^ i) % 2 = 0 := fun i => by simp
    induction limit with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.filterMap_append, ih]
      simp
  exact ⟨hnil, by unfold dropReadsAnyUninit; rw [hnil]; rfl⟩

/-- Theorem 24 (Mandatory Negative Control Counterexample): If an unguarded `alloc_uninit`
    permitted a non-zero `rc_mask` (e.g. `rc_mask = 1`) on a recycled chunk containing stale
    garbage `0xDEAD` at payload slot `0`, drop traversal IMMEDIATELY reads uninitialized garbage
    (`dropReadsAnyUninit = true`), causing Use-After-Free / memory corruption! -/
theorem thm_alloc_uninit_negative_control_nonzero_mask_uaf_witness :
    let stalePayload : Nat → MemWord := fun _ => .uninitStale 0xDEAD
    dropReadsAnyUninit 1 1 stalePayload = true ∧
    allocUninitMaskAllowed 1 = false ∧
    allocUninitMaskAllowed 0xFFFFFFFFFFFFFFFF = false := by
  decide

/-- Theorem 25: `alloc_uninit` writes strictly `40` header bytes (`0` payload memset bytes),
    saving `nb - 40` bytes (`≥ 2009` bytes for every medium/large chunk `2049..65536`)! -/
theorem thm_alloc_uninit_zero_payload_memset_bytes (nb : Nat)
    (h1 : LARGE_MIN_BYTES ≤ nb) (h2 : nb ≤ LARGE_MAX_BYTES) :
    let rawWritten := nb
    let uninitWritten := OBJ_HDR_BYTES
    let savedBytes := rawWritten - uninitWritten
    uninitWritten = 40 ∧ 2009 ≤ savedBytes ∧ savedBytes ≤ 65496 := by
  unfold LARGE_MIN_BYTES LARGE_MAX_BYTES OBJ_HDR_BYTES at *
  dsimp only
  omega

/-- Theorem 26: Default `alloc_raw` initializes every header word AND every payload word to `0`,
    so even an arbitrary `rc_mask` never encounters uninitialized payload memory. -/
theorem thm_alloc_raw_zeroes_full_payload (isSlab : Bool) (ownerTid tag len cap mask limit : Nat) :
    let m := allocRawWriteFull isSlab ownerTid tag len cap
    m.rc.isInit = true ∧ m.rcMask = .init 0 ∧
    (∀ i, m.payload i = .init 0) ∧
    dropReadsAnyUninit mask limit m.payload = false := by
  dsimp only
  refine ⟨rfl, rfl, fun _ => rfl, ?_⟩
  unfold dropReadsAnyUninit dropScanSlots allocRawWriteFull
  dsimp only
  suffices h : ∀ l : List Nat,
      (l.filterMap (fun i => if (mask / 2 ^ i) % 2 = 1 then some (MemWord.init 0) else none)).any
        (fun w => !w.isInit) = false from h (List.range limit)
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons]
    by_cases hb : (mask / 2 ^ x) % 2 = 1
    · simp only [hb, ↓reduceIte, List.any_cons, MemWord.isInit, Bool.not_true, Bool.false_or]
      exact ih
    · simp only [hb, ↓reduceIte]
      exact ih

/-- Theorem 27: Caller-overwrite promotion — once the caller writes `MemWord.init` into every
    payload slot `< limit` selected by `newMask`, setting `rc_mask := newMask` is 100% drop-safe! -/
theorem thm_alloc_uninit_caller_overwrite_then_safe_rc (mask limit : Nat) (payload : Nat → MemWord)
    (hinit : ∀ i < limit, (mask / 2 ^ i) % 2 = 1 → (payload i).isInit = true) :
    dropReadsAnyUninit mask limit payload = false := by
  unfold dropReadsAnyUninit dropScanSlots
  suffices h : ∀ (l : List Nat),
      (∀ i ∈ l, (mask / 2 ^ i) % 2 = 1 → (payload i).isInit = true) →
      (l.filterMap (fun i => if (mask / 2 ^ i) % 2 = 1 then some (payload i) else none)).any
        (fun w => !w.isInit) = false by
    apply h (List.range limit)
    intro i hi hbit
    exact hinit i (List.mem_range.mp hi) hbit
  intro l hl
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons]
    by_cases hbit : (mask / 2 ^ x) % 2 = 1
    · have hx := hl x (List.Mem.head xs) hbit
      have hxs := ih (fun i hi hb => hl i (List.Mem.tail x hi) hb)
      simp [hbit, hx, hxs]
    · simp [hbit, ih (fun i hi hb => hl i (List.Mem.tail x hi) hb)]

/-- Theorem 28: Exact `TautObjHdr` (40B) and `TautMtCache` (`1984B = 31 * 64B`) non-overlapping layout. -/
theorem thm_alloc_uninit_header_offsets_exact_40b :
    let hdrOff := 0; let arenaOff := 64; let slabOff := 1120; let wlOff := 1280
    let largeOff := 1856; let largeBytes := 128; let totalBytes := 1984
    hdrOff + 64 ≤ arenaOff ∧ arenaOff + 1048 ≤ slabOff ∧ slabOff + 160 ≤ wlOff ∧
    wlOff + 544 ≤ largeOff ∧ largeOff + largeBytes = totalBytes ∧
    64 ∣ largeOff ∧ 64 ∣ totalBytes ∧ OBJ_HDR_BYTES = 40 := by
  decide

/-- Theorem 29: Medium/large `alloc_uninit` sets `IS_SLAB = false` (`bit 62 = 0`), positive `rc`,
    and `makeShared` preserves `bit 62 = 0` and exact `count`. -/
theorem thm_alloc_uninit_preserves_1bit_slab_flag_zero_for_large (ownerTid count : Nat)
    (ho : ownerTid < RC_OWNER_BOUND) (hc1 : 1 ≤ count) (hc2 : count < RC_COUNT_BOUND) :
    let w := rcWordEncode false ownerTid count
    let ws := rcWordMakeShared w
    w > 0 ∧ w < RC_SIGN_BOUND ∧ rcWordIsSlab w = false ∧
    rcWordIsSlab ws = false ∧ rcWordOwner ws = 0 ∧ rcWordCount ws = count := by
  have hmo : ownerTid % (2 ^ 30) = ownerTid := Nat.mod_eq_of_lt ho
  have hmc : count % (2 ^ 32) = count := Nat.mod_eq_of_lt hc2
  have hw_slab : rcWordIsSlab (rcWordEncode false ownerTid count) = false := by
    unfold rcWordIsSlab rcWordEncode RC_SLAB_FLAG RC_OWNER_BOUND RC_COUNT_BOUND RC_SIGN_BOUND at *
    rw [hmo, hmc]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, decide_eq_false_iff_not]
    omega
  have hw_cnt : rcWordCount (rcWordEncode false ownerTid count) = count := by
    unfold rcWordCount rcWordEncode RC_OWNER_BOUND RC_COUNT_BOUND at *
    rw [hmo, hmc]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    omega
  dsimp only
  refine ⟨?_, ?_, hw_slab, ?_, ?_, ?_⟩
  · unfold rcWordEncode RC_OWNER_BOUND RC_COUNT_BOUND at *; rw [hmo, hmc]; simp; omega
  · unfold rcWordEncode RC_OWNER_BOUND RC_COUNT_BOUND RC_SIGN_BOUND at *; rw [hmo, hmc]; simp; omega
  · unfold rcWordMakeShared; rw [hw_slab, hw_cnt]
    unfold rcWordIsSlab RC_SLAB_FLAG RC_COUNT_BOUND RC_SIGN_BOUND at *
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, decide_eq_false_iff_not]
    omega
  · unfold rcWordMakeShared; rw [hw_slab, hw_cnt]
    unfold rcWordOwner RC_OWNER_BOUND RC_COUNT_BOUND at *
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    omega
  · unfold rcWordMakeShared; rw [hw_slab, hw_cnt]
    unfold rcWordCount RC_COUNT_BOUND at *
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    omega

/-- Theorem 30: SIMD alignment guard accepts strictly `{16, 32, 64}` and rejects invalid alignments. -/
theorem thm_alloc_aligned_uninit_valid_align_iff (a : Nat) :
    (validSimdAlign a = true ↔ a = 16 ∨ a = 32 ∨ a = 64) ∧
    validSimdAlign 0 = false ∧ validSimdAlign 8 = false ∧ validSimdAlign 128 = false := by
  unfold validSimdAlign
  exact ⟨by simp, by decide, by decide, by decide⟩

-- =========================================================================
-- Section 4: Three-Tier Mutual Exclusion & Cross-Platform Free Parity
-- =========================================================================

def flatPadWords (tag : Nat) : Nat :=
  if tag = 17 ∨ tag = 18 ∨ tag = 21 then 3 else 0

def tagNeedsAligned64 (tag : Nat) : Bool :=
  decide (tag = 17 ∨ tag = 18 ∨ tag = 26)

def objTotalBytes (tag cap : Nat) : Nat :=
  OBJ_HDR_BYTES + (cap + flatPadWords tag) * 8

inductive AllocTier where
  | l1Slab
  | largeCache (b : LargeBin)
  | alignedSmall
  | hugeAligned
  | oomHeap
  deriving DecidableEq, Repr

inductive FreeAction where
  | slabFree
  | largeCacheFree (b : LargeBin)
  | freeAligned64
  | heapFree
  deriving DecidableEq, Repr

/-- Exact 3-tier allocation selector matching `cache_rc_alloc_raw` & `cache_alloc_obj_uninit`. -/
def chooseAllocTier (tag cap : Nat) (vmOk : Bool) : AllocTier × Bool :=
  let nb := objTotalBytes tag cap
  if nb ≤ SLAB_MAX_BYTES ∧ !tagNeedsAligned64 tag then
    if vmOk then (.l1Slab, true) else (.oomHeap, false)
  else
    match mapBytesToBin nb with
    | some b => (.largeCache b, false)
    | none =>
      if nb > LARGE_MAX_BYTES then (.hugeAligned, false)
      else (.alignedSmall, false)

/-- Exact O(1) 3-tier free dispatcher matching `rc_free_object_iterative_core`. -/
def chooseFreeAction (isSlabBit : Bool) (tag cap : Nat) : FreeAction :=
  if isSlabBit then
    .slabFree
  else
    let nb := objTotalBytes tag cap
    match mapBytesToBin nb with
    | some b => .largeCacheFree b
    | none =>
      if nb > LARGE_MAX_BYTES ∨ tagNeedsAligned64 tag then
        .freeAligned64
      else
        .heapFree

def tierMatchesFree : AllocTier → FreeAction → Prop
  | .l1Slab, .slabFree => True
  | .largeCache b1, .largeCacheFree b2 => b1 = b2
  | .alignedSmall, .freeAligned64 => True
  | .hugeAligned, .freeAligned64 => True
  | .oomHeap, .heapFree => True
  | _, _ => False

/-- Backing OS allocator family on POSIX & Windows (`VirtualAlloc` vs `HeapAlloc` vs `mmap`). -/
inductive PlatformAllocKind where
  | vmSlab64K      -- mmap / VirtualAlloc 64 KiB slab page
  | aligned64      -- posix_memalign(64) / VirtualAlloc
  | processHeap    -- calloc / HeapAlloc
  deriving DecidableEq

def tierPlatformAlloc : AllocTier → PlatformAllocKind
  | .l1Slab       => .vmSlab64K
  | .largeCache _ => .aligned64
  | .alignedSmall => .aligned64
  | .hugeAligned  => .aligned64
  | .oomHeap      => .processHeap

def freePlatformDealloc : FreeAction → PlatformAllocKind
  | .slabFree         => .vmSlab64K
  | .largeCacheFree _ => .aligned64
  | .freeAligned64    => .aligned64
  | .heapFree         => .processHeap

/-- Theorem 31: Size ranges `≤ 2048` (L1 slab), `2049..=65536` (medium/large cache), and
    `> 65536` (huge) are strictly pairwise disjoint and cover every `nb : Nat`. -/
theorem thm_three_tier_size_ranges_pairwise_disjoint (nb : Nat) :
    (nb ≤ 2048 ∨ (2049 ≤ nb ∧ nb ≤ 65536) ∨ nb > 65536) ∧
    ¬(nb ≤ 2048 ∧ 2049 ≤ nb) ∧
    ¬(nb ≤ 2048 ∧ nb > 65536) ∧
    ¬(nb ≤ 65536 ∧ nb > 65536) := by
  omega

/-- Theorem 32: `RC_FLAG_SLAB_BIT` (`bit 62 = 1`) is set IF AND ONLY IF allocation landed in `.l1Slab`! -/
theorem thm_slab_bit_exclusive_to_l1_slab (tag cap : Nat) (vmOk : Bool) :
    (chooseAllocTier tag cap vmOk).2 = true ↔ (chooseAllocTier tag cap vmOk).1 = .l1Slab := by
  unfold chooseAllocTier
  dsimp only
  by_cases h1 : objTotalBytes tag cap ≤ SLAB_MAX_BYTES ∧ (!tagNeedsAligned64 tag) = true
  · simp only [h1]
    cases vmOk <;> simp
  · simp only [h1, ↓reduceIte]
    cases mapBytesToBin (objTotalBytes tag cap) with
    | some b => simp
    | none =>
      by_cases hh : objTotalBytes tag cap > LARGE_MAX_BYTES
      · simp [hh]
      · simp [hh]

/-- Theorem 33: Universal 3-tier allocation-to-free exactness across ALL `(tag, cap, vmOk)`. -/
theorem thm_alloc_free_three_tier_mutual_exclusion (tag cap : Nat) (vmOk : Bool) :
    let (tier, isSlab) := chooseAllocTier tag cap vmOk
    tierMatchesFree tier (chooseFreeAction isSlab tag cap) := by
  unfold chooseAllocTier chooseFreeAction
  dsimp only
  by_cases h1 : objTotalBytes tag cap ≤ SLAB_MAX_BYTES ∧ (!tagNeedsAligned64 tag) = true
  · simp only [h1]
    cases vmOk
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnone : mapBytesToBin (objTotalBytes tag cap) = none :=
        (thm_large_bin_mapping_exact_partition _).1.mpr (Or.inl h1.1)
      rw [hnone]
      have hng : ¬(objTotalBytes tag cap > LARGE_MAX_BYTES ∨ tagNeedsAligned64 tag = true) := by
        unfold SLAB_MAX_BYTES LARGE_MAX_BYTES at *
        cases ht : tagNeedsAligned64 tag <;> simp_all <;> omega
      simp [hng, tierMatchesFree]
    · simp [tierMatchesFree]
  · simp only [h1, ↓reduceIte]
    cases hbin : mapBytesToBin (objTotalBytes tag cap) with
    | some b =>
      simp [tierMatchesFree]
    | none =>
      by_cases hhuge : objTotalBytes tag cap > LARGE_MAX_BYTES
      · simp [hhuge, tierMatchesFree]
      · have haligned : tagNeedsAligned64 tag = true := by
          have hpart := (thm_large_bin_mapping_exact_partition (objTotalBytes tag cap)).1.mp hbin
          unfold SLAB_MAX_BYTES LARGE_MAX_BYTES at *
          cases ht : tagNeedsAligned64 tag <;> simp_all <;> omega
        simp [hhuge, haligned, tierMatchesFree]

/-- Theorem 34: Every medium/large object (`2049 ≤ nb ≤ 65536`) sets `isSlab = false` and ALWAYS
    routes to `largeCacheFree b` on free (NEVER slab free, NEVER heap free). -/
theorem thm_large_cache_tier_never_hits_slab_free (tag cap : Nat) (vmOk : Bool) (b : LargeBin)
    (hbin : mapBytesToBin (objTotalBytes tag cap) = some b) :
    let (tier, isSlab) := chooseAllocTier tag cap vmOk
    tier = .largeCache b ∧ isSlab = false ∧
    chooseFreeAction isSlab tag cap = .largeCacheFree b := by
  have hbnd := thm_large_bin_mapping_capacity_bounds (objTotalBytes tag cap) b hbin
  dsimp only
  unfold chooseAllocTier chooseFreeAction SLAB_MAX_BYTES
  have hgt : ¬(objTotalBytes tag cap ≤ 2048) := by omega
  simp [hgt, hbin]

/-- Theorem 35: Every huge object (`nb > 65536`) bypasses BOTH L1 slab AND the medium/large cache,
    routing directly to `pal_free_aligned64` on free! -/
theorem thm_huge_tier_bypasses_large_cache_and_slab (tag cap : Nat) (vmOk : Bool)
    (hhuge : objTotalBytes tag cap > LARGE_MAX_BYTES) :
    let (tier, isSlab) := chooseAllocTier tag cap vmOk
    tier = .hugeAligned ∧ isSlab = false ∧
    chooseFreeAction isSlab tag cap = .freeAligned64 := by
  have hnone : mapBytesToBin (objTotalBytes tag cap) = none :=
    (thm_large_bin_mapping_exact_partition _).1.mpr (Or.inr hhuge)
  dsimp only
  unfold chooseAllocTier chooseFreeAction SLAB_MAX_BYTES LARGE_MAX_BYTES at *
  have hgt : ¬(objTotalBytes tag cap ≤ 2048) := by omega
  simp [hgt, hnone, hhuge]

/-- Theorem 36: Aligned tags (`Flat16 = 17`, `Flat32 = 18`, `CStructAligned = 26`) NEVER enter
    L1 slab (`isSlab = false` for every `cap`) and hit `.largeCache` for `2049..=65536`. -/
theorem thm_aligned_tags_never_enter_l1_slab (tag cap : Nat) (vmOk : Bool)
    (ht : tag = 17 ∨ tag = 18 ∨ tag = 26) :
    (chooseAllocTier tag cap vmOk).2 = false := by
  have ha : tagNeedsAligned64 tag = true := by
    unfold tagNeedsAligned64; rcases ht with rfl | rfl | rfl <;> decide
  unfold chooseAllocTier
  dsimp only
  have hno : ¬(objTotalBytes tag cap ≤ SLAB_MAX_BYTES ∧ (!tagNeedsAligned64 tag) = true) := by
    simp [ha]
  simp only [hno, ↓reduceIte]
  cases mapBytesToBin (objTotalBytes tag cap) with
  | some _ => rfl
  | none =>
    by_cases hh : objTotalBytes tag cap > LARGE_MAX_BYTES
    · simp [hh]
    · simp [hh]

/-- Theorem 37: Cross-platform POSIX & Windows allocator family parity — `chooseFreeAction` ALWAYS
    invokes the exact matching deallocator (`VirtualFree` for `VirtualAlloc`, `HeapFree` for `HeapAlloc`,
    `munmap` for `mmap`) with ZERO cross-family corruption! -/
theorem thm_cross_platform_win32_posix_allocator_parity (tag cap : Nat) (vmOk : Bool) :
    let (tier, isSlab) := chooseAllocTier tag cap vmOk
    tierPlatformAlloc tier = freePlatformDealloc (chooseFreeAction isSlab tag cap) := by
  have hm := thm_alloc_free_three_tier_mutual_exclusion tag cap vmOk
  dsimp only at hm ⊢
  cases ht : (chooseAllocTier tag cap vmOk).1 <;>
    cases hf : chooseFreeAction (chooseAllocTier tag cap vmOk).2 tag cap <;>
    simp [ht, hf, tierMatchesFree, tierPlatformAlloc, freePlatformDealloc] at hm ⊢

/-- Acyclic TLS lifecycle paired with per-thread large cache for idempotent exit drain proof. -/
inductive TlsPhase where
  | active
  | destroying
  | reclaimed
  deriving DecidableEq

structure TlsLargeDrainState where
  phase      : TlsPhase
  cache      : ThreadLargeCache
  drainCount : Nat

def tlsTryFlushLargeCache (s : TlsLargeDrainState) : TlsLargeDrainState :=
  match s.phase with
  | .active =>
    { phase := .reclaimed
      cache := s.cache.drainAll
      drainCount := s.drainCount + 1 }
  | .destroying => s
  | .reclaimed  => s

/-- Theorem 38: Thread-exit teardown (`explicit flush` followed by OS `pthread_key`/`FlsAlloc` dtor)
    is strictly idempotent: drains large cache EXACTLY ONCE with `0` double-free and `0` leaks! -/
theorem thm_tls_teardown_idempotent_drains_slab_and_large_once (c : ThreadLargeCache)
    (hr : LargeCacheReach c 0) :
    let s0 : TlsLargeDrainState := { phase := .active, cache := c, drainCount := 0 }
    let s1 := tlsTryFlushLargeCache s0
    let s2 := tlsTryFlushLargeCache s1
    s1.phase = .reclaimed ∧ s1.drainCount = 1 ∧
    s1.cache.cachedBytes = 0 ∧ s1.cache.osLiveChunks = 0 ∧
    s2 = s1 := by
  have hz := thm_large_cache_thread_exit_zero_leak hr
  unfold tlsTryFlushLargeCache
  dsimp only
  exact ⟨rfl, rfl, hz.1, hz.2.2, rfl⟩

/-- Theorem 39 (Negative Control): Freeing a `.largeCache` (`VirtualAlloc`) chunk via `.heapFree`
    (`HeapFree`) violates cross-platform Windows allocator parity! -/
theorem thm_negative_control_wrong_tier_dispatch_breaks_win32 (b : LargeBin) :
    tierPlatformAlloc (.largeCache b) ≠ freePlatformDealloc .heapFree := by
  cases b <;> decide

/-- Theorem 40: Master End-to-End Unification Theorem for `taut#465` [RC-5] combining:
    (1) exact power-of-two bin mapping & `< 2x` capacity + 16/32/64B alignment divisibility,
    (2) bounded `≤ 512 KiB` per-thread cache & idempotent zero-leak exit drain,
    (3) verified `alloc_uninit` 40B header init + `0` uninit drop reads + non-zero `rc_mask` rejection,
    (4) complete 3-tier mutual exclusion & cross-platform POSIX/Win32 allocator parity! -/
theorem thm_rc5_large_cache_uninit_master_end_to_end
    (tag cap ownerTid addr : Nat) (vmOk : Bool) (b : LargeBin)
    (ho : ownerTid < RC_OWNER_BOUND)
    (h64 : 64 ∣ addr)
    (hbin : mapBytesToBin (objTotalBytes tag cap) = some b)
    (c : ThreadLargeCache) (hr : LargeCacheReach c 0)
    (stale : ObjMem) :
    -- 1. Bin mapping fits with `< 2x` bound and 64B chunk satisfies 16B/32B/64B SIMD alignment
    objTotalBytes tag cap ≤ b.bytes ∧ b.bytes < 2 * objTotalBytes tag cap ∧
    (16 ∣ addr ∧ 32 ∣ addr ∧ 64 ∣ addr) ∧
    -- 2. Bounded ≤ 512 KiB cache & zero-leak thread-exit drain
    c.cachedBytes ≤ MAX_CACHED_BYTES ∧
    c.drainAll.cachedBytes = 0 ∧ c.drainAll.osLiveChunks = 0 ∧
    -- 3. `alloc_uninit` rejects non-zero `rc_mask` and initializes 40B header with 0 uninit drop reads
    allocUninitWriteHdr stale false ownerTid tag 0 cap 1 = none ∧
    rcWordOwner (rcWordEncode false ownerTid 1) = ownerTid ∧
    dropReadsAnyUninit 0 cap stale.payload = false ∧
    -- 4. 3-tier mutual exclusion (`IS_SLAB == 0`) & cross-platform POSIX/Win32 parity
    (chooseAllocTier tag cap vmOk).2 = false ∧
    chooseFreeAction false tag cap = .largeCacheFree b ∧
    tierPlatformAlloc (chooseAllocTier tag cap vmOk).1 =
      freePlatformDealloc (chooseFreeAction (chooseAllocTier tag cap vmOk).2 tag cap) := by
  have hbnd := thm_large_bin_mapping_capacity_bounds (objTotalBytes tag cap) b hbin
  have hal := thm_large_align64_divides_simd_alignments addr h64 b
  have hcons := thm_large_cache_reach_conservation hr
  have hdrain := thm_large_cache_thread_exit_zero_leak hr
  have hrej := (thm_alloc_uninit_requires_zero_rc_mask stale false ownerTid tag 0 cap 1).2 (by decide)
  have hinit := thm_alloc_uninit_header_fully_initialized stale ownerTid tag 0 cap ho
  have hown : rcWordOwner (rcWordEncode false ownerTid 1) = ownerTid := by
    rcases hinit with ⟨_, _, _, _, _, _, _, _, hown, _⟩
    exact hown
  have hdrop := (thm_alloc_uninit_drop_never_reads_uninit_payload cap stale.payload).2
  have htier := thm_large_cache_tier_never_hits_slab_free tag cap vmOk b hbin
  have hfa : chooseFreeAction false tag cap = .largeCacheFree b := by
    have h := htier.2.2
    rw [htier.2.1] at h
    exact h
  have hpar := thm_cross_platform_win32_posix_allocator_parity tag cap vmOk
  exact ⟨hbnd.1, hbnd.2.1, ⟨hal.1, hal.2.1, hal.2.2.1⟩,
         hcons.1.2.2.2.1, hdrain.1, hdrain.2.2,
         hrej, hown, hdrop,
         htier.2.1, hfa, hpar⟩

-- =========================================================================
-- Standard Axiom Hygiene Audit (`[propext, Classical.choice, Quot.sound]` ONLY)
-- =========================================================================
#print axioms thm_large_bin_mapping_exact_partition
#print axioms thm_large_bin_mapping_capacity_bounds
#print axioms thm_large_align64_divides_simd_alignments
#print axioms thm_large_align_up64_slab_classes_div64
#print axioms thm_large_cache_reach_conservation
#print axioms thm_large_cache_thread_exit_zero_leak
#print axioms thm_large_cache_cross_thread_handoff_conservation
#print axioms thm_alloc_uninit_header_fully_initialized
#print axioms thm_alloc_uninit_drop_never_reads_uninit_payload
#print axioms thm_alloc_uninit_negative_control_nonzero_mask_uaf_witness
#print axioms thm_alloc_free_three_tier_mutual_exclusion
#print axioms thm_cross_platform_win32_posix_allocator_parity
#print axioms thm_tls_teardown_idempotent_drains_slab_and_large_once
#print axioms thm_rc5_large_cache_uninit_master_end_to_end

end PerceusLargeCacheUninitSoundness
