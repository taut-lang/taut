import TautSpecDefs

open tile_ir

/-!
# Taut Pure-Taut GPU Tile & Arena Metatheory (`packages/taut-gpu/proofs/lean4/GpuTileMetatheory.lean`)

Machine-checked Lean 4 (`v4.36.0`, zero Mathlib, `0 sorry`, standard axioms only) soundness
proofs bridging directly to the 10 `@verify.pin` pure spec kernels exported verbatim from
`packages/taut-gpu/tile/tile_ir.taut` into `TautSpecDefs.lean`:

1. `thm_tile_ceil_div_covers`: Grid ceiling division covers all `n` elements (`tile_ceil_div n d * d >= n`) without underflow.
2. `thm_tile_align_up_256_sound`: GPU arena 256-byte alignment is monotonic (`>= bytes`) and exact (`% 256 = 0`).
3. `thm_tile_workgroup_threads_valid`: 3D workgroup product lies strictly inside `[1, 1024]`.
4. `thm_tile_smem_stride_bank_free`: Bank-conflict-free shared-memory row stride dominates `tile_k` and preserves alignment.
5. `thm_tile_smem_bytes_safe`: Shared-memory byte product never overflows 64-bit signed integers and respects hardware budget `limit`.
6. `thm_tile_elem_offset_in_bounds`: 2D row-major linear offset `row * cols + col` stays strictly inside `[0, rows * cols)`.
7. `thm_tile_partition_disjoint`: Distinct workgroups (`g1 ≠ g2`) writing disjoint tile slices never race/alias.
8. `thm_tile_barrier_uniform_safe`: Workgroup barriers only execute at uniform control-flow depth `0`.
9. `thm_tile_head_width_divides`: GQA head width always lies in `[1, kv_dim]` and cleanly divides `kv_dim`.
10. `thm_tile_arena_intervals_disjoint`: Best-Fit GPU arena buffer intervals are symmetric and share zero live stage `s`.
-/

namespace GpuTileMetatheory

-- =========================================================================
-- 1. Grid Ceiling Division Coverage (`tile_ceil_div`)
-- =========================================================================

theorem thm_tile_ceil_div_covers (n d : Int)
    (hn : 0 ≤ n) (hd : 1 ≤ d) :
    0 ≤ tile_ceil_div n d ∧ tile_ceil_div n d * d ≥ n ∧ tile_ceil_div n d * d < n + d := by
  unfold tile_ceil_div
  have h1 : 0 ≤ n + d - 1 := by omega
  have hpos : 0 < d := by omega
  have hq0 : 0 ≤ (n + d - 1) / d := Int.ediv_nonneg h1 (by omega)
  have hmod_lt : (n + d - 1) % d < d := Int.emod_lt_of_pos (n + d - 1) hpos
  have hmod_ge : 0 ≤ (n + d - 1) % d := Int.emod_nonneg (n + d - 1) (by omega)
  have hdecomp : ((n + d - 1) / d) * d + (n + d - 1) % d = n + d - 1 := Int.ediv_mul_add_emod (n + d - 1) d
  omega

-- =========================================================================
-- 2. 256-Byte GPU Arena Alignment (`tile_align_up_256`)
-- =========================================================================

theorem thm_tile_align_up_256_sound (bytes : Int)
    (_hb : 0 ≤ bytes ∧ bytes ≤ 1073741824) :
    tile_align_up_256 bytes ≥ bytes ∧ tile_align_up_256 bytes % 256 = 0 := by
  unfold tile_align_up_256
  split
  · omega
  · omega

-- =========================================================================
-- 3. 3D Workgroup Thread Limit (`tile_workgroup_threads_valid`)
-- =========================================================================

theorem thm_tile_workgroup_threads_valid (tx ty tz : Int) :
    tile_workgroup_threads_valid tx ty tz = true →
    1 ≤ tx ∧ 1 ≤ ty ∧ 1 ≤ tz ∧ 1 ≤ tx * ty * tz ∧ tx * ty * tz ≤ 1024 := by
  intro h
  unfold tile_workgroup_threads_valid at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨htx1, hty1⟩, htz1⟩, _⟩, _⟩, _⟩, _⟩, hprod⟩
  have hxy0 : 1 * ty ≤ tx * ty := Int.mul_le_mul_of_nonneg_right htx1 (by omega)
  have hxy : 1 ≤ tx * ty := by omega
  have hxyz0 : 1 * tz ≤ (tx * ty) * tz := Int.mul_le_mul_of_nonneg_right hxy (by omega)
  have hxyz : 1 ≤ tx * ty * tz := by omega
  exact ⟨htx1, hty1, htz1, hxyz, hprod⟩

-- =========================================================================
-- 4. Bank-Conflict-Free Shared-Memory Row Stride (`tile_smem_stride_bank_free`)
-- =========================================================================

theorem thm_tile_smem_stride_bank_free (tile_k pad : Int)
    (hk : 1 ≤ tile_k ∧ tile_k ≤ 2048)
    (hp : 0 ≤ pad ∧ pad ≤ 64) :
    tile_smem_stride_bank_free tile_k pad ≥ tile_k ∧
    tile_smem_stride_bank_free tile_k pad = tile_k + pad ∧
    tile_smem_stride_bank_free tile_k pad ≤ 2112 := by
  unfold tile_smem_stride_bank_free
  omega

-- =========================================================================
-- 5. Shared-Memory Capacity & Non-Overflow (`tile_smem_bytes_safe`)
-- =========================================================================

theorem thm_tile_smem_bytes_safe (rows stride elem_bytes limit : Int)
    (hr : 0 ≤ rows ∧ rows ≤ 4096)
    (hs : 0 ≤ stride ∧ stride ≤ 4096)
    (he : 1 ≤ elem_bytes ∧ elem_bytes ≤ 8)
    (hl : 0 ≤ limit ∧ limit ≤ 1048576) :
    tile_smem_bytes_safe rows stride elem_bytes limit = true →
    0 ≤ rows * stride * elem_bytes ∧ rows * stride * elem_bytes ≤ limit ∧
    rows * stride * elem_bytes ≤ 134217728 := by
  intro h
  unfold tile_smem_bytes_safe at h
  simp only [decide_eq_true_eq] at h
  have hrs : 0 ≤ rows * stride := Int.mul_nonneg hr.1 hs.1
  have hnn : 0 ≤ rows * stride * elem_bytes := Int.mul_nonneg hrs (by omega)
  omega

-- =========================================================================
-- 6. 2D Row-Major Element Offset Bounds (`tile_elem_offset_in_bounds`)
-- =========================================================================

theorem thm_tile_elem_offset_in_bounds (row col rows cols : Int)
    (hrow : 0 ≤ row) (hcol : 0 ≤ col)
    (_hrows : 1 ≤ rows) (hcols : 1 ≤ cols)
    (hbr : row < rows) (hbc : col < cols) :
    tile_elem_offset_in_bounds row col rows cols = true ∧
    0 ≤ row * cols + col ∧ row * cols + col < rows * cols := by
  have hrow_le : row + 1 ≤ rows := by omega
  have hbound : (row + 1) * cols ≤ rows * cols := Int.mul_le_mul_of_nonneg_right hrow_le (by omega)
  have hexp : (row + 1) * cols = row * cols + cols := by
    rw [Int.add_mul, Int.one_mul]
  have hlt : row * cols + col < rows * cols := by omega
  have hrc : 0 ≤ row * cols := Int.mul_nonneg hrow (by omega)
  have hnn : 0 ≤ row * cols + col := by omega
  refine ⟨?_, hnn, hlt⟩
  unfold tile_elem_offset_in_bounds
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hbr, hbc⟩, hlt⟩

-- =========================================================================
-- 7. Race-Free Disjoint Workgroup Tile Partitioning (`tile_partition_disjoint`)
-- =========================================================================

theorem thm_tile_partition_disjoint (g1 g2 tile_sz off1 off2 : Int)
    (ht : 1 ≤ tile_sz)
    (ho1 : 0 ≤ off1 ∧ off1 < tile_sz)
    (ho2 : 0 ≤ off2 ∧ off2 < tile_sz) :
    tile_partition_disjoint g1 g2 tile_sz off1 off2 = true ∧
    (g1 ≠ g2 → g1 * tile_sz + off1 ≠ g2 * tile_sz + off2) := by
  have hne : g1 ≠ g2 → g1 * tile_sz + off1 ≠ g2 * tile_sz + off2 := by
    intro hdiff heq
    rcases Int.lt_or_gt_of_ne hdiff with hlt | hgt
    · have hstep : g1 + 1 ≤ g2 := by omega
      have hmul : (g1 + 1) * tile_sz ≤ g2 * tile_sz := Int.mul_le_mul_of_nonneg_right hstep (by omega)
      have hexp : (g1 + 1) * tile_sz = g1 * tile_sz + tile_sz := by
        rw [Int.add_mul, Int.one_mul]
      omega
    · have hstep : g2 + 1 ≤ g1 := by omega
      have hmul : (g2 + 1) * tile_sz ≤ g1 * tile_sz := Int.mul_le_mul_of_nonneg_right hstep (by omega)
      have hexp : (g2 + 1) * tile_sz = g2 * tile_sz + tile_sz := by
        rw [Int.add_mul, Int.one_mul]
      omega
  refine ⟨?_, hne⟩
  unfold tile_partition_disjoint
  by_cases h : g1 = g2
  · simp [h]
  · have hneq : g1 * tile_sz + off1 ≠ g2 * tile_sz + off2 := hne h
    simp [h, hneq]

-- =========================================================================
-- 8. Workgroup Barrier Uniformity (`tile_barrier_uniform_safe`)
-- =========================================================================

theorem thm_tile_barrier_uniform_safe (cond_depth : Int) (has_barrier : Bool) :
    tile_barrier_uniform_safe cond_depth has_barrier = true ↔
    (has_barrier = true → cond_depth = 0) := by
  unfold tile_barrier_uniform_safe
  cases has_barrier <;> simp

-- =========================================================================
-- 9. GQA Head Width Exact Divisibility (`tile_head_width`)
-- =========================================================================

theorem thm_tile_head_width_divides (kv_dim : Int)
    (hkv : 1 ≤ kv_dim) :
    1 ≤ tile_head_width kv_dim ∧
    tile_head_width kv_dim ≤ kv_dim ∧
    kv_dim % tile_head_width kv_dim = 0 := by
  unfold tile_head_width
  split
  · rename_i hdiv
    refine ⟨by omega, ?_, hdiv⟩
    omega
  · refine ⟨hkv, by omega, Int.emod_self⟩

-- =========================================================================
-- 10. GPU Arena Buffer Interval Disjointness (`tile_arena_intervals_disjoint`)
-- =========================================================================

theorem thm_tile_arena_intervals_disjoint (b1 e1 b2 e2 : Int)
    (hb1 : b1 ≤ e1) (hb2 : b2 ≤ e2) :
    tile_arena_intervals_disjoint b1 e1 b2 e2 = true ↔
    ∀ s : Int, ¬((b1 ≤ s ∧ s ≤ e1) ∧ (b2 ≤ s ∧ s ≤ e2)) := by
  unfold tile_arena_intervals_disjoint
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro h s hs
    omega
  · intro h
    by_cases h1 : e1 < b2
    · exact Or.inl h1
    · by_cases h2 : e2 < b1
      · exact Or.inr h2
      · exfalso
        have hs : (b1 ≤ max b1 b2 ∧ max b1 b2 ≤ e1) ∧ (b2 ≤ max b1 b2 ∧ max b1 b2 ≤ e2) := by
          omega
        exact h (max b1 b2) hs

end GpuTileMetatheory

open GpuTileMetatheory
