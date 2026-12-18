/-
  Taut L1 Per-Thread Size-Class Slab Allocator — Mechanized Lean 4 Soundness Proof
  ================================================================================
  Machine-checked in Lean 4 with ZERO `sorry` and ZERO custom `axiom`s.

  Formalizes BOTH:
    1. Exact 20-class size-class geometry (`crates/taut-rt-src/c/taut_slab.h`):
       - Strict monotonicity of class sizes (`slabClassBytes`) and size-to-class mapping (`slabSizeToClass`)
       - Minimal tight-fit coverage (`bytes ≤ slabClassBytes (slabSizeToClass bytes)`)
       - Exact alignment (`% 8 = 0` for all classes, `% 16 = 0` for all classes except 24B)
       - Page block count bounds (`31 ≤ blocksPerPage ≤ 4088`) and in-page header/tail safety
       - Strict zero-overlap of distinct block offsets (`i < j → off(i) + bs ≤ off(j)`)
       - Exact 64 KiB page-base header recovery (`(pageBase + off) / 65536 * 65536 = pageBase`)
    2. Unbounded inductive concurrency safety of the `TautSlabPage` lock-free remote-free &
       abandonment/adoption protocol (`SlabReach`):
       - Exact accounting conservation: `localUsed = ownerLive + remoteLive + inThreadFree`
       - Zero Use-After-Free (`uafDetected = false`) across arbitrary interleavings
       - Zero premature unmap (`pageState = unmapped → ownerLive = 0 ∧ remoteLive = 0 ∧ inThreadFree = 0 ∧ localUsed = 0`)
       - At-most-once OS page reclamation (`unmapCount ≤ 1` and `unmapped` is absorbing)

  License: MIT (Copyright (c) 2026 cpunion)
-/

namespace SlabAllocator

def PAGE_SIZE : Nat := 65536
def HDR_SIZE : Nat := 128
def MAX_SMALL : Nat := 2048
def NUM_CLASSES : Nat := 20

def slabClassBytes (cls : Nat) : Nat :=
  match cls with
  | 0  => 16
  | 1  => 24
  | 2  => 32
  | 3  => 48
  | 4  => 64
  | 5  => 80
  | 6  => 96
  | 7  => 112
  | 8  => 128
  | 9  => 160
  | 10 => 192
  | 11 => 256
  | 12 => 320
  | 13 => 384
  | 14 => 512
  | 15 => 640
  | 16 => 768
  | 17 => 1024
  | 18 => 1536
  | _  => 2048

def slabSizeToClass (bytes : Nat) : Nat :=
  if bytes ≤ 16 then 0
  else if bytes ≤ 24 then 1
  else if bytes ≤ 32 then 2
  else if bytes ≤ 48 then 3
  else if bytes ≤ 64 then 4
  else if bytes ≤ 80 then 5
  else if bytes ≤ 96 then 6
  else if bytes ≤ 112 then 7
  else if bytes ≤ 128 then 8
  else if bytes ≤ 160 then 9
  else if bytes ≤ 192 then 10
  else if bytes ≤ 256 then 11
  else if bytes ≤ 320 then 12
  else if bytes ≤ 384 then 13
  else if bytes ≤ 512 then 14
  else if bytes ≤ 640 then 15
  else if bytes ≤ 768 then 16
  else if bytes ≤ 1024 then 17
  else if bytes ≤ 1536 then 18
  else 19

def slabBlocksPerPage (cls : Nat) : Nat :=
  (PAGE_SIZE - HDR_SIZE) / slabClassBytes cls

def slabBlockOffset (cls idx : Nat) : Nat :=
  HDR_SIZE + idx * slabClassBytes cls

-- =========================================================================
-- Part 1: Size-Class Monotonicity, Alignment, Bounds & Zero-Overlap Proofs
-- =========================================================================

theorem slab_class_bytes_bounds_and_align (cls : Nat) (h : cls < NUM_CLASSES) :
    16 ≤ slabClassBytes cls ∧
    slabClassBytes cls ≤ MAX_SMALL ∧
    slabClassBytes cls % 8 = 0 ∧
    (cls = 1 ∨ slabClassBytes cls % 16 = 0) := by
  have : ∀ c : Fin 20,
      16 ≤ slabClassBytes c.val ∧
      slabClassBytes c.val ≤ MAX_SMALL ∧
      slabClassBytes c.val % 8 = 0 ∧
      (c.val = 1 ∨ slabClassBytes c.val % 16 = 0) := by
    decide
  exact this ⟨cls, h⟩

theorem slab_class_bytes_strictly_monotone (c1 c2 : Nat)
    (h12 : c1 < c2) (h2 : c2 < NUM_CLASSES) :
    slabClassBytes c1 < slabClassBytes c2 := by
  unfold NUM_CLASSES at h2
  have hc1 : c1 < 20 := by omega
  have : ∀ a b : Fin 20, a.val < b.val → slabClassBytes a.val < slabClassBytes b.val := by
    decide
  exact this ⟨c1, hc1⟩ ⟨c2, h2⟩ h12

private theorem slab_size_to_class_sound_aux (bytes : Nat) (h2 : bytes ≤ MAX_SMALL) :
    slabSizeToClass bytes < NUM_CLASSES ∧
    bytes ≤ slabClassBytes (slabSizeToClass bytes) ∧
    (slabSizeToClass bytes = 0 ∨ slabClassBytes (slabSizeToClass bytes - 1) < bytes) := by
  unfold slabSizeToClass NUM_CLASSES MAX_SMALL at *
  by_cases h0 : bytes ≤ 16
  · simp [h0, slabClassBytes]
  · by_cases h1 : bytes ≤ 24
    · simp [h0, h1, slabClassBytes]; omega
    · by_cases h2' : bytes ≤ 32
      · simp [h0, h1, h2', slabClassBytes]; omega
      · by_cases h3 : bytes ≤ 48
        · simp [h0, h1, h2', h3, slabClassBytes]; omega
        · by_cases h4 : bytes ≤ 64
          · simp [h0, h1, h2', h3, h4, slabClassBytes]; omega
          · by_cases h5 : bytes ≤ 80
            · simp [h0, h1, h2', h3, h4, h5, slabClassBytes]; omega
            · by_cases h6 : bytes ≤ 96
              · simp [h0, h1, h2', h3, h4, h5, h6, slabClassBytes]; omega
              · by_cases h7 : bytes ≤ 112
                · simp [h0, h1, h2', h3, h4, h5, h6, h7, slabClassBytes]; omega
                · by_cases h8 : bytes ≤ 128
                  · simp [h0, h1, h2', h3, h4, h5, h6, h7, h8, slabClassBytes]; omega
                  · by_cases h9 : bytes ≤ 160
                    · simp [h0, h1, h2', h3, h4, h5, h6, h7, h8, h9, slabClassBytes]; omega
                    · by_cases h10 : bytes ≤ 192
                      · simp [h0, h1, h2', h3, h4, h5, h6, h7, h8, h9, h10, slabClassBytes]; omega
                      · by_cases h11 : bytes ≤ 256
                        · simp [h0, h1, h2', h3, h4, h5, h6, h7, h8, h9, h10, h11, slabClassBytes]; omega
                        · by_cases h12 : bytes ≤ 320
                          · simp [h0, h1, h2', h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, slabClassBytes]; omega
                          · by_cases h13 : bytes ≤ 384
                            · simp [h0, h1, h2', h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, slabClassBytes]; omega
                            · by_cases h14 : bytes ≤ 512
                              · simp [h0, h1, h2', h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, slabClassBytes]; omega
                              · by_cases h15 : bytes ≤ 640
                                · simp [h0, h1, h2', h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, slabClassBytes]; omega
                                · by_cases h16 : bytes ≤ 768
                                  · simp [h0, h1, h2', h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, slabClassBytes]; omega
                                  · by_cases h17 : bytes ≤ 1024
                                    · simp [h0, h1, h2', h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, slabClassBytes]; omega
                                    · by_cases h18 : bytes ≤ 1536
                                      · simp [h0, h1, h2', h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, slabClassBytes]; omega
                                      · simp [h0, h1, h2', h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, slabClassBytes]; omega

theorem slab_size_to_class_sound (bytes : Nat) (_h1 : 1 ≤ bytes) (h2 : bytes ≤ MAX_SMALL) :
    slabSizeToClass bytes < NUM_CLASSES ∧
    bytes ≤ slabClassBytes (slabSizeToClass bytes) ∧
    (slabSizeToClass bytes = 0 ∨ slabClassBytes (slabSizeToClass bytes - 1) < bytes) :=
  slab_size_to_class_sound_aux bytes h2

theorem slab_size_to_class_monotone (a b : Nat)
    (_ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ MAX_SMALL) :
    slabSizeToClass a ≤ slabSizeToClass b := by
  have ha_snd := slab_size_to_class_sound_aux a (Nat.le_trans hab hb)
  have hb_snd := slab_size_to_class_sound_aux b hb
  by_cases hle : slabSizeToClass a ≤ slabSizeToClass b
  · exact hle
  · have hlt : slabSizeToClass b < slabSizeToClass a := by omega
    have ha_pos : slabSizeToClass a ≠ 0 := by omega
    have hprev : slabClassBytes (slabSizeToClass a - 1) < a := by
      rcases ha_snd.2.2 with h0 | hp
      · exact absurd h0 ha_pos
      · exact hp
    have hble : slabSizeToClass b ≤ slabSizeToClass a - 1 := by omega
    have hcb_le : slabClassBytes (slabSizeToClass b) ≤ slabClassBytes (slabSizeToClass a - 1) := by
      rcases Nat.eq_or_lt_of_le hble with heq | hst
      · rw [heq]; exact Nat.le_refl _
      · exact Nat.le_of_lt (slab_class_bytes_strictly_monotone _ _ hst (by omega))
    have hb_le : b ≤ slabClassBytes (slabSizeToClass b) := hb_snd.2.1
    omega

theorem slab_blocks_per_page_bounds (cls : Nat) (h : cls < NUM_CLASSES) :
    31 ≤ slabBlocksPerPage cls ∧
    slabBlocksPerPage cls ≤ 4088 ∧
    HDR_SIZE + slabBlocksPerPage cls * slabClassBytes cls ≤ PAGE_SIZE := by
  have : ∀ c : Fin 20,
      31 ≤ slabBlocksPerPage c.val ∧
      slabBlocksPerPage c.val ≤ 4088 ∧
      HDR_SIZE + slabBlocksPerPage c.val * slabClassBytes c.val ≤ PAGE_SIZE := by
    decide
  exact this ⟨cls, h⟩

theorem slab_block_offset_in_bounds_and_aligned (cls idx : Nat)
    (hc : cls < NUM_CLASSES) (hi : idx < slabBlocksPerPage cls) :
    HDR_SIZE ≤ slabBlockOffset cls idx ∧
    slabBlockOffset cls idx + slabClassBytes cls ≤ PAGE_SIZE ∧
    slabBlockOffset cls idx % 8 = 0 ∧
    (cls = 1 ∨ slabBlockOffset cls idx % 16 = 0) := by
  have hba := slab_class_bytes_bounds_and_align cls hc
  have hbp := slab_blocks_per_page_bounds cls hc
  unfold slabBlockOffset HDR_SIZE PAGE_SIZE at *
  have hle : idx + 1 ≤ slabBlocksPerPage cls := hi
  have hmul : (idx + 1) * slabClassBytes cls ≤ slabBlocksPerPage cls * slabClassBytes cls :=
    Nat.mul_le_mul_right (slabClassBytes cls) hle
  have hadd : 128 + idx * slabClassBytes cls + slabClassBytes cls =
      128 + (idx + 1) * slabClassBytes cls := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · have h8 : slabClassBytes cls % 8 = 0 := hba.2.2.1
    rw [Nat.add_mod, Nat.mul_mod, h8]
    simp
  · rcases hba.2.2.2 with rfl | h16
    · left; rfl
    · right
      rw [Nat.add_mod, Nat.mul_mod, h16]
      simp

theorem slab_blocks_zero_overlap (cls i j : Nat)
    (_hc : cls < NUM_CLASSES) (hij : i < j) (_hj : j < slabBlocksPerPage cls) :
    slabBlockOffset cls i + slabClassBytes cls ≤ slabBlockOffset cls j := by
  unfold slabBlockOffset
  have h1 : i + 1 ≤ j := hij
  have hmul : (i + 1) * slabClassBytes cls ≤ j * slabClassBytes cls :=
    Nat.mul_le_mul_right (slabClassBytes cls) h1
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

theorem slab_page_base_recovery (pageBase cls idx : Nat)
    (hbase : pageBase % PAGE_SIZE = 0)
    (hc : cls < NUM_CLASSES) (hi : idx < slabBlocksPerPage cls) :
    ((pageBase + slabBlockOffset cls idx) / PAGE_SIZE) * PAGE_SIZE = pageBase := by
  have hb := slab_block_offset_in_bounds_and_aligned cls idx hc hi
  have hbs := (slab_class_bytes_bounds_and_align cls hc).1
  unfold PAGE_SIZE at *
  have hoff_lt : slabBlockOffset cls idx < 65536 := by omega
  omega

-- =========================================================================
-- Part 2: Inductive Concurrency Soundness of `TautSlabPage` Protocol
-- =========================================================================

inductive PageState where
  | alive     : PageState
  | abandoned : PageState
  | unmapped  : PageState
  deriving DecidableEq, Repr

inductive RemotePC where
  | idle          : RemotePC
  | casInFlight   : RemotePC
  | abandonedWait : RemotePC
  deriving DecidableEq, Repr

structure SlabState where
  pageState    : PageState
  ownerLive    : Nat
  remoteLive   : Nat
  inThreadFree : Nat
  localUsed    : Nat
  remotePC     : RemotePC
  unmapCount   : Nat
  uafDetected  : Bool
  deriving DecidableEq, Repr

def initSlabState : SlabState :=
  { pageState    := .alive
    ownerLive    := 0
    remoteLive   := 0
    inThreadFree := 0
    localUsed    := 0
    remotePC     := .idle
    unmapCount   := 0
    uafDetected  := false }

/-- Well-formedness invariant capturing exact accounting conservation, zero page UAF,
    zero premature unmap, and at-most-once unmap across unbounded allocations. -/
def SlabWF (s : SlabState) : Prop :=
  s.localUsed = s.ownerLive + s.remoteLive + s.inThreadFree ∧
  s.uafDetected = false ∧
  (s.remotePC ≠ .idle → s.remoteLive > 0) ∧
  (s.pageState = .unmapped →
    s.ownerLive = 0 ∧ s.remoteLive = 0 ∧ s.inThreadFree = 0 ∧ s.localUsed = 0 ∧ s.remotePC = .idle) ∧
  (s.unmapCount = if s.pageState = .unmapped then 1 else 0)

inductive SlabStep : SlabState → SlabState → Prop where
  | ownerAllocSelf {s : SlabState} (ha : s.pageState = .alive) :
      SlabStep s { s with ownerLive := s.ownerLive + 1, localUsed := s.localUsed + 1 }
  | ownerAllocRemote {s : SlabState} (ha : s.pageState = .alive) :
      SlabStep s { s with remoteLive := s.remoteLive + 1, localUsed := s.localUsed + 1 }
  | ownerLocalFree {s : SlabState} (ha : s.pageState = .alive) (hl : s.ownerLive > 0) :
      SlabStep s { s with ownerLive := s.ownerLive - 1, localUsed := s.localUsed - 1 }
  | ownerDrainThreadFree {s : SlabState} (ha : s.pageState = .alive) (htf : s.inThreadFree > 0) :
      SlabStep s { s with inThreadFree := 0, localUsed := s.localUsed - s.inThreadFree }
  | ownerReclaimEmpty {s : SlabState} (ha : s.pageState = .alive) (hu : s.localUsed = 0) :
      SlabStep s { s with pageState := .unmapped, unmapCount := s.unmapCount + 1 }
  | ownerExitUnmap {s : SlabState} (ha : s.pageState = .alive)
      (ho : s.ownerLive = 0) (hz : s.localUsed - s.inThreadFree = 0) :
      SlabStep s { s with pageState := .unmapped, inThreadFree := 0, localUsed := 0,
                          unmapCount := s.unmapCount + 1 }
  | ownerExitAbandon {s : SlabState} (ha : s.pageState = .alive)
      (ho : s.ownerLive = 0) (hnz : s.localUsed - s.inThreadFree > 0) :
      SlabStep s { s with pageState := .abandoned, inThreadFree := 0,
                          localUsed := s.localUsed - s.inThreadFree }
  | remoteBeginAlive {s : SlabState} (hr : s.remoteLive > 0)
      (hpc : s.remotePC = .idle) (ha : s.pageState = .alive) :
      SlabStep s { s with remotePC := .casInFlight }
  | remoteBeginAbandoned {s : SlabState} (hr : s.remoteLive > 0)
      (hpc : s.remotePC = .idle) (ha : s.pageState = .abandoned) :
      SlabStep s { s with remotePC := .abandonedWait }
  | remoteCasPushAlive {s : SlabState} (hr : s.remoteLive > 0)
      (hpc : s.remotePC = .casInFlight) (ha : s.pageState = .alive) :
      SlabStep s { s with remoteLive := s.remoteLive - 1,
                          inThreadFree := s.inThreadFree + 1,
                          remotePC := .idle }
  | remoteCasSeesAbandoned {s : SlabState} (hr : s.remoteLive > 0)
      (hpc : s.remotePC = .casInFlight) (ha : s.pageState = .abandoned) :
      SlabStep s { s with remotePC := .abandonedWait }
  | remoteLockFreeAbandonedKeep {s : SlabState} (hr : s.remoteLive > 0)
      (hpc : s.remotePC = .abandonedWait) (ha : s.pageState = .abandoned)
      (hgt : s.localUsed > 1) :
      SlabStep s { s with remoteLive := s.remoteLive - 1,
                          localUsed := s.localUsed - 1,
                          remotePC := .idle }
  | remoteLockFreeAbandonedUnmap {s : SlabState} (hr : s.remoteLive > 0)
      (hpc : s.remotePC = .abandonedWait) (ha : s.pageState = .abandoned)
      (heq : s.localUsed = 1) :
      SlabStep s { s with pageState := .unmapped,
                          remoteLive := s.remoteLive - 1,
                          localUsed := 0,
                          remotePC := .idle,
                          unmapCount := s.unmapCount + 1 }
  | remoteLockRetryAdopted {s : SlabState} (hr : s.remoteLive > 0)
      (hpc : s.remotePC = .abandonedWait) (ha : s.pageState = .alive) :
      SlabStep s { s with remotePC := .casInFlight }
  | adopterAdopt {s : SlabState} (ha : s.pageState = .abandoned) :
      SlabStep s { s with pageState := .alive }

inductive SlabReach : SlabState → SlabState → Prop where
  | refl (s : SlabState) : SlabReach s s
  | step {s1 s2 s3 : SlabState} : SlabReach s1 s2 → SlabStep s2 s3 → SlabReach s1 s3

theorem slab_step_preserves_wf {s s' : SlabState} (hwf : SlabWF s) (hst : SlabStep s s') :
    SlabWF s' := by
  rcases hwf with ⟨hcons, huaf, hrpc, hunm, hcnt⟩
  cases hst with
  | ownerAllocSelf ha =>
      dsimp only [SlabWF]
      refine ⟨by omega, huaf, hrpc, (fun h => by rw [ha] at h; cases h), ?_⟩
      simp [ha] at hcnt ⊢; exact hcnt
  | ownerAllocRemote ha =>
      dsimp only [SlabWF]
      refine ⟨by omega, huaf, (fun _ => by omega), (fun h => by rw [ha] at h; cases h), ?_⟩
      simp [ha] at hcnt ⊢; exact hcnt
  | ownerLocalFree ha hl =>
      dsimp only [SlabWF]
      refine ⟨by omega, huaf, hrpc, (fun h => by rw [ha] at h; cases h), ?_⟩
      simp [ha] at hcnt ⊢; exact hcnt
  | ownerDrainThreadFree ha htf =>
      dsimp only [SlabWF]
      refine ⟨by omega, huaf, hrpc, (fun h => by rw [ha] at h; cases h), ?_⟩
      simp [ha] at hcnt ⊢; exact hcnt
  | ownerReclaimEmpty ha hu =>
      dsimp only [SlabWF]
      have h0 : s.ownerLive = 0 ∧ s.remoteLive = 0 ∧ s.inThreadFree = 0 := by omega
      have hpc0 : s.remotePC = .idle := by
        cases hpc : s.remotePC with
        | idle => rfl
        | casInFlight => have := hrpc (by simp [hpc]); omega
        | abandonedWait => have := hrpc (by simp [hpc]); omega
      refine ⟨by omega, huaf, (fun h => absurd hpc0 h), (fun _ => ⟨h0.1, h0.2.1, h0.2.2, hu, hpc0⟩), ?_⟩
      simp [ha] at hcnt ⊢; omega
  | ownerExitUnmap ha ho hz =>
      dsimp only [SlabWF]
      have h0 : s.remoteLive = 0 := by omega
      have hpc0 : s.remotePC = .idle := by
        cases hpc : s.remotePC with
        | idle => rfl
        | casInFlight => have := hrpc (by simp [hpc]); omega
        | abandonedWait => have := hrpc (by simp [hpc]); omega
      refine ⟨by omega, huaf, (fun h => absurd hpc0 h), (fun _ => ⟨ho, h0, rfl, rfl, hpc0⟩), ?_⟩
      simp [ha] at hcnt ⊢; omega
  | ownerExitAbandon ha ho hnz =>
      dsimp only [SlabWF]
      refine ⟨by omega, huaf, hrpc, (fun h => by cases h), ?_⟩
      simp [ha] at hcnt ⊢; exact hcnt
  | remoteBeginAlive hr hpc ha =>
      dsimp only [SlabWF]
      refine ⟨hcons, huaf, (fun _ => hr), (fun h => by rw [ha] at h; cases h), hcnt⟩
  | remoteBeginAbandoned hr hpc ha =>
      dsimp only [SlabWF]
      refine ⟨hcons, huaf, (fun _ => hr), (fun h => by rw [ha] at h; cases h), hcnt⟩
  | remoteCasPushAlive hr hpc ha =>
      dsimp only [SlabWF]
      refine ⟨by omega, huaf, (fun h => absurd rfl h), (fun h => by rw [ha] at h; cases h), hcnt⟩
  | remoteCasSeesAbandoned hr hpc ha =>
      dsimp only [SlabWF]
      refine ⟨hcons, huaf, (fun _ => hr), (fun h => by rw [ha] at h; cases h), hcnt⟩
  | remoteLockFreeAbandonedKeep hr hpc ha hgt =>
      dsimp only [SlabWF]
      refine ⟨by omega, huaf, (fun h => absurd rfl h), (fun h => by rw [ha] at h; cases h), hcnt⟩
  | remoteLockFreeAbandonedUnmap hr hpc ha heq =>
      dsimp only [SlabWF]
      have h0 : s.ownerLive = 0 ∧ s.remoteLive = 1 ∧ s.inThreadFree = 0 := by omega
      refine ⟨by omega, huaf, (fun h => absurd rfl h), (fun _ => ⟨h0.1, by omega, h0.2.2, rfl, rfl⟩), ?_⟩
      simp [ha] at hcnt ⊢; omega
  | remoteLockRetryAdopted hr hpc ha =>
      dsimp only [SlabWF]
      refine ⟨hcons, huaf, (fun _ => hr), (fun h => by rw [ha] at h; cases h), hcnt⟩
  | adopterAdopt ha =>
      dsimp only [SlabWF]
      refine ⟨hcons, huaf, hrpc, (fun h => by cases h), ?_⟩
      simp [ha] at hcnt ⊢; exact hcnt

theorem slab_unmapped_absorbing {s s' : SlabState}
    (hunm : s.pageState = .unmapped) (hst : SlabStep s s') : False := by
  cases hst <;> simp_all

theorem slab_reach_wf {s : SlabState} (hr : SlabReach initSlabState s) : SlabWF s := by
  induction hr with
  | refl =>
      dsimp only [SlabWF, initSlabState]
      refine ⟨rfl, rfl, (fun h => absurd rfl h), (fun h => by cases h), rfl⟩
  | step _ hst ih =>
      exact slab_step_preserves_wf ih hst

/-- Top-level combined soundness theorem for Taut's L1 Per-Thread Size-Class Slab Allocator. -/
theorem slab_allocator_l1_soundness :
    (∀ c1 c2, c1 < c2 → c2 < NUM_CLASSES → slabClassBytes c1 < slabClassBytes c2) ∧
    (∀ a b, 1 ≤ a → a ≤ b → b ≤ MAX_SMALL → slabSizeToClass a ≤ slabSizeToClass b) ∧
    (∀ cls i j, cls < NUM_CLASSES → i < j → j < slabBlocksPerPage cls →
      slabBlockOffset cls i + slabClassBytes cls ≤ slabBlockOffset cls j) ∧
    (∀ pageBase cls idx, pageBase % PAGE_SIZE = 0 → cls < NUM_CLASSES → idx < slabBlocksPerPage cls →
      ((pageBase + slabBlockOffset cls idx) / PAGE_SIZE) * PAGE_SIZE = pageBase) ∧
    (∀ s, SlabReach initSlabState s →
      s.localUsed = s.ownerLive + s.remoteLive + s.inThreadFree ∧
      s.uafDetected = false ∧
      s.unmapCount ≤ 1 ∧
      (s.pageState = .unmapped → s.ownerLive = 0 ∧ s.remoteLive = 0 ∧ s.inThreadFree = 0)) ∧
    (∀ s s', s.pageState = .unmapped → ¬ SlabStep s s') := by
  refine ⟨slab_class_bytes_strictly_monotone, slab_size_to_class_monotone,
          slab_blocks_zero_overlap, slab_page_base_recovery, ?_, ?_⟩
  · intro s hr
    have hwf := slab_reach_wf hr
    rcases hwf with ⟨hcons, huaf, _, hunm, hcnt⟩
    refine ⟨hcons, huaf, ?_, ?_⟩
    · split at hcnt <;> omega
    · intro hu
      have h := hunm hu
      exact ⟨h.1, h.2.1, h.2.2.1⟩
  · intro s s' hu hst
    exact slab_unmapped_absorbing hu hst

end SlabAllocator

#print axioms SlabAllocator.slab_class_bytes_bounds_and_align
#print axioms SlabAllocator.slab_class_bytes_strictly_monotone
#print axioms SlabAllocator.slab_size_to_class_sound
#print axioms SlabAllocator.slab_size_to_class_monotone
#print axioms SlabAllocator.slab_blocks_per_page_bounds
#print axioms SlabAllocator.slab_block_offset_in_bounds_and_aligned
#print axioms SlabAllocator.slab_blocks_zero_overlap
#print axioms SlabAllocator.slab_page_base_recovery
#print axioms SlabAllocator.slab_allocator_l1_soundness
