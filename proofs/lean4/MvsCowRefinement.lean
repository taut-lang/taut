/-
  Taut D-82 Slice 5 — Mechanized MVS ↔ Perceus RC / CoW / In-Place Reuse Refinement Proof
  =======================================================================================
  Machine-checked in official Lean 4 (`leanprover/lean4:v4.36.0`) with ZERO `sorry`
  and ZERO custom `axiom`s.

  Formalizes and proves end-to-end semantic refinement between:
    1. Abstract Mutable Value Semantics (MVS): immutable mathematical sequences
       mapped by variable environment (`a = [1,2,3]; b = a; b[0] = 100 => a[0] == 1`).
    2. Concrete Perceus RC / CoW / Last-Use-Move Heap Semantics:
       - `cAlloc`: fresh cell allocation with `rc = 1`
       - `cDup`: shared reference copy incrementing `rc`
       - `cDrop`: reference decrement with exact reclamation at `rc = 1 -> 0` (zero leaks)
       - `cCowUpdate`: uniqueness-checked CoW update (`rc == 1` mutates in-place with
         zero allocation; `rc > 1` decrements old cell and allocates a fresh `rc = 1` clone)
       - `cLastUseMove`: zero-RC ownership transfer when source is at its last use
       - Structured multi-step composition (`seq`, `ite` branch/merge, `earlyExit` drain)
    3. Negative-Control Counterexample Theorem (`unsafe_inplace_on_shared_breaks_mvs`):
       explicitly proves that skipping the `rc == 1` uniqueness guard on a shared binding
       corrupts `a[0]` from `1` to `100` and violates `HeapRefinesMvs`.

  License: MIT (Copyright (c) 2026 cpunion)
-/

namespace MvsCowRefinement

abbrev VarId := Nat
abbrev Addr := Nat
abbrev MvsVal := List Int

-- ============================================================================
-- 1. Abstract MVS Semantics (Immutable Mathematical Value Environment)
-- ============================================================================

abbrev MvsEnv := VarId → Option MvsVal

def mvsEmpty : MvsEnv := fun _ => none

def mvsAlloc (a : MvsEnv) (x : VarId) (xs : MvsVal) : MvsEnv :=
  fun v => if v = x then some xs else a v

def mvsCopy (a : MvsEnv) (dst src : VarId) : MvsEnv :=
  fun v => if v = dst then a src else a v

def mvsDrop (a : MvsEnv) (x : VarId) : MvsEnv :=
  fun v => if v = x then none else a v

def mvsUpdate (a : MvsEnv) (x : VarId) (idx : Nat) (val : Int) : MvsEnv :=
  fun v => if v = x then (a x).map (fun xs => xs.set idx val) else a v

def mvsMove (a : MvsEnv) (dst src : VarId) : MvsEnv :=
  fun v => if v = dst then a src else if v = src then none else a v

-- ============================================================================
-- 2. Concrete Perceus RC / CoW / Last-Use-Move Heap Semantics
-- ============================================================================

structure HeapCell where
  rc   : Nat
  data : MvsVal
  deriving Repr, DecidableEq

abbrev CEnv := List (VarId × Addr)

def envLookup : CEnv → VarId → Option Addr
  | [], _ => none
  | (v, addr) :: rest, x => if v = x then some addr else envLookup rest x

def envRemove : CEnv → VarId → CEnv
  | [], _ => []
  | (v, a) :: rest, x => if v = x then envRemove rest x else (v, a) :: envRemove rest x

def envSet (env : CEnv) (x : VarId) (addr : Addr) : CEnv :=
  (x, addr) :: envRemove env x

def refCount : CEnv → Addr → Nat
  | [], _ => 0
  | (_, a) :: rest, addr => (if a = addr then 1 else 0) + refCount rest addr

def NoDupKeys : CEnv → Prop
  | [] => True
  | (v, _) :: rest => envLookup rest v = none ∧ NoDupKeys rest

structure ConcreteState where
  heap     : Addr → Option HeapCell
  nextAddr : Addr
  env      : CEnv

def cEmpty : ConcreteState :=
  { heap := fun _ => none, nextAddr := 0, env := [] }

def heapUpdate (h : Addr → Option HeapCell) (a : Addr) (c : Option HeapCell) :
    Addr → Option HeapCell :=
  fun addr => if addr = a then c else h addr

def concreteLookupVal (s : ConcreteState) (x : VarId) : Option MvsVal :=
  match envLookup s.env x with
  | none => none
  | some a => (s.heap a).map HeapCell.data

/-- Allocate a fresh heap cell with `rc = 1` at `s.nextAddr` and bind `x`. -/
def cAlloc (s : ConcreteState) (x : VarId) (xs : MvsVal) : ConcreteState :=
  { heap := heapUpdate s.heap s.nextAddr (some { rc := 1, data := xs }),
    nextAddr := s.nextAddr + 1,
    env := (x, s.nextAddr) :: s.env }

/-- Copy `src` into fresh variable `dst`, incrementing the shared cell's `rc`. -/
def cDup (s : ConcreteState) (dst src : VarId) : ConcreteState :=
  match envLookup s.env src with
  | none => s
  | some a =>
      match s.heap a with
      | none => s
      | some cell =>
          { heap := heapUpdate s.heap a (some { cell with rc := cell.rc + 1 }),
            nextAddr := s.nextAddr,
            env := (dst, a) :: s.env }

/-- Drop variable `x`: decrement `rc`, freeing the cell to `none` when `rc` reaches `0`. -/
def cDrop (s : ConcreteState) (x : VarId) : ConcreteState :=
  match envLookup s.env x with
  | none => s
  | some a =>
      let h' :=
        match s.heap a with
        | none => s.heap
        | some cell =>
            if cell.rc ≤ 1 then
              heapUpdate s.heap a none
            else
              heapUpdate s.heap a (some { cell with rc := cell.rc - 1 })
      { heap := h', nextAddr := s.nextAddr, env := envRemove s.env x }

/-- Perceus CoW update on `x[idx] := val`:
    - If `rc == 1`: mutate in-place (zero allocation, `nextAddr` unchanged).
    - If `rc > 1`: decrement old cell's `rc`, allocate fresh cloned cell with `rc = 1`, rebind `x`. -/
def cCowUpdate (s : ConcreteState) (x : VarId) (idx : Nat) (val : Int) : ConcreteState :=
  match envLookup s.env x with
  | none => s
  | some a =>
      match s.heap a with
      | none => s
      | some cell =>
          if cell.rc = 1 then
            { heap := heapUpdate s.heap a (some { rc := 1, data := cell.data.set idx val }),
              nextAddr := s.nextAddr,
              env := s.env }
          else
            let h1 := heapUpdate s.heap a (some { cell with rc := cell.rc - 1 })
            let h2 := heapUpdate h1 s.nextAddr (some { rc := 1, data := cell.data.set idx val })
            { heap := h2,
              nextAddr := s.nextAddr + 1,
              env := envSet s.env x s.nextAddr }

/-- Last-Use Move: transfer `src`'s address to fresh `dst` without `dup`/`drop` or allocation. -/
def cLastUseMove (s : ConcreteState) (dst src : VarId) : ConcreteState :=
  match envLookup s.env src with
  | none => s
  | some a =>
      { heap := s.heap,
        nextAddr := s.nextAddr,
        env := (dst, a) :: envRemove s.env src }

/-- Drain all remaining live variables in `env` (used at scope exit / early exit). -/
def cDropAllAux : List VarId → ConcreteState → ConcreteState
  | [], s => s
  | x :: xs, s => cDropAllAux xs (cDrop s x)

def cDrain (s : ConcreteState) : ConcreteState :=
  cDropAllAux (s.env.map Prod.fst) s

def mvsDropAll : List VarId → MvsEnv → MvsEnv
  | [], a => a
  | x :: xs, a => mvsDropAll xs (mvsDrop a x)

-- ============================================================================
-- 3. Simulation / Refinement Invariant (`HeapRefinesMvs`)
-- ============================================================================

structure HeapRefinesMvs (c : ConcreteState) (a : MvsEnv) : Prop where
  nodup     : NoDupKeys c.env
  bounded   : ∀ addr, c.heap addr ≠ none → addr < c.nextAddr
  liveExact : ∀ addr,
    (refCount c.env addr > 0 → ∃ cell, c.heap addr = some cell ∧ cell.rc = refCount c.env addr) ∧
    (refCount c.env addr = 0 → c.heap addr = none)
  valMatch  : ∀ v, concreteLookupVal c v = a v

-- ============================================================================
-- 4. Environment & Reference-Count Structural Lemmas
-- ============================================================================

theorem envLookup_remove (env : CEnv) (x y : VarId) :
    envLookup (envRemove env x) y = if y = x then none else envLookup env y := by
  induction env with
  | nil =>
      simp [envRemove, envLookup]
  | cons hd tl ih =>
      rcases hd with ⟨v, a⟩
      simp only [envRemove]
      by_cases hvx : v = x
      · subst hvx
        simp only [↓reduceIte]
        rw [ih]
        by_cases hyx : y = v
        · subst hyx; simp
        · have hvy : v ≠ y := Ne.symm hyx
          simp [envLookup, hyx, hvy]
      · simp only [hvx, ↓reduceIte, envLookup]
        by_cases hvy : v = y
        · subst hvy
          simp [hvx]
        · simp [hvy, ih]

theorem nodup_remove (env : CEnv) (x : VarId) (h : NoDupKeys env) :
    NoDupKeys (envRemove env x) := by
  induction env with
  | nil =>
      simp [envRemove, NoDupKeys]
  | cons hd tl ih =>
      rcases hd with ⟨v, a⟩
      rcases h with ⟨hfresh, htl⟩
      simp only [envRemove]
      by_cases hvx : v = x
      · subst hvx
        simp only [↓reduceIte]
        exact ih htl
      · simp only [hvx, ↓reduceIte, NoDupKeys]
        refine ⟨?_, ih htl⟩
        rw [envLookup_remove]
        simp [hvx, hfresh]

theorem refCount_pos_of_lookup (env : CEnv) (x : VarId) (addr : Addr)
    (h : envLookup env x = some addr) : refCount env addr ≥ 1 := by
  induction env with
  | nil =>
      simp [envLookup] at h
  | cons hd tl ih =>
      rcases hd with ⟨v, a⟩
      simp only [envLookup] at h
      by_cases hvx : v = x
      · simp only [hvx, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp [refCount]
      · simp only [hvx, ↓reduceIte] at h
        have htl := ih h
        simp [refCount]
        omega

theorem refCount_remove_eq (env : CEnv) (x : VarId) (addr : Addr) (hnd : NoDupKeys env) :
    refCount (envRemove env x) addr + (if envLookup env x = some addr then 1 else 0) =
    refCount env addr := by
  induction env with
  | nil =>
      simp [envRemove, envLookup, refCount]
  | cons hd tl ih =>
      rcases hd with ⟨v, a⟩
      rcases hnd with ⟨hfresh, htl⟩
      simp only [envRemove]
      by_cases hvx : v = x
      · subst hvx
        simp only [↓reduceIte, envLookup, refCount]
        have htl_eq := ih htl
        simp only [hfresh, reduceCtorEq, ↓reduceIte, Nat.add_zero] at htl_eq
        rw [htl_eq]
        by_cases ha : a = addr
        · subst ha; simp; omega
        · simp [ha]
      · simp only [hvx, ↓reduceIte, refCount, envLookup]
        have htl_eq := ih htl
        omega

theorem refCount_eq_one_implies_unique_owner (env : CEnv) (x y : VarId) (addr : Addr)
    (hnd : NoDupKeys env)
    (hx : envLookup env x = some addr)
    (hrc : refCount env addr = 1)
    (hyx : y ≠ x) :
    envLookup env y ≠ some addr := by
  intro hy
  have hrem : refCount (envRemove env x) addr = 0 := by
    have h := refCount_remove_eq env x addr hnd
    simp [hx, hrc] at h
    exact h
  have hy_rem : envLookup (envRemove env x) y = some addr := by
    rw [envLookup_remove]
    simp [hyx, hy]
  have hpos := refCount_pos_of_lookup (envRemove env x) y addr hy_rem
  omega

theorem refCount_zero_of_ge_nextAddr {c : ConcreteState} {a : MvsEnv}
    (href : HeapRefinesMvs c a) (addr : Addr) (hge : addr ≥ c.nextAddr) :
    refCount c.env addr = 0 := by
  cases hrc : refCount c.env addr with
  | zero => rfl
  | succ n =>
      have hpos : refCount c.env addr > 0 := by omega
      rcases (href.liveExact addr).1 hpos with ⟨cell, hheap, _⟩
      have hlt := href.bounded addr (by simp [hheap])
      exact False.elim (Nat.not_lt_of_ge hge hlt)

theorem heap_none_of_ge_nextAddr {c : ConcreteState} {a : MvsEnv}
    (href : HeapRefinesMvs c a) (addr : Addr) (hge : addr ≥ c.nextAddr) :
    c.heap addr = none := by
  exact (href.liveExact addr).2 (refCount_zero_of_ge_nextAddr href addr hge)

theorem envLookup_ne_nextAddr {c : ConcreteState} {a : MvsEnv}
    (href : HeapRefinesMvs c a) (v : VarId) :
    envLookup c.env v ≠ some c.nextAddr := by
  intro h
  have hpos := refCount_pos_of_lookup c.env v c.nextAddr h
  have hzero := refCount_zero_of_ge_nextAddr href c.nextAddr (Nat.le_refl _)
  omega

theorem heapUpdate_same (h : Addr → Option HeapCell) (a : Addr) (v : Option HeapCell) :
    heapUpdate h a v a = v := by
  simp [heapUpdate]

theorem heapUpdate_other (h : Addr → Option HeapCell) (a b : Addr) (v : Option HeapCell)
    (hne : b ≠ a) :
    heapUpdate h a v b = h b := by
  simp [heapUpdate, hne]

-- ============================================================================
-- 5. Core Perceus RC / CoW Refinement Theorems (0 `sorry`, 0 custom axioms)
-- ============================================================================

/-- Empty concrete heap refines empty abstract MVS environment. -/
theorem empty_refines_mvs : HeapRefinesMvs cEmpty mvsEmpty where
  nodup := trivial
  bounded := by intro addr h; simp [cEmpty] at h
  liveExact := by
    intro addr
    constructor
    · intro h; simp [cEmpty, refCount] at h
    · intro _; rfl
  valMatch := by
    intro v
    simp [cEmpty, mvsEmpty, concreteLookupVal, envLookup]

/-- 1. Allocation preserves `HeapRefinesMvs`: fresh `rc = 1` cell refines `mvsAlloc`. -/
theorem alloc_preserves_refinement
    (c : ConcreteState) (a : MvsEnv) (x : VarId) (xs : MvsVal)
    (href : HeapRefinesMvs c a)
    (hfresh : envLookup c.env x = none) :
    HeapRefinesMvs (cAlloc c x xs) (mvsAlloc a x xs) := by
  constructor
  · -- nodup
    exact ⟨hfresh, href.nodup⟩
  · -- bounded
    intro addr hne
    simp only [cAlloc, heapUpdate] at hne ⊢
    by_cases heq : addr = c.nextAddr
    · rw [heq]; exact Nat.lt_succ_self c.nextAddr
    · simp only [heq, ↓reduceIte] at hne
      exact Nat.lt_succ_of_lt (href.bounded addr hne)
  · -- liveExact
    intro addr
    simp only [cAlloc, refCount, heapUpdate]
    by_cases heq : addr = c.nextAddr
    · subst heq
      have hz := refCount_zero_of_ge_nextAddr href c.nextAddr (Nat.le_refl _)
      simp [hz]
    · have hneq : c.nextAddr ≠ addr := Ne.symm heq
      simp only [hneq, ↓reduceIte, Nat.zero_add, heq]
      exact href.liveExact addr
  · -- valMatch
    intro v
    simp only [concreteLookupVal, cAlloc, envLookup, mvsAlloc, heapUpdate]
    by_cases hvx : x = v
    · subst hvx
      simp
    · have hvx' : v ≠ x := Ne.symm hvx
      simp only [hvx, hvx', ↓reduceIte]
      have hne := envLookup_ne_nextAddr href v
      have horig := href.valMatch v
      simp only [concreteLookupVal] at horig
      cases hlv : envLookup c.env v with
      | none =>
          simp [hlv] at horig ⊢
          exact horig
      | some addr =>
          have haddr : addr ≠ c.nextAddr := by
            intro heq; subst heq; exact hne hlv
          simp [haddr, hlv] at horig ⊢
          exact horig

/-- 2. Dup / copy preserves `HeapRefinesMvs` (increments `rc` and preserves value independence). -/
theorem dup_preserves_refinement
    (c : ConcreteState) (a : MvsEnv) (dst src : VarId)
    (href : HeapRefinesMvs c a)
    (hfresh : envLookup c.env dst = none)
    (hlive : ∃ addr, envLookup c.env src = some addr) :
    HeapRefinesMvs (cDup c dst src) (mvsCopy a dst src) := by
  rcases hlive with ⟨a0, hsrc⟩
  have hpos0 := refCount_pos_of_lookup c.env src a0 hsrc
  rcases (href.liveExact a0).1 hpos0 with ⟨cell0, hcell0, hrc0⟩
  have hcdup : cDup c dst src =
      { heap := heapUpdate c.heap a0 (some { cell0 with rc := cell0.rc + 1 }),
        nextAddr := c.nextAddr,
        env := (dst, a0) :: c.env } := by
    simp [cDup, hsrc, hcell0]
  rw [hcdup]
  constructor
  · exact ⟨hfresh, href.nodup⟩
  · intro addr hne
    simp only [heapUpdate] at hne
    by_cases heq : addr = a0
    · rcases heq with rfl
      exact href.bounded addr (by simp [hcell0])
    · simp only [heq, ↓reduceIte] at hne
      exact href.bounded addr hne
  · intro addr
    simp only [refCount, heapUpdate]
    by_cases heq : addr = a0
    · rcases heq with rfl
      simp only [↓reduceIte]
      constructor
      · intro _
        refine ⟨{ cell0 with rc := cell0.rc + 1 }, rfl, ?_⟩
        dsimp only
        omega
      · intro h0
        omega
    · have hneq : a0 ≠ addr := Ne.symm heq
      simp only [hneq, ↓reduceIte, Nat.zero_add, heq]
      exact href.liveExact addr
  · intro v
    simp only [concreteLookupVal, envLookup, mvsCopy, heapUpdate]
    by_cases hdv : dst = v
    · subst hdv
      simp only [↓reduceIte, Option.map_some]
      have hms := href.valMatch src
      simp only [concreteLookupVal, hsrc, hcell0, Option.map_some] at hms
      exact hms
    · have hvd : v ≠ dst := Ne.symm hdv
      simp only [hdv, hvd, ↓reduceIte]
      have hmv := href.valMatch v
      simp only [concreteLookupVal] at hmv
      cases hlv : envLookup c.env v with
      | none =>
          simp [hlv] at hmv ⊢
          exact hmv
      | some addr =>
          by_cases ha : addr = a0
          · subst ha
            simp [hlv, hcell0] at hmv ⊢
            exact hmv
          · simp [hlv, ha] at hmv ⊢
            exact hmv

/-- 3. Unique (`rc == 1`) in-place CoW update refines abstract MVS update WITH ZERO ALLOCATION! -/
theorem cowUpdate_unique_in_place_refines_mvs
    (c : ConcreteState) (a : MvsEnv) (x : VarId) (idx : Nat) (val : Int)
    (a0 : Addr) (cell0 : HeapCell)
    (href : HeapRefinesMvs c a)
    (hx : envLookup c.env x = some a0)
    (hcell : c.heap a0 = some cell0)
    (hunique : cell0.rc = 1) :
    HeapRefinesMvs (cCowUpdate c x idx val) (mvsUpdate a x idx val) ∧
    (cCowUpdate c x idx val).nextAddr = c.nextAddr ∧
    (cCowUpdate c x idx val).env = c.env ∧
    (∀ y, y ≠ x → concreteLookupVal (cCowUpdate c x idx val) y = concreteLookupVal c y) := by
  have hrc1 : refCount c.env a0 = 1 := by
    have hpos := refCount_pos_of_lookup c.env x a0 hx
    rcases (href.liveExact a0).1 hpos with ⟨c', hc', hrc'⟩
    rw [hcell] at hc'
    cases hc'
    omega
  have hcow : cCowUpdate c x idx val =
      { heap := heapUpdate c.heap a0 (some { rc := 1, data := cell0.data.set idx val }),
        nextAddr := c.nextAddr,
        env := c.env } := by
    simp [cCowUpdate, hx, hcell, hunique]
  have hother : ∀ y, y ≠ x → concreteLookupVal (cCowUpdate c x idx val) y = concreteLookupVal c y := by
    intro y hyx
    rw [hcow]
    simp only [concreteLookupVal, heapUpdate]
    have hne_a0 : envLookup c.env y ≠ some a0 :=
      refCount_eq_one_implies_unique_owner c.env x y a0 href.nodup hx hrc1 hyx
    cases hly : envLookup c.env y with
    | none => rfl
    | some addr =>
        have haddr : addr ≠ a0 := by intro heq; subst heq; exact hne_a0 hly
        simp [haddr]
  refine ⟨?_, by rw [hcow], by rw [hcow], hother⟩
  rw [hcow]
  constructor
  · exact href.nodup
  · intro addr hne
    simp only [heapUpdate] at hne
    by_cases heq : addr = a0
    · rcases heq with rfl
      exact href.bounded addr (by simp [hcell])
    · simp only [heq, ↓reduceIte] at hne
      exact href.bounded addr hne
  · intro addr
    simp only [heapUpdate]
    by_cases heq : addr = a0
    · subst heq
      simp only [↓reduceIte, hrc1]
      constructor
      · intro _
        exact ⟨{ rc := 1, data := cell0.data.set idx val }, rfl, rfl⟩
      · intro h0; omega
    · simp only [heq, ↓reduceIte]
      exact href.liveExact addr
  · intro v
    by_cases hvx : v = x
    · subst hvx
      simp only [concreteLookupVal, hx, heapUpdate, ↓reduceIte, mvsUpdate, Option.map_some]
      have hmx := href.valMatch v
      simp only [concreteLookupVal, hx, hcell, Option.map_some] at hmx
      rw [← hmx]
      rfl
    · have ho := hother v hvx
      rw [hcow] at ho
      rw [ho, href.valMatch v]
      simp [mvsUpdate, hvx]

/-- 4. Shared (`rc > 1`) CoW clone update refines abstract MVS update AND preserves
    value independence for every other live variable `y ≠ x`! -/
theorem cowUpdate_shared_clone_refines_mvs
    (c : ConcreteState) (a : MvsEnv) (x : VarId) (idx : Nat) (val : Int)
    (a0 : Addr) (cell0 : HeapCell)
    (href : HeapRefinesMvs c a)
    (hx : envLookup c.env x = some a0)
    (hcell : c.heap a0 = some cell0)
    (hshared : cell0.rc > 1) :
    HeapRefinesMvs (cCowUpdate c x idx val) (mvsUpdate a x idx val) ∧
    (cCowUpdate c x idx val).nextAddr = c.nextAddr + 1 ∧
    (∀ y, y ≠ x → concreteLookupVal (cCowUpdate c x idx val) y = concreteLookupVal c y) := by
  have hrc0 : refCount c.env a0 = cell0.rc := by
    have hpos := refCount_pos_of_lookup c.env x a0 hx
    rcases (href.liveExact a0).1 hpos with ⟨c', hc', hrc'⟩
    rw [hcell] at hc'
    cases hc'
    exact hrc'.symm
  have hne1 : cell0.rc ≠ 1 := by omega
  have ha0_lt : a0 < c.nextAddr := href.bounded a0 (by simp [hcell])
  have ha0_ne_next : a0 ≠ c.nextAddr := Nat.ne_of_lt ha0_lt
  have hcow : cCowUpdate c x idx val =
      { heap := heapUpdate
                  (heapUpdate c.heap a0 (some { cell0 with rc := cell0.rc - 1 }))
                  c.nextAddr
                  (some { rc := 1, data := cell0.data.set idx val }),
        nextAddr := c.nextAddr + 1,
        env := envSet c.env x c.nextAddr } := by
    simp [cCowUpdate, hx, hcell, hne1]
  have hother : ∀ y, y ≠ x → concreteLookupVal (cCowUpdate c x idx val) y = concreteLookupVal c y := by
    intro y hyx
    rw [hcow]
    simp only [concreteLookupVal, envSet, envLookup, envLookup_remove]
    have hxy : x ≠ y := Ne.symm hyx
    simp only [hxy, hyx, ↓reduceIte]
    have hne_next := envLookup_ne_nextAddr href y
    cases hly : envLookup c.env y with
    | none => rfl
    | some addr =>
        have haddr_ne_next : addr ≠ c.nextAddr := by intro heq; subst heq; exact hne_next hly
        simp only [heapUpdate, haddr_ne_next, ↓reduceIte]
        by_cases ha : addr = a0
        · subst ha
          simp [hcell]
        · simp [ha]
  refine ⟨?_, by rw [hcow], hother⟩
  rw [hcow]
  constructor
  · -- nodup
    refine ⟨?_, nodup_remove c.env x href.nodup⟩
    rw [envLookup_remove]
    simp
  · -- bounded
    intro addr hne
    simp only [heapUpdate] at hne
    by_cases h1 : addr = c.nextAddr
    · rw [h1]; exact Nat.lt_succ_self c.nextAddr
    · simp only [h1, ↓reduceIte] at hne
      by_cases h2 : addr = a0
      · rw [h2]; exact Nat.lt_succ_of_lt ha0_lt
      · simp only [h2, ↓reduceIte] at hne
        exact Nat.lt_succ_of_lt (href.bounded addr hne)
  · -- liveExact
    intro addr
    simp only [envSet, refCount, heapUpdate]
    have hrem := refCount_remove_eq c.env x addr href.nodup
    by_cases hnext : addr = c.nextAddr
    · subst hnext
      have hz := refCount_zero_of_ge_nextAddr href c.nextAddr (Nat.le_refl _)
      have hrem0 : refCount (envRemove c.env x) c.nextAddr = 0 := by omega
      simp [hrem0]
    · have hnext' : c.nextAddr ≠ addr := Ne.symm hnext
      simp only [hnext', hnext, ↓reduceIte, Nat.zero_add]
      by_cases ha : addr = a0
      · rcases ha with rfl
        simp only [hx, ↓reduceIte] at hrem ⊢
        have hrem_eq : refCount (envRemove c.env x) addr = cell0.rc - 1 := by omega
        rw [hrem_eq]
        constructor
        · intro _
          exact ⟨{ cell0 with rc := cell0.rc - 1 }, rfl, rfl⟩
        · intro h0; omega
      · have hxa : envLookup c.env x ≠ some addr := by rw [hx]; simp [Ne.symm ha]
        simp only [hxa, ↓reduceIte, Nat.add_zero] at hrem
        simp only [ha, ↓reduceIte]
        rw [hrem]
        exact href.liveExact addr
  · -- valMatch
    intro v
    by_cases hvx : v = x
    · subst hvx
      simp only [concreteLookupVal, envSet, envLookup, ↓reduceIte, heapUpdate, mvsUpdate, Option.map_some]
      have hmx := href.valMatch v
      simp only [concreteLookupVal, hx, hcell, Option.map_some] at hmx
      rw [← hmx]
      rfl
    · have ho := hother v hvx
      rw [hcow] at ho
      rw [ho, href.valMatch v]
      simp [mvsUpdate, hvx]

/-- Unified CoW update refinement theorem (handles both `rc == 1` in-place and `rc > 1` clone). -/
theorem cowUpdate_preserves_refinement
    (c : ConcreteState) (a : MvsEnv) (x : VarId) (idx : Nat) (val : Int)
    (href : HeapRefinesMvs c a) :
    HeapRefinesMvs (cCowUpdate c x idx val) (mvsUpdate a x idx val) := by
  cases hx : envLookup c.env x with
  | none =>
      have hax : a x = none := by
        have h := href.valMatch x
        simp [concreteLookupVal, hx] at h
        exact h.symm
      have hc : cCowUpdate c x idx val = c := by simp [cCowUpdate, hx]
      have ha : mvsUpdate a x idx val = a := by
        funext v
        by_cases hvx : v = x
        · subst hvx; simp [mvsUpdate, hax]
        · simp [mvsUpdate, hvx]
      rw [hc, ha]
      exact href
  | some a0 =>
      have hpos := refCount_pos_of_lookup c.env x a0 hx
      rcases (href.liveExact a0).1 hpos with ⟨cell0, hcell0, hrc0⟩
      by_cases h1 : cell0.rc = 1
      · exact (cowUpdate_unique_in_place_refines_mvs c a x idx val a0 cell0 href hx hcell0 h1).1
      · have hgt : cell0.rc > 1 := by omega
        exact (cowUpdate_shared_clone_refines_mvs c a x idx val a0 cell0 href hx hcell0 hgt).1

/-- 5. Drop preserves `HeapRefinesMvs` (decrements `rc` and frees at `rc == 1 -> 0`). -/
theorem drop_preserves_refinement
    (c : ConcreteState) (a : MvsEnv) (x : VarId)
    (href : HeapRefinesMvs c a) :
    HeapRefinesMvs (cDrop c x) (mvsDrop a x) := by
  cases hx : envLookup c.env x with
  | none =>
      have hax : a x = none := by
        have h := href.valMatch x
        simp [concreteLookupVal, hx] at h
        exact h.symm
      have hc : cDrop c x = c := by simp [cDrop, hx]
      have ha : mvsDrop a x = a := by
        funext v
        by_cases hvx : v = x
        · subst hvx; simp [mvsDrop, hax]
        · simp [mvsDrop, hvx]
      rw [hc, ha]
      exact href
  | some a0 =>
      have hpos := refCount_pos_of_lookup c.env x a0 hx
      rcases (href.liveExact a0).1 hpos with ⟨cell0, hcell0, hrc0⟩
      by_cases hle1 : cell0.rc ≤ 1
      · have hrc1 : refCount c.env a0 = 1 := by omega
        have hcdrop : cDrop c x =
            { heap := heapUpdate c.heap a0 none,
              nextAddr := c.nextAddr,
              env := envRemove c.env x } := by
          simp [cDrop, hx, hcell0, hle1]
        rw [hcdrop]
        constructor
        · exact nodup_remove c.env x href.nodup
        · intro addr hne
          simp only [heapUpdate] at hne
          by_cases ha : addr = a0
          · subst ha; simp at hne
          · simp only [ha, ↓reduceIte] at hne
            exact href.bounded addr hne
        · intro addr
          have hrem := refCount_remove_eq c.env x addr href.nodup
          by_cases ha : addr = a0
          · rcases ha with rfl
            simp only [hx, ↓reduceIte, hrc1] at hrem
            have hrem0 : refCount (envRemove c.env x) addr = 0 := by omega
            simp [hrem0, heapUpdate]
          · have hxa : envLookup c.env x ≠ some addr := by rw [hx]; simp [Ne.symm ha]
            simp only [hxa, ↓reduceIte, Nat.add_zero] at hrem
            simp only [heapUpdate, ha, ↓reduceIte]
            rw [hrem]
            exact href.liveExact addr
        · intro v
          simp only [concreteLookupVal, envLookup_remove, mvsDrop]
          by_cases hvx : v = x
          · simp [hvx]
          · simp only [hvx, ↓reduceIte]
            have hne_a0 := refCount_eq_one_implies_unique_owner c.env x v a0 href.nodup hx hrc1 hvx
            have hmv := href.valMatch v
            simp only [concreteLookupVal] at hmv
            cases hlv : envLookup c.env v with
            | none =>
                simp [hlv] at hmv ⊢
                exact hmv
            | some addr =>
                have haddr : addr ≠ a0 := by intro heq; subst heq; exact hne_a0 hlv
                simp [heapUpdate, haddr, hlv] at hmv ⊢
                exact hmv
      · have hgt1 : cell0.rc > 1 := by omega
        have hcdrop : cDrop c x =
            { heap := heapUpdate c.heap a0 (some { cell0 with rc := cell0.rc - 1 }),
              nextAddr := c.nextAddr,
              env := envRemove c.env x } := by
          simp [cDrop, hx, hcell0, hle1]
        rw [hcdrop]
        constructor
        · exact nodup_remove c.env x href.nodup
        · intro addr hne
          simp only [heapUpdate] at hne
          by_cases ha : addr = a0
          · rcases ha with rfl; exact href.bounded addr (by simp [hcell0])
          · simp only [ha, ↓reduceIte] at hne
            exact href.bounded addr hne
        · intro addr
          have hrem := refCount_remove_eq c.env x addr href.nodup
          by_cases ha : addr = a0
          · rcases ha with rfl
            simp only [hx, ↓reduceIte] at hrem
            have hrem_eq : refCount (envRemove c.env x) addr = cell0.rc - 1 := by omega
            rw [hrem_eq]
            simp only [heapUpdate, ↓reduceIte]
            constructor
            · intro _
              exact ⟨{ cell0 with rc := cell0.rc - 1 }, rfl, rfl⟩
            · intro h0; omega
          · have hxa : envLookup c.env x ≠ some addr := by rw [hx]; simp [Ne.symm ha]
            simp only [hxa, ↓reduceIte, Nat.add_zero] at hrem
            simp only [heapUpdate, ha, ↓reduceIte]
            rw [hrem]
            exact href.liveExact addr
        · intro v
          simp only [concreteLookupVal, envLookup_remove, mvsDrop]
          by_cases hvx : v = x
          · simp [hvx]
          · simp only [hvx, ↓reduceIte]
            have hmv := href.valMatch v
            simp only [concreteLookupVal] at hmv
            cases hlv : envLookup c.env v with
            | none =>
                simp [hlv] at hmv ⊢
                exact hmv
            | some addr =>
                by_cases ha : addr = a0
                · subst ha
                  simp [heapUpdate, hcell0, hlv] at hmv ⊢
                  exact hmv
                · simp [heapUpdate, ha, hlv] at hmv ⊢
                  exact hmv

/-- 6. Last-Use Move preserves `HeapRefinesMvs` with ZERO `dup`/`drop` and ZERO heap mutation! -/
theorem lastUseMove_preserves_refinement
    (c : ConcreteState) (a : MvsEnv) (dst src : VarId)
    (href : HeapRefinesMvs c a)
    (hne : dst ≠ src)
    (hfresh : envLookup c.env dst = none)
    (hlive : ∃ addr, envLookup c.env src = some addr) :
    HeapRefinesMvs (cLastUseMove c dst src) (mvsMove a dst src) ∧
    (cLastUseMove c dst src).heap = c.heap ∧
    (cLastUseMove c dst src).nextAddr = c.nextAddr := by
  rcases hlive with ⟨a0, hsrc⟩
  have hmove : cLastUseMove c dst src =
      { heap := c.heap,
        nextAddr := c.nextAddr,
        env := (dst, a0) :: envRemove c.env src } := by
    simp [cLastUseMove, hsrc]
  refine ⟨?_, by rw [hmove], by rw [hmove]⟩
  rw [hmove]
  constructor
  · refine ⟨?_, nodup_remove c.env src href.nodup⟩
    rw [envLookup_remove]
    simp [hne, hfresh]
  · exact href.bounded
  · intro addr
    simp only [refCount]
    have hrem := refCount_remove_eq c.env src addr href.nodup
    have hrc_eq : (if a0 = addr then 1 else 0) + refCount (envRemove c.env src) addr =
        refCount c.env addr := by
      by_cases ha : a0 = addr
      · subst ha
        simp only [hsrc, ↓reduceIte] at hrem ⊢
        omega
      · have hne' : envLookup c.env src ≠ some addr := by rw [hsrc]; simp [ha]
        simp only [hne', ↓reduceIte, Nat.add_zero] at hrem
        simp [ha, hrem]
    rw [hrc_eq]
    exact href.liveExact addr
  · intro v
    simp only [concreteLookupVal, envLookup, envLookup_remove, mvsMove]
    by_cases hdv : dst = v
    · subst hdv
      simp only [↓reduceIte]
      have hms := href.valMatch src
      simp only [concreteLookupVal, hsrc] at hms
      exact hms
    · have hvd : v ≠ dst := Ne.symm hdv
      simp only [hdv, hvd, ↓reduceIte]
      by_cases hvs : v = src
      · subst hvs; simp
      · simp only [hvs, ↓reduceIte]
        exact href.valMatch v

-- ============================================================================
-- 6. Zero-Leak Reclamation & Branch-Merge / Early-Exit Composition
-- ============================================================================

/-- If all variables have been dropped (`env = []`), ZERO heap cells remain allocated. -/
theorem all_dropped_zero_leaks (c : ConcreteState) (a : MvsEnv)
    (href : HeapRefinesMvs c a) (hempty : c.env = []) :
    ∀ addr, c.heap addr = none := by
  intro addr
  apply (href.liveExact addr).2
  simp [hempty, refCount]

theorem cDropAllAux_preserves_refinement (vars : List VarId) (c : ConcreteState) (a : MvsEnv)
    (href : HeapRefinesMvs c a) :
    HeapRefinesMvs (cDropAllAux vars c) (mvsDropAll vars a) := by
  induction vars generalizing c a with
  | nil => exact href
  | cons x xs ih =>
      exact ih (cDrop c x) (mvsDrop a x) (drop_preserves_refinement c a x href)

theorem envRemove_mem_drop {env : CEnv} {x : VarId} :
    ∀ y, envLookup (envRemove env x) y ≠ none → envLookup env y ≠ none := by
  intro y hy
  rw [envLookup_remove] at hy
  by_cases hyx : y = x
  · simp [hyx] at hy
  · simp [hyx] at hy; exact hy

theorem envLookup_none_of_drop_all (vars : List VarId) (c : ConcreteState) (y : VarId)
    (hmem : y ∈ vars ∨ envLookup c.env y = none) :
    envLookup (cDropAllAux vars c).env y = none := by
  induction vars generalizing c with
  | nil =>
      rcases hmem with h | h
      · cases h
      · exact h
  | cons x xs ih =>
      apply ih
      rcases hmem with h | h
      · cases h with
        | head =>
            right
            simp only [cDrop]
            cases hx : envLookup c.env y with
            | none => exact hx
            | some a0 =>
                simp only [envLookup_remove, ↓reduceIte]
        | tail _ htl =>
            left; exact htl
      · right
        simp only [cDrop]
        cases hx : envLookup c.env x with
        | none => exact h
        | some a0 =>
            rw [envLookup_remove]
            by_cases hyx : y = x
            · simp [hyx]
            · simp [hyx, h]

theorem env_mem_keys (env : CEnv) (v : VarId) :
    envLookup env v ≠ none → v ∈ env.map Prod.fst := by
  induction env with
  | nil => intro h; simp [envLookup] at h
  | cons hd tl ih =>
      rcases hd with ⟨k, a⟩
      intro h
      simp only [envLookup] at h
      by_cases hkv : k = v
      · subst hkv; simp
      · simp only [hkv, ↓reduceIte] at h
        simp [ih h]

theorem env_eq_nil_of_all_lookup_none (env : CEnv) (h : ∀ v, envLookup env v = none) :
    env = [] := by
  cases env with
  | nil => rfl
  | cons hd tl =>
      rcases hd with ⟨k, a⟩
      have hk := h k
      simp [envLookup] at hk

/-- Draining all remaining live variables (e.g. on scope exit or early exit) preserves
    `HeapRefinesMvs`, empties `env`, and leaves ZERO leaked heap cells! -/
theorem drain_preserves_refinement_and_zero_leaks (c : ConcreteState) (a : MvsEnv)
    (href : HeapRefinesMvs c a) :
    HeapRefinesMvs (cDrain c) (mvsDropAll (c.env.map Prod.fst) a) ∧
    (cDrain c).env = [] ∧
    (∀ addr, (cDrain c).heap addr = none) := by
  have href' := cDropAllAux_preserves_refinement (c.env.map Prod.fst) c a href
  have hnone : ∀ v, envLookup (cDrain c).env v = none := by
    intro v
    apply envLookup_none_of_drop_all
    by_cases hv : envLookup c.env v = none
    · right; exact hv
    · left; exact env_mem_keys c.env v hv
  have hnil : (cDrain c).env = [] := env_eq_nil_of_all_lookup_none _ hnone
  exact ⟨href', hnil, all_dropped_zero_leaks _ _ href' hnil⟩

/-- Structured imperative Perceus RC/CoW program supporting sequences, branches/merges,
    and early exits (returning an observable value after draining remaining live locals). -/
inductive RcStmt where
  | skip      : RcStmt
  | alloc     : VarId → MvsVal → RcStmt
  | dup       : VarId → VarId → RcStmt
  | cowUpdate : VarId → Nat → Int → RcStmt
  | move      : VarId → VarId → RcStmt
  | drop      : VarId → RcStmt
  | seq       : RcStmt → RcStmt → RcStmt
  | ite       : Bool → RcStmt → RcStmt → RcStmt
  | earlyExit : RcStmt

/-- Execution outcome: either normal continuation or early-exit completion. -/
inductive ExecRes (σ : Type) where
  | cont (s : σ)
  | exited (s : σ)

def ExecRes.state {σ : Type} : ExecRes σ → σ
  | .cont s => s
  | .exited s => s

def evalConcrete : RcStmt → ConcreteState → ExecRes ConcreteState
  | .skip, s => .cont s
  | .alloc x xs, s => .cont (cAlloc s x xs)
  | .dup dst src, s => .cont (cDup s dst src)
  | .cowUpdate x idx val, s => .cont (cCowUpdate s x idx val)
  | .move dst src, s => .cont (cLastUseMove s dst src)
  | .drop x, s => .cont (cDrop s x)
  | .seq s1 s2, s =>
      match evalConcrete s1 s with
      | .exited s' => .exited s'
      | .cont s' => evalConcrete s2 s'
  | .ite cond th el, s =>
      if cond then evalConcrete th s else evalConcrete el s
  | .earlyExit, s => .exited (cDrain s)

def evalMvs : RcStmt → MvsEnv → ExecRes MvsEnv
  | .skip, a => .cont a
  | .alloc x xs, a => .cont (mvsAlloc a x xs)
  | .dup dst src, a => .cont (mvsCopy a dst src)
  | .cowUpdate x idx val, a => .cont (mvsUpdate a x idx val)
  | .move dst src, a => .cont (mvsMove a dst src)
  | .drop x, a => .cont (mvsDrop a x)
  | .seq s1 s2, a =>
      match evalMvs s1 a with
      | .exited a' => .exited a'
      | .cont a' => evalMvs s2 a'
  | .ite cond th el, a =>
      if cond then evalMvs th a else evalMvs el a
  | .earlyExit, _ => .exited mvsEmpty

/-- Well-formedness preconditions enforced statically by Perceus RC planning (`perceus_rc.taut`). -/
def StmtWellFormed : RcStmt → ConcreteState → Prop
  | .skip, _ => True
  | .alloc x _, s => envLookup s.env x = none
  | .dup dst src, s => envLookup s.env dst = none ∧ ∃ a0, envLookup s.env src = some a0
  | .cowUpdate _ _ _, _ => True
  | .move dst src, s => dst ≠ src ∧ envLookup s.env dst = none ∧ ∃ a0, envLookup s.env src = some a0
  | .drop _, _ => True
  | .seq s1 s2, s =>
      StmtWellFormed s1 s ∧
      (∀ s', evalConcrete s1 s = .cont s' → StmtWellFormed s2 s')
  | .ite cond th el, s =>
      if cond then StmtWellFormed th s else StmtWellFormed el s
  | .earlyExit, _ => True

/-- Relational result refinement: both sides exit or both continue, with refined states,
    and any early exit leaves ZERO leaked cells! -/
def ResRefines : ExecRes ConcreteState → ExecRes MvsEnv → Prop
  | .cont c, .cont a => HeapRefinesMvs c a
  | .exited c, .exited a => HeapRefinesMvs c a ∧ c.env = [] ∧ ∀ addr, c.heap addr = none
  | _, _ => False

theorem mvsDropAll_eq_empty (c : ConcreteState) (a : MvsEnv)
    (href : HeapRefinesMvs c a) :
    mvsDropAll (c.env.map Prod.fst) a = mvsEmpty := by
  have h := drain_preserves_refinement_and_zero_leaks c a href
  funext v
  have hmv := h.1.valMatch v
  simp only [concreteLookupVal] at hmv
  rw [h.2.1] at hmv
  simp only [envLookup] at hmv
  exact hmv.symm

/-- 7. Multi-step sequence, branch-merge, and early-exit composition preserves `HeapRefinesMvs`
    and guarantees zero leaked cells whenever all variables are dropped or on early exit! -/
theorem branch_merge_and_early_exit_refinement
    (stmt : RcStmt) (c : ConcreteState) (a : MvsEnv)
    (href : HeapRefinesMvs c a)
    (hwf : StmtWellFormed stmt c) :
    ResRefines (evalConcrete stmt c) (evalMvs stmt a) := by
  induction stmt generalizing c a with
  | skip =>
      exact href
  | alloc x xs =>
      exact alloc_preserves_refinement c a x xs href hwf
  | dup dst src =>
      exact dup_preserves_refinement c a dst src href hwf.1 hwf.2
  | cowUpdate x idx val =>
      exact cowUpdate_preserves_refinement c a x idx val href
  | move dst src =>
      exact (lastUseMove_preserves_refinement c a dst src href hwf.1 hwf.2.1 hwf.2.2).1
  | drop x =>
      exact drop_preserves_refinement c a x href
  | seq s1 s2 ih1 ih2 =>
      rcases hwf with ⟨hwf1, hwf2⟩
      have hr1 := ih1 c a href hwf1
      simp only [evalConcrete, evalMvs]
      cases hc1 : evalConcrete s1 c with
      | exited c1 =>
          cases ha1 : evalMvs s1 a with
          | exited a1 =>
              rw [hc1, ha1] at hr1
              exact hr1
          | cont a1 =>
              rw [hc1, ha1] at hr1
              exact False.elim hr1
      | cont c1 =>
          cases ha1 : evalMvs s1 a with
          | exited a1 =>
              rw [hc1, ha1] at hr1
              exact False.elim hr1
          | cont a1 =>
              rw [hc1, ha1] at hr1
              exact ih2 c1 a1 hr1 (hwf2 c1 hc1)
  | ite cond th el iht ihe =>
      simp only [evalConcrete, evalMvs]
      simp only [StmtWellFormed] at hwf
      by_cases hc : cond = true
      · simp only [hc, ↓reduceIte] at hwf ⊢
        exact iht c a href hwf
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hwf ⊢
        exact ihe c a href hwf
  | earlyExit =>
      simp only [evalConcrete, evalMvs, ResRefines]
      have hd := drain_preserves_refinement_and_zero_leaks c a href
      have heq := mvsDropAll_eq_empty c a href
      rw [heq] at hd
      exact hd

-- ============================================================================
-- 7. Negative-Control Counterexample Theorem (Unguarded In-Place Breaks MVS!)
-- ============================================================================

/-- BUGGY implementation: mutates the heap cell in-place WITHOUT checking `cell.rc == 1`. -/
def cUnsafeInPlaceUpdate (s : ConcreteState) (x : VarId) (idx : Nat) (val : Int) : ConcreteState :=
  match envLookup s.env x with
  | none => s
  | some a =>
      match s.heap a with
      | none => s
      | some cell =>
          { heap := heapUpdate s.heap a (some { cell with data := cell.data.set idx val }),
            nextAddr := s.nextAddr,
            env := s.env }

/-- Concrete example state after `a = [1, 2, 3]; b = a` (var 0 = `a`, var 1 = `b`, shared `rc = 2`). -/
def exSharedConcrete : ConcreteState :=
  cDup (cAlloc cEmpty 0 [1, 2, 3]) 1 0

def exSharedMvs : MvsEnv :=
  mvsCopy (mvsAlloc mvsEmpty 0 [1, 2, 3]) 1 0

/-- Negative-Control Counterexample Theorem:
    Mutating `b[0] = 100` in-place while `rc == 2 > 1` silently corrupts `a[0]` to `100 ≠ 1`
    and provably violates `HeapRefinesMvs`! -/
theorem unsafe_inplace_on_shared_breaks_mvs :
    let cBad := cUnsafeInPlaceUpdate exSharedConcrete 1 0 100
    let aGood := mvsUpdate exSharedMvs 1 0 100
    concreteLookupVal cBad 0 = some [100, 2, 3] ∧
    aGood 0 = some [1, 2, 3] ∧
    ¬ HeapRefinesMvs cBad aGood := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · intro href
    have hv := href.valMatch 0
    have hc : concreteLookupVal (cUnsafeInPlaceUpdate exSharedConcrete 1 0 100) 0 = some [100, 2, 3] := by
      decide
    have ha : mvsUpdate exSharedMvs 1 0 100 0 = some [1, 2, 3] := by
      decide
    rw [hc, ha] at hv
    cases hv

/-- Positive counterpart: CoW-guarded `cCowUpdate` on the exact same shared state preserves
    `a = [1, 2, 3]`, updates `b = [100, 2, 3]`, and satisfies `HeapRefinesMvs`! -/
theorem cow_on_shared_preserves_mvs_example :
    let cGood := cCowUpdate exSharedConcrete 1 0 100
    let aGood := mvsUpdate exSharedMvs 1 0 100
    concreteLookupVal cGood 0 = some [1, 2, 3] ∧
    concreteLookupVal cGood 1 = some [100, 2, 3] ∧
    HeapRefinesMvs cGood aGood := by
  dsimp only
  refine ⟨by decide, by decide, ?_⟩
  have h0 : HeapRefinesMvs (cAlloc cEmpty 0 [1, 2, 3]) (mvsAlloc mvsEmpty 0 [1, 2, 3]) :=
    alloc_preserves_refinement cEmpty mvsEmpty 0 [1, 2, 3] empty_refines_mvs rfl
  have h1 : HeapRefinesMvs exSharedConcrete exSharedMvs :=
    dup_preserves_refinement _ _ 1 0 h0 rfl ⟨0, rfl⟩
  exact cowUpdate_preserves_refinement exSharedConcrete exSharedMvs 1 0 100 h1

end MvsCowRefinement

-- Axiom audit (verified during `lake build`: strictly core Lean axioms, 0 `sorryAx`, 0 custom axioms)
#print axioms MvsCowRefinement.alloc_preserves_refinement
#print axioms MvsCowRefinement.dup_preserves_refinement
#print axioms MvsCowRefinement.cowUpdate_unique_in_place_refines_mvs
#print axioms MvsCowRefinement.cowUpdate_shared_clone_refines_mvs
#print axioms MvsCowRefinement.drop_preserves_refinement
#print axioms MvsCowRefinement.lastUseMove_preserves_refinement
#print axioms MvsCowRefinement.branch_merge_and_early_exit_refinement
#print axioms MvsCowRefinement.unsafe_inplace_on_shared_breaks_mvs
