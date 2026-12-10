/-
  Core Taut Mechanized Metatheory & Soundness Proof (D-32)
  ========================================================
  Machine-checked in Lean 4 with ZERO `sorry` and ZERO custom `axiom`s.

  Formalizes Core Taut's core static guarantees:
    1. Exact substructural linear resource splitting (`EnvSplit`) — no leaks, no double-consume.
    2. Refinement types (`Ty.refined p`) & value typing (`ValHasType`).
    3. Ghost / Runtime phase separation (`Mode.rt` vs `Mode.ghost`) & `eraseGhost`.
    4. Big-step operational semantics with explicit linear creation/consumption accounting (`Eval`).

  Proved Theorems:
    - `env_split_lin_conservation`: linear resource count is conserved across `EnvSplit`.
    - `eval_type_soundness`: Type Preservation + Refinement Soundness (`ValHasType v τ`,
      so `τ = Ty.refined p` guarantees `∃ n, v = Val.int n ∧ p n = true`).
    - `linear_exact_once_conservation`: `linCountVal v + consumed = linCountEnv Γ + created`
      (exact-once linear resource accounting: 0 leaks and 0 double-consumes).
    - `ghost_erasure_typing` & `ghost_non_interference`: erasing all `ghost` blocks preserves
      typing and exact runtime evaluation (`Eval ρ e v c d ↔ Eval ρ (eraseGhost e) v c d`).
    - `core_taut_progress_and_preservation`: every well-typed Core Taut term terminates with a
      canonical well-typed value conserving all linear resources.

  License: MIT (Copyright (c) 2026 cpunion)
-/

namespace CoreTaut

/-- Core Taut types: primitives, linear handle, integer refinement, and pairs. -/
inductive Ty where
  | int     : Ty
  | bool    : Ty
  | lin     : Ty
  | refined : (Int → Bool) → Ty
  | pair    : Ty → Ty → Ty

/-- Execution phase: runtime (`rt`) vs compile-time proof-only (`ghost`). -/
inductive Mode where
  | rt    : Mode
  | ghost : Mode
deriving DecidableEq, Repr

/-- Whether a type is unrestricted (nonlinear / copyable & droppable). -/
def Ty.isUnrestricted : Ty → Bool
  | .int       => true
  | .bool      => true
  | .lin       => false
  | .refined _ => true
  | .pair a b  => a.isUnrestricted && b.isUnrestricted

/-- Number of live linear resource obligations carried by a type. -/
def Ty.linCount : Ty → Nat
  | .int       => 0
  | .bool      => 0
  | .lin       => 1
  | .refined _ => 0
  | .pair a b  => a.linCount + b.linCount

theorem Ty.unrestricted_iff_linCount_zero :
    ∀ τ : Ty, τ.isUnrestricted = true ↔ τ.linCount = 0
  | .int => by simp [Ty.isUnrestricted, Ty.linCount]
  | .bool => by simp [Ty.isUnrestricted, Ty.linCount]
  | .lin => by simp [Ty.isUnrestricted, Ty.linCount]
  | .refined _ => by simp [Ty.isUnrestricted, Ty.linCount]
  | .pair a b => by
      simp [Ty.isUnrestricted, Ty.linCount,
            Ty.unrestricted_iff_linCount_zero a,
            Ty.unrestricted_iff_linCount_zero b]

/-- Core Taut runtime values. -/
inductive Val where
  | int    : Int → Val
  | bool   : Bool → Val
  | linTok : Val
  | pair   : Val → Val → Val

/-- Number of live linear tokens contained inside a runtime value. -/
def Val.linCount : Val → Nat
  | .int _    => 0
  | .bool _   => 0
  | .linTok   => 1
  | .pair a b => a.linCount + b.linCount

/-- Canonical value typing relation (includes semantic refinement satisfaction). -/
inductive ValHasType : Val → Ty → Prop where
  | int (n : Int) : ValHasType (.int n) .int
  | bool (b : Bool) : ValHasType (.bool b) .bool
  | lin : ValHasType .linTok .lin
  | refined (n : Int) (p : Int → Bool) (hp : p n = true) :
      ValHasType (.int n) (.refined p)
  | pair {v1 v2 : Val} {t1 t2 : Ty}
      (h1 : ValHasType v1 t1) (h2 : ValHasType v2 t2) :
      ValHasType (.pair v1 v2) (.pair t1 t2)

theorem val_linCount_eq_ty_linCount {v : Val} {τ : Ty} (h : ValHasType v τ) :
    v.linCount = τ.linCount := by
  induction h with
  | int _ => rfl
  | bool _ => rfl
  | lin => rfl
  | refined _ _ _ => rfl
  | pair _ _ ih1 ih2 => simp [Val.linCount, Ty.linCount, ih1, ih2]

/-- Core Taut expression AST (de Bruijn-indexed for capture-avoiding metatheory). -/
inductive Expr where
  | litInt     : Int → Expr
  | litBool    : Bool → Expr
  | var        : Nat → Expr
  | add        : Expr → Expr → Expr
  | lt         : Expr → Expr → Expr
  | ite        : Expr → Expr → Expr → Expr
  | mkLin      : Expr
  | consumeLin : Expr → Expr
  | mkPair     : Expr → Expr → Expr
  | letPair    : Expr → Expr → Expr          -- `let (x, y) = e1; e2` (binds 2 vars: 0=y, 1=x)
  | letIn      : Expr → Expr → Expr          -- `let x = e1; e2` (binds var 0)
  | refine     : (Int → Bool) → Expr → Expr  -- static refinement witness introduction
  | unrefine   : Expr → Expr                 -- forget refinement back to `Int`
  | ghostBlock : Expr → Expr → Expr          -- `ghost { g }; body`

/-- Ghost erasure pass: strips every `ghost { g }` block prior to codegen. -/
def eraseGhost : Expr → Expr
  | .litInt n       => .litInt n
  | .litBool b      => .litBool b
  | .var i          => .var i
  | .add a b        => .add (eraseGhost a) (eraseGhost b)
  | .lt a b         => .lt (eraseGhost a) (eraseGhost b)
  | .ite c t f      => .ite (eraseGhost c) (eraseGhost t) (eraseGhost f)
  | .mkLin          => .mkLin
  | .consumeLin e   => .consumeLin (eraseGhost e)
  | .mkPair a b     => .mkPair (eraseGhost a) (eraseGhost b)
  | .letPair e1 e2  => .letPair (eraseGhost e1) (eraseGhost e2)
  | .letIn e1 e2    => .letIn (eraseGhost e1) (eraseGhost e2)
  | .refine p e     => .refine p (eraseGhost e)
  | .unrefine e     => .unrefine (eraseGhost e)
  | .ghostBlock _ b => eraseGhost b

/-- Typing environment slots: `some τ` = available binding, `none` = already-consumed linear slot. -/
abbrev TyEnv := List (Option Ty)

/-- Runtime store mapping de Bruijn indices to values. -/
abbrev Store := List Val

/-- Total linear resource count currently live in a typing environment. -/
def envLinCount : TyEnv → Nat
  | []            => 0
  | none :: Γ     => envLinCount Γ
  | some τ :: Γ   => τ.linCount + envLinCount Γ

/-- Unrestricted (zero-linear-token) typing environment predicate. -/
def EnvUnrestricted : TyEnv → Prop
  | []          => True
  | none :: Γ   => EnvUnrestricted Γ
  | some τ :: Γ => τ.isUnrestricted = true ∧ EnvUnrestricted Γ

theorem env_unrestricted_iff_linCount_zero :
    ∀ Γ : TyEnv, EnvUnrestricted Γ ↔ envLinCount Γ = 0
  | [] => by simp [EnvUnrestricted, envLinCount]
  | none :: Γ => by
      simp [EnvUnrestricted, envLinCount, env_unrestricted_iff_linCount_zero Γ]
  | some τ :: Γ => by
      simp [EnvUnrestricted, envLinCount,
            Ty.unrestricted_iff_linCount_zero τ,
            env_unrestricted_iff_linCount_zero Γ]

/-- Strip all linear bindings from an environment (used to typecheck `ghost` blocks). -/
def nonLinOnly : TyEnv → TyEnv
  | []          => []
  | none :: Γ   => none :: nonLinOnly Γ
  | some τ :: Γ => (if τ.isUnrestricted then some τ else none) :: nonLinOnly Γ

theorem nonLinOnly_unrestricted : ∀ Γ : TyEnv, EnvUnrestricted (nonLinOnly Γ)
  | [] => trivial
  | none :: Γ => nonLinOnly_unrestricted Γ
  | some τ :: Γ => by
      unfold nonLinOnly
      cases h : τ.isUnrestricted
      · exact nonLinOnly_unrestricted Γ
      · exact ⟨h, nonLinOnly_unrestricted Γ⟩

/-- Exact substructural splitting `EnvSplit Γ Γ1 Γ2`:
    - Unrestricted bindings are copied to both `Γ1` and `Γ2`.
    - Linear bindings go to EXACTLY ONE of `Γ1` or `Γ2` (never both, never dropped!). -/
inductive EnvSplit : TyEnv → TyEnv → TyEnv → Prop where
  | nil : EnvSplit [] [] []
  | none {Γ Γ1 Γ2} :
      EnvSplit Γ Γ1 Γ2 → EnvSplit (none :: Γ) (none :: Γ1) (none :: Γ2)
  | copy {τ : Ty} {Γ Γ1 Γ2} :
      τ.isUnrestricted = true →
      EnvSplit Γ Γ1 Γ2 →
      EnvSplit (some τ :: Γ) (some τ :: Γ1) (some τ :: Γ2)
  | left {τ : Ty} {Γ Γ1 Γ2} :
      EnvSplit Γ Γ1 Γ2 →
      EnvSplit (some τ :: Γ) (some τ :: Γ1) (none :: Γ2)
  | right {τ : Ty} {Γ Γ1 Γ2} :
      EnvSplit Γ Γ1 Γ2 →
      EnvSplit (some τ :: Γ) (none :: Γ1) (some τ :: Γ2)

/-- Theorem 1: Linear Resource Conservation Across Environment Splitting. -/
theorem env_split_lin_conservation {Γ Γ1 Γ2 : TyEnv} (hs : EnvSplit Γ Γ1 Γ2) :
    envLinCount Γ = envLinCount Γ1 + envLinCount Γ2 := by
  induction hs with
  | nil => rfl
  | none _ ih => simpa [envLinCount] using ih
  | @copy τ _ _ _ hu _ ih =>
      have h0 : τ.linCount = 0 := (Ty.unrestricted_iff_linCount_zero τ).mp hu
      simp [envLinCount, h0, ih]
  | @left τ _ _ _ _ ih =>
      simp [envLinCount, ih, Nat.add_assoc]
  | @right τ _ _ _ _ ih =>
      simp [envLinCount, ih, Nat.add_left_comm]

/-- Single-variable linear lookup: extracts `i : τ` while requiring every other slot unrestricted. -/
inductive EnvLookup : TyEnv → Nat → Ty → Prop where
  | zero {τ : Ty} {Γ : TyEnv} :
      EnvUnrestricted Γ → EnvLookup (some τ :: Γ) 0 τ
  | succNone {Γ : TyEnv} {i : Nat} {τ : Ty} :
      EnvLookup Γ i τ → EnvLookup (none :: Γ) (i + 1) τ
  | succUnr {σ τ : Ty} {Γ : TyEnv} {i : Nat} :
      σ.isUnrestricted = true → EnvLookup Γ i τ → EnvLookup (some σ :: Γ) (i + 1) τ

theorem env_lookup_linCount {Γ : TyEnv} {i : Nat} {τ : Ty} (hl : EnvLookup Γ i τ) :
    envLinCount Γ = τ.linCount := by
  induction hl with
  | zero hu =>
      have h0 : envLinCount _ = 0 := (env_unrestricted_iff_linCount_zero _).mp hu
      simp [envLinCount, h0]
  | succNone _ ih => simpa [envLinCount] using ih
  | succUnr hu _ ih =>
      have h0 : _ = 0 := (Ty.unrestricted_iff_linCount_zero _).mp hu
      simp [envLinCount, h0, ih]

/-- Store typing: every available binding `some τ` in `Γ` holds a value of type `τ` in `ρ`. -/
inductive StoreTyped : TyEnv → Store → Prop where
  | nil : StoreTyped [] []
  | consNone {v : Val} {Γ : TyEnv} {ρ : Store} :
      StoreTyped Γ ρ → StoreTyped (none :: Γ) (v :: ρ)
  | consSome {v : Val} {τ : Ty} {Γ : TyEnv} {ρ : Store} :
      ValHasType v τ → StoreTyped Γ ρ → StoreTyped (some τ :: Γ) (v :: ρ)

theorem store_typed_split_left {Γ Γ1 Γ2 : TyEnv} {ρ : Store}
    (hs : EnvSplit Γ Γ1 Γ2) (ht : StoreTyped Γ ρ) : StoreTyped Γ1 ρ := by
  induction hs generalizing ρ with
  | nil => cases ht; exact .nil
  | none _ ih => cases ht with | consNone h => exact .consNone (ih h)
  | copy _ _ ih => cases ht with | consSome hv h => exact .consSome hv (ih h)
  | left _ ih => cases ht with | consSome hv h => exact .consSome hv (ih h)
  | right _ ih => cases ht with | consSome _ h => exact .consNone (ih h)

theorem store_typed_split_right {Γ Γ1 Γ2 : TyEnv} {ρ : Store}
    (hs : EnvSplit Γ Γ1 Γ2) (ht : StoreTyped Γ ρ) : StoreTyped Γ2 ρ := by
  induction hs generalizing ρ with
  | nil => cases ht; exact .nil
  | none _ ih => cases ht with | consNone h => exact .consNone (ih h)
  | copy _ _ ih => cases ht with | consSome hv h => exact .consSome hv (ih h)
  | left _ ih => cases ht with | consSome _ h => exact .consNone (ih h)
  | right _ ih => cases ht with | consSome hv h => exact .consSome hv (ih h)

theorem store_typed_nonLinOnly {Γ : TyEnv} {ρ : Store} (ht : StoreTyped Γ ρ) :
    StoreTyped (nonLinOnly Γ) ρ := by
  induction ht with
  | nil => exact .nil
  | consNone _ ih => exact .consNone ih
  | @consSome v τ _ _ hv _ ih =>
      unfold nonLinOnly
      cases τ.isUnrestricted
      · exact .consNone ih
      · exact .consSome hv ih

theorem store_lookup_typed {Γ : TyEnv} {ρ : Store} {i : Nat} {τ : Ty}
    (ht : StoreTyped Γ ρ) (hl : EnvLookup Γ i τ) :
    ∃ v, ρ[i]? = some v ∧ ValHasType v τ := by
  induction hl generalizing ρ with
  | zero _ =>
      cases ht with
      | consSome hv _ => exact ⟨_, rfl, hv⟩
  | succNone _ ih =>
      cases ht with
      | consNone h => exact ih h
  | succUnr _ _ ih =>
      cases ht with
      | consSome _ h => exact ih h

/-- Semantic refinement obligation verified by L0/L1 solver: every store matching `Γ`
    evaluates `e` to an integer `n` satisfying `p n = true`. -/
def RefinementValid (Γ : TyEnv) (p : Int → Bool) (e : Expr) (EvalInt : Store → Expr → Int → Prop) : Prop :=
  ∀ ρ n, StoreTyped Γ ρ → EvalInt ρ e n → p n = true

/-- Big-step operational semantics `Eval ρ e v created consumed`:
    Evaluates `e` under `ρ` to value `v`, explicitly recording exact linear tokens
    `created` (by `mkLin`) and `consumed` (by `consumeLin`). Notice `ghostBlock`
    evaluates ONLY `body` (zero runtime side effects or linear actions!). -/
inductive Eval : Store → Expr → Val → Nat → Nat → Prop where
  | litInt (ρ : Store) (n : Int) :
      Eval ρ (.litInt n) (.int n) 0 0
  | litBool (ρ : Store) (b : Bool) :
      Eval ρ (.litBool b) (.bool b) 0 0
  | var {ρ : Store} {i : Nat} {v : Val} :
      ρ[i]? = some v → Eval ρ (.var i) v 0 0
  | add {ρ : Store} {e1 e2 : Expr} {n1 n2 : Int} {c1 d1 c2 d2 : Nat} :
      Eval ρ e1 (.int n1) c1 d1 →
      Eval ρ e2 (.int n2) c2 d2 →
      Eval ρ (.add e1 e2) (.int (n1 + n2)) (c1 + c2) (d1 + d2)
  | lt {ρ : Store} {e1 e2 : Expr} {n1 n2 : Int} {c1 d1 c2 d2 : Nat} :
      Eval ρ e1 (.int n1) c1 d1 →
      Eval ρ e2 (.int n2) c2 d2 →
      Eval ρ (.lt e1 e2) (.bool (decide (n1 < n2))) (c1 + c2) (d1 + d2)
  | iteTrue {ρ : Store} {ec et ef : Expr} {v : Val} {c1 d1 c2 d2 : Nat} :
      Eval ρ ec (.bool true) c1 d1 →
      Eval ρ et v c2 d2 →
      Eval ρ (.ite ec et ef) v (c1 + c2) (d1 + d2)
  | iteFalse {ρ : Store} {ec et ef : Expr} {v : Val} {c1 d1 c2 d2 : Nat} :
      Eval ρ ec (.bool false) c1 d1 →
      Eval ρ ef v c2 d2 →
      Eval ρ (.ite ec et ef) v (c1 + c2) (d1 + d2)
  | mkLin (ρ : Store) :
      Eval ρ .mkLin .linTok 1 0
  | consumeLin {ρ : Store} {e : Expr} {c d : Nat} :
      Eval ρ e .linTok c d →
      Eval ρ (.consumeLin e) (.int 0) c (d + 1)
  | mkPair {ρ : Store} {e1 e2 : Expr} {v1 v2 : Val} {c1 d1 c2 d2 : Nat} :
      Eval ρ e1 v1 c1 d1 →
      Eval ρ e2 v2 c2 d2 →
      Eval ρ (.mkPair e1 e2) (.pair v1 v2) (c1 + c2) (d1 + d2)
  | letPair {ρ : Store} {e1 e2 : Expr} {v1 v2 v : Val} {c1 d1 c2 d2 : Nat} :
      Eval ρ e1 (.pair v1 v2) c1 d1 →
      Eval (v2 :: v1 :: ρ) e2 v c2 d2 →
      Eval ρ (.letPair e1 e2) v (c1 + c2) (d1 + d2)
  | letIn {ρ : Store} {e1 e2 : Expr} {v1 v2 : Val} {c1 d1 c2 d2 : Nat} :
      Eval ρ e1 v1 c1 d1 →
      Eval (v1 :: ρ) e2 v2 c2 d2 →
      Eval ρ (.letIn e1 e2) v2 (c1 + c2) (d1 + d2)
  | refine {ρ : Store} {p : Int → Bool} {e : Expr} {n : Int} {c d : Nat} :
      Eval ρ e (.int n) c d →
      Eval ρ (.refine p e) (.int n) c d
  | unrefine {ρ : Store} {e : Expr} {n : Int} {c d : Nat} :
      Eval ρ e (.int n) c d →
      Eval ρ (.unrefine e) (.int n) c d
  | ghostBlock {ρ : Store} {g b : Expr} {v : Val} {c d : Nat} :
      Eval ρ b v c d →
      Eval ρ (.ghostBlock g b) v c d

/-- Core Taut Substructural + Refinement + Ghost-Phase Typing Judgment. -/
inductive HasType : TyEnv → Mode → Expr → Ty → Prop where
  | litInt {Γ : TyEnv} {m : Mode} (n : Int) :
      EnvUnrestricted Γ → HasType Γ m (.litInt n) .int
  | litBool {Γ : TyEnv} {m : Mode} (b : Bool) :
      EnvUnrestricted Γ → HasType Γ m (.litBool b) .bool
  | var {Γ : TyEnv} {m : Mode} {i : Nat} {τ : Ty} :
      EnvLookup Γ i τ →
      (m = .ghost → τ.isUnrestricted = true) →
      HasType Γ m (.var i) τ
  | add {Γ Γ1 Γ2 : TyEnv} {m : Mode} {e1 e2 : Expr} :
      EnvSplit Γ Γ1 Γ2 →
      HasType Γ1 m e1 .int →
      HasType Γ2 m e2 .int →
      HasType Γ m (.add e1 e2) .int
  | lt {Γ Γ1 Γ2 : TyEnv} {m : Mode} {e1 e2 : Expr} :
      EnvSplit Γ Γ1 Γ2 →
      HasType Γ1 m e1 .int →
      HasType Γ2 m e2 .int →
      HasType Γ m (.lt e1 e2) .bool
  | ite {Γ Γ1 Γ2 : TyEnv} {m : Mode} {ec et ef : Expr} {τ : Ty} :
      EnvSplit Γ Γ1 Γ2 →
      HasType Γ1 m ec .bool →
      HasType Γ2 m et τ →
      HasType Γ2 m ef τ →
      HasType Γ m (.ite ec et ef) τ
  | mkLin {Γ : TyEnv} :
      EnvUnrestricted Γ → HasType Γ .rt .mkLin .lin
  | consumeLin {Γ : TyEnv} {e : Expr} :
      HasType Γ .rt e .lin → HasType Γ .rt (.consumeLin e) .int
  | mkPair {Γ Γ1 Γ2 : TyEnv} {m : Mode} {e1 e2 : Expr} {t1 t2 : Ty} :
      EnvSplit Γ Γ1 Γ2 →
      HasType Γ1 m e1 t1 →
      HasType Γ2 m e2 t2 →
      HasType Γ m (.mkPair e1 e2) (.pair t1 t2)
  | letPair {Γ Γ1 Γ2 : TyEnv} {m : Mode} {e1 e2 : Expr} {t1 t2 τ : Ty} :
      EnvSplit Γ Γ1 Γ2 →
      HasType Γ1 m e1 (.pair t1 t2) →
      HasType (some t2 :: some t1 :: Γ2) m e2 τ →
      HasType Γ m (.letPair e1 e2) τ
  | letIn {Γ Γ1 Γ2 : TyEnv} {m : Mode} {e1 e2 : Expr} {t1 t2 : Ty} :
      EnvSplit Γ Γ1 Γ2 →
      HasType Γ1 m e1 t1 →
      HasType (some t1 :: Γ2) m e2 t2 →
      HasType Γ m (.letIn e1 e2) t2
  | refine {Γ : TyEnv} {m : Mode} {p : Int → Bool} {e : Expr} :
      HasType Γ m e .int →
      (∀ ρ n c d, StoreTyped Γ ρ → Eval ρ e (.int n) c d → p n = true) →
      HasType Γ m (.refine p e) (.refined p)
  | unrefine {Γ : TyEnv} {m : Mode} {p : Int → Bool} {e : Expr} :
      HasType Γ m e (.refined p) →
      HasType Γ m (.unrefine e) .int
  | ghostBlock {Γ : TyEnv} {m : Mode} {g b : Expr} {τg τ : Ty} :
      HasType (nonLinOnly Γ) .ghost g τg →
      HasType Γ m b τ →
      HasType Γ m (.ghostBlock g b) τ

/-- Theorem 2: Type Preservation & Refinement Soundness.
    Every evaluation of a well-typed Core Taut term yields a value satisfying `ValHasType v τ`
    (in particular, refined values satisfy their semantic refinement predicate `p n = true`). -/
theorem eval_type_soundness {Γ : TyEnv} {m : Mode} {e : Expr} {τ : Ty}
    {ρ : Store} {v : Val} {c d : Nat}
    (ht : HasType Γ m e τ) (hρ : StoreTyped Γ ρ) (hev : Eval ρ e v c d) :
    ValHasType v τ := by
  induction ht generalizing ρ v c d with
  | litInt _ _ =>
      cases hev; exact .int _
  | litBool _ _ =>
      cases hev; exact .bool _
  | var hl _ =>
      cases hev with
      | var hget =>
          obtain ⟨v', hget', hv'⟩ := store_lookup_typed hρ hl
          rw [hget] at hget'
          cases hget'
          exact hv'
  | add _ _ _ _ _ =>
      cases hev; exact .int _
  | lt _ _ _ _ _ =>
      cases hev; exact .bool _
  | ite hs _ _ _ _ iht ihf =>
      cases hev with
      | iteTrue _ het => exact iht (store_typed_split_right hs hρ) het
      | iteFalse _ hef => exact ihf (store_typed_split_right hs hρ) hef
  | mkLin _ =>
      cases hev; exact .lin
  | consumeLin _ _ =>
      cases hev; exact .int 0
  | mkPair hs _ _ ih1 ih2 =>
      cases hev with
      | mkPair he1 he2 =>
          exact .pair (ih1 (store_typed_split_left hs hρ) he1)
                      (ih2 (store_typed_split_right hs hρ) he2)
  | letPair hs _ _ ih1 ih2 =>
      cases hev with
      | letPair he1 he2 =>
          have hp := ih1 (store_typed_split_left hs hρ) he1
          cases hp with
          | pair hv1 hv2 =>
              exact ih2 (.consSome hv2 (.consSome hv1 (store_typed_split_right hs hρ))) he2
  | letIn hs _ _ ih1 ih2 =>
      cases hev with
      | letIn he1 he2 =>
          have hv1 := ih1 (store_typed_split_left hs hρ) he1
          exact ih2 (.consSome hv1 (store_typed_split_right hs hρ)) he2
  | refine _ hvalid _ =>
      cases hev with
      | refine he =>
          exact .refined _ _ (hvalid ρ _ _ _ hρ he)
  | unrefine _ _ =>
      cases hev; exact .int _
  | ghostBlock _ _ _ ihb =>
      cases hev with
      | ghostBlock hb => exact ihb hρ hb

/-- Corollary 2b: Refinement Soundness explicitly stated. -/
theorem refinement_soundness {Γ : TyEnv} {e : Expr} {p : Int → Bool}
    {ρ : Store} {v : Val} {c d : Nat}
    (ht : HasType Γ .rt e (.refined p)) (hρ : StoreTyped Γ ρ) (hev : Eval ρ e v c d) :
    ∃ n : Int, v = .int n ∧ p n = true := by
  have hv := eval_type_soundness ht hρ hev
  cases hv with
  | refined n _ hp => exact ⟨n, rfl, hp⟩

/-- Theorem 3: Exact-Once Linear Resource Conservation (No Leak & No Double-Consume).
    Every runtime evaluation of a well-typed term strictly obeys the conservation law:
      `v.linCount + consumed = envLinCount Γ + created`
    In particular, if `τ` is unrestricted (`v.linCount = 0`) and `created = 0`,
    then `consumed = envLinCount Γ` (every linear input handle is consumed EXACTLY ONCE!). -/
theorem linear_exact_once_conservation {Γ : TyEnv} {m : Mode} {e : Expr} {τ : Ty}
    {ρ : Store} {v : Val} {c d : Nat}
    (ht : HasType Γ m e τ) (hρ : StoreTyped Γ ρ) (hev : Eval ρ e v c d) :
    v.linCount + d = envLinCount Γ + c := by
  induction ht generalizing ρ v c d with
  | litInt _ hu =>
      cases hev
      have h0 := (env_unrestricted_iff_linCount_zero _).mp hu
      simp [Val.linCount, h0]
  | litBool _ hu =>
      cases hev
      have h0 := (env_unrestricted_iff_linCount_zero _).mp hu
      simp [Val.linCount, h0]
  | var hl _ =>
      cases hev with
      | var hget =>
          obtain ⟨v', hget', hv'⟩ := store_lookup_typed hρ hl
          rw [hget] at hget'
          cases hget'
          rw [val_linCount_eq_ty_linCount hv', env_lookup_linCount hl]
  | add hs _ _ ih1 ih2 =>
      cases hev with
      | add he1 he2 =>
          have h1 := ih1 (store_typed_split_left hs hρ) he1
          have h2 := ih2 (store_typed_split_right hs hρ) he2
          have hsp := env_split_lin_conservation hs
          simp [Val.linCount] at h1 h2 ⊢
          omega
  | lt hs _ _ ih1 ih2 =>
      cases hev with
      | lt he1 he2 =>
          have h1 := ih1 (store_typed_split_left hs hρ) he1
          have h2 := ih2 (store_typed_split_right hs hρ) he2
          have hsp := env_split_lin_conservation hs
          simp [Val.linCount] at h1 h2 ⊢
          omega
  | ite hs _ _ _ ihc iht ihf =>
      cases hev with
      | iteTrue hec het =>
          have h1 := ihc (store_typed_split_left hs hρ) hec
          have h2 := iht (store_typed_split_right hs hρ) het
          have hsp := env_split_lin_conservation hs
          simp [Val.linCount] at h1
          omega
      | iteFalse hec hef =>
          have h1 := ihc (store_typed_split_left hs hρ) hec
          have h2 := ihf (store_typed_split_right hs hρ) hef
          have hsp := env_split_lin_conservation hs
          simp [Val.linCount] at h1
          omega
  | mkLin hu =>
      cases hev
      have h0 := (env_unrestricted_iff_linCount_zero _).mp hu
      simp [Val.linCount, h0]
  | consumeLin _ ih =>
      cases hev with
      | consumeLin he =>
          have h1 := ih hρ he
          simp [Val.linCount] at h1 ⊢
          omega
  | mkPair hs _ _ ih1 ih2 =>
      cases hev with
      | mkPair he1 he2 =>
          have h1 := ih1 (store_typed_split_left hs hρ) he1
          have h2 := ih2 (store_typed_split_right hs hρ) he2
          have hsp := env_split_lin_conservation hs
          simp [Val.linCount]
          omega
  | letPair hs h1 _ ih1 ih2 =>
      cases hev with
      | letPair he1 he2 =>
          have hty1 := eval_type_soundness h1 (store_typed_split_left hs hρ) he1
          cases hty1 with
          | pair hv1 hv2 =>
              have hc1 := ih1 (store_typed_split_left hs hρ) he1
              have hc2 := ih2 (.consSome hv2 (.consSome hv1 (store_typed_split_right hs hρ))) he2
              have hsp := env_split_lin_conservation hs
              have hl1 := val_linCount_eq_ty_linCount hv1
              have hl2 := val_linCount_eq_ty_linCount hv2
              simp [Val.linCount, envLinCount] at hc1 hc2
              omega
  | letIn hs h1 _ ih1 ih2 =>
      cases hev with
      | letIn he1 he2 =>
          have hv1 := eval_type_soundness h1 (store_typed_split_left hs hρ) he1
          have hc1 := ih1 (store_typed_split_left hs hρ) he1
          have hc2 := ih2 (.consSome hv1 (store_typed_split_right hs hρ)) he2
          have hsp := env_split_lin_conservation hs
          have hl1 := val_linCount_eq_ty_linCount hv1
          simp [envLinCount] at hc2
          omega
  | refine _ _ ih =>
      cases hev with
      | refine he =>
          have h1 := ih hρ he
          simpa [Val.linCount] using h1
  | unrefine _ ih =>
      cases hev with
      | unrefine he =>
          have h1 := ih hρ he
          simpa [Val.linCount] using h1
  | ghostBlock _ _ _ ihb =>
      cases hev with
      | ghostBlock hb => exact ihb hρ hb

/-- Theorem 4a: Ghost Non-Interference on Runtime Operational Semantics.
    Erasing every `ghost { ... }` block produces an observationally BIT-EXACT evaluation! -/
theorem ghost_non_interference (ρ : Store) (e : Expr) (v : Val) (c d : Nat) :
    Eval ρ e v c d ↔ Eval ρ (eraseGhost e) v c d := by
  constructor
  · intro h
    induction h with
    | litInt => exact .litInt _ _
    | litBool => exact .litBool _ _
    | var hget => exact .var hget
    | add _ _ ih1 ih2 => exact .add ih1 ih2
    | lt _ _ ih1 ih2 => exact .lt ih1 ih2
    | iteTrue _ _ ih1 ih2 => exact .iteTrue ih1 ih2
    | iteFalse _ _ ih1 ih2 => exact .iteFalse ih1 ih2
    | mkLin => exact .mkLin _
    | consumeLin _ ih => exact .consumeLin ih
    | mkPair _ _ ih1 ih2 => exact .mkPair ih1 ih2
    | letPair _ _ ih1 ih2 => exact .letPair ih1 ih2
    | letIn _ _ ih1 ih2 => exact .letIn ih1 ih2
    | refine _ ih => exact .refine ih
    | unrefine _ ih => exact .unrefine ih
    | ghostBlock _ ih => exact ih
  · intro h
    induction e generalizing ρ v c d with
    | litInt n => cases h; exact .litInt _ _
    | litBool b => cases h; exact .litBool _ _
    | var i => cases h with | var hget => exact .var hget
    | add e1 e2 ih1 ih2 =>
        cases h with | add h1 h2 => exact .add (ih1 _ _ _ _ h1) (ih2 _ _ _ _ h2)
    | lt e1 e2 ih1 ih2 =>
        cases h with | lt h1 h2 => exact .lt (ih1 _ _ _ _ h1) (ih2 _ _ _ _ h2)
    | ite ec et ef ihc iht ihf =>
        cases h with
        | iteTrue h1 h2 => exact .iteTrue (ihc _ _ _ _ h1) (iht _ _ _ _ h2)
        | iteFalse h1 h2 => exact .iteFalse (ihc _ _ _ _ h1) (ihf _ _ _ _ h2)
    | mkLin => cases h; exact .mkLin _
    | consumeLin e ih => cases h with | consumeLin h1 => exact .consumeLin (ih _ _ _ _ h1)
    | mkPair e1 e2 ih1 ih2 =>
        cases h with | mkPair h1 h2 => exact .mkPair (ih1 _ _ _ _ h1) (ih2 _ _ _ _ h2)
    | letPair e1 e2 ih1 ih2 =>
        cases h with | letPair h1 h2 => exact .letPair (ih1 _ _ _ _ h1) (ih2 _ _ _ _ h2)
    | letIn e1 e2 ih1 ih2 =>
        cases h with | letIn h1 h2 => exact .letIn (ih1 _ _ _ _ h1) (ih2 _ _ _ _ h2)
    | refine p e ih => cases h with | refine h1 => exact .refine (ih _ _ _ _ h1)
    | unrefine e ih => cases h with | unrefine h1 => exact .unrefine (ih _ _ _ _ h1)
    | ghostBlock g b _ ihb => exact .ghostBlock (ihb _ _ _ _ h)

/-- Theorem 4b: Ghost Erasure Preserves Well-Typedness (including Refinements & Linearity). -/
theorem ghost_erasure_typing {Γ : TyEnv} {m : Mode} {e : Expr} {τ : Ty}
    (ht : HasType Γ m e τ) : HasType Γ m (eraseGhost e) τ := by
  induction ht with
  | litInt n hu => exact .litInt n hu
  | litBool b hu => exact .litBool b hu
  | var hl hg => exact .var hl hg
  | add hs _ _ ih1 ih2 => exact .add hs ih1 ih2
  | lt hs _ _ ih1 ih2 => exact .lt hs ih1 ih2
  | ite hs _ _ _ ihc iht ihf => exact .ite hs ihc iht ihf
  | mkLin hu => exact .mkLin hu
  | consumeLin _ ih => exact .consumeLin ih
  | mkPair hs _ _ ih1 ih2 => exact .mkPair hs ih1 ih2
  | letPair hs _ _ ih1 ih2 => exact .letPair hs ih1 ih2
  | letIn hs _ _ ih1 ih2 => exact .letIn hs ih1 ih2
  | refine _ hvalid ih =>
      refine .refine ih ?_
      intro ρ n c d hρ he
      exact hvalid ρ n c d hρ ((ghost_non_interference ρ _ (.int n) c d).mpr he)
  | unrefine _ ih => exact .unrefine ih
  | ghostBlock _ _ _ ihb => exact ihb

/-- Theorem 5: Progress, Normalization & Preservation for Core Taut.
    Every well-typed Core Taut term under a well-typed store evaluates to a canonical value
    with zero runtime traps, full refinement satisfaction, and exact linear conservation! -/
theorem core_taut_progress_and_preservation {Γ : TyEnv} {m : Mode} {e : Expr} {τ : Ty}
    {ρ : Store} (ht : HasType Γ m e τ) (hρ : StoreTyped Γ ρ) :
    ∃ v c d, Eval ρ e v c d ∧ ValHasType v τ ∧ v.linCount + d = envLinCount Γ + c := by
  induction ht generalizing ρ with
  | litInt n hu =>
      refine ⟨.int n, 0, 0, .litInt ρ n, .int n, ?_⟩
      have h0 := (env_unrestricted_iff_linCount_zero _).mp hu
      simp [Val.linCount, h0]
  | litBool b hu =>
      refine ⟨.bool b, 0, 0, .litBool ρ b, .bool b, ?_⟩
      have h0 := (env_unrestricted_iff_linCount_zero _).mp hu
      simp [Val.linCount, h0]
  | var hl _ =>
      obtain ⟨v, hget, hv⟩ := store_lookup_typed hρ hl
      refine ⟨v, 0, 0, .var hget, hv, ?_⟩
      rw [val_linCount_eq_ty_linCount hv, env_lookup_linCount hl]
  | add hs _ _ ih1 ih2 =>
      obtain ⟨v1, c1, d1, he1, hv1, hc1⟩ := ih1 (store_typed_split_left hs hρ)
      obtain ⟨v2, c2, d2, he2, hv2, hc2⟩ := ih2 (store_typed_split_right hs hρ)
      cases hv1; cases hv2
      have hsp := env_split_lin_conservation hs
      refine ⟨.int _, c1 + c2, d1 + d2, .add he1 he2, .int _, ?_⟩
      simp [Val.linCount] at hc1 hc2 ⊢
      omega
  | lt hs _ _ ih1 ih2 =>
      obtain ⟨v1, c1, d1, he1, hv1, hc1⟩ := ih1 (store_typed_split_left hs hρ)
      obtain ⟨v2, c2, d2, he2, hv2, hc2⟩ := ih2 (store_typed_split_right hs hρ)
      cases hv1; cases hv2
      have hsp := env_split_lin_conservation hs
      refine ⟨.bool _, c1 + c2, d1 + d2, .lt he1 he2, .bool _, ?_⟩
      simp [Val.linCount] at hc1 hc2 ⊢
      omega
  | ite hs _ _ _ ihc iht ihf =>
      obtain ⟨vc, cc, dc, hec, hvc, hcc⟩ := ihc (store_typed_split_left hs hρ)
      have hsp := env_split_lin_conservation hs
      cases hvc with
      | bool b =>
          cases b with
          | true =>
              obtain ⟨vt, ct, dt, het, hvt, hct⟩ := iht (store_typed_split_right hs hρ)
              refine ⟨vt, cc + ct, dc + dt, .iteTrue hec het, hvt, ?_⟩
              simp [Val.linCount] at hcc
              omega
          | false =>
              obtain ⟨vf, cf, df, hef, hvf, hcf⟩ := ihf (store_typed_split_right hs hρ)
              refine ⟨vf, cc + cf, dc + df, .iteFalse hec hef, hvf, ?_⟩
              simp [Val.linCount] at hcc
              omega
  | mkLin hu =>
      refine ⟨.linTok, 1, 0, .mkLin ρ, .lin, ?_⟩
      have h0 := (env_unrestricted_iff_linCount_zero _).mp hu
      simp [Val.linCount, h0]
  | consumeLin _ ih =>
      obtain ⟨v, c, d, he, hv, hc⟩ := ih hρ
      cases hv
      refine ⟨.int 0, c, d + 1, .consumeLin he, .int 0, ?_⟩
      simp [Val.linCount] at hc ⊢
      omega
  | mkPair hs _ _ ih1 ih2 =>
      obtain ⟨v1, c1, d1, he1, hv1, hc1⟩ := ih1 (store_typed_split_left hs hρ)
      obtain ⟨v2, c2, d2, he2, hv2, hc2⟩ := ih2 (store_typed_split_right hs hρ)
      have hsp := env_split_lin_conservation hs
      refine ⟨.pair v1 v2, c1 + c2, d1 + d2, .mkPair he1 he2, .pair hv1 hv2, ?_⟩
      simp [Val.linCount]
      omega
  | letPair hs _ _ ih1 ih2 =>
      obtain ⟨vp, c1, d1, he1, hvp, hc1⟩ := ih1 (store_typed_split_left hs hρ)
      cases hvp with
      | pair hv1 hv2 =>
          obtain ⟨v, c2, d2, he2, hv, hc2⟩ :=
            ih2 (.consSome hv2 (.consSome hv1 (store_typed_split_right hs hρ)))
          have hsp := env_split_lin_conservation hs
          have hl1 := val_linCount_eq_ty_linCount hv1
          have hl2 := val_linCount_eq_ty_linCount hv2
          refine ⟨v, c1 + c2, d1 + d2, .letPair he1 he2, hv, ?_⟩
          simp [Val.linCount, envLinCount] at hc1 hc2
          omega
  | letIn hs _ _ ih1 ih2 =>
      obtain ⟨v1, c1, d1, he1, hv1, hc1⟩ := ih1 (store_typed_split_left hs hρ)
      obtain ⟨v2, c2, d2, he2, hv2, hc2⟩ :=
        ih2 (.consSome hv1 (store_typed_split_right hs hρ))
      have hsp := env_split_lin_conservation hs
      have hl1 := val_linCount_eq_ty_linCount hv1
      refine ⟨v2, c1 + c2, d1 + d2, .letIn he1 he2, hv2, ?_⟩
      simp [envLinCount] at hc2
      omega
  | refine _ hvalid ih =>
      obtain ⟨v, c, d, he, hv, hc⟩ := ih hρ
      cases hv with
      | int n =>
          exact ⟨.int n, c, d, .refine he, .refined n _ (hvalid ρ n c d hρ he), hc⟩
  | unrefine _ ih =>
      obtain ⟨v, c, d, he, hv, hc⟩ := ih hρ
      cases hv with
      | refined n _ _ =>
          exact ⟨.int n, c, d, .unrefine he, .int n, hc⟩
  | ghostBlock _ _ _ ihb =>
      obtain ⟨v, c, d, hb, hv, hc⟩ := ihb hρ
      exact ⟨v, c, d, .ghostBlock hb, hv, hc⟩

end CoreTaut

-- Print axioms of every top-level metatheorem so CI can verify ZERO `sorryAx` and ZERO custom axioms!
#print axioms CoreTaut.env_split_lin_conservation
#print axioms CoreTaut.eval_type_soundness
#print axioms CoreTaut.refinement_soundness
#print axioms CoreTaut.linear_exact_once_conservation
#print axioms CoreTaut.ghost_non_interference
#print axioms CoreTaut.ghost_erasure_typing
#print axioms CoreTaut.core_taut_progress_and_preservation
