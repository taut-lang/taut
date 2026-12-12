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

/-!
  ## Section 2: Parametric Generics & Monomorphizing Type Substitution (`subst_type_preservation`)

  Formalizes Core Taut's parametric polymorphism (`fn f[T](...)` with kind constraints `Δ : Nat → Bool`
  tracking whether type variable `k` is constrained to be unrestricted vs may be linear) and proves
  that ANY kind-respecting monomorphization `σ : Nat → Ty` preserves Core Taut typing, refinement
  satisfaction, and exact-once linear conservation.
-/

/-- Polymorphic Core Taut types extending `Ty` with type variables `tvar k`. -/
inductive PolyTy where
  | int     : PolyTy
  | bool    : PolyTy
  | lin     : PolyTy
  | refined : (Int → Bool) → PolyTy
  | pair    : PolyTy → PolyTy → PolyTy
  | tvar    : Nat → PolyTy

/-- Monomorphizing type substitution `σ : Nat → Ty` mapping polymorphic types to concrete `Ty`. -/
def PolyTy.subst (σ : Nat → Ty) : PolyTy → Ty
  | .int       => .int
  | .bool      => .bool
  | .lin       => .lin
  | .refined p => .refined p
  | .pair a b  => .pair (a.subst σ) (b.subst σ)
  | .tvar k    => σ k

/-- Whether a polymorphic type is guaranteed unrestricted under kind context `Δ`. -/
def PolyTy.isUnrestricted (Δ : Nat → Bool) : PolyTy → Bool
  | .int       => true
  | .bool      => true
  | .lin       => false
  | .refined _ => true
  | .pair a b  => a.isUnrestricted Δ && b.isUnrestricted Δ
  | .tvar k    => Δ k

/-- A concrete substitution `σ` respects kind context `Δ` when every unrestricted type variable
    (`Δ k = true`) is instantiated with an unrestricted concrete type. -/
def SubstRespectsKind (Δ : Nat → Bool) (σ : Nat → Ty) : Prop :=
  ∀ k, Δ k = true → (σ k).isUnrestricted = true

theorem poly_ty_unrestricted_subst {Δ : Nat → Bool} {σ : Nat → Ty}
    (hkind : SubstRespectsKind Δ σ) :
    ∀ τ : PolyTy, τ.isUnrestricted Δ = true → (τ.subst σ).isUnrestricted = true
  | .int, _ => rfl
  | .bool, _ => rfl
  | .lin, h => by cases h
  | .refined _, _ => rfl
  | .tvar k, h => hkind k h
  | .pair a b, h => by
      simp only [PolyTy.isUnrestricted, Bool.and_eq_true] at h
      simp [PolyTy.subst, Ty.isUnrestricted,
            poly_ty_unrestricted_subst hkind a h.1,
            poly_ty_unrestricted_subst hkind b h.2]

abbrev PolyTyEnv := List (Option PolyTy)

def envSubst (σ : Nat → Ty) : PolyTyEnv → TyEnv
  | []          => []
  | none :: Γ   => none :: envSubst σ Γ
  | some τ :: Γ => some (τ.subst σ) :: envSubst σ Γ

def PolyEnvUnrestricted (Δ : Nat → Bool) : PolyTyEnv → Prop
  | []          => True
  | none :: Γ   => PolyEnvUnrestricted Δ Γ
  | some τ :: Γ => τ.isUnrestricted Δ = true ∧ PolyEnvUnrestricted Δ Γ

theorem poly_env_unrestricted_subst {Δ : Nat → Bool} {σ : Nat → Ty}
    (hkind : SubstRespectsKind Δ σ) :
    ∀ Γ : PolyTyEnv, PolyEnvUnrestricted Δ Γ → EnvUnrestricted (envSubst σ Γ)
  | [], _ => trivial
  | none :: Γ, h => poly_env_unrestricted_subst hkind Γ h
  | some τ :: Γ, ⟨hτ, hΓ⟩ =>
      ⟨poly_ty_unrestricted_subst hkind τ hτ, poly_env_unrestricted_subst hkind Γ hΓ⟩

inductive PolyEnvSplit (Δ : Nat → Bool) : PolyTyEnv → PolyTyEnv → PolyTyEnv → Prop where
  | nil : PolyEnvSplit Δ [] [] []
  | none {Γ Γ1 Γ2} :
      PolyEnvSplit Δ Γ Γ1 Γ2 → PolyEnvSplit Δ (none :: Γ) (none :: Γ1) (none :: Γ2)
  | copy {τ : PolyTy} {Γ Γ1 Γ2} :
      τ.isUnrestricted Δ = true →
      PolyEnvSplit Δ Γ Γ1 Γ2 →
      PolyEnvSplit Δ (some τ :: Γ) (some τ :: Γ1) (some τ :: Γ2)
  | left {τ : PolyTy} {Γ Γ1 Γ2} :
      PolyEnvSplit Δ Γ Γ1 Γ2 →
      PolyEnvSplit Δ (some τ :: Γ) (some τ :: Γ1) (none :: Γ2)
  | right {τ : PolyTy} {Γ Γ1 Γ2} :
      PolyEnvSplit Δ Γ Γ1 Γ2 →
      PolyEnvSplit Δ (some τ :: Γ) (none :: Γ1) (some τ :: Γ2)

theorem poly_env_split_subst {Δ : Nat → Bool} {σ : Nat → Ty} {Γ Γ1 Γ2 : PolyTyEnv}
    (hkind : SubstRespectsKind Δ σ) (hs : PolyEnvSplit Δ Γ Γ1 Γ2) :
    EnvSplit (envSubst σ Γ) (envSubst σ Γ1) (envSubst σ Γ2) := by
  induction hs with
  | nil => exact .nil
  | none _ ih => exact .none ih
  | copy hu _ ih => exact .copy (poly_ty_unrestricted_subst hkind _ hu) ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

inductive PolyEnvLookup (Δ : Nat → Bool) : PolyTyEnv → Nat → PolyTy → Prop where
  | zero {τ : PolyTy} {Γ : PolyTyEnv} :
      PolyEnvUnrestricted Δ Γ → PolyEnvLookup Δ (some τ :: Γ) 0 τ
  | succNone {Γ : PolyTyEnv} {i : Nat} {τ : PolyTy} :
      PolyEnvLookup Δ Γ i τ → PolyEnvLookup Δ (none :: Γ) (i + 1) τ
  | succUnr {σt τ : PolyTy} {Γ : PolyTyEnv} {i : Nat} :
      σt.isUnrestricted Δ = true → PolyEnvLookup Δ Γ i τ →
      PolyEnvLookup Δ (some σt :: Γ) (i + 1) τ

theorem poly_env_lookup_subst {Δ : Nat → Bool} {σ : Nat → Ty} {Γ : PolyTyEnv} {i : Nat} {τ : PolyTy}
    (hkind : SubstRespectsKind Δ σ) (hl : PolyEnvLookup Δ Γ i τ) :
    EnvLookup (envSubst σ Γ) i (τ.subst σ) := by
  induction hl with
  | zero hu => exact .zero (poly_env_unrestricted_subst hkind _ hu)
  | succNone _ ih => exact .succNone ih
  | succUnr hu _ ih => exact .succUnr (poly_ty_unrestricted_subst hkind _ hu) ih

/-- Weakening non-linear ghost environments across type substitution:
    any unrestricted polymorphic binding remains unrestricted after substitution. -/
def polyNonLinOnly (Δ : Nat → Bool) : PolyTyEnv → PolyTyEnv
  | []          => []
  | none :: Γ   => none :: polyNonLinOnly Δ Γ
  | some τ :: Γ => (if τ.isUnrestricted Δ then some τ else none) :: polyNonLinOnly Δ Γ

/-- Environment weakening for `none` slots (dropping unused unrestricted bindings in ghost). -/
inductive EnvLe : TyEnv → TyEnv → Prop where
  | nil : EnvLe [] []
  | noneNone {Γ1 Γ2} : EnvLe Γ1 Γ2 → EnvLe (none :: Γ1) (none :: Γ2)
  | noneUnr {τ : Ty} {Γ1 Γ2} :
      τ.isUnrestricted = true → EnvLe Γ1 Γ2 → EnvLe (none :: Γ1) (some τ :: Γ2)
  | someSame {τ : Ty} {Γ1 Γ2} : EnvLe Γ1 Γ2 → EnvLe (some τ :: Γ1) (some τ :: Γ2)

theorem env_le_unrestricted {Γ1 Γ2 : TyEnv} (hle : EnvLe Γ1 Γ2) (hu : EnvUnrestricted Γ1) :
    EnvUnrestricted Γ2 := by
  induction hle with
  | nil => trivial
  | noneNone _ ih => exact ih hu
  | noneUnr hτ _ ih => exact ⟨hτ, ih hu⟩
  | someSame _ ih => exact ⟨hu.1, ih hu.2⟩

theorem env_le_lookup {Γ1 Γ2 : TyEnv} {i : Nat} {τ : Ty}
    (hle : EnvLe Γ1 Γ2) (hl : EnvLookup Γ1 i τ) : EnvLookup Γ2 i τ := by
  induction hl generalizing Γ2 with
  | zero hu =>
      cases hle with
      | someSame hle' => exact .zero (env_le_unrestricted hle' hu)
  | succNone _ ih =>
      cases hle with
      | noneNone hle' => exact .succNone (ih hle')
      | noneUnr hσ hle' => exact .succUnr hσ (ih hle')
  | succUnr hσ _ ih =>
      cases hle with
      | someSame hle' => exact .succUnr hσ (ih hle')

theorem env_le_split {Γ1 Γ2 Γ1a Γ1b : TyEnv}
    (hle : EnvLe Γ1 Γ2) (hs : EnvSplit Γ1 Γ1a Γ1b) :
    ∃ Γ2a Γ2b, EnvSplit Γ2 Γ2a Γ2b ∧ EnvLe Γ1a Γ2a ∧ EnvLe Γ1b Γ2b := by
  induction hs generalizing Γ2 with
  | nil => cases hle; exact ⟨[], [], .nil, .nil, .nil⟩
  | none _ ih =>
      cases hle with
      | noneNone hle' =>
          obtain ⟨a, b, hs', ha, hb⟩ := ih hle'
          exact ⟨none :: a, none :: b, .none hs', .noneNone ha, .noneNone hb⟩
      | noneUnr hτ hle' =>
          obtain ⟨a, b, hs', ha, hb⟩ := ih hle'
          exact ⟨some _ :: a, some _ :: b, .copy hτ hs', .noneUnr hτ ha, .noneUnr hτ hb⟩
  | copy hτ _ ih =>
      cases hle with
      | someSame hle' =>
          obtain ⟨a, b, hs', ha, hb⟩ := ih hle'
          exact ⟨some _ :: a, some _ :: b, .copy hτ hs', .someSame ha, .someSame hb⟩
  | left _ ih =>
      cases hle with
      | someSame hle' =>
          obtain ⟨a, b, hs', ha, hb⟩ := ih hle'
          exact ⟨some _ :: a, none :: b, .left hs', .someSame ha, .noneNone hb⟩
  | right _ ih =>
      cases hle with
      | someSame hle' =>
          obtain ⟨a, b, hs', ha, hb⟩ := ih hle'
          exact ⟨none :: a, some _ :: b, .right hs', .noneNone ha, .someSame hb⟩

theorem store_typed_env_le {Γ1 Γ2 : TyEnv} {ρ : Store}
    (hle : EnvLe Γ1 Γ2) (ht : StoreTyped Γ2 ρ) : StoreTyped Γ1 ρ := by
  induction hle generalizing ρ with
  | nil => cases ht; exact .nil
  | noneNone _ ih => cases ht with | consNone h => exact .consNone (ih h)
  | noneUnr _ _ ih => cases ht with | consSome _ h => exact .consNone (ih h)
  | someSame _ ih => cases ht with | consSome hv h => exact .consSome hv (ih h)

theorem env_le_nonLinOnly {Γ1 Γ2 : TyEnv} (hle : EnvLe Γ1 Γ2) :
    EnvLe (nonLinOnly Γ1) (nonLinOnly Γ2) := by
  induction hle with
  | nil => exact .nil
  | noneNone _ ih => exact .noneNone ih
  | @noneUnr τ _ _ hτ _ ih =>
      unfold nonLinOnly
      simp [hτ]
      exact .noneUnr hτ ih
  | @someSame τ _ _ _ ih =>
      unfold nonLinOnly
      cases τ.isUnrestricted
      · exact .noneNone ih
      · exact .someSame ih

theorem has_type_weakening {Γ1 Γ2 : TyEnv} {m : Mode} {e : Expr} {τ : Ty}
    (hle : EnvLe Γ1 Γ2) (ht : HasType Γ1 m e τ) : HasType Γ2 m e τ := by
  induction ht generalizing Γ2 with
  | litInt n hu => exact .litInt n (env_le_unrestricted hle hu)
  | litBool b hu => exact .litBool b (env_le_unrestricted hle hu)
  | var hl hg => exact .var (env_le_lookup hle hl) hg
  | add hs _ _ ih1 ih2 =>
      obtain ⟨a, b, hs', ha, hb⟩ := env_le_split hle hs
      exact .add hs' (ih1 ha) (ih2 hb)
  | lt hs _ _ ih1 ih2 =>
      obtain ⟨a, b, hs', ha, hb⟩ := env_le_split hle hs
      exact .lt hs' (ih1 ha) (ih2 hb)
  | ite hs _ _ _ ihc iht ihf =>
      obtain ⟨a, b, hs', ha, hb⟩ := env_le_split hle hs
      exact .ite hs' (ihc ha) (iht hb) (ihf hb)
  | mkLin hu => exact .mkLin (env_le_unrestricted hle hu)
  | consumeLin _ ih => exact .consumeLin (ih hle)
  | mkPair hs _ _ ih1 ih2 =>
      obtain ⟨a, b, hs', ha, hb⟩ := env_le_split hle hs
      exact .mkPair hs' (ih1 ha) (ih2 hb)
  | letPair hs _ _ ih1 ih2 =>
      obtain ⟨a, b, hs', ha, hb⟩ := env_le_split hle hs
      exact .letPair hs' (ih1 ha) (ih2 (.someSame (.someSame hb)))
  | letIn hs _ _ ih1 ih2 =>
      obtain ⟨a, b, hs', ha, hb⟩ := env_le_split hle hs
      exact .letIn hs' (ih1 ha) (ih2 (.someSame hb))
  | refine _ hvalid ih =>
      refine .refine (ih hle) ?_
      intro ρ n c d hρ he
      exact hvalid ρ n c d (store_typed_env_le hle hρ) he
  | unrefine _ ih => exact .unrefine (ih hle)
  | ghostBlock _ _ ihg ihb =>
      exact .ghostBlock (ihg (env_le_nonLinOnly hle)) (ihb hle)

theorem env_subst_polyNonLinOnly_le {Δ : Nat → Bool} {σ : Nat → Ty}
    (hkind : SubstRespectsKind Δ σ) :
    ∀ Γ : PolyTyEnv, EnvLe (envSubst σ (polyNonLinOnly Δ Γ)) (nonLinOnly (envSubst σ Γ))
  | [] => .nil
  | none :: Γ => .noneNone (env_subst_polyNonLinOnly_le hkind Γ)
  | some τ :: Γ => by
      unfold polyNonLinOnly envSubst nonLinOnly
      cases hτ : τ.isUnrestricted Δ with
      | true =>
          have hs := poly_ty_unrestricted_subst hkind τ hτ
          simp [hs]
          exact .someSame (env_subst_polyNonLinOnly_le hkind Γ)
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hs : (τ.subst σ).isUnrestricted with
          | true => exact .noneUnr hs (env_subst_polyNonLinOnly_le hkind Γ)
          | false => exact .noneNone (env_subst_polyNonLinOnly_le hkind Γ)

/-- Polymorphic Core Taut typing judgment parameterized by type-variable kinding context `Δ`. -/
inductive PolyHasType (Δ : Nat → Bool) : PolyTyEnv → Mode → Expr → PolyTy → Prop where
  | litInt {Γ : PolyTyEnv} {m : Mode} (n : Int) :
      PolyEnvUnrestricted Δ Γ → PolyHasType Δ Γ m (.litInt n) .int
  | litBool {Γ : PolyTyEnv} {m : Mode} (b : Bool) :
      PolyEnvUnrestricted Δ Γ → PolyHasType Δ Γ m (.litBool b) .bool
  | var {Γ : PolyTyEnv} {m : Mode} {i : Nat} {τ : PolyTy} :
      PolyEnvLookup Δ Γ i τ →
      (m = .ghost → τ.isUnrestricted Δ = true) →
      PolyHasType Δ Γ m (.var i) τ
  | add {Γ Γ1 Γ2 : PolyTyEnv} {m : Mode} {e1 e2 : Expr} :
      PolyEnvSplit Δ Γ Γ1 Γ2 →
      PolyHasType Δ Γ1 m e1 .int →
      PolyHasType Δ Γ2 m e2 .int →
      PolyHasType Δ Γ m (.add e1 e2) .int
  | lt {Γ Γ1 Γ2 : PolyTyEnv} {m : Mode} {e1 e2 : Expr} :
      PolyEnvSplit Δ Γ Γ1 Γ2 →
      PolyHasType Δ Γ1 m e1 .int →
      PolyHasType Δ Γ2 m e2 .int →
      PolyHasType Δ Γ m (.lt e1 e2) .bool
  | ite {Γ Γ1 Γ2 : PolyTyEnv} {m : Mode} {ec et ef : Expr} {τ : PolyTy} :
      PolyEnvSplit Δ Γ Γ1 Γ2 →
      PolyHasType Δ Γ1 m ec .bool →
      PolyHasType Δ Γ2 m et τ →
      PolyHasType Δ Γ2 m ef τ →
      PolyHasType Δ Γ m (.ite ec et ef) τ
  | mkLin {Γ : PolyTyEnv} :
      PolyEnvUnrestricted Δ Γ → PolyHasType Δ Γ .rt .mkLin .lin
  | consumeLin {Γ : PolyTyEnv} {e : Expr} :
      PolyHasType Δ Γ .rt e .lin → PolyHasType Δ Γ .rt (.consumeLin e) .int
  | mkPair {Γ Γ1 Γ2 : PolyTyEnv} {m : Mode} {e1 e2 : Expr} {t1 t2 : PolyTy} :
      PolyEnvSplit Δ Γ Γ1 Γ2 →
      PolyHasType Δ Γ1 m e1 t1 →
      PolyHasType Δ Γ2 m e2 t2 →
      PolyHasType Δ Γ m (.mkPair e1 e2) (.pair t1 t2)
  | letPair {Γ Γ1 Γ2 : PolyTyEnv} {m : Mode} {e1 e2 : Expr} {t1 t2 τ : PolyTy} :
      PolyEnvSplit Δ Γ Γ1 Γ2 →
      PolyHasType Δ Γ1 m e1 (.pair t1 t2) →
      PolyHasType Δ (some t2 :: some t1 :: Γ2) m e2 τ →
      PolyHasType Δ Γ m (.letPair e1 e2) τ
  | letIn {Γ Γ1 Γ2 : PolyTyEnv} {m : Mode} {e1 e2 : Expr} {t1 t2 : PolyTy} :
      PolyEnvSplit Δ Γ Γ1 Γ2 →
      PolyHasType Δ Γ1 m e1 t1 →
      PolyHasType Δ (some t1 :: Γ2) m e2 t2 →
      PolyHasType Δ Γ m (.letIn e1 e2) t2
  | refine {Γ : PolyTyEnv} {m : Mode} {p : Int → Bool} {e : Expr} :
      PolyHasType Δ Γ m e .int →
      (∀ σ ρ n c d, SubstRespectsKind Δ σ → StoreTyped (envSubst σ Γ) ρ →
        Eval ρ e (.int n) c d → p n = true) →
      PolyHasType Δ Γ m (.refine p e) (.refined p)
  | unrefine {Γ : PolyTyEnv} {m : Mode} {p : Int → Bool} {e : Expr} :
      PolyHasType Δ Γ m e (.refined p) →
      PolyHasType Δ Γ m (.unrefine e) .int
  | ghostBlock {Γ : PolyTyEnv} {m : Mode} {g b : Expr} {τg τ : PolyTy} :
      PolyHasType Δ (polyNonLinOnly Δ Γ) .ghost g τg →
      PolyHasType Δ Γ m b τ →
      PolyHasType Δ Γ m (.ghostBlock g b) τ

/-- Theorem 6 (D-38): Parametric Generic Type-Variable Substitution Preservation.
    Any kind-respecting monomorphization `σ : Nat → Ty` of a polymorphic Core Taut derivation
    produces a valid concrete `HasType` derivation (inheriting refinement soundness and exact-once
    linear resource conservation via `core_taut_progress_and_preservation`). -/
theorem subst_type_preservation {Δ : Nat → Bool} {σ : Nat → Ty}
    {Γ : PolyTyEnv} {m : Mode} {e : Expr} {τ : PolyTy}
    (hkind : SubstRespectsKind Δ σ)
    (ht : PolyHasType Δ Γ m e τ) :
    HasType (envSubst σ Γ) m e (τ.subst σ) := by
  induction ht with
  | litInt n hu => exact .litInt n (poly_env_unrestricted_subst hkind _ hu)
  | litBool b hu => exact .litBool b (poly_env_unrestricted_subst hkind _ hu)
  | var hl hg =>
      exact .var (poly_env_lookup_subst hkind hl)
        (fun hm => poly_ty_unrestricted_subst hkind _ (hg hm))
  | add hs _ _ ih1 ih2 => exact .add (poly_env_split_subst hkind hs) ih1 ih2
  | lt hs _ _ ih1 ih2 => exact .lt (poly_env_split_subst hkind hs) ih1 ih2
  | ite hs _ _ _ ihc iht ihf => exact .ite (poly_env_split_subst hkind hs) ihc iht ihf
  | mkLin hu => exact .mkLin (poly_env_unrestricted_subst hkind _ hu)
  | consumeLin _ ih => exact .consumeLin ih
  | mkPair hs _ _ ih1 ih2 => exact .mkPair (poly_env_split_subst hkind hs) ih1 ih2
  | letPair hs _ _ ih1 ih2 => exact .letPair (poly_env_split_subst hkind hs) ih1 ih2
  | letIn hs _ _ ih1 ih2 => exact .letIn (poly_env_split_subst hkind hs) ih1 ih2
  | refine _ hvalid ih =>
      refine .refine ih ?_
      intro ρ n c d hρ he
      exact hvalid σ ρ n c d hkind hρ he
  | unrefine _ ih => exact .unrefine ih
  | ghostBlock _ _ ihg ihb =>
      exact .ghostBlock (has_type_weakening (env_subst_polyNonLinOnly_le hkind _) ihg) ihb

/-!
  ## Section 3: Mutable `inout` Borrowing & Disjoint Frame Preservation (`inout_frame_preservation`)

  Formalizes Core Taut's exclusive MVS `inout` parameter passing (`fn bump(inout x T)`):
  borrowing slot `k : τ` exclusively out of typing environment `Γ` yields an isolated
  update sub-environment `Γ_upd` where slot `k` is replaced by its new value `v' : τ`
  produced by `Eval`. Proves the three Separation-Logic / Law-of-Exclusivity guarantees:
    1. Every disjoint frame slot `j ≠ k` is observationally untouched (`ρ'[j]? = ρ[j]?`).
    2. The updated store remains well-typed (`StoreTyped Γ ρ'`), preserving all refinement
       invariants on both slot `k` and every frame slot `j ≠ k`.
    3. Exact linear resource conservation holds across the `inout` mutation step
       (`storeLinCount ρ' + d = storeLinCount ρ + c`).
-/

/-- Pure functional update of store slot `k` to new value `v'`. -/
def storeUpdate : Store → Nat → Val → Store
  | [], _, _ => []
  | _ :: ρ, 0, v' => v' :: ρ
  | u :: ρ, k + 1, v' => u :: storeUpdate ρ k v'

/-- Total live linear tokens across all slots of a runtime store. -/
def storeLinCount : Store → Nat
  | [] => 0
  | v :: ρ => v.linCount + storeLinCount ρ

/-- Exclusive extraction of live slot `k : some τ` from `Γ`, producing `Γ_focus` which retains
    ONLY slot `k : some τ` plus unrestricted read-only frame bindings (all other linear bindings
    in the outer frame are masked to `none`, enforcing Law of Exclusivity). -/
inductive InoutBorrow : TyEnv → Nat → Ty → TyEnv → Prop where
  | zero {τ : Ty} {Γ : TyEnv} :
      InoutBorrow (some τ :: Γ) 0 τ (some τ :: nonLinOnly Γ)
  | succNone {Γ Γf : TyEnv} {k : Nat} {τ : Ty} :
      InoutBorrow Γ k τ Γf →
      InoutBorrow (none :: Γ) (k + 1) τ (none :: Γf)
  | succUnr {σ τ : Ty} {Γ Γf : TyEnv} {k : Nat} :
      σ.isUnrestricted = true →
      InoutBorrow Γ k τ Γf →
      InoutBorrow (some σ :: Γ) (k + 1) τ (some σ :: Γf)
  | succLin {σ τ : Ty} {Γ Γf : TyEnv} {k : Nat} :
      InoutBorrow Γ k τ Γf →
      InoutBorrow (some σ :: Γ) (k + 1) τ (none :: Γf)

theorem inout_borrow_focus_store {Γ Γf : TyEnv} {k : Nat} {τ : Ty} {ρ : Store}
    (hb : InoutBorrow Γ k τ Γf) (ht : StoreTyped Γ ρ) : StoreTyped Γf ρ := by
  induction hb generalizing ρ with
  | zero =>
      cases ht with
      | consSome hv hrest => exact .consSome hv (store_typed_nonLinOnly hrest)
  | succNone _ ih =>
      cases ht with
      | consNone hrest => exact .consNone (ih hrest)
  | succUnr _ _ ih =>
      cases ht with
      | consSome hv hrest => exact .consSome hv (ih hrest)
  | succLin _ ih =>
      cases ht with
      | consSome _ hrest => exact .consNone (ih hrest)

theorem inout_borrow_linCount {Γ Γf : TyEnv} {k : Nat} {τ : Ty}
    (hb : InoutBorrow Γ k τ Γf) : envLinCount Γf = τ.linCount := by
  induction hb with
  | @zero τ' Γ' =>
      have h0 : envLinCount (nonLinOnly Γ') = 0 :=
        (env_unrestricted_iff_linCount_zero (nonLinOnly Γ')).mp (nonLinOnly_unrestricted Γ')
      simp [envLinCount, h0]
  | succNone _ ih => simpa [envLinCount] using ih
  | succUnr hu _ ih =>
      have h0 : _ = 0 := (Ty.unrestricted_iff_linCount_zero _).mp hu
      simp [envLinCount, h0, ih]
  | succLin _ ih => simpa [envLinCount] using ih

theorem storeUpdate_ne : ∀ (ρ : Store) (k j : Nat) (v' : Val),
    j ≠ k → (storeUpdate ρ k v')[j]? = ρ[j]?
  | [], _, _, _, _ => by simp [storeUpdate]
  | _ :: ρ, 0, 0, _, hne => absurd rfl hne
  | _ :: ρ, 0, _ + 1, _, _ => rfl
  | _ :: ρ, _ + 1, 0, _, _ => rfl
  | _ :: ρ, k + 1, j + 1, v', hne => by
      have hne' : j ≠ k := fun h => hne (congrArg Nat.succ h)
      exact storeUpdate_ne ρ k j v' hne'

theorem inout_borrow_storeUpdate_typed_and_lin {Γ Γf : TyEnv} {k : Nat} {τ : Ty}
    {ρ : Store} {v' : Val}
    (hb : InoutBorrow Γ k τ Γf) (ht : StoreTyped Γ ρ) (hv' : ValHasType v' τ) :
    StoreTyped Γ (storeUpdate ρ k v') ∧
    storeLinCount (storeUpdate ρ k v') + τ.linCount = storeLinCount ρ + v'.linCount := by
  induction hb generalizing ρ with
  | zero =>
      cases ht with
      | consSome hv hrest =>
          have hlin := val_linCount_eq_ty_linCount hv
          refine ⟨.consSome hv' hrest, ?_⟩
          simp [storeUpdate, storeLinCount, hlin]
          omega
  | succNone _ ih =>
      cases ht with
      | consNone hrest =>
          obtain ⟨ht', hlc⟩ := ih hrest hv'
          refine ⟨.consNone ht', ?_⟩
          simp [storeUpdate, storeLinCount]
          omega
  | succUnr _ _ ih =>
      cases ht with
      | consSome hv hrest =>
          obtain ⟨ht', hlc⟩ := ih hrest hv'
          refine ⟨.consSome hv ht', ?_⟩
          simp [storeUpdate, storeLinCount]
          omega
  | succLin _ ih =>
      cases ht with
      | consSome hv hrest =>
          obtain ⟨ht', hlc⟩ := ih hrest hv'
          refine ⟨.consSome hv ht', ?_⟩
          simp [storeUpdate, storeLinCount]
          omega

/-- Theorem 7 (D-38): Mutable `inout` Frame-Condition & Linear Conservation Preservation.
    For any exclusive `inout` borrow of slot `k : τ` from a well-typed store `ρ : Γ`,
    evaluating any well-typed update body `e : τ` in the focused environment `Γf` yields
    an updated store `ρ' = storeUpdate ρ k v'` such that:
      (1) Disjoint frame slots `j ≠ k` are bit-for-bit identical (`ρ'[j]? = ρ[j]?`);
      (2) Every binding and refinement invariant in `Γ` is preserved (`StoreTyped Γ ρ'`);
      (3) Linear tokens across the entire store are strictly conserved
          (`storeLinCount ρ' + consumed = storeLinCount ρ + created`). -/
theorem inout_frame_preservation {Γ Γf : TyEnv} {k : Nat} {τ : Ty} {e : Expr}
    {ρ : Store}
    (hb : InoutBorrow Γ k τ Γf)
    (ht_store : StoreTyped Γ ρ)
    (ht_body : HasType Γf .rt e τ) :
    ∃ v' c d,
      Eval ρ e v' c d ∧
      (∀ j, j ≠ k → (storeUpdate ρ k v')[j]? = ρ[j]?) ∧
      StoreTyped Γ (storeUpdate ρ k v') ∧
      storeLinCount (storeUpdate ρ k v') + d = storeLinCount ρ + c := by
  have hρf : StoreTyped Γf ρ := inout_borrow_focus_store hb ht_store
  obtain ⟨v', c, d, hev, hv', hcons⟩ := core_taut_progress_and_preservation ht_body hρf
  obtain ⟨ht', hlin⟩ := inout_borrow_storeUpdate_typed_and_lin hb ht_store hv'
  have hfocus_lin : envLinCount Γf = τ.linCount := inout_borrow_linCount hb
  refine ⟨v', c, d, hev, fun j hne => storeUpdate_ne ρ k j v' hne, ht', ?_⟩
  omega

/-!
## 10. `StateMachine` Inductive Invariant & Zero-Byte Ghost-Erasure Bisimulation (`D-42`)

Models Taut's `@verify.model_check` / `StateMachine` verification (`D-11`/`D-21`/`D-33`),
where each machine state pairs an observable runtime component `R` with an erased ghost
component `G`. We mechanize:
  (1) Inductive invariant soundness across all arbitrarily long reachable traces;
  (2) Zero-byte ghost-erasure simulation: under ghost non-interference (runtime transitions
      depend only on observable `R`), every reachable full execution projects onto a valid
      erased runtime trace carrying the exact same observable states and projected safety
      invariant `∃ g, Inv (r, g)`.
-/

structure StateMachine (R G Act : Type) where
  init : R × G → Prop
  step : Act → R × G → R × G → Prop

inductive SMReach {R G Act : Type} (sm : StateMachine R G Act) : R × G → Prop where
  | init {s} : sm.init s → SMReach sm s
  | step {a s s'} : SMReach sm s → sm.step a s s' → SMReach sm s'

structure ErasedMachine (R Act : Type) where
  init : R → Prop
  step : Act → R → R → Prop

inductive ObsReach {R Act : Type} (em : ErasedMachine R Act) : R → Prop where
  | init {r} : em.init r → ObsReach em r
  | step {a r r'} : ObsReach em r → em.step a r r' → ObsReach em r'

def EraseSM {R G Act : Type} (sm : StateMachine R G Act) : ErasedMachine R Act where
  init r := ∃ g, sm.init (r, g)
  step a r r' := ∃ g g', sm.step a (r, g) (r', g')

/-- Ghost non-interference: observable runtime transitions are independent of ghost state `G`. -/
def GhostNonInterfering {R G Act : Type} (sm : StateMachine R G Act) : Prop :=
  ∀ a r g₁ g₂ r' g', sm.step a (r, g₁) (r', g') → ∃ g₂', sm.step a (r, g₂) (r', g₂')

theorem sm_reach_implies_obs_reach {R G Act : Type} {sm : StateMachine R G Act}
    {r : R} {g : G} (hr : SMReach sm (r, g)) : ObsReach (EraseSM sm) r := by
  generalize hs : (r, g) = s at hr
  induction hr generalizing r g with
  | init h0 =>
      subst hs
      exact .init ⟨g, h0⟩
  | @step a s₁ s₂ _ hst ih =>
      rcases s₁ with ⟨r₁, g₁⟩
      subst hs
      exact .step (ih rfl) ⟨g₁, g, hst⟩

theorem obs_reach_lifts_under_non_interference {R G Act : Type} {sm : StateMachine R G Act}
    (hni : GhostNonInterfering sm) {r : R} (ho : ObsReach (EraseSM sm) r) :
    ∃ g, SMReach sm (r, g) := by
  induction ho with
  | init h0 =>
      rcases h0 with ⟨g, hg⟩
      exact ⟨g, .init hg⟩
  | @step a r₁ r₂ _ hst ih =>
      rcases ih with ⟨g₁, hreach⟩
      rcases hst with ⟨g_any, g', hstep_any⟩
      rcases hni a r₁ g_any g₁ r₂ g' hstep_any with ⟨g₂, hstep₂⟩
      exact ⟨g₂, .step hreach hstep₂⟩

/-- Theorem 8 (D-42): `StateMachine` Inductive Invariant & Zero-Byte Ghost-Erasure Bisimulation.
    For any `StateMachine` whose transitions satisfy `GhostNonInterfering` and any inductive
    invariant `Inv : R × G → Prop`:
      (1) `Inv` holds on every reachable full state `(r, g)`;
      (2) Reachability is bisimilar between the full state machine and its zero-byte ghost-erased
          runtime projection (`(∃ g, SMReach sm (r, g)) ↔ ObsReach (EraseSM sm) r`);
      (3) Every erased runtime reachable state `r` satisfies the projected invariant `∃ g, Inv (r, g)`. -/
theorem state_machine_inductive_and_ghost_erasure_soundness
    {R G Act : Type} (sm : StateMachine R G Act) (Inv : R × G → Prop)
    (h_init : ∀ s, sm.init s → Inv s)
    (h_ind : ∀ a s s', Inv s → sm.step a s s' → Inv s')
    (h_ni : GhostNonInterfering sm) :
    (∀ s, SMReach sm s → Inv s) ∧
    (∀ r, (∃ g, SMReach sm (r, g)) ↔ ObsReach (EraseSM sm) r) ∧
    (∀ r, ObsReach (EraseSM sm) r → ∃ g, Inv (r, g)) := by
  have h_inv : ∀ s, SMReach sm s → Inv s := by
    intro s hr
    induction hr with
    | init h0 => exact h_init _ h0
    | step _ hst ih => exact h_ind _ _ _ ih hst
  have h_bisim : ∀ r, (∃ g, SMReach sm (r, g)) ↔ ObsReach (EraseSM sm) r := by
    intro r
    constructor
    · rintro ⟨g, hr⟩
      exact sm_reach_implies_obs_reach hr
    · intro ho
      exact obs_reach_lifts_under_non_interference h_ni ho
  refine ⟨h_inv, h_bisim, ?_⟩
  intro r ho
  rcases (h_bisim r).mpr ho with ⟨g, hr⟩
  exact ⟨g, h_inv (r, g) hr⟩

/-!
## 11. Biased-RC Ownership, Irreversible Promotion & Exact-Once Free Soundness (`D-42`)

Models Taut's `D-11`/`D-34` Biased Reference Counting (`TautObj.rc = (owner_tid << 32) | local_rc`
on thread-local objects vs promoted atomic RC after cross-thread send):
  - Thread-local `inc`/`dec` executes lock-free only on the owning thread `owner`.
  - Sending across threads performs a one-way `promote` to atomic RC (`promoted n`).
  - Mutable in-place CoW reuse (`mutInPlace tid`) is permitted ONLY when `state = .local tid 1`
    (owner-exclusive unique) or `state = .promoted 1` (globally unique atomic RC).
  - Deallocation occurs at most once (`frees ≤ 1`), strictly when `rc` drops from `1` to `0`,
    and `.freed` is an absorbing terminal state (zero UAF, zero double-free).
-/

inductive RcState where
  | local (owner : Nat) (cnt : Nat)
  | promoted (cnt : Nat)
  | freed
  deriving DecidableEq

structure HeapObj where
  state : RcState
  frees : Nat
  deriving DecidableEq

def HeapObj.liveCount : HeapObj → Nat
  | ⟨.local _ n, _⟩ => n
  | ⟨.promoted n, _⟩ => n
  | ⟨.freed, _⟩ => 0

def HeapObj.isLocal : HeapObj → Prop
  | ⟨.local _ _, _⟩ => True
  | _ => False

def HeapObj.isPromoted : HeapObj → Prop
  | ⟨.promoted _, _⟩ => True
  | _ => False

def allocObj (owner : Nat) : HeapObj :=
  ⟨.local owner 1, 0⟩

inductive RcOp where
  | incLocal (tid : Nat)
  | decLocal (tid : Nat)
  | promote
  | incAtomic
  | decAtomic
  | mutInPlace (tid : Nat)
  deriving DecidableEq

inductive RcStep : HeapObj → RcOp → HeapObj → Prop where
  | incLocal {owner n f} (hpos : n ≥ 1) :
      RcStep ⟨.local owner n, f⟩ (.incLocal owner) ⟨.local owner (n + 1), f⟩
  | decLocalKeep {owner n f} (hpos : n ≥ 1) :
      RcStep ⟨.local owner (n + 1), f⟩ (.decLocal owner) ⟨.local owner n, f⟩
  | decLocalFree {owner f} :
      RcStep ⟨.local owner 1, f⟩ (.decLocal owner) ⟨.freed, f + 1⟩
  | promote {owner n f} (hpos : n ≥ 1) :
      RcStep ⟨.local owner n, f⟩ .promote ⟨.promoted n, f⟩
  | incAtomic {n f} (hpos : n ≥ 1) :
      RcStep ⟨.promoted n, f⟩ .incAtomic ⟨.promoted (n + 1), f⟩
  | decAtomicKeep {n f} (hpos : n ≥ 1) :
      RcStep ⟨.promoted (n + 1), f⟩ .decAtomic ⟨.promoted n, f⟩
  | decAtomicFree {f} :
      RcStep ⟨.promoted 1, f⟩ .decAtomic ⟨.freed, f + 1⟩
  | mutLocalUnique {owner f} :
      RcStep ⟨.local owner 1, f⟩ (.mutInPlace owner) ⟨.local owner 1, f⟩
  | mutPromotedUnique {tid f} :
      RcStep ⟨.promoted 1, f⟩ (.mutInPlace tid) ⟨.promoted 1, f⟩

inductive RcReach : HeapObj → HeapObj → Prop where
  | refl (o : HeapObj) : RcReach o o
  | step {o₁ o₂ o₃ : HeapObj} {op : RcOp} :
      RcReach o₁ o₂ → RcStep o₂ op o₃ → RcReach o₁ o₃

def RcWellFormed (o : HeapObj) : Prop :=
  (o.state = .freed ∧ o.frees = 1) ∨ (o.liveCount ≥ 1 ∧ o.frees = 0)

theorem rc_step_preserves_wf {o o' : HeapObj} {op : RcOp}
    (hwf : RcWellFormed o) (hst : RcStep o op o') : RcWellFormed o' := by
  cases hst with
  | incLocal hpos =>
      rcases hwf with ⟨hfreed, _⟩ | ⟨_, hf0⟩
      · cases hfreed
      · right; exact ⟨by simp [HeapObj.liveCount], hf0⟩
  | decLocalKeep hpos =>
      rcases hwf with ⟨hfreed, _⟩ | ⟨_, hf0⟩
      · cases hfreed
      · right; exact ⟨by simp [HeapObj.liveCount]; omega, hf0⟩
  | decLocalFree =>
      rcases hwf with ⟨hfreed, _⟩ | ⟨_, hf0⟩
      · cases hfreed
      · left; exact ⟨rfl, congrArg (· + 1) hf0⟩
  | promote hpos =>
      rcases hwf with ⟨hfreed, _⟩ | ⟨_, hf0⟩
      · cases hfreed
      · right; exact ⟨by simp [HeapObj.liveCount]; omega, hf0⟩
  | incAtomic hpos =>
      rcases hwf with ⟨hfreed, _⟩ | ⟨_, hf0⟩
      · cases hfreed
      · right; exact ⟨by simp [HeapObj.liveCount], hf0⟩
  | decAtomicKeep hpos =>
      rcases hwf with ⟨hfreed, _⟩ | ⟨_, hf0⟩
      · cases hfreed
      · right; exact ⟨by simp [HeapObj.liveCount]; omega, hf0⟩
  | decAtomicFree =>
      rcases hwf with ⟨hfreed, _⟩ | ⟨_, hf0⟩
      · cases hfreed
      · left; exact ⟨rfl, congrArg (· + 1) hf0⟩
  | mutLocalUnique => exact hwf
  | mutPromotedUnique => exact hwf

theorem rc_freed_absorbing {o' : HeapObj} {f : Nat} {op : RcOp}
    (hst : RcStep ⟨.freed, f⟩ op o') : False := by
  cases hst

theorem rc_promoted_never_reverts {o₁ o₂ : HeapObj}
    (hp : o₁.isPromoted) (hr : RcReach o₁ o₂) : ¬ o₂.isLocal := by
  have hstep_not_local : ∀ {a b : HeapObj} {op : RcOp}, ¬ a.isLocal → RcStep a op b → ¬ b.isLocal := by
    intro a b op hnl hst
    cases hst with
    | incLocal _ => exact absurd trivial hnl
    | decLocalKeep _ => exact absurd trivial hnl
    | decLocalFree => exact absurd trivial hnl
    | promote _ => exact absurd trivial hnl
    | incAtomic _ => simp [HeapObj.isLocal]
    | decAtomicKeep _ => simp [HeapObj.isLocal]
    | decAtomicFree => simp [HeapObj.isLocal]
    | mutLocalUnique => exact absurd trivial hnl
    | mutPromotedUnique => simp [HeapObj.isLocal]
  have h1 : ¬ o₁.isLocal := by
    cases o₁ with
    | mk st f =>
        cases st <;> simp [HeapObj.isPromoted, HeapObj.isLocal] at hp ⊢
  induction hr with
  | refl => exact h1
  | step _ hst ih => exact hstep_not_local ih hst

/-- Theorem 9 (D-42): Biased-RC Ownership, Irreversible Promotion & Exact-Once Free Soundness.
    Starting from any freshly allocated thread-local object `allocObj owner`:
      (1) Every reachable object state satisfies `RcWellFormed`: either live with `liveCount ≥ 1`
          and `frees = 0`, or `.freed` with `frees = 1` (exact-once deallocation, zero double-free);
      (2) `.freed` is strictly absorbing — no operation can read, mutate, or re-free a freed slot
          (zero use-after-free);
      (3) Promotion to atomic RC is monotone and irreversible — no promoted object ever reverts
          to thread-local non-atomic RC;
      (4) Any in-place mutable CoW step `mutInPlace tid` requires unique ownership (`liveCount = 1`)
          and, if unpromoted (`state = .local owner n`), strictly `tid = owner`. -/
theorem biased_rc_ownership_and_promotion_soundness (owner : Nat) :
    (∀ o, RcReach (allocObj owner) o → RcWellFormed o) ∧
    (∀ f op o', ¬ RcStep ⟨.freed, f⟩ op o') ∧
    (∀ o₁ o₂, o₁.isPromoted → RcReach o₁ o₂ → ¬ o₂.isLocal) ∧
    (∀ o tid o', RcStep o (.mutInPlace tid) o' →
      o.liveCount = 1 ∧ (∀ own n, o.state = .local own n → tid = own)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro o hr
    induction hr with
    | refl =>
        right
        exact ⟨by simp [allocObj, HeapObj.liveCount], rfl⟩
    | step _ hst ih =>
        exact rc_step_preserves_wf ih hst
  · intro f op o' hst
    exact rc_freed_absorbing hst
  · intro o₁ o₂ hp hr
    exact rc_promoted_never_reverts hp hr
  · intro o tid o' hst
    cases hst with
    | mutLocalUnique =>
        refine ⟨rfl, ?_⟩
        intro own n heq
        cases heq
        rfl
    | mutPromotedUnique =>
        refine ⟨rfl, ?_⟩
        intro own n heq
        cases heq

/-!
  ## Section 6: Perceus FIP In-Place Reuse & 3-Bit Recursive Record Drop Soundness (D-43)

  Formalizes the 3-bit record pre-header state machine (`ptr[-8]`) used by `taut-mir::perceus`
  and `taut-kova::drop_ir` (`@__kova_drop_rec_*`):
    - `0` (`dropped`): already released (strictly absorbing idempotent no-op)
    - `1` (`heapUnique`): heap-allocated, locally unique (drops children + frees shell once)
    - `2` (`shared`): aliased across >= 2 owners (no-op on drop; triggers CoW clone on write)
    - `3` (`heapSlotOwned`): heap-allocated, exclusively owned by 1 parent slot (drops + frees once)
    - `5` (`stackUnique`): stack-allocated `agg_slots` (drops children, NEVER calls `free`!)
-/

inductive RecHdr where
  | dropped       -- 0b000 = 0
  | heapUnique    -- 0b001 = 1
  | shared        -- 0b010 = 2
  | heapSlotOwned -- 0b011 = 3
  | stackUnique   -- 0b101 = 5
  deriving DecidableEq

def RecHdr.code : RecHdr → Nat
  | .dropped       => 0
  | .heapUnique    => 1
  | .shared        => 2
  | .heapSlotOwned => 3
  | .stackUnique   => 5

def RecHdr.isUniqueBit (h : RecHdr) : Bool := (h.code % 2) == 1
def RecHdr.isStackBit  (h : RecHdr) : Bool := ((h.code / 4) % 2) == 1

structure RecNode where
  hdr          : RecHdr
  cowChildren  : Nat
  frees        : Nat
  cowsReleased : Nat
  deriving DecidableEq

/-- Exact transition of `@__kova_drop_rec_<Rec>(p, keep)` when `p ≠ NULL ∧ p ≠ keep`. -/
def dropRecNode (r : RecNode) : RecNode :=
  if r.hdr.isUniqueBit then
    let shellFree := if r.hdr.isStackBit then 0 else 1
    { hdr := .dropped
      cowChildren := 0
      frees := r.frees + shellFree
      cowsReleased := r.cowsReleased + r.cowChildren }
  else
    r

/-- FBIP in-place reuse (`reuse_from`) on a unique heap cell: 0 net allocations. -/
def fipReuseCell (r : RecNode) (newCows : Nat) : Option (RecNode × Nat) :=
  if r.hdr.isUniqueBit && !r.hdr.isStackBit then
    some ({ hdr := .heapUnique
            cowChildren := newCows
            frees := r.frees
            cowsReleased := r.cowsReleased + r.cowChildren }, 0)
  else
    none

/-- Theorem 10 (D-43): Perceus FIP In-Place Reuse & 3-Bit Recursive Record Drop Soundness.
    Proves all four operational safety invariants of `@__kova_drop_rec_*` and FBIP reuse:
      (1) Stack-slot safety: dropping a `stackUnique` (5) record releases all `cowChildren`
          and marks `dropped` (0) while performing ZERO `free` calls (`frees` unchanged);
      (2) Shared isolation: dropping a `shared` (2) record is an exact no-op;
      (3) Idempotent exact-once free: dropping a fresh `heapUnique` (1) or `heapSlotOwned` (3)
          record frees its shell exactly once (`frees = 1`), releases all `cowChildren`, and
          dropping again is an exact no-op (`dropRecNode (dropRecNode r) = dropRecNode r`);
      (4) FBIP reuse conservation: reusing any unique heap cell (`1` or `3`) incurs `0` net
          heap allocations and yields a fresh `heapUnique` (1) cell. -/
theorem perceus_fip_reuse_and_recursive_drop_soundness :
    (∀ k f cr,
      let r : RecNode := ⟨.stackUnique, k, f, cr⟩
      (dropRecNode r).hdr = .dropped ∧
      (dropRecNode r).frees = f ∧
      (dropRecNode r).cowsReleased = cr + k) ∧
    (∀ k f cr,
      let r : RecNode := ⟨.shared, k, f, cr⟩
      dropRecNode r = r) ∧
    (∀ r : RecNode, dropRecNode (dropRecNode r) = dropRecNode r) ∧
    (∀ h k, (h = .heapUnique ∨ h = .heapSlotOwned) →
      let r : RecNode := ⟨h, k, 0, 0⟩
      (dropRecNode r).hdr = .dropped ∧
      (dropRecNode r).frees = 1 ∧
      (dropRecNode r).cowsReleased = k) ∧
    (∀ h k newK, (h = .heapUnique ∨ h = .heapSlotOwned) →
      let r : RecNode := ⟨h, k, 0, 0⟩
      ∃ r', fipReuseCell r newK = some (r', 0) ∧ r'.hdr = .heapUnique ∧ r'.frees = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k f cr
    simp [dropRecNode, RecHdr.isUniqueBit, RecHdr.isStackBit, RecHdr.code]
  · intro k f cr
    simp [dropRecNode, RecHdr.isUniqueBit, RecHdr.code]
  · intro r
    cases r with
    | mk h k f cr =>
        cases h <;> simp [dropRecNode, RecHdr.isUniqueBit, RecHdr.isStackBit, RecHdr.code]
  · intro h k hh
    rcases hh with rfl | rfl <;>
      simp [dropRecNode, RecHdr.isUniqueBit, RecHdr.isStackBit, RecHdr.code]
  · intro h k newK hh
    rcases hh with rfl | rfl <;>
      exact ⟨{ hdr := .heapUnique, cowChildren := newK, frees := 0, cowsReleased := k },
        by simp [fipReuseCell, RecHdr.isUniqueBit, RecHdr.isStackBit, RecHdr.code], rfl, rfl⟩

/-!
  ## Section 7: Generic Monomorphization Typing & Big-Step Evaluation Preservation (D-43)
-/

/-- Theorem 11 (D-43): Generic Monomorphization Soundness.
    Every kind-respecting monomorphization `σ : Nat → Ty` of a well-typed polymorphic runtime
    expression `PolyHasType Δ Γ .rt e τ` preserves BOTH concrete typing AND terminating big-step
    operational evaluation with canonical value typing and exact-once linear resource conservation. -/
theorem generic_monomorphization_soundness
    {Δ : Nat → Bool} {σ : Nat → Ty} {Γ : PolyTyEnv} {e : Expr} {τ : PolyTy} {ρ : Store}
    (hkind : SubstRespectsKind Δ σ)
    (ht : PolyHasType Δ Γ .rt e τ)
    (hρ : StoreTyped (envSubst σ Γ) ρ) :
    HasType (envSubst σ Γ) .rt e (τ.subst σ) ∧
    ∃ v c d,
      Eval ρ e v c d ∧
      ValHasType v (τ.subst σ) ∧
      v.linCount + d = envLinCount (envSubst σ Γ) + c := by
  have hmono : HasType (envSubst σ Γ) .rt e (τ.subst σ) :=
    subst_type_preservation hkind ht
  exact ⟨hmono, core_taut_progress_and_preservation hmono hρ⟩

/-!
  ## Section 8: Comptime Hygienic Expansion Alpha-Equivalence & Non-Capture Soundness (D-43)

  Formalizes hygienic `quote expr` / `comptime` expansion via De Bruijn index lifting
  `shiftExpr cutoff delta e`: splicing a macro body inside an arbitrary caller scope with
  `ρ_caller` fresh local bindings shifts free indices above `cutoff` by `ρ_caller.length` while
  leaving macro-internal binders (`i < cutoff`) invariant. Proves exact operational equivalence
  (`Eval (ρ_caller ++ ρ_def) (shiftExpr 0 ρ_caller.length e) v c d ↔ Eval ρ_def e v c d`) — zero
  accidental variable capture!
-/

def shiftExpr (cutoff delta : Nat) : Expr → Expr
  | .litInt n       => .litInt n
  | .litBool b      => .litBool b
  | .var i          => .var (if i < cutoff then i else i + delta)
  | .add a b        => .add (shiftExpr cutoff delta a) (shiftExpr cutoff delta b)
  | .lt a b         => .lt (shiftExpr cutoff delta a) (shiftExpr cutoff delta b)
  | .ite c t f      => .ite (shiftExpr cutoff delta c) (shiftExpr cutoff delta t) (shiftExpr cutoff delta f)
  | .mkLin          => .mkLin
  | .consumeLin e   => .consumeLin (shiftExpr cutoff delta e)
  | .mkPair a b     => .mkPair (shiftExpr cutoff delta a) (shiftExpr cutoff delta b)
  | .letPair e1 e2  => .letPair (shiftExpr cutoff delta e1) (shiftExpr (cutoff + 2) delta e2)
  | .letIn e1 e2    => .letIn (shiftExpr cutoff delta e1) (shiftExpr (cutoff + 1) delta e2)
  | .refine p e     => .refine p (shiftExpr cutoff delta e)
  | .unrefine e     => .unrefine (shiftExpr cutoff delta e)
  | .ghostBlock g b => .ghostBlock (shiftExpr cutoff delta g) (shiftExpr cutoff delta b)

theorem list_getElem?_insert_shift (ρ₁ ρ_ins ρ₂ : Store) (i : Nat) :
    (ρ₁ ++ ρ_ins ++ ρ₂)[if i < ρ₁.length then i else i + ρ_ins.length]? = (ρ₁ ++ ρ₂)[i]? := by
  by_cases hlt : i < ρ₁.length
  · simp only [hlt, ↓reduceIte]
    rw [List.append_assoc, List.getElem?_append_left hlt, List.getElem?_append_left hlt]
  · simp only [hlt, ↓reduceIte]
    have hge : ρ₁.length ≤ i := Nat.le_of_not_lt hlt
    have hge2 : (ρ₁ ++ ρ_ins).length ≤ i + ρ_ins.length := by
      simp only [List.length_append]; omega
    rw [List.getElem?_append_right hge2, List.getElem?_append_right hge]
    congr 1
    simp only [List.length_append]
    omega

theorem eval_shift_forward {e : Expr} {ρ₁ ρ_ins ρ₂ : Store} {v : Val} {c d : Nat}
    (he : Eval (ρ₁ ++ ρ₂) e v c d) :
    Eval (ρ₁ ++ ρ_ins ++ ρ₂) (shiftExpr ρ₁.length ρ_ins.length e) v c d := by
  generalize hρ : ρ₁ ++ ρ₂ = ρ at he
  induction he generalizing ρ₁ ρ₂ with
  | litInt _ n => exact .litInt _ n
  | litBool _ b => exact .litBool _ b
  | var hget =>
      subst hρ
      apply Eval.var
      rw [list_getElem?_insert_shift]
      exact hget
  | add _ _ ih1 ih2 => exact .add (ih1 hρ) (ih2 hρ)
  | lt _ _ ih1 ih2 => exact .lt (ih1 hρ) (ih2 hρ)
  | iteTrue _ _ ihc iht => exact .iteTrue (ihc hρ) (iht hρ)
  | iteFalse _ _ ihc ihf => exact .iteFalse (ihc hρ) (ihf hρ)
  | mkLin _ => exact .mkLin _
  | consumeLin _ ih => exact .consumeLin (ih hρ)
  | mkPair _ _ ih1 ih2 => exact .mkPair (ih1 hρ) (ih2 hρ)
  | @letPair _ e1 e2 v1 v2 _ _ _ _ _ _ _ ih1 ih2 =>
      subst hρ
      have h1 := ih1 rfl
      have h2 := ih2 (ρ₁ := v2 :: v1 :: ρ₁) (ρ₂ := ρ₂) rfl
      simpa [shiftExpr, List.length_cons, Nat.add_assoc] using Eval.letPair h1 h2
  | @letIn _ e1 e2 v1 _ _ _ _ _ _ _ ih1 ih2 =>
      subst hρ
      have h1 := ih1 rfl
      have h2 := ih2 (ρ₁ := v1 :: ρ₁) (ρ₂ := ρ₂) rfl
      simpa [shiftExpr, List.length_cons] using Eval.letIn h1 h2
  | refine _ ih => exact .refine (ih hρ)
  | unrefine _ ih => exact .unrefine (ih hρ)
  | ghostBlock _ ih => exact .ghostBlock (ih hρ)

theorem eval_shift_backward :
    ∀ (e : Expr) (ρ₁ ρ_ins ρ₂ : Store) (v : Val) (c d : Nat),
      Eval (ρ₁ ++ ρ_ins ++ ρ₂) (shiftExpr ρ₁.length ρ_ins.length e) v c d →
      Eval (ρ₁ ++ ρ₂) e v c d
  | .litInt n, _, _, _, _, _, _, he => by cases he; exact .litInt _ n
  | .litBool b, _, _, _, _, _, _, he => by cases he; exact .litBool _ b
  | .var i, ρ₁, ρ_ins, ρ₂, v, c, d, he => by
      cases he with
      | var hget =>
          rw [list_getElem?_insert_shift] at hget
          exact .var hget
  | .add a b, ρ₁, ρ_ins, ρ₂, v, c, d, he => by
      cases he with
      | add h1 h2 => exact .add (eval_shift_backward a _ _ _ _ _ _ h1) (eval_shift_backward b _ _ _ _ _ _ h2)
  | .lt a b, ρ₁, ρ_ins, ρ₂, v, c, d, he => by
      cases he with
      | lt h1 h2 => exact .lt (eval_shift_backward a _ _ _ _ _ _ h1) (eval_shift_backward b _ _ _ _ _ _ h2)
  | .ite ec et ef, ρ₁, ρ_ins, ρ₂, v, c, d, he => by
      cases he with
      | iteTrue hc ht =>
          exact .iteTrue (eval_shift_backward ec _ _ _ _ _ _ hc) (eval_shift_backward et _ _ _ _ _ _ ht)
      | iteFalse hc hf =>
          exact .iteFalse (eval_shift_backward ec _ _ _ _ _ _ hc) (eval_shift_backward ef _ _ _ _ _ _ hf)
  | .mkLin, _, _, _, _, _, _, he => by cases he; exact .mkLin _
  | .consumeLin e, ρ₁, ρ_ins, ρ₂, v, c, d, he => by
      cases he with
      | consumeLin h1 => exact .consumeLin (eval_shift_backward e _ _ _ _ _ _ h1)
  | .mkPair a b, ρ₁, ρ_ins, ρ₂, v, c, d, he => by
      cases he with
      | mkPair h1 h2 => exact .mkPair (eval_shift_backward a _ _ _ _ _ _ h1) (eval_shift_backward b _ _ _ _ _ _ h2)
  | .letPair e1 e2, ρ₁, ρ_ins, ρ₂, v, _, _, he => by
      cases he with
      | @letPair _ _ _ v1 v2 _ c1 d1 c2 d2 h1 h2 =>
          have h1' := eval_shift_backward e1 ρ₁ ρ_ins ρ₂ (.pair v1 v2) c1 d1 h1
          have h2_norm : Eval ((v2 :: v1 :: ρ₁) ++ ρ_ins ++ ρ₂)
              (shiftExpr (v2 :: v1 :: ρ₁).length ρ_ins.length e2) v c2 d2 := by
            simpa [List.length_cons, Nat.add_assoc] using h2
          exact .letPair h1' (eval_shift_backward e2 (v2 :: v1 :: ρ₁) ρ_ins ρ₂ v c2 d2 h2_norm)
  | .letIn e1 e2, ρ₁, ρ_ins, ρ₂, v, _, _, he => by
      cases he with
      | @letIn _ _ _ v1 _ c1 d1 c2 d2 h1 h2 =>
          have h1' := eval_shift_backward e1 ρ₁ ρ_ins ρ₂ v1 c1 d1 h1
          have h2_norm : Eval ((v1 :: ρ₁) ++ ρ_ins ++ ρ₂)
              (shiftExpr (v1 :: ρ₁).length ρ_ins.length e2) v c2 d2 := by
            simpa [List.length_cons] using h2
          exact .letIn h1' (eval_shift_backward e2 (v1 :: ρ₁) ρ_ins ρ₂ v c2 d2 h2_norm)
  | .refine p e, ρ₁, ρ_ins, ρ₂, v, c, d, he => by
      cases he with
      | refine h1 => exact .refine (eval_shift_backward e _ _ _ _ _ _ h1)
  | .unrefine e, ρ₁, ρ_ins, ρ₂, v, c, d, he => by
      cases he with
      | unrefine h1 => exact .unrefine (eval_shift_backward e _ _ _ _ _ _ h1)
  | .ghostBlock g b, ρ₁, ρ_ins, ρ₂, v, c, d, he => by
      cases he with
      | ghostBlock h1 => exact .ghostBlock (eval_shift_backward b _ _ _ _ _ _ h1)

theorem shift_eraseGhost_comm (cutoff delta : Nat) :
    ∀ e : Expr, shiftExpr cutoff delta (eraseGhost e) = eraseGhost (shiftExpr cutoff delta e)
  | .litInt _ => rfl
  | .litBool _ => rfl
  | .var _ => rfl
  | .add a b => by simp [shiftExpr, eraseGhost, shift_eraseGhost_comm cutoff delta a, shift_eraseGhost_comm cutoff delta b]
  | .lt a b => by simp [shiftExpr, eraseGhost, shift_eraseGhost_comm cutoff delta a, shift_eraseGhost_comm cutoff delta b]
  | .ite c t f => by
      simp [shiftExpr, eraseGhost,
        shift_eraseGhost_comm cutoff delta c,
        shift_eraseGhost_comm cutoff delta t,
        shift_eraseGhost_comm cutoff delta f]
  | .mkLin => rfl
  | .consumeLin e => by simp [shiftExpr, eraseGhost, shift_eraseGhost_comm cutoff delta e]
  | .mkPair a b => by simp [shiftExpr, eraseGhost, shift_eraseGhost_comm cutoff delta a, shift_eraseGhost_comm cutoff delta b]
  | .letPair e1 e2 => by
      simp [shiftExpr, eraseGhost,
        shift_eraseGhost_comm cutoff delta e1,
        shift_eraseGhost_comm (cutoff + 2) delta e2]
  | .letIn e1 e2 => by
      simp [shiftExpr, eraseGhost,
        shift_eraseGhost_comm cutoff delta e1,
        shift_eraseGhost_comm (cutoff + 1) delta e2]
  | .refine _ e => by simp [shiftExpr, eraseGhost, shift_eraseGhost_comm cutoff delta e]
  | .unrefine e => by simp [shiftExpr, eraseGhost, shift_eraseGhost_comm cutoff delta e]
  | .ghostBlock _ b => by simp [shiftExpr, eraseGhost, shift_eraseGhost_comm cutoff delta b]

/-- Theorem 12 (D-43): Comptime Hygienic Expansion Non-Capture & Ghost-Erasure Commutation.
    Splicing any macro body `e` into a caller scope containing arbitrary local bindings `ρ_caller`
    via hygienic lifting `shiftExpr 0 ρ_caller.length e`:
      (1) Never captures caller-scope bindings and preserves exact big-step operational evaluation
          `(v, created, consumed)` bi-directionally;
      (2) Commutes strictly with ghost erasure (`eraseGhost`). -/
theorem comptime_hygienic_expansion_soundness
    (e : Expr) (ρ_caller ρ_def : Store) (v : Val) (c d : Nat) :
    (Eval (ρ_caller ++ ρ_def) (shiftExpr 0 ρ_caller.length e) v c d ↔ Eval ρ_def e v c d) ∧
    (shiftExpr 0 ρ_caller.length (eraseGhost e) = eraseGhost (shiftExpr 0 ρ_caller.length e)) := by
  refine ⟨⟨?_, ?_⟩, shift_eraseGhost_comm 0 ρ_caller.length e⟩
  · intro h
    exact eval_shift_backward e [] ρ_caller ρ_def v c d h
  · intro h
    exact eval_shift_forward (ρ₁ := []) (ρ_ins := ρ_caller) (ρ₂ := ρ_def) h

/-!
  ## Section 9: Tracked-Borrow Record Header State Machine Soundness (Theorem 15)

  Formalizes Taut-Kova's tracked-borrow record pre-header state machine (`ptr[-8]`):
    - `DROPPED          = 0`               (`.dropped`)
    - `LOCAL_UNIQUE     = 1`               (`.localUnique`)
    - `SHARED           = 2`               (`.shared`)
    - `SLOT_OWNED       = 3`               (`.slotOwned`)
    - `SLOT_BORROWED(k) = (k <<< 3) ||| 2` (`.slotBorrowed k` for `k ≥ 1`)
    - `STACK            = 5`               (`.stack`)

  Proves inductively across arbitrary transition traces (`TBReach`):
    1. Exact-once shell deallocation (`frees ≤ 1`, absorbing `DROPPED` terminal state — zero double-free);
    2. Zero UAF (never `DROPPED` while any live borrower, slot ref, or local ref holds the record;
       `drop_exclusive_rec_cows` frees ONLY on `SLOT_OWNED` with `borrowers = 0`, promotes
       `SLOT_BORROWED(1) → LOCAL_UNIQUE`, and fails closed `SLOT_BORROWED(k ≥ 2) → SHARED`);
    3. Non-poisoning nested `FieldStore` invariance (`SLOT_OWNED` stays `SLOT_OWNED` under in-place
       child writeback `same_ptr = true`, `LOCAL_UNIQUE → SLOT_OWNED`, non-samePtr aliases → `SHARED`);
    4. Exact bit-encoding injectivity & CoW even/odd parity soundness.
-/

inductive TBRecHdr where
  | dropped               -- 0b000 = 0
  | localUnique           -- 0b001 = 1
  | shared                -- 0b010 = 2
  | slotOwned             -- 0b011 = 3
  | slotBorrowed (k : Nat) -- (k <<< 3) ||| 2 for k ≥ 1
  | stack                 -- 0b101 = 5

def TBRecHdr.valid : TBRecHdr → Prop
  | .slotBorrowed k => k ≥ 1
  | _               => True

def TBRecHdr.code : TBRecHdr → Nat
  | .dropped        => 0
  | .localUnique    => 1
  | .shared         => 2
  | .slotOwned      => 3
  | .slotBorrowed k => (k <<< 3) ||| 2
  | .stack          => 5

theorem tb_slotBorrowed_code_eq (k : Nat) : (k <<< 3) ||| 2 = k * 8 + 2 := by
  rw [Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  have hpow : (2 ^ 3 : Nat) = 8 := rfl
  rw [hpow]
  match i with
  | 0 =>
      have h1 : (k * 8) % 2 = 0 := by omega
      have h2 : (k * 8 + 2) % 2 = 0 := by omega
      simp [Nat.testBit_eq_decide_div_mod_eq, h1, h2]
  | 1 =>
      have h1 : (k * 8) / 2 % 2 = 0 := by omega
      have h2 : (k * 8 / 2 + 1) % 2 = 1 := by omega
      simp [Nat.testBit_eq_decide_div_mod_eq, h1, h2]
  | 2 =>
      have h1 : (k * 8) / 4 % 2 = 0 := by omega
      have h2 : (k * 8 + 2) / 4 % 2 = 0 := by omega
      simp [Nat.testBit_eq_decide_div_mod_eq, h1, h2]
  | n + 3 =>
      have h2 : Nat.testBit 2 (n + 3) = false := by
        apply Nat.testBit_lt_two_pow
        have h8 : 8 ≤ 2 ^ (n + 3) :=
          Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (by omega : 3 ≤ n + 3)
        omega
      rw [h2, Bool.or_false]
      have hdiv : (k * 8 + 2) / 2 ^ (n + 3) = (k * 8) / 2 ^ (n + 3) := by
        have hpow_split : 2 ^ (n + 3) = 8 * 2 ^ n := by
          rw [Nat.pow_add, Nat.mul_comm]
        rw [hpow_split, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        have h8div : (k * 8 + 2) / 8 = k * 8 / 8 := by omega
        rw [h8div]
      simp only [Nat.testBit_eq_decide_div_mod_eq, hdiv]

theorem tb_hdr_code_injective {h₁ h₂ : TBRecHdr}
    (hv₁ : h₁.valid) (hv₂ : h₂.valid) (heq : h₁.code = h₂.code) : h₁ = h₂ := by
  cases h₁ <;> cases h₂ <;>
    simp only [TBRecHdr.code, TBRecHdr.valid, tb_slotBorrowed_code_eq] at hv₁ hv₂ heq
  all_goals try rfl
  all_goals try (exfalso; omega)
  · congr 1; omega

def TBRecHdr.cowTreatsAsShared : TBRecHdr → Bool
  | .dropped        => true
  | .localUnique    => false
  | .shared         => true
  | .slotOwned      => false
  | .slotBorrowed _ => true
  | .stack          => false

theorem tb_hdr_cow_parity (h : TBRecHdr) :
    (h.code % 2 == 0) = h.cowTreatsAsShared := by
  cases h with
  | dropped => rfl
  | localUnique => rfl
  | shared => rfl
  | slotOwned => rfl
  | slotBorrowed k =>
      simp only [TBRecHdr.code, TBRecHdr.cowTreatsAsShared, tb_slotBorrowed_code_eq]
      have hmod : (k * 8 + 2) % 2 = 0 := by omega
      rw [hmod]
      rfl
  | stack => rfl

/-- Runtime + ghost reference accounting state for a tracked-borrow record shell. -/
structure TBRecObj where
  hdr       : TBRecHdr
  slotRefs  : Nat   -- container slot references currently pointing to this record
  borrowers : Nat   -- live tracked local borrow references (from `borrow_slot_rec`)
  localRefs : Nat   -- live local-owner / untrusted-alias references
  frees     : Nat   -- cumulative heap `free(hdr)` count

def TBRecObj.totalLiveRefs (o : TBRecObj) : Nat :=
  o.slotRefs + o.borrowers + o.localRefs

def allocHeapTBRec : TBRecObj :=
  { hdr := .localUnique, slotRefs := 0, borrowers := 0, localRefs := 1, frees := 0 }

def allocStackTBRec : TBRecObj :=
  { hdr := .stack, slotRefs := 0, borrowers := 0, localRefs := 1, frees := 0 }

/-- All runtime operations on a tracked-borrow record header. -/
inductive TBOp where
  | borrowSlotRec                          -- `kova_taut_borrow_slot_rec`
  | releaseRecBorrow                       -- `kova_taut_release_rec_borrow`
  | markRecSlotOwnedField (samePtr : Bool) -- `kova_taut_mark_rec_slot_owned_field(same_ptr)`
  | dropExclusiveRecCows                   -- `kova_taut_drop_exclusive_rec_cows`
  | dropLocalUnique                        -- `@__kova_drop_rec_*` on local heap/stack owner

/-- Exact operational transition relation for the Tracked-Borrow Record Header State Machine. -/
inductive TBStep : TBRecObj → TBOp → TBRecObj → Prop where
  -- `borrow_slot_rec`:
  --   SLOT_OWNED -> SLOT_BORROWED(1), SLOT_BORROWED(k) -> SLOT_BORROWED(k+1),
  --   SHARED -> SHARED, LOCAL_UNIQUE -> SHARED, STACK -> STACK
  | borrowFromSlotOwned {f : Nat} :
      TBStep ⟨.slotOwned, 1, 0, 0, f⟩ .borrowSlotRec ⟨.slotBorrowed 1, 1, 1, 0, f⟩
  | borrowFromSlotBorrowed {k f : Nat} (hk : k ≥ 1) :
      TBStep ⟨.slotBorrowed k, 1, k, 0, f⟩ .borrowSlotRec ⟨.slotBorrowed (k + 1), 1, k + 1, 0, f⟩
  | borrowFromShared {sr b lr f : Nat} (hlive : sr + b + lr ≥ 1) :
      TBStep ⟨.shared, sr, b, lr, f⟩ .borrowSlotRec ⟨.shared, sr, b + 1, lr, f⟩
  | borrowFromLocalUnique {f : Nat} :
      TBStep ⟨.localUnique, 0, 0, 1, f⟩ .borrowSlotRec ⟨.shared, 0, 1, 1, f⟩
  | borrowFromStack {f : Nat} :
      TBStep ⟨.stack, 0, 0, 1, f⟩ .borrowSlotRec ⟨.stack, 0, 0, 1, f⟩

  -- `release_rec_borrow`:
  --   SLOT_BORROWED(1) -> SLOT_OWNED, SLOT_BORROWED(k+1) -> SLOT_BORROWED(k)
  | releaseLastBorrow {f : Nat} :
      TBStep ⟨.slotBorrowed 1, 1, 1, 0, f⟩ .releaseRecBorrow ⟨.slotOwned, 1, 0, 0, f⟩
  | releaseDecBorrow {k f : Nat} (hk : k ≥ 1) :
      TBStep ⟨.slotBorrowed (k + 1), 1, k + 1, 0, f⟩ .releaseRecBorrow ⟨.slotBorrowed k, 1, k, 0, f⟩

  -- `mark_rec_slot_owned_field(same_ptr = true)`:
  --   preserves SLOT_OWNED -> SLOT_OWNED (non-poisoning nested FieldStore!),
  --   LOCAL_UNIQUE -> SLOT_OWNED, preserves SLOT_BORROWED(k)/SHARED/STACK
  | markSamePtrSlotOwned {f : Nat} :
      TBStep ⟨.slotOwned, 1, 0, 0, f⟩ (.markRecSlotOwnedField true) ⟨.slotOwned, 1, 0, 0, f⟩
  | markSamePtrLocalUnique {f : Nat} :
      TBStep ⟨.localUnique, 0, 0, 1, f⟩ (.markRecSlotOwnedField true) ⟨.slotOwned, 1, 0, 0, f⟩
  | markSamePtrSlotBorrowed {k f : Nat} (hk : k ≥ 1) :
      TBStep ⟨.slotBorrowed k, 1, k, 0, f⟩ (.markRecSlotOwnedField true) ⟨.slotBorrowed k, 1, k, 0, f⟩
  | markSamePtrShared {sr b lr f : Nat} (hlive : sr + b + lr ≥ 1) :
      TBStep ⟨.shared, sr, b, lr, f⟩ (.markRecSlotOwnedField true) ⟨.shared, sr, b, lr, f⟩
  | markSamePtrStack {f : Nat} :
      TBStep ⟨.stack, 0, 0, 1, f⟩ (.markRecSlotOwnedField true) ⟨.stack, 0, 0, 1, f⟩

  -- `mark_rec_slot_owned_field(same_ptr = false)`:
  --   LOCAL_UNIQUE -> SLOT_OWNED, otherwise fails closed -> SHARED
  | markDiffPtrLocalUnique {f : Nat} :
      TBStep ⟨.localUnique, 0, 0, 1, f⟩ (.markRecSlotOwnedField false) ⟨.slotOwned, 1, 0, 0, f⟩
  | markDiffPtrSlotOwned {f : Nat} :
      TBStep ⟨.slotOwned, 1, 0, 0, f⟩ (.markRecSlotOwnedField false) ⟨.shared, 2, 0, 0, f⟩
  | markDiffPtrSlotBorrowed {k f : Nat} (hk : k ≥ 1) :
      TBStep ⟨.slotBorrowed k, 1, k, 0, f⟩ (.markRecSlotOwnedField false) ⟨.shared, 2, k, 0, f⟩
  | markDiffPtrShared {sr b lr f : Nat} (hlive : sr + b + lr ≥ 1) :
      TBStep ⟨.shared, sr, b, lr, f⟩ (.markRecSlotOwnedField false) ⟨.shared, sr + 1, b, lr, f⟩
  | markDiffPtrStack {f : Nat} :
      TBStep ⟨.stack, 0, 0, 1, f⟩ (.markRecSlotOwnedField false) ⟨.shared, 1, 0, 1, f⟩

  -- `drop_exclusive_rec_cows`:
  --   frees shell (-> DROPPED) ONLY on SLOT_OWNED (live borrows == 0),
  --   promotes SLOT_BORROWED(1) -> LOCAL_UNIQUE (zero UAF for surviving borrower),
  --   fails closed SLOT_BORROWED(k >= 2) -> SHARED (zero UAF for multiple borrowers),
  --   no-op on SHARED / LOCAL_UNIQUE / STACK
  | dropExclSlotOwnedFree {f : Nat} :
      TBStep ⟨.slotOwned, 1, 0, 0, f⟩ .dropExclusiveRecCows ⟨.dropped, 0, 0, 0, f + 1⟩
  | dropExclBorrowedOnePromote {f : Nat} :
      TBStep ⟨.slotBorrowed 1, 1, 1, 0, f⟩ .dropExclusiveRecCows ⟨.localUnique, 0, 0, 1, f⟩
  | dropExclBorrowedManyShare {k f : Nat} (hk : k ≥ 2) :
      TBStep ⟨.slotBorrowed k, 1, k, 0, f⟩ .dropExclusiveRecCows ⟨.shared, 0, 0, k, f⟩
  | dropExclSharedNoop {sr b lr f : Nat} (hlive : sr + b + lr ≥ 1) :
      TBStep ⟨.shared, sr, b, lr, f⟩ .dropExclusiveRecCows ⟨.shared, sr, b, lr, f⟩
  | dropExclLocalUniqueNoop {f : Nat} :
      TBStep ⟨.localUnique, 0, 0, 1, f⟩ .dropExclusiveRecCows ⟨.localUnique, 0, 0, 1, f⟩
  | dropExclStackNoop {f : Nat} :
      TBStep ⟨.stack, 0, 0, 1, f⟩ .dropExclusiveRecCows ⟨.stack, 0, 0, 1, f⟩

  -- Local unique / stack drop on scope exit:
  | dropLocalUniqueHeap {f : Nat} :
      TBStep ⟨.localUnique, 0, 0, 1, f⟩ .dropLocalUnique ⟨.dropped, 0, 0, 0, f + 1⟩
  | dropLocalStack {f : Nat} :
      TBStep ⟨.stack, 0, 0, 1, f⟩ .dropLocalUnique ⟨.dropped, 0, 0, 0, f⟩
  | dropLocalSharedNoop {sr b lr f : Nat} (hlive : sr + b + lr ≥ 1) :
      TBStep ⟨.shared, sr, b, lr, f⟩ .dropLocalUnique ⟨.shared, sr, b, lr, f⟩

/-- Multi-step reachability over arbitrary finite tracked-borrow transition traces. -/
inductive TBReach : TBRecObj → TBRecObj → Prop where
  | refl (o : TBRecObj) : TBReach o o
  | step {o₁ o₂ o₃ : TBRecObj} {op : TBOp} :
      TBReach o₁ o₂ → TBStep o₂ op o₃ → TBReach o₁ o₃

/-- Inductive state invariant of the Tracked-Borrow Record Header State Machine. -/
def TBRecWellFormed (o : TBRecObj) : Prop :=
  o.hdr.valid ∧
  match o.hdr with
  | .dropped        => o.slotRefs = 0 ∧ o.borrowers = 0 ∧ o.localRefs = 0 ∧ o.frees ≤ 1
  | .localUnique    => o.slotRefs = 0 ∧ o.borrowers = 0 ∧ o.localRefs = 1 ∧ o.frees = 0
  | .slotOwned      => o.slotRefs = 1 ∧ o.borrowers = 0 ∧ o.localRefs = 0 ∧ o.frees = 0
  | .slotBorrowed k => k ≥ 1 ∧ o.slotRefs = 1 ∧ o.borrowers = k ∧ o.localRefs = 0 ∧ o.frees = 0
  | .shared         => o.slotRefs + o.borrowers + o.localRefs ≥ 1 ∧ o.frees = 0
  | .stack          => o.slotRefs = 0 ∧ o.borrowers = 0 ∧ o.localRefs = 1 ∧ o.frees = 0

theorem tb_step_preserves_wf {o o' : TBRecObj} {op : TBOp}
    (hwf : TBRecWellFormed o) (hst : TBStep o op o') : TBRecWellFormed o' := by
  cases hst with
  | borrowFromSlotOwned =>
      dsimp only [TBRecWellFormed, TBRecHdr.valid] at hwf ⊢
      exact ⟨by omega, by omega, rfl, rfl, rfl, hwf.2.2.2.2⟩
  | borrowFromSlotBorrowed hk =>
      dsimp only [TBRecWellFormed, TBRecHdr.valid] at hwf ⊢
      exact ⟨by omega, by omega, rfl, rfl, rfl, hwf.2.2.2.2.2⟩
  | borrowFromShared hlive =>
      dsimp only [TBRecWellFormed, TBRecHdr.valid] at hwf ⊢
      exact ⟨trivial, by omega, hwf.2.2⟩
  | borrowFromLocalUnique =>
      dsimp only [TBRecWellFormed, TBRecHdr.valid] at hwf ⊢
      exact ⟨trivial, by omega, hwf.2.2.2.2⟩
  | borrowFromStack => exact hwf
  | releaseLastBorrow =>
      dsimp only [TBRecWellFormed, TBRecHdr.valid] at hwf ⊢
      exact ⟨trivial, rfl, rfl, rfl, hwf.2.2.2.2.2⟩
  | releaseDecBorrow hk =>
      dsimp only [TBRecWellFormed, TBRecHdr.valid] at hwf ⊢
      exact ⟨hk, hk, rfl, rfl, rfl, hwf.2.2.2.2.2⟩
  | markSamePtrSlotOwned => exact hwf
  | markSamePtrLocalUnique =>
      dsimp only [TBRecWellFormed, TBRecHdr.valid] at hwf ⊢
      exact ⟨trivial, rfl, rfl, rfl, hwf.2.2.2.2⟩
  | markSamePtrSlotBorrowed _ => exact hwf
  | markSamePtrShared _ => exact hwf
  | markSamePtrStack => exact hwf
  | markDiffPtrLocalUnique =>
      dsimp only [TBRecWellFormed, TBRecHdr.valid] at hwf ⊢
      exact ⟨trivial, rfl, rfl, rfl, hwf.2.2.2.2⟩
  | markDiffPtrSlotOwned =>
      dsimp only [TBRecWellFormed, TBRecHdr.valid] at hwf ⊢
      exact ⟨trivial, by omega, hwf.2.2.2.2⟩
  | markDiffPtrSlotBorrowed _ =>
      dsimp only [TBRecWellFormed, TBRecHdr.valid] at hwf ⊢
      exact ⟨trivial, by omega, hwf.2.2.2.2.2⟩
  | markDiffPtrShared hlive =>
      dsimp only [TBRecWellFormed, TBRecHdr.valid] at hwf ⊢
      exact ⟨trivial, by omega, hwf.2.2⟩
  | markDiffPtrStack =>
      dsimp only [TBRecWellFormed, TBRecHdr.valid] at hwf ⊢
      exact ⟨trivial, by omega, hwf.2.2.2.2⟩
  | dropExclSlotOwnedFree =>
      dsimp only [TBRecWellFormed, TBRecHdr.valid] at hwf ⊢
      exact ⟨trivial, rfl, rfl, rfl, by omega⟩
  | dropExclBorrowedOnePromote =>
      dsimp only [TBRecWellFormed, TBRecHdr.valid] at hwf ⊢
      exact ⟨trivial, rfl, rfl, rfl, hwf.2.2.2.2.2⟩
  | dropExclBorrowedManyShare hk =>
      dsimp only [TBRecWellFormed, TBRecHdr.valid] at hwf ⊢
      exact ⟨trivial, by omega, hwf.2.2.2.2.2⟩
  | dropExclSharedNoop _ => exact hwf
  | dropExclLocalUniqueNoop => exact hwf
  | dropExclStackNoop => exact hwf
  | dropLocalUniqueHeap =>
      dsimp only [TBRecWellFormed, TBRecHdr.valid] at hwf ⊢
      exact ⟨trivial, rfl, rfl, rfl, by omega⟩
  | dropLocalStack =>
      dsimp only [TBRecWellFormed, TBRecHdr.valid] at hwf ⊢
      exact ⟨trivial, rfl, rfl, rfl, by omega⟩
  | dropLocalSharedNoop _ => exact hwf

theorem tb_reach_wf {init o : TBRecObj}
    (hinit : TBRecWellFormed init) (hr : TBReach init o) : TBRecWellFormed o := by
  induction hr with
  | refl => exact hinit
  | step _ hst ih => exact tb_step_preserves_wf ih hst

theorem tb_wf_frees_le_one {o : TBRecObj} (hwf : TBRecWellFormed o) : o.frees ≤ 1 := by
  cases o with
  | mk hdr sr b lr f =>
      cases hdr <;> dsimp only [TBRecWellFormed] at hwf ⊢
      · exact hwf.2.2.2.2
      · omega
      · omega
      · omega
      · omega
      · omega

theorem tb_wf_zero_uaf {o : TBRecObj} (hwf : TBRecWellFormed o)
    (hlive : o.totalLiveRefs > 0) : o.hdr ≠ .dropped ∧ o.frees = 0 := by
  cases o with
  | mk hdr sr b lr f =>
      cases hdr with
      | dropped =>
          dsimp only [TBRecWellFormed] at hwf
          dsimp only [TBRecObj.totalLiveRefs] at hlive
          exfalso
          omega
      | localUnique =>
          dsimp only [TBRecWellFormed] at hwf ⊢
          exact ⟨(fun h => nomatch h), hwf.2.2.2.2⟩
      | shared =>
          dsimp only [TBRecWellFormed] at hwf ⊢
          exact ⟨(fun h => nomatch h), hwf.2.2⟩
      | slotOwned =>
          dsimp only [TBRecWellFormed] at hwf ⊢
          exact ⟨(fun h => nomatch h), hwf.2.2.2.2⟩
      | slotBorrowed k =>
          dsimp only [TBRecWellFormed] at hwf ⊢
          exact ⟨(fun h => nomatch h), hwf.2.2.2.2.2⟩
      | stack =>
          dsimp only [TBRecWellFormed] at hwf ⊢
          exact ⟨(fun h => nomatch h), hwf.2.2.2.2⟩

theorem tb_dropped_absorbing {sr b lr f : Nat} {op : TBOp} {o' : TBRecObj}
    (hst : TBStep ⟨.dropped, sr, b, lr, f⟩ op o') : False := by
  cases hst

/-- Theorem 15: Tracked-Borrow Record Header State Machine Soundness.
    Starting from any freshly allocated heap (`allocHeapTBRec`) or stack (`allocStackTBRec`)
    record, across EVERY arbitrary finite transition trace `TBReach`:
      (1) Exact-once shell deallocation (`o.frees ≤ 1`) and strictly absorbing `DROPPED` terminal
          state (zero double-free);
      (2) Zero UAF: whenever any live borrower, slot ref, or local ref holds the record
          (`o.totalLiveRefs > 0`), `o.hdr ≠ .dropped ∧ o.frees = 0`; moreover
          `drop_exclusive_rec_cows` frees the shell ONLY on `SLOT_OWNED` (`borrowers = 0`),
          promotes `SLOT_BORROWED(1) → LOCAL_UNIQUE`, and fails closed `SLOT_BORROWED(k ≥ 2) → SHARED`;
      (3) Non-poisoning nested `FieldStore` invariance: `mark_rec_slot_owned_field(same_ptr = true)`
          keeps `SLOT_OWNED → SLOT_OWNED` without poisoning to `SHARED`;
      (4) Exact header bit-encoding injectivity (`(k <<< 3) ||| 2 = k * 8 + 2`, collision-free for
          all valid states) and CoW even/odd parity soundness. -/
theorem tracked_borrow_record_header_soundness :
    (∀ init o, (init = allocHeapTBRec ∨ init = allocStackTBRec) → TBReach init o →
      TBRecWellFormed o ∧ o.frees ≤ 1 ∧ (o.totalLiveRefs > 0 → o.hdr ≠ .dropped ∧ o.frees = 0)) ∧
    (∀ sr b lr f op o', ¬ TBStep ⟨.dropped, sr, b, lr, f⟩ op o') ∧
    (∀ o o', TBStep o .dropExclusiveRecCows o' →
      (o'.hdr = .dropped → o.hdr = .slotOwned ∧ o.borrowers = 0 ∧ o'.frees = o.frees + 1) ∧
      (o.hdr = .slotBorrowed 1 → o'.hdr = .localUnique ∧ o'.frees = o.frees ∧ o'.localRefs = 1) ∧
      (∀ k, k ≥ 2 → o.hdr = .slotBorrowed k → o'.hdr = .shared ∧ o'.frees = o.frees ∧ o'.totalLiveRefs = k)) ∧
    (∀ o o', o.hdr = .slotOwned → TBStep o (.markRecSlotOwnedField true) o' →
      o'.hdr = .slotOwned ∧ o'.frees = o.frees) ∧
    (∀ h₁ h₂ : TBRecHdr, h₁.valid → h₂.valid → h₁.code = h₂.code → h₁ = h₂) ∧
    (∀ h : TBRecHdr, (h.code % 2 == 0) = h.cowTreatsAsShared) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro init o hinit hr
    have hwf0 : TBRecWellFormed init := by
      rcases hinit with rfl | rfl <;>
        exact ⟨trivial, rfl, rfl, rfl, rfl⟩
    have hwf := tb_reach_wf hwf0 hr
    exact ⟨hwf, tb_wf_frees_le_one hwf, tb_wf_zero_uaf hwf⟩
  · intro sr b lr f op o' hst
    exact tb_dropped_absorbing hst
  · intro o o' hst
    cases hst with
    | dropExclSlotOwnedFree =>
        refine ⟨?_, ?_, ?_⟩
        · intro _; exact ⟨rfl, rfl, rfl⟩
        · intro h; cases h
        · intro _ _ h; cases h
    | dropExclBorrowedOnePromote =>
        refine ⟨?_, ?_, ?_⟩
        · intro h; cases h
        · intro _; exact ⟨rfl, rfl, rfl⟩
        · intro k hk h; cases h; exfalso; omega
    | dropExclBorrowedManyShare hk =>
        refine ⟨?_, ?_, ?_⟩
        · intro h; cases h
        · intro h; cases h; exfalso; omega
        · intro k' _ h; cases h; exact ⟨rfl, rfl, by simp [TBRecObj.totalLiveRefs]⟩
    | dropExclSharedNoop _ =>
        exact ⟨(fun h => nomatch h), (fun h => nomatch h), (fun _ _ h => nomatch h)⟩
    | dropExclLocalUniqueNoop =>
        exact ⟨(fun h => nomatch h), (fun h => nomatch h), (fun _ _ h => nomatch h)⟩
    | dropExclStackNoop =>
        exact ⟨(fun h => nomatch h), (fun h => nomatch h), (fun _ _ h => nomatch h)⟩
  · intro o o' hso hst
    cases hst with
    | markSamePtrSlotOwned => exact ⟨rfl, rfl⟩
    | markSamePtrLocalUnique => cases hso
    | markSamePtrSlotBorrowed _ => cases hso
    | markSamePtrShared _ => cases hso
    | markSamePtrStack => cases hso
  · intro h₁ h₂ hv₁ hv₂ heq
    exact tb_hdr_code_injective hv₁ hv₂ heq
  · intro h
    exact tb_hdr_cow_parity h

end CoreTaut

-- Print axioms of every top-level metatheorem so CI can verify ZERO `sorryAx` and ZERO custom axioms!
#print axioms CoreTaut.env_split_lin_conservation
#print axioms CoreTaut.eval_type_soundness
#print axioms CoreTaut.refinement_soundness
#print axioms CoreTaut.linear_exact_once_conservation
#print axioms CoreTaut.ghost_non_interference
#print axioms CoreTaut.ghost_erasure_typing
#print axioms CoreTaut.core_taut_progress_and_preservation
#print axioms CoreTaut.subst_type_preservation
#print axioms CoreTaut.inout_frame_preservation
#print axioms CoreTaut.state_machine_inductive_and_ghost_erasure_soundness
#print axioms CoreTaut.biased_rc_ownership_and_promotion_soundness
#print axioms CoreTaut.perceus_fip_reuse_and_recursive_drop_soundness
#print axioms CoreTaut.generic_monomorphization_soundness
#print axioms CoreTaut.comptime_hygienic_expansion_soundness
#print axioms CoreTaut.tracked_borrow_record_header_soundness
