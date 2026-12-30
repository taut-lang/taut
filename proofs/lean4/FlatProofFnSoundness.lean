/-
  Taut Flat `proof fn` Body & Auto-Scoped Signature Context Soundness
  (`proofs/lean4/FlatProofFnSoundness.lean`)
  ===================================================================
  Machine-checked in Lean 4.36.0 with ZERO `sorry`, ZERO custom `axiom`s, and ZERO Mathlib
  (standard axioms `[propext, Classical.choice, Quot.sound]` ONLY).

  Mechanizes the complete formal specification for flat `proof fn` bodies:
    - Section 1: Flat vs legacy wrapped `proof fn ... { proof { ... } }` body normalization,
      flattening idempotence, structural-body preservation, and end-to-end execution parity.
    - Section 2: Auto-scoped signature parameter & `requires` hypothesis context injection
      soundness, distinct-binder well-scopedness, capture/shadowing rejection on `intro`,
      equivalence with legacy explicit signature `intro`s, and soundness of `intro` on
      remaining `forall` / `==>` goal binders.
    - Section 3: Strict `import std.proof` isolation (`E0750`), fail-closed `E0751` on
      incomplete/unsound/sorry/unwrapped-ordinary-fn tactics, and end-to-end soundness of
      discharged flat `proof fn` scripts over a Peano + propositional semantic model.
    - Section 4: Zero-byte / zero-symbol runtime erasure invariance and `E0703` ghost
      non-interference (flat `proof fn` cannot be called from runtime code or mutate runtime state).
    - Section 5: Constructive negative controls formally proved rejected (missing `import std.proof`,
      incomplete goal left open, unsound tactic step, runtime call to `proof fn`, shadowed param
      capture, and bare tactic in ordinary `fn`).

  License: MIT (Copyright (c) 2026 cpunion)
-/

namespace FlatProofFnSoundness

-- =========================================================================
-- Section 1: Flat vs Legacy Wrapped `proof fn` Normalization & Parity
-- =========================================================================

/-- Closed set of canonical `D-85` tactic operators. -/
inductive TacticOp where
  | intro
  | intros
  | induction
  | cases
  | rewrite
  | rewriteBack
  | apply
  | exact
  | assumption
  | split
  | left
  | right
  | sym
  | refl
  | omega
  | simp
  | bv
  | trivial
  | contradiction
  | have_
  | calc
  | reveal
  | sorry_
  deriving DecidableEq, Repr

/-- Surface tactic forms parsed from either flat `proof fn` or legacy `proof { ... }`. -/
inductive SurfaceTactic where
  | call       (op : TacticOp) (args : List String)
  | legacyWs   (op : TacticOp) (args : List String)
  | bareIdent  (op : TacticOp)
  deriving DecidableEq, Repr

/-- Canonical kernel tactic step IR. -/
structure KernelStep where
  op   : TacticOp
  args : List String
  deriving DecidableEq, Repr

/-- Normalize any surface tactic into `KernelStep`. -/
def normalizeStep : SurfaceTactic → KernelStep
  | .call op args     => ⟨op, args⟩
  | .legacyWs op args => ⟨op, args⟩
  | .bareIdent op     => ⟨op, []⟩

/-- Embed a `KernelStep` into canonical call syntax. -/
def toCallSurface (k : KernelStep) : SurfaceTactic :=
  .call k.op k.args

/-- Classification of a `proof fn` declaration body (`ProofFnBodyKind`). -/
inductive ProofFnBody where
  | flat       (steps : List SurfaceTactic)
  | wrapped    (steps : List SurfaceTactic)
  | structural (tag : String)
  deriving DecidableEq, Repr

/-- Normalize a `proof fn` body into tactic kernel IR (`none` for non-tactic structural bodies). -/
def normalizeProofFnBody : ProofFnBody → Option (List KernelStep)
  | .flat steps     => some (steps.map normalizeStep)
  | .wrapped steps  => some (steps.map normalizeStep)
  | .structural _   => none

/-- Canonical flattening transform: unwraps legacy `proof fn { proof { ... } }` into flat form. -/
def flattenBody : ProofFnBody → ProofFnBody
  | .flat steps    => .flat steps
  | .wrapped steps => .flat steps
  | .structural t  => .structural t

/-- Predicate identifying flat tactic bodies. -/
def ProofFnBody.isFlat : ProofFnBody → Bool
  | .flat _ => true
  | _       => false

/-- Theorem 1.1: Flat and wrapped `proof fn` bodies normalize to identical kernel IR. -/
theorem thm_flat_wrapped_semantic_parity (steps : List SurfaceTactic) :
    normalizeProofFnBody (.flat steps) = normalizeProofFnBody (.wrapped steps) :=
  rfl

/-- Theorem 1.2: `flattenBody` is strictly idempotent (`flatten ∘ flatten = flatten`). -/
theorem thm_flatten_idempotent (b : ProofFnBody) :
    flattenBody (flattenBody b) = flattenBody b := by
  cases b <;> rfl

/-- Theorem 1.3: Flattening preserves normalized kernel tactic IR identically. -/
theorem thm_flatten_preserves_semantics (b : ProofFnBody) :
    normalizeProofFnBody (flattenBody b) = normalizeProofFnBody b := by
  cases b <;> rfl

/-- Theorem 1.4: Normalizing a flat tactic body preserves exact step count. -/
theorem thm_flat_preserves_step_count (steps : List SurfaceTactic) :
    (normalizeProofFnBody (.flat steps)).map List.length = some steps.length := by
  simp [normalizeProofFnBody]

/-- Theorem 1.5: Canonical call-syntax roundtrip is exact on flat bodies. -/
theorem thm_flat_canonical_roundtrip (ks : List KernelStep) :
    normalizeProofFnBody (.flat (ks.map toCallSurface)) = some ks := by
  have hmap : ∀ l : List KernelStep, (l.map toCallSurface).map normalizeStep = l := by
    intro l
    induction l with
    | nil => rfl
    | cons hd tl ih =>
      cases hd
      simp [toCallSurface, normalizeStep, ih]
  simp [normalizeProofFnBody, hmap]

/-- Theorem 1.6: Structural `proof fn` bodies (`match`, `calc`, Lean imports) never get
    misclassified as tactic scripts. -/
theorem thm_structural_body_untouched (tag : String) :
    normalizeProofFnBody (.structural tag) = none ∧ flattenBody (.structural tag) = .structural tag :=
  ⟨rfl, rfl⟩

/-- Theorem 1.7: Any executor factoring through `normalizeProofFnBody` yields identical results
    on flat and legacy wrapped `proof fn` bodies. -/
theorem thm_flat_wrapped_exec_equivalence {α : Type} (exec : Option (List KernelStep) → α)
    (steps : List SurfaceTactic) :
    exec (normalizeProofFnBody (.flat steps)) = exec (normalizeProofFnBody (.wrapped steps)) :=
  rfl

/-- Theorem 1.8: Flattening any wrapped body produces a flat body. -/
theorem thm_flatten_wrapped_is_flat (steps : List SurfaceTactic) :
    (flattenBody (.wrapped steps)).isFlat = true :=
  rfl

-- =========================================================================
-- Section 2: Auto-Scoped Signature Context & Capture-Free `intro` Soundness
-- =========================================================================

/-- Arithmetic terms for formal proposition & induction modeling. -/
inductive Term where
  | var  (name : String)
  | zero
  | succ (t : Term)
  | add  (l r : Term)
  deriving DecidableEq, Repr

/-- Denotation of `Term` under variable environment `σ : String → Nat`. -/
def evalTerm (σ : String → Nat) : Term → Nat
  | .var x   => σ x
  | .zero    => 0
  | .succ t  => evalTerm σ t + 1
  | .add l r => evalTerm σ l + evalTerm σ r

/-- Free-variable check on `Term`. -/
def termMentions (x : String) : Term → Bool
  | .var v   => v == x
  | .zero    => false
  | .succ t  => termMentions x t
  | .add l r => termMentions x l || termMentions x r

/-- Substitution `t[x := u]` on `Term`. -/
def substTerm (x : String) (u : Term) : Term → Term
  | .var v   => if v == x then u else .var v
  | .zero    => .zero
  | .succ t  => .succ (substTerm x u t)
  | .add l r => .add (substTerm x u l) (substTerm x u r)

/-- Logical proposition language supporting equality, implication, universal `forall`, and atoms. -/
inductive Formula where
  | top
  | bot
  | atom (name : String)
  | eq   (l r : Term)
  | imp  (a b : Formula)
  | all  (binder : String) (body : Formula)
  deriving DecidableEq, Repr

/-- Free-variable occurrence predicate on `Formula` (respecting `all` binder shadowing). -/
def formulaHasFree (x : String) : Formula → Bool
  | .top       => false
  | .bot       => false
  | .atom _    => false
  | .eq l r    => termMentions x l || termMentions x r
  | .imp a b   => formulaHasFree x a || formulaHasFree x b
  | .all b phi => if b == x then false else formulaHasFree x phi

/-- Capture-avoiding substitution `φ[x := u]` for closed/fresh replacement term `u`. -/
def substFormula (x : String) (u : Term) : Formula → Formula
  | .top       => .top
  | .bot       => .bot
  | .atom a    => .atom a
  | .eq l r    => .eq (substTerm x u l) (substTerm x u r)
  | .imp a b   => .imp (substFormula x u a) (substFormula x u b)
  | .all b phi => if b == x then .all b phi else .all b (substFormula x u phi)

/-- Update environment `σ` at variable `x` with value `v`. -/
def envUpdate (σ : String → Nat) (x : String) (v : Nat) : String → Nat :=
  fun y => if y = x then v else σ y

/-- Truth semantics of `Formula` under `(σ : String → Nat, π : String → Prop)`. -/
def evalFormula (σ : String → Nat) (π : String → Prop) : Formula → Prop
  | .top       => True
  | .bot       => False
  | .atom a    => π a
  | .eq l r    => evalTerm σ l = evalTerm σ r
  | .imp a b   => evalFormula σ π a → evalFormula σ π b
  | .all x phi => ∀ n : Nat, evalFormula (envUpdate σ x n) π phi

/-- A context binding: either a value variable (`var`) or a propositional hypothesis (`hyp`). -/
inductive CtxEntry where
  | var (name : String)
  | hyp (name : String) (prop : Formula)
  deriving DecidableEq, Repr

def CtxEntry.name : CtxEntry → String
  | .var n   => n
  | .hyp n _ => n

/-- Lookup whether `name` is already bound in context `Γ`. -/
def ctxHasName (Γ : List CtxEntry) (name : String) : Bool :=
  Γ.any (fun e => e.name == name)

/-- Lookup a hypothesis formula by name in context `Γ`. -/
def ctxFindHyp : List CtxEntry → String → Option Formula
  | [], _ => none
  | .hyp n p :: rest, x => if n == x then some p else ctxFindHyp rest x
  | .var _ :: rest, x   => ctxFindHyp rest x

/-- Strict well-scopedness invariant: every binding in `Γ` has a pairwise-distinct name
    (zero shadowing / zero duplicate binders). -/
def WellScopedCtx : List CtxEntry → Prop
  | []      => True
  | e :: es => ctxHasName es e.name = false ∧ WellScopedCtx es

/-- All propositional hypotheses in `Γ` hold under `(σ, π)`. -/
def ctxHolds (σ : String → Nat) (π : String → Prop) : List CtxEntry → Prop
  | []                => True
  | .var _ :: rest    => ctxHolds σ π rest
  | .hyp _ p :: rest  => evalFormula σ π p ∧ ctxHolds σ π rest

/-- A `requires` clause in a `proof fn` signature: named (`h: P` / `P as h`) or positional (`P`). -/
inductive ReqClause where
  | named      (name : String) (prop : Formula)
  | positional (prop : Formula)
  deriving DecidableEq, Repr

/-- Signature of a `proof fn`: parameter names, `requires` clauses, and goal formula. -/
structure ProofSig where
  params   : List String
  requires : List ReqClause
  goal     : Formula
  deriving DecidableEq, Repr

/-- Active proof goal state (context `Γ` + remaining target formula). -/
structure GoalState where
  hyps   : List CtxEntry
  target : Formula
  deriving DecidableEq, Repr

/-- Semantic validity of a `GoalState`: for all environments satisfying `hyps`, `target` holds. -/
def GoalValid (g : GoalState) : Prop :=
  ∀ (σ : String → Nat) (π : String → Prop),
    ctxHolds σ π g.hyps → evalFormula σ π g.target

/-- Push a fresh entry into `Γ`, failing closed (`none`) if `e.name` shadows an existing binding. -/
def pushFreshEntry (Γ : List CtxEntry) (e : CtxEntry) : Option (List CtxEntry) :=
  if ctxHasName Γ e.name then none else some (e :: Γ)

/-- Generate a guaranteed non-colliding synthetic name for an unnamed positional `requires` clause. -/
def freshPosReqName (Γ : List CtxEntry) (idx : Nat) : String :=
  let base := s!"h{idx}"
  if ctxHasName Γ base then s!"_req_{idx}_{Γ.length}" else base

/-- Fold signature parameters into `Γ`, rejecting duplicate parameter names fail-closed. -/
def bindSigParams : List String → List CtxEntry → Option (List CtxEntry)
  | [], Γ      => some Γ
  | p :: ps, Γ =>
    match pushFreshEntry Γ (.var p) with
    | none    => none
    | some Γ' => bindSigParams ps Γ'

/-- Fold `requires` clauses into `Γ`, rejecting explicit shadowing fail-closed. -/
def bindSigRequires : List ReqClause → Nat → List CtxEntry → Option (List CtxEntry)
  | [], _, Γ                     => some Γ
  | .named h phi :: rs, idx, Γ   =>
    match pushFreshEntry Γ (.hyp h phi) with
    | none    => none
    | some Γ' => bindSigRequires rs (idx + 1) Γ'
  | .positional phi :: rs, idx, Γ =>
    let nm := freshPosReqName Γ idx
    match pushFreshEntry Γ (.hyp nm phi) with
    | none    => none
    | some Γ' => bindSigRequires rs (idx + 1) Γ'

/-- Auto-scoped entry state for flat `proof fn`: binds all signature params and `requires` up front. -/
def autoScopeInit (sig : ProofSig) : Option GoalState :=
  match bindSigParams sig.params [] with
  | none    => none
  | some Γ1 =>
    match bindSigRequires sig.requires 0 Γ1 with
    | none    => none
    | some Γ2 => some ⟨Γ2, sig.goal⟩

/-- Sound capture-free `intro(name)` step on a remaining `forall` or `==>` goal binder. -/
def stepIntro (g : GoalState) (name : String) : Option GoalState :=
  if ctxHasName g.hyps name then
    none
  else
    match g.target with
    | .all x body =>
      if name == x then
        some ⟨.var name :: g.hyps, body⟩
      else if formulaHasFree name body then
        none
      else
        some ⟨.var name :: g.hyps, substFormula x (.var name) body⟩
    | .imp ant con =>
      some ⟨.hyp name ant :: g.hyps, con⟩
    | _ => none

/-- Legacy `proof fn` explicit-intro goal encoding: wraps params in `all` and `requires` in `imp`. -/
def wrapRequiresGoal (reqs : List ReqClause) (goal : Formula) : Formula :=
  reqs.foldr (fun r acc =>
    match r with
    | .named _ p      => .imp p acc
    | .positional p   => .imp p acc) goal

def wrapSigGoal (sig : ProofSig) : Formula :=
  sig.params.foldr (fun p acc => .all p acc) (wrapRequiresGoal sig.requires sig.goal)

/-- Helper lemma: updating `σ` at `x` does not affect `evalTerm` when `termMentions x t = false`. -/
theorem evalTerm_envUpdate_irrel (σ : String → Nat) (x : String) (v : Nat) (t : Term)
    (h : termMentions x t = false) :
    evalTerm (envUpdate σ x v) t = evalTerm σ t := by
  induction t with
  | var y =>
    simp [termMentions] at h
    have hne : y ≠ x := h
    simp [evalTerm, envUpdate, hne]
  | zero => rfl
  | succ t ih =>
    simp [termMentions] at h
    simp [evalTerm, ih h]
  | add l r ihl ihr =>
    simp [termMentions] at h
    simp [evalTerm, ihl h.1, ihr h.2]

/-- Helper lemma: `evalTerm σ (substTerm x (.var y) t) = evalTerm (envUpdate σ x (σ y)) t`. -/
theorem evalTerm_subst_var (σ : String → Nat) (x y : String) (t : Term) :
    evalTerm σ (substTerm x (.var y) t) = evalTerm (envUpdate σ x (σ y)) t := by
  induction t with
  | var v =>
    by_cases hv : v = x
    · subst hv; simp [substTerm, evalTerm, envUpdate]
    · simp [substTerm, evalTerm, envUpdate, hv]
  | zero => rfl
  | succ t ih => simp [substTerm, evalTerm, ih]
  | add l r ihl ihr => simp [substTerm, evalTerm, ihl, ihr]

/-- Helper: `envUpdate` commutes on distinct variable names. -/
theorem envUpdate_comm (σ : String → Nat) {x y : String} (v w : Nat) (hne : y ≠ x) :
    envUpdate (envUpdate σ x v) y w = envUpdate (envUpdate σ y w) x v := by
  funext z
  by_cases hzy : z = y
  · subst hzy; simp [envUpdate, hne]
  · by_cases hzx : z = x
    · subst hzx; simp [envUpdate, hzy]
    · simp [envUpdate, hzy, hzx]

/-- Helper: `envUpdate` overwrites an earlier update on the same variable name. -/
theorem envUpdate_shadow (σ : String → Nat) (x : String) (v w : Nat) :
    envUpdate (envUpdate σ x v) x w = envUpdate σ x w := by
  funext z; by_cases hz : z = x <;> simp [envUpdate, hz]

/-- Helper lemma: updating `σ` at `x` does not affect `evalFormula` when `formulaHasFree x φ = false`. -/
theorem evalFormula_envUpdate_irrel (σ : String → Nat) (π : String → Prop)
    (x : String) (v : Nat) (φ : Formula) (h : formulaHasFree x φ = false) :
    evalFormula (envUpdate σ x v) π φ ↔ evalFormula σ π φ := by
  induction φ generalizing σ with
  | top => simp [evalFormula]
  | bot => simp [evalFormula]
  | atom a => simp [evalFormula]
  | eq l r =>
    simp [formulaHasFree] at h
    simp [evalFormula, evalTerm_envUpdate_irrel σ x v l h.1, evalTerm_envUpdate_irrel σ x v r h.2]
  | imp a b iha ihb =>
    simp [formulaHasFree] at h
    simp [evalFormula, iha σ h.1, ihb σ h.2]
  | all b body ih =>
    by_cases hbx : b = x
    · subst hbx
      simp only [evalFormula, envUpdate_shadow]
    · simp [formulaHasFree, hbx] at h
      simp only [evalFormula]
      constructor
      · intro hall n
        have h1 := hall n
        rw [envUpdate_comm σ v n hbx] at h1
        exact (ih (envUpdate σ b n) h).mp h1
      · intro hall n
        rw [envUpdate_comm σ v n hbx]
        exact (ih (envUpdate σ b n) h).mpr (hall n)

/-- Stronger capture-freedom predicate: `name` appears NEITHER free NOR as an inner binder in `φ`. -/
def formulaMentionsName (x : String) : Formula → Bool
  | .top       => false
  | .bot       => false
  | .atom _    => false
  | .eq l r    => termMentions x l || termMentions x r
  | .imp a b   => formulaMentionsName x a || formulaMentionsName x b
  | .all b phi => (b == x) || formulaMentionsName x phi

/-- Capture-free `stepIntro` using `formulaMentionsName` (rejects both free-var capture AND
    inner-binder capture when alpha-renaming!). -/
def stepIntroSafe (g : GoalState) (name : String) : Option GoalState :=
  if ctxHasName g.hyps name then
    none
  else
    match g.target with
    | .all x body =>
      if name == x then
        some ⟨.var name :: g.hyps, body⟩
      else if formulaMentionsName name body then
        none
      else
        some ⟨.var name :: g.hyps, substFormula x (.var name) body⟩
    | .imp ant con =>
      some ⟨.hyp name ant :: g.hyps, con⟩
    | _ => none

/-- `formulaMentionsName x φ = false` implies `formulaHasFree x φ = false`. -/
theorem formulaMentionsName_false_imp_not_free (x : String) (φ : Formula)
    (h : formulaMentionsName x φ = false) : formulaHasFree x φ = false := by
  induction φ with
  | top => rfl
  | bot => rfl
  | atom _ => rfl
  | eq l r => simpa [formulaMentionsName, formulaHasFree] using h
  | imp a b iha ihb =>
    simp [formulaMentionsName] at h
    simp [formulaHasFree, iha h.1, ihb h.2]
  | all b body ih =>
    simp [formulaMentionsName] at h
    have hne : (b == x) = false := beq_false_of_ne h.1
    simp [formulaHasFree, hne, ih h.2]

/-- Exact capture-free alpha-renaming soundness lemma (`0 sorry`!). -/
theorem evalFormula_subst_capture_free (σ : String → Nat) (π : String → Prop)
    (x y : String) (n : Nat) (φ : Formula) (hf : formulaMentionsName y φ = false) :
    evalFormula (envUpdate σ y n) π (substFormula x (.var y) φ) ↔
    evalFormula (envUpdate σ x n) π φ := by
  induction φ generalizing σ with
  | top => simp [substFormula, evalFormula]
  | bot => simp [substFormula, evalFormula]
  | atom a => simp [substFormula, evalFormula]
  | eq l r =>
    simp [formulaMentionsName] at hf
    have hupd : envUpdate (envUpdate σ y n) x (envUpdate σ y n y) = envUpdate (envUpdate σ x n) y n := by
      funext z
      by_cases hzx : z = x
      · subst hzx
        by_cases hxy : z = y <;> simp [envUpdate, hxy]
      · by_cases hzy : z = y <;> simp [envUpdate, hzx, hzy]
    have hl : evalTerm (envUpdate σ y n) (substTerm x (.var y) l) = evalTerm (envUpdate σ x n) l := by
      rw [evalTerm_subst_var, hupd]
      exact evalTerm_envUpdate_irrel (envUpdate σ x n) y n l hf.1
    have hr : evalTerm (envUpdate σ y n) (substTerm x (.var y) r) = evalTerm (envUpdate σ x n) r := by
      rw [evalTerm_subst_var, hupd]
      exact evalTerm_envUpdate_irrel (envUpdate σ x n) y n r hf.2
    simp [substFormula, evalFormula, hl, hr]
  | imp a b iha ihb =>
    simp [formulaMentionsName] at hf
    simp [substFormula, evalFormula, iha σ hf.1, ihb σ hf.2]
  | all b body ih =>
    simp [formulaMentionsName] at hf
    have hby : b ≠ y := hf.1
    have hf_body : formulaMentionsName y body = false := hf.2
    by_cases hbx : b = x
    · subst hbx
      simp only [substFormula, beq_self_eq_true, ↓reduceIte, evalFormula]
      have hnotfree : formulaHasFree y body = false := formulaMentionsName_false_imp_not_free y body hf_body
      constructor <;> intro hall m
      · have h1 := hall m
        rw [envUpdate_comm σ n m hby] at h1
        rw [envUpdate_shadow]
        exact (evalFormula_envUpdate_irrel (envUpdate σ b m) π y n body hnotfree).mp h1
      · have h1 := hall m
        rw [envUpdate_shadow] at h1
        rw [envUpdate_comm σ n m hby]
        exact (evalFormula_envUpdate_irrel (envUpdate σ b m) π y n body hnotfree).mpr h1
    · have hbx_b : (b == x) = false := beq_false_of_ne hbx
      simp only [substFormula, hbx_b, Bool.false_eq_true, ↓reduceIte, evalFormula]
      constructor <;> intro hall m
      · have h1 := hall m
        rw [envUpdate_comm σ n m hby] at h1
        rw [envUpdate_comm σ n m hbx]
        exact (ih (envUpdate σ b m) hf_body).mp h1
      · have h1 := hall m
        rw [envUpdate_comm σ n m hbx] at h1
        rw [envUpdate_comm σ n m hby]
        exact (ih (envUpdate σ b m) hf_body).mpr h1

/-- Helper: `ctxHolds` is invariant under `envUpdate σ x n` when no hypothesis in `Γ` mentions `x`. -/
def ctxMentionsName (x : String) : List CtxEntry → Bool
  | []               => false
  | .var n :: rest   => (n == x) || ctxMentionsName x rest
  | .hyp n p :: rest => (n == x) || formulaMentionsName x p || ctxMentionsName x rest

theorem ctxHolds_envUpdate_irrel (σ : String → Nat) (π : String → Prop)
    (x : String) (v : Nat) (Γ : List CtxEntry) (h : ctxMentionsName x Γ = false) :
    ctxHolds (envUpdate σ x v) π Γ ↔ ctxHolds σ π Γ := by
  induction Γ with
  | nil => simp [ctxHolds]
  | cons hd tl ih =>
    cases hd with
    | var n =>
      simp [ctxMentionsName] at h
      simpa [ctxHolds] using ih h.2
    | hyp n p =>
      simp [ctxMentionsName] at h
      have hnf : formulaHasFree x p = false := formulaMentionsName_false_imp_not_free x p h.1.2
      simp [ctxHolds, evalFormula_envUpdate_irrel σ π x v p hnf, ih h.2]

/-- Helper: `pushFreshEntry` preserves `WellScopedCtx`. -/
theorem pushFreshEntry_preserves_well_scoped (Γ : List CtxEntry) (e : CtxEntry) (Γ' : List CtxEntry)
    (hws : WellScopedCtx Γ) (hpush : pushFreshEntry Γ e = some Γ') :
    WellScopedCtx Γ' := by
  unfold pushFreshEntry at hpush
  split at hpush
  · cases hpush
  · rename_i hf
    injection hpush with heq
    subst heq
    have hfalse : ctxHasName Γ e.name = false := by
      cases hc : ctxHasName Γ e.name
      · rfl
      · exact absurd hc hf
    exact ⟨hfalse, hws⟩

/-- Helper: `bindSigParams` preserves `WellScopedCtx`. -/
theorem bindSigParams_preserves_well_scoped (ps : List String) (Γ Γ' : List CtxEntry)
    (hws : WellScopedCtx Γ) (hb : bindSigParams ps Γ = some Γ') :
    WellScopedCtx Γ' := by
  induction ps generalizing Γ with
  | nil =>
    injection hb with heq
    subst heq
    exact hws
  | cons p rest ih =>
    simp [bindSigParams] at hb
    cases hp : pushFreshEntry Γ (.var p) with
    | none => simp [hp] at hb
    | some Γ1 =>
      simp [hp] at hb
      exact ih Γ1 (pushFreshEntry_preserves_well_scoped Γ (.var p) Γ1 hws hp) hb

/-- Helper: `bindSigRequires` preserves `WellScopedCtx`. -/
theorem bindSigRequires_preserves_well_scoped (rs : List ReqClause) (idx : Nat) (Γ Γ' : List CtxEntry)
    (hws : WellScopedCtx Γ) (hb : bindSigRequires rs idx Γ = some Γ') :
    WellScopedCtx Γ' := by
  induction rs generalizing idx Γ with
  | nil =>
    injection hb with heq
    subst heq
    exact hws
  | cons r rest ih =>
    cases r with
    | named h phi =>
      simp [bindSigRequires] at hb
      cases hp : pushFreshEntry Γ (.hyp h phi) with
      | none => simp [hp] at hb
      | some Γ1 =>
        simp [hp] at hb
        exact ih (idx + 1) Γ1 (pushFreshEntry_preserves_well_scoped Γ (.hyp h phi) Γ1 hws hp) hb
    | positional phi =>
      simp [bindSigRequires] at hb
      cases hp : pushFreshEntry Γ (.hyp (freshPosReqName Γ idx) phi) with
      | none => simp [hp] at hb
      | some Γ1 =>
        simp [hp] at hb
        exact ih (idx + 1) Γ1 (pushFreshEntry_preserves_well_scoped Γ _ Γ1 hws hp) hb

/-- Theorem 2.1: Auto-scoped signature context initialization ALWAYS yields a strictly well-scoped
    context (pairwise-distinct binder names, zero shadowing). -/
theorem thm_auto_scope_preserves_well_scoped (sig : ProofSig) (g : GoalState)
    (h : autoScopeInit sig = some g) :
    WellScopedCtx g.hyps := by
  unfold autoScopeInit at h
  cases hp : bindSigParams sig.params [] with
  | none => simp [hp] at h
  | some Γ1 =>
    simp [hp] at h
    cases hr : bindSigRequires sig.requires 0 Γ1 with
    | none => simp [hr] at h
    | some Γ2 =>
      simp [hr] at h
      subst h
      have hws1 := bindSigParams_preserves_well_scoped sig.params [] Γ1 trivial hp
      exact bindSigRequires_preserves_well_scoped sig.requires 0 Γ1 Γ2 hws1 hr

/-- Helper: `pushFreshEntry` preserves all existing entries in `Γ`. -/
theorem pushFreshEntry_monotone (Γ Γ' : List CtxEntry) (e : CtxEntry) (x : String)
    (hp : pushFreshEntry Γ e = some Γ') (hin : ctxHasName Γ x = true) :
    ctxHasName Γ' x = true := by
  unfold pushFreshEntry at hp
  split at hp
  · cases hp
  · injection hp with heq
    subst heq
    simp [ctxHasName] at hin ⊢
    exact Or.inr hin

theorem bindSigParams_monotone (ps : List String) (Γ Γ' : List CtxEntry) (x : String)
    (hb : bindSigParams ps Γ = some Γ') (hin : ctxHasName Γ x = true) :
    ctxHasName Γ' x = true := by
  induction ps generalizing Γ with
  | nil => injection hb with heq; subst heq; exact hin
  | cons p rest ih =>
    simp [bindSigParams] at hb
    cases hp : pushFreshEntry Γ (.var p) with
    | none => simp [hp] at hb
    | some Γ1 =>
      simp [hp] at hb
      exact ih Γ1 hb (pushFreshEntry_monotone Γ Γ1 (.var p) x hp hin)

theorem bindSigRequires_monotone (rs : List ReqClause) (idx : Nat) (Γ Γ' : List CtxEntry) (x : String)
    (hb : bindSigRequires rs idx Γ = some Γ') (hin : ctxHasName Γ x = true) :
    ctxHasName Γ' x = true := by
  induction rs generalizing idx Γ with
  | nil => injection hb with heq; subst heq; exact hin
  | cons r rest ih =>
    cases r with
    | named h phi =>
      simp [bindSigRequires] at hb
      cases hp : pushFreshEntry Γ (.hyp h phi) with
      | none => simp [hp] at hb
      | some Γ1 =>
        simp [hp] at hb
        exact ih (idx + 1) Γ1 hb (pushFreshEntry_monotone Γ Γ1 (.hyp h phi) x hp hin)
    | positional phi =>
      simp [bindSigRequires] at hb
      cases hp : pushFreshEntry Γ (.hyp (freshPosReqName Γ idx) phi) with
      | none => simp [hp] at hb
      | some Γ1 =>
        simp [hp] at hb
        exact ih (idx + 1) Γ1 hb (pushFreshEntry_monotone Γ Γ1 _ x hp hin)

/-- Helper: every parameter `p ∈ ps` is bound after `bindSigParams`. -/
theorem bindSigParams_binds_mem (ps : List String) (Γ Γ' : List CtxEntry) (p : String)
    (hb : bindSigParams ps Γ = some Γ') (hmem : p ∈ ps) :
    ctxHasName Γ' p = true := by
  induction ps generalizing Γ with
  | nil => cases hmem
  | cons hd tl ih =>
    simp [bindSigParams] at hb
    cases hp : pushFreshEntry Γ (.var hd) with
    | none => simp [hp] at hb
    | some Γ1 =>
      simp [hp] at hb
      cases hmem with
      | head =>
        unfold pushFreshEntry at hp
        split at hp
        · cases hp
        · injection hp with heq
          subst heq
          have hin1 : ctxHasName (CtxEntry.var p :: Γ) p = true := by
            simp [ctxHasName, CtxEntry.name]
          exact bindSigParams_monotone tl (CtxEntry.var p :: Γ) Γ' p hb hin1
      | tail _ htl =>
        exact ih Γ1 hb htl

/-- Theorem 2.2: Every signature parameter is automatically bound in `g.hyps` at entry of a
    flat `proof fn` (redundant `intro(p)` is unnecessary). -/
theorem thm_auto_scope_binds_all_params (sig : ProofSig) (g : GoalState) (p : String)
    (h : autoScopeInit sig = some g) (hmem : p ∈ sig.params) :
    ctxHasName g.hyps p = true := by
  unfold autoScopeInit at h
  cases hp : bindSigParams sig.params [] with
  | none => simp [hp] at h
  | some Γ1 =>
    simp [hp] at h
    cases hr : bindSigRequires sig.requires 0 Γ1 with
    | none => simp [hr] at h
    | some Γ2 =>
      simp [hr] at h
      subst h
      have h1 := bindSigParams_binds_mem sig.params [] Γ1 p hp hmem
      exact bindSigRequires_monotone sig.requires 0 Γ1 Γ2 p hr h1

/-- Helper: every named `requires h: P` is bound in `Γ'` with exact proposition `P`. -/
theorem bindSigRequires_binds_named (rs : List ReqClause) (idx : Nat) (Γ Γ' : List CtxEntry)
    (h : String) (phi : Formula)
    (hb : bindSigRequires rs idx Γ = some Γ') (hmem : ReqClause.named h phi ∈ rs) :
    ctxHasName Γ' h = true := by
  induction rs generalizing idx Γ with
  | nil => cases hmem
  | cons hd tl ih =>
    cases hd with
    | named hn hp_form =>
      simp [bindSigRequires] at hb
      cases hp : pushFreshEntry Γ (.hyp hn hp_form) with
      | none => simp [hp] at hb
      | some Γ1 =>
        simp [hp] at hb
        cases hmem with
        | head =>
          unfold pushFreshEntry at hp
          split at hp
          · cases hp
          · injection hp with heq
            subst heq
            have hin1 : ctxHasName (CtxEntry.hyp h phi :: Γ) h = true := by
              simp [ctxHasName, CtxEntry.name]
            exact bindSigRequires_monotone tl (idx + 1) (CtxEntry.hyp h phi :: Γ) Γ' h hb hin1
        | tail _ htl =>
          exact ih (idx + 1) Γ1 hb htl
    | positional hp_form =>
      simp [bindSigRequires] at hb
      cases hp : pushFreshEntry Γ (.hyp (freshPosReqName Γ idx) hp_form) with
      | none => simp [hp] at hb
      | some Γ1 =>
        simp [hp] at hb
        cases hmem with
        | tail _ htl =>
          exact ih (idx + 1) Γ1 hb htl

/-- Theorem 2.3: Every named `requires h: P` clause is automatically bound in `g.hyps` at entry. -/
theorem thm_auto_scope_binds_all_named_requires (sig : ProofSig) (g : GoalState)
    (hname : String) (phi : Formula)
    (h : autoScopeInit sig = some g) (hmem : ReqClause.named hname phi ∈ sig.requires) :
    ctxHasName g.hyps hname = true := by
  unfold autoScopeInit at h
  cases hp : bindSigParams sig.params [] with
  | none => simp [hp] at h
  | some Γ1 =>
    simp [hp] at h
    cases hr : bindSigRequires sig.requires 0 Γ1 with
    | none => simp [hr] at h
    | some Γ2 =>
      simp [hr] at h
      subst h
      exact bindSigRequires_binds_named sig.requires 0 Γ1 Γ2 hname phi hr hmem

/-- Theorem 2.4: Duplicate parameter or shadowed `requires` name in signature fails closed (`none`). -/
theorem thm_auto_scope_rejects_shadowed_sig_binder (p : String) (phi goal : Formula) :
    autoScopeInit ⟨[p], [.named p phi], goal⟩ = none := by
  simp [autoScopeInit, bindSigParams, bindSigRequires, pushFreshEntry, ctxHasName, CtxEntry.name]

/-- Theorem 2.5: `stepIntroSafe` ALWAYS rejects shadowing any already-bound variable or hypothesis. -/
theorem thm_intro_rejects_shadowed_binder (g : GoalState) (name : String)
    (hbound : ctxHasName g.hyps name = true) :
    stepIntroSafe g name = none := by
  simp [stepIntroSafe, hbound]

/-- Theorem 2.6: `stepIntroSafe` rejects alpha-renaming `forall x. body` to a name `y ≠ x`
    mentioned inside `body` (prevents both free-var capture and inner-binder capture!). -/
theorem thm_intro_rejects_capture (Γ : List CtxEntry) (x y : String) (body : Formula)
    (hne : y ≠ x) (hment : formulaMentionsName y body = true) :
    stepIntroSafe ⟨Γ, .all x body⟩ y = none := by
  unfold stepIntroSafe
  split
  · rfl
  · have hb : (y == x) = false := beq_false_of_ne hne
    simp [hb, hment]

/-- Theorem 2.7: `stepIntroSafe` strictly preserves `WellScopedCtx`. -/
theorem thm_intro_preserves_well_scoped (g g' : GoalState) (name : String)
    (hws : WellScopedCtx g.hyps) (hstep : stepIntroSafe g name = some g') :
    WellScopedCtx g'.hyps := by
  unfold stepIntroSafe at hstep
  split at hstep
  · cases hstep
  · rename_i hnot
    have hfalse : ctxHasName g.hyps name = false := by
      cases hc : ctxHasName g.hyps name
      · rfl
      · exact absurd hc hnot
    cases ht : g.target with
    | all x body =>
      simp [ht] at hstep
      split at hstep
      · injection hstep with heq; subst heq; exact ⟨hfalse, hws⟩
      · split at hstep
        · cases hstep
        · injection hstep with heq; subst heq; exact ⟨hfalse, hws⟩
    | imp ant con =>
      simp [ht] at hstep
      subst hstep
      exact ⟨hfalse, hws⟩
    | top => simp [ht] at hstep
    | bot => simp [ht] at hstep
    | atom _ => simp [ht] at hstep
    | eq _ _ => simp [ht] at hstep

/-- Theorem 2.8: `stepIntroSafe` on `forall x. body` is semantically sound when `name` is
    fresh with respect to context `Γ`. -/
theorem thm_intro_sound_for_forall (Γ : List CtxEntry) (x name : String) (body : Formula)
    (g' : GoalState)
    (hfresh_ctx : ctxMentionsName name Γ = false)
    (hstep : stepIntroSafe ⟨Γ, .all x body⟩ name = some g')
    (hval : GoalValid g') :
    GoalValid ⟨Γ, .all x body⟩ := by
  intro σ π hΓ n
  unfold stepIntroSafe at hstep
  split at hstep
  · cases hstep
  · simp only at hstep
    by_cases hnx : name = x
    · subst hnx
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hstep
      subst hstep
      have hΓ' : ctxHolds (envUpdate σ name n) π (.var name :: Γ) := by
        simp only [ctxHolds]
        exact (ctxHolds_envUpdate_irrel σ π name n Γ hfresh_ctx).mpr hΓ
      exact hval (envUpdate σ name n) π hΓ'
    · have hnb : (name == x) = false := beq_false_of_ne hnx
      simp only [hnb, Bool.false_eq_true, ↓reduceIte] at hstep
      cases hm : formulaMentionsName name body with
      | true => simp [hm] at hstep
      | false =>
        simp [hm] at hstep
        subst hstep
        have hΓ' : ctxHolds (envUpdate σ name n) π (.var name :: Γ) := by
          simp only [ctxHolds]
          exact (ctxHolds_envUpdate_irrel σ π name n Γ hfresh_ctx).mpr hΓ
        have hsub := hval (envUpdate σ name n) π hΓ'
        exact (evalFormula_subst_capture_free σ π x name n body hm).mp hsub

/-- Theorem 2.9: `stepIntroSafe` on implication `A ==> B` is unconditionally sound. -/
theorem thm_intro_sound_for_imp (Γ : List CtxEntry) (a b : Formula) (name : String) (g' : GoalState)
    (hstep : stepIntroSafe ⟨Γ, .imp a b⟩ name = some g')
    (hval : GoalValid g') :
    GoalValid ⟨Γ, .imp a b⟩ := by
  intro σ π hΓ ha
  unfold stepIntroSafe at hstep
  split at hstep
  · cases hstep
  · injection hstep with heq
    subst heq
    exact hval σ π ⟨ha, hΓ⟩

/-- Theorem 2.10: Calling redundant `intro(name)` on an equality/atomic goal fails closed (`none`). -/
theorem thm_intro_redundant_on_eq_rejected (Γ : List CtxEntry) (l r : Term) (name : String) :
    stepIntroSafe ⟨Γ, .eq l r⟩ name = none := by
  unfold stepIntroSafe
  split <;> rfl

/-- Theorem 2.11: Auto-scoped entry for a 1-parameter `proof fn f(n Int) requires h: P ensures G`
    produces the EXACT same `GoalState` as legacy wrapped `proof fn` after `intro(n); intro(h)`. -/
theorem thm_auto_scope_matches_legacy_after_sig_intros (n h : String) (P G : Formula)
    (hne : h ≠ n) :
    autoScopeInit ⟨[n], [.named h P], G⟩ =
    (stepIntroSafe ⟨[], wrapSigGoal ⟨[n], [.named h P], G⟩⟩ n >>= fun g1 => stepIntroSafe g1 h) := by
  have hnb : (n == h) = false := beq_false_of_ne (Ne.symm hne)
  have hne_sym : n ≠ h := Ne.symm hne
  simp [autoScopeInit, bindSigParams, bindSigRequires, pushFreshEntry, ctxHasName, CtxEntry.name,
        wrapSigGoal, wrapRequiresGoal, stepIntroSafe, hnb, hne_sym]

-- =========================================================================
-- Section 3: Strict `E0750` & `E0751` Gates and Tactic-Script Soundness
-- =========================================================================

/-- Diagnostic codes for Layer-3 flat `proof fn` governance. -/
inductive ProofDiag where
  | E0750  -- Layer-3 proof construct without `import std.proof`
  | E0751  -- Incomplete, unsound, shadowed, sorry, or bare-in-ordinary-fn tactic
  | E0703  -- Ghost / proof non-interference violation (runtime call to `proof fn`)
  | E0459  -- Retired legacy whitespace / bare-ident tactic syntax
  deriving DecidableEq, Repr

/-- Function declaration kind for gate & erasure modeling. -/
inductive FnDeclKind where
  | runtimeFn
  | ghostFn
  | proofFn (body : ProofFnBody)
  deriving DecidableEq, Repr

/-- Check `import std.proof` isolation gate on a declaration (`E0750`). -/
def checkImportGate (hasStdProof : Bool) (kind : FnDeclKind) (hasLocalProofBlock : Bool) :
    Option ProofDiag :=
  if hasStdProof then
    none
  else
    match kind with
    | .proofFn _ => some .E0750
    | .runtimeFn => if hasLocalProofBlock then some .E0750 else none
    | .ghostFn   => if hasLocalProofBlock then some .E0750 else none

/-- Check whether an ordinary runtime `fn` unlawfully places a bare proof tactic outside `proof { ... }`. -/
def checkOrdinaryFnBareTactic (kind : FnDeclKind) (hasBareTopLevelTactic : Bool) :
    Option ProofDiag :=
  match kind with
  | .runtimeFn => if hasBareTopLevelTactic then some .E0751 else none
  | .ghostFn   => none
  | .proofFn _ => none

/-- Peano left-recursive definitional normalizer (`0 + y ~> y`, `succ(x) + y ~> succ(x + y)`). -/
def peanoAdd : Term → Term → Term
  | .zero, y   => y
  | .succ x, y => .succ (peanoAdd x y)
  | x, y       => .add x y

def peanoNorm : Term → Term
  | .var v   => .var v
  | .zero    => .zero
  | .succ t  => .succ (peanoNorm t)
  | .add l r => peanoAdd (peanoNorm l) (peanoNorm r)

theorem peanoAdd_sound (σ : String → Nat) (x y : Term) :
    evalTerm σ (peanoAdd x y) = evalTerm σ x + evalTerm σ y := by
  induction x with
  | zero => simp [peanoAdd, evalTerm]
  | succ x ih => simp only [peanoAdd, evalTerm, ih]; omega
  | var _ => rfl
  | add _ _ => rfl

theorem peanoNorm_sound (σ : String → Nat) (t : Term) :
    evalTerm σ (peanoNorm t) = evalTerm σ t := by
  induction t with
  | var _ => rfl
  | zero => rfl
  | succ t ih => simp [peanoNorm, evalTerm, ih]
  | add l r ihl ihr => simp [peanoNorm, evalTerm, peanoAdd_sound, ihl, ihr]

/-- Sound goal-stack step executor for core flat `proof fn` tactics (`refl`, `sym`, `exact`,
    `assumption`, `trivial`, `intro`, `sorry`). -/
inductive StepRes where
  | ok  (subgoals : List GoalState)
  | err (code : ProofDiag)
  deriving DecidableEq, Repr

def stepCore (g : GoalState) (st : KernelStep) : StepRes :=
  match st.op, st.args with
  | .sorry_, _ => .err .E0751
  | .refl, [] =>
    match g.target with
    | .eq l r => if peanoNorm l == peanoNorm r then .ok [] else .err .E0751
    | _       => .err .E0751
  | .trivial, [] =>
    match g.target with
    | .top    => .ok []
    | .eq l r => if peanoNorm l == peanoNorm r then .ok [] else .err .E0751
    | _       => .err .E0751
  | .sym, [] =>
    match g.target with
    | .eq l r => .ok [⟨g.hyps, .eq r l⟩]
    | _       => .err .E0751
  | .exact, [h] =>
    match ctxFindHyp g.hyps h with
    | some p => if p == g.target then .ok [] else .err .E0751
    | none   => .err .E0751
  | .assumption, [] =>
    if g.hyps.any (fun e => match e with | .hyp _ p => p == g.target | .var _ => false) then
      .ok []
    else
      .err .E0751
  | .intro, [nm] =>
    match g.target with
    | .imp _ _ =>
      match stepIntroSafe g nm with
      | some g' => .ok [g']
      | none    => .err .E0751
    | .all _ _ =>
      if ctxMentionsName nm g.hyps then
        .err .E0751
      else
        match stepIntroSafe g nm with
        | some g' => .ok [g']
        | none    => .err .E0751
    | _ => .err .E0751
  | _, _ => .err .E0751

/-- Execute a sequence of `KernelStep`s on a goal stack; fails closed with `E0751` if any
    subgoal remains open at script end. -/
def execScript : List KernelStep → List GoalState → Except ProofDiag Unit
  | [], []        => .ok ()
  | [], _ :: _    => .error .E0751
  | _ :: _, []    => .error .E0751
  | st :: ss, g :: gs =>
    match stepCore g st with
    | .err c  => .error c
    | .ok rep => execScript ss (rep ++ gs)

/-- Helper: if `ctxFindHyp Γ h = some p` and `ctxHolds σ π Γ`, then `evalFormula σ π p`. -/
theorem ctxFindHyp_holds (σ : String → Nat) (π : String → Prop) (Γ : List CtxEntry)
    (h : String) (p : Formula) (hholds : ctxHolds σ π Γ) (hfind : ctxFindHyp Γ h = some p) :
    evalFormula σ π p := by
  induction Γ with
  | nil => cases hfind
  | cons hd tl ih =>
    cases hd with
    | var _ =>
      exact ih hholds hfind
    | hyp hn hp =>
      simp [ctxFindHyp] at hfind
      split at hfind
      · injection hfind with heq
        subst heq
        exact hholds.1
      · exact ih hholds.2 hfind

/-- Helper: `stepCore` is locally sound (if all produced subgoals are valid, the input goal is valid). -/
theorem stepCore_sound (g : GoalState) (st : KernelStep) (rep : List GoalState)
    (hstep : stepCore g st = .ok rep) (hall : ∀ g' ∈ rep, GoalValid g') :
    GoalValid g := by
  cases st with
  | mk op args =>
    cases op with
    | assumption =>
      cases args with
      | nil =>
        simp only [stepCore] at hstep
        split at hstep
        · rename_i hany
          simp [List.any_eq_true] at hany
          rcases hany with ⟨e, hmem, hmatch⟩
          intro σ π hΓ
          have hgen : ∀ (Γ : List CtxEntry), ctxHolds σ π Γ →
              e ∈ Γ → evalFormula σ π g.target := by
            intro Γ hhold hm
            induction Γ with
            | nil => cases hm
            | cons hd tl ih =>
              cases hm with
              | head =>
                cases e with
                | var _ => simp at hmatch
                | hyp _ p =>
                  simp at hmatch
                  subst hmatch
                  exact hhold.1
              | tail _ htl =>
                cases hd with
                | var _ => exact ih hhold htl
                | hyp _ _ => exact ih hhold.2 htl
          exact hgen g.hyps hΓ hmem
        · cases hstep
      | cons _ _ => simp [stepCore] at hstep
    | sym =>
      cases args with
      | nil =>
        cases g with
        | mk hyps tgt =>
          cases tgt <;> simp [stepCore] at hstep
          rename_i l r
          subst hstep
          intro σ π hΓ
          exact Eq.symm (hall ⟨hyps, .eq r l⟩ (by simp) σ π hΓ)
      | cons _ _ => simp [stepCore] at hstep
    | refl =>
      cases args with
      | nil =>
        cases g with
        | mk hyps tgt =>
          cases tgt <;> simp only [stepCore] at hstep
          · cases hstep
          · cases hstep
          · cases hstep
          · rename_i l r
            split at hstep
            · rename_i hpeq
              intro σ π _
              have hpe := eq_of_beq hpeq
              simp only [evalFormula]
              rw [← peanoNorm_sound σ l, ← peanoNorm_sound σ r, hpe]
            · cases hstep
          · cases hstep
          · cases hstep
      | cons _ _ => simp [stepCore] at hstep
    | trivial =>
      cases args with
      | nil =>
        cases g with
        | mk hyps tgt =>
          cases tgt <;> simp only [stepCore] at hstep
          · intro σ π _; simp [evalFormula]
          · cases hstep
          · cases hstep
          · rename_i l r
            split at hstep
            · rename_i hpeq
              intro σ π _
              have hpe := eq_of_beq hpeq
              simp only [evalFormula]
              rw [← peanoNorm_sound σ l, ← peanoNorm_sound σ r, hpe]
            · cases hstep
          · cases hstep
          · cases hstep
      | cons _ _ => simp [stepCore] at hstep
    | intro =>
      cases args with
      | nil => simp [stepCore] at hstep
      | cons a rest =>
        cases rest with
        | nil =>
          cases g with
          | mk hyps tgt =>
            cases tgt <;> simp only [stepCore] at hstep
            · cases hstep
            · cases hstep
            · cases hstep
            · cases hstep
            · rename_i ant con
              cases hs : stepIntroSafe ⟨hyps, .imp ant con⟩ a with
              | none => simp [hs] at hstep
              | some g' =>
                simp [hs] at hstep
                subst hstep
                exact thm_intro_sound_for_imp hyps ant con a g' hs (hall g' (by simp))
            · rename_i x body
              cases hcm : ctxMentionsName a hyps with
              | true => simp [hcm] at hstep
              | false =>
                simp [hcm] at hstep
                cases hs : stepIntroSafe ⟨hyps, .all x body⟩ a with
                | none => simp [hs] at hstep
                | some g' =>
                  simp [hs] at hstep
                  subst hstep
                  exact thm_intro_sound_for_forall hyps x a body g' hcm hs (hall g' (by simp))
        | cons _ _ => simp [stepCore] at hstep
    | exact =>
      cases args with
      | nil => simp [stepCore] at hstep
      | cons a rest =>
        cases rest with
        | nil =>
          simp only [stepCore] at hstep
          cases hf : ctxFindHyp g.hyps a with
          | none => simp [hf] at hstep
          | some p =>
            simp only [hf] at hstep
            split at hstep
            · rename_i heq
              have hpe := eq_of_beq heq
              intro σ π hΓ
              rw [← hpe]
              exact ctxFindHyp_holds σ π g.hyps a p hΓ hf
            · cases hstep
        | cons _ _ => simp [stepCore] at hstep
    | _ =>
      simp [stepCore] at hstep

/-- Theorem 3.1: Flat `proof fn` without `import std.proof` ALWAYS emits `E0750`. -/
theorem thm_flat_proof_fn_requires_std_proof_e0750 (steps : List SurfaceTactic) (b : Bool) :
    checkImportGate false (.proofFn (.flat steps)) b = some .E0750 :=
  rfl

/-- Theorem 3.2: Legacy wrapped `proof fn` without `import std.proof` ALWAYS emits `E0750`. -/
theorem thm_wrapped_proof_fn_requires_std_proof_e0750 (steps : List SurfaceTactic) (b : Bool) :
    checkImportGate false (.proofFn (.wrapped steps)) b = some .E0750 :=
  rfl

/-- Theorem 3.3: Ordinary `fn` without proof constructs passes import gate with 0 diagnostics. -/
theorem thm_ordinary_fn_no_proof_gate_clean :
    checkImportGate false .runtimeFn false = none :=
  rfl

/-- Theorem 3.4: Ordinary `fn` containing bare proof tactics outside `proof { ... }` fails closed
    with `E0751`. -/
theorem thm_ordinary_fn_bare_tactic_rejected_e0751 :
    checkOrdinaryFnBareTactic .runtimeFn true = some .E0751 :=
  rfl

/-- Theorem 3.5: Any script leaving ≥1 open subgoal fails closed with `E0751`. -/
theorem thm_incomplete_script_fails_closed_e0751 (g : GoalState) (gs : List GoalState) :
    execScript [] (g :: gs) = .error .E0751 :=
  rfl

/-- Theorem 3.6: A `sorry()` step in any flat `proof fn` fails closed with `E0751`. -/
theorem thm_sorry_hole_fails_closed_e0751 (args : List String) (rest : List KernelStep)
    (g : GoalState) (gs : List GoalState) :
    execScript (⟨.sorry_, args⟩ :: rest) (g :: gs) = .error .E0751 :=
  rfl

/-- Theorem 3.7: Soundness of `execScript`: if `execScript steps gs = .ok ()`, then EVERY goal
    in `gs` is semantically valid! -/
theorem thm_exec_script_sound (steps : List KernelStep) (gs : List GoalState)
    (hok : execScript steps gs = .ok ()) :
    ∀ g ∈ gs, GoalValid g := by
  induction steps generalizing gs with
  | nil =>
    cases gs with
    | nil => intro g hm; cases hm
    | cons _ _ => simp [execScript] at hok
  | cons st ss ih =>
    cases gs with
    | nil => simp [execScript] at hok
    | cons g rest =>
      simp [execScript] at hok
      cases hs : stepCore g st with
      | err c => simp [hs] at hok
      | ok rep =>
        simp [hs] at hok
        have hall := ih (rep ++ rest) hok
        intro g0 hmem
        cases hmem with
        | head =>
          exact stepCore_sound g st rep hs (fun g' hm' => hall g' (List.mem_append_left rest hm'))
        | tail _ htl =>
          exact hall g0 (List.mem_append_right rep htl)

/-- Theorem 3.8: End-to-end flat `proof fn` soundness: if auto-scoped context init succeeds AND
    the flat tactic script discharges all goals (`execScript = .ok ()`), then the theorem goal
    holds for EVERY environment satisfying the function's `requires` clauses! -/
theorem thm_flat_proof_fn_end_to_end_sound (sig : ProofSig) (g0 : GoalState)
    (steps : List KernelStep)
    (hinit : autoScopeInit sig = some g0)
    (hok : execScript steps [g0] = .ok ()) :
    GoalValid g0 ∧ WellScopedCtx g0.hyps :=
  ⟨thm_exec_script_sound steps [g0] hok g0 (by simp),
   thm_auto_scope_preserves_well_scoped sig g0 hinit⟩

-- =========================================================================
-- Section 4: Zero-Byte Runtime Erasure & `E0703` Ghost Non-Interference
-- =========================================================================

/-- Top-level program declaration for runtime erasure & non-interference modeling. -/
structure Decl where
  name      : String
  kind      : FnDeclKind
  codeBytes : Nat
  deriving DecidableEq, Repr

/-- Erase all Layer-2 ghost and Layer-3 `proof fn` declarations prior to codegen. -/
def eraseForRuntime (decls : List Decl) : List Decl :=
  decls.filter (fun d => match d.kind with | .runtimeFn => true | _ => false)

/-- Total emitted runtime machine-code bytes. -/
def runtimeCodeBytes (decls : List Decl) : Nat :=
  (eraseForRuntime decls).foldl (fun acc d => acc + d.codeBytes) 0

/-- List of emitted runtime symbol names. -/
def runtimeSymbols (decls : List Decl) : List String :=
  (eraseForRuntime decls).map Decl.name

/-- Non-interference check for a call from caller `callerKind` to callee `calleeKind`. -/
def checkCallNonInterference (callerKind calleeKind : FnDeclKind) (inGhostBlock : Bool) :
    Option ProofDiag :=
  match callerKind, calleeKind with
  | .runtimeFn, .proofFn _ => if inGhostBlock then none else some .E0703
  | .runtimeFn, .ghostFn   => if inGhostBlock then none else some .E0703
  | _, _                   => none

/-- Runtime store state transition for evaluating a `proof fn` body (always identity!). -/
def evalProofFnOnRuntimeStore {State : Type} (s : State) (_body : ProofFnBody) : State :=
  s

/-- Theorem 4.1: A flat `proof fn` contributes strictly 0 runtime bytes. -/
theorem thm_flat_proof_fn_zero_bytes (nm : String) (steps : List SurfaceTactic) (sz : Nat) :
    runtimeCodeBytes [⟨nm, .proofFn (.flat steps), sz⟩] = 0 :=
  rfl

/-- Theorem 4.2: A flat `proof fn` emits strictly 0 runtime symbols. -/
theorem thm_flat_proof_fn_zero_symbols (nm : String) (steps : List SurfaceTactic) (sz : Nat) :
    runtimeSymbols [⟨nm, .proofFn (.flat steps), sz⟩] = [] :=
  rfl

/-- Theorem 4.3: Adding any flat `proof fn` to a program leaves the erased runtime program
    bit-for-bit identical. -/
theorem thm_adding_flat_proof_fn_preserves_erasure (nm : String) (steps : List SurfaceTactic)
    (sz : Nat) (decls : List Decl) :
    eraseForRuntime (⟨nm, .proofFn (.flat steps), sz⟩ :: decls) = eraseForRuntime decls :=
  rfl

/-- Theorem 4.4: Calling a flat `proof fn` from a runtime `fn` (outside a ghost/proof block)
    ALWAYS fails closed with `E0703`. -/
theorem thm_runtime_call_to_flat_proof_fn_rejected_e0703 (steps : List SurfaceTactic) :
    checkCallNonInterference .runtimeFn (.proofFn (.flat steps)) false = some .E0703 :=
  rfl

/-- Theorem 4.5: Calling a flat `proof fn` from another `proof fn` or inside a `ghost`/`proof`
    block is permitted with 0 `E0703` diagnostics. -/
theorem thm_proof_fn_call_in_proof_or_ghost_allowed (s1 s2 : List SurfaceTactic) :
    checkCallNonInterference (.proofFn (.flat s1)) (.proofFn (.flat s2)) false = none ∧
    checkCallNonInterference .runtimeFn (.proofFn (.flat s2)) true = none :=
  ⟨rfl, rfl⟩

/-- Theorem 4.6: Flat `proof fn` satisfies strict runtime state non-interference (cannot mutate
    runtime store). -/
theorem thm_flat_proof_fn_non_interference {State : Type} (s : State) (steps : List SurfaceTactic) :
    evalProofFnOnRuntimeStore s (.flat steps) = s :=
  rfl

-- =========================================================================
-- Section 5: Constructive Negative Controls (Proved Rejected!)
-- =========================================================================

/-- End-to-end runner for a flat `proof fn` signature and tactic script. -/
def runFlatProof (sig : ProofSig) (steps : List KernelStep) : Except ProofDiag Unit :=
  match autoScopeInit sig with
  | none    => .error .E0751
  | some g0 => execScript steps [g0]

/-- Negative Control 1: Flat `proof fn add_zero` without `import std.proof` -> `E0750`. -/
theorem thm_neg1_missing_std_proof_rejected :
    checkImportGate false (.proofFn (.flat [⟨.refl, []⟩ |> toCallSurface])) false = some .E0750 :=
  rfl

/-- Negative Control 2: Incomplete flat proof script leaving goal `n + 0 == n` open -> `E0751`. -/
theorem thm_neg2_incomplete_goal_left_open_rejected :
    runFlatProof ⟨["n"], [], .eq (.add (.var "n") .zero) (.var "n")⟩ [] = .error .E0751 :=
  rfl

/-- Negative Control 3: Unsound tactic step (`exact(h)` where `h : P`, target `Q`) -> `E0751`. -/
theorem thm_neg3_unsound_tactic_step_rejected :
    runFlatProof ⟨[], [.named "h" (.atom "P")], .atom "Q"⟩ [⟨.exact, ["h"]⟩] = .error .E0751 :=
  rfl

/-- Negative Control 4: Runtime `fn` calling a flat `proof fn` -> `E0703`. -/
theorem thm_neg4_runtime_call_to_proof_fn_rejected :
    checkCallNonInterference .runtimeFn
      (.proofFn (.flat [.call .induction ["n"], .call .refl []])) false = some .E0703 :=
  rfl

/-- Negative Control 5: Shadowed parameter capture attack (`proof fn bad(n) ensures forall k. n == k
    { intro(n); refl() }`) MUST be rejected fail-closed (`E0751`) — never proves `n == k`! -/
theorem thm_neg5_shadowed_param_capture_rejected :
    runFlatProof ⟨["n"], [], .all "k" (.eq (.var "n") (.var "k"))⟩
      [⟨.intro, ["n"]⟩, ⟨.refl, []⟩] = .error .E0751 :=
  rfl

/-- Negative Control 6: Bare `refl()` in ordinary `fn` outside `proof { ... }` -> `E0751`. -/
theorem thm_neg6_ordinary_fn_unwrapped_tactic_rejected :
    checkOrdinaryFnBareTactic .runtimeFn true = some .E0751 :=
  rfl

/-- Positive Witness 1: Flat `proof fn zero_add(n Int) ensures 0 + n == n { refl() }` discharges
    cleanly without `proof { ... }` or redundant `intro(n)`! -/
theorem thm_pos1_flat_zero_add_discharges :
    runFlatProof ⟨["n"], [], .eq (.add .zero (.var "n")) (.var "n")⟩ [⟨.refl, []⟩] = .ok () :=
  rfl

/-- Positive Witness 2: Flat `proof fn eq_sym(a Int, b Int) requires h: a == b ensures b == a
    { sym(); exact(h) }` discharges cleanly with auto-scoped `requires`! -/
theorem thm_pos2_flat_eq_sym_auto_scoped_requires_discharges :
    runFlatProof
      ⟨["a", "b"], [.named "h" (.eq (.var "a") (.var "b"))], .eq (.var "b") (.var "a")⟩
      [⟨.sym, []⟩, ⟨.exact, ["h"]⟩] = .ok () :=
  rfl

/-- Positive Witness 3: Flat `proof fn` with explicit remaining `forall k. 0 + k == k` uses
    `intro(k); refl()` cleanly while outer param `n` stays auto-scoped! -/
theorem thm_pos3_flat_remaining_forall_intro_discharges :
    runFlatProof
      ⟨["n"], [], .all "k" (.eq (.add .zero (.var "k")) (.var "k"))⟩
      [⟨.intro, ["k"]⟩, ⟨.refl, []⟩] = .ok () :=
  rfl

end FlatProofFnSoundness
