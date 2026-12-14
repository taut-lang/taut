/-
  packages/taut-compiler/proofs/lean4/SyntaxMetatheory.lean
  Machine-checked Lean 4 metatheory for Taut's Pure-Taut Compiler Frontend
  (`packages/taut-compiler/syntax/`).

  Imports the verbatim `TautSpecDefs.lean` exported directly from Taut source
  by `taut check --export-lean4`, and proves (0 `sorry`, 0 custom axioms):
    1. NodeId::DUMMY Fail-Closed Exclusion & Monotonic Arena Allocation
    2. Source Span Ordering & Lattice Merge Monotonicity / Associativity / Idempotence
    3. Lexer Progress, Well-Founded Termination Measure & Token Bounds Safety
    4. Pratt Precedence Hierarchy, Binding Soundness & Bounded Climbing Depth (<= 9)
    5. Tag Enum Bijection (`BinOpKind_tag` / `BinOpKind_from_tag` roundtrip)
-/

import TautSpecDefs

namespace SyntaxMetatheory

open main

-- ============================================================================
-- Section 1: NodeId::DUMMY Fail-Closed Exclusion & Arena Allocation Safety
-- ============================================================================

theorem thm_node_id_dummy_excluded :
    node_id_is_valid NODE_ID_DUMMY = false ∧
    ∀ raw : Int, node_id_is_valid raw = true ↔ raw ≥ 1 := by
  constructor
  · decide
  · intro raw
    simp [node_id_is_valid]

theorem thm_node_id_dummy_never_valid :
    node_id_is_valid 0 = false := by
  decide

theorem thm_node_id_neg_never_valid (raw : Int) (h : raw ≤ 0) :
    node_id_is_valid raw = false := by
  simp only [node_id_is_valid, decide_eq_false_iff_not]
  omega

theorem thm_node_id_next_valid (cur : Int) (h0 : 0 ≤ cur) (_hmax : cur < MAX_SYNTAX_INT) :
    node_id_next cur = cur + 1 ∧
    node_id_is_valid (node_id_next cur) = true ∧
    node_id_next cur > cur := by
  unfold node_id_next node_id_is_valid
  refine ⟨rfl, ?_, by omega⟩
  simp only [decide_eq_true_eq]
  omega

theorem thm_node_id_next_injective (a b : Int) :
    node_id_next a = node_id_next b → a = b := by
  simp only [node_id_next]
  omega

/-- Inductive multi-step arena allocation: allocating `k` nodes starting from `base >= 0`
    strictly advances the counter to `base + k` and produces a valid non-DUMMY `NodeId` for all `k >= 1`. -/
def allocN (base : Int) : Nat → Int
  | 0 => base
  | n + 1 => node_id_next (allocN base n)

theorem thm_arena_alloc_n_closed_form (base : Int) (k : Nat) :
    allocN base k = base + (k : Int) := by
  induction k with
  | zero => simp [allocN]
  | succ n ih =>
    simp only [allocN, node_id_next, ih]
    omega

theorem thm_arena_alloc_never_dummy (base : Int) (k : Nat) (hb : 0 ≤ base) (hk : 1 ≤ k) :
    node_id_is_valid (allocN base k) = true ∧ allocN base k ≠ NODE_ID_DUMMY := by
  rw [thm_arena_alloc_n_closed_form]
  simp only [node_id_is_valid, NODE_ID_DUMMY, decide_eq_true_eq]
  omega

theorem thm_arena_alloc_distinct (base : Int) (i j : Nat) (hne : i ≠ j) :
    allocN base i ≠ allocN base j := by
  rw [thm_arena_alloc_n_closed_form, thm_arena_alloc_n_closed_form]
  omega

-- ============================================================================
-- Section 2: Source Span Ordering & Lattice Merge Properties
-- ============================================================================

theorem thm_span_ordered_sound (s e : Int) :
    span_ordered s e = true ↔ (0 ≤ s ∧ s ≤ e) := by
  simp [span_ordered, Bool.and_eq_true]

theorem thm_span_merge_start_le (a b : Int) :
    span_merge_start a b ≤ a ∧ span_merge_start a b ≤ b := by
  unfold span_merge_start
  split <;> omega

theorem thm_span_merge_end_ge (a b : Int) :
    span_merge_end a b ≥ a ∧ span_merge_end a b ≥ b := by
  unfold span_merge_end
  split <;> omega

theorem thm_span_merge_preserves_ordered
    (s1 e1 s2 e2 : Int)
    (h1 : span_ordered s1 e1 = true)
    (h2 : span_ordered s2 e2 = true) :
    span_ordered (span_merge_start s1 s2) (span_merge_end e1 e2) = true := by
  simp only [span_ordered, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
  unfold span_merge_start span_merge_end
  split <;> split <;> omega

theorem thm_span_merge_start_comm (a b : Int) :
    span_merge_start a b = span_merge_start b a := by
  unfold span_merge_start
  split <;> split <;> omega

theorem thm_span_merge_end_comm (a b : Int) :
    span_merge_end a b = span_merge_end b a := by
  unfold span_merge_end
  split <;> split <;> omega

theorem thm_span_merge_start_assoc (a b c : Int) :
    span_merge_start (span_merge_start a b) c = span_merge_start a (span_merge_start b c) := by
  unfold span_merge_start
  repeat (first | omega | split)

theorem thm_span_merge_end_assoc (a b c : Int) :
    span_merge_end (span_merge_end a b) c = span_merge_end a (span_merge_end b c) := by
  unfold span_merge_end
  repeat (first | omega | split)

theorem thm_span_merge_idem (s e : Int) :
    span_merge_start s s = s ∧ span_merge_end e e = e := by
  unfold span_merge_start span_merge_end
  split <;> split <;> omega

-- ============================================================================
-- Section 3: Lexer Progress, Well-Founded Termination & Span Bounds Safety
-- ============================================================================

theorem thm_lex_step_progress (pos next_pos limit : Int) :
    lex_step_progress pos next_pos limit = true ↔
    (0 ≤ pos ∧ pos < next_pos ∧ next_pos ≤ limit) := by
  simp only [lex_step_progress, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Well-founded termination measure: every valid lexer step strictly decreases
    the remaining byte count `(limit - pos).toNat`, guaranteeing termination. -/
theorem thm_lex_step_decreases_measure (pos next_pos limit : Int)
    (h : lex_step_progress pos next_pos limit = true) :
    (limit - next_pos).toNat < (limit - pos).toNat := by
  rw [thm_lex_step_progress] at h
  omega

theorem thm_lex_step_inc_progress (pos limit : Int)
    (h0 : 0 ≤ pos) (hlt : pos < limit) (hmax : limit ≤ MAX_SYNTAX_INT) :
    lex_step_progress pos (step_inc pos) limit = true := by
  simp only [lex_step_progress, step_inc, MAX_SYNTAX_INT, Bool.and_eq_true, decide_eq_true_eq] at *
  have h1 : ¬ pos < 0 := by omega
  have h2 : pos < 9223372036854775807 := by omega
  simp [h1, h2]
  omega

theorem thm_lex_span_within (s e limit : Int) :
    lex_span_within s e limit = true ↔ (0 ≤ s ∧ s ≤ e ∧ e ≤ limit) := by
  simp only [lex_span_within, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem thm_lex_span_implies_ordered (s e limit : Int)
    (h : lex_span_within s e limit = true) :
    span_ordered s e = true := by
  rw [thm_lex_span_within] at h
  rw [thm_span_ordered_sound]
  omega

theorem thm_lex_span_merge_within
    (s1 e1 s2 e2 limit : Int)
    (h1 : lex_span_within s1 e1 limit = true)
    (h2 : lex_span_within s2 e2 limit = true) :
    lex_span_within (span_merge_start s1 s2) (span_merge_end e1 e2) limit = true := by
  rw [thm_lex_span_within] at h1 h2 ⊢
  unfold span_merge_start span_merge_end
  split <;> split <;> omega

-- ============================================================================
-- Section 4: Pratt Precedence Hierarchy & Bounded Climbing Termination
-- ============================================================================

theorem thm_pratt_binop_prec_bounded (tag : Int) :
    0 ≤ pratt_binop_prec tag ∧ pratt_binop_prec tag ≤ 9 := by
  unfold pratt_binop_prec
  repeat (first | omega | split)

theorem thm_pratt_should_bind_sound (bp min_bp : Int) :
    pratt_should_bind bp min_bp = true ↔ (bp > 0 ∧ bp ≥ min_bp) := by
  simp [pratt_should_bind]

theorem thm_pratt_next_min_bp_strict (bp : Int) (hlo : 1 ≤ bp) (hhi : bp ≤ 9) :
    pratt_next_min_bp bp = bp + 1 ∧
    pratt_next_min_bp bp > bp ∧
    pratt_next_min_bp bp ≤ 10 := by
  unfold pratt_next_min_bp
  omega

/-- Strict climbing termination measure: `(10 - min_bp).toNat` strictly decreases on every
    left-associative Pratt recursion step, bounding operator precedence depth to <= 9. -/
theorem thm_pratt_climb_decreases_measure (bp min_bp : Int)
    (hbp : 1 ≤ bp ∧ bp ≤ 9) (hbind : pratt_should_bind bp min_bp = true) :
    (10 - pratt_next_min_bp bp).toNat < (10 - min_bp).toNat := by
  rw [thm_pratt_should_bind_sound] at hbind
  unfold pratt_next_min_bp
  omega

theorem thm_pratt_non_binop_never_binds (min_bp : Int) :
    pratt_should_bind (pratt_binop_prec (BinOpKind_tag BinOpKind.BinNone)) min_bp = false := by
  simp [pratt_should_bind, pratt_binop_prec, BinOpKind_tag]

/-- Full strict Taut 0.7 binary operator precedence chain:
    `*`/`/`/`%`/`@` (9) > `+`/`-`/`++` (8) > `<<`/`>>` (7) > cmp (6)
    > `&` (5) > `^` (4) > `|` (3) > `&&` (2) > `||` (1) > non-binop (0). -/
theorem thm_pratt_precedence_strict_chain :
    pratt_binop_prec (BinOpKind_tag BinOpKind.BinMul) > pratt_binop_prec (BinOpKind_tag BinOpKind.BinAdd) ∧
    pratt_binop_prec (BinOpKind_tag BinOpKind.BinAdd) > pratt_binop_prec (BinOpKind_tag BinOpKind.BinShl) ∧
    pratt_binop_prec (BinOpKind_tag BinOpKind.BinShl) > pratt_binop_prec (BinOpKind_tag BinOpKind.BinEq) ∧
    pratt_binop_prec (BinOpKind_tag BinOpKind.BinEq) > pratt_binop_prec (BinOpKind_tag BinOpKind.BinBitAnd) ∧
    pratt_binop_prec (BinOpKind_tag BinOpKind.BinBitAnd) > pratt_binop_prec (BinOpKind_tag BinOpKind.BinBitXor) ∧
    pratt_binop_prec (BinOpKind_tag BinOpKind.BinBitXor) > pratt_binop_prec (BinOpKind_tag BinOpKind.BinBitOr) ∧
    pratt_binop_prec (BinOpKind_tag BinOpKind.BinBitOr) > pratt_binop_prec (BinOpKind_tag BinOpKind.BinAnd) ∧
    pratt_binop_prec (BinOpKind_tag BinOpKind.BinAnd) > pratt_binop_prec (BinOpKind_tag BinOpKind.BinOr) ∧
    pratt_binop_prec (BinOpKind_tag BinOpKind.BinOr) > pratt_binop_prec (BinOpKind_tag BinOpKind.BinNone) := by
  decide

theorem thm_pratt_left_assoc_rejects_same_prec (bp : Int) (_hlo : 1 ≤ bp) (_hhi : bp ≤ 9) :
    pratt_should_bind bp (pratt_next_min_bp bp) = false := by
  unfold pratt_should_bind pratt_next_min_bp
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  right
  omega

-- ============================================================================
-- Section 5: Tag Enum Roundtrip & Injectivity
-- ============================================================================

theorem thm_binop_tag_roundtrip (op : BinOpKind) :
    BinOpKind_from_tag (BinOpKind_tag op) = Option.some op := by
  cases op <;> rfl

theorem thm_binop_tag_injective (a b : BinOpKind)
    (h : BinOpKind_tag a = BinOpKind_tag b) : a = b := by
  have ha := thm_binop_tag_roundtrip a
  have hb := thm_binop_tag_roundtrip b
  rw [h] at ha
  rw [ha] at hb
  exact Option.some.inj hb

theorem thm_declkind_tag_roundtrip (dk : DeclKind) :
    DeclKind_from_tag (DeclKind_tag dk) = Option.some dk := by
  cases dk <;> rfl

theorem thm_stmtkind_tag_roundtrip (sk : StmtKind) :
    StmtKind_from_tag (StmtKind_tag sk) = Option.some sk := by
  cases sk <;> rfl

theorem thm_exprkind_tag_roundtrip (ek : ExprKind) :
    ExprKind_from_tag (ExprKind_tag ek) = Option.some ek := by
  cases ek <;> rfl

end SyntaxMetatheory

open SyntaxMetatheory
