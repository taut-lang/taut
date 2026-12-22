/-
  packages/taut-compiler/proofs/lean4/MirMetatheory.lean
  Machine-checked Lean 4 metatheory for Taut's Pure-Taut MIR IR, Perceus RC Planner,
  and Direct Kova `.kbc` v1 Binary Emitter (`packages/taut-compiler/mir/`).

  Imports verbatim `TautMirSpecDefs.lean` exported directly by `taut check --export-lean4`,
  and proves (0 `sorry`, 0 custom axioms):
    1. DEF-134 Transitive Borrowed-Child RC Safety & Zero-UAF Theorems
    2. Shared Return Epilogue (`%__mir_ret_epilogue`) Linear Cost vs Quadratic Blowup
    3. SSA MIR Def-Before-Use Strict Order, Block-Param Arity & Target Bounds
    4. KBC v1 16-bit Pair Pack/Unpack Bitwise Roundtrip, Injectivity & Header Bounds
    5. MIR Type/Op/Terminator Enum Tag Roundtrips & Injectivity
-/

import TautMirSpecDefs

namespace MirMetatheory

open main

-- ============================================================================
-- Section 1: DEF-134 Transitive Borrowed-Child RC Safety (Zero-UAF)
-- ============================================================================

theorem thm_def134_parent_dominates_child (parent_last child_last : Int) :
    perceus_parent_covers_child parent_last child_last = true ↔
    parent_last ≥ child_last := by
  simp [perceus_parent_covers_child]

theorem thm_def134_extend_liveness_monotone (parent_last child_last : Int) :
    perceus_extend_liveness parent_last child_last ≥ parent_last ∧
    perceus_extend_liveness parent_last child_last ≥ child_last ∧
    perceus_parent_covers_child (perceus_extend_liveness parent_last child_last) child_last = true := by
  unfold perceus_extend_liveness perceus_parent_covers_child
  split <;> simp only [decide_eq_true_eq] <;> omega

theorem thm_def134_extend_liveness_comm (a b : Int) :
    perceus_extend_liveness a b = perceus_extend_liveness b a := by
  unfold perceus_extend_liveness
  split <;> split <;> omega

theorem thm_def134_extend_liveness_assoc (a b c : Int) :
    perceus_extend_liveness (perceus_extend_liveness a b) c =
    perceus_extend_liveness a (perceus_extend_liveness b c) := by
  unfold perceus_extend_liveness
  repeat (first | omega | split)

theorem thm_def134_extend_liveness_idem (a : Int) :
    perceus_extend_liveness a a = a := by
  unfold perceus_extend_liveness
  split <;> omega

theorem thm_perceus_rc_drop_safe (drop_pos eff_last_use : Int) :
    perceus_drop_after_last_use drop_pos eff_last_use = true ↔
    drop_pos ≥ eff_last_use := by
  simp [perceus_drop_after_last_use]

/-- Core DEF-134 Zero-UAF Soundness Theorem (multi-level borrowed-child chain `foo().a.b`):
    When `eff_parent` extends over `child_last` and `eff_grandparent` extends over `eff_parent`,
    ANY `RcDec` scheduled at/after `eff_grandparent` is mathematically guaranteed to execute
    strictly at/after BOTH `eff_parent` and `child_last` — making borrowed-child UAF impossible! -/
theorem thm_def134_transitive_chain_zero_uaf
    (gp_direct p_direct child_last drop_gp : Int)
    (hdrop : perceus_drop_after_last_use drop_gp
      (perceus_extend_liveness gp_direct (perceus_extend_liveness p_direct child_last)) = true) :
    drop_gp ≥ child_last ∧ drop_gp ≥ p_direct ∧ drop_gp ≥ gp_direct := by
  simp only [perceus_drop_after_last_use, decide_eq_true_eq] at hdrop
  unfold perceus_extend_liveness at hdrop
  repeat (first | omega | split at hdrop)

/-- Fail-closed DEF-134 Auditor Completeness:
    Any adversarial plan that drops a parent strictly before its borrowed child's last use
    is guaranteed to be rejected (`perceus_drop_after_last_use = false`) whenever parent
    liveness covers the child. -/
theorem thm_def134_auditor_rejects_premature_drop
    (eff_parent child_last drop_pos : Int)
    (hcov : perceus_parent_covers_child eff_parent child_last = true)
    (hpremature : drop_pos < child_last) :
    perceus_drop_after_last_use drop_pos eff_parent = false := by
  simp only [perceus_parent_covers_child, decide_eq_true_eq] at hcov
  simp only [perceus_drop_after_last_use, decide_eq_false_iff_not]
  omega

/-- Inductive n-step borrowed-child liveness propagation along an arbitrary-depth chain. -/
def chainExtend : List Int → Int → Int
  | [], leaf => leaf
  | p :: rest, leaf => perceus_extend_liveness p (chainExtend rest leaf)

theorem thm_def134_arbitrary_depth_chain_covers_leaf (ancestors : List Int) (leaf : Int) :
    perceus_parent_covers_child (chainExtend ancestors leaf) leaf = true := by
  induction ancestors with
  | nil =>
    simp [chainExtend, perceus_parent_covers_child]
  | cons p rest ih =>
    simp only [chainExtend]
    rw [thm_def134_parent_dominates_child] at ih ⊢
    have hmon := (thm_def134_extend_liveness_monotone p (chainExtend rest leaf)).2.1
    omega

-- ============================================================================
-- Section 2: Shared Return Epilogue (`%__mir_ret_epilogue`) Cost Bound
-- ============================================================================

theorem thm_perceus_epilogue_cost_linear (exits managed_locals : Int)
    (he : 0 ≤ exits) (hm : 0 ≤ managed_locals) :
    perceus_epilogue_ops exits managed_locals = exits + managed_locals ∧
    perceus_epilogue_ops exits managed_locals ≥ 0 := by
  unfold perceus_epilogue_ops
  omega

/-- For any multi-exit function (`exits >= 2`) with `>= 2` managed locals, the shared return
    epilogue emits strictly no more drop/branch ops than naive per-exit inline drops (`exits * locals`). -/
theorem thm_perceus_epilogue_beats_quadratic (exits managed_locals : Int)
    (he : 2 ≤ exits) (hm : 2 ≤ managed_locals) :
    perceus_epilogue_ops exits managed_locals ≤ exits * managed_locals := by
  unfold perceus_epilogue_ops
  have h1 : 0 ≤ (exits - 2) * (managed_locals - 2) := Int.mul_nonneg (by omega) (by omega)
  have h2 : (exits - 2) * (managed_locals - 2) = exits * managed_locals - 2 * exits - 2 * managed_locals + 4 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  omega

-- ============================================================================
-- Section 3: SSA MIR Def-Before-Use, Block-Param Arity & Target Bounds
-- ============================================================================

theorem thm_ssa_def_before_use_sound (def_pos use_pos : Int) :
    ssa_def_before_use def_pos use_pos = true ↔
    (0 ≤ def_pos ∧ def_pos < use_pos) := by
  simp [ssa_def_before_use]

theorem thm_ssa_def_before_use_irrefl (pos : Int) :
    ssa_def_before_use pos pos = false := by
  simp only [ssa_def_before_use, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  right
  omega

theorem thm_ssa_def_before_use_trans (a b c : Int)
    (hab : ssa_def_before_use a b = true)
    (hbc : ssa_def_before_use b c = true) :
    ssa_def_before_use a c = true := by
  rw [thm_ssa_def_before_use_sound] at hab hbc ⊢
  omega

theorem thm_ssa_block_param_arity_sound (arg_count param_count : Int) :
    ssa_block_param_arity_ok arg_count param_count = true ↔
    (0 ≤ arg_count ∧ arg_count = param_count) := by
  simp [ssa_block_param_arity_ok]

theorem thm_ssa_target_valid_sound (target_bb block_count : Int) :
    ssa_target_valid target_bb block_count = true ↔
    (0 ≤ target_bb ∧ target_bb < block_count) := by
  simp [ssa_target_valid]

-- ============================================================================
-- Section 4: KBC v1 Binary Encoding Soundness, Roundtrip & Header Bounds
-- ============================================================================

theorem thm_kbc_pack_u16_roundtrip (lo hi : Int)
    (hlo : 0 ≤ lo ∧ lo ≤ 65535) (_hhi : 0 ≤ hi ∧ hi ≤ 65535) :
    kbc_pack_u16_pair lo hi = lo + hi * 65536 ∧
    kbc_pack_u16_pair lo hi % 65536 = lo ∧
    kbc_pack_u16_pair lo hi / 65536 = hi := by
  unfold kbc_pack_u16_pair
  refine ⟨rfl, ?_, ?_⟩
  · omega
  · omega

theorem thm_kbc_pack_u16_injective (lo1 hi1 lo2 hi2 : Int)
    (h1 : 0 ≤ lo1 ∧ lo1 ≤ 65535 ∧ 0 ≤ hi1 ∧ hi1 ≤ 65535)
    (h2 : 0 ≤ lo2 ∧ lo2 ≤ 65535 ∧ 0 ≤ hi2 ∧ hi2 ≤ 65535)
    (heq : kbc_pack_u16_pair lo1 hi1 = kbc_pack_u16_pair lo2 hi2) :
    lo1 = lo2 ∧ hi1 = hi2 := by
  unfold kbc_pack_u16_pair at heq
  omega

theorem thm_kbc_header_min_bytes_sound (fn_count : Int)
    (h0 : 0 ≤ fn_count) (_hmax : fn_count ≤ 1048576) :
    kbc_header_min_bytes fn_count = 20 + fn_count * 4 ∧
    kbc_header_min_bytes fn_count ≥ 20 := by
  unfold kbc_header_min_bytes
  omega

theorem thm_kbc_header_min_bytes_monotone (a b : Int) (hle : a ≤ b) :
    kbc_header_min_bytes a ≤ kbc_header_min_bytes b := by
  unfold kbc_header_min_bytes
  omega

theorem thm_kbc_is_terminator_op_sound (op : Int) :
    kbc_is_terminator_op op = true ↔
    (op = 60 ∨ op = 61 ∨ op = 62 ∨ op = 63 ∨ op = 64 ∨ op = 65 ∨ op = 66) := by
  simp [kbc_is_terminator_op, or_assoc]

theorem thm_kbc_arith_never_terminator (op : Int) (hlo : 10 ≤ op) (hhi : op ≤ 25) :
    kbc_is_terminator_op op = false := by
  unfold kbc_is_terminator_op
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  omega

-- ============================================================================
-- Section 5: MIR Enum Tag Roundtrips & Injectivity
-- ============================================================================

theorem thm_mirtype_tag_roundtrip (t : MirTypeKind) :
    MirTypeKind_from_tag (MirTypeKind_tag t) = Option.some t := by
  cases t <;> rfl

theorem thm_mirop_tag_roundtrip (op : MirOpKind) :
    MirOpKind_from_tag (MirOpKind_tag op) = Option.some op := by
  cases op <;> rfl

theorem thm_mirterm_tag_roundtrip (tm : MirTermKind) :
    MirTermKind_from_tag (MirTermKind_tag tm) = Option.some tm := by
  cases tm <;> rfl

theorem thm_mirop_tag_injective (a b : MirOpKind)
    (h : MirOpKind_tag a = MirOpKind_tag b) : a = b := by
  have ha := thm_mirop_tag_roundtrip a
  have hb := thm_mirop_tag_roundtrip b
  rw [h] at ha
  rw [ha] at hb
  exact Option.some.inj hb

-- ============================================================================
-- Section 6: Milestone 1 `@mem.view` / `@mem.borrows` Perceus `BorrowEdge` Liveness
-- ============================================================================

/-- Branch-merge `BorrowEdge` liveness preservation (`TermJump`/`TermBranch` block params):
    When two CFG branches derive views from `owner` and merge into a block-param view `phi_last`,
    extending `owner`'s liveness through BOTH branch edges covers `phi_last` and both branches. -/
theorem thm_view_borrow_edge_branch_merge_preserves_liveness
    (owner_direct b1_last b2_last phi_last drop_owner : Int)
    (hdrop : perceus_drop_after_last_use drop_owner
      (perceus_extend_liveness
        (perceus_extend_liveness owner_direct (perceus_extend_liveness b1_last phi_last))
        (perceus_extend_liveness b2_last phi_last)) = true) :
    drop_owner ≥ owner_direct ∧ drop_owner ≥ b1_last ∧ drop_owner ≥ b2_last ∧ drop_owner ≥ phi_last := by
  simp only [perceus_drop_after_last_use, decide_eq_true_eq] at hdrop
  unfold perceus_extend_liveness at hdrop
  repeat (first | omega | split at hdrop)

/-- Full multi-hop `@mem.view` pipeline (`buf -> call(@mem.borrows) -> Ok(Header) -> unwrap -> h.host -> get_byte`):
    Any scheduled owner drop satisfying `perceus_drop_after_last_use` against `chainExtend`
    strictly dominates the leaf view read, preventing premature owner drop/reuse while views are live. -/
theorem thm_view_borrow_edge_pipeline_zero_uaf
    (ancestors : List Int) (leaf_view_last drop_owner : Int)
    (hdrop : perceus_drop_after_last_use drop_owner (chainExtend ancestors leaf_view_last) = true) :
    drop_owner ≥ leaf_view_last := by
  have hcov := thm_def134_arbitrary_depth_chain_covers_leaf ancestors leaf_view_last
  rw [thm_def134_parent_dominates_child] at hcov
  rw [thm_perceus_rc_drop_safe] at hdrop
  omega

#print axioms thm_view_borrow_edge_branch_merge_preserves_liveness
#print axioms thm_view_borrow_edge_pipeline_zero_uaf

end MirMetatheory

open MirMetatheory
