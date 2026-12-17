//! Phase 3A.3 · General Pure-Expr `old(...)` SMT Support & Sequential Single-`inout` Lean 4 Projection.
//!
//! Validates both deliverables end-to-end:
//! 1. Compositional `old(e)` SMT & L0 support (`old(len(self.files))`, `old(self.files.len())`,
//!    `old(len(xs))`, `old(self.a + self.b)`, `old(self.items[i])`, `old(self.items[self.idx])`,
//!    `forall j ... old(self.items[j])`, pure helpers, `QF_BV`, and fail-closed rejections).
//! 2. Sequential single-`inout` Lean 4 state-transition projection (`S → A... → S × R`) with
//!    record `where`-invariant preservation, untouched-field frame proofs, `old(e)` postconditions,
//!    early-return unchanged-state proofs, `List.push` (`SourceMap.add_file`), `match`/`Option`/
//!    `Result`, refined scalar `inout`, live Lean 4 kernel verification (guarded by `find_lean_bin()`),
//!    fail-closed buggy-implementation rejection, and fail-closed eligibility rejections.

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use taut_prove::l0::{AbsInt, Interval, L0Env, L0Result};
use taut_prove::lean4::{
    InoutRejectReason, check_single_inout_lean_eligibility, export_program_to_lean4,
    verify_lean4_certificates_dir, write_lean4_export_dir,
};
use taut_prove::smt::{SmtOutcome, SmtQuery};
use taut_syntax::*;

static TMP_COUNTER: AtomicUsize = AtomicUsize::new(1);

fn parse_and_expand(src: &str) -> Program {
    let mut prog = parse(src).unwrap_or_else(|e| panic!("parse failed: {:?}\nsrc:\n{}", e, src));
    expand_program(&mut prog).unwrap_or_else(|e| panic!("expand failed: {}\nsrc:\n{}", e, src));
    prog
}

fn parse_expr_from_ensures(expr_src: &str) -> Expr {
    let src = format!(
        "fn _dummy(inout self Int, i Int, qty Int, result Int) Int\n    ensures {}\n{{\n    0\n}}\n",
        expr_src
    );
    let prog = parse_and_expand(&src);
    for it in &prog.items {
        if let Item::Fn(f) = it {
            return f.ensures[0].clone();
        }
    }
    unreachable!("dummy fn missing")
}

fn find_lean_bin() -> Option<PathBuf> {
    let bin = std::env::var_os("TAUT_LEAN4_BIN")
        .filter(|v| !v.is_empty())
        .or_else(|| {
            std::env::var_os("TAUT_LEAN_BIN").filter(|v| {
                let s = PathBuf::from(v)
                    .file_name()
                    .and_then(|n| n.to_str())
                    .unwrap_or("")
                    .to_ascii_lowercase();
                !s.is_empty() && !s.contains("taut-lean") && !s.contains("taut_lean")
            })
        })
        .unwrap_or_else(|| std::ffi::OsString::from("lean"));
    if let Ok(out) = Command::new(&bin).arg("--version").output()
        && out.status.success()
    {
        return Some(PathBuf::from(bin));
    }
    None
}

fn mk_tmp_dir(tag: &str) -> PathBuf {
    let id = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "taut_p3a3_{}_{}_{}",
        tag,
        std::process::id(),
        id
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn assert_lean4_inout_proved(
    prog: &Program,
    mod_name: &str,
    expected_theorems: &[&str],
) -> String {
    let dir = mk_tmp_dir(mod_name);
    let man = write_lean4_export_dir(&dir, prog, mod_name).expect("write lean4 export dir");
    let spec_path = dir.join(&man.spec_file);
    let spec = std::fs::read_to_string(&spec_path).expect("read TautSpec.lean");

    for thm in expected_theorems {
        assert!(
            man.obligations
                .iter()
                .any(|o| o.lean_theorem_name == *thm),
            "[{}] expected theorem `{}` in manifest {:?}\nSpec:\n{}",
            mod_name,
            thm,
            man.obligations
                .iter()
                .map(|o| o.lean_theorem_name.as_str())
                .collect::<Vec<_>>(),
            spec
        );
    }
    assert!(
        !spec.contains("sorry") && !spec.contains("admit"),
        "[{}] expected 0 sorry/admit in Lean 4 export:\n{}",
        mod_name,
        spec
    );

    let audit = verify_lean4_certificates_dir(&dir).expect("audit lean4 dir");
    assert!(
        audit.ok && audit.verified >= expected_theorems.len(),
        "[{}] Lean 4 certificate audit failed: {:?}\nSpec:\n{}",
        mod_name,
        audit.failed,
        spec
    );
    if find_lean_bin().is_some() {
        assert!(
            audit.solver.contains("kernel"),
            "[{}] expected live Lean 4 kernel audit when `lean` is installed, got solver `{}`",
            mod_name,
            audit.solver
        );
    }

    let _ = std::fs::remove_dir_all(&dir);
    spec
}

fn assert_lean4_inout_fails_closed(prog: &Program, mod_name: &str, target_thm: &str) {
    let dir = mk_tmp_dir(mod_name);
    let man = write_lean4_export_dir(&dir, prog, mod_name).expect("write lean4 export dir");
    let spec_path = dir.join(&man.spec_file);
    let spec = std::fs::read_to_string(&spec_path).expect("read TautSpec.lean");

    assert!(
        man.obligations
            .iter()
            .any(|o| o.lean_theorem_name == target_thm),
        "[{}] negative control must emit `{}` so Lean 4 can fail closed!\nSpec:\n{}",
        mod_name,
        target_thm,
        spec
    );

    let audit = verify_lean4_certificates_dir(&dir).expect("audit lean4 dir");
    if find_lean_bin().is_some() {
        assert!(
            !audit.ok,
            "[{}] BUGGY single-inout implementation unexpectedly passed Lean 4 kernel!\nSpec:\n{}",
            mod_name,
            spec
        );
    }

    let _ = std::fs::remove_dir_all(&dir);
}

// ============================================================================
// Part A: General Pure-Expr `old(...)` SMT & L0 Tests
// ============================================================================

#[test]
fn smt_old_expr_len_record_field_and_method_syntax() {
    // Mirrors SourceMap.add_file:
    //   ensures len(self.files) == old(len(self.files)) + 1 && result == old(len(self.files))
    let mut q = SmtQuery::new(BTreeMap::new());
    q.mark_old_root("self");
    q.declare_int("__len__self__files");
    q.declare_int("__len__old__self__files");
    q.declare_int("result");
    q.premises.push("(>= __len__old__self__files 0)".into());
    q.premises.push("(= __len__self__files (+ __len__old__self__files 1))".into());
    q.premises.push("(= result __len__old__self__files)".into());

    let empty = BTreeMap::new();
    let goal_fn_len =
        parse_expr_from_ensures("len(self.files) == old(len(self.files)) + 1 && result == old(len(self.files))");
    let mut q1 = q.clone();
    q1.set_goal_expr(&goal_fn_len, &empty)
        .expect("encode old(len(self.files))");
    assert_eq!(q1.solve(), SmtOutcome::Proved);

    let goal_method_len = parse_expr_from_ensures("self.files.len() == old(self.files.len()) + 1");
    let mut q2 = q.clone();
    q2.set_goal_expr(&goal_method_len, &empty)
        .expect("encode old(self.files.len())");
    assert_eq!(q2.solve(), SmtOutcome::Proved);

    // L0 naming parity: old(len(self.files)) resolves identically to "__len__old__self__files".
    let mut env = L0Env::default();
    env.set_int(
        "__len__old__self__files",
        AbsInt::top().refine_interval(Interval { min: 0, max: i128::MAX }),
    );
    env.set_int(
        "__len__self__files",
        AbsInt::top().refine_interval(Interval { min: 1, max: i128::MAX }),
    );
    env.diffs
        .insert(("__len__self__files".into(), "__len__old__self__files".into()), 1);
    env.diffs
        .insert(("__len__old__self__files".into(), "__len__self__files".into()), -1);
    let l0_goal = parse_expr_from_ensures("len(self.files) == old(len(self.files)) + 1");
    assert_eq!(env.check_predicate(&l0_goal, None), L0Result::Proved);
}

#[test]
fn smt_old_expr_direct_container_len_arithmetic_and_nested_fields() {
    let empty = BTreeMap::new();

    // 1. Direct `inout xs List[Int]`: len(xs) >= old(len(xs))
    let mut q_len = SmtQuery::new(BTreeMap::new());
    q_len.mark_old_root("xs");
    q_len.declare_int("__len__xs");
    q_len.declare_int("__len__old__xs");
    q_len.premises.push("(>= __len__old__xs 0)".into());
    q_len.premises.push("(or (= __len__xs __len__old__xs) (= __len__xs (+ __len__old__xs 1)))".into());
    let g_len = parse_expr_from_ensures("len(xs) >= old(len(xs))");
    q_len.set_goal_expr(&g_len, &empty).expect("encode old(len(xs))");
    assert_eq!(q_len.solve(), SmtOutcome::Proved);

    // 2. General arithmetic `old(self.a + self.b)` conservation across transfer
    let mut q_arith = SmtQuery::new(BTreeMap::new());
    q_arith.mark_old_root("self");
    q_arith.mark_immutable_var("qty");
    q_arith.declare_int("self__a");
    q_arith.declare_int("self__b");
    q_arith.declare_int("old__self__a");
    q_arith.declare_int("old__self__b");
    q_arith.declare_int("qty");
    q_arith.premises.push("(= self__a (- old__self__a qty))".into());
    q_arith.premises.push("(= self__b (+ old__self__b qty))".into());
    let g_arith = parse_expr_from_ensures("self.a + self.b == old(self.a + self.b)");
    q_arith
        .set_goal_expr(&g_arith, &empty)
        .expect("encode old(self.a + self.b)");
    assert_eq!(q_arith.solve(), SmtOutcome::Proved);

    // 3. Nested record fields `old(self.inner.count + 1)` and `old(len(self.inner.items))`
    let mut q_nest = SmtQuery::new(BTreeMap::new());
    q_nest.mark_old_root("self");
    q_nest.declare_int("self__inner__count");
    q_nest.declare_int("old__self__inner__count");
    q_nest.declare_int("__len__self__inner__items");
    q_nest.declare_int("__len__old__self__inner__items");
    q_nest.premises.push("(= self__inner__count (+ old__self__inner__count 1))".into());
    q_nest.premises.push("(= __len__self__inner__items (+ __len__old__self__inner__items 1))".into());
    let g_nest = parse_expr_from_ensures(
        "self.inner.count == old(self.inner.count + 1) && len(self.inner.items) == old(len(self.inner.items)) + 1",
    );
    q_nest
        .set_goal_expr(&g_nest, &empty)
        .expect("encode nested old(...)");
    assert_eq!(q_nest.solve(), SmtOutcome::Proved);
}

#[test]
fn smt_old_expr_indexing_and_quantifier_binder_scoping() {
    let empty = BTreeMap::new();

    // 1. `old(self.items[i])` (immutable `i`) AND `old(self.items[self.idx])` (inout `self.idx`)
    let mut q = SmtQuery::new(BTreeMap::new());
    q.mark_old_root("self");
    q.mark_immutable_var("i");
    q.declare_int("i");
    q.declare_int("self__idx");
    q.declare_int("old__self__idx");
    q.declare_int("result");
    q.declare_int("__len__self__items");
    q.declare_int("__len__old__self__items");
    q.declare_int_array("__arr__self__items");
    q.declare_int_array("__arr__old__self__items");
    q.premises.push("(>= i 0)".into());
    q.premises.push("(< i __len__old__self__items)".into());
    q.premises.push("(>= old__self__idx 0)".into());
    q.premises.push("(< old__self__idx __len__old__self__items)".into());
    q.premises.push("(= __len__self__items __len__old__self__items)".into());
    q.premises.push("(= __arr__self__items (store __arr__old__self__items (+ old__self__idx 1) 99))".into());
    q.premises.push("(= self__idx (+ old__self__idx 1))".into());
    q.premises.push("(not (= i (+ old__self__idx 1)))".into());
    q.premises.push("(= result (select __arr__old__self__items old__self__idx))".into());

    let g1 = parse_expr_from_ensures(
        "self.items[i] == old(self.items[i]) && result == old(self.items[self.idx])",
    );
    q.set_goal_expr(&g1, &empty)
        .expect("encode old(self.items[i]) and old(self.items[self.idx])");
    assert_eq!(q.solve(), SmtOutcome::Proved);

    // 2. Quantifier binder `j` inside `old(self.items[j])` MUST NOT become `old__j`!
    let mut q2 = SmtQuery::new(BTreeMap::new());
    q2.mark_old_root("self");
    q2.declare_int("__len__old__self__items");
    q2.declare_int("__len__self__items");
    q2.declare_int_array("__arr__old__self__items");
    q2.declare_int_array("__arr__self__items");
    q2.premises.push("(>= __len__old__self__items 0)".into());
    q2.premises.push("(= __len__self__items (+ __len__old__self__items 1))".into());
    q2.premises.push(
        "(= __arr__self__items (store __arr__old__self__items __len__old__self__items 42))".into(),
    );
    let g2 = parse_expr_from_ensures(
        "forall j in 0..old(len(self.items)): self.items[j] == old(self.items[j])",
    );
    q2.set_goal_expr(&g2, &empty)
        .expect("encode forall j with old(self.items[j])");
    assert_eq!(q2.solve(), SmtOutcome::Proved);
}

#[test]
fn smt_old_expr_pure_helper_and_qf_bv() {
    let helper_prog = parse_and_expand("pure fn double_val(v Int) Int { v * 2 }\n");
    let mut pure_fns = BTreeMap::new();
    for it in &helper_prog.items {
        if let Item::Fn(f) = it {
            pure_fns.insert(f.name.clone(), f.clone());
        }
    }

    let mut q = SmtQuery::new(pure_fns);
    q.mark_old_root("self");
    q.declare_int("self__x");
    q.declare_int("old__self__x");
    q.premises.push("(= self__x (* old__self__x 2))".into());
    let goal = parse_expr_from_ensures("self.x == old(double_val(self.x))");
    q.set_goal_expr(&goal, &BTreeMap::new())
        .expect("encode old(double_val(self.x))");
    assert_eq!(q.solve(), SmtOutcome::Proved);

    // End-to-end QF_BV support for `old(self.flags & 255)` via Z3 BV solver fallback
    let empty = BTreeMap::new();
    let mut q_bv = SmtQuery::new(BTreeMap::new());
    q_bv.mark_old_root("self");
    q_bv.declare_int("self__flags");
    q_bv.declare_int("old__self__flags");
    q_bv.int_var_kinds
        .insert("self__flags".into(), ScalarKind::U64);
    q_bv.int_var_kinds
        .insert("old__self__flags".into(), ScalarKind::U64);
    let prem = parse_expr_from_ensures("self.flags == (old(self.flags) | 256)");
    q_bv.add_premise_expr(&prem, &empty)
        .expect("premise with old(self.flags)");
    let bv_goal = parse_expr_from_ensures("(self.flags & 255) == old(self.flags & 255)");
    q_bv.set_goal_expr(&bv_goal, &empty)
        .expect("goal with old(self.flags & 255)");
    assert_eq!(q_bv.solve(), SmtOutcome::Proved);
}

#[test]
fn smt_old_expr_fail_closed_negative_controls() {
    let empty = BTreeMap::new();
    let mut q = SmtQuery::new(BTreeMap::new());
    q.mark_old_root("self");
    q.declare_int("__len__self__files");
    q.declare_int("__len__old__self__files");
    q.declare_int("result");
    q.premises.push("(>= __len__old__self__files 0)".into());
    q.premises.push("(= __len__self__files (+ __len__old__self__files 1))".into());

    // 1. `old(result)` must be rejected fail-closed.
    let g_res = parse_expr_from_ensures("result == old(result)");
    assert!(
        q.clone().set_goal_expr(&g_res, &empty).is_err(),
        "`old(result)` MUST fail closed in SMT encoding"
    );

    // 2. Impure assignment block inside `old(...)` must be rejected fail-closed.
    let g_impure = parse_expr_from_ensures("old({ self.x = 1; self.x }) == 1");
    assert!(
        q.clone().set_goal_expr(&g_impure, &empty).is_err(),
        "impure statement inside `old(...)` MUST fail closed"
    );

    // 3. Untracked / undeclared variable inside `old(...)` must fail closed.
    let g_untracked = parse_expr_from_ensures("result == old(untracked_local)");
    assert!(
        q.clone().set_goal_expr(&g_untracked, &empty).is_err(),
        "undeclared variable inside `old(...)` MUST fail closed"
    );

    // 4. Missing field snapshot `old(self.missing_field)` must fail closed.
    let g_missing = parse_expr_from_ensures("result == old(self.missing_field)");
    assert!(
        q.clone().set_goal_expr(&g_missing, &empty).is_err(),
        "missing entry snapshot `old__self__missing_field` MUST fail closed"
    );

    // 5. Buggy postcondition `len(self.files) == old(len(self.files)) + 2` must NOT prove.
    let g_buggy = parse_expr_from_ensures("len(self.files) == old(len(self.files)) + 2");
    let mut q_buggy = q.clone();
    q_buggy
        .set_goal_expr(&g_buggy, &empty)
        .expect("buggy expr encodes cleanly");
    assert!(
        matches!(q_buggy.solve(), SmtOutcome::Counterexample(_)),
        "buggy postcondition must produce a Counterexample, never Proved"
    );
}

// ============================================================================
// Part B: Sequential Single-`inout` Lean 4 Projection (`S × A → S × R`)
// ============================================================================

#[test]
fn lean4_single_inout_record_invariant_frame_and_early_return_result() {
    let src = r#"
record Account {
    id Int
    tag Int
    avail Int
    reserved Int
    where avail >= 0
    where reserved >= 0
    where avail + reserved >= 0
}

impl Account {
    fn reserve(inout self, qty Int) Result[Int, Int]
        requires qty > 0
        ensures match result {
            Ok(rem) =>
                self.avail == old(self.avail) - qty &&
                self.reserved == old(self.reserved) + qty &&
                self.avail + self.reserved == old(self.avail + self.reserved) &&
                rem == self.avail,
            Err(_) =>
                self.avail == old(self.avail) &&
                self.reserved == old(self.reserved)
        }
    {
        if qty > self.avail {
            return Err(-1)
        }
        self.avail -= qty
        self.reserved += qty
        Ok(self.avail)
    }
}
"#;
    let prog = parse_and_expand(src);
    assert_eq!(
        check_single_inout_lean_eligibility(&prog, "Account_reserve"),
        Ok(())
    );
    let spec = assert_lean4_inout_proved(
        &prog,
        "P3A3AccountReserve",
        &[
            "taut_obl_Account_reserve_inv",
            "taut_obl_Account_reserve_frame",
            "taut_obl_Account_reserve_ensures_0",
        ],
    );
    assert!(
        spec.contains("def Account_reserve (self : Account) (qty : Int) : Account × (TautResult Int Int)"),
        "expected S × R projection def in:\n{}",
        spec
    );
    assert!(
        spec.contains("{ self with avail :=") && spec.contains("{ self with reserved :="),
        "expected Lean 4 structure update syntax in:\n{}",
        spec
    );
    assert!(
        spec.contains(".id = self.id") && spec.contains(".tag = self.tag"),
        "expected untouched-field frame theorem for `id` and `tag` in:\n{}",
        spec
    );
}

#[test]
fn lean4_single_inout_sourcemap_add_file_real_world_pattern() {
    // Mirrors `/Users/lijie/source/taut-lang/taut-kit/diag/source_map.taut` (`SourceMap.add_file`).
    let src = r#"
pub type FileId = Int where self >= 0

record SourceFile {
    id FileId
    path Text
    content Text
}

record SourceMap {
    files List[SourceFile]
    epoch Int
}

impl SourceMap {
    fn add_file(inout self, path Text, content Text) FileId
        ensures len(self.files) == old(len(self.files)) + 1 && result.raw() == old(len(self.files))
    {
        let id = len(self.files)
        self.files.push(SourceFile { id = FileId.from(id), path = path, content = content })
        FileId.from(id)
    }
}
"#;
    let prog = parse_and_expand(src);
    assert_eq!(
        check_single_inout_lean_eligibility(&prog, "SourceMap_add_file"),
        Ok(())
    );
    let spec = assert_lean4_inout_proved(
        &prog,
        "P3A3SourceMapAddFile",
        &[
            "taut_obl_SourceMap_add_file_frame",
            "taut_obl_SourceMap_add_file_ensures_0",
        ],
    );
    assert!(
        spec.contains("def SourceMap_add_file") && spec.contains("++ ["),
        "expected List.push (`++ [...]`) state projection in:\n{}",
        spec
    );
    assert!(
        spec.contains(".epoch = self.epoch"),
        "expected untouched `epoch` frame preservation in:\n{}",
        spec
    );
}

#[test]
fn lean4_single_inout_match_enum_and_conditional_state_updates() {
    let src = r#"
enum Cmd {
    Deposit(Int)
    Withdraw(Int)
    Reset
}

record Vault {
    owner Int
    bal Int
    ops Int
    where bal >= 0
    where ops >= 0
}

impl Vault {
    fn exec(inout self, cmd Cmd) Int
        ensures self.ops == old(self.ops) + 1 && result == self.bal
    {
        match cmd {
            Cmd.Deposit(n) => {
                if n > 0 {
                    self.bal += n
                }
            }
            Cmd.Withdraw(n) => {
                if n > 0 && n <= self.bal {
                    self.bal -= n
                }
            }
            Cmd.Reset => {
                self.bal = 0
            }
        }
        self.ops += 1
        self.bal
    }

    fn try_take(inout self, amt Int) Option[Int]
        requires amt > 0
        ensures match result {
            Some(v) => v == amt && self.bal == old(self.bal) - amt && self.ops == old(self.ops) + 1,
            None => self.bal == old(self.bal) && self.ops == old(self.ops)
        }
    {
        if amt > self.bal {
            return None
        }
        self.bal -= amt
        self.ops += 1
        Some(amt)
    }
}
"#;
    let prog = parse_and_expand(src);
    let spec = assert_lean4_inout_proved(
        &prog,
        "P3A3VaultMatchOpt",
        &[
            "taut_obl_Vault_exec_inv",
            "taut_obl_Vault_exec_frame",
            "taut_obl_Vault_exec_ensures_0",
            "taut_obl_Vault_try_take_inv",
            "taut_obl_Vault_try_take_frame",
            "taut_obl_Vault_try_take_ensures_0",
        ],
    );
    assert!(
        spec.contains(".owner = self.owner"),
        "expected untouched `owner` frame proof in:\n{}",
        spec
    );
}

#[test]
fn lean4_single_inout_free_fn_nonzero_index_and_refined_scalar() {
    let src = r#"
pub type NonNeg = Int where self >= 0

record Counter {
    tag Int
    val Int
    where val >= 0
}

fn apply_delta(delta Int, inout c Counter) Int
    requires delta >= 0
    ensures c.val == old(c.val) + delta && result == c.val
{
    c.val += delta
    c.val
}

fn bump_nonneg(inout n NonNeg, step Int) Int
    requires step >= 0
    ensures n == old(n) + step && result == n
{
    n += step
    n
}
"#;
    let prog = parse_and_expand(src);
    assert_eq!(
        check_single_inout_lean_eligibility(&prog, "apply_delta"),
        Ok(())
    );
    assert_eq!(
        check_single_inout_lean_eligibility(&prog, "bump_nonneg"),
        Ok(())
    );
    assert_lean4_inout_proved(
        &prog,
        "P3A3FreeAndScalarInout",
        &[
            "taut_obl_apply_delta_inv",
            "taut_obl_apply_delta_frame",
            "taut_obl_apply_delta_ensures_0",
            "taut_obl_bump_nonneg_inv",
            "taut_obl_bump_nonneg_ensures_0",
        ],
    );
}

#[test]
fn lean4_single_inout_where_invariant_only_without_ensures() {
    let src = r#"
record Ledger {
    id Int
    balance Int
    where balance >= 0
}

impl Ledger {
    fn credit(inout self, amt Int)
        requires amt >= 0
    {
        self.balance += amt
    }
}
"#;
    let prog = parse_and_expand(src);
    assert_lean4_inout_proved(
        &prog,
        "P3A3InvOnly",
        &[
            "taut_obl_Ledger_credit_inv",
            "taut_obl_Ledger_credit_frame",
        ],
    );
}

#[test]
fn lean4_single_inout_fail_closed_buggy_implementations() {
    // Bug 1: forgets guard, breaking record `where` invariant (`avail >= 0`).
    let buggy_inv = parse_and_expand(
        r#"
record Account {
    avail Int
    reserved Int
    where avail >= 0
    where reserved >= 0
}
impl Account {
    fn broken_reserve(inout self, qty Int)
        requires qty > 0
    {
        self.avail -= qty
        self.reserved += qty
    }
}
"#,
    );
    assert_lean4_inout_fails_closed(
        &buggy_inv,
        "P3A3BuggyInv",
        "taut_obl_Account_broken_reserve_inv",
    );

    // Bug 2: mutates `self.avail` BEFORE returning `Err(-1)`, breaking failure-path unchanged-state postcondition.
    let buggy_err_mutation = parse_and_expand(
        r#"
record Account {
    avail Int
    reserved Int
    where avail >= 0
    where reserved >= 0
}
impl Account {
    fn leaky_reserve(inout self, qty Int) Result[Int, Int]
        requires qty > 0
        ensures match result {
            Ok(rem) => self.avail == old(self.avail) - qty && rem == self.avail,
            Err(_) => self.avail == old(self.avail) && self.reserved == old(self.reserved)
        }
    {
        if qty > self.avail {
            self.reserved += 1
            return Err(-1)
        }
        self.avail -= qty
        self.reserved += qty
        Ok(self.avail)
    }
}
"#,
    );
    assert_lean4_inout_fails_closed(
        &buggy_err_mutation,
        "P3A3BuggyErrMut",
        "taut_obl_Account_leaky_reserve_ensures_0",
    );

    // Bug 3: wrong `old(...)` postcondition (+2 instead of +1).
    let buggy_old = parse_and_expand(
        r#"
record Counter {
    val Int
    where val >= 0
}
impl Counter {
    fn wrong_inc(inout self)
        ensures self.val == old(self.val) + 2
    {
        self.val += 1
    }
}
"#,
    );
    assert_lean4_inout_fails_closed(
        &buggy_old,
        "P3A3BuggyOld",
        "taut_obl_Counter_wrong_inc_ensures_0",
    );
}

#[test]
fn lean4_single_inout_fail_closed_ineligible_rejections() {
    let src = r#"
record Counter {
    val Int
    where val >= 0
}

record RawHolder {
    ptr Ptr[Int]
}

fn multi_inout(inout a Counter, inout b Counter)
    ensures a.val == old(a.val) + 1
{
    a.val += 1
    b.val += 1
}

fn loop_inout(inout c Counter, n Int)
    requires n >= 0
    ensures c.val >= old(c.val)
{
    while c.val < n {
        c.val += 1
    }
}

fn io_inout(inout c Counter)
    ensures c.val == old(c.val) + 1
{
    println("side effect")
    c.val += 1
}

fn local_var_inout(inout c Counter)
    ensures c.val == old(c.val) + 1
{
    var tmp = 1
    c.val += tmp
}

fn raw_holder_inout(inout r RawHolder)
    ensures true
{
}

@verify.opaque
fn opaque_inout(inout c Counter)
    ensures c.val == old(c.val) + 1
{
    c.val += 1
}

fn generic_inout[T](inout c Counter, x T)
    ensures c.val == old(c.val) + 1
{
    c.val += 1
}
"#;
    let prog = parse_and_expand(src);

    assert_eq!(
        check_single_inout_lean_eligibility(&prog, "multi_inout"),
        Err(InoutRejectReason::MultipleInoutParams(2))
    );
    assert_eq!(
        check_single_inout_lean_eligibility(&prog, "loop_inout"),
        Err(InoutRejectReason::UnsupportedStmt("loop".into()))
    );
    assert!(matches!(
        check_single_inout_lean_eligibility(&prog, "io_inout"),
        Err(InoutRejectReason::UnexportedOrImpureCallee(_))
    ));
    assert_eq!(
        check_single_inout_lean_eligibility(&prog, "local_var_inout"),
        Err(InoutRejectReason::UnsupportedStmt("local `var`".into()))
    );
    assert!(matches!(
        check_single_inout_lean_eligibility(&prog, "raw_holder_inout"),
        Err(InoutRejectReason::UnsupportedStateType(_))
    ));
    assert_eq!(
        check_single_inout_lean_eligibility(&prog, "opaque_inout"),
        Err(InoutRejectReason::UnsupportedFnModifier("verify.opaque"))
    );
    assert_eq!(
        check_single_inout_lean_eligibility(&prog, "generic_inout"),
        Err(InoutRejectReason::GenericInoutFn)
    );

    // Critically: `export_program_to_lean4` MUST emit ZERO theorems or unsound `def` stubs for
    // any of these rejected functions!
    let exp = export_program_to_lean4(&prog, "P3A3Rejected");
    assert!(
        exp.manifest.obligations.is_empty(),
        "ineligible inout functions MUST NOT emit unsound Lean theorems; got: {:?}\nSpec:\n{}",
        exp.manifest.obligations,
        exp.lean_source
    );
    for bad in [
        "def multi_inout",
        "def loop_inout",
        "def io_inout",
        "def local_var_inout",
        "def raw_holder_inout",
        "def opaque_inout",
        "def generic_inout",
    ] {
        assert!(
            !exp.lean_source.contains(bad),
            "rejected function `{}` must not emit a Lean def stub:\n{}",
            bad,
            exp.lean_source
        );
    }
}
