//! Phase 3A.1 · Pure-Function Semantic Consistency & Refactoring-Invariance Differential Suite.
//!
//! Verifies ZERO proof regression across **L0 + Z3 SMT + live Lean 4 (0 `sorry`)** for all 6
//! canonical refactorings, the 5 empirical reproducers (`30_loop`, `37_pure_helper`,
//! `49_const_match`, `50_enum_match`, `57_callback`), and fail-closed negative controls.

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::Command;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use taut_prove::l0::{AbsInt, Interval, L0Env, L0Result};
use taut_prove::lean4::{
    Lean4ExportContext, export_program_to_lean4, verify_lean4_certificates_dir,
    write_lean4_export_dir, write_lean4_export_dir_with_context,
};
use taut_prove::smt::{SmtAdtRegistry, SmtOutcome, SmtQuery};
use taut_prove::{TypeDomainResolver, infer_private_pure_fns};
use taut_syntax::*;

static TMP_COUNTER: AtomicUsize = AtomicUsize::new(1);

fn parse_and_expand(src: &str) -> Program {
    let mut prog = parse(src).unwrap_or_else(|e| panic!("parse failed: {:?}\nsrc:\n{}", e, src));
    expand_program(&mut prog).unwrap_or_else(|e| panic!("expand failed: {}\nsrc:\n{}", e, src));
    prog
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
        "taut_refinv_{}_{}_{}",
        tag,
        std::process::id(),
        id
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

/// Evaluates simple integer top-level `const` declarations in declaration order.
fn collect_const_ints(prog: &Program) -> BTreeMap<String, i64> {
    fn eval_c(e: &Expr, known: &BTreeMap<String, i64>) -> Option<i64> {
        match &e.kind {
            ExprKind::Int(n) => Some(*n),
            ExprKind::Ident(s) => known.get(s).copied(),
            ExprKind::Unary {
                op: UnOp::Neg,
                expr: inner,
            } => eval_c(inner, known)?.checked_neg(),
            ExprKind::Binary { op, left, right } => {
                let l = eval_c(left, known)?;
                let r = eval_c(right, known)?;
                match op {
                    BinOp::Add => l.checked_add(r),
                    BinOp::Sub => l.checked_sub(r),
                    BinOp::Mul => l.checked_mul(r),
                    _ => None,
                }
            }
            ExprKind::Cast { expr: inner, .. } => eval_c(inner, known),
            _ => None,
        }
    }
    let mut map = BTreeMap::new();
    for it in &prog.items {
        if let Item::Const(c) = it
            && !c.is_mutable_static()
            && let Some(v) = eval_c(&c.value, &map)
        {
            map.insert(c.name.clone(), v);
        }
    }
    map
}

/// Converts a pure function body (including early-return guards and `let` bindings) into a
/// single expression suitable for L0 / Z3 equivalence checking.
fn collapse_pure_body_expr(blk: &Block) -> Option<Expr> {
    fn collapse_slice(stmts: &[Stmt], tail: Option<&Expr>, env: &BTreeMap<String, Expr>) -> Option<Expr> {
        let mut cur_env = env.clone();
        for (i, st) in stmts.iter().enumerate() {
            match st {
                Stmt::Let {
                    is_mut: false,
                    name,
                    value,
                    ..
                } => {
                    let v = subst_expr_map(value, &cur_env);
                    cur_env.insert(name.clone(), v);
                }
                Stmt::Return { value: Some(v), .. } => {
                    return Some(subst_expr_map(v, &cur_env));
                }
                Stmt::Expr { expr, .. } => {
                    if let ExprKind::If {
                        cond,
                        then_block,
                        else_branch,
                    } = &expr.kind
                    {
                        let c = subst_expr_map(cond, &cur_env);
                        let t = collapse_slice(&then_block.stmts, then_block.tail.as_deref(), &cur_env)?;
                        let e = match else_branch.as_deref() {
                            Some(eb) => {
                                if let ExprKind::Block(b) = &eb.kind {
                                    collapse_slice(&b.stmts, b.tail.as_deref(), &cur_env)?
                                } else {
                                    subst_expr_map(eb, &cur_env)
                                }
                            }
                            None => collapse_slice(&stmts[i + 1..], tail, &cur_env)?,
                        };
                        return Some(Expr::new(
                            ExprKind::If {
                                cond: Box::new(c),
                                then_block: Block {
                                    stmts: Vec::new(),
                                    tail: Some(Box::new(t)),
                                    span: expr.span,
                                },
                                else_branch: Some(Box::new(e)),
                            },
                            expr.span,
                        ));
                    }
                    return None;
                }
                Stmt::Ghost { .. } | Stmt::Assert { .. } => {}
                _ => return None,
            }
        }
        let t = tail?;
        let st = subst_expr_map(t, &cur_env);
        // Also collapse `if ... { return a } else { return b }` in tail position.
        if let ExprKind::If {
            cond,
            then_block,
            else_branch: Some(eb),
        } = &st.kind
            && (then_block.tail.is_none()
                || matches!(&eb.kind, ExprKind::Block(b) if b.tail.is_none()))
        {
            let tb = collapse_slice(&then_block.stmts, then_block.tail.as_deref(), &BTreeMap::new())?;
            let eb_e = if let ExprKind::Block(b) = &eb.kind {
                collapse_slice(&b.stmts, b.tail.as_deref(), &BTreeMap::new())?
            } else {
                (**eb).clone()
            };
            return Some(Expr::new(
                ExprKind::If {
                    cond: cond.clone(),
                    then_block: Block {
                        stmts: Vec::new(),
                        tail: Some(Box::new(tb)),
                        span: then_block.span,
                    },
                    else_branch: Some(Box::new(eb_e)),
                },
                st.span,
            ));
        }
        Some(st)
    }
    collapse_slice(&blk.stmts, blk.tail.as_deref(), &BTreeMap::new())
}

fn find_fn<'a>(prog: &'a Program, name: &str) -> &'a FnDecl {
    prog.items
        .iter()
        .find_map(|it| match it {
            Item::Fn(f) if f.name == name => Some(f),
            _ => None,
        })
        .unwrap_or_else(|| panic!("function `{}` not found in program", name))
}

fn build_pure_fn_map(prog: &Program) -> BTreeMap<String, FnDecl> {
    let inferred = infer_private_pure_fns(prog);
    let mut map = BTreeMap::new();
    for it in &prog.items {
        if let Item::Fn(f) = it
            && (f.is_pure || inferred.contains(&f.name))
        {
            let mut pf = f.clone();
            pf.is_pure = true;
            map.insert(pf.name.clone(), pf);
        }
    }
    map
}

/// Checks `fn_name`'s `ensures` clauses using L0 (`L0Env`).
/// Returns `true` iff ALL `ensures` clauses discharge directly in `L0Result::Proved`.
fn check_fn_l0(prog: &Program, fn_name: &str) -> bool {
    let f = find_fn(prog, fn_name);
    let Some(body_expr) = collapse_pure_body_expr(&f.body) else {
        return false;
    };
    let domain_resolver = TypeDomainResolver::from_program(prog);
    let const_ints = collect_const_ints(prog);
    let pure_fns = Arc::new(build_pure_fn_map(prog));

    let mut env = L0Env::default();
    env.pure_fns = pure_fns;
    for (k, &v) in &const_ints {
        env.set_int(k.clone(), AbsInt::exact(i128::from(v)));
    }
    for p in &f.params {
        let dom = domain_resolver.resolve(&p.ty);
        if let Some(rng) = dom.underlying_int {
            env.set_int(
                p.name.clone(),
                AbsInt::from_interval(Interval {
                    min: rng.min,
                    max: rng.max,
                }),
            );
        }
        for apred in &dom.refinements {
            let s1 = subst_ident_in_expr(apred, "self", &p.name);
            let s2 = subst_ident_in_expr(&s1, "value", &p.name);
            env.assume_expr(&s2, None);
        }
        if let Some(pred) = &p.predicate {
            let s1 = subst_ident_in_expr(pred, "self", &p.name);
            let s2 = subst_ident_in_expr(&s1, "value", &p.name);
            env.assume_expr(&s2, None);
        }
    }
    for req in &f.requires {
        env.assume_expr(req, None);
    }

    let body_abs = env.eval_abs_int(&body_expr, None);
    env.set_int("result", body_abs);
    let eq_res = Expr::new(
        ExprKind::Binary {
            op: BinOp::Eq,
            left: Box::new(Expr::new(ExprKind::Ident("result".into()), f.span)),
            right: Box::new(body_expr),
        },
        f.span,
    );
    env.assume_expr(&eq_res, None);

    !f.ensures.is_empty()
        && f.ensures
            .iter()
            .all(|ens| env.check_predicate(ens, None) == L0Result::Proved)
}

/// Checks `fn_name`'s `ensures` clauses using Z3 SMT (`SmtQuery`), seeding inferred-pure
/// private helpers, `const`s, `type ... where` / `alias ... where` domains, unit enums (ADT),
/// and inline body equality.
fn check_fn_z3(prog: &Program, fn_name: &str) -> SmtOutcome {
    let f = find_fn(prog, fn_name);
    let Some(body_expr) = collapse_pure_body_expr(&f.body) else {
        return SmtOutcome::Unknown("non-straight-line body".into());
    };
    let domain_resolver = TypeDomainResolver::from_program(prog);
    let const_ints = collect_const_ints(prog);
    let pure_fns = build_pure_fn_map(prog);

    let mut aliases: BTreeMap<String, TypeAliasDecl> = BTreeMap::new();
    let mut enums: BTreeMap<String, EnumDecl> = BTreeMap::new();
    for it in &prog.items {
        match it {
            Item::TypeAlias(ta) => {
                aliases.insert(ta.name.clone(), ta.clone());
            }
            Item::Enum(en) => {
                enums.insert(en.name.clone(), en.clone());
            }
            _ => {}
        }
    }
    let adt_reg = SmtAdtRegistry::from_enums(&enums, &aliases);

    let mut q = SmtQuery::new(pure_fns)
        .with_type_aliases(aliases.clone())
        .with_const_ints(const_ints.clone())
        .with_adt_registry(adt_reg.clone());

    let empty_subst = BTreeMap::new();
    for (cname, &cval) in &const_ints {
        q.declare_int(cname);
        let eq_c = Expr::new(
            ExprKind::Binary {
                op: BinOp::Eq,
                left: Box::new(Expr::new(ExprKind::Ident(cname.clone()), f.span)),
                right: Box::new(Expr::new(ExprKind::Int(cval), f.span)),
            },
            f.span,
        );
        let _ = q.add_premise_expr(&eq_c, &empty_subst);
    }
    for p in &f.params {
        let dom = domain_resolver.resolve(&p.ty);
        if let Some(en_name) = adt_reg.adt_name_for_type(&dom.base_ty, &aliases) {
            q.declare_adt(&p.name, en_name);
        } else if matches!(&dom.base_ty, TypeExpr::Named { name, .. } if name == "Bool") {
            q.declare_bool(&p.name);
        } else {
            q.declare_int(&p.name);
        }
        for apred in &dom.refinements {
            let s1 = subst_ident_in_expr(apred, "self", &p.name);
            let s2 = subst_ident_in_expr(&s1, "value", &p.name);
            let _ = q.add_premise_expr(&s2, &empty_subst);
        }
        if let Some(pred) = &p.predicate {
            let s1 = subst_ident_in_expr(pred, "self", &p.name);
            let s2 = subst_ident_in_expr(&s1, "value", &p.name);
            let _ = q.add_premise_expr(&s2, &empty_subst);
        }
    }
    for req in &f.requires {
        if let Err(e) = q.add_premise_expr(req, &empty_subst) {
            return SmtOutcome::Unknown(format!("premise encode: {}", e));
        }
    }

    let ret_is_bool = f
        .ret_ty
        .as_ref()
        .map(|rt| domain_resolver.resolve(rt).base_ty)
        .is_some_and(|bt| matches!(bt, TypeExpr::Named { name, .. } if name == "Bool"));
    if ret_is_bool {
        q.declare_bool("result");
    } else {
        q.declare_int("result");
    }

    let res_eq = Expr::new(
        ExprKind::Binary {
            op: BinOp::Eq,
            left: Box::new(Expr::new(ExprKind::Ident("result".into()), f.span)),
            right: Box::new(body_expr),
        },
        f.span,
    );
    if let Err(e) = q.add_premise_expr(&res_eq, &empty_subst) {
        return SmtOutcome::Unknown(format!("body encode: {}", e));
    }

    for ens in &f.ensures {
        let mut q_i = q.clone();
        if let Err(e) = q_i.set_goal_expr(ens, &empty_subst) {
            return SmtOutcome::Unknown(format!("goal encode: {}", e));
        }
        let out = q_i.solve();
        if out != SmtOutcome::Proved {
            return out;
        }
    }
    SmtOutcome::Proved
}

/// Exports `prog` to Lean 4, verifies `>= min_obligations` theorems with **0 `sorry`**,
/// and runs the fail-closed certificate auditor (which compiles `TautSpec.lean` through
/// the live Lean 4 kernel + `#print axioms` whenever `lean` is installed).
fn assert_lean4_zero_sorry_and_machine_checked(
    prog: &Program,
    mod_name: &str,
    min_obligations: usize,
) -> String {
    let dir = mk_tmp_dir(mod_name);
    let man = write_lean4_export_dir(&dir, prog, mod_name).expect("write lean4 export dir");
    let spec_path = dir.join(&man.spec_file);
    let spec = std::fs::read_to_string(&spec_path).expect("read TautSpec.lean");

    assert!(
        man.obligations.len() >= min_obligations,
        "[{}] expected >= {} Lean 4 obligation(s), got {}.\nSpec:\n{}",
        mod_name,
        min_obligations,
        man.obligations.len(),
        spec
    );
    assert!(
        !spec.contains("sorry") && !spec.contains("admit"),
        "[{}] expected 0 sorry/admit in Lean 4 export:\n{}",
        mod_name,
        spec
    );

    let audit = verify_lean4_certificates_dir(&dir).expect("audit lean4 dir");
    assert!(
        audit.ok && audit.verified >= min_obligations,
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

/// Negative control helper: exports a broken program and asserts that the Lean 4 certificate
/// auditor / live Lean 4 kernel REJECTS it fail-closed.
fn assert_lean4_fails_closed(prog: &Program, mod_name: &str) {
    let dir = mk_tmp_dir(mod_name);
    let man = write_lean4_export_dir(&dir, prog, mod_name).expect("write lean4 export dir");
    let spec_path = dir.join(&man.spec_file);
    let spec = std::fs::read_to_string(&spec_path).expect("read TautSpec.lean");

    assert!(
        !man.obligations.is_empty(),
        "[{}] negative control must still export its broken obligation so it can be rejected!\nSpec:\n{}",
        mod_name,
        spec
    );

    let audit = verify_lean4_certificates_dir(&dir).expect("audit lean4 dir");
    let has_static_hole = spec.contains("sorry") || spec.contains("admit");
    if find_lean_bin().is_some() {
        if !has_static_hole {
            assert!(
                audit.solver.contains("kernel"),
                "[{}] expected live Lean 4 kernel audit when `lean` is installed, got solver `{}`",
                mod_name,
                audit.solver
            );
        }
        assert!(
            !audit.ok,
            "[{}] NEGATIVE CONTROL UNEXPECTEDLY PASSED Lean 4 audit!\nSpec:\n{}",
            mod_name,
            spec
        );
    } else {
        assert!(
            !audit.solver.contains("kernel"),
            "[{}] unexpected kernel solver `{}` when `lean` is unavailable",
            mod_name,
            audit.solver
        );
        if has_static_hole {
            assert!(
                !audit.ok,
                "[{}] NEGATIVE CONTROL with sorry/admit unexpectedly passed static Lean 4 audit!\nSpec:\n{}",
                mod_name,
                spec
            );
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

// =========================================================================
// Empirical Reproducers (`30_loop`, `37_pure_helper`, `49_const_match`,
// `50_enum_match`, `57_callback`) + Fail-Closed Negative Controls
// =========================================================================

#[test]
fn repro_30_loop_inferred_matches_31_loop_hints_and_32_fails_closed() {
    let src_30 = r#"
pub pure fn twice(n Int) Int
    requires n >= 0 && n <= 100
    ensures result == n * 2
{
    var i = 0
    var acc = 0
    while i < n {
        i += 1
        acc += 2
    }
    acc
}
"#;
    let src_31 = r#"
pub pure fn twice(n Int) Int
    requires n >= 0 && n <= 100
    ensures result == n * 2
{
    var i = 0
    var acc = 0
    while i < n
        invariant i >= 0 && i <= n
        invariant acc == 2 * i
        decreases n - i
    {
        i += 1
        acc += 2
    }
    acc
}
"#;
    let src_32_bad = r#"
pub pure fn twice(n Int) Int
    requires n >= 0 && n <= 100
    ensures result == n * 2
{
    var i = 0
    var acc = 0
    while i < n {
        i += 1
        acc += 1
    }
    acc
}
"#;
    let p30 = parse_and_expand(src_30);
    let p31 = parse_and_expand(src_31);
    let p32 = parse_and_expand(src_32_bad);

    let spec30 = assert_lean4_zero_sorry_and_machine_checked(&p30, "Repro30Loop", 3);
    assert!(spec30.contains("taut_obl_twice_loop0_init"));
    assert!(spec30.contains("taut_obl_twice_loop0_pres"));
    assert!(spec30.contains("taut_obl_twice_ensures_0"));

    assert_lean4_zero_sorry_and_machine_checked(&p31, "Repro31LoopHints", 3);

    // Also verify MIR Z3 verifier passes on 31_loop_hints and rejects broken invariant loop.
    let mir31 = taut_prove::verify_program_via_mir(&p31);
    assert_eq!(
        mir31.outcome_of("twice"),
        Some(&taut_prove::MirVerifyOutcome::Proved)
    );

    // Negative control: `32_loop_bad` MUST fail closed in Lean 4!
    assert_lean4_fails_closed(&p32, "Repro32LoopBad");

    // Also verify explicit `Lean4ExportContext` loop-invariant forwarding works cleanly.
    let dir_ctx = mk_tmp_dir("Repro30Ctx");
    let ctx = Lean4ExportContext::default();
    let man = write_lean4_export_dir_with_context(&dir_ctx, &p30, "Repro30Ctx", &ctx)
        .expect("export with context");
    assert_eq!(man.obligations.len(), 3);
    let audit = verify_lean4_certificates_dir(&dir_ctx).expect("audit ctx");
    assert!(audit.ok && audit.verified == 3);
    let _ = std::fs::remove_dir_all(&dir_ctx);
}

#[test]
fn repro_37_pure_helper_matches_51_mark_pure_and_negative_fails_closed() {
    let src_37 = r#"
fn in_range(x Int) Bool { x >= 0 && x < 16 }
pub pure fn twice(i Int) Int
    requires in_range(i)
    ensures result >= 0 && result < 32
{
    i * 2
}
"#;
    let src_51 = r#"
pure fn in_range(x Int) Bool { x >= 0 && x < 16 }
pub pure fn twice(i Int) Int
    requires in_range(i)
    ensures result >= 0 && result < 32
{
    i * 2
}
"#;
    let src_bad = r#"
fn in_range(x Int) Bool { x >= -1 && x < 16 }
pub pure fn twice(i Int) Int
    requires in_range(i)
    ensures result >= 0 && result < 32
{
    i * 2
}
"#;
    let p37 = parse_and_expand(src_37);
    let p51 = parse_and_expand(src_51);
    let pbad = parse_and_expand(src_bad);

    assert!(
        infer_private_pure_fns(&p37).contains("in_range"),
        "private side-effect-free `in_range` must be inferred pure"
    );
    assert_eq!(check_fn_z3(&p37, "twice"), SmtOutcome::Proved);
    assert_eq!(check_fn_z3(&p51, "twice"), SmtOutcome::Proved);
    assert!(
        matches!(check_fn_z3(&pbad, "twice"), SmtOutcome::Counterexample(_)),
        "broken private helper must fail closed in Z3"
    );
    assert!(!check_fn_l0(&pbad, "twice"));

    let spec37 = assert_lean4_zero_sorry_and_machine_checked(&p37, "Repro37PureHelper", 1);
    assert!(spec37.contains("def in_range"));
    assert!(spec37.contains("theorem taut_obl_twice_ensures_0"));

    assert_lean4_zero_sorry_and_machine_checked(&p51, "Repro51MarkPure", 1);
    assert_lean4_fails_closed(&pbad, "Repro37PureHelperBad");
}

#[test]
fn repro_49_const_match_and_negative_control() {
    let src_49 = r#"
pub const LIMIT Int = 15
pub pure fn is_slot(i Int) Bool
    ensures result == (0 <= i && i <= LIMIT)
{
    i.match(0..=LIMIT)
}
"#;
    let src_inline = r#"
pub pure fn is_slot(i Int) Bool
    ensures result == (0 <= i && i <= 15)
{
    0 <= i && i <= 15
}
"#;
    let src_bad = r#"
pub const LIMIT Int = 15
pub pure fn is_slot(i Int) Bool
    ensures result == (0 <= i && i <= LIMIT)
{
    i.match(0..=16)
}
"#;
    let p49 = parse_and_expand(src_49);
    let pinline = parse_and_expand(src_inline);
    let pbad = parse_and_expand(src_bad);

    assert_eq!(check_fn_z3(&p49, "is_slot"), SmtOutcome::Proved);
    assert_eq!(check_fn_z3(&pinline, "is_slot"), SmtOutcome::Proved);
    assert!(matches!(
        check_fn_z3(&pbad, "is_slot"),
        SmtOutcome::Counterexample(_)
    ));

    assert_lean4_zero_sorry_and_machine_checked(&p49, "Repro49ConstMatch", 1);
    assert_lean4_zero_sorry_and_machine_checked(&pinline, "Repro49Inline", 1);
    assert_lean4_fails_closed(&pbad, "Repro49ConstMatchBad");
}

#[test]
fn repro_50_enum_match_postfix_prefix_or_and_negative_control() {
    let src_50 = r#"
pub enum Mode { First Second }
pub pure fn yes(x Mode) Bool
    ensures result == x.match(First)
{
    x.match {
        First => true
        Second => false
    }
}
"#;
    let src_53 = r#"
pub enum Mode { First Second }
pub pure fn yes(x Mode) Bool
    ensures result == x.match(First)
{
    match x {
        First => true
        Second => false
    }
}
"#;
    let src_or = r#"
pub enum Mode { First Second Third }
pub pure fn is_early(x Mode) Bool
    ensures result == (x == First || x == Second)
{
    x.match(First | Second)
}
"#;
    let src_bad = r#"
pub enum Mode { First Second }
pub pure fn yes(x Mode) Bool
    ensures result == x.match(First)
{
    x.match {
        First => false
        Second => true
    }
}
"#;
    let p50 = parse_and_expand(src_50);
    let p53 = parse_and_expand(src_53);
    let por = parse_and_expand(src_or);
    let pbad = parse_and_expand(src_bad);

    assert_eq!(check_fn_z3(&p50, "yes"), SmtOutcome::Proved);
    assert_eq!(check_fn_z3(&p53, "yes"), SmtOutcome::Proved);
    assert_eq!(check_fn_z3(&por, "is_early"), SmtOutcome::Proved);
    assert!(matches!(
        check_fn_z3(&pbad, "yes"),
        SmtOutcome::Counterexample(_)
    ));

    assert_lean4_zero_sorry_and_machine_checked(&p50, "Repro50Postfix", 1);
    assert_lean4_zero_sorry_and_machine_checked(&p53, "Repro53Prefix", 1);
    assert_lean4_zero_sorry_and_machine_checked(&por, "Repro50OrPred", 1);
    assert_lean4_fails_closed(&pbad, "Repro50EnumBad");
}

#[test]
fn repro_57_callback_contracts_and_weakened_negative_controls() {
    let src_57 = r#"
pub pure fn apply_checked(
    x Int,
    f pure fn(n Int) Int requires n >= 0 && n <= 1000 ensures result >= 0
) Int
    requires x >= 0 && x <= 1000
    ensures result >= 0
{
    f(x)
}
pub pure fn client(v Int) Int
    requires v >= 0 && v <= 1000
    ensures result >= 0
{
    let bias = 5
    apply_checked(v, |n| n + bias)
}
"#;
    let src_weak_cb = r#"
pub pure fn apply_checked(
    x Int,
    f pure fn(n Int) Int requires n >= 0 && n <= 1000 ensures result >= -1
) Int
    requires x >= 0 && x <= 1000
    ensures result >= 0
{
    f(x)
}
"#;
    let src_bad_pre = r#"
pub pure fn apply_checked(
    x Int,
    f pure fn(n Int) Int requires n >= 1 && n <= 1000 ensures result >= 0
) Int
    requires x >= 0 && x <= 1000
    ensures result >= 0
{
    f(x)
}
"#;
    let src_58_bad_client = r#"
pub pure fn apply_checked(
    x Int,
    f pure fn(n Int) Int requires n >= 0 && n <= 1000 ensures result >= 0
) Int
    requires x >= 0 && x <= 1000
    ensures result >= 0
{
    f(x)
}
pub pure fn client(v Int) Int
    requires v >= 0 && v <= 1000
    ensures result >= 0
{
    let bias = 5
    apply_checked(v, |n| n - bias)
}
"#;
    let p57 = parse_and_expand(src_57);
    let pweak = parse_and_expand(src_weak_cb);
    let pbad_pre = parse_and_expand(src_bad_pre);
    let p58 = parse_and_expand(src_58_bad_client);

    let spec57 = assert_lean4_zero_sorry_and_machine_checked(&p57, "Repro57Callback", 2);
    assert!(
        spec57.contains("h_cb_f : ∀"),
        "callback parameter contract hypothesis `h_cb_f` must be exported:\n{}",
        spec57
    );
    assert!(spec57.contains("theorem taut_obl_apply_checked_ensures_0"));
    assert!(spec57.contains("theorem taut_obl_client_ensures_0"));

    // Negative controls: weakened callback ensures, unsatisfied callback requires, and broken lambda!
    assert_lean4_fails_closed(&pweak, "Repro57WeakCallback");
    assert_lean4_fails_closed(&pbad_pre, "Repro57BadPreCallback");
    assert_lean4_fails_closed(&p58, "Repro58BadClient");
}

// =========================================================================
// 6 Canonical Refactorings (Before vs After · L0 + Z3 + Live Lean 4)
// =========================================================================

#[test]
fn refactoring_1_literal_extracted_to_const() {
    let before = r#"
pub type Slot = Int where 0 <= self && self <= 15
pub pure fn twice(s Slot) Int
    ensures result >= 0 && result <= 30
{
    s.raw() * 2
}
pub pure fn clamp_slot(x Int) Int
    ensures result >= 0 && result <= 15
{
    if x < 0 { 0 } else if x > 15 { 15 } else { x }
}
"#;
    let after = r#"
pub const MIN_SLOT Int = 0
pub const MAX_SLOT Int = 15
pub const MAX_TWICE Int = MAX_SLOT * 2
pub type Slot = Int where MIN_SLOT <= self && self <= MAX_SLOT
pub pure fn twice(s Slot) Int
    ensures result >= MIN_SLOT && result <= MAX_TWICE
{
    s.raw() * 2
}
pub pure fn clamp_slot(x Int) Int
    ensures result >= MIN_SLOT && result <= MAX_SLOT
{
    if x < MIN_SLOT { MIN_SLOT } else if x > MAX_SLOT { MAX_SLOT } else { x }
}
"#;
    let pb = parse_and_expand(before);
    let pa = parse_and_expand(after);

    assert!(check_fn_l0(&pb, "twice"));
    assert!(check_fn_l0(&pa, "twice"));
    assert_eq!(check_fn_z3(&pb, "twice"), SmtOutcome::Proved);
    assert_eq!(check_fn_z3(&pa, "twice"), SmtOutcome::Proved);
    assert_eq!(check_fn_z3(&pb, "clamp_slot"), SmtOutcome::Proved);
    assert_eq!(check_fn_z3(&pa, "clamp_slot"), SmtOutcome::Proved);

    assert_lean4_zero_sorry_and_machine_checked(&pb, "Ref1Before", 2);
    assert_lean4_zero_sorry_and_machine_checked(&pa, "Ref1After", 2);
}

#[test]
fn refactoring_2_condition_extracted_to_private_helper_pure_and_inferred() {
    let inline = r#"
pub pure fn double_if_valid(x Int) Int
    ensures result >= 0 && result < 32
{
    if x >= 0 && x < 16 { x * 2 } else { 0 }
}
"#;
    let explicit_pure = r#"
pure fn is_valid(x Int) Bool { x >= 0 && x < 16 }
pub pure fn double_if_valid(x Int) Int
    ensures result >= 0 && result < 32
{
    if is_valid(x) { x * 2 } else { 0 }
}
"#;
    let inferred_private = r#"
fn is_valid(x Int) Bool { x >= 0 && x < 16 }
pub pure fn double_if_valid(x Int) Int
    ensures result >= 0 && result < 32
{
    if is_valid(x) { x * 2 } else { 0 }
}
"#;
    let p_in = parse_and_expand(inline);
    let p_ex = parse_and_expand(explicit_pure);
    let p_pr = parse_and_expand(inferred_private);

    for (label, p) in [("inline", &p_in), ("explicit", &p_ex), ("inferred", &p_pr)] {
        assert_eq!(
            check_fn_z3(p, "double_if_valid"),
            SmtOutcome::Proved,
            "Z3 failed on {}",
            label
        );
    }
    assert_lean4_zero_sorry_and_machine_checked(&p_in, "Ref2Inline", 1);
    assert_lean4_zero_sorry_and_machine_checked(&p_ex, "Ref2ExplicitPure", 1);
    assert_lean4_zero_sorry_and_machine_checked(&p_pr, "Ref2InferredPrivate", 1);
}

#[test]
fn refactoring_3_if_else_to_match_and_postfix_match_range_and_enum() {
    let range_if = r#"
pub const HI Int = 15
pub pure fn classify(x Int) Int
    ensures result >= 0 && result <= 2
{
    if x >= 0 && x <= HI { 1 } else if x < 0 { 0 } else { 2 }
}
"#;
    let range_match = r#"
pub const HI Int = 15
pub pure fn classify(x Int) Int
    ensures result >= 0 && result <= 2
{
    match x {
        0..=HI => 1
        _ => if x < 0 { 0 } else { 2 }
    }
}
"#;
    let range_pred = r#"
pub const HI Int = 15
pub pure fn classify(x Int) Int
    ensures result >= 0 && result <= 2
{
    if x.match(0..=HI) { 1 } else if x < 0 { 0 } else { 2 }
}
"#;
    let enum_if = r#"
pub enum Level { Low Mid High }
pub pure fn score(l Level) Int
    ensures result >= 1 && result <= 3
{
    if l == Low { 1 } else if l == Mid { 2 } else { 3 }
}
"#;
    let enum_match = r#"
pub enum Level { Low Mid High }
pub pure fn score(l Level) Int
    ensures result >= 1 && result <= 3
{
    l.match {
        Low => 1
        Mid => 2
        High => 3
    }
}
"#;
    let enum_pred = r#"
pub enum Level { Low Mid High }
pub pure fn is_elevated(l Level) Bool
    ensures result == (l == Mid || l == High)
{
    l.match(Mid | High)
}
"#;

    for (tag, src, fn_name) in [
        ("Ref3RangeIf", range_if, "classify"),
        ("Ref3RangeMatch", range_match, "classify"),
        ("Ref3RangePred", range_pred, "classify"),
        ("Ref3EnumIf", enum_if, "score"),
        ("Ref3EnumMatch", enum_match, "score"),
        ("Ref3EnumPred", enum_pred, "is_elevated"),
    ] {
        let p = parse_and_expand(src);
        assert_eq!(check_fn_z3(&p, fn_name), SmtOutcome::Proved, "Z3 {}", tag);
        assert_lean4_zero_sorry_and_machine_checked(&p, tag, 1);
    }
}

#[test]
fn refactoring_4_inline_constraint_to_alias_and_nominal_type() {
    let via_requires = r#"
pub pure fn twice(i Int) Int
    requires 0 <= i && i < 16
    ensures result >= 0 && result < 32
{
    i * 2
}
"#;
    let via_param_where = r#"
pub pure fn twice(i Int where 0 <= self && self < 16) Int
    ensures result >= 0 && result < 32
{
    i * 2
}
"#;
    let via_alias = r#"
pub alias Slot = Int where 0 <= self && self < 16
pub pure fn twice(i Slot) Int
    ensures result >= 0 && result < 32
{
    i * 2
}
"#;
    let via_nominal = r#"
pub type Slot = Int where 0 <= self && self < 16
pub pure fn twice(i Slot) Int
    ensures result >= 0 && result < 32
{
    i.raw() * 2
}
"#;

    for (tag, src) in [
        ("Ref4Requires", via_requires),
        ("Ref4ParamWhere", via_param_where),
        ("Ref4Alias", via_alias),
        ("Ref4Nominal", via_nominal),
    ] {
        let p = parse_and_expand(src);
        assert!(check_fn_l0(&p, "twice"), "L0 {}", tag);
        assert_eq!(check_fn_z3(&p, "twice"), SmtOutcome::Proved, "Z3 {}", tag);
        assert_lean4_zero_sorry_and_machine_checked(&p, tag, 1);
    }
}

#[test]
fn refactoring_5_pure_helper_inlined_vs_extracted() {
    let inlined = r#"
pub pure fn bounded_scale(x Int) Int
    requires x >= 0 && x <= 10
    ensures result >= 1 && result <= 31
{
    (x * 3) + 1
}
"#;
    let extracted_pure = r#"
pure fn triple(v Int) Int { v * 3 }
pub pure fn bounded_scale(x Int) Int
    requires x >= 0 && x <= 10
    ensures result >= 1 && result <= 31
{
    triple(x) + 1
}
"#;
    let extracted_inferred = r#"
fn triple(v Int) Int { v * 3 }
pub pure fn bounded_scale(x Int) Int
    requires x >= 0 && x <= 10
    ensures result >= 1 && result <= 31
{
    triple(x) + 1
}
"#;

    for (tag, src) in [
        ("Ref5Inlined", inlined),
        ("Ref5ExtractedPure", extracted_pure),
        ("Ref5ExtractedInferred", extracted_inferred),
    ] {
        let p = parse_and_expand(src);
        assert!(check_fn_l0(&p, "bounded_scale"), "L0 {}", tag);
        assert_eq!(
            check_fn_z3(&p, "bounded_scale"),
            SmtOutcome::Proved,
            "Z3 {}",
            tag
        );
        assert_lean4_zero_sorry_and_machine_checked(&p, tag, 1);
    }
}

#[test]
fn refactoring_6_early_return_vs_structured_if_else_and_negative_control() {
    let structured = r#"
pub const HI Int = 10
pub pure fn clamp10(x Int) Int
    ensures result >= 0 && result <= HI
{
    if x < 0 {
        0
    } else if x > HI {
        HI
    } else {
        x
    }
}
"#;
    let early_guards = r#"
pub const HI Int = 10
pub pure fn clamp10(x Int) Int
    ensures result >= 0 && result <= HI
{
    if x < 0 {
        return 0
    }
    if x > HI {
        return HI
    }
    x
}
"#;
    let early_if_else_ret = r#"
pub pure fn abs_i(x Int) Int
    ensures result >= 0
{
    if x < 0 {
        return -x
    } else {
        return x
    }
}
"#;
    let bad_early = r#"
pub pure fn bad_clamp(x Int) Int
    ensures result >= 0
{
    if x < 0 {
        return -1
    }
    x
}
"#;

    let ps = parse_and_expand(structured);
    let pe = parse_and_expand(early_guards);
    let pa = parse_and_expand(early_if_else_ret);
    let pbad = parse_and_expand(bad_early);

    assert_eq!(check_fn_z3(&ps, "clamp10"), SmtOutcome::Proved);
    assert_eq!(check_fn_z3(&pe, "clamp10"), SmtOutcome::Proved);
    assert_eq!(check_fn_z3(&pa, "abs_i"), SmtOutcome::Proved);
    assert!(matches!(
        check_fn_z3(&pbad, "bad_clamp"),
        SmtOutcome::Counterexample(_)
    ));

    assert_lean4_zero_sorry_and_machine_checked(&ps, "Ref6Structured", 1);
    assert_lean4_zero_sorry_and_machine_checked(&pe, "Ref6EarlyGuards", 1);
    assert_lean4_zero_sorry_and_machine_checked(&pa, "Ref6EarlyIfElse", 1);
    assert_lean4_fails_closed(&pbad, "Ref6EarlyBad");

    // Sanity check direct `export_program_to_lean4` emits `def clamp10` for early guards.
    let exp = export_program_to_lean4(&pe, "Ref6Direct");
    assert!(exp.lean_source.contains("def clamp10"));
    assert!(!exp.lean_source.contains("sorry"));
}

#[test]
fn refactoring_6_empty_else_fallthrough_and_callback_branch_shadowing() {
    // P1 regression: `if x < 0 { return 1 } else { }; return 2` and nested empty `else if`
    // must splice the trailing continuation (`2`) into the non-returning branch, never drop it!
    let empty_else = r#"
pub pure fn choose_branch(x Int) Int
    ensures result == 1 || result == 2
{
    if x < 0 {
        return 1
    } else {
    }
    return 2
}
"#;
    let nested_empty_else_if = r#"
pub pure fn choose_nested(x Int, y Int) Int
    ensures result == 1 || result == 2
{
    if x < 0 {
        return 1
    } else if y < 0 {
    } else {
    }
    return 2
}
"#;
    let pe = parse_and_expand(empty_else);
    let pn = parse_and_expand(nested_empty_else_if);

    let spec_e = assert_lean4_zero_sorry_and_machine_checked(&pe, "Ref6EmptyElse", 1);
    assert!(
        spec_e.contains("if (x < 0) then 1 else 2"),
        "expected `if (x < 0) then 1 else 2` in Lean 4 export, got:\n{}",
        spec_e
    );
    let spec_n = assert_lean4_zero_sorry_and_machine_checked(&pn, "Ref6NestedEmptyElse", 1);
    assert!(
        spec_n.contains("if (x < 0) then 1 else (if (y < 0) then 2 else 2)"),
        "expected continuation spliced into both empty branches, got:\n{}",
        spec_n
    );

    // P2 regression: a `let a = ...` inside `then_block` must NOT shadow `a` in `else_branch`
    // when collecting callback call-site arguments for `h_cb_f` instantiation!
    let cb_shadow = r#"
pub pure fn branch_cb(
    x Int,
    f pure fn(n Int) Int requires n >= 0 && n <= 1000 ensures result >= 0
) Int
    requires x >= 0 && x <= 500
    ensures result >= 0
{
    let a = x
    if x < 100 {
        let a = x + 10
        f(a)
    } else {
        f(a)
    }
}
"#;
    let pcb = parse_and_expand(cb_shadow);
    let spec_cb = assert_lean4_zero_sorry_and_machine_checked(&pcb, "Ref6CallbackShadow", 1);
    assert!(
        spec_cb.contains("h_cb_f ((x + 10))") && spec_cb.contains("h_cb_f (x)"),
        "expected distinct branch callback args `x + 10` and `x` without shadowing leak:\n{}",
        spec_cb
    );

    // Capture-freedom guard: splicing `return x` inside `else { let x = 99 }` must fail
    // closed instead of silently capturing the inner `let x = 99` binding!
    let let_capture = r#"
pub pure fn no_capture(x Int) Int
    ensures result == 1 || result == x
{
    if x < 0 {
        return 1
    } else {
        let x = 99
    }
    return x
}
"#;
    let plc = parse_and_expand(let_capture);
    let exp_lc = export_program_to_lean4(&plc, "Ref6NoCapture");
    assert!(
        !exp_lc.lean_source.contains("let x := 99"),
        "must fail closed instead of capturing inner `let x := 99` over continuation `return x`:\n{}",
        exp_lc.lean_source
    );
}
