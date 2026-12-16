//! Bridge translating Taut `proof fn` contracts and `proof { ... }` blocks into `KernelEnv` goals.

use crate::dep_kernel::{CtorDecl, DefDecl, EnvEntry, InductiveDecl, KernelEnv, Level, Term};
use crate::tactic::{ProofScriptResult, pretty_term, run_proof_script};
use std::collections::BTreeMap;
use taut_syntax::*;

// =================================================================================================
// 4. Bridge: Translate Taut `proof fn` Contracts + `proof { ... }` Blocks into KernelEnv Goals
// =================================================================================================

/// Builds a `KernelEnv` preloaded with the standard dependent prelude (`Nat`, `Eq`, `False`, `True`,
/// `And`, `Or`, `nat_add`, `nat_mul`, `Exists`) for checking `proof fn` theorems and LSP Goal Panels.
pub fn build_default_proof_kernel_env() -> KernelEnv {
    let mut env = KernelEnv::new();
    let _ = env.add_std_prelude();
    let nat = Term::c("Nat");
    // `nat_add : Nat -> Nat -> Nat`
    let nat_add_val = Term::lam(
        "m",
        nat.clone(),
        Term::lam(
            "n",
            nat.clone(),
            Term::apps(
                Term::c_levels("Nat.rec", vec![Level::one()]),
                [
                    Term::lam("_", nat.clone(), nat.clone()),
                    Term::bvar(0),
                    Term::lam(
                        "_",
                        nat.clone(),
                        Term::lam("ih", nat.clone(), Term::app(Term::c("Nat.succ"), Term::bvar(0))),
                    ),
                    Term::bvar(1),
                ],
            ),
        ),
    );
    let _ = env.add_def(DefDecl {
        name: "nat_add".into(),
        level_params: vec![],
        ty: Term::arrow(nat.clone(), Term::arrow(nat.clone(), nat.clone())),
        val: nat_add_val,
        is_theorem: false,
    });
    // `nat_mul : Nat -> Nat -> Nat`
    let nat_mul_val = Term::lam(
        "m",
        nat.clone(),
        Term::lam(
            "n",
            nat.clone(),
            Term::apps(
                Term::c_levels("Nat.rec", vec![Level::one()]),
                [
                    Term::lam("_", nat.clone(), nat.clone()),
                    Term::c("Nat.zero"),
                    Term::lam(
                        "_",
                        nat.clone(),
                        Term::lam(
                            "ih",
                            nat.clone(),
                            Term::apps(Term::c("nat_add"), [Term::bvar(0), Term::bvar(2)]),
                        ),
                    ),
                    Term::bvar(1),
                ],
            ),
        ),
    );
    let _ = env.add_def(DefDecl {
        name: "nat_mul".into(),
        level_params: vec![],
        ty: Term::arrow(nat.clone(), Term::arrow(nat.clone(), nat.clone())),
        val: nat_mul_val,
        is_theorem: false,
    });
    // `Exists : Π (A : Type 0) (P : A -> Prop), Prop` with `Exists.intro`
    let _ = env.add_inductive(crate::dep_kernel::InductiveDecl {
        name: "Exists".into(),
        level_params: vec![],
        num_params: 2,
        ty: Term::pi(
            "A",
            Term::type0(),
            Term::pi("P", Term::arrow(Term::bvar(0), Term::prop()), Term::prop()),
        ),
        ctors: vec![crate::dep_kernel::CtorDecl {
            name: "Exists.intro".into(),
            ty: Term::pi(
                "A",
                Term::type0(),
                Term::pi(
                    "P",
                    Term::arrow(Term::bvar(0), Term::prop()),
                    Term::pi(
                        "w",
                        Term::bvar(1),
                        Term::arrow(
                            Term::app(Term::bvar(1), Term::bvar(0)),
                            Term::apps(Term::c("Exists"), [Term::bvar(2), Term::bvar(1)]),
                        ),
                    ),
                ),
            ),
        }],
    });
    // `nat_le : Nat -> Nat -> Prop := λ a b, Exists Nat (λ k, Eq Nat (nat_add a k) b)`
    let nat_le_val = Term::lam(
        "a",
        nat.clone(),
        Term::lam(
            "b",
            nat.clone(),
            Term::apps(
                Term::c("Exists"),
                [
                    nat.clone(),
                    Term::lam(
                        "k",
                        nat.clone(),
                        Term::apps(
                            Term::c_levels("Eq", vec![Level::zero()]),
                            [
                                nat.clone(),
                                Term::apps(Term::c("nat_add"), [Term::bvar(2), Term::bvar(0)]),
                                Term::bvar(1),
                            ],
                        ),
                    ),
                ],
            ),
        ),
    );
    let _ = env.add_def(DefDecl {
        name: "nat_le".into(),
        level_params: vec![],
        ty: Term::arrow(nat.clone(), Term::arrow(nat.clone(), Term::prop())),
        val: nat_le_val,
        is_theorem: false,
    });
    env
}

fn parse_universe_level_arg(raw: &str, level_params: &mut Vec<String>) -> Level {
    if let Ok(k) = raw.parse::<u32>() {
        Level::from_nat(k)
    } else {
        if !level_params.iter().any(|p| p == raw) {
            level_params.push(raw.to_string());
        }
        Level::param(raw)
    }
}

/// Translates a Taut `TypeExpr` into a dependent-kernel `Term` (supporting `Prop`, `Type`,
/// `Type0`, `Type1`, `Type2`, universe-polymorphic `Type[u]`, and user `@proof.inductive` families).
/// Strictly Fail-Closed: returns `Err` on any type outside the Layer-3 dependent kernel universe.
fn taut_ty_to_kernel_term_env(
    ty: &TypeExpr,
    bvars: &[String],
    env: Option<&KernelEnv>,
    level_params: &mut Vec<String>,
    self_ind: Option<(&str, &[String])>,
) -> Result<Term, String> {
    match ty {
        TypeExpr::Named { name, args, .. } => {
            if let Some(pos) = bvars.iter().rposition(|b| b == name) {
                return Ok(Term::bvar((bvars.len() - 1 - pos) as u32));
            }
            match name.as_str() {
                "Nat" | "Int" | "UInt64" | "Int64" => Ok(Term::c("Nat")),
                "Prop" => Ok(Term::prop()),
                "Type" | "Type0" => {
                    if args.is_empty() {
                        Ok(Term::type0())
                    } else if args.len() == 1 {
                        if let TypeExpr::Named { name: uarg, args: ua, .. } = &args[0]
                            && ua.is_empty()
                        {
                            let lvl = parse_universe_level_arg(uarg, level_params);
                            return Ok(Term::type_u(lvl));
                        }
                        Err(format!(
                            "invalid universe argument in `{}` (expected `Type[u]` or `Type[0]`)",
                            ty.display_name()
                        ))
                    } else {
                        Err(format!(
                            "universe `Type` accepts at most 1 level parameter, got {}",
                            args.len()
                        ))
                    }
                }
                "Type1" => Ok(Term::Sort(Level::from_nat(2))),
                "Type2" => Ok(Term::Sort(Level::from_nat(3))),
                "True" => Ok(Term::c("True")),
                "False" => Ok(Term::c("False")),
                "And" if args.len() == 2 => Ok(Term::apps(
                    Term::c("And"),
                    [
                        taut_ty_to_kernel_term_env(&args[0], bvars, env, level_params, self_ind)?,
                        taut_ty_to_kernel_term_env(&args[1], bvars, env, level_params, self_ind)?,
                    ],
                )),
                "Or" if args.len() == 2 => Ok(Term::apps(
                    Term::c("Or"),
                    [
                        taut_ty_to_kernel_term_env(&args[0], bvars, env, level_params, self_ind)?,
                        taut_ty_to_kernel_term_env(&args[1], bvars, env, level_params, self_ind)?,
                    ],
                )),
                other => {
                    let short = other.rsplit('.').next().unwrap_or(other);
                    let levels: Vec<Level> = if let Some((sname, slp)) = self_ind
                        && sname == short
                    {
                        slp.iter().map(|u| Level::param(u.clone())).collect()
                    } else if let Some(e) = env
                        && let Some(entry) = e.entries.get(short)
                    {
                        let lcount = match entry {
                            EnvEntry::Def { level_params: lp, .. }
                            | EnvEntry::Inductive { level_params: lp, .. }
                            | EnvEntry::Ctor { level_params: lp, .. } => lp.len(),
                            EnvEntry::Recursor(r) => r.level_params.len(),
                        };
                        (0..lcount)
                            .map(|i| {
                                level_params
                                    .get(i)
                                    .map(|u| Level::param(u.clone()))
                                    .unwrap_or_else(Level::zero)
                            })
                            .collect()
                    } else {
                        Vec::new()
                    };
                    let mut head = Term::Const(short.to_string(), levels);
                    for a in args {
                        head = Term::app(
                            head,
                            taut_ty_to_kernel_term_env(a, bvars, env, level_params, self_ind)?,
                        );
                    }
                    Ok(head)
                }
            }
        }
        TypeExpr::Fn { params, ret, .. } => {
            // Non-dependent function arrow `fn(T1, ..., Tk) R`: each param lifts inner bvars via `Term::arrow`.
            let mut acc = match ret.as_deref() {
                Some(r) => taut_ty_to_kernel_term_env(r, bvars, env, level_params, self_ind)?,
                None => Term::prop(),
            };
            for p in params.iter().rev() {
                let pterm = taut_ty_to_kernel_term_env(p, bvars, env, level_params, self_ind)?;
                acc = Term::arrow(pterm, acc);
            }
            Ok(acc)
        }
        other => Err(format!(
            "unsupported type `{}` in Layer-3 De Bruijn proof signature (fail-closed)",
            other.display_name()
        )),
    }
}

fn taut_ty_to_kernel_term(ty: &TypeExpr, bvars: &[String]) -> Result<Term, String> {
    let mut lp = Vec::new();
    taut_ty_to_kernel_term_env(ty, bvars, None, &mut lp, None)
}

/// Lowers a user-defined `@proof.inductive` `Item::Enum` into a `dep_kernel::InductiveDecl`
/// and registers it inside `env` (running strict positivity, universe-level, subsingleton,
/// and automatic `<Name>.rec` recursor + ι-reduction checks with ZERO Z3 dependency).
pub fn register_proof_inductive_enum(
    env: &mut KernelEnv,
    ed: &EnumDecl,
    attr: &Attr,
) -> ProofScriptResult {
    let fail = |msg: String| ProofScriptResult {
        ok: false,
        theorem_name: ed.name.clone(),
        goal_type_pretty: format!("@proof.inductive {}", ed.name),
        proof_term: None,
        initial_goals: Vec::new(),
        remaining_goals: Vec::new(),
        trace: Vec::new(),
        error: Some(msg),
    };

    let mut level_params: Vec<String> = Vec::new();
    let mut target_sort = Term::type0();
    if let Some(arg0) = attr.args.first() {
        let raw = match &arg0.value.kind {
            ExprKind::Str(s) | ExprKind::Ident(s) => Some(s.clone()),
            ExprKind::Int(n) if *n >= 0 => Some(n.to_string()),
            _ => None,
        };
        match raw.as_deref() {
            Some("Prop") => target_sort = Term::prop(),
            Some("Type") | Some("Type0") | Some("0") => target_sort = Term::type0(),
            Some("Type1") | Some("1") => target_sort = Term::Sort(Level::from_nat(2)),
            Some("Type2") | Some("2") => target_sort = Term::Sort(Level::from_nat(3)),
            Some(u) if !u.is_empty() => {
                let lvl = parse_universe_level_arg(u, &mut level_params);
                target_sort = Term::type_u(lvl);
            }
            _ => {
                return fail(format!(
                    "@proof.inductive on `{}` expects optional universe arg (`\"Prop\"`, `\"Type\"`, or universe param `\"u\"`)",
                    ed.name
                ));
            }
        }
    }

    let param_sort = if let Some(u0) = level_params.first() {
        Term::type_u(Level::param(u0.clone()))
    } else {
        Term::type0()
    };

    let mut ind_ty = target_sort;
    for tp in ed.type_params.iter().rev() {
        ind_ty = Term::pi(tp.clone(), param_sort.clone(), ind_ty);
    }

    let ind_levels: Vec<Level> = level_params
        .iter()
        .map(|u| Level::param(u.clone()))
        .collect();
    let mut ctors = Vec::with_capacity(ed.variants.len());
    for v in &ed.variants {
        let mut bvars: Vec<String> = ed.type_params.clone();
        let mut field_tys: Vec<Term> = Vec::with_capacity(v.fields.len());
        let self_lps = level_params.clone();
        for fty in &v.fields {
            let kt = match taut_ty_to_kernel_term_env(
                &fty.ty,
                &bvars,
                Some(env),
                &mut level_params,
                Some((&ed.name, &self_lps)),
            ) {
                Ok(t) => t,
                Err(e) => return fail(e),
            };
            field_tys.push(kt);
            bvars.push("_".into());
        }
        let n_params = ed.type_params.len();
        let n_fields = field_tys.len();
        let mut ret_ty = Term::Const(ed.name.clone(), ind_levels.clone());
        for p_i in 0..n_params {
            let bidx = (n_fields + n_params - 1 - p_i) as u32;
            ret_ty = Term::app(ret_ty, Term::bvar(bidx));
        }
        let mut ctor_ty = ret_ty;
        for (f_i, ft) in field_tys.into_iter().enumerate().rev() {
            ctor_ty = Term::pi(format!("f{}", f_i), ft, ctor_ty);
        }
        for tp in ed.type_params.iter().rev() {
            ctor_ty = Term::pi(tp.clone(), param_sort.clone(), ctor_ty);
        }
        ctors.push(CtorDecl {
            name: format!("{}.{}", ed.name, v.name),
            ty: ctor_ty,
        });
    }

    let decl = InductiveDecl {
        name: ed.name.clone(),
        level_params: level_params.clone(),
        num_params: ed.type_params.len(),
        ty: ind_ty.clone(),
        ctors,
    };
    let pretty_ty = pretty_term(&ind_ty, &BTreeMap::new(), &[]);
    match env.add_inductive(decl) {
        Ok(()) => ProofScriptResult {
            ok: true,
            theorem_name: ed.name.clone(),
            goal_type_pretty: format!("inductive {} : {}", ed.name, pretty_ty),
            proof_term: Some(Term::Const(ed.name.clone(), ind_levels)),
            initial_goals: Vec::new(),
            remaining_goals: Vec::new(),
            trace: Vec::new(),
            error: None,
        },
        Err(ke) => fail(format!(
            "@proof.inductive `{}` rejected by De Bruijn kernel: {}",
            ed.name, ke
        )),
    }
}

/// Translates a Taut logical/arithmetic `Expr` (in `requires`/`ensures`) into a dependent-kernel `Term`.
/// Strictly Fail-Closed: NEVER silently substitutes `True` for unsupported operators or out-of-range literals.
pub fn taut_expr_to_kernel_term(expr: &Expr, bvars: &[String]) -> Result<Term, String> {
    taut_expr_to_kernel_term_typed(expr, bvars, &BTreeMap::new())
}

fn taut_expr_to_kernel_term_typed(
    expr: &Expr,
    bvars: &[String],
    var_eq_types: &BTreeMap<String, (usize, Term, Level)>,
) -> Result<Term, String> {
    match &expr.kind {
        ExprKind::Int(n) => {
            if *n < 0 {
                return Err(format!(
                    "negative integer literal `{}` is not valid in Layer-3 Peano `Nat` proof (fail-closed)",
                    n
                ));
            }
            if *n > 64 {
                return Err(format!(
                    "integer literal `{}` exceeds Layer-3 unary Peano limit (64) (fail-closed)",
                    n
                ));
            }
            let mut t = Term::c("Nat.zero");
            for _ in 0..*n {
                t = Term::app(Term::c("Nat.succ"), t);
            }
            Ok(t)
        }
        ExprKind::Bool(true) => Ok(Term::c("True")),
        ExprKind::Bool(false) => Ok(Term::c("False")),
        ExprKind::Ident(s) => {
            if let Some(pos) = bvars.iter().rposition(|b| b == s) {
                Ok(Term::bvar((bvars.len() - 1 - pos) as u32))
            } else {
                Ok(Term::c(s.as_str()))
            }
        }
        ExprKind::Unary { op: UnOp::Not, expr: inner } => Ok(Term::arrow(
            taut_expr_to_kernel_term_typed(inner, bvars, var_eq_types)?,
            Term::c("False"),
        )),
        ExprKind::Unary { op, .. } => Err(format!(
            "unsupported unary operator `{:?}` in Layer-3 De Bruijn proof proposition (fail-closed)",
            op
        )),
        ExprKind::Binary { op, left, right } => {
            let l = taut_expr_to_kernel_term_typed(left, bvars, var_eq_types)?;
            let r = taut_expr_to_kernel_term_typed(right, bvars, var_eq_types)?;
            let eq_ty_and_lvl = || -> (Term, Level) {
                for side in [left.as_ref(), right.as_ref()] {
                    if let ExprKind::Ident(v) = &side.kind
                        && let Some((decl_depth, ty_t, eq_lvl)) = var_eq_types.get(v)
                    {
                        let shift = bvars.len().saturating_sub(*decl_depth) as u32;
                        return (ty_t.lift(shift, 0), eq_lvl.clone());
                    }
                }
                (Term::c("Nat"), Level::zero())
            };
            match op {
                BinOp::Add => Ok(Term::apps(Term::c("nat_add"), [l, r])),
                BinOp::Mul => Ok(Term::apps(Term::c("nat_mul"), [l, r])),
                BinOp::Eq => {
                    let (eq_ty, eq_lvl) = eq_ty_and_lvl();
                    Ok(Term::apps(Term::c_levels("Eq", vec![eq_lvl]), [eq_ty, l, r]))
                }
                BinOp::Ne => {
                    let (eq_ty, eq_lvl) = eq_ty_and_lvl();
                    Ok(Term::arrow(
                        Term::apps(Term::c_levels("Eq", vec![eq_lvl]), [eq_ty, l, r]),
                        Term::c("False"),
                    ))
                }
                BinOp::Le => Ok(Term::apps(Term::c("nat_le"), [l, r])),
                BinOp::Lt => Ok(Term::apps(
                    Term::c("nat_le"),
                    [Term::app(Term::c("Nat.succ"), l), r],
                )),
                BinOp::Ge => Ok(Term::apps(Term::c("nat_le"), [r, l])),
                BinOp::Gt => Ok(Term::apps(
                    Term::c("nat_le"),
                    [Term::app(Term::c("Nat.succ"), r), l],
                )),
                BinOp::And => Ok(Term::apps(Term::c("And"), [l, r])),
                BinOp::Or => Ok(Term::apps(Term::c("Or"), [l, r])),
                BinOp::Implies => Ok(Term::arrow(l, r)),
                other => Err(format!(
                    "unsupported binary operator `{:?}` in Layer-3 De Bruijn proof proposition (fail-closed)",
                    other
                )),
            }
        }
        ExprKind::Call { callee, args } => {
            let cname = match &callee.kind {
                ExprKind::Ident(s) => s.as_str(),
                ExprKind::Field { target, field } => {
                    if let ExprKind::Ident(t) = &target.kind {
                        if t == "Nat" && field == "succ" && args.len() == 1 {
                            return Ok(Term::app(
                                Term::c("Nat.succ"),
                                taut_expr_to_kernel_term_typed(&args[0].value, bvars, var_eq_types)?,
                            ));
                        }
                        if t == "Nat" && field == "zero" {
                            return Ok(Term::c("Nat.zero"));
                        }
                    }
                    ""
                }
                _ => "",
            };
            if cname == "succ" && args.len() == 1 {
                return Ok(Term::app(
                    Term::c("Nat.succ"),
                    taut_expr_to_kernel_term_typed(&args[0].value, bvars, var_eq_types)?,
                ));
            }
            if cname == "implies" && args.len() == 2 {
                return Ok(Term::arrow(
                    taut_expr_to_kernel_term_typed(&args[0].value, bvars, var_eq_types)?,
                    taut_expr_to_kernel_term_typed(&args[1].value, bvars, var_eq_types)?,
                ));
            }
            if cname == "eq" && args.len() == 2 {
                return Ok(Term::apps(
                    Term::c_levels("Eq", vec![Level::zero()]),
                    [
                        Term::c("Nat"),
                        taut_expr_to_kernel_term_typed(&args[0].value, bvars, var_eq_types)?,
                        taut_expr_to_kernel_term_typed(&args[1].value, bvars, var_eq_types)?,
                    ],
                ));
            }
            let mut acc = taut_expr_to_kernel_term_typed(callee, bvars, var_eq_types)?;
            for a in args {
                acc = Term::app(acc, taut_expr_to_kernel_term_typed(&a.value, bvars, var_eq_types)?);
            }
            Ok(acc)
        }
        ExprKind::Field { target, field } => {
            if let ExprKind::Ident(t) = &target.kind {
                if t == "Nat" && field == "zero" {
                    return Ok(Term::c("Nat.zero"));
                }
                return Ok(Term::c(format!("{}.{}", t, field)));
            }
            Err(format!(
                "unsupported field access `.{}` in Layer-3 De Bruijn proof proposition (fail-closed)",
                field
            ))
        }
        ExprKind::Quantifier {
            is_forall,
            var,
            var_ty,
            body,
            ..
        } => {
            // Bounded range quantifiers (`var_ty.is_none()`, `forall i in lo..hi`) carry explicit
            // integer bounds `lo`/`hi` that cannot be silently dropped into unbounded Peano `Nat`.
            let Some(ty_expr) = var_ty.as_deref() else {
                return Err(format!(
                    "bounded range quantifier `{}` (`lo..hi`) is unsupported in Layer-3 De Bruijn proofs (fail-closed)",
                    var
                ));
            };
            // Signed integer binders (`Int`, `Int64`, ...) range over negative numbers in L0/L1,
            // whereas the Layer-3 Peano kernel models arithmetic over `Nat` (`>= 0`). Reject signed
            // quantified binders so a Peano proof can never claim `forall n Int { n >= 0 }`!
            if let TypeExpr::Named { name, args, .. } = ty_expr
                && args.is_empty()
                && matches!(
                    name.as_str(),
                    "Int" | "Int64" | "Int32" | "Int16" | "Int8" | "ISize"
                )
            {
                return Err(format!(
                    "Layer-3 quantifier binder `{}` has signed integer type `{}`; use `Nat` or unsigned `UInt64` so Peano domain matches L1",
                    var, name
                ));
            }
            let vty = taut_ty_to_kernel_term(ty_expr, bvars)?;
            let mut nb = bvars.to_vec();
            nb.push(var.clone());
            let b = taut_expr_to_kernel_term_typed(body, &nb, var_eq_types)?;
            if *is_forall {
                Ok(Term::pi(var.clone(), vty, b))
            } else {
                Ok(Term::apps(
                    Term::c("Exists"),
                    [vty.clone(), Term::lam(var.clone(), vty, b)],
                ))
            }
        }
        other => Err(format!(
            "unsupported expression `{:?}` in Layer-3 De Bruijn proof proposition (fail-closed)",
            std::mem::discriminant(other)
        )),
    }
}

/// Builds the full dependent-kernel theorem type `Π params, req1 -> ... -> ens` for a `proof fn`,
/// supporting universe-polymorphic `Type[u]` binders and user-defined `@proof.inductive` types,
/// then runs the `proof { ... }` tactic steps inside `env`!
pub fn check_proof_fn_tactic_block(
    env: &mut KernelEnv,
    f: &FnDecl,
    steps: &[ProofTacticStep],
) -> ProofScriptResult {
    let fail = |msg: String| ProofScriptResult {
        ok: false,
        theorem_name: f.name.clone(),
        goal_type_pretty: "<untranslatable proposition>".into(),
        proof_term: None,
        initial_goals: Vec::new(),
        remaining_goals: Vec::new(),
        trace: Vec::new(),
        error: Some(msg),
    };
    let is_pure_proof_fn = f.attrs.iter().any(|a| a.name == "proof.fn")
        || (f.body.tail.is_none()
            && !f.body.stmts.is_empty()
            && f.body
                .stmts
                .iter()
                .all(|s| matches!(s, Stmt::Ghost { proof_steps: Some(_), .. })));
    if !is_pure_proof_fn {
        // Inline `proof { ... }` tactic statement inside an ordinary runtime function:
        // evaluate the tactic block independently without conflating the enclosing runtime
        // function's return type / `ensures` (which remain verified by normal `fn_check`),
        // and never register the runtime function as a Layer-3 kernel theorem.
        return run_proof_script(env, &f.name, &Term::c("True"), steps);
    }

    // 1. Construct theorem goal type: `Π (p1 : T1) ... (pk : Tk), req1 -> ... -> goal`
    let mut bvars: Vec<String> = Vec::new();
    let mut param_tys: Vec<(String, Term)> = Vec::new();
    let mut fn_level_params: Vec<String> = Vec::new();
    let mut var_eq_types: BTreeMap<String, (usize, Term, Level)> = BTreeMap::new();
    let mut sort_of_var: BTreeMap<String, Level> = BTreeMap::new();
    for tp in &f.type_params {
        param_tys.push((tp.clone(), Term::prop()));
        bvars.push(tp.clone());
    }
    for p in &f.params {
        let decl_depth = bvars.len();
        let kty = match taut_ty_to_kernel_term_env(&p.ty, &bvars, Some(env), &mut fn_level_params, None) {
            Ok(t) => t,
            Err(e) => return fail(e),
        };
        if let Term::Sort(l) = &kty {
            // `p : Type u` (Sort (u+1)) => elements of `p` live in `Type u` so `Eq.{u} p a b`!
            if let Level::Succ(inner) = l.normalize() {
                sort_of_var.insert(p.name.clone(), *inner);
            }
        } else {
            let eq_lvl = match &p.ty {
                TypeExpr::Named { name, .. } if sort_of_var.contains_key(name) => {
                    sort_of_var[name].clone()
                }
                _ => {
                    if let Term::Const(_, ls) = kty.split_app().0
                        && let Some(l0) = ls.first()
                    {
                        l0.clone()
                    } else {
                        Level::zero()
                    }
                }
            };
            var_eq_types.insert(p.name.clone(), (decl_depth, kty.clone(), eq_lvl));
        }
        param_tys.push((p.name.clone(), kty));
        bvars.push(p.name.clone());
    }
    let mut goal_body = if !f.ensures.is_empty() {
        let mut iter = f.ensures.iter().rev();
        let mut acc = match taut_expr_to_kernel_term_typed(iter.next().unwrap(), &bvars, &var_eq_types) {
            Ok(t) => t,
            Err(e) => return fail(e),
        };
        for e in iter {
            let et = match taut_expr_to_kernel_term_typed(e, &bvars, &var_eq_types) {
                Ok(t) => t,
                Err(e) => return fail(e),
            };
            acc = Term::apps(Term::c("And"), [et, acc]);
        }
        acc
    } else if let Some(rt) = &f.ret_ty {
        match taut_ty_to_kernel_term_env(rt, &bvars, Some(env), &mut fn_level_params, None) {
            Ok(t) => t,
            Err(e) => return fail(e),
        }
    } else {
        Term::c("True")
    };
    for req in f.requires.iter().rev() {
        let rterm = match taut_expr_to_kernel_term_typed(req, &bvars, &var_eq_types) {
            Ok(t) => t,
            Err(e) => return fail(e),
        };
        goal_body = Term::arrow(rterm, goal_body);
    }
    for (pname, pty) in param_tys.into_iter().rev() {
        goal_body = Term::pi(pname, pty, goal_body);
    }

    let res = run_proof_script(env, &f.name, &goal_body, steps);
    if res.ok {
        if let Some(ref pf) = res.proof_term {
            let _ = env.add_def(DefDecl {
                name: f.name.clone(),
                level_params: fn_level_params,
                ty: goal_body,
                val: pf.clone(),
                is_theorem: true,
            });
        }
    }
    res
}

/// Exhaustively collects EVERY Layer-3 tactic proof block (`proof { ... }` / `by { ... }`)
/// reachable anywhere inside `block` (statements, call arguments, nested blocks, match arms &
/// guards, lambdas, loop conditions/invariants/decreases, record literals/updates, tuples, etc.).
/// Shared as the single source of truth between discovery (`E0750`) and tactic checking (`E0751`).
pub fn collect_tactic_blocks_in_block<'a>(
    block: &'a Block,
    out: &mut Vec<(Span, &'a [ProofTacticStep])>,
) {
    for st in &block.stmts {
        collect_tactic_blocks_in_stmt(st, out);
    }
    if let Some(tail) = &block.tail {
        collect_tactic_blocks_in_expr(tail, out);
    }
}

fn collect_tactic_blocks_in_stmt<'a>(
    st: &'a Stmt,
    out: &mut Vec<(Span, &'a [ProofTacticStep])>,
) {
    match st {
        Stmt::Ghost {
            proof_steps: Some(steps),
            span,
            body,
        } => {
            out.push((*span, steps.as_slice()));
            collect_tactic_blocks_in_block(body, out);
        }
        Stmt::Ghost {
            proof_steps: None,
            body,
            ..
        }
        | Stmt::Phase { body, .. }
        | Stmt::Defer { body, .. } => {
            collect_tactic_blocks_in_block(body, out);
        }
        Stmt::While {
            cond,
            invariants,
            decreases,
            body,
            ..
        } => {
            collect_tactic_blocks_in_expr(cond, out);
            for inv in invariants {
                collect_tactic_blocks_in_expr(inv, out);
            }
            if let Some(dec) = decreases {
                collect_tactic_blocks_in_expr(dec, out);
            }
            collect_tactic_blocks_in_block(body, out);
        }
        Stmt::For {
            iter,
            step,
            invariants,
            decreases,
            body,
            ..
        } => {
            collect_tactic_blocks_in_expr(iter, out);
            if let Some(s) = step {
                collect_tactic_blocks_in_expr(s, out);
            }
            for inv in invariants {
                collect_tactic_blocks_in_expr(inv, out);
            }
            if let Some(dec) = decreases {
                collect_tactic_blocks_in_expr(dec, out);
            }
            collect_tactic_blocks_in_block(body, out);
        }
        Stmt::Assert { cond, proof, .. } => {
            collect_tactic_blocks_in_expr(cond, out);
            if let Some(p) = proof {
                collect_tactic_blocks_in_block(p, out);
            }
        }
        Stmt::Let { value, .. }
        | Stmt::LetTuple { value, .. }
        | Stmt::LetRecord { value, .. }
        | Stmt::Expr { expr: value, .. } => {
            collect_tactic_blocks_in_expr(value, out);
        }
        Stmt::Assign { target, value, .. } => {
            collect_tactic_blocks_in_expr(target, out);
            collect_tactic_blocks_in_expr(value, out);
        }
        Stmt::Return { value, .. } => {
            if let Some(v) = value {
                collect_tactic_blocks_in_expr(v, out);
            }
        }
        Stmt::Break { value, .. } => {
            if let Some(v) = value {
                collect_tactic_blocks_in_expr(v, out);
            }
        }
        Stmt::Continue { .. } => {}
    }
}

fn collect_tactic_blocks_in_expr<'a>(
    expr: &'a Expr,
    out: &mut Vec<(Span, &'a [ProofTacticStep])>,
) {
    match &expr.kind {
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::CStr(_)
        | ExprKind::ByteStr(_)
        | ExprKind::Ident(_)
        | ExprKind::UnitValue { .. } => {}
        ExprKind::Binary { left, right, .. } => {
            collect_tactic_blocks_in_expr(left, out);
            collect_tactic_blocks_in_expr(right, out);
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::GenericInst { expr: inner, .. }
        | ExprKind::Field { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. }
        | ExprKind::Try(inner)
        | ExprKind::ArrayRepeat { value: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. }
        | ExprKind::MatchPred { scrutinee: inner, .. }
        | ExprKind::Await(inner)
        | ExprKind::Old(inner) => {
            collect_tactic_blocks_in_expr(inner, out);
        }
        ExprKind::Index { target, index } => {
            collect_tactic_blocks_in_expr(target, out);
            collect_tactic_blocks_in_expr(index, out);
        }
        ExprKind::Range { start, end } => {
            collect_tactic_blocks_in_expr(start, out);
            collect_tactic_blocks_in_expr(end, out);
        }
        ExprKind::Call { callee, args } => {
            collect_tactic_blocks_in_expr(callee, out);
            for a in args {
                collect_tactic_blocks_in_expr(&a.value, out);
            }
        }
        ExprKind::MacroCall { args, .. } | ExprKind::Tuple(args) | ExprKind::List(args) => {
            for a in args {
                collect_tactic_blocks_in_expr(a, out);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                collect_tactic_blocks_in_expr(v, out);
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            collect_tactic_blocks_in_expr(base, out);
            for (_, v) in fields {
                collect_tactic_blocks_in_expr(v, out);
            }
        }
        ExprKind::Block(b)
        | ExprKind::Unsafe(b)
        | ExprKind::Wrapping(b)
        | ExprKind::Comptime(b)
        | ExprKind::QuoteExpr(b) => {
            collect_tactic_blocks_in_block(b, out);
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        }
        | ExprKind::ComptimeIf {
            cond,
            then_block,
            else_branch,
        } => {
            collect_tactic_blocks_in_expr(cond, out);
            collect_tactic_blocks_in_block(then_block, out);
            if let Some(eb) = else_branch {
                collect_tactic_blocks_in_expr(eb, out);
            }
        }
        ExprKind::ComptimeFor { iter, body, .. } => {
            collect_tactic_blocks_in_expr(iter, out);
            collect_tactic_blocks_in_block(body, out);
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_tactic_blocks_in_expr(scrutinee, out);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    collect_tactic_blocks_in_expr(g, out);
                }
                collect_tactic_blocks_in_expr(&arm.body, out);
            }
        }
        ExprKind::QuoteMatchArms(arms) => {
            for arm in arms {
                if let Some(g) = &arm.guard {
                    collect_tactic_blocks_in_expr(g, out);
                }
                collect_tactic_blocks_in_expr(&arm.body, out);
            }
        }
        ExprKind::QuoteItems(items) => {
            for it in items {
                match it {
                    Item::Fn(f) => collect_tactic_blocks_in_block(&f.body, out),
                    Item::Impl(imp) => {
                        for m in &imp.methods {
                            collect_tactic_blocks_in_block(&m.body, out);
                        }
                    }
                    _ => {}
                }
            }
        }
        ExprKind::Lambda { body, .. } => {
            collect_tactic_blocks_in_expr(body, out);
        }
        ExprKind::Quantifier {
            triggers,
            lo,
            hi,
            body,
            ..
        } => {
            for tr in triggers {
                collect_tactic_blocks_in_expr(tr, out);
            }
            collect_tactic_blocks_in_expr(lo, out);
            collect_tactic_blocks_in_expr(hi, out);
            collect_tactic_blocks_in_expr(body, out);
        }
    }
}

/// Checks ALL `@proof.inductive` enums and `proof fn`s (plus inline `proof { ... }` blocks)
/// in a `Program` (in declaration order so later inductives and theorems can cite earlier ones!),
/// returning `(item_name, decl_span, block_span, ProofScriptResult)` so overloaded declarations
/// with the same name never alias verification status.
pub fn evaluate_program_proof_scripts_with_decl_spans(
    program: &Program,
) -> Vec<(String, Span, Span, ProofScriptResult)> {
    let mut env = build_default_proof_kernel_env();
    let mut out = Vec::new();
    for item in &program.items {
        match item {
            Item::Enum(ed) => {
                if let Some(attr) = ed.attrs.iter().find(|a| a.name == "proof.inductive") {
                    let res = register_proof_inductive_enum(&mut env, ed, attr);
                    out.push((ed.name.clone(), ed.span, ed.span, res));
                }
            }
            Item::Fn(f) => {
                let mut blocks = Vec::new();
                collect_tactic_blocks_in_block(&f.body, &mut blocks);
                for (span, steps) in blocks {
                    let res = check_proof_fn_tactic_block(&mut env, f, steps);
                    out.push((f.name.clone(), f.span, span, res));
                }
            }
            Item::Impl(imp) => {
                for m in &imp.methods {
                    let mut blocks = Vec::new();
                    collect_tactic_blocks_in_block(&m.body, &mut blocks);
                    for (span, steps) in blocks {
                        let res = check_proof_fn_tactic_block(&mut env, m, steps);
                        out.push((
                            format!("{}.{}", imp.target_ty.display_name(), m.name),
                            m.span,
                            span,
                            res,
                        ));
                    }
                }
            }
            _ => {}
        }
    }
    out
}

/// Convenience wrapper returning `(item_name, block_span, ProofScriptResult)`.
pub fn evaluate_program_proof_scripts(program: &Program) -> Vec<(String, Span, ProofScriptResult)> {
    evaluate_program_proof_scripts_with_decl_spans(program)
        .into_iter()
        .map(|(name, _decl_sp, blk_sp, res)| (name, blk_sp, res))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn step(t: &str, args: &[&str]) -> ProofTacticStep {
        ProofTacticStep {
            tactic: t.to_string(),
            args: args.iter().map(|s| s.to_string()).collect(),
            span: Span::default(),
        }
    }

    #[test]
    fn lcf_tactic_engine_proves_logic_and_nat_induction_checked_by_kernel() {
        let env = build_default_proof_kernel_env();

        // 1. Propositional logic: `∀ P Q : Prop, (P ∧ Q) → (Q ∧ P)`
        let and_comm_ty = Term::pi(
            "P",
            Term::prop(),
            Term::pi(
                "Q",
                Term::prop(),
                Term::arrow(
                    Term::apps(Term::c("And"), [Term::bvar(1), Term::bvar(0)]),
                    Term::apps(Term::c("And"), [Term::bvar(0), Term::bvar(1)]),
                ),
            ),
        );
        let res1 = run_proof_script(
            &env,
            "and_comm",
            &and_comm_ty,
            &[
                step("intros", &["P", "Q", "h"]),
                step("cases", &["h"]),
                step("split", &[]),
                step("exact", &["hr"]),
                step("exact", &["hl"]),
            ],
        );
        assert!(res1.ok, "and_comm failed: {:?}", res1.error);
        assert!(res1.proof_term.is_some());
        assert_eq!(res1.trace.len(), 5);

        // 2. Disjunction symmetry: `∀ P Q : Prop, (P ∨ Q) → (Q ∨ P)`
        let or_comm_ty = Term::pi(
            "P",
            Term::prop(),
            Term::pi(
                "Q",
                Term::prop(),
                Term::arrow(
                    Term::apps(Term::c("Or"), [Term::bvar(1), Term::bvar(0)]),
                    Term::apps(Term::c("Or"), [Term::bvar(0), Term::bvar(1)]),
                ),
            ),
        );
        let res2 = run_proof_script(
            &env,
            "or_comm",
            &or_comm_ty,
            &[
                step("intros", &["P", "Q", "h"]),
                step("cases", &["h"]),
                step("right", &[]),
                step("assumption", &[]),
                step("left", &[]),
                step("assumption", &[]),
            ],
        );
        assert!(res2.ok, "or_comm failed: {:?}", res2.error);

        // 3. Structural induction + rewrite + refl: `∀ n : Nat, nat_add n 0 = n`!
        let nat = Term::c("Nat");
        let eq0 = Term::c_levels("Eq", vec![Level::zero()]);
        let add_zero_ty = Term::pi(
            "n",
            nat.clone(),
            Term::apps(
                eq0.clone(),
                [
                    nat.clone(),
                    Term::apps(Term::c("nat_add"), [Term::bvar(0), Term::c("Nat.zero")]),
                    Term::bvar(0),
                ],
            ),
        );
        let res3 = run_proof_script(
            &env,
            "nat_add_zero",
            &add_zero_ty,
            &[
                step("intro", &["n"]),
                step("induction", &["n"]),
                step("refl", &[]),
                step("rewrite", &["ih"]),
                step("refl", &[]),
            ],
        );
        assert!(res3.ok, "nat_add_zero induction failed: {:?}", res3.error);
        // Check trace captured live subgoals after `induction n` (2 open subgoals!)
        assert_eq!(res3.trace[1].goals_after.len(), 2);

        // 4. `omega` discharges `∀ n : Nat, nat_add n 0 = n` automatically in 2 lines!
        let res4 = run_proof_script(
            &env,
            "nat_add_zero_omega",
            &add_zero_ty,
            &[step("intro", &["n"]), step("omega", &[])],
        );
        assert!(res4.ok, "omega failed: {:?}", res4.error);

        // 5. Negative: incomplete proof MUST fail closed with open goal reported!
        let res_bad = run_proof_script(&env, "incomplete", &add_zero_ty, &[step("intro", &["n"])]);
        assert!(!res_bad.ok);
        assert_eq!(res_bad.remaining_goals.len(), 1);
    }
}
