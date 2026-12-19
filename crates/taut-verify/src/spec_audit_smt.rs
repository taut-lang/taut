//! SMT encodings for Phase 3B.1 Spec Sufficiency Auditing:
//! - `@verify.unique_result` (`∀x, a, b. P(x) ∧ R(a) ∧ R(b) ∧ Q(x, a) ∧ Q(x, b) ⇒ a = b`)
//! - Postcondition realizability (`∀x. P(x) ⇒ ∃y. R(y) ∧ Q(x, y)`)
//! - Redundant `requires` / `ensures` clause detection (`W0465`)
//! - Standalone contract SMT environment & precondition vacuity (`∃x. P(x)` UNSAT)

use crate::checker::{CheckReport, CheckerCtx, rename_ident_in_premises, subst_type_expr};
use crate::l0::{AbsInt, L0Env, L0Result};
use crate::smt::{SmtOutcome, SmtSort, smt_ident};
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::{BinOp, Expr, ExprKind, FnDecl, ScalarKind, Span, TypeExpr};

const UNIQ_RES_A: &str = "__uniq_res_a";
const UNIQ_RES_B: &str = "__uniq_res_b";
const REAL_RES: &str = "__real_res";

#[derive(Clone)]
pub(crate) struct SmtStateSnapshot {
    adt_vars: BTreeMap<String, String>,
    var_type_names: BTreeMap<String, String>,
    ghost_view_sorts: BTreeMap<String, SmtSort>,
    float_sorts: BTreeMap<String, SmtSort>,
    bool_vars: BTreeSet<String>,
    uint64_vars: BTreeSet<String>,
    int_var_kinds: BTreeMap<String, ScalarKind>,
    elem_int_kinds: BTreeMap<String, ScalarKind>,
    array_elem_sorts: BTreeMap<String, crate::smt::SmtArrayElemSort>,
    map_vars: BTreeSet<String>,
}

impl SmtStateSnapshot {
    pub(crate) fn capture(ctx: &CheckerCtx) -> Self {
        Self {
            adt_vars: ctx.fn_state.cur_adt_vars.clone(),
            var_type_names: ctx.fn_state.cur_var_type_names.clone(),
            ghost_view_sorts: ctx.fn_state.cur_ghost_view_sorts.clone(),
            float_sorts: ctx.fn_state.cur_float_sorts.clone(),
            bool_vars: ctx.fn_state.cur_bool_vars.clone(),
            uint64_vars: ctx.fn_state.cur_uint64_vars.clone(),
            int_var_kinds: ctx.fn_state.cur_int_var_kinds.clone(),
            elem_int_kinds: ctx.fn_state.cur_elem_int_kinds.clone(),
            array_elem_sorts: ctx.fn_state.cur_array_elem_sorts.clone(),
            map_vars: ctx.fn_state.cur_map_vars.clone(),
        }
    }

    pub(crate) fn restore(self, ctx: &mut CheckerCtx) {
        ctx.fn_state.cur_adt_vars = self.adt_vars;
        ctx.fn_state.cur_var_type_names = self.var_type_names;
        ctx.fn_state.cur_ghost_view_sorts = self.ghost_view_sorts;
        ctx.fn_state.cur_float_sorts = self.float_sorts;
        ctx.fn_state.cur_bool_vars = self.bool_vars;
        ctx.fn_state.cur_uint64_vars = self.uint64_vars;
        ctx.fn_state.cur_int_var_kinds = self.int_var_kinds;
        ctx.fn_state.cur_elem_int_kinds = self.elem_int_kinds;
        ctx.fn_state.cur_array_elem_sorts = self.array_elem_sorts;
        ctx.fn_state.cur_map_vars = self.map_vars;
    }
}

fn smt_sort_to_str(sort: SmtSort) -> &'static str {
    match sort {
        SmtSort::Int => "Int",
        SmtSort::Bool => "Bool",
        SmtSort::Real => "Real",
        SmtSort::Float64 => "Float64",
        SmtSort::Float32 => "Float32",
        SmtSort::IntArray => "(Array Int Int)",
        SmtSort::IntSet => "(Array Int Bool)",
        SmtSort::IntSeq => "(Seq Int)",
        SmtSort::IntMultiset => "(Array Int Int)",
        SmtSort::OptionInt => "TautOptionInt",
        SmtSort::ResultInt => "TautResultInt",
        SmtSort::Text => "String",
    }
}

#[derive(Debug, Clone)]
pub(crate) struct LeafSlot {
    pub(crate) suffix: String,
    pub(crate) sort_str: String,
    pub(crate) is_float: bool,
    pub(crate) is_ghost_view: bool,
}

#[derive(Debug, Clone)]
pub(crate) enum ValueSlotLayout {
    Unit,
    Leaves(Vec<LeafSlot>),
    Unsupported(String),
}

pub(crate) fn collect_value_layout(ctx: &CheckerCtx, ty: &TypeExpr, suffix: &str, depth: usize) -> ValueSlotLayout {
    if depth > 5 {
        return ValueSlotLayout::Unsupported(ty.display_name());
    }
    let base = ctx.resolve_base_type(ty);
    match &base {
        TypeExpr::Named { name, args, .. } => {
            if name == "Unit" && args.is_empty() {
                return ValueSlotLayout::Unit;
            }
            if name == "Bool" && args.is_empty() {
                return ValueSlotLayout::Leaves(vec![LeafSlot {
                    suffix: suffix.to_string(),
                    sort_str: "Bool".into(),
                    is_float: false,
                    is_ghost_view: false,
                }]);
            }
            if args.is_empty()
                && let Some(sk) = ScalarKind::from_name(name)
            {
                let (sort_str, is_float) = if sk.is_int() {
                    ("Int", false)
                } else if sk == ScalarKind::F32 {
                    ("Float32", true)
                } else if sk == ScalarKind::F64 {
                    ("Float64", true)
                } else {
                    return ValueSlotLayout::Unsupported(ty.display_name());
                };
                return ValueSlotLayout::Leaves(vec![LeafSlot {
                    suffix: suffix.to_string(),
                    sort_str: sort_str.into(),
                    is_float,
                    is_ghost_view: false,
                }]);
            }
            if args.is_empty()
                && let Some(ed) = ctx.smt.adt_registry.enums.get(name)
            {
                return ValueSlotLayout::Leaves(vec![LeafSlot {
                    suffix: suffix.to_string(),
                    sort_str: ed.sort_sym.clone(),
                    is_float: false,
                    is_ghost_view: false,
                }]);
            }
            if let Some(gvs) = ctx.ghost_view_sort_of_ty(&base) {
                return ValueSlotLayout::Leaves(vec![LeafSlot {
                    suffix: suffix.to_string(),
                    sort_str: smt_sort_to_str(gvs).into(),
                    is_float: false,
                    is_ghost_view: true,
                }]);
            }
            if ctx.defs.type_aliases.contains_key(name) {
                let repr = ctx.resolve_repr_type(&base);
                if repr != base {
                    return collect_value_layout(ctx, &repr, suffix, depth + 1);
                }
            }
            if let Some(rec) = ctx.defs.records.get(name) {
                if !rec.type_params.is_empty() && args.len() != rec.type_params.len() {
                    return ValueSlotLayout::Unsupported(ty.display_name());
                }
                if rec.fields.is_empty() {
                    return ValueSlotLayout::Unit;
                }
                let mut tp_subst = BTreeMap::new();
                for (tp, arg) in rec.type_params.iter().zip(args.iter()) {
                    tp_subst.insert(tp.clone(), arg.clone());
                }
                let mut leaves = Vec::new();
                for f in &rec.fields {
                    let next = if suffix.is_empty() { format!(".{}", f.name) } else { format!("{}.{}", suffix, f.name) };
                    let fty = if tp_subst.is_empty() { f.ty.clone() } else { subst_type_expr(&f.ty, &tp_subst) };
                    match collect_value_layout(ctx, &fty, &next, depth + 1) {
                        ValueSlotLayout::Unit => {}
                        ValueSlotLayout::Leaves(ls) => leaves.extend(ls),
                        ValueSlotLayout::Unsupported(u) => return ValueSlotLayout::Unsupported(u),
                    }
                }
                return if leaves.is_empty() { ValueSlotLayout::Unit } else { ValueSlotLayout::Leaves(leaves) };
            }
            ValueSlotLayout::Unsupported(ty.display_name())
        }
        TypeExpr::Tuple(elems, _) => {
            if elems.is_empty() {
                return ValueSlotLayout::Unit;
            }
            let mut leaves = Vec::new();
            for (idx, elem) in elems.iter().enumerate() {
                let next = if suffix.is_empty() { format!(".{}", idx) } else { format!("{}.{}", suffix, idx) };
                match collect_value_layout(ctx, elem, &next, depth + 1) {
                    ValueSlotLayout::Unit => {}
                    ValueSlotLayout::Leaves(ls) => leaves.extend(ls),
                    ValueSlotLayout::Unsupported(u) => return ValueSlotLayout::Unsupported(u),
                }
            }
            if leaves.is_empty() { ValueSlotLayout::Unit } else { ValueSlotLayout::Leaves(leaves) }
        }
        _ => ValueSlotLayout::Unsupported(ty.display_name()),
    }
}

pub(crate) fn leaf_var_name(root: &str, suffix: &str) -> String {
    if suffix.is_empty() { root.to_string() } else { format!("{}{}", root, suffix) }
}

fn make_ident(name: String, span: Span) -> Expr {
    Expr { kind: ExprKind::Ident(name), span, id: Default::default() }
}

pub(crate) fn make_path_expr(root: &str, suffix: &str, span: Span) -> Expr {
    let mut expr = make_ident(root.to_string(), span);
    for seg in suffix.split('.').filter(|s| !s.is_empty()) {
        expr = if let Ok(index) = seg.parse::<usize>() {
            Expr { kind: ExprKind::TupleIndex { target: Box::new(expr), index }, span, id: Default::default() }
        } else {
            Expr { kind: ExprKind::Field { target: Box::new(expr), field: seg.to_string() }, span, id: Default::default() }
        };
    }
    expr
}

pub(crate) fn clean_audit_model(raw: &BTreeMap<String, String>, canon_rev: &BTreeMap<String, String>) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    for (k, v) in raw {
        if k.is_empty() || k.contains('!') || k.starts_with('@') {
            continue;
        }
        if let Some(rest) = k.strip_prefix(UNIQ_RES_A) {
            if rest.is_empty() {
                out.insert("result_a".into(), v.clone());
            } else if let Some(fp) = rest.strip_prefix("__").or_else(|| rest.strip_prefix('.')) {
                out.insert(format!("result_a.{}", fp.replace("__", ".")), v.clone());
            }
            continue;
        }
        if let Some(rest) = k.strip_prefix(UNIQ_RES_B) {
            if rest.is_empty() {
                out.insert("result_b".into(), v.clone());
            } else if let Some(fp) = rest.strip_prefix("__").or_else(|| rest.strip_prefix('.')) {
                out.insert(format!("result_b.{}", fp.replace("__", ".")), v.clone());
            }
            continue;
        }
        if let Some(rest) = k.strip_prefix("__len__") {
            let dotted = rest.replace("__", ".");
            if !dotted.is_empty() && !dotted.starts_with('_') {
                out.insert(format!("len({})", dotted), v.clone());
            }
            continue;
        }
        if let Some(rest) = k.strip_prefix("old__") {
            let dotted = rest.replace("__", ".");
            if !dotted.is_empty() && !dotted.starts_with('_') {
                out.insert(format!("old({})", dotted), v.clone());
            }
            continue;
        }
        if let Some(orig) = canon_rev.get(k) {
            out.insert(orig.clone(), v.clone());
            continue;
        }
        if k.starts_with("__") {
            continue;
        }
        out.insert(k.replace("__", "."), v.clone());
    }
    out
}

pub(crate) fn is_old_eq_binding(e: &Expr, s: &BTreeMap<String, String>, old_name: &str, pname: &str) -> bool {
    if !s.is_empty() {
        return false;
    }
    match &e.kind {
        ExprKind::Binary { op: BinOp::Eq, left, right } => matches!(
            (&left.kind, &right.kind),
            (ExprKind::Ident(l), ExprKind::Ident(r))
                if (l == old_name && r == pname) || (l == pname && r == old_name)
        ),
        ExprKind::Call { callee, args } if args.len() == 2 => {
            matches!(&callee.kind, ExprKind::Ident(fnm) if fnm == "__smt_bind_eq")
                && matches!(
                    (&args[0].value.kind, &args[1].value.kind),
                    (ExprKind::Ident(l), ExprKind::Ident(r)) if l == old_name && r == pname
                )
        }
        _ => false,
    }
}

#[derive(Debug, Clone)]
pub(crate) enum UniqueResultVerdict {
    Proved,
    NonUnique(BTreeMap<String, String>),
    Unknown(String),
}

/// Core SMT uniqueness prover:
/// `∀x, a, b. P(x) ∧ R(a) ∧ R(b) ∧ Q(x, a) ∧ Q(x, b) ⇒ a = b`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_unique_result_in_ctx(
    ctx: &mut CheckerCtx,
    f_canon: &FnDecl,
    canon_map: &BTreeMap<String, String>,
    pre_smt_vars: &BTreeSet<String>,
    pre_premises: &[(Expr, BTreeMap<String, String>)],
    pre_var_types: &BTreeMap<String, TypeExpr>,
) -> UniqueResultVerdict {
    let Some(ret_ty) = f_canon.ret_ty.as_ref() else {
        return UniqueResultVerdict::Unknown("`@verify.unique_result` requires a non-`Unit` return type".into());
    };
    let leaves = match collect_value_layout(ctx, ret_ty, "", 0) {
        ValueSlotLayout::Unit => {
            return UniqueResultVerdict::Unknown("`@verify.unique_result` requires a non-`Unit` return type".into());
        }
        ValueSlotLayout::Unsupported(td) => {
            return UniqueResultVerdict::Unknown(format!("return type `{}` is outside the SMT equality fragment", td));
        }
        ValueSlotLayout::Leaves(ls) => ls,
    };

    let snap = SmtStateSnapshot::capture(ctx);
    let mut work_env = L0Env::default();
    let mut work_vars = pre_smt_vars.clone();
    let mut work_prems: Vec<(Expr, BTreeMap<String, String>)> = pre_premises.to_vec();
    let mut subst_a = BTreeMap::from([("result".to_string(), UNIQ_RES_A.to_string())]);
    let mut subst_b = BTreeMap::from([("result".to_string(), UNIQ_RES_B.to_string())]);

    for p in f_canon.params.iter().filter(|p| p.is_inout) {
        let old_name = format!("old__{}", p.name);
        work_prems.retain(|(e, s)| !is_old_eq_binding(e, s, &old_name, &p.name));
        rename_ident_in_premises(&mut work_prems, &p.name, &old_name);
        let (pa, pb) = (format!("__uniq_out_a__{}", p.name), format!("__uniq_out_b__{}", p.name));
        let pty = p.effective_type();
        ctx.assume_type_facts(&pa, &pty, &mut work_env, &mut work_vars, &mut work_prems);
        ctx.assume_type_facts(&pb, &pty, &mut work_env, &mut work_vars, &mut work_prems);
        subst_a.insert(p.name.clone(), pa);
        subst_b.insert(p.name.clone(), pb);
    }

    ctx.assume_type_facts(UNIQ_RES_A, ret_ty, &mut work_env, &mut work_vars, &mut work_prems);
    ctx.assume_type_facts(UNIQ_RES_B, ret_ty, &mut work_env, &mut work_vars, &mut work_prems);

    let mut q = ctx.new_smt_query();
    q.speculative = false;
    q.need_model = true;
    q.allow_concrete_probe = false;
    q.rlimit = 250_000;
    ctx.declare_query_vars(&mut q, &work_vars);

    let mut dropped_any = false;
    for (p, s) in &work_prems {
        if q.add_premise_expr(p, s).is_err() {
            dropped_any = true;
        }
    }
    for ens in &f_canon.ensures {
        let folded = ctx.fold_comptime_type_exprs_for_proof(ens, pre_var_types);
        if q.add_premise_expr(&folded, &subst_a).is_err() || q.add_premise_expr(&folded, &subst_b).is_err() {
            dropped_any = true;
        }
    }
    if q.dropped_premise {
        dropped_any = true;
    }

    let needs_raw_smt_goal = leaves.iter().any(|l| {
        l.is_ghost_view
            || (l.is_float && l.suffix.split('.').any(|seg| seg.parse::<usize>().is_ok()))
    });
    if !needs_raw_smt_goal {
        let mut goal_ast: Option<Expr> = None;
        for lf in &leaves {
            let eq = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Eq,
                    left: Box::new(make_path_expr(UNIQ_RES_A, &lf.suffix, f_canon.span)),
                    right: Box::new(make_path_expr(UNIQ_RES_B, &lf.suffix, f_canon.span)),
                },
                span: f_canon.span,
                id: Default::default(),
            };
            goal_ast = Some(match goal_ast {
                None => eq,
                Some(acc) => Expr {
                    kind: ExprKind::Binary { op: BinOp::And, left: Box::new(acc), right: Box::new(eq) },
                    span: f_canon.span,
                    id: Default::default(),
                },
            });
        }
        if let Some(ga) = goal_ast
            && let Err(e) = q.set_goal_expr(&ga, &BTreeMap::new())
        {
            snap.restore(ctx);
            return UniqueResultVerdict::Unknown(format!("failed to encode uniqueness goal: {}", e));
        }
    } else {
        let eqs: Vec<String> = leaves
            .iter()
            .map(|lf| {
                let op = if lf.is_float { "fp.eq" } else { "=" };
                format!(
                    "({} {} {})",
                    op,
                    smt_ident(&leaf_var_name(UNIQ_RES_A, &lf.suffix)),
                    smt_ident(&leaf_var_name(UNIQ_RES_B, &lf.suffix))
                )
            })
            .collect();
        q.goal = if eqs.len() == 1 { eqs[0].clone() } else { format!("(and {})", eqs.join(" ")) };
        q.clear_raw_goal();
    }

    let outcome = q.solve();
    snap.restore(ctx);
    let canon_rev: BTreeMap<String, String> = canon_map.iter().map(|(o, r)| (r.clone(), o.clone())).collect();
    match outcome {
        SmtOutcome::Proved => UniqueResultVerdict::Proved,
        SmtOutcome::Counterexample(_) if dropped_any => UniqueResultVerdict::Unknown(
            "contract contains clauses outside the SMT fragment; cannot confirm uniqueness counterexample".into(),
        ),
        SmtOutcome::Counterexample(model) => UniqueResultVerdict::NonUnique(clean_audit_model(&model, &canon_rev)),
        SmtOutcome::Unknown(reason) => UniqueResultVerdict::Unknown(reason),
    }
}

pub(crate) struct ContractEnvSetup {
    pub(crate) smt_int_vars: BTreeSet<String>,
    pub(crate) base_premises: Vec<(Expr, BTreeMap<String, String>)>,
    pub(crate) full_premises: Vec<(Expr, BTreeMap<String, String>)>,
    pub(crate) var_types: BTreeMap<String, TypeExpr>,
    pub(crate) preconditions_unsat: bool,
    pub(crate) unsat_reason: Option<String>,
}

pub(crate) fn collect_and_conjuncts(e: &Expr, out: &mut Vec<Expr>) {
    if let ExprKind::Binary { op: BinOp::And, left, right } = &e.kind {
        collect_and_conjuncts(left, out);
        collect_and_conjuncts(right, out);
    } else {
        out.push(e.clone());
    }
}

pub(crate) fn build_standalone_contract_env(ctx: &mut CheckerCtx, f: &FnDecl) -> ContractEnvSetup {
    let mut env = L0Env {
        pure_fns: ctx.defs.pure_fns.clone(),
        pure_fn_overloads: ctx.defs.pure_fn_overloads.clone(),
        type_aliases: ctx.defs.type_aliases.clone(),
        overridden_distinct_ctors: ctx.defs.overridden_distinct_ctors.clone(),
        ..Default::default()
    };
    let mut smt_int_vars = BTreeSet::new();
    let mut base_premises = Vec::new();
    let mut var_types = BTreeMap::new();
    let param_names: BTreeSet<String> = f.params.iter().map(|p| p.name.clone()).collect();

    let consts: Vec<_> = ctx.defs.consts.iter().map(|(k, (c, iv, fv))| (k.clone(), c.clone(), *iv, *fv)).collect();
    for (cname, cdecl, iv, fv) in consts {
        if param_names.contains(&cname) || cdecl.is_mutable_static() {
            continue;
        }
        var_types.insert(cname.clone(), cdecl.ty.clone());
        if let Some(n) = iv {
            env.set_int(&cname, AbsInt::exact(n as i128));
            smt_int_vars.insert(cname.clone());
            base_premises.push((
                CheckerCtx::make_bind_eq(cname, Expr { kind: ExprKind::Int(n), span: cdecl.span, id: Default::default() }, cdecl.span),
                BTreeMap::new(),
            ));
        } else if let Some(x) = fv {
            env.set_float(&cname, x, x);
            ctx.fn_state.cur_float_sorts.insert(cname, ctx.float_sort_of_ty(&cdecl.ty).unwrap_or(SmtSort::Float64));
        } else if ctx.is_bool_ty(&cdecl.ty) {
            ctx.fn_state.cur_bool_vars.insert(cname.clone());
            if let ExprKind::Bool(b) = cdecl.value.kind {
                env.bools.insert(cname, b);
            }
        }
    }

    for (tp, pred) in &f.type_param_where {
        smt_int_vars.insert(tp.clone());
        var_types.entry(tp.clone()).or_insert_with(|| TypeExpr::Named {
            name: "Int".into(),
            version: None,
            args: Vec::new(),
            span: f.span,
        });
        env.assume_expr(pred, Some(tp));
        base_premises.push((pred.clone(), BTreeMap::from([("self".into(), tp.clone())])));
    }

    for p in &f.params {
        let eff_ty = p.effective_type();
        var_types.insert(p.name.clone(), eff_ty.clone());
        ctx.assume_type_facts(&p.name, &eff_ty, &mut env, &mut smt_int_vars, &mut base_premises);
        if let Some(pred) = &p.predicate {
            env.assume_expr(pred, Some(&p.name));
            if ctx.is_float_ty(&p.ty) {
                env.assume_float_expr(pred, Some(&p.name));
            }
            base_premises.push((pred.clone(), BTreeMap::from([("self".into(), p.name.clone())])));
        }
        if p.is_inout {
            let old_k = format!("old__{}", p.name);
            ctx.assume_type_facts(&old_k, &eff_ty, &mut env, &mut smt_int_vars, &mut base_premises);
            if ctx.is_repr_int_ty(&eff_ty) || ctx.is_bool_ty(&eff_ty) || ctx.is_float_ty(&eff_ty) {
                base_premises.push((CheckerCtx::make_bind_eq(old_k, make_ident(p.name.clone(), p.span), p.span), BTreeMap::new()));
            }
        }
    }

    let mut full_premises = base_premises.clone();
    let mut unsat_reason: Option<String> = None;
    for req in &f.requires {
        let folded = ctx.fold_comptime_type_exprs_for_proof(req, &var_types);
        let mut conjs = Vec::new();
        collect_and_conjuncts(&folded, &mut conjs);
        for c in &conjs {
            if unsat_reason.is_none() {
                if matches!(c.kind, ExprKind::Bool(false)) {
                    unsat_reason = Some("precondition evaluates to `false`".into());
                } else if let L0Result::Disproved(reason) = env.check_predicate(c, None) {
                    unsat_reason = Some(reason);
                }
            }
            env.assume_expr(c, None);
            env.assume_float_expr(c, None);
        }
        full_premises.push((folded, BTreeMap::new()));
    }
    if unsat_reason.is_none() {
        unsat_reason = env.has_contradiction();
    }
    let has_preconds = !f.requires.is_empty()
        || f.params.iter().any(|p| p.predicate.is_some())
        || !f.type_param_where.is_empty();
    if unsat_reason.is_none() && has_preconds {
        let mut vq = ctx.new_smt_query();
        ctx.declare_query_vars(&mut vq, &smt_int_vars);
        for (p, s) in &full_premises {
            let _ = vq.add_premise_expr(p, s);
        }
        if vq.check_premises_unsat_any_stage() {
            unsat_reason = Some(
                "SMT solver proved `requires` + parameter `where` preconditions are unsatisfiable (UNSAT)".into(),
            );
        }
    }
    ContractEnvSetup {
        smt_int_vars,
        base_premises,
        full_premises,
        var_types,
        preconditions_unsat: unsat_reason.is_some(),
        unsat_reason,
    }
}

fn fn_has_verified_terminating_witness(
    f: &FnDecl,
    non_witness_fns: &BTreeSet<String>,
    report: Option<&CheckReport>,
) -> bool {
    let Some(rep) = report else { return false };
    let has_body = !f.body.stmts.is_empty() || f.body.tail.is_some();
    if !has_body || non_witness_fns.contains(&f.name) {
        return false;
    }
    // Reject if the file had any parse/type/resolution error (`E00..`..`E03..`) that could
    // prevent complete verification of `f` or its callees.
    let has_frontend_err = rep.diagnostics.iter().any(|d| {
        d.code.starts_with("E00")
            || d.code.starts_with("E01")
            || d.code.starts_with("E02")
            || d.code.starts_with("E03")
    });
    if has_frontend_err {
        return false;
    }
    let fn_end = f.body.span.end.max(f.span.end);
    let has_fn_err = rep.diagnostics.iter().any(|d| {
        !d.code.starts_with('W')
            && d.span.file_id == f.span.file_id
            && d.span.start >= f.span.start
            && d.span.start <= fn_end
    });
    !has_fn_err
        && rep.proofs.iter().any(|p| {
            p.span.file_id == f.span.file_id
                && p.span.start >= f.span.start
                && p.span.start <= fn_end
                && (p.category == taut_prove::ObligationCategory::Postcondition
                    || p.tier == crate::checker::ProofTier::Lean4Verified)
        })
}

#[derive(Debug, Clone)]
pub(crate) enum RealizabilityVerdict {
    Realizable,
    Unrealizable(BTreeMap<String, String>),
    Unknown(String),
}

/// Checks `∀x. P(x) ⇒ ∃y. R(y) ∧ Q(x, y)` via witness fast-path or Z3 quantifier query.
pub(crate) fn check_postcondition_realizability(
    ctx: &mut CheckerCtx,
    f: &FnDecl,
    setup: &ContractEnvSetup,
    non_witness_fns: &BTreeSet<String>,
    report: Option<&CheckReport>,
) -> RealizabilityVerdict {
    if f.ensures.is_empty() || fn_has_verified_terminating_witness(f, non_witness_fns, report) {
        return RealizabilityVerdict::Realizable;
    }

    let snap = SmtStateSnapshot::capture(ctx);
    let mut work_env = L0Env::default();
    let mut work_vars = setup.smt_int_vars.clone();
    let mut pre_prems = setup.full_premises.clone();
    let mut bound_names: Vec<(String, String)> = Vec::new();
    let mut out_type_prems: Vec<(Expr, BTreeMap<String, String>)> = Vec::new();
    let mut ens_subst: BTreeMap<String, String> = BTreeMap::new();

    if let Some(ret_ty) = &f.ret_ty {
        match collect_value_layout(ctx, ret_ty, "", 0) {
            ValueSlotLayout::Unit => {}
            ValueSlotLayout::Unsupported(td) => {
                snap.restore(ctx);
                return RealizabilityVerdict::Unknown(format!(
                    "return type `{}` is outside the decidable realizability fragment", td
                ));
            }
            ValueSlotLayout::Leaves(leaves) => {
                ctx.assume_type_facts(REAL_RES, ret_ty, &mut work_env, &mut work_vars, &mut out_type_prems);
                for lf in &leaves {
                    bound_names.push((leaf_var_name(REAL_RES, &lf.suffix), lf.sort_str.clone()));
                }
                ens_subst.insert("result".into(), REAL_RES.into());
            }
        }
    }

    for p in f.params.iter().filter(|p| p.is_inout) {
        let old_name = format!("old__{}", p.name);
        pre_prems.retain(|(e, s)| !is_old_eq_binding(e, s, &old_name, &p.name));
        rename_ident_in_premises(&mut pre_prems, &p.name, &old_name);
        let pty = p.effective_type();
        match collect_value_layout(ctx, &pty, "", 0) {
            ValueSlotLayout::Unit => {}
            ValueSlotLayout::Unsupported(td) => {
                snap.restore(ctx);
                return RealizabilityVerdict::Unknown(format!(
                    "`inout` parameter `{}: {}` is outside the decidable realizability fragment", p.name, td
                ));
            }
            ValueSlotLayout::Leaves(leaves) => {
                let out_p = format!("__real_out__{}", p.name);
                ctx.assume_type_facts(&out_p, &pty, &mut work_env, &mut work_vars, &mut out_type_prems);
                for lf in &leaves {
                    bound_names.push((leaf_var_name(&out_p, &lf.suffix), lf.sort_str.clone()));
                }
                ens_subst.insert(p.name.clone(), out_p);
            }
        }
    }

    let mut q = ctx.new_smt_query();
    q.speculative = false;
    q.need_model = true;
    q.allow_concrete_probe = false;
    q.rlimit = 200_000;
    ctx.declare_query_vars(&mut q, &work_vars);

    let mut dropped_requires = false;
    for (p, s) in &pre_prems {
        if q.add_premise_expr(p, s).is_err() {
            dropped_requires = true;
        }
    }
    if q.dropped_premise {
        dropped_requires = true;
    }

    let mut dropped_ensures = false;
    let mut body_terms: Vec<String> = Vec::new();
    for (tp, ts) in &out_type_prems {
        match q.encode_expr(tp, ts) {
            Ok(enc) => body_terms.push(enc),
            Err(_) => dropped_ensures = true,
        }
    }
    for ens in &f.ensures {
        let folded = ctx.fold_comptime_type_exprs_for_proof(ens, &setup.var_types);
        if q.is_expr_declared(&folded, &ens_subst)
            && let Ok(enc) = q.encode_expr(&folded, &ens_subst)
        {
            body_terms.push(enc);
        } else {
            dropped_ensures = true;
        }
    }
    if body_terms.is_empty() && dropped_ensures {
        snap.restore(ctx);
        return RealizabilityVerdict::Unknown(
            "postcondition clauses could not be encoded to SMT for realizability check".into(),
        );
    }

    for (bname, _) in &bound_names {
        q.vars.remove(bname);
        q.adt_vars.remove(bname);
    }

    let body_conj = match body_terms.len() {
        0 => "true".into(),
        1 => body_terms[0].clone(),
        _ => format!("(and {})", body_terms.join(" ")),
    };
    q.goal = if bound_names.is_empty() {
        body_conj
    } else {
        let binders: Vec<String> = bound_names.iter().map(|(n, s)| format!("({} {})", smt_ident(n), s)).collect();
        format!("(exists ({}) {})", binders.join(" "), body_conj)
    };
    q.clear_raw_goal();

    let outcome = q.solve();
    snap.restore(ctx);
    match outcome {
        SmtOutcome::Proved if dropped_ensures => RealizabilityVerdict::Unknown(
            "postcondition contains clauses outside the SMT fragment; cannot confirm realizability".into(),
        ),
        SmtOutcome::Proved => RealizabilityVerdict::Realizable,
        SmtOutcome::Counterexample(_) if dropped_requires => RealizabilityVerdict::Unknown(
            "precondition contains clauses outside the SMT fragment; cannot confirm unrealizability counterexample".into(),
        ),
        SmtOutcome::Counterexample(model) => RealizabilityVerdict::Unrealizable(clean_audit_model(&model, &BTreeMap::new())),
        SmtOutcome::Unknown(reason) => RealizabilityVerdict::Unknown(reason),
    }
}
