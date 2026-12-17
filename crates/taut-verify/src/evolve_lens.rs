//! `@evolve.migration` SQL formatting, versioned-record rewriting, and symbolic lens law
//! theorem synthesis for `taut_verify::check_program`.

use std::collections::BTreeMap;
use taut_syntax::ast::*;
use taut_syntax::ast_visit::{AstMutVisitor, walk_expr_mut, walk_type_expr_mut};
use taut_syntax::span::Span;

/// Formats a constant field default expression as a SQL literal (or empty string if non-constant).
pub fn default_expr_to_sql(expr: &Expr) -> String {
    match &expr.kind {
        ExprKind::Int(v) => v.to_string(),
        ExprKind::Unary { op: UnOp::Neg, expr } => match &expr.kind {
            ExprKind::Int(v) => format!("-{}", v),
            ExprKind::Float(v) => format!("-{}", v),
            _ => String::new(),
        },
        ExprKind::Float(v) => format!("{}", v),
        ExprKind::Bool(b) => if *b { "1".into() } else { "0".into() },
        ExprKind::Str(s) => format!("'{}'", s.replace('\'', "''")),
        ExprKind::Ident(s) if s == "None" => "NULL".into(),
        _ => String::new(),
    }
}

/// Builds a synthetic `@derive(Eq)` attribute node.
pub fn make_derive_eq_attr() -> Attr {
    Attr {
        name: "derive".into(),
        source_name: None,
        args: vec![AttrArg {
            key: None,
            value: Expr::new(ExprKind::Ident("Eq".into()), Span::default()),
        }],
        span: Span::default(),
    }
}

struct VersionedRewriter<'a> {
    entity_rec: &'a str,
    from_ver: &'a str,
    to_ver: &'a str,
    v1_name: &'a str,
    v2_name: &'a str,
    fn_rename: &'a BTreeMap<String, String>,
}

impl VersionedRewriter<'_> {
    fn rewrite_name_ver(&self, name: &mut String, version: &mut Option<String>) {
        if name == self.entity_rec
            && let Some(v) = version.as_deref()
        {
            if v == self.from_ver {
                *name = self.v1_name.to_string();
                *version = None;
            } else if v == self.to_ver {
                *name = self.v2_name.to_string();
                *version = None;
            }
        }
    }
}

impl AstMutVisitor for VersionedRewriter<'_> {
    fn visit_type_expr_mut(&mut self, ty: &mut TypeExpr) {
        if let TypeExpr::Named { name, version, .. } = ty {
            self.rewrite_name_ver(name, version);
        }
        walk_type_expr_mut(self, ty);
    }

    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        match &mut expr.kind {
            ExprKind::Ident(s) => {
                if let Some(rep) = self.fn_rename.get(s) {
                    *s = rep.clone();
                }
            }
            ExprKind::RecordLit { name, version, .. }
            | ExprKind::RecordUpdate { name, version, .. } => {
                self.rewrite_name_ver(name, version);
            }
            _ => {}
        }
        walk_expr_mut(self, expr);
    }
}

/// Rewrites versioned type annotations (`Entity@v1` -> `v1_name`, `Entity@v2` -> `v2_name`).
pub fn rewrite_versioned_ty(
    ty: &mut TypeExpr,
    entity_rec: &str,
    from_ver: &str,
    to_ver: &str,
    v1_name: &str,
    v2_name: &str,
) {
    let empty = BTreeMap::new();
    VersionedRewriter {
        entity_rec,
        from_ver,
        to_ver,
        v1_name,
        v2_name,
        fn_rename: &empty,
    }
    .visit_type_expr_mut(ty);
}

/// Rewrites versioned record types/literals and optional function renames inside a block.
pub fn rewrite_versioned_block(
    blk: &mut Block,
    entity_rec: &str,
    from_ver: &str,
    to_ver: &str,
    v1_name: &str,
    v2_name: &str,
    fn_rename: &BTreeMap<String, String>,
) {
    VersionedRewriter {
        entity_rec,
        from_ver,
        to_ver,
        v1_name,
        v2_name,
        fn_rename,
    }
    .visit_block_mut(blk);
}

/// Rewrites versioned record types/literals and optional function renames inside an expression.
pub fn rewrite_versioned_expr(
    expr: &mut Expr,
    entity_rec: &str,
    from_ver: &str,
    to_ver: &str,
    v1_name: &str,
    v2_name: &str,
    fn_rename: &BTreeMap<String, String>,
) {
    VersionedRewriter {
        entity_rec,
        from_ver,
        to_ver,
        v1_name,
        v2_name,
        fn_rename,
    }
    .visit_expr_mut(expr);
}

#[derive(Clone, Debug)]
enum LensSymVal {
    Scalar(Expr),
    Record(String, BTreeMap<String, LensSymVal>),
    Tuple(Vec<LensSymVal>),
    OptionSome(Box<LensSymVal>),
    OptionNone,
}

fn lens_expr_not(e: Expr) -> Expr {
    Expr::new(
        ExprKind::Unary {
            op: UnOp::Not,
            expr: Box::new(e),
        },
        Span::default(),
    )
}

fn lens_expr_bin(op: BinOp, l: Expr, r: Expr) -> Expr {
    Expr::new(
        ExprKind::Binary {
            op,
            left: Box::new(l),
            right: Box::new(r),
        },
        Span::default(),
    )
}

fn lens_expr_bool(b: bool) -> Expr {
    Expr::new(ExprKind::Bool(b), Span::default())
}

fn lens_val_to_expr(v: &LensSymVal) -> Option<Expr> {
    match v {
        LensSymVal::Scalar(e) => Some(e.clone()),
        LensSymVal::OptionNone => Some(Expr::new(ExprKind::Ident("None".into()), Span::default())),
        LensSymVal::OptionSome(inner) => Some(Expr::new(
            ExprKind::Call {
                callee: Box::new(Expr::new(ExprKind::Ident("Some".into()), Span::default())),
                args: vec![CallArg {
                    name: None,
                    value: lens_val_to_expr(inner)?,
                }],
            },
            Span::default(),
        )),
        LensSymVal::Record(name, fields) => {
            let mut fs = Vec::with_capacity(fields.len());
            for (k, fv) in fields {
                fs.push((k.clone(), lens_val_to_expr(fv)?));
            }
            Some(Expr::new(
                ExprKind::RecordLit {
                    name: name.clone(),
                    version: None,
                    fields: fs,
                },
                Span::default(),
            ))
        }
        LensSymVal::Tuple(es) => {
            let mut out = Vec::with_capacity(es.len());
            for e in es {
                out.push(lens_val_to_expr(e)?);
            }
            Some(Expr::new(ExprKind::Tuple(out), Span::default()))
        }
    }
}

fn lens_eval_single_scalar(expr: &Expr, env: &BTreeMap<String, LensSymVal>) -> Option<Expr> {
    let mut bs = Vec::new();
    lens_eval_expr(expr, env, &[], &mut bs);
    if bs.len() == 1 && bs[0].0.is_empty() {
        lens_val_to_expr(&bs[0].1)
    } else {
        None
    }
}

fn lens_eval_block(
    blk: &Block,
    env: &BTreeMap<String, LensSymVal>,
    conds: &[Expr],
    out: &mut Vec<(Vec<Expr>, LensSymVal)>,
) {
    let mut cur_env = env.clone();
    for stmt in &blk.stmts {
        match stmt {
            Stmt::Let { name, value, .. } => {
                let mut bs = Vec::new();
                lens_eval_expr(value, &cur_env, conds, &mut bs);
                if bs.len() == 1 {
                    cur_env.insert(name.clone(), bs.pop().unwrap().1);
                } else {
                    return;
                }
            }
            Stmt::LetTuple { names, value, .. } => {
                let mut bs = Vec::new();
                lens_eval_expr(value, &cur_env, conds, &mut bs);
                if bs.len() == 1 {
                    if let LensSymVal::Tuple(es) = bs.pop().unwrap().1 {
                        for (nm, ev) in names.iter().zip(es.into_iter()) {
                            cur_env.insert(nm.clone(), ev);
                        }
                        continue;
                    }
                }
                return;
            }
            Stmt::LetRecord { fields, value, .. } => {
                let mut bs = Vec::new();
                lens_eval_expr(value, &cur_env, conds, &mut bs);
                if bs.len() == 1 {
                    if let LensSymVal::Record(_, fmap) = bs.pop().unwrap().1 {
                        for (fname, bname, _) in fields {
                            if bname == "_" {
                                continue;
                            }
                            if let Some(fv) = fmap.get(fname).cloned() {
                                cur_env.insert(bname.clone(), fv);
                            }
                        }
                        continue;
                    }
                }
                return;
            }
            Stmt::Return { value: Some(v), .. } => {
                lens_eval_expr(v, &cur_env, conds, out);
                return;
            }
            _ => {}
        }
    }
    if let Some(tail) = &blk.tail {
        lens_eval_expr(tail, &cur_env, conds, out);
    }
}

fn lens_eval_expr(
    expr: &Expr,
    env: &BTreeMap<String, LensSymVal>,
    conds: &[Expr],
    out: &mut Vec<(Vec<Expr>, LensSymVal)>,
) {
    match &expr.kind {
        ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Str(_) => {
            out.push((conds.to_vec(), LensSymVal::Scalar(expr.clone())));
        }
        ExprKind::Ident(s) => {
            if s == "None" {
                out.push((conds.to_vec(), LensSymVal::OptionNone));
            } else if let Some(v) = env.get(s) {
                out.push((conds.to_vec(), v.clone()));
            } else {
                out.push((conds.to_vec(), LensSymVal::Scalar(expr.clone())));
            }
        }
        ExprKind::Field { target, field } => {
            let mut tbs = Vec::new();
            lens_eval_expr(target, env, conds, &mut tbs);
            for (c, tv) in tbs {
                match tv {
                    LensSymVal::Record(_, fs) => {
                        if let Some(fv) = fs.get(field) {
                            out.push((c, fv.clone()));
                        }
                    }
                    LensSymVal::Scalar(te) => {
                        out.push((
                            c,
                            LensSymVal::Scalar(Expr::new(
                                ExprKind::Field {
                                    target: Box::new(te),
                                    field: field.clone(),
                                },
                                expr.span,
                            )),
                        ));
                    }
                    _ => {}
                }
            }
        }
        ExprKind::TupleIndex { target, index } => {
            let mut tbs = Vec::new();
            lens_eval_expr(target, env, conds, &mut tbs);
            for (c, tv) in tbs {
                if let LensSymVal::Tuple(es) = tv {
                    if let Some(ev) = es.get(*index) {
                        out.push((c, ev.clone()));
                    }
                }
            }
        }
        ExprKind::Unary { op, expr: inner } => {
            if let Some(ie) = lens_eval_single_scalar(inner, env) {
                out.push((
                    conds.to_vec(),
                    LensSymVal::Scalar(Expr::new(
                        ExprKind::Unary { op: *op, expr: Box::new(ie) },
                        expr.span,
                    )),
                ));
            }
        }
        ExprKind::Binary { op, left, right } => {
            if let (Some(le), Some(re)) = (
                lens_eval_single_scalar(left, env),
                lens_eval_single_scalar(right, env),
            ) {
                out.push((conds.to_vec(), LensSymVal::Scalar(lens_expr_bin(*op, le, re))));
            }
        }
        ExprKind::RecordLit { name, fields, .. } => {
            let mut cur_branches: Vec<(Vec<Expr>, BTreeMap<String, LensSymVal>)> =
                vec![(conds.to_vec(), BTreeMap::new())];
            for (fname, fexpr) in fields {
                let mut next = Vec::new();
                for (bc, bmap) in cur_branches {
                    let mut fbs = Vec::new();
                    lens_eval_expr(fexpr, env, &bc, &mut fbs);
                    for (fc, fv) in fbs {
                        let mut m = bmap.clone();
                        m.insert(fname.clone(), fv);
                        next.push((fc, m));
                    }
                }
                cur_branches = next;
            }
            for (bc, bmap) in cur_branches {
                out.push((bc, LensSymVal::Record(name.clone(), bmap)));
            }
        }
        ExprKind::Tuple(es) => {
            let mut cur_branches: Vec<(Vec<Expr>, Vec<LensSymVal>)> = vec![(conds.to_vec(), Vec::new())];
            for e in es {
                let mut next = Vec::new();
                for (bc, bvec) in cur_branches {
                    let mut ebs = Vec::new();
                    lens_eval_expr(e, env, &bc, &mut ebs);
                    for (ec, ev) in ebs {
                        let mut v = bvec.clone();
                        v.push(ev);
                        next.push((ec, v));
                    }
                }
                cur_branches = next;
            }
            for (bc, bvec) in cur_branches {
                out.push((bc, LensSymVal::Tuple(bvec)));
            }
        }
        ExprKind::Call { callee, args } => {
            if matches!(&callee.kind, ExprKind::Ident(s) if s == "Some") && args.len() == 1 {
                let mut abs = Vec::new();
                lens_eval_expr(&args[0].value, env, conds, &mut abs);
                for (c, av) in abs {
                    out.push((c, LensSymVal::OptionSome(Box::new(av))));
                }
            } else if let Some(ce) = lens_eval_single_scalar(callee, env) {
                let mut cargs = Vec::with_capacity(args.len());
                for a in args {
                    if let Some(av) = lens_eval_single_scalar(&a.value, env) {
                        cargs.push(CallArg { name: a.name.clone(), value: av });
                    } else {
                        return;
                    }
                }
                out.push((
                    conds.to_vec(),
                    LensSymVal::Scalar(Expr::new(
                        ExprKind::Call { callee: Box::new(ce), args: cargs },
                        expr.span,
                    )),
                ));
            }
        }
        ExprKind::Block(b) => lens_eval_block(b, env, conds, out),
        ExprKind::If { cond, then_block, else_branch } => {
            let Some(ce) = lens_eval_single_scalar(cond, env) else { return };
            let mut then_c = conds.to_vec();
            then_c.push(ce.clone());
            lens_eval_block(then_block, env, &then_c, out);
            if let Some(eb) = else_branch {
                let mut else_c = conds.to_vec();
                else_c.push(lens_expr_not(ce));
                lens_eval_expr(eb, env, &else_c, out);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            let mut sbs = Vec::new();
            lens_eval_expr(scrutinee, env, conds, &mut sbs);
            for (sc, sv) in sbs {
                let mut rem_conds = sc;
                for arm in arms {
                    let mut matched_env: Option<BTreeMap<String, LensSymVal>> = None;
                    for pat in &arm.patterns {
                        match (pat, &sv) {
                            (Pattern::Wildcard(_), _) => {
                                matched_env = Some(env.clone());
                                break;
                            }
                            (Pattern::Ident(nm, _), _) if nm == "None" => {
                                if matches!(sv, LensSymVal::OptionNone) {
                                    matched_env = Some(env.clone());
                                    break;
                                }
                            }
                            (Pattern::Ident(nm, _), _) => {
                                let mut m = env.clone();
                                m.insert(nm.clone(), sv.clone());
                                matched_env = Some(m);
                                break;
                            }
                            (Pattern::Variant { name, binding, .. }, LensSymVal::OptionSome(inner))
                                if name == "Some" =>
                            {
                                let mut m = env.clone();
                                if let Some(b) = binding {
                                    m.insert(b.clone(), (**inner).clone());
                                }
                                matched_env = Some(m);
                                break;
                            }
                            (Pattern::Variant { name, .. }, LensSymVal::OptionNone) if name == "None" => {
                                matched_env = Some(env.clone());
                                break;
                            }
                            _ => {}
                        }
                    }
                    let Some(arm_env) = matched_env else { continue };
                    if let Some(g) = &arm.guard {
                        let Some(ge) = lens_eval_single_scalar(g, &arm_env) else { return };
                        let mut hit_c = rem_conds.clone();
                        hit_c.push(ge.clone());
                        lens_eval_expr(&arm.body, &arm_env, &hit_c, out);
                        rem_conds.push(lens_expr_not(ge));
                    } else {
                        lens_eval_expr(&arm.body, &arm_env, &rem_conds, out);
                        break;
                    }
                }
            }
        }
        _ => {}
    }
}

fn lens_vals_eq_expr(a: &LensSymVal, b: &LensSymVal) -> Option<Expr> {
    match (a, b) {
        (LensSymVal::OptionNone, LensSymVal::OptionNone) => Some(lens_expr_bool(true)),
        (LensSymVal::OptionSome(_), LensSymVal::OptionNone)
        | (LensSymVal::OptionNone, LensSymVal::OptionSome(_)) => Some(lens_expr_bool(false)),
        (LensSymVal::OptionSome(x), LensSymVal::OptionSome(y)) => lens_vals_eq_expr(x, y),
        (LensSymVal::Scalar(x), LensSymVal::Scalar(y)) => {
            if x.kind == y.kind {
                Some(lens_expr_bool(true))
            } else {
                Some(lens_expr_bin(BinOp::Eq, x.clone(), y.clone()))
            }
        }
        (LensSymVal::Record(_, fa), LensSymVal::Record(_, fb)) => {
            let mut parts = Vec::new();
            for (k, va) in fa {
                let vb = fb.get(k)?;
                let eq = lens_vals_eq_expr(va, vb)?;
                if !matches!(eq.kind, ExprKind::Bool(true)) {
                    parts.push(eq);
                }
            }
            Some(lens_conjoin(parts))
        }
        _ => None,
    }
}

fn lens_conjoin(parts: Vec<Expr>) -> Expr {
    let mut it = parts.into_iter();
    let Some(first) = it.next() else {
        return lens_expr_bool(true);
    };
    it.fold(first, |acc, e| lens_expr_bin(BinOp::And, acc, e))
}

fn lens_implication(conds: Vec<Expr>, concl: Expr) -> Expr {
    if matches!(concl.kind, ExprKind::Bool(true)) {
        return lens_expr_bool(true);
    }
    if conds.is_empty() {
        return concl;
    }
    lens_expr_bin(BinOp::Or, lens_expr_not(lens_conjoin(conds)), concl)
}

fn lens_make_record_sym(param_name: &str, rec: &RecordDecl) -> LensSymVal {
    let mut fields = BTreeMap::new();
    for f in &rec.fields {
        if f.is_ghost {
            continue;
        }
        fields.insert(
            f.name.clone(),
            LensSymVal::Scalar(Expr::new(
                ExprKind::Field {
                    target: Box::new(Expr::new(ExprKind::Ident(param_name.into()), Span::default())),
                    field: f.name.clone(),
                },
                Span::default(),
            )),
        );
    }
    LensSymVal::Record(rec.name.clone(), fields)
}

fn lens_make_bool_theorem(fn_name: &str, params: Vec<ParamDecl>, body_expr: Expr) -> FnDecl {
    FnDecl {
        attrs: Vec::new(),
        is_pub: true,
        is_pub_pkg: false,
        is_pure: true,
        is_async: false,
        is_test: false,
        is_unsafe: false,
        is_comptime: false,
        is_ghost: false,
        name: fn_name.into(),
        type_params: Vec::new(),
        type_param_bounds: BTreeMap::new(),
        type_param_where: BTreeMap::new(),
        params,
        ret_ty: Some(TypeExpr::Named {
            name: "Bool".into(),
            version: None,
            args: Vec::new(),
            span: Span::default(),
        }),
        effects: Vec::new(),
        requires: Vec::new(),
        ensures: vec![Expr::new(ExprKind::Ident("result".into()), Span::default())],
        decreases: Vec::new(),
        body: Block {
            stmts: Vec::new(),
            tail: Some(Box::new(body_expr)),
            span: Span::default(),
        },
        span: Span::default(),
    }
}

/// Beta-reduces pure `@evolve.migration` lenses (`up`, `down`, optional `reup`) into scalar
/// Z3-verifiable `Bool ensures result` theorem functions suitable for `taut_verify::check_program`.
pub fn synthesize_lens_law_theorems(
    rec1: &RecordDecl,
    rec2: &RecordDecl,
    up_fn: &FnDecl,
    down_fn: &FnDecl,
    reup_fn: Option<&FnDecl>,
    retained_fields: &[String],
) -> Option<Vec<FnDecl>> {
    let old_param_name = up_fn.params.first()?.name.as_str();
    let old_sym = lens_make_record_sym("old", rec1);
    let mut up_env = BTreeMap::new();
    up_env.insert(old_param_name.to_string(), old_sym.clone());

    let mut up_branches = Vec::new();
    lens_eval_block(&up_fn.body, &up_env, &[], &mut up_branches);
    if up_branches.is_empty() {
        return None;
    }

    let up_returns_tuple = matches!(up_fn.ret_ty, Some(TypeExpr::Tuple(ref ts, _)) if ts.len() == 2);
    let mut rt_clauses = Vec::new();
    let mut reup_clauses = Vec::new();

    for (up_conds, up_val) in &up_branches {
        let (v2_val, arch_opt) = if up_returns_tuple {
            match up_val {
                LensSymVal::Tuple(es) if es.len() == 2 => (es[0].clone(), Some(es[1].clone())),
                _ => return None,
            }
        } else {
            (up_val.clone(), None)
        };

        let mut dn_env = BTreeMap::new();
        dn_env.insert(down_fn.params.first()?.name.clone(), v2_val.clone());
        if let (Some(ap), Some(av)) = (down_fn.params.get(1), &arch_opt) {
            dn_env.insert(ap.name.clone(), av.clone());
        }
        let mut dn_branches = Vec::new();
        lens_eval_block(&down_fn.body, &dn_env, up_conds, &mut dn_branches);
        if dn_branches.is_empty() {
            return None;
        }
        for (dn_conds, back_val) in dn_branches {
            let eq = lens_vals_eq_expr(&back_val, &old_sym)?;
            rt_clauses.push(lens_implication(dn_conds.clone(), eq));

            if let Some(rf) = reup_fn {
                let mut re_args = vec![back_val];
                if let LensSymVal::Record(_, ref v2fs) = v2_val {
                    for rfld in retained_fields {
                        if let Some(rv) = v2fs.get(rfld) {
                            re_args.push(rv.clone());
                        }
                    }
                }
                if let Some(av) = &arch_opt {
                    if rf.params.len() == re_args.len() + 1 {
                        re_args.push(av.clone());
                    }
                }
                if rf.params.len() == re_args.len() {
                    let mut re_env = BTreeMap::new();
                    for (p, av) in rf.params.iter().zip(re_args.into_iter()) {
                        re_env.insert(p.name.clone(), av);
                    }
                    let mut re_branches = Vec::new();
                    lens_eval_block(&rf.body, &re_env, &dn_conds, &mut re_branches);
                    if re_branches.is_empty() {
                        return None;
                    }
                    let re_tup = matches!(rf.ret_ty, Some(TypeExpr::Tuple(ref ts, _)) if ts.len() == 2);
                    for (re_conds, re_val_raw) in re_branches {
                        let re_v2 = if re_tup {
                            match re_val_raw {
                                LensSymVal::Tuple(es) if !es.is_empty() => es[0].clone(),
                                _ => return None,
                            }
                        } else {
                            re_val_raw
                        };
                        let eq2 = lens_vals_eq_expr(&re_v2, &v2_val)?;
                        reup_clauses.push(lens_implication(re_conds, eq2));
                    }
                }
            }
        }
    }

    let old_param = ParamDecl {
        is_inout: false,
        is_comptime: false,
        is_variadic: false,
        name: "old".into(),
        ty: TypeExpr::Named {
            name: rec1.name.clone(),
            version: None,
            args: Vec::new(),
            span: Span::default(),
        },
        predicate: None,
        default: None,
        span: Span::default(),
    };
    let mut out = vec![lens_make_bool_theorem(
        "__ev_check_roundtrip",
        vec![old_param.clone()],
        lens_conjoin(rt_clauses),
    )];
    if reup_fn.is_some() && !reup_clauses.is_empty() {
        out.push(lens_make_bool_theorem(
            "__ev_check_reup",
            vec![old_param],
            lens_conjoin(reup_clauses),
        ));
    }
    let _ = rec2;
    Some(out)
}
