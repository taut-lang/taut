use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{
    BinOp, Block, CallArg, Expr, ExprKind, ForBinding, LambdaParam, MatchArm, Pattern, Stmt,
    TypeAliasDecl, TypeExpr, UnOp, instantiate_type_expr, resolve_type_args,
};
use crate::span::Span;

/// Instantiates the base type of a `TypeAliasDecl` using positional, keyword-named, and default arguments
/// (e.g. `Matrix[4, 8]` -> `Tensor2D[Float32]`, `Matrix[4, 8, DType = Float16]` -> `Tensor2D[Float16]`).
pub fn instantiate_alias_base(ta: &TypeAliasDecl, raw_args: &[TypeExpr]) -> TypeExpr {
    if ta.type_params.is_empty() {
        return ta.base.clone();
    }
    let (bindings, _) = resolve_type_args(
        &ta.type_params,
        &ta.type_param_defaults,
        ta.variadic_param.as_deref(),
        raw_args,
    );
    instantiate_type_expr(&ta.base, &bindings)
}

fn type_arg_to_const_expr(arg: &TypeExpr) -> Option<Expr> {
    if let TypeExpr::Named { name, version, args: inner, span } = arg {
        if version.is_none() && inner.is_empty() {
            if let Ok(iv) = name.parse::<i64>() {
                return Some(Expr { kind: ExprKind::Int(iv), span: *span, id: Default::default() });
            } else if let Ok(fv) = name.parse::<f64>() {
                return Some(Expr { kind: ExprKind::Float(fv), span: *span, id: Default::default() });
            } else if !name.is_empty() {
                return Some(Expr { kind: ExprKind::Ident(name.clone()), span: *span, id: Default::default() });
            }
        }
    }
    None
}

/// Instantiates const/value parameters & variadic dimension packs (`...Shape Int`) on a parameterized
/// refinement `TypeAliasDecl` (e.g. `Matrix[4, 8, DType = Float16]`, `Tensor[1, 1, 2, 3, 4]`).
/// Returns `None` if `ta` has no predicate OR if capture-avoiding alpha-renaming encounters an
/// ambiguous colliding local binder in direct call/generic-instantiation callee position (fail-closed).
pub fn instantiate_alias_predicate(ta: &TypeAliasDecl, args: &[TypeExpr]) -> Option<Expr> {
    let pred = ta.predicate.as_ref()?;
    if ta.type_params.is_empty() {
        return Some(pred.clone());
    }
    let (bindings, variadic_pack) = resolve_type_args(
        &ta.type_params,
        &ta.type_param_defaults,
        ta.variadic_param.as_deref(),
        args,
    );
    let mut const_map: BTreeMap<String, Expr> = BTreeMap::new();
    let mut type_map: BTreeMap<String, TypeExpr> = BTreeMap::new();
    for (tp, arg) in &bindings {
        let is_identity = matches!(
            arg,
            TypeExpr::Named { name, version: None, args: inner, .. } if inner.is_empty() && name == tp
        );
        if is_identity {
            continue;
        }
        type_map.insert(tp.clone(), arg.clone());
        if let Some(ce) = type_arg_to_const_expr(arg) {
            const_map.insert(tp.clone(), ce);
        }
    }
    let mut out = pred.clone();
    if let Some(vp) = &ta.variadic_param {
        let pack_exprs: Vec<Expr> = variadic_pack
            .iter()
            .filter_map(type_arg_to_const_expr)
            .collect();
        out = subst_variadic_pack_in_expr(&out, vp, &pack_exprs);
    }
    if const_map.is_empty() && type_map.is_empty() {
        Some(out)
    } else {
        subst_const_idents_in_expr(&out, &const_map, &type_map)
    }
}

fn subst_variadic_pack_in_expr(expr: &Expr, pack_name: &str, pack: &[Expr]) -> Expr {
    let sp = expr.span;
    match &expr.kind {
        // `len(Shape)` -> constant rank `Int(pack.len())`
        ExprKind::Call { callee, args }
            if args.len() == 1
                && matches!(&callee.kind, ExprKind::Ident(f) if f == "len")
                && matches!(&args[0].value.kind, ExprKind::Ident(s) if s == pack_name) =>
        {
            Expr { kind: ExprKind::Int(pack.len() as i64), span: sp, id: Default::default() }
        }
        // `prod(Shape)` -> folded integer product (or symbolic `d0 * d1 * ...` product!)
        ExprKind::Call { callee, args }
            if args.len() == 1
                && matches!(&callee.kind, ExprKind::Ident(f) if f == "prod")
                && matches!(&args[0].value.kind, ExprKind::Ident(s) if s == pack_name) =>
        {
            if pack.is_empty() {
                return Expr { kind: ExprKind::Int(1), span: sp, id: Default::default() };
            }
            let all_ints: Option<i64> = pack.iter().try_fold(1i64, |acc, e| match e.kind {
                ExprKind::Int(n) => acc.checked_mul(n),
                _ => None,
            });
            if let Some(p) = all_ints {
                return Expr { kind: ExprKind::Int(p), span: sp, id: Default::default() };
            }
            let mut acc = pack[0].clone();
            for item in &pack[1..] {
                acc = Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Mul,
                        left: Box::new(acc),
                        right: Box::new(item.clone()),
                    },
                    span: sp,
                    id: Default::default(),
                };
            }
            acc
        }
        // `init_prod(Shape)` -> product of all dims except last (batch/leading dims)
        ExprKind::Call { callee, args }
            if args.len() == 1
                && matches!(&callee.kind, ExprKind::Ident(f) if f == "init_prod")
                && matches!(&args[0].value.kind, ExprKind::Ident(s) if s == pack_name) =>
        {
            if pack.len() <= 1 {
                return Expr { kind: ExprKind::Int(1), span: sp, id: Default::default() };
            }
            let init = &pack[..pack.len() - 1];
            if let Some(p) = init.iter().try_fold(1i64, |acc, e| match e.kind {
                ExprKind::Int(n) => acc.checked_mul(n),
                _ => None,
            }) {
                return Expr { kind: ExprKind::Int(p), span: sp, id: Default::default() };
            }
            let mut acc = init[0].clone();
            for item in &init[1..] {
                acc = Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Mul,
                        left: Box::new(acc),
                        right: Box::new(item.clone()),
                    },
                    span: sp,
                    id: Default::default(),
                };
            }
            acc
        }
        // `Shape[i]` with constant index (supports negative Python/PyTorch-style indexing `Shape[-1]`, `Shape[-2]`)
        ExprKind::Index { target, index }
            if matches!(&target.kind, ExprKind::Ident(s) if s == pack_name) =>
        {
            let idx_opt = match &index.kind {
                ExprKind::Int(n) => Some(*n),
                ExprKind::Unary { op: UnOp::Neg, expr: inner } => match inner.kind {
                    ExprKind::Int(n) => Some(-n),
                    _ => None,
                },
                _ => None,
            };
            if let Some(idx) = idx_opt {
                let resolved = if idx < 0 { (pack.len() as i64) + idx } else { idx };
                if resolved >= 0 && (resolved as usize) < pack.len() {
                    return pack[resolved as usize].clone();
                }
            }
            expr.clone()
        }
        // `Shape` as a list literal `[d0, d1, ...]`
        ExprKind::Ident(s) if s == pack_name => Expr {
            kind: ExprKind::List(pack.to_vec()),
            span: sp,
            id: Default::default(),
        },
        ExprKind::Binary { op, left, right } => Expr {
            kind: ExprKind::Binary {
                op: *op,
                left: Box::new(subst_variadic_pack_in_expr(left, pack_name, pack)),
                right: Box::new(subst_variadic_pack_in_expr(right, pack_name, pack)),
            },
            span: sp,
            id: Default::default(),
        },
        ExprKind::Unary { op, expr: e } => Expr {
            kind: ExprKind::Unary {
                op: *op,
                expr: Box::new(subst_variadic_pack_in_expr(e, pack_name, pack)),
            },
            span: sp,
            id: Default::default(),
        },
        ExprKind::Call { callee, args } => Expr {
            kind: ExprKind::Call {
                callee: Box::new(subst_variadic_pack_in_expr(callee, pack_name, pack)),
                args: args
                    .iter()
                    .map(|a| CallArg {
                        name: a.name.clone(),
                        value: subst_variadic_pack_in_expr(&a.value, pack_name, pack),
                    })
                    .collect(),
            },
            span: sp,
            id: Default::default(),
        },
        ExprKind::Field { target, field } => Expr {
            kind: ExprKind::Field {
                target: Box::new(subst_variadic_pack_in_expr(target, pack_name, pack)),
                field: field.clone(),
            },
            span: sp,
            id: Default::default(),
        },
        ExprKind::Index { target, index } => Expr {
            kind: ExprKind::Index {
                target: Box::new(subst_variadic_pack_in_expr(target, pack_name, pack)),
                index: Box::new(subst_variadic_pack_in_expr(index, pack_name, pack)),
            },
            span: sp,
            id: Default::default(),
        },
        _ => expr.clone(),
    }
}

struct AlphaCtx {
    used_idents: BTreeSet<String>,
    counter: usize,
}

impl AlphaCtx {
    fn new(
        root: &Expr,
        map: &BTreeMap<String, Expr>,
        type_map: &BTreeMap<String, TypeExpr>,
    ) -> Self {
        let mut used_idents = BTreeSet::new();
        collect_all_idents_expr(root, &mut used_idents);
        for (k, v) in map {
            used_idents.insert(k.clone());
            collect_all_idents_expr(v, &mut used_idents);
        }
        for (k, t) in type_map {
            used_idents.insert(k.clone());
            collect_all_idents_type_expr(t, &mut used_idents);
        }
        Self { used_idents, counter: 0 }
    }

    fn fresh_alpha(&mut self, base: &str) -> String {
        loop {
            let cand = format!("__taut_alpha_{}_{}", base, self.counter);
            self.counter += 1;
            if self.used_idents.insert(cand.clone()) {
                return cand;
            }
        }
    }
}

#[derive(Clone)]
struct SubstState {
    map: BTreeMap<String, Expr>,
    /// Full resolved generic `TypeExpr` bindings (preserving `@version` qualifiers and compound
    /// types like `Order@v1` or `Option[Int]` in `TypeExpr` positions).
    type_map: BTreeMap<String, TypeExpr>,
    /// Active alpha-renamings of local binders (`old_name -> fresh_name`), used to:
    /// 1. fail closed (`None`) if an alpha-renamed binder appears directly in `Call.callee` or
    ///    `GenericInst.expr` position (avoiding untyped local-callable vs free-function guessing),
    /// 2. keep dependent/generic `TypeExpr` occurrences (`At[k]`, `foo[k]`, etc.) in sync, and
    /// 3. avoid rewriting global `Pattern::ConstRange` constants via local alpha-renamings.
    alpha_renames: BTreeMap<String, String>,
}

impl SubstState {
    fn new(map: &BTreeMap<String, Expr>, type_map: &BTreeMap<String, TypeExpr>) -> Self {
        Self { map: map.clone(), type_map: type_map.clone(), alpha_renames: BTreeMap::new() }
    }

    fn rhs_free_idents(&self) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        let bound = BTreeSet::new();
        for v in self.map.values() {
            collect_free_idents_expr(v, &bound, &mut out);
        }
        for ty in self.type_map.values() {
            collect_all_idents_type_expr(ty, &mut out);
        }
        out
    }

    fn bind_one(&mut self, name: &str, span: Span, ctx: &mut AlphaCtx) -> String {
        if name == "_" {
            return "_".to_string();
        }
        self.map.remove(name);
        self.type_map.remove(name);
        self.alpha_renames.remove(name);
        let rhs_free = self.rhs_free_idents();
        if rhs_free.contains(name) {
            let fresh = ctx.fresh_alpha(name);
            self.map.insert(
                name.to_string(),
                Expr { kind: ExprKind::Ident(fresh.clone()), span, id: Default::default() },
            );
            self.alpha_renames.insert(name.to_string(), fresh.clone());
            fresh
        } else {
            name.to_string()
        }
    }

    fn bind_positional(&mut self, names: &[String], span: Span, ctx: &mut AlphaCtx) -> Vec<String> {
        for name in names {
            if name != "_" {
                self.map.remove(name.as_str());
                self.type_map.remove(name.as_str());
                self.alpha_renames.remove(name.as_str());
            }
        }
        let rhs_free = self.rhs_free_idents();
        let mut out = Vec::with_capacity(names.len());
        for name in names {
            if name == "_" {
                out.push("_".to_string());
            } else if rhs_free.contains(name.as_str()) {
                let fresh = ctx.fresh_alpha(name);
                self.map.insert(
                    name.clone(),
                    Expr { kind: ExprKind::Ident(fresh.clone()), span, id: Default::default() },
                );
                self.alpha_renames.insert(name.clone(), fresh.clone());
                out.push(fresh);
            } else {
                out.push(name.clone());
            }
        }
        out
    }

    fn bind_dedup_map(
        &mut self,
        names: &[String],
        span: Span,
        ctx: &mut AlphaCtx,
    ) -> BTreeMap<String, String> {
        for name in names {
            if name != "_" {
                self.map.remove(name.as_str());
                self.type_map.remove(name.as_str());
                self.alpha_renames.remove(name.as_str());
            }
        }
        let rhs_free = self.rhs_free_idents();
        let mut renames = BTreeMap::new();
        for name in names {
            if name == "_" || renames.contains_key(name) {
                continue;
            }
            if rhs_free.contains(name.as_str()) {
                let fresh = ctx.fresh_alpha(name);
                self.map.insert(
                    name.clone(),
                    Expr { kind: ExprKind::Ident(fresh.clone()), span, id: Default::default() },
                );
                self.alpha_renames.insert(name.clone(), fresh.clone());
                renames.insert(name.clone(), fresh);
            }
        }
        renames
    }
}

fn subst_type_expr_const(
    ty: &TypeExpr,
    map: &BTreeMap<String, Expr>,
    type_map: &BTreeMap<String, TypeExpr>,
) -> Option<TypeExpr> {
    if map.is_empty() && type_map.is_empty() {
        return Some(ty.clone());
    }
    if let Some((key, val)) = ty.as_named_arg() {
        return Some(TypeExpr::named_arg(
            key.to_string(),
            subst_type_expr_const(val, map, type_map)?,
            ty.span(),
        ));
    }
    match ty {
        TypeExpr::Named { name, version, args, span } => {
            if let Some(bound_ty) = type_map.get(name) {
                if !args.is_empty() || version.is_some() {
                    return None;
                }
                return Some(bound_ty.clone());
            }
            if let Some(rep) = map.get(name) {
                if !args.is_empty() || version.is_some() {
                    return None;
                }
                let new_name = match &rep.kind {
                    ExprKind::Ident(s) => s.clone(),
                    ExprKind::Int(n) => n.to_string(),
                    ExprKind::Unary { op: UnOp::Neg, expr: inner }
                        if matches!(inner.kind, ExprKind::Int(_)) =>
                    {
                        let ExprKind::Int(n) = inner.kind else { unreachable!() };
                        format!("-{}", n)
                    }
                    _ => return None,
                };
                return Some(TypeExpr::Named {
                    name: new_name,
                    version: None,
                    args: Vec::new(),
                    span: *span,
                });
            }
            let mut new_args = Vec::with_capacity(args.len());
            for a in args {
                new_args.push(subst_type_expr_const(a, map, type_map)?);
            }
            Some(TypeExpr::Named {
                name: name.clone(),
                version: version.clone(),
                args: new_args,
                span: *span,
            })
        }
        TypeExpr::Dyn { interface, args, span } => {
            if map.contains_key(interface) || type_map.contains_key(interface) {
                return None;
            }
            let mut new_args = Vec::with_capacity(args.len());
            for a in args {
                new_args.push(subst_type_expr_const(a, map, type_map)?);
            }
            Some(TypeExpr::Dyn {
                interface: interface.clone(),
                args: new_args,
                span: *span,
            })
        }
        TypeExpr::Tuple(ts, span) => {
            let mut out = Vec::with_capacity(ts.len());
            for t in ts {
                out.push(subst_type_expr_const(t, map, type_map)?);
            }
            Some(TypeExpr::Tuple(out, *span))
        }
        TypeExpr::Fn { params, ret, effects, contract, span } => {
            let mut new_params = Vec::with_capacity(params.len());
            for p in params {
                new_params.push(subst_type_expr_const(p, map, type_map)?);
            }
            let new_ret = match ret {
                Some(r) => Some(Box::new(subst_type_expr_const(r, map, type_map)?)),
                None => None,
            };
            Some(TypeExpr::Fn {
                params: new_params,
                ret: new_ret,
                effects: effects.clone(),
                contract: contract.clone(),
                span: *span,
            })
        }
        TypeExpr::Array { elem, len, span } => Some(TypeExpr::Array {
            elem: Box::new(subst_type_expr_const(elem, map, type_map)?),
            len: *len,
            span: *span,
        }),
    }
}

fn collect_all_idents_type_expr(ty: &TypeExpr, out: &mut BTreeSet<String>) {
    if let Some((_, val)) = ty.as_named_arg() {
        collect_all_idents_type_expr(val, out);
        return;
    }
    match ty {
        TypeExpr::Named { name, args, .. } => {
            out.insert(name.clone());
            for a in args {
                collect_all_idents_type_expr(a, out);
            }
        }
        TypeExpr::Dyn { interface, args, .. } => {
            out.insert(interface.clone());
            for a in args {
                collect_all_idents_type_expr(a, out);
            }
        }
        TypeExpr::Tuple(ts, _) => {
            for t in ts {
                collect_all_idents_type_expr(t, out);
            }
        }
        TypeExpr::Fn { params, ret, .. } => {
            for p in params {
                collect_all_idents_type_expr(p, out);
            }
            if let Some(r) = ret {
                collect_all_idents_type_expr(r, out);
            }
        }
        TypeExpr::Array { elem, .. } => collect_all_idents_type_expr(elem, out),
    }
}

fn collect_all_idents_pattern(pat: &Pattern, out: &mut BTreeSet<String>) {
    match pat {
        Pattern::Ident(s, _) => {
            out.insert(s.clone());
        }
        Pattern::Variant { name, binding, .. } => {
            out.insert(name.clone());
            if let Some(b) = binding {
                out.insert(b.clone());
            }
        }
        Pattern::VariantMulti { name, patterns, .. } => {
            out.insert(name.clone());
            for p in patterns {
                collect_all_idents_pattern(p, out);
            }
        }
        Pattern::Tuple(ps, _) => {
            for p in ps {
                collect_all_idents_pattern(p, out);
            }
        }
        Pattern::Record { name, fields, .. } => {
            out.insert(name.clone());
            for (fname, p) in fields {
                out.insert(fname.clone());
                collect_all_idents_pattern(p, out);
            }
        }
        Pattern::ConstRange { start_const, end_const, .. } => {
            if let Some(s) = start_const {
                out.insert(s.clone());
            }
            if let Some(e) = end_const {
                out.insert(e.clone());
            }
        }
        Pattern::Bind { name, pat, .. } => {
            out.insert(name.clone());
            collect_all_idents_pattern(pat, out);
        }
        Pattern::Wildcard(_)
        | Pattern::Int(_, _)
        | Pattern::Bool(_, _)
        | Pattern::Str(_, _)
        | Pattern::Range { .. } => {}
    }
}

fn collect_all_idents_block(b: &Block, out: &mut BTreeSet<String>) {
    for s in &b.stmts {
        collect_all_idents_stmt(s, out);
    }
    if let Some(t) = &b.tail {
        collect_all_idents_expr(t, out);
    }
}

fn collect_all_idents_stmt(s: &Stmt, out: &mut BTreeSet<String>) {
    match s {
        Stmt::Let { name, ty, value, .. } => {
            out.insert(name.clone());
            if let Some(t) = ty {
                collect_all_idents_type_expr(t, out);
            }
            collect_all_idents_expr(value, out);
        }
        Stmt::LetTuple { names, ty, value, .. } => {
            for n in names {
                out.insert(n.clone());
            }
            if let Some(t) = ty {
                collect_all_idents_type_expr(t, out);
            }
            collect_all_idents_expr(value, out);
        }
        Stmt::LetRecord { ty, fields, value, .. } => {
            for (_, b, _) in fields {
                out.insert(b.clone());
            }
            collect_all_idents_type_expr(ty, out);
            collect_all_idents_expr(value, out);
        }
        Stmt::Assign { target, value, .. } => {
            collect_all_idents_expr(target, out);
            collect_all_idents_expr(value, out);
        }
        Stmt::Return { value, .. } => {
            if let Some(e) = value {
                collect_all_idents_expr(e, out);
            }
        }
        Stmt::Assert { cond, proof, .. } => {
            collect_all_idents_expr(cond, out);
            if let Some(p) = proof {
                collect_all_idents_block(p, out);
            }
        }
        Stmt::Phase { target, body, .. } => {
            out.insert(target.clone());
            collect_all_idents_block(body, out);
        }
        Stmt::While { cond, invariants, decreases, body, .. } => {
            collect_all_idents_expr(cond, out);
            for inv in invariants {
                collect_all_idents_expr(inv, out);
            }
            if let Some(d) = decreases {
                collect_all_idents_expr(d, out);
            }
            collect_all_idents_block(body, out);
        }
        Stmt::For { binding, iter, step, invariants, decreases, body, .. } => {
            match binding {
                ForBinding::Ident(v) => {
                    out.insert(v.clone());
                }
                ForBinding::Tuple(vs) => {
                    for v in vs {
                        out.insert(v.clone());
                    }
                }
            }
            collect_all_idents_expr(iter, out);
            if let Some(st) = step {
                collect_all_idents_expr(st, out);
            }
            for inv in invariants {
                collect_all_idents_expr(inv, out);
            }
            if let Some(d) = decreases {
                collect_all_idents_expr(d, out);
            }
            collect_all_idents_block(body, out);
        }
        Stmt::Break { value, .. } => {
            if let Some(e) = value {
                collect_all_idents_expr(e, out);
            }
        }
        Stmt::Continue { .. } => {}
        Stmt::Defer { body, .. } | Stmt::Ghost { body, .. } => collect_all_idents_block(body, out),
        Stmt::Expr { expr, .. } => collect_all_idents_expr(expr, out),
    }
}

fn collect_all_idents_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    match &expr.kind {
        ExprKind::Ident(s) => {
            out.insert(s.clone());
        }
        ExprKind::Binary { left, right, .. } | ExprKind::Range { start: left, end: right } => {
            collect_all_idents_expr(left, out);
            collect_all_idents_expr(right, out);
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Old(e)
        | ExprKind::Try(e)
        | ExprKind::Await(e)
        | ExprKind::TupleIndex { target: e, .. }
        | ExprKind::ArrayRepeat { value: e, .. } => collect_all_idents_expr(e, out),
        ExprKind::Cast { expr: e, ty, .. } | ExprKind::TryCast { expr: e, ty, .. } => {
            collect_all_idents_expr(e, out);
            collect_all_idents_type_expr(ty, out);
        }
        ExprKind::GenericInst { expr: e, type_args } => {
            collect_all_idents_expr(e, out);
            for ta in type_args {
                collect_all_idents_type_expr(ta, out);
            }
        }
        ExprKind::Field { target, field } => {
            collect_all_idents_expr(target, out);
            out.insert(field.clone());
        }
        ExprKind::Index { target, index } => {
            collect_all_idents_expr(target, out);
            collect_all_idents_expr(index, out);
        }
        ExprKind::Call { callee, args } => {
            collect_all_idents_expr(callee, out);
            for a in args {
                collect_all_idents_expr(&a.value, out);
            }
        }
        ExprKind::List(es) | ExprKind::Tuple(es) | ExprKind::MacroCall { args: es, .. } => {
            for e in es {
                collect_all_idents_expr(e, out);
            }
        }
        ExprKind::RecordLit { name, fields, .. } => {
            out.insert(name.clone());
            for (_, v) in fields {
                collect_all_idents_expr(v, out);
            }
        }
        ExprKind::RecordUpdate { name, base, fields, .. } => {
            out.insert(name.clone());
            collect_all_idents_expr(base, out);
            for (_, v) in fields {
                collect_all_idents_expr(v, out);
            }
        }
        ExprKind::If { cond, then_block, else_branch }
        | ExprKind::ComptimeIf { cond, then_block, else_branch } => {
            collect_all_idents_expr(cond, out);
            collect_all_idents_block(then_block, out);
            if let Some(eb) = else_branch {
                collect_all_idents_expr(eb, out);
            }
        }
        ExprKind::Block(b)
        | ExprKind::Wrapping(b)
        | ExprKind::Unsafe(b)
        | ExprKind::Comptime(b)
        | ExprKind::QuoteExpr(b) => collect_all_idents_block(b, out),
        ExprKind::ComptimeFor { binding, iter, body } => {
            out.insert(binding.clone());
            collect_all_idents_expr(iter, out);
            collect_all_idents_block(body, out);
        }
        ExprKind::Lambda { params, ret_ty, body } => {
            for p in params {
                out.insert(p.name.clone());
                if let Some(t) = &p.ty {
                    collect_all_idents_type_expr(t, out);
                }
            }
            if let Some(rt) = ret_ty {
                collect_all_idents_type_expr(rt, out);
            }
            collect_all_idents_expr(body, out);
        }
        ExprKind::Quantifier { var, var_ty, triggers, lo, hi, body, .. } => {
            out.insert(var.clone());
            if let Some(vt) = var_ty {
                collect_all_idents_type_expr(vt, out);
            }
            collect_all_idents_expr(lo, out);
            collect_all_idents_expr(hi, out);
            for t in triggers {
                collect_all_idents_expr(t, out);
            }
            collect_all_idents_expr(body, out);
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_all_idents_expr(scrutinee, out);
            for arm in arms {
                for p in &arm.patterns {
                    collect_all_idents_pattern(p, out);
                }
                if let Some(g) = &arm.guard {
                    collect_all_idents_expr(g, out);
                }
                collect_all_idents_expr(&arm.body, out);
            }
        }
        ExprKind::MatchPred { scrutinee, patterns } => {
            collect_all_idents_expr(scrutinee, out);
            for p in patterns {
                collect_all_idents_pattern(p, out);
            }
        }
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::CStr(_)
        | ExprKind::ByteStr(_)
        | ExprKind::UnitValue { .. }
        | ExprKind::QuoteItems(_)
        | ExprKind::QuoteMatchArms(_) => {}
    }
}

fn collect_pattern_binders_plain(pat: &Pattern, bound: &mut BTreeSet<String>) {
    match pat {
        Pattern::Ident(s, _) if s != "_" => {
            bound.insert(s.clone());
        }
        Pattern::Variant { binding: Some(b), .. } if b != "_" => {
            bound.insert(b.clone());
        }
        Pattern::VariantMulti { patterns, .. } | Pattern::Tuple(patterns, _) => {
            for p in patterns {
                collect_pattern_binders_plain(p, bound);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                collect_pattern_binders_plain(p, bound);
            }
        }
        Pattern::Bind { name, pat, .. } => {
            if name != "_" {
                bound.insert(name.clone());
            }
            collect_pattern_binders_plain(pat, bound);
        }
        _ => {}
    }
}

fn collect_free_idents_block(b: &Block, bound: &BTreeSet<String>, out: &mut BTreeSet<String>) {
    let mut local = bound.clone();
    for s in &b.stmts {
        match s {
            Stmt::Let { name, value, .. } => {
                collect_free_idents_expr(value, &local, out);
                if name != "_" {
                    local.insert(name.clone());
                }
            }
            Stmt::LetTuple { names, value, .. } => {
                collect_free_idents_expr(value, &local, out);
                for n in names {
                    if n != "_" {
                        local.insert(n.clone());
                    }
                }
            }
            Stmt::LetRecord { fields, value, .. } => {
                collect_free_idents_expr(value, &local, out);
                for (_, b, _) in fields {
                    if b != "_" {
                        local.insert(b.clone());
                    }
                }
            }
            Stmt::Assign { target, value, .. } => {
                collect_free_idents_expr(target, &local, out);
                collect_free_idents_expr(value, &local, out);
            }
            Stmt::Return { value, .. } => {
                if let Some(e) = value {
                    collect_free_idents_expr(e, &local, out);
                }
            }
            Stmt::Assert { cond, proof, .. } => {
                collect_free_idents_expr(cond, &local, out);
                if let Some(p) = proof {
                    collect_free_idents_block(p, &local, out);
                }
            }
            Stmt::Phase { target, body, .. } => {
                if !local.contains(target) {
                    out.insert(target.clone());
                }
                collect_free_idents_block(body, &local, out);
            }
            Stmt::While { cond, invariants, decreases, body, .. } => {
                collect_free_idents_expr(cond, &local, out);
                for inv in invariants {
                    collect_free_idents_expr(inv, &local, out);
                }
                if let Some(d) = decreases {
                    collect_free_idents_expr(d, &local, out);
                }
                collect_free_idents_block(body, &local, out);
            }
            Stmt::For { binding, iter, step, invariants, decreases, body, .. } => {
                collect_free_idents_expr(iter, &local, out);
                if let Some(st) = step {
                    collect_free_idents_expr(st, &local, out);
                }
                let mut f_bound = local.clone();
                match binding {
                    ForBinding::Ident(v) if v != "_" => {
                        f_bound.insert(v.clone());
                    }
                    ForBinding::Tuple(vs) => {
                        for v in vs {
                            if v != "_" {
                                f_bound.insert(v.clone());
                            }
                        }
                    }
                    _ => {}
                }
                for inv in invariants {
                    collect_free_idents_expr(inv, &f_bound, out);
                }
                if let Some(d) = decreases {
                    collect_free_idents_expr(d, &f_bound, out);
                }
                collect_free_idents_block(body, &f_bound, out);
            }
            Stmt::Break { value, .. } => {
                if let Some(e) = value {
                    collect_free_idents_expr(e, &local, out);
                }
            }
            Stmt::Continue { .. } => {}
            Stmt::Defer { body, .. } | Stmt::Ghost { body, .. } => {
                collect_free_idents_block(body, &local, out);
            }
            Stmt::Expr { expr, .. } => collect_free_idents_expr(expr, &local, out),
        }
    }
    if let Some(t) = &b.tail {
        collect_free_idents_expr(t, &local, out);
    }
}

fn collect_free_idents_expr(expr: &Expr, bound: &BTreeSet<String>, out: &mut BTreeSet<String>) {
    match &expr.kind {
        ExprKind::Ident(s) => {
            if !bound.contains(s) {
                out.insert(s.clone());
            }
        }
        ExprKind::Binary { left, right, .. } | ExprKind::Range { start: left, end: right } => {
            collect_free_idents_expr(left, bound, out);
            collect_free_idents_expr(right, bound, out);
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::Old(e)
        | ExprKind::Try(e)
        | ExprKind::Await(e)
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. }
        | ExprKind::GenericInst { expr: e, .. }
        | ExprKind::ArrayRepeat { value: e, .. }
        | ExprKind::MatchPred { scrutinee: e, .. } => collect_free_idents_expr(e, bound, out),
        ExprKind::Index { target, index } => {
            collect_free_idents_expr(target, bound, out);
            collect_free_idents_expr(index, bound, out);
        }
        ExprKind::Call { callee, args } => {
            collect_free_idents_expr(callee, bound, out);
            for a in args {
                collect_free_idents_expr(&a.value, bound, out);
            }
        }
        ExprKind::List(es) | ExprKind::Tuple(es) | ExprKind::MacroCall { args: es, .. } => {
            for e in es {
                collect_free_idents_expr(e, bound, out);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                collect_free_idents_expr(v, bound, out);
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            collect_free_idents_expr(base, bound, out);
            for (_, v) in fields {
                collect_free_idents_expr(v, bound, out);
            }
        }
        ExprKind::If { cond, then_block, else_branch }
        | ExprKind::ComptimeIf { cond, then_block, else_branch } => {
            collect_free_idents_expr(cond, bound, out);
            collect_free_idents_block(then_block, bound, out);
            if let Some(eb) = else_branch {
                collect_free_idents_expr(eb, bound, out);
            }
        }
        ExprKind::Block(b)
        | ExprKind::Wrapping(b)
        | ExprKind::Unsafe(b)
        | ExprKind::Comptime(b) => collect_free_idents_block(b, bound, out),
        ExprKind::ComptimeFor { binding, iter, body } => {
            collect_free_idents_expr(iter, bound, out);
            let mut inner = bound.clone();
            if binding != "_" {
                inner.insert(binding.clone());
            }
            collect_free_idents_block(body, &inner, out);
        }
        ExprKind::Lambda { params, body, .. } => {
            let mut inner = bound.clone();
            for p in params {
                if p.name != "_" {
                    inner.insert(p.name.clone());
                }
            }
            collect_free_idents_expr(body, &inner, out);
        }
        ExprKind::Quantifier { var, triggers, lo, hi, body, .. } => {
            collect_free_idents_expr(lo, bound, out);
            collect_free_idents_expr(hi, bound, out);
            let mut inner = bound.clone();
            if var != "_" {
                inner.insert(var.clone());
            }
            for t in triggers {
                collect_free_idents_expr(t, &inner, out);
            }
            collect_free_idents_expr(body, &inner, out);
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_free_idents_expr(scrutinee, bound, out);
            for arm in arms {
                let mut inner = bound.clone();
                for p in &arm.patterns {
                    collect_pattern_binders_plain(p, &mut inner);
                }
                if let Some(g) = &arm.guard {
                    collect_free_idents_expr(g, &inner, out);
                }
                collect_free_idents_expr(&arm.body, &inner, out);
            }
        }
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::CStr(_)
        | ExprKind::ByteStr(_)
        | ExprKind::UnitValue { .. }
        | ExprKind::QuoteExpr(_)
        | ExprKind::QuoteItems(_)
        | ExprKind::QuoteMatchArms(_) => {}
    }
}

fn collect_arm_binder_names(pat: &Pattern, out: &mut Vec<String>) {
    let mut push_b = |name: &str| {
        if name != "_" && !out.iter().any(|n| n == name) {
            out.push(name.to_string());
        }
    };
    match pat {
        Pattern::Ident(v, _) => push_b(v),
        Pattern::Variant { binding: Some(b), .. } => push_b(b),
        Pattern::Tuple(patterns, _) | Pattern::VariantMulti { patterns, .. } => {
            for p in patterns {
                collect_arm_binder_names(p, out);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                collect_arm_binder_names(p, out);
            }
        }
        Pattern::Bind { name, pat, .. } => {
            push_b(name);
            collect_arm_binder_names(pat, out);
        }
        _ => {}
    }
}

fn rewrite_pattern_with_renames_and_consts(
    pat: &Pattern,
    renames: &BTreeMap<String, String>,
    outer: &SubstState,
) -> Pattern {
    match pat {
        Pattern::Ident(v, sp) => {
            Pattern::Ident(renames.get(v).cloned().unwrap_or_else(|| v.clone()), *sp)
        }
        Pattern::Variant { name, binding, span } => Pattern::Variant {
            name: name.clone(),
            binding: binding
                .as_ref()
                .map(|b| renames.get(b).cloned().unwrap_or_else(|| b.clone())),
            span: *span,
        },
        Pattern::VariantMulti { name, patterns, span } => Pattern::VariantMulti {
            name: name.clone(),
            patterns: patterns
                .iter()
                .map(|p| rewrite_pattern_with_renames_and_consts(p, renames, outer))
                .collect(),
            span: *span,
        },
        Pattern::Tuple(ps, sp) => Pattern::Tuple(
            ps.iter()
                .map(|p| rewrite_pattern_with_renames_and_consts(p, renames, outer))
                .collect(),
            *sp,
        ),
        Pattern::Record { name, fields, has_rest, span } => Pattern::Record {
            name: name.clone(),
            fields: fields
                .iter()
                .map(|(f, p)| (f.clone(), rewrite_pattern_with_renames_and_consts(p, renames, outer)))
                .collect(),
            has_rest: *has_rest,
            span: *span,
        },
        Pattern::Bind { name, pat, span } => Pattern::Bind {
            name: renames.get(name).cloned().unwrap_or_else(|| name.clone()),
            pat: Box::new(rewrite_pattern_with_renames_and_consts(pat, renames, outer)),
            span: *span,
        },
        Pattern::ConstRange { start_const, start_int, end_const, end_int, inclusive, span } => {
            let subst_bound = |c: &Option<String>, iv: Option<i64>| -> (Option<String>, Option<i64>) {
                if let Some(name) = c
                    && !outer.alpha_renames.contains_key(name)
                    && let Some(rep) = outer.map.get(name)
                {
                    match &rep.kind {
                        ExprKind::Int(n) => return (None, Some(*n)),
                        ExprKind::Ident(s) => return (Some(s.clone()), None),
                        _ => {}
                    }
                }
                (c.clone(), iv)
            };
            let (sc, si) = subst_bound(start_const, *start_int);
            let (ec, ei) = subst_bound(end_const, *end_int);
            Pattern::ConstRange {
                start_const: sc,
                start_int: si,
                end_const: ec,
                end_int: ei,
                inclusive: *inclusive,
                span: *span,
            }
        }
        Pattern::Wildcard(sp) => Pattern::Wildcard(*sp),
        Pattern::Int(v, sp) => Pattern::Int(*v, *sp),
        Pattern::Bool(v, sp) => Pattern::Bool(*v, *sp),
        Pattern::Str(s, sp) => Pattern::Str(s.clone(), *sp),
        Pattern::Range { start, end, inclusive, span } => Pattern::Range {
            start: *start,
            end: *end,
            inclusive: *inclusive,
            span: *span,
        },
    }
}

/// Capture-avoiding substitution of const/value parameter identifiers in an expression.
/// Alpha-renames any lexical binder (`let`, `let (a, b)`, `for`, `forall`/`exists`, `lambda`,
/// `match` pattern binders, `comptime for`) whose name would otherwise capture a free identifier
/// introduced by `map`, keeping dependent `TypeExpr` occurrences in sync and failing closed
/// (`None`) if an alpha-renamed local binder appears directly in callee/generic-inst position.
fn subst_const_idents_in_expr(
    expr: &Expr,
    map: &BTreeMap<String, Expr>,
    type_map: &BTreeMap<String, TypeExpr>,
) -> Option<Expr> {
    if map.is_empty() && type_map.is_empty() {
        return Some(expr.clone());
    }
    let mut ctx = AlphaCtx::new(expr, map, type_map);
    let state = SubstState::new(map, type_map);
    subst_expr(expr, &state, &mut ctx)
}

fn subst_expr(expr: &Expr, state: &SubstState, ctx: &mut AlphaCtx) -> Option<Expr> {
    if state.map.is_empty() && state.type_map.is_empty() {
        return Some(expr.clone());
    }
    let kind = match &expr.kind {
        ExprKind::Ident(s) => {
            if let Some(rep) = state.map.get(s) {
                return Some(rep.clone());
            }
            if state.type_map.contains_key(s) {
                return None;
            }
            expr.kind.clone()
        }
        ExprKind::Binary { op, left, right } => ExprKind::Binary {
            op: *op,
            left: Box::new(subst_expr(left, state, ctx)?),
            right: Box::new(subst_expr(right, state, ctx)?),
        },
        ExprKind::Unary { op, expr: e } => ExprKind::Unary {
            op: *op,
            expr: Box::new(subst_expr(e, state, ctx)?),
        },
        ExprKind::Call { callee, args } => {
            // Fail closed when an alpha-renamed local binder appears directly as a call target:
            // without type resolution, we cannot soundly distinguish a local callable value from
            // a same-named free function.
            if matches!(&callee.kind, ExprKind::Ident(s) if state.alpha_renames.contains_key(s)) {
                return None;
            }
            let new_callee = subst_expr(callee, state, ctx)?;
            let mut new_args = Vec::with_capacity(args.len());
            for a in args {
                new_args.push(CallArg {
                    name: a.name.clone(),
                    value: subst_expr(&a.value, state, ctx)?,
                });
            }
            ExprKind::Call { callee: Box::new(new_callee), args: new_args }
        }
        ExprKind::GenericInst { expr: e, type_args } => {
            if matches!(&e.kind, ExprKind::Ident(s) if state.alpha_renames.contains_key(s)) {
                return None;
            }
            let mut new_type_args = Vec::with_capacity(type_args.len());
            for ta in type_args {
                new_type_args.push(subst_type_expr_const(ta, &state.map, &state.type_map)?);
            }
            ExprKind::GenericInst {
                expr: Box::new(subst_expr(e, state, ctx)?),
                type_args: new_type_args,
            }
        }
        ExprKind::Field { target, field } => ExprKind::Field {
            target: Box::new(subst_expr(target, state, ctx)?),
            field: field.clone(),
        },
        ExprKind::Index { target, index } => ExprKind::Index {
            target: Box::new(subst_expr(target, state, ctx)?),
            index: Box::new(subst_expr(index, state, ctx)?),
        },
        ExprKind::Cast { expr: e, ty, mode } => ExprKind::Cast {
            expr: Box::new(subst_expr(e, state, ctx)?),
            ty: subst_type_expr_const(ty, &state.map, &state.type_map)?,
            mode: *mode,
        },
        ExprKind::TryCast { expr: e, ty, returns_option } => ExprKind::TryCast {
            expr: Box::new(subst_expr(e, state, ctx)?),
            ty: subst_type_expr_const(ty, &state.map, &state.type_map)?,
            returns_option: *returns_option,
        },
        ExprKind::MatchPred { scrutinee, patterns } => {
            let ns = Box::new(subst_expr(scrutinee, state, ctx)?);
            let empty_renames = BTreeMap::new();
            let nps: Vec<Pattern> = patterns
                .iter()
                .map(|p| rewrite_pattern_with_renames_and_consts(p, &empty_renames, state))
                .collect();
            ExprKind::MatchPred {
                scrutinee: ns,
                patterns: nps,
            }
        }
        ExprKind::Old(e) => ExprKind::Old(Box::new(subst_expr(e, state, ctx)?)),
        ExprKind::Try(e) => ExprKind::Try(Box::new(subst_expr(e, state, ctx)?)),
        ExprKind::Await(e) => ExprKind::Await(Box::new(subst_expr(e, state, ctx)?)),
        ExprKind::TupleIndex { target, index } => ExprKind::TupleIndex {
            target: Box::new(subst_expr(target, state, ctx)?),
            index: *index,
        },
        ExprKind::Range { start, end } => ExprKind::Range {
            start: Box::new(subst_expr(start, state, ctx)?),
            end: Box::new(subst_expr(end, state, ctx)?),
        },
        ExprKind::List(es) => {
            let mut out = Vec::with_capacity(es.len());
            for e in es {
                out.push(subst_expr(e, state, ctx)?);
            }
            ExprKind::List(out)
        }
        ExprKind::Tuple(es) => {
            let mut out = Vec::with_capacity(es.len());
            for e in es {
                out.push(subst_expr(e, state, ctx)?);
            }
            ExprKind::Tuple(out)
        }
        ExprKind::ArrayRepeat { value, len } => ExprKind::ArrayRepeat {
            value: Box::new(subst_expr(value, state, ctx)?),
            len: *len,
        },
        ExprKind::RecordLit { name, version, fields } => {
            let mut out = Vec::with_capacity(fields.len());
            for (k, v) in fields {
                out.push((k.clone(), subst_expr(v, state, ctx)?));
            }
            ExprKind::RecordLit { name: name.clone(), version: version.clone(), fields: out }
        }
        ExprKind::RecordUpdate { name, version, base, fields } => {
            let new_base = Box::new(subst_expr(base, state, ctx)?);
            let mut out = Vec::with_capacity(fields.len());
            for (k, v) in fields {
                out.push((k.clone(), subst_expr(v, state, ctx)?));
            }
            ExprKind::RecordUpdate {
                name: name.clone(),
                version: version.clone(),
                base: new_base,
                fields: out,
            }
        }
        ExprKind::MacroCall { name, args } => {
            let mut out = Vec::with_capacity(args.len());
            for a in args {
                out.push(subst_expr(a, state, ctx)?);
            }
            ExprKind::MacroCall { name: name.clone(), args: out }
        }
        ExprKind::If { cond, then_block, else_branch } => ExprKind::If {
            cond: Box::new(subst_expr(cond, state, ctx)?),
            then_block: subst_block(then_block, state, ctx)?,
            else_branch: match else_branch {
                Some(eb) => Some(Box::new(subst_expr(eb, state, ctx)?)),
                None => None,
            },
        },
        ExprKind::ComptimeIf { cond, then_block, else_branch } => ExprKind::ComptimeIf {
            cond: Box::new(subst_expr(cond, state, ctx)?),
            then_block: subst_block(then_block, state, ctx)?,
            else_branch: match else_branch {
                Some(eb) => Some(Box::new(subst_expr(eb, state, ctx)?)),
                None => None,
            },
        },
        ExprKind::Block(b) => ExprKind::Block(subst_block(b, state, ctx)?),
        ExprKind::Wrapping(b) => ExprKind::Wrapping(subst_block(b, state, ctx)?),
        ExprKind::Unsafe(b) => ExprKind::Unsafe(subst_block(b, state, ctx)?),
        ExprKind::Comptime(b) => ExprKind::Comptime(subst_block(b, state, ctx)?),
        ExprKind::ComptimeFor { binding, iter, body } => {
            let niter = subst_expr(iter, state, ctx)?;
            let mut cf_state = state.clone();
            let new_binding = cf_state.bind_one(binding, expr.span, ctx);
            ExprKind::ComptimeFor {
                binding: new_binding,
                iter: Box::new(niter),
                body: subst_block(body, &cf_state, ctx)?,
            }
        }
        ExprKind::Lambda { params, ret_ty, body } => {
            let raw_names: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
            let mut l_state = state.clone();
            let new_names = l_state.bind_positional(&raw_names, expr.span, ctx);
            let mut new_params = Vec::with_capacity(params.len());
            for (p, name) in params.iter().zip(new_names) {
                let nty = match &p.ty {
                    Some(t) => Some(subst_type_expr_const(t, &state.map, &state.type_map)?),
                    None => None,
                };
                new_params.push(LambdaParam { is_inout: p.is_inout, name, ty: nty, span: p.span });
            }
            let new_ret_ty = match ret_ty {
                Some(t) => Some(subst_type_expr_const(t, &state.map, &state.type_map)?),
                None => None,
            };
            ExprKind::Lambda {
                params: new_params,
                ret_ty: new_ret_ty,
                body: Box::new(subst_expr(body, &l_state, ctx)?),
            }
        }
        ExprKind::Quantifier { is_forall, var, var_ty, triggers, lo, hi, body } => {
            let nlo = subst_expr(lo, state, ctx)?;
            let nhi = subst_expr(hi, state, ctx)?;
            let new_var_ty = match var_ty.as_deref() {
                Some(t) => Some(Box::new(subst_type_expr_const(t, &state.map, &state.type_map)?)),
                None => None,
            };
            let mut q_state = state.clone();
            let new_var = q_state.bind_one(var, expr.span, ctx);
            let mut new_triggers = Vec::with_capacity(triggers.len());
            for t in triggers {
                new_triggers.push(subst_expr(t, &q_state, ctx)?);
            }
            ExprKind::Quantifier {
                is_forall: *is_forall,
                var: new_var,
                var_ty: new_var_ty,
                triggers: new_triggers,
                lo: Box::new(nlo),
                hi: Box::new(nhi),
                body: Box::new(subst_expr(body, &q_state, ctx)?),
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            let nscrut = subst_expr(scrutinee, state, ctx)?;
            let mut new_arms = Vec::with_capacity(arms.len());
            for arm in arms {
                let mut binders = Vec::new();
                for p in &arm.patterns {
                    collect_arm_binder_names(p, &mut binders);
                }
                let mut arm_state = state.clone();
                let renames = arm_state.bind_dedup_map(&binders, arm.span, ctx);
                let new_guard = match &arm.guard {
                    Some(g) => Some(subst_expr(g, &arm_state, ctx)?),
                    None => None,
                };
                new_arms.push(MatchArm {
                    patterns: arm
                        .patterns
                        .iter()
                        .map(|p| rewrite_pattern_with_renames_and_consts(p, &renames, state))
                        .collect(),
                    guard: new_guard,
                    body: subst_expr(&arm.body, &arm_state, ctx)?,
                    span: arm.span,
                });
            }
            ExprKind::Match { scrutinee: Box::new(nscrut), arms: new_arms }
        }
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::CStr(_)
        | ExprKind::ByteStr(_)
        | ExprKind::UnitValue { .. }
        | ExprKind::QuoteExpr(_)
        | ExprKind::QuoteItems(_)
        | ExprKind::QuoteMatchArms(_) => expr.kind.clone(),
    };
    Some(Expr { kind, span: expr.span, id: Default::default() })
}

fn subst_block(b: &Block, state: &SubstState, ctx: &mut AlphaCtx) -> Option<Block> {
    let mut inner = state.clone();
    let mut stmts = Vec::with_capacity(b.stmts.len());
    for s in &b.stmts {
        let ns = match s {
            Stmt::Let { name, ty, value, is_mut, span } => {
                let nty = match ty {
                    Some(t) => Some(subst_type_expr_const(t, &inner.map, &inner.type_map)?),
                    None => None,
                };
                let nv = subst_expr(value, &inner, ctx)?;
                let new_name = inner.bind_one(name, *span, ctx);
                Stmt::Let { name: new_name, ty: nty, value: nv, is_mut: *is_mut, span: *span }
            }
            Stmt::LetTuple { names, ty, value, is_mut, span } => {
                let nty = match ty {
                    Some(t) => Some(subst_type_expr_const(t, &inner.map, &inner.type_map)?),
                    None => None,
                };
                let nv = subst_expr(value, &inner, ctx)?;
                let new_names = inner.bind_positional(names, *span, ctx);
                Stmt::LetTuple { names: new_names, ty: nty, value: nv, is_mut: *is_mut, span: *span }
            }
            Stmt::LetRecord { ty, fields, has_rest, value, is_mut, span } => {
                let nty = subst_type_expr_const(ty, &inner.map, &inner.type_map)?;
                let nv = subst_expr(value, &inner, ctx)?;
                let orig_binds: Vec<String> = fields.iter().map(|(_, b, _)| b.clone()).collect();
                let new_binds = inner.bind_positional(&orig_binds, *span, ctx);
                let new_fields = fields
                    .iter()
                    .zip(new_binds)
                    .map(|((f, _, fsp), nb)| (f.clone(), nb, *fsp))
                    .collect();
                Stmt::LetRecord {
                    ty: nty,
                    fields: new_fields,
                    has_rest: *has_rest,
                    value: nv,
                    is_mut: *is_mut,
                    span: *span,
                }
            }
            Stmt::Assign { id, target, op, value, span } => Stmt::Assign {
                id: *id,
                target: subst_expr(target, &inner, ctx)?,
                op: *op,
                value: subst_expr(value, &inner, ctx)?,
                span: *span,
            },
            Stmt::Return { value, span } => Stmt::Return {
                value: match value {
                    Some(e) => Some(subst_expr(e, &inner, ctx)?),
                    None => None,
                },
                span: *span,
            },
            Stmt::Assert { cond, proof, span } => Stmt::Assert {
                cond: subst_expr(cond, &inner, ctx)?,
                proof: match proof {
                    Some(p) => Some(subst_block(p, &inner, ctx)?),
                    None => None,
                },
                span: *span,
            },
            Stmt::Phase { target, body, span } => {
                let new_target = match inner.map.get(target) {
                    Some(Expr { kind: ExprKind::Ident(nt), .. }) => nt.clone(),
                    _ => target.clone(),
                };
                Stmt::Phase {
                    target: new_target,
                    body: subst_block(body, &inner, ctx)?,
                    span: *span,
                }
            }
            Stmt::While { label, cond, invariants, decreases, body, span } => {
                let ncond = subst_expr(cond, &inner, ctx)?;
                let mut ninvs = Vec::with_capacity(invariants.len());
                for inv in invariants {
                    ninvs.push(subst_expr(inv, &inner, ctx)?);
                }
                let ndec = match decreases {
                    Some(e) => Some(Box::new(subst_expr(e, &inner, ctx)?)),
                    None => None,
                };
                Stmt::While {
                    label: label.clone(),
                    cond: ncond,
                    invariants: ninvs,
                    decreases: ndec,
                    body: subst_block(body, &inner, ctx)?,
                    span: *span,
                }
            }
            Stmt::For { label, binding, iter, step, invariants, decreases, body, span } => {
                let niter = subst_expr(iter, &inner, ctx)?;
                let nstep = match step {
                    Some(e) => Some(Box::new(subst_expr(e, &inner, ctx)?)),
                    None => None,
                };
                let mut f_inner = inner.clone();
                let new_binding = match binding {
                    ForBinding::Ident(v) => ForBinding::Ident(f_inner.bind_one(v, *span, ctx)),
                    ForBinding::Tuple(vs) => {
                        ForBinding::Tuple(f_inner.bind_positional(vs, *span, ctx))
                    }
                };
                let mut ninvs = Vec::with_capacity(invariants.len());
                for inv in invariants {
                    ninvs.push(subst_expr(inv, &f_inner, ctx)?);
                }
                let ndec = match decreases {
                    Some(e) => Some(Box::new(subst_expr(e, &f_inner, ctx)?)),
                    None => None,
                };
                Stmt::For {
                    label: label.clone(),
                    binding: new_binding,
                    iter: niter,
                    step: nstep,
                    invariants: ninvs,
                    decreases: ndec,
                    body: subst_block(body, &f_inner, ctx)?,
                    span: *span,
                }
            }
            Stmt::Break { label, value, span } => Stmt::Break {
                label: label.clone(),
                value: match value {
                    Some(e) => Some(Box::new(subst_expr(e, &inner, ctx)?)),
                    None => None,
                },
                span: *span,
            },
            Stmt::Continue { label, span } => {
                Stmt::Continue { label: label.clone(), span: *span }
            }
            Stmt::Defer { body, span } => {
                Stmt::Defer { body: subst_block(body, &inner, ctx)?, span: *span }
            }
            Stmt::Ghost { body, proof_steps, span } => Stmt::Ghost {
                body: subst_block(body, &inner, ctx)?,
                proof_steps: proof_steps.clone(),
                span: *span,
            },
            Stmt::Expr { expr, is_discard, span } => Stmt::Expr {
                expr: subst_expr(expr, &inner, ctx)?,
                is_discard: *is_discard,
                span: *span,
            },
        };
        stmts.push(ns);
    }
    let tail = match &b.tail {
        Some(t) => Some(Box::new(subst_expr(t, &inner, ctx)?)),
        None => None,
    };
    Some(Block { stmts, tail, span: b.span })
}
