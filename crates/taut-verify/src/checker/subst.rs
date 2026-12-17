use super::*;

pub(super) fn is_lock_acquire_expr(expr: &Expr) -> bool {
    if let ExprKind::Call { callee, .. } = &expr.kind {
        match &callee.kind {
            ExprKind::Ident(n) => n == "mutex_lock",
            ExprKind::Field { field, .. } => field == "lock",
            _ => false,
        }
    } else {
        false
    }
}

pub(super) fn is_lock_release_expr(expr: &Expr) -> bool {
    if let ExprKind::Call { callee, .. } = &expr.kind {
        match &callee.kind {
            ExprKind::Ident(n) => n == "mutex_unlock",
            ExprKind::Field { field, .. } => field == "unlock",
            _ => false,
        }
    } else {
        false
    }
}

pub(crate) fn type_head_name(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Named { name, .. } => name.clone(),
        TypeExpr::Dyn { interface, .. } => format!("dyn {}", interface),
        TypeExpr::Tuple(_, _) => "Tuple".into(),
        TypeExpr::Fn { .. } => "Fn".into(),
        TypeExpr::Array { .. } => "Array".into(),
    }
}

pub(crate) fn subst_type_expr(ty: &TypeExpr, subst: &BTreeMap<String, TypeExpr>) -> TypeExpr {
    taut_syntax::subst_type_expr(ty, subst)
}

struct SelfSubstituter<'a>(&'a BTreeMap<String, TypeExpr>);

impl AstMutVisitor for SelfSubstituter<'_> {
    fn visit_type_expr_mut(&mut self, ty: &mut TypeExpr) {
        *ty = subst_type_expr(ty, self.0);
    }

    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        match &mut expr.kind {
            ExprKind::Ident(s) => {
                if let Some(rep) = self.0.get(s.as_str()) {
                    *s = type_head_name(rep);
                }
            }
            ExprKind::RecordLit { name, .. } | ExprKind::RecordUpdate { name, .. } => {
                if let Some(rep) = self.0.get(name.as_str()) {
                    *name = type_head_name(rep);
                }
            }
            _ => {}
        }
        walk_expr_mut(self, expr);
    }
}

pub(super) fn subst_expr_self(expr: &Expr, subst: &BTreeMap<String, TypeExpr>) -> Expr {
    let mut out = expr.clone();
    SelfSubstituter(subst).visit_expr_mut(&mut out);
    out
}

pub(super) fn subst_block_self(blk: &Block, subst: &BTreeMap<String, TypeExpr>) -> Block {
    let mut out = blk.clone();
    SelfSubstituter(subst).visit_block_mut(&mut out);
    out
}

pub(super) fn subst_fn_with_assoc(
    f: &FnDecl,
    self_ty: &TypeExpr,
    assoc_bindings: &[(String, TypeExpr)],
) -> FnDecl {
    let mut subst = BTreeMap::new();
    subst.insert("Self".into(), self_ty.clone());
    let tname = type_head_name(self_ty);
    for (aname, aty) in assoc_bindings {
        subst.insert(format!("Self.{aname}"), aty.clone());
        subst.insert(format!("{tname}.{aname}"), aty.clone());
    }
    let mut out = f.clone();
    for p in &mut out.params {
        p.ty = subst_type_expr(&p.ty, &subst);
    }
    if let Some(rt) = &out.ret_ty {
        out.ret_ty = Some(subst_type_expr(rt, &subst));
    }
    out.body = subst_block_self(&out.body, &subst);
    out
}

pub(crate) fn subst_fn_self(f: &FnDecl, self_ty: &TypeExpr) -> FnDecl {
    subst_fn_with_assoc(f, self_ty, &[])
}

pub(super) fn iface_method_to_fn_decl_with_assoc(
    m: &InterfaceMethodDecl,
    self_ty: &TypeExpr,
    assoc_bindings: &[(String, TypeExpr)],
) -> FnDecl {
    let f = FnDecl {
        attrs: m.attrs.clone(),
        is_pub: true,
        is_pub_pkg: false,
        is_pure: m.is_pure,
        is_async: m.is_async,
        is_test: false,
        is_unsafe: false,
        is_comptime: false,
        is_ghost: false,
        name: m.name.clone(),
        type_params: m.type_params.clone(),
        type_param_bounds: m.type_param_bounds.clone(),
        type_param_where: m.type_param_where.clone(),
        params: m.params.clone(),
        ret_ty: m.ret_ty.clone(),
        effects: Vec::new(),
        requires: m.requires.clone(),
        ensures: m.ensures.clone(),
        decreases: Vec::new(),
        body: m.default_body.clone().unwrap_or(Block {
            stmts: vec![],
            tail: None,
            span: m.span,
        }),
        span: m.span,
    };
    subst_fn_with_assoc(&f, self_ty, assoc_bindings)
}

pub(super) fn iface_method_to_fn_decl(m: &InterfaceMethodDecl, self_ty: &TypeExpr) -> FnDecl {
    iface_method_to_fn_decl_with_assoc(m, self_ty, &[])
}

pub(super) fn extract_must_use_attr(attrs: &[Attr]) -> Option<Option<String>> {
    let a = attrs.iter().find(|a| a.name == "must_use")?;
    let msg = a.args.iter().find_map(|arg| match &arg.value.kind {
        ExprKind::Str(s) => Some(s.clone()),
        _ => None,
    });
    Some(msg)
}
