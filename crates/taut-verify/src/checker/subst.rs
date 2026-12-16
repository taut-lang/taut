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

pub(super) fn type_head_name(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Named { name, .. } => name.clone(),
        TypeExpr::Dyn { interface, .. } => format!("dyn {}", interface),
        TypeExpr::Tuple(_, _) => "Tuple".into(),
        TypeExpr::Fn { .. } => "Fn".into(),
        TypeExpr::Array { .. } => "Array".into(),
    }
}

pub(super) fn subst_type_expr(ty: &TypeExpr, subst: &BTreeMap<String, TypeExpr>) -> TypeExpr {
    match ty {
        TypeExpr::Named {
            name,
            version,
            args,
            span,
        } => {
            if args.is_empty() {
                if let Some(rep) = subst.get(name) {
                    return rep.clone();
                }
                if let Some((head, assoc)) = name.split_once('.') {
                    if let Some(TypeExpr::Named {
                        name: hname,
                        args: hargs,
                        ..
                    }) = subst.get(head)
                    {
                        if hargs.is_empty() {
                            return TypeExpr::Named {
                                name: format!("{hname}.{assoc}"),
                                version: None,
                                args: Vec::new(),
                                span: *span,
                            };
                        }
                    }
                }
            }
            TypeExpr::Named {
                name: name.clone(),
                version: version.clone(),
                args: args.iter().map(|a| subst_type_expr(a, subst)).collect(),
                span: *span,
            }
        }
        TypeExpr::Dyn {
            interface,
            args,
            span,
        } => TypeExpr::Dyn {
            interface: interface.clone(),
            args: args.iter().map(|a| subst_type_expr(a, subst)).collect(),
            span: *span,
        },
        TypeExpr::Tuple(es, span) => TypeExpr::Tuple(
            es.iter().map(|e| subst_type_expr(e, subst)).collect(),
            *span,
        ),
        TypeExpr::Fn { params, ret, effects, contract, span } => TypeExpr::Fn {
            params: params.iter().map(|p| subst_type_expr(p, subst)).collect(),
            ret: ret.as_ref().map(|r| Box::new(subst_type_expr(r, subst))),
            effects: effects.clone(),
            contract: contract.clone(),
            span: *span,
        },
        TypeExpr::Array { elem, len, span } => TypeExpr::Array {
            elem: Box::new(subst_type_expr(elem, subst)),
            len: *len,
            span: *span,
        },
    }
}

pub(super) fn subst_expr_self(expr: &Expr, subst: &BTreeMap<String, TypeExpr>) -> Expr {
    let sp = expr.span;
    let kind = match &expr.kind {
        ExprKind::Ident(s) => {
            if let Some(rep) = subst.get(s) {
                ExprKind::Ident(type_head_name(rep))
            } else {
                ExprKind::Ident(s.clone())
            }
        }
        ExprKind::RecordLit { name, version, fields } => {
            let new_name = subst
                .get(name)
                .map(type_head_name)
                .unwrap_or_else(|| name.clone());
            ExprKind::RecordLit {
                name: new_name,
                version: version.clone(),
                fields: fields
                    .iter()
                    .map(|(k, v)| (k.clone(), subst_expr_self(v, subst)))
                    .collect(),
            }
        }
        ExprKind::RecordUpdate { name, base, fields, version } => {
            let new_name = subst
                .get(name)
                .map(type_head_name)
                .unwrap_or_else(|| name.clone());
            ExprKind::RecordUpdate {
                name: new_name,
                base: Box::new(subst_expr_self(base, subst)),
                fields: fields
                    .iter()
                    .map(|(k, v)| (k.clone(), subst_expr_self(v, subst)))
                    .collect(),
                version: version.clone(),
            }
        }
        ExprKind::Field { target, field } => ExprKind::Field {
            target: Box::new(subst_expr_self(target, subst)),
            field: field.clone(),
        },
        ExprKind::GenericInst { expr: inner, type_args } => ExprKind::GenericInst {
            expr: Box::new(subst_expr_self(inner, subst)),
            type_args: type_args.iter().map(|t| subst_type_expr(t, subst)).collect(),
        },
        ExprKind::Call { callee, args } => ExprKind::Call {
            callee: Box::new(subst_expr_self(callee, subst)),
            args: args
                .iter()
                .map(|a| CallArg {
                    name: a.name.clone(),
                    value: subst_expr_self(&a.value, subst),
                })
                .collect(),
        },
        ExprKind::Binary { op, left, right } => ExprKind::Binary {
            op: *op,
            left: Box::new(subst_expr_self(left, subst)),
            right: Box::new(subst_expr_self(right, subst)),
        },
        ExprKind::Unary { op, expr: inner } => ExprKind::Unary {
            op: *op,
            expr: Box::new(subst_expr_self(inner, subst)),
        },
        ExprKind::Index { target, index } => ExprKind::Index {
            target: Box::new(subst_expr_self(target, subst)),
            index: Box::new(subst_expr_self(index, subst)),
        },
        ExprKind::Tuple(es) => ExprKind::Tuple(es.iter().map(|e| subst_expr_self(e, subst)).collect()),
        ExprKind::TupleIndex { target, index } => ExprKind::TupleIndex {
            target: Box::new(subst_expr_self(target, subst)),
            index: *index,
        },
        ExprKind::List(es) => ExprKind::List(es.iter().map(|e| subst_expr_self(e, subst)).collect()),
        ExprKind::ArrayRepeat { value, len } => ExprKind::ArrayRepeat {
            value: Box::new(subst_expr_self(value, subst)),
            len: *len,
        },
        ExprKind::Cast { expr: inner, ty, mode } => ExprKind::Cast {
            expr: Box::new(subst_expr_self(inner, subst)),
            ty: subst_type_expr(ty, subst),
            mode: *mode,
        },
        ExprKind::TryCast { expr: inner, ty, returns_option } => ExprKind::TryCast {
            expr: Box::new(subst_expr_self(inner, subst)),
            ty: subst_type_expr(ty, subst),
            returns_option: *returns_option,
        },
        ExprKind::MatchPred { scrutinee, patterns } => ExprKind::MatchPred {
            scrutinee: Box::new(subst_expr_self(scrutinee, subst)),
            patterns: patterns.clone(),
        },
        ExprKind::Try(inner) => ExprKind::Try(Box::new(subst_expr_self(inner, subst))),
        ExprKind::Range { start, end } => ExprKind::Range {
            start: Box::new(subst_expr_self(start, subst)),
            end: Box::new(subst_expr_self(end, subst)),
        },
        ExprKind::Lambda { params, ret_ty, body } => ExprKind::Lambda {
            params: params
                .iter()
                .map(|p| LambdaParam {
                    is_inout: p.is_inout,
                    name: p.name.clone(),
                    ty: p.ty.as_ref().map(|t| subst_type_expr(t, subst)),
                    span: p.span,
                })
                .collect(),
            ret_ty: ret_ty.as_ref().map(|t| subst_type_expr(t, subst)),
            body: Box::new(subst_expr_self(body, subst)),
        },
        ExprKind::If { cond, then_block, else_branch } => ExprKind::If {
            cond: Box::new(subst_expr_self(cond, subst)),
            then_block: subst_block_self(then_block, subst),
            else_branch: else_branch.as_deref().map(|e| Box::new(subst_expr_self(e, subst))),
        },
        ExprKind::Match { scrutinee, arms } => ExprKind::Match {
            scrutinee: Box::new(subst_expr_self(scrutinee, subst)),
            arms: arms
                .iter()
                .map(|a| MatchArm {
                    patterns: a.patterns.clone(),
                    guard: a.guard.as_ref().map(|g| subst_expr_self(g, subst)),
                    body: subst_expr_self(&a.body, subst),
                    span: a.span,
                })
                .collect(),
        },
        ExprKind::Block(b) => ExprKind::Block(subst_block_self(b, subst)),
        ExprKind::Unsafe(b) => ExprKind::Unsafe(subst_block_self(b, subst)),
        ExprKind::Wrapping(b) => ExprKind::Wrapping(subst_block_self(b, subst)),
        ExprKind::Await(inner) => ExprKind::Await(Box::new(subst_expr_self(inner, subst))),
        ExprKind::Old(inner) => ExprKind::Old(Box::new(subst_expr_self(inner, subst))),
        other => other.clone(),
    };
    Expr { kind, span: sp, id: expr.id }
}

pub(super) fn subst_block_self(blk: &Block, subst: &BTreeMap<String, TypeExpr>) -> Block {
    let stmts = blk
        .stmts
        .iter()
        .map(|s| match s {
            Stmt::Let { name, ty, value, is_mut, span } => Stmt::Let {
                name: name.clone(),
                ty: ty.as_ref().map(|t| subst_type_expr(t, subst)),
                value: subst_expr_self(value, subst),
                is_mut: *is_mut,
                span: *span,
            },
            Stmt::LetTuple { names, ty, value, is_mut, span } => Stmt::LetTuple {
                names: names.clone(),
                ty: ty.as_ref().map(|t| subst_type_expr(t, subst)),
                value: subst_expr_self(value, subst),
                is_mut: *is_mut,
                span: *span,
            },
            Stmt::LetRecord { ty, fields, has_rest, value, is_mut, span } => Stmt::LetRecord {
                ty: subst_type_expr(ty, subst),
                fields: fields.clone(),
                has_rest: *has_rest,
                value: subst_expr_self(value, subst),
                is_mut: *is_mut,
                span: *span,
            },
            Stmt::Assign { id, target, op, value, span } => Stmt::Assign {
                id: *id,
                target: subst_expr_self(target, subst),
                op: *op,
                value: subst_expr_self(value, subst),
                span: *span,
            },
            Stmt::Return { value, span } => Stmt::Return {
                value: value.as_ref().map(|e| subst_expr_self(e, subst)),
                span: *span,
            },
            Stmt::Assert { cond, proof, span } => Stmt::Assert {
                cond: subst_expr_self(cond, subst),
                proof: proof.as_ref().map(|b| subst_block_self(b, subst)),
                span: *span,
            },
            Stmt::Phase { target, body, span } => Stmt::Phase {
                target: target.clone(),
                body: subst_block_self(body, subst),
                span: *span,
            },
            Stmt::While { label, cond, invariants, decreases, body, span } => Stmt::While {
                label: label.clone(),
                cond: subst_expr_self(cond, subst),
                invariants: invariants.iter().map(|e| subst_expr_self(e, subst)).collect(),
                decreases: decreases
                    .as_deref()
                    .map(|e| Box::new(subst_expr_self(e, subst))),
                body: subst_block_self(body, subst),
                span: *span,
            },
            Stmt::For { label, binding, iter, step, invariants, decreases, body, span } => Stmt::For {
                label: label.clone(),
                binding: binding.clone(),
                iter: subst_expr_self(iter, subst),
                step: step.as_deref().map(|e| Box::new(subst_expr_self(e, subst))),
                invariants: invariants.iter().map(|e| subst_expr_self(e, subst)).collect(),
                decreases: decreases
                    .as_deref()
                    .map(|e| Box::new(subst_expr_self(e, subst))),
                body: subst_block_self(body, subst),
                span: *span,
            },
            Stmt::Break { label, value, span } => Stmt::Break {
                label: label.clone(),
                value: value.as_deref().map(|e| Box::new(subst_expr_self(e, subst))),
                span: *span,
            },
            Stmt::Continue { label, span } => Stmt::Continue {
                label: label.clone(),
                span: *span,
            },
            Stmt::Defer { body, span } => Stmt::Defer {
                body: subst_block_self(body, subst),
                span: *span,
            },
            Stmt::Ghost { body, proof_steps, span } => Stmt::Ghost {
                body: subst_block_self(body, subst),
                proof_steps: proof_steps.clone(),
                span: *span,
            },
            Stmt::Expr { expr, is_discard, span } => Stmt::Expr {
                expr: subst_expr_self(expr, subst),
                is_discard: *is_discard,
                span: *span,
            },
        })
        .collect();
    Block {
        stmts,
        tail: blk.tail.as_deref().map(|t| Box::new(subst_expr_self(t, subst))),
        span: blk.span,
    }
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

pub(super) fn subst_fn_self(f: &FnDecl, self_ty: &TypeExpr) -> FnDecl {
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
