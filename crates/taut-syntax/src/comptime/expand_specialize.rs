use super::*;

#[derive(Clone, Debug)]
enum SpecArg {
    Type(TypeExpr),
    Int(i64),
    Bool(bool),
}

fn expr_to_spec_arg(expr: &Expr) -> Result<SpecArg, String> {
    match &expr.kind {
        ExprKind::Int(n) => Ok(SpecArg::Int(*n)),
        ExprKind::Unary {
            op: UnOp::Neg,
            expr: inner,
        } => {
            if let ExprKind::Int(n) = &inner.kind {
                Ok(SpecArg::Int(n.wrapping_neg()))
            } else {
                Err(format!(
                    "@gpu.specialize const integer argument must be an integer literal at {}",
                    expr.span
                ))
            }
        }
        ExprKind::Bool(b) => Ok(SpecArg::Bool(*b)),
        ExprKind::Ident(name) => Ok(SpecArg::Type(TypeExpr::Named {
            name: name.clone(),
            version: None,
            args: Vec::new(),
            span: expr.span,
        })),
        ExprKind::Str(s) => parse_type_str(s, expr.span.file_id)
            .map(SpecArg::Type)
            .map_err(|e| format!("invalid type `{}` in @gpu.specialize: {}", s, e)),
        ExprKind::GenericInst { expr: inner, type_args } => {
            if let ExprKind::Ident(name) = &inner.kind {
                Ok(SpecArg::Type(TypeExpr::Named {
                    name: name.clone(),
                    version: None,
                    args: type_args.clone(),
                    span: expr.span,
                }))
            } else {
                Err(format!("unsupported generic type in @gpu.specialize at {}", expr.span))
            }
        }
        _ => Err(format!(
            "@gpu.specialize expects type names or Int/Bool const values (e.g. `k_f16 = [Float16, 128, true]`) at {}",
            expr.span
        )),
    }
}

#[derive(Clone, Copy, Debug)]
enum SpecConstVal {
    Int(i64),
    Bool(bool),
}

fn fold_spec_expr(expr: &mut Expr) {
    let sp = expr.span;
    let replacement = match &expr.kind {
        ExprKind::Unary { op, expr: inner } => match (op, &inner.kind) {
            (UnOp::Neg, ExprKind::Int(n)) => Some(ExprKind::Int(n.wrapping_neg())),
            (UnOp::Not, ExprKind::Bool(b)) => Some(ExprKind::Bool(!*b)),
            _ => None,
        },
        ExprKind::Binary { op, left, right } => match (&left.kind, &right.kind) {
            (ExprKind::Int(a), ExprKind::Int(b)) => match op {
                BinOp::Add => Some(ExprKind::Int(a.wrapping_add(*b))),
                BinOp::Sub => Some(ExprKind::Int(a.wrapping_sub(*b))),
                BinOp::Mul => Some(ExprKind::Int(a.wrapping_mul(*b))),
                BinOp::Div if *b != 0 => Some(ExprKind::Int(a.wrapping_div(*b))),
                BinOp::Mod if *b != 0 => Some(ExprKind::Int(a.wrapping_rem(*b))),
                BinOp::BitAnd => Some(ExprKind::Int(a & b)),
                BinOp::BitOr => Some(ExprKind::Int(a | b)),
                BinOp::BitXor => Some(ExprKind::Int(a ^ b)),
                BinOp::Shl => Some(ExprKind::Int(a.wrapping_shl(*b as u32))),
                BinOp::Shr => Some(ExprKind::Int(a.wrapping_shr(*b as u32))),
                BinOp::Eq => Some(ExprKind::Bool(a == b)),
                BinOp::Ne => Some(ExprKind::Bool(a != b)),
                BinOp::Lt => Some(ExprKind::Bool(a < b)),
                BinOp::Le => Some(ExprKind::Bool(a <= b)),
                BinOp::Gt => Some(ExprKind::Bool(a > b)),
                BinOp::Ge => Some(ExprKind::Bool(a >= b)),
                _ => None,
            },
            (ExprKind::Bool(a), ExprKind::Bool(b)) => match op {
                BinOp::And => Some(ExprKind::Bool(*a && *b)),
                BinOp::Or => Some(ExprKind::Bool(*a || *b)),
                BinOp::Eq => Some(ExprKind::Bool(a == b)),
                BinOp::Ne => Some(ExprKind::Bool(a != b)),
                _ => None,
            },
            _ => None,
        },
        ExprKind::If { cond, then_block, else_branch }
        | ExprKind::ComptimeIf { cond, then_block, else_branch } => match &cond.kind {
            ExprKind::Bool(true) => {
                if then_block.stmts.is_empty() {
                    if let Some(tail) = &then_block.tail {
                        Some(tail.kind.clone())
                    } else {
                        Some(ExprKind::Block(Block {
                            stmts: Vec::new(),
                            tail: None,
                            span: sp,
                        }))
                    }
                } else {
                    Some(ExprKind::Block(then_block.clone()))
                }
            }
            ExprKind::Bool(false) => {
                if let Some(eb) = else_branch {
                    match &eb.kind {
                        ExprKind::Block(b) if b.stmts.is_empty() => {
                            if let Some(tail) = &b.tail {
                                Some(tail.kind.clone())
                            } else {
                                Some(ExprKind::Block(Block {
                                    stmts: Vec::new(),
                                    tail: None,
                                    span: sp,
                                }))
                            }
                        }
                        _ => Some(eb.kind.clone()),
                    }
                } else {
                    Some(ExprKind::Block(Block {
                        stmts: Vec::new(),
                        tail: None,
                        span: sp,
                    }))
                }
            }
            _ => None,
        },
        _ => None,
    };
    if let Some(kind) = replacement {
        expr.kind = kind;
    }
}

fn subst_spec_in_block(
    blk: &mut Block,
    subst: &BTreeMap<String, TypeExpr>,
    csubst: &BTreeMap<String, SpecConstVal>,
) {
    let old_stmts = std::mem::take(&mut blk.stmts);
    let mut new_stmts = Vec::with_capacity(old_stmts.len());
    for mut st in old_stmts {
        subst_spec_in_stmt(&mut st, subst, csubst);
        // Drop empty no-op blocks left behind by folded dead `if false { ... }` statements
        if let Stmt::Expr { expr, .. } = &st {
            if let ExprKind::Block(b) = &expr.kind {
                if b.stmts.is_empty() && b.tail.is_none() {
                    continue;
                }
            }
        }
        new_stmts.push(st);
    }
    blk.stmts = new_stmts;
    if let Some(t) = &mut blk.tail {
        subst_spec_in_expr(t, subst, csubst);
    }
}

fn subst_spec_in_stmt(
    stmt: &mut Stmt,
    subst: &BTreeMap<String, TypeExpr>,
    csubst: &BTreeMap<String, SpecConstVal>,
) {
    match stmt {
        Stmt::Let { ty, value, .. } => {
            if let Some(t) = ty {
                subst_type_in_type_expr(t, subst);
            }
            subst_spec_in_expr(value, subst, csubst);
        }
        Stmt::LetTuple { value, .. } => subst_spec_in_expr(value, subst, csubst),
        Stmt::LetRecord { ty, value, .. } => {
            subst_type_in_type_expr(ty, subst);
            subst_spec_in_expr(value, subst, csubst);
        }
        Stmt::Assign { target, value, .. } => {
            subst_spec_in_expr(target, subst, csubst);
            subst_spec_in_expr(value, subst, csubst);
        }
        Stmt::Expr { expr, .. } | Stmt::Assert { cond: expr, .. } => {
            subst_spec_in_expr(expr, subst, csubst)
        }
        Stmt::Return { value, .. } => {
            if let Some(v) = value {
                subst_spec_in_expr(v, subst, csubst);
            }
        }
        Stmt::While { cond, invariants, decreases, body, .. } => {
            subst_spec_in_expr(cond, subst, csubst);
            for inv in invariants {
                subst_spec_in_expr(inv, subst, csubst);
            }
            if let Some(d) = decreases {
                subst_spec_in_expr(d, subst, csubst);
            }
            subst_spec_in_block(body, subst, csubst);
        }
        Stmt::For { iter, step, body, .. } => {
            subst_spec_in_expr(iter, subst, csubst);
            if let Some(s) = step {
                subst_spec_in_expr(s, subst, csubst);
            }
            subst_spec_in_block(body, subst, csubst);
        }
        Stmt::Defer { body, .. }
        | Stmt::Ghost { body, .. }
       
        | Stmt::Phase { body, .. } => subst_spec_in_block(body, subst, csubst),
        Stmt::Break { value: Some(v), .. } => subst_spec_in_expr(v, subst, csubst),
        Stmt::Break { value: None, .. } | Stmt::Continue { .. } => {}
    }
}

fn subst_spec_in_expr(
    expr: &mut Expr,
    subst: &BTreeMap<String, TypeExpr>,
    csubst: &BTreeMap<String, SpecConstVal>,
) {
    match &mut expr.kind {
        ExprKind::Ident(name) => {
            if let Some(&cv) = csubst.get(name) {
                expr.kind = match cv {
                    SpecConstVal::Int(n) => ExprKind::Int(n),
                    SpecConstVal::Bool(b) => ExprKind::Bool(b),
                };
                return;
            }
        }
        ExprKind::Binary { left, right, .. }
        | ExprKind::Range { start: left, end: right }
        | ExprKind::Index { target: left, index: right } => {
            subst_spec_in_expr(left, subst, csubst);
            subst_spec_in_expr(right, subst, csubst);
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Await(inner)
        | ExprKind::Old(inner)
        | ExprKind::Try(inner)
        | ExprKind::ArrayRepeat { value: inner, .. }
        | ExprKind::Field { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. } => subst_spec_in_expr(inner, subst, csubst),
        ExprKind::Cast { expr: inner, ty, .. } | ExprKind::TryCast { expr: inner, ty, .. } => {
            subst_spec_in_expr(inner, subst, csubst);
            subst_type_in_type_expr(ty, subst);
        }
        ExprKind::MatchPred { scrutinee, .. } => {
            subst_spec_in_expr(scrutinee, subst, csubst);
        }
        ExprKind::GenericInst { expr: inner, type_args } => {
            subst_spec_in_expr(inner, subst, csubst);
            for t in type_args {
                subst_type_in_type_expr(t, subst);
            }
        }
        ExprKind::Call { callee, args } => {
            subst_spec_in_expr(callee, subst, csubst);
            for a in args {
                subst_spec_in_expr(&mut a.value, subst, csubst);
            }
        }
        ExprKind::MacroCall { args, .. } | ExprKind::Tuple(args) | ExprKind::List(args) => {
            for a in args {
                subst_spec_in_expr(a, subst, csubst);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                subst_spec_in_expr(v, subst, csubst);
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            subst_spec_in_expr(base, subst, csubst);
            for (_, v) in fields {
                subst_spec_in_expr(v, subst, csubst);
            }
        }
        ExprKind::Lambda { params, ret_ty, body } => {
            for p in params {
                if let Some(t) = &mut p.ty {
                    subst_type_in_type_expr(t, subst);
                }
            }
            if let Some(r) = ret_ty {
                subst_type_in_type_expr(r, subst);
            }
            subst_spec_in_expr(body, subst, csubst);
        }
        ExprKind::If { cond, then_block, else_branch }
        | ExprKind::ComptimeIf { cond, then_block, else_branch } => {
            subst_spec_in_expr(cond, subst, csubst);
            // Only substitute the live branch when `cond` already folded to a constant Bool,
            // so dead branches referencing incompatible specialized types never fail later passes!
            match &cond.kind {
                ExprKind::Bool(true) => {
                    subst_spec_in_block(then_block, subst, csubst);
                }
                ExprKind::Bool(false) => {
                    if let Some(eb) = else_branch {
                        subst_spec_in_expr(eb, subst, csubst);
                    }
                }
                _ => {
                    subst_spec_in_block(then_block, subst, csubst);
                    if let Some(eb) = else_branch {
                        subst_spec_in_expr(eb, subst, csubst);
                    }
                }
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            subst_spec_in_expr(scrutinee, subst, csubst);
            for arm in arms {
                if let Some(g) = &mut arm.guard {
                    subst_spec_in_expr(g, subst, csubst);
                }
                subst_spec_in_expr(&mut arm.body, subst, csubst);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
            subst_spec_in_block(b, subst, csubst);
        }
        ExprKind::ComptimeFor { iter, body, .. } => {
            subst_spec_in_expr(iter, subst, csubst);
            subst_spec_in_block(body, subst, csubst);
        }
        ExprKind::Quantifier { body, .. } => subst_spec_in_expr(body, subst, csubst),
        _ => {}
    }
    if !csubst.is_empty() {
        fold_spec_expr(expr);
    }
}

fn subst_type_in_type_expr(ty: &mut TypeExpr, subst: &BTreeMap<String, TypeExpr>) {
    match ty {
        TypeExpr::Named { name, args, .. } => {
            if args.is_empty() {
                if let Some(repl) = subst.get(name) {
                    *ty = repl.clone();
                    return;
                }
            }
            for a in args {
                subst_type_in_type_expr(a, subst);
            }
        }
        TypeExpr::Dyn { args, .. } => {
            for a in args {
                subst_type_in_type_expr(a, subst);
            }
        }
        TypeExpr::Tuple(es, _) => {
            for e in es {
                subst_type_in_type_expr(e, subst);
            }
        }
        TypeExpr::Fn { params, ret, .. } => {
            for p in params {
                subst_type_in_type_expr(p, subst);
            }
            if let Some(r) = ret {
                subst_type_in_type_expr(r, subst);
            }
        }
        TypeExpr::Array { elem, .. } => {
            subst_type_in_type_expr(elem, subst);
        }
    }
}

pub(super) fn expand_gpu_specializations(program: &mut Program) -> Result<(), String> {
    let has_spec = program.items.iter().any(|it| {
        matches!(it, Item::Fn(f) if f.attrs.iter().any(|a| a.name == "gpu.specialize"))
    });
    if !has_spec {
        return Ok(());
    }
    let old_items = std::mem::take(&mut program.items);
    let mut new_items = Vec::with_capacity(old_items.len() + 8);
    for item in old_items {
        let Item::Fn(f) = item else {
            new_items.push(item);
            continue;
        };
        let spec_attrs: Vec<Attr> = f
            .attrs
            .iter()
            .filter(|a| a.name == "gpu.specialize")
            .cloned()
            .collect();
        if spec_attrs.is_empty() {
            new_items.push(Item::Fn(f));
            continue;
        }
        for attr in &spec_attrs {
            for arg in &attr.args {
                let Some(spec_name) = &arg.key else {
                    return Err(format!(
                        "@gpu.specialize on `{}` requires named entries `spec_name = Type` at {}",
                        f.name, arg.value.span
                    ));
                };
                let spec_args: Vec<SpecArg> = match &arg.value.kind {
                    ExprKind::List(es) => {
                        let mut v = Vec::with_capacity(es.len());
                        for e in es {
                            v.push(expr_to_spec_arg(e)?);
                        }
                        v
                    }
                    _ => vec![expr_to_spec_arg(&arg.value)?],
                };
                if spec_args.len() != f.type_params.len() {
                    return Err(format!(
                        "@gpu.specialize `{}` on `{}` supplies {} arg(s), expected {} ({:?}) at {}",
                        spec_name,
                        f.name,
                        spec_args.len(),
                        f.type_params.len(),
                        f.type_params,
                        arg.value.span
                    ));
                }
                let mut subst = BTreeMap::new();
                let mut csubst = BTreeMap::new();
                for (tp, sa) in f.type_params.iter().zip(spec_args.into_iter()) {
                    match sa {
                        SpecArg::Type(ct) => {
                            subst.insert(tp.clone(), ct);
                        }
                        SpecArg::Int(n) => {
                            csubst.insert(tp.clone(), SpecConstVal::Int(n));
                        }
                        SpecArg::Bool(b) => {
                            csubst.insert(tp.clone(), SpecConstVal::Bool(b));
                        }
                    }
                }
                let mut spec = f.clone();
                spec.name = spec_name.clone();
                spec.type_params.clear();
                spec.type_param_bounds.clear();
                spec.attrs.retain(|a| a.name != "gpu.specialize");
                for p in &mut spec.params {
                    subst_type_in_type_expr(&mut p.ty, &subst);
                }
                if let Some(rt) = &mut spec.ret_ty {
                    subst_type_in_type_expr(rt, &subst);
                }
                for req in &mut spec.requires {
                    subst_spec_in_expr(req, &subst, &csubst);
                }
                for ens in &mut spec.ensures {
                    subst_spec_in_expr(ens, &subst, &csubst);
                }
                subst_spec_in_block(&mut spec.body, &subst, &csubst);
                new_items.push(Item::Fn(spec));
            }
        }
    }
    program.items = new_items;
    Ok(())
}

/// Desugars record update expressions (`Record { ..base, f = v }`) into
/// `{ let __rec_upd_N [Record] = base; Record { f = v, g = __rec_upd_N.g, ... } }`
/// once all record and bitfield definitions (including comptime-generated and imported ones)
/// are present. Preserves single evaluation of `base`, full `where` invariant verification,
/// LLVM stack promotion / SROA, Perceus RC balance, and GPU shader compatibility.
pub(super) fn expand_record_updates(
    program: &mut Program,
    prov_out: &mut BTreeMap<NodeId, NodeProvenance>,
    next_prov_id: &mut u32,
) {
    struct RecFieldInfo {
        is_generic: bool,
        field_names: Vec<String>,
    }
    let mut rec_by_name: BTreeMap<String, RecFieldInfo> = BTreeMap::new();
    for item in &program.items {
        match item {
            Item::Record(r) => {
                let info = RecFieldInfo {
                    is_generic: !r.type_params.is_empty(),
                    field_names: r.fields.iter().map(|f| f.name.clone()).collect(),
                };
                rec_by_name.entry(r.name.clone()).or_insert(info);
            }
            Item::Bitfield(b) => {
                let info = RecFieldInfo {
                    is_generic: false,
                    field_names: b.fields.iter().map(|f| f.name.clone()).collect(),
                };
                rec_by_name.entry(b.name.clone()).or_insert(info);
            }
            _ => {}
        }
    }

    fn desugar_expr(
        expr: &mut Expr,
        rec_by_name: &BTreeMap<String, RecFieldInfo>,
        self_rec: Option<&str>,
        counter: &mut usize,
        prov_out: &mut BTreeMap<NodeId, NodeProvenance>,
        next_prov_id: &mut u32,
    ) {
        let sp = expr.span;
        match &mut expr.kind {
            ExprKind::RecordUpdate { .. } => {
                let old = std::mem::replace(&mut expr.kind, ExprKind::Tuple(Vec::new()));
                let ExprKind::RecordUpdate {
                    name,
                    version,
                    mut base,
                    mut fields,
                } = old
                else {
                    unreachable!()
                };
                let eff_name = if name == "Self" {
                    self_rec.map(|s| s.to_string()).unwrap_or(name)
                } else {
                    name
                };
                desugar_expr(&mut base, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                for (_, v) in &mut fields {
                    desugar_expr(v, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                }
                let tmp = format!("__rec_upd_{}", *counter);
                *counter += 1;
                let base_span = base.span;
                let info_opt = rec_by_name.get(&eff_name);
                let mut all_fields = fields;
                let tmp_ty = if let Some(info) = info_opt {
                    let provided: BTreeSet<String> =
                        all_fields.iter().map(|(k, _)| k.clone()).collect();
                    for fname in &info.field_names {
                        if !provided.contains(fname) {
                            all_fields.push((
                                fname.clone(),
                                Expr {
                                    kind: ExprKind::Field {
                                        target: Box::new(Expr {
                                            kind: ExprKind::Ident(tmp.clone()),
                                            span: sp,
                                         id: Default::default() }),
                                        field: fname.clone(),
                                    },
                                    span: sp,
                                 id: Default::default() },
                            ));
                        }
                    }
                    if info.is_generic {
                        None
                    } else {
                        Some(TypeExpr::Named {
                            name: eff_name.clone(),
                            args: Vec::new(),
                            version: version.clone(),
                            span: sp,
                        })
                    }
                } else {
                    None
                };
                expr.kind = ExprKind::Block(Block {
                    stmts: vec![Stmt::Let {
                        name: tmp,
                        ty: tmp_ty,
                        value: *base,
                        is_mut: false,
                        span: base_span,
                    }],
                    tail: Some(Box::new(Expr {
                        kind: ExprKind::RecordLit {
                            name: eff_name,
                            version,
                            fields: all_fields,
                        },
                        span: sp,
                     id: Default::default() })),
                    span: sp,
                });
                crate::mark_desugared_expr_provenance(
                    expr,
                    sp,
                    None,
                    Some(crate::DesugarOrigin::RecordUpdate),
                    prov_out,
                    next_prov_id,
                );
            }
            ExprKind::Binary { left, right, .. }
            | ExprKind::Range { start: left, end: right } => {
                desugar_expr(left, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                desugar_expr(right, rec_by_name, self_rec, counter, prov_out, next_prov_id);
            }
            ExprKind::Unary { expr: inner, .. }
            | ExprKind::Old(inner)
            | ExprKind::Await(inner)
            | ExprKind::Try(inner)
            | ExprKind::ArrayRepeat { value: inner, .. }
            | ExprKind::Field { target: inner, .. }
            | ExprKind::TupleIndex { target: inner, .. }
            | ExprKind::Cast { expr: inner, .. }
            | ExprKind::TryCast { expr: inner, .. }
            | ExprKind::GenericInst { expr: inner, .. } => {
                desugar_expr(inner, rec_by_name, self_rec, counter, prov_out, next_prov_id);
            }
            ExprKind::Index { target, index } => {
                desugar_expr(target, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                desugar_expr(index, rec_by_name, self_rec, counter, prov_out, next_prov_id);
            }
            ExprKind::Call { callee, args } => {
                desugar_expr(callee, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                for a in args {
                    desugar_expr(&mut a.value, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                }
            }
            ExprKind::MacroCall { args, .. } | ExprKind::Tuple(args) | ExprKind::List(args) => {
                for a in args {
                    desugar_expr(a, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                }
            }
            ExprKind::RecordLit { fields, .. } => {
                for (_, v) in fields {
                    desugar_expr(v, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                }
            }
            ExprKind::Lambda { body, .. } => {
                desugar_expr(body, rec_by_name, self_rec, counter, prov_out, next_prov_id);
            }
            ExprKind::If { cond, then_block, else_branch }
            | ExprKind::ComptimeIf { cond, then_block, else_branch } => {
                desugar_expr(cond, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                desugar_block(then_block, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                if let Some(eb) = else_branch {
                    desugar_expr(eb, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                desugar_expr(scrutinee, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                for arm in arms {
                    if let Some(g) = &mut arm.guard {
                        desugar_expr(g, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                    }
                    desugar_expr(&mut arm.body, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                }
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
                desugar_block(b, rec_by_name, self_rec, counter, prov_out, next_prov_id);
            }
            ExprKind::ComptimeFor { iter, body, .. } => {
                desugar_expr(iter, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                desugar_block(body, rec_by_name, self_rec, counter, prov_out, next_prov_id);
            }
            ExprKind::Quantifier { body, .. } => {
                desugar_expr(body, rec_by_name, self_rec, counter, prov_out, next_prov_id);
            }
            _ => {}
        }
    }

    fn desugar_block(
        blk: &mut Block,
        rec_by_name: &BTreeMap<String, RecFieldInfo>,
        self_rec: Option<&str>,
        counter: &mut usize,
        prov_out: &mut BTreeMap<NodeId, NodeProvenance>,
        next_prov_id: &mut u32,
    ) {
        for stmt in &mut blk.stmts {
            match stmt {
                Stmt::Let { value, .. }
                | Stmt::LetTuple { value, .. }
                | Stmt::LetRecord { value, .. } => {
                    desugar_expr(value, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                }
                Stmt::Assign { target, value, .. } => {
                    desugar_expr(target, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                    desugar_expr(value, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                }
                Stmt::Return { value: Some(v), .. } => {
                    desugar_expr(v, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                }
                Stmt::Break { value: Some(v), .. } => {
                    desugar_expr(v, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                }
                Stmt::Assert { cond, .. } => {
                    desugar_expr(cond, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                }
                Stmt::Expr { expr, .. } => {
                    desugar_expr(expr, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                }
                Stmt::Defer { body, .. }
                | Stmt::Phase { body, .. }
                | Stmt::Ghost { body, .. } => {
                    desugar_block(body, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                }
                Stmt::While { cond, invariants, decreases, body, .. } => {
                    desugar_expr(cond, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                    for inv in invariants {
                        desugar_expr(inv, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                    }
                    if let Some(d) = decreases {
                        desugar_expr(d, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                    }
                    desugar_block(body, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                }
                Stmt::For { iter, step, body, .. } => {
                    desugar_expr(iter, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                    if let Some(st) = step {
                        desugar_expr(st, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                    }
                    desugar_block(body, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                }
                Stmt::Return { value: None, .. }
                | Stmt::Break { value: None, .. }
                | Stmt::Continue { .. } => {}
            }
        }
        if let Some(tail) = &mut blk.tail {
            desugar_expr(tail, rec_by_name, self_rec, counter, prov_out, next_prov_id);
        }
    }

    fn desugar_fn(
        f: &mut FnDecl,
        rec_by_name: &BTreeMap<String, RecFieldInfo>,
        self_rec: Option<&str>,
        counter: &mut usize,
        prov_out: &mut BTreeMap<NodeId, NodeProvenance>,
        next_prov_id: &mut u32,
    ) {
        for p in &mut f.params {
            if let Some(d) = &mut p.default {
                desugar_expr(d, rec_by_name, self_rec, counter, prov_out, next_prov_id);
            }
            if let Some(pr) = &mut p.predicate {
                desugar_expr(pr, rec_by_name, self_rec, counter, prov_out, next_prov_id);
            }
        }
        for r in &mut f.requires {
            desugar_expr(r, rec_by_name, self_rec, counter, prov_out, next_prov_id);
        }
        for e in &mut f.ensures {
            desugar_expr(e, rec_by_name, self_rec, counter, prov_out, next_prov_id);
        }
        desugar_block(&mut f.body, rec_by_name, self_rec, counter, prov_out, next_prov_id);
    }

    let mut counter = 0usize;
    for item in &mut program.items {
        match item {
            Item::Fn(f) => desugar_fn(f, &rec_by_name, None, &mut counter, prov_out, next_prov_id),
            Item::Impl(imp) => {
                let sname = match &imp.target_ty {
                    TypeExpr::Named { name, .. } => Some(name.as_str()),
                    _ => None,
                };
                for m in &mut imp.methods {
                    desugar_fn(m, &rec_by_name, sname, &mut counter, prov_out, next_prov_id);
                }
            }
            Item::Const(c) => desugar_expr(&mut c.value, &rec_by_name, None, &mut counter, prov_out, next_prov_id),
            Item::Record(r) => {
                for f in &mut r.fields {
                    if let Some(d) = &mut f.default {
                        desugar_expr(d, &rec_by_name, None, &mut counter, prov_out, next_prov_id);
                    }
                }
            }
            _ => {}
        }
    }
}

