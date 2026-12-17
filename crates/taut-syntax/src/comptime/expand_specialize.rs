use super::*;
use crate::ast_subst::subst_type_expr;
use crate::ast_visit::{AstMutVisitor, walk_expr_mut};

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

struct SpecSubstituter<'a> {
    subst: &'a BTreeMap<String, TypeExpr>,
    csubst: &'a BTreeMap<String, SpecConstVal>,
}

impl AstMutVisitor for SpecSubstituter<'_> {
    fn visit_type_expr_mut(&mut self, ty: &mut TypeExpr) {
        if !self.subst.is_empty() {
            *ty = subst_type_expr(ty, self.subst);
        }
    }

    fn visit_block_mut(&mut self, blk: &mut Block) {
        let old_stmts = std::mem::take(&mut blk.stmts);
        let mut new_stmts = Vec::with_capacity(old_stmts.len());
        for mut st in old_stmts {
            self.visit_stmt_mut(&mut st);
            // Drop empty no-op blocks left behind by folded dead `if false { ... }` statements.
            if let Stmt::Expr { expr, .. } = &st
                && let ExprKind::Block(b) = &expr.kind
                && b.stmts.is_empty()
                && b.tail.is_none()
            {
                continue;
            }
            new_stmts.push(st);
        }
        blk.stmts = new_stmts;
        if let Some(t) = &mut blk.tail {
            self.visit_expr_mut(t);
        }
    }

    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        match &mut expr.kind {
            ExprKind::Ident(name) => {
                if let Some(&cv) = self.csubst.get(name) {
                    expr.kind = match cv {
                        SpecConstVal::Int(n) => ExprKind::Int(n),
                        SpecConstVal::Bool(b) => ExprKind::Bool(b),
                    };
                    return;
                }
            }
            ExprKind::If { cond, then_block, else_branch }
            | ExprKind::ComptimeIf { cond, then_block, else_branch } => {
                self.visit_expr_mut(cond);
                // Only substitute the live branch when `cond` already folded to a constant Bool,
                // so dead branches referencing incompatible specialized types never fail later passes.
                match &cond.kind {
                    ExprKind::Bool(true) => self.visit_block_mut(then_block),
                    ExprKind::Bool(false) => {
                        if let Some(eb) = else_branch {
                            self.visit_expr_mut(eb);
                        }
                    }
                    _ => {
                        self.visit_block_mut(then_block);
                        if let Some(eb) = else_branch {
                            self.visit_expr_mut(eb);
                        }
                    }
                }
            }
            _ => walk_expr_mut(self, expr),
        }
        if !self.csubst.is_empty() {
            fold_spec_expr(expr);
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
                SpecSubstituter { subst: &subst, csubst: &csubst }.visit_fn_mut(&mut spec);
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

    struct RecordUpdateDesugarer<'a> {
        rec_by_name: &'a BTreeMap<String, RecFieldInfo>,
        self_rec: Option<&'a str>,
        counter: &'a mut usize,
        prov_out: &'a mut BTreeMap<NodeId, NodeProvenance>,
        next_prov_id: &'a mut u32,
    }

    impl AstMutVisitor for RecordUpdateDesugarer<'_> {
        fn visit_expr_mut(&mut self, expr: &mut Expr) {
            walk_expr_mut(self, expr);
            if !matches!(expr.kind, ExprKind::RecordUpdate { .. }) {
                return;
            }
            let sp = expr.span;
            let old = std::mem::replace(&mut expr.kind, ExprKind::Tuple(Vec::new()));
            let ExprKind::RecordUpdate { name, version, base, fields } = old else {
                unreachable!()
            };
            let eff_name = if name == "Self" {
                self.self_rec.map(|s| s.to_string()).unwrap_or(name)
            } else {
                name
            };
            let tmp = format!("__rec_upd_{}", *self.counter);
            *self.counter += 1;
            let base_span = base.span;
            let mut all_fields = fields;
            let tmp_ty = if let Some(info) = self.rec_by_name.get(&eff_name) {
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
                                        id: Default::default(),
                                    }),
                                    field: fname.clone(),
                                },
                                span: sp,
                                id: Default::default(),
                            },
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
                    id: Default::default(),
                })),
                span: sp,
            });
            crate::mark_desugared_expr_provenance(
                expr,
                sp,
                None,
                Some(crate::DesugarOrigin::RecordUpdate),
                self.prov_out,
                self.next_prov_id,
            );
        }
    }

    let mut counter = 0usize;
    for item in &mut program.items {
        match item {
            Item::Fn(f) => {
                RecordUpdateDesugarer {
                    rec_by_name: &rec_by_name,
                    self_rec: None,
                    counter: &mut counter,
                    prov_out,
                    next_prov_id,
                }
                .visit_fn_mut(f);
            }
            Item::Impl(imp) => {
                let sname = match &imp.target_ty {
                    TypeExpr::Named { name, .. } => Some(name.clone()),
                    _ => None,
                };
                let mut d = RecordUpdateDesugarer {
                    rec_by_name: &rec_by_name,
                    self_rec: sname.as_deref(),
                    counter: &mut counter,
                    prov_out,
                    next_prov_id,
                };
                for m in &mut imp.methods {
                    d.visit_fn_mut(m);
                }
            }
            Item::Const(c) => {
                RecordUpdateDesugarer {
                    rec_by_name: &rec_by_name,
                    self_rec: None,
                    counter: &mut counter,
                    prov_out,
                    next_prov_id,
                }
                .visit_expr_mut(&mut c.value);
            }
            Item::Record(r) => {
                let mut d = RecordUpdateDesugarer {
                    rec_by_name: &rec_by_name,
                    self_rec: None,
                    counter: &mut counter,
                    prov_out,
                    next_prov_id,
                };
                for f in &mut r.fields {
                    if let Some(def) = &mut f.default {
                        d.visit_expr_mut(def);
                    }
                }
            }
            _ => {}
        }
    }
}

