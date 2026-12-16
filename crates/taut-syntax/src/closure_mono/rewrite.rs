use super::*;
use crate::node_id::NodeId;

/// Maps an immutable local lambda binding name to `(lambda_expr, captured_idents, capture_types_at_def)`.
pub(super) type LocalLambdaMap =
    BTreeMap<String, (Expr, BTreeSet<String>, BTreeMap<String, TypeExpr>)>;

fn invalidate_lambdas_for_ident(local_lambdas: &mut LocalLambdaMap, ident: &str) {
    local_lambdas.remove(ident);
    local_lambdas.retain(|_, (_, caps, _)| !caps.contains(ident));
}

pub(super) struct ClosureMonoCtx {
    pub aliases: BTreeMap<String, TypeAliasDecl>,
    pub fn_decls: BTreeMap<String, FnDecl>,
    pub fn_ret_tys: BTreeMap<String, TypeExpr>,
    pub impl_method_ret_tys: BTreeMap<(String, String), TypeExpr>,
    pub fn_inout_params: BTreeMap<String, Vec<usize>>,
    pub record_fields: BTreeMap<String, BTreeMap<String, TypeExpr>>,
    pub const_tys: BTreeMap<String, TypeExpr>,
    pub hof_slots: BTreeMap<String, BTreeSet<usize>>,
    pub generated_fns: Vec<FnDecl>,
    pub specialized_hofs: BTreeSet<String>,
    pub next_id: usize,
}

impl ClosureMonoCtx {
    fn infer_expr_ty(&self, expr: &Expr, locals: &BTreeMap<String, TypeExpr>) -> TypeExpr {
        let sp = expr.span;
        match &expr.kind {
            ExprKind::Int(_) => named_ty("Int", sp),
            ExprKind::Float(_) => named_ty("Float", sp),
            ExprKind::Bool(_) => named_ty("Bool", sp),
            ExprKind::Str(_) => named_ty("Text", sp),
            ExprKind::CStr(_) => TypeExpr::Named {
                name: "Ptr".into(),
                version: None,
                args: vec![named_ty("UInt8", sp)],
                span: sp,
            },
            ExprKind::ByteStr(_) => TypeExpr::Named {
                name: "Span".into(),
                version: None,
                args: vec![named_ty("UInt8", sp)],
                span: sp,
            },
            ExprKind::Ident(s) => locals
                .get(s)
                .cloned()
                .or_else(|| self.const_tys.get(s).cloned())
                .unwrap_or_else(|| named_ty("Any", sp)),
            ExprKind::Cast { ty, .. } => ty.clone(),
            ExprKind::Try(inner) => match self.infer_expr_ty(inner, locals) {
                TypeExpr::Named { name, args, .. }
                    if matches!(name.as_str(), "Option" | "Result") && !args.is_empty() =>
                {
                    args[0].clone()
                }
                _ => named_ty("Any", sp),
            },
            ExprKind::Index { target, .. } => match self.infer_expr_ty(target, locals) {
                TypeExpr::Named { name, args, .. } if name == "List" && !args.is_empty() => {
                    args[0].clone()
                }
                TypeExpr::Array { elem, .. } => *elem,
                _ => named_ty("Any", sp),
            },
            ExprKind::RecordLit { name, .. } | ExprKind::RecordUpdate { name, .. } => {
                named_ty(name, sp)
            }
            ExprKind::Tuple(es) => TypeExpr::Tuple(
                es.iter().map(|e| self.infer_expr_ty(e, locals)).collect(),
                sp,
            ),
            ExprKind::List(es) => {
                let elem = es
                    .first()
                    .map(|e| self.infer_expr_ty(e, locals))
                    .unwrap_or_else(|| named_ty("Any", sp));
                TypeExpr::Named {
                    name: "List".into(),
                    version: None,
                    args: vec![elem],
                    span: sp,
                }
            }
            ExprKind::ArrayRepeat { value, len } => TypeExpr::Array {
                elem: Box::new(self.infer_expr_ty(value, locals)),
                len: *len,
                span: sp,
            },
            ExprKind::Field { target, field } => {
                let tty = self.infer_expr_ty(target, locals);
                if let TypeExpr::Named { name, .. } = tty
                    && let Some(fs) = self.record_fields.get(&name)
                    && let Some(fty) = fs.get(field)
                {
                    return fty.clone();
                }
                named_ty("Any", sp)
            }
            ExprKind::TupleIndex { target, index } => {
                if let TypeExpr::Tuple(es, _) = self.infer_expr_ty(target, locals)
                    && let Some(et) = es.get(*index)
                {
                    return et.clone();
                }
                named_ty("Any", sp)
            }
            ExprKind::Call { callee, args } => {
                if let ExprKind::Ident(cname) = &callee.kind {
                    if cname == "Some" && args.len() == 1 {
                        return TypeExpr::Named {
                            name: "Option".into(),
                            version: None,
                            args: vec![self.infer_expr_ty(&args[0].value, locals)],
                            span: sp,
                        };
                    }
                    if cname == "Ok" && args.len() == 1 {
                        return TypeExpr::Named {
                            name: "Result".into(),
                            version: None,
                            args: vec![
                                self.infer_expr_ty(&args[0].value, locals),
                                named_ty("Any", sp),
                            ],
                            span: sp,
                        };
                    }
                    if let Some(rt) = self.fn_ret_tys.get(cname) {
                        return rt.clone();
                    }
                } else if let ExprKind::Field { target, field } = &callee.kind {
                    if let ExprKind::Ident(tname) = &target.kind
                        && !locals.contains_key(tname)
                        && let Some(rt) = self.impl_method_ret_tys.get(&(tname.clone(), field.clone()))
                    {
                        return rt.clone();
                    }
                    let tty = self.infer_expr_ty(target, locals);
                    if let Some(rt) = self
                        .impl_method_ret_tys
                        .get(&(tty.display_name(), field.clone()))
                    {
                        return rt.clone();
                    }
                }
                named_ty("Any", sp)
            }
            ExprKind::Binary { op, left, .. } => match op {
                BinOp::Eq
                | BinOp::Ne
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
                | BinOp::And
                | BinOp::Or
                | BinOp::Implies => named_ty("Bool", sp),
                BinOp::Concat => named_ty("Text", sp),
                _ => self.infer_expr_ty(left, locals),
            },
            ExprKind::Unary { op, expr: inner } => match op {
                UnOp::Not => named_ty("Bool", sp),
                _ => self.infer_expr_ty(inner, locals),
            },
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => b
                .tail
                .as_ref()
                .map(|t| self.infer_expr_ty(t, locals))
                .unwrap_or_else(|| named_ty("Any", sp)),
            ExprKind::If { then_block, .. } => then_block
                .tail
                .as_ref()
                .map(|t| self.infer_expr_ty(t, locals))
                .unwrap_or_else(|| named_ty("Any", sp)),
            ExprKind::Match { arms, .. } => arms
                .first()
                .map(|a| self.infer_expr_ty(&a.body, locals))
                .unwrap_or_else(|| named_ty("Any", sp)),
            _ => named_ty("Any", sp),
        }
    }

    pub(super) fn rewrite_block(
        &mut self,
        blk: &mut Block,
        locals: &mut BTreeMap<String, TypeExpr>,
        local_lambdas: &mut LocalLambdaMap,
    ) -> bool {
        let mut changed = false;
        let saved_locals = locals.clone();
        let mut saved_lams = local_lambdas.clone();
        // Record outer variables mutated anywhere inside this block so outer stored lambdas
        // capturing them are invalidated even after this nested block exits.
        let mut blk_mutated = BTreeSet::new();
        collect_mutated_idents_block(blk, &BTreeSet::new(), &self.fn_inout_params, &mut blk_mutated);
        let mut candidate_dead_lam_lets: Vec<(usize, String)> = Vec::new();
        for (idx, stmt) in blk.stmts.iter_mut().enumerate() {
            match stmt {
                Stmt::Let {
                    name,
                    ty,
                    value,
                    is_mut,
                    ..
                } => {
                    if self.rewrite_expr(value, locals, local_lambdas) {
                        changed = true;
                    }
                    let vty = ty
                        .clone()
                        .unwrap_or_else(|| self.infer_expr_ty(value, locals));
                    if name != "_" {
                        // Any prior stored lambda capturing `name` is invalidated because `name`
                        // is now shadowed by a new binding in this scope!
                        invalidate_lambdas_for_ident(local_lambdas, name);
                        locals.insert(name.clone(), vty);
                        if !*is_mut && matches!(value.kind, ExprKind::Lambda { .. }) {
                            let mut caps = BTreeSet::new();
                            collect_free_idents_expr(value, &BTreeSet::new(), &mut caps);
                            let mut cap_tys = BTreeMap::new();
                            for c in &caps {
                                if let Some(ct) = locals.get(c) {
                                    cap_tys.insert(c.clone(), ct.clone());
                                }
                            }
                            local_lambdas.insert(name.clone(), (value.clone(), caps, cap_tys));
                            candidate_dead_lam_lets.push((idx, name.clone()));
                        }
                    }
                }
                Stmt::LetTuple {
                    names, ty, value, ..
                } => {
                    if self.rewrite_expr(value, locals, local_lambdas) {
                        changed = true;
                    }
                    let vty = ty
                        .clone()
                        .unwrap_or_else(|| self.infer_expr_ty(value, locals));
                    let elem_tys = match vty {
                        TypeExpr::Tuple(es, _) => es,
                        _ => Vec::new(),
                    };
                    for (i, n) in names.iter().enumerate() {
                        if n != "_" {
                            invalidate_lambdas_for_ident(local_lambdas, n);
                            locals.insert(
                                n.clone(),
                                elem_tys
                                    .get(i)
                                    .cloned()
                                    .unwrap_or_else(|| named_ty("Any", value.span)),
                            );
                        }
                    }
                }
                Stmt::LetRecord {
                    ty, fields, value, ..
                } => {
                    if self.rewrite_expr(value, locals, local_lambdas) {
                        changed = true;
                    }
                    let rname = match ty {
                        TypeExpr::Named { name, .. } => Some(name.as_str()),
                        _ => None,
                    };
                    for (fname, bname, fsp) in fields {
                        if bname != "_" {
                            invalidate_lambdas_for_ident(local_lambdas, bname);
                            let fty = rname
                                .and_then(|rn| self.record_fields.get(rn))
                                .and_then(|fs| fs.get(fname))
                                .cloned()
                                .unwrap_or_else(|| named_ty("Any", *fsp));
                            locals.insert(bname.clone(), fty);
                        }
                    }
                }
                Stmt::Assign { target, value, .. } => {
                    if self.rewrite_expr(target, locals, local_lambdas) {
                        changed = true;
                    }
                    if self.rewrite_expr(value, locals, local_lambdas) {
                        changed = true;
                    }
                    if let Some(root) = root_ident_of_lvalue(target) {
                        invalidate_lambdas_for_ident(local_lambdas, root);
                    }
                }
                Stmt::Return { value: Some(v), .. } => {
                    if self.rewrite_expr(v, locals, local_lambdas) {
                        changed = true;
                    }
                }
                Stmt::Break { value: Some(v), .. } => {
                    if self.rewrite_expr(v, locals, local_lambdas) {
                        changed = true;
                    }
                }
                Stmt::Expr { expr, .. } => {
                    if self.rewrite_expr(expr, locals, local_lambdas) {
                        changed = true;
                    }
                }
                Stmt::While { cond, body, .. } => {
                    let mut loop_muts = BTreeSet::new();
                    collect_mutated_idents_expr(cond, &BTreeSet::new(), &self.fn_inout_params, &mut loop_muts);
                    collect_mutated_idents_block(body, &BTreeSet::new(), &self.fn_inout_params, &mut loop_muts);
                    for m in &loop_muts {
                        invalidate_lambdas_for_ident(local_lambdas, m);
                    }
                    if self.rewrite_expr(cond, locals, local_lambdas) {
                        changed = true;
                    }
                    if self.rewrite_block(body, locals, local_lambdas) {
                        changed = true;
                    }
                }
                Stmt::For {
                    binding,
                    iter,
                    step,
                    body,
                    span,
                    ..
                } => {
                    if self.rewrite_expr(iter, locals, local_lambdas) {
                        changed = true;
                    }
                    if let Some(s) = step
                        && self.rewrite_expr(s, locals, local_lambdas)
                    {
                        changed = true;
                    }
                    let mut loop_muts = BTreeSet::new();
                    collect_mutated_idents_block(body, &BTreeSet::new(), &self.fn_inout_params, &mut loop_muts);
                    for m in &loop_muts {
                        invalidate_lambdas_for_ident(local_lambdas, m);
                    }
                    let mut inner_locals = locals.clone();
                    let mut inner_lams = local_lambdas.clone();
                    match binding {
                        ForBinding::Ident(n) if n != "_" => {
                            let ity = self.infer_expr_ty(iter, locals);
                            let ety = match ity {
                                TypeExpr::Named { name, args, .. }
                                    if name == "List" && args.len() == 1 =>
                                {
                                    args[0].clone()
                                }
                                TypeExpr::Array { elem, .. } => *elem,
                                _ => named_ty("Int", *span),
                            };
                            invalidate_lambdas_for_ident(&mut inner_lams, n);
                            inner_locals.insert(n.clone(), ety);
                        }
                        ForBinding::Tuple(ns) => {
                            for n in ns {
                                if n != "_" {
                                    invalidate_lambdas_for_ident(&mut inner_lams, n);
                                    inner_locals.insert(n.clone(), named_ty("Any", *span));
                                }
                            }
                        }
                        _ => {}
                    }
                    if self.rewrite_block(body, &mut inner_locals, &mut inner_lams) {
                        changed = true;
                    }
                }
                Stmt::Defer { body, .. } | Stmt::Phase { body, .. } => {
                    if self.rewrite_block(body, locals, local_lambdas) {
                        changed = true;
                    }
                }
                _ => {}
            }
        }
        if let Some(tail) = &mut blk.tail
            && self.rewrite_expr(tail, locals, local_lambdas)
        {
            changed = true;
        }
        // Drop dead `let f = |...| ...` bindings whose call sites were all monomorphized away.
        if changed && !candidate_dead_lam_lets.is_empty() {
            let mut drop_idxs = BTreeSet::new();
            for (idx, lname) in candidate_dead_lam_lets {
                let mut refs = BTreeSet::new();
                let mut cur_bound = BTreeSet::new();
                for s in &blk.stmts[idx + 1..] {
                    collect_free_idents_stmt(s, &mut cur_bound, &mut refs);
                }
                if let Some(t) = &blk.tail {
                    collect_free_idents_expr(t, &cur_bound, &mut refs);
                }
                if !refs.contains(&lname) {
                    drop_idxs.insert(idx);
                }
            }
            if !drop_idxs.is_empty() {
                let mut pos = 0usize;
                blk.stmts.retain(|_| {
                    let keep = !drop_idxs.contains(&pos);
                    pos += 1;
                    keep
                });
            }
        }
        for m in &blk_mutated {
            invalidate_lambdas_for_ident(&mut saved_lams, m);
        }
        *locals = saved_locals;
        *local_lambdas = saved_lams;
        changed
    }

    fn rewrite_expr(
        &mut self,
        expr: &mut Expr,
        locals: &mut BTreeMap<String, TypeExpr>,
        local_lambdas: &mut LocalLambdaMap,
    ) -> bool {
        let mut changed = false;
        let sp = expr.span;
        match &mut expr.kind {
            ExprKind::Call { callee, args } => {
                if self.rewrite_expr(callee, locals, local_lambdas) {
                    changed = true;
                }
                for a in args.iter_mut() {
                    if self.rewrite_expr(&mut a.value, locals, local_lambdas) {
                        changed = true;
                    }
                }
                let mut call_muts = BTreeSet::new();
                if let ExprKind::Ident(cname) = &callee.kind
                    && let Some(io_idxs) = self.fn_inout_params.get(cname)
                {
                    for &idx in io_idxs {
                        if let Some(a) = args.get(idx)
                            && let Some(root) = root_ident_of_lvalue(&a.value)
                        {
                            call_muts.insert(root.to_string());
                        }
                    }
                }
                if let ExprKind::Field { target, .. } = &callee.kind
                    && let Some(root) = root_ident_of_lvalue(target)
                {
                    // Conservatively treat any method call on a local receiver (including
                    // user-defined `inout self` methods) as potentially mutating `target`.
                    call_muts.insert(root.to_string());
                }
                if let ExprKind::Ident(cname) = &callee.kind
                    && let Some(slots) = self.hof_slots.get(cname).cloned()
                    && let Some(hof_decl) = self.fn_decls.get(cname).cloned()
                    && args.len() == hof_decl.params.len()
                    && args.iter().all(|a| a.name.is_none())
                    && let Some((rewritten, spec_muts)) =
                        self.try_specialize_call(&hof_decl, &slots, args, locals, local_lambdas, sp)
                {
                    for m in &call_muts {
                        invalidate_lambdas_for_ident(local_lambdas, m);
                    }
                    for m in &spec_muts {
                        invalidate_lambdas_for_ident(local_lambdas, m);
                    }
                    *expr = rewritten;
                    return true;
                }
                for m in &call_muts {
                    invalidate_lambdas_for_ident(local_lambdas, m);
                }
            }
            ExprKind::Binary { left, right, .. } => {
                changed |= self.rewrite_expr(left, locals, local_lambdas);
                changed |= self.rewrite_expr(right, locals, local_lambdas);
            }
            ExprKind::Unary { expr: e, .. }
            | ExprKind::Try(e)
            | ExprKind::Cast { expr: e, .. }
            | ExprKind::TryCast { expr: e, .. }
            | ExprKind::Await(e)
            | ExprKind::Field { target: e, .. }
            | ExprKind::TupleIndex { target: e, .. }
            | ExprKind::ArrayRepeat { value: e, .. }
            | ExprKind::GenericInst { expr: e, .. } => {
                changed |= self.rewrite_expr(e, locals, local_lambdas);
            }
            ExprKind::Index { target, index } => {
                changed |= self.rewrite_expr(target, locals, local_lambdas);
                changed |= self.rewrite_expr(index, locals, local_lambdas);
            }
            ExprKind::Range { start, end } => {
                changed |= self.rewrite_expr(start, locals, local_lambdas);
                changed |= self.rewrite_expr(end, locals, local_lambdas);
            }
            ExprKind::Tuple(es) | ExprKind::List(es) => {
                for e in es {
                    changed |= self.rewrite_expr(e, locals, local_lambdas);
                }
            }
            ExprKind::RecordLit { fields, .. } => {
                for (_, v) in fields {
                    changed |= self.rewrite_expr(v, locals, local_lambdas);
                }
            }
            ExprKind::RecordUpdate { base, fields, .. } => {
                changed |= self.rewrite_expr(base, locals, local_lambdas);
                for (_, v) in fields {
                    changed |= self.rewrite_expr(v, locals, local_lambdas);
                }
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                changed |= self.rewrite_expr(cond, locals, local_lambdas);
                let pre_lams = local_lambdas.clone();
                changed |= self.rewrite_block(then_block, locals, local_lambdas);
                if let Some(eb) = else_branch {
                    let mut else_lams = pre_lams;
                    changed |= self.rewrite_expr(eb, locals, &mut else_lams);
                    // Retain only lambdas valid across BOTH branches.
                    local_lambdas.retain(|k, _| else_lams.contains_key(k));
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                changed |= self.rewrite_expr(scrutinee, locals, local_lambdas);
                let mut match_muts = BTreeSet::new();
                for arm in arms {
                    let mut arm_locals = locals.clone();
                    let mut arm_lams = local_lambdas.clone();
                    let mut binds = BTreeSet::new();
                    for p in &arm.patterns {
                        collect_pattern_binds(p, &mut binds);
                    }
                    for b in &binds {
                        invalidate_lambdas_for_ident(&mut arm_lams, b);
                        arm_locals.insert(b.clone(), named_ty("Any", arm.span));
                    }
                    if let Some(g) = &mut arm.guard {
                        changed |= self.rewrite_expr(g, &mut arm_locals, &mut arm_lams);
                    }
                    collect_mutated_idents_expr(&arm.body, &binds, &self.fn_inout_params, &mut match_muts);
                    changed |= self.rewrite_expr(&mut arm.body, &mut arm_locals, &mut arm_lams);
                }
                for m in &match_muts {
                    invalidate_lambdas_for_ident(local_lambdas, m);
                }
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
                changed |= self.rewrite_block(b, locals, local_lambdas);
            }
            ExprKind::Lambda { params, body, .. } => {
                let mut inner_locals = locals.clone();
                let mut inner_lams = local_lambdas.clone();
                for p in params {
                    if p.name != "_" {
                        invalidate_lambdas_for_ident(&mut inner_lams, &p.name);
                        inner_locals.insert(
                            p.name.clone(),
                            p.ty.clone().unwrap_or_else(|| named_ty("Any", p.span)),
                        );
                    }
                }
                changed |= self.rewrite_expr(body, &mut inner_locals, &mut inner_lams);
            }
            _ => {}
        }
        changed
    }

    fn try_specialize_call(
        &mut self,
        hof_decl: &FnDecl,
        slots: &BTreeSet<usize>,
        args: &[CallArg],
        locals: &BTreeMap<String, TypeExpr>,
        local_lambdas: &LocalLambdaMap,
        sp: Span,
    ) -> Option<(Expr, BTreeSet<String>)> {
        enum SlotTarget {
            NamedFn(String),
            LiftedLambda {
                lam_fn_name: String,
                captures: Vec<(String, String, bool, TypeExpr)>,
            },
        }

        let mut resolved_args: BTreeMap<usize, (Expr, Option<BTreeMap<String, TypeExpr>>)> =
            BTreeMap::new();
        for &slot_idx in slots {
            let arg_expr = &args[slot_idx].value;
            match &arg_expr.kind {
                ExprKind::Lambda { .. } => {
                    resolved_args.insert(slot_idx, (arg_expr.clone(), None));
                }
                ExprKind::Ident(s) => {
                    if let Some((lam_expr, _, def_cap_tys)) = local_lambdas.get(s) {
                        resolved_args.insert(slot_idx, (lam_expr.clone(), Some(def_cap_tys.clone())));
                    } else if !locals.contains_key(s) && self.fn_decls.contains_key(s) {
                        resolved_args.insert(slot_idx, (arg_expr.clone(), None));
                    } else {
                        return None;
                    }
                }
                _ => return None,
            }
        }
        if resolved_args.is_empty() {
            return None;
        }

        let spec_id = self.next_id;
        self.next_id += 1;
        let spec_name = format!("__ho__{}__{}", hof_decl.name, spec_id);

        let mut slot_targets: BTreeMap<usize, SlotTarget> = BTreeMap::new();
        let mut extra_hof_params: Vec<ParamDecl> = Vec::new();
        let mut extra_caller_args: Vec<CallArg> = Vec::new();
        let mut cap_map: BTreeMap<String, (String, bool, TypeExpr)> = BTreeMap::new();

        for (&slot_idx, (arg_expr, def_cap_tys)) in &resolved_args {
            match &arg_expr.kind {
                ExprKind::Ident(target_fn) => {
                    slot_targets.insert(slot_idx, SlotTarget::NamedFn(target_fn.clone()));
                }
                ExprKind::Lambda {
                    params: lam_params,
                    ret_ty: lam_ret,
                    body: lam_body,
                } => {
                    let (fn_param_tys, fn_ret_ty, fn_contract) =
                        resolve_fn_type(&hof_decl.params[slot_idx].ty, &self.aliases)?;
                    let mut lam_bound = BTreeSet::new();
                    for lp in lam_params {
                        if lp.name != "_" {
                            lam_bound.insert(lp.name.clone());
                        }
                    }
                    let mut free_idents = BTreeSet::new();
                    collect_free_idents_expr(lam_body, &lam_bound, &mut free_idents);
                    let cap_names: Vec<String> = free_idents
                        .into_iter()
                        .filter(|id| {
                            def_cap_tys
                                .as_ref()
                                .map_or_else(|| locals.contains_key(id), |m| m.contains_key(id))
                        })
                        .collect();
                    let mut mutated_idents = BTreeSet::new();
                    collect_mutated_idents_expr(
                        lam_body,
                        &lam_bound,
                        &self.fn_inout_params,
                        &mut mutated_idents,
                    );

                    let lam_id = self.next_id;
                    self.next_id += 1;
                    let lam_fn_name = format!("__ho_lam_{}", lam_id);
                    let mut lifted_params = Vec::new();
                    let mut slot_caps = Vec::new();
                    for cname in cap_names {
                        let cty = def_cap_tys
                            .as_ref()
                            .and_then(|m| m.get(&cname).cloned())
                            .or_else(|| locals.get(&cname).cloned())
                            .unwrap_or_else(|| named_ty("Any", sp));
                        let is_mut = mutated_idents.contains(&cname);
                        let hof_cap_name = if let Some((existing_hof_name, existing_mut, _)) =
                            cap_map.get_mut(&cname)
                        {
                            if is_mut {
                                *existing_mut = true;
                            }
                            existing_hof_name.clone()
                        } else {
                            let hn = format!("__cap_{}_{}", spec_id, cname);
                            cap_map.insert(cname.clone(), (hn.clone(), is_mut, cty.clone()));
                            hn
                        };
                        lifted_params.push(ParamDecl {
                            is_inout: is_mut,
                            is_comptime: false,
                            is_variadic: false,
                            name: cname.clone(),
                            ty: cty.clone(),
                            predicate: None,
                            default: None,
                            span: sp,
                        });
                        slot_caps.push((cname, hof_cap_name, is_mut, cty));
                    }
                    for (j, lp) in lam_params.iter().enumerate() {
                        let pty = lp
                            .ty
                            .clone()
                            .or_else(|| fn_param_tys.get(j).cloned())
                            .unwrap_or_else(|| named_ty("Any", lp.span));
                        let is_io = lp.is_inout
                            || fn_contract
                                .as_ref()
                                .and_then(|c| c.param_inout.get(j).copied())
                                .unwrap_or(false);
                        lifted_params.push(ParamDecl {
                            is_inout: is_io,
                            is_comptime: false,
                            is_variadic: false,
                            name: lp.name.clone(),
                            ty: pty,
                            predicate: None,
                            default: None,
                            span: lp.span,
                        });
                    }
                    let lifted_ret = lam_ret.clone().or(fn_ret_ty);
                    let lifted_body = match &lam_body.kind {
                        ExprKind::Block(b) => b.clone(),
                        _ => Block {
                            stmts: Vec::new(),
                            tail: Some(lam_body.clone()),
                            span: lam_body.span,
                        },
                    };
                    let lifted_fn = FnDecl {
                        attrs: Vec::new(),
                        is_pub: false,
                        is_pub_pkg: false,
                        is_pure: fn_contract.as_ref().is_some_and(|c| c.is_pure),
                        is_async: false,
                        is_test: false,
                        is_unsafe: false,
                        is_comptime: false,
                        is_ghost: false,
                        name: lam_fn_name.clone(),
                        type_params: Vec::new(),
                        type_param_bounds: BTreeMap::new(),
                        type_param_where: BTreeMap::new(),
                        params: lifted_params.clone(),
                        ret_ty: lifted_ret.clone(),
                        effects: Vec::new(),
                        requires: Vec::new(),
                        ensures: Vec::new(),
                        decreases: Vec::new(),
                        body: lifted_body,
                        span: arg_expr.span,
                    };
                    let io_idxs: Vec<usize> = lifted_params
                        .iter()
                        .enumerate()
                        .filter(|(_, p)| p.is_inout)
                        .map(|(i, _)| i)
                        .collect();
                    if !io_idxs.is_empty() {
                        self.fn_inout_params.insert(lam_fn_name.clone(), io_idxs);
                    }
                    if let Some(rt) = lifted_ret {
                        self.fn_ret_tys.insert(lam_fn_name.clone(), rt);
                    }
                    self.fn_decls.insert(lam_fn_name.clone(), lifted_fn.clone());
                    self.generated_fns.push(lifted_fn);
                    slot_targets.insert(
                        slot_idx,
                        SlotTarget::LiftedLambda {
                            lam_fn_name,
                            captures: slot_caps,
                        },
                    );
                }
                _ => return None,
            }
        }

        let mut all_cap_hof_names: Vec<String> = Vec::new();
        for (caller_var, (hof_cap_name, is_mut, cty)) in &cap_map {
            extra_hof_params.push(ParamDecl {
                is_inout: *is_mut,
                is_comptime: false,
                is_variadic: false,
                name: hof_cap_name.clone(),
                ty: cty.clone(),
                predicate: None,
                default: None,
                span: sp,
            });
            extra_caller_args.push(CallArg {
                name: None,
                value: Expr {
                    kind: ExprKind::Ident(caller_var.clone()),
                    span: sp,
                    id: NodeId::DUMMY,
                },
            });
            all_cap_hof_names.push(hof_cap_name.clone());
        }

        let mut spec_params = Vec::new();
        let mut param_rewrites: BTreeMap<String, (String, Vec<String>)> = BTreeMap::new();
        let mut removed_param_names: BTreeSet<String> = BTreeSet::new();
        let mut new_caller_args = Vec::new();
        for (i, p) in hof_decl.params.iter().enumerate() {
            if let Some(st) = slot_targets.get(&i) {
                removed_param_names.insert(p.name.clone());
                match st {
                    SlotTarget::NamedFn(tname) => {
                        param_rewrites.insert(p.name.clone(), (tname.clone(), Vec::new()));
                    }
                    SlotTarget::LiftedLambda {
                        lam_fn_name,
                        captures,
                    } => {
                        let cap_hof_names: Vec<String> =
                            captures.iter().map(|(_, hn, _, _)| hn.clone()).collect();
                        param_rewrites.insert(p.name.clone(), (lam_fn_name.clone(), cap_hof_names));
                    }
                }
            } else {
                spec_params.push(p.clone());
                new_caller_args.push(args[i].clone());
            }
        }
        spec_params.extend(extra_hof_params);
        new_caller_args.extend(extra_caller_args);

        let mut spec_body = hof_decl.body.clone();
        let removed_slot_params: BTreeMap<usize, String> = slots
            .iter()
            .map(|&idx| (idx, hof_decl.params[idx].name.clone()))
            .collect();
        let rw = HofBodyRewriter {
            orig_hof_name: &hof_decl.name,
            spec_hof_name: &spec_name,
            removed_slot_params: &removed_slot_params,
            cap_hof_names: &all_cap_hof_names,
        };
        rw.rewrite_block(&mut spec_body, &param_rewrites);

        let filter_contract = |cs: &[Expr]| -> Vec<Expr> {
            cs.iter()
                .filter(|c| {
                    let mut f = BTreeSet::new();
                    collect_free_idents_expr(c, &BTreeSet::new(), &mut f);
                    f.is_disjoint(&removed_param_names)
                })
                .cloned()
                .collect()
        };

        let spec_fn = FnDecl {
            attrs: hof_decl
                .attrs
                .iter()
                .filter(|a| a.name != "ffi.export" && a.name != "test")
                .cloned()
                .collect(),
            is_pub: false,
            is_pub_pkg: false,
            is_pure: hof_decl.is_pure,
            is_async: hof_decl.is_async,
            is_test: false,
            is_unsafe: hof_decl.is_unsafe,
            is_comptime: false,
            is_ghost: false,
            name: spec_name.clone(),
            type_params: Vec::new(),
            type_param_bounds: BTreeMap::new(),
            type_param_where: BTreeMap::new(),
            params: spec_params.clone(),
            ret_ty: hof_decl.ret_ty.clone(),
            effects: hof_decl.effects.clone(),
            requires: filter_contract(&hof_decl.requires),
            ensures: filter_contract(&hof_decl.ensures),
            decreases: hof_decl.decreases.clone(),
            body: spec_body,
            span: hof_decl.span,
        };
        let io_idxs: Vec<usize> = spec_params
            .iter()
            .enumerate()
            .filter(|(_, p)| p.is_inout)
            .map(|(i, _)| i)
            .collect();
        if !io_idxs.is_empty() {
            self.fn_inout_params.insert(spec_name.clone(), io_idxs);
        }
        if let Some(rt) = &hof_decl.ret_ty {
            self.fn_ret_tys.insert(spec_name.clone(), rt.clone());
        }
        self.fn_decls.insert(spec_name.clone(), spec_fn.clone());
        self.generated_fns.push(spec_fn);
        self.specialized_hofs.insert(hof_decl.name.clone());

        let spec_muts: BTreeSet<String> = cap_map
            .iter()
            .filter(|(_, (_, is_mut, _))| *is_mut)
            .map(|(cname, _)| cname.clone())
            .collect();
        Some((
            Expr {
                kind: ExprKind::Call {
                    callee: Box::new(Expr {
                        kind: ExprKind::Ident(spec_name),
                        span: sp,
                        id: NodeId::DUMMY,
                    }),
                    args: new_caller_args,
                },
                span: sp,
                id: NodeId::DUMMY,
            },
            spec_muts,
        ))
    }
}

struct HofBodyRewriter<'a> {
    orig_hof_name: &'a str,
    spec_hof_name: &'a str,
    removed_slot_params: &'a BTreeMap<usize, String>,
    cap_hof_names: &'a [String],
}

impl<'a> HofBodyRewriter<'a> {
    fn rewrite_block(
        &self,
        blk: &mut Block,
        param_rewrites: &BTreeMap<String, (String, Vec<String>)>,
    ) {
        let mut active = param_rewrites.clone();
        for stmt in &mut blk.stmts {
            match stmt {
                Stmt::Let { name, value, .. } => {
                    self.rewrite_expr(value, &active);
                    active.remove(name);
                }
                Stmt::LetTuple { names, value, .. } => {
                    self.rewrite_expr(value, &active);
                    for n in names {
                        active.remove(n);
                    }
                }
                Stmt::LetRecord { fields, value, .. } => {
                    self.rewrite_expr(value, &active);
                    for (_, b, _) in fields {
                        active.remove(b);
                    }
                }
                Stmt::Assign { target, value, .. } => {
                    self.rewrite_expr(target, &active);
                    self.rewrite_expr(value, &active);
                }
                Stmt::Return { value: Some(v), .. } => {
                    self.rewrite_expr(v, &active);
                }
                Stmt::Break { value: Some(v), .. } => {
                    self.rewrite_expr(v, &active);
                }
                Stmt::Expr { expr, .. } => self.rewrite_expr(expr, &active),
                Stmt::While { cond, body, .. } => {
                    self.rewrite_expr(cond, &active);
                    self.rewrite_block(body, &active);
                }
                Stmt::For {
                    binding,
                    iter,
                    step,
                    body,
                    ..
                } => {
                    self.rewrite_expr(iter, &active);
                    if let Some(s) = step {
                        self.rewrite_expr(s, &active);
                    }
                    let mut inner = active.clone();
                    match binding {
                        ForBinding::Ident(n) => {
                            inner.remove(n);
                        }
                        ForBinding::Tuple(ns) => {
                            for n in ns {
                                inner.remove(n);
                            }
                        }
                    }
                    self.rewrite_block(body, &inner);
                }
                Stmt::Defer { body, .. } | Stmt::Phase { body, .. } => {
                    self.rewrite_block(body, &active);
                }
                _ => {}
            }
        }
        if let Some(tail) = &mut blk.tail {
            self.rewrite_expr(tail, &active);
        }
    }

    fn rewrite_expr(&self, expr: &mut Expr, active: &BTreeMap<String, (String, Vec<String>)>) {
        let sp = expr.span;
        match &mut expr.kind {
            ExprKind::Call { callee, args } => {
                for a in args.iter_mut() {
                    self.rewrite_expr(&mut a.value, active);
                }
                if let ExprKind::Ident(cname) = &callee.kind {
                    if let Some((target_fn, caps)) = active.get(cname) {
                        callee.kind = ExprKind::Ident(target_fn.clone());
                        callee.id = NodeId::DUMMY;
                        expr.id = NodeId::DUMMY;
                        if !caps.is_empty() {
                            let mut new_args: Vec<CallArg> = caps
                                .iter()
                                .map(|cn| CallArg {
                                    name: None,
                                    value: Expr {
                                        kind: ExprKind::Ident(cn.clone()),
                                        span: sp,
                                        id: NodeId::DUMMY,
                                    },
                                })
                                .collect();
                            new_args.append(args);
                            *args = new_args;
                        }
                        return;
                    }
                    if cname == self.orig_hof_name
                        && self.removed_slot_params.iter().all(|(&idx, orig_pname)| {
                            args.get(idx).is_some_and(|a| {
                                a.name.is_none()
                                    && matches!(
                                        &a.value.kind,
                                        ExprKind::Ident(id)
                                            if id == orig_pname && active.contains_key(id)
                                    )
                            })
                        })
                    {
                        callee.kind = ExprKind::Ident(self.spec_hof_name.to_string());
                        callee.id = NodeId::DUMMY;
                        expr.id = NodeId::DUMMY;
                        let mut new_args = Vec::new();
                        for (i, a) in args.iter().enumerate() {
                            if !self.removed_slot_params.contains_key(&i) {
                                new_args.push(a.clone());
                            }
                        }
                        for cn in self.cap_hof_names {
                            new_args.push(CallArg {
                                name: None,
                                value: Expr {
                                    kind: ExprKind::Ident(cn.clone()),
                                    span: sp,
                                    id: NodeId::DUMMY,
                                },
                            });
                        }
                        *args = new_args;
                        return;
                    }
                }
                self.rewrite_expr(callee, active);
            }
            ExprKind::Binary { left, right, .. } => {
                self.rewrite_expr(left, active);
                self.rewrite_expr(right, active);
            }
            ExprKind::Unary { expr: e, .. }
            | ExprKind::Try(e)
            | ExprKind::Cast { expr: e, .. }
            | ExprKind::TryCast { expr: e, .. }
            | ExprKind::Await(e)
            | ExprKind::Field { target: e, .. }
            | ExprKind::TupleIndex { target: e, .. }
            | ExprKind::ArrayRepeat { value: e, .. }
            | ExprKind::GenericInst { expr: e, .. } => self.rewrite_expr(e, active),
            ExprKind::Index { target, index } => {
                self.rewrite_expr(target, active);
                self.rewrite_expr(index, active);
            }
            ExprKind::Range { start, end } => {
                self.rewrite_expr(start, active);
                self.rewrite_expr(end, active);
            }
            ExprKind::Tuple(es) | ExprKind::List(es) => {
                for e in es {
                    self.rewrite_expr(e, active);
                }
            }
            ExprKind::RecordLit { fields, .. } => {
                for (_, v) in fields {
                    self.rewrite_expr(v, active);
                }
            }
            ExprKind::RecordUpdate { base, fields, .. } => {
                self.rewrite_expr(base, active);
                for (_, v) in fields {
                    self.rewrite_expr(v, active);
                }
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                self.rewrite_expr(cond, active);
                self.rewrite_block(then_block, active);
                if let Some(eb) = else_branch {
                    self.rewrite_expr(eb, active);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.rewrite_expr(scrutinee, active);
                for arm in arms {
                    let mut inner = active.clone();
                    let mut binds = BTreeSet::new();
                    for p in &arm.patterns {
                        collect_pattern_binds(p, &mut binds);
                    }
                    for b in binds {
                        inner.remove(&b);
                    }
                    if let Some(g) = &mut arm.guard {
                        self.rewrite_expr(g, &inner);
                    }
                    self.rewrite_expr(&mut arm.body, &inner);
                }
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
                self.rewrite_block(b, active);
            }
            ExprKind::Lambda { params, body, .. } => {
                let mut inner = active.clone();
                for p in params {
                    inner.remove(&p.name);
                }
                self.rewrite_expr(body, &inner);
            }
            _ => {}
        }
    }
}
