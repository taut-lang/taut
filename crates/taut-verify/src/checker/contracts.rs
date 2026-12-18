use super::*;

impl CheckerCtx {
    /// Unwraps a record literal, `RecordUpdate`, or record-update desugared block
    /// `{ let tmp = base; Rec { f = tmp.f, ... } }` back into `(record_name, substituted_fields)`
    /// so L0 & SMT `ensures` / `let` / `assign` checks see all `result.field == base.field` equalities.
    pub(super) fn unwrap_record_lit_or_update(
        &self,
        te: &Expr,
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> Option<(String, Vec<(String, Expr)>)> {
        match &te.kind {
            ExprKind::RecordLit { name, fields, .. } => {
                let mut out = fields.clone();
                if let Some(rec) = self.defs.records.get(name) {
                    let provided: BTreeSet<&str> =
                        fields.iter().map(|(k, _)| k.as_str()).collect();
                    for fd in &rec.fields {
                        if !provided.contains(fd.name.as_str())
                            && let Some(def) = &fd.default
                        {
                            out.push((fd.name.clone(), def.clone()));
                        }
                    }
                }
                Some((name.clone(), out))
            }
            ExprKind::RecordUpdate { name, base, fields, .. } => {
                let mut out = fields.clone();
                if let Some(rec) = self.defs.records.get(name) {
                    let overridden: BTreeSet<&str> = fields.iter().map(|(k, _)| k.as_str()).collect();
                    for fd in &rec.fields {
                        if !overridden.contains(fd.name.as_str()) {
                            out.push((
                                fd.name.clone(),
                                Expr {
                                    kind: ExprKind::Field {
                                        target: base.clone(),
                                        field: fd.name.clone(),
                                    },
                                    span: te.span,
                                 id: Default::default() },
                            ));
                        }
                    }
                }
                Some((name.clone(), out))
            }
            ExprKind::Block(blk) if blk.stmts.len() == 1 => {
                if let (
                    Stmt::Let {
                        name: tmp,
                        ty: tmp_ty,
                        value: base,
                        is_mut: false,
                        ..
                    },
                    Some(tail),
                ) = (&blk.stmts[0], blk.tail.as_deref())
                {
                    if expr_simple_path(base).is_some() {
                        if let ExprKind::RecordLit { name: rname, fields, .. } = &tail.kind {
                            let mut smap = BTreeMap::new();
                            smap.insert(tmp.clone(), base.clone());
                            let mut nc = non_callable_idents_from_type_map(var_types);
                            if self.defs.records.contains_key(rname)
                                || tmp_ty
                                    .as_ref()
                                    .is_some_and(type_expr_is_definitely_non_callable)
                                || expr_is_definitely_non_callable_in_scope(base, &nc)
                            {
                                nc.insert(tmp.clone());
                            }
                            let sub_fields = fields
                                .iter()
                                .map(|(fnm, fexpr)| {
                                    (
                                        fnm.clone(),
                                        substitute_expr_idents_with_non_callable(fexpr, &smap, &nc),
                                    )
                                })
                                .collect();
                            return Some((rname.clone(), sub_fields));
                        }
                    }
                }
                None
            }
            _ => None,
        }
    }

    /// Recognizes variant-conditional postconditions `match result { Ok(v) => P, Err(_) => Q }`
    /// or `match result { Some(v) => P, None => Q }`.
    pub(super) fn extract_result_match_ensures(
        ens: &Expr,
        ret_sym: &str,
    ) -> Option<Vec<(String, Option<String>, Expr)>> {
        let ExprKind::Match { scrutinee, arms } = &ens.kind else {
            return None;
        };
        if !matches!(&scrutinee.kind, ExprKind::Ident(s) if s == ret_sym) || arms.is_empty() {
            return None;
        }
        let mut out = Vec::with_capacity(arms.len());
        for arm in arms {
            if arm.guard.is_some() || arm.patterns.len() != 1 {
                return None;
            }
            match &arm.patterns[0] {
                Pattern::Wildcard(_) => {
                    out.push(("_".into(), None, arm.body.clone()));
                }
                Pattern::Ident(nm, _) => {
                    let short = nm.rsplit('.').next().unwrap_or(nm);
                    if short == "None" {
                        out.push(("None".into(), None, arm.body.clone()));
                    } else if short == "_" {
                        out.push(("_".into(), None, arm.body.clone()));
                    } else {
                        return None;
                    }
                }
                Pattern::Variant { name, binding, .. } => {
                    let short = name.rsplit('.').next().unwrap_or(name);
                    if !matches!(short, "Ok" | "Err" | "Some" | "None") {
                        return None;
                    }
                    let b = binding.as_ref().filter(|s| s.as_str() != "_").cloned();
                    out.push((short.to_string(), b, arm.body.clone()));
                }
                _ => return None,
            }
        }
        Some(out)
    }

    /// Extracts `(variant_tag, payload_expr_opt)` from a concrete `Ok(e)`/`Err(e)`/`Some(e)`/`None`
    /// expression (unwrapping single-tail blocks).
    pub(super) fn extract_result_variant_ctor(te: &Expr) -> Option<(String, Option<&Expr>)> {
        match &te.kind {
            ExprKind::Block(b) if b.stmts.is_empty() => {
                b.tail.as_deref().and_then(Self::extract_result_variant_ctor)
            }
            ExprKind::Ident(nm) => {
                let short = nm.rsplit('.').next().unwrap_or(nm);
                if short == "None" {
                    Some(("None".into(), None))
                } else {
                    None
                }
            }
            ExprKind::Field { target, field }
                if matches!(&target.kind, ExprKind::Ident(t) if t == "Option")
                    && field == "None" =>
            {
                Some(("None".into(), None))
            }
            ExprKind::Call { callee, args } if args.len() == 1 => {
                let tag_opt = match &callee.kind {
                    ExprKind::Ident(nm) => Some(nm.as_str()),
                    ExprKind::Field { target, field }
                        if matches!(&target.kind, ExprKind::Ident(t) if t == "Result" || t == "Option") =>
                    {
                        Some(field.as_str())
                    }
                    _ => None,
                };
                match tag_opt {
                    Some(t @ ("Ok" | "Err" | "Some")) => Some((t.to_string(), Some(&args[0].value))),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// Hygienically rewrites `Ident(binder)` -> `Ident(target)` inside `pred` (including receiver
    /// of `binder.field`), preserving all other identifiers.
    pub(super) fn subst_variant_binder(pred: &Expr, binder: &str, target: &str) -> Expr {
        let mut smap = BTreeMap::new();
        smap.insert(
            binder.to_string(),
            Expr {
                kind: ExprKind::Ident(target.to_string()),
                span: pred.span,
                id: Default::default(),
            },
        );
        let mut nc = BTreeSet::new();
        nc.insert(binder.to_string());
        nc.insert(target.to_string());
        substitute_expr_idents_with_non_callable(pred, &smap, &nc)
    }

    /// Registers dotted field paths referenced in `pred` into `smt_int_vars` and assumes `pred` in
    /// both `env` (L0) and `smt_premises` (L1).
    pub(super) fn assume_instantiated_variant_pred(
        &self,
        pred: &Expr,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &BTreeMap<String, TypeExpr>,
    ) {
        fn collect_field_paths(e: &Expr, out: &mut Vec<(String, Expr)>) {
            match &e.kind {
                ExprKind::Field { .. } => {
                    if let Some(p) = expr_simple_path(e) {
                        out.push((p, e.clone()));
                    }
                }
                ExprKind::Binary { left, right, .. } => {
                    collect_field_paths(left, out);
                    collect_field_paths(right, out);
                }
                ExprKind::Unary { expr, .. } | ExprKind::Cast { expr, .. } => {
                    collect_field_paths(expr, out);
                }
                ExprKind::Call { args, .. } => {
                    for a in args {
                        collect_field_paths(&a.value, out);
                    }
                }
                _ => {}
            }
        }
        let mut fpaths = Vec::new();
        collect_field_paths(pred, &mut fpaths);
        for (fp, fexpr) in fpaths {
            let fty = self.infer_expr_type(&fexpr, var_types);
            if self.is_repr_int_ty(&fty) {
                smt_int_vars.insert(fp);
            }
        }
        env.assume_expr(pred, None);
        env.assume_float_expr(pred, None);
        push_smt_premise_conjuncts(smt_premises, pred.clone(), BTreeMap::new(), true);
    }

    #[allow(clippy::too_many_arguments)]
    fn check_variant_match_ensures_arm(
        &mut self,
        f: &FnDecl,
        var_arms: &[(String, Option<String>, Expr)],
        tag: &str,
        payload_opt: Option<&Expr>,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        var_types: &BTreeMap<String, TypeExpr>,
        ens_span: Span,
    ) {
        let Some((_, binder_opt, body)) = var_arms
            .iter()
            .find(|(t, _, _)| t == tag || t == "_")
        else {
            self.acc.diagnostics.push(Diagnostic {
                code: "V1004".into(),
                message: format!(
                    "postcondition `ensures` on `{}` has no matching arm for `{}`",
                    f.name, tag
                ),
                span: ens_span,
                notes: vec![],
                counterexample: BTreeMap::new(),
                counterexample_kind: None,
            });
            return;
        };
        if matches!(&body.kind, ExprKind::Bool(true)) {
            let ob = format!("ensures `{}` arm on `{}`", tag, f.name);
            self.push_proof(
                ObligationKind::FunctionalContract,
                ObligationCategory::Postcondition,
                ProofTier::L0Fast,
                ens_span,
                ob,
            );
            return;
        }
        let mut arm_env = env.clone();
        let mut arm_smt_vars = smt_int_vars.clone();
        let mut arm_premises = smt_premises.to_vec();
        let mut arm_var_types = var_types.clone();
        let goal_expr = if let (Some(bname), Some(payload)) = (binder_opt, payload_opt) {
            let sym = self.fresh_internal_name(&format!("__res_{}", bname));
            let pty = self.infer_expr_type(payload, var_types);
            arm_var_types.insert(sym.clone(), pty.clone());
            self.assume_type_facts(&sym, &pty, &mut arm_env, &mut arm_smt_vars, &mut arm_premises);
            if let Some((_, fields)) = self.unwrap_record_lit_or_update(payload, var_types) {
                for (fname, fexpr) in fields {
                    let fkey = format!("{}.{}", sym, fname);
                    let fty = self.infer_expr_type(&fexpr, var_types);
                    let fabs = self.eval_checked_expr_abs_int(&fexpr, env);
                    arm_env.set_int(fkey.clone(), fabs);
                    if self.is_repr_int_ty(&fty) {
                        arm_smt_vars.insert(fkey.clone());
                        if let Some(fp) = expr_simple_path(&fexpr) {
                            arm_env.diffs.insert((fkey.clone(), fp.clone()), 0);
                            arm_env.diffs.insert((fp.clone(), fkey.clone()), 0);
                            arm_smt_vars.insert(fp);
                        }
                        if self.expr_smt_encodable(&fexpr) {
                            arm_premises.push((
                                Self::make_bind_eq(fkey, fexpr.clone(), fexpr.span),
                                BTreeMap::new(),
                            ));
                        }
                    } else if self.is_bool_ty(&fty) && self.expr_smt_encodable(&fexpr) {
                        arm_premises.push((
                            Self::make_bind_eq(fkey, fexpr.clone(), fexpr.span),
                            BTreeMap::new(),
                        ));
                    }
                }
            } else if let Some(src_path) = expr_simple_path(payload) {
                if let TypeExpr::Named { name: rname, .. } = self.resolve_base_type(&pty)
                    && let Some(rec) = self.defs.records.get(&rname).cloned()
                {
                    for fd in &rec.fields {
                        if self.is_repr_int_ty(&fd.ty) {
                            let dst_k = format!("{}.{}", sym, fd.name);
                            let src_k = format!("{}.{}", src_path, fd.name);
                            arm_env.set_int(dst_k.clone(), env.get_int(&src_k));
                            arm_env.diffs.insert((dst_k.clone(), src_k.clone()), 0);
                            arm_env.diffs.insert((src_k.clone(), dst_k.clone()), 0);
                            arm_smt_vars.insert(dst_k.clone());
                            arm_smt_vars.insert(src_k.clone());
                            arm_premises.push((
                                Self::make_bind_eq(
                                    dst_k,
                                    Expr {
                                        kind: ExprKind::Ident(src_k),
                                        span: payload.span,
                                        id: Default::default(),
                                    },
                                    payload.span,
                                ),
                                BTreeMap::new(),
                            ));
                        }
                    }
                } else if self.is_repr_int_ty(&pty) {
                    arm_env.set_int(sym.clone(), self.eval_checked_expr_abs_int(payload, env));
                    arm_env.diffs.insert((sym.clone(), src_path.clone()), 0);
                    arm_env.diffs.insert((src_path.clone(), sym.clone()), 0);
                    arm_smt_vars.insert(sym.clone());
                    arm_smt_vars.insert(src_path);
                    arm_premises.push((
                        Self::make_bind_eq(sym.clone(), payload.clone(), payload.span),
                        BTreeMap::new(),
                    ));
                }
            } else if self.is_repr_int_ty(&pty) && self.expr_smt_encodable(payload) {
                arm_env.set_int(sym.clone(), self.eval_checked_expr_abs_int(payload, env));
                arm_smt_vars.insert(sym.clone());
                arm_premises.push((
                    Self::make_bind_eq(sym.clone(), payload.clone(), payload.span),
                    BTreeMap::new(),
                ));
            }
            Self::subst_variant_binder(body, bname, &sym)
        } else {
            body.clone()
        };
        self.check_predicate_obligation(
            &goal_expr,
            None,
            &arm_env,
            &arm_smt_vars,
            &arm_premises,
            &format!("ensures `{}` arm on `{}`", tag, f.name),
            "V1004",
            "V1005",
            ens_span,
        );
    }

    pub(super) fn check_ensures(
        &mut self,
        f: &FnDecl,
        ens: &Expr,
        tail_expr: Option<&Expr>,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        var_types: &BTreeMap<String, TypeExpr>,
    ) {
        let ens_folded = self.fold_comptime_type_exprs_for_proof(ens, var_types);
        let ens = &ens_folded;
        let tail_folded = tail_expr.map(|te| self.fold_comptime_type_exprs_for_proof(te, var_types));
        let tail_expr = tail_folded.as_ref();
        // Isolate postcondition return symbol `result` from any user parameter/const named `result`!
        let result_collides = var_types.contains_key("result") || self.defs.consts.contains_key("result");
        let ret_sym = if result_collides {
            self.fresh_internal_name("__ret")
        } else {
            "result".to_string()
        };
        let mut ens_subst = BTreeMap::new();
        if result_collides {
            ens_subst.insert("result".to_string(), ret_sym.clone());
        }
        let ens_nc = non_callable_idents_from_type_map(var_types);
        let ens_for_l0 = if result_collides {
            let mut emap = BTreeMap::new();
            emap.insert(
                "result".to_string(),
                Expr {
                    kind: ExprKind::Ident(ret_sym.clone()),
                    span: ens.span,
                 id: Default::default() },
            );
            substitute_expr_idents_with_non_callable(ens, &emap, &ens_nc)
        } else {
            ens.clone()
        };

        let mut check_env = env.clone();
        check_env.remove_var_and_fields(&ret_sym);
        // DEF-233: Variant-conditional `ensures match result { Ok(v) => P, Err(_) => Q }` /
        // `match result { Some(v) => P, None => Q }`: discharge matching arm directly against the
        // concrete variant payload (`Ok(e)`/`Err(e)`/`Some(e)`/`None`) without requiring Z3 to
        // encode generic `Result[Record, Text]` datatypes!
        if let Some(var_arms) = Self::extract_result_match_ensures(&ens_for_l0, &ret_sym)
            && let Some(te) = tail_expr
            && let Some((tag, payload_opt)) = Self::extract_result_variant_ctor(te)
        {
            self.check_variant_match_ensures_arm(
                f,
                &var_arms,
                &tag,
                payload_opt,
                env,
                smt_int_vars,
                smt_premises,
                var_types,
                ens.span,
            );
            return;
        }
        // DEF-98: Seed record return field type invariants (including `@distinct ... where` fields)
        // on `result.<field>` so `ensures result.idx.raw() >= -1` works across `if`/`match`/record returns.
        let mut ret_rec_smt_vars: BTreeSet<String> = BTreeSet::new();
        let mut ret_rec_smt_prems: Vec<(Expr, BTreeMap<String, String>)> = Vec::new();
        if let Some(rt) = &f.ret_ty
            && let TypeExpr::Named { name: rname, .. } = self.resolve_base_type(rt)
            && let Some(rec) = self.defs.records.get(&rname).cloned()
        {
            let mut tmp_reals = BTreeSet::new();
            for fld in &rec.fields {
                let rf = format!("{}.{}", ret_sym, fld.name);
                self.assume_type_facts_readonly(
                    &rf,
                    &fld.ty,
                    &mut check_env,
                    &mut ret_rec_smt_vars,
                    &mut tmp_reals,
                    &mut ret_rec_smt_prems,
                );
            }
            for wc in &rec.where_clauses {
                let rewritten = substitute_field_idents(wc, &rec.fields, &ret_sym);
                check_env.assume_expr(&rewritten, Some(&ret_sym));
                push_smt_premise_conjuncts(&mut ret_rec_smt_prems, rewritten, BTreeMap::new(), false);
            }
        }
        if let Some(te) = tail_expr {
            let abs = self.eval_checked_expr_abs_int(te, env);
            check_env.set_int(ret_sym.clone(), abs);
            if let Some((bm, bp)) = env.eval_bit_mask(te, None) {
                check_env.set_bit_mask(ret_sym.clone(), bm, bp);
            }
            if let Some(pack) = env.extract_bit_pack(te, None)
                && !pack.mentions_var(&ret_sym)
            {
                check_env.bit_pack_bindings.insert(ret_sym.clone(), pack);
            }
            if let Some(unpacked) = env.simplify_bit_unpack(te, None) {
                let unpack_eq = Expr::new(
                    ExprKind::Binary {
                        op: BinOp::Eq,
                        left: Box::new(Expr::new(ExprKind::Ident(ret_sym.clone()), te.span)),
                        right: Box::new(unpacked),
                    },
                    te.span,
                );
                check_env.assume_expr(&unpack_eq, None);
            } else if let Some(lin_te) = Some(env.distinct_ctor_arg(te).unwrap_or(te))
                && taut_prove::l0::L0Env::extract_linear_form(lin_te, None).is_some()
            {
                let lin_eq = Expr::new(
                    ExprKind::Binary {
                        op: BinOp::Eq,
                        left: Box::new(Expr::new(ExprKind::Ident(ret_sym.clone()), te.span)),
                        right: Box::new(lin_te.clone()),
                    },
                    te.span,
                );
                check_env.assume_expr(&lin_eq, None);
            }
            if matches!(f.ret_ty.as_ref().map(|rt| self.resolve_base_type(rt).display_name()).as_deref(), Some("Bool")) {
                match env.check_predicate(te, None) {
                    L0Result::Proved => {
                        check_env.bools.insert(ret_sym.clone(), true);
                    }
                    L0Result::Disproved(_) => {
                        check_env.bools.insert(ret_sym.clone(), false);
                    }
                    L0Result::Unknown => {}
                }
            }
            if let Some(rt) = &f.ret_ty
                && let TypeExpr::Named { name: rname, .. } = self.resolve_repr_type(rt)
                && let Some(sk) = ScalarKind::from_name(&rname)
                && sk.is_int()
            {
                check_env.int_kinds.insert(ret_sym.clone(), sk);
            }
            if let Some(sk) = f
                .ret_ty
                .as_ref()
                .and_then(|rt| self.float_scalar_of_ty(rt))
                .or_else(|| env.expr_float_scalar(te, None))
            {
                check_env.float_precisions.insert(ret_sym.clone(), sk);
                if env.eval_is_finite_with_prec(te, None, Some(sk)) {
                    check_env.finite_floats.insert(ret_sym.clone());
                }
                if let Some((lo, hi)) = env.eval_abs_float_with_prec(te, None, Some(sk)) {
                    check_env.floats.insert(ret_sym.clone(), (lo, hi));
                }
            }
            if let Some((_, fields)) = self.unwrap_record_lit_or_update(te, var_types) {
                for (fname, fexpr) in &fields {
                    let rf = format!("{}.{}", ret_sym, fname);
                    check_env.set_int(rf.clone(), self.eval_checked_expr_abs_int(fexpr, env));
                    if let Some(fp) = expr_simple_path(fexpr) {
                        check_env.diffs.insert((rf.clone(), fp.clone()), 0);
                        check_env.diffs.insert((fp.clone(), rf.clone()), 0);
                        let rlk = format!("__len__{}__{}", ret_sym, fname);
                        let slk = format!("__len__{}", fp.replace('.', "__"));
                        check_env.set_int(rlk.clone(), env.get_int(&slk));
                        check_env.diffs.insert((rlk.clone(), slk.clone()), 0);
                        check_env.diffs.insert((slk.clone(), rlk.clone()), 0);
                        if let Some(prods) = env.product_lbs.get(&slk).cloned() {
                            for (a, b) in prods {
                                check_env.record_product_lb(rlk.clone(), a, b);
                            }
                        }
                    } else if let ExprKind::List(elems) = &fexpr.kind {
                        let n = elems.len() as i128;
                        let rlk = format!("__len__{}__{}", ret_sym, fname);
                        check_env.set_int(rlk, AbsInt::exact(n));
                        check_env.set_int(format!("len({}.{})", ret_sym, fname), AbsInt::exact(n));
                    } else if let ExprKind::ArrayRepeat { len, .. } = &fexpr.kind {
                        let n = *len as i128;
                        let rlk = format!("__len__{}__{}", ret_sym, fname);
                        check_env.set_int(rlk, AbsInt::exact(n));
                        check_env.set_int(format!("len({}.{})", ret_sym, fname), AbsInt::exact(n));
                    }
                }
            } else if let ExprKind::Tuple(elems) = &te.kind {
                for (tidx, eexpr) in elems.iter().enumerate() {
                    let rt = format!("{}.{}", ret_sym, tidx);
                    check_env.set_int(rt.clone(), self.eval_checked_expr_abs_int(eexpr, env));
                    if let Some(ep) = expr_simple_path(eexpr) {
                        check_env.diffs.insert((rt.clone(), ep.clone()), 0);
                        check_env.diffs.insert((ep.clone(), rt.clone()), 0);
                    }
                }
            } else if let ExprKind::Ident(src_name) = &te.kind
                && let Some(TypeExpr::Named { name: rname, .. }) =
                    f.ret_ty.as_ref().map(|rt| self.resolve_base_type(rt))
                && let Some(rec) = self.defs.records.get(&rname).cloned()
            {
                for fld in &rec.fields {
                    let rf = format!("{}.{}", ret_sym, fld.name);
                    let sf = format!("{}.{}", src_name, fld.name);
                    check_env.set_int(rf.clone(), env.get_int(&sf));
                    check_env.diffs.insert((rf.clone(), sf.clone()), 0);
                    check_env.diffs.insert((sf, rf), 0);
                }
            } else if let ExprKind::Ident(src_name) = &te.kind
                && let Some(TypeExpr::Tuple(telems, _)) =
                    f.ret_ty.as_ref().map(|rt| self.resolve_base_type(rt))
            {
                for tidx in 0..telems.len() {
                    let rt = format!("{}.{}", ret_sym, tidx);
                    let st = format!("{}.{}", src_name, tidx);
                    check_env.set_int(rt.clone(), env.get_int(&st));
                    check_env.diffs.insert((rt.clone(), st.clone()), 0);
                    check_env.diffs.insert((st, rt), 0);
                }
            } else {
                // Propagate symbolic length `__len__<ret_sym>` for direct List/Text/Bytes/Array returns!
                let rlk = format!("__len__{}", ret_sym);
                match &te.kind {
                    ExprKind::ArrayRepeat { len, .. } => {
                        check_env.set_int(rlk, AbsInt::exact(*len as i128));
                    }
                    ExprKind::List(elems) => {
                        check_env.set_int(rlk, AbsInt::exact(elems.len() as i128));
                    }
                    ExprKind::Call { callee, args }
                        if (is_list_filled_callee(callee) || is_bytes_filled_callee(callee))
                            && args.len() == 2 =>
                    {
                        let n_abs = env.eval_abs_int(&args[0].value, None);
                        if n_abs.interval.min >= 0 {
                            check_env.set_int(rlk.clone(), n_abs);
                            if let ExprKind::Ident(nvar) = &args[0].value.kind {
                                check_env.diffs.insert((rlk.clone(), nvar.clone()), 0);
                                check_env.diffs.insert((nvar.clone(), rlk.clone()), 0);
                            }
                        }
                    }
                    ExprKind::Call { callee, args }
                        if matches!(&callee.kind, ExprKind::Ident(fnm) if fnm == "push")
                            && args.len() == 2 =>
                    {
                        if let Some(fp) = expr_simple_path(&args[0].value) {
                            let slk = format!("__len__{}", fp.replace('.', "__"));
                            let sl_abs = env.get_int(&slk);
                            check_env.set_int(
                                rlk,
                                AbsInt::top().refine_interval(sl_abs.interval.add(Interval::exact(1))),
                            );
                        }
                    }
                    _ => {
                        if taut_prove::l0::parse_bytes_write_call(te).is_some() {
                            check_env.bind_bytes_from_expr(&ret_sym, te, None);
                        } else if let Some(fp) = expr_simple_path(te) {
                            let slk = format!("__len__{}", fp.replace('.', "__"));
                            check_env.set_int(rlk.clone(), env.get_int(&slk));
                            check_env.diffs.insert((rlk.clone(), slk.clone()), 0);
                            check_env.diffs.insert((slk.clone(), rlk.clone()), 0);
                            if let Some(prods) = env.product_lbs.get(&slk).cloned() {
                                for (a, b) in prods {
                                    check_env.record_product_lb(rlk.clone(), a, b);
                                }
                            }
                            if f.ret_ty.as_ref().is_some_and(|rt| {
                                matches!(
                                    self.resolve_base_type(rt),
                                    TypeExpr::Named { name, .. } if name == "Bytes"
                                )
                            }) {
                                check_env.copy_bytes_state(&fp, &ret_sym);
                            }
                        } else if let Some(crs) = self
                            .fn_state.cur_call_ret_syms
                            .get(&(te.span.start, te.span.end))
                            .cloned()
                        {
                            check_env.rename_symbol(&crs, &ret_sym);
                        }
                    }
                }
            }
        }

        let ens_self_var = if f.params.iter().any(|p| p.name == "self") {
            None
        } else {
            Some(ret_sym.as_str())
        };
        let ens_for_l0_eval = if let Some(te) = tail_expr
            && !expr_mentions_ident(te, &ret_sym)
            && taut_prove::l0::is_bytes_read_expr(te)
        {
            let mut sm = BTreeMap::new();
            sm.insert(ret_sym.clone(), te.clone());
            substitute_expr_idents_with_non_callable(&ens_for_l0, &sm, &ens_nc)
        } else {
            ens_for_l0.clone()
        };
        match check_env.check_predicate(&ens_for_l0_eval, ens_self_var) {
            L0Result::Proved => {
                self.audit_l0_predicate_kernel(
                    &ens_for_l0,
                    ens_self_var,
                    &check_env,
                    smt_premises,
                    &format!("ensures on `{}`", f.name),
                );
                let ens_kind = if expr_contains_old(ens) || f.params.iter().any(|p| p.is_inout) {
                    ObligationKind::StateTransition
                } else {
                    ObligationKind::FunctionalContract
                };
                self.push_proof(
                    ens_kind,
                    ObligationCategory::Postcondition,
                    ProofTier::L0Fast,
                    ens.span,
                    format!("ensures on `{}`", f.name),
                );
                return;
            }
            L0Result::Disproved(reason) => {
                self.acc.diagnostics.push(Diagnostic {
                    code: "V1004".into(),
                    message: format!("postcondition `ensures` violated on `{}`", f.name),
                    span: ens.span,
                    notes: vec![reason],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
                return;
            }
            L0Result::Unknown => {}
        }

        let mut q = self.new_smt_query();
        self.declare_query_vars(&mut q, smt_int_vars);
        // DEF-98: Declare record return fields (`result__<field>`) including `@distinct` scalar
        // fields and assume their field type refinements in `q`.
        if let Some(rt) = &f.ret_ty
            && let TypeExpr::Named { name: rname, .. } = self.resolve_base_type(rt)
            && let Some(rec) = self.defs.records.get(&rname).cloned()
        {
            for fld in &rec.fields {
                let rf_smt = format!("{}__{}", ret_sym, fld.name);
                let repr_fty = self.resolve_repr_type(&fld.ty);
                if let Some(fsort) = self.float_sort_of_ty(&repr_fty) {
                    match fsort {
                        crate::smt::SmtSort::Float32 => q.declare_f32(rf_smt),
                        _ => q.declare_f64(rf_smt),
                    }
                } else if self.is_bool_ty(&repr_fty) {
                    q.declare_bool(rf_smt);
                } else if self.is_repr_int_ty(&fld.ty) {
                    q.declare_int(rf_smt.clone());
                    if let TypeExpr::Named { name: tname, .. } = self.resolve_repr_type(&fld.ty)
                        && let Some(sk) = ScalarKind::from_name(&tname).filter(|sk| sk.is_int())
                    {
                        q.set_int_var_kind(rf_smt, sk);
                    }
                } else if let Some(esk) = self.container_elem_scalar_kind(&fld.ty) {
                    q.set_elem_int_kind(format!("{}.{}", ret_sym, fld.name), esk);
                }
            }
            for v in &ret_rec_smt_vars {
                let sv = v.replace('.', "__");
                if sv != "_" && !self.fn_state.cur_float_sorts.contains_key(v) && !self.fn_state.cur_bool_vars.contains(v) {
                    q.declare_int(sv);
                }
            }
            for (p, s) in &ret_rec_smt_prems {
                let _ = q.add_premise_expr(p, s);
            }
        }
        let ret_fp_sort = f.ret_ty.as_ref().and_then(|rt| self.float_sort_of_ty(rt));
        if let Some(fsort) = ret_fp_sort {
            match fsort {
                crate::smt::SmtSort::Float32 => q.declare_f32(ret_sym.clone()),
                _ => q.declare_f64(ret_sym.clone()),
            }
        } else if f.ret_ty.as_ref().is_some_and(|rt| self.is_bool_ty(rt)) {
            q.declare_bool(ret_sym.clone());
        } else if let Some(ename) = f
            .ret_ty
            .as_ref()
            .and_then(|rt| self.smt.adt_registry.adt_name_for_type(rt, &self.defs.type_aliases))
        {
            q.declare_adt(ret_sym.clone(), ename);
        } else if let Some(gvs) = f
            .ret_ty
            .as_ref()
            .and_then(|rt| self.ghost_view_sort_of_ty(rt))
        {
            match gvs {
                crate::smt::SmtSort::IntSeq => q.declare_int_seq(ret_sym.clone()),
                crate::smt::SmtSort::IntArray => q.declare_int_array(ret_sym.clone()),
                crate::smt::SmtSort::IntSet => q.declare_int_set(ret_sym.clone()),
                crate::smt::SmtSort::IntMultiset => q.declare_int_multiset(ret_sym.clone()),
                crate::smt::SmtSort::OptionInt => q.declare_option_int(ret_sym.clone()),
                crate::smt::SmtSort::ResultInt => q.declare_result_int(ret_sym.clone()),
                _ => q.declare_int(ret_sym.clone()),
            }
        } else {
            q.declare_int(ret_sym.clone());
            if let Some(rt) = f.ret_ty.as_ref() {
                if let Some(sk) = self
                    .scalar_kind_of_ty(rt)
                    .or_else(|| match self.resolve_repr_type(rt) {
                        TypeExpr::Named { ref name, .. } => ScalarKind::from_name(name)
                            .or_else(|| self.smt.smt_bitfields.get(name).map(|bfl| bfl.backing)),
                        _ => None,
                    })
                    .filter(|sk| sk.is_int())
                {
                    q.set_int_var_kind(ret_sym.clone(), sk);
                } else if let Some(esk) = self.container_elem_scalar_kind(rt) {
                    q.set_elem_int_kind(ret_sym.clone(), esk);
                }
            }
        }
        let mut dropped_call_contract_premise = false;
        for (p, s) in smt_premises {
            if q.add_premise_expr(p, s).is_err()
                && s.is_empty()
                && expr_mentions_call_ret_sym(p)
            {
                dropped_call_contract_premise = true;
            }
        }
        if let Some(te) = tail_expr {
            if let Some((rname, fields)) = self.unwrap_record_lit_or_update(te, var_types) {
                let rec_decl = self.defs.records.get(&rname).cloned();
                for (fname, fexpr) in &fields {
                    let rf_smt = format!("{}__{}", ret_sym, fname);
                    let fty = rec_decl
                        .as_ref()
                        .and_then(|r| r.fields.iter().find(|fld| fld.name == *fname))
                        .map(|fld| fld.ty.clone())
                        .unwrap_or_else(|| self.infer_expr_type(fexpr, var_types));
                    let fexpr_res = self.replace_call_ret_syms(fexpr);
                    let repr_fty = self.resolve_repr_type(&fty);
                    if q.is_expr_declared(&fexpr_res, &BTreeMap::new()) {
                        if let Some(fsort) = self.float_sort_of_ty(&repr_fty) {
                            match fsort {
                                crate::smt::SmtSort::Float32 => q.declare_f32(rf_smt.clone()),
                                _ => q.declare_f64(rf_smt.clone()),
                            }
                            let _ = q.add_binding_eq(&rf_smt, &fexpr_res, &BTreeMap::new());
                        } else if self.is_bool_ty(&repr_fty) {
                            q.declare_bool(rf_smt.clone());
                            let _ = q.add_binding_eq(&rf_smt, &fexpr_res, &BTreeMap::new());
                        } else if self.is_repr_int_ty(&fty) {
                            q.declare_int(rf_smt.clone());
                            let _ = q.add_binding_eq(&rf_smt, &fexpr_res, &BTreeMap::new());
                        }
                    }
                    if let Some(fp) = expr_simple_path(fexpr) {
                        let rlk = format!("__len__{}__{}", ret_sym, fname);
                        let slk = format!("__len__{}", fp.replace('.', "__"));
                        q.declare_int(rlk.clone());
                        q.declare_int(slk.clone());
                        q.premises.push(format!("(= {} {})", rlk, slk));
                    } else if let ExprKind::List(elems) = &fexpr.kind {
                        let rlk = format!("__len__{}__{}", ret_sym, fname);
                        q.declare_int(rlk.clone());
                        q.premises.push(format!("(= {} {})", rlk, elems.len()));
                    } else if let ExprKind::ArrayRepeat { len, .. } = &fexpr.kind {
                        let rlk = format!("__len__{}__{}", ret_sym, fname);
                        q.declare_int(rlk.clone());
                        q.premises.push(format!("(= {} {})", rlk, len));
                    }
                }
            } else if let ExprKind::Tuple(elems) = &te.kind {
                for (tidx, eexpr) in elems.iter().enumerate() {
                    let rt_smt = format!("{}__{}", ret_sym, tidx);
                    let ety = self.infer_expr_type(eexpr, var_types);
                    if q.is_expr_declared(eexpr, &BTreeMap::new()) {
                        if let Some(fsort) = self.float_sort_of_ty(&ety) {
                            match fsort {
                                crate::smt::SmtSort::Float32 => q.declare_f32(rt_smt.clone()),
                                _ => q.declare_f64(rt_smt.clone()),
                            }
                            let _ = q.add_binding_eq(&rt_smt, eexpr, &BTreeMap::new());
                        } else if self.is_bool_ty(&ety) {
                            q.declare_bool(rt_smt.clone());
                            let _ = q.add_binding_eq(&rt_smt, eexpr, &BTreeMap::new());
                        } else if self.is_repr_int_ty(&ety) {
                            q.declare_int(rt_smt.clone());
                            let _ = q.add_binding_eq(&rt_smt, eexpr, &BTreeMap::new());
                        }
                    }
                }
            } else if let ExprKind::Ident(src_name) = &te.kind
                && let Some(TypeExpr::Named { name: rname, .. }) =
                    f.ret_ty.as_ref().map(|rt| self.resolve_base_type(rt))
                && let Some(rec) = self.defs.records.get(&rname).cloned()
            {
                for fld in &rec.fields {
                    let r_fld = format!("{}__{}", ret_sym, fld.name);
                    let s_fld = format!("{}__{}", src_name, fld.name);
                    let repr_fty = self.resolve_repr_type(&fld.ty);
                    if self.is_repr_int_ty(&fld.ty) {
                        q.declare_int(r_fld.clone());
                        q.declare_int(s_fld.clone());
                        q.premises.push(format!("(= {} {})", r_fld, s_fld));
                    } else if self.is_bool_ty(&repr_fty) {
                        q.declare_bool(r_fld.clone());
                        q.declare_bool(s_fld.clone());
                        q.premises.push(format!("(= {} {})", r_fld, s_fld));
                    }
                    let r_flk = format!("__len__{}__{}", ret_sym, fld.name);
                    let s_flk = format!("__len__{}__{}", src_name, fld.name);
                    q.declare_int(r_flk.clone());
                    q.declare_int(s_flk.clone());
                    q.premises.push(format!("(= {} {})", r_flk, s_flk));
                }
            } else if let ExprKind::Ident(src_name) = &te.kind
                && let Some(TypeExpr::Tuple(telems, _)) =
                    f.ret_ty.as_ref().map(|rt| self.resolve_base_type(rt))
            {
                for (tidx, ety) in telems.iter().enumerate() {
                    let rt_smt = format!("{}__{}", ret_sym, tidx);
                    let src_e = Expr {
                        kind: ExprKind::TupleIndex {
                            target: Box::new(Expr {
                                kind: ExprKind::Ident(src_name.clone()),
                                span: te.span,
                                id: Default::default(),
                            }),
                            index: tidx,
                        },
                        span: te.span,
                        id: Default::default(),
                    };
                    if q.is_expr_declared(&src_e, &BTreeMap::new()) {
                        if let Some(fsort) = self.float_sort_of_ty(ety) {
                            match fsort {
                                crate::smt::SmtSort::Float32 => q.declare_f32(rt_smt.clone()),
                                _ => q.declare_f64(rt_smt.clone()),
                            }
                            let _ = q.add_binding_eq(&rt_smt, &src_e, &BTreeMap::new());
                        } else if self.is_bool_ty(ety) {
                            q.declare_bool(rt_smt.clone());
                            let _ = q.add_binding_eq(&rt_smt, &src_e, &BTreeMap::new());
                        } else if self.is_repr_int_ty(ety) {
                            q.declare_int(rt_smt.clone());
                            let _ = q.add_binding_eq(&rt_smt, &src_e, &BTreeMap::new());
                        }
                    }
                }
            } else {
                // Propagate symbolic length `__len__<ret_sym>` into SMT premises for direct List/Text/Bytes/Array returns!
                let rlk = format!("__len__{}", ret_sym);
                match &te.kind {
                    ExprKind::ArrayRepeat { len, .. } => {
                        q.declare_int(rlk.clone());
                        q.premises.push(format!("(= {} {})", rlk, len));
                    }
                    ExprKind::List(elems) => {
                        q.declare_int(rlk.clone());
                        q.premises.push(format!("(= {} {})", rlk, elems.len()));
                    }
                    ExprKind::Call { callee, args }
                        if (is_list_filled_callee(callee) || is_bytes_filled_callee(callee))
                            && args.len() == 2 =>
                    {
                        if let Ok(n_smt) = q.encode_expr(&args[0].value, &BTreeMap::new()) {
                            q.declare_int(rlk.clone());
                            q.premises.push(format!("(= {} (ite (>= {} 0) {} 0))", rlk, n_smt, n_smt));
                        }
                    }
                    ExprKind::Call { callee, args }
                        if matches!(&callee.kind, ExprKind::Ident(fnm) if fnm == "push")
                            && args.len() == 2 =>
                    {
                        if let Some(fp) = expr_simple_path(&args[0].value) {
                            let slk = format!("__len__{}", fp.replace('.', "__"));
                            q.declare_int(rlk.clone());
                            q.declare_int(slk.clone());
                            q.premises.push(format!("(= {} (+ {} 1))", rlk, slk));
                        }
                    }
                    _ => {
                        if taut_prove::l0::parse_bytes_write_call(te).is_some() {
                            if let Some(root) = taut_prove::l0::bytes_length_preserving_root(te, None) {
                                let slk = format!("__len__{}", root.replace('.', "__"));
                                q.declare_int(rlk.clone());
                                q.declare_int(slk.clone());
                                q.premises.push(format!("(= {} {})", rlk, slk));
                            }
                            if let Ok(arr_rhs) = q.encode_bytes_write_chain_arr(te) {
                                let rak = format!("__arr__{}", ret_sym);
                                q.declare_int_array(rak.clone());
                                q.premises.push(format!("(= {} {})", rak, arr_rhs));
                            }
                        } else if let Some(fp) = expr_simple_path(te) {
                            let slk = format!("__len__{}", fp.replace('.', "__"));
                            q.declare_int(rlk.clone());
                            q.declare_int(slk.clone());
                            q.premises.push(format!("(= {} {})", rlk, slk));
                            if f.ret_ty.as_ref().is_some_and(|rt| {
                                matches!(
                                    self.resolve_base_type(rt),
                                    TypeExpr::Named { name, .. }
                                        if matches!(name.as_str(), "List" | "Array" | "Bytes")
                                )
                            }) {
                                let rak = format!("__arr__{}", ret_sym);
                                let sak = format!("__arr__{}", fp.replace('.', "__"));
                                q.declare_int_array(rak.clone());
                                q.declare_int_array(sak.clone());
                                q.premises.push(format!("(= {} {})", rak, sak));
                            }
                        } else if let Some(crs) = self
                            .fn_state.cur_call_ret_syms
                            .get(&(te.span.start, te.span.end))
                            .cloned()
                        {
                            let slk = format!("__len__{}", crs);
                            q.declare_int(rlk.clone());
                            q.declare_int(slk.clone());
                            q.premises.push(format!("(= {} {})", rlk, slk));
                            if f.ret_ty.as_ref().is_some_and(|rt| {
                                matches!(
                                    self.resolve_base_type(rt),
                                    TypeExpr::Named { name, .. }
                                        if matches!(name.as_str(), "List" | "Array" | "Bytes")
                                )
                            }) {
                                let rak = format!("__arr__{}", ret_sym);
                                let sak = format!("__arr__{}", crs);
                                q.declare_int_array(rak.clone());
                                q.declare_int_array(sak.clone());
                                q.premises.push(format!("(= {} {})", rak, sak));
                            }
                            if q.is_expr_declared(
                                &Expr {
                                    kind: ExprKind::Ident(crs.clone()),
                                    span: te.span,
                                 id: Default::default() },
                                &BTreeMap::new(),
                            ) {
                                q.premises.push(format!("(= {} {})", ret_sym, crs));
                            }
                            // Also propagate Record field values & field lengths when tail-calling a Record-returning fn!
                            if let Some(rt) = &f.ret_ty {
                                if let TypeExpr::Named { name: rname, .. } = self.resolve_base_type(rt) {
                                    if let Some(rec) = self.defs.records.get(&rname).cloned() {
                                        for fld in &rec.fields {
                                            let r_fld = format!("{}__{}", ret_sym, fld.name);
                                            let c_fld = format!("{}__{}", crs, fld.name);
                                            if self.is_repr_int_ty(&fld.ty) {
                                                q.declare_int(r_fld.clone());
                                                q.declare_int(c_fld.clone());
                                                q.premises.push(format!("(= {} {})", r_fld, c_fld));
                                            } else if self.is_bool_ty(&fld.ty) {
                                                q.declare_bool(r_fld.clone());
                                                q.declare_bool(c_fld.clone());
                                                q.premises.push(format!("(= {} {})", r_fld, c_fld));
                                            }
                                            let r_flk = format!("__len__{}__{}", ret_sym, fld.name);
                                            let c_flk = format!("__len__{}__{}", crs, fld.name);
                                            q.declare_int(r_flk.clone());
                                            q.declare_int(c_flk.clone());
                                            q.premises.push(format!("(= {} {})", r_flk, c_flk));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                let te_resolved = self.replace_call_ret_syms(te);
                let crs_bound = self
                    .fn_state
                    .cur_call_ret_syms
                    .get(&(te.span.start, te.span.end))
                    .is_some_and(|crs| {
                        q.is_expr_declared(
                            &Expr {
                                kind: ExprKind::Ident(crs.clone()),
                                span: te.span,
                                id: Default::default(),
                            },
                            &BTreeMap::new(),
                        )
                    });
                if q.add_binding_eq(&ret_sym, &te_resolved, &BTreeMap::new()).is_ok() {
                    // bound via proof-only ANF call-return symbols (linked to callee `ensures`
                    // under exact branch path conditions AND pure `define-fun` bodies)
                } else if q.add_binding_eq(&ret_sym, te, &BTreeMap::new()).is_ok() {
                    // fallback when an intermediate branch symbol is not declared in SMT
                } else if q.is_block_declared(&f.body, &BTreeMap::new())
                    && let Ok(body_smt) = q.encode_block_with_default_fp(&f.body, &BTreeMap::new(), ret_fp_sort)
                {
                    q.premises.push(format!("(= {} {})", ret_sym, body_smt));
                } else if !crs_bound {
                    q.allow_concrete_probe = false;
                }
            }
        } else if q.is_block_declared(&f.body, &BTreeMap::new())
            && let Ok(body_smt) = q.encode_block_with_default_fp(&f.body, &BTreeMap::new(), ret_fp_sort)
        {
            q.premises.push(format!("(= {} {})", ret_sym, body_smt));
        } else {
            q.allow_concrete_probe = false;
        }
        if dropped_call_contract_premise {
            q.allow_concrete_probe = false;
        }
        if let Err(e) = q.set_goal_expr(ens, &ens_subst) {
            self.acc.diagnostics.push(Diagnostic {
                code: "V1005".into(),
                message: format!("unproved `ensures` on `{}` (Fail-Closed)", f.name),
                span: ens.span,
                notes: vec![e],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
            return;
        }
        let fn_returns_value = f.ret_ty.as_ref().is_some_and(|rt| {
            !matches!(self.resolve_base_type(rt), TypeExpr::Named { name, .. } if name == "Unit")
        });
        if let Some(ce) = q.try_probe_counterexample() {
            let mut diag = Diagnostic {
                code: "V1004".into(),
                message: format!("postcondition `ensures` may be violated on `{}`", f.name),
                span: ens.span,
                notes: vec!["concrete counterexample found by L0 verifier".into()],
                counterexample: ce,
                counterexample_kind: None,
            };
            let mut ce_exprs: Vec<&Expr> = vec![ens];
            if fn_returns_value && let Some(te) = tail_expr {
                ce_exprs.push(te);
            }
            self.annotate_counterexample_diag(&mut diag, &ce_exprs);
            self.acc.diagnostics.push(diag);
            return;
        }
        match q.solve() {
            SmtOutcome::Proved => {
                if let Some(euf_rule) = self.try_audit_euf_congruence_kernel(
                    &ens_for_l0,
                    ens_self_var,
                    &check_env,
                    smt_premises,
                ) {
                    self.record_farkas_audit(
                        format!("EUF congruence: ensures on `{}`", f.name),
                        euf_rule,
                    );
                } else if let Some(rup_rule) = self.try_audit_resolution_rup_kernel(
                    &ens_for_l0,
                    ens_self_var,
                    smt_premises,
                ) {
                    self.record_farkas_audit(
                        format!("SAT/RUP resolution: ensures on `{}`", f.name),
                        rup_rule,
                    );
                }
                let ens_kind = if expr_contains_old(ens) || f.params.iter().any(|p| p.is_inout) {
                    ObligationKind::StateTransition
                } else {
                    ObligationKind::FunctionalContract
                };
                self.push_proof(
                    ens_kind,
                    ObligationCategory::Postcondition,
                    ProofTier::L1Smt,
                    ens.span,
                    format!("ensures on `{}`", f.name),
                );
            }
            SmtOutcome::Counterexample(ce) => {
                if dropped_call_contract_premise {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "V1005".into(),
                        message: format!("unproved `ensures` on `{}` (Fail-Closed)", f.name),
                        span: ens.span,
                        notes: vec![
                            "callee contract premise could not be encoded in SMT; refusing unvalidated counterexample (Fail-Closed)".into(),
                        ],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                } else {
                    let mut diag = Diagnostic {
                        code: "V1004".into(),
                        message: format!("postcondition `ensures` may be violated on `{}`", f.name),
                        span: ens.span,
                        notes: vec!["counterexample found by L1 SMT (Z3)".into()],
                        counterexample: ce,
                        counterexample_kind: None,
                    };
                    let mut ce_exprs: Vec<&Expr> = vec![ens];
                    if fn_returns_value && let Some(te) = tail_expr {
                        ce_exprs.push(te);
                    }
                    self.annotate_counterexample_diag(&mut diag, &ce_exprs);
                    self.acc.diagnostics.push(diag);
                }
            }
            SmtOutcome::Unknown(msg) => {
                if q.uses_ieee_fp()
                    && let Some(te) = tail_expr
                    && let Some(bounds) = self.collect_bounded_floats_for_expr(te, env)
                    && crate::smt::try_prove_bounded_ieee_real_abstraction(
                        te,
                        ens,
                        &ens_subst,
                        &ret_sym,
                        &bounds,
                        smt_premises,
                        &self.smt.smt_pure_fns,
                    )
                {
                    let ens_kind = if expr_contains_old(ens) || f.params.iter().any(|p| p.is_inout) {
                        ObligationKind::StateTransition
                    } else {
                        ObligationKind::FunctionalContract
                    };
                    self.push_proof(
                        ens_kind,
                        ObligationCategory::Postcondition,
                        ProofTier::L1Smt,
                        ens.span,
                        format!("ensures on `{}`", f.name),
                    );
                    return;
                }
                self.acc.diagnostics.push(Diagnostic {
                    code: "V1005".into(),
                    message: format!("unproved `ensures` on `{}` (Fail-Closed)", f.name),
                    span: ens.span,
                    notes: vec![msg],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
        }
    }

    pub(super) fn compute_elem_abs_int(&self, elem_ty: &TypeExpr, base_env: &L0Env) -> Option<AbsInt> {
        let resolver = taut_prove::TypeDomainResolver::from_defs(
            &self.defs.type_aliases,
            &self.defs.enums,
            taut_prove::IntRangeDomain::VALUE_PTR_WIDTH_BITS,
        );
        let dom = resolver.resolve(elem_ty);
        let alias_pred = self
            .resolve_alias_predicate(elem_ty)
            .filter(|p| !matches!(p.kind, ExprKind::Bool(false)));
        let narrow_int = (!dom.is_repr_unit_enum)
            .then_some(dom.underlying_int)
            .flatten()
            .filter(|ir| ir.is_narrow_or_unsigned());
        if alias_pred.is_none() && narrow_int.is_none() {
            return None;
        }
        let mut tmp = L0Env {
            pure_fns: base_env.pure_fns.clone(),
            pure_fn_overloads: base_env.pure_fn_overloads.clone(),
            type_aliases: base_env.type_aliases.clone(),
            overridden_distinct_ctors: base_env.overridden_distinct_ctors.clone(),
            ..Default::default()
        };
        if let Some(pred) = &alias_pred {
            tmp.assume_expr(pred, Some("__elem__"));
        }
        if let Some(ir) = narrow_int {
            let base_iv = AbsInt::from_interval(Interval { min: ir.min, max: ir.max });
            let next = if tmp.ints.contains_key("__elem__") {
                tmp.get_int("__elem__").meet_preserving_wide(base_iv)
            } else {
                base_iv
            };
            tmp.set_int("__elem__", next);
        }
        Some(tmp.get_int("__elem__"))
    }

    pub(super) fn resolve_alias_predicate(&self, ty: &TypeExpr) -> Option<Expr> {
        let mut combined: Option<Expr> = None;
        let mut cur = ty.clone();
        for _ in 0..16 {
            let TypeExpr::Named { ref name, ref args, .. } = cur else {
                break;
            };
            let Some(alias) = self.defs.type_aliases.get(name) else {
                break;
            };
            if alias.predicate.is_some() {
                let p = instantiate_alias_predicate(alias, args).unwrap_or_else(|| Expr {
                    kind: ExprKind::Bool(false),
                    span: alias.span,
                    id: Default::default(),
                });
                let p_span = p.span;
                combined = Some(match combined {
                    None => p,
                    Some(acc) => Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::And,
                            left: Box::new(acc),
                            right: Box::new(p),
                        },
                        span: p_span,
                     id: Default::default() },
                });
            }
            cur = instantiate_alias_base(alias, args);
        }
        // Fail closed if an alias chain exceeds the 16-hop resolution bound so inherited
        // predicates can never be silently dropped.
        if let TypeExpr::Named { ref name, span, .. } = cur
            && self.defs.type_aliases.contains_key(name)
        {
            let fail_closed = Expr {
                kind: ExprKind::Bool(false),
                span,
                id: Default::default(),
            };
            combined = Some(match combined {
                None => fail_closed,
                Some(acc) => Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::And,
                        left: Box::new(acc),
                        right: Box::new(fail_closed),
                    },
                    span,
                    id: Default::default(),
                },
            });
        }
        combined
    }

    pub(super) fn eval_type_subsumption(&self, src_ty: &TypeExpr, dst_ty: &TypeExpr) -> CastVerdict {
        let sn = src_ty.display_name();
        let dn = dst_ty.display_name();
        if sn == dn {
            return CastVerdict::Infallible;
        }
        let s_base = self.resolve_base_type(src_ty);
        let d_base = self.resolve_base_type(dst_ty);
        let dst_pred = self.resolve_alias_predicate(dst_ty);
        let Some(pred) = dst_pred else {
            // Unrefined target: check scalar widening
            if s_base.display_name() == d_base.display_name() {
                return CastVerdict::Infallible;
            }
            if let (Some(sk), Some(dk)) = (self.scalar_kind_of_ty(&s_base), self.scalar_kind_of_ty(&d_base)) {
                if let (Some(s0), Some(s1), Some(d0), Some(d1)) =
                    (sk.min_i128(), sk.max_i128(), dk.min_i128(), dk.max_i128())
                {
                    if s0 >= d0 && s1 <= d1 {
                        return CastVerdict::Infallible;
                    }
                }
            }
            return CastVerdict::Fallible;
        };

        let mut env = L0Env {
            pure_fns: self.defs.pure_fns.clone(),
            pure_fn_overloads: self.defs.pure_fn_overloads.clone(),
            type_aliases: self.defs.type_aliases.clone(),
            overridden_distinct_ctors: self.defs.overridden_distinct_ctors.clone(),
            ..Default::default()
        };
        let mut smt_int_vars = BTreeSet::new();
        let mut smt_premises = Vec::new();
        let mut tmp_reals = BTreeSet::new();
        self.assume_type_facts_readonly("__src", src_ty, &mut env, &mut smt_int_vars, &mut tmp_reals, &mut smt_premises);

        // 1. L0 fast subsumption & disjointness check
        match env.check_predicate(&pred, Some("__src")) {
            L0Result::Proved => return CastVerdict::Infallible,
            L0Result::Disproved(reason) => return CastVerdict::Disjoint(reason),
            L0Result::Unknown => {}
        }
        // 2. L1 Z3 subsumption: `P_src(__src) => P_dst(__src)`
        let mut q = self.new_smt_query();
        for v in &smt_int_vars {
            if !tmp_reals.contains(v) {
                q.declare_int(v.clone());
            }
        }
        for rv in &tmp_reals {
            q.declare_real(rv.clone());
        }
        if self.is_float_ty(&d_base) {
            q.declare_real("__src");
        } else {
            q.declare_int("__src");
        }
        for (p, s) in &smt_premises {
            let _ = q.add_premise_expr(p, s);
        }
        let mut subst = BTreeMap::new();
        subst.insert("self".into(), "__src".into());
        let neg_pred = Expr {
            kind: ExprKind::Unary {
                op: UnOp::Not,
                expr: Box::new(pred.clone()),
            },
            span: Span::default(),
            id: Default::default(),
        };
        let (infallible, disjoint) =
            self.eval_cast_subsumption_smt_pair(&mut q, &pred, &neg_pred, &subst, true);
        if infallible {
            return CastVerdict::Infallible;
        }
        if disjoint {
            return CastVerdict::Disjoint(format!(
                "Z3 proved `{}` and `{}` have empty intersection",
                sn, dn
            ));
        }
        CastVerdict::Fallible
    }

    pub(super) fn assume_type_facts_readonly(
        &self,
        var_name: &str,
        ty: &TypeExpr,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        real_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    ) {
        if let TypeExpr::Fn { ret: Some(r), .. } = ty {
            env.fn_var_ret_tys.insert(var_name.to_string(), (**r).clone());
            return;
        }
        if let TypeExpr::Array { elem, len, span } = ty {
            if var_name != "_" {
                let lk = format!("__len__{}", var_name.replace('.', "__"));
                let n = *len as i64;
                env.set_int(lk.clone(), AbsInt::exact(n as i128));
                smt_int_vars.insert(lk.clone());
                smt_premises.push((
                    Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Eq,
                            left: Box::new(Expr { kind: ExprKind::Ident(lk), span: *span , id: Default::default() }),
                            right: Box::new(Expr { kind: ExprKind::Int(n), span: *span , id: Default::default() }),
                        },
                        span: *span,
                     id: Default::default() },
                    BTreeMap::new(),
                ));
            }
            if let Some(eabs) = self.compute_elem_abs_int(elem, env) {
                env.elem_ints.insert(var_name.to_string(), eabs);
                Self::push_elem_bounds_quantifier(var_name, eabs, *span, smt_premises);
            }
            return;
        }
        if let TypeExpr::Named { name, args, span, .. } = ty {
            if name == "List" && args.len() == 1 {
                if let Some(eabs) = self.compute_elem_abs_int(&args[0], env) {
                    env.elem_ints.insert(var_name.to_string(), eabs);
                    Self::push_elem_bounds_quantifier(var_name, eabs, *span, smt_premises);
                }
                return;
            }
            if let Some(ir) = self.target_int_domain(name) {
                let sk = ir.to_scalar_kind();
                if var_name != "_" {
                    env.int_kinds.insert(var_name.to_string(), sk);
                }
                smt_int_vars.insert(var_name.to_string());
                if ir.is_narrow_or_unsigned() {
                    env.set_int(
                        var_name,
                        AbsInt::from_interval(Interval {
                            min: ir.min,
                            max: ir.max,
                        }),
                    );
                    if var_name != "_" {
                        let (ge_expr, le_expr) = ir.to_bounds_exprs(var_name, *span);
                        smt_premises.push((ge_expr, BTreeMap::new()));
                        smt_premises.push((le_expr, BTreeMap::new()));
                    }
                }
            } else if let Some(sk) = ScalarKind::from_name(name) {
                if sk.is_float() {
                    env.float_precisions.insert(var_name.to_string(), sk);
                    real_vars.insert(var_name.to_string());
                }
            } else if let Some(alias) = self.defs.type_aliases.get(name) {
                self.assume_type_facts_readonly(var_name, &alias.base, env, smt_int_vars, real_vars, smt_premises);
                let ty_args: &[TypeExpr] = match ty {
                    TypeExpr::Named { args, .. } => args.as_slice(),
                    _ => &[],
                };
                if let Some(pred) = instantiate_alias_predicate(alias, ty_args) {
                    env.assume_expr(&pred, Some(var_name));
                    if self.is_float_ty(&alias.base) {
                        env.assume_float_expr(&pred, Some(var_name));
                    }
                    let mut subst = BTreeMap::new();
                    subst.insert("self".into(), var_name.to_string());
                    smt_premises.push((pred, subst));
                }
            }
        }
    }

    pub(super) fn eval_refinement_cast(
        &self,
        inner: &Expr,
        dst_ty: &TypeExpr,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> CastVerdict {
        let mut dst_pred = self.resolve_alias_predicate(dst_ty);
        let has_explicit_refinement = dst_pred.is_some();
        let inner_base_ty = self.resolve_base_type(&self.infer_expr_type(inner, var_types));
        let inner_is_u64 = self.scalar_kind_of_ty(&inner_base_ty) == Some(ScalarKind::U64)
            || matches!(
                &inner.kind,
                ExprKind::Ident(vn)
                    if self.fn_state.cur_int_var_kinds.get(vn) == Some(&ScalarKind::U64)
                        || self.fn_state.cur_uint64_vars.contains(vn)
            );
        // Compute range-corrected L0 abstract integer interval ONCE and preserve it for BOTH
        // range predicate synthesis AND `__cast_v` predicate checking (never lose `[0, u64::MAX]`
        // for any `UInt64` identifier or compound expression!).
        let mut corrected_abs = self.eval_checked_expr_abs_int(inner, env);
        if inner_is_u64 {
            if corrected_abs.interval == Interval::FULL_I64
                || corrected_abs.interval == Interval::TOP
            {
                corrected_abs = AbsInt::from_interval(Interval {
                    min: 0,
                    max: u64::MAX as i128,
                });
            } else if corrected_abs.interval.min < 0 {
                if corrected_abs.interval.min == corrected_abs.interval.max
                    && let Ok(raw_i64) = i64::try_from(corrected_abs.interval.min)
                {
                    let u = raw_i64 as u64 as i128;
                    corrected_abs = AbsInt::from_interval(Interval { min: u, max: u });
                } else {
                    corrected_abs = AbsInt::from_interval(Interval {
                        min: 0,
                        max: u64::MAX as i128,
                    });
                }
            }
        }
        // Primitive narrow/unsigned integer target types (e.g. `as? UInt8`, `as? Int16`, `as? UInt64`,
        // or `@distinct` aliases over them) carry implicit numeric bounds `[dlo, dhi]` that MUST be
        // proved before eliding runtime checks!
        let dst_base_resolved = self.resolve_repr_type(dst_ty);
        if let TypeExpr::Named { name, args, .. } = &dst_base_resolved {
            if args.is_empty() {
                if let Some(ir) = self.target_int_domain(name) {
                    let dlo = ir.min;
                    let dhi = ir.max;
                    let abs = corrected_abs;
                    if abs.interval.max < dlo || abs.interval.min > dhi {
                        if has_explicit_refinement {
                            return CastVerdict::Disjoint(format!(
                                "value interval [{}, {}] is disjoint from `{}` range [{}, {}]",
                                abs.interval.min, abs.interval.max, name, dlo, dhi
                            ));
                        }
                        // Plain fixed-width integer `300 as? UInt8` / `(-1) as? UInt64` returns `Err(...)` at runtime.
                        return CastVerdict::Fallible;
                    }
                    if abs.interval.min < dlo || abs.interval.max > dhi {
                        let sp = inner.span;
                        let mut range_pred: Option<Expr> = None;
                        let mk_cmp = |op: BinOp, bound: i64| Expr {
                            kind: ExprKind::Binary {
                                op,
                                left: Box::new(Expr {
                                    kind: ExprKind::Ident("self".into()),
                                    span: sp,
                                    id: Default::default(),
                                }),
                                right: Box::new(Expr {
                                    kind: ExprKind::Int(bound),
                                    span: sp,
                                    id: Default::default(),
                                }),
                            },
                            span: sp,
                            id: Default::default(),
                        };
                        if abs.interval.min < dlo && dlo >= i64::MIN as i128 {
                            range_pred = Some(mk_cmp(BinOp::Ge, dlo as i64));
                        }
                        if abs.interval.max > dhi && dhi <= i64::MAX as i128 {
                            let c = mk_cmp(BinOp::Le, dhi as i64);
                            range_pred = Some(match range_pred {
                                None => c,
                                Some(prev) => Expr {
                                    kind: ExprKind::Binary {
                                        op: BinOp::And,
                                        left: Box::new(prev),
                                        right: Box::new(c),
                                    },
                                    span: sp,
                                    id: Default::default(),
                                },
                            });
                        }
                        if let Some(rp) = range_pred {
                            dst_pred = Some(match dst_pred {
                                None => rp,
                                Some(existing) => Expr {
                                    kind: ExprKind::Binary {
                                        op: BinOp::And,
                                        left: Box::new(rp),
                                        right: Box::new(existing),
                                    },
                                    span: sp,
                                    id: Default::default(),
                                },
                            });
                        }
                    }
                }
            }
        }
        let Some(pred) = dst_pred else {
            return CastVerdict::Infallible;
        };
        let mut check_env = env.clone();
        check_env.set_int("__cast_v", corrected_abs);
        let dst_fsk = self.float_scalar_of_ty(dst_ty);
        if let Some(sk) = dst_fsk {
            check_env.float_precisions.insert("__cast_v".into(), sk);
        }
        if let Some((lo, hi)) = env.eval_abs_float_with_prec(inner, None, dst_fsk) {
            if dst_fsk == Some(ScalarKind::F32) {
                let lo32 = (lo as f32) as f64;
                let hi32 = (hi as f32) as f64;
                check_env.set_float("__cast_v", lo32, hi32);
            } else if dst_fsk == Some(ScalarKind::F64) {
                check_env.set_float("__cast_v", lo, hi);
            }
        }
        match check_env.check_predicate(&pred, Some("__cast_v")) {
            L0Result::Proved => return CastVerdict::Infallible,
            L0Result::Disproved(reason) => {
                if has_explicit_refinement {
                    return CastVerdict::Disjoint(reason);
                }
                return CastVerdict::Fallible;
            }
            L0Result::Unknown => {}
        }
        let inner_anf = self.replace_call_ret_syms(inner);
        if !self.expr_smt_encodable(&inner_anf) {
            return CastVerdict::Fallible;
        }
        let mut q = self.new_smt_query();
        self.declare_query_vars(&mut q, smt_int_vars);
        if let Some(fsort) = self.float_sort_of_ty(dst_ty) {
            match fsort {
                crate::smt::SmtSort::Float32 => q.declare_f32("__cast_v"),
                _ => q.declare_f64("__cast_v"),
            }
        } else if self.is_bool_ty(dst_ty) {
            q.declare_bool("__cast_v");
        } else {
            q.declare_int("__cast_v");
            if inner_is_u64 {
                q.mark_uint64_var("__cast_v");
            }
        }
        for (p, s) in smt_premises {
            let _ = q.add_premise_expr(p, s);
        }
        if q.add_binding_eq("__cast_v", &inner_anf, &BTreeMap::new()).is_err()
            && q.add_binding_eq("__cast_v", inner, &BTreeMap::new()).is_err()
        {
            return CastVerdict::Fallible;
        }
        let mut subst = BTreeMap::new();
        subst.insert("self".into(), "__cast_v".into());
        let neg_pred = Expr {
            kind: ExprKind::Unary {
                op: UnOp::Not,
                expr: Box::new(pred.clone()),
            },
            span: inner.span,
            id: Default::default(),
        };
        let (infallible, disjoint) = self.eval_cast_subsumption_smt_pair(
            &mut q,
            &pred,
            &neg_pred,
            &subst,
            has_explicit_refinement,
        );
        if infallible {
            return CastVerdict::Infallible;
        }
        if disjoint {
            return CastVerdict::Disjoint(format!(
                "Z3 proved value can never satisfy `{}` under current constraints",
                dst_ty.display_name()
            ));
        }
        CastVerdict::Fallible
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn track_let_list_length(
        &self,
        name: &str,
        value: &Expr,
        effective_ty: &TypeExpr,
        pre_list_filled_n: Option<AbsInt>,
        span: Span,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &BTreeMap<String, TypeExpr>,
    ) {
        match &value.kind {
            ExprKind::ArrayRepeat { value: elem_v, len } => {
                let lk = format!("__len__{}", name);
                let n = *len as i64;
                env.set_int(lk.clone(), AbsInt::exact(n as i128));
                smt_int_vars.insert(lk.clone());
                smt_premises.push((
                    Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Eq,
                            left: Box::new(Expr { kind: ExprKind::Ident(lk), span, id: Default::default() }),
                            right: Box::new(Expr { kind: ExprKind::Int(n), span, id: Default::default() }),
                        },
                        span,
                        id: Default::default(),
                    },
                    BTreeMap::new(),
                ));
                let elem_ty = self.infer_expr_type(elem_v, var_types);
                if self.is_int_ty(&elem_ty) && self.expr_smt_encodable(elem_v) {
                    let ak = format!("__arr__{}", name);
                    smt_premises.push((
                        Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Eq,
                                left: Box::new(Expr { kind: ExprKind::Ident(ak), span, id: Default::default() }),
                                right: Box::new(Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Ident("__smt_const_array".into()),
                                            span,
                                            id: Default::default(),
                                        }),
                                        args: vec![CallArg {
                                            name: None,
                                            value: (**elem_v).clone(),
                                        }],
                                    },
                                    span,
                                    id: Default::default(),
                                }),
                            },
                            span,
                            id: Default::default(),
                        },
                        BTreeMap::new(),
                    ));
                }
            }
            ExprKind::List(elems) => {
                let lk = format!("__len__{}", name);
                let n = elems.len() as i64;
                env.set_int(lk.clone(), AbsInt::exact(n as i128));
                smt_int_vars.insert(lk.clone());
                smt_premises.push((
                    Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Eq,
                            left: Box::new(Expr { kind: ExprKind::Ident(lk), span , id: Default::default() }),
                            right: Box::new(Expr { kind: ExprKind::Int(n), span , id: Default::default() }),
                        },
                        span,
                     id: Default::default() },
                    BTreeMap::new(),
                ));
            }
            ExprKind::Call { callee, args }
                if is_bytes_new_callee(callee)
                    && args.len() <= 1 =>
            {
                let lk = format!("__len__{}", name);
                env.set_int(lk.clone(), AbsInt::exact(0));
                smt_int_vars.insert(lk.clone());
                smt_premises.push((
                    Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Eq,
                            left: Box::new(Expr { kind: ExprKind::Ident(lk), span , id: Default::default() }),
                            right: Box::new(Expr { kind: ExprKind::Int(0), span , id: Default::default() }),
                        },
                        span,
                     id: Default::default() },
                    BTreeMap::new(),
                ));
            }
            ExprKind::Call { callee, args }
                if (is_list_filled_callee(callee) || is_bytes_filled_callee(callee))
                    && args.len() == 2 =>
            {
                let lk = format!("__len__{}", name);
                let n_abs = pre_list_filled_n.unwrap_or_else(AbsInt::top);
                let non_neg_iv = Interval {
                    min: n_abs.interval.min.max(0),
                    max: n_abs.interval.max.max(0),
                };
                env.set_int(lk.clone(), AbsInt::top().refine_interval(non_neg_iv));
                smt_int_vars.insert(lk.clone());
                if n_abs.interval.min >= 0 {
                    if let ExprKind::Ident(nvar) = &args[0].value.kind {
                        env.diffs.insert((lk.clone(), nvar.clone()), 0);
                        env.diffs.insert((nvar.clone(), lk.clone()), 0);
                        if let Some(prods) = env.product_lbs.get(nvar).cloned() {
                            for (a, b) in prods {
                                env.record_product_lb(lk.clone(), a, b);
                            }
                        }
                    } else if let ExprKind::Binary {
                        op: BinOp::Mul,
                        left: ma,
                        right: mb,
                    } = &args[0].value.kind
                    {
                        if let (Some(a), Some(b)) = (expr_simple_path(ma), expr_simple_path(mb)) {
                            env.record_product_lb(lk.clone(), a, b);
                        }
                    }
                    if self.expr_smt_encodable(&args[0].value) {
                        smt_premises.push((
                            Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Eq,
                                    left: Box::new(Expr { kind: ExprKind::Ident(lk), span , id: Default::default() }),
                                    right: Box::new(args[0].value.clone()),
                                },
                                span,
                             id: Default::default() },
                            BTreeMap::new(),
                        ));
                    }
                    let fill_elem_ty = self.infer_expr_type(&args[1].value, var_types);
                    if (is_list_filled_callee(callee) || is_bytes_filled_callee(callee))
                        && self.is_int_ty(&fill_elem_ty)
                        && self.expr_smt_encodable(&args[1].value)
                    {
                        let ak = format!("__arr__{}", name);
                        let fill_val = if is_bytes_filled_callee(callee) {
                            Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::BitAnd,
                                    left: Box::new(args[1].value.clone()),
                                    right: Box::new(Expr { kind: ExprKind::Int(255), span, id: Default::default() }),
                                },
                                span,
                                id: Default::default(),
                            }
                        } else {
                            args[1].value.clone()
                        };
                        smt_premises.push((
                            Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Eq,
                                    left: Box::new(Expr { kind: ExprKind::Ident(ak), span , id: Default::default() }),
                                    right: Box::new(Expr {
                                        kind: ExprKind::Call {
                                            callee: Box::new(Expr {
                                                kind: ExprKind::Ident("__smt_const_array".into()),
                                                span,
                                             id: Default::default() }),
                                            args: vec![CallArg {
                                                name: None,
                                                value: fill_val,
                                            }],
                                        },
                                        span,
                                     id: Default::default() }),
                                },
                                span,
                             id: Default::default() },
                            BTreeMap::new(),
                        ));
                    }
                } else if self.expr_smt_encodable(&args[0].value) {
                    // Runtime `list_filled(n, v)` clamps negative `n` to length 0:
                    // `len(xs) == (if n >= 0 { n } else { 0 })`.
                    // Recording this exact piecewise equality lets downstream loops like
                    // `while i <= limit { flags[i] = ... }` automatically prove `limit >= 0`
                    // and `i < len(flags)` even without an explicit `requires limit >= 0`!
                    let clamped_rhs = Expr {
                        kind: ExprKind::If {
                            cond: Box::new(Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Ge,
                                    left: Box::new(args[0].value.clone()),
                                    right: Box::new(Expr { kind: ExprKind::Int(0), span , id: Default::default() }),
                                },
                                span,
                             id: Default::default() }),
                            then_block: Block {
                                stmts: Vec::new(),
                                tail: Some(Box::new(args[0].value.clone())),
                                span,
                            },
                            else_branch: Some(Box::new(Expr { kind: ExprKind::Int(0), span , id: Default::default() })),
                        },
                        span,
                     id: Default::default() };
                    smt_premises.push((
                        Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Eq,
                                left: Box::new(Expr { kind: ExprKind::Ident(lk), span , id: Default::default() }),
                                right: Box::new(clamped_rhs),
                            },
                            span,
                         id: Default::default() },
                        BTreeMap::new(),
                    ));
                }
            }
            ExprKind::Call { callee, args }
                if matches!(&callee.kind, ExprKind::Ident(fnm) if fnm == "push")
                    && args.len() == 2 =>
            {
                if let Some(sp_src) = expr_simple_path(&args[0].value) {
                    if sp_src != name {
                        let lk = format!("__len__{}", name);
                        let slk = format!("__len__{}", sp_src.replace('.', "__"));
                        let sl_abs = env.get_int(&slk);
                        env.set_int(
                            lk.clone(),
                            AbsInt::top().refine_interval(sl_abs.interval.add(Interval::exact(1))),
                        );
                        smt_int_vars.insert(lk.clone());
                        smt_int_vars.insert(slk.clone());
                        smt_premises.push((
                            Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Eq,
                                    left: Box::new(Expr { kind: ExprKind::Ident(lk), span , id: Default::default() }),
                                    right: Box::new(Expr {
                                        kind: ExprKind::Binary {
                                            op: BinOp::Add,
                                            left: Box::new(Expr { kind: ExprKind::Ident(slk), span , id: Default::default() }),
                                            right: Box::new(Expr { kind: ExprKind::Int(1), span , id: Default::default() }),
                                        },
                                        span,
                                     id: Default::default() }),
                                },
                                span,
                             id: Default::default() },
                            BTreeMap::new(),
                        ));
                    }
                }
            }
            _ => {
                if taut_prove::l0::parse_bytes_write_call(value).is_some()
                    && let Some(root) = taut_prove::l0::bytes_length_preserving_root(value, None)
                    && root != name
                {
                    env.bind_bytes_from_expr(name, value, None);
                    let lk = format!("__len__{}", name);
                    let slk = format!("__len__{}", root.replace('.', "__"));
                    smt_int_vars.insert(lk.clone());
                    smt_int_vars.insert(slk.clone());
                    smt_premises.push((
                        Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Eq,
                                left: Box::new(Expr { kind: ExprKind::Ident(lk), span, id: Default::default() }),
                                right: Box::new(Expr { kind: ExprKind::Ident(slk), span, id: Default::default() }),
                            },
                            span,
                            id: Default::default(),
                        },
                        BTreeMap::new(),
                    ));
                    if let ExprKind::Call { callee, args } = &value.kind
                        && let ExprKind::Ident(fname) = &callee.kind
                        && args.len() == 3
                        && let Some(src_sp) = expr_simple_path(&args[0].value)
                        && self.expr_smt_encodable(&args[1].value)
                        && self.expr_smt_encodable(&args[2].value)
                    {
                        let helper = match fname.as_str() {
                            "bytes_write_u16_le" => Some("__smt_bytes_write_u16_le"),
                            "bytes_write_u16_be" => Some("__smt_bytes_write_u16_be"),
                            "bytes_write_u32_le" => Some("__smt_bytes_write_u32_le"),
                            "bytes_write_u32_be" => Some("__smt_bytes_write_u32_be"),
                            "bytes_write_u64_le" => Some("__smt_bytes_write_u64_le"),
                            "bytes_write_u64_be" => Some("__smt_bytes_write_u64_be"),
                            "bytes_set" => Some("__smt_bytes_set_guarded"),
                            _ => None,
                        };
                        if let Some(h) = helper {
                            let src_flat = src_sp.replace('.', "__");
                            smt_premises.push((
                                Self::make_bind_eq(
                                    format!("__arr__{}", name),
                                    Expr {
                                        kind: ExprKind::Call {
                                            callee: Box::new(Expr { kind: ExprKind::Ident(h.into()), span, id: Default::default() }),
                                            args: vec![
                                                CallArg { name: None, value: Expr { kind: ExprKind::Ident(format!("__arr__{}", src_flat)), span, id: Default::default() } },
                                                CallArg { name: None, value: Expr { kind: ExprKind::Ident(format!("__len__{}", src_flat)), span, id: Default::default() } },
                                                CallArg { name: None, value: args[1].value.clone() },
                                                CallArg { name: None, value: args[2].value.clone() },
                                            ],
                                        },
                                        span,
                                        id: Default::default(),
                                    },
                                    span,
                                ),
                                BTreeMap::new(),
                            ));
                        }
                    }
                } else if let Some(sp_src) = expr_simple_path(value) {
                    let eff_name = effective_ty.display_name();
                    if sp_src != name
                        && (eff_name.starts_with("List[")
                            || eff_name.starts_with("Array[")
                            || eff_name == "Text"
                            || eff_name == "Bytes")
                    {
                        let lk = format!("__len__{}", name);
                        let src_flat = sp_src.replace('.', "__");
                        let slk = format!("__len__{}", src_flat);
                        env.set_int(lk.clone(), env.get_int(&slk));
                        env.diffs.insert((lk.clone(), slk.clone()), 0);
                        env.diffs.insert((slk.clone(), lk.clone()), 0);
                        if let Some(prods) = env.product_lbs.get(&slk).cloned() {
                            for (a, b) in prods {
                                env.record_product_lb(lk.clone(), a, b);
                            }
                        }
                        smt_int_vars.insert(lk.clone());
                        smt_int_vars.insert(slk.clone());
                        smt_premises.push((
                            Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Eq,
                                    left: Box::new(Expr { kind: ExprKind::Ident(lk), span , id: Default::default() }),
                                    right: Box::new(Expr { kind: ExprKind::Ident(slk), span , id: Default::default() }),
                                },
                                span,
                             id: Default::default() },
                            BTreeMap::new(),
                        ));
                        let copy_int_arr = match effective_ty {
                            TypeExpr::Array { elem, .. } => self.is_int_ty(elem),
                            TypeExpr::Named { name: tn, args: ta, .. } if tn == "List" => {
                                ta.first().is_some_and(|e| self.is_int_ty(e))
                            }
                            TypeExpr::Named { name: tn, .. } if tn == "Bytes" => true,
                            _ => false,
                        };
                        if copy_int_arr {
                            if eff_name == "Bytes" {
                                env.copy_bytes_state(&src_flat, name);
                            }
                            let ak = format!("__arr__{}", name);
                            let sak = format!("__arr__{}", src_flat);
                            smt_premises.push((
                                Expr {
                                    kind: ExprKind::Binary {
                                        op: BinOp::Eq,
                                        left: Box::new(Expr { kind: ExprKind::Ident(ak), span, id: Default::default() }),
                                        right: Box::new(Expr { kind: ExprKind::Ident(sak), span, id: Default::default() }),
                                    },
                                    span,
                                    id: Default::default(),
                                },
                                BTreeMap::new(),
                            ));
                        }
                    }
                }
            }
        }
    }

    pub(super) fn transfer_call_ret_sym(
        &mut self,
        call_ret: &str,
        target: &str,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    ) {
        if call_ret == target {
            return;
        }
        env.rename_symbol(call_ret, target);
        rename_ident_in_premises(smt_premises, call_ret, target);
        let int_moves: Vec<(String, String)> = smt_int_vars
            .iter()
            .filter_map(|k| crate::l0::rename_key_var(k, call_ret, target).map(|nk| (k.clone(), nk)))
            .collect();
        for (ok, nk) in int_moves {
            smt_int_vars.remove(&ok);
            smt_int_vars.insert(nk.clone());
            if let Some(sk) = self.fn_state.cur_int_var_kinds.remove(&ok) {
                self.fn_state.cur_int_var_kinds.entry(nk.clone()).or_insert(sk);
            }
            if self.fn_state.cur_uint64_vars.remove(&ok) {
                self.fn_state.cur_uint64_vars.insert(nk);
            }
        }
        let elem_moves: Vec<(String, String, ScalarKind)> = self
            .fn_state
            .cur_elem_int_kinds
            .iter()
            .filter_map(|(k, &esk)| {
                crate::l0::rename_key_var(k, call_ret, target).map(|nk| (k.clone(), nk, esk))
            })
            .collect();
        for (ok, nk, esk) in elem_moves {
            self.fn_state.cur_elem_int_kinds.remove(&ok);
            self.fn_state.cur_elem_int_kinds.entry(nk).or_insert(esk);
        }
        let float_moves: Vec<(String, String, crate::smt::SmtSort)> = self
            .fn_state.cur_float_sorts
            .iter()
            .filter_map(|(k, &fs)| {
                crate::l0::rename_key_var(k, call_ret, target).map(|nk| (k.clone(), nk, fs))
            })
            .collect();
        for (ok, nk, fs) in float_moves {
            self.fn_state.cur_float_sorts.remove(&ok);
            self.fn_state.cur_float_sorts.entry(nk).or_insert(fs);
        }
        let bool_moves: Vec<(String, String)> = self
            .fn_state.cur_bool_vars
            .iter()
            .filter_map(|k| crate::l0::rename_key_var(k, call_ret, target).map(|nk| (k.clone(), nk)))
            .collect();
        for (ok, nk) in bool_moves {
            self.fn_state.cur_bool_vars.remove(&ok);
            self.fn_state.cur_bool_vars.insert(nk);
        }
        let gv_moves: Vec<(String, String, crate::smt::SmtSort)> = self
            .fn_state.cur_ghost_view_sorts
            .iter()
            .filter_map(|(k, &gs)| {
                crate::l0::rename_key_var(k, call_ret, target).map(|nk| (k.clone(), nk, gs))
            })
            .collect();
        for (ok, nk, gs) in gv_moves {
            self.fn_state.cur_ghost_view_sorts.remove(&ok);
            self.fn_state.cur_ghost_view_sorts.entry(nk).or_insert(gs);
        }
    }
}
