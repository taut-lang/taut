use super::*;

impl CheckerCtx {
    /// Unwraps a record literal, `RecordUpdate`, or record-update desugared block
    /// `{ let tmp = base; Rec { f = tmp.f, ... } }` back into `(record_name, substituted_fields)`
    /// so L0 & SMT `ensures` / `let` / `assign` checks see all `result.field == base.field` equalities.
    pub(super) fn unwrap_record_lit_or_update(&self, te: &Expr) -> Option<(String, Vec<(String, Expr)>)> {
        match &te.kind {
            ExprKind::RecordLit { name, fields, .. } => Some((name.clone(), fields.clone())),
            ExprKind::RecordUpdate { name, base, fields, .. } => {
                let mut out = fields.clone();
                if let Some(rec) = self.records.get(name) {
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
                    Stmt::Let { name: tmp, value: base, is_mut: false, .. },
                    Some(tail),
                ) = (&blk.stmts[0], blk.tail.as_deref())
                {
                    if expr_simple_path(base).is_some() {
                        if let ExprKind::RecordLit { name: rname, fields, .. } = &tail.kind {
                            let mut smap = BTreeMap::new();
                            smap.insert(tmp.clone(), base.clone());
                            let sub_fields = fields
                                .iter()
                                .map(|(fnm, fexpr)| (fnm.clone(), substitute_expr_idents(fexpr, &smap)))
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
        // Isolate postcondition return symbol `result` from any user parameter/const named `result`!
        let result_collides = var_types.contains_key("result") || self.consts.contains_key("result");
        let ret_sym = if result_collides {
            self.fresh_internal_name("__ret")
        } else {
            "result".to_string()
        };
        let mut ens_subst = BTreeMap::new();
        if result_collides {
            ens_subst.insert("result".to_string(), ret_sym.clone());
        }
        let ens_for_l0 = if result_collides {
            let mut emap = BTreeMap::new();
            emap.insert(
                "result".to_string(),
                Expr {
                    kind: ExprKind::Ident(ret_sym.clone()),
                    span: ens.span,
                 id: Default::default() },
            );
            substitute_expr_idents(ens, &emap)
        } else {
            ens.clone()
        };

        let mut check_env = env.clone();
        check_env.remove_var_and_fields(&ret_sym);
        if let Some(te) = tail_expr {
            let abs = env.eval_abs_int(te, None);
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
            } else if taut_prove::l0::L0Env::extract_linear_form(te, None).is_some() {
                let lin_eq = Expr::new(
                    ExprKind::Binary {
                        op: BinOp::Eq,
                        left: Box::new(Expr::new(ExprKind::Ident(ret_sym.clone()), te.span)),
                        right: Box::new(te.clone()),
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
            if let Some((_, fields)) = self.unwrap_record_lit_or_update(te) {
                for (fname, fexpr) in &fields {
                    let rf = format!("{}.{}", ret_sym, fname);
                    check_env.set_int(rf.clone(), env.eval_abs_int(fexpr, None));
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
                    }
                }
            } else if let ExprKind::Tuple(elems) = &te.kind {
                for (tidx, eexpr) in elems.iter().enumerate() {
                    let rt = format!("{}.{}", ret_sym, tidx);
                    check_env.set_int(rt.clone(), env.eval_abs_int(eexpr, None));
                    if let Some(ep) = expr_simple_path(eexpr) {
                        check_env.diffs.insert((rt.clone(), ep.clone()), 0);
                        check_env.diffs.insert((ep.clone(), rt.clone()), 0);
                    }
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
                // Propagate symbolic length `__len__<ret_sym>` for direct List/Text/Bytes returns!
                let rlk = format!("__len__{}", ret_sym);
                match &te.kind {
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
                        if let Some(fp) = expr_simple_path(te) {
                            let slk = format!("__len__{}", fp.replace('.', "__"));
                            check_env.set_int(rlk.clone(), env.get_int(&slk));
                            check_env.diffs.insert((rlk.clone(), slk.clone()), 0);
                            check_env.diffs.insert((slk.clone(), rlk.clone()), 0);
                            if let Some(prods) = env.product_lbs.get(&slk).cloned() {
                                for (a, b) in prods {
                                    check_env.record_product_lb(rlk.clone(), a, b);
                                }
                            }
                        } else if let Some(crs) = self
                            .cur_call_ret_syms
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
        match check_env.check_predicate(&ens_for_l0, ens_self_var) {
            L0Result::Proved => {
                if let Some((label, rule)) = self.try_audit_l0_predicate_kernel(
                    &ens_for_l0,
                    ens_self_var,
                    &check_env,
                    smt_premises,
                    &format!("ensures on `{}`", f.name),
                ) {
                    self.record_farkas_audit(label, rule);
                }
                self.proofs.push(ProofRecord {
                    obligation: format!("ensures on `{}`", f.name),
                    tier: ProofTier::L0Fast,
                    span: ens.span,
                });
                return;
            }
            L0Result::Disproved(reason) => {
                self.diagnostics.push(Diagnostic {
                    code: "V1004".into(),
                    message: format!("postcondition `ensures` violated on `{}`", f.name),
                    span: ens.span,
                    notes: vec![reason],
                    counterexample: BTreeMap::new(),
                });
                return;
            }
            L0Result::Unknown => {}
        }

        let mut q = self.new_smt_query();
        self.declare_query_vars(&mut q, smt_int_vars);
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
            .and_then(|rt| self.adt_registry.adt_name_for_type(rt, &self.type_aliases))
        {
            q.declare_adt(ret_sym.clone(), ename);
        } else {
            q.declare_int(ret_sym.clone());
        }
        for (p, s) in smt_premises {
            let _ = q.add_premise_expr(p, s);
        }
        if let Some(te) = tail_expr {
            if let Some((rname, fields)) = self.unwrap_record_lit_or_update(te) {
                let rec_decl = self.records.get(&rname).cloned();
                for (fname, fexpr) in &fields {
                    let rf_smt = format!("{}__{}", ret_sym, fname);
                    let fty = rec_decl
                        .as_ref()
                        .and_then(|r| r.fields.iter().find(|fld| fld.name == *fname))
                        .map(|fld| fld.ty.clone())
                        .unwrap_or_else(|| self.infer_expr_type(fexpr, var_types));
                    if q.is_expr_declared(fexpr, &BTreeMap::new()) {
                        if let Some(fsort) = self.float_sort_of_ty(&fty) {
                            match fsort {
                                crate::smt::SmtSort::Float32 => q.declare_f32(rf_smt.clone()),
                                _ => q.declare_f64(rf_smt.clone()),
                            }
                            let _ = q.add_binding_eq(&rf_smt, fexpr, &BTreeMap::new());
                        } else if self.is_bool_ty(&fty) {
                            q.declare_bool(rf_smt.clone());
                            let _ = q.add_binding_eq(&rf_smt, fexpr, &BTreeMap::new());
                        } else if self.is_int_ty(&fty) {
                            q.declare_int(rf_smt.clone());
                            let _ = q.add_binding_eq(&rf_smt, fexpr, &BTreeMap::new());
                        }
                    }
                    if let Some(fp) = expr_simple_path(fexpr) {
                        let rlk = format!("__len__{}__{}", ret_sym, fname);
                        let slk = format!("__len__{}", fp.replace('.', "__"));
                        q.declare_int(rlk.clone());
                        q.declare_int(slk.clone());
                        q.premises.push(format!("(= {} {})", rlk, slk));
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
                        } else if self.is_int_ty(&ety) {
                            q.declare_int(rt_smt.clone());
                            let _ = q.add_binding_eq(&rt_smt, eexpr, &BTreeMap::new());
                        }
                    }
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
                        } else if self.is_int_ty(ety) {
                            q.declare_int(rt_smt.clone());
                            let _ = q.add_binding_eq(&rt_smt, &src_e, &BTreeMap::new());
                        }
                    }
                }
            } else {
                // Propagate symbolic length `__len__<ret_sym>` into SMT premises for direct List/Text/Bytes returns!
                let rlk = format!("__len__{}", ret_sym);
                match &te.kind {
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
                        if let Some(fp) = expr_simple_path(te) {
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
                            .cur_call_ret_syms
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
                                    if let Some(rec) = self.records.get(&rname).cloned() {
                                        for fld in &rec.fields {
                                            let r_fld = format!("{}__{}", ret_sym, fld.name);
                                            let c_fld = format!("{}__{}", crs, fld.name);
                                            if self.is_int_ty(&fld.ty) {
                                                q.declare_int(r_fld.clone());
                                                q.declare_int(c_fld.clone());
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
                if q.add_binding_eq(&ret_sym, te, &BTreeMap::new()).is_ok() {
                    // bound structurally via `(= <ret_sym> <te>)`
                } else if q.is_block_declared(&f.body, &BTreeMap::new())
                    && let Ok(body_smt) = q.encode_block_with_default_fp(&f.body, &BTreeMap::new(), ret_fp_sort)
                {
                    q.premises.push(format!("(= {} {})", ret_sym, body_smt));
                }
            }
        } else if q.is_block_declared(&f.body, &BTreeMap::new())
            && let Ok(body_smt) = q.encode_block_with_default_fp(&f.body, &BTreeMap::new(), ret_fp_sort)
        {
            q.premises.push(format!("(= {} {})", ret_sym, body_smt));
        }
        if let Err(e) = q.set_goal_expr(ens, &ens_subst) {
            self.diagnostics.push(Diagnostic {
                code: "V1005".into(),
                message: format!("unproved `ensures` on `{}` (Fail-Closed)", f.name),
                span: ens.span,
                notes: vec![e],
                counterexample: BTreeMap::new(),
            });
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
                self.proofs.push(ProofRecord {
                    obligation: format!("ensures on `{}`", f.name),
                    tier: ProofTier::L1Smt,
                    span: ens.span,
                });
            }
            SmtOutcome::Counterexample(ce) => self.diagnostics.push(Diagnostic {
                code: "V1004".into(),
                message: format!("postcondition `ensures` may be violated on `{}`", f.name),
                span: ens.span,
                notes: vec!["counterexample found by L1 SMT (Z3)".into()],
                counterexample: ce,
            }),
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
                        &self.smt_pure_fns,
                    )
                {
                    self.proofs.push(ProofRecord {
                        obligation: format!("ensures on `{}`", f.name),
                        tier: ProofTier::L1Smt,
                        span: ens.span,
                    });
                    return;
                }
                self.diagnostics.push(Diagnostic {
                    code: "V1005".into(),
                    message: format!("unproved `ensures` on `{}` (Fail-Closed)", f.name),
                    span: ens.span,
                    notes: vec![msg],
                    counterexample: BTreeMap::new(),
                });
            }
        }
    }

    pub(super) fn compute_elem_abs_int(&self, elem_ty: &TypeExpr, base_env: &L0Env) -> Option<AbsInt> {
        let mut tmp = L0Env {
            pure_fns: base_env.pure_fns.clone(),
            pure_fn_overloads: base_env.pure_fn_overloads.clone(),
            type_aliases: base_env.type_aliases.clone(),
            ..Default::default()
        };
        let mut cur = elem_ty.clone();
        let mut refined = false;
        for _ in 0..8 {
            let TypeExpr::Named { name, args, .. } = cur else {
                break;
            };
            if let Some(sk) = ScalarKind::from_name(&name) {
                if sk.is_int() {
                    if let (Some(lo), Some(hi)) = (sk.min_i128(), sk.max_i128()) {
                        if sk != ScalarKind::I64 {
                            let prev = tmp.get_int("__elem__");
                            tmp.set_int(
                                "__elem__",
                                prev.refine_interval(Interval { min: lo, max: hi }),
                            );
                            refined = true;
                        }
                    }
                }
                break;
            } else if let Some(alias) = self.type_aliases.get(&name) {
                if let Some(pred) = instantiate_alias_predicate(alias, &args) {
                    tmp.assume_expr(&pred, Some("__elem__"));
                    refined = true;
                }
                cur = alias.base.clone();
            } else {
                break;
            }
        }
        if refined {
            Some(tmp.get_int("__elem__"))
        } else {
            None
        }
    }

    pub(super) fn resolve_alias_predicate(&self, ty: &TypeExpr) -> Option<Expr> {
        let mut combined: Option<Expr> = None;
        let mut cur = ty.clone();
        for _ in 0..16 {
            let TypeExpr::Named { name, args, .. } = cur else {
                break;
            };
            let Some(alias) = self.type_aliases.get(&name) else {
                break;
            };
            if let Some(p) = instantiate_alias_predicate(alias, &args) {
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
            cur = instantiate_alias_base(alias, &args);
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
            pure_fns: self.pure_fns.clone(),
            pure_fn_overloads: self.pure_fn_overloads.clone(),
            type_aliases: self.type_aliases.clone(),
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
        if q.set_goal_expr(&pred, &subst).is_ok() && q.solve() == SmtOutcome::Proved {
            return CastVerdict::Infallible;
        }
        // 3. L1 Z3 disjointness: `P_src(__src) => !P_dst(__src)`
        let neg_pred = Expr {
            kind: ExprKind::Unary {
                op: UnOp::Not,
                expr: Box::new(pred),
            },
            span: Span::default(),
         id: Default::default() };
        if q.set_goal_expr(&neg_pred, &subst).is_ok() && q.solve() == SmtOutcome::Proved {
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
            if let Some(sk) = ScalarKind::from_name(name) {
                if sk.is_int() {
                    smt_int_vars.insert(var_name.to_string());
                    if let (Some(lo), Some(hi)) = (sk.min_i128(), sk.max_i128()) {
                        if sk != ScalarKind::I64 {
                            env.set_int(
                                var_name,
                                AbsInt::top().refine_interval(Interval { min: lo, max: hi }),
                            );
                            if var_name != "_" {
                                if let Ok(lo64) = i64::try_from(lo) {
                                    smt_premises.push((
                                        Expr {
                                            kind: ExprKind::Binary {
                                                op: BinOp::Ge,
                                                left: Box::new(Expr { kind: ExprKind::Ident(var_name.to_string()), span: *span, id: Default::default() }),
                                                right: Box::new(Expr { kind: ExprKind::Int(lo64), span: *span, id: Default::default() }),
                                            },
                                            span: *span,
                                            id: Default::default(),
                                        },
                                        BTreeMap::new(),
                                    ));
                                }
                                if let Ok(hi64) = i64::try_from(hi) {
                                    smt_premises.push((
                                        Expr {
                                            kind: ExprKind::Binary {
                                                op: BinOp::Le,
                                                left: Box::new(Expr { kind: ExprKind::Ident(var_name.to_string()), span: *span, id: Default::default() }),
                                                right: Box::new(Expr { kind: ExprKind::Int(hi64), span: *span, id: Default::default() }),
                                            },
                                            span: *span,
                                            id: Default::default(),
                                        },
                                        BTreeMap::new(),
                                    ));
                                }
                            }
                        }
                    }
                } else if sk.is_float() {
                    env.float_precisions.insert(var_name.to_string(), sk);
                    real_vars.insert(var_name.to_string());
                }
            } else if let Some(alias) = self.type_aliases.get(name) {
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
    ) -> CastVerdict {
        let mut dst_pred = self.resolve_alias_predicate(dst_ty);
        // Primitive narrow integer target types (e.g. `as? UInt8`, `as? Int16`, `as? UInt64`)
        // carry implicit numeric bounds `[dlo, dhi]` that MUST be proved before eliding checks!
        let dst_base_resolved = self.resolve_base_type(dst_ty);
        if let TypeExpr::Named { name, args, .. } = &dst_base_resolved {
            if args.is_empty() {
                if let Some(dsk) = ScalarKind::from_name(name).filter(|k| k.is_int()) {
                    let dlo = dsk.min_i128().unwrap();
                    let dhi = dsk.max_i128().unwrap();
                    let abs = env.eval_abs_int(inner, None);
                    if abs.interval.max < dlo || abs.interval.min > dhi {
                        return CastVerdict::Disjoint(format!(
                            "value interval [{}, {}] is disjoint from `{}` range [{}, {}]",
                            abs.interval.min, abs.interval.max, name, dlo, dhi
                        ));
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
        let abs = env.eval_abs_int(inner, None);
        check_env.set_int("__cast_v", abs);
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
            L0Result::Disproved(reason) => return CastVerdict::Disjoint(reason),
            L0Result::Unknown => {}
        }
        if !self.expr_smt_encodable(inner) {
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
        }
        for (p, s) in smt_premises {
            let _ = q.add_premise_expr(p, s);
        }
        if q.add_binding_eq("__cast_v", inner, &BTreeMap::new()).is_err() {
            return CastVerdict::Fallible;
        }
        let mut subst = BTreeMap::new();
        subst.insert("self".into(), "__cast_v".into());
        if q.set_goal_expr(&pred, &subst).is_ok() && q.solve() == SmtOutcome::Proved {
            return CastVerdict::Infallible;
        }
        let neg_pred = Expr {
            kind: ExprKind::Unary {
                op: UnOp::Not,
                expr: Box::new(pred),
            },
            span: inner.span,
         id: Default::default() };
        if q.set_goal_expr(&neg_pred, &subst).is_ok() && q.solve() == SmtOutcome::Proved {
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
                    if is_list_filled_callee(callee)
                        && self.is_int_ty(&fill_elem_ty)
                        && self.expr_smt_encodable(&args[1].value)
                    {
                        let ak = format!("__arr__{}", name);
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
                                                value: args[1].value.clone(),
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
                if let Some(sp_src) = expr_simple_path(value) {
                    let eff_name = effective_ty.display_name();
                    if sp_src != name
                        && (eff_name.starts_with("List[") || eff_name == "Text" || eff_name == "Bytes")
                    {
                        let lk = format!("__len__{}", name);
                        let slk = format!("__len__{}", sp_src.replace('.', "__"));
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
            smt_int_vars.insert(nk);
        }
        let float_moves: Vec<(String, String, crate::smt::SmtSort)> = self
            .cur_float_sorts
            .iter()
            .filter_map(|(k, &fs)| {
                crate::l0::rename_key_var(k, call_ret, target).map(|nk| (k.clone(), nk, fs))
            })
            .collect();
        for (ok, nk, fs) in float_moves {
            self.cur_float_sorts.remove(&ok);
            self.cur_float_sorts.entry(nk).or_insert(fs);
        }
        let bool_moves: Vec<(String, String)> = self
            .cur_bool_vars
            .iter()
            .filter_map(|k| crate::l0::rename_key_var(k, call_ret, target).map(|nk| (k.clone(), nk)))
            .collect();
        for (ok, nk) in bool_moves {
            self.cur_bool_vars.remove(&ok);
            self.cur_bool_vars.insert(nk);
        }
        let gv_moves: Vec<(String, String, crate::smt::SmtSort)> = self
            .cur_ghost_view_sorts
            .iter()
            .filter_map(|(k, &gs)| {
                crate::l0::rename_key_var(k, call_ret, target).map(|nk| (k.clone(), nk, gs))
            })
            .collect();
        for (ok, nk, gs) in gv_moves {
            self.cur_ghost_view_sorts.remove(&ok);
            self.cur_ghost_view_sorts.entry(nk).or_insert(gs);
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn apply_call_postconditions(
        &mut self,
        label: &str,
        fdecl: &FnDecl,
        ret_ty: Option<&TypeExpr>,
        arity_ok: bool,
        inout_param_names: &BTreeSet<String>,
        mutated_inout_targets: &[(String, TypeExpr)],
        param_arg_map: &BTreeMap<String, Expr>,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        span: Span,
    ) {
        // Explicit recursive `decreases` verification BEFORE widening `inout` targets so
        // pre-call argument values remain intact in `env` / `smt_premises`.
        let is_rec_call = self.is_in_same_rec_cycle(fdecl);
        let explicit_rec_ok = if arity_ok && is_rec_call && !self.cur_fn_decreases.is_empty() {
            let is_direct_self = self.cur_fn_name.as_deref() == Some(fdecl.name.as_str());
            let callee_measures: Option<Vec<Expr>> = if is_direct_self {
                Some(self.cur_fn_decreases.iter().map(|(e, _)| e.clone()).collect())
            } else {
                let cm = Self::flatten_decreases(&fdecl.decreases);
                if cm.len() == self.cur_fn_decreases.len() {
                    Some(cm)
                } else {
                    None
                }
            };
            if let Some(cmeasures) = callee_measures {
                let diag_before = self.diagnostics.len();
                let mut call_measures = Vec::with_capacity(cmeasures.len());
                for m in &cmeasures {
                    let cm = substitute_expr_idents(m, param_arg_map);
                    let ge0 = Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Ge,
                            left: Box::new(cm.clone()),
                            right: Box::new(Expr {
                                kind: ExprKind::Int(0),
                                span,
                                id: Default::default(),
                            }),
                        },
                        span,
                        id: Default::default(),
                    };
                    self.check_predicate_obligation(
                        &ge0,
                        None,
                        env,
                        smt_int_vars,
                        smt_premises,
                        &format!("recursive call to `{}` `decreases` measure >= 0", label),
                        "E0433",
                        "E0433",
                        span,
                    );
                    call_measures.push(cm);
                }
                // Build lexicographic strict-decrease predicate:
                // (c_0 < s_0) || (c_0 == s_0 && c_1 < s_1) || ...
                let mut lex_pred: Option<Expr> = None;
                for i in 0..call_measures.len() {
                    let lt_i = Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Lt,
                            left: Box::new(call_measures[i].clone()),
                            right: Box::new(Expr {
                                kind: ExprKind::Ident(self.cur_fn_decreases[i].1.clone()),
                                span,
                                id: Default::default(),
                            }),
                        },
                        span,
                        id: Default::default(),
                    };
                    let mut clause = lt_i;
                    for j in (0..i).rev() {
                        let eq_j = Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Eq,
                                left: Box::new(call_measures[j].clone()),
                                right: Box::new(Expr {
                                    kind: ExprKind::Ident(self.cur_fn_decreases[j].1.clone()),
                                    span,
                                    id: Default::default(),
                                }),
                            },
                            span,
                            id: Default::default(),
                        };
                        clause = Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::And,
                                left: Box::new(eq_j),
                                right: Box::new(clause),
                            },
                            span,
                            id: Default::default(),
                        };
                    }
                    lex_pred = Some(match lex_pred {
                        None => clause,
                        Some(acc) => Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Or,
                                left: Box::new(acc),
                                right: Box::new(clause),
                            },
                            span,
                            id: Default::default(),
                        },
                    });
                }
                if let Some(lp) = lex_pred {
                    self.check_predicate_obligation(
                        &lp,
                        None,
                        env,
                        smt_int_vars,
                        smt_premises,
                        &format!("recursive call to `{}` strictly decreases termination measure", label),
                        "E0433",
                        "E0433",
                        span,
                    );
                }
                Some(self.diagnostics.len() == diag_before)
            } else {
                None
            }
        } else {
            None
        };

        let mut inout_prev_map: BTreeMap<String, String> = BTreeMap::new();
        for (v, pty) in mutated_inout_targets {
            // Automatic precise `modifies` frame inference (F5): look up the conservatively
            // inferred mutated field set for this `inout` parameter so unmodified record fields
            // preserve BOTH L0 bounds and exact SMT frame equalities (`v.f == old(v.f)`)!
            let matching_param_name = param_arg_map.iter().find_map(|(pn, arg_e)| {
                if inout_param_names.contains(pn)
                    && expr_simple_path(arg_e).as_deref() == Some(v.as_str())
                {
                    Some(pn.clone())
                } else {
                    None
                }
            });
            let precise_mod_fields: Option<BTreeSet<String>> = matching_param_name.as_ref().and_then(|pn| {
                let fn_map = self
                    .fn_modifies
                    .get(label)
                    .or_else(|| self.fn_modifies.get(&fdecl.name))?;
                match fn_map.get(pn) {
                    Some(ParamModifies::Fields(fs)) => Some(fs.clone()),
                    _ => None,
                }
            });

            let is_scalar = self.is_int_ty(pty)
                || self.is_float_ty(pty)
                || self.is_bool_ty(pty)
                || self.ghost_view_sort_of_ty(pty).is_some();
            if is_scalar {
                env.remove_var_and_fields(v);
                let prev = self.fresh_internal_name(&format!("__ssa_{}", v.replace('.', "_")));
                if let Some(fsort) = self.float_sort_of_ty(pty) {
                    self.cur_float_sorts.insert(prev.clone(), fsort);
                } else if self.is_bool_ty(pty) {
                    self.cur_bool_vars.insert(prev.clone());
                } else if let Some(gvs) = self.ghost_view_sort_of_ty(pty) {
                    self.cur_ghost_view_sorts.insert(prev.clone(), gvs);
                    self.cur_ghost_view_sorts.insert(v.clone(), gvs);
                } else {
                    smt_int_vars.insert(prev.clone());
                }
                rename_ident_in_premises(smt_premises, v, &prev);
                inout_prev_map.insert(v.clone(), prev);
            } else {
                // For records, snapshot scalar & ghost-view field pre-states for `old(r.field)`.
                // When `precise_mod_fields` proves a field is NOT modified by the callee, keep its
                // L0 facts intact and emit an exact SMT frame preservation equality `v.fld == prev_fk`!
                let mut preserved_frame_eqs: Vec<(String, String)> = Vec::new();
                if let Some(ref mod_fs) = precise_mod_fields {
                    for mf in mod_fs {
                        env.remove_var_and_fields(&format!("{}.{}", v, mf));
                    }
                } else {
                    env.remove_var_and_fields(v);
                }
                if let TypeExpr::Named { name: rname, .. } = self.resolve_base_type(pty) {
                    if let Some(rec) = self.records.get(&rname).cloned() {
                        for fld in &rec.fields {
                            let fk = format!("{}.{}", v, fld.name);
                            let gv_sort = self.ghost_view_sort_of_ty(&fld.ty);
                            if self.is_int_ty(&fld.ty)
                                || self.is_float_ty(&fld.ty)
                                || self.is_bool_ty(&fld.ty)
                                || gv_sort.is_some()
                            {
                                let prev_fk = self.fresh_internal_name(&format!(
                                    "__ssa_{}_{}",
                                    v.replace('.', "_"),
                                    fld.name
                                ));
                                if let Some(fsort) = self.float_sort_of_ty(&fld.ty) {
                                    self.cur_float_sorts.insert(prev_fk.clone(), fsort);
                                } else if self.is_bool_ty(&fld.ty) {
                                    self.cur_bool_vars.insert(prev_fk.clone());
                                } else if let Some(gvs) = gv_sort {
                                    self.cur_ghost_view_sorts.insert(prev_fk.clone(), gvs);
                                    self.cur_ghost_view_sorts.insert(fk.clone(), gvs);
                                } else {
                                    smt_int_vars.insert(prev_fk.clone());
                                }
                                rename_ident_in_premises(smt_premises, &fk, &prev_fk);
                                let is_unmodified = precise_mod_fields
                                    .as_ref()
                                    .is_some_and(|mfs| !mfs.contains(&fld.name));
                                if is_unmodified {
                                    preserved_frame_eqs.push((fk.clone(), prev_fk.clone()));
                                }
                                inout_prev_map.insert(fk, prev_fk);
                            }
                        }
                    }
                }
                smt_premises.retain(|(p, s)| !premise_mentions_target(p, s, v));
                for (fk, prev_fk) in preserved_frame_eqs {
                    smt_premises.push((
                        Self::make_bind_eq(
                            fk,
                            Expr {
                                kind: ExprKind::Ident(prev_fk),
                                span,
                                id: Default::default(),
                            },
                            span,
                        ),
                        BTreeMap::new(),
                    ));
                }
            }
            if precise_mod_fields.is_none() || is_scalar {
                self.assume_type_facts(v, pty, env, smt_int_vars, smt_premises);
            }
        }
        // Unified single-point postcondition instantiation for ALL verified calls:
        // - Allocates an isolated fresh per-call return symbol `__call_ret_*`
        // - Binds `"result"` LAST so a callee parameter named `result` can NEVER overwrite it
        // - Rewrites `old(...)` to this call's pre-call SSA snapshots and drops any unresolved `old(...)`
        //   (so caller entry `old__x` is NEVER conflated with callee `old(x)`)!
        // Soundness gate for recursive / mutually-recursive calls:
        // A call inside a recursive cycle (`f -> f` or `f -> g -> f`) may assume `fdecl.ensures`
        // as an inductive hypothesis ONLY when well-founded termination (natural-number descent
        // `0 <= arg_p < p` OR strict ADT structural subterm descent) is statically proved!
        // Prevents circular unsound proofs like `fn bad(n Int) ensures false { bad(n) }`.
        // Layer-3 `proof fn` -> Layer-1/business-code soundness bridge:
        // 1. Fail-Closed gate: ONLY kernel-verified Layer-3 `proof fn` theorems (`res.ok == true`)
        //    may inject their `ensures` into Layer-0/1 callers.
        // 2. Peano Nat domain gate: Layer-3 `proof fn` encodes `Int`/`Int64` parameters as Peano
        //    `Nat` (`>= 0`), so every signed-integer argument at the call site MUST be proved `>= 0`
        //    (`E0752`) before the theorem's postcondition is instantiated!
        let is_layer3_proof_fn = fdecl.attrs.iter().any(|a| a.name == "proof.fn");
        let layer3_bridge_ok = if is_layer3_proof_fn {
            if !self.verified_layer3_proof_fns.contains(&fdecl.name) {
                false
            } else {
                let diag_before = self.diagnostics.len();
                for p in &fdecl.params {
                    let base = self.resolve_base_type(&p.ty);
                    let is_signed_int = matches!(
                        base,
                        TypeExpr::Named { ref name, .. }
                            if matches!(name.as_str(), "Int" | "Int64" | "Int32" | "Int16" | "Int8" | "ISize")
                    );
                    if is_signed_int {
                        if let Some(arg_e) = param_arg_map.get(&p.name) {
                            let ge0 = Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Ge,
                                    left: Box::new(arg_e.clone()),
                                    right: Box::new(Expr {
                                        kind: ExprKind::Int(0),
                                        span: arg_e.span,
                                        id: Default::default(),
                                    }),
                                },
                                span: arg_e.span,
                                id: Default::default(),
                            };
                            self.check_predicate_obligation(
                                &ge0,
                                None,
                                env,
                                smt_int_vars,
                                smt_premises,
                                &format!(
                                    "Layer-3 Peano Nat domain (`{} >= 0`) for theorem `{}`",
                                    p.name, label
                                ),
                                "E0752",
                                "E0752",
                                arg_e.span,
                            );
                        }
                    }
                }
                self.diagnostics.len() == diag_before
            }
        } else {
            true
        };

        // Single Total/Partial Soundness Chokepoint (`E0433`):
        // Inside ANY erased `ghost` / `assert { ... }` / `assert ... by { ... }` proof context,
        // calling a potentially non-terminating (`Div`) function (one with an unguarded `while`,
        // unbounded `loop`, unguarded recursion, or transitive call to one) is strictly forbidden!
        // Prevents partial-correctness `while x >= 0 invariant x >= 0 { x = 0 }` from leaking
        // `ensures false` into an erased proof block and falsifying runtime `ensures`!
        let non_total_in_ghost = self.in_ghost
            && !fdecl.attrs.iter().any(|a| a.name == "proof.fn")
            && (self.non_total_fns.contains(&fdecl.name)
                || block_has_unguarded_loop(&fdecl.body));
        if non_total_in_ghost {
            self.diagnostics.push(Diagnostic {
                code: "E0433".into(),
                message: format!(
                    "cannot call potentially non-terminating function `{}` inside `ghost`/proof context (total correctness required)",
                    label
                ),
                span,
                notes: vec![
                    "erased proof/ghost contexts require provably terminating (`Tot`) callees so partial correctness cannot leak `false` into runtime postconditions".into(),
                    format!("add explicit `decreases` clauses to all loops/recursion in `{}`", label),
                ],
                counterexample: BTreeMap::new(),
            });
        }

        let allow_ensures_injection = if non_total_in_ghost || !layer3_bridge_ok {
            false
        } else if !is_rec_call {
            true
        } else if let Some(ok) = explicit_rec_ok {
            ok
        } else {
            self.prove_recursive_call_decreases(fdecl, param_arg_map, env, smt_int_vars, smt_premises, span)
        };

        let ret_has_refinement = ret_ty.is_some_and(|rt| match rt {
            TypeExpr::Named { name, .. } => {
                self.type_aliases
                    .get(name)
                    .is_some_and(|a| a.predicate.is_some())
                    || self.records.get(name).is_some_and(|r| {
                        !r.where_clauses.is_empty() || r.fields.iter().any(|f| f.predicate.is_some())
                    })
            }
            _ => false,
        });
        if arity_ok && allow_ensures_injection && (!fdecl.ensures.is_empty() || ret_has_refinement) {
            let call_ret = self.fresh_internal_name("__call_ret");
            if let Some(rt) = ret_ty {
                self.assume_type_facts(&call_ret, rt, env, smt_int_vars, smt_premises);
            }
            let mut ens_map: BTreeMap<String, Expr> = BTreeMap::new();
            for (pname, arg_expr) in param_arg_map {
                let mut val = arg_expr.clone();
                if !inout_param_names.contains(pname) && !inout_prev_map.is_empty() {
                    for (mut_t, prev_sym) in &inout_prev_map {
                        let _ = rename_ident_in_expr_checked(&mut val, mut_t, prev_sym);
                    }
                }
                ens_map.insert(pname.clone(), val);
            }
            ens_map.insert(
                "result".to_string(),
                Expr {
                    kind: ExprKind::Ident(call_ret.clone()),
                    span,
                 id: Default::default() },
            );
            for ens in &fdecl.ensures {
                let norm_ens = if is_layer3_proof_fn {
                    Self::normalize_peano_expr_for_l1(ens)
                } else {
                    ens.clone()
                };
                let mut inst = substitute_expr_idents(&norm_ens, &ens_map);
                if !inout_prev_map.is_empty() {
                    rewrite_old_to_prev_in_expr(&mut inst, &inout_prev_map);
                }
                if expr_contains_old(&inst) {
                    continue;
                }
                env.assume_expr(&inst, None);
                env.assume_float_expr(&inst, None);
                smt_premises.push((inst, BTreeMap::new()));
                if is_layer3_proof_fn {
                    let ob = format!("Layer-3 LCF theorem `{}` bridged into L0/L1", label);
                    let rule = taut_prove::proof_kernel::KernelRule::EqualSubst {
                        lhs: "theorem".into(),
                        rhs: label.to_string(),
                        template: "L3::theorem".into(),
                        substituted: format!("L3::{}", label),
                    };
                    if taut_prove::proof_kernel::verify_kernel_rule(&rule, None).is_ok() {
                        self.record_farkas_audit(ob.clone(), rule);
                    }
                    self.proofs.push(ProofRecord {
                        obligation: ob,
                        tier: ProofTier::L0Fast,
                        span,
                    });
                } else if fdecl.is_ghost {
                    let ob = format!("lemma `{}` postcondition applied", label);
                    let rule = taut_prove::proof_kernel::KernelRule::EqualSubst {
                        lhs: "lemma".into(),
                        rhs: label.to_string(),
                        template: "postcondition(lemma)".into(),
                        substituted: format!("postcondition({})", label),
                    };
                    if taut_prove::proof_kernel::verify_kernel_rule(&rule, None).is_ok() {
                        self.record_farkas_audit(ob.clone(), rule);
                    }
                    self.proofs.push(ProofRecord {
                        obligation: ob,
                        tier: ProofTier::L0Fast,
                        span,
                    });
                }
            }
            self.cur_call_ret_syms
                .insert((span.start, span.end), call_ret);
        }
    }

    /// Unpacks explicit `decreases` clauses into a flat lexicographic measure vector:
    /// both `decreases m, n` and `decreases (m, n)` produce `[m, n]`.
    pub(super) fn flatten_decreases(decs: &[Expr]) -> Vec<Expr> {
        if decs.len() == 1 {
            if let ExprKind::Tuple(elems) = &decs[0].kind {
                return elems.clone();
            }
        }
        decs.to_vec()
    }

    /// Proves that a recursive call strictly decreases a well-founded termination measure
    /// (either `0 <= arg_p < p` on an integer parameter, or strict ADT structural subterm descent).
    /// Strictly Fail-Closed: returns `false` if no decreasing measure is proved.
    fn prove_recursive_call_decreases(
        &self,
        callee: &FnDecl,
        param_arg_map: &BTreeMap<String, Expr>,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        span: Span,
    ) -> bool {
        let is_direct_self = self.cur_fn_name.as_deref() == Some(callee.name.as_str());
        for p in &callee.params {
            let Some(arg_e) = param_arg_map.get(&p.name) else {
                continue;
            };
            // 1. Structural ADT subterm descent: `arg_e` is a strict subterm of `p` extracted in `match p { ... }`
            if self
                .adt_registry
                .adt_name_for_type(&p.ty, &self.type_aliases)
                .is_some()
            {
                if let ExprKind::Ident(arg_v) = &arg_e.kind {
                    if is_direct_self && self.is_strict_adt_subterm(arg_v, &p.name) {
                        return true;
                    }
                }
                continue;
            }
            // 2. Well-founded Nat descent: `0 <= arg_e && arg_e < p`
            if !self.is_int_ty(&p.ty) {
                continue;
            }
            if !is_direct_self && !smt_int_vars.contains(&p.name) {
                continue;
            }
            let ge_zero = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Ge,
                    left: Box::new(arg_e.clone()),
                    right: Box::new(Expr {
                        kind: ExprKind::Int(0),
                        span,
                        id: Default::default(),
                    }),
                },
                span,
                id: Default::default(),
            };
            let lt_param = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Lt,
                    left: Box::new(arg_e.clone()),
                    right: Box::new(Expr {
                        kind: ExprKind::Ident(p.name.clone()),
                        span,
                        id: Default::default(),
                    }),
                },
                span,
                id: Default::default(),
            };
            let descent = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::And,
                    left: Box::new(ge_zero),
                    right: Box::new(lt_param),
                },
                span,
                id: Default::default(),
            };
            if matches!(env.check_predicate(&descent, None), L0Result::Proved) {
                return true;
            }
            let mut q = self.new_smt_query();
            self.declare_query_vars(&mut q, smt_int_vars);
            for (pr, s) in smt_premises {
                let _ = q.add_premise_expr(pr, s);
            }
            if q.set_goal_expr(&descent, &BTreeMap::new()).is_ok()
                && matches!(q.solve(), SmtOutcome::Proved)
            {
                return true;
            }
        }
        false
    }

    pub(super) fn resolve_target_type(&self, target: &str, var_types: &BTreeMap<String, TypeExpr>) -> Option<TypeExpr> {
        if let Some(ty) = var_types.get(target) {
            return Some(ty.clone());
        }
        if let Some((base, field)) = target.split_once('.') {
            if let Some(bty) = var_types.get(base) {
                if let TypeExpr::Named { name: rname, .. } = self.resolve_base_type(bty) {
                    if let Some(rec) = self.records.get(&rname) {
                        if let Some(fld) = rec.fields.iter().find(|f| f.name == field) {
                            return Some(fld.ty.clone());
                        }
                    }
                }
            }
        }
        None
    }

    pub(super) fn assume_target_type_facts(
        &mut self,
        target: &str,
        var_types: &BTreeMap<String, TypeExpr>,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    ) {
        if let Some(ty) = self.resolve_target_type(target, var_types) {
            self.assume_type_facts(target, &ty, env, smt_int_vars, smt_premises);
        }
    }

    pub(super) fn widen_mutated_targets(
        &mut self,
        mutated: &BTreeSet<String>,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &BTreeMap<String, TypeExpr>,
    ) {
        for mv in mutated {
            env.remove_var_and_fields(mv);
            smt_premises.retain(|(p, s)| !premise_mentions_target(p, s, mv));
            self.assume_target_type_facts(mv, var_types, env, smt_int_vars, smt_premises);
        }
    }

    #[allow(clippy::too_many_arguments)]
    /// Renames every pre-branch scalar variable in `expr` using `pre_ssa`, failing closed (`None`)
    /// if `expr` mutates any state, is not SMT-encodable, or references any target in `forbidden`.
    pub(super) fn rename_expr_with_pre_ssa(
        &self,
        expr: &Expr,
        pre_ssa: &BTreeMap<String, String>,
        forbidden: &BTreeSet<String>,
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> Option<Expr> {
        let mut expr_muts = BTreeSet::new();
        self.collect_mutated_targets_in_expr(expr, var_types, &mut expr_muts);
        if !expr_muts.is_empty() || !self.expr_smt_encodable(expr) {
            return None;
        }
        let mut refs = BTreeSet::new();
        collect_expr_var_refs(expr, &BTreeMap::new(), &mut refs);
        for fb in forbidden {
            if refs.iter().any(|r| paths_overlap(r, fb)) {
                return None;
            }
        }
        let mut cloned = expr.clone();
        for (orig, prev) in pre_ssa {
            if !rename_ident_in_expr_checked(&mut cloned, orig, prev) {
                return None;
            }
        }
        Some(cloned)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn extract_scalar_phi_from_if(
        &self,
        cond_e: &Expr,
        then_blk: &Block,
        else_opt: Option<&Expr>,
        target_path: &str,
        prev_name: &str,
        pre_ssa: &BTreeMap<String, String>,
        forbidden: &BTreeSet<String>,
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> Option<Expr> {
        let cond_ren = self.rename_expr_with_pre_ssa(cond_e, pre_ssa, forbidden, var_types)?;
        let then_val = self.extract_scalar_phi_from_block(
            then_blk,
            target_path,
            prev_name,
            pre_ssa,
            forbidden,
            var_types,
        )?;
        let else_val = match else_opt {
            None => Expr {
                kind: ExprKind::Ident(prev_name.to_string()),
                span: cond_e.span,
             id: Default::default() },
            Some(eb) => self.extract_scalar_phi_from_expr(
                eb,
                target_path,
                prev_name,
                pre_ssa,
                forbidden,
                var_types,
            )?,
        };
        Some(Expr {
            kind: ExprKind::If {
                cond: Box::new(cond_ren),
                then_block: Block {
                    stmts: Vec::new(),
                    tail: Some(Box::new(then_val)),
                    span: then_blk.span,
                },
                else_branch: Some(Box::new(else_val)),
            },
            span: cond_e.span,
         id: Default::default() })
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn extract_scalar_phi_from_expr(
        &self,
        expr: &Expr,
        target_path: &str,
        prev_name: &str,
        pre_ssa: &BTreeMap<String, String>,
        forbidden: &BTreeSet<String>,
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> Option<Expr> {
        let mut muts = BTreeSet::new();
        self.collect_mutated_targets_in_expr(expr, var_types, &mut muts);
        if !muts.iter().any(|m| paths_overlap(m, target_path)) {
            return Some(Expr {
                kind: ExprKind::Ident(prev_name.to_string()),
                span: expr.span,
             id: Default::default() });
        }
        match &expr.kind {
            ExprKind::Block(blk) => self.extract_scalar_phi_from_block(
                blk,
                target_path,
                prev_name,
                pre_ssa,
                forbidden,
                var_types,
            ),
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => self.extract_scalar_phi_from_if(
                cond,
                then_block,
                else_branch.as_deref(),
                target_path,
                prev_name,
                pre_ssa,
                forbidden,
                var_types,
            ),
            _ => None,
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn extract_scalar_phi_from_block(
        &self,
        blk: &Block,
        target_path: &str,
        prev_name: &str,
        pre_ssa: &BTreeMap<String, String>,
        base_forbidden: &BTreeSet<String>,
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> Option<Expr> {
        let mut blk_muts = BTreeSet::new();
        self.collect_mutated_targets_in_block(blk, var_types, &mut blk_muts);
        if !blk_muts.iter().any(|m| paths_overlap(m, target_path)) {
            return Some(Expr {
                kind: ExprKind::Ident(prev_name.to_string()),
                span: blk.span,
             id: Default::default() });
        }
        if blk.tail.is_some() || blk.stmts.is_empty() {
            return None;
        }
        let mut written_so_far = base_forbidden.clone();
        let mut found: Option<Expr> = None;
        for stmt in &blk.stmts {
            match stmt {
                Stmt::Assign {
                    target,
                    op,
                    value,
                    span,
                 .. } => {
                    let tpath = expr_simple_path(target)?;
                    if tpath == target_path {
                        if found.is_some() {
                            return None;
                        }
                        let rhs = match assign_op_to_binop(*op) {
                            None => value.clone(),
                            Some(bop) => Expr {
                                kind: ExprKind::Binary {
                                    op: bop,
                                    left: Box::new(target.clone()),
                                    right: Box::new(value.clone()),
                                },
                                span: *span,
                             id: Default::default() },
                        };
                        let rhs_ren = self.rename_expr_with_pre_ssa(
                            &rhs,
                            pre_ssa,
                            &written_so_far,
                            var_types,
                        )?;
                        found = Some(rhs_ren);
                        written_so_far.insert(tpath);
                    } else if paths_overlap(&tpath, target_path) {
                        return None;
                    } else {
                        written_so_far.insert(tpath);
                    }
                }
                Stmt::Expr { expr, .. } => {
                    let mut emuts = BTreeSet::new();
                    self.collect_mutated_targets_in_expr(expr, var_types, &mut emuts);
                    if emuts.iter().any(|m| paths_overlap(m, target_path)) {
                        if found.is_some() {
                            return None;
                        }
                        let nested = self.extract_scalar_phi_from_expr(
                            expr,
                            target_path,
                            prev_name,
                            pre_ssa,
                            &written_so_far,
                            var_types,
                        )?;
                        found = Some(nested);
                    }
                    written_so_far.extend(emuts);
                }
                _ => return None,
            }
        }
        found.or_else(|| {
            Some(Expr {
                kind: ExprKind::Ident(prev_name.to_string()),
                span: blk.span,
             id: Default::default() })
        })
    }

    pub(super) fn merge_mutated_targets_after_branches(
        &mut self,
        mutated: &BTreeSet<String>,
        branch_envs: &[L0Env],
        if_phi: Option<(&Expr, &Block, Option<&Expr>)>,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &BTreeMap<String, TypeExpr>,
    ) {
        if branch_envs.is_empty() {
            self.widen_mutated_targets(mutated, env, smt_int_vars, smt_premises, var_types);
            return;
        }
        let first = &branch_envs[0];
        let rest = &branch_envs[1..];
        // Compute exact affine linear equalities that hold across ALL control-flow branches!
        let joined_linear_eqs: Vec<BTreeMap<String, i128>> = first
            .linear_eqs
            .iter()
            .filter(|(_, row)| rest.iter().all(|b| b.linear_implies_zero(row)))
            .map(|(_, row)| row.clone())
            .collect();
        // Pre-pass: SSA-detach every active scalar mutated target BEFORE emitting any phi-node,
        // so conditions & RHS expressions referencing sibling mutated variables (e.g. `pos == 0 && cash >= px`)
        // consistently bind to pre-branch SSA symbols rather than post-branch mutated values.
        let mut active_mutated: Vec<String> = Vec::new();
        let mut pre_ssa: BTreeMap<String, String> = BTreeMap::new();
        let mut non_scalar_mutated: BTreeSet<String> = BTreeSet::new();
        for mv in mutated {
            if mutated
                .iter()
                .any(|other| other != mv && crate::l0::key_matches_var(mv, other))
            {
                continue;
            }
            active_mutated.push(mv.clone());
            let target_ty = self.resolve_target_type(mv, var_types);
            let is_scalar = target_ty.as_ref().is_some_and(|t| {
                self.is_int_ty(t) || self.is_float_ty(t) || self.is_bool_ty(t)
            });
            if is_scalar {
                let prev = self.fresh_internal_name(&format!("__ssa_{}", mv.replace('.', "_")));
                if let Some(fsort) = target_ty.as_ref().and_then(|t| self.float_sort_of_ty(t)) {
                    self.cur_float_sorts.insert(prev.clone(), fsort);
                } else if target_ty.as_ref().is_some_and(|t| self.is_bool_ty(t)) {
                    self.cur_bool_vars.insert(prev.clone());
                } else {
                    smt_int_vars.insert(prev.clone());
                }
                rename_ident_in_premises(smt_premises, mv, &prev);
                pre_ssa.insert(mv.clone(), prev);
            } else {
                non_scalar_mutated.insert(mv.clone());
            }
        }

        for mv in &active_mutated {
            // 1. Collect candidate keys from branch 0 matching `mv` (including `mv.*` and `__len__<mv_flat>*`)
            let mut cand_keys = BTreeSet::new();
            for k in first
                .ints
                .keys()
                .chain(first.bools.keys())
                .chain(first.floats.keys())
                .chain(first.finite_floats.iter())
                .chain(first.nonzero_floats.iter())
                .chain(first.float_precisions.keys())
            {
                if crate::l0::key_matches_var(k, mv) {
                    cand_keys.insert(k.clone());
                }
            }
            let mut joined_ints: Vec<(String, AbsInt)> = Vec::new();
            let mut joined_bools: Vec<(String, bool)> = Vec::new();
            let mut joined_floats: Vec<(String, (f64, f64))> = Vec::new();
            let mut joined_finites: Vec<String> = Vec::new();
            let mut joined_nonzeros: Vec<String> = Vec::new();
            let mut joined_precs: Vec<(String, ScalarKind)> = Vec::new();
            let mut joined_bit_masks: Vec<(String, (u64, u64))> = Vec::new();
            for k in &cand_keys {
                if let Some(&iv0) = first.ints.get(k) {
                    if rest.iter().all(|b| b.ints.contains_key(k)) {
                        let mut acc = iv0;
                        for b in rest {
                            acc = acc.join(b.ints[k]);
                        }
                        joined_ints.push((k.clone(), acc));
                    }
                }
                if let Some(&b0) = first.bools.get(k) {
                    if rest.iter().all(|b| b.bools.get(k) == Some(&b0)) {
                        joined_bools.push((k.clone(), b0));
                    }
                }
                if first.finite_floats.contains(k)
                    && rest.iter().all(|b| b.finite_floats.contains(k))
                {
                    joined_finites.push(k.clone());
                }
                if first.nonzero_floats.contains(k)
                    && rest.iter().all(|b| b.nonzero_floats.contains(k))
                {
                    joined_nonzeros.push(k.clone());
                }
                if let Some(&(lo0, hi0)) = first.floats.get(k) {
                    if rest.iter().all(|b| b.floats.contains_key(k)) {
                        let mut lo = lo0;
                        let mut hi = hi0;
                        for b in rest {
                            let (bl, bh) = b.floats[k];
                            lo = lo.min(bl);
                            hi = hi.max(bh);
                        }
                        if !lo.is_nan() && !hi.is_nan() && lo <= hi {
                            joined_floats.push((k.clone(), (lo, hi)));
                        }
                    }
                }
                if let Some(&sk0) = first.float_precisions.get(k) {
                    if rest.iter().all(|b| b.float_precisions.get(k) == Some(&sk0)) {
                        joined_precs.push((k.clone(), sk0));
                    }
                }
                let k_expr = Expr::new(ExprKind::Ident(k.clone()), Span::default());
                if let Some((mut bm, mut bp)) = first.eval_bit_mask(&k_expr, None) {
                    let mut all_ok = true;
                    for b in rest {
                        if let Some((m, p)) = b.eval_bit_mask(&k_expr, None) {
                            bm &= m;
                            bp |= p;
                        } else {
                            all_ok = false;
                            break;
                        }
                    }
                    if all_ok && bp <= i64::MAX as u64 {
                        joined_bit_masks.push((k.clone(), (bm, bp)));
                    }
                }
            }

            // 2. Wipe pre-branch L0 facts for `mv` (and `mv.*`, `__len__*`, `__arr__*`).
            env.remove_var_and_fields(mv);

            // 3. Emit sound SSA phi-node for scalar targets (including multi-var `if`/`else if`/nested `if`),
            //    or invalidate pre-branch SMT premises for non-scalar targets.
            let target_ty = self.resolve_target_type(mv, var_types);
            let mut emitted_phi = false;
            if let Some(prev) = pre_ssa.get(mv) {
                if let Some((cond_e, then_blk, else_opt)) = if_phi
                    && !mutated
                        .iter()
                        .any(|other| other != mv && paths_overlap(other, mv))
                {
                    if let Some(phi_expr) = self.extract_scalar_phi_from_if(
                        cond_e,
                        then_blk,
                        else_opt,
                        mv,
                        prev,
                        &pre_ssa,
                        &non_scalar_mutated,
                        var_types,
                    ) {
                        smt_premises.push((
                            Self::make_bind_eq(mv.clone(), phi_expr, cond_e.span),
                            BTreeMap::new(),
                        ));
                        emitted_phi = true;
                    }
                }
            } else {
                smt_premises.retain(|(p, s)| !premise_mentions_target(p, s, mv));
            }

            // 4. Restore declared type facts (`Pos`, `Fin`, `float_precisions`, etc.).
            self.assume_target_type_facts(mv, var_types, env, smt_int_vars, smt_premises);

            // 5. Merge sound branch-joined L0 facts back into `env` (and integer bounds into SMT).
            for (k, sk) in joined_precs {
                env.float_precisions.insert(k, sk);
            }
            for (k, (bm, bp)) in joined_bit_masks {
                env.set_bit_mask(k, bm, bp);
            }
            for k in joined_finites {
                env.finite_floats.insert(k);
            }
            for k in joined_nonzeros {
                env.nonzero_floats.insert(k);
            }
            for (k, (lo, hi)) in joined_floats {
                if lo.is_finite() && hi.is_finite() {
                    env.set_float(k, lo, hi);
                } else {
                    env.floats.insert(k, (lo, hi));
                }
            }
            for (k, b) in joined_bools {
                env.bools.insert(k, b);
            }
            for (k, abs) in joined_ints {
                let existing = env.get_int(&k);
                let combined = AbsInt {
                    interval: existing.interval.intersect(abs.interval),
                    cong: existing.cong.meet(abs.cong),
                    non_zero: existing.non_zero || abs.non_zero,
                };
                env.set_int(k.clone(), combined);
                if !emitted_phi
                    && k == *mv
                    && target_ty.as_ref().is_some_and(|t| self.is_int_ty(t))
                {
                    let dummy_span = Span { start: 0, end: 0, line: 0, col: 0, file_id: 0 };
                    if combined.interval.min > (i64::MIN as i128) / 2
                        && combined.interval.min <= i64::MAX as i128
                    {
                        smt_premises.push((
                            Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Ge,
                                    left: Box::new(Expr { kind: ExprKind::Ident(k.clone()), span: dummy_span , id: Default::default() }),
                                    right: Box::new(Expr { kind: ExprKind::Int(combined.interval.min as i64), span: dummy_span , id: Default::default() }),
                                },
                                span: dummy_span,
                             id: Default::default() },
                            BTreeMap::new(),
                        ));
                    }
                    if combined.interval.max < (i64::MAX as i128) / 2
                        && combined.interval.max >= i64::MIN as i128
                    {
                        smt_premises.push((
                            Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Le,
                                    left: Box::new(Expr { kind: ExprKind::Ident(k.clone()), span: dummy_span , id: Default::default() }),
                                    right: Box::new(Expr { kind: ExprKind::Int(combined.interval.max as i64), span: dummy_span , id: Default::default() }),
                                },
                                span: dummy_span,
                             id: Default::default() },
                            BTreeMap::new(),
                        ));
                    }
                }
            }
        }
        for row in joined_linear_eqs {
            env.add_linear_eq(row);
        }
    }

    pub(super) fn collect_mutated_targets_in_block(
        &self,
        blk: &Block,
        var_types: &BTreeMap<String, TypeExpr>,
        out: &mut BTreeSet<String>,
    ) {
        self.collect_mutated_targets_in_block_opt(blk, Some(var_types), out);
    }

    pub(super) fn collect_mutated_targets_in_expr(
        &self,
        expr: &Expr,
        var_types: &BTreeMap<String, TypeExpr>,
        out: &mut BTreeSet<String>,
    ) {
        self.collect_mutated_targets_in_expr_opt(expr, Some(var_types), out);
    }

    pub(super) fn collect_mutated_targets_in_block_opt(
        &self,
        blk: &Block,
        var_types: Option<&BTreeMap<String, TypeExpr>>,
        out: &mut BTreeSet<String>,
    ) {
        let mut local_vt: Option<BTreeMap<String, TypeExpr>> = var_types.cloned();
        for stmt in &blk.stmts {
            match stmt {
                Stmt::Let {
                    name, ty, value, ..
                } => {
                    self.collect_mutated_targets_in_expr_opt(value, local_vt.as_ref(), out);
                    if let Some(vt) = local_vt.as_mut() {
                        if name != "_" {
                            let eff_ty = ty
                                .clone()
                                .unwrap_or_else(|| self.infer_expr_type(value, vt));
                            vt.insert(name.clone(), eff_ty);
                        }
                    }
                }
                Stmt::LetTuple {
                    names, ty, value, ..
                } => {
                    self.collect_mutated_targets_in_expr_opt(value, local_vt.as_ref(), out);
                    if let Some(vt) = local_vt.as_mut() {
                        let eff_ty = ty
                            .clone()
                            .unwrap_or_else(|| self.infer_expr_type(value, vt));
                        if let TypeExpr::Tuple(elems, _) = self.resolve_base_type(&eff_ty) {
                            for (n, ety) in names.iter().zip(elems.into_iter()) {
                                if n != "_" {
                                    vt.insert(n.clone(), ety);
                                }
                            }
                        }
                    }
                }
                Stmt::Assign { target, value, .. } => {
                    self.collect_mutated_targets_in_expr_opt(value, local_vt.as_ref(), out);
                    match &target.kind {
                        ExprKind::Ident(s) => {
                            out.insert(s.clone());
                        }
                        ExprKind::Field { target: obj, field } => {
                            if let ExprKind::Ident(s) = &obj.kind {
                                out.insert(format!("{}.{}", s, field));
                            } else if let Some(root) = extract_access_path(obj).and_then(|p| p.into_iter().next()) {
                                out.insert(root);
                            }
                        }
                        ExprKind::Index { target: list_expr, index } => {
                            self.collect_mutated_targets_in_expr_opt(index, local_vt.as_ref(), out);
                            if let Some(lp) = expr_simple_path(list_expr) {
                                out.insert(format!("__arr__{}", lp.replace('.', "__")));
                            } else if let Some(root) = extract_access_path(list_expr).and_then(|p| p.into_iter().next()) {
                                out.insert(root);
                            }
                        }
                        _ => {}
                    }
                }
                Stmt::Mutate { target, body, .. } | Stmt::Phase { target, body, .. } => {
                    out.insert(target.clone());
                    self.collect_mutated_targets_in_block_opt(body, local_vt.as_ref(), out);
                }
                Stmt::While { cond, body, .. } => {
                    self.collect_mutated_targets_in_expr_opt(cond, local_vt.as_ref(), out);
                    self.collect_mutated_targets_in_block_opt(body, local_vt.as_ref(), out);
                }
                Stmt::For {
                    binding,
                    iter,
                    body,
                    ..
                } => {
                    self.collect_mutated_targets_in_expr_opt(iter, local_vt.as_ref(), out);
                    let for_vt = local_vt.as_ref().map(|vt| {
                        let mut fvt = vt.clone();
                        let iter_ty = self.resolve_base_type(&self.infer_expr_type(iter, vt));
                        match (&iter_ty, binding) {
                            (TypeExpr::Named { name, .. }, ForBinding::Ident(v))
                                if name == "Range" && v != "_" =>
                            {
                                fvt.insert(v.clone(), named_ty("Int"));
                            }
                            (TypeExpr::Array { elem, .. }, ForBinding::Ident(v)) if v != "_" => {
                                fvt.insert(v.clone(), (**elem).clone());
                            }
                            (TypeExpr::Named { name, args, .. }, ForBinding::Ident(v))
                                if name == "List" && args.len() == 1 && v != "_" =>
                            {
                                fvt.insert(v.clone(), args[0].clone());
                            }
                            _ => {
                                if let Some(elem_ty) = self.resolve_iterator_elem_ty(&iter_ty) {
                                    match binding {
                                        ForBinding::Ident(v) if v != "_" => {
                                            fvt.insert(v.clone(), elem_ty);
                                        }
                                        ForBinding::Tuple(names) => {
                                            if let TypeExpr::Tuple(elems, _) = self.resolve_base_type(&elem_ty) {
                                                for (i, n) in names.iter().enumerate() {
                                                    if n != "_" {
                                                        if let Some(et) = elems.get(i) {
                                                            fvt.insert(n.clone(), et.clone());
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                        _ => {}
                                    }
                                }
                            }
                        }
                        fvt
                    });
                    self.collect_mutated_targets_in_block_opt(body, for_vt.as_ref(), out);
                }
                Stmt::Return { value: Some(e), .. }
                | Stmt::Assert { cond: e, .. }
                | Stmt::Expr { expr: e, .. } => {
                    self.collect_mutated_targets_in_expr_opt(e, local_vt.as_ref(), out);
                }
                Stmt::Defer { body, .. } | Stmt::Ghost { body, .. } => {
                    self.collect_mutated_targets_in_block_opt(body, local_vt.as_ref(), out);
                }
                Stmt::Return { value: None, .. } | Stmt::Break { .. } | Stmt::Continue { .. } => {}
            }
        }
        if let Some(tail) = &blk.tail {
            self.collect_mutated_targets_in_expr_opt(tail, local_vt.as_ref(), out);
        }
    }

    pub(super) fn collect_mutated_targets_in_expr_opt(
        &self,
        expr: &Expr,
        var_types: Option<&BTreeMap<String, TypeExpr>>,
        out: &mut BTreeSet<String>,
    ) {
        match &expr.kind {
            ExprKind::Binary { left, right, .. }
            | ExprKind::Index { target: left, index: right }
            | ExprKind::Range { start: left, end: right } => {
                self.collect_mutated_targets_in_expr_opt(left, var_types, out);
                self.collect_mutated_targets_in_expr_opt(right, var_types, out);
            }
            ExprKind::Unary { expr: inner, .. }
            | ExprKind::Cast { expr: inner, .. }
            | ExprKind::TryCast { expr: inner, .. }
            | ExprKind::Try(inner)
            | ExprKind::Await(inner)
            | ExprKind::Field { target: inner, .. }
            | ExprKind::TupleIndex { target: inner, .. }
            | ExprKind::ArrayRepeat { value: inner, .. }
            | ExprKind::GenericInst { expr: inner, .. } => {
                self.collect_mutated_targets_in_expr_opt(inner, var_types, out);
            }
            ExprKind::Tuple(es) | ExprKind::List(es) | ExprKind::MacroCall { args: es, .. } => {
                for e in es {
                    self.collect_mutated_targets_in_expr_opt(e, var_types, out);
                }
            }
            ExprKind::RecordLit { fields, .. } => {
                for (_, e) in fields {
                    self.collect_mutated_targets_in_expr_opt(e, var_types, out);
                }
            }
            ExprKind::Call { callee, args } => {
                self.collect_mutated_targets_in_expr_opt(callee, var_types, out);
                for a in args {
                    self.collect_mutated_targets_in_expr_opt(&a.value, var_types, out);
                }
                let record_target = |e: &Expr, out: &mut BTreeSet<String>| {
                    if let Some(tp) = expr_simple_path(e) {
                        out.insert(tp);
                    } else if let Some(root) = extract_access_path(e).and_then(|ap| ap.into_iter().next()) {
                        out.insert(root);
                    }
                };
                match &callee.kind {
                    ExprKind::Ident(fname) => {
                        if let Some(cands) = self.fn_overloads.get(fname) {
                            let resolved_fd = var_types.and_then(|vt| {
                                self.select_overload(fname, cands, false, &[], args, vt, Span::default()).ok()
                            });
                            if let Some(fd) = resolved_fd {
                                for (p, a) in fd.params.iter().zip(args.iter()) {
                                    if p.is_inout {
                                        record_target(&a.value, out);
                                    }
                                }
                            } else {
                                for fd in cands {
                                    for (p, a) in fd.params.iter().zip(args.iter()) {
                                        if p.is_inout {
                                            record_target(&a.value, out);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    ExprKind::GenericInst { expr: inner, type_args } => {
                        if let ExprKind::Ident(fname) = &inner.kind {
                            if let Some(cands) = self.fn_overloads.get(fname) {
                                let resolved_fd = var_types.and_then(|vt| {
                                    self.select_overload(fname, cands, false, type_args, args, vt, Span::default()).ok()
                                });
                                if let Some(fd) = resolved_fd {
                                    for (p, a) in fd.params.iter().zip(args.iter()) {
                                        if p.is_inout {
                                            record_target(&a.value, out);
                                        }
                                    }
                                } else {
                                    for fd in cands {
                                        for (p, a) in fd.params.iter().zip(args.iter()) {
                                            if p.is_inout {
                                                record_target(&a.value, out);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    ExprKind::Field { target, field } => {
                        let mut resolved_mdecl: Option<FnDecl> = None;
                        if let Some(vt) = var_types {
                            if let ExprKind::Ident(tname) = &target.kind {
                                if !vt.contains_key(tname) && self.is_known_type_name(tname) {
                                    resolved_mdecl = self.resolve_assoc_method_overload_best(tname, field, &[], args, vt);
                                }
                            } else if let ExprKind::GenericInst { expr: inner, .. } = &target.kind {
                                if let ExprKind::Ident(tname) = &inner.kind {
                                    resolved_mdecl = self.resolve_assoc_method_overload_best(tname, field, &[], args, vt);
                                }
                            }
                            if resolved_mdecl.is_none() {
                                let recv_ty = self.infer_expr_type(target, vt);
                                resolved_mdecl = self.resolve_method_overload_best(&recv_ty, field, &[], args, vt);
                            }
                        }
                        if let Some(mdecl) = resolved_mdecl {
                            let has_self = mdecl.params.first().is_some_and(|p| p.name == "self");
                            if has_self && mdecl.params[0].is_inout {
                                record_target(target, out);
                            }
                            let exp_params = if has_self { &mdecl.params[1..] } else { &mdecl.params[..] };
                            for (p, a) in exp_params.iter().zip(args.iter()) {
                                if p.is_inout {
                                    record_target(&a.value, out);
                                }
                            }
                        } else {
                            // Conservative fallback whenever receiver type is unknown/unresolved:
                            // inspect ALL methods named `field` across inherent methods, impl methods,
                            // and interfaces for BOTH `inout self` AND explicit `inout` arguments!
                            let mut candidates: Vec<&[_]> = Vec::new();
                            for ((_, mn), fds) in self.inherent_methods.iter() {
                                if mn == field {
                                    for fd in fds {
                                        candidates.push(&fd.params);
                                    }
                                }
                            }
                            for ((_, mn), fds) in self.impl_methods.iter() {
                                if mn == field {
                                    for (_, fd) in fds {
                                        candidates.push(&fd.params);
                                    }
                                }
                            }
                            for iface in self.interfaces.values() {
                                for m in &iface.methods {
                                    if &m.name == field {
                                        candidates.push(&m.params);
                                    }
                                }
                            }
                            for params in candidates {
                                let has_self = params.first().is_some_and(|p| p.name == "self");
                                if has_self && params[0].is_inout {
                                    record_target(target, out);
                                }
                                let exp_params = if has_self { &params[1..] } else { params };
                                for (p, a) in exp_params.iter().zip(args.iter()) {
                                    if p.is_inout {
                                        record_target(&a.value, out);
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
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
                self.collect_mutated_targets_in_expr_opt(cond, var_types, out);
                self.collect_mutated_targets_in_block_opt(then_block, var_types, out);
                if let Some(eb) = else_branch {
                    self.collect_mutated_targets_in_expr_opt(eb, var_types, out);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.collect_mutated_targets_in_expr_opt(scrutinee, var_types, out);
                let scrut_ty = var_types.map(|vt| self.infer_expr_type(scrutinee, vt));
                for a in arms {
                    let arm_vt = var_types.map(|vt| {
                        let mut avt = vt.clone();
                        if let Some(ref st) = scrut_ty {
                            self.bind_match_arm_types(st, a, &mut avt);
                        }
                        avt
                    });
                    if let Some(g) = &a.guard {
                        self.collect_mutated_targets_in_expr_opt(g, arm_vt.as_ref(), out);
                    }
                    self.collect_mutated_targets_in_expr_opt(&a.body, arm_vt.as_ref(), out);
                }
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
                self.collect_mutated_targets_in_block_opt(b, var_types, out);
            }
            ExprKind::ComptimeFor { iter, body, .. } => {
                self.collect_mutated_targets_in_expr_opt(iter, var_types, out);
                self.collect_mutated_targets_in_block_opt(body, var_types, out);
            }
            _ => {}
        }
    }
}
