use super::*;

impl CheckerCtx {
    /// Unwraps a record literal, `RecordUpdate`, or record-update desugared block
    /// `{ let tmp = base; Rec { f = tmp.f, ... } }` back into `(record_name, substituted_fields)`
    /// so L0 & SMT `ensures` / `let` / `assign` checks see all `result.field == base.field` equalities.
    pub(super) fn unwrap_record_lit_or_update(&self, te: &Expr) -> Option<(String, Vec<(String, Expr)>)> {
        match &te.kind {
            ExprKind::RecordLit { name, fields, .. } => {
                let mut out = fields.clone();
                if let Some(rec) = self.records.get(name) {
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
                if q.add_binding_eq(&ret_sym, te, &BTreeMap::new()).is_ok() {
                    // bound structurally via `(= <ret_sym> <te>)`, preserving pure `define-fun` bodies
                } else {
                    let te_resolved = self.replace_call_ret_syms(te);
                    if q.add_binding_eq(&ret_sym, &te_resolved, &BTreeMap::new()).is_ok() {
                        // fallback for impure/method calls in branches (`if ok { p.commit() } else { p.cancel() }`)
                    } else if q.is_block_declared(&f.body, &BTreeMap::new())
                        && let Ok(body_smt) = q.encode_block_with_default_fp(&f.body, &BTreeMap::new(), ret_fp_sort)
                    {
                        q.premises.push(format!("(= {} {})", ret_sym, body_smt));
                    }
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
                if let Some(sp_src) = expr_simple_path(value) {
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
                            } else if matches!(
                                self.resolve_base_type(&fld.ty),
                                TypeExpr::Named { name, .. } if name == "List" || name == "Bytes"
                            ) {
                                // SoA Multi-List / Bytes field frame preservation: snapshot `__len__v__fld`
                                // and `__arr__v__fld` before wiping `v`, and emit exact frame equalities
                                // whenever `precise_mod_fields` proves this field is untouched by the callee!
                                let flat = format!("{}__{}", v.replace('.', "__"), fld.name);
                                let lk = format!("__len__{}", flat);
                                let ak = format!("__arr__{}", flat);
                                let prev_lk = self.fresh_internal_name(&format!("__ssa_{}", lk));
                                let prev_ak = self.fresh_internal_name(&format!("__arr__ssa_{}", flat));
                                smt_int_vars.insert(lk.clone());
                                smt_int_vars.insert(prev_lk.clone());
                                rename_ident_in_premises(smt_premises, &ak, &prev_ak);
                                rename_ident_in_premises(smt_premises, &lk, &prev_lk);
                                let is_unmodified = precise_mod_fields
                                    .as_ref()
                                    .is_some_and(|mfs| !mfs.contains(&fld.name));
                                if is_unmodified {
                                    preserved_frame_eqs.push((lk.clone(), prev_lk.clone()));
                                    preserved_frame_eqs.push((ak.clone(), prev_ak.clone()));
                                }
                                inout_prev_map.insert(lk, prev_lk);
                                inout_prev_map.insert(ak, prev_ak);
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

    /// Replaces subexpressions whose span matches a recorded call return symbol in
    /// `self.cur_call_ret_syms` with `ExprKind::Ident(crs)` so `verify_ensures` can bind
    /// branch/control-flow tail expressions (e.g. `if ok { p.commit() } else { p.cancel() }`)
    /// directly to their already-constrained call return symbols.
    pub(super) fn replace_call_ret_syms(&self, expr: &Expr) -> Expr {
        if let Some(crs) = self
            .cur_call_ret_syms
            .get(&(expr.span.start, expr.span.end))
        {
            return Expr {
                kind: ExprKind::Ident(crs.clone()),
                span: expr.span,
                id: expr.id,
            };
        }
        let mut out = expr.clone();
        match &mut out.kind {
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                *cond = Box::new(self.replace_call_ret_syms(cond));
                if let Some(tail) = &mut then_block.tail {
                    *tail = Box::new(self.replace_call_ret_syms(tail));
                }
                if let Some(eb) = else_branch {
                    *eb = Box::new(self.replace_call_ret_syms(eb));
                }
            }
            ExprKind::Block(b) => {
                if let Some(tail) = &mut b.tail {
                    *tail = Box::new(self.replace_call_ret_syms(tail));
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                *scrutinee = Box::new(self.replace_call_ret_syms(scrutinee));
                for arm in arms {
                    arm.body = self.replace_call_ret_syms(&arm.body);
                }
            }
            ExprKind::Binary { left, right, .. } => {
                *left = Box::new(self.replace_call_ret_syms(left));
                *right = Box::new(self.replace_call_ret_syms(right));
            }
            ExprKind::Unary { expr: inner, .. } => {
                *inner = Box::new(self.replace_call_ret_syms(inner));
            }
            _ => {}
        }
        out
    }

    /// Snapshot pre-call length & array facts before an in-place OOP sequence/Bytes mutation
    /// (`xs.push`, `arena.ops.push`, `b.push_u{16,32,64}_{le,be}`, `b.write_u{16,32,64}_{le,be}`, `b.set`).
    pub(super) fn snapshot_oop_seq_mut(
        &self,
        expr: &Expr,
        env: &L0Env,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> Option<OopSeqMutSnap> {
        let ExprKind::Call { callee, args } = &expr.kind else {
            return None;
        };
        let ExprKind::Field { target, field } = &callee.kind else {
            return None;
        };
        if !args.iter().all(|a| a.name.is_none()) {
            return None;
        }
        let lpath = expr_simple_path(target)?;
        let recv_ty = self.resolve_base_type(&self.infer_expr_type(target, var_types));
        let is_bytes = matches!(&recv_ty, TypeExpr::Named { name, .. } if name == "Bytes");
        let is_list = matches!(&recv_ty, TypeExpr::Named { name, .. } if name == "List");
        if !is_list && !is_bytes {
            return None;
        }
        let kind = match (field.as_str(), args.len(), is_bytes) {
            ("push", 1, false) => OopSeqMutKind::ListPush(args[0].value.clone()),
            ("push", 1, true) => OopSeqMutKind::BytesPush {
                width: 1,
                helper: "__smt_bytes_push_u8",
                val: args[0].value.clone(),
            },
            ("push_u16_le", 1, true) => OopSeqMutKind::BytesPush { width: 2, helper: "__smt_bytes_push_u16_le", val: args[0].value.clone() },
            ("push_u16_be", 1, true) => OopSeqMutKind::BytesPush { width: 2, helper: "__smt_bytes_push_u16_be", val: args[0].value.clone() },
            ("push_u32_le", 1, true) => OopSeqMutKind::BytesPush { width: 4, helper: "__smt_bytes_push_u32_le", val: args[0].value.clone() },
            ("push_u32_be", 1, true) => OopSeqMutKind::BytesPush { width: 4, helper: "__smt_bytes_push_u32_be", val: args[0].value.clone() },
            ("push_u64_le", 1, true) => OopSeqMutKind::BytesPush { width: 8, helper: "__smt_bytes_push_u64_le", val: args[0].value.clone() },
            ("push_u64_be", 1, true) => OopSeqMutKind::BytesPush { width: 8, helper: "__smt_bytes_push_u64_be", val: args[0].value.clone() },
            ("write_u16_le", 2, true) => OopSeqMutKind::BytesWrite { helper: "__smt_bytes_write_u16_le", off: args[0].value.clone(), val: args[1].value.clone() },
            ("write_u16_be", 2, true) => OopSeqMutKind::BytesWrite { helper: "__smt_bytes_write_u16_be", off: args[0].value.clone(), val: args[1].value.clone() },
            ("write_u32_le", 2, true) => OopSeqMutKind::BytesWrite { helper: "__smt_bytes_write_u32_le", off: args[0].value.clone(), val: args[1].value.clone() },
            ("write_u32_be", 2, true) => OopSeqMutKind::BytesWrite { helper: "__smt_bytes_write_u32_be", off: args[0].value.clone(), val: args[1].value.clone() },
            ("write_u64_le", 2, true) => OopSeqMutKind::BytesWrite { helper: "__smt_bytes_write_u64_le", off: args[0].value.clone(), val: args[1].value.clone() },
            ("write_u64_be", 2, true) => OopSeqMutKind::BytesWrite { helper: "__smt_bytes_write_u64_be", off: args[0].value.clone(), val: args[1].value.clone() },
            ("set", 2, true) => OopSeqMutKind::BytesWrite { helper: "__smt_bytes_set_guarded", off: args[0].value.clone(), val: args[1].value.clone() },
            _ => return None,
        };
        let flat = lpath.replace('.', "__");
        let lk = format!("__len__{}", flat);
        let ak = format!("__arr__{}", flat);
        let saved_premises: Vec<(Expr, BTreeMap<String, String>)> = smt_premises
            .iter()
            .filter(|(p, s)| {
                premise_mentions_target(p, s, &lk)
                    || premise_mentions_target(p, s, &ak)
                    || premise_mentions_target(p, s, &lpath)
                    || expr_mentions_ident(p, &ak)
            })
            .cloned()
            .collect();
        Some(OopSeqMutSnap {
            flat,
            old_len: env.get_int(&lk),
            kind,
            saved_premises,
        })
    }

    /// Apply exact SSA length & array update after an in-place OOP sequence/Bytes mutation,
    /// preserving all sibling SoA record fields and pre-mutation quantified invariants.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn apply_oop_seq_mut(
        &mut self,
        snap: OopSeqMutSnap,
        span: Span,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &BTreeMap<String, TypeExpr>,
    ) {
        let OopSeqMutSnap {
            flat,
            old_len,
            kind,
            mut saved_premises,
        } = snap;
        let lk = format!("__len__{}", flat);
        let ak = format!("__arr__{}", flat);
        let prev_ak = self.fresh_internal_name(&format!("__arr__ssa_{}", flat));

        match kind {
            OopSeqMutKind::ListPush(push_val) => {
                env.set_int(
                    lk.clone(),
                    AbsInt::top().refine_interval(old_len.interval.add(Interval::exact(1))),
                );
                let prev_l = self.fresh_internal_name(&format!("__ssa_{}", lk));
                smt_int_vars.insert(lk.clone());
                smt_int_vars.insert(prev_l.clone());
                rename_ident_in_premises(smt_premises, &ak, &prev_ak);
                rename_ident_in_premises(&mut saved_premises, &ak, &prev_ak);
                rename_ident_in_premises(smt_premises, &lk, &prev_l);
                rename_ident_in_premises(&mut saved_premises, &lk, &prev_l);
                smt_premises.extend(saved_premises);
                smt_premises.push((
                    Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Eq,
                            left: Box::new(Expr { kind: ExprKind::Ident(lk.clone()), span, id: Default::default() }),
                            right: Box::new(Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Add,
                                    left: Box::new(Expr { kind: ExprKind::Ident(prev_l.clone()), span, id: Default::default() }),
                                    right: Box::new(Expr { kind: ExprKind::Int(1), span, id: Default::default() }),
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
                let push_val_ty = self.infer_expr_type(&push_val, var_types);
                if self.is_int_ty(&push_val_ty) && self.expr_smt_encodable(&push_val) {
                    let mut val_ren = push_val;
                    rename_ident_in_expr(&mut val_ren, &ak, &prev_ak);
                    rename_ident_in_expr(&mut val_ren, &lk, &prev_l);
                    smt_premises.push((
                        Self::make_bind_eq(
                            ak,
                            Expr {
                                kind: ExprKind::Call {
                                    callee: Box::new(Expr { kind: ExprKind::Ident("__smt_store".into()), span, id: Default::default() }),
                                    args: vec![
                                        CallArg { name: None, value: Expr { kind: ExprKind::Ident(prev_ak), span, id: Default::default() } },
                                        CallArg { name: None, value: Expr { kind: ExprKind::Ident(prev_l), span, id: Default::default() } },
                                        CallArg { name: None, value: val_ren },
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
            OopSeqMutKind::BytesPush { width, helper, val } => {
                env.set_int(
                    lk.clone(),
                    AbsInt::top().refine_interval(old_len.interval.add(Interval::exact(width as i128))),
                );
                let prev_l = self.fresh_internal_name(&format!("__ssa_{}", lk));
                smt_int_vars.insert(lk.clone());
                smt_int_vars.insert(prev_l.clone());
                rename_ident_in_premises(smt_premises, &ak, &prev_ak);
                rename_ident_in_premises(&mut saved_premises, &ak, &prev_ak);
                rename_ident_in_premises(smt_premises, &lk, &prev_l);
                rename_ident_in_premises(&mut saved_premises, &lk, &prev_l);
                smt_premises.extend(saved_premises);
                smt_premises.push((
                    Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Eq,
                            left: Box::new(Expr { kind: ExprKind::Ident(lk.clone()), span, id: Default::default() }),
                            right: Box::new(Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Add,
                                    left: Box::new(Expr { kind: ExprKind::Ident(prev_l.clone()), span, id: Default::default() }),
                                    right: Box::new(Expr { kind: ExprKind::Int(width as i64), span, id: Default::default() }),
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
                if self.expr_smt_encodable(&val) {
                    let mut val_ren = val;
                    rename_ident_in_expr(&mut val_ren, &ak, &prev_ak);
                    rename_ident_in_expr(&mut val_ren, &lk, &prev_l);
                    smt_premises.push((
                        Self::make_bind_eq(
                            ak,
                            Expr {
                                kind: ExprKind::Call {
                                    callee: Box::new(Expr { kind: ExprKind::Ident(helper.into()), span, id: Default::default() }),
                                    args: vec![
                                        CallArg { name: None, value: Expr { kind: ExprKind::Ident(prev_ak), span, id: Default::default() } },
                                        CallArg { name: None, value: Expr { kind: ExprKind::Ident(prev_l), span, id: Default::default() } },
                                        CallArg { name: None, value: val_ren },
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
            OopSeqMutKind::BytesWrite { helper, off, val } => {
                // Length-preserving in-place Bytes write: restore exact L0 length & rename ONLY `__arr__`.
                env.set_int(lk.clone(), old_len);
                smt_int_vars.insert(lk.clone());
                rename_ident_in_premises(smt_premises, &ak, &prev_ak);
                rename_ident_in_premises(&mut saved_premises, &ak, &prev_ak);
                smt_premises.extend(saved_premises);
                if self.expr_smt_encodable(&off) && self.expr_smt_encodable(&val) {
                    let mut off_ren = off;
                    let mut val_ren = val;
                    rename_ident_in_expr(&mut off_ren, &ak, &prev_ak);
                    rename_ident_in_expr(&mut val_ren, &ak, &prev_ak);
                    smt_premises.push((
                        Self::make_bind_eq(
                            ak,
                            Expr {
                                kind: ExprKind::Call {
                                    callee: Box::new(Expr { kind: ExprKind::Ident(helper.into()), span, id: Default::default() }),
                                    args: vec![
                                        CallArg { name: None, value: Expr { kind: ExprKind::Ident(prev_ak), span, id: Default::default() } },
                                        CallArg { name: None, value: Expr { kind: ExprKind::Ident(lk), span, id: Default::default() } },
                                        CallArg { name: None, value: off_ren },
                                        CallArg { name: None, value: val_ren },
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
        }
    }
}

pub(super) enum OopSeqMutKind {
    ListPush(Expr),
    BytesPush { width: usize, helper: &'static str, val: Expr },
    BytesWrite { helper: &'static str, off: Expr, val: Expr },
}

pub(super) struct OopSeqMutSnap {
    flat: String,
    old_len: AbsInt,
    kind: OopSeqMutKind,
    saved_premises: Vec<(Expr, BTreeMap<String, String>)>,
}
