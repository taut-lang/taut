use super::*;

impl LowerCtx {
    pub(super) fn has_lowered_fn_sym(&self, sym: &str) -> bool {
        self.fn_sigs.contains_key(sym) || self.generic_templates.contains_key(sym)
    }

    /// Single-source-of-truth HIR lookup for direct / overloaded / generic function calls.
    /// Consumes `VerifiedHir.generic_calls[expr_id].resolved_sym` directly (O(1), zero overload
    /// scoring), falling back to `resolve_fn_overload` only for synthetic/unverified/generic ASTs.
    pub(super) fn resolve_hir_fn_target(
        &self,
        expr_id: NodeId,
        fname: &str,
        explicit_type_args: &[TypeExpr],
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
        callee_span: Span,
    ) -> Option<String> {
        if expr_id.is_valid()
            && let Some(gc) = self.hir.generic_calls.get(&expr_id)
            && let Some(ref sym) = gc.resolved_sym
            && self.has_lowered_fn_sym(sym)
        {
            return Some(sym.clone());
        }
        self.resolve_fn_overload(fname, explicit_type_args, args, var_types, callee_span)
    }

    /// Single-source-of-truth HIR lookup for inherent, trait-impl, associated, constructor, and
    /// callable-object method calls. Consumes `VerifiedHir.method_calls[expr_id].resolved_sym`
    /// directly in O(1) before falling back for generic template instantiations or synthetic ASTs.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn resolve_hir_method_target(
        &self,
        expr_id: NodeId,
        lookup_name: &str,
        method: &str,
        has_self: bool,
        explicit_type_args: &[TypeExpr],
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> Option<String> {
        if expr_id.is_valid()
            && let Some(mc) = self.hir.method_calls.get(&expr_id)
            && mc.method_name == method
            && mc.has_self == has_self
        {
            if let Some(ref sym) = mc.resolved_sym
                && self.has_lowered_fn_sym(sym)
            {
                return Some(sym.clone());
            }
            if !self.active_type_subst.is_empty() {
                let inst_recv = self.instantiate_hir_ty(&mc.receiver_ty);
                let inst_base = self.resolve_alias(&inst_recv);
                if let TypeExpr::Named { ref name, .. } = inst_base {
                    let h_owner = self.resolve_method_lookup_name(&inst_recv, name, method);
                    if let Some(m) = self.resolve_concrete_method(
                        &h_owner,
                        method,
                        has_self,
                        explicit_type_args,
                        args,
                        var_types,
                    ) {
                        return Some(m);
                    }
                }
            }
        }
        self.resolve_concrete_method(
            lookup_name,
            method,
            has_self,
            explicit_type_args,
            args,
            var_types,
        )
    }

    /// Single-source-of-truth HIR lookup for overloaded user operators (`+`/`-`/`*`/`/`/`%`/`@`/`neg`/`eq`).
    pub(super) fn resolve_hir_op_target(
        &self,
        expr_id: NodeId,
        op_method: &str,
    ) -> Option<(String, Vec<TypeExpr>, TypeExpr)> {
        if !expr_id.is_valid() {
            return None;
        }
        let oc = self.hir.op_calls.get(&expr_id)?;
        if oc.method_name != op_method {
            return None;
        }
        let inst_recv = self.instantiate_hir_ty(&oc.receiver_ty);
        let inst_base = self.resolve_alias(&inst_recv);
        let rargs = match &inst_base {
            TypeExpr::Named { args, .. } => args.clone(),
            _ => Vec::new(),
        };
        if let Some(ref sym) = oc.resolved_sym
            && self.has_lowered_fn_sym(sym)
        {
            return Some((sym.clone(), rargs, inst_base));
        }
        if !self.active_type_subst.is_empty()
            && let TypeExpr::Named { ref name, .. } = inst_base
        {
            let owner = self.resolve_method_lookup_name(&inst_recv, name, op_method);
            let empty_vars = BTreeMap::new();
            if let Some(sym) = self.resolve_concrete_method(&owner, op_method, true, &[], &[], &empty_vars) {
                return Some((sym, rargs, inst_base));
            }
        }
        None
    }

    /// Unified monomorphization + argument lowering for any resolved concrete or generic
    /// associated/constructor/instance method call (eliminates duplicated dispatch blocks in `exprs_call.rs`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_resolved_method_call(
        &mut self,
        expr_id: NodeId,
        mname: String,
        recv_ty_args: &[TypeExpr],
        recv_base: Option<&TypeExpr>,
        explicit_type_args: &[TypeExpr],
        recv: Option<(Expr, Expr)>,
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        expected_ty: Option<&TypeExpr>,
        callee_span: Span,
        sp: Span,
    ) -> Expr {
        let has_self = recv.is_some();
        let (final_fn, lowered_args, raw_explicit_args) =
            if let Some(tmpl) = self.generic_templates.get(&mname).cloned() {
                let mut subst = BTreeMap::new();
                for (tp, ra) in tmpl.type_params.iter().zip(recv_ty_args.iter()) {
                    if ra.display_name() != "Any" && !self.ty_is_incomplete(ra) {
                        subst.insert(tp.clone(), ra.clone());
                    }
                }
                if let (Some(rb), Some(self_p)) = (recv_base, tmpl.params.first()) {
                    self.unify_type_params(&self_p.ty, rb, &tmpl.type_params, &mut subst);
                }
                if !explicit_type_args.is_empty() {
                    let unbound_tps: Vec<String> = tmpl
                        .type_params
                        .iter()
                        .filter(|tp| !subst.contains_key(*tp))
                        .cloned()
                        .collect();
                    for (tp, ta) in unbound_tps.iter().zip(explicit_type_args.iter()) {
                        if ta.display_name() != "Any" {
                            subst.insert(tp.clone(), ta.clone());
                        }
                    }
                }
                if let (Some(rt), Some(exp)) = (&tmpl.ret_ty, expected_ty) {
                    self.unify_type_params(rt, exp, &tmpl.type_params, &mut subst);
                }
                let explicit_params: Vec<ParamDecl> = if has_self {
                    tmpl.params.iter().skip(1).cloned().collect()
                } else {
                    tmpl.params.clone()
                };
                let (largs, rargs) = self.lower_args_for_params_with_raw(
                    &explicit_params,
                    args,
                    &tmpl.type_params,
                    &mut subst,
                    var_types,
                    ret_ty,
                    sp,
                );
                if let (Some(rt), Some(exp)) = (&tmpl.ret_ty, expected_ty) {
                    self.unify_type_params(rt, exp, &tmpl.type_params, &mut subst);
                }
                // Authoritative `VerifiedHir` fallback for any still-unbound generic type parameters
                // (`AGENTS.md §2.2`): preserves refined `alias ... where` names by substituting only
                // `active_type_subst` (not stripping refinement predicates via `resolve_transparent_alias`).
                if expr_id.is_valid()
                    && tmpl.type_params.iter().any(|tp| !subst.contains_key(tp))
                {
                    let sub_active = |ty: &TypeExpr| -> TypeExpr {
                        if self.active_type_subst.is_empty() {
                            ty.clone()
                        } else {
                            subst_type(ty, &self.active_type_subst)
                        }
                    };
                    if let Some(mc) = self.hir.method_calls.get(&expr_id).cloned() {
                        if has_self
                            && let Some(self_p) = tmpl.params.first()
                        {
                            let inst_recv = sub_active(&mc.receiver_ty);
                            self.unify_type_params(&self_p.ty, &inst_recv, &tmpl.type_params, &mut subst);
                            let inst_recv_base = self.resolve_alias(&inst_recv);
                            self.unify_type_params(&self_p.ty, &inst_recv_base, &tmpl.type_params, &mut subst);
                        }
                        if !mc.type_args.is_empty() {
                            let unbound_tps: Vec<String> = tmpl
                                .type_params
                                .iter()
                                .filter(|tp| !subst.contains_key(*tp))
                                .cloned()
                                .collect();
                            for (tp, ta) in unbound_tps.iter().zip(mc.type_args.iter()) {
                                let inst_ta = sub_active(ta);
                                if self.ty_is_hir_usable(&inst_ta) && !self.ty_is_incomplete(&inst_ta) {
                                    subst.entry(tp.clone()).or_insert(inst_ta);
                                }
                            }
                        }
                        if let Some(rt) = &tmpl.ret_ty {
                            let inst_ret = sub_active(&mc.ret_ty);
                            if !Self::ty_contains_any(&inst_ret) {
                                self.unify_type_params(rt, &inst_ret, &tmpl.type_params, &mut subst);
                            }
                        }
                    } else if let Some(gc) = self.hir.generic_calls.get(&expr_id).cloned() {
                        if !gc.type_args.is_empty() {
                            for (tp, ta) in tmpl.type_params.iter().zip(gc.type_args.iter()) {
                                let inst_ta = sub_active(ta);
                                if self.ty_is_hir_usable(&inst_ta) && !self.ty_is_incomplete(&inst_ta) {
                                    subst.entry(tp.clone()).or_insert(inst_ta);
                                }
                            }
                        }
                        if let Some(rt) = &tmpl.ret_ty {
                            let inst_ret = sub_active(&gc.ret_ty);
                            if !Self::ty_contains_any(&inst_ret) {
                                self.unify_type_params(rt, &inst_ret, &tmpl.type_params, &mut subst);
                            }
                        }
                    }
                    if let Some(rt) = &tmpl.ret_ty
                        && let Some(hir_ty) = self.hir.expr_type(expr_id).map(sub_active)
                        && !Self::ty_contains_any(&hir_ty)
                    {
                        self.unify_type_params(rt, &hir_ty, &tmpl.type_params, &mut subst);
                    }
                }
                (
                    self.ensure_monomorphized(&mname, &subst).unwrap_or(mname),
                    largs,
                    rargs,
                )
            } else {
                let explicit_params: Vec<ParamDecl> = self
                    .fn_sigs
                    .get(&mname)
                    .map(|s| {
                        if has_self {
                            s.params.iter().skip(1).cloned().collect()
                        } else {
                            s.params.clone()
                        }
                    })
                    .unwrap_or_default();
                let mut es = BTreeMap::new();
                let (largs, rargs) = self.lower_args_for_params_with_raw(
                    &explicit_params,
                    args,
                    &[],
                    &mut es,
                    var_types,
                    ret_ty,
                    sp,
                );
                (mname, largs, rargs)
            };
        if let Some((raw_recv, lowered_recv)) = recv {
            let mut full_raw_args = Vec::with_capacity(raw_explicit_args.len() + 1);
            full_raw_args.push(raw_recv);
            full_raw_args.extend(raw_explicit_args);
            let mut full_args = Vec::with_capacity(lowered_args.len() + 1);
            full_args.push(CallArg {
                name: None,
                value: lowered_recv,
            });
            full_args.extend(lowered_args);
            self.finish_lowered_fn_call(
                final_fn,
                &full_raw_args,
                full_args,
                callee_span,
                sp,
                var_types,
                ret_ty,
            )
        } else {
            self.finish_lowered_fn_call(
                final_fn,
                &raw_explicit_args,
                lowered_args,
                callee_span,
                sp,
                var_types,
                ret_ty,
            )
        }
    }

    /// Unified return-type lookup for any resolved concrete or generic function/method symbol.
    pub(super) fn infer_resolved_fn_ret_ty(
        &self,
        mname: &str,
        explicit_targs: &[TypeExpr],
        recv_expr: Option<&Expr>,
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
        fallback_ret: Option<TypeExpr>,
    ) -> Option<TypeExpr> {
        if let Some(sig) = self.fn_sigs.get(mname) {
            return Some(
                sig.ret_ty
                    .clone()
                    .or(fallback_ret)
                    .unwrap_or_else(|| named_ty("Any")),
            );
        }
        if let Some(tmpl) = self.generic_templates.get(mname) {
            if let Some(rt) = &tmpl.ret_ty {
                let subst = if let Some(recv) = recv_expr {
                    let mut full_args = Vec::with_capacity(args.len() + 1);
                    full_args.push(CallArg {
                        name: None,
                        value: recv.clone(),
                    });
                    full_args.extend(args.iter().cloned());
                    self.infer_generic_subst(tmpl, explicit_targs, &full_args, var_types)
                } else {
                    self.infer_generic_subst(tmpl, explicit_targs, args, var_types)
                };
                return Some(subst_type(rt, &subst));
            }
        }
        None
    }

    pub(super) fn has_concrete_method(&self, ty_name: &str, method: &str) -> bool {
        self.inherent_methods
            .get(&(ty_name.to_string(), method.to_string()))
            .is_some_and(|v| !v.is_empty())
            || self.has_trait_impl_method(ty_name, method)
    }

    pub(super) fn has_trait_impl_method(&self, ty_name: &str, method: &str) -> bool {
        self.impl_methods
            .get(&(ty_name.to_string(), method.to_string()))
            .is_some_and(|v| !v.is_empty())
    }

    pub(super) fn type_contains_tparam(ty: &TypeExpr, tparams: &BTreeSet<&str>) -> bool {
        if tparams.is_empty() {
            return false;
        }
        match ty {
            TypeExpr::Named { name, args, .. } => {
                tparams.contains(name.as_str())
                    || args.iter().any(|a| Self::type_contains_tparam(a, tparams))
            }
            TypeExpr::Tuple(es, _) => es.iter().any(|e| Self::type_contains_tparam(e, tparams)),
            TypeExpr::Fn { params, ret, .. } => {
                params.iter().any(|p| Self::type_contains_tparam(p, tparams))
                    || ret
                        .as_deref()
                        .is_some_and(|r| Self::type_contains_tparam(r, tparams))
            }
            TypeExpr::Array { elem, .. } => Self::type_contains_tparam(elem, tparams),
            TypeExpr::Dyn { .. } => false,
        }
    }

    pub(super) fn erased_types_compatible(&self, pty: &TypeExpr, aty: &TypeExpr, arg_expr: &Expr) -> bool {
        let pb = self.resolve_alias(pty);
        let ab = self.resolve_alias(aty);
        match (&pb, &ab) {
            (TypeExpr::Named { name: pn, .. }, _) if pn == "Any" => true,
            (_, TypeExpr::Named { name: an, .. }) if an == "Any" => true,
            (TypeExpr::Dyn { interface: iname, .. }, TypeExpr::Named { name: an, .. }) => {
                self.vtable_syms.contains_key(&(iname.clone(), an.clone()))
            }
            (TypeExpr::Named { name: pn, args: pa, .. }, TypeExpr::Named { name: an, args: aa, .. }) => {
                if pn == an && pa.len() == aa.len() {
                    return pa
                        .iter()
                        .zip(aa.iter())
                        .all(|(p, a)| self.erased_types_compatible(p, a, arg_expr));
                }
                if let Some(pk) = ScalarKind::from_name(pn) {
                    if let Some(ak) = ScalarKind::from_name(an) {
                        if pk.is_int() && ak.is_int() {
                            return matches!(arg_expr.kind, ExprKind::Int(_))
                                || pk.canonical_name() == ak.canonical_name()
                                || (an == "Int" || pn == "Int");
                        }
                        if pk.is_float() && ak.is_float() {
                            return matches!(arg_expr.kind, ExprKind::Float(_))
                                || pk.canonical_name() == ak.canonical_name();
                        }
                    }
                }
                false
            }
            (TypeExpr::Tuple(ps, _), TypeExpr::Tuple(as_, _)) if ps.len() == as_.len() => ps
                .iter()
                .zip(as_.iter())
                .all(|(p, a)| self.erased_types_compatible(p, a, arg_expr)),
            (TypeExpr::Array { elem: pe, len: pl, .. }, TypeExpr::Array { elem: ae, len: al, .. }) => {
                pl == al && self.erased_types_compatible(pe, ae, arg_expr)
            }
            (TypeExpr::Fn { params: pp, .. }, TypeExpr::Fn { params: ap, .. }) => {
                pp.len() == ap.len()
            }
            _ => false,
        }
    }

    pub(super) fn score_overload_arg(
        &self,
        pty: &TypeExpr,
        aty: &TypeExpr,
        arg_expr: &Expr,
        tparam_set: &BTreeSet<&str>,
    ) -> Option<u8> {
        let a_key = erased_type_key(aty, &self.type_aliases);
        let p_key = erased_type_key(pty, &self.type_aliases);
        if a_key == "Any" || p_key == "Any" {
            return Some(1);
        }
        if !Self::type_contains_tparam(pty, tparam_set) {
            if p_key == a_key {
                return Some(2);
            }
            if self.erased_types_compatible(pty, aty, arg_expr) {
                return Some(1);
            }
            return None;
        }
        // Generic parameter type
        let pb = self.resolve_alias(pty);
        let ab = self.resolve_alias(aty);
        match (&pb, &ab) {
            (TypeExpr::Named { name, args, .. }, _)
                if args.is_empty() && tparam_set.contains(name.as_str()) =>
            {
                Some(0)
            }
            (
                TypeExpr::Named { name: pn, args: pa, .. },
                TypeExpr::Named { name: an, args: aa, .. },
            ) if pn == an && pa.len() == aa.len() => {
                for (p_sub, a_sub) in pa.iter().zip(aa.iter()) {
                    if !Self::type_contains_tparam(p_sub, tparam_set)
                        && erased_type_key(p_sub, &self.type_aliases)
                            != erased_type_key(a_sub, &self.type_aliases)
                        && !self.erased_types_compatible(p_sub, a_sub, arg_expr)
                    {
                        return None;
                    }
                }
                Some(1)
            }
            (TypeExpr::Tuple(ps, _), TypeExpr::Tuple(as_, _)) if ps.len() == as_.len() => Some(1),
            (TypeExpr::Fn { params: pp, .. }, TypeExpr::Fn { params: ap, .. })
                if pp.len() == ap.len() =>
            {
                Some(1)
            }
            _ => None,
        }
    }

    pub(super) fn candidate_overload_scores(
        &self,
        decl: &FnDecl,
        skip_first_self: bool,
        explicit_type_args: &[TypeExpr],
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> Option<Vec<u8>> {
        if skip_first_self && !decl.params.first().is_some_and(|p| p.name == "self") {
            return None;
        }
        if !explicit_type_args.is_empty() && explicit_type_args.len() > decl.type_params.len() {
            return None;
        }
        let params: &[ParamDecl] = if skip_first_self {
            &decl.params[1..]
        } else {
            &decl.params[..]
        };
        let resolved = taut_syntax::resolve_call_args(params, args, Span::default()).ok()?;
        let has_var = params.last().is_some_and(|p| p.is_variadic);
        let fixed_n = if has_var { params.len() - 1 } else { params.len() };
        let tparam_set: BTreeSet<&str> = decl.type_params.iter().map(|s| s.as_str()).collect();
        let mut scores = Vec::with_capacity(args.len() + 1);
        for (pi, ra) in resolved.iter().take(fixed_n).enumerate() {
            if !ra.is_default {
                let aty = self.infer_expr_ty(&ra.arg.value, var_types);
                scores.push(self.score_overload_arg(
                    &params[pi].ty,
                    &aty,
                    &ra.arg.value,
                    &tparam_set,
                )?);
            }
        }
        if has_var
            && let Some(ra) = resolved.get(fixed_n)
            && let ExprKind::List(items) = &ra.arg.value.kind
        {
            let var_elem_ty = &params[fixed_n].ty;
            for item in items {
                let aty = self.infer_expr_ty(item, var_types);
                scores.push(self.score_overload_arg(var_elem_ty, &aty, item, &tparam_set)?);
            }
        }
        // Non-variadic exact match strictly dominates variadic match!
        scores.push(if has_var { 0 } else { 1 });
        Some(scores)
    }

    pub(super) fn pick_best_overload(
        &self,
        candidates: &[String],
        skip_first_self: bool,
        explicit_type_args: &[TypeExpr],
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> Option<String> {
        if candidates.is_empty() {
            return None;
        }
        if candidates.len() == 1 {
            return Some(candidates[0].clone());
        }
        let mut matches: Vec<(&String, Vec<u8>)> = Vec::new();
        for cname in candidates {
            let Some(decl) = self
                .fn_sigs
                .get(cname)
                .or_else(|| self.generic_templates.get(cname))
            else {
                continue;
            };
            if let Some(sc) =
                self.candidate_overload_scores(decl, skip_first_self, explicit_type_args, args, var_types)
            {
                matches.push((cname, sc));
            }
        }
        if matches.is_empty() {
            return None;
        }
        if matches.len() == 1 {
            return Some(matches[0].0.clone());
        }
        // Rank dominance: find candidate whose score vector >= every other in all positions and > in at least one
        for (i, (cname, si)) in matches.iter().enumerate() {
            let dominates_all = matches.iter().enumerate().all(|(j, (_, sj))| {
                if i == j {
                    return true;
                }
                si.iter().zip(sj.iter()).all(|(a, b)| a >= b)
                    && si.iter().zip(sj.iter()).any(|(a, b)| a > b)
            });
            if dominates_all {
                return Some((*cname).clone());
            }
        }
        // Tie-break fallback by highest total score (checker has already rejected truly ambiguous calls)
        matches
            .into_iter()
            .max_by_key(|(_, sc)| sc.iter().map(|&v| v as usize).sum::<usize>())
            .map(|(c, _)| c.clone())
    }

    pub(super) fn resolve_fn_overload(
        &self,
        fname: &str,
        explicit_type_args: &[TypeExpr],
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
        callee_span: Span,
    ) -> Option<String> {
        let cands = self.fn_overloads.get(fname)?;
        let visible: Vec<String> = cands
            .iter()
            .filter(|cname| {
                let def_fid = self
                    .fn_sigs
                    .get(*cname)
                    .or_else(|| self.generic_templates.get(*cname))
                    .map(|d| d.span.file_id)
                    .unwrap_or(0);
                self.is_fn_visible(fname, def_fid, callee_span)
            })
            .cloned()
            .collect();
        if visible.is_empty() {
            return None;
        }
        self.pick_best_overload(&visible, false, explicit_type_args, args, var_types)
    }

    pub(super) fn resolve_trait_impl_method(
        &self,
        ty_name: &str,
        method: &str,
        has_self: bool,
        explicit_type_args: &[TypeExpr],
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> Option<String> {
        if let Some(list) = self.impl_methods.get(&(ty_name.to_string(), method.to_string())) {
            if list.len() > 1 {
                let mut seen_sigs: BTreeSet<Vec<String>> = BTreeSet::new();
                let mut cands: Vec<String> = Vec::new();
                for (_, m) in list {
                    let sig_opt = self
                        .fn_sigs
                        .get(m)
                        .or_else(|| self.generic_templates.get(m))
                        .map(|s| {
                            s.params
                                .iter()
                                .map(|p| self.resolve_alias(&p.ty).display_name())
                                .collect::<Vec<_>>()
                        });
                    if let Some(sig) = sig_opt {
                        if seen_sigs.insert(sig) {
                            cands.push(m.clone());
                        }
                    } else {
                        cands.push(m.clone());
                    }
                }
                if cands.len() == 1 {
                    return Some(cands.remove(0));
                }
                if let Some(best) =
                    self.pick_best_overload(&cands, has_self, explicit_type_args, args, var_types)
                {
                    return Some(best);
                }
            }
            if let Some((_, m)) = list.first() {
                return Some(m.clone());
            }
        }
        None
    }

    pub(super) fn resolve_concrete_method(
        &self,
        ty_name: &str,
        method: &str,
        has_self: bool,
        explicit_type_args: &[TypeExpr],
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> Option<String> {
        if let Some(cands) = self
            .inherent_methods
            .get(&(ty_name.to_string(), method.to_string()))
        {
            if let Some(best) =
                self.pick_best_overload(cands, has_self, explicit_type_args, args, var_types)
            {
                return Some(best);
            }
        }
        self.resolve_trait_impl_method(
            ty_name,
            method,
            has_self,
            explicit_type_args,
            args,
            var_types,
        )
    }

    pub(super) fn lookup_from_impl_fn(&self, dst: &TypeExpr, src: &TypeExpr) -> Option<String> {
        let bd = self.resolve_alias(dst);
        let bs = self.resolve_alias(src);
        self.from_impl_fns
            .get(&(dst.display_name(), src.display_name()))
            .or_else(|| self.from_impl_fns.get(&(bd.display_name(), bs.display_name())))
            .or_else(|| self.from_impl_fns.get(&(type_head_name(&bd), type_head_name(&bs))))
            .cloned()
    }

    pub(super) fn lookup_try_from_impl_fn(&self, dst: &TypeExpr, src: &TypeExpr) -> Option<String> {
        let bd = self.resolve_alias(dst);
        let bs = self.resolve_alias(src);
        self.try_from_impl_fns
            .get(&(dst.display_name(), src.display_name()))
            .or_else(|| self.try_from_impl_fns.get(&(bd.display_name(), bs.display_name())))
            .or_else(|| self.try_from_impl_fns.get(&(type_head_name(&bd), type_head_name(&bs))))
            .cloned()
    }

    pub(super) fn unique_from_impl_target(&self, src: &TypeExpr) -> Option<(TypeExpr, String)> {
        let bs = self.resolve_alias(src);
        let s1 = src.display_name();
        let s2 = bs.display_name();
        let s3 = type_head_name(&bs);
        let mut exact: Vec<(String, String)> = self
            .from_impl_fns
            .iter()
            .filter(|((_, s), _)| s == &s1 || s == &s2)
            .map(|((d, _), f)| (d.clone(), f.clone()))
            .collect();
        exact.sort();
        exact.dedup();
        if exact.len() == 1 {
            return Some((named_ty(&exact[0].0), exact[0].1.clone()));
        }
        let mut head: Vec<(String, String)> = self
            .from_impl_fns
            .iter()
            .filter(|((_, s), _)| s == &s3)
            .map(|((d, _), f)| (d.clone(), f.clone()))
            .collect();
        head.sort();
        head.dedup();
        if head.len() == 1 {
            return Some((named_ty(&head[0].0), head[0].1.clone()));
        }
        None
    }

    pub(super) fn resolve_assoc_for_type(
        &self,
        concrete_ty: &TypeExpr,
        assoc: &str,
        depth: usize,
    ) -> Option<TypeExpr> {
        if depth > 8 {
            return None;
        }
        let base = self.resolve_alias(concrete_ty);
        let TypeExpr::Named { name, args, .. } = &base else {
            return None;
        };
        let (impl_tps, raw_aty) = self.impl_assoc_types.get(&(name.clone(), assoc.to_string()))?;
        if impl_tps.is_empty() {
            return Some(raw_aty.clone());
        }
        let mut local_subst = BTreeMap::new();
        for (tp, ta) in impl_tps.iter().zip(args.iter()) {
            local_subst.insert(tp.clone(), ta.clone());
        }
        self.expand_assoc_projections_depth(&mut local_subst, depth + 1);
        Some(subst_type(raw_aty, &local_subst))
    }

    pub(super) fn expand_assoc_projections(&self, subst: &mut BTreeMap<String, TypeExpr>) {
        self.expand_assoc_projections_depth(subst, 0);
    }

    pub(super) fn expand_assoc_projections_depth(&self, subst: &mut BTreeMap<String, TypeExpr>, depth: usize) {
        if depth > 8 {
            return;
        }
        let base_bindings: Vec<(String, TypeExpr)> = subst
            .iter()
            .filter(|(k, _)| !k.contains('.'))
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        let assoc_names: Vec<String> = self
            .impl_assoc_types
            .keys()
            .map(|(_, a)| a.clone())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        for (tp, concrete_ty) in base_bindings {
            for assoc in &assoc_names {
                if let Some(resolved) = self.resolve_assoc_for_type(&concrete_ty, assoc, depth + 1)
                {
                    subst.insert(format!("{tp}.{assoc}"), resolved);
                }
            }
        }
    }

    pub(super) fn infer_callable_obj_ret_ty(
        &self,
        recv_ty: &TypeExpr,
        recv_expr: &Expr,
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> Option<TypeExpr> {
        let rbase = self.resolve_alias(recv_ty);
        match &rbase {
            TypeExpr::Dyn { interface, .. } => {
                let layout = self.dyn_interfaces.get(interface)?;
                let dm = layout.methods.iter().find(|m| m.name == "call")?;
                Some(dm.ret_ty.clone().unwrap_or_else(|| named_ty("Any")))
            }
            TypeExpr::Named { name, args: rargs, .. } => {
                let lookup_name = self.resolve_method_lookup_name(recv_ty, name, "call");
                let mname = self.resolve_concrete_method(
                    &lookup_name,
                    "call",
                    true,
                    &[],
                    args,
                    var_types,
                )?;
                self.infer_resolved_fn_ret_ty(&mname, rargs, Some(recv_expr), args, var_types, None)
            }
            _ => None,
        }
    }

    pub(super) fn infer_generic_subst(
        &self,
        tmpl: &FnDecl,
        explicit_type_args: &[TypeExpr],
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> BTreeMap<String, TypeExpr> {
        let mut subst = BTreeMap::new();
        for (tp, ta) in tmpl.type_params.iter().zip(explicit_type_args.iter()) {
            if ta.display_name() != "Any" {
                subst.insert(tp.clone(), ta.clone());
            }
        }
        let resolved_slots = resolve_call_args_best_effort(&tmpl.params, args);
        // Pass 1: non-lambda arguments
        for (p, opt_ra) in tmpl.params.iter().zip(resolved_slots.iter()) {
            let Some(ra) = opt_ra else { continue; };
            let a = &ra.arg;
            if !matches!(a.value.kind, ExprKind::Lambda { .. }) {
                let aty = self.infer_expr_ty(&a.value, var_types);
                self.unify_type_params(&p.ty, &aty, &tmpl.type_params, &mut subst);
            }
        }
        // Expand associated type projections BEFORE lambda unification so unannotated lambdas get concrete `I.Item`!
        self.expand_assoc_projections(&mut subst);
        // Pass 2: lambda arguments (using expected fn type with Pass-1 substitutions!)
        for (p, opt_ra) in tmpl.params.iter().zip(resolved_slots.iter()) {
            let Some(ra) = opt_ra else { continue; };
            let a = &ra.arg;
            if matches!(a.value.kind, ExprKind::Lambda { .. }) {
                let expected_pty = subst_type(&p.ty, &subst);
                let aty = self.infer_expr_ty_expected(&a.value, Some(&expected_pty), var_types);
                self.unify_type_params(&p.ty, &aty, &tmpl.type_params, &mut subst);
            }
        }
        self.expand_assoc_projections(&mut subst);
        subst
    }

    pub(super) fn unify_type_params(
        &self,
        pat: &TypeExpr,
        actual: &TypeExpr,
        type_params: &[String],
        subst: &mut BTreeMap<String, TypeExpr>,
    ) {
        let mut act = self.resolve_transparent_alias(actual);
        if let TypeExpr::Named { name, args, version, span } = &act {
            if let Some(rec) = self.generic_records.get(name) {
                if !rec.type_params.is_empty()
                    && (args.len() < rec.type_params.len()
                        || args.iter().any(|a| a.as_named_arg().is_some()))
                {
                    let (bindings, _) = resolve_type_args(
                        &rec.type_params,
                        &rec.type_param_defaults,
                        None,
                        args,
                    );
                    let filled: Vec<TypeExpr> = rec
                        .type_params
                        .iter()
                        .map(|tp| bindings.get(tp).cloned().unwrap_or_else(|| named_ty("Any")))
                        .collect();
                    act = TypeExpr::Named {
                        name: name.clone(),
                        version: version.clone(),
                        args: filled,
                        span: *span,
                    };
                }
            }
        }
        let pat_res = match pat {
            TypeExpr::Named { name, args, .. } if args.is_empty() && type_params.contains(name) => {
                pat.clone()
            }
            _ => self.resolve_transparent_alias(pat),
        };
        match (&pat_res, &act) {
            (TypeExpr::Named { name, args, .. }, _) if args.is_empty() && type_params.contains(name) => {
                let act_dn = act.display_name();
                if act_dn != "Any" && act_dn != *name {
                    subst.entry(name.clone()).or_insert_with(|| act.clone());
                }
            }
            (
                TypeExpr::Named { name: pn, args: pa, .. },
                TypeExpr::Named { name: an, args: aa, .. },
            ) if pn == an && pa.len() == aa.len() => {
                for (x, y) in pa.iter().zip(aa.iter()) {
                    self.unify_type_params(x, y, type_params, subst);
                }
            }
            (TypeExpr::Tuple(pe, _), TypeExpr::Tuple(ae, _)) if pe.len() == ae.len() => {
                for (x, y) in pe.iter().zip(ae.iter()) {
                    self.unify_type_params(x, y, type_params, subst);
                }
            }
            (
                TypeExpr::Fn { params: pp, ret: pr, .. },
                TypeExpr::Fn { params: ap, ret: ar, .. },
            ) if pp.len() == ap.len() => {
                for (x, y) in pp.iter().zip(ap.iter()) {
                    self.unify_type_params(x, y, type_params, subst);
                }
                if let (Some(pr_ty), Some(ar_ty)) = (pr, ar) {
                    self.unify_type_params(pr_ty, ar_ty, type_params, subst);
                }
            }
            _ => {}
        }
    }

    fn fn_decl_uses_type_param(tmpl: &FnDecl, tp: &str) -> bool {
        let mut tset = BTreeSet::new();
        tset.insert(tp);
        if tmpl
            .params
            .iter()
            .any(|p| Self::type_contains_tparam(&p.ty, &tset))
        {
            return true;
        }
        if tmpl
            .ret_ty
            .as_ref()
            .is_some_and(|rt| Self::type_contains_tparam(rt, &tset))
        {
            return true;
        }
        struct TpFinder<'a> {
            tp: &'a str,
            found: bool,
        }
        impl<'ast> AstVisitor<'ast> for TpFinder<'_> {
            fn visit_type_expr(&mut self, ty: &'ast TypeExpr) {
                if self.found {
                    return;
                }
                if let TypeExpr::Named { name, .. } = ty
                    && name == self.tp
                {
                    self.found = true;
                    return;
                }
                walk_type_expr(self, ty);
            }
            fn visit_expr(&mut self, expr: &'ast Expr) {
                if self.found {
                    return;
                }
                match &expr.kind {
                    ExprKind::RecordLit { name, .. } | ExprKind::RecordUpdate { name, .. }
                        if name == self.tp =>
                    {
                        self.found = true;
                        return;
                    }
                    ExprKind::Ident(s) if s == self.tp => {
                        self.found = true;
                        return;
                    }
                    _ => {}
                }
                walk_expr(self, expr);
            }
        }
        let mut finder = TpFinder { tp, found: false };
        finder.visit_block(&tmpl.body);
        finder.found
    }

    pub(super) fn ensure_monomorphized(
        &mut self,
        tmpl_name: &str,
        subst: &BTreeMap<String, TypeExpr>,
    ) -> Option<String> {
        let tmpl = self.generic_templates.get(tmpl_name)?.clone();
        let own_tps: BTreeSet<&str> = tmpl.type_params.iter().map(String::as_str).collect();
        for tp in &tmpl.type_params {
            let bound = subst.get(tp);
            let missing_or_unresolved = match bound {
                None => true,
                Some(ty) => Self::ty_contains_any(ty) || Self::type_contains_tparam(ty, &own_tps),
            };
            if missing_or_unresolved && Self::fn_decl_uses_type_param(&tmpl, tp) {
                // DEF-227 fail-closed guard: never silently default an active generic type
                // parameter to `Int` when monomorphizing (which leaves `T` unsubstituted in
                // signatures/bodies and causes RC/opt_unboxed UAF).
                // The only benign case is an unconstrained empty/nullary literal receiver
                // (`None.is_none()`, `[].is_empty()`) where `tp` appears ONLY inside `self`
                // and NEVER in `ret_ty`, non-`self` params, or body type positions.
                let tp_in_ret_or_other_params = tmpl
                    .ret_ty
                    .as_ref()
                    .is_some_and(|rt| Self::type_contains_tparam(rt, &BTreeSet::from([tp.as_str()])))
                    || tmpl
                        .params
                        .iter()
                        .filter(|p| p.name != "self")
                        .any(|p| Self::type_contains_tparam(&p.ty, &BTreeSet::from([tp.as_str()])));
                let is_benign_empty_self =
                    !tp_in_ret_or_other_params && tmpl.params.first().is_some_and(|p| p.name == "self");
                if !is_benign_empty_self {
                    self.lowering_errors.push(format!(
                        "internal compiler error (DEF-227 fail-closed): cannot monomorphize `{}` — generic type parameter `{}` is unresolved (refusing to silently default to `Int`)",
                        tmpl_name, tp
                    ));
                }
            }
        }
        let mono_name = taut_syntax::mangle_mono_fn_name(tmpl_name, &tmpl.type_params, subst);
        if self.mono_emitted.insert(mono_name.clone()) {
            let mut eff_subst = subst.clone();
            if let Some(base_subst) = self.mono_type_substs.get(tmpl_name) {
                for (k, v) in base_subst {
                    eff_subst
                        .entry(k.clone())
                        .or_insert_with(|| subst_type(v, subst));
                }
            }
            self.mono_type_substs.insert(mono_name.clone(), eff_subst);
            let mut spec = subst_fn_types(&tmpl, subst);
            spec.name = mono_name.clone();
            spec.type_params.clear();
            spec.type_param_bounds.clear();
            spec.type_param_where.clear();
            let _ = eval_comptime_in_fn(&self.comptime_ctx, &mut spec);
            self.fn_sigs.insert(mono_name.clone(), spec.clone());
            self.mono_queue.push_back(spec);
        }
        Some(mono_name)
    }

    pub(super) fn maybe_box_dyn(&self, expr: Expr, expected: &TypeExpr, actual: &TypeExpr) -> Expr {
        let TypeExpr::Dyn { interface, .. } = expected else {
            return expr;
        };
        if matches!(actual, TypeExpr::Dyn { .. }) {
            return expr;
        }
        let concrete_name = type_head_name(&self.resolve_alias(actual));
        let orig_name = type_head_name(actual);
        let vsym = self
            .vtable_syms
            .get(&(interface.clone(), orig_name.clone()))
            .or_else(|| self.vtable_syms.get(&(interface.clone(), concrete_name.clone())));
        let Some(vsym) = vsym else {
            return expr;
        };
        let is_rc = if self.type_is_rc(actual) { 1i64 } else { 0i64 };
        let sp = expr.span;
        Expr {
            kind: ExprKind::Call {
                callee: Box::new(Expr {
                    kind: ExprKind::Ident("__box_dyn".into()),
                    span: sp,
                 id: Default::default() }),
                args: vec![
                    CallArg { name: None, value: expr },
                    CallArg {
                        name: None,
                        value: Expr {
                            kind: ExprKind::Str(vsym.clone()),
                            span: sp,
                         id: Default::default() },
                    },
                    CallArg {
                        name: None,
                        value: Expr {
                            kind: ExprKind::Int(is_rc),
                            span: sp,
                         id: Default::default() },
                    },
                ],
            },
            span: sp,
         id: Default::default() }
    }

    pub(super) fn lower_fn(&mut self, f: &FnDecl) -> FnDecl {
        let prev_fid = self.cur_file_id;
        let prev_tmp_id = self.next_tmp_id;
        let prev_fn_name = self.cur_fn_name.replace(f.name.clone());
        let prev_in_async = self.in_async_fn;
        let prev_in_gpu = self.in_gpu_kernel;
        self.in_async_fn = f.is_async;
        self.in_gpu_kernel = f.attrs.iter().any(|a| a.name == "gpu.kernel");
        let prev_subst = std::mem::replace(
            &mut self.active_type_subst,
            self.mono_type_substs.get(&f.name).cloned().unwrap_or_default(),
        );
        self.next_tmp_id = 0;
        if f.span.file_id != 0 {
            self.cur_file_id = f.span.file_id;
        }
        let mut var_types = BTreeMap::new();
        for p in &f.params {
            var_types.insert(p.name.clone(), p.effective_type());
        }
        let mut out = f.clone();
        out.body = self.lower_block(&f.body, &mut var_types, f.ret_ty.as_ref());
        self.cur_file_id = prev_fid;
        self.next_tmp_id = prev_tmp_id;
        self.cur_fn_name = prev_fn_name;
        self.in_async_fn = prev_in_async;
        self.in_gpu_kernel = prev_in_gpu;
        self.active_type_subst = prev_subst;
        out
    }

    /// Returns true if `ty` is `Any` or contains a nested `Any` placeholder.
    pub(super) fn ty_contains_any(ty: &TypeExpr) -> bool {
        match ty {
            TypeExpr::Named { name, args, .. } => {
                name == "Any" || args.iter().any(Self::ty_contains_any)
            }
            TypeExpr::Dyn { args, .. } => args.iter().any(Self::ty_contains_any),
            TypeExpr::Tuple(es, _) => es.iter().any(Self::ty_contains_any),
            TypeExpr::Fn { params, ret, .. } => {
                params.iter().any(Self::ty_contains_any)
                    || ret.as_ref().is_some_and(|r| Self::ty_contains_any(r))
            }
            TypeExpr::Array { elem, .. } => Self::ty_contains_any(elem),
        }
    }

    /// Instantiates a `VerifiedHir` type through the active monomorphization substitution and
    /// resolves any associated type projections (e.g. `C.Output` -> `Grid.Output` -> `Int`).
    pub(super) fn instantiate_hir_ty(&self, ty: &TypeExpr) -> TypeExpr {
        let substituted = if self.active_type_subst.is_empty() {
            ty.clone()
        } else {
            subst_type(ty, &self.active_type_subst)
        };
        if let TypeExpr::Named { name, args, .. } = &substituted {
            if args.is_empty() {
                if let Some((head, assoc)) = name.split_once('.') {
                    if let Some(TypeExpr::Named { name: hname, args: hargs, .. }) =
                        self.active_type_subst.get(head)
                    {
                        if let Some((impl_tps, raw_aty)) =
                            self.impl_assoc_types.get(&(hname.clone(), assoc.to_string()))
                        {
                            let mut sub = BTreeMap::new();
                            for (tp, ta) in impl_tps.iter().zip(hargs.iter()) {
                                sub.insert(tp.clone(), ta.clone());
                            }
                            return self.resolve_transparent_alias(&subst_type(raw_aty, &sub));
                        }
                    }
                }
            }
        }
        self.resolve_transparent_alias(&substituted)
    }

    /// Direct HIR-driven dispatch for a resolved `Index` / `IndexMut` user method (`index` / `index_set`)
    /// without re-inferring the receiver type or hunting through unrelated operator tables.
    pub(super) fn lower_hir_user_index_call(
        &mut self,
        receiver_ty: &TypeExpr,
        impl_owner: Option<&str>,
        method_name: &str,
        hir_type_args: &[TypeExpr],
        recv: Expr,
        extra_args: Vec<Expr>,
        var_types: &BTreeMap<String, TypeExpr>,
        sp: Span,
    ) -> Option<Expr> {
        let concrete_raw = if self.active_type_subst.is_empty() {
            receiver_ty.clone()
        } else {
            subst_type(receiver_ty, &self.active_type_subst)
        };
        let concrete_base = self.resolve_alias(&concrete_raw);
        let (lookup_name, concrete_args): (String, Vec<TypeExpr>) = match (&concrete_raw, &concrete_base) {
            (TypeExpr::Named { name: orig, args: oargs, .. }, _) if self.has_concrete_method(orig, method_name) => {
                let ta = if !oargs.is_empty() {
                    oargs.clone()
                } else {
                    hir_type_args.iter().map(|t| self.instantiate_hir_ty(t)).collect()
                };
                (orig.clone(), ta)
            }
            (_, TypeExpr::Named { name: bname, args: bargs, .. }) if self.has_concrete_method(bname, method_name) => {
                let ta = if !bargs.is_empty() {
                    bargs.clone()
                } else {
                    hir_type_args.iter().map(|t| self.instantiate_hir_ty(t)).collect()
                };
                (bname.clone(), ta)
            }
            _ => {
                let owner = impl_owner.map(str::to_string)?;
                let ta = hir_type_args.iter().map(|t| self.instantiate_hir_ty(t)).collect();
                (owner, ta)
            }
        };
        let rhs_call_args: Vec<CallArg> = extra_args
            .iter()
            .map(|e| CallArg { name: None, value: e.clone() })
            .collect();
        let mname = self.resolve_concrete_method(
            &lookup_name,
            method_name,
            true,
            &[],
            &rhs_call_args,
            var_types,
        )?;
        let mut full_args = vec![CallArg { name: None, value: recv }];
        full_args.extend(rhs_call_args);
        let final_fn = if let Some(tmpl) = self.generic_templates.get(&mname).cloned() {
            let mut subst = BTreeMap::new();
            for (tp, ra) in tmpl.type_params.iter().zip(concrete_args.iter()) {
                if ra.display_name() != "Any" {
                    subst.insert(tp.clone(), ra.clone());
                }
            }
            if let Some(self_p) = tmpl.params.first() {
                self.unify_type_params(&self_p.ty, &concrete_base, &tmpl.type_params, &mut subst);
            }
            let inferred = self.infer_generic_subst(&tmpl, &[], &full_args, var_types);
            for (k, v) in inferred {
                subst.entry(k).or_insert(v);
            }
            self.ensure_monomorphized(&mname, &subst).unwrap_or(mname)
        } else {
            mname
        };
        self.box_call_args(&final_fn, &mut full_args, var_types);
        Some(Expr {
            kind: ExprKind::Call {
                callee: Box::new(Expr {
                    kind: ExprKind::Ident(final_fn),
                    span: sp,
                    id: NodeId::DUMMY,
                }),
                args: full_args,
            },
            span: sp,
            id: NodeId::DUMMY,
        })
    }

    pub(super) fn infer_user_op_ret_ty(
        &self,
        recv_ty: &TypeExpr,
        method: &str,
        rhs_expr: Option<&Expr>,
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> Option<TypeExpr> {
        let base = self.resolve_alias(recv_ty);
        let TypeExpr::Named { name, args: rargs, .. } = &base else {
            return None;
        };
        let is_prim = ScalarKind::from_name(name).is_some()
            || self.bitfields.contains_key(name)
            || matches!(
                name.as_str(),
                "Bool" | "Text" | "Bytes" | "List" | "Any" | "Ptr" | "MutPtr" | "CStr"
            );
        if is_prim {
            return None;
        }
        let lookup_name = self.resolve_method_lookup_name(recv_ty, name, method);
        let rhs_args: Vec<CallArg> = rhs_expr
            .map(|r| vec![CallArg { name: None, value: r.clone() }])
            .unwrap_or_default();
        let mname =
            self.resolve_concrete_method(&lookup_name, method, true, &[], &rhs_args, var_types)?;
        let sig = self
            .fn_sigs
            .get(&mname)
            .or_else(|| self.generic_templates.get(&mname))?;
        let raw_ret = sig.ret_ty.clone().unwrap_or_else(|| recv_ty.clone());
        let mut subst = BTreeMap::new();
        for (tp, ra) in sig.type_params.iter().zip(rargs.iter()) {
            subst.insert(tp.clone(), ra.clone());
        }
        for assoc in ["Key", "Output", "Item"] {
            if let Some((itps, aty)) = self.impl_assoc_types.get(&(lookup_name.clone(), assoc.into())) {
                let mut asub = BTreeMap::new();
                for (tp, ra) in itps.iter().zip(rargs.iter()) {
                    asub.insert(tp.clone(), ra.clone());
                }
                subst.insert(format!("Self.{assoc}"), subst_type(aty, &asub));
            }
        }
        if subst.is_empty() {
            Some(raw_ret)
        } else {
            Some(subst_type(&raw_ret, &subst))
        }
    }

    pub(super) fn finish_lower_op_method_call(
        &mut self,
        mname: String,
        rargs: &[TypeExpr],
        lbase: &TypeExpr,
        recv: Expr,
        rhs: Option<Expr>,
        var_types: &BTreeMap<String, TypeExpr>,
        sp: Span,
    ) -> Expr {
        let mut full_args = vec![CallArg { name: None, value: recv }];
        if let Some(r) = rhs {
            full_args.push(CallArg { name: None, value: r });
        }
        let final_fn = if let Some(tmpl) = self.generic_templates.get(&mname).cloned() {
            let mut subst = BTreeMap::new();
            for (tp, ra) in tmpl.type_params.iter().zip(rargs.iter()) {
                if ra.display_name() != "Any" {
                    subst.insert(tp.clone(), ra.clone());
                }
            }
            if let Some(self_p) = tmpl.params.first() {
                self.unify_type_params(&self_p.ty, lbase, &tmpl.type_params, &mut subst);
            }
            let inferred = self.infer_generic_subst(&tmpl, &[], &full_args, var_types);
            for (k, v) in inferred {
                subst.entry(k).or_insert(v);
            }
            self.ensure_monomorphized(&mname, &subst).unwrap_or(mname)
        } else {
            mname
        };
        self.box_call_args(&final_fn, &mut full_args, var_types);
        Expr {
            kind: ExprKind::Call {
                callee: Box::new(Expr {
                    kind: ExprKind::Ident(final_fn),
                    span: sp,
                    id: Default::default(),
                }),
                args: full_args,
            },
            span: sp,
            id: Default::default(),
        }
    }

    pub(super) fn lower_user_op(
        &mut self,
        op_method: &str,
        recv: Expr,
        rhs: Option<Expr>,
        var_types: &BTreeMap<String, TypeExpr>,
        sp: Span,
    ) -> Option<Expr> {
        self.lower_user_op_with_hint(NodeId::DUMMY, op_method, recv, rhs, None, var_types, sp)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_user_op_with_hint(
        &mut self,
        expr_id: NodeId,
        op_method: &str,
        recv: Expr,
        rhs: Option<Expr>,
        pre_lty: Option<&TypeExpr>,
        var_types: &BTreeMap<String, TypeExpr>,
        sp: Span,
    ) -> Option<Expr> {
        // Single-source-of-truth HIR dispatch for verified user operator methods.
        if let Some((mname, rargs, lbase)) = self.resolve_hir_op_target(expr_id, op_method) {
            return Some(self.finish_lower_op_method_call(
                mname, &rargs, &lbase, recv, rhs, var_types, sp,
            ));
        }
        // Fallback for unverified / synthetic lowered ASTs (`a[i] += v`, unit tests without HIR).
        let post_lty = self.infer_expr_ty(&recv, var_types);
        let lty = match pre_lty {
            Some(pt)
                if self.distinct_type_name(pt).is_some()
                    || (pt.display_name() != "Any"
                        && (post_lty.display_name() == "Any"
                            || self.distinct_type_name(&post_lty).is_some())) =>
            {
                pt.clone()
            }
            _ => post_lty,
        };
        let lbase = self.resolve_alias(&lty);
        let TypeExpr::Named { name, args: rargs, .. } = &lbase else {
            return None;
        };
        let is_prim = ScalarKind::from_name(name).is_some()
            || self.bitfields.contains_key(name)
            || matches!(
                name.as_str(),
                "Bool" | "Text" | "Bytes" | "List" | "Any" | "Ptr" | "MutPtr" | "CStr"
            );
        // DEF-96: For primitive-backed `@distinct` types, operator overloading may ONLY dispatch
        // to explicit trait impls (`impl Add for A`), NEVER arbitrary inherent methods (`impl A { fn add }`).
        let distinct_trait_owner = self
            .distinct_type_name(&lty)
            .filter(|orig| self.has_trait_impl_method(orig, op_method));
        if is_prim && distinct_trait_owner.is_none() {
            return None;
        }
        let rhs_args: Vec<CallArg> = rhs
            .as_ref()
            .map(|r| vec![CallArg { name: None, value: r.clone() }])
            .unwrap_or_default();
        let mname = if let Some(orig) = distinct_trait_owner {
            self.resolve_trait_impl_method(&orig, op_method, true, &[], &rhs_args, var_types)?
        } else {
            let lookup_name = self.resolve_method_lookup_name(&lty, name, op_method);
            self.resolve_concrete_method(&lookup_name, op_method, true, &[], &rhs_args, var_types)?
        };
        Some(self.finish_lower_op_method_call(mname, rargs, &lbase, recv, rhs, var_types, sp))
    }

    pub(super) fn resolve_for_iterator_elem_ty(&self, iter_ty: &TypeExpr) -> Option<TypeExpr> {
        let base = self.resolve_alias(iter_ty);
        match &base {
            TypeExpr::Dyn { interface, .. } => {
                let layout = self.dyn_interfaces.get(interface)?;
                let m = layout.methods.iter().find(|m| m.name == "next")?;
                let ret = m.ret_ty.as_ref()?;
                match self.resolve_alias(ret) {
                    TypeExpr::Named { name, args, .. } if name == "Option" && args.len() == 1 => {
                        Some(args[0].clone())
                    }
                    _ => None,
                }
            }
            TypeExpr::Named { name, .. }
                if !matches!(name.as_str(), "Range" | "Map" | "List" | "Any") =>
            {
                let empty_vars = BTreeMap::new();
                let opt_ty = self.infer_user_op_ret_ty(iter_ty, "next", None, &empty_vars)?;
                match self.resolve_alias(&opt_ty) {
                    TypeExpr::Named { name: on, args: oa, .. } if on == "Option" && oa.len() == 1 => {
                        Some(oa[0].clone())
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

}
