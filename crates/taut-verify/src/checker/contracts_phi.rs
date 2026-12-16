use super::*;

impl CheckerCtx {
    pub(super) fn resolve_target_type(&self, target: &str, var_types: &BTreeMap<String, TypeExpr>) -> Option<TypeExpr> {
        if let Some(ty) = var_types.get(target) {
            return Some(ty.clone());
        }
        if let Some((base, field)) = target.split_once('.') {
            if let Some(bty) = var_types.get(base) {
                if let TypeExpr::Named { name: rname, .. } = self.resolve_base_type(bty) {
                    if let Some(rec) = self.defs.records.get(&rname) {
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
            env.widen_var_and_fields(mv);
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
                Stmt::Let { name, value, .. } => {
                    if expr_always_diverges(value) || (name != "_" && paths_overlap(name, target_path)) {
                        return None;
                    }
                    let mut vmuts = BTreeSet::new();
                    self.collect_mutated_targets_in_expr(value, var_types, &mut vmuts);
                    if vmuts.iter().any(|m| paths_overlap(m, target_path)) {
                        return None;
                    }
                    written_so_far.extend(vmuts);
                    if name != "_" {
                        written_so_far.insert(name.clone());
                    }
                }
                Stmt::LetTuple { names, value, .. } => {
                    if expr_always_diverges(value)
                        || names.iter().any(|n| n != "_" && paths_overlap(n, target_path))
                    {
                        return None;
                    }
                    let mut vmuts = BTreeSet::new();
                    self.collect_mutated_targets_in_expr(value, var_types, &mut vmuts);
                    if vmuts.iter().any(|m| paths_overlap(m, target_path)) {
                        return None;
                    }
                    written_so_far.extend(vmuts);
                    for n in names {
                        if n != "_" {
                            written_so_far.insert(n.clone());
                        }
                    }
                }
                Stmt::LetRecord { fields, value, .. } => {
                    if expr_always_diverges(value)
                        || fields
                            .iter()
                            .any(|(_, b, _)| b != "_" && paths_overlap(b, target_path))
                    {
                        return None;
                    }
                    let mut vmuts = BTreeSet::new();
                    self.collect_mutated_targets_in_expr(value, var_types, &mut vmuts);
                    if vmuts.iter().any(|m| paths_overlap(m, target_path)) {
                        return None;
                    }
                    written_so_far.extend(vmuts);
                    for (_, b, _) in fields {
                        if b != "_" {
                            written_so_far.insert(b.clone());
                        }
                    }
                }
                Stmt::Assign {
                    target,
                    op,
                    value,
                    span,
                 .. } => {
                    if expr_always_diverges(value) {
                        return None;
                    }
                    if let Some(tpath) = expr_simple_path(target) {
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
                            let mut vmuts = BTreeSet::new();
                            self.collect_mutated_targets_in_expr(value, var_types, &mut vmuts);
                            if vmuts.iter().any(|m| paths_overlap(m, target_path)) {
                                return None;
                            }
                            written_so_far.extend(vmuts);
                            written_so_far.insert(tpath);
                        }
                    } else if let ExprKind::Index {
                        target: list_expr,
                        index,
                    } = &target.kind
                    {
                        if expr_always_diverges(index) {
                            return None;
                        }
                        let mut amuts = BTreeSet::new();
                        self.collect_mutated_targets_in_expr(value, var_types, &mut amuts);
                        self.collect_mutated_targets_in_expr(index, var_types, &mut amuts);
                        if let Some(lp) = expr_simple_path(list_expr) {
                            amuts.insert(format!("__arr__{}", lp.replace('.', "__")));
                            amuts.insert(lp);
                        } else if let Some(root) =
                            extract_access_path(list_expr).and_then(|p| p.into_iter().next())
                        {
                            amuts.insert(root);
                        } else {
                            return None;
                        }
                        if amuts.iter().any(|m| paths_overlap(m, target_path)) {
                            return None;
                        }
                        written_so_far.extend(amuts);
                    } else {
                        return None;
                    }
                }
                Stmt::Expr { expr, .. } => {
                    if expr_always_diverges(expr) {
                        return None;
                    }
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
        // Compute exact affine linear equalities, relational differences, EUF equalities,
        // product lower bounds, and linear inequalities that hold across ALL control-flow branches!
        let joined_linear_eqs: Vec<BTreeMap<String, i128>> = first
            .linear_eqs
            .iter()
            .filter(|(_, row)| rest.iter().all(|b| b.linear_implies_zero(row)))
            .map(|(_, row)| row.clone())
            .collect();
        let joined_diffs: Vec<((String, String), i128)> = first
            .diffs
            .iter()
            .filter(|((a, b), _)| {
                mutated
                    .iter()
                    .any(|mv| crate::l0::key_matches_var(a, mv) || crate::l0::key_matches_var(b, mv))
            })
            .filter_map(|((a, b), &d0)| {
                let mut worst = d0;
                for b_env in rest {
                    let (db, _) = b_env.diff_path_upper_bound(a, b, 3)?;
                    if db > worst {
                        worst = db;
                    }
                }
                Some(((a.clone(), b.clone()), worst))
            })
            .collect();
        let joined_euf_eqs: Vec<(String, String)> = first
            .euf_eqs
            .iter()
            .filter(|pair| rest.iter().all(|b| b.euf_eqs.contains(pair)))
            .cloned()
            .collect();
        let joined_product_lbs: Vec<(String, String, String)> = first
            .product_lbs
            .iter()
            .flat_map(|(k, pairs)| {
                pairs.iter().filter_map(move |(a, b)| {
                    if rest.iter().all(|br| {
                        br.product_lbs.get(k).is_some_and(|ps| {
                            ps.iter()
                                .any(|(x, y)| (x == a && y == b) || (x == b && y == a))
                        })
                    }) {
                        Some((k.clone(), a.clone(), b.clone()))
                    } else {
                        None
                    }
                })
            })
            .collect();
        let joined_linear_ineqs: Vec<BTreeMap<String, i128>> = first
            .linear_ineqs
            .iter()
            .filter_map(|row0| {
                let vc = row0.keys().filter(|k| !k.is_empty()).count();
                if vc == 0 {
                    return None;
                }
                let mut min_c0 = row0.get("").copied().unwrap_or(0);
                for br in rest {
                    let matched = br.linear_ineqs.iter().find(|r| {
                        r.keys().filter(|k| !k.is_empty()).count() == vc
                            && row0
                                .iter()
                                .filter(|(k, _)| !k.is_empty())
                                .all(|(k, v)| r.get(k) == Some(v))
                    })?;
                    let c = matched.get("").copied().unwrap_or(0);
                    if c < min_c0 {
                        min_c0 = c;
                    }
                }
                let mut out = row0.clone();
                if min_c0 == 0 {
                    out.remove("");
                } else {
                    out.insert(String::new(), min_c0);
                }
                Some(out)
            })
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
                    self.fn_state.cur_float_sorts.insert(prev.clone(), fsort);
                } else if target_ty.as_ref().is_some_and(|t| self.is_bool_ty(t)) {
                    self.fn_state.cur_bool_vars.insert(prev.clone());
                } else {
                    smt_int_vars.insert(prev.clone());
                    self.propagate_int_var_kind(&prev, mv, target_ty.as_ref());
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
                .chain(first.int_kinds.keys())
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
            let mut joined_int_kinds: Vec<(String, ScalarKind)> = Vec::new();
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
                if let Some(&ik0) = first.int_kinds.get(k) {
                    if rest.iter().all(|b| b.int_kinds.get(k) == Some(&ik0)) {
                        joined_int_kinds.push((k.clone(), ik0));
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
            env.widen_var_and_fields(mv);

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
            for (k, ik) in joined_int_kinds {
                env.int_kinds.insert(k, ik);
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
                let combined = existing.meet_preserving_wide(abs);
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
        for ((a, b), d) in joined_diffs {
            env.record_diff(a, b, d);
        }
        for (l, r) in joined_euf_eqs {
            env.record_euf_eq(l, r);
        }
        for (k, a, b) in joined_product_lbs {
            env.record_product_lb(k, a, b);
        }
        for row in joined_linear_ineqs {
            env.record_linear_ineq(row);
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
                Stmt::LetRecord { fields, value, .. } => {
                    self.collect_mutated_targets_in_expr_opt(value, local_vt.as_ref(), out);
                    if let Some(vt) = local_vt.as_mut() {
                        for (_, b, _) in fields {
                            if b != "_" {
                                vt.remove(b);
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
                Stmt::Phase { target, body, .. } => {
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
                        if let Some(cands) = self.defs.fn_overloads.get(fname) {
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
                            if let Some(cands) = self.defs.fn_overloads.get(fname) {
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
                                let is_len_preserving_bytes_write = matches!(
                                    field.as_str(),
                                    "set"
                                        | "write_u16_le"
                                        | "write_u16_be"
                                        | "write_u32_le"
                                        | "write_u32_be"
                                        | "write_u64_le"
                                        | "write_u64_be"
                                ) && var_types.is_some_and(|vt| {
                                    matches!(
                                        self.resolve_base_type(&self.infer_expr_type(target, vt)),
                                        TypeExpr::Named { name, .. } if name == "Bytes"
                                    )
                                });
                                if is_len_preserving_bytes_write
                                    && let Some(lp) = expr_simple_path(target)
                                {
                                    out.insert(format!("__arr__{}", lp.replace('.', "__")));
                                } else {
                                    record_target(target, out);
                                }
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
                            for ((_, mn), fds) in self.defs.inherent_methods.iter() {
                                if mn == field {
                                    for fd in fds {
                                        candidates.push(&fd.params);
                                    }
                                }
                            }
                            for ((_, mn), fds) in self.defs.impl_methods.iter() {
                                if mn == field {
                                    for (_, fd) in fds {
                                        candidates.push(&fd.params);
                                    }
                                }
                            }
                            for iface in self.defs.interfaces.values() {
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
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
                self.collect_mutated_targets_in_block_opt(b, var_types, out);
            }
            ExprKind::ComptimeFor { iter, body, .. } => {
                self.collect_mutated_targets_in_expr_opt(iter, var_types, out);
                self.collect_mutated_targets_in_block_opt(body, var_types, out);
            }
            _ => {}
        }
    }

    /// Collects sound SMT path-survival guards `path_cond => !early_exit_cond` from
    /// unmutated prefixes of `then`/`else` branches (e.g. `else if t == -1 { if depth == 0 { return false }; depth -= 1 }`).
    /// Stops immediately at the first mutation or local shadow so every collected guard
    /// strictly references pre-branch variable states.
    #[inline(never)]
    pub(super) fn collect_surviving_early_exit_guards_block(
        &self,
        blk: &Block,
        path_cond: &Expr,
        var_types: &BTreeMap<String, TypeExpr>,
        out: &mut Vec<Expr>,
    ) {
        let mut prefix_mut = BTreeSet::new();
        let mut shadowed = BTreeSet::new();
        for stmt in &blk.stmts {
            match stmt {
                Stmt::Expr { expr, .. } => {
                    if let ExprKind::If {
                        cond: gcond,
                        then_block: gthen,
                        else_branch: gelse,
                    } = &expr.kind
                    {
                        let mut gcond_mut = BTreeSet::new();
                        self.collect_mutated_targets_in_expr(gcond, var_types, &mut gcond_mut);
                        let mut gcond_refs = BTreeSet::new();
                        collect_expr_var_refs(gcond, &BTreeMap::new(), &mut gcond_refs);
                        let clean_guard = gcond_mut.is_empty()
                            && self.expr_smt_encodable(gcond)
                            && gcond_refs
                                .iter()
                                .all(|v| !prefix_mut.contains(v) && !shadowed.contains(v));
                        let gt_div = block_always_diverges(gthen);
                        let ge_div = gelse.as_deref().is_some_and(expr_always_diverges);
                        if clean_guard && gt_div && !ge_div {
                            out.push(Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Implies,
                                    left: Box::new(path_cond.clone()),
                                    right: Box::new(Expr {
                                        kind: ExprKind::Unary {
                                            op: UnOp::Not,
                                            expr: Box::new((**gcond).clone()),
                                        },
                                        span: gcond.span,
                                        id: Default::default(),
                                    }),
                                },
                                span: gcond.span,
                                id: Default::default(),
                            });
                        } else if clean_guard && !gt_div && ge_div {
                            out.push(Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Implies,
                                    left: Box::new(path_cond.clone()),
                                    right: Box::new((**gcond).clone()),
                                },
                                span: gcond.span,
                                id: Default::default(),
                            });
                        }
                    }
                    self.collect_mutated_targets_in_expr(expr, var_types, &mut prefix_mut);
                }
                Stmt::Let { name, value, .. } => {
                    self.collect_mutated_targets_in_expr(value, var_types, &mut prefix_mut);
                    shadowed.insert(name.clone());
                }
                Stmt::LetTuple { names, value, .. } => {
                    self.collect_mutated_targets_in_expr(value, var_types, &mut prefix_mut);
                    for n in names {
                        shadowed.insert(n.clone());
                    }
                }
                Stmt::LetRecord { fields, value, .. } => {
                    self.collect_mutated_targets_in_expr(value, var_types, &mut prefix_mut);
                    for (_, b, _) in fields {
                        shadowed.insert(b.clone());
                    }
                }
                Stmt::Assign { target, value, .. } => {
                    self.collect_mutated_targets_in_expr(target, var_types, &mut prefix_mut);
                    self.collect_mutated_targets_in_expr(value, var_types, &mut prefix_mut);
                    if let Some(root) = expr_simple_path(target) {
                        prefix_mut.insert(root.split('.').next().unwrap_or(&root).to_string());
                        prefix_mut.insert(root);
                    }
                }
                _ => break,
            }
        }
    }

    #[inline(never)]
    pub(super) fn collect_surviving_early_exit_guards_expr(
        &self,
        expr: &Expr,
        path_cond: &Expr,
        var_types: &BTreeMap<String, TypeExpr>,
        out: &mut Vec<Expr>,
    ) {
        match &expr.kind {
            ExprKind::Block(blk) => {
                self.collect_surviving_early_exit_guards_block(blk, path_cond, var_types, out);
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                let mut cm = BTreeSet::new();
                self.collect_mutated_targets_in_expr(cond, var_types, &mut cm);
                if cm.is_empty() && self.expr_smt_encodable(cond) {
                    let then_path = Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::And,
                            left: Box::new(path_cond.clone()),
                            right: Box::new((**cond).clone()),
                        },
                        span: cond.span,
                        id: Default::default(),
                    };
                    self.collect_surviving_early_exit_guards_block(
                        then_block,
                        &then_path,
                        var_types,
                        out,
                    );
                    if let Some(eb) = else_branch {
                        let else_path = Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::And,
                                left: Box::new(path_cond.clone()),
                                right: Box::new(Expr {
                                    kind: ExprKind::Unary {
                                        op: UnOp::Not,
                                        expr: Box::new((**cond).clone()),
                                    },
                                    span: cond.span,
                                    id: Default::default(),
                                }),
                            },
                            span: cond.span,
                            id: Default::default(),
                        };
                        self.collect_surviving_early_exit_guards_expr(
                            eb,
                            &else_path,
                            var_types,
                            out,
                        );
                    }
                }
            }
            _ => {}
        }
    }
}
