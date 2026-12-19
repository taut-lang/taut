use super::*;
use std::sync::atomic::{AtomicUsize, Ordering};

const MAX_AUTO_UNFOLD_AST_NODES: usize = 48;
const SUMMARY_STAGE_RLIMIT: u64 = 150_000;

static AUTO_SUMMARY_PROVED: AtomicUsize = AtomicUsize::new(0);
static AUTO_UNFOLD1_PROVED: AtomicUsize = AtomicUsize::new(0);

/// Returns `(summary_only_proved, bounded_unfold1_proved)` telemetry counts for contract-summary-first
/// SMT verification (`A1`).
pub fn auto_summary_stats() -> (usize, usize) {
    (
        AUTO_SUMMARY_PROVED.load(Ordering::Relaxed),
        AUTO_UNFOLD1_PROVED.load(Ordering::Relaxed),
    )
}

fn block_has_loop(blk: &Block) -> bool {
    struct HasLoop(bool);
    impl<'ast> AstVisitor<'ast> for HasLoop {
        fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
        fn visit_pattern(&mut self, _: &'ast Pattern) {}
        fn visit_stmt(&mut self, stmt: &'ast Stmt) {
            if self.0 {
                return;
            }
            if matches!(stmt, Stmt::While { .. } | Stmt::For { .. }) {
                self.0 = true;
                return;
            }
            walk_stmt(self, stmt);
        }
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if !self.0 {
                walk_expr(self, expr);
            }
        }
    }
    let mut v = HasLoop(false);
    v.visit_block(blk);
    v.0
}

fn block_ast_nodes(blk: &Block, limit: usize) -> usize {
    struct NodeCounter {
        count: usize,
        limit: usize,
    }
    impl<'ast> AstVisitor<'ast> for NodeCounter {
        fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
        fn visit_pattern(&mut self, _: &'ast Pattern) {}
        fn visit_stmt(&mut self, stmt: &'ast Stmt) {
            if self.count > self.limit {
                return;
            }
            self.count += 1;
            match stmt {
                Stmt::Assert { cond, .. } => self.visit_expr(cond),
                Stmt::Let { .. }
                | Stmt::LetTuple { .. }
                | Stmt::LetRecord { .. }
                | Stmt::Expr { .. }
                | Stmt::Return { .. }
                | Stmt::Assign { .. } => walk_stmt(self, stmt),
                _ => {}
            }
        }
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if self.count > self.limit {
                return;
            }
            self.count += 1;
            walk_expr(self, expr);
        }
    }
    let mut v = NodeCounter { count: 0, limit };
    v.visit_block(blk);
    v.count
}

fn fn_can_reach_self(start: &str, pure_fns: &BTreeMap<String, FnDecl>) -> bool {
    let Some(f0) = pure_fns.get(start) else {
        return false;
    };
    let mut stack = Vec::new();
    collect_calls_in_block(&f0.body, &mut stack);
    let mut visited = BTreeSet::new();
    while let Some(cur) = stack.pop() {
        if cur == start {
            return true;
        }
        if !visited.insert(cur.clone()) {
            continue;
        }
        if let Some(cf) = pure_fns.get(&cur) {
            if !is_fn_opaque(cf) {
                collect_calls_in_block(&cf.body, &mut stack);
            }
        }
    }
    false
}

/// Returns `true` iff `f` is a non-`@verify.opaque` pure function with a small, loop-free,
/// acyclic body eligible for bounded 1-level unfolding fallback when contract summary alone
/// is insufficient.
pub(super) fn is_small_acyclic_body(f: &FnDecl, pure_fns: &BTreeMap<String, FnDecl>) -> bool {
    if is_fn_opaque(f) || !f.is_pure {
        return false;
    }
    if block_has_loop(&f.body) {
        return false;
    }
    if block_ast_nodes(&f.body, MAX_AUTO_UNFOLD_AST_NODES + 1) > MAX_AUTO_UNFOLD_AST_NODES {
        return false;
    }
    !fn_can_reach_self(&f.name, pure_fns)
}

fn expr_mentions_fn_or_old(e: &Expr, fname: &str) -> bool {
    struct MentionsFnOrOld<'a> {
        fname: &'a str,
        found: bool,
    }
    impl<'ast> AstVisitor<'ast> for MentionsFnOrOld<'_> {
        fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
        fn visit_pattern(&mut self, _: &'ast Pattern) {}
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if self.found {
                return;
            }
            match &expr.kind {
                ExprKind::Old(_) => self.found = true,
                ExprKind::Call { callee, .. }
                    if matches!(&callee.kind, ExprKind::Ident(c) if c == self.fname) =>
                {
                    self.found = true;
                }
                _ => walk_expr(self, expr),
            }
        }
    }
    let mut v = MentionsFnOrOld { fname, found: false };
    v.visit_expr(e);
    v.found
}

impl SmtQuery {
    pub fn with_no_auto_opaque_fns(mut self, fns: BTreeSet<String>) -> Self {
        self.no_auto_opaque_fns = fns;
        self
    }

    pub(super) fn is_effectively_opaque(&self, f: &FnDecl) -> bool {
        (is_fn_opaque(f) && !self.revealed_fns.contains(&f.name))
            || self.uninterpreted_rec_fns.contains(&f.name)
            || (self.auto_opaque_fns.contains(&f.name) && !self.revealed_fns.contains(&f.name))
    }

    fn is_auto_opaque_candidate(&self, f: &FnDecl) -> bool {
        f.is_pure
            && !f.ensures.is_empty()
            && !is_fn_opaque(f)
            && !self.revealed_fns.contains(&f.name)
            && !self.uninterpreted_rec_fns.contains(&f.name)
            && !self.no_auto_opaque_fns.contains(&f.name)
            && !self.adt_registry.fn_uses_adt(f, &self.type_aliases)
            && encode_opaque_pure_fn_decl(f, &self.type_aliases).is_ok()
    }

    /// Walks directly referenced pure functions from the query's premises & goal without
    /// expanding bodies of contracted callees.
    /// Returns `(summary_opaque_fns, direct_small_acyclic_unfoldable_fns)`.
    pub(super) fn collect_auto_opaque_candidates(&self) -> (BTreeSet<String>, BTreeSet<String>) {
        let tokens = self.collect_query_tokens();
        let mut summary_opaque = BTreeSet::new();
        let mut direct_unfoldable = BTreeSet::new();
        let mut visited = BTreeSet::new();
        let mut stack = Vec::new();
        for name in self.pure_fns.keys() {
            if tokens.contains(&smt_ident(name)) && visited.insert(name.clone()) {
                stack.push(name.clone());
            }
        }
        while let Some(cur) = stack.pop() {
            let Some(f) = self.pure_fns.get(&cur) else {
                continue;
            };
            if (is_fn_opaque(f) && !self.revealed_fns.contains(&f.name))
                || self.uninterpreted_rec_fns.contains(&f.name)
            {
                continue;
            }
            if self.is_auto_opaque_candidate(f) {
                summary_opaque.insert(f.name.clone());
                if is_small_acyclic_body(f, &self.pure_fns) {
                    direct_unfoldable.insert(f.name.clone());
                }
                continue;
            }
            let mut deps = Vec::new();
            collect_calls_in_block(&f.body, &mut deps);
            for d in deps {
                if self.pure_fns.contains_key(&d) && visited.insert(d.clone()) {
                    stack.push(d);
                }
            }
        }
        (summary_opaque, direct_unfoldable)
    }

    /// Collects any contracted callees directly or transitively invoked inside the bodies of
    /// `unfolded` functions so Stage 2 remains strictly bounded to 1-level unfolding.
    /// Does NOT skip callees that also happen to be in `unfolded` (when `f` calls `g` and both
    /// appear in the query, `g` is flagged so Stage 2 unfolds only 1 level along `f -> g`).
    fn collect_level2_auto_opaque(&self, unfolded: &BTreeSet<String>) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        let mut visited: BTreeSet<String> = BTreeSet::new();
        let mut stack = Vec::new();
        for uname in unfolded {
            if let Some(f) = self.pure_fns.get(uname) {
                let mut deps = Vec::new();
                collect_calls_in_block(&f.body, &mut deps);
                for d in deps {
                    if d != *uname && self.pure_fns.contains_key(&d) && visited.insert(d.clone()) {
                        stack.push(d);
                    }
                }
            }
        }
        while let Some(cur) = stack.pop() {
            let Some(f) = self.pure_fns.get(&cur) else {
                continue;
            };
            if (is_fn_opaque(f) && !self.revealed_fns.contains(&f.name))
                || self.uninterpreted_rec_fns.contains(&f.name)
            {
                continue;
            }
            if self.is_auto_opaque_candidate(f) {
                out.insert(f.name.clone());
                continue;
            }
            let mut deps = Vec::new();
            collect_calls_in_block(&f.body, &mut deps);
            for d in deps {
                if self.pure_fns.contains_key(&d) && visited.insert(d.clone()) {
                    stack.push(d);
                }
            }
        }
        out
    }

    /// Collects the complete parameter domain constraints for `p`:
    /// - explicit parameter refinement predicate (`p.predicate`)
    /// - ALL transitive type-alias refinement predicates along `p.ty`
    /// - exact machine-integer range bounds `[min, max]` for every fixed-width integer scalar
    ///   (including `Int`/`Int64`, `Int8..32`, `UInt8..64`, `Byte`, `CInt`, `CUInt`, etc.)
    /// Returns `false` (fail-closed -> suppress entire axiom) if the parameter type contains an
    /// alias cycle, generic alias instantiation, or non-scalar/record/enum type whose implicit
    /// domain cannot be faithfully represented in SMT.
    fn collect_param_domain_constraints(
        &self,
        p: &ParamDecl,
        psym: &str,
        sort: SmtSort,
        param_refinements: &mut Vec<(String, Expr)>,
        domain_terms: &mut Vec<String>,
    ) -> bool {
        if let Some(pred) = &p.predicate {
            param_refinements.push((p.name.clone(), pred.clone()));
        }
        let Ok((base_ty, alias_preds)) = unwrap_smt_type_aliases(&p.ty, &self.type_aliases) else {
            return false;
        };
        for (_, pred) in alias_preds {
            param_refinements.push((p.name.clone(), pred));
        }
        let TypeExpr::Named { name, args, .. } = &base_ty else {
            return false;
        };
        if !args.is_empty() {
            return sort.is_ghost_view();
        }
        if !name.contains('.')
            && let Some(ir) = crate::IntRangeDomain::from_scalar_name(
                name,
                self.ptr_width_bits,
            )
        {
            if sort != SmtSort::Int {
                return false;
            }
            let (lo, hi) = ir.smt_bounds();
            domain_terms.push(format!("(<= {} {})", lo, psym));
            domain_terms.push(format!("(<= {} {})", psym, hi));
            return true;
        }
        if let Some(sk) = taut_syntax::ScalarKind::from_name(name) {
            return sk.is_float() && sort.is_float_like();
        }
        match name.as_str() {
            "Bool" => sort == SmtSort::Bool,
            "Real" => sort == SmtSort::Real,
            _ => false,
        }
    }

    /// Emits sound pattern-guarded contract summary axioms for an auto-opaque callee `f`:
    /// `(assert (forall ((p0 S0) ...) (! (=> (and domain_guards... reqs...) ens[result -> (f p0 ...)]) :pattern ((f p0 ...)))))`.
    ///
    /// Soundness: encodes the COMPLETE parameter domain (fixed-width machine integer ranges,
    /// transitive alias predicates, and explicit parameter refinements) alongside all `requires`.
    /// If ANY domain constraint or `requires` clause fails to encode, returns empty (never weakens
    /// the precondition of a universal axiom!). Also skips any `ensures` clause containing `old(...)`
    /// or a self-call to `f` (zero E-matching loops).
    pub(super) fn encode_auto_opaque_contract_axioms(
        &self,
        f: &FnDecl,
        emitted_fns: &BTreeSet<String>,
    ) -> Vec<String> {
        if !self.auto_opaque_fns.contains(&f.name)
            || self.no_auto_opaque_fns.contains(&f.name)
            || f.ensures.is_empty()
        {
            return Vec::new();
        }
        let mut param_decls = Vec::with_capacity(f.params.len());
        let mut param_names = Vec::with_capacity(f.params.len());
        let mut param_vars = BTreeMap::new();
        let mut param_bool_vars = BTreeSet::new();
        let mut param_refinements: Vec<(String, Expr)> = Vec::new();
        let mut req_terms: Vec<String> = Vec::new();

        for p in &f.params {
            let Ok(sort) = type_to_smt_sort_enum_with_aliases(&p.ty, &self.type_aliases) else {
                return Vec::new();
            };
            if sort.is_float_like() || sort.is_ghost_view() {
                param_vars.insert(p.name.clone(), sort);
            }
            if sort == SmtSort::Bool {
                param_bool_vars.insert(p.name.clone());
            }
            let psym = smt_ident(&p.name);
            if !self.collect_param_domain_constraints(
                p,
                &psym,
                sort,
                &mut param_refinements,
                &mut req_terms,
            ) {
                return Vec::new();
            }
            param_decls.push(format!("({} {})", psym, sort.as_str()));
            param_names.push(psym);
        }

        let Some(ret_ty) = f.ret_ty.as_ref() else {
            return Vec::new();
        };
        let Ok(ret_sort) = type_to_smt_sort_enum_with_aliases(ret_ty, &self.type_aliases) else {
            return Vec::new();
        };
        let default_fp = if ret_sort.is_fp() {
            Some(ret_sort)
        } else {
            param_vars
                .values()
                .copied()
                .find(|s| s.is_fp())
                .or(Some(SmtSort::Float64))
        };

        let f_sym = smt_ident(&f.name);
        let call_term = if param_names.is_empty() {
            f_sym.clone()
        } else {
            format!("({} {})", f_sym, param_names.join(" "))
        };

        let ffns = self.float_fn_sorts();
        let fps = self.fn_param_sorts();

        // Build a lightweight local query view solely to verify free-variable declaration checks.
        let mut scope_vars: BTreeSet<String> = f.params.iter().map(|p| p.name.clone()).collect();
        scope_vars.insert("result".into());

        with_active_ptr_width_bits(self.ptr_width_bits, || {
        let mut fn_int_kinds = (*self.const_int_kinds).clone();
        fn_int_kinds.extend(collect_fn_param_int_kinds(
            f,
            &self.type_aliases,
            self.ptr_width_bits,
        ));
        let mut fn_elem_kinds: BTreeMap<String, taut_syntax::ScalarKind> = f
            .params
            .iter()
            .filter_map(|p| {
                resolve_smt_elem_scalar_kind(&p.ty, &self.type_aliases)
                    .map(|esk| (p.name.clone(), esk))
            })
            .collect();
        let mut ens_int_kinds = fn_int_kinds.clone();
        if let Some(rt) = f.ret_ty.as_ref() {
            if let Some(sk) = resolve_smt_scalar_kind(rt, &self.type_aliases).filter(|s| s.is_int())
            {
                ens_int_kinds.insert("result".into(), sk);
                ens_int_kinds.insert(call_term.clone(), sk);
            } else if let Some(esk) = resolve_smt_elem_scalar_kind(rt, &self.type_aliases) {
                fn_elem_kinds.insert("result".into(), esk);
                fn_elem_kinds.insert(call_term.clone(), esk);
            }
        }

        let mut param_adt_vars: BTreeMap<String, String> = BTreeMap::new();
        let mut callee_sorts: BTreeMap<String, SmtSort> = BTreeMap::new();
        let mut callee_type_names: BTreeMap<String, Option<String>> = BTreeMap::new();
        for p in &f.params {
            if let Ok(sr) = type_to_smt_sort_enum_with_aliases(&p.ty, &self.type_aliases) {
                callee_sorts.insert(p.name.clone(), sr);
            }
            let p_ty_name = call_canon::named_type_head(&p.ty).or_else(|| {
                self.adt_registry
                    .adt_name_for_type(&p.ty, &self.type_aliases)
            });
            callee_type_names.insert(p.name.clone(), p_ty_name);
            if let Some(ename) = self.adt_registry.adt_name_for_type(&p.ty, &self.type_aliases) {
                param_adt_vars.insert(p.name.clone(), ename);
            }
        }
        let mut ens_adt_vars = param_adt_vars.clone();
        let mut ens_sorts = callee_sorts.clone();
        let mut ens_type_names = callee_type_names.clone();
        if let Some(rt) = f.ret_ty.as_ref() {
            if let Ok(sr) = type_to_smt_sort_enum_with_aliases(rt, &self.type_aliases) {
                ens_sorts.insert("result".into(), sr);
                ens_sorts.insert(call_term.clone(), sr);
            }
            let rt_name = call_canon::named_type_head(rt)
                .or_else(|| self.adt_registry.adt_name_for_type(rt, &self.type_aliases));
            ens_type_names.insert("result".into(), rt_name.clone());
            ens_type_names.insert(call_term.clone(), rt_name);
            if let Some(ename) = self.adt_registry.adt_name_for_type(rt, &self.type_aliases) {
                ens_adt_vars.insert("result".into(), ename.clone());
                ens_adt_vars.insert(call_term.clone(), ename);
            }
        }

        let param_bound_vars: BTreeSet<String> = f.params.iter().map(|p| p.name.clone()).collect();
        let mut all_reqs_ok = true;
        with_active_adt_registry(&self.adt_registry, || {
            with_active_adt_vars(&param_adt_vars, || {
                with_active_bound_vars(&param_bound_vars, || {
                with_active_bool_vars(&param_bool_vars, || {
                with_active_int_var_kinds(&fn_int_kinds, || {
                    with_active_elem_int_kinds(&fn_elem_kinds, || {
                        for (pname, pred) in &param_refinements {
                            let mut psub = BTreeMap::new();
                            psub.insert("self".into(), pname.clone());
                            let canon = self.canonicalize_expr_calls_scoped(
                                pred,
                                &psub,
                                &callee_sorts,
                                &callee_type_names,
                            );
                            if expr_mentions_fn_or_old(&canon, &f.name)
                                || self.find_undefined_callee(&canon).is_some()
                            {
                                all_reqs_ok = false;
                                return;
                            }
                            if !self.expr_uses_only_scope_vars(&canon, &scope_vars, &psub, emitted_fns) {
                                all_reqs_ok = false;
                                return;
                            }
                            match encode_expr_with_float_env_and_aliases(
                                &canon,
                                &psub,
                                &param_vars,
                                &ffns,
                                &fps,
                                &self.type_aliases,
                                default_fp,
                            ) {
                                Ok(s) => req_terms.push(coerce_smt_term_to_bool(&canon, s)),
                                Err(_) => {
                                    all_reqs_ok = false;
                                    return;
                                }
                            }
                        }
                        let empty_subst = BTreeMap::new();
                        for req in &f.requires {
                            let canon = self.canonicalize_expr_calls_scoped(
                                req,
                                &empty_subst,
                                &callee_sorts,
                                &callee_type_names,
                            );
                            if expr_mentions_fn_or_old(&canon, &f.name)
                                || self.find_undefined_callee(&canon).is_some()
                            {
                                all_reqs_ok = false;
                                return;
                            }
                            if !self.expr_uses_only_scope_vars(&canon, &scope_vars, &empty_subst, emitted_fns) {
                                all_reqs_ok = false;
                                return;
                            }
                            match encode_expr_with_float_env_and_aliases(
                                &canon,
                                &empty_subst,
                                &param_vars,
                                &ffns,
                                &fps,
                                &self.type_aliases,
                                default_fp,
                            ) {
                                Ok(s) => req_terms.push(coerce_smt_term_to_bool(&canon, s)),
                                Err(_) => {
                                    all_reqs_ok = false;
                                    return;
                                }
                            }
                        }
                    });
                });
            });
            });
            });
        });
        if !all_reqs_ok {
            return Vec::new();
        }

        let mut ens_subst = BTreeMap::new();
        ens_subst.insert("result".to_string(), call_term.clone());
        let mut ens_bound_vars = param_bound_vars;
        ens_bound_vars.insert("result".to_string());
        let mut axioms = Vec::new();

        with_active_adt_registry(&self.adt_registry, || {
            with_active_adt_vars(&ens_adt_vars, || {
                with_active_bound_vars(&ens_bound_vars, || {
                with_active_bool_vars(&param_bool_vars, || {
                with_active_int_var_kinds(&ens_int_kinds, || {
                    with_active_elem_int_kinds(&fn_elem_kinds, || {
                        for ens in &f.ensures {
                            let canon = self.canonicalize_expr_calls_scoped(
                                ens,
                                &ens_subst,
                                &ens_sorts,
                                &ens_type_names,
                            );
                            if expr_mentions_fn_or_old(&canon, &f.name)
                                || self.find_undefined_callee(&canon).is_some()
                            {
                                continue;
                            }
                            if !self.expr_uses_only_scope_vars(&canon, &scope_vars, &ens_subst, emitted_fns) {
                                continue;
                            }
                            let Ok(ens_s) = encode_expr_with_float_env_and_aliases(
                                &canon,
                                &ens_subst,
                                &param_vars,
                                &ffns,
                                &fps,
                                &self.type_aliases,
                                default_fp,
                            ) else {
                                continue;
                            };
                            let ens_b = coerce_smt_term_to_bool(&canon, ens_s);
                            let body = if req_terms.is_empty() {
                                ens_b
                            } else if req_terms.len() == 1 {
                                format!("(=> {} {})", req_terms[0], ens_b)
                            } else {
                                format!("(=> (and {}) {})", req_terms.join(" "), ens_b)
                            };
                            if param_decls.is_empty() {
                                axioms.push(format!("(assert {})\n", body));
                            } else {
                                axioms.push(format!(
                                    "(assert (forall ({}) (! {} :pattern ({}))))\n",
                                    param_decls.join(" "),
                                    body,
                                    call_term
                                ));
                            }
                        }
                    });
                });
            });
            });
            });
        });
        axioms
        })
    }

    fn expr_uses_only_scope_vars(
        &self,
        expr: &Expr,
        scope_vars: &BTreeSet<String>,
        subst: &BTreeMap<String, String>,
        emitted_fns: &BTreeSet<String>,
    ) -> bool {
        struct ScopeVarChecker<'a> {
            scope_vars: &'a BTreeSet<String>,
            subst: &'a BTreeMap<String, String>,
            emitted_fns: &'a BTreeSet<String>,
            ok: bool,
        }
        impl<'ast> AstVisitor<'ast> for ScopeVarChecker<'_> {
            fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
            fn visit_expr(&mut self, expr: &'ast Expr) {
                if !self.ok {
                    return;
                }
                match &expr.kind {
                    ExprKind::Int(_)
                    | ExprKind::UnitValue { .. }
                    | ExprKind::Float(_)
                    | ExprKind::Bool(_) => {}
                    ExprKind::Ident(s) => {
                        self.ok = s == "None"
                            || self.scope_vars.contains(s)
                            || self
                                .subst
                                .get(s)
                                .is_some_and(|rep| rep.starts_with('(') || self.scope_vars.contains(rep));
                    }
                    ExprKind::Unary { .. } | ExprKind::Cast { .. } | ExprKind::Binary { .. } => {
                        walk_expr(self, expr);
                    }
                    ExprKind::Call { callee, args } => {
                        let callee_ok = matches!(
                            &callee.kind,
                            ExprKind::Ident(fname)
                                if matches!(fname.as_str(), "is_finite" | "Some" | "Ok" | "Err")
                                    || self.emitted_fns.contains(fname)
                        );
                        if !callee_ok {
                            self.ok = false;
                            return;
                        }
                        args.iter().for_each(|a| self.visit_expr(&a.value));
                    }
                    ExprKind::If { cond, then_block, else_branch } => {
                        let (Some(tail), Some(eb)) =
                            (then_block.tail.as_deref(), else_branch.as_deref())
                        else {
                            self.ok = false;
                            return;
                        };
                        if !then_block.stmts.is_empty() {
                            self.ok = false;
                            return;
                        }
                        self.visit_expr(cond);
                        self.visit_expr(tail);
                        self.visit_expr(eb);
                    }
                    _ => self.ok = false,
                }
            }
        }
        let mut c = ScopeVarChecker { scope_vars, subst, emitted_fns, ok: true };
        c.visit_expr(expr);
        c.ok
    }

    /// Computes the Stage-2 bounded 1-level unfolding plan `(unfolded_fns, remaining_opaque_fns)`.
    /// Returns `None` when no Stage-2 unfolding is applicable.
    pub fn stage2_auto_opaque_plan(&self) -> Option<(BTreeSet<String>, BTreeSet<String>)> {
        let (summary_opaque, direct_unfoldable) = self.collect_auto_opaque_candidates();
        if summary_opaque.is_empty() || direct_unfoldable.is_empty() {
            return None;
        }
        let level2_opaque = self.collect_level2_auto_opaque(&direct_unfoldable);
        let strict_stage2_unfold: BTreeSet<String> = direct_unfoldable
            .difference(&level2_opaque)
            .cloned()
            .collect();
        let effective_unfold = if strict_stage2_unfold.is_empty() {
            direct_unfoldable
        } else {
            strict_stage2_unfold
        };
        let mut remaining_opaque: BTreeSet<String> = summary_opaque
            .difference(&effective_unfold)
            .cloned()
            .collect();
        remaining_opaque.extend(level2_opaque);
        Some((effective_unfold, remaining_opaque))
    }

    /// Renders the exact SMT-LIB2 script that Stage 2 will dispatch to Z3 (with `remaining_opaque`
    /// kept uninterpreted + contract-summarized and only `effective_unfold` defined).
    pub fn render_stage2_smtlib(&self) -> Option<Result<String, String>> {
        let (_, remaining_opaque) = self.stage2_auto_opaque_plan()?;
        let mut q = self.clone();
        q.auto_opaque_fns = remaining_opaque;
        Some(q.render_smtlib())
    }

    /// Two-stage Contract-Summary-First Verification (Auto-Opaque):
    /// 1. Try discharging with all non-revealed contracted callees abstracted to their
    ///    `requires`/`ensures` contract summaries (zero body unfolding!).
    /// 2. If Stage 1 does not prove, fall back to bounded 1-level unfolding of small, acyclic,
    ///    non-`@verify.opaque` direct callees while keeping deeper/large/cyclic callees opaque.
    /// 3. Never unfolds explicit `@verify.opaque` functions without `reveal(...)`, and never
    ///    unfolds deep/large/cyclic bodies on solver `Unknown` timeouts.
    pub(super) fn solve_with_auto_opaque(&self) -> SmtOutcome {
        if !self.auto_opaque_fns.is_empty()
            || (self.speculative && self.premises.iter().any(|p| p.contains("int2bv")))
        {
            return self.solve_direct();
        }
        let (summary_opaque, direct_unfoldable) = self.collect_auto_opaque_candidates();
        if summary_opaque.is_empty() {
            return self.solve_direct();
        }

        // Stage 1: Contract-summary-only discharge (0 body unfolding).
        let stage2_plan = if !direct_unfoldable.is_empty() {
            self.stage2_auto_opaque_plan()
        } else {
            None
        };
        let stage2_is_exact = stage2_plan
            .as_ref()
            .is_some_and(|(_, rem)| rem.is_empty());

        let mut summary_q = self.clone();
        summary_q.auto_opaque_fns = summary_opaque.clone();
        summary_q.allow_concrete_probe = false;
        summary_q.need_model = false;
        summary_q.rlimit = self.rlimit.min(SUMMARY_STAGE_RLIMIT);
        // Only bypass Stage-1 Z3 on weakened `Sat` when exact Stage-2 unfolding is guaranteed
        // next AND the caller did not set an explicit micro-rlimit (e.g. `rlimit = 1` timeout tests).
        summary_q.skip_z3_on_weakened_sat = stage2_is_exact && self.rlimit >= 10_000;
        let s1 = summary_q.solve_direct();
        if s1 == SmtOutcome::Proved {
            AUTO_SUMMARY_PROVED.fetch_add(1, Ordering::Relaxed);
            return SmtOutcome::Proved;
        }
        let s1_weakened_sat = taut_lean_smt::is_stage1_weakened_sat_outcome(&s1);
        // DEF-196: Never pay Stage-2 body unfolding after a speculative solver timeout/Unknown
        // (except when `taut-lean` cleanly returned `Sat` on a weakened Stage-1 summary whose
        // exact Stage-2 body is small/acyclic and strictly stronger).
        if self.speculative && matches!(s1, SmtOutcome::Unknown(_)) && !s1_weakened_sat {
            return s1;
        }

        // Stage 2: Strict bounded 1-level unfolding for direct small/acyclic non-`@verify.opaque` callees.
        // If `f` and `g` are both in `direct_unfoldable` and `f` calls `g`, keep `g` in
        // `remaining_opaque` so no path unfolds more than 1 level in Stage 2.
        if !direct_unfoldable.is_empty() {
            let (_, remaining_opaque) =
                stage2_plan.unwrap_or_else(|| (BTreeSet::new(), BTreeSet::new()));

            if remaining_opaque.is_empty() {
                let s2 = self.solve_direct();
                if s2 == SmtOutcome::Proved {
                    AUTO_UNFOLD1_PROVED.fetch_add(1, Ordering::Relaxed);
                }
                return s2;
            }

            let mut unfold1_q = self.clone();
            unfold1_q.auto_opaque_fns = remaining_opaque;
            unfold1_q.allow_concrete_probe = false;
            unfold1_q.need_model = false;
            let s2 = unfold1_q.solve_direct();
            if s2 == SmtOutcome::Proved {
                AUTO_UNFOLD1_PROVED.fetch_add(1, Ordering::Relaxed);
                return SmtOutcome::Proved;
            }
            if self.speculative || matches!(s2, SmtOutcome::Unknown(_)) {
                return s2;
            }
            // Non-speculative Counterexample under abstracted non-`@verify.opaque` callees:
            // replay against the exact unabstracted query (explicit `@verify.opaque` remains
            // strictly opaque) so a weak callee `ensures` never causes a false-positive rejection.
            return self.solve_direct();
        }

        if self.speculative || matches!(s1, SmtOutcome::Unknown(_)) {
            return s1;
        }
        // Re-check Counterexample against exact query for non-`@verify.opaque` large/recursive callees.
        self.solve_direct()
    }
}
