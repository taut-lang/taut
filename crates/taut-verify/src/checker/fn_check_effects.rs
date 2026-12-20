use super::*;
use taut_syntax::ast_visit::{
    AstVisitor, collect_free_idents_expr, collect_pattern_bound_vars, walk_expr, walk_stmt,
};

impl CheckerCtx {
    fn is_niche_some_call_arg(&self, call_expr: &Expr, arg_expr: &Expr) -> bool {
        if let Some(ty) = self
            .fn_state
            .cur_expr_types
            .get(&arg_expr.id)
            .or_else(|| self.acc.hir.expr_type(arg_expr.id))
            && self.defs.layout.niche_spec_for_type(ty).is_some()
        {
            return true;
        }
        self.fn_state
            .cur_expr_types
            .get(&call_expr.id)
            .or_else(|| self.acc.hir.expr_type(call_expr.id))
            .is_some_and(|ty| self.defs.layout.niche_option_spec(ty).is_some())
    }

    /// Resolves an unqualified callback function identifier `name` in `cur_file_id`, prioritizing
    /// same-package declarations and expected callback parameter arity before falling back to
    /// `defs.all_fns` (prevents imported `std.mem.take`/`std.mem.alloc` from clobbering local fns).
    pub(super) fn resolve_callback_fn_decl(
        &self,
        name: &str,
        expected_fn_ty: Option<&TypeExpr>,
        cur_file_id: u32,
        use_span: Span,
    ) -> Option<FnDecl> {
        let expected_arity = expected_fn_ty.and_then(|ty| match self.resolve_base_type(ty) {
            TypeExpr::Fn { params, .. } => Some(params.len()),
            TypeExpr::Named { .. }
            | TypeExpr::Dyn { .. }
            | TypeExpr::Tuple(_, _)
            | TypeExpr::Array { .. } => None,
        });
        if let Some(cands) = self.defs.fn_overloads.get(name) {
            let visible: Vec<&FnDecl> = cands
                .iter()
                .filter(|c| self.is_symbol_visible_quiet(name, c.span.file_id, use_span))
                .collect();
            let pool: Vec<&FnDecl> = if visible.is_empty() {
                cands.iter().collect()
            } else {
                visible
            };
            let same_pkg: Vec<&FnDecl> = pool
                .iter()
                .copied()
                .filter(|c| self.same_package(cur_file_id, c.span.file_id))
                .collect();
            let scoped = if same_pkg.is_empty() { pool } else { same_pkg };
            if let Some(arity) = expected_arity {
                if let Some(exact) = scoped
                    .iter()
                    .copied()
                    .find(|c| c.params.len() == arity && c.params.iter().all(|p| !p.is_inout))
                {
                    return Some(exact.clone());
                }
                if let Some(by_arity) = scoped.iter().copied().find(|c| c.params.len() == arity) {
                    return Some(by_arity.clone());
                }
            }
            if let Some(first) = scoped.first() {
                return Some((*first).clone());
            }
        }
        self.defs.all_fns.get(name).cloned()
    }

    pub(super) fn fn_decl_is_pure(&self, name: &str, fdecl: &FnDecl) -> bool {
        if fdecl.is_pure {
            return true;
        }
        let is_overloaded = self
            .defs
            .fn_overloads
            .get(name)
            .is_some_and(|v| v.len() > 1);
        !is_overloaded && self.defs.inferred_pure_fns.contains(name)
    }

    /// Collects parameter names of `f` that are explicitly effect-polymorphic callbacks
    /// (i.e. `fn(...) / E` where `E` is declared in `f`'s `[effect E]` AND propagated in `f`'s
    /// return effects). Unconstrained `fn(...)` parameters are intentionally excluded so
    /// `@mem.no_heap` fails closed on arbitrary callbacks.
    fn collect_effect_poly_fn_params(&self, f: &FnDecl) -> BTreeSet<String> {
        let eff_params = f.effect_params();
        let decl_effs = f.declared_effects();
        let mut out = BTreeSet::new();
        if eff_params.is_empty() || decl_effs.is_empty() {
            return out;
        }
        for p in &f.params {
            if p.name == "_" {
                continue;
            }
            if let TypeExpr::Fn { effects, .. } = self.resolve_base_type(&p.ty)
                && !effects.is_empty()
                && effects.iter().any(|e| eff_params.contains(e))
                && effects
                    .iter()
                    .all(|e| e == "pure" || (eff_params.contains(e) && decl_effs.contains(e)))
            {
                out.insert(p.name.clone());
            }
        }
        out
    }

    pub(super) fn check_fn_body_effects(&mut self, f: &FnDecl, no_heap: bool) {
        let initial_locals: BTreeSet<String> = f
            .params
            .iter()
            .filter(|p| p.name != "_")
            .map(|p| p.name.clone())
            .collect();
        let effect_poly_fn_params = self.collect_effect_poly_fn_params(f);
        self.check_block_effects(
            &f.body,
            f.is_async,
            f.is_pure,
            no_heap,
            &f.name,
            false,
            initial_locals,
            effect_poly_fn_params,
        );
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_block_effects(
        &mut self,
        blk: &Block,
        in_async: bool,
        in_pure: bool,
        no_heap: bool,
        fn_name: &str,
        inside_block_on: bool,
        initial_locals: BTreeSet<String>,
        effect_poly_fn_params: BTreeSet<String>,
    ) {
        let enclosing_params: BTreeMap<String, bool> = initial_locals
            .iter()
            .map(|p| (p.clone(), effect_poly_fn_params.contains(p)))
            .collect();
        EffectsVisitor {
            ctx: self,
            in_async,
            in_pure,
            no_heap,
            fn_name,
            inside_block_on,
            enclosing_params,
            enclosing_locals: initial_locals,
            local_fn_aliases: BTreeMap::new(),
            in_non_escaping_hof_slot: false,
        }
        .visit_block(blk);
    }
}

#[derive(Clone)]
enum NoHeapFnSource {
    /// Unshadowed effect-polymorphic callback parameter (`fn(...) / E` with enclosing `[effect E] / E`).
    EffectPolyParam,
    /// Unshadowed unconstrained callback parameter (`fn(...)` without enclosing effect-poly propagation).
    UnconstrainedParam(String, Span),
    /// Named top-level function identifier and its source span.
    NamedFn(String, Span),
    /// Inline lambda literal (body & captures already checked by `EffectsVisitor::visit_expr`).
    Lambda,
    /// Conditional / match union of function values: safe only if EVERY branch is safe.
    Choice(Vec<NoHeapFnSource>, Span),
    /// Any opaque / mutable / dynamic function value: MUST fail closed under `@mem.no_heap`.
    Unknown(Span),
}

struct EffectsVisitor<'a> {
    ctx: &'a mut CheckerCtx,
    in_async: bool,
    in_pure: bool,
    no_heap: bool,
    fn_name: &'a str,
    inside_block_on: bool,
    /// Maps unshadowed parameter name -> `true` if effect-polymorphic callback (`fn(...) / E`),
    /// `false` if unconstrained parameter.
    enclosing_params: BTreeMap<String, bool>,
    enclosing_locals: BTreeSet<String>,
    local_fn_aliases: BTreeMap<String, NoHeapFnSource>,
    in_non_escaping_hof_slot: bool,
}

impl EffectsVisitor<'_> {
    fn diag(&mut self, code: &str, message: String, span: Span, note: Option<String>) {
        self.ctx.acc.diagnostics.push(Diagnostic {
            code: code.into(),
            message,
            span,
            notes: note.into_iter().collect(),
            counterexample: BTreeMap::new(), counterexample_kind: None,
        });
    }

    fn no_heap_err(&mut self, detail: impl std::fmt::Display, span: Span, note: Option<String>) {
        let msg = format!("`@mem.no_heap` contract violated in `{}`: {}", self.fn_name, detail);
        self.diag("E0701", msg, span, note);
    }

    fn is_callable_field_call(&self, recv: &Expr, field: &str, callee: &Expr) -> bool {
        if let Some(ty) = self
            .ctx
            .fn_state
            .cur_expr_types
            .get(&callee.id)
            .or_else(|| self.ctx.acc.hir.expr_type(callee.id))
            && matches!(self.ctx.resolve_base_type(ty), TypeExpr::Fn { .. })
        {
            return true;
        }
        let Some(recv_ty) = self
            .ctx
            .fn_state
            .cur_expr_types
            .get(&recv.id)
            .or_else(|| self.ctx.acc.hir.expr_type(recv.id))
            .cloned()
        else {
            return false;
        };
        let recv_base = self.ctx.resolve_base_type(&recv_ty);
        if let TypeExpr::Named { name, args, .. } = recv_base {
            if let Some(rec) = self.ctx.defs.records.get(&name)
                && let Some(fdecl) = rec.fields.iter().find(|fl| fl.name == field)
            {
                let fty = if !rec.type_params.is_empty() && !args.is_empty() {
                    let mut subst = BTreeMap::new();
                    for (tp, ra) in rec.type_params.iter().zip(args.iter()) {
                        subst.insert(tp.clone(), ra.clone());
                    }
                    subst_type_expr(&fdecl.ty, &subst)
                } else {
                    fdecl.ty.clone()
                };
                if matches!(self.ctx.resolve_base_type(&fty), TypeExpr::Fn { .. }) {
                    return true;
                }
            }
            if let Some(u) = self.ctx.defs.unions.get(&name)
                && let Some(fdecl) = u.fields.iter().find(|fl| fl.name == field)
                && matches!(self.ctx.resolve_base_type(&fdecl.ty), TypeExpr::Fn { .. })
            {
                return true;
            }
        }
        false
    }

    fn classify_no_heap_fn_source(&self, expr: &Expr) -> NoHeapFnSource {
        match &expr.kind {
            ExprKind::Ident(id) => {
                if let Some(alias) = self.local_fn_aliases.get(id) {
                    return alias.clone();
                }
                if let Some(&is_eff_poly) = self.enclosing_params.get(id) {
                    return if is_eff_poly {
                        NoHeapFnSource::EffectPolyParam
                    } else {
                        NoHeapFnSource::UnconstrainedParam(id.clone(), expr.span)
                    };
                }
                if !self.enclosing_locals.contains(id)
                    && (self.ctx.defs.all_fns.contains_key(id)
                        || self.ctx.defs.fn_overloads.contains_key(id))
                {
                    return NoHeapFnSource::NamedFn(id.clone(), expr.span);
                }
                NoHeapFnSource::Unknown(expr.span)
            }
            ExprKind::Lambda { .. } => NoHeapFnSource::Lambda,
            ExprKind::Block(blk) => {
                if blk.stmts.is_empty()
                    && let Some(tail) = &blk.tail
                {
                    self.classify_no_heap_fn_source(tail)
                } else {
                    NoHeapFnSource::Unknown(expr.span)
                }
            }
            ExprKind::If {
                then_block,
                else_branch,
                ..
            } => {
                let mut branches = Vec::new();
                if then_block.stmts.is_empty()
                    && let Some(t) = &then_block.tail
                {
                    branches.push(self.classify_no_heap_fn_source(t));
                } else {
                    branches.push(NoHeapFnSource::Unknown(then_block.span));
                }
                if let Some(eb) = else_branch {
                    branches.push(self.classify_no_heap_fn_source(eb));
                } else {
                    branches.push(NoHeapFnSource::Unknown(expr.span));
                }
                NoHeapFnSource::Choice(branches, expr.span)
            }
            ExprKind::Match { arms, .. } => {
                if arms.is_empty() {
                    return NoHeapFnSource::Unknown(expr.span);
                }
                let branches = arms
                    .iter()
                    .map(|a| self.classify_no_heap_fn_source(&a.body))
                    .collect();
                NoHeapFnSource::Choice(branches, expr.span)
            }
            ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::CStr(_)
            | ExprKind::ByteStr(_)
            | ExprKind::Binary { .. }
            | ExprKind::Unary { .. }
            | ExprKind::Call { .. }
            | ExprKind::GenericInst { .. }
            | ExprKind::Field { .. }
            | ExprKind::TupleIndex { .. }
            | ExprKind::Index { .. }
            | ExprKind::Try(_)
            | ExprKind::Range { .. }
            | ExprKind::RecordLit { .. }
            | ExprKind::RecordUpdate { .. }
            | ExprKind::Tuple(_)
            | ExprKind::List(_)
            | ExprKind::ArrayRepeat { .. }
            | ExprKind::Cast { .. }
            | ExprKind::TryCast { .. }
            | ExprKind::Unsafe(_)
            | ExprKind::Wrapping(_)
            | ExprKind::Comptime(_)
            | ExprKind::ComptimeIf { .. }
            | ExprKind::ComptimeFor { .. }
            | ExprKind::MacroCall { .. }
            | ExprKind::QuoteExpr(_)
            | ExprKind::QuoteItems(_)
            | ExprKind::QuoteMatchArms(_)
            | ExprKind::MatchPred { .. }
            | ExprKind::Await(_)
            | ExprKind::Old(_)
            | ExprKind::Quantifier { .. }
            | ExprKind::UnitValue { .. } => NoHeapFnSource::Unknown(expr.span),
        }
    }

    fn check_no_heap_fn_source(
        &mut self,
        src: &NoHeapFnSource,
        via_label: &str,
        expected_fn_ty: Option<&TypeExpr>,
        use_span: Span,
    ) {
        match src {
            NoHeapFnSource::EffectPolyParam | NoHeapFnSource::Lambda => {}
            NoHeapFnSource::UnconstrainedParam(pname, sp) => {
                self.no_heap_err(
                    format!(
                        "unconstrained callback parameter `{}` invoked/passed via `{}` cannot be statically proved `@mem.no_heap`",
                        pname, via_label
                    ),
                    if use_span.end > use_span.start { use_span } else { *sp },
                    Some(
                        "make the higher-order function effect-polymorphic `[effect E](..., f fn(...) / E) ... / E` or pass a concrete `@mem.no_heap` function".into(),
                    ),
                );
            }
            NoHeapFnSource::NamedFn(cb_name, def_span) => {
                let cur_fid = self.ctx.fn_state.cur_file_id;
                let is_no_heap = if let Some(cb_decl) =
                    self.ctx
                        .resolve_callback_fn_decl(cb_name, expected_fn_ty, cur_fid, *def_span)
                {
                    cb_decl.attrs.iter().any(|a| a.name == "mem.no_heap")
                } else {
                    false
                };
                if !is_no_heap {
                    self.no_heap_err(
                        format!(
                            "callback `{}` passed to `{}` is not annotated `@mem.no_heap`",
                            cb_name, via_label
                        ),
                        use_span,
                        Some(format!(
                            "annotate `{}` with `@mem.no_heap` to pass it on a no-alloc hot path",
                            cb_name
                        )),
                    );
                }
            }
            NoHeapFnSource::Choice(branches, choice_span) => {
                let before_diags = self.ctx.acc.diagnostics.len();
                for br in branches {
                    self.check_no_heap_fn_source(br, via_label, expected_fn_ty, use_span);
                }
                if self.ctx.acc.diagnostics.len() == before_diags {
                    self.no_heap_err(
                        format!(
                            "dynamic function-value selection passed to `{}` allocates a closure on the heap",
                            via_label
                        ),
                        *choice_span,
                        Some("branch on the call site instead of selecting a function value dynamically inside `@mem.no_heap`".into()),
                    );
                }
            }
            NoHeapFnSource::Unknown(sp) => {
                let detail = if via_label == "<indirect call>" {
                    "indirect call cannot be statically proved `@mem.no_heap`".to_string()
                } else {
                    format!(
                        "callback argument passed to `{}` cannot be statically proved `@mem.no_heap`",
                        via_label
                    )
                };
                self.no_heap_err(
                    detail,
                    if use_span.end > use_span.start { use_span } else { *sp },
                    Some("pass a `@mem.no_heap` function, non-capturing lambda, or effect-polymorphic `[effect E]` callback directly".into()),
                );
            }
        }
    }

    fn active_pinned_root<'e>(&self, expr: &'e Expr) -> Option<&'e str> {
        if self.ctx.fn_state.active_phases.is_empty() {
            return None;
        }
        let root = expr_root_ident(expr)?;
        self.ctx.fn_state.active_phases.iter().any(|p| p == root).then_some(root)
    }

    fn visit_record_construct<'ast>(
        &mut self,
        name: &str,
        base: Option<&'ast Expr>,
        fields: &'ast [(String, Expr)],
        span: Span,
    ) {
        let is_stack_pod_c_record = self.ctx.defs.bitfields.contains_key(name)
            || self.ctx.defs.records.get(name).is_some_and(|rec| {
                taut_syntax::is_c_layout_attrs(&rec.attrs)
                    && rec.fields.iter().all(|f| self.ctx.is_pod_stack_type(&f.ty, 0))
            });
        if self.no_heap && !is_stack_pod_c_record {
            self.no_heap_err(
                format!("record allocation `{}`", name),
                span,
                Some("functions annotated `@mem.no_heap` must stay strictly stack/register-only".into()),
            );
        }
        if let Some(b) = base {
            self.visit_expr(b);
        }
        for (fname_field, v) in fields {
            let is_pod_arr_field = is_stack_pod_c_record
                && matches!(&v.kind, ExprKind::List(_))
                && self.ctx.defs.records.get(name).is_some_and(|rec| {
                    rec.fields.iter().any(|f| {
                        f.name == *fname_field
                            && matches!(
                                self.ctx.resolve_base_type(&f.ty),
                                TypeExpr::Array { ref elem, .. } if self.ctx.is_pod_stack_type(elem, 0)
                            )
                    })
                });
            if is_pod_arr_field {
                if let ExprKind::List(elems) = &v.kind {
                    for e in elems {
                        self.visit_expr(e);
                    }
                }
            } else {
                self.visit_expr(v);
            }
        }
    }

    fn check_ident_callee(&mut self, fname: &str, callee_expr: &Expr, expr: &Expr, args: &[CallArg]) {
        let is_local_fn = self.enclosing_locals.contains(fname);
        if !is_local_fn && self.ctx.defs.fn_overloads.get(fname).is_some_and(|v| v.len() > 1) {
            return;
        }
        if !is_local_fn && self.ctx.defs.async_fns.contains(fname) && !self.in_async && !self.inside_block_on {
            self.diag(
                "E0601",
                format!("async effect violation: `{}` is `async` and cannot be called directly from sync fn `{}`", fname, self.fn_name),
                expr.span,
                Some(format!("use `{}(...).await` inside an `async fn` or `block_on({}(...))`", fname, fname)),
            );
        }
        if self.in_pure && !is_local_fn {
            if let Some(target_fn) = self.ctx.defs.all_fns.get(fname).cloned() {
                let eff_params = target_fn.effect_params();
                let decl_effs = target_fn.declared_effects();
                let is_effect_poly_pure = !eff_params.is_empty()
                    && decl_effs.iter().all(|e| e == "pure" || eff_params.contains(e));
                let has_impure_decl = decl_effs
                    .iter()
                    .any(|e| matches!(e.as_str(), "io" | "net" | "db" | "async"));
                let target_is_pure =
                    target_fn.is_pure || self.ctx.defs.inferred_pure_fns.contains(fname);
                if has_impure_decl || (!target_is_pure && !is_effect_poly_pure) {
                    self.diag(
                        "E0610",
                        format!("purity violation: `pure fn {}` cannot call non-pure function `{}`", self.fn_name, fname),
                        expr.span,
                        Some(format!(
                            "mark `{}` as `pure fn`, make it effect-polymorphic `[effect E] / E`, or remove `pure` from `{}`",
                            fname, self.fn_name
                        )),
                    );
                } else {
                    // Propagate purity requirement to callback arguments of `pure` or `[effect E] / E` combinators.
                    let resolved_slots = resolve_call_args_best_effort(&target_fn.params, args);
                    for (p, opt_ra) in target_fn.params.iter().zip(resolved_slots.iter()) {
                        let Some(ra) = opt_ra else { continue; };
                        if !matches!(self.ctx.resolve_base_type(&p.ty), TypeExpr::Fn { .. }) {
                            continue;
                        }
                        let a = &ra.arg;
                        if let ExprKind::Ident(cb_name) = &a.value.kind {
                            if self.enclosing_locals.contains(cb_name) {
                                if let Some(ty) = self
                                    .ctx
                                    .fn_state
                                    .cur_expr_types
                                    .get(&a.value.id)
                                    .or_else(|| self.ctx.acc.hir.expr_type(a.value.id))
                                    .cloned()
                                    && let TypeExpr::Fn { effects, .. } = self.ctx.resolve_base_type(&ty)
                                    && effects.iter().any(|e| e != "pure")
                                {
                                    self.diag(
                                        "E0610",
                                        format!(
                                            "purity violation: `pure fn {}` cannot pass effectful callback `{}` (effects: {}) to `{}`",
                                            self.fn_name,
                                            cb_name,
                                            effects.join(", "),
                                            fname
                                        ),
                                        a.value.span,
                                        Some(format!("pass a pure callback or remove `pure` from `{}`", self.fn_name)),
                                    );
                                }
                            } else if let Some(cb_fn) = self.ctx.resolve_callback_fn_decl(
                                cb_name,
                                Some(&p.ty),
                                self.ctx.fn_state.cur_file_id,
                                a.value.span,
                            ) {
                                let cb_pure = self.ctx.fn_decl_is_pure(cb_name, &cb_fn);
                                if !cb_pure {
                                    let eff_desc = if cb_fn.effects.is_empty() {
                                        "impure".to_string()
                                    } else {
                                        cb_fn.effects.join(", ")
                                    };
                                    self.diag(
                                        "E0610",
                                        format!(
                                            "purity violation: `pure fn {}` cannot pass non-pure callback `{}` ({}) to `{}`",
                                            self.fn_name, cb_name, eff_desc, fname
                                        ),
                                        a.value.span,
                                        Some(format!(
                                            "mark `{}` as `pure fn` or remove `pure` from `{}`",
                                            cb_name, self.fn_name
                                        )),
                                    );
                                }
                            } else if lookup_builtin(cb_name).is_some_and(|b| !b.is_pure) {
                                self.diag(
                                    "E0610",
                                    format!(
                                        "purity violation: `pure fn {}` cannot pass impure builtin `{}` to `{}`",
                                        self.fn_name, cb_name, fname
                                    ),
                                    a.value.span,
                                    Some("remove `pure` or move I/O effects out of pure functions".into()),
                                );
                            }
                        }
                    }
                }
            } else if lookup_builtin(fname).is_some_and(|b| !b.is_pure) {
                self.diag(
                    "E0610",
                    format!("purity violation: `pure fn {}` cannot call impure builtin/syscall `{}`", self.fn_name, fname),
                    expr.span,
                    Some("remove `pure` or move I/O effects out of pure functions".into()),
                );
            }
        }
        if let Some(allowed_caps) = self.ctx.fn_state.cur_io_caps.clone() {
            self.ctx.check_call_io_caps(
                fname,
                Some(callee_expr),
                args,
                &self.enclosing_locals,
                &allowed_caps,
                self.fn_name,
                None,
                expr.span,
            );
        }
        if !is_local_fn
            && matches!(fname, "store_remove" | "store_clear" | "store_compact")
            && let Some(root) = args.first().and_then(|a| self.active_pinned_root(&a.value))
        {
            self.diag(
                "E0862",
                format!("cannot call structural mutation `{}` on pinned store `{}` inside `phase({})` block in `{}`", fname, root, root, self.fn_name),
                expr.span,
                Some("defer store removal/clearing until after the `phase(...)` block exits".into()),
            );
        }
        if self.no_heap && is_local_fn {
            let src = self.classify_no_heap_fn_source(callee_expr);
            self.check_no_heap_fn_source(&src, fname, None, expr.span);
        } else if self.no_heap && !is_local_fn {
            if let Some(target_fn) = self.ctx.defs.all_fns.get(fname).cloned() {
                if !self.ctx.defs.no_heap_fns.contains(fname) {
                    self.no_heap_err(
                        format!("callee `{}` is not annotated `@mem.no_heap`", fname),
                        expr.span,
                        Some(format!("annotate `{}` with `@mem.no_heap` to call it from a no-alloc hot path", fname)),
                    );
                } else {
                    // Fail-closed `@mem.no_heap` callback check across direct fn names, local
                    // aliases (`let cb = f; let g = cb;`), branches (`if`/`match`), and opaque fns.
                    let resolved_slots = resolve_call_args_best_effort(&target_fn.params, args);
                    for (p, opt_ra) in target_fn.params.iter().zip(resolved_slots.iter()) {
                        let Some(ra) = opt_ra else { continue; };
                        if !matches!(self.ctx.resolve_base_type(&p.ty), TypeExpr::Fn { .. }) {
                            continue;
                        }
                        let src = self.classify_no_heap_fn_source(&ra.arg.value);
                        self.check_no_heap_fn_source(&src, fname, Some(&p.ty), ra.arg.value.span);
                    }
                }
            } else if let Some(b) = lookup_builtin(fname) {
                let is_niche_some = fname == "Some"
                    && args.len() == 1
                    && self.ctx.is_niche_some_call_arg(expr, &args[0].value);
                if b.allocates && !is_niche_some {
                    self.no_heap_err(format!("`{}(...)` allocates on the heap", fname), expr.span, None);
                }
            } else if self.ctx.defs.enum_variants.contains_key(fname) {
                self.no_heap_err(format!("enum allocation `{}(...)`", fname), expr.span, None);
            } else if let Some((cdecl, _, _)) = self.ctx.defs.consts.get(fname)
                && matches!(self.ctx.resolve_base_type(&cdecl.ty), TypeExpr::Fn { .. })
            {
                self.no_heap_err(
                    format!(
                        "indirect call through global/const callable `{}` cannot be statically proved `@mem.no_heap`",
                        fname
                    ),
                    expr.span,
                    Some("call a `@mem.no_heap` function directly instead of invoking a global function value".into()),
                );
            }
        }
    }

    fn check_field_callee(
        &mut self,
        recv: &Expr,
        field: &str,
        callee: &Expr,
        expr: &Expr,
        args: &[CallArg],
    ) {
        if matches!(field, "remove" | "clear" | "compact" | "swap_remove" | "truncate" | "drain")
            && let Some(root) = self.active_pinned_root(recv)
        {
            self.diag(
                "E0862",
                format!("cannot call structural mutation `{}.{}(...)` inside `phase({})` block in `{}`", root, field, root, self.fn_name),
                expr.span,
                Some("structural removal/compaction is forbidden during an active `phase(...)` access window; perform it after exiting the block".into()),
            );
        }
        if let Some(allowed_caps) = self.ctx.fn_state.cur_io_caps.clone()
            && let Some(req_cap) = builtin_required_io_cap(field)
            && !allowed_caps.contains(req_cap)
        {
            self.diag(
                "E0860",
                format!(
                    "capability violation in `{}`: method `.{}()` requires `io[{}]`, but function declares `{}`",
                    self.fn_name, field, req_cap, format_io_caps(&allowed_caps)
                ),
                expr.span,
                Some(format!("add `{}` to the function's `/ io[...]` capability list", req_cap)),
            );
        }
        if self.no_heap
            && field == "Some"
            && args.len() == 1
            && matches!(&recv.kind, ExprKind::Ident(n) if n == "Option")
            && !self.ctx.is_niche_some_call_arg(expr, &args[0].value)
        {
            self.no_heap_err("`Option.Some(...)` allocates on the heap", expr.span, None);
        }
        if self.no_heap && field == "parse" {
            self.no_heap_err("`.parse(...)` allocates a Result/Record", expr.span, None);
        }
        if self.no_heap {
            let resolved_mc = self.ctx.acc.hir.method_calls.get(&expr.id).cloned();
            if resolved_mc.is_none() && self.is_callable_field_call(recv, field, callee) {
                let recv_desc = self
                    .ctx
                    .fn_state
                    .cur_expr_types
                    .get(&recv.id)
                    .or_else(|| self.ctx.acc.hir.expr_type(recv.id))
                    .map(|t| t.display_name())
                    .unwrap_or_else(|| "<record>".to_string());
                self.no_heap_err(
                    format!(
                        "indirect call through field `{}.{}` cannot be statically proved `@mem.no_heap`",
                        recv_desc, field
                    ),
                    expr.span,
                    Some(
                        "pass a `@mem.no_heap` function or effect-polymorphic `[effect E]` callback directly instead of invoking a callable field".into(),
                    ),
                );
                return;
            }
            let recv_ty = resolved_mc
                .as_ref()
                .map(|mc| mc.receiver_ty.clone())
                .or_else(|| {
                    self.ctx
                        .fn_state
                        .cur_expr_types
                        .get(&recv.id)
                        .or_else(|| self.ctx.acc.hir.expr_type(recv.id))
                        .cloned()
                });
            if let Some(ref rty) = recv_ty {
                let rbase = self.ctx.resolve_base_type(rty);
                let is_list = matches!(rbase, TypeExpr::Named { ref name, .. } if name == "List");
                let mut checked_list_comb = false;
                if is_list {
                    let cb_slot = match (field, args.len()) {
                        ("fold", 2) => Some(1usize),
                        ("any" | "all", 1) => Some(0usize),
                        _ => None,
                    };
                    if let Some(slot) = cb_slot
                        && let Some(cb_arg) = args.get(slot)
                    {
                        checked_list_comb = true;
                        let label = format!("{}.{}", rty.display_name(), field);
                        let src = self.classify_no_heap_fn_source(&cb_arg.value);
                        self.check_no_heap_fn_source(&src, &label, None, cb_arg.value.span);
                    }
                }
                if !checked_list_comb {
                    let is_assoc = resolved_mc.as_ref().is_some_and(|mc| !mc.has_self);
                    let mdecl_opt = if is_assoc {
                        let tname = type_head_name(&rbase);
                        self.ctx
                            .resolve_assoc_method_candidates(&tname, field)
                            .into_iter()
                            .find(|m| m.attrs.iter().any(|a| a.name == "mem.no_heap"))
                    } else {
                        self.ctx
                            .resolve_method_candidates(rty, field)
                            .into_iter()
                            .find(|m| m.attrs.iter().any(|a| a.name == "mem.no_heap"))
                    };
                    if let Some(mdecl) = mdecl_opt {
                        let explicit_params =
                            if !is_assoc && mdecl.params.first().is_some_and(|p| p.name == "self") {
                                &mdecl.params[1..]
                            } else {
                                &mdecl.params[..]
                            };
                        let resolved_slots = resolve_call_args_best_effort(explicit_params, args);
                        let label = format!("{}.{}", rty.display_name(), field);
                        for (p, opt_ra) in explicit_params.iter().zip(resolved_slots.iter()) {
                            let Some(ra) = opt_ra else { continue; };
                            if !matches!(self.ctx.resolve_base_type(&p.ty), TypeExpr::Fn { .. }) {
                                continue;
                            }
                            let src = self.classify_no_heap_fn_source(&ra.arg.value);
                            self.check_no_heap_fn_source(&src, &label, Some(&p.ty), ra.arg.value.span);
                        }
                    }
                }
            }
        }
    }

    #[inline(never)]
    fn visit_call_expr<'ast>(&mut self, expr: &'ast Expr, callee: &'ast Expr, args: &'ast [CallArg]) {
        self.in_non_escaping_hof_slot = false;
        let base_callee = match &callee.kind {
            ExprKind::GenericInst { expr: inner, .. } => inner.as_ref(),
            ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Str(_)
            | ExprKind::CStr(_) | ExprKind::ByteStr(_) | ExprKind::Ident(_)
            | ExprKind::Binary { .. } | ExprKind::Unary { .. } | ExprKind::Call { .. }
            | ExprKind::Field { .. } | ExprKind::TupleIndex { .. } | ExprKind::Index { .. }
            | ExprKind::Try(_) | ExprKind::Range { .. } | ExprKind::Lambda { .. }
            | ExprKind::RecordLit { .. } | ExprKind::RecordUpdate { .. }
            | ExprKind::Tuple(_) | ExprKind::List(_) | ExprKind::ArrayRepeat { .. }
            | ExprKind::Cast { .. } | ExprKind::TryCast { .. } | ExprKind::Unsafe(_)
            | ExprKind::Wrapping(_) | ExprKind::Comptime(_) | ExprKind::ComptimeIf { .. }
            | ExprKind::ComptimeFor { .. } | ExprKind::MacroCall { .. }
            | ExprKind::QuoteExpr(_) | ExprKind::QuoteItems(_) | ExprKind::QuoteMatchArms(_)
            | ExprKind::If { .. } | ExprKind::Match { .. } | ExprKind::MatchPred { .. }
            | ExprKind::Block(_) | ExprKind::Await(_) | ExprKind::Old(_)
            | ExprKind::Quantifier { .. } | ExprKind::UnitValue { .. } => callee,
        };
        let is_block_on = matches!(
            &base_callee.kind,
            ExprKind::Ident(s) if s == "block_on" || s == "async_task"
        );
        let mut non_esc_arg_idxs: BTreeSet<usize> = BTreeSet::new();
        let mut param_explicit_caps: BTreeMap<usize, BTreeSet<String>> = BTreeMap::new();
        match &base_callee.kind {
            ExprKind::Ident(fname) => {
                self.check_ident_callee(fname, base_callee, expr, args);
                if !self.enclosing_locals.contains(fname) {
                    if let Some(slots) = self.ctx.defs.non_escaping_hof_slots.get(fname) {
                        if let Some(fdecl) = self.ctx.defs.all_fns.get(fname) {
                            for (arg_i, a) in args.iter().enumerate() {
                                let p_idx = if let Some(ref k) = a.name {
                                    fdecl.params.iter().position(|p| p.name == *k)
                                } else {
                                    Some(arg_i)
                                };
                                if let Some(pi) = p_idx
                                    && slots.contains(&pi)
                                {
                                    non_esc_arg_idxs.insert(arg_i);
                                }
                            }
                        }
                    }
                    if let Some(fdecl) = self.ctx.defs.all_fns.get(fname) {
                        let eff_params = fdecl.effect_params();
                        for (arg_i, a) in args.iter().enumerate() {
                            let p_idx = if let Some(ref k) = a.name {
                                fdecl.params.iter().position(|p| p.name == *k)
                            } else {
                                Some(arg_i)
                            };
                            if let Some(pi) = p_idx
                                && let Some(p) = fdecl.params.get(pi)
                                && let TypeExpr::Fn { effects, .. } = self.ctx.resolve_base_type(&p.ty)
                                && !effects.is_empty()
                                && !effects.iter().any(|e| eff_params.contains(e))
                            {
                                let mut has_cap = false;
                                let mut caps = BTreeSet::new();
                                for eff in &effects {
                                    if eff == "io[]" {
                                        has_cap = true;
                                    } else if let Some(inner) = eff.strip_prefix("io[").and_then(|s| s.strip_suffix(']')) {
                                        has_cap = true;
                                        for c in inner.split(',').map(str::trim).filter(|c| !c.is_empty()) {
                                            caps.insert(c.to_string());
                                        }
                                    }
                                }
                                if has_cap {
                                    param_explicit_caps.insert(arg_i, caps);
                                }
                            }
                        }
                    }
                }
            }
            ExprKind::Field { target: recv, field } => {
                self.check_field_callee(recv, field, base_callee, expr, args);
                let recv_is_list = self
                    .ctx
                    .fn_state
                    .cur_expr_types
                    .get(&recv.id)
                    .or_else(|| self.ctx.acc.hir.expr_type(recv.id))
                    .is_some_and(|ty| {
                        matches!(
                            self.ctx.resolve_base_type(ty),
                            TypeExpr::Named { ref name, .. } if name == "List"
                        )
                    });
                if recv_is_list {
                    match (field.as_str(), args.len()) {
                        ("fold", 2) => {
                            non_esc_arg_idxs.insert(1);
                        }
                        ("any" | "all", 1) => {
                            non_esc_arg_idxs.insert(0);
                        }
                        _ => {}
                    }
                }
            }
            ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Str(_)
            | ExprKind::CStr(_) | ExprKind::ByteStr(_) | ExprKind::Binary { .. }
            | ExprKind::Unary { .. } | ExprKind::Call { .. } | ExprKind::GenericInst { .. }
            | ExprKind::TupleIndex { .. } | ExprKind::Index { .. } | ExprKind::Try(_)
            | ExprKind::Range { .. } | ExprKind::Lambda { .. } | ExprKind::RecordLit { .. }
            | ExprKind::RecordUpdate { .. } | ExprKind::Tuple(_) | ExprKind::List(_)
            | ExprKind::ArrayRepeat { .. } | ExprKind::Cast { .. } | ExprKind::TryCast { .. }
            | ExprKind::Unsafe(_) | ExprKind::Wrapping(_) | ExprKind::Comptime(_)
            | ExprKind::ComptimeIf { .. } | ExprKind::ComptimeFor { .. }
            | ExprKind::MacroCall { .. } | ExprKind::QuoteExpr(_) | ExprKind::QuoteItems(_)
            | ExprKind::QuoteMatchArms(_) | ExprKind::If { .. } | ExprKind::Match { .. }
            | ExprKind::MatchPred { .. } | ExprKind::Block(_) | ExprKind::Await(_)
            | ExprKind::Old(_) | ExprKind::Quantifier { .. } | ExprKind::UnitValue { .. } => {
                if self.no_heap {
                    let src = self.classify_no_heap_fn_source(base_callee);
                    self.check_no_heap_fn_source(&src, "<indirect call>", None, expr.span);
                }
            }
        }
        self.visit_expr(callee);
        let skip_const_str_arg = matches!(
            &base_callee.kind,
            ExprKind::Ident(n) if n == "raw_asm" || n == "offset_of" || n == "text_cstr_ptr"
        ) || matches!(
            &base_callee.kind,
            ExprKind::Field { target, field }
                if field == "offset_of"
                    && matches!(&target.kind, ExprKind::Field { field: tf, .. } if tf == "type")
        );
        let prev = self.inside_block_on;
        self.inside_block_on = prev || is_block_on;
        for (arg_i, a) in args.iter().enumerate() {
            if skip_const_str_arg && matches!(a.value.kind, ExprKind::Str(_)) {
                continue;
            }
            let prev_non_esc = self.in_non_escaping_hof_slot;
            self.in_non_escaping_hof_slot = non_esc_arg_idxs.contains(&arg_i);
            if let Some(exp_caps) = param_explicit_caps.get(&arg_i)
                && matches!(a.value.kind, ExprKind::Lambda { .. })
            {
                let prev_caps = self.ctx.fn_state.cur_io_caps.clone();
                let merged = match &prev_caps {
                    Some(cur) => cur.intersection(exp_caps).cloned().collect(),
                    None => exp_caps.clone(),
                };
                self.ctx.fn_state.cur_io_caps = Some(merged);
                self.visit_expr(&a.value);
                self.ctx.fn_state.cur_io_caps = prev_caps;
            } else {
                self.visit_expr(&a.value);
            }
            self.in_non_escaping_hof_slot = prev_non_esc;
        }
        self.inside_block_on = prev;
    }

    #[inline(never)]
    fn visit_match_expr<'ast>(&mut self, scrutinee: &'ast Expr, arms: &'ast [MatchArm]) {
        self.in_non_escaping_hof_slot = false;
        self.visit_expr(scrutinee);
        for arm in arms {
            let saved = self.enclosing_locals.clone();
            let saved_params = self.enclosing_params.clone();
            let saved_aliases = self.local_fn_aliases.clone();
            let mut bound_vec = Vec::new();
            for p in &arm.patterns {
                collect_pattern_bound_vars(p, &mut bound_vec);
            }
            for b in &bound_vec {
                self.enclosing_params.remove(b);
                self.local_fn_aliases.remove(b);
            }
            self.enclosing_locals.extend(bound_vec);
            if let Some(g) = &arm.guard {
                self.visit_expr(g);
            }
            self.visit_expr(&arm.body);
            self.enclosing_locals = saved;
            self.enclosing_params = saved_params;
            self.local_fn_aliases = saved_aliases;
        }
    }

    #[inline(never)]
    fn visit_lambda_expr<'ast>(&mut self, span: Span, params: &'ast [LambdaParam], body: &'ast Expr) {
        let in_non_esc = std::mem::replace(&mut self.in_non_escaping_hof_slot, false);
        if self.no_heap {
            let mut lam_bound = BTreeSet::new();
            for p in params {
                if p.name != "_" {
                    lam_bound.insert(p.name.clone());
                }
            }
            let mut free_idents = BTreeSet::new();
            collect_free_idents_expr(body, &lam_bound, &mut free_idents);
            let captures: Vec<String> = free_idents
                .into_iter()
                .filter(|id| self.enclosing_locals.contains(id))
                .collect();
            if !in_non_esc {
                self.no_heap_err(
                    "closure allocation",
                    span,
                    Some("non-specialized or escaping closures allocate on the heap; pass a non-capturing closure directly to a non-escaping higher-order function".into()),
                );
            } else if !captures.is_empty() {
                self.no_heap_err(
                    format!("capturing closure allocation (captures: {})", captures.join(", ")),
                    span,
                    Some("capturing closures are not permitted in `@mem.no_heap`; pass captured values explicitly as parameters".into()),
                );
            }
        }
        let saved_locals = self.enclosing_locals.clone();
        let saved_params = self.enclosing_params.clone();
        let saved_aliases = self.local_fn_aliases.clone();
        for p in params {
            if p.name != "_" {
                self.enclosing_locals.insert(p.name.clone());
                self.enclosing_params.remove(&p.name);
                self.local_fn_aliases.remove(&p.name);
            }
        }
        let (prev_async, prev_block_on) = (self.in_async, self.inside_block_on);
        self.in_async = false;
        self.inside_block_on = false;
        self.visit_expr(body);
        (self.in_async, self.inside_block_on) = (prev_async, prev_block_on);
        self.enclosing_locals = saved_locals;
        self.enclosing_params = saved_params;
        self.local_fn_aliases = saved_aliases;
    }
}

impl<'ast> AstVisitor<'ast> for EffectsVisitor<'_> {
    fn visit_type_expr(&mut self, _ty: &'ast TypeExpr) {}
    fn visit_pattern(&mut self, _pat: &'ast Pattern) {}

    fn visit_block(&mut self, blk: &'ast Block) {
        let saved_crit = self.ctx.fn_state.in_critical_section;
        let saved_locals = self.enclosing_locals.clone();
        let saved_params = self.enclosing_params.clone();
        let saved_aliases = self.local_fn_aliases.clone();
        let mut lock_depth = 0usize;
        for s in &blk.stmts {
            self.visit_stmt(s);
            if let Stmt::Expr { expr: e, .. } = s {
                if is_lock_acquire_expr(e) {
                    lock_depth += 1;
                    if self.ctx.fn_state.in_critical_section.is_none() {
                        self.ctx.fn_state.in_critical_section = Some("mutex lock");
                    }
                } else if is_lock_release_expr(e) {
                    lock_depth = lock_depth.saturating_sub(1);
                    if lock_depth == 0 {
                        self.ctx.fn_state.in_critical_section = saved_crit;
                    }
                }
            }
        }
        if let Some(t) = &blk.tail {
            self.visit_expr(t);
        }
        self.enclosing_locals = saved_locals;
        self.enclosing_params = saved_params;
        self.local_fn_aliases = saved_aliases;
        self.ctx.fn_state.in_critical_section = saved_crit;
    }

    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        match stmt {
            Stmt::Let { name, ty, value, is_mut, .. } => {
                let is_stack_pod_array_lit = ty.as_ref().is_some_and(|t| {
                    matches!(
                        self.ctx.resolve_base_type(t),
                        TypeExpr::Array { ref elem, .. } if self.ctx.is_pod_stack_type(elem, 0)
                    )
                }) && matches!(&value.kind, ExprKind::List(_));
                if is_stack_pod_array_lit {
                    if let ExprKind::List(elems) = &value.kind {
                        for e in elems {
                            self.visit_expr(e);
                        }
                    }
                } else {
                    self.visit_expr(value);
                }
                if name != "_" {
                    let alias_src = if !*is_mut {
                        let classified = self.classify_no_heap_fn_source(value);
                        if !matches!(classified, NoHeapFnSource::Unknown(_)) {
                            Some(classified)
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                    self.enclosing_locals.insert(name.clone());
                    self.enclosing_params.remove(name);
                    if let Some(src) = alias_src {
                        self.local_fn_aliases.insert(name.clone(), src);
                    } else {
                        self.local_fn_aliases.remove(name);
                    }
                }
            }
            Stmt::LetTuple { names, value, .. } => {
                self.visit_expr(value);
                for n in names {
                    if n != "_" {
                        self.enclosing_locals.insert(n.clone());
                        self.enclosing_params.remove(n);
                        self.local_fn_aliases.remove(n);
                    }
                }
            }
            Stmt::LetRecord { fields, value, .. } => {
                self.visit_expr(value);
                for (_, b, _) in fields {
                    if b != "_" {
                        self.enclosing_locals.insert(b.clone());
                        self.enclosing_params.remove(b);
                        self.local_fn_aliases.remove(b);
                    }
                }
            }
            Stmt::Assign { target, span, .. } => {
                if let Some(root) = expr_root_ident(target) {
                    self.local_fn_aliases.remove(root);
                }
                if let Some(root) = self.active_pinned_root(target) {
                    self.diag(
                        "E0862",
                        format!("cannot reassign or structurally mutate pinned store `{}` inside `phase({})` block in `{}`", root, root, self.fn_name),
                        *span,
                        Some("complete the `phase(...)` access block before reassigning or mutating the store handle".into()),
                    );
                }
                walk_stmt(self, stmt);
            }
            Stmt::Assert { cond, .. } => self.visit_expr(cond), // `proof` block is 0-byte erased
            Stmt::Phase { target, body, .. } => {
                let prev = self.ctx.fn_state.in_critical_section;
                self.ctx.fn_state.in_critical_section = Some("phase");
                self.ctx.fn_state.active_phases.push(target.clone());
                self.ctx.check_phase_escape(body, target, self.fn_name);
                self.visit_block(body);
                self.ctx.fn_state.active_phases.pop();
                self.ctx.fn_state.in_critical_section = prev;
            }
            Stmt::Ghost { .. } => {} // 0-byte erased before codegen
            Stmt::While { cond, body, .. } => {
                self.visit_expr(cond);
                self.visit_block(body);
            }
            Stmt::For { binding, iter, step, body, .. } => {
                self.visit_expr(iter);
                if let Some(s) = step {
                    self.visit_expr(s);
                }
                let saved = self.enclosing_locals.clone();
                let saved_params = self.enclosing_params.clone();
                let saved_aliases = self.local_fn_aliases.clone();
                match binding {
                    ForBinding::Ident(n) => {
                        if n != "_" {
                            self.enclosing_locals.insert(n.clone());
                            self.enclosing_params.remove(n);
                            self.local_fn_aliases.remove(n);
                        }
                    }
                    ForBinding::Tuple(ns) => {
                        for n in ns {
                            if n != "_" {
                                self.enclosing_locals.insert(n.clone());
                                self.enclosing_params.remove(n);
                                self.local_fn_aliases.remove(n);
                            }
                        }
                    }
                }
                self.visit_block(body);
                self.enclosing_locals = saved;
                self.enclosing_params = saved_params;
                self.local_fn_aliases = saved_aliases;
            }
            Stmt::Return { .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. }
            | Stmt::Defer { .. }
            | Stmt::Expr { .. } => walk_stmt(self, stmt),
        }
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        match &expr.kind {
            ExprKind::Await(inner) => {
                if let Some(crit) = self.ctx.fn_state.in_critical_section {
                    let (code, msg, note) = if crit == "phase" {
                        (
                            "E0861",
                            format!("cannot suspend with `await` inside `phase(...)` short access block in `{}`", self.fn_name),
                            "exit the `phase(...)` block before awaiting to preserve handle stability and prevent view invalidation",
                        )
                    } else {
                        (
                            "E0603",
                            format!("cannot suspend with `await` inside `{}` critical section in `{}`", crit, self.fn_name),
                            "release locks or complete `mutate` before awaiting to prevent deadlocks and broken invariants",
                        )
                    };
                    self.diag(code, msg, expr.span, Some(note.into()));
                }
                if self.in_pure {
                    self.diag(
                        "E0602",
                        format!("pure function `{}` cannot use `await`", self.fn_name),
                        expr.span,
                        Some("remove `pure` or move suspension to an `async fn`".into()),
                    );
                } else if !self.in_async {
                    self.diag(
                        "E0601",
                        format!("async effect violation: `await` used inside synchronous function `{}`", self.fn_name),
                        expr.span,
                        Some("mark the enclosing function `async fn` or drive futures via `block_on(...)`".into()),
                    );
                }
                let prev = self.inside_block_on;
                self.inside_block_on = true;
                self.visit_expr(inner);
                self.inside_block_on = prev;
            }
            ExprKind::RecordLit { name, fields, .. } => {
                self.visit_record_construct(name, None, fields, expr.span);
            }
            ExprKind::RecordUpdate { name, base, fields, .. } => {
                self.visit_record_construct(name, Some(base), fields, expr.span);
            }
            ExprKind::List(_) => {
                if self.no_heap {
                    self.no_heap_err(
                        "heap list allocation",
                        expr.span,
                        Some("avoid dynamic `List` literals inside `@mem.no_heap` functions".into()),
                    );
                }
                walk_expr(self, expr);
            }
            ExprKind::Str(_) => {
                if self.no_heap {
                    self.no_heap_err(
                        "heap Text allocation",
                        expr.span,
                        Some("avoid dynamic `Text` allocations inside `@mem.no_heap` functions".into()),
                    );
                }
            }
            ExprKind::Call { callee, args } => {
                self.visit_call_expr(expr, callee, args);
            }
            ExprKind::Binary { op, .. } => {
                if self.no_heap && matches!(op, BinOp::Concat) {
                    self.no_heap_err("string concatenation `++` allocates on the heap", expr.span, None);
                }
                walk_expr(self, expr);
            }
            ExprKind::Tuple(_) => {
                if self.no_heap {
                    self.no_heap_err(
                        "heap tuple allocation",
                        expr.span,
                        Some("avoid tuple allocations inside `@mem.no_heap` functions".into()),
                    );
                }
                walk_expr(self, expr);
            }
            ExprKind::Match { scrutinee, arms } => {
                self.visit_match_expr(scrutinee, arms);
            }
            ExprKind::Lambda { params, body, .. } => {
                self.visit_lambda_expr(expr.span, params, body);
            }
            ExprKind::Comptime(b) => {
                let prev = self.no_heap;
                self.no_heap = false;
                self.visit_block(b);
                self.no_heap = prev;
            }
            ExprKind::ComptimeIf { cond, then_block, else_branch } => {
                let prev = self.no_heap;
                self.no_heap = false;
                self.visit_expr(cond);
                self.no_heap = prev;
                self.visit_block(then_block);
                if let Some(eb) = else_branch {
                    self.visit_expr(eb);
                }
            }
            ExprKind::ComptimeFor { iter, body, .. } => {
                let prev = self.no_heap;
                self.no_heap = false;
                self.visit_expr(iter);
                self.no_heap = prev;
                self.visit_block(body);
            }
            ExprKind::QuoteExpr(_) | ExprKind::QuoteItems(_) | ExprKind::QuoteMatchArms(_) => {}
            ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::CStr(_)
            | ExprKind::ByteStr(_)
            | ExprKind::Ident(_)
            | ExprKind::Unary { .. }
            | ExprKind::GenericInst { .. }
            | ExprKind::Field { .. }
            | ExprKind::TupleIndex { .. }
            | ExprKind::Index { .. }
            | ExprKind::Try(_)
            | ExprKind::Range { .. }
            | ExprKind::ArrayRepeat { .. }
            | ExprKind::Cast { .. }
            | ExprKind::TryCast { .. }
            | ExprKind::Unsafe(_)
            | ExprKind::Wrapping(_)
            | ExprKind::MacroCall { .. }
            | ExprKind::If { .. }
            | ExprKind::MatchPred { .. }
            | ExprKind::Block(_)
            | ExprKind::Old(_)
            | ExprKind::Quantifier { .. }
            | ExprKind::UnitValue { .. } => {
                self.in_non_escaping_hof_slot = false;
                walk_expr(self, expr);
            }
        }
    }
}
