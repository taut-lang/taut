use super::*;

impl CheckerCtx {
    /// Propagates the resolved integer `ScalarKind` (and `UInt64` marker) from `src` or `ty_opt`
    /// onto an SSA-renamed or snapshot variable `dst` so width-sensitive SMT ops (`<<`, `>>`, `~`)
    /// retain exact scalar width across SSA renames, loops, and `old(...)` snapshots.
    pub(super) fn propagate_int_var_kind(
        &mut self,
        dst: &str,
        src: &str,
        ty_opt: Option<&TypeExpr>,
    ) {
        if let Some(sk) = ty_opt
            .and_then(|t| self.scalar_kind_of_ty(t))
            .filter(|sk| sk.is_int())
            .or_else(|| self.fn_state.cur_int_var_kinds.get(src).copied())
        {
            self.fn_state.cur_int_var_kinds.insert(dst.to_string(), sk);
            if sk == ScalarKind::U64 {
                self.fn_state.cur_uint64_vars.insert(dst.to_string());
            }
        }
    }

    pub(crate) fn resolve_base_type(&self, ty: &TypeExpr) -> TypeExpr {
        if let TypeExpr::Named { name, args, version, span } = ty {
            if args.is_empty() {
                if let Some((head, assoc)) = name.split_once('.') {
                    if let Some((impl_tps, resolved)) =
                        self.defs.type_assoc_types.get(&(head.to_string(), assoc.to_string()))
                    {
                        if impl_tps.is_empty() {
                            return self.resolve_base_type(resolved);
                        }
                    }
                }
            }
            if let Some(alias) = self.defs.type_aliases.get(name) {
                if !alias.is_distinct {
                    let instantiated = instantiate_alias_base(alias, args);
                    return self.resolve_base_type(&instantiated);
                }
            }
            if let Some(rec) = self.defs.records.get(name) {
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
                        .map(|tp| {
                            bindings
                                .get(tp)
                                .map(|t| self.resolve_base_type(t))
                                .unwrap_or_else(|| named_ty("Any"))
                        })
                        .collect();
                    return TypeExpr::Named {
                        name: name.clone(),
                        version: version.clone(),
                        args: filled,
                        span: *span,
                    };
                }
            }
            if let Some(en) = self.defs.enums.get(name) {
                if !en.type_params.is_empty()
                    && (args.len() < en.type_params.len()
                        || args.iter().any(|a| a.as_named_arg().is_some()))
                {
                    let (bindings, _) = resolve_type_args(
                        &en.type_params,
                        &en.type_param_defaults,
                        None,
                        args,
                    );
                    let filled: Vec<TypeExpr> = en
                        .type_params
                        .iter()
                        .map(|tp| {
                            bindings
                                .get(tp)
                                .map(|t| self.resolve_base_type(t))
                                .unwrap_or_else(|| named_ty("Any"))
                        })
                        .collect();
                    return TypeExpr::Named {
                        name: name.clone(),
                        version: version.clone(),
                        args: filled,
                        span: *span,
                    };
                }
            }
        }
        ty.clone()
    }

    // Raw kernels currently share a 32-bit floating-point shader ABI across all exporters.
    pub(super) fn kernel_type_uses_scalar(&self, ty: &TypeExpr, kind: ScalarKind, records: &mut BTreeSet<String>) -> bool {
        match self.resolve_base_type(ty) {
            TypeExpr::Named { name, args, .. } => {
                if ScalarKind::from_name(&name) == Some(kind) {
                    return true;
                }
                if let Some(record) = self.defs.records.get(&name) {
                    if !records.insert(name.clone()) {
                        return args.iter().any(|arg| self.kernel_type_uses_scalar(arg, kind, records));
                    }
                    let (bindings, _) = resolve_type_args(
                        &record.type_params, &record.type_param_defaults, None, &args,
                    );
                    let contains = record.fields.iter().any(|field| {
                        self.kernel_type_uses_scalar(&instantiate_type_expr(&field.ty, &bindings), kind, records)
                    });
                    records.remove(&name);
                    contains
                } else {
                    args.iter().any(|arg| self.kernel_type_uses_scalar(arg, kind, records))
                }
            }
            TypeExpr::Array { elem, .. } => self.kernel_type_uses_scalar(&elem, kind, records),
            TypeExpr::Tuple(parts, _) | TypeExpr::Dyn { args: parts, .. } =>
                parts.iter().any(|part| self.kernel_type_uses_scalar(part, kind, records)),
            TypeExpr::Fn { params, ret, .. } =>
                params.iter().any(|p| self.kernel_type_uses_scalar(p, kind, records)) ||
                    ret.as_ref().is_some_and(|r| self.kernel_type_uses_scalar(r, kind, records)),
        }
    }

    pub(super) fn check_kernel_precision(&mut self, kernel: &FnDecl, ty: &TypeExpr, span: Span) {
        if self.kernel_type_uses_scalar(ty, ScalarKind::BF16, &mut BTreeSet::new()) {
            self.acc.bf16_shader_items.insert(kernel.name.clone());
        }
        if self.kernel_type_uses_scalar(ty, ScalarKind::F64, &mut BTreeSet::new()) {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0844".into(),
                message: format!("portable @gpu.kernel cannot preserve Float64 precision in `{}`", ty.display_name()),
                notes: vec!["use Float32 operands for a single-precision kernel, or perform the Float64 operation on the host".into()],
                span,
                counterexample: BTreeMap::new(),
            });
        }
    }

    /// Unwraps ALL type aliases — BOTH transparent AND `@distinct` (`D-54`) — down to the
    /// underlying runtime representation type (used for `@static_global`, `@mem.no_cow`,
    /// `@gpu.struct`, C-ABI layout, and L0/L1 underlying scalar reasoning).
    pub(crate) fn resolve_repr_type(&self, ty: &TypeExpr) -> TypeExpr {
        let mut cur = self.resolve_base_type(ty);
        for _ in 0..8 {
            if let TypeExpr::Named { name, args, .. } = &cur
                && let Some(alias) = self.defs.type_aliases.get(name)
            {
                let instantiated = instantiate_alias_base(alias, args);
                cur = self.resolve_base_type(&instantiated);
                continue;
            }
            break;
        }
        cur
    }

    pub(super) fn target_int_domain(&self, name: &str) -> Option<taut_prove::IntRangeDomain> {
        taut_prove::IntRangeDomain::from_scalar_name(
            name,
            taut_prove::IntRangeDomain::VALUE_PTR_WIDTH_BITS,
        )
    }

    pub(super) fn target_scalar_kind(&self, name: &str) -> Option<ScalarKind> {
        if let Some(ir) = self.target_int_domain(name) {
            return Some(ir.to_scalar_kind());
        }
        ScalarKind::from_name(name)
    }

    pub(crate) fn repr_scalar_kind_of_ty(&self, ty: &TypeExpr) -> Option<ScalarKind> {
        match self.resolve_repr_type(ty) {
            TypeExpr::Named { ref name, .. } => self.target_scalar_kind(name),
            _ => None,
        }
    }

    pub(super) fn container_elem_scalar_kind(&self, ty: &TypeExpr) -> Option<ScalarKind> {
        match self.resolve_base_type(ty) {
            TypeExpr::Array { elem, .. } => self.repr_scalar_kind_of_ty(&elem).filter(|sk| sk.is_int()),
            TypeExpr::Named { name, args, .. } => {
                if matches!(name.as_str(), "List" | "Span" | "MutSpan") && args.len() == 1 {
                    self.repr_scalar_kind_of_ty(&args[0]).filter(|sk| sk.is_int())
                } else if matches!(name.as_str(), "Bytes" | "BytesSlice") && args.is_empty() {
                    Some(ScalarKind::U8)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    pub(super) fn copy_elem_int_kind(&mut self, dst: &str, src: &str) {
        if let Some(&esk) = self.fn_state.cur_elem_int_kinds.get(src) {
            self.fn_state.cur_elem_int_kinds.insert(dst.to_string(), esk);
        }
    }

    pub(super) fn clear_var_and_field_kinds(&mut self, name: &str) {
        let dot_pfx = format!("{}.", name);
        self.fn_state.cur_int_var_kinds.remove(name);
        self.fn_state
            .cur_int_var_kinds
            .retain(|k, _| !k.starts_with(&dot_pfx));
        self.fn_state.cur_elem_int_kinds.remove(name);
        self.fn_state
            .cur_elem_int_kinds
            .retain(|k, _| !k.starts_with(&dot_pfx));
    }

    pub(super) fn snapshot_lexical_kind_maps(
        &self,
    ) -> (BTreeMap<String, ScalarKind>, BTreeMap<String, ScalarKind>) {
        (
            self.fn_state.cur_int_var_kinds.clone(),
            self.fn_state.cur_elem_int_kinds.clone(),
        )
    }

    pub(super) fn restore_lexical_kind_maps(
        &mut self,
        saved: (BTreeMap<String, ScalarKind>, BTreeMap<String, ScalarKind>),
        preserve_non_shadowed_user_keys: bool,
    ) {
        let (saved_int, saved_elem) = saved;
        let merge_back = |cur: &BTreeMap<String, ScalarKind>,
                          mut base: BTreeMap<String, ScalarKind>| {
            for (k, &v) in cur {
                if !base.contains_key(k)
                    && (preserve_non_shadowed_user_keys
                        || k.starts_with("__")
                        || k.starts_with("old__"))
                {
                    base.insert(k.clone(), v);
                }
            }
            base
        };
        self.fn_state.cur_int_var_kinds = merge_back(&self.fn_state.cur_int_var_kinds, saved_int);
        self.fn_state.cur_elem_int_kinds = merge_back(&self.fn_state.cur_elem_int_kinds, saved_elem);
    }

    pub(crate) fn is_repr_int_ty(&self, ty: &TypeExpr) -> bool {
        self.repr_scalar_kind_of_ty(ty).is_some_and(|k| k.is_int())
    }

    pub(super) fn scalar_kind_of_name(&self, name: &str) -> Option<ScalarKind> {
        if let Some(sk) = self.target_scalar_kind(name) {
            return Some(sk);
        }
        if let Some(alias) = self.defs.type_aliases.get(name) {
            if !alias.is_distinct {
                if let TypeExpr::Named { name: base, .. } = self.resolve_base_type(&alias.base) {
                    return self.target_scalar_kind(&base);
                }
            }
        }
        None
    }

    pub(crate) fn scalar_kind_of_ty(&self, ty: &TypeExpr) -> Option<ScalarKind> {
        match self.resolve_base_type(ty) {
            TypeExpr::Named { ref name, .. } => self.target_scalar_kind(name),
            _ => None,
        }
    }

    pub(super) fn is_int_type_name(&self, name: &str) -> bool {
        self.scalar_kind_of_name(name).is_some_and(|k| k.is_int())
    }

    pub(super) fn is_float_type_name(&self, name: &str) -> bool {
        self.scalar_kind_of_name(name).is_some_and(|k| k.is_float())
    }

    pub(crate) fn is_float_ty(&self, ty: &TypeExpr) -> bool {
        matches!(
            self.resolve_base_type(ty),
            TypeExpr::Named { ref name, .. } if self.is_float_type_name(name)
        )
    }

    pub(super) fn is_int_ty(&self, ty: &TypeExpr) -> bool {
        matches!(
            self.resolve_base_type(ty),
            TypeExpr::Named { ref name, .. } if self.is_int_type_name(name)
        )
    }

    pub(crate) fn is_bool_ty(&self, ty: &TypeExpr) -> bool {
        matches!(
            self.resolve_base_type(ty),
            TypeExpr::Named { ref name, args, .. } if name == "Bool" && args.is_empty()
        )
    }

    pub(crate) fn float_sort_of_ty(&self, ty: &TypeExpr) -> Option<crate::smt::SmtSort> {
        match self.scalar_kind_of_ty(ty) {
            Some(ScalarKind::F32) => Some(crate::smt::SmtSort::Float32),
            Some(k) if k.is_float() => Some(crate::smt::SmtSort::Float64),
            _ => None,
        }
    }

    pub(crate) fn declare_query_vars(&self, q: &mut SmtQuery, smt_int_vars: &BTreeSet<String>) {
        for (av, ename) in &self.fn_state.cur_adt_vars {
            if av == "_" {
                continue;
            }
            q.declare_adt(av.clone(), ename.clone());
        }
        for (vn, tn) in &self.fn_state.cur_var_type_names {
            if vn != "_" {
                q.declare_var_type_name(vn.clone(), tn.clone());
            }
        }
        for v in smt_int_vars {
            if v == "_"
                || self.fn_state.cur_adt_vars.contains_key(v)
                || self.fn_state.cur_float_sorts.contains_key(v)
                || self.fn_state.cur_bool_vars.contains(v)
                || self.fn_state.cur_ghost_view_sorts.contains_key(v)
            {
                continue;
            }
            q.declare_int(v.clone());
            if let Some(&sk) = self.fn_state.cur_int_var_kinds.get(v) {
                q.set_int_var_kind(v.clone(), sk);
            } else if self.fn_state.cur_uint64_vars.contains(v) {
                q.mark_uint64_var(v.clone());
            }
        }
        for (ev, &esk) in &self.fn_state.cur_elem_int_kinds {
            if ev != "_" {
                q.set_elem_int_kind(ev.clone(), esk);
            }
        }
        for (fv, &sort) in &self.fn_state.cur_float_sorts {
            if fv == "_" {
                continue;
            }
            match sort {
                crate::smt::SmtSort::Float32 => q.declare_f32(fv.clone()),
                crate::smt::SmtSort::Float64 => q.declare_f64(fv.clone()),
                _ => q.declare_real(fv.clone()),
            }
        }
        for bv in &self.fn_state.cur_bool_vars {
            if bv == "_" {
                continue;
            }
            q.declare_bool(bv.clone());
        }
        for (gv, &sort) in &self.fn_state.cur_ghost_view_sorts {
            if gv == "_" {
                continue;
            }
            match sort {
                crate::smt::SmtSort::IntSeq => q.declare_int_seq(gv.clone()),
                crate::smt::SmtSort::IntArray => q.declare_int_array(gv.clone()),
                crate::smt::SmtSort::IntSet => q.declare_int_set(gv.clone()),
                crate::smt::SmtSort::IntMultiset => q.declare_int_multiset(gv.clone()),
                crate::smt::SmtSort::OptionInt => q.declare_option_int(gv.clone()),
                crate::smt::SmtSort::ResultInt => q.declare_result_int(gv.clone()),
                _ => {}
            }
        }
    }

    pub(crate) fn ghost_view_sort_of_ty(&self, ty: &TypeExpr) -> Option<crate::smt::SmtSort> {
        let base = self.resolve_base_type(ty);
        if let TypeExpr::Named { name, args, .. } = base {
            return match name.as_str() {
                "GhostSeq" => Some(crate::smt::SmtSort::IntSeq),
                "GhostMap" => Some(crate::smt::SmtSort::IntArray),
                "GhostSet" => Some(crate::smt::SmtSort::IntSet),
                "GhostMultiset" => Some(crate::smt::SmtSort::IntMultiset),
                "Option" if args.len() == 1 && self.is_int_ty(&args[0]) => {
                    Some(crate::smt::SmtSort::OptionInt)
                }
                "Result"
                    if args.len() == 2
                        && self.is_int_ty(&args[0])
                        && self.is_int_ty(&args[1]) =>
                {
                    Some(crate::smt::SmtSort::ResultInt)
                }
                _ => None,
            };
        }
        None
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_wrapping_block(
        &mut self,
        blk: &Block,
        cur_fn: &FnDecl,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &BTreeMap<String, TypeExpr>,
        mutable_vars: &BTreeSet<String>,
        active_mutate: &Option<String>,
        saw_return: &mut bool,
    ) {
        let prev = self.fn_state.in_wrapping;
        self.fn_state.in_wrapping = true;
        let mut w_vars = var_types.clone();
        let mut w_mut = mutable_vars.clone();
        let mut m = active_mutate.clone();
        let _ = self.check_block(
            blk,
            cur_fn,
            env,
            smt_int_vars,
            smt_premises,
            &mut w_vars,
            &mut w_mut,
            &mut m,
            saw_return,
        );
        self.fn_state.in_wrapping = prev;
    }

    #[inline(never)]
    pub(super) fn wrap_smt_rhs(&self, rhs: &Expr, span: Span) -> Expr {
        if self.fn_state.in_wrapping {
            Expr {
                kind: ExprKind::Wrapping(Block {
                    stmts: Vec::new(),
                    tail: Some(Box::new(rhs.clone())),
                    span,
                }),
                span,
                id: Default::default(),
            }
        } else {
            rhs.clone()
        }
    }

    #[inline(never)]
    pub(super) fn check_bitfield_raw_arity(&mut self, args: &[CallArg], span: Span) {
        if !args.is_empty() {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0202".into(),
                message: "bitfield `.raw()` expects 0 arguments".into(),
                span,
                notes: vec![],
                counterexample: BTreeMap::new(),
            });
        }
    }

    pub(crate) fn make_bind_eq(lhs: String, rhs: Expr, span: Span) -> Expr {
        Expr {
            kind: ExprKind::Call {
                callee: Box::new(Expr {
                    kind: ExprKind::Ident("__smt_bind_eq".into()),
                    span,
                 id: Default::default() }),
                args: vec![
                    CallArg {
                        name: None,
                        value: Expr {
                            kind: ExprKind::Ident(lhs),
                            span,
                         id: Default::default() },
                    },
                    CallArg {
                        name: None,
                        value: rhs,
                    },
                ],
            },
            span,
         id: Default::default() }
    }

    pub(super) fn collect_bounded_floats_for_expr(
        &self,
        expr: &Expr,
        env: &L0Env,
    ) -> Option<BTreeMap<String, (f64, f64, crate::smt::SmtSort)>> {
        let mut needed = BTreeSet::new();
        collect_expr_float_refs(expr, &mut needed);
        let mut bounds = BTreeMap::new();
        for name in needed {
            let Some(&sort) = self.fn_state.cur_float_sorts.get(&name) else {
                continue;
            };
            let Some((lo, hi)) = env.floats.get(&name).copied() else {
                return None;
            };
            if !lo.is_finite() || !hi.is_finite() || lo > hi {
                return None;
            }
            bounds.insert(name, (lo, hi, sort));
        }
        if bounds.is_empty() {
            None
        } else {
            Some(bounds)
        }
    }

    pub(crate) fn expr_smt_encodable(&self, expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Int(_)
            | ExprKind::UnitValue { .. }
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Ident(_) => true,
            ExprKind::Old(inner) => self.expr_smt_encodable(inner),
            ExprKind::Field { target, .. } | ExprKind::TupleIndex { target, .. } => {
                expr_simple_path(target).is_some()
            }
            ExprKind::Index { target, index } => {
                expr_simple_path(target).is_some() && self.expr_smt_encodable(index)
            }
            ExprKind::Quantifier { lo, hi, body, .. } => {
                self.expr_smt_encodable(lo)
                    && self.expr_smt_encodable(hi)
                    && self.expr_smt_encodable(body)
            }
            ExprKind::Unary { expr: inner, .. } => self.expr_smt_encodable(inner),
            ExprKind::MatchPred { scrutinee, .. } => self.expr_smt_encodable(scrutinee),
            ExprKind::Cast { expr: inner, ty, .. } => {
                let base = self.resolve_base_type(ty);
                let supported = matches!(
                    &base,
                    TypeExpr::Named { name, args, .. }
                        if args.is_empty()
                            && ScalarKind::from_name(name)
                                .is_some_and(|sk| !matches!(sk, ScalarKind::F16 | ScalarKind::BF16))
                );
                supported && self.expr_smt_encodable(inner)
            }
            ExprKind::Binary { op, left, right } => {
                !matches!(op, BinOp::Concat)
                    && self.expr_smt_encodable(left)
                    && self.expr_smt_encodable(right)
            }
            ExprKind::Block(b) | ExprKind::Wrapping(b) => {
                b.stmts.is_empty() && b.tail.as_deref().is_some_and(|t| self.expr_smt_encodable(t))
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch: Some(eb),
            } => {
                then_block.stmts.is_empty()
                    && self.expr_smt_encodable(cond)
                    && then_block
                        .tail
                        .as_deref()
                        .is_some_and(|t| self.expr_smt_encodable(t))
                    && self.expr_smt_encodable(eb)
            }
            ExprKind::RecordLit { name, fields, .. } => {
                self.defs.bitfields.contains_key(name)
                    && fields.iter().all(|(_, e)| self.expr_smt_encodable(e))
            }
            ExprKind::Call { callee, args } => {
                if let ExprKind::Field { target, field } = &callee.kind {
                    if (field == "raw" || field == "tag") && args.is_empty() && self.expr_smt_encodable(target) {
                        return true;
                    }
                    if field == "from_raw"
                        && args.len() == 1
                        && matches!(&target.kind, ExprKind::Ident(tn) if self.defs.bitfields.contains_key(tn))
                        && self.expr_smt_encodable(&args[0].value)
                    {
                        return true;
                    }
                    if matches!(field.as_str(), "from" | "new")
                        && args.len() == 1
                        && self
                            .resolve_distinct_ctor_target(target, field, &BTreeMap::new())
                            .is_some()
                        && self.expr_smt_encodable(&args[0].value)
                    {
                        return true;
                    }
                    if matches!(field.as_str(), "len" | "byte_len" | "is_empty")
                        && args.is_empty()
                        && (expr_simple_path(target).is_some()
                            || matches!(&target.kind, ExprKind::List(_) | ExprKind::Str(_))
                            || self.bytes_expr_smt_encodable(target))
                    {
                        return true;
                    }
                    if matches!(
                        field.as_str(),
                        "read_u16_le"
                            | "read_u16_be"
                            | "read_u32_le"
                            | "read_u32_be"
                            | "read_u64_le"
                            | "read_u64_be"
                    ) && args.len() == 1
                        && self.bytes_expr_smt_encodable(target)
                        && self.expr_smt_encodable(&args[0].value)
                    {
                        return true;
                    }
                }
                if let ExprKind::Field { target, field } = &callee.kind {
                    let is_gv_ctor = field == "empty"
                        && args.is_empty()
                        && match &target.kind {
                            ExprKind::Ident(n) => matches!(
                                n.as_str(),
                                "GhostSeq" | "GhostMap" | "GhostSet" | "GhostMultiset"
                            ),
                            ExprKind::GenericInst { expr, .. } => matches!(
                                &expr.kind,
                                ExprKind::Ident(n)
                                    if matches!(
                                        n.as_str(),
                                        "GhostSeq" | "GhostMap" | "GhostSet" | "GhostMultiset"
                                    )
                            ),
                            _ => false,
                        };
                    if is_gv_ctor {
                        return true;
                    }
                    if matches!(
                        (field.as_str(), args.len()),
                        ("push", 1)
                            | ("get", 1)
                            | ("set", 2)
                            | ("concat", 1)
                            | ("slice", 2)
                            | ("insert", 1 | 2)
                            | ("remove", 1)
                            | ("contains", 1)
                            | ("union", 1)
                            | ("intersect", 1)
                            | ("subset", 1)
                            | ("count", 1)
                    ) && self.expr_smt_encodable(target)
                        && args.iter().all(|a| self.expr_smt_encodable(&a.value))
                    {
                        return true;
                    }
                }
                if let ExprKind::Field { target, field } = &callee.kind {
                    if let Some(tpath) = expr_simple_path(target) {
                        let short_ok = tpath.rsplit_once('.').is_some_and(|(prefix, short)| {
                            !self.smt.adt_registry.enums.contains_key(prefix)
                                && self.smt.adt_registry.lookup_qualified(prefix, short).is_none()
                                && !prefix
                                    .split('.')
                                    .any(|seg| seg.starts_with(|c: char| c.is_ascii_uppercase()))
                                && self.smt.smt_pure_methods.contains_key(&(short.to_string(), field.clone()))
                        });
                        if (self.smt.smt_pure_methods.contains_key(&(tpath.clone(), field.clone()))
                            || short_ok)
                            && args.iter().all(|a| self.expr_smt_encodable(&a.value))
                        {
                            return true;
                        }
                    }
                    if self.smt.smt_pure_method_names.contains(field)
                        && self.expr_smt_encodable(target)
                        && args.iter().all(|a| self.expr_smt_encodable(&a.value))
                    {
                        return true;
                    }
                    if let ExprKind::Ident(ename) = &target.kind {
                        if self.smt.adt_registry.lookup_qualified(ename, field).is_some()
                            && args.iter().all(|a| self.expr_smt_encodable(&a.value))
                        {
                            return true;
                        }
                    }
                }
                let ExprKind::Ident(fname) = &callee.kind else {
                    return false;
                };
                if (fname == "len" || fname == "bytes_len")
                    && args.len() == 1
                    && (expr_simple_path(&args[0].value).is_some()
                        || self.bytes_expr_smt_encodable(&args[0].value))
                {
                    return true;
                }
                if matches!(
                    fname.as_str(),
                    "bytes_read_u16_le"
                        | "bytes_read_u16_be"
                        | "bytes_read_u32_le"
                        | "bytes_read_u32_be"
                        | "bytes_read_u64_le"
                        | "bytes_read_u64_be"
                        | "bytes_get"
                ) && args.len() == 2
                    && self.bytes_expr_smt_encodable(&args[0].value)
                    && self.expr_smt_encodable(&args[1].value)
                {
                    return true;
                }
                if matches!(
                    fname.as_str(),
                    "bytes_write_u16_le"
                        | "bytes_write_u16_be"
                        | "bytes_write_u32_le"
                        | "bytes_write_u32_be"
                        | "bytes_write_u64_le"
                        | "bytes_write_u64_be"
                        | "bytes_set"
                ) && args.len() == 3
                    && self.bytes_expr_smt_encodable(&args[0].value)
                    && self.expr_smt_encodable(&args[1].value)
                    && self.expr_smt_encodable(&args[2].value)
                {
                    return true;
                }
                (self.smt.smt_pure_fns.contains_key(fname)
                    || self.smt.smt_pure_overloads.contains_key(fname)
                    || self.smt.adt_registry.lookup_variant(fname).is_some())
                    && args.iter().all(|a| self.expr_smt_encodable(&a.value))
            }
            _ => false,
        }
    }

    pub(super) fn bytes_expr_smt_encodable(&self, expr: &Expr) -> bool {
        if expr_simple_path(expr).is_some() {
            return true;
        }
        if let ExprKind::Call { callee, args } = &expr.kind
            && let ExprKind::Ident(fname) = &callee.kind
        {
            if matches!(
                fname.as_str(),
                "bytes_write_u16_le"
                    | "bytes_write_u16_be"
                    | "bytes_write_u32_le"
                    | "bytes_write_u32_be"
                    | "bytes_write_u64_le"
                    | "bytes_write_u64_be"
                    | "bytes_set"
            ) && args.len() == 3
            {
                return self.bytes_expr_smt_encodable(&args[0].value)
                    && self.expr_smt_encodable(&args[1].value)
                    && self.expr_smt_encodable(&args[2].value);
            }
            if fname == "bytes_filled" && args.len() == 2 {
                return self.expr_smt_encodable(&args[0].value)
                    && self.expr_smt_encodable(&args[1].value);
            }
        }
        false
    }

    pub(super) fn is_in_same_rec_cycle(&self, callee: &FnDecl) -> bool {
        if self.fn_state.cur_fn_span == Some(callee.span) {
            return true;
        }
        // An impl method sharing a bare name with a free wrapper function (e.g. `GradTensor.relu`
        // called from `pub fn relu(x GradTensor)`) is a distinct declaration, not recursion.
        if callee.params.first().is_some_and(|p| p.name == "self") {
            return false;
        }
        let Some(caller) = self.fn_state.cur_fn_name.as_deref() else {
            return false;
        };
        match (
            self.defs.recursive_sccs.get(caller),
            self.defs.recursive_sccs.get(&callee.name),
        ) {
            (Some(a), Some(b)) => a == b,
            _ => false,
        }
    }

    pub(super) fn is_strict_adt_subterm(&self, candidate: &str, ancestor: &str) -> bool {
        let mut cur = candidate;
        for _ in 0..32 {
            let Some(parent) = self.fn_state.cur_adt_subterms.get(cur) else {
                return false;
            };
            if parent == ancestor {
                return true;
            }
            cur = parent.as_str();
        }
        false
    }
}

/// Computes strongly connected components of the direct function call graph (Tarjan's algorithm)
/// and returns only functions participating in a cycle (direct self-recursion or mutual recursion).
pub(super) fn compute_recursive_fn_sccs(
    program: &Program,
    fn_names: &BTreeSet<String>,
) -> BTreeMap<String, usize> {
    let mut adj: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for item in &program.items {
        let Item::Fn(f) = item else { continue };
        if adj.contains_key(&f.name) {
            continue;
        }
        let mut callees = BTreeSet::new();
        collect_direct_callees_block(&f.body, &mut callees);
        callees.retain(|c| fn_names.contains(c));
        adj.insert(f.name.clone(), callees);
    }

    struct Tarjan<'a> {
        adj: &'a BTreeMap<String, BTreeSet<String>>,
        index: usize,
        indices: BTreeMap<String, usize>,
        lowlink: BTreeMap<String, usize>,
        on_stack: BTreeSet<String>,
        stack: Vec<String>,
        sccs: Vec<Vec<String>>,
    }
    impl<'a> Tarjan<'a> {
        fn strongconnect(&mut self, v: &str) {
            let idx = self.index;
            self.index += 1;
            self.indices.insert(v.to_string(), idx);
            self.lowlink.insert(v.to_string(), idx);
            self.stack.push(v.to_string());
            self.on_stack.insert(v.to_string());
            if let Some(nbrs) = self.adj.get(v) {
                for w in nbrs {
                    if !self.indices.contains_key(w) {
                        self.strongconnect(w);
                        let lw = self.lowlink[w];
                        let lv = self.lowlink.get_mut(v).unwrap();
                        if lw < *lv {
                            *lv = lw;
                        }
                    } else if self.on_stack.contains(w) {
                        let iw = self.indices[w];
                        let lv = self.lowlink.get_mut(v).unwrap();
                        if iw < *lv {
                            *lv = iw;
                        }
                    }
                }
            }
            if self.lowlink[v] == self.indices[v] {
                let mut comp = Vec::new();
                while let Some(w) = self.stack.pop() {
                    self.on_stack.remove(&w);
                    let done = w == v;
                    comp.push(w);
                    if done {
                        break;
                    }
                }
                self.sccs.push(comp);
            }
        }
    }

    let mut t = Tarjan {
        adj: &adj,
        index: 0,
        indices: BTreeMap::new(),
        lowlink: BTreeMap::new(),
        on_stack: BTreeSet::new(),
        stack: Vec::new(),
        sccs: Vec::new(),
    };
    let names: Vec<String> = adj.keys().cloned().collect();
    for n in &names {
        if !t.indices.contains_key(n) {
            t.strongconnect(n);
        }
    }
    let mut out = BTreeMap::new();
    for (cid, comp) in t.sccs.into_iter().enumerate() {
        let is_cycle = comp.len() > 1
            || (comp.len() == 1 && adj.get(&comp[0]).is_some_and(|s| s.contains(&comp[0])));
        if is_cycle {
            for f in comp {
                out.insert(f, cid);
            }
        }
    }
    out
}

pub(super) fn block_has_unguarded_loop(blk: &Block) -> bool {
    for st in &blk.stmts {
        match st {
            Stmt::While {
                decreases,
                cond,
                body,
                ..
            } => {
                if decreases.is_none()
                    || expr_has_unguarded_loop(cond)
                    || block_has_unguarded_loop(body)
                {
                    return true;
                }
            }
            Stmt::For { iter, step, body, .. } => {
                if expr_has_unguarded_loop(iter)
                    || step.as_deref().is_some_and(expr_has_unguarded_loop)
                    || block_has_unguarded_loop(body)
                {
                    return true;
                }
            }
            Stmt::Let { value, .. } => {
                if expr_has_unguarded_loop(value) {
                    return true;
                }
            }
            Stmt::Assign { target, value, .. } => {
                if expr_has_unguarded_loop(target) || expr_has_unguarded_loop(value) {
                    return true;
                }
            }
            Stmt::Return { value: Some(e), .. } | Stmt::Expr { expr: e, .. } => {
                if expr_has_unguarded_loop(e) {
                    return true;
                }
            }
            Stmt::Phase { body, .. }
            | Stmt::Defer { body, .. }
            | Stmt::Ghost { body, .. } => {
                if block_has_unguarded_loop(body) {
                    return true;
                }
            }
            Stmt::Assert { cond, proof, .. } => {
                if expr_has_unguarded_loop(cond)
                    || proof.as_ref().is_some_and(block_has_unguarded_loop)
                {
                    return true;
                }
            }
            _ => {}
        }
    }
    blk.tail.as_deref().is_some_and(expr_has_unguarded_loop)
}

fn expr_has_unguarded_loop(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Block(b) => block_has_unguarded_loop(b),
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            expr_has_unguarded_loop(cond)
                || block_has_unguarded_loop(then_block)
                || else_branch.as_deref().is_some_and(expr_has_unguarded_loop)
        }
        ExprKind::Match { scrutinee, arms } => {
            expr_has_unguarded_loop(scrutinee)
                || arms.iter().any(|a| {
                    a.guard.as_ref().is_some_and(expr_has_unguarded_loop)
                        || expr_has_unguarded_loop(&a.body)
                })
        }
        ExprKind::Binary { left, right, .. } => {
            expr_has_unguarded_loop(left) || expr_has_unguarded_loop(right)
        }
        ExprKind::Unary { expr, .. }
        | ExprKind::Try(expr)
        | ExprKind::Await(expr)
        | ExprKind::Cast { expr, .. }
        | ExprKind::Field { target: expr, .. } => expr_has_unguarded_loop(expr),
        ExprKind::Index { target, index } => {
            expr_has_unguarded_loop(target) || expr_has_unguarded_loop(index)
        }
        ExprKind::Call { callee, args } => {
            expr_has_unguarded_loop(callee)
                || args.iter().any(|a| expr_has_unguarded_loop(&a.value))
        }
        ExprKind::List(es) | ExprKind::Tuple(es) => es.iter().any(expr_has_unguarded_loop),
        ExprKind::RecordLit { fields, .. } => {
            fields.iter().any(|(_, v)| expr_has_unguarded_loop(v))
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            expr_has_unguarded_loop(base)
                || fields.iter().any(|(_, v)| expr_has_unguarded_loop(v))
        }
        _ => false,
    }
}

fn fn_has_structural_adt_match(f: &FnDecl) -> bool {
    let param_names: BTreeSet<&str> = f.params.iter().map(|p| p.name.as_str()).collect();
    let check_expr = |e: &Expr| -> bool {
        matches!(
            &e.kind,
            ExprKind::Match { scrutinee, .. }
                if matches!(&scrutinee.kind, ExprKind::Ident(n) if param_names.contains(n.as_str()))
        )
    };
    f.body.tail.as_deref().is_some_and(check_expr)
        || f.body
            .stmts
            .iter()
            .any(|s| matches!(s, Stmt::Expr { expr, .. } if check_expr(expr)))
}

/// Computes the conservative set of potentially non-terminating (`Div`) functions via
/// call-graph fixed-point propagation. Used as a single soundness chokepoint to forbid
/// invoking potentially divergent functions inside erased `ghost` / `assert { ... }` /
/// `assert ... by { ... }` proof contexts (`E0433`).
pub(super) fn compute_non_total_fns(
    program: &Program,
    fn_names: &BTreeSet<String>,
    recursive_sccs: &BTreeMap<String, usize>,
) -> BTreeSet<String> {
    let mut non_total: BTreeSet<String> = BTreeSet::new();
    let mut callees_map: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut seen: BTreeSet<&str> = BTreeSet::new();

    for item in &program.items {
        let Item::Fn(f) = item else { continue };
        if !seen.insert(f.name.as_str()) {
            continue;
        }
        let name = &f.name;
        if super::purity_ghost::is_erased_layer3_proof_fn(f) {
            continue;
        }
        let mut callees = BTreeSet::new();
        collect_direct_callees_block(&f.body, &mut callees);
        callees.retain(|c| fn_names.contains(c));
        callees_map.insert(name.clone(), callees);

        if block_has_unguarded_loop(&f.body) {
            non_total.insert(name.clone());
            continue;
        }
        if recursive_sccs.contains_key(name)
            && f.decreases.is_empty()
            && !fn_check_pure_summary::is_well_founded_nat_rec_fn(f)
            && !fn_has_structural_adt_match(f)
            && !f.is_ghost
        {
            non_total.insert(name.clone());
        }
    }

    loop {
        let mut changed = false;
        for (name, callees) in &callees_map {
            if !non_total.contains(name) && callees.iter().any(|c| non_total.contains(c)) {
                non_total.insert(name.clone());
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    non_total
}

fn collect_direct_callees_block(blk: &Block, out: &mut BTreeSet<String>) {
    for st in &blk.stmts {
        match st {
            Stmt::Let { value, .. } => collect_direct_callees_expr(value, out),
            Stmt::Assign { target, value, .. } => {
                collect_direct_callees_expr(target, out);
                collect_direct_callees_expr(value, out);
            }
            Stmt::Return { value: Some(e), .. } => collect_direct_callees_expr(e, out),
            Stmt::Expr { expr, .. } => collect_direct_callees_expr(expr, out),
            Stmt::Assert { cond, proof, .. } => {
                collect_direct_callees_expr(cond, out);
                if let Some(p) = proof {
                    collect_direct_callees_block(p, out);
                }
            }
            Stmt::While { cond, body, .. } => {
                collect_direct_callees_expr(cond, out);
                collect_direct_callees_block(body, out);
            }
            Stmt::For { iter, step, body, .. } => {
                collect_direct_callees_expr(iter, out);
                if let Some(s) = step {
                    collect_direct_callees_expr(s, out);
                }
                collect_direct_callees_block(body, out);
            }
            Stmt::Ghost { body, .. } => {
                collect_direct_callees_block(body, out);
            }
            _ => {}
        }
    }
    if let Some(t) = &blk.tail {
        collect_direct_callees_expr(t, out);
    }
}

fn collect_direct_callees_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    match &expr.kind {
        ExprKind::Call { callee, args } => {
            if let ExprKind::Ident(n) = &callee.kind {
                out.insert(n.clone());
            }
            collect_direct_callees_expr(callee, out);
            for a in args {
                collect_direct_callees_expr(&a.value, out);
            }
        }
        ExprKind::Binary { left, right, .. } | ExprKind::Index { target: left, index: right } => {
            collect_direct_callees_expr(left, out);
            collect_direct_callees_expr(right, out);
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. }
        | ExprKind::Field { target: inner, .. }
        | ExprKind::Try(inner)
        | ExprKind::Await(inner) => collect_direct_callees_expr(inner, out),
        ExprKind::If { cond, then_block, else_branch } => {
            collect_direct_callees_expr(cond, out);
            collect_direct_callees_block(then_block, out);
            if let Some(eb) = else_branch {
                collect_direct_callees_expr(eb, out);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_direct_callees_expr(scrutinee, out);
            for a in arms {
                if let Some(g) = &a.guard {
                    collect_direct_callees_expr(g, out);
                }
                collect_direct_callees_expr(&a.body, out);
            }
        }
        ExprKind::Block(body) | ExprKind::Unsafe(body) | ExprKind::Wrapping(body) => {
            collect_direct_callees_block(body, out);
        }
        ExprKind::List(es) | ExprKind::Tuple(es) => {
            for e in es {
                collect_direct_callees_expr(e, out);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                collect_direct_callees_expr(v, out);
            }
        }
        _ => {}
    }
}

