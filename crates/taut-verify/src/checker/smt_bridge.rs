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
                counterexample: BTreeMap::new(), counterexample_kind: None,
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
        taut_prove::IntRangeDomain::from_scalar_name(name, self.defs.ptr_width_bits)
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
        let arr_key = format!("__arr__{}", name.replace('.', "__"));
        let arr_pfx = format!("{}__", arr_key);
        self.fn_state.cur_int_var_kinds.remove(name);
        self.fn_state
            .cur_int_var_kinds
            .retain(|k, _| !k.starts_with(&dot_pfx));
        self.fn_state.cur_elem_int_kinds.remove(name);
        self.fn_state
            .cur_elem_int_kinds
            .retain(|k, _| !k.starts_with(&dot_pfx));
        self.fn_state.cur_array_elem_sorts.remove(&arr_key);
        self.fn_state
            .cur_array_elem_sorts
            .retain(|k, _| !k.starts_with(&arr_pfx));
    }

    pub(super) fn snapshot_lexical_kind_maps(
        &self,
    ) -> (
        BTreeMap<String, ScalarKind>,
        BTreeMap<String, ScalarKind>,
        BTreeMap<String, crate::smt::SmtArrayElemSort>,
    ) {
        (
            self.fn_state.cur_int_var_kinds.clone(),
            self.fn_state.cur_elem_int_kinds.clone(),
            self.fn_state.cur_array_elem_sorts.clone(),
        )
    }

    pub(super) fn restore_lexical_kind_maps(
        &mut self,
        saved: (
            BTreeMap<String, ScalarKind>,
            BTreeMap<String, ScalarKind>,
            BTreeMap<String, crate::smt::SmtArrayElemSort>,
        ),
        preserve_non_shadowed_user_keys: bool,
    ) {
        let (saved_int, saved_elem, saved_arr_sorts) = saved;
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
        let mut next_arr_sorts = saved_arr_sorts;
        for (k, v) in &self.fn_state.cur_array_elem_sorts {
            if !next_arr_sorts.contains_key(k)
                && (preserve_non_shadowed_user_keys
                    || k.starts_with("__arr__ssa_")
                    || k.starts_with("__arr__old__"))
            {
                next_arr_sorts.insert(k.clone(), v.clone());
            }
        }
        self.fn_state.cur_array_elem_sorts = next_arr_sorts;
    }

    pub(crate) fn is_repr_int_ty(&self, ty: &TypeExpr) -> bool {
        self.repr_scalar_kind_of_ty(ty).is_some_and(|k| k.is_int())
    }

    pub(crate) fn is_repr_bool_ty(&self, ty: &TypeExpr) -> bool {
        matches!(
            self.resolve_repr_type(ty),
            TypeExpr::Named { ref name, ref args, .. } if name == "Bool" && args.is_empty()
        )
    }

    pub(crate) fn repr_adt_enum_of_ty(&self, ty: &TypeExpr) -> Option<String> {
        if let TypeExpr::Named { name, args, .. } = self.resolve_repr_type(ty)
            && args.is_empty()
            && self.smt.adt_registry.enums.contains_key(&name)
        {
            Some(name)
        } else {
            None
        }
    }

    pub(crate) fn smt_array_elem_sort_of_ty(&self, ty: &TypeExpr) -> crate::smt::SmtArrayElemSort {
        if self.is_repr_int_ty(ty) {
            crate::smt::SmtArrayElemSort::Int
        } else if self.is_repr_bool_ty(ty) {
            crate::smt::SmtArrayElemSort::Bool
        } else if let Some(ename) = self.repr_adt_enum_of_ty(ty) {
            crate::smt::SmtArrayElemSort::Adt(ename)
        } else if matches!(
            self.resolve_repr_type(ty),
            TypeExpr::Named { ref name, ref args, .. }
                if args.is_empty() && self.smt.smt_bitfields.contains_key(name)
        ) {
            crate::smt::SmtArrayElemSort::Int
        } else if let TypeExpr::Named { ref name, ref args, .. } = self.resolve_repr_type(ty)
            && args.is_empty()
            && self.fn_state.cur_type_params.contains(name)
            && self
                .fn_state
                .cur_type_param_bounds
                .get(name)
                .is_some_and(|bs| self.expand_supertraits(bs).iter().any(|b| b == "Eq"))
        {
            crate::smt::SmtArrayElemSort::Int
        } else {
            crate::smt::SmtArrayElemSort::Unsupported
        }
    }

    pub(crate) fn container_smt_array_elem_sort(
        &self,
        ty: &TypeExpr,
    ) -> Option<crate::smt::SmtArrayElemSort> {
        match self.resolve_repr_type(ty) {
            TypeExpr::Array { elem, .. } => Some(self.smt_array_elem_sort_of_ty(&elem)),
            TypeExpr::Named { name, args, .. } => {
                if matches!(name.as_str(), "List" | "Span" | "MutSpan") && args.len() == 1 {
                    Some(self.smt_array_elem_sort_of_ty(&args[0]))
                } else if matches!(name.as_str(), "Bytes" | "BytesSlice") && args.is_empty() {
                    Some(crate::smt::SmtArrayElemSort::Int)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    pub(crate) fn record_elem_soa_fields(
        &self,
        elem_ty: &TypeExpr,
    ) -> Vec<(String, crate::smt::SmtArrayElemSort)> {
        let TypeExpr::Named { name: ername, args: eargs, .. } = self.resolve_repr_type(elem_ty)
        else {
            return Vec::new();
        };
        let Some(erec) = self.defs.records.get(&ername) else {
            return Vec::new();
        };
        let mut tp_subst = BTreeMap::new();
        if !erec.type_params.is_empty() && eargs.len() == erec.type_params.len() {
            for (tp, arg) in erec.type_params.iter().zip(eargs.iter()) {
                tp_subst.insert(tp.clone(), arg.clone());
            }
        }
        let mut out = Vec::new();
        for ef in &erec.fields {
            let fty = if tp_subst.is_empty() {
                ef.ty.clone()
            } else {
                subst_type_expr(&ef.ty, &tp_subst)
            };
            let esort = self.smt_array_elem_sort_of_ty(&fty);
            if esort != crate::smt::SmtArrayElemSort::Unsupported {
                out.push((ef.name.clone(), esort));
            }
        }
        out
    }

    pub(crate) fn list_elem_record_soa_fields(
        &self,
        ty: &TypeExpr,
    ) -> Vec<(String, crate::smt::SmtArrayElemSort)> {
        match self.resolve_repr_type(ty) {
            TypeExpr::Array { elem, .. } => self.record_elem_soa_fields(&elem),
            TypeExpr::Named { name, args, .. }
                if matches!(name.as_str(), "List" | "Span" | "MutSpan") && args.len() == 1 =>
            {
                self.record_elem_soa_fields(&args[0])
            }
            _ => Vec::new(),
        }
    }

    pub(crate) fn register_container_array_sorts(&mut self, var_name: &str, ty: &TypeExpr) {
        if var_name == "_" {
            return;
        }
        let flat = var_name.replace('.', "__");
        if let Some(esort) = self.container_smt_array_elem_sort(ty) {
            self.fn_state
                .cur_array_elem_sorts
                .insert(format!("__arr__{}", flat), esort);
        }
        for (fname, fsort) in self.list_elem_record_soa_fields(ty) {
            self.fn_state
                .cur_array_elem_sorts
                .insert(format!("__arr__{}__f_{}", flat, fname), fsort);
        }
    }

    pub(crate) fn copy_array_elem_sort(&mut self, dst: &str, src: &str) {
        if let Some(esort) = self.fn_state.cur_array_elem_sorts.get(src).cloned() {
            self.fn_state
                .cur_array_elem_sorts
                .insert(dst.to_string(), esort);
        }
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
        for (av, esort) in &self.fn_state.cur_array_elem_sorts {
            if av != "_" {
                q.set_array_elem_sort(av.clone(), esort.clone());
            }
        }
        for mv in &self.fn_state.cur_map_vars {
            if mv != "_" {
                q.map_vars.insert(mv.clone());
            }
        }
        for nrv in &self.fn_state.cur_non_reflexive_eq_vars {
            if nrv != "_" {
                q.non_reflexive_eq_vars.insert(nrv.clone());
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
        for r in &self.fn_state.cur_old_roots {
            if r != "_" {
                q.mark_old_root(r.clone());
            }
        }
        for iv in &self.fn_state.cur_immutable_vars {
            if iv != "_" {
                q.mark_immutable_var(iv.clone());
            }
        }
        for av in &self.fn_state.cur_old_arr_vars {
            if av != "_" {
                q.declare_int_array(av.clone());
            }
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
                counterexample: BTreeMap::new(), counterexample_kind: None,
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

    pub(crate) fn is_std_int_map_ty(&self, ty: &TypeExpr) -> bool {
        let base = self.resolve_base_type(ty);
        let TypeExpr::Named { name, args, .. } = base else {
            return false;
        };
        if args.len() != 2 || !(name == "Map" || name.ends_with(".Map")) {
            return false;
        }
        if !self.is_repr_int_ty(&args[0]) || !self.is_repr_int_ty(&args[1]) {
            return false;
        }
        self.defs.records.get(&name).is_some_and(|rec| {
            rec.type_params.len() == 2
                && rec.fields.iter().any(|f| f.name == "ctrl")
                && rec.fields.iter().any(|f| f.name == "buckets")
                && rec.fields.iter().any(|f| f.name == "keys")
                && rec.fields.iter().any(|f| f.name == "vals")
                && rec.fields.iter().any(|f| f.name == "count")
        })
    }

    pub(crate) fn expr_smt_encodable(&self, expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Int(_)
            | ExprKind::UnitValue { .. }
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Ident(_) => true,
            ExprKind::Old(inner) => self.expr_smt_encodable(inner),
            ExprKind::Field { target, .. } => {
                expr_simple_path(target).is_some()
                    || matches!(
                        &target.kind,
                        ExprKind::Index { target: arr_t, index }
                            if (expr_simple_path(arr_t).is_some()
                                || matches!(&arr_t.kind, ExprKind::Old(inner) if expr_simple_path(inner).is_some()))
                                && self.expr_smt_encodable(index)
                    )
            }
            ExprKind::TupleIndex { target, .. } => expr_simple_path(target).is_some(),
            ExprKind::Index { target, index } => {
                (expr_simple_path(target).is_some()
                    || matches!(&target.kind, ExprKind::Old(inner) if expr_simple_path(inner).is_some()))
                    && self.expr_smt_encodable(index)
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
            ExprKind::Match { scrutinee, arms } => {
                self.expr_smt_encodable(scrutinee)
                    && arms.iter().all(|a| {
                        a.guard.is_none() && self.expr_smt_encodable(&a.body)
                    })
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
                            || matches!(&target.kind, ExprKind::Old(inner) if expr_simple_path(inner).is_some())
                            || matches!(&target.kind, ExprKind::List(_) | ExprKind::Str(_))
                            || self.bytes_expr_smt_encodable(target))
                    {
                        return true;
                    }
                    if ((matches!(field.as_str(), "contains_key" | "has") && args.len() == 1)
                        || (field == "get_or" && args.len() == 2))
                        && expr_simple_path(target).is_some()
                        && args.iter().all(|a| self.expr_smt_encodable(&a.value))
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
                    if matches!(
                        field.as_str(),
                        "min_value" | "max_value" | "zero" | "one" | "shift_mask"
                    ) && args.is_empty()
                        && matches!(&target.kind, ExprKind::Ident(_))
                    {
                        return true;
                    }
                    if (!self.fn_state.cur_type_param_bounds.is_empty()
                        || !self.fn_state.cur_law_component_types.is_empty())
                        && self.is_active_generic_trait_method(field)
                        && self.expr_smt_encodable(target)
                        && args.iter().all(|a| self.expr_smt_encodable(&a.value))
                    {
                        return true;
                    }
                }
                let ExprKind::Ident(fname) = &callee.kind else {
                    return false;
                };
                if matches!(fname.as_str(), "f64_to_bits" | "f32_to_bits") && args.len() == 1 {
                    return self.expr_smt_encodable(&args[0].value);
                }
                if fname == "bytes_eq_range"
                    && args.len() == 5
                    && args.iter().all(|a| self.expr_smt_encodable(&a.value))
                {
                    return true;
                }
                if (fname == "len" || fname == "bytes_len")
                    && args.len() == 1
                    && (expr_simple_path(&args[0].value).is_some()
                        || matches!(&args[0].value.kind, ExprKind::Old(inner) if expr_simple_path(inner).is_some())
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
    struct UnguardedLoopFinder(bool);
    impl<'ast> AstVisitor<'ast> for UnguardedLoopFinder {
        fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
        fn visit_stmt(&mut self, stmt: &'ast Stmt) {
            if self.0 {
                return;
            }
            match stmt {
                Stmt::While { decreases, cond, body, .. } => {
                    if decreases.is_none() {
                        self.0 = true;
                        return;
                    }
                    self.visit_expr(cond);
                    self.visit_block(body);
                }
                Stmt::For { iter, step, body, .. } => {
                    self.visit_expr(iter);
                    if let Some(s) = step {
                        self.visit_expr(s);
                    }
                    self.visit_block(body);
                }
                _ => walk_stmt(self, stmt),
            }
        }
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if self.0 {
                return;
            }
            if matches!(
                expr.kind,
                ExprKind::Lambda { .. }
                    | ExprKind::QuoteExpr(_)
                    | ExprKind::QuoteItems(_)
                    | ExprKind::QuoteMatchArms(_)
            ) {
                return;
            }
            walk_expr(self, expr);
        }
    }
    let mut f = UnguardedLoopFinder(false);
    f.visit_block(blk);
    f.0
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
    struct DirectCalleeCollector<'a>(&'a mut BTreeSet<String>);
    impl<'ast> AstVisitor<'ast> for DirectCalleeCollector<'_> {
        fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
        fn visit_stmt(&mut self, stmt: &'ast Stmt) {
            match stmt {
                Stmt::While { cond, body, .. } => {
                    self.visit_expr(cond);
                    self.visit_block(body);
                }
                Stmt::For { iter, step, body, .. } => {
                    self.visit_expr(iter);
                    if let Some(s) = step {
                        self.visit_expr(s);
                    }
                    self.visit_block(body);
                }
                Stmt::Phase { .. } | Stmt::Defer { .. } => {}
                _ => walk_stmt(self, stmt),
            }
        }
        fn visit_expr(&mut self, expr: &'ast Expr) {
            match &expr.kind {
                ExprKind::Call { callee, .. } => {
                    if let ExprKind::Ident(n) = &callee.kind {
                        self.0.insert(n.clone());
                    }
                    walk_expr(self, expr);
                }
                ExprKind::Lambda { .. }
                | ExprKind::Quantifier { .. }
                | ExprKind::QuoteExpr(_)
                | ExprKind::QuoteItems(_)
                | ExprKind::QuoteMatchArms(_) => {}
                _ => walk_expr(self, expr),
            }
        }
    }
    DirectCalleeCollector(out).visit_block(blk);
}

#[cfg(test)]
mod phase3a3_old_expr_tests {
    use crate::check_program;
    use taut_syntax::{expand_program, parse};

    fn verify_src(src: &str) -> crate::CheckReport {
        let mut prog = parse(src).unwrap_or_else(|e| panic!("parse failed: {:?}\nsrc:\n{}", e, src));
        expand_program(&mut prog)
            .unwrap_or_else(|e| panic!("expand failed: {}\nsrc:\n{}", e, src));
        check_program(&prog)
    }

    #[test]
    fn old_expr_sourcemap_add_file_and_caller_chaining() {
        let src = r#"
pub type FileId = Int where self >= 0

record SourceFile {
    id FileId
    path Text
    content Text
}

impl SourceFile {
    pure fn new(id FileId, path Text, content Text) SourceFile {
        SourceFile { id = id, path = path, content = content }
    }
}

record SourceMap {
    files List[SourceFile]
}

impl SourceMap {
    fn add_file(inout self, path Text, content Text) FileId
        ensures len(self.files) == old(len(self.files)) + 1 && result.raw() == old(len(self.files))
    {
        let id = len(self.files)
        self.files.push(SourceFile.new(FileId.from(id), path, content))
        FileId.from(id)
    }
}

fn add_two_files(inout sm SourceMap, p1 Text, c1 Text, p2 Text, c2 Text) FileId
    ensures len(sm.files) == old(len(sm.files)) + 2 && result.raw() == old(len(sm.files)) + 1
{
    discard sm.add_file(p1, c1)
    sm.add_file(p2, c2)
}
"#;
        let rep = verify_src(src);
        assert!(
            rep.ok,
            "SourceMap.add_file + caller chaining should verify cleanly; diagnostics: {:?}",
            rep.diagnostics
        );
    }

    #[test]
    fn old_expr_kova_add_eh_type_sym_conditional_dedup() {
        let src = r#"
record KirFn {
    eh_type_syms List[Text]
}

impl KirFn {
    fn add_eh_type_sym(inout self, sym Text) Int
        ensures result >= 1 && len(self.eh_type_syms) >= old(len(self.eh_type_syms))
    {
        var i = 0
        while i < len(self.eh_type_syms)
            invariant i >= 0
            invariant i <= len(self.eh_type_syms)
            invariant len(self.eh_type_syms) == old(len(self.eh_type_syms))
        {
            if self.eh_type_syms[i] == sym {
                return i + 1
            }
            i += 1
        }
        self.eh_type_syms.push(sym)
        len(self.eh_type_syms)
    }
}
"#;
        let rep = verify_src(src);
        assert!(
            rep.ok,
            "Kova add_eh_type_sym pattern should verify cleanly; diagnostics: {:?}",
            rep.diagnostics
        );
    }

    #[test]
    fn old_expr_arithmetic_direct_list_indexing_nested_and_pure_helper() {
        let src = r#"
pure fn double_val(v Int) Int { v * 2 }

record Inner {
    count Int
}

record Bag {
    a Int
    b Int
    count Int
    items List[Int]
    inner Inner
}

impl Bag {
    fn transfer_and_push(inout self, qty Int, x Int)
        requires qty >= 0
        ensures self.a + self.b == old(self.a + self.b)
        ensures self.count == old(self.count) + 1 && len(self.items) == old(len(self.items)) + 1
    {
        self.a -= qty
        self.b += qty
        self.count += 1
        self.items.push(x)
    }

    fn copy_nested_plus_one(inout self)
        ensures self.count == old(self.inner.count + 1)
    {
        self.count = self.inner.count + 1
    }

    fn push_preserves_index(inout self, i Int, x Int)
        requires i >= 0 && i < len(self.items)
        ensures self.items[i] == old(self.items[i])
        ensures len(self.items) == old(len(self.items)) + 1
    {
        self.items.push(x)
    }

    fn double_count(inout self)
        ensures self.count == old(double_val(self.count))
    {
        self.count = self.count * 2
    }
}

fn push_direct(inout xs List[Int], v Int)
    ensures len(xs) == old(len(xs)) + 1
{
    xs.push(v)
}
"#;
        let rep = verify_src(src);
        assert!(
            rep.ok,
            "general pure old(...) patterns should verify cleanly; diagnostics: {:?}",
            rep.diagnostics
        );
    }

    #[test]
    fn old_expr_fail_closed_negative_controls() {
        let buggy_len = r#"
record SourceMap {
    files List[Int]
}
impl SourceMap {
    fn bad_add(inout self, x Int)
        ensures len(self.files) == old(len(self.files)) + 2
    {
        self.files.push(x)
    }
}
"#;
        assert!(
            !verify_src(buggy_len).ok,
            "off-by-one old(len(self.files)) + 2 MUST fail closed"
        );

        let buggy_old_result = r#"
record Box { v Int }
impl Box {
    fn bad_res(inout self) Int
        ensures result == old(result)
    {
        self.v += 1
        self.v
    }
}
"#;
        assert!(
            !verify_src(buggy_old_result).ok,
            "old(result) MUST fail closed"
        );

        let buggy_sum = r#"
record Pair { a Int, b Int }
impl Pair {
    fn leak(inout self)
        ensures self.a + self.b == old(self.a + self.b)
    {
        self.a -= 1
    }
}
"#;
        assert!(
            !verify_src(buggy_sum).ok,
            "broken conservation old(self.a + self.b) MUST fail closed"
        );

        let buggy_impure_old = r#"
record Counter { v Int }
fn bump(inout c Counter) Int {
    c.v += 1
    c.v
}
fn caller(inout c Counter) Int
    ensures result == old(bump(c))
{
    c.v += 1
    c.v
}
"#;
        assert!(
            !verify_src(buggy_impure_old).ok,
            "impure call inside old(...) MUST fail closed"
        );
    }
}

