use super::*;

impl SmtQuery {

    /// Asserts the exact one-step defining unfolding equation for a well-founded recursive
    /// pure function `fn_name` at `arg_exprs`:
    /// `(= (fn_name a0 ...) (let ((p0 a0) ...) <body_with_direct_self_calls>))`.
    pub fn add_rec_fn_unfolding_premise(
        &mut self,
        fn_name: &str,
        arg_exprs: &[Expr],
    ) -> Result<(), String> {
        let f = self
            .pure_fns
            .get(fn_name)
            .cloned()
            .ok_or_else(|| format!("unknown pure function `{}`", fn_name))?;
        if !f.is_pure || f.params.len() != arg_exprs.len() {
            return Err(format!("arity mismatch unfolding `{}`", fn_name));
        }
        let fvars = self.float_var_sorts();
        let ffns = self.float_fn_sorts();
        let fps = self.fn_param_sorts();
        let empty_subst = BTreeMap::new();
        let mut enc_args = Vec::with_capacity(arg_exprs.len());
        let all_bound_vars: BTreeSet<String> = self
            .vars
            .keys()
            .chain(self.adt_vars.keys())
            .cloned()
            .collect();
        let eq_premise = with_active_adt_registry(&self.adt_registry, || -> Result<String, String> {
            with_active_adt_vars(&self.adt_vars, || {
            with_active_bound_vars(&all_bound_vars, || {
            with_active_map_vars(&self.map_vars, || with_active_ptr_width_bits(self.ptr_width_bits, || with_active_non_reflexive_eq_vars(&self.non_reflexive_eq_vars, || {
            with_active_array_elem_sorts(&self.array_elem_sorts, || {
            with_active_var_type_names(&self.var_type_names, || {
            with_active_const_int_kinds(&self.const_int_kinds, || {
            with_active_int_var_kinds(&self.int_var_kinds, || {
                with_active_elem_int_kinds(&self.elem_int_kinds, || -> Result<(), String> {
                    for a in arg_exprs {
                        let ca = self.canonicalize_expr_calls_with_subst(a, &empty_subst);
                        let s = encode_expr_with_float_env_and_aliases(
                            &ca, &empty_subst, &fvars, &ffns, &fps, &self.type_aliases, None,
                        )?;
                        enc_args.push(s);
                    }
                    Ok(())
                })
            }) }) }) }) })))
            })
        })?;
            let mut param_vars = BTreeMap::new();
            for p in &f.params {
                if let Ok(s_enum) = type_to_smt_sort_enum_with_aliases(&p.ty, &self.type_aliases) {
                    if s_enum.is_float_like() || s_enum.is_ghost_view() {
                        param_vars.insert(p.name.clone(), s_enum);
                    }
                }
            }
            let ret_sort = f
                .ret_ty
                .as_ref()
                .and_then(|t| type_to_smt_sort_enum_with_aliases(t, &self.type_aliases).ok());
            let default_fp = ret_sort
                .filter(|s| s.is_fp())
                .or_else(|| param_vars.values().copied().find(|s| s.is_fp()))
                .or(Some(SmtSort::Float64));
            let mut fn_int_kinds = (*self.const_int_kinds).clone();
            fn_int_kinds.extend(collect_fn_param_int_kinds(&f, &self.type_aliases, self.ptr_width_bits));
            let fn_elem_kinds: BTreeMap<String, taut_syntax::ScalarKind> = with_active_ptr_width_bits(self.ptr_width_bits, || {
                f.params
                    .iter()
                    .filter_map(|p| resolve_smt_elem_scalar_kind(&p.ty, &self.type_aliases).map(|k| (p.name.clone(), k)))
                    .collect()
            });
            let fn_adt_vars: BTreeMap<String, String> = f
                .params
                .iter()
                .filter_map(|p| {
                    self.adt_registry
                        .adt_name_for_type(&p.ty, &self.type_aliases)
                        .map(|en| (p.name.clone(), en))
                })
                .collect();
            let fn_bound_vars: BTreeSet<String> = f.params.iter().map(|p| p.name.clone()).collect();
            let mut fn_scoped_sorts: BTreeMap<String, SmtSort> = BTreeMap::new();
            let mut fn_scoped_tys: BTreeMap<String, Option<String>> = BTreeMap::new();
            for p in &f.params {
                if let Ok(sr) = type_to_smt_sort_enum_with_aliases(&p.ty, &self.type_aliases) {
                    fn_scoped_sorts.insert(p.name.clone(), sr);
                }
                let tn = call_canon::named_type_head(&p.ty)
                    .or_else(|| self.adt_registry.adt_name_for_type(&p.ty, &self.type_aliases));
                fn_scoped_tys.insert(p.name.clone(), tn);
            }
            let canon_body = self.canonicalize_block_calls_scoped(
                &f.body,
                &empty_subst,
                &fn_scoped_sorts,
                &fn_scoped_tys,
            );
            let body_smt = with_active_ptr_width_bits(self.ptr_width_bits, || with_active_adt_vars(&fn_adt_vars, || {
                with_active_bound_vars(&fn_bound_vars, || {
                    with_active_int_var_kinds(&fn_int_kinds, || {
                        with_active_elem_int_kinds(&fn_elem_kinds, || {
                            encode_block_with_float_env_and_aliases(
                                &canon_body, &empty_subst, &param_vars, &ffns, &fps, &self.type_aliases, default_fp,
                            )
                        })
                    })
                })
            }))?;
            let lhs = if enc_args.is_empty() {
                smt_ident(&f.name)
            } else {
                format!("({} {})", smt_ident(&f.name), enc_args.join(" "))
            };
            let rhs = if f.params.is_empty() {
                body_smt
            } else {
                let bindings: Vec<String> = f
                    .params
                    .iter()
                    .zip(enc_args.iter())
                    .map(|(p, a)| format!("({} {})", smt_ident(&p.name), a))
                    .collect();
                format!("(let ({}) {})", bindings.join(" "), body_smt)
            };
            Ok(format!("(= {} {})", lhs, rhs))
        })?;
        self.premises.push(eq_premise);
        Ok(())
    }

    pub fn declare_int_seq(&mut self, name: impl Into<String>) {
        self.vars.insert(name.into(), SmtSort::IntSeq);
    }

    pub fn declare_int_array(&mut self, name: impl Into<String>) {
        self.vars.insert(name.into(), SmtSort::IntArray);
    }

    pub fn declare_int_set(&mut self, name: impl Into<String>) {
        self.vars.insert(name.into(), SmtSort::IntSet);
    }

    pub fn declare_int_multiset(&mut self, name: impl Into<String>) {
        self.vars.insert(name.into(), SmtSort::IntMultiset);
    }

    pub fn declare_option_int(&mut self, name: impl Into<String>) {
        self.vars.insert(name.into(), SmtSort::OptionInt);
    }

    pub fn declare_result_int(&mut self, name: impl Into<String>) {
        self.vars.insert(name.into(), SmtSort::ResultInt);
    }

    pub fn declare_int(&mut self, name: impl Into<String>) {
        self.vars.insert(name.into(), SmtSort::Int);
    }

    pub fn declare_bool(&mut self, name: impl Into<String>) {
        self.vars.insert(name.into(), SmtSort::Bool);
    }

    pub fn declare_real(&mut self, name: impl Into<String>) {
        self.vars.insert(name.into(), SmtSort::Real);
    }

    pub fn declare_f64(&mut self, name: impl Into<String>) {
        self.vars.insert(name.into(), SmtSort::Float64);
    }

    pub fn declare_f32(&mut self, name: impl Into<String>) {
        self.vars.insert(name.into(), SmtSort::Float32);
    }

    pub(super) fn collect_query_tokens(&self) -> BTreeSet<String> {
        let mut tokens = BTreeSet::new();
        for s in self.premises.iter().chain(std::iter::once(&self.goal)) {
            collect_smt_tokens(s, &mut tokens);
        }
        tokens
    }

    pub(super) fn referenced_pure_fns_from_tokens(&self, tokens: &BTreeSet<String>) -> BTreeSet<String> {
        let mut needed = BTreeSet::new();
        let mut stack: Vec<String> = Vec::new();
        for name in self.pure_fns.keys() {
            if tokens.contains(&smt_ident(name)) {
                if needed.insert(name.clone()) {
                    stack.push(name.clone());
                }
            }
        }
        while let Some(cur) = stack.pop() {
            if let Some(f) = self.pure_fns.get(&cur) {
                if self.is_effectively_opaque(f) {
                    continue;
                }
                let mut deps = Vec::new();
                collect_calls_in_block(&f.body, &mut deps);
                for d in deps {
                    if self.pure_fns.contains_key(&d) && needed.insert(d.clone()) {
                        stack.push(d);
                    }
                }
            }
        }
        needed
    }

    pub fn uses_ieee_fp(&self) -> bool {
        for s in self.premises.iter().chain(std::iter::once(&self.goal)) {
            if s.contains("(fp ") || s.contains("fp.") || s.contains("to_fp") {
                return true;
            }
        }
        let tokens = self.collect_query_tokens();
        if self
            .vars
            .iter()
            .any(|(name, s)| s.is_fp() && tokens.contains(&smt_ident(name)))
        {
            return true;
        }
        let ref_fns = self.referenced_pure_fns_from_tokens(&tokens);
        ref_fns.iter().any(|name| {
            self.pure_fns.get(name).is_some_and(|f| {
                f.ret_ty
                    .as_ref()
                    .and_then(|t| type_to_smt_sort_enum_with_aliases(t, &self.type_aliases).ok())
                    .is_some_and(|s| s.is_fp())
                    || f.params.iter().any(|p| {
                        type_to_smt_sort_enum_with_aliases(&p.ty, &self.type_aliases)
                            .ok()
                            .is_some_and(|s| s.is_fp())
                    })
            })
        })
    }

    pub fn float_var_sorts(&self) -> BTreeMap<String, SmtSort> {
        self.vars
            .iter()
            .filter_map(|(k, v)| {
                if v.is_float_like() || v.is_ghost_view() {
                    Some((k.clone(), *v))
                } else {
                    None
                }
            })
            .collect()
    }

    pub fn float_fn_sorts(&self) -> Cow<'_, BTreeMap<String, SmtSort>> {
        if let Some(pre) = &self.precomputed_float_fns {
            return Cow::Borrowed(pre.as_ref());
        }
        Cow::Owned(
            self.pure_fns
                .iter()
                .filter_map(|(name, f)| {
                    let s = f
                        .ret_ty
                        .as_ref()
                        .and_then(|t| {
                            type_to_smt_sort_enum_with_aliases(t, &self.type_aliases).ok()
                        })?;
                    if s.is_float_like() {
                        Some((name.clone(), s))
                    } else {
                        None
                    }
                })
                .collect(),
        )
    }

    pub fn fn_param_sorts(&self) -> Cow<'_, BTreeMap<String, Vec<SmtSort>>> {
        if let Some(pre) = &self.precomputed_fn_param_sorts {
            return Cow::Borrowed(pre.as_ref());
        }
        Cow::Owned(fn_param_sorts_from_map_with_aliases(
            &self.pure_fns,
            &self.type_aliases,
        ))
    }

    pub fn real_var_set(&self) -> BTreeSet<String> {
        self.vars
            .iter()
            .filter_map(|(k, v)| if v.is_float_like() { Some(k.clone()) } else { None })
            .collect()
    }

    pub fn real_fn_set(&self) -> BTreeSet<String> {
        self.float_fn_sorts().keys().cloned().collect()
    }

    pub(super) fn is_builtin_smt_fn(fname: &str) -> bool {
        matches!(
            fname,
            "len"
                | "bytes_len"
                | "is_finite"
                | "__smt_bind_eq"
                | "__smt_const_array"
                | "__smt_store"
                | "__smt_list_get"
                | "__smt_const_set"
                | "__smt_set_store"
                | "__smt_set_contains"
                | "__smt_map_get"
                | "__smt_map_get_or"
                | "__smt_bytes_read_u16_le"
                | "__smt_bytes_read_u16_be"
                | "__smt_bytes_read_u32_le"
                | "__smt_bytes_read_u32_be"
                | "__smt_bytes_read_u64_le"
                | "__smt_bytes_read_u64_be"
                | "__smt_bytes_write_u16_le"
                | "__smt_bytes_write_u16_be"
                | "__smt_bytes_write_u32_le"
                | "__smt_bytes_write_u32_be"
                | "__smt_bytes_write_u64_le"
                | "__smt_bytes_write_u64_be"
                | "__smt_bytes_push_u8"
                | "__smt_bytes_push_u16_le"
                | "__smt_bytes_push_u16_be"
                | "__smt_bytes_push_u32_le"
                | "__smt_bytes_push_u32_be"
                | "__smt_bytes_push_u64_le"
                | "__smt_bytes_push_u64_be"
                | "__smt_bytes_set_guarded"
                | "bytes_read_u16_le"
                | "bytes_read_u16_be"
                | "bytes_read_u32_le"
                | "bytes_read_u32_be"
                | "bytes_read_u64_le"
                | "bytes_read_u64_be"
                | "bytes_write_u16_le"
                | "bytes_write_u16_be"
                | "bytes_write_u32_le"
                | "bytes_write_u32_be"
                | "bytes_write_u64_le"
                | "bytes_write_u64_be"
                | "bytes_get"
                | "bytes_set"
                | "bytes_filled"
                | "Some"
                | "Ok"
                | "Err"
                | "set_contains"
                | "set_insert"
                | "set_remove"
                | "map_get"
                | "map_contains"
        )
    }

    fn visit_undefined_callee<'ast>(&self, f: impl FnOnce(&mut UndefinedCalleeFinder<'_>)) -> Option<String> {
        let mut finder = UndefinedCalleeFinder { query: self, missing: None };
        f(&mut finder);
        finder.missing
    }

    pub(super) fn find_undefined_callee(&self, expr: &Expr) -> Option<String> {
        self.visit_undefined_callee(|f| f.visit_expr(expr))
    }

    pub(super) fn find_undefined_callee_block(&self, blk: &Block) -> Option<String> {
        self.visit_undefined_callee(|f| f.visit_block(blk))
    }

    pub(super) fn guess_expr_smt_sort_with_scope(
        &self,
        expr: &Expr,
        subst: &BTreeMap<String, String>,
        local_sorts: &BTreeMap<String, SmtSort>,
        inherit_outer_vars: bool,
    ) -> Option<SmtSort> {
        match &expr.kind {
            ExprKind::Int(_) => Some(SmtSort::Int),
            ExprKind::Float(_) => Some(SmtSort::Float64),
            ExprKind::Bool(_) => Some(SmtSort::Bool),
            ExprKind::Ident(v) => {
                if let Some(s) = local_sorts.get(v) {
                    return Some(*s);
                }
                let mapped = subst.get(v).unwrap_or(v);
                if let Some(s) = local_sorts.get(mapped) {
                    return Some(*s);
                }
                if inherit_outer_vars {
                    return self.vars.get(mapped).or_else(|| self.vars.get(v)).copied();
                }
                None
            }
            ExprKind::Field { target, field } => {
                if let Some((key, _)) = resolve_smt_field_path(
                    &Expr {
                        kind: ExprKind::Field {
                            target: target.clone(),
                            field: field.clone(),
                        },
                        span: expr.span,
                     id: Default::default() },
                    subst,
                ) {
                    if let Some(s) = local_sorts
                        .get(&key)
                        .or_else(|| inherit_outer_vars.then(|| self.vars.get(&key)).flatten())
                    {
                        return Some(*s);
                    }
                }
                None
            }
            ExprKind::Cast { ty, .. } => {
                type_to_smt_sort_enum_with_aliases(ty, &self.type_aliases).ok()
            }
            ExprKind::Unary { op: UnOp::Not, .. } => Some(SmtSort::Bool),
            ExprKind::Unary { op: UnOp::Neg, expr: inner } => {
                self.guess_expr_smt_sort_with_scope(inner, subst, local_sorts, inherit_outer_vars)
            }
            ExprKind::Binary { op, left, right } => match op {
                BinOp::Eq
                | BinOp::Ne
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
                | BinOp::And
                | BinOp::Or
                | BinOp::Implies => Some(SmtSort::Bool),
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div => {
                    let ls = self.guess_expr_smt_sort_with_scope(
                        left,
                        subst,
                        local_sorts,
                        inherit_outer_vars,
                    );
                    let rs = self.guess_expr_smt_sort_with_scope(
                        right,
                        subst,
                        local_sorts,
                        inherit_outer_vars,
                    );
                    if ls.is_some_and(|s| s.is_float_like()) {
                        ls
                    } else if rs.is_some_and(|s| s.is_float_like()) {
                        rs
                    } else if ls == Some(SmtSort::Int) || rs == Some(SmtSort::Int) {
                        Some(SmtSort::Int)
                    } else {
                        None
                    }
                }
                _ => Some(SmtSort::Int),
            },
            ExprKind::Call { callee, args } => {
                if let ExprKind::Ident(fnm) = &callee.kind {
                    match fnm.as_str() {
                        "int_to_float" => Some(SmtSort::Float64),
                        "float_to_int" | "len" | "popcnt" | "clz" | "ctz"
                        | "wrapping_add" | "wrapping_sub" | "wrapping_mul" => Some(SmtSort::Int),
                        "is_finite" | "float_is_nan" => Some(SmtSort::Bool),
                        _ => self
                            .pure_fns
                            .get(fnm)
                            .and_then(|f| {
                                f.ret_ty
                                    .as_ref()
                                    .and_then(|rt| type_to_smt_sort_enum_with_aliases(rt, &self.type_aliases).ok())
                            })
                            .or_else(|| {
                                let empty_tys = BTreeMap::new();
                                let (mangled, _) = self.resolve_smt_overload(
                                    fnm,
                                    args,
                                    subst,
                                    local_sorts,
                                    &empty_tys,
                                    inherit_outer_vars,
                                    expr.span,
                                )?;
                                self.pure_fns.get(&mangled).and_then(|f| {
                                    f.ret_ty
                                        .as_ref()
                                        .and_then(|rt| type_to_smt_sort_enum_with_aliases(rt, &self.type_aliases).ok())
                                })
                            }),
                    }
                } else {
                    None
                }
            }
            ExprKind::If { then_block, else_branch, .. } => then_block
                .tail
                .as_deref()
                .and_then(|e| {
                    self.guess_expr_smt_sort_with_scope(e, subst, local_sorts, inherit_outer_vars)
                })
                .or_else(|| {
                    else_branch.as_deref().and_then(|e| {
                        self.guess_expr_smt_sort_with_scope(
                            e,
                            subst,
                            local_sorts,
                            inherit_outer_vars,
                        )
                    })
                }),
            ExprKind::Block(b) | ExprKind::Wrapping(b) => b.tail.as_deref().and_then(|e| {
                self.guess_expr_smt_sort_with_scope(e, subst, local_sorts, inherit_outer_vars)
            }),
            _ => None,
        }
    }

    pub fn encode_expr(
        &self,
        expr: &Expr,
        subst: &BTreeMap<String, String>,
    ) -> Result<String, String> {
        self.encode_expr_with_default_fp(expr, subst, None)
    }

    pub fn encode_bytes_write_chain_arr(&self, expr: &Expr) -> Result<String, String> {
        let (arr_s, _) = encode_bytes_expr_arr_len(
            expr,
            &BTreeMap::new(),
            &self.float_var_sorts(),
            &self.float_fn_sorts(),
            &self.fn_param_sorts(),
            &self.type_aliases,
        )?;
        Ok(arr_s)
    }

    pub fn encode_expr_with_default_fp(
        &self,
        expr: &Expr,
        subst: &BTreeMap<String, String>,
        default_fp: Option<SmtSort>,
    ) -> Result<String, String> {
        let canon_expr = self.canonicalize_expr_calls_with_subst(expr, subst);
        let expanded_bf = super::bv::expand_bitfield_expr_for_smt(&self.bitfields, &canon_expr);
        let expr = &expanded_bf;
        if let Some(missing) = self.find_undefined_callee(expr) {
            return Err(format!(
                "expression references function `{}` which has no SMT definition",
                missing
            ));
        }
        let fvars = self.float_var_sorts();
        let ffns = self.float_fn_sorts();
        let fparams = self.fn_param_sorts();
        let eff_default = default_fp.or_else(|| {
            if self.vars.values().any(|s| *s == SmtSort::Real)
                && !self.vars.values().any(|s| s.is_fp())
            {
                None
            } else {
                Some(SmtSort::Float64)
            }
        });
        let eff_subst_owned;
        let eff_subst = if !subst.contains_key("self")
            && (self
                .vars
                .keys()
                .any(|k| k.starts_with("self.") || k.starts_with("self__"))
                || self.old_roots.contains("self"))
        {
            let mut s = subst.clone();
            s.insert("self".into(), "self".into());
            eff_subst_owned = s;
            &eff_subst_owned
        } else {
            subst
        };
        let bool_vars: BTreeSet<String> = self
            .vars
            .iter()
            .filter_map(|(k, v)| (*v == SmtSort::Bool).then(|| k.clone()))
            .collect();
        let bound_vars: BTreeSet<String> = self
            .vars
            .keys()
            .chain(self.adt_vars.keys())
            .cloned()
            .collect();
        let mut old_declared_vars = bound_vars.clone();
        for (k, s) in &self.array_elem_sorts {
            if *s != SmtArrayElemSort::Unsupported {
                old_declared_vars.insert(k.clone());
            }
        }
        let old_roots = derive_old_roots(&self.old_roots, &self.vars, &self.adt_vars);
        let mut imm_vars = self.immutable_vars.clone();
        imm_vars.extend(self.const_ints.keys().cloned());
        with_active_old_scope(&old_roots, &imm_vars, &old_declared_vars, || {
            with_active_adt_registry(&self.adt_registry, || {
                with_active_adt_vars(&self.adt_vars, || {
                    with_active_bound_vars(&bound_vars, || {
                        with_active_bool_vars(&bool_vars, || {
                            with_active_map_vars(&self.map_vars, || with_active_ptr_width_bits(self.ptr_width_bits, || with_active_non_reflexive_eq_vars(&self.non_reflexive_eq_vars, || {
                                with_active_array_elem_sorts(&self.array_elem_sorts, || with_active_var_type_names(&self.var_type_names, || {
                                    with_active_const_int_kinds(&self.const_int_kinds, || with_active_int_var_kinds(&self.int_var_kinds, || {
                                        with_active_elem_int_kinds(&self.elem_int_kinds, || {
                                            encode_expr_with_float_env_and_aliases(
                                                expr, eff_subst, &fvars, &ffns, &fparams, &self.type_aliases, eff_default,
                                            )
                                        })
                                    }))
                                }))
                            })))
                        })
                    })
                })
            })
        })
    }

    pub fn encode_block(
        &self,
        blk: &Block,
        subst: &BTreeMap<String, String>,
    ) -> Result<String, String> {
        self.encode_block_with_default_fp(blk, subst, None)
    }

    pub fn encode_block_with_default_fp(
        &self,
        blk: &Block,
        subst: &BTreeMap<String, String>,
        default_fp: Option<SmtSort>,
    ) -> Result<String, String> {
        let canon_blk = self.canonicalize_block_calls_with_subst(blk, subst);
        let blk = &canon_blk;
        if let Some(missing) = self.find_undefined_callee_block(blk) {
            return Err(format!(
                "block references function `{}` which has no SMT definition",
                missing
            ));
        }
        let fvars = self.float_var_sorts();
        let ffns = self.float_fn_sorts();
        let fparams = self.fn_param_sorts();
        let eff_default = default_fp.or_else(|| {
            if self.vars.values().any(|s| *s == SmtSort::Real)
                && !self.vars.values().any(|s| s.is_fp())
            {
                None
            } else {
                Some(SmtSort::Float64)
            }
        });
        let eff_subst_owned;
        let eff_subst = if !subst.contains_key("self")
            && (self
                .vars
                .keys()
                .any(|k| k.starts_with("self.") || k.starts_with("self__"))
                || self.old_roots.contains("self"))
        {
            let mut s = subst.clone();
            s.insert("self".into(), "self".into());
            eff_subst_owned = s;
            &eff_subst_owned
        } else {
            subst
        };
        let bool_vars: BTreeSet<String> = self
            .vars
            .iter()
            .filter_map(|(k, v)| (*v == SmtSort::Bool).then(|| k.clone()))
            .collect();
        let bound_vars: BTreeSet<String> = self
            .vars
            .keys()
            .chain(self.adt_vars.keys())
            .cloned()
            .collect();
        with_active_adt_registry(&self.adt_registry, || {
            with_active_adt_vars(&self.adt_vars, || {
                with_active_bound_vars(&bound_vars, || {
                    with_active_bool_vars(&bool_vars, || {
                        with_active_map_vars(&self.map_vars, || with_active_ptr_width_bits(self.ptr_width_bits, || with_active_non_reflexive_eq_vars(&self.non_reflexive_eq_vars, || {
                            with_active_array_elem_sorts(&self.array_elem_sorts, || with_active_var_type_names(&self.var_type_names, || {
                                with_active_const_int_kinds(&self.const_int_kinds, || with_active_int_var_kinds(&self.int_var_kinds, || {
                                    with_active_elem_int_kinds(&self.elem_int_kinds, || {
                                        encode_block_with_float_env_and_aliases(
                                            blk, eff_subst, &fvars, &ffns, &fparams, &self.type_aliases, eff_default,
                                        )
                                    })
                                }))
                            }))
                        })))
                    })
                })
            })
        })
    }

    fn coerce_query_term_to_bool(
        &self,
        expr: &Expr,
        term: String,
        subst: &BTreeMap<String, String>,
    ) -> String {
        let bool_vars: BTreeSet<String> = self
            .vars
            .iter()
            .filter_map(|(k, v)| (*v == SmtSort::Bool).then(|| k.clone()))
            .collect();
        with_active_bool_vars(&bool_vars, || {
            with_active_array_elem_sorts(&self.array_elem_sorts, || {
                coerce_smt_term_to_bool_with_subst(expr, term, subst)
            })
        })
    }

    /// Adds a structural assignment binding `(= <lhs> <rhs>)` — ALWAYS safe for IEEE-754 `NaN`/`-0.0`!
    pub fn add_binding_eq(
        &mut self,
        lhs: &str,
        rhs: &Expr,
        subst: &BTreeMap<String, String>,
    ) -> Result<(), String> {
        let canon = self.canonicalize_expr_calls_with_subst(rhs, subst);
        if !self.is_expr_declared(&canon, subst) {
            return Err("binding references non-SMT variable".into());
        }
        let lhs_sort = self.vars.get(lhs).copied();
        let default_fp = lhs_sort
            .filter(|s| s.is_float_like())
            .or(Some(SmtSort::Float64));
        let rhs_s = self.encode_expr_with_default_fp(&canon, subst, default_fp)?;
        let fvars = self.float_var_sorts();
        let ffns = self.float_fn_sorts();
        let eff_subst_owned;
        let eff_subst = if !subst.contains_key("self")
            && (self
                .vars
                .keys()
                .any(|k| k.starts_with("self.") || k.starts_with("self__"))
                || self.old_roots.contains("self"))
        {
            let mut s = subst.clone();
            s.insert("self".into(), "self".into());
            eff_subst_owned = s;
            &eff_subst_owned
        } else {
            subst
        };
        let rhs_sort =
            expr_float_sort_with_aliases(&canon, eff_subst, &fvars, &ffns, &self.type_aliases, default_fp);
        let rhs_coerced = match lhs_sort {
            Some(target) if target.is_float_like() => coerce_to_float_sort(rhs_s, rhs_sort, target),
            Some(SmtSort::Bool) => self.coerce_query_term_to_bool(&canon, rhs_s, eff_subst),
            _ => rhs_s,
        };
        self.premises
            .push(format!("(= {} {})", smt_ident(lhs), rhs_coerced));
        self.raw_bindings
            .push((lhs.to_string(), canon, subst.clone()));
        Ok(())
    }

    pub fn is_expr_declared(&self, expr: &Expr, subst: &BTreeMap<String, String>) -> bool {
        let mut bound = BTreeSet::new();
        if !self.pure_methods.is_empty() {
            let canon = self.canonicalize_expr_calls_with_subst(expr, subst);
            self.expr_vars_declared(&canon, subst, &mut bound)
        } else {
            self.expr_vars_declared(expr, subst, &mut bound)
        }
    }

    pub fn is_block_declared(&self, blk: &Block, subst: &BTreeMap<String, String>) -> bool {
        let mut bound = BTreeSet::new();
        if !self.pure_methods.is_empty() {
            let canon = self.canonicalize_block_calls_with_subst(blk, subst);
            self.block_vars_declared(&canon, subst, &mut bound)
        } else {
            self.block_vars_declared(blk, subst, &mut bound)
        }
    }

    pub(super) fn block_vars_declared(
        &self,
        blk: &Block,
        subst: &BTreeMap<String, String>,
        bound: &mut BTreeSet<String>,
    ) -> bool {
        let mut newly_bound = Vec::new();
        let mut ok = true;
        for s in &blk.stmts {
            match s {
                Stmt::Let { name, value, .. } => {
                    if !self.expr_vars_declared(value, subst, bound) {
                        ok = false;
                        break;
                    }
                    if bound.insert(name.clone()) {
                        newly_bound.push(name.clone());
                    }
                }
                Stmt::Return { value: Some(e), .. } => {
                    if !self.expr_vars_declared(e, subst, bound) {
                        ok = false;
                    }
                    break;
                }
                Stmt::Assign { target, value, .. } => {
                    if !matches!(&target.kind, ExprKind::Ident(_))
                        || !self.expr_vars_declared(target, subst, bound)
                        || !self.expr_vars_declared(value, subst, bound)
                    {
                        ok = false;
                        break;
                    }
                }
                Stmt::Expr { expr, .. } => {
                    if !self.expr_vars_declared(expr, subst, bound) {
                        ok = false;
                        break;
                    }
                }
                _ => {
                    ok = false;
                    break;
                }
            }
        }
        if ok {
            if let Some(tail) = &blk.tail {
                ok = self.expr_vars_declared(tail, subst, bound);
            }
        }
        for name in newly_bound {
            bound.remove(&name);
        }
        ok
    }

    pub fn add_premise_expr(&mut self, expr: &Expr, subst: &BTreeMap<String, String>) -> Result<(), String> {
        let canon = self.canonicalize_expr_calls_with_subst(expr, subst);
        if self.is_expr_declared(&canon, subst) {
            if let Ok(s) = self.encode_expr(&canon, subst) {
                let coerced = self.coerce_query_term_to_bool(&canon, s, subst);
                self.premises.push(coerced);
                self.raw_premises.push((canon, subst.clone()));
                return Ok(());
            }
        }
        // Sound conjunction & De Morgan fallback when part of a compound premise is non-SMT:
        //   - `A && B`    <=>  (assert A) and (assert B)
        //   - `!(A || B)` <=>  (assert !A) and (assert !B)
        //   - `!!A`       <=>  (assert A)
        // Preserves every SMT-encodable conjunct (e.g., `if map.get(k) != 0 || x >= MAX { return }`).
        match &canon.kind {
            ExprKind::Binary {
                op: BinOp::And,
                left,
                right,
            } => {
                let r1 = self.add_premise_expr(left, subst);
                let r2 = self.add_premise_expr(right, subst);
                match (r1, r2) {
                    (Ok(()), _) | (_, Ok(())) => Ok(()),
                    (Err(e), Err(_)) => Err(e),
                }
            }
            ExprKind::Unary {
                op: UnOp::Not,
                expr: inner,
            } => match &inner.kind {
                ExprKind::Binary {
                    op: BinOp::Or,
                    left,
                    right,
                } => {
                    let nl = Expr {
                        kind: ExprKind::Unary {
                            op: UnOp::Not,
                            expr: left.clone(),
                        },
                        span: left.span,
                     id: Default::default() };
                    let nr = Expr {
                        kind: ExprKind::Unary {
                            op: UnOp::Not,
                            expr: right.clone(),
                        },
                        span: right.span,
                     id: Default::default() };
                    let r1 = self.add_premise_expr(&nl, subst);
                    let r2 = self.add_premise_expr(&nr, subst);
                    match (r1, r2) {
                        (Ok(()), _) | (_, Ok(())) => Ok(()),
                        (Err(e), Err(_)) => Err(e),
                    }
                }
                ExprKind::Unary {
                    op: UnOp::Not,
                    expr: double_inner,
                } => self.add_premise_expr(double_inner, subst),
                _ => {
                    self.dropped_premise = true;
                    Err("premise references non-SMT variable".into())
                }
            },
            _ => {
                self.dropped_premise = true;
                Err("premise references non-SMT variable".into())
            }
        }
    }

    pub(super) fn expr_vars_declared(
        &self,
        expr: &Expr,
        subst: &BTreeMap<String, String>,
        bound: &mut BTreeSet<String>,
    ) -> bool {
        match &expr.kind {
            ExprKind::Int(_)
            | ExprKind::UnitValue { .. }
            | ExprKind::Float(_)
            | ExprKind::Bool(_) => true,
            ExprKind::Ident(s) => {
                if s == "None"
                    || bound.contains(s)
                    || s.starts_with("__len__")
                    || s.starts_with("__set__")
                    || s.starts_with("old__")
                {
                    return true;
                }
                if s.starts_with("__arr__") {
                    return is_array_ident_sort_supported(&self.array_elem_sorts, s, subst);
                }
                if let Some(rep) = subst.get(s) {
                    if rep.starts_with("__arr__") {
                        return is_array_ident_sort_supported(&self.array_elem_sorts, rep, subst);
                    }
                    return rep.starts_with('(')
                        || bound.contains(rep)
                        || rep.starts_with("__len__")
                        || self.vars.contains_key(rep)
                        || self.adt_vars.contains_key(rep);
                }
                self.vars.contains_key(s)
                    || self.adt_vars.contains_key(s)
                    || self
                        .adt_registry
                        .lookup_variant(s)
                        .is_some_and(|vi| vi.field_sorts.is_empty())
            }
            ExprKind::Old(inner) => {
                let old_roots = derive_old_roots(&self.old_roots, &self.vars, &self.adt_vars);
                let mut imm_vars = self.immutable_vars.clone();
                imm_vars.extend(self.const_ints.keys().cloned());
                let mut declared_vars: BTreeSet<String> = self
                    .vars
                    .keys()
                    .chain(self.adt_vars.keys())
                    .cloned()
                    .collect();
                for (k, s) in &self.array_elem_sorts {
                    if *s != SmtArrayElemSort::Unsupported {
                        declared_vars.insert(k.clone());
                    }
                }
                let bound_vec: Vec<String> = bound.iter().cloned().collect();
                let rew = with_active_adt_registry(&self.adt_registry, || {
                    with_active_old_scope(&old_roots, &imm_vars, &declared_vars, || {
                        with_active_local_binders(&bound_vec, || {
                            rewrite_old_inner_expr(inner, subst, &self.type_aliases)
                        })
                    })
                });
                match rew {
                    Ok(rewritten) => self.expr_vars_declared(&rewritten, subst, bound),
                    Err(_) => false,
                }
            }
            ExprKind::Field { target, field } => {
                if let ExprKind::Ident(base) = &target.kind {
                    let full = format!("{}.{}", base, field);
                    let flat_full = smt_ident(&full);
                    if subst.contains_key(&full)
                        || self.vars.contains_key(&full)
                        || self.vars.contains_key(&flat_full)
                    {
                        return true;
                    }
                    if base == "self" {
                        if let Some(prefix) = subst.get("self") {
                            let resolved = format!("{}.{}", prefix, field);
                            return self.vars.contains_key(&resolved)
                                || self.vars.contains_key(&smt_ident(&resolved));
                        }
                        return self.vars.contains_key(field);
                    }
                    if let Some(prefix) = subst.get(base) {
                        if !prefix.starts_with('(') {
                            let resolved = format!("{}.{}", prefix, field);
                            return subst.contains_key(&resolved)
                                || self.vars.contains_key(&resolved)
                                || self.vars.contains_key(&smt_ident(&resolved));
                        }
                    }
                    if self
                        .adt_registry
                        .lookup_qualified(base, field)
                        .is_some_and(|vi| vi.field_sorts.is_empty())
                    {
                        return true;
                    }
                    return false;
                }
                if let ExprKind::Index { target: arr_t, index } = &target.kind {
                    return is_soa_field_sort_supported(&self.array_elem_sorts, arr_t, field, subst)
                        && self.expr_vars_declared(index, subst, bound);
                }
                if let Some((full, is_raw)) = resolve_smt_field_path(
                    &Expr {
                        kind: ExprKind::Field {
                            target: target.clone(),
                            field: field.clone(),
                        },
                        span: expr.span,
                        id: Default::default(),
                    },
                    subst,
                ) {
                    if is_raw
                        || subst.contains_key(&full)
                        || self.vars.contains_key(&full)
                        || self.vars.contains_key(&smt_ident(&full))
                    {
                        return true;
                    }
                }
                false
            }
            ExprKind::TupleIndex { target, index } => {
                if let ExprKind::Ident(base) = &target.kind {
                    let full = format!("{}.{}", base, index);
                    let flat = smt_ident(&full);
                    if subst.contains_key(&full)
                        || self.vars.contains_key(&full)
                        || self.vars.contains_key(&flat)
                    {
                        return true;
                    }
                    if let Some(prefix) = subst.get(base) {
                        if !prefix.starts_with('(') {
                            let resolved = format!("{}.{}", prefix, index);
                            let resolved_flat = smt_ident(&resolved);
                            return subst.contains_key(&resolved)
                                || self.vars.contains_key(&resolved)
                                || self.vars.contains_key(&resolved_flat);
                        }
                    }
                    return false;
                }
                if let Some((full, is_raw)) = resolve_smt_field_path(expr, subst) {
                    let flat = smt_ident(&full);
                    if is_raw
                        || subst.contains_key(&full)
                        || self.vars.contains_key(&full)
                        || self.vars.contains_key(&flat)
                    {
                        return true;
                    }
                }
                false
            }
            ExprKind::Index { target, index } => {
                let target_ok = is_index_target_sort_supported(&self.array_elem_sorts, target, subst)
                    && (!matches!(&target.kind, ExprKind::Old(_))
                        || matches!(&target.kind, ExprKind::Old(inner_t) if self.expr_vars_declared(
                            &Expr {
                                kind: ExprKind::Old(Box::new(Expr {
                                    kind: ExprKind::Index {
                                        target: inner_t.clone(),
                                        index: Box::new(Expr { kind: ExprKind::Int(0), span: index.span, id: Default::default() }),
                                    },
                                    span: expr.span,
                                    id: Default::default(),
                                })),
                                span: expr.span,
                                id: Default::default(),
                            },
                            subst,
                            bound,
                        )));
                target_ok && self.expr_vars_declared(index, subst, bound)
            }
            ExprKind::Unary { expr: inner, .. } | ExprKind::Cast { expr: inner, .. } => {
                self.expr_vars_declared(inner, subst, bound)
            }
            ExprKind::Binary { left, right, .. } => {
                self.expr_vars_declared(left, subst, bound)
                    && self.expr_vars_declared(right, subst, bound)
            }
            ExprKind::Quantifier {
                var,
                var_ty,
                triggers,
                lo,
                hi,
                body,
                ..
            } => {
                if var_ty.is_none()
                    && (!self.expr_vars_declared(lo, subst, bound)
                        || !self.expr_vars_declared(hi, subst, bound))
                {
                    return false;
                }
                let newly_inserted = bound.insert(var.clone());
                let ok = triggers
                    .iter()
                    .all(|t| self.expr_vars_declared(t, subst, bound))
                    && self.expr_vars_declared(body, subst, bound);
                if newly_inserted {
                    bound.remove(var);
                }
                ok
            }
            ExprKind::Call { callee, args } if is_list_view_call(callee, args.len()) => is_list_view_arg_declared(&args[0].value, &self.vars, subst),
            ExprKind::Call { callee, args } => {
                if let ExprKind::Field { target, field } = &callee.kind {
                    if args.is_empty() && matches!(field.as_str(), "raw" | "tag" | "is_finite" | "is_nan" | "is_infinite") {
                        return self.expr_vars_declared(target, subst, bound);
                    }
                    if args.is_empty() && matches!(field.as_str(), "min_value" | "max_value" | "shift_mask" | "zero" | "one") && matches!(&target.kind, ExprKind::Ident(_)) {
                        return true;
                    }
                    if field == "from_raw" && args.len() == 1 && matches!(&target.kind, ExprKind::Ident(tn) if self.bitfields.contains_key(tn)) {
                        return self.expr_vars_declared(&args[0].value, subst, bound);
                    }
                    if (field == "from" || field == "new") && args.len() == 1 {
                        let dname = match &target.kind {
                            ExprKind::Ident(n) => Some(n.as_str()),
                            ExprKind::GenericInst { expr: inner, .. } => match &inner.kind {
                                ExprKind::Ident(n) => Some(n.as_str()),
                                _ => None,
                            },
                            _ => None,
                        };
                        if let Some(n) = dname
                            && self.type_aliases.get(n).is_some_and(|ta| ta.is_distinct)
                            && !self.adt_registry.is_distinct_ctor_overridden(n, field)
                        {
                            return self.expr_vars_declared(&args[0].value, subst, bound);
                        }
                    }
                    if let ExprKind::Ident(ename) = &target.kind {
                        if self.adt_registry.lookup_qualified(ename, field).is_some() {
                            return args
                                .iter()
                                .all(|a| self.expr_vars_declared(&a.value, subst, bound));
                        }
                    }
                    if is_ghost_view_ctor_target(target, field, args.len()) {
                        return true;
                    }
                    if is_ghost_view_method_name(field, args.len())
                        && self.expr_vars_declared(target, subst, bound)
                    {
                        return args
                            .iter()
                            .all(|a| self.expr_vars_declared(&a.value, subst, bound));
                    }
                    if let Some(flat) = flatten_smt_field_path(target, subst)
                        && self.map_vars.contains(&flat)
                        && ((matches!(field.as_str(), "contains_key" | "has" | "get")
                            && args.len() == 1)
                            || (field == "get_or" && args.len() == 2))
                    {
                        return args
                            .iter()
                            .all(|a| self.expr_vars_declared(&a.value, subst, bound));
                    }
                    if matches!(field.as_str(), "len" | "byte_len" | "is_empty")
                        && args.is_empty()
                    {
                        if let ExprKind::Old(inner_t) = &target.kind {
                            let wrapped = Expr {
                                kind: ExprKind::Old(Box::new(Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Field {
                                                target: inner_t.clone(),
                                                field: field.clone(),
                                            },
                                            span: callee.span,
                                            id: callee.id,
                                        }),
                                        args: Vec::new(),
                                    },
                                    span: expr.span,
                                    id: expr.id,
                                })),
                                span: expr.span,
                                id: expr.id,
                            };
                            return self.expr_vars_declared(&wrapped, subst, bound);
                        }
                        if matches!(
                            &target.kind,
                            ExprKind::Ident(_)
                                | ExprKind::List(_)
                                | ExprKind::Str(_)
                                | ExprKind::Field { .. }
                        ) {
                            return true;
                        }
                        if is_smt_bytes_value_call(target) {
                            return self.expr_vars_declared(target, subst, bound);
                        }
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
                    {
                        if matches!(&target.kind, ExprKind::Ident(_) | ExprKind::Field { .. }) {
                            return self.expr_vars_declared(&args[0].value, subst, bound);
                        }
                        if is_smt_bytes_value_call(target) {
                            return self.expr_vars_declared(target, subst, bound)
                                && self.expr_vars_declared(&args[0].value, subst, bound);
                        }
                    }
                    if field == "get" && args.len() == 1 {
                        if is_smt_bytes_value_call(target) {
                            return self.expr_vars_declared(target, subst, bound)
                                && self.expr_vars_declared(&args[0].value, subst, bound);
                        }
                        if with_active_var_type_names(&self.var_type_names, || {
                            is_active_bytes_var(target, subst, &self.type_aliases)
                        }) {
                            return self.expr_vars_declared(&args[0].value, subst, bound);
                        }
                    }
                }
                if let ExprKind::Ident(fname) = &callee.kind {
                    if (fname == "len" || fname == "bytes_len") && args.len() == 1 {
                        if let ExprKind::Old(inner_t) = &args[0].value.kind {
                            let wrapped = Expr {
                                kind: ExprKind::Old(Box::new(Expr {
                                    kind: ExprKind::Call {
                                        callee: callee.clone(),
                                        args: vec![CallArg {
                                            name: None,
                                            value: (**inner_t).clone(),
                                        }],
                                    },
                                    span: expr.span,
                                    id: expr.id,
                                })),
                                span: expr.span,
                                id: expr.id,
                            };
                            return self.expr_vars_declared(&wrapped, subst, bound);
                        }
                        if matches!(
                            &args[0].value.kind,
                            ExprKind::Ident(_)
                                | ExprKind::List(_)
                                | ExprKind::Str(_)
                                | ExprKind::Field { .. }
                        ) {
                            return true;
                        }
                        if is_smt_bytes_value_call(&args[0].value) {
                            return self.expr_vars_declared(&args[0].value, subst, bound);
                        }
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
                            | "bytes_write_u16_le"
                            | "bytes_write_u16_be"
                            | "bytes_write_u32_le"
                            | "bytes_write_u32_be"
                            | "bytes_write_u64_le"
                            | "bytes_write_u64_be"
                            | "bytes_set"
                            | "bytes_filled"
                    ) && !args.is_empty()
                    {
                        // First arg of bytes_* (except bytes_filled) is a Bytes expression/ident
                        // whose SMT representation uses `__arr__*`/`__len__*` rather than the raw var.
                        let skip_first = fname != "bytes_filled"
                            && matches!(&args[0].value.kind, ExprKind::Ident(_) | ExprKind::Field { .. });
                        return args
                            .iter()
                            .skip(if skip_first { 1 } else { 0 })
                            .all(|a| self.expr_vars_declared(&a.value, subst, bound));
                    }
                    if matches!(
                        fname.as_str(),
                        "is_finite"
                            | "__smt_bind_eq"
                            | "__smt_const_array"
                            | "__smt_store"
                            | "__smt_list_get"
                            | "__smt_const_set"
                            | "__smt_set_store"
                            | "__smt_set_contains"
                            | "__smt_map_get"
                            | "__smt_map_get_or"
                            | "__smt_bytes_read_u16_le"
                            | "__smt_bytes_read_u16_be"
                            | "__smt_bytes_read_u32_le"
                            | "__smt_bytes_read_u32_be"
                            | "__smt_bytes_read_u64_le"
                            | "__smt_bytes_read_u64_be"
                            | "__smt_bytes_write_u16_le"
                            | "__smt_bytes_write_u16_be"
                            | "__smt_bytes_write_u32_le"
                            | "__smt_bytes_write_u32_be"
                            | "__smt_bytes_write_u64_le"
                            | "__smt_bytes_write_u64_be"
                            | "__smt_bytes_push_u8"
                            | "__smt_bytes_push_u16_le"
                            | "__smt_bytes_push_u16_be"
                            | "__smt_bytes_push_u32_le"
                            | "__smt_bytes_push_u32_be"
                            | "__smt_bytes_push_u64_le"
                            | "__smt_bytes_push_u64_be"
                            | "__smt_bytes_set_guarded"
                            | "Some"
                            | "Ok"
                            | "Err"
                            | "set_contains"
                            | "set_insert"
                            | "set_remove"
                            | "map_get"
                            | "map_contains"
                    ) || self.pure_fns.contains_key(fname)
                        || self.pure_fn_overloads.contains_key(fname)
                    {
                        return args
                            .iter()
                            .all(|a| self.expr_vars_declared(&a.value, subst, bound));
                    }
                }
                false
            }
            ExprKind::RecordLit { name, fields, .. } => {
                self.bitfields.contains_key(name)
                    && fields.iter().all(|(_, e)| self.expr_vars_declared(e, subst, bound))
            }
            ExprKind::If { cond, then_block, else_branch } => {
                self.expr_vars_declared(cond, subst, bound)
                    && self.block_vars_declared(then_block, subst, bound)
                    && else_branch.as_deref().is_none_or(|e| self.expr_vars_declared(e, subst, bound))
            }
            ExprKind::MatchPred { scrutinee, .. } => self.expr_vars_declared(scrutinee, subst, bound),
            ExprKind::Match { scrutinee, arms } => {
                if !self.expr_vars_declared(scrutinee, subst, bound) {
                    return false;
                }
                fn collect_pat_binds(pat: &Pattern, out: &mut Vec<String>) {
                    match pat {
                        Pattern::Ident(v, _) if v != "_" => out.push(v.clone()),
                        Pattern::Variant { binding: Some(b), .. } if b != "_" => out.push(b.clone()),
                        Pattern::VariantMulti { patterns, .. } => {
                            for p in patterns {
                                collect_pat_binds(p, out);
                            }
                        }
                        Pattern::Bind { name, pat, .. } => {
                            if name != "_" {
                                out.push(name.clone());
                            }
                            collect_pat_binds(pat, out);
                        }
                        Pattern::Tuple(ps, _) => {
                            for p in ps {
                                collect_pat_binds(p, out);
                            }
                        }
                        Pattern::Record { fields, .. } => {
                            for (_, p) in fields {
                                collect_pat_binds(p, out);
                            }
                        }
                        _ => {}
                    }
                }
                for arm in arms {
                    let mut pat_binds = Vec::new();
                    for p in &arm.patterns {
                        collect_pat_binds(p, &mut pat_binds);
                    }
                    let mut newly_bound = Vec::new();
                    for b in pat_binds {
                        if bound.insert(b.clone()) {
                            newly_bound.push(b);
                        }
                    }
                    let arm_ok = arm
                        .guard
                        .as_ref()
                        .is_none_or(|g| self.expr_vars_declared(g, subst, bound))
                        && self.expr_vars_declared(&arm.body, subst, bound);
                    for b in newly_bound {
                        bound.remove(&b);
                    }
                    if !arm_ok {
                        return false;
                    }
                }
                true
            }
            ExprKind::Block(blk) | ExprKind::Wrapping(blk) => self.block_vars_declared(blk, subst, bound),
            _ => false,
        }
    }

    pub fn set_goal_expr(&mut self, expr: &Expr, subst: &BTreeMap<String, String>) -> Result<(), String> {
        let canon = self.canonicalize_expr_calls_with_subst(expr, subst);
        if let Some(missing) = self.find_undefined_callee(&canon) {
            return Err(format!(
                "goal references function `{}` which has no SMT definition",
                missing
            ));
        }
        let encoded = self.encode_expr(&canon, subst)?;
        self.goal = self.coerce_query_term_to_bool(&canon, encoded, subst);
        self.raw_goal = Some((canon, subst.clone()));
        Ok(())
    }

    /// Renders the shared SMT-LIB2 preamble (`(set-logic ...)`, solver options, referenced ADTs,
    /// referenced pure functions, referenced variable declarations, `__len__` bounds, auto-opaque
    /// contract axioms, and asserted premises) for one or more target `goals`.
    ///
    /// Dead declarations and unused ADT/Option/Result definitions are omitted so logic
    /// classification selects the tightest sound theory (`QF_LIA`, `QF_AUFLIA`, `QF_BV`, etc.).
    pub fn render_smtlib_preamble_for_goals(
        &self,
        goals: &[&str],
    ) -> Result<String, String> {
        let mut query_tokens = BTreeSet::new();
        for s in self
            .premises
            .iter()
            .map(String::as_str)
            .chain(goals.iter().copied())
        {
            collect_smt_tokens(s, &mut query_tokens);
        }
        let ref_pure_fns = self.referenced_pure_fns_from_tokens(&query_tokens);

        let mut pure_fn_defs = String::new();
        let mut auto_opaque_emitted: Vec<FnDecl> = Vec::new();
        let mut emitted_pure_fns: BTreeSet<String> = BTreeSet::new();
        if !ref_pure_fns.is_empty() {
            let subset: BTreeMap<String, FnDecl> = ref_pure_fns
                .iter()
                .filter_map(|n| self.pure_fns.get(n).map(|f| (n.clone(), f.clone())))
                .collect();
            let ordered = order_pure_fns(&subset);
            let float_fns = self.float_fn_sorts();
            let fn_param_sorts = self.fn_param_sorts();
            let mut emitted = BTreeSet::new();
            with_active_ptr_width_bits(self.ptr_width_bits, || with_active_adt_registry(&self.adt_registry, || {
                for f in ordered {
                    if self.is_effectively_opaque(&f) {
                        let is_auto = self.auto_opaque_fns.contains(&f.name)
                            && !is_fn_opaque(&f)
                            && !self.revealed_fns.contains(&f.name);
                        if self.adt_registry.fn_uses_adt(&f, &self.type_aliases) {
                            if let (Ok(ps), Some(Ok(rs))) = (
                                f.params
                                    .iter()
                                    .map(|p| {
                                        self.adt_registry
                                            .smt_sort_str_for_type(&p.ty, &self.type_aliases)
                                    })
                                    .collect::<Result<Vec<_>, _>>(),
                                f.ret_ty.as_ref().map(|rt| {
                                    self.adt_registry
                                        .smt_sort_str_for_type(rt, &self.type_aliases)
                                }),
                            ) {
                                pure_fn_defs.push_str(&format!(
                                    "(declare-fun {} ({}) {})\n",
                                    smt_ident(&f.name),
                                    ps.join(" "),
                                    rs
                                ));
                                emitted.insert(f.name.clone());
                            }
                        } else if let Ok(decl) = encode_opaque_pure_fn_decl(&f, &self.type_aliases)
                        {
                            pure_fn_defs.push_str(&decl);
                            pure_fn_defs.push('\n');
                            emitted.insert(f.name.clone());
                            if is_auto {
                                auto_opaque_emitted.push(f.clone());
                            }
                        }
                        continue;
                    }
                    let mut deps = Vec::new();
                    collect_calls_in_block(&f.body, &mut deps);
                    let is_rec = deps.iter().any(|d| d == &f.name);
                    let other_deps_ready = deps.iter().all(|d| {
                        d == &f.name
                            || emitted.contains(d)
                            || self.adt_registry.lookup_variant(d).is_some()
                    });
                    if !other_deps_ready {
                        continue;
                    }
                    if self.adt_registry.fn_uses_adt(&f, &self.type_aliases) {
                        if let Ok(def) = self.adt_registry.encode_adt_pure_fn(
                            &f,
                            is_rec,
                            &float_fns,
                            &fn_param_sorts,
                            &self.type_aliases,
                        ) {
                            pure_fn_defs.push_str(&def);
                            pure_fn_defs.push('\n');
                            emitted.insert(f.name.clone());
                        }
                        continue;
                    }
                    let mut fn_int_kinds = (*self.const_int_kinds).clone();
                    fn_int_kinds.extend(collect_fn_param_int_kinds(&f, &self.type_aliases, self.ptr_width_bits));
                    let fn_bound_vars: BTreeSet<String> =
                        f.params.iter().map(|p| p.name.clone()).collect();
                    if !is_rec {
                        if let Ok(def) = with_active_bound_vars(&fn_bound_vars, || {
                            with_active_int_var_kinds(&fn_int_kinds, || {
                                encode_pure_fn_with_aliases(
                                    &f,
                                    &float_fns,
                                    &fn_param_sorts,
                                    &self.type_aliases,
                                )
                            })
                        }) {
                            pure_fn_defs.push_str(&def);
                            pure_fn_defs.push('\n');
                            emitted.insert(f.name.clone());
                        }
                    } else if let Ok(defs) = with_active_bound_vars(&fn_bound_vars, || {
                        with_active_int_var_kinds(&fn_int_kinds, || {
                            encode_recursive_pure_fn_with_aliases(
                                &f,
                                4,
                                &float_fns,
                                &fn_param_sorts,
                                &self.type_aliases,
                            )
                        })
                    }) {
                        pure_fn_defs.push_str(&defs);
                        pure_fn_defs.push('\n');
                        emitted.insert(f.name.clone());
                    }
                }
            }));
            emitted_pure_fns = emitted;
        }

        let mut auto_opaque_axioms = String::new();
        for f in &auto_opaque_emitted {
            for ax in self.encode_auto_opaque_contract_axioms(f, &emitted_pure_fns) {
                auto_opaque_axioms.push_str(&ax);
            }
        }

        // Exact token usage across premises, goals, emitted pure-fn defs, and auto-opaque axioms.
        let mut used_tokens = query_tokens;
        if !pure_fn_defs.is_empty() {
            collect_smt_tokens(&pure_fn_defs, &mut used_tokens);
        }
        if !auto_opaque_axioms.is_empty() {
            collect_smt_tokens(&auto_opaque_axioms, &mut used_tokens);
        }

        let mut body = String::new();

        // Emit ONLY referenced user-defined ADT `(declare-datatypes ...)` before pure functions.
        if !self.adt_registry.is_empty() {
            let mut needed_adts: BTreeSet<String> = self
                .adt_vars
                .iter()
                .filter_map(|(name, ename)| {
                    used_tokens
                        .contains(&smt_ident(name))
                        .then(|| ename.clone())
                })
                .collect();
            collect_adt_array_needed_enums(
                &self.array_elem_sorts,
                &self.adt_registry,
                &used_tokens,
                &mut needed_adts,
            );
            for s in self
                .premises
                .iter()
                .map(String::as_str)
                .chain(goals.iter().copied())
                .chain(std::iter::once(pure_fn_defs.as_str()))
                .chain(std::iter::once(auto_opaque_axioms.as_str()))
            {
                self.adt_registry
                    .collect_referenced_enums_in_str(s, &mut needed_adts);
            }
            for fname in &ref_pure_fns {
                if let Some(f) = self.pure_fns.get(fname) {
                    for p in &f.params {
                        if let Some(en) = self
                            .adt_registry
                            .adt_name_for_type(&p.ty, &self.type_aliases)
                        {
                            needed_adts.insert(en);
                        }
                    }
                    if let Some(rt) = &f.ret_ty {
                        if let Some(en) = self
                            .adt_registry
                            .adt_name_for_type(rt, &self.type_aliases)
                        {
                            needed_adts.insert(en);
                        }
                    }
                }
            }
            if !needed_adts.is_empty() {
                body.push_str(&self.adt_registry.render_declare_datatypes(&needed_adts));
            }
        }

        // Auto-declare non-negative `__len__*`, `(Array Int Int)` `__arr__*`, `(Array Int Bool)`
        // `__set__*`, and built-in Option/Result ADTs ONLY when actually referenced.
        let mut auto_len_vars = BTreeSet::new();
        let mut auto_bound_vars = BTreeSet::new();
        let mut auto_arr_vars = BTreeSet::new();
        let mut auto_set_vars = BTreeSet::new();
        let mut uses_opt_adt = self
            .vars
            .iter()
            .any(|(n, s)| *s == SmtSort::OptionInt && used_tokens.contains(&smt_ident(n)));
        let mut uses_res_adt = self
            .vars
            .iter()
            .any(|(n, s)| *s == SmtSort::ResultInt && used_tokens.contains(&smt_ident(n)));
        for s in self
            .premises
            .iter()
            .map(String::as_str)
            .chain(goals.iter().copied())
            .chain(std::iter::once(auto_opaque_axioms.as_str()))
        {
            collect_prefixed_symbols(s, "__len__", &mut auto_len_vars);
            collect_prefixed_symbols(s, "__arr__", &mut auto_arr_vars);
            collect_prefixed_symbols(s, "__set__", &mut auto_set_vars);
            collect_prefixed_symbols(s, "__taut_min_value__", &mut auto_bound_vars);
            collect_prefixed_symbols(s, "__taut_max_value__", &mut auto_bound_vars);
        }
        let mut uses_partial_eq = false;
        for s in self
            .premises
            .iter()
            .map(String::as_str)
            .chain(goals.iter().copied())
            .chain(std::iter::once(pure_fn_defs.as_str()))
            .chain(std::iter::once(auto_opaque_axioms.as_str()))
        {
            if s.contains("TN_Some") || s.contains("TN_None") || s.contains("TautOptionInt") {
                uses_opt_adt = true;
            }
            if s.contains("TN_Ok") || s.contains("TN_Err") || s.contains("TautResultInt") {
                uses_res_adt = true;
            }
            if s.contains("__taut_partial_eq") {
                uses_partial_eq = true;
            }
        }
        if uses_partial_eq {
            body.push_str("(declare-fun __taut_partial_eq (Int Int) Bool)\n");
            body.push_str("(assert (forall ((__peq_a Int) (__peq_b Int)) (= (__taut_partial_eq __peq_a __peq_b) (__taut_partial_eq __peq_b __peq_a))))\n");
        }
        if uses_opt_adt {
            body.push_str(
                "(declare-datatypes ((TautOptionInt 0)) (((TN_None) (TN_Some (tn_some_val Int)))))\n",
            );
        }
        if uses_res_adt {
            body.push_str(
                "(declare-datatypes ((TautResultInt 0)) (((TN_Ok (tn_ok_val Int)) (TN_Err (tn_err_val Int)))))\n",
            );
        }
        body.push_str(&pure_fn_defs);

        let mut all_vars = self.vars.clone();
        for lv in auto_len_vars.iter().chain(auto_bound_vars.iter()) {
            all_vars.entry(lv.clone()).or_insert(SmtSort::Int);
        }
        for av in &auto_arr_vars {
            all_vars.entry(av.clone()).or_insert(SmtSort::IntArray);
        }
        for sv in &auto_set_vars {
            all_vars.entry(sv.clone()).or_insert(SmtSort::IntSet);
        }

        let mut emitted_consts: BTreeSet<String> = BTreeSet::new();
        for (name, ename) in &self.adt_vars {
            let sym = smt_ident(name);
            if !used_tokens.contains(&sym) {
                continue;
            }
            if let Some(decl) = self.adt_registry.enums.get(ename) {
                if emitted_consts.insert(sym.clone()) {
                    body.push_str(&format!("(declare-const {} {})\n", sym, decl.sort_sym));
                }
            }
        }
        emit_typed_array_and_oob_decls(
            &self.array_elem_sorts,
            &self.adt_registry,
            &used_tokens,
            &mut emitted_consts,
            &mut body,
        )?;
        for (name, sort) in &all_vars {
            let sym = smt_ident(name);
            if !used_tokens.contains(&sym) {
                continue;
            }
            if emitted_consts.insert(sym.clone()) {
                body.push_str(&format!("(declare-const {} {})\n", sym, sort.as_str()));
            }
        }
        for lv in &auto_len_vars {
            let sym = smt_ident(lv);
            if !emitted_consts.contains(&sym) {
                continue;
            }
            body.push_str(&format!(
                "(assert (and (>= {} 0) (<= {} {})))\n",
                sym,
                sym,
                i64::MAX
            ));
        }
        body.push_str(&auto_opaque_axioms);
        for p in &self.premises {
            body.push_str(&format!("(assert {})\n", p));
        }

        let mut logic_parts: Vec<&str> = Vec::with_capacity(1 + goals.len());
        logic_parts.push(&body);
        logic_parts.extend(goals.iter().copied());
        let logic = slice::classify_smt_logic(&logic_parts);

        let fp_syms = if self.uses_ieee_fp() {
            self.collect_fp_symbols()
        } else {
            BTreeSet::new()
        };
        let goal_uses_fp = self.uses_ieee_fp()
            && goals
                .iter()
                .any(|g| Self::smt_expr_uses_fp(g, &fp_syms));
        let body_uses_fp = logic == "QF_FP"
            || body.contains("(_ FloatingPoint")
            || body.contains(" Float64)")
            || body.contains(" Float32)")
            || body.contains("to_fp")
            || body.contains("(fp.")
            || body.contains("(fp ");
        let eff_rlimit = if goal_uses_fp || (!self.speculative && body_uses_fp) {
            self.rlimit.max(5_000_000)
        } else {
            self.rlimit
        };

        // DEF-196: Emit a conservative wall-clock `:timeout` circuit breaker alongside `:rlimit`
        // so Z3 4.8.12 cannot hang in quantifier/int2bv loops when `:rlimit` is bypassed; `:rlimit`
        // still fires first deterministically on normal queries.
        let eff_timeout_ms: u64 = if self.speculative { 1_500 } else { 15_000 };
        let mut out = String::with_capacity(body.len() + 160);
        out.push_str(&format!("(set-logic {})\n", logic));
        out.push_str(&format!("(set-option :rlimit {})\n", eff_rlimit));
        out.push_str(&format!("(set-option :timeout {})\n", eff_timeout_ms));
        out.push_str(&format!(
            "(set-option :smt.random_seed {})\n",
            super::effective_smt_random_seed()
        ));
        out.push_str(&body);
        Ok(out)
    }

    pub fn render_smtlib_parts(&self) -> Result<(String, String), String> {
        let preamble = self.render_smtlib_preamble_for_goals(&[self.goal.as_str()])?;
        Ok((preamble, self.goal.clone()))
    }

    pub fn render_smtlib(&self) -> Result<String, String> {
        let (mut out, goal) = self.render_smtlib_parts()?;
        out.push_str(&format!("(assert (not {}))\n", goal));
        out.push_str("(check-sat)\n");
        Ok(out)
    }

    pub(super) fn collect_fp_symbols(&self) -> BTreeSet<String> {
        let mut fp_syms = BTreeSet::new();
        for (name, sort) in &self.vars {
            if sort.is_fp() {
                fp_syms.insert(smt_ident(name));
            }
        }
        for (name, sort) in self.float_fn_sorts().iter() {
            if sort.is_fp() {
                fp_syms.insert(smt_ident(name));
            }
        }
        fp_syms
    }

    pub(super) fn smt_expr_uses_fp(s: &str, fp_syms: &BTreeSet<String>) -> bool {
        if s.contains("(fp ") || s.contains("fp.") || s.contains("to_fp") || s.contains("abs_f") {
            return true;
        }
        if fp_syms.is_empty() {
            return false;
        }
        let mut toks = BTreeSet::new();
        collect_smt_tokens(s, &mut toks);
        toks.iter().any(|t| fp_syms.contains(t))
    }

    /// Execute Z3 with Contract-Summary-First (Auto-Opaque), Sound Monotonicity Cone-of-Influence
    /// fast path, Canonical SHA-256 VC caching, and strict Fail-Closed semantics.
    pub fn solve(&self) -> SmtOutcome {
        self.solve_with_auto_opaque()
    }

    pub(super) fn solve_direct(&self) -> SmtOutcome {
        if slice::opt_only_goal_has_unconstrained_int_symbol(self, &self.goal) {
            taut_lean_smt::record_opt_prescreen_skip();
            return SmtOutcome::Unknown(
                "opt-only pre-screen: goal depends on unconstrained Int symbol".to_string(),
            );
        }
        // Sound Monotonicity Quantifier-Free Fast Path:
        // If the goal is quantifier-free and some premises contain `forall`/`exists` (such as
        // refined `List[RefinedElem]` element axioms), try solving without quantified premises first.
        // Dropping premises is strictly sound (`Γ_qf ⊢ φ => Γ ⊢ φ`), keeps Z3 inside deterministic
        // `QF_LIA`/`QF_NIA` (`nlsat`) without MBQI/E-matching seed sensitivity across Z3 versions,
        // and falls back seamlessly to the full quantified query whenever quantifiers are needed.
        let goal_has_quant = self.goal.contains("(forall ") || self.goal.contains("(exists ");
        if !goal_has_quant
            && self
                .premises
                .iter()
                .any(|p| p.contains("(forall ") || p.contains("(exists "))
        {
            let mut qf_q = self.clone();
            qf_q.allow_concrete_probe = false;
            qf_q.need_model = false;
            qf_q.premises
                .retain(|p| !p.contains("(forall ") && !p.contains("(exists "));
            if qf_q.solve() == SmtOutcome::Proved {
                return SmtOutcome::Proved;
            }
        }
        // Sound Monotonicity COI + Non-FP Fast Path (MUST run BEFORE exact QF_BV!):
        // If `Γ' ⊆ Γ` already proves `φ` (`UNSAT(Γ' ∧ ¬φ)`), then `Γ ⊢ φ` holds mathematically!
        // Running COI BEFORE `bv::try_solve_exact_qfbv` prevents an unrelated earlier bitwise
        // `int2bv` premise (e.g. SipHash/register bitmask) from triggering full-premise QF_BV
        // bit-blasting on every linear array-bounds check in the same function.
        // Soundness & Completeness: whenever `!self.speculative`, any non-`Proved` sliced result
        // (`Counterexample` or `Unknown`) ALWAYS retries against the full unsliced premise set.
        if self.premises.len() >= 2 {
            let uses_fp = self.uses_ieee_fp();
            let fp_syms = if uses_fp {
                self.collect_fp_symbols()
            } else {
                BTreeSet::new()
            };
            let goal_uses_fp = uses_fp && Self::smt_expr_uses_fp(&self.goal, &fp_syms);
            let drop_fp = uses_fp && !goal_uses_fp;
            let coi = slice::cone_of_influence_premises_for_goals_ex(
                self,
                &[self.goal.as_str()],
                drop_fp,
                &fp_syms,
            );
            if coi.weakened {
                let mut fast_q = self.clone();
                fast_q.allow_concrete_probe = false;
                fast_q.need_model = false;
                fast_q.premises = coi.premises;
                if fast_q.speculative
                    && !coi.lossy_connected
                    && slice::opt_only_goal_has_unconstrained_int_symbol(&fast_q, &fast_q.goal)
                {
                    taut_lean_smt::record_opt_prescreen_skip();
                    return SmtOutcome::Unknown(
                        "opt-only pre-screen (post-COI): goal depends on unconstrained Int symbol"
                            .to_string(),
                    );
                }
                let fast_has_bv = fast_q.goal.contains("int2bv")
                    || fast_q.premises.iter().any(|p| p.contains("int2bv"));
                if !fast_has_bv {
                    // Drop unpruned raw premises/bindings so `solve_rendered()` cannot
                    // spuriously invoke `bv::try_solve_exact_qfbv` on unrelated bitwise ops.
                    fast_q.raw_premises.clear();
                    fast_q.raw_bindings.clear();
                }
                if (fast_has_bv || bv::query_prefers_qfbv(&fast_q))
                    && let Some(bv_out) = bv::try_solve_exact_qfbv(&fast_q)
                {
                    if bv_out == SmtOutcome::Proved {
                        return SmtOutcome::Proved;
                    }
                    if self.speculative && !coi.lossy_connected {
                        return bv_out;
                    }
                }
                let fast_out = fast_q.solve_rendered();
                if fast_out == SmtOutcome::Proved {
                    return SmtOutcome::Proved;
                }
                if taut_lean_smt::is_stage1_weakened_sat_outcome(&fast_out)
                    && !coi.lossy_connected
                {
                    return fast_out;
                }
                // For optimization-only speculative queries (e.g. bounds-check elision),
                // if the complete transitive COI already hit Unknown or Counterexample
                // without dropping/abstracting any symbol-connected FP premise, adding
                // disconnected premises will not help except on dead-code contradictions;
                // skip redundant full-premise Z3 retry.
                // Mandatory (`!self.speculative`) queries ALWAYS fall through to full premises!
                if self.speculative && !coi.lossy_connected {
                    return fast_out;
                }
            }
        }
        // Exact Fixed-Width QF_BV Fast Path (D-57):
        // When premises/goal or referenced pure helpers involve bitwise/bit-packing/bitfield
        // operations, solving directly in pure `QF_BV` avoids Z3's mixed-theory `unknown`
        // AND yields exact runnable decimal counterexamples in ~1 ms.
        if (self.goal.contains("int2bv")
            || self.premises.iter().any(|p| p.contains("int2bv"))
            || bv::query_prefers_qfbv(self))
            && let Some(bv_out) = bv::try_solve_exact_qfbv(self)
        {
            return bv_out;
        }
        let out = self.solve_rendered();
        // Sound Monotonicity fallback when a quantified goal (e.g. `!(exists x UInt8 { ... })`
        // or `forall x UInt8 { ... }` using `int2bv`) hits `Unknown` due to unrelated quantified
        // premises (such as `List[UInt8]` element-bounds `forall` axioms): dropping quantified
        // premises is strictly sound (`Γ_qf ⊢ φ => Γ ⊢ φ`) and NEVER returns Counterexample!
        if matches!(out, SmtOutcome::Unknown(_))
            && goal_has_quant
            && self
                .premises
                .iter()
                .any(|p| p.contains("(forall ") || p.contains("(exists "))
        {
            let mut qf_q = self.clone();
            qf_q.allow_concrete_probe = false;
            qf_q.need_model = false;
            qf_q.premises
                .retain(|p| !p.contains("(forall ") && !p.contains("(exists "));
            if qf_q.solve_rendered() == SmtOutcome::Proved {
                return SmtOutcome::Proved;
            }
        }
        out
    }

    pub(super) fn solve_rendered(&self) -> SmtOutcome {
        let t_enc = telemetry::start_timer_if_enabled();
        let script = match self.render_smtlib() {
            Ok(s) => s,
            Err(e) => return SmtOutcome::Unknown(format!("SMT encoding unsupported: {}", e)),
        };
        let enc_us = telemetry::elapsed_us(t_enc);
        let mut hasher = Sha256::new();
        hasher.update(script.as_bytes());
        let hash = format!("{:x}", hasher.finalize());
        let fetch_model = self.need_model && !self.speculative;
        let mode = taut_lean_smt::active_smt_engine();
        let cache_key = taut_lean_smt::vc_cache_key_for_mode(&hash, mode);
        let nm_hash = cache_key
            .as_ref()
            .filter(|_| !fetch_model)
            .map(|ck| format!("nm:{}", ck));

        if let Some(ref ck) = cache_key {
            let guard = cache().lock().unwrap();
            if let Some(hit) = guard
                .get(ck)
                .cloned()
                .or_else(|| nm_hash.as_ref().and_then(|k| guard.get(k).cloned()))
            {
                drop(guard);
                if hit == SmtOutcome::Proved {
                    maybe_record_proved_cert(&hash, &script);
                }
                return hit;
            }
        }

        if let Some(ce) = probe::try_probe_smt_counterexample(self) {
            let outcome = SmtOutcome::Counterexample(ce);
            if let Some(ck) = cache_key {
                insert_vc_cache(ck, outcome.clone());
            }
            return outcome;
        }

        let initial_outcome = taut_lean_smt::solve_smt_script_with_ctx(
            &script,
            &self.vars,
            fetch_model,
            fetch_model,
            self.speculative,
            self.skip_z3_on_weakened_sat,
            telemetry::TelemetryQueryCtx::new("single", self.speculative, fetch_model, enc_us),
        );
        if taut_lean_smt::is_stage1_weakened_sat_outcome(&initial_outcome) {
            return initial_outcome;
        }
        if matches!(initial_outcome, SmtOutcome::Unknown(_))
            && (self.goal.contains("int2bv")
                || self.premises.iter().any(|p| p.contains("int2bv"))
                || bv::query_prefers_qfbv(self))
            && let Some(bv_out) = bv::try_solve_exact_qfbv(self)
        {
            return bv_out;
        }
        let (outcome, proved_script) = z3_driver::run_z3_with_fallback_retries(
            &script,
            &self.vars,
            fetch_model,
            fetch_model,
            self.speculative,
            &self.goal,
            initial_outcome,
        );
        if outcome == SmtOutcome::Proved {
            maybe_record_proved_cert(&hash, &proved_script);
        }
        // Cache definite answers (Proved / Counterexample) AND deterministic Z3 solver-limit
        // unknowns (`z3 returned \`unknown\` (Fail-Closed)` for a fixed `:rlimit` & `:smt.random_seed`),
        // while NEVER caching transient/environment errors (missing `z3`, spawn failure, EOF, syntax error)!
        // Keep un-fetched (`!fetch_model`) counterexamples strictly segregated under `nm:{hash}` so
        // callers needing shrunk counterexample models never read an empty model from cache.
        let is_deterministic_unknown = matches!(
            &outcome,
            SmtOutcome::Unknown(msg) if msg == "z3 returned `unknown` (Fail-Closed)"
        );
        if let Some(ck) = cache_key {
            match &outcome {
                SmtOutcome::Proved => insert_vc_cache(ck, outcome.clone()),
                SmtOutcome::Counterexample(_) => {
                    let key = nm_hash.unwrap_or(ck);
                    insert_vc_cache(key, outcome.clone());
                }
                SmtOutcome::Unknown(_) if is_deterministic_unknown => {
                    insert_vc_cache(ck, outcome.clone());
                }
                SmtOutcome::Unknown(_) => {}
            }
        }
        outcome
    }
}

struct UndefinedCalleeFinder<'a> {
    query: &'a SmtQuery,
    missing: Option<String>,
}

impl<'ast> AstVisitor<'ast> for UndefinedCalleeFinder<'_> {
    fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        if self.missing.is_some() {
            return;
        }
        if let Stmt::Let { value, .. }
        | Stmt::Return { value: Some(value), .. }
        | Stmt::Expr { expr: value, .. } = stmt
        {
            self.visit_expr(value);
        }
    }
    fn visit_expr(&mut self, expr: &'ast Expr) {
        if self.missing.is_some() {
            return;
        }
        match &expr.kind {
            ExprKind::Call { callee, args } if is_list_view_call(callee, args.len()) => self.visit_expr(&args[0].value),
            ExprKind::Call { callee, args } => {
                if let ExprKind::Field { target, field } = &callee.kind {
                    if (field == "raw" || field == "tag") && args.is_empty() {
                        self.visit_expr(target);
                        return;
                    }
                    if (field == "from" || field == "new") && args.len() == 1 {
                        let dname = match &target.kind {
                            ExprKind::Ident(n) => Some(n.as_str()),
                            ExprKind::GenericInst { expr: inner, .. } => match &inner.kind {
                                ExprKind::Ident(n) => Some(n.as_str()),
                                _ => None,
                            },
                            _ => None,
                        };
                        if let Some(n) = dname
                            && self.query.type_aliases.get(n).is_some_and(|ta| ta.is_distinct)
                            && !self.query.adt_registry.is_distinct_ctor_overridden(n, field)
                        {
                            self.visit_expr(&args[0].value);
                            return;
                        }
                    }
                    if let ExprKind::Ident(ename) = &target.kind
                        && self.query.adt_registry.lookup_qualified(ename, field).is_some()
                    {
                        args.iter().for_each(|a| self.visit_expr(&a.value));
                        return;
                    }
                    if is_ghost_view_ctor_target(target, field, args.len()) {
                        return;
                    }
                    if is_ghost_view_method_name(field, args.len()) {
                        self.visit_expr(target);
                        args.iter().for_each(|a| self.visit_expr(&a.value));
                        return;
                    }
                    if matches!(field.as_str(), "len" | "byte_len" | "is_empty") && args.is_empty()
                    {
                        if matches!(
                            &target.kind,
                            ExprKind::Ident(_)
                                | ExprKind::List(_)
                                | ExprKind::Str(_)
                                | ExprKind::Field { .. }
                        ) {
                            return;
                        }
                        if is_smt_bytes_value_call(target) {
                            self.visit_expr(target);
                            return;
                        }
                    }
                    if ((matches!(field.as_str(), "contains_key" | "has") && args.len() == 1)
                        || (field == "get_or" && args.len() == 2))
                        && matches!(&target.kind, ExprKind::Ident(_) | ExprKind::Field { .. })
                    {
                        for a in args {
                            self.visit_expr(&a.value);
                        }
                        return;
                    }
                    if matches!(
                        field.as_str(),
                        "read_u16_le"
                            | "read_u16_be"
                            | "read_u32_le"
                            | "read_u32_be"
                            | "read_u64_le"
                            | "read_u64_be"
                            | "get"
                    ) && args.len() == 1
                    {
                        if matches!(&target.kind, ExprKind::Ident(_) | ExprKind::Field { .. }) {
                            self.visit_expr(&args[0].value);
                            return;
                        }
                        if is_smt_bytes_value_call(target) {
                            self.visit_expr(target);
                            self.visit_expr(&args[0].value);
                            return;
                        }
                    }
                }
                if let ExprKind::Ident(fname) = &callee.kind
                    && !SmtQuery::is_builtin_smt_fn(fname)
                    && !self.query.pure_fns.contains_key(fname)
                    && self.query.adt_registry.lookup_variant(fname).is_none()
                {
                    self.missing = Some(fname.clone());
                    return;
                }
                args.iter().for_each(|a| self.visit_expr(&a.value));
            }
            ExprKind::Quantifier { lo, hi, body, .. } => {
                self.visit_expr(lo);
                self.visit_expr(hi);
                self.visit_expr(body);
            }
            ExprKind::Binary { .. }
            | ExprKind::Unary { .. }
            | ExprKind::Cast { .. }
            | ExprKind::MatchPred { .. }
            | ExprKind::Old(_)
            | ExprKind::Field { .. }
            | ExprKind::Index { .. }
            | ExprKind::If { .. }
            | ExprKind::Match { .. }
            | ExprKind::Block(_)
            | ExprKind::Wrapping(_) => walk_expr(self, expr),
            _ => {}
        }
    }
}

