use super::*;

impl CheckerCtx {
    pub(super) fn type_depends_on_active_tparam(&self, ty: &TypeExpr) -> bool {
        if self.fn_state.cur_type_params.is_empty() {
            return false;
        }
        match ty {
            TypeExpr::Named { name, args, .. } => {
                self.fn_state.cur_type_params.contains(name)
                    || name
                        .split_once('.')
                        .is_some_and(|(head, _)| self.fn_state.cur_type_params.contains(head))
                    || args.iter().any(|a| self.type_depends_on_active_tparam(a))
            }
            TypeExpr::Dyn { args, .. } => args.iter().any(|a| self.type_depends_on_active_tparam(a)),
            TypeExpr::Tuple(es, _) => es.iter().any(|e| self.type_depends_on_active_tparam(e)),
            TypeExpr::Fn { params, ret, .. } => {
                params.iter().any(|p| self.type_depends_on_active_tparam(p))
                    || ret
                        .as_deref()
                        .is_some_and(|r| self.type_depends_on_active_tparam(r))
            }
            TypeExpr::Array { elem, .. } => self.type_depends_on_active_tparam(elem),
        }
    }

    pub(super) fn record_proved_safe_index(&mut self, id: NodeId) {
        match &self.fn_state.cur_proof_inst {
            Some(inst) => {
                self.acc.proved_safe_indices.insert_inst(id, inst.clone());
            }
            None => {
                self.acc.proved_safe_indices.insert_poly(id);
            }
        }
    }

    pub(super) fn record_proved_no_overflow(&mut self, id: NodeId, ty_depends_on_tparam: bool) {
        if ty_depends_on_tparam && self.fn_state.cur_proof_inst.is_none() {
            return;
        }
        match &self.fn_state.cur_proof_inst {
            Some(inst) => {
                self.acc.proved_no_overflow.insert_inst(id, inst.clone());
            }
            None => {
                self.acc.proved_no_overflow.insert_poly(id);
            }
        }
    }

    pub(super) fn record_proved_nonzero_div(&mut self, id: NodeId, ty_depends_on_tparam: bool) {
        if ty_depends_on_tparam && self.fn_state.cur_proof_inst.is_none() {
            return;
        }
        match &self.fn_state.cur_proof_inst {
            Some(inst) => {
                self.acc.proved_nonzero_divs.insert_inst(id, inst.clone());
            }
            None => {
                self.acc.proved_nonzero_divs.insert_poly(id);
            }
        }
    }

    pub(super) fn record_infallible_cast(&mut self, id: NodeId, ty_depends_on_tparam: bool) {
        if ty_depends_on_tparam && self.fn_state.cur_proof_inst.is_none() {
            return;
        }
        match &self.fn_state.cur_proof_inst {
            Some(inst) => {
                self.acc.infallible_casts.insert_inst(id, inst.clone());
            }
            None => {
                self.acc.infallible_casts.insert_poly(id);
            }
        }
    }

    pub(super) fn record_generic_instantiation(
        &mut self,
        fdecl: &FnDecl,
        subst: &BTreeMap<String, TypeExpr>,
    ) {
        if self.fn_state.cur_proof_inst.is_some() || fdecl.type_params.is_empty() || subst.is_empty() {
            return;
        }
        // Only record completely concrete instantiations (no unresolved type params remaining).
        if !fdecl.type_params.iter().all(|tp| {
            subst
                .get(tp)
                .is_some_and(|t| !self.type_depends_on_active_tparam(t) && t.display_name() != "Any")
        }) {
            return;
        }
        let mono_name = taut_syntax::mangle_mono_fn_name(&fdecl.name, &fdecl.type_params, subst);
        self.acc.pending_generic_insts
            .entry(mono_name)
            .or_insert_with(|| (fdecl.name.clone(), subst.clone()));
    }

    /// Re-verifies concrete generic function instantiations to attribute type-dependent safety
    /// proofs (e.g. `as? T`, `refine_cast[T]`, bit-width overflow `x + 1`) strictly to each
    /// concrete instantiation (`ProofKey::for_inst(node_id, mono_name)`) without leaking across
    /// instantiations that share the same generic template AST.
    pub(super) fn check_generic_instantiation_proofs(&mut self) {
        let insts = std::mem::take(&mut self.acc.pending_generic_insts);
        if insts.is_empty() {
            return;
        }
        for (mono_name, (tmpl_name, subst)) in insts {
            let Some(tmpl) = self.defs.all_fns.get(&tmpl_name).cloned() else {
                continue;
            };
            let mut spec = tmpl.clone();
            spec.type_params.clear();
            spec.type_param_bounds.clear();
            spec.type_param_where.clear();
            for p in &mut spec.params {
                p.ty = subst_type_expr(&p.ty, &subst);
                if let Some(pred) = &mut p.predicate {
                    *pred = subst_expr_self(pred, &subst);
                }
            }
            if let Some(rt) = &mut spec.ret_ty {
                *rt = subst_type_expr(rt, &subst);
            }
            spec.requires = spec.requires.iter().map(|e| subst_expr_self(e, &subst)).collect();
            spec.ensures = spec.ensures.iter().map(|e| subst_expr_self(e, &subst)).collect();
            spec.body = subst_block_self(&spec.body, &subst);

            let mut worker = self.fork_worker();
            worker.fn_state.cur_proof_inst = Some(mono_name);
            worker.check_fn(&spec);
            // Merge ONLY instantiation-scoped proofs (avoid duplicating diagnostics/metrics).
            self.acc.proved_safe_indices.extend_from(worker.acc.proved_safe_indices);
            self.acc.proved_no_overflow.extend_from(worker.acc.proved_no_overflow);
            self.acc.proved_nonzero_divs.extend_from(worker.acc.proved_nonzero_divs);
            self.acc.infallible_casts.extend_from(worker.acc.infallible_casts);
        }
    }

    /// Authoritative HIR resolution for `ExprKind::Index { target, index }`.
    pub(super) fn resolve_index_hir_op(
        &self,
        expr: &Expr,
        index: &Expr,
        raw_tty: &TypeExpr,
        tty: &TypeExpr,
    ) -> ResolvedIndexOp {
        if matches!(&index.kind, ExprKind::Range { .. }) {
            match tty {
                TypeExpr::Named { name, .. } if name == "Text" => {
                    return ResolvedIndexOp {
                        node_id: expr.id,
                        span: expr.span,
                        receiver_ty: raw_tty.clone(),
                        key_ty: named_ty("Range"),
                        output_ty: named_ty("Text"),
                        kind: IndexTargetKind::TextSlice,
                    };
                }
                TypeExpr::Named { name, .. } if name == "Bytes" => {
                    return ResolvedIndexOp {
                        node_id: expr.id,
                        span: expr.span,
                        receiver_ty: raw_tty.clone(),
                        key_ty: named_ty("Range"),
                        output_ty: named_ty("Bytes"),
                        kind: IndexTargetKind::BytesRangeSlice,
                    };
                }
                TypeExpr::Named { name, args, .. } if name == "List" => {
                    let elem_ty = args.first().cloned().unwrap_or_else(|| named_ty("Any"));
                    return ResolvedIndexOp {
                        node_id: expr.id,
                        span: expr.span,
                        receiver_ty: raw_tty.clone(),
                        key_ty: named_ty("Range"),
                        output_ty: tty.clone(),
                        kind: IndexTargetKind::ListRangeSlice { elem_ty },
                    };
                }
                _ => {}
            }
        }
        match tty {
            TypeExpr::Array { elem, len, .. } => ResolvedIndexOp {
                node_id: expr.id,
                span: expr.span,
                receiver_ty: raw_tty.clone(),
                key_ty: named_ty("Int"),
                output_ty: (**elem).clone(),
                kind: IndexTargetKind::Array {
                    elem_ty: (**elem).clone(),
                    len: *len,
                },
            },
            TypeExpr::Named { name, args, .. } if name == "List" => {
                let elem_ty = args.first().cloned().unwrap_or_else(|| named_ty("Any"));
                ResolvedIndexOp {
                    node_id: expr.id,
                    span: expr.span,
                    receiver_ty: raw_tty.clone(),
                    key_ty: named_ty("Int"),
                    output_ty: elem_ty.clone(),
                    kind: IndexTargetKind::List { elem_ty },
                }
            }
            TypeExpr::Named { name, .. } if name == "Bytes" => ResolvedIndexOp {
                node_id: expr.id,
                span: expr.span,
                receiver_ty: raw_tty.clone(),
                key_ty: named_ty("Int"),
                output_ty: named_ty("UInt8"),
                kind: IndexTargetKind::Bytes,
            },
            TypeExpr::Named { name, .. } if name == "BytesSlice" => ResolvedIndexOp {
                node_id: expr.id,
                span: expr.span,
                receiver_ty: raw_tty.clone(),
                key_ty: named_ty("Int"),
                output_ty: named_ty("UInt8"),
                kind: IndexTargetKind::BytesSlice,
            },
            TypeExpr::Named { name, args, .. } if name == "Span" || name == "MutSpan" => {
                let elem_ty = args.first().cloned().unwrap_or_else(|| named_ty("UInt8"));
                ResolvedIndexOp {
                    node_id: expr.id,
                    span: expr.span,
                    receiver_ty: raw_tty.clone(),
                    key_ty: named_ty("Int"),
                    output_ty: elem_ty.clone(),
                    kind: IndexTargetKind::Span {
                        elem_ty,
                        proved_safe: false,
                    },
                }
            }
            _ => {
                let is_tparam = self.type_depends_on_active_tparam(raw_tty);
                let (impl_owner, type_args) = match raw_tty {
                    TypeExpr::Named { name, args, .. } => {
                        let owner = if is_tparam && self.fn_state.cur_type_params.contains(name) {
                            None
                        } else {
                            Some(name.clone())
                        };
                        (owner, args.clone())
                    }
                    _ => match tty {
                        TypeExpr::Named { name, args, .. } => (Some(name.clone()), args.clone()),
                        _ => (None, Vec::new()),
                    },
                };
                if let Some(m) = self.resolve_op_method(raw_tty, "index") {
                    let key_ty = m
                        .params
                        .get(1)
                        .map(|p| p.ty.clone())
                        .unwrap_or_else(|| named_ty("Any"));
                    let output_ty = m.ret_ty.clone().unwrap_or_else(|| named_ty("Any"));
                    ResolvedIndexOp {
                        node_id: expr.id,
                        span: expr.span,
                        receiver_ty: raw_tty.clone(),
                        key_ty: key_ty.clone(),
                        output_ty: output_ty.clone(),
                        kind: IndexTargetKind::UserImpl {
                            receiver_ty: raw_tty.clone(),
                            impl_owner,
                            method_name: "index".into(),
                            type_args,
                            key_ty,
                            output_ty,
                            method_def_span: if m.span.line > 0 { Some(m.span) } else { None },
                        },
                    }
                } else {
                    ResolvedIndexOp {
                        node_id: expr.id,
                        span: expr.span,
                        receiver_ty: raw_tty.clone(),
                        key_ty: named_ty("Int"),
                        output_ty: named_ty("Any"),
                        kind: IndexTargetKind::List {
                            elem_ty: named_ty("Any"),
                        },
                    }
                }
            }
        }
    }

    /// Authoritative HIR resolution for `Stmt::Assign` targeting `ExprKind::Index`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn resolve_index_assign_hir_op(
        &self,
        stmt_id: NodeId,
        target: &Expr,
        list_expr: &Expr,
        op: AssignOp,
        span: Span,
        raw_list_ty: &TypeExpr,
        list_ty: &TypeExpr,
    ) -> Option<ResolvedIndexAssignOp> {
        let writeback = match &list_expr.kind {
            ExprKind::Ident(_) => IndexWritebackStrategy::DirectPlace,
            ExprKind::Field { target: gp, .. } if matches!(&gp.kind, ExprKind::Ident(_)) => {
                if matches!(list_ty, TypeExpr::Array { .. })
                    || matches!(list_ty, TypeExpr::Named { name, .. } if name == "List")
                {
                    IndexWritebackStrategy::DirectPlace
                } else {
                    IndexWritebackStrategy::ReadModifyWriteBack
                }
            }
            _ => IndexWritebackStrategy::ReadModifyWriteBack,
        };
        match list_ty {
            TypeExpr::Array { elem, len, .. } => Some(ResolvedIndexAssignOp {
                stmt_id,
                target_node_id: target.id,
                span,
                op,
                receiver_ty: raw_list_ty.clone(),
                key_ty: named_ty("Int"),
                value_ty: (**elem).clone(),
                kind: IndexAssignKind::Array {
                    elem_ty: (**elem).clone(),
                    len: *len,
                },
                writeback,
            }),
            TypeExpr::Named { name, args, .. } if name == "List" => {
                let elem_ty = args.first().cloned().unwrap_or_else(|| named_ty("Any"));
                Some(ResolvedIndexAssignOp {
                    stmt_id,
                    target_node_id: target.id,
                    span,
                    op,
                    receiver_ty: raw_list_ty.clone(),
                    key_ty: named_ty("Int"),
                    value_ty: elem_ty.clone(),
                    kind: IndexAssignKind::List { elem_ty },
                    writeback,
                })
            }
            TypeExpr::Named { name, .. } if name == "Bytes" => Some(ResolvedIndexAssignOp {
                stmt_id,
                target_node_id: target.id,
                span,
                op,
                receiver_ty: raw_list_ty.clone(),
                key_ty: named_ty("Int"),
                value_ty: named_ty("UInt8"),
                kind: IndexAssignKind::Bytes,
                writeback,
            }),
            _ => {
                let m = self.resolve_op_method(raw_list_ty, "index_set")?;
                let key_ty = m
                    .params
                    .get(1)
                    .map(|p| p.ty.clone())
                    .unwrap_or_else(|| named_ty("Any"));
                let value_ty = m
                    .params
                    .get(2)
                    .map(|p| p.ty.clone())
                    .unwrap_or_else(|| named_ty("Any"));
                let is_tparam = self.type_depends_on_active_tparam(raw_list_ty);
                let (impl_owner, type_args) = match raw_list_ty {
                    TypeExpr::Named { name, args, .. } => {
                        let owner = if is_tparam && self.fn_state.cur_type_params.contains(name) {
                            None
                        } else {
                            Some(name.clone())
                        };
                        (owner, args.clone())
                    }
                    _ => match list_ty {
                        TypeExpr::Named { name, args, .. } => (Some(name.clone()), args.clone()),
                        _ => (None, Vec::new()),
                    },
                };
                let get_method_name = self.resolve_op_method(raw_list_ty, "index").map(|_| "index".to_string());
                Some(ResolvedIndexAssignOp {
                    stmt_id,
                    target_node_id: target.id,
                    span,
                    op,
                    receiver_ty: raw_list_ty.clone(),
                    key_ty: key_ty.clone(),
                    value_ty: value_ty.clone(),
                    kind: IndexAssignKind::UserImpl {
                        receiver_ty: raw_list_ty.clone(),
                        impl_owner,
                        set_method_name: "index_set".into(),
                        get_method_name,
                        type_args,
                        key_ty,
                        value_ty,
                        set_method_def_span: if m.span.line > 0 { Some(m.span) } else { None },
                    },
                    writeback,
                })
            }
        }
    }

    pub(super) fn push_semantic_scope(&mut self, span: Span, vars: BTreeMap<String, String>) {
        if !self.smt.collect_semantic {
            return;
        }
        if span.end > span.start && !vars.is_empty() {
            self.acc.semantic_scopes.push(ScopedVarTypes {
                file_id: span.file_id,
                start: span.start,
                end: span.end,
                vars,
            });
        }
    }

    pub(super) fn push_semantic_binding_def(&mut self, scope_span: Span, name: String, def_span: Span) {
        if !self.smt.collect_semantic {
            return;
        }
        if scope_span.end > scope_span.start && def_span.line > 0 {
            self.acc.semantic_binding_defs.push(ScopedBindingDef {
                file_id: scope_span.file_id,
                scope_start: scope_span.start,
                scope_end: scope_span.end,
                name,
                def_span,
            });
        }
    }

    pub(super) fn record_semantic_expr_end_type(&mut self, span: Span, ty: &TypeExpr) {
        if !self.smt.collect_semantic {
            return;
        }
        if span.end > 0 {
            if let Some(disp) = semantic_display_type(ty) {
                self.acc.semantic_expr_end_types
                    .insert(SemanticIndex::span_key(span.file_id, span.end), disp);
            }
        }
    }

    pub(super) fn same_package(&self, file_a: u32, file_b: u32) -> bool {
        if file_a == 0 || file_b == 0 || file_a == file_b {
            return true;
        }
        let pa = self.defs.file_packages.get(file_a as usize).copied().unwrap_or(0);
        let pb = self.defs.file_packages.get(file_b as usize).copied().unwrap_or(0);
        pa != 0 && pa == pb
    }

    pub(super) fn same_pkg_root(&self, file_a: u32, file_b: u32) -> bool {
        if file_a == 0 || file_b == 0 || file_a == file_b {
            return true;
        }
        let ra = self.defs.file_pkg_roots.get(file_a as usize).copied().unwrap_or(0);
        let rb = self.defs.file_pkg_roots.get(file_b as usize).copied().unwrap_or(0);
        ra != 0 && ra == rb
    }

    /// Enforces `D-26` 3-level visibility (`private` / `pub(pkg)` / `pub`) on inherent
    /// associated and instance methods (`E0105`, DEF-203).
    pub(super) fn check_method_visible(&mut self, label: &str, mdecl: &FnDecl, use_span: Span) {
        let use_file_id = if self.fn_state.cur_file_id != 0 {
            self.fn_state.cur_file_id
        } else {
            use_span.file_id
        };
        if self.same_package(use_file_id, mdecl.span.file_id)
            || mdecl.is_pub
            || (mdecl.is_pub_pkg && self.same_pkg_root(use_file_id, mdecl.span.file_id))
            || mdecl.name.starts_with("__")
        {
            return;
        }
        let (msg, note) = if mdecl.is_pub_pkg {
            (
                format!(
                    "package-private (`pub(pkg)`) method `{}` cannot be accessed outside its package root",
                    label
                ),
                format!("mark `pub fn {}` to export it outside its package", mdecl.name),
            )
        } else {
            (
                format!(
                    "private method `{}` cannot be accessed outside its defining package",
                    label
                ),
                format!(
                    "mark `pub fn {}` (or `pub(pkg) fn {}`) to export it",
                    mdecl.name, mdecl.name
                ),
            )
        };
        self.acc.diagnostics.push(Diagnostic {
            code: "E0105".into(),
            message: msg,
            span: use_span,
            notes: vec![note],
            counterexample: BTreeMap::new(),
            counterexample_kind: None,
        });
    }

    /// `D-63`: Enforce default package-private visibility on `pub record` fields.
    /// Same-package access (and single-file programs) may access all fields; cross-package
    /// read/write/construction/destructuring of any non-`pub` field fails closed with `E0235`.
    pub(super) fn check_record_field_visible(
        &mut self,
        rec: &RecordDecl,
        fdecl: &taut_syntax::FieldDecl,
        span: Span,
    ) {
        let allowed_std_prelude = self.defs.prelude_file_ids.contains(&rec.span.file_id)
            && self.same_pkg_root(self.fn_state.cur_file_id, rec.span.file_id);
        if !fdecl.is_pub
            && !self.same_package(self.fn_state.cur_file_id, rec.span.file_id)
            && !allowed_std_prelude
        {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0235".into(),
                message: format!(
                    "field `{}` of record `{}` is package-private; construct via a public method or mark the field `pub`",
                    fdecl.name, rec.name
                ),
                span,
                notes: vec![format!(
                    "mark `pub {} {}` on `record {}` to allow direct cross-package access (D-63)",
                    fdecl.name,
                    fdecl.ty.display_name(),
                    rec.name
                )],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
        }
    }

    /// Recursively enforces `D-63` field visibility inside top-level `const` initializers.
    pub(super) fn check_const_field_visibility(&mut self, expr: &Expr) {
        match &expr.kind {
            ExprKind::RecordLit { name, fields, .. } => {
                if let Some(rec) = self.defs.records.get(name).cloned() {
                    let provided: BTreeSet<&str> = fields.iter().map(|(n, _)| n.as_str()).collect();
                    for (fname, fval) in fields {
                        if let Some(fdecl) = rec.fields.iter().find(|f| f.name == *fname) {
                            self.check_record_field_visible(&rec, fdecl, fval.span);
                        }
                        self.check_const_field_visibility(fval);
                    }
                    for fdecl in &rec.fields {
                        if !provided.contains(fdecl.name.as_str()) && fdecl.default.is_some() {
                            self.check_record_field_visible(&rec, fdecl, expr.span);
                        }
                    }
                } else {
                    for (_, fval) in fields {
                        self.check_const_field_visibility(fval);
                    }
                }
            }
            ExprKind::Field { target, field } => {
                self.check_const_field_visibility(target);
                let vt = BTreeMap::new();
                let tty = self.resolve_base_type(&self.infer_expr_type(target, &vt));
                if let TypeExpr::Named { name: rname, .. } = tty {
                    if let Some(rec) = self.defs.records.get(&rname).cloned() {
                        if let Some(fdecl) = rec.fields.iter().find(|f| f.name == *field) {
                            self.check_record_field_visible(&rec, fdecl, expr.span);
                        }
                    }
                }
            }
            ExprKind::Call { callee, args } => {
                self.check_const_field_visibility(callee);
                for a in args {
                    self.check_const_field_visibility(&a.value);
                }
                let vt = BTreeMap::new();
                let (inner_callee, type_args): (&Expr, &[TypeExpr]) = match &callee.kind {
                    ExprKind::GenericInst { expr: inner, type_args } => (inner, type_args),
                    _ => (callee, &[]),
                };
                match &inner_callee.kind {
                    ExprKind::Field { target, field } => {
                        let assoc_tname: Option<&str> = match &target.kind {
                            ExprKind::Ident(tn) if self.is_known_type_name(tn) => Some(tn.as_str()),
                            ExprKind::GenericInst { expr: inner, .. } => match &inner.kind {
                                ExprKind::Ident(tn) if self.is_known_type_name(tn) => {
                                    Some(tn.as_str())
                                }
                                _ => None,
                            },
                            _ => None,
                        };
                        if let Some(tname) = assoc_tname {
                            if let Some(mdecl) = self.resolve_assoc_method_overload_best(
                                tname, field, type_args, args, &vt,
                            ) {
                                self.check_method_visible(
                                    &format!("{}.{}", tname, field),
                                    &mdecl,
                                    expr.span,
                                );
                            }
                        } else {
                            let recv_ty = self.infer_expr_type(target, &vt);
                            if let Some(mdecl) = self.resolve_method_overload_best(
                                &recv_ty, field, type_args, args, &vt,
                            ) {
                                self.check_method_visible(
                                    &format!("{}.{}", recv_ty.display_name(), field),
                                    &mdecl,
                                    expr.span,
                                );
                            }
                        }
                    }
                    ExprKind::Ident(fname) if self.is_known_type_name(fname) => {
                        if let Some(mdecl) = self.resolve_assoc_method_overload_best(
                            fname, "new", type_args, args, &vt,
                        ) {
                            self.check_method_visible(
                                &format!("{}.new", fname),
                                &mdecl,
                                expr.span,
                            );
                        }
                    }
                    _ => {}
                }
            }
            ExprKind::Binary { left, right, .. } => {
                self.check_const_field_visibility(left);
                self.check_const_field_visibility(right);
            }
            ExprKind::Unary { expr: inner, .. }
            | ExprKind::Cast { expr: inner, .. }
            | ExprKind::TryCast { expr: inner, .. }
            | ExprKind::Try(inner) => {
                self.check_const_field_visibility(inner);
            }
            ExprKind::List(elems) | ExprKind::Tuple(elems) => {
                for e in elems {
                    self.check_const_field_visibility(e);
                }
            }
            ExprKind::If { cond, then_block, else_branch } => {
                self.check_const_field_visibility(cond);
                if let Some(t) = &then_block.tail {
                    self.check_const_field_visibility(t);
                }
                if let Some(e) = else_branch {
                    self.check_const_field_visibility(e);
                }
            }
            _ => {}
        }
    }

    pub(super) fn lookup_type_def_file_id(&self, name: &str) -> Option<u32> {
        if let Some(r) = self.defs.records.get(name) {
            return Some(r.span.file_id);
        }
        if let Some(e) = self.defs.enums.get(name) {
            return Some(e.span.file_id);
        }
        if let Some(u) = self.defs.unions.get(name) {
            return Some(u.span.file_id);
        }
        if let Some(b) = self.defs.bitfields.get(name) {
            return Some(b.span.file_id);
        }
        if let Some(t) = self.defs.type_aliases.get(name) {
            return Some(t.span.file_id);
        }
        if let Some(i) = self.defs.interfaces.get(name) {
            return Some(i.span.file_id);
        }
        None
    }

    pub(super) fn is_symbol_visible_quiet(&self, sym_name: &str, def_file_id: u32, use_span: Span) -> bool {
        if self.defs.file_visibility.is_empty() {
            return true;
        }
        let use_file_id = if use_span.file_id != 0 {
            use_span.file_id
        } else {
            self.fn_state.cur_file_id
        };
        if use_file_id == 0 || def_file_id == 0 {
            return true;
        }
        let Some(vis) = self.defs.file_visibility.get(use_file_id as usize) else {
            return true;
        };
        let def_pkg = self
            .defs.file_packages
            .get(def_file_id as usize)
            .copied()
            .unwrap_or(0);
        if def_pkg == 0 {
            return true;
        }
        if !self.defs.no_prelude && self.defs.prelude_file_ids.contains(&def_file_id) {
            return true;
        }
        // Explicit qualified namespace access (e.g. `types.Positive`, `math.min`):
        // strictly scoped to the qualified namespace's defining package(s)!
        if let Some(qpkgs) = vis.qualified_spans.get(&(use_span.start, use_span.end)) {
            return qpkgs.contains(&def_pkg);
        }
        if self.same_package(use_file_id, def_file_id) {
            return true;
        }
        if vis.glob_pkgs.contains(&def_pkg) {
            return true;
        }
        if vis
            .direct_items
            .get(sym_name)
            .is_some_and(|pkgs| pkgs.contains(&def_pkg))
        {
            return true;
        }
        false
    }

    pub(super) fn check_symbol_visible(&mut self, sym_name: &str, def_file_id: u32, use_span: Span) -> bool {
        if self.is_symbol_visible_quiet(sym_name, def_file_id, use_span) {
            return true;
        }
        let use_file_id = if use_span.file_id != 0 {
            use_span.file_id
        } else {
            self.fn_state.cur_file_id
        };
        let def_pkg = self
            .defs.file_packages
            .get(def_file_id as usize)
            .copied()
            .unwrap_or(0);
        let ns_hint = self
            .defs.file_visibility
            .get(use_file_id as usize)
            .and_then(|vis| {
                vis.imported_namespaces
                    .iter()
                    .find(|(_, (pkgs, _))| pkgs.contains(&def_pkg))
                    .map(|(ns, (_, imp_path))| (ns.clone(), imp_path.clone()))
            });
        let (msg, note) = if let Some((ns, imp_path)) = ns_hint {
            (
                format!(
                    "symbol `{}` from `{}` must be qualified as `{}.{}`",
                    sym_name, imp_path, ns, sym_name
                ),
                format!(
                    "use `{}.{}`, or explicitly import it with `import {}.{{{}}}` or `import {}.*`",
                    ns, sym_name, imp_path, sym_name, imp_path
                ),
            )
        } else {
            (
                format!("symbol `{}` is not imported into this file's scope", sym_name),
                format!(
                    "import its module (e.g. `import <pkg>`) and qualify it, or use `import <pkg>.{{{}}}` / `import <pkg>.*`",
                    sym_name
                ),
            )
        };
        self.acc.diagnostics.push(Diagnostic {
            code: "E0108".into(),
            message: msg,
            span: use_span,
            notes: vec![note],
            counterexample: BTreeMap::new(), counterexample_kind: None,
        });
        false
    }

    pub(super) fn validate_attr_list(
        &mut self,
        attrs: &[Attr],
        attr_decls: &BTreeMap<String, AttrDecl>,
        already_reported_spans: &BTreeSet<(u32, usize, usize)>,
    ) {
        let empty_vars = BTreeMap::new();
        for attr in attrs {
            // Step C (@verify.* consolidation): fail closed on retired legacy `@verify.*` aliases
            // with actionable migration errors (`E0456`–`E0458`), catching direct, qualified, and
            // imported aliases regardless of whether `import std.verify` is present.
            if attr.name == "verify.pin" || attr.name.ends_with(".verify.pin") {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0456".into(),
                    message: format!(
                        "`@{}` has been retired (`E0456`): use `@verify.lean(\"proofs/lean4/File.lean#theorem_name\")` instead",
                        attr.display_name()
                    ),
                    span: attr.span,
                    notes: vec![
                        "replace `@verify.pin(...)` with `@verify.lean(\"proofs/...#thm\")` — `@verify.lean` unifies canonical token-hash source pinning, D-67 reachability, and Lean 4 kernel receipt discharge".into(),
                    ],
                    counterexample: BTreeMap::new(),
                    counterexample_kind: None,
                });
                continue;
            }
            if attr.name == "verify.strict_match" || attr.name.ends_with(".verify.strict_match") {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0457".into(),
                    message: format!(
                        "`@{}` has been retired (`E0457`): use `@deny(wildcard_match)` instead",
                        attr.display_name()
                    ),
                    span: attr.span,
                    notes: vec![
                        "replace `@verify.strict_match` with core attribute `@deny(wildcard_match)` (no `import std.verify` required; also supported on `impl` blocks)".into(),
                    ],
                    counterexample: BTreeMap::new(),
                    counterexample_kind: None,
                });
                continue;
            }
            if attr.name == "verify.induct" || attr.name.ends_with(".verify.induct") {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0458".into(),
                    message: format!(
                        "`@{}` has been retired (`E0458`): structural well-founded recursion induction is automatic (no attribute needed)",
                        attr.display_name()
                    ),
                    span: attr.span,
                    notes: vec![
                        "remove `@verify.induct`; the verifier automatically applies base+step induction on structurally well-founded recursive pure functions".into(),
                    ],
                    counterexample: BTreeMap::new(),
                    counterexample_kind: None,
                });
                continue;
            }
            if attr.source_name.is_some() {
                if let Some(decl) = attr_decls.get(&attr.name) {
                    let is_variadic = decl.params.iter().any(|p| p.is_variadic);
                    if is_variadic {
                        continue;
                    }
                    if attr.args.len() != decl.params.len() {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0202".into(),
                            message: format!(
                                "attribute `@{}` expects {} argument(s), found {}",
                                attr.display_name(),
                                decl.params.len(),
                                attr.args.len()
                            ),
                            span: attr.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    } else {
                        for (p, a) in decl.params.iter().zip(attr.args.iter()) {
                            let aty =
                                self.infer_expr_type_expected(&a.value, Some(&p.ty), &empty_vars);
                            if !self.types_compatible(&p.ty, &aty) {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0205".into(),
                                    message: format!(
                                        "attribute `@{}` parameter `{}` expects `{}`, found `{}`",
                                        attr.display_name(),
                                        p.name,
                                        p.ty.display_name(),
                                        aty.display_name()
                                    ),
                                    span: a.value.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(), counterexample_kind: None,
                                });
                            }
                        }
                    }
                }
            } else if attr.name != "proof.fn" && !taut_syntax::is_builtin_attr_name(&attr.name) {
                let span_key = (attr.span.file_id, attr.span.start, attr.span.end);
                if already_reported_spans.contains(&span_key) {
                    continue;
                }
                let hint = if attr.name.starts_with("proof.") {
                    "add `import std.proof` to bring `@proof.*` Layer-3 formal attributes into scope".to_string()
                } else if attr.name.starts_with("gpu.") {
                    "add `import taut_nn.gpu` (or `import taut_gpu.attr as gpu`) to bring `@gpu.*` into scope".to_string()
                } else if attr.name.starts_with("mem.") {
                    "add `import std.mem` to bring `@mem.no_heap` / `@mem.arena` / `@mem.fip` / `@mem.no_cow` into scope".to_string()
                } else if attr.name.starts_with("ffi.") {
                    "add `import std.ffi` to bring `@ffi.*` into scope".to_string()
                } else if attr.name.starts_with("verify.") {
                    "add `import std.verify` to bring `@verify.*` into scope".to_string()
                } else if attr.name.starts_with("evolve.") {
                    "add `import taut_evolve.evolve` to bring `@evolve.*` into scope".to_string()
                } else if attr.name.starts_with("lock.") {
                    "add `import std.lock` to bring `@lock.lattice` / `@lock.acquires` into scope".to_string()
                } else if attr.name.starts_with("sync.") {
                    "add `import std.sync as sync` (or `import std.sync`) to bring `@sync.*` into scope".to_string()
                } else if attr.name.starts_with("web.") {
                    "add `import taut_web as web` to bring `@web.*` route attributes into scope".to_string()
                } else if attr.name.starts_with("db.") {
                    "add `import taut_db.ddl as db` to bring `@db.*` schema attributes into scope".to_string()
                } else {
                    "declare the attribute with `pub attr ...` or `import` the module that exports it".to_string()
                };
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0216".into(),
                    message: format!("unknown or unimported attribute `@{}`", attr.display_name()),
                    span: attr.span,
                    notes: vec![hint],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
        }
    }

}
