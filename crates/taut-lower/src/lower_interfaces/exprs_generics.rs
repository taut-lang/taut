use super::*;

impl LowerCtx {
    pub(super) fn ensure_enum_monomorphized(&mut self, base_name: &str, type_args: &[TypeExpr]) -> String {
        let resolved_args: Vec<TypeExpr> = type_args
            .iter()
            .map(|a| self.rewrite_generic_record_ty(a))
            .collect();
        let mono_name = mangle_ty(&generic_ty(base_name, resolved_args.clone()));
        if !self.enums.contains_key(&mono_name) {
            if let Some(tmpl) = self.generic_enums.get(base_name).cloned() {
                let mut subst = BTreeMap::new();
                for (tp, ta) in tmpl.type_params.iter().zip(resolved_args.iter()) {
                    subst.insert(tp.clone(), ta.clone());
                }
                self.expand_assoc_projections(&mut subst);
                // Insert placeholder FIRST so recursive enums like `Tree[T]` don't infinite-loop!
                let placeholder = EnumDecl {
                    attrs: tmpl.attrs.clone(),
                    is_pub: tmpl.is_pub,
                    is_pub_pkg: tmpl.is_pub_pkg,
                    name: mono_name.clone(),
                    type_params: Vec::new(),
                    type_param_bounds: BTreeMap::new(),
                    type_param_where: BTreeMap::new(),
                    type_param_defaults: BTreeMap::new(),
                    variants: Vec::new(),
                    span: tmpl.span,
                };
                self.enums.insert(mono_name.clone(), placeholder);
                self.enum_names.insert(mono_name.clone());

                let mut spec = tmpl;
                spec.name = mono_name.clone();
                spec.type_params.clear();
                spec.type_param_bounds.clear();
                spec.type_param_where.clear();
                for v in &mut spec.variants {
                    let mangled_vname = format!("{}__{}", mono_name, v.name);
                    v.name = mangled_vname.clone();
                    for f in &mut v.fields {
                        let st = subst_type(&f.ty, &subst);
                        f.ty = self.rewrite_generic_record_ty(&st);
                    }
                    let ptys: Vec<TypeExpr> = v.fields.iter().map(|f| f.ty.clone()).collect();
                    self.enum_variants.insert(mangled_vname.clone(), (mono_name.clone(), ptys.clone()));
                    self.enum_variants.insert(format!("{}.{}", mono_name, mangled_vname), (mono_name.clone(), ptys));
                }
                self.enums.insert(mono_name.clone(), spec.clone());
                self.mono_enums.push(spec);
                self.mono_type_origins.push((
                    base_name.to_string(),
                    resolved_args.clone(),
                    mono_name.clone(),
                ));
            }
        }
        mono_name
    }

    pub(super) fn ensure_record_monomorphized(&mut self, base_name: &str, type_args: &[TypeExpr]) -> String {
        let resolved_args: Vec<TypeExpr> = type_args
            .iter()
            .map(|a| self.rewrite_generic_record_ty(a))
            .collect();
        let mono_name = mangle_ty(&generic_ty(base_name, resolved_args.clone()));
        if !self.records.contains_key(&mono_name) {
            if let Some(tmpl) = self.generic_records.get(base_name).cloned() {
                let mut subst = BTreeMap::new();
                for (tp, ta) in tmpl.type_params.iter().zip(resolved_args.iter()) {
                    subst.insert(tp.clone(), ta.clone());
                }
                self.expand_assoc_projections(&mut subst);
                let placeholder = RecordDecl {
                    attrs: tmpl.attrs.clone(),
                    is_pub: tmpl.is_pub,
                    is_pub_pkg: tmpl.is_pub_pkg,
                    is_ghost: tmpl.is_ghost,
                    is_linear: tmpl.is_linear,
                    name: mono_name.clone(),
                    type_params: Vec::new(),
                    type_param_bounds: BTreeMap::new(),
                    type_param_where: BTreeMap::new(),
                    type_param_defaults: BTreeMap::new(),
                    fields: Vec::new(),
                    where_clauses: Vec::new(),
                    span: tmpl.span,
                };
                self.records.insert(mono_name.clone(), placeholder);
                let mut spec = tmpl;
                spec.name = mono_name.clone();
                spec.type_params.clear();
                spec.type_param_bounds.clear();
                spec.type_param_where.clear();
                for f in &mut spec.fields {
                    let st = subst_type(&f.ty, &subst);
                    f.ty = self.rewrite_generic_record_ty(&st);
                    if let Some(def) = &mut f.default {
                        *def = subst_expr_types(def, &subst);
                    }
                }
                self.records.insert(mono_name.clone(), spec.clone());
                self.mono_records.push(spec);
                self.mono_type_origins.push((
                    base_name.to_string(),
                    resolved_args.clone(),
                    mono_name.clone(),
                ));
            }
        }
        mono_name
    }

    pub(super) fn rewrite_generic_record_ty(&mut self, ty: &TypeExpr) -> TypeExpr {
        match ty {
            TypeExpr::Named {
                name,
                version,
                args,
                span,
            } => {
                if let Some(ta) = self.type_aliases.get(name).cloned() {
                    if !ta.type_params.is_empty() {
                        let inst = instantiate_alias_base(&ta, args);
                        return self.rewrite_generic_record_ty(&inst);
                    }
                }
                if let Some(bl) = self.bitfields.get(name) {
                    return TypeExpr::Named {
                        name: bl.backing.canonical_name().to_string(),
                        version: None,
                        args: Vec::new(),
                        span: *span,
                    };
                }
                if let Some(rec) = self.generic_records.get(name).cloned() {
                    if !args.is_empty() || !rec.type_param_defaults.is_empty() {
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
                        let mono_name = self.ensure_record_monomorphized(name, &filled);
                        return TypeExpr::Named {
                            name: mono_name,
                            version: version.clone(),
                            args: Vec::new(),
                            span: *span,
                        };
                    }
                }
                if let Some(en) = self.generic_enums.get(name).cloned() {
                    if !args.is_empty() || !en.type_param_defaults.is_empty() {
                        let (bindings, _) = resolve_type_args(
                            &en.type_params,
                            &en.type_param_defaults,
                            None,
                            args,
                        );
                        let filled: Vec<TypeExpr> = en
                            .type_params
                            .iter()
                            .map(|tp| bindings.get(tp).cloned().unwrap_or_else(|| named_ty("Any")))
                            .collect();
                        let mono_name = self.ensure_enum_monomorphized(name, &filled);
                        return TypeExpr::Named {
                            name: mono_name,
                            version: version.clone(),
                            args: Vec::new(),
                            span: *span,
                        };
                    }
                }
                TypeExpr::Named {
                    name: name.clone(),
                    version: version.clone(),
                    args: args.iter().map(|a| self.rewrite_generic_record_ty(a)).collect(),
                    span: *span,
                }
            }
            TypeExpr::Array { elem, len, span } => TypeExpr::Array {
                elem: Box::new(self.rewrite_generic_record_ty(elem)),
                len: *len,
                span: *span,
            },
            TypeExpr::Dyn {
                interface,
                args,
                span,
            } => TypeExpr::Dyn {
                interface: interface.clone(),
                args: args.iter().map(|a| self.rewrite_generic_record_ty(a)).collect(),
                span: *span,
            },
            TypeExpr::Tuple(es, span) => TypeExpr::Tuple(
                es.iter().map(|e| self.rewrite_generic_record_ty(e)).collect(),
                *span,
            ),
            TypeExpr::Fn { params, ret, effects, contract, span } => TypeExpr::Fn {
                params: params.iter().map(|p| self.rewrite_generic_record_ty(p)).collect(),
                ret: ret.as_ref().map(|r| Box::new(self.rewrite_generic_record_ty(r))),
                effects: effects.clone(),
                contract: contract.clone(),
                span: *span,
            },
        }
    }

    fn resolve_generic_enum_variant_mangled(
        &mut self,
        pat_or_variant: &str,
        base: &TypeExpr,
    ) -> Option<String> {
        let short = pat_or_variant.rsplit('.').next().unwrap_or(pat_or_variant);
        let qual = pat_or_variant.rsplit_once('.').map(|(q, _)| q);
        if let TypeExpr::Named { name: sn, args: sa, .. } = base {
            let sn_short = sn.rsplit('.').next().unwrap_or(sn.as_str());
            let ge_key = if self.generic_enums.contains_key(sn) {
                Some(sn.clone())
            } else if self.generic_enums.contains_key(sn_short) {
                Some(sn_short.to_string())
            } else {
                None
            };
            if let Some(ge) = ge_key
                && !sa.is_empty()
                && self
                    .generic_enums
                    .get(&ge)
                    .is_some_and(|e| e.variants.iter().any(|v| v.name == short))
                && qual.is_none_or(|q| {
                    let qs = q.rsplit('.').next().unwrap_or(q);
                    q == ge || qs == ge || q == sn || qs == sn_short
                })
            {
                let mono = self.ensure_enum_monomorphized(&ge, sa);
                return Some(format!("{}__{}", mono, short));
            }
            if self.enums.contains_key(sn) {
                let mangled = format!("{}__{}", sn, short);
                if self.enum_variants.contains_key(&mangled)
                    && qual.is_none_or(|q| {
                        let qs = q.rsplit('.').next().unwrap_or(q);
                        sn == q
                            || sn.starts_with(&format!("{}__", q))
                            || sn.starts_with(&format!("{}__", qs))
                    })
                {
                    return Some(mangled);
                }
            }
        }
        if let Some((ename, _)) = self
            .enum_variants
            .get(pat_or_variant)
            .or_else(|| self.enum_variants.get(short))
            .cloned()
            && self.generic_enums.contains_key(&ename)
            && let TypeExpr::Named { name: sn, args: sa, .. } = base
        {
            if sn == &ename && !sa.is_empty() {
                let mono = self.ensure_enum_monomorphized(&ename, sa);
                return Some(format!("{}__{}", mono, short));
            } else if self.enums.contains_key(sn) && sn.starts_with(&format!("{}__", ename)) {
                return Some(format!("{}__{}", sn, short));
            }
        }
        None
    }

    pub(super) fn rewrite_pattern_generic_enums(&mut self, pat: &mut Pattern, scrutinee_ty: &TypeExpr) {
        let base = self.resolve_alias(scrutinee_ty);
        match pat {
            Pattern::Tuple(pats, _) => {
                let elems = match &base {
                    TypeExpr::Tuple(es, _) => es.clone(),
                    _ => Vec::new(),
                };
                for (i, sp) in pats.iter_mut().enumerate() {
                    let ety = elems.get(i).cloned().unwrap_or_else(|| named_ty("Any"));
                    self.rewrite_pattern_generic_enums(sp, &ety);
                }
            }
            Pattern::Record { name, fields, .. } => {
                let (rec_key, rec_args) = match &base {
                    TypeExpr::Named { name: sn, args: sa, .. } => {
                        if self.generic_records.contains_key(sn) && !sa.is_empty() {
                            let mono = self.ensure_record_monomorphized(sn, sa);
                            *name = mono.clone();
                            (mono, Vec::new())
                        } else {
                            if self.records.contains_key(sn)
                                && sn.starts_with(&format!("{}__", name))
                            {
                                *name = sn.clone();
                            }
                            (sn.clone(), sa.clone())
                        }
                    }
                    _ => (name.clone(), Vec::new()),
                };
                if let Some(rd) = self.records.get(&rec_key).cloned() {
                    let mut tsubst = BTreeMap::new();
                    for (tp, ta) in rd.type_params.iter().zip(rec_args.iter()) {
                        tsubst.insert(tp.clone(), ta.clone());
                    }
                    for (fname, fpat) in fields.iter_mut() {
                        let fty = rd
                            .fields
                            .iter()
                            .find(|f| &f.name == fname)
                            .map(|fd| subst_type(&fd.ty, &tsubst))
                            .unwrap_or_else(|| named_ty("Any"));
                        self.rewrite_pattern_generic_enums(fpat, &fty);
                    }
                }
            }
            Pattern::Bind { pat, .. } => {
                self.rewrite_pattern_generic_enums(pat, scrutinee_ty);
            }
            Pattern::Variant { name, .. } => {
                if let Some(mangled) = self.resolve_generic_enum_variant_mangled(name, &base) {
                    *name = mangled;
                }
            }
            Pattern::VariantMulti { name, patterns, .. } => {
                let mut child_tys = self.resolve_variant_payload_tys(&base, name);
                if let Some(mangled_v) = self.resolve_generic_enum_variant_mangled(name, &base) {
                    *name = mangled_v.clone();
                    if let Some((_, ptys)) = self.enum_variants.get(&mangled_v) {
                        child_tys = ptys.clone();
                    }
                }
                for (i, sp) in patterns.iter_mut().enumerate() {
                    let pty = child_tys.get(i).cloned().unwrap_or_else(|| named_ty("Any"));
                    self.rewrite_pattern_generic_enums(sp, &pty);
                }
            }
            _ => {}
        }
    }

    pub(super) fn rewrite_fn_generic_records(&mut self, f: &mut FnDecl) {
        let prev_subst = std::mem::replace(
            &mut self.active_type_subst,
            self.mono_type_substs.get(&f.name).cloned().unwrap_or_default(),
        );
        let mut vt = BTreeMap::new();
        for p in &f.params {
            vt.insert(p.name.clone(), p.ty.clone());
        }
        let orig_ret = f.ret_ty.clone();
        self.rewrite_block_generic_records(&mut f.body, &mut vt, orig_ret.as_ref());
        for p in &mut f.params {
            p.ty = self.rewrite_generic_record_ty(&p.ty);
        }
        if let Some(rt) = &mut f.ret_ty {
            *rt = self.rewrite_generic_record_ty(rt);
        }
        self.active_type_subst = prev_subst;
    }

    pub(super) fn rewrite_block_generic_records(
        &mut self,
        blk: &mut Block,
        var_types: &mut BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
    ) {
        let saved = var_types.clone();
        for stmt in &mut blk.stmts {
            match stmt {
                Stmt::Let { name, ty, value, .. } => {
                    self.rewrite_expr_generic_records(value, var_types, ty.as_ref());
                    let eff = ty
                        .clone()
                        .unwrap_or_else(|| self.infer_expr_ty(value, var_types));
                    var_types.insert(name.clone(), eff);
                    if let Some(t) = ty {
                        *t = self.rewrite_generic_record_ty(t);
                    }
                }
                Stmt::LetTuple { names, ty, value, .. } => {
                    self.rewrite_expr_generic_records(value, var_types, ty.as_ref());
                    let eff = ty
                        .clone()
                        .unwrap_or_else(|| self.infer_expr_ty(value, var_types));
                    if let TypeExpr::Tuple(elems, _) = self.resolve_alias(&eff) {
                        for (idx, n) in names.iter().enumerate() {
                            if n != "_"
                                && let Some(et) = elems.get(idx)
                            {
                                var_types.insert(n.clone(), et.clone());
                            }
                        }
                    }
                    if let Some(t) = ty {
                        *t = self.rewrite_generic_record_ty(t);
                    }
                }
                Stmt::Break { value: Some(v), .. } => {
                    self.rewrite_expr_generic_records(v, var_types, None);
                }
                Stmt::Assign { target, value, .. } => {
                    self.rewrite_expr_generic_records(target, var_types, None);
                    let tty = self.infer_expr_ty(target, var_types);
                    let exp = if tty.display_name() != "Any" { Some(&tty) } else { None };
                    self.rewrite_expr_generic_records(value, var_types, exp);
                }
                Stmt::Return { value: Some(v), .. } => {
                    self.rewrite_expr_generic_records(v, var_types, ret_ty);
                }
                Stmt::Assert { cond, .. } => {
                    self.rewrite_expr_generic_records(cond, var_types, None);
                }
                Stmt::Phase { body, .. } => {
                    self.rewrite_block_generic_records(body, var_types, ret_ty);
                }
                Stmt::While { cond, body, .. } => {
                    self.rewrite_expr_generic_records(cond, var_types, None);
                    self.rewrite_block_generic_records(body, var_types, ret_ty);
                }
                Stmt::Expr { expr, .. } => {
                    self.rewrite_expr_generic_records(expr, var_types, None);
                }
                _ => {}
            }
        }
        if let Some(t) = &mut blk.tail {
            self.rewrite_expr_generic_records(t, var_types, ret_ty);
        }
        *var_types = saved;
    }

    pub(super) fn rewrite_expr_generic_records(
        &mut self,
        expr: &mut Expr,
        var_types: &BTreeMap<String, TypeExpr>,
        expected_ty: Option<&TypeExpr>,
    ) {
        match &mut expr.kind {
            ExprKind::RecordLit { name, fields, .. } => {
                if let Some(tmpl) = self.generic_records.get(name.as_str()).cloned() {
                    let mut subst = BTreeMap::new();
                    if let Some(hir_ty) = self
                        .hir
                        .expr_type(expr.id)
                        .map(|t| self.instantiate_hir_ty(t))
                    {
                        let resolved_hir = self.resolve_alias(&hir_ty);
                        if let TypeExpr::Named { name: hn, args: ha, .. } = &resolved_hir
                            && hn == name
                        {
                            let (hb, _) = resolve_type_args(
                                &tmpl.type_params,
                                &tmpl.type_param_defaults,
                                None,
                                ha,
                            );
                            for (k, v) in hb {
                                if !self.ty_is_incomplete(&v) {
                                    subst.insert(k, v);
                                }
                            }
                        }
                    }
                    if let Some(exp) = expected_ty {
                        let resolved_exp = self.resolve_alias(exp);
                        if let TypeExpr::Named { name: en, args: ea, .. } = &resolved_exp {
                            if en == name {
                                let (eb, _) = resolve_type_args(
                                    &tmpl.type_params,
                                    &tmpl.type_param_defaults,
                                    None,
                                    ea,
                                );
                                for (k, v) in eb {
                                    if v.display_name() != "Any" {
                                        subst.entry(k).or_insert(v);
                                    }
                                }
                            }
                        }
                    }
                    for (fname, fval) in fields.iter() {
                        if let Some(fd) = tmpl.fields.iter().find(|f| f.name == *fname) {
                            let aty = self.infer_expr_ty(fval, var_types);
                            self.unify_type_params(&fd.ty, &aty, &tmpl.type_params, &mut subst);
                        }
                    }
                    let concrete_args: Vec<TypeExpr> = tmpl
                        .type_params
                        .iter()
                        .map(|tp| {
                            if let Some(t) = subst
                                .get(tp)
                                .cloned()
                                .or_else(|| tmpl.type_param_defaults.get(tp).cloned())
                            {
                                t
                            } else {
                                if !self.hir.is_empty()
                                    && tmpl.fields.iter().any(|fd| {
                                        Self::type_contains_tparam(&fd.ty, &BTreeSet::from([tp.as_str()]))
                                    })
                                {
                                    self.lowering_errors.push(format!(
                                        "internal compiler error (DEF-227 fail-closed): cannot monomorphize generic record `{}` — type parameter `{}` is unresolved",
                                        name, tp
                                    ));
                                }
                                named_ty("Int")
                            }
                        })
                        .collect();
                    for (fname, fval) in fields.iter_mut() {
                        let f_exp = tmpl
                            .fields
                            .iter()
                            .find(|f| f.name == *fname)
                            .map(|fd| subst_type(&fd.ty, &subst));
                        self.rewrite_expr_generic_records(fval, var_types, f_exp.as_ref());
                    }
                    *name = self.ensure_record_monomorphized(name, &concrete_args);
                } else {
                    let rec_opt = self.records.get(name.as_str()).cloned();
                    for (fname, fval) in fields.iter_mut() {
                        let f_exp = rec_opt
                            .as_ref()
                            .and_then(|r| r.fields.iter().find(|f| f.name == *fname))
                            .map(|fd| fd.ty.clone());
                        self.rewrite_expr_generic_records(fval, var_types, f_exp.as_ref());
                    }
                }
            }
            ExprKind::Binary { left, right, .. } => {
                self.rewrite_expr_generic_records(left, var_types, None);
                self.rewrite_expr_generic_records(right, var_types, None);
            }
            ExprKind::Unary { expr: inner, .. }
            | ExprKind::Await(inner)
            | ExprKind::Old(inner) => {
                self.rewrite_expr_generic_records(inner, var_types, None);
            }
            ExprKind::Ident(s) => {
                if let Some(exp) = expected_ty {
                    let eb = self.resolve_alias(exp);
                    if let Some(mangled) = self.resolve_generic_enum_variant_mangled(s, &eb) {
                        *s = mangled;
                    }
                }
            }
            ExprKind::Field { target, field } => {
                if let ExprKind::Ident(ename) = &target.kind {
                    if self.generic_enums.contains_key(ename)
                        && self.enum_variants.contains_key(&format!("{}.{}", ename, field))
                    {
                        if let Some(exp) = expected_ty {
                            let eb = self.resolve_alias(exp);
                            let mono_opt = match &eb {
                                TypeExpr::Named { name: en, args: ea, .. } if en == ename && !ea.is_empty() => {
                                    Some(self.ensure_enum_monomorphized(ename, ea))
                                }
                                TypeExpr::Named { name: en, .. }
                                    if self.enums.contains_key(en) && en.starts_with(&format!("{}__", ename)) =>
                                {
                                    Some(en.clone())
                                }
                                _ => None,
                            };
                            if let Some(mono) = mono_opt {
                                let vname = format!("{}__{}", mono, field);
                                expr.kind = ExprKind::Ident(vname);
                                return;
                            }
                        }
                    }
                }
                self.rewrite_expr_generic_records(target, var_types, None);
            }
            ExprKind::TupleIndex { target, .. } => {
                self.rewrite_expr_generic_records(target, var_types, None);
            }
            ExprKind::Index { target, index } => {
                self.rewrite_expr_generic_records(target, var_types, None);
                self.rewrite_expr_generic_records(index, var_types, None);
            }
            ExprKind::Call { callee, args } => {
                // Check if this is a generic enum constructor call (`Leaf(1)` or `Tree.Node(l, v, r)`)!
                let gen_enum_hit: Option<(String, String)> = match &callee.kind {
                    ExprKind::Ident(vname) => {
                        let exp_hit = expected_ty.and_then(|exp| {
                            if let TypeExpr::Named { name: en, .. } = self.resolve_alias(exp) {
                                let es = en.rsplit('.').next().unwrap_or(en.as_str());
                                let ge_key = if self.generic_enums.contains_key(&en) {
                                    Some(en)
                                } else if self.generic_enums.contains_key(es) {
                                    Some(es.to_string())
                                } else {
                                    None
                                }?;
                                self.generic_enums
                                    .get(&ge_key)
                                    .is_some_and(|e| e.variants.iter().any(|v| v.name == *vname))
                                    .then_some((ge_key, vname.clone()))
                            } else {
                                None
                            }
                        });
                        exp_hit.or_else(|| {
                            self.enum_variants
                                .get(vname.as_str())
                                .and_then(|(en, _)| {
                                    if self.generic_enums.contains_key(en) {
                                        Some((en.clone(), vname.clone()))
                                    } else {
                                        None
                                    }
                                })
                        })
                    }
                    ExprKind::Field { target, field } => {
                        if let ExprKind::Ident(en) = &target.kind {
                            if self.generic_enums.contains_key(en)
                                && self.enum_variants.contains_key(&format!("{}.{}", en, field))
                            {
                                Some((en.clone(), field.clone()))
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                if let Some((ename, vname)) = gen_enum_hit {
                    if let Some(tmpl) = self.generic_enums.get(&ename).cloned() {
                        let vdecl = tmpl.variants.iter().find(|v| v.name == vname).cloned();
                        let mut subst = BTreeMap::new();
                        if let Some(hir_ty) = self
                            .hir
                            .expr_type(expr.id)
                            .map(|t| self.instantiate_hir_ty(t))
                        {
                            let hb = self.resolve_alias(&hir_ty);
                            if let TypeExpr::Named { name: hn, args: ha, .. } = &hb
                                && hn == &ename
                            {
                                for (tp, ta) in tmpl.type_params.iter().zip(ha.iter()) {
                                    if !self.ty_is_incomplete(ta) {
                                        subst.insert(tp.clone(), ta.clone());
                                    }
                                }
                            }
                        }
                        if let Some(exp) = expected_ty {
                            let eb = self.resolve_alias(exp);
                            if let TypeExpr::Named { name: en, args: ea, .. } = &eb {
                                if en == &ename {
                                    for (tp, ta) in tmpl.type_params.iter().zip(ea.iter()) {
                                        if ta.display_name() != "Any" {
                                            subst.entry(tp.clone()).or_insert_with(|| ta.clone());
                                        }
                                    }
                                }
                            }
                        }
                        if let Some(vd) = &vdecl {
                            for (fd, a) in vd.fields.iter().zip(args.iter()) {
                                let aty = self.infer_expr_ty(&a.value, var_types);
                                self.unify_type_params(&fd.ty, &aty, &tmpl.type_params, &mut subst);
                            }
                        }
                        let concrete_args: Vec<TypeExpr> = tmpl
                            .type_params
                            .iter()
                            .map(|tp| {
                                subst
                                    .get(tp)
                                    .cloned()
                                    .or_else(|| tmpl.type_param_defaults.get(tp).cloned())
                                    .unwrap_or_else(|| named_ty("Int"))
                            })
                            .collect();
                        let mono_ename = self.ensure_enum_monomorphized(&ename, &concrete_args);
                        if let Some(vd) = &vdecl {
                            for (fd, a) in vd.fields.iter().zip(args.iter_mut()) {
                                let f_exp = subst_type(&fd.ty, &subst);
                                self.rewrite_expr_generic_records(&mut a.value, var_types, Some(&f_exp));
                            }
                        } else {
                            for a in args.iter_mut() {
                                self.rewrite_expr_generic_records(&mut a.value, var_types, None);
                            }
                        }
                        callee.kind = ExprKind::Ident(format!("{}__{}", mono_ename, vname));
                        return;
                    }
                }
                self.rewrite_expr_generic_records(callee, var_types, None);
                let callee_ptys: Vec<TypeExpr> = match &callee.kind {
                    ExprKind::Ident(fname) => self
                        .fn_sigs
                        .get(fname)
                        .map(|s| s.params.iter().map(|p| p.ty.clone()).collect())
                        .unwrap_or_default(),
                    _ => Vec::new(),
                };
                for (i, a) in args.iter_mut().enumerate() {
                    let pexp = callee_ptys.get(i);
                    self.rewrite_expr_generic_records(&mut a.value, var_types, pexp);
                }
            }
            ExprKind::Tuple(es) => {
                let exp_elems = expected_ty.and_then(|t| match self.resolve_alias(t) {
                    TypeExpr::Tuple(ts, _) => Some(ts),
                    _ => None,
                });
                for (i, e) in es.iter_mut().enumerate() {
                    let e_exp = exp_elems.as_ref().and_then(|ts| ts.get(i));
                    self.rewrite_expr_generic_records(e, var_types, e_exp);
                }
            }
            ExprKind::List(es) => {
                let exp_elem = expected_ty.and_then(|t| match self.resolve_alias(t) {
                    TypeExpr::Named { name, args, .. } if name == "List" && !args.is_empty() => {
                        Some(args[0].clone())
                    }
                    _ => None,
                });
                for e in es {
                    self.rewrite_expr_generic_records(e, var_types, exp_elem.as_ref());
                }
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                self.rewrite_expr_generic_records(cond, var_types, None);
                let mut tv = var_types.clone();
                self.rewrite_block_generic_records(then_block, &mut tv, expected_ty);
                if let Some(eb) = else_branch {
                    self.rewrite_expr_generic_records(eb, var_types, expected_ty);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.rewrite_expr_generic_records(scrutinee, var_types, None);
                let st = self.infer_expr_ty(scrutinee, var_types);
                for arm in arms {
                    for p in &mut arm.patterns {
                        self.rewrite_pattern_generic_enums(p, &st);
                    }
                    let mut av = var_types.clone();
                    self.bind_arm_vars(&st, arm, &mut av);
                    if let Some(g) = &mut arm.guard {
                        self.rewrite_expr_generic_records(g, &av, None);
                    }
                    self.rewrite_expr_generic_records(&mut arm.body, &av, expected_ty);
                }
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
                let mut bv = var_types.clone();
                self.rewrite_block_generic_records(b, &mut bv, expected_ty);
            }
            ExprKind::Cast { expr, ty, .. } | ExprKind::TryCast { expr, ty, .. } => {
                self.rewrite_expr_generic_records(expr, var_types, None);
                *ty = self.rewrite_generic_record_ty(ty);
            }
            ExprKind::MatchPred { scrutinee, .. } => {
                self.rewrite_expr_generic_records(scrutinee, var_types, None);
            }
            ExprKind::ArrayRepeat { value, .. } => {
                self.rewrite_expr_generic_records(value, var_types, None);
            }
            _ => {}
        }
    }

    pub(super) fn box_call_args(
        &self,
        fname: &str,
        args: &mut [CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
    ) {
        let Some(sig) = self.fn_sigs.get(fname) else {
            return;
        };
        for (p, a) in sig.params.iter().zip(args.iter_mut()) {
            let aty = self.infer_expr_ty(&a.value, var_types);
            let v = a.value.clone();
            a.value = self.maybe_box_dyn(v, &p.ty, &aty);
        }
    }

    pub(super) fn is_ghost_call_expr(&self, expr: &Expr) -> bool {
        if let ExprKind::Call { callee, .. } = &expr.kind {
            match &callee.kind {
                ExprKind::Ident(fname) => {
                    return fname == "reveal" || self.ghost_fns.contains(fname);
                }
                ExprKind::GenericInst { expr: inner, .. } => {
                    if let ExprKind::Ident(fname) = &inner.kind {
                        return fname == "reveal" || self.ghost_fns.contains(fname);
                    }
                }
                ExprKind::Field { target, .. } => {
                    let tname = match &target.kind {
                        ExprKind::Ident(n) => Some(n.as_str()),
                        ExprKind::GenericInst { expr, .. } => match &expr.kind {
                            ExprKind::Ident(n) => Some(n.as_str()),
                            _ => None,
                        },
                        _ => None,
                    };
                    if let Some(tn) = tname {
                        if self.ghost_records.contains(tn) {
                            return true;
                        }
                    }
                }
                _ => {}
            }
        }
        false
    }

    pub(super) fn collect_type_predicates(&self, ty: &TypeExpr) -> Vec<Expr> {
        let mut preds = Vec::new();
        let mut cur = ty.clone();
        let mut guard = 0usize;
        while guard < 16 {
            guard += 1;
            match cur {
                TypeExpr::Named { ref name, ref args, .. } => {
                    if let Some(ta) = self.type_aliases.get(name) {
                        if ta.predicate.is_some() {
                            let p = instantiate_alias_predicate(ta, args)
                                .unwrap_or_else(|| Expr::new(ExprKind::Bool(false), ta.span));
                            preds.push(p);
                        }
                        cur = instantiate_alias_base(ta, args);
                    } else if let Some(base) = self.alias_bases.get(name) {
                        cur = base.clone();
                    } else {
                        break;
                    }
                }
                _ => break,
            }
        }
        if let TypeExpr::Named { ref name, .. } = cur
            && (self.type_aliases.contains_key(name) || self.alias_bases.contains_key(name))
        {
            preds.push(Expr::new(ExprKind::Bool(false), cur.span()));
        }
        preds
    }

    pub(super) fn is_refinement_cast_infallible(
        &self,
        src_ty: &TypeExpr,
        dst_ty: &TypeExpr,
        expr_id: NodeId,
    ) -> bool {
        if self
            .infallible_casts
            .contains_for(expr_id, self.cur_fn_name.as_deref())
        {
            return true;
        }
        // Pure widening to an unrefined base type with identical representation (e.g.
        // `refine_cast[Int](x)` where `x: SmallPos`) is trivially infallible without SMT.
        self.collect_type_predicates(dst_ty).is_empty()
            && self.resolve_alias(src_ty).display_name() == self.resolve_alias(dst_ty).display_name()
    }

    pub(super) fn lower_fallible_refinement_check(
        &mut self,
        lowered_val: Expr,
        src_ty: &TypeExpr,
        dst_ty: &TypeExpr,
        returns_option: bool,
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        sp: Span,
    ) -> Expr {
        let src_base = self.resolve_alias(src_ty);
        let dst_base = self.resolve_alias(dst_ty);
        let target_scalar_kind = |name: &str| -> Option<ScalarKind> {
            if self.layout.pointer_width == 32 {
                match name {
                    "ISize" => return Some(ScalarKind::I32),
                    "USize" | "CSize" => return Some(ScalarKind::U32),
                    _ => {}
                }
            }
            ScalarKind::from_name(name)
        };
        let src_sk = match &src_base {
            TypeExpr::Named { name, args, .. } if args.is_empty() => target_scalar_kind(name),
            _ => None,
        };
        let dst_sk = match &dst_base {
            TypeExpr::Named { name, args, .. } if args.is_empty() => target_scalar_kind(name),
            _ => None,
        };
        let needs_int_narrow_check = match (src_sk, dst_sk) {
            (Some(s), Some(d)) if s.is_int() && d.is_int() => {
                let (slo, shi) = (s.min_i128().unwrap(), s.max_i128().unwrap());
                let (dlo, dhi) = (d.min_i128().unwrap(), d.max_i128().unwrap());
                slo < dlo || shi > dhi
            }
            _ => false,
        };
        let needs_float_to_int_check = match (src_sk, dst_sk) {
            (Some(s), Some(d)) if s.is_float() && d.is_int() => true,
            _ => false,
        };

        let preds = self.collect_type_predicates(dst_ty);
        let ok_ctor = if returns_option { "Some" } else { "Ok" };
        let make_ok = |val: Expr| Expr {
            kind: ExprKind::Call {
                callee: Box::new(Expr {
                    kind: ExprKind::Ident(ok_ctor.into()),
                    span: sp,
                    id: Default::default(),
                }),
                args: vec![CallArg { name: None, value: val }],
            },
            span: sp,
            id: Default::default(),
        };
        let make_err = || {
            let tail = if returns_option {
                Expr {
                    kind: ExprKind::Ident("None".into()),
                    span: sp,
                    id: Default::default(),
                }
            } else {
                Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(Expr {
                            kind: ExprKind::Ident("Err".into()),
                            span: sp,
                            id: Default::default(),
                        }),
                        args: vec![CallArg {
                            name: None,
                            value: Expr {
                                kind: ExprKind::Str(format!(
                                    "refinement check failed for `{}`",
                                    dst_ty.display_name()
                                )),
                                span: sp,
                                id: Default::default(),
                            },
                        }],
                    },
                    span: sp,
                    id: Default::default(),
                }
            };
            Expr {
                kind: ExprKind::Block(Block {
                    stmts: vec![],
                    tail: Some(Box::new(tail)),
                    span: sp,
                }),
                span: sp,
                id: Default::default(),
            }
        };

        if needs_float_to_int_check {
            let d = dst_sk.unwrap();
            let (dlo, dhi) = (d.min_i128().unwrap(), d.max_i128().unwrap());
            let src_tmp = format!("__rc_f_{}", self.fresh_id());
            let mk_id = || Expr::new(ExprKind::Ident(src_tmp.clone()), sp);
            let f_src = |v: f64| {
                if src_sk == Some(ScalarKind::F32) {
                    Expr::new(
                        ExprKind::Cast {
                            expr: Box::new(Expr::new(ExprKind::Float(v), sp)),
                            ty: src_base.clone(),
                            mode: taut_syntax::CastMode::Wrapping,
                        },
                        sp,
                    )
                } else {
                    Expr::new(ExprKind::Float(v), sp)
                }
            };
            // `v == v` rejects NaN; lower/upper bounds reject +/-Inf and out-of-range floats.
            let not_nan = Expr::new(
                ExprKind::Binary { op: BinOp::Eq, left: Box::new(mk_id()), right: Box::new(mk_id()) },
                sp,
            );
            let ge_lo = Expr::new(
                ExprKind::Binary { op: BinOp::Ge, left: Box::new(mk_id()), right: Box::new(f_src(dlo as f64)) },
                sp,
            );
            let hi_cmp = match d {
                ScalarKind::I64 => Expr::new(
                    ExprKind::Binary { op: BinOp::Lt, left: Box::new(mk_id()), right: Box::new(f_src(9223372036854775808.0)) },
                    sp,
                ),
                ScalarKind::U64 => Expr::new(
                    ExprKind::Binary { op: BinOp::Lt, left: Box::new(mk_id()), right: Box::new(f_src(18446744073709551616.0)) },
                    sp,
                ),
                _ => Expr::new(
                    ExprKind::Binary { op: BinOp::Le, left: Box::new(mk_id()), right: Box::new(f_src(dhi as f64)) },
                    sp,
                ),
            };
            let range_cond = Expr::new(
                ExprKind::Binary {
                    op: BinOp::And,
                    left: Box::new(Expr::new(
                        ExprKind::Binary { op: BinOp::And, left: Box::new(not_nan), right: Box::new(ge_lo) },
                        sp,
                    )),
                    right: Box::new(hi_cmp),
                },
                sp,
            );
            let cast_from_src = Expr::new(
                ExprKind::Cast {
                    expr: Box::new(mk_id()),
                    ty: dst_base.clone(),
                    mode: taut_syntax::CastMode::Wrapping,
                },
                sp,
            );
            return Expr::new(
                ExprKind::Block(Block {
                    stmts: vec![Stmt::Let {
                        name: src_tmp,
                        ty: Some(src_base),
                        value: lowered_val,
                        is_mut: false,
                        span: sp,
                    }],
                    tail: Some(Box::new(Expr::new(
                        ExprKind::If {
                            cond: Box::new(range_cond),
                            then_block: Block { stmts: vec![], tail: Some(Box::new(make_ok(cast_from_src))), span: sp },
                            else_branch: Some(Box::new(make_err())),
                        },
                        sp,
                    ))),
                    span: sp,
                }),
                sp,
            );
        }

        if needs_int_narrow_check {
            let s = src_sk.unwrap();
            let d = dst_sk.unwrap();
            let (slo, shi) = (s.min_i128().unwrap(), s.max_i128().unwrap());
            let (dlo, dhi) = (d.min_i128().unwrap(), d.max_i128().unwrap());
            let src_tmp = format!("__rc_src_{}", self.fresh_id());
            let mut range_cond: Option<Expr> = None;
            let mut push_cmp = |op: BinOp, bound: i64| {
                let bound_expr = if s != ScalarKind::I64 {
                    Expr {
                        kind: ExprKind::Wrapping(Block {
                            stmts: vec![],
                            tail: Some(Box::new(Expr {
                                kind: ExprKind::Cast {
                                    expr: Box::new(Expr {
                                        kind: ExprKind::Int(bound),
                                        span: sp,
                                        id: Default::default(),
                                    }),
                                    ty: src_base.clone(),
                                    mode: taut_syntax::CastMode::Wrapping,
                                },
                                span: sp,
                                id: Default::default(),
                            })),
                            span: sp,
                        }),
                        span: sp,
                        id: Default::default(),
                    }
                } else {
                    Expr {
                        kind: ExprKind::Int(bound),
                        span: sp,
                        id: Default::default(),
                    }
                };
                let c = Expr {
                    kind: ExprKind::Binary {
                        op,
                        left: Box::new(Expr {
                            kind: ExprKind::Ident(src_tmp.clone()),
                            span: sp,
                            id: Default::default(),
                        }),
                        right: Box::new(bound_expr),
                    },
                    span: sp,
                    id: Default::default(),
                };
                range_cond = Some(match range_cond.take() {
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
            };
            if slo < dlo {
                push_cmp(BinOp::Ge, dlo as i64);
            }
            if shi > dhi && dhi <= i64::MAX as i128 {
                push_cmp(BinOp::Le, dhi as i64);
            }
            let cast_from_src = Expr {
                kind: ExprKind::Wrapping(Block {
                    stmts: vec![],
                    tail: Some(Box::new(Expr {
                        kind: ExprKind::Cast {
                            expr: Box::new(Expr {
                                kind: ExprKind::Ident(src_tmp.clone()),
                                span: sp,
                                id: Default::default(),
                            }),
                            ty: dst_base.clone(),
                            mode: taut_syntax::CastMode::Wrapping,
                        },
                        span: sp,
                        id: Default::default(),
                    })),
                    span: sp,
                }),
                span: sp,
                id: Default::default(),
            };
            let ok_branch = if preds.is_empty() {
                Block {
                    stmts: vec![],
                    tail: Some(Box::new(make_ok(cast_from_src))),
                    span: sp,
                }
            } else {
                let tmp_name = format!("__rc_v_{}", self.fresh_id());
                let mut combined: Option<Expr> = None;
                for p in &preds {
                    let substituted = normalize_refinement_pred_for_scalar(
                        &subst_self_in_expr(p, &tmp_name),
                        dst_sk,
                        &dst_base,
                    );
                    combined = Some(match combined {
                        None => substituted,
                        Some(acc) => Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::And,
                                left: Box::new(acc),
                                right: Box::new(substituted),
                            },
                            span: sp,
                            id: Default::default(),
                        },
                    });
                }
                let mut local_vt = var_types.clone();
                local_vt.insert(tmp_name.clone(), dst_base.clone());
                let lowered_cond = self.lower_expr(&combined.unwrap(), &local_vt, ret_ty, None);
                Block {
                    stmts: vec![Stmt::Let {
                        name: tmp_name.clone(),
                        ty: Some(dst_base.clone()),
                        value: cast_from_src,
                        is_mut: false,
                        span: sp,
                    }],
                    tail: Some(Box::new(Expr {
                        kind: ExprKind::If {
                            cond: Box::new(lowered_cond),
                            then_block: Block {
                                stmts: vec![],
                                tail: Some(Box::new(make_ok(Expr {
                                    kind: ExprKind::Ident(tmp_name),
                                    span: sp,
                                    id: Default::default(),
                                }))),
                                span: sp,
                            },
                            else_branch: Some(Box::new(make_err())),
                        },
                        span: sp,
                        id: Default::default(),
                    })),
                    span: sp,
                }
            };
            return Expr {
                kind: ExprKind::Block(Block {
                    stmts: vec![Stmt::Let {
                        name: src_tmp,
                        ty: Some(src_base),
                        value: lowered_val,
                        is_mut: false,
                        span: sp,
                    }],
                    tail: Some(Box::new(Expr {
                        kind: ExprKind::If {
                            cond: Box::new(range_cond.unwrap()),
                            then_block: ok_branch,
                            else_branch: Some(Box::new(make_err())),
                        },
                        span: sp,
                        id: Default::default(),
                    })),
                    span: sp,
                }),
                span: sp,
                id: Default::default(),
            };
        }

        let cast_val = if src_base.display_name() != dst_base.display_name() {
            Expr {
                kind: ExprKind::Cast {
                    expr: Box::new(lowered_val),
                    ty: dst_base.clone(),
                    mode: taut_syntax::CastMode::Wrapping,
                },
                span: sp,
             id: Default::default() }
        } else {
            lowered_val
        };
        if preds.is_empty() {
            return make_ok(cast_val);
        }
        let tmp_name = format!("__rc_v_{}", self.fresh_id());
        let mut combined: Option<Expr> = None;
        for p in &preds {
            let substituted = normalize_refinement_pred_for_scalar(
                &subst_self_in_expr(p, &tmp_name),
                dst_sk,
                &dst_base,
            );
            combined = Some(match combined {
                None => substituted,
                Some(acc) => Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::And,
                        left: Box::new(acc),
                        right: Box::new(substituted),
                    },
                    span: sp,
                 id: Default::default() },
            });
        }
        let mut local_vt = var_types.clone();
        local_vt.insert(tmp_name.clone(), dst_base.clone());
        let lowered_cond = self.lower_expr(&combined.unwrap(), &local_vt, ret_ty, None);
        Expr {
            kind: ExprKind::Block(Block {
                stmts: vec![Stmt::Let {
                    name: tmp_name.clone(),
                    ty: Some(dst_base),
                    value: cast_val,
                    is_mut: false,
                    span: sp,
                }],
                tail: Some(Box::new(Expr {
                    kind: ExprKind::If {
                        cond: Box::new(lowered_cond),
                        then_block: Block {
                            stmts: vec![],
                            tail: Some(Box::new(make_ok(Expr {
                                kind: ExprKind::Ident(tmp_name),
                                span: sp,
                                id: Default::default(),
                            }))),
                            span: sp,
                        },
                        else_branch: Some(Box::new(make_err())),
                    },
                    span: sp,
                 id: Default::default() })),
                span: sp,
            }),
            span: sp,
         id: Default::default() }
    }

    pub(super) fn resolve_concrete_monomorphized_method(
        &mut self,
        ty: &TypeExpr,
        method_name: &str,
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> Option<String> {
        let base = self.resolve_alias(ty);
        let TypeExpr::Named { name, args: rargs, .. } = &base else {
            return None;
        };
        let lookup_name = self.resolve_method_lookup_name(ty, name, method_name);
        let mname = self.resolve_concrete_method(
            &lookup_name,
            method_name,
            true,
            &[],
            &args[1..],
            var_types,
        )?;
        let final_fn = if let Some(tmpl) = self.generic_templates.get(&mname).cloned() {
            let mut subst = BTreeMap::new();
            for (tp, ra) in tmpl.type_params.iter().zip(rargs.iter()) {
                if ra.display_name() != "Any" {
                    subst.insert(tp.clone(), ra.clone());
                }
            }
            let inferred = self.infer_generic_subst(&tmpl, &[], args, var_types);
            for (k, v) in inferred {
                subst.entry(k).or_insert(v);
            }
            self.ensure_monomorphized(&mname, &subst).unwrap_or(mname)
        } else {
            mname
        };
        Some(final_fn)
    }

    #[inline(never)]
    pub(super) fn lower_elem_eq(
        &mut self,
        lhs: Expr,
        rhs: Expr,
        ty: &TypeExpr,
        var_types: &BTreeMap<String, TypeExpr>,
        sp: Span,
    ) -> Expr {
        let base = self.resolve_alias(ty);
        if let TypeExpr::Named { name, .. } = &base {
            let is_prim = ScalarKind::from_name(name).is_some()
                || self.bitfields.contains_key(name)
                || matches!(name.as_str(), "Bool" | "Text" | "Bytes" | "Any" | "Ptr" | "MutPtr" | "CStr");
            if !is_prim {
                let full_args = vec![
                    CallArg { name: None, value: lhs.clone() },
                    CallArg { name: None, value: rhs.clone() },
                ];
                if let Some(final_fn) = self.resolve_concrete_monomorphized_method(ty, "eq", &full_args, var_types) {
                    return Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr { kind: ExprKind::Ident(final_fn), span: sp , id: Default::default() }),
                            args: full_args,
                        },
                        span: sp,
                     id: Default::default() };
                }
            }
        }
        if let Some(s) = self.build_structural_eq(lhs.clone(), rhs.clone(), &base, var_types, sp) {
            return s;
        }
        Expr {
            kind: ExprKind::Binary {
                op: BinOp::Eq,
                left: Box::new(lhs),
                right: Box::new(rhs),
            },
            span: sp,
         id: Default::default() }
    }


}

/// Normalizes bare numeric literals (`0`, `0.0`, `1.0`) inside instantiated generic refinement
/// predicates (e.g. `NonNegative[Float]`, `NonNegative[USize]`, `UnitInterval[Float32]`) to
/// match the concrete target scalar type so runtime fallible checks (`x.as?(NonNegative[Float])`)
/// lower with exact matching operand types across MIR/JIT/LLVM/Kova (`D-80`).
fn normalize_refinement_pred_for_scalar(
    expr: &Expr,
    dst_sk: Option<ScalarKind>,
    dst_base: &TypeExpr,
) -> Expr {
    let Some(sk) = dst_sk else {
        return expr.clone();
    };
    let coerce_lit = |e: &Expr| -> Expr {
        match &e.kind {
            ExprKind::Int(n) if sk.is_float() => {
                let f = Expr::new(ExprKind::Float(*n as f64), e.span);
                if sk == ScalarKind::F32 {
                    Expr::new(
                        ExprKind::Cast {
                            expr: Box::new(f),
                            ty: dst_base.clone(),
                            mode: taut_syntax::CastMode::Proved,
                        },
                        e.span,
                    )
                } else {
                    f
                }
            }
            ExprKind::Int(_) if sk.is_int() && sk != ScalarKind::I64 => Expr::new(
                ExprKind::Cast {
                    expr: Box::new(e.clone()),
                    ty: dst_base.clone(),
                    mode: taut_syntax::CastMode::Wrapping,
                },
                e.span,
            ),
            ExprKind::Float(_) if sk == ScalarKind::F32 => Expr::new(
                ExprKind::Cast {
                    expr: Box::new(e.clone()),
                    ty: dst_base.clone(),
                    mode: taut_syntax::CastMode::Proved,
                },
                e.span,
            ),
            _ => normalize_refinement_pred_for_scalar(e, dst_sk, dst_base),
        }
    };
    match &expr.kind {
        ExprKind::Binary { op, left, right }
            if matches!(
                op,
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
            ) =>
        {
            Expr::new(
                ExprKind::Binary {
                    op: *op,
                    left: Box::new(coerce_lit(left)),
                    right: Box::new(coerce_lit(right)),
                },
                expr.span,
            )
        }
        ExprKind::Binary { op, left, right } => Expr::new(
            ExprKind::Binary {
                op: *op,
                left: Box::new(normalize_refinement_pred_for_scalar(left, dst_sk, dst_base)),
                right: Box::new(normalize_refinement_pred_for_scalar(right, dst_sk, dst_base)),
            },
            expr.span,
        ),
        ExprKind::Unary { op, expr: inner } => Expr::new(
            ExprKind::Unary {
                op: *op,
                expr: Box::new(normalize_refinement_pred_for_scalar(inner, dst_sk, dst_base)),
            },
            expr.span,
        ),
        _ => expr.clone(),
    }
}
