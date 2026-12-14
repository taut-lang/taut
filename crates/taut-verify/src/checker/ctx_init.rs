use super::*;

/// Clones a `FnDecl` signature/contracts/attributes while dropping its `body` AST block
/// (zero memory retained for function bodies in signature/overload/method lookup maps).
pub(super) fn strip_fn_body(f: &FnDecl) -> FnDecl {
    FnDecl {
        attrs: f.attrs.clone(),
        is_pub: f.is_pub,
        is_pub_pkg: f.is_pub_pkg,
        is_pure: f.is_pure,
        is_async: f.is_async,
        is_test: f.is_test,
        is_unsafe: f.is_unsafe,
        is_comptime: f.is_comptime,
        is_ghost: f.is_ghost,
        name: f.name.clone(),
        type_params: f.type_params.clone(),
        type_param_bounds: f.type_param_bounds.clone(),
        type_param_where: f.type_param_where.clone(),
        params: f.params.clone(),
        ret_ty: f.ret_ty.clone(),
        effects: f.effects.clone(),
        requires: f.requires.clone(),
        ensures: f.ensures.clone(),
        decreases: f.decreases.clone(),
        body: Block {
            stmts: Vec::new(),
            tail: None,
            span: f.body.span,
        },
        span: f.span,
    }
}

fn fn_needs_body_in_all_fns(f: &FnDecl) -> bool {
    !f.type_params.is_empty()
        || f.attrs.iter().any(|a| {
            matches!(
                a.name.as_str(),
                "gpu.kernel" | "gpu.device" | "gpu.graph"
            ) || a.name.ends_with(".kernel")
                || a.name.ends_with(".device")
                || a.name.ends_with(".graph")
        })
}

impl CheckerCtx {
    pub(super) fn new(program: &Program) -> Self {
        let mut type_aliases = BTreeMap::new();
        let mut records = BTreeMap::new();
        let mut enums = BTreeMap::new();
        let mut enum_variants = BTreeMap::new();
        let mut bitfields = BTreeMap::new();
        let mut unions = BTreeMap::new();
        let mut extern_fns = BTreeMap::new();
        let mut raw_consts = Vec::new();
        let layout = LayoutEngine::from_program(program);
        let mut interfaces = BTreeMap::new();
        let mut inherent_methods: BTreeMap<(String, String), Vec<FnDecl>> = BTreeMap::new();
        let mut interface_impls: BTreeSet<(String, String)> = BTreeSet::new();
        let mut from_impls: BTreeSet<(String, String)> = BTreeSet::new();
        let mut impl_methods: BTreeMap<(String, String), Vec<(String, FnDecl)>> = BTreeMap::new();
        let mut type_assoc_types: BTreeMap<(String, String), (Vec<String>, TypeExpr)> =
            BTreeMap::new();
        let mut pure_fns: BTreeMap<String, FnDecl> = BTreeMap::new();
        let mut pure_fn_overloads: BTreeMap<String, Vec<FnDecl>> = BTreeMap::new();
        let mut no_heap_fns = BTreeSet::new();
        let mut fip_fns = BTreeSet::new();
        let mut linear_records = BTreeSet::new();
        let mut must_use_types: BTreeMap<String, Option<String>> = BTreeMap::new();
        must_use_types.insert(
            "Result".into(),
            Some("`Result` may contain an error and must be handled".into()),
        );
        let mut all_fns = BTreeMap::new();
        let mut fn_overloads: BTreeMap<String, Vec<FnDecl>> = BTreeMap::new();
        let mut fn_lowered_syms: BTreeMap<(String, (u32, usize, usize)), String> = BTreeMap::new();
        let mut method_lowered_syms: BTreeMap<(String, String, (u32, usize, usize)), String> =
            BTreeMap::new();
        let mut async_fns = BTreeSet::new();
        let mut init_diagnostics: Vec<Diagnostic> = Vec::new();
        async_fns.insert("yield_val".into());

        let mut extern_fn_decls: Vec<ExternFnDecl> = Vec::new();
        for item in &program.items {
            match item {
                Item::TypeAlias(t) => {
                    if let Some(reason) = extract_must_use_attr(&t.attrs) {
                        must_use_types.insert(t.name.clone(), reason);
                    }
                    type_aliases.insert(t.name.clone(), t.clone());
                }
                Item::Record(r) => {
                    if r.is_linear || r.attrs.iter().any(|a| a.name == "linear") {
                        linear_records.insert(r.name.clone());
                    }
                    if let Some(reason) = extract_must_use_attr(&r.attrs) {
                        must_use_types.insert(r.name.clone(), reason);
                    }
                    records.insert(r.name.clone(), r.clone());
                }
                Item::Enum(e) => {
                    if let Some(reason) = extract_must_use_attr(&e.attrs) {
                        must_use_types.insert(e.name.clone(), reason);
                    }
                    enums.insert(e.name.clone(), e.clone());
                    for v in &e.variants {
                        let payload_tys: Vec<TypeExpr> =
                            v.fields.iter().map(|f| f.ty.clone()).collect();
                        let info = VariantInfo {
                            enum_name: e.name.clone(),
                            payload_tys,
                        };
                        if !matches!(v.name.as_str(), "None" | "Some" | "Ok" | "Err") {
                            enum_variants.entry(v.name.clone()).or_insert_with(|| info.clone());
                        }
                        enum_variants.insert(format!("{}.{}", e.name, v.name), info);
                    }
                }
                Item::Bitfield(bf) => {
                    bitfields.insert(bf.name.clone(), bf.clone());
                }
                Item::Union(u) => {
                    unions.insert(u.name.clone(), u.clone());
                }
                Item::ExternFn(ef) => {
                    extern_fn_decls.push(ef.clone());
                    extern_fns.insert(ef.name.clone(), ef.clone());
                }
                Item::Const(c) => {
                    raw_consts.push(c.clone());
                }
                Item::Interface(iface) => {
                    interfaces.insert(iface.name.clone(), iface.clone());
                }
                Item::Impl(_) => {}
                Item::Fn(f) => {
                    if f.is_pure {
                        if let Some(first) = pure_fns.get(&f.name) {
                            let ov = pure_fn_overloads
                                .entry(f.name.clone())
                                .or_insert_with(|| vec![first.clone()]);
                            ov.push(f.clone());
                        } else {
                            pure_fns.insert(f.name.clone(), f.clone());
                        }
                    }
                    if f.attrs.iter().any(|a| a.name == "mem.no_heap") {
                        no_heap_fns.insert(f.name.clone());
                    }
                    if f.attrs.iter().any(|a| a.name == "mem.fip") {
                        fip_fns.insert(f.name.clone());
                    }
                    if f.is_async {
                        async_fns.insert(f.name.clone());
                    }
                    let fn_for_all = if fn_needs_body_in_all_fns(f) {
                        f.clone()
                    } else {
                        strip_fn_body(f)
                    };
                    let fn_sig_only = strip_fn_body(f);
                    all_fns.entry(f.name.clone()).or_insert(fn_for_all);
                    fn_overloads.entry(f.name.clone()).or_default().push(fn_sig_only);
                }
                _ => {}
            }
        }

        // Register built-in `Span[T]` record when `std.mem` is not explicitly imported so
        // zero-alloc `b"..."` byte-span literals (`D-55`) work in freestanding / `--no-runtime` code.
        if !records.contains_key("Span") {
            if let Ok(prelude) = taut_syntax::parse(
                "pub record Span[T] {\n    ptr Ptr[T]\n    len Int\n    where len >= 0\n}\n",
            ) {
                for item in prelude.items {
                    if let Item::Record(r) = item {
                        records.insert(r.name.clone(), r);
                    }
                }
            }
        }
        // Register standard prelude `StateMachine` interface if not explicitly defined/imported,
        // so standalone executable `@verify.model_check` files and doctests work without boilerplate.
        if !interfaces.contains_key("StateMachine") {
            if let Ok(prelude) = taut_syntax::parse(
                "pub trait StateMachine { type Event\n type Rejection\n pure fn step(self, event Self.Event) Result[Self, Self.Rejection] }",
            ) {
                if let Some(Item::Interface(iface)) = prelude.items.into_iter().next() {
                    interfaces.insert("StateMachine".into(), iface);
                }
            }
        }

        // Formal symbol-ownership uniqueness check:
        // 1. An `extern "C" fn` must never collide with a Taut `fn` under the same unmangled name
        //    (prevents Perceus RC ownership confusion such as `extern "C" fn open(...) Int32` vs
        //    `std.os.fs.open(...) Result[File, FsError]`).
        // 2. Duplicate `extern "C" fn` declarations under the same name must agree on parameter & return types.
        {
            let mut seen_externs: BTreeMap<String, &ExternFnDecl> = BTreeMap::new();
            for ef in &extern_fn_decls {
                if let Some(f) = all_fns.get(&ef.name) {
                    init_diagnostics.push(Diagnostic {
                        code: "E0202".into(),
                        message: format!(
                            "duplicate declaration: `extern \"{}\" fn {}` collides with Taut function `{}` in the same namespace",
                            ef.abi, ef.name, f.name
                        ),
                        span: ef.span,
                        notes: vec![
                            "extern C declarations and Taut functions cannot share an unmangled name in the same package because their calling conventions and Perceus RC ownership differ".into(),
                        ],
                        counterexample: BTreeMap::new(),
                    });
                }
                if let Some(prev) = seen_externs.get(&ef.name) {
                    let prev_psig = overload_sig_key(&prev.params, &[], &type_aliases);
                    let cur_psig = overload_sig_key(&ef.params, &[], &type_aliases);
                    let prev_ret = prev.ret_ty.as_ref().map(|t| t.display_name());
                    let cur_ret = ef.ret_ty.as_ref().map(|t| t.display_name());
                    if prev_psig != cur_psig || prev_ret != cur_ret || prev.is_variadic != ef.is_variadic {
                        init_diagnostics.push(Diagnostic {
                            code: "E0202".into(),
                            message: format!(
                                "conflicting `extern \"{}\" fn {}` declarations with incompatible signatures",
                                ef.abi, ef.name
                            ),
                            span: ef.span,
                            notes: vec![
                                format!(
                                    "previous declaration had params `{}` -> `{}`",
                                    format_overload_param_sig(&prev.params),
                                    prev_ret.as_deref().unwrap_or("Unit")
                                ),
                            ],
                            counterexample: BTreeMap::new(),
                        });
                    }
                } else {
                    seen_externs.insert(ef.name.clone(), ef);
                }
            }
        }

        // Validate that overloaded top-level functions have distinct erased parameter signatures
        // and precompute canonical lowered symbols for `VerifiedHir.generic_calls`.
        for (fname, cands) in &fn_overloads {
            let non_ghost_count = cands
                .iter()
                .filter(|f| !f.is_ghost && !f.is_evolution_lens_fn())
                .count();
            for f in cands {
                if !f.is_ghost && !f.is_evolution_lens_fn() {
                    let sym = taut_syntax::mangle_top_fn_sym(
                        fname,
                        non_ghost_count > 1,
                        &f.params,
                        &f.type_params,
                        &type_aliases,
                    );
                    fn_lowered_syms
                        .insert((fname.clone(), (f.span.file_id, f.span.start, f.span.end)), sym);
                }
            }
            if cands.len() > 1 {
                let mut seen: BTreeMap<String, Span> = BTreeMap::new();
                for f in cands {
                    let sig = overload_sig_key(&f.params, &f.type_params, &type_aliases);
                    if seen.contains_key(&sig) {
                        init_diagnostics.push(Diagnostic {
                            code: "E0202".into(),
                            message: format!(
                                "duplicate function overload `{}` with identical parameter signature `{}`",
                                fname,
                                format_overload_param_sig(&f.params)
                            ),
                            span: f.span,
                            notes: vec![
                                "overloaded functions must differ in parameter count or erased base parameter types".into(),
                            ],
                            counterexample: BTreeMap::new(),
                        });
                    } else {
                        seen.insert(sig, f.span);
                    }
                }
            }
        }

        // Second pass: pre-collect associated type bindings across all `impl` blocks
        // so supertrait impls (e.g. `impl IndexMut` inheriting `Self.Key`/`Self.Output` from `Index`)
        // resolve regardless of declaration order.
        for item in &program.items {
            if let Item::Impl(imp) = item {
                let tname = type_head_name(&imp.target_ty);
                for (aname, aty) in &imp.assoc_bindings {
                    type_assoc_types.insert(
                        (tname.clone(), aname.clone()),
                        (imp.type_params.clone(), aty.clone()),
                    );
                }
            }
        }
        let mut seen_interface_impls: BTreeMap<(String, String), Span> = BTreeMap::new();
        for item in &program.items {
            if let Item::Impl(imp) = item {
                let tname = type_head_name(&imp.target_ty);
                let mut eff_assoc: BTreeMap<String, TypeExpr> = BTreeMap::new();
                for ((tn, an), (_, aty)) in &type_assoc_types {
                    if tn == &tname {
                        eff_assoc.insert(an.clone(), aty.clone());
                    }
                }
                for (aname, aty) in &imp.assoc_bindings {
                    eff_assoc.insert(aname.clone(), aty.clone());
                }
                let eff_assoc_vec: Vec<(String, TypeExpr)> = eff_assoc.into_iter().collect();
                if let Some(iface_ty) = &imp.interface {
                    let iname = type_head_name(iface_ty);
                    let dup_key = (iface_ty.display_name(), imp.target_ty.display_name());
                    if seen_interface_impls.contains_key(&dup_key) {
                        init_diagnostics.push(Diagnostic {
                            code: "E0507".into(),
                            message: format!(
                                "duplicate implementation of trait `{}` for `{}`",
                                dup_key.0, dup_key.1
                            ),
                            span: imp.span,
                            notes: vec![
                                "each `(Interface, Target)` pair may have at most one implementation in scope".into(),
                            ],
                            counterexample: BTreeMap::new(),
                        });
                    } else {
                        seen_interface_impls.insert(dup_key, imp.span);
                    }
                    interface_impls.insert((iname.clone(), tname.clone()));
                    if iname == "From" {
                        if let TypeExpr::Named { args: iargs, .. } = iface_ty {
                            if let Some(src_ty) = iargs.first() {
                                from_impls.insert((imp.target_ty.display_name(), src_ty.display_name()));
                                from_impls.insert((tname.clone(), type_head_name(src_ty)));
                            }
                        }
                    }
                    let mut provided = BTreeSet::new();
                    for m in &imp.methods {
                        provided.insert(m.name.clone());
                        let m_sig = strip_fn_body(m);
                        let mut sub = subst_fn_with_assoc(&m_sig, &imp.target_ty, &eff_assoc_vec);
                        let mut combined_tps = Vec::new();
                        for tp in &imp.type_params {
                            if !combined_tps.contains(tp) {
                                combined_tps.push(tp.clone());
                            }
                        }
                        for tp in &sub.type_params {
                            if !combined_tps.contains(tp) {
                                combined_tps.push(tp.clone());
                            }
                        }
                        sub.type_params = combined_tps;
                        for (tp, bs) in &imp.type_param_bounds {
                            sub.type_param_bounds
                                .entry(tp.clone())
                                .or_default()
                                .extend(bs.iter().cloned());
                        }
                        if !sub.attrs.iter().any(|a| a.name == "must_use") {
                            if let Some(idecl) = interfaces.get(&iname) {
                                if let Some(im) = idecl.methods.iter().find(|im| im.name == m.name) {
                                    if let Some(mu_attr) = im.attrs.iter().find(|a| a.name == "must_use") {
                                        sub.attrs.push(mu_attr.clone());
                                    }
                                }
                            }
                        }
                        let sym = taut_syntax::mangle_interface_method_sym(&tname, iface_ty, &m.name);
                        method_lowered_syms
                            .entry((
                                tname.clone(),
                                m.name.clone(),
                                (m.span.file_id, m.span.start, m.span.end),
                            ))
                            .or_insert(sym);
                        impl_methods
                            .entry((tname.clone(), m.name.clone()))
                            .or_default()
                            .push((iname.clone(), sub));
                    }
                    // Inherit any default methods from the interface not overridden by this impl
                    if let Some(idecl) = interfaces.get(&iname) {
                        for im in &idecl.methods {
                            if !provided.contains(&im.name) && im.default_body.is_some() {
                                let mut sub = strip_fn_body(&iface_method_to_fn_decl_with_assoc(
                                    im,
                                    &imp.target_ty,
                                    &imp.assoc_bindings,
                                ));
                                let mut combined_tps = Vec::new();
                                for tp in &imp.type_params {
                                    if !combined_tps.contains(tp) {
                                        combined_tps.push(tp.clone());
                                    }
                                }
                                for tp in &sub.type_params {
                                    if !combined_tps.contains(tp) {
                                        combined_tps.push(tp.clone());
                                    }
                                }
                                sub.type_params = combined_tps;
                                for (tp, bs) in &imp.type_param_bounds {
                                    sub.type_param_bounds
                                        .entry(tp.clone())
                                        .or_default()
                                        .extend(bs.iter().cloned());
                                }
                                let sym =
                                    taut_syntax::mangle_interface_method_sym(&tname, iface_ty, &im.name);
                                method_lowered_syms
                                    .entry((
                                        tname.clone(),
                                        im.name.clone(),
                                        (im.span.file_id, im.span.start, im.span.end),
                                    ))
                                    .or_insert(sym);
                                impl_methods
                                    .entry((tname.clone(), im.name.clone()))
                                    .or_default()
                                    .push((iname.clone(), sub));
                            }
                        }
                    }
                } else {
                    for m in &imp.methods {
                        let m_sig = strip_fn_body(m);
                        let mut sub = subst_fn_self(&m_sig, &imp.target_ty);
                        // Prepend impl-level type params (e.g. `T` on `impl[T] List[T]`) before method-level type params (e.g. `U` on `fn map[U]`)
                        let mut combined_tps = Vec::new();
                        for tp in &imp.type_params {
                            if !combined_tps.contains(tp) {
                                combined_tps.push(tp.clone());
                            }
                        }
                        for tp in &sub.type_params {
                            if !combined_tps.contains(tp) {
                                combined_tps.push(tp.clone());
                            }
                        }
                        sub.type_params = combined_tps;
                        for (tp, bs) in &imp.type_param_bounds {
                            sub.type_param_bounds
                                .entry(tp.clone())
                                .or_default()
                                .extend(bs.iter().cloned());
                        }
                        inherent_methods
                            .entry((tname.clone(), m.name.clone()))
                            .or_default()
                            .push(sub);
                    }
                }
            }
        }

        // Validate that overloaded inherent methods on the same type have distinct erased parameter signatures
        // and precompute canonical lowered symbols for `VerifiedHir.method_calls` / `op_calls`.
        for ((tname, mname), cands) in &inherent_methods {
            let is_overloaded = cands.len() > 1;
            for m in cands {
                let sym = taut_syntax::mangle_inherent_method_sym(
                    tname,
                    mname,
                    is_overloaded,
                    &m.params,
                    &m.type_params,
                    &type_aliases,
                );
                method_lowered_syms.insert(
                    (
                        tname.clone(),
                        mname.clone(),
                        (m.span.file_id, m.span.start, m.span.end),
                    ),
                    sym,
                );
            }
            if is_overloaded {
                let mut seen: BTreeMap<String, Span> = BTreeMap::new();
                for m in cands {
                    let sig = overload_sig_key(&m.params, &m.type_params, &type_aliases);
                    if seen.contains_key(&sig) {
                        init_diagnostics.push(Diagnostic {
                            code: "E0202".into(),
                            message: format!(
                                "duplicate method overload `{}.{}` with identical parameter signature `{}`",
                                tname,
                                mname,
                                format_overload_param_sig(&m.params)
                            ),
                            span: m.span,
                            notes: vec![
                                "overloaded methods must differ in receiver kind, parameter count, or erased base parameter types".into(),
                            ],
                            counterexample: BTreeMap::new(),
                        });
                    } else {
                        seen.insert(sig, m.span);
                    }
                }
            }
        }

        // Transitive linear container closure (Milestone M2):
        // Any `record` holding a linear field or `enum` with a variant carrying a linear payload
        // (e.g. `enum TxStep { Ok(Tx), Fail(FailedTx, DbErr) }`) is transitively linear so it
        // cannot be silently dropped, ignored, or wildcard-discarded (`E0821`).
        if !linear_records.is_empty() {
            loop {
                let mut changed = false;
                for (rname, r) in &records {
                    if linear_records.contains(rname) {
                        continue;
                    }
                    if r.fields.iter().any(|f| {
                        type_expr_to_linear_name(&f.ty, &linear_records)
                            .is_some_and(|s| is_linear_ty_name(&s, &linear_records))
                    }) {
                        linear_records.insert(rname.clone());
                        changed = true;
                    }
                }
                for (ename, e) in &enums {
                    if linear_records.contains(ename) {
                        continue;
                    }
                    if e.variants.iter().any(|v| {
                        v.fields.iter().any(|f| {
                            type_expr_to_linear_name(&f.ty, &linear_records)
                                .is_some_and(|s| is_linear_ty_name(&s, &linear_records))
                        })
                    }) {
                        linear_records.insert(ename.clone());
                        changed = true;
                    }
                }
                if !changed {
                    break;
                }
            }
        }
        let mut linear_enum_payloads: BTreeMap<(String, String), Vec<Option<String>>> =
            BTreeMap::new();
        let mut all_variants_linear_enums: BTreeSet<String> = BTreeSet::new();
        let mut short_variant_counts: BTreeMap<String, usize> = BTreeMap::new();
        for (ename, e) in &enums {
            if !linear_records.contains(ename) {
                continue;
            }
            for v in &e.variants {
                *short_variant_counts.entry(v.name.clone()).or_insert(0) += 1;
            }
        }
        for (ename, e) in &enums {
            if !linear_records.contains(ename) {
                continue;
            }
            let mut all_lin = !e.variants.is_empty();
            for v in &e.variants {
                let slots: Vec<Option<String>> = v
                    .fields
                    .iter()
                    .map(|f| {
                        type_expr_to_linear_name(&f.ty, &linear_records)
                            .filter(|s| is_linear_ty_name(s, &linear_records))
                    })
                    .collect();
                if !slots.iter().any(|s| s.is_some()) {
                    all_lin = false;
                }
                linear_enum_payloads.insert((ename.clone(), v.name.clone()), slots.clone());
                if short_variant_counts.get(&v.name).copied().unwrap_or(0) == 1 {
                    linear_enum_payloads.insert(("*".into(), v.name.clone()), slots);
                }
            }
            if all_lin {
                all_variants_linear_enums.insert(ename.clone());
            }
        }

        // Automatic private purity inference (Milestone M1):
        // Module-local private functions without side effects are inferred pure so they work
        // directly in `requires`/`ensures`/`where`/`assert`, L0 CTFE, Phase-1 pure summaries,
        // and Z3 axioms with zero boilerplate `pure` annotations.
        let inferred_pure_fns = purity_ghost::infer_private_pure_fns(
            program,
            &all_fns,
            &fn_overloads,
            &extern_fns,
            &records,
            &enum_variants,
            &inherent_methods,
            &impl_methods,
        );
        for fname in &inferred_pure_fns {
            if let Some(f) = all_fns.get_mut(fname) {
                f.is_pure = true;
            }
            if let Some(ov) = fn_overloads.get_mut(fname) {
                for cand in ov.iter_mut() {
                    cand.is_pure = true;
                }
            }
        }
        if !inferred_pure_fns.is_empty() {
            for item in &program.items {
                if let Item::Fn(f) = item
                    && inferred_pure_fns.contains(&f.name)
                {
                    let mut pf = f.clone();
                    pf.is_pure = true;
                    if let Some(first) = pure_fns.get(&f.name) {
                        if first.span != pf.span {
                            let ov = pure_fn_overloads
                                .entry(f.name.clone())
                                .or_insert_with(|| vec![first.clone()]);
                            ov.push(pf);
                        }
                    } else {
                        pure_fns.insert(f.name.clone(), pf);
                    }
                }
            }
        }
        let inferred_ghost_fns = purity_ghost::infer_ghost_only_fns(program, &records, &type_aliases);

        // Compute fixpoint subset of `pure_fn_overloads` that are strictly scalar (Int/Float/Bool) and SMT-encodable.
        // Single-definition pure functions keep their raw name; overloaded pure functions are registered under
        // their deterministic mangled overload name (`abs__ov__Int`, `abs__ov__Float`) in `smt_pure_fns` and
        // indexed via `smt_pure_overloads` so Z3 gets distinct `define-fun` symbols with zero sort collisions!
        let type_aliases_arc = Arc::new(type_aliases);
        let adt_registry = crate::smt::SmtAdtRegistry::from_enums(&enums, &type_aliases_arc);
        let all_fn_names: BTreeSet<String> = all_fns.keys().cloned().collect();
        let recursive_sccs = Arc::new(compute_recursive_fn_sccs(program, &all_fn_names));
        let non_total_fns = Arc::new(compute_non_total_fns(program, &all_fn_names, &recursive_sccs));
        let resolve_scalar_smt_ty = |ty: &TypeExpr| -> Option<TypeExpr> {
            let mut cur = ty;
            for _ in 0..8 {
                if let TypeExpr::Named { name, args, .. } = cur {
                    if !args.is_empty() {
                        return None;
                    }
                    if ScalarKind::from_name(name).is_some_and(|k| k.is_int() || k.is_float())
                        || name == "Bool"
                        || adt_registry.enums.contains_key(name)
                    {
                        return Some(cur.clone());
                    }
                    if let Some(alias) = type_aliases_arc.get(name) {
                        cur = &alias.base;
                        continue;
                    }
                    return None;
                }
                return None;
            }
            None
        };
        let mut consts: BTreeMap<String, (ConstDecl, Option<i64>, Option<f64>)> = BTreeMap::new();
        for c in raw_consts {
            let iv = if c.is_mutable_static() {
                None
            } else {
                eval_const_int(&c.value, &consts, &layout)
            };
            let fv = if c.is_mutable_static() {
                None
            } else {
                eval_const_float(&c.value, &consts)
            };
            consts.insert(c.name.clone(), (c, iv, fv));
        }

        // Flatten all pure function candidates by reference `(smt_key, orig_name, &FnDecl)`.
        let mut pure_smt_candidates: Vec<(String, String, &FnDecl)> = Vec::new();
        for (orig_name, f) in &pure_fns {
            if pure_fn_overloads.contains_key(orig_name) {
                continue;
            }
            let is_overloaded = fn_overloads.get(orig_name).is_some_and(|v| v.len() > 1);
            let smt_key = if is_overloaded {
                let sig = overload_sig_key(&f.params, &f.type_params, &type_aliases_arc);
                mangled_overload_name(orig_name, &sig)
            } else {
                orig_name.clone()
            };
            pure_smt_candidates.push((smt_key, orig_name.clone(), f));
        }
        for (orig_name, cands) in &pure_fn_overloads {
            let is_overloaded = fn_overloads.get(orig_name).is_some_and(|v| v.len() > 1);
            for f in cands {
                let smt_key = if is_overloaded {
                    let sig = overload_sig_key(&f.params, &f.type_params, &type_aliases_arc);
                    mangled_overload_name(orig_name, &sig)
                } else {
                    orig_name.clone()
                };
                pure_smt_candidates.push((smt_key, orig_name.clone(), f));
            }
        }

        let mut smt_pure_fns: BTreeMap<String, FnDecl> = BTreeMap::new();
        let mut smt_pure_overloads: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut known_float_fns: BTreeMap<String, crate::smt::SmtSort> = BTreeMap::new();
        let mut known_fn_param_sorts: BTreeMap<String, Vec<crate::smt::SmtSort>> = BTreeMap::new();
        loop {
            let mut added = false;
            for (smt_key, orig_name, f) in &pure_smt_candidates {
                if smt_pure_fns.contains_key(smt_key) {
                    continue;
                }
                let Some(resolved_ret) = f.ret_ty.as_ref().and_then(&resolve_scalar_smt_ty) else {
                    continue;
                };
                let mut resolved_params = Vec::with_capacity(f.params.len());
                let mut params_ok = true;
                for p in &f.params {
                    if let Some(pt) = resolve_scalar_smt_ty(&p.ty) {
                        let mut p2 = p.clone();
                        p2.ty = pt;
                        resolved_params.push(p2);
                    } else {
                        params_ok = false;
                        break;
                    }
                }
                if !params_ok {
                    continue;
                }
                let mut f_inlined = (*f).clone();
                f_inlined.name = smt_key.clone();
                f_inlined.params = resolved_params;
                f_inlined.ret_ty = Some(resolved_ret);
                let param_bound: BTreeSet<String> =
                    f_inlined.params.iter().map(|p| p.name.clone()).collect();
                inline_int_consts_in_block(&mut f_inlined.body, &consts, &param_bound);
                let mut callees = crate::smt::pure_fn_callees(&f_inlined);
                // Rewrite calls ONLY if this function actually calls an overloaded SMT pure fn!
                if !smt_pure_overloads.is_empty()
                    && callees.iter().any(|c| smt_pure_overloads.contains_key(c))
                {
                    let mut tmp_q = crate::smt::SmtQuery::new(smt_pure_fns.clone())
                        .with_type_aliases(Arc::clone(&type_aliases_arc))
                        .with_pure_fn_overloads(smt_pure_overloads.clone());
                    for p in &f_inlined.params {
                        if let Ok(s) =
                            crate::smt::type_to_smt_sort_enum_with_aliases(&p.ty, &type_aliases_arc)
                        {
                            tmp_q.vars.insert(p.name.clone(), s);
                        }
                    }
                    f_inlined.body =
                        tmp_q.canonicalize_block_calls_with_subst(&f_inlined.body, &BTreeMap::new());
                    callees = crate::smt::pure_fn_callees(&f_inlined);
                }
                let mut bound: BTreeSet<String> = param_bound;
                let mut free = BTreeSet::new();
                collect_captured_idents_block(&f_inlined.body, &mut bound, &mut free);
                // Ignore pure fn calls & ADT enum/constructor names when checking unbound identifiers
                for c in &callees {
                    free.remove(c);
                }
                free.retain(|v| {
                    !adt_registry.enums.contains_key(v) && adt_registry.lookup_variant(v).is_none()
                });
                if !free.is_empty() {
                    continue;
                }
                if !callees.iter().all(|c| {
                    c == smt_key
                        || smt_pure_fns.contains_key(c)
                        || adt_registry.lookup_variant(c).is_some()
                }) {
                    continue;
                }
                let uses_adt = adt_registry.fn_uses_adt(&f_inlined, &type_aliases_arc);
                let cand_float = f_inlined.ret_ty.as_ref().and_then(|rt| {
                    crate::smt::type_to_smt_sort_enum_with_aliases(rt, &type_aliases_arc)
                        .ok()
                        .filter(|fs| fs.is_float_like())
                });
                let cand_ps =
                    crate::smt::fn_param_sorts_for_decl_with_aliases(&f_inlined, &type_aliases_arc);
                let prev_f = cand_float.and_then(|fs| known_float_fns.insert(smt_key.clone(), fs));
                let prev_p = cand_ps.as_ref().and_then(|ps| {
                    known_fn_param_sorts.insert(smt_key.clone(), ps.clone())
                });
                let ok_encode = if uses_adt {
                    let is_rec = callees.iter().any(|c| c == smt_key);
                    crate::smt::with_active_adt_registry(&adt_registry, || {
                        adt_registry
                            .encode_adt_pure_fn(
                                &f_inlined,
                                is_rec,
                                &known_float_fns,
                                &known_fn_param_sorts,
                                &type_aliases_arc,
                            )
                            .is_ok()
                    })
                } else {
                    crate::smt::can_encode_pure_fn_with_aliases(
                        &f_inlined,
                        &known_float_fns,
                        &known_fn_param_sorts,
                        &type_aliases_arc,
                    )
                };
                if !ok_encode {
                    if let Some(pf) = prev_f {
                        known_float_fns.insert(smt_key.clone(), pf);
                    } else if cand_float.is_some() {
                        known_float_fns.remove(smt_key);
                    }
                    if let Some(pp) = prev_p {
                        known_fn_param_sorts.insert(smt_key.clone(), pp);
                    } else if cand_ps.is_some() {
                        known_fn_param_sorts.remove(smt_key);
                    }
                    continue;
                }
                smt_pure_fns.insert(smt_key.clone(), f_inlined);
                if smt_key != orig_name {
                    smt_pure_overloads
                        .entry(orig_name.clone())
                        .or_default()
                        .push(smt_key.clone());
                }
                added = true;
            }
            if !added {
                break;
            }
        }

        let smt_const_ints: BTreeMap<String, i64> = consts
            .iter()
            .filter_map(|(k, (_, iv, _))| iv.map(|v| (k.clone(), v)))
            .collect();
        let smt_bitfields: BTreeMap<String, taut_syntax::layout::BitfieldLayout> = bitfields
            .keys()
            .filter_map(|name| layout.bitfield_layout(name).map(|bfl| (name.clone(), bfl)))
            .collect();

        Self {
            type_aliases: type_aliases_arc,
            records: Arc::new(records),
            enums: Arc::new(enums),
            enum_variants: Arc::new(enum_variants),
            bitfields: Arc::new(bitfields),
            unions: Arc::new(unions),
            extern_fns: Arc::new(extern_fns),
            consts: Arc::new(consts),
            layout: Arc::new(layout),
            interfaces: Arc::new(interfaces),
            inherent_methods: Arc::new(inherent_methods),
            interface_impls: Arc::new(interface_impls),
            from_impls: Arc::new(from_impls),
            impl_methods: Arc::new(impl_methods),
            type_assoc_types: Arc::new(type_assoc_types),
            pure_fns: Arc::new(pure_fns),
            pure_fn_overloads: Arc::new(pure_fn_overloads),
            smt_pure_fns: Arc::new(smt_pure_fns),
            smt_pure_overloads: Arc::new(smt_pure_overloads),
            smt_float_fns: Arc::new(known_float_fns),
            smt_fn_param_sorts: Arc::new(known_fn_param_sorts),
            smt_const_ints: Arc::new(smt_const_ints),
            smt_bitfields: Arc::new(smt_bitfields),
            adt_registry,
            recursive_sccs,
            non_total_fns,
            cur_fn_name: None,
            cur_fn_span: None,
            cur_fn_decreases: Vec::new(),
            cur_adt_vars: BTreeMap::new(),
            cur_adt_subterms: BTreeMap::new(),
            no_heap_fns: Arc::new(no_heap_fns),
            fip_fns: Arc::new(fip_fns),
            fip_verified_fns: BTreeSet::new(),
            arena_verified_fns: BTreeSet::new(),
            no_cow_fns: BTreeSet::new(),
            checkfree_verified_fns: BTreeSet::new(),
            linear_records: Arc::new(linear_records),
            linear_enum_payloads: Arc::new(linear_enum_payloads),
            all_variants_linear_enums: Arc::new(all_variants_linear_enums),
            must_use_types: Arc::new(must_use_types),
            all_fns: Arc::new(all_fns),
            fn_overloads: Arc::new(fn_overloads),
            fn_lowered_syms: Arc::new(fn_lowered_syms),
            method_lowered_syms: Arc::new(method_lowered_syms),
            inferred_pure_fns: Arc::new(inferred_pure_fns),
            inferred_ghost_fns: Arc::new(inferred_ghost_fns),
            verified_layer3_proof_fns: Arc::new(BTreeSet::new()),
            cur_ghost_local_vars: BTreeSet::new(),
            cur_unsealed_records: BTreeMap::new(),
            cur_defer_field_inv_check: false,
            pending_inout_field_inv_checks: Vec::new(),
            fn_modifies: Arc::new(compute_program_fn_modifies(program)),
            async_fns: Arc::new(async_fns),
            cur_type_params: BTreeSet::new(),
            cur_type_param_bounds: BTreeMap::new(),
            in_unsafe: false,
            in_ghost: false,
            in_wrapping: false,
            strict_overflow: false,
            collect_semantic: true,
            retain_fn_mem_cache: true,
            cur_revealed_fns: BTreeSet::new(),
            cur_ghost_view_sorts: BTreeMap::new(),
            loop_stack: Vec::new(),
            in_critical_section: None,
            cur_io_caps: None,
            active_phases: Vec::new(),
            ssa_counter: 0,
            cur_float_sorts: BTreeMap::new(),
            cur_bool_vars: BTreeSet::new(),
            cur_uint64_vars: BTreeSet::new(),
            cur_shadowed_consts: BTreeSet::new(),
            cur_used_idents: BTreeSet::new(),
            cur_call_ret_syms: BTreeMap::new(),
            cur_resolved_calls: BTreeMap::new(),
            cur_outer_mutable_vars: BTreeSet::new(),
            cur_closure_mutated_vars: BTreeSet::new(),
            cur_file_id: 0,
            file_packages: Arc::new(program.file_packages.clone()),
            file_pkg_roots: Arc::new(program.file_pkg_roots.clone()),
            source_files: Arc::new(program.source_files.clone()),
            lean_bridge_program: if taut_prove::lean4::program_has_verify_lean(program) {
                Some(Arc::new(program.clone()))
            } else {
                None
            },
            test_file_ids: Arc::new(program.test_file_ids.iter().copied().collect()),
            file_visibility: Arc::new(program.file_visibility.clone()),
            proved_safe_indices: ProofSet::new(),
            proved_no_overflow: ProofSet::new(),
            proved_nonzero_divs: ProofSet::new(),
            farkas_kernel_audited: 0,
            record_kernel_witnesses: crate::smt::is_proof_recording(),
            kernel_witnesses: Vec::new(),
            infallible_casts: ProofSet::new(),
            refine_cast_types: BTreeMap::new(),
            hir: VerifiedHir::default(),
            cur_proof_inst: None,
            pending_generic_insts: BTreeMap::new(),
            semantic_local_types: BTreeMap::new(),
            semantic_scopes: Vec::new(),
            semantic_expr_end_types: BTreeMap::new(),
            semantic_binding_defs: Vec::new(),
            non_escaping_vars: BTreeMap::new(),
            stack_promotable_vars: BTreeMap::new(),
            gpu_graphs: Vec::new(),
            kernel_dispatch_contracts: BTreeMap::new(),
            bf16_shader_items: BTreeSet::new(),
            fn_summaries: BTreeMap::new(),
            proofs: Vec::new(),
            diagnostics: init_diagnostics,
            is_worker: false,
            cur_inferred_ensures: Vec::new(),
            collect_pkg_meta: false,
            skipped_pkg_ids: BTreeSet::new(),
            per_pkg_acc: BTreeMap::new(),
            meta_replayed_bounds_elided: 0,
            meta_replayed_overflow_free: 0,
            meta_replayed_nonzero_divs: 0,
            meta_replayed_infallible_casts: 0,
        }
    }

    /// O(1) worker fork sharing all read-only program tables via `Arc::clone` with fresh output accumulators.
    pub(super) fn fork_worker(&self) -> Self {
        Self {
            type_aliases: Arc::clone(&self.type_aliases),
            records: Arc::clone(&self.records),
            enums: Arc::clone(&self.enums),
            enum_variants: Arc::clone(&self.enum_variants),
            bitfields: Arc::clone(&self.bitfields),
            unions: Arc::clone(&self.unions),
            extern_fns: Arc::clone(&self.extern_fns),
            consts: Arc::clone(&self.consts),
            layout: Arc::clone(&self.layout),
            interfaces: Arc::clone(&self.interfaces),
            inherent_methods: Arc::clone(&self.inherent_methods),
            interface_impls: Arc::clone(&self.interface_impls),
            from_impls: Arc::clone(&self.from_impls),
            impl_methods: Arc::clone(&self.impl_methods),
            type_assoc_types: Arc::clone(&self.type_assoc_types),
            pure_fns: Arc::clone(&self.pure_fns),
            pure_fn_overloads: Arc::clone(&self.pure_fn_overloads),
            smt_pure_fns: Arc::clone(&self.smt_pure_fns),
            smt_pure_overloads: Arc::clone(&self.smt_pure_overloads),
            smt_float_fns: Arc::clone(&self.smt_float_fns),
            smt_fn_param_sorts: Arc::clone(&self.smt_fn_param_sorts),
            smt_const_ints: Arc::clone(&self.smt_const_ints),
            smt_bitfields: Arc::clone(&self.smt_bitfields),
            adt_registry: Arc::clone(&self.adt_registry),
            recursive_sccs: Arc::clone(&self.recursive_sccs),
            non_total_fns: Arc::clone(&self.non_total_fns),
            cur_fn_name: None,
            cur_fn_span: None,
            cur_fn_decreases: Vec::new(),
            cur_adt_vars: BTreeMap::new(),
            cur_adt_subterms: BTreeMap::new(),
            no_heap_fns: Arc::clone(&self.no_heap_fns),
            fip_fns: Arc::clone(&self.fip_fns),
            fip_verified_fns: BTreeSet::new(),
            arena_verified_fns: BTreeSet::new(),
            no_cow_fns: BTreeSet::new(),
            checkfree_verified_fns: BTreeSet::new(),
            linear_records: Arc::clone(&self.linear_records),
            linear_enum_payloads: Arc::clone(&self.linear_enum_payloads),
            all_variants_linear_enums: Arc::clone(&self.all_variants_linear_enums),
            must_use_types: Arc::clone(&self.must_use_types),
            all_fns: Arc::clone(&self.all_fns),
            fn_overloads: Arc::clone(&self.fn_overloads),
            fn_lowered_syms: Arc::clone(&self.fn_lowered_syms),
            method_lowered_syms: Arc::clone(&self.method_lowered_syms),
            inferred_pure_fns: Arc::clone(&self.inferred_pure_fns),
            inferred_ghost_fns: Arc::clone(&self.inferred_ghost_fns),
            verified_layer3_proof_fns: Arc::clone(&self.verified_layer3_proof_fns),
            cur_ghost_local_vars: BTreeSet::new(),
            cur_unsealed_records: BTreeMap::new(),
            cur_defer_field_inv_check: false,
            pending_inout_field_inv_checks: Vec::new(),
            fn_modifies: Arc::clone(&self.fn_modifies),
            async_fns: Arc::clone(&self.async_fns),
            cur_type_params: BTreeSet::new(),
            cur_type_param_bounds: BTreeMap::new(),
            in_unsafe: false,
            in_ghost: false,
            in_wrapping: false,
            strict_overflow: self.strict_overflow,
            collect_semantic: self.collect_semantic,
            retain_fn_mem_cache: self.retain_fn_mem_cache,
            cur_revealed_fns: BTreeSet::new(),
            cur_ghost_view_sorts: BTreeMap::new(),
            loop_stack: Vec::new(),
            in_critical_section: None,
            cur_io_caps: None,
            active_phases: Vec::new(),
            ssa_counter: 0,
            cur_float_sorts: BTreeMap::new(),
            cur_bool_vars: BTreeSet::new(),
            cur_uint64_vars: BTreeSet::new(),
            cur_shadowed_consts: BTreeSet::new(),
            cur_used_idents: BTreeSet::new(),
            cur_call_ret_syms: BTreeMap::new(),
            cur_resolved_calls: BTreeMap::new(),
            cur_outer_mutable_vars: BTreeSet::new(),
            cur_closure_mutated_vars: BTreeSet::new(),
            cur_file_id: 0,
            file_packages: Arc::clone(&self.file_packages),
            file_pkg_roots: Arc::clone(&self.file_pkg_roots),
            source_files: Arc::clone(&self.source_files),
            lean_bridge_program: self.lean_bridge_program.as_ref().map(Arc::clone),
            test_file_ids: Arc::clone(&self.test_file_ids),
            file_visibility: Arc::clone(&self.file_visibility),
            proved_safe_indices: ProofSet::new(),
            proved_no_overflow: ProofSet::new(),
            proved_nonzero_divs: ProofSet::new(),
            farkas_kernel_audited: 0,
            record_kernel_witnesses: self.record_kernel_witnesses,
            kernel_witnesses: Vec::new(),
            infallible_casts: ProofSet::new(),
            refine_cast_types: BTreeMap::new(),
            hir: VerifiedHir::default(),
            cur_proof_inst: None,
            pending_generic_insts: BTreeMap::new(),
            semantic_local_types: BTreeMap::new(),
            semantic_scopes: Vec::new(),
            semantic_expr_end_types: BTreeMap::new(),
            semantic_binding_defs: Vec::new(),
            non_escaping_vars: BTreeMap::new(),
            stack_promotable_vars: BTreeMap::new(),
            gpu_graphs: Vec::new(),
            kernel_dispatch_contracts: BTreeMap::new(),
            bf16_shader_items: BTreeSet::new(),
            fn_summaries: BTreeMap::new(),
            proofs: Vec::new(),
            diagnostics: Vec::new(),
            is_worker: true,
            cur_inferred_ensures: Vec::new(),
            collect_pkg_meta: false,
            skipped_pkg_ids: BTreeSet::new(),
            per_pkg_acc: BTreeMap::new(),
            meta_replayed_bounds_elided: 0,
            meta_replayed_overflow_free: 0,
            meta_replayed_nonzero_divs: 0,
            meta_replayed_infallible_casts: 0,
        }
    }

    pub(super) fn take_delta(&mut self) -> ItemCheckDelta {
        ItemCheckDelta {
            expected_node_count: 0,
            source_file_id: 0,
            file_id_paths: BTreeMap::new(),
            fip_verified_fns: std::mem::take(&mut self.fip_verified_fns),
            arena_verified_fns: std::mem::take(&mut self.arena_verified_fns),
            no_cow_fns: std::mem::take(&mut self.no_cow_fns),
            checkfree_verified_fns: std::mem::take(&mut self.checkfree_verified_fns),
            proved_safe_indices: std::mem::take(&mut self.proved_safe_indices),
            proved_no_overflow: std::mem::take(&mut self.proved_no_overflow),
            proved_nonzero_divs: std::mem::take(&mut self.proved_nonzero_divs),
            farkas_kernel_audited: std::mem::take(&mut self.farkas_kernel_audited),
            kernel_witnesses: std::mem::take(&mut self.kernel_witnesses),
            infallible_casts: std::mem::take(&mut self.infallible_casts),
            refine_cast_types: std::mem::take(&mut self.refine_cast_types),
            hir: std::mem::take(&mut self.hir),
            pending_generic_insts: std::mem::take(&mut self.pending_generic_insts),
            semantic_local_types: std::mem::take(&mut self.semantic_local_types),
            semantic_scopes: std::mem::take(&mut self.semantic_scopes),
            semantic_expr_end_types: std::mem::take(&mut self.semantic_expr_end_types),
            semantic_binding_defs: std::mem::take(&mut self.semantic_binding_defs),
            non_escaping_vars: std::mem::take(&mut self.non_escaping_vars),
            stack_promotable_vars: std::mem::take(&mut self.stack_promotable_vars),
            gpu_graphs: std::mem::take(&mut self.gpu_graphs),
            kernel_dispatch_contracts: std::mem::take(&mut self.kernel_dispatch_contracts),
            bf16_shader_items: std::mem::take(&mut self.bf16_shader_items),
            fn_summaries: std::mem::take(&mut self.fn_summaries),
            inferred_ensures: std::mem::take(&mut self.cur_inferred_ensures),
            proofs: std::mem::take(&mut self.proofs),
            diagnostics: std::mem::take(&mut self.diagnostics),
        }
    }

    pub(super) fn apply_delta(&mut self, d: ItemCheckDelta) {
        self.fip_verified_fns.extend(d.fip_verified_fns);
        self.arena_verified_fns.extend(d.arena_verified_fns);
        self.no_cow_fns.extend(d.no_cow_fns);
        self.checkfree_verified_fns.extend(d.checkfree_verified_fns);
        self.proved_safe_indices.extend_from(d.proved_safe_indices);
        self.proved_no_overflow.extend_from(d.proved_no_overflow);
        self.proved_nonzero_divs.extend_from(d.proved_nonzero_divs);
        self.farkas_kernel_audited += d.farkas_kernel_audited;
        self.kernel_witnesses.extend(d.kernel_witnesses);
        self.infallible_casts.extend_from(d.infallible_casts);
        self.refine_cast_types.extend(d.refine_cast_types);
        self.hir.extend_from(d.hir);
        self.pending_generic_insts.extend(d.pending_generic_insts);
        self.semantic_local_types.extend(d.semantic_local_types);
        self.semantic_scopes.extend(d.semantic_scopes);
        self.semantic_expr_end_types.extend(d.semantic_expr_end_types);
        self.semantic_binding_defs.extend(d.semantic_binding_defs);
        self.non_escaping_vars.extend(d.non_escaping_vars);
        self.stack_promotable_vars.extend(d.stack_promotable_vars);
        self.gpu_graphs.extend(d.gpu_graphs);
        self.kernel_dispatch_contracts.extend(d.kernel_dispatch_contracts);
        self.bf16_shader_items.extend(d.bf16_shader_items);
        self.fn_summaries.extend(d.fn_summaries);
        self.proofs.extend(d.proofs);
        self.diagnostics.extend(d.diagnostics);
    }

    /// Reclaims transient per-function scratch maps/sets inside a worker immediately after
    /// verifying a single function/method so capacities never accumulate across large workspaces.
    pub(super) fn reset_per_fn_scratch(&mut self) {
        self.cur_fn_name = None;
        self.cur_fn_span = None;
        self.cur_fn_decreases = Vec::new();
        self.cur_adt_vars = BTreeMap::new();
        self.cur_adt_subterms = BTreeMap::new();
        self.cur_ghost_local_vars = BTreeSet::new();
        self.cur_unsealed_records.clear();
        self.cur_defer_field_inv_check = false;
        self.pending_inout_field_inv_checks.clear();
        self.cur_type_params = BTreeSet::new();
        self.cur_type_param_bounds = BTreeMap::new();
        self.cur_revealed_fns = BTreeSet::new();
        self.cur_ghost_view_sorts = BTreeMap::new();
        self.loop_stack = Vec::new();
        self.cur_io_caps = None;
        self.active_phases = Vec::new();
        self.cur_float_sorts = BTreeMap::new();
        self.cur_bool_vars = BTreeSet::new();
        self.cur_uint64_vars = BTreeSet::new();
        self.in_wrapping = false;
        self.cur_shadowed_consts = BTreeSet::new();
        self.cur_used_idents = BTreeSet::new();
        self.cur_call_ret_syms = BTreeMap::new();
        self.cur_resolved_calls = BTreeMap::new();
        self.cur_outer_mutable_vars = BTreeSet::new();
        self.cur_closure_mutated_vars = BTreeSet::new();
        self.cur_inferred_ensures = Vec::new();
    }

    /// Drops all read-only AST/symbol/SMT lookup tables once item verification & generic
    /// instantiation passes finish, freeing tens of MB BEFORE ghost/modelcheck/report assembly.
    pub(super) fn release_readonly_tables(&mut self) {
        self.type_aliases = Arc::new(BTreeMap::new());
        self.records = Arc::new(BTreeMap::new());
        self.enums = Arc::new(BTreeMap::new());
        self.enum_variants = Arc::new(BTreeMap::new());
        self.bitfields = Arc::new(BTreeMap::new());
        self.unions = Arc::new(BTreeMap::new());
        self.extern_fns = Arc::new(BTreeMap::new());
        self.consts = Arc::new(BTreeMap::new());
        self.layout = Arc::new(LayoutEngine::default());
        self.interfaces = Arc::new(BTreeMap::new());
        self.inherent_methods = Arc::new(BTreeMap::new());
        self.interface_impls = Arc::new(BTreeSet::new());
        self.from_impls = Arc::new(BTreeSet::new());
        self.impl_methods = Arc::new(BTreeMap::new());
        self.type_assoc_types = Arc::new(BTreeMap::new());
        self.pure_fns = Arc::new(BTreeMap::new());
        self.pure_fn_overloads = Arc::new(BTreeMap::new());
        self.smt_pure_fns = Arc::new(BTreeMap::new());
        self.smt_pure_overloads = Arc::new(BTreeMap::new());
        self.smt_float_fns = Arc::new(BTreeMap::new());
        self.smt_fn_param_sorts = Arc::new(BTreeMap::new());
        self.smt_const_ints = Arc::new(BTreeMap::new());
        self.smt_bitfields = Arc::new(BTreeMap::new());
        self.adt_registry = Arc::new(crate::smt::SmtAdtRegistry::default());
        self.recursive_sccs = Arc::new(BTreeMap::new());
        self.non_total_fns = Arc::new(BTreeSet::new());
        self.no_heap_fns = Arc::new(BTreeSet::new());
        self.fip_fns = Arc::new(BTreeSet::new());
        self.linear_records = Arc::new(BTreeSet::new());
        self.linear_enum_payloads = Arc::new(BTreeMap::new());
        self.all_variants_linear_enums = Arc::new(BTreeSet::new());
        self.must_use_types = Arc::new(BTreeMap::new());
        self.all_fns = Arc::new(BTreeMap::new());
        self.fn_overloads = Arc::new(BTreeMap::new());
        self.fn_lowered_syms = Arc::new(BTreeMap::new());
        self.method_lowered_syms = Arc::new(BTreeMap::new());
        self.inferred_pure_fns = Arc::new(BTreeSet::new());
        self.inferred_ghost_fns = Arc::new(BTreeSet::new());
        self.verified_layer3_proof_fns = Arc::new(BTreeSet::new());
        self.fn_modifies = Arc::new(BTreeMap::new());
        self.async_fns = Arc::new(BTreeSet::new());
        self.lean_bridge_program = None;
        self.reset_per_fn_scratch();
    }
}
