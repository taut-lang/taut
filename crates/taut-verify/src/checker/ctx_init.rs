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
    pub(crate) fn new(program: &Program) -> Self {
        let ptr_width_bits: u8 = if program.target_cfg.pointer_width == 32 {
            32
        } else {
            64
        };
        let mut type_aliases = BTreeMap::new();
        let mut records = BTreeMap::new();
        let mut enums = BTreeMap::new();
        let mut enum_variants = BTreeMap::new();
        let mut enum_variants_by_name: BTreeMap<String, Vec<VariantInfo>> = BTreeMap::new();
        let mut bitfields = BTreeMap::new();
        let mut unions = BTreeMap::new();
        let mut extern_fns = BTreeMap::new();
        let mut raw_consts = Vec::new();
        let layout = LayoutEngine::from_program(program);
        let mut interfaces = BTreeMap::new();
        let mut inherent_methods: BTreeMap<(String, String), Vec<FnDecl>> = BTreeMap::new();
        let mut interface_impls: BTreeSet<(String, String)> = BTreeSet::new();
        let mut from_impls: BTreeSet<(String, String)> = BTreeSet::new();
        let mut from_impl_decls: BTreeMap<(String, String), (FnDecl, String)> = BTreeMap::new();
        let mut try_from_impls: BTreeSet<(String, String)> = BTreeSet::new();
        let mut try_from_impl_decls: BTreeMap<(String, String), (FnDecl, String)> = BTreeMap::new();
        let mut single_shot_hof_params: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
        for item in &program.items {
            if let Item::Fn(f) = item {
                let mut slots = BTreeSet::new();
                for (i, p) in f.params.iter().enumerate() {
                    if matches!(p.ty, TypeExpr::Fn { .. })
                        && taut_syntax::closure_mono::is_fn_param_single_shot(f, &p.name)
                    {
                        slots.insert(i);
                    }
                }
                if !slots.is_empty() {
                    single_shot_hof_params.insert(f.name.clone(), slots);
                }
            }
        }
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
        let mut erased_layer3_proof_spans: BTreeSet<(u32, usize, usize)> = BTreeSet::new();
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
                            file_id: e.span.file_id,
                        };
                        if !matches!(v.name.as_str(), "None" | "Some" | "Ok" | "Err") {
                            enum_variants.entry(v.name.clone()).or_insert_with(|| info.clone());
                            let list = enum_variants_by_name.entry(v.name.clone()).or_default();
                            if !list.iter().any(|existing| {
                                existing.enum_name == info.enum_name
                                    && existing.file_id == info.file_id
                            }) {
                                list.push(info.clone());
                            }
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
                Item::Impl(imp) => {
                    for m in &imp.methods {
                        if purity_ghost::is_erased_layer3_proof_fn(m) {
                            erased_layer3_proof_spans.insert((
                                m.span.file_id,
                                m.span.start,
                                m.span.end,
                            ));
                        }
                    }
                }
                Item::Fn(f) => {
                    if purity_ghost::is_erased_layer3_proof_fn(f) {
                        erased_layer3_proof_spans.insert((
                            f.span.file_id,
                            f.span.start,
                            f.span.end,
                        ));
                    }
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

        let no_prelude = taut_syntax::prelude::program_has_no_prelude(program);
        let prelude_file_ids: BTreeSet<u32> = program
            .source_files
            .iter()
            .enumerate()
            .filter_map(|(fid, p)| {
                taut_syntax::prelude::is_prelude_source_path(p).then_some(fid as u32)
            })
            .collect();

        // Seed canonical `std/prelude/prelude.taut` declarations (`NonNegative`, core traits,
        // `Span[T]`) from the process-cached single source of truth unless opted out via `@no_prelude`.
        // User-defined local declarations always take precedence (`entry().or_insert()`).
        if !no_prelude {
            for item in taut_syntax::prelude::prelude_items() {
                match item {
                    Item::Interface(iface) if iface.is_pub => {
                        interfaces
                            .entry(iface.name.clone())
                            .or_insert_with(|| iface.clone());
                    }
                    Item::Record(rec) if rec.is_pub => {
                        records
                            .entry(rec.name.clone())
                            .or_insert_with(|| rec.clone());
                    }
                    Item::TypeAlias(ta) if ta.is_pub => {
                        type_aliases
                            .entry(ta.name.clone())
                            .or_insert_with(|| ta.clone());
                    }
                    _ => {}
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
                        counterexample: BTreeMap::new(), counterexample_kind: None,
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
                            counterexample: BTreeMap::new(), counterexample_kind: None,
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
                            counterexample: BTreeMap::new(), counterexample_kind: None,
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
        // Pre-scan trait impls for methods not explicitly provided, so Pass 1 retains full inherent
        // bodies ONLY for `(TargetType, method_name)` pairs aggregated by `impl Trait for Type {}`.
        let mut needed_inherent_keys: BTreeSet<(String, String)> = BTreeSet::new();
        for item in &program.items {
            if let Item::Impl(imp) = item
                && let Some(iface_ty) = &imp.interface
            {
                let iname = type_head_name(iface_ty);
                let tname = type_head_name(&imp.target_ty);
                if let Some(idecl) = interfaces.get(&iname) {
                    let provided: BTreeSet<&str> =
                        imp.methods.iter().map(|m| m.name.as_str()).collect();
                    for im in &idecl.methods {
                        if !provided.contains(im.name.as_str()) {
                            needed_inherent_keys.insert((tname.clone(), im.name.clone()));
                        }
                    }
                }
            }
        }
        let mut aggregated_inherent_bodies: BTreeMap<(String, String), Vec<FnDecl>> =
            BTreeMap::new();

        // Pass 1: Collect all inherent `impl Type` blocks (declaration-order independent).
        for item in &program.items {
            if let Item::Impl(imp) = item
                && imp.interface.is_none()
            {
                let tname = type_head_name(&imp.target_ty);
                for m in &imp.methods {
                    if imp.type_params.is_empty()
                        && m.is_pure
                        && m.type_params.is_empty()
                        && m.params.first().is_none_or(|p| p.name != "self")
                    {
                        let assoc_key = format!("{}::{}", tname, m.name);
                        if !pure_fns.contains_key(&assoc_key) {
                            let mut full_m = subst_fn_self(m, &imp.target_ty);
                            full_m.name = assoc_key.clone();
                            pure_fns.insert(assoc_key, full_m);
                        }
                    }
                    let mut combined_tps = Vec::new();
                    for tp in &imp.type_params {
                        if !combined_tps.contains(tp) {
                            combined_tps.push(tp.clone());
                        }
                    }
                    for tp in &m.type_params {
                        if !combined_tps.contains(tp) {
                            combined_tps.push(tp.clone());
                        }
                    }
                    if needed_inherent_keys.contains(&(tname.clone(), m.name.clone())) {
                        let mut full_sub = subst_fn_self(m, &imp.target_ty);
                        full_sub.type_params = combined_tps.clone();
                        for (tp, bs) in &imp.type_param_bounds {
                            full_sub
                                .type_param_bounds
                                .entry(tp.clone())
                                .or_default()
                                .extend(bs.iter().cloned());
                        }
                        aggregated_inherent_bodies
                            .entry((tname.clone(), m.name.clone()))
                            .or_default()
                            .push(full_sub);
                    }
                    let m_sig = strip_fn_body(m);
                    let mut sub = subst_fn_self(&m_sig, &imp.target_ty);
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
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    } else {
                        seen.insert(sig, m.span);
                    }
                }
            }
        }

        // Pass 2: Collect all `impl Trait for Type` blocks, aggregating same-package inherent methods
        // for any required trait method omitted from `imp.methods` (`D-76`).
        let pkg_of = |fid: u32| -> u32 {
            program.file_packages.get(fid as usize).copied().unwrap_or(0)
        };
        let type_def_pkg = |tname: &str| -> Option<u32> {
            records
                .get(tname)
                .map(|r| pkg_of(r.span.file_id))
                .or_else(|| enums.get(tname).map(|e| pkg_of(e.span.file_id)))
                .or_else(|| bitfields.get(tname).map(|b| pkg_of(b.span.file_id)))
                .or_else(|| unions.get(tname).map(|u| pkg_of(u.span.file_id)))
                .or_else(|| type_aliases.get(tname).map(|a| pkg_of(a.span.file_id)))
        };
        for item in &program.items {
            if let Item::Impl(imp) = item
                && let Some(iface_ty) = &imp.interface
            {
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
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                } else {
                    seen_interface_impls.insert(dup_key, imp.span);
                }
                interface_impls.insert((iname.clone(), tname.clone()));
                let is_from_trait = iname == "From" || iname.ends_with(".From");
                let is_try_from_trait = iname == "TryFrom" || iname.ends_with(".TryFrom");
                if is_from_trait {
                    if let TypeExpr::Named { args: iargs, .. } = iface_ty {
                        if let Some(src_ty) = iargs.first() {
                            from_impls.insert((imp.target_ty.display_name(), src_ty.display_name()));
                            from_impls.insert((tname.clone(), type_head_name(src_ty)));
                        }
                    }
                }
                if is_try_from_trait {
                    if let TypeExpr::Named { args: iargs, .. } = iface_ty {
                        if let Some(src_ty) = iargs.first() {
                            try_from_impls.insert((imp.target_ty.display_name(), src_ty.display_name()));
                            try_from_impls.insert((tname.clone(), type_head_name(src_ty)));
                        }
                    }
                }
                let (trait_pub, trait_pub_pkg) = match interfaces.get(&iname) {
                    Some(idecl) => (idecl.is_pub, idecl.is_pub_pkg),
                    None => (true, false),
                };
                let mut provided = BTreeSet::new();
                for m in &imp.methods {
                    provided.insert(m.name.clone());
                    // Sealed `@verify.law` methods on the trait cannot be overridden by concrete impls.
                    if interfaces.get(&iname).is_some_and(|idecl| {
                        idecl.methods.iter().any(|im| im.is_verify_law() && im.name == m.name)
                    }) {
                        continue;
                    }
                    let m_sig = strip_fn_body(m);
                    let mut sub = subst_fn_with_assoc(&m_sig, &imp.target_ty, &eff_assoc_vec);
                    // Trait impl methods inherit visibility from the implemented trait (DEF-203).
                    sub.is_pub = sub.is_pub || trait_pub;
                    sub.is_pub_pkg = sub.is_pub_pkg || trait_pub_pkg;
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
                    if is_from_trait && m.name == "from" {
                        if let TypeExpr::Named { args: iargs, .. } = iface_ty {
                            if let Some(src_ty) = iargs.first() {
                                from_impl_decls.insert(
                                    (imp.target_ty.display_name(), src_ty.display_name()),
                                    (sub.clone(), sym.clone()),
                                );
                                from_impl_decls
                                    .entry((tname.clone(), type_head_name(src_ty)))
                                    .or_insert_with(|| (sub.clone(), sym.clone()));
                            }
                        }
                    }
                    if is_try_from_trait && m.name == "try_from" {
                        if let TypeExpr::Named { args: iargs, .. } = iface_ty {
                            if let Some(src_ty) = iargs.first() {
                                try_from_impl_decls.insert(
                                    (imp.target_ty.display_name(), src_ty.display_name()),
                                    (sub.clone(), sym.clone()),
                                );
                                try_from_impl_decls
                                    .entry((tname.clone(), type_head_name(src_ty)))
                                    .or_insert_with(|| (sub.clone(), sym.clone()));
                            }
                        }
                    }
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
                // For omitted methods: aggregate same-package inherent `impl Type` method first,
                // else fall back to trait default method (`D-76`).
                if let Some(idecl) = interfaces.get(&iname) {
                    let imp_pkg = pkg_of(imp.span.file_id);
                    let same_defining_pkg = type_def_pkg(&tname).is_none_or(|dp| dp == imp_pkg);
                    let mut iface_tp_subst: BTreeMap<String, TypeExpr> = BTreeMap::new();
                    if let TypeExpr::Named { args: iface_args, .. } = iface_ty {
                        for (tp, ta) in idecl.type_params.iter().zip(iface_args.iter()) {
                            iface_tp_subst.insert(tp.clone(), ta.clone());
                        }
                    }
                    for im in &idecl.methods {
                        if im.is_verify_law() || provided.contains(&im.name) {
                            continue;
                        }
                        let mut agg_cand: Option<FnDecl> = None;
                        if same_defining_pkg
                            && let Some(cands) = inherent_methods.get(&(tname.clone(), im.name.clone()))
                        {
                            let pkg_cands: Vec<&FnDecl> = cands
                                .iter()
                                .filter(|c| pkg_of(c.span.file_id) == imp_pkg)
                                .collect();
                            if !pkg_cands.is_empty() {
                                let mut expected = iface_method_to_fn_decl_with_assoc(
                                    im,
                                    &imp.target_ty,
                                    &eff_assoc_vec,
                                );
                                if !iface_tp_subst.is_empty() {
                                    for p in &mut expected.params {
                                        p.ty = subst_type_expr(&p.ty, &iface_tp_subst);
                                    }
                                    if let Some(rt) = &mut expected.ret_ty {
                                        *rt = subst_type_expr(rt, &iface_tp_subst);
                                    }
                                }
                                let exp_sig = overload_sig_key(
                                    &expected.params,
                                    &expected.type_params,
                                    &type_aliases,
                                );
                                let picked = pkg_cands
                                    .iter()
                                    .copied()
                                    .find(|c| {
                                        overload_sig_key(&c.params, &c.type_params, &type_aliases)
                                            == exp_sig
                                    })
                                    .or_else(|| {
                                        pkg_cands
                                            .iter()
                                            .copied()
                                            .find(|c| c.params.len() == expected.params.len())
                                    })
                                    .unwrap_or(pkg_cands[0]);
                                let mut sub = picked.clone();
                                sub.is_pub = sub.is_pub || trait_pub;
                                sub.is_pub_pkg = sub.is_pub_pkg || trait_pub_pkg;
                                if !sub.attrs.iter().any(|a| a.name == "must_use")
                                    && let Some(mu_attr) =
                                        im.attrs.iter().find(|a| a.name == "must_use")
                                {
                                    sub.attrs.push(mu_attr.clone());
                                }
                                agg_cand = Some(sub);
                            }
                        }
                        if let Some(sub) = agg_cand {
                            if (trait_pub || trait_pub_pkg)
                                && let Some(cands) =
                                    inherent_methods.get_mut(&(tname.clone(), im.name.clone()))
                            {
                                for c in cands {
                                    if c.span == sub.span {
                                        c.is_pub = c.is_pub || trait_pub;
                                        c.is_pub_pkg = c.is_pub_pkg || trait_pub_pkg;
                                    }
                                }
                            }
                            // NOTE: Do NOT overwrite `method_lowered_syms` — Pass 1 already mapped
                            // `(tname, im.name, sub.span)` to its inherent symbol `__m__Type__m`!
                            let agg_sym = method_lowered_syms
                                .get(&(
                                    tname.clone(),
                                    im.name.clone(),
                                    (sub.span.file_id, sub.span.start, sub.span.end),
                                ))
                                .cloned()
                                .unwrap_or_else(|| format!("__m__{}__{}", tname, im.name));
                            if is_from_trait && im.name == "from" {
                                if let TypeExpr::Named { args: iargs, .. } = iface_ty {
                                    if let Some(src_ty) = iargs.first() {
                                        from_impl_decls.insert(
                                            (imp.target_ty.display_name(), src_ty.display_name()),
                                            (sub.clone(), agg_sym.clone()),
                                        );
                                        from_impl_decls
                                            .entry((tname.clone(), type_head_name(src_ty)))
                                            .or_insert_with(|| (sub.clone(), agg_sym.clone()));
                                    }
                                }
                            }
                            if is_try_from_trait && im.name == "try_from" {
                                if let TypeExpr::Named { args: iargs, .. } = iface_ty {
                                    if let Some(src_ty) = iargs.first() {
                                        try_from_impl_decls.insert(
                                            (imp.target_ty.display_name(), src_ty.display_name()),
                                            (sub.clone(), agg_sym.clone()),
                                        );
                                        try_from_impl_decls
                                            .entry((tname.clone(), type_head_name(src_ty)))
                                            .or_insert_with(|| (sub.clone(), agg_sym.clone()));
                                    }
                                }
                            }
                            impl_methods
                                .entry((tname.clone(), im.name.clone()))
                                .or_default()
                                .push((iname.clone(), sub));
                        } else if im.default_body.is_some() {
                            let mut sub = strip_fn_body(&iface_method_to_fn_decl_with_assoc(
                                im,
                                &imp.target_ty,
                                &imp.assoc_bindings,
                            ));
                            sub.is_pub = trait_pub;
                            sub.is_pub_pkg = trait_pub_pkg;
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
                            let sym = taut_syntax::mangle_interface_method_sym(
                                &tname,
                                iface_ty,
                                &im.name,
                            );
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
            }
        }

        // Seed canonical primitive trait `impl`s directly from `std/core/ops.taut` when `!no_prelude`
        // (zero hardcoded primitive trait whitelists in Rust; zero cold-verify body overhead).
        if !no_prelude {
            for imp in taut_syntax::prelude::prelude_primitive_impl_decls_for_ptr_width(ptr_width_bits) {
                let Some(iface_ty) = &imp.interface else {
                    continue;
                };
                let tname = type_head_name(&imp.target_ty);
                let iname = type_head_name(iface_ty);
                if interface_impls.contains(&(iname.clone(), tname.clone())) {
                    continue;
                }
                interface_impls.insert((iname.clone(), tname.clone()));
                for m in &imp.methods {
                    let sub = strip_fn_body(m);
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
                if let Some(idecl) = interfaces.get(&iname).cloned() {
                    let provided: BTreeSet<&str> =
                        imp.methods.iter().map(|m| m.name.as_str()).collect();
                    for im in &idecl.methods {
                        if !im.is_verify_law() && !provided.contains(im.name.as_str()) && im.default_body.is_some() {
                            let mut sub = strip_fn_body(&iface_method_to_fn_decl_with_assoc(
                                im,
                                &imp.target_ty,
                                &imp.assoc_bindings,
                            ));
                            sub.is_pub = true;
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
            }
        }

        let mut trait_law_method_bodies: BTreeMap<(String, String), Vec<(String, FnDecl)>> =
            BTreeMap::new();
        {
            // Collect target types that implement any trait carrying `@verify.law` methods,
            // so we retain full unstripped pure bodies ONLY for law-checked types.
            let law_traits: BTreeSet<String> = interfaces
                .iter()
                .filter(|(_, idecl)| idecl.methods.iter().any(|m| m.is_verify_law()))
                .map(|(k, _)| k.clone())
                .collect();
            let mut law_targets: BTreeSet<String> = BTreeSet::new();
            for item in &program.items {
                if let Item::Impl(imp) = item
                    && let Some(iface_ty) = &imp.interface
                    && law_traits.contains(&type_head_name(iface_ty))
                {
                    law_targets.insert(type_head_name(&imp.target_ty));
                }
            }
            if !law_targets.is_empty() {
                law_targets.insert("Float".to_string());
                law_targets.insert("Float32".to_string());
                law_targets.insert("Float64".to_string());
                for item in &program.items {
                    if let Item::Impl(imp) = item {
                        let tname = type_head_name(&imp.target_ty);
                        if !law_targets.contains(&tname) {
                            continue;
                        }
                        let tr_name = imp
                            .interface
                            .as_ref()
                            .map(type_head_name)
                            .unwrap_or_default();
                        for m in &imp.methods {
                            let is_trait_law = !tr_name.is_empty()
                                && interfaces.get(&tr_name).is_some_and(|idecl| {
                                    idecl
                                        .methods
                                        .iter()
                                        .any(|im| im.is_verify_law() && im.name == m.name)
                                });
                            if m.is_pure && !m.is_verify_law() && !is_trait_law && !m.params.iter().any(|p| p.is_inout) {
                                let full = subst_fn_self(m, &imp.target_ty);
                                trait_law_method_bodies
                                    .entry((tname.clone(), m.name.clone()))
                                    .or_default()
                                    .push((tr_name.clone(), full));
                            }
                        }
                    }
                }
                if !no_prelude {
                    for pimp in
                        taut_syntax::prelude::prelude_primitive_impl_decls_for_ptr_width(ptr_width_bits)
                    {
                        let tname = type_head_name(&pimp.target_ty);
                        if !law_targets.contains(&tname) {
                            continue;
                        }
                        let tr_name = pimp
                            .interface
                            .as_ref()
                            .map(type_head_name)
                            .unwrap_or_default();
                        for m in &pimp.methods {
                            if m.is_pure && !m.is_verify_law() && !m.params.iter().any(|p| p.is_inout) {
                                let full = subst_fn_self(m, &pimp.target_ty);
                                trait_law_method_bodies
                                    .entry((tname.clone(), m.name.clone()))
                                    .or_default()
                                    .push((tr_name.clone(), full));
                            }
                        }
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
        let inferred_pure_methods = purity_ghost::infer_private_pure_methods(
            program,
            &all_fns,
            &fn_overloads,
            &extern_fns,
            &records,
            &enum_variants,
            &inherent_methods,
            &impl_methods,
            &inferred_pure_fns,
        );
        for (tname, mname) in &inferred_pure_methods {
            if let Some(cands) = inherent_methods.get_mut(&(tname.clone(), mname.clone())) {
                for m in cands.iter_mut() {
                    m.is_pure = true;
                }
            }
        }
        let inferred_ghost_fns = purity_ghost::infer_ghost_only_fns(program, &records, &type_aliases);

        // Compute fixpoint subset of `pure_fn_overloads` that are strictly scalar (Int/Float/Bool) and SMT-encodable.
        // Single-definition pure functions keep their raw name; overloaded pure functions are registered under
        // their deterministic mangled overload name (`abs__ov__Int`, `abs__ov__Float`) in `smt_pure_fns` and
        // indexed via `smt_pure_overloads` so Z3 gets distinct `define-fun` symbols with zero sort collisions!
        let type_aliases_arc = Arc::new(type_aliases);
        let mut overridden_distinct_ctors: BTreeSet<(String, String)> = BTreeSet::new();
        for (tname, mname) in inherent_methods.keys().chain(impl_methods.keys()) {
            if (mname == "from" || mname == "new")
                && type_aliases_arc.get(tname).is_some_and(|ta| ta.is_distinct)
            {
                overridden_distinct_ctors.insert((tname.clone(), mname.clone()));
            }
        }
        let adt_registry = crate::smt::SmtAdtRegistry::from_enums(&enums, &type_aliases_arc)
            .with_overridden_distinct_ctors(overridden_distinct_ctors.clone());
        let all_fn_names: BTreeSet<String> = all_fns.keys().cloned().collect();
        let recursive_sccs = Arc::new(compute_recursive_fn_sccs(program, &all_fn_names));
        let non_total_fns = Arc::new(compute_non_total_fns(program, &all_fn_names, &recursive_sccs));
        let resolve_scalar_smt_ty = |ty: &TypeExpr| -> Option<TypeExpr> {
            let mut cur = ty.clone();
            for _ in 0..8 {
                if let TypeExpr::Named { ref name, ref args, .. } = cur {
                    if let Some(alias) = type_aliases_arc.get(name) {
                        cur = instantiate_alias_base(alias, args);
                        continue;
                    }
                    if !args.is_empty() {
                        return None;
                    }
                    if ScalarKind::from_name(name).is_some_and(|k| k.is_int() || k.is_float())
                        || name == "Bool"
                        || adt_registry.enums.contains_key(name)
                    {
                        return Some(cur);
                    }
                    return None;
                }
                return None;
            }
            None
        };
        let mut consts: BTreeMap<String, (ConstDecl, Option<i64>, Option<f64>)> = BTreeMap::new();
        let mut duplicate_const_names: BTreeSet<String> = BTreeSet::new();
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
            let cname = c.name.clone();
            if consts.insert(cname.clone(), (c, iv, fv)).is_some() {
                duplicate_const_names.insert(cname);
            }
        }

        // Flatten all pure function & inherent pure method candidates `(smt_key, orig_name, method_key, FnDecl)`.
        // Inherent pure methods (`impl Type { pure fn m(self, ...) }`, `DEF-191`) register under canonical
        // mangled key `Type__m` (preserving refined parameter aliases per `DEF-185`).
        let mut pure_smt_candidates: Vec<(String, String, Option<(String, String)>, FnDecl)> =
            Vec::new();
        for (orig_name, f) in &pure_fns {
            if orig_name.contains("::") || pure_fn_overloads.contains_key(orig_name) {
                continue;
            }
            let is_overloaded = fn_overloads.get(orig_name).is_some_and(|v| v.len() > 1);
            let smt_key = if is_overloaded {
                let sig = overload_sig_key(&f.params, &f.type_params, &type_aliases_arc);
                mangled_overload_name(orig_name, &sig)
            } else {
                orig_name.clone()
            };
            pure_smt_candidates.push((smt_key, orig_name.clone(), None, f.clone()));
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
                pure_smt_candidates.push((smt_key, orig_name.clone(), None, f.clone()));
            }
        }
        for item in &program.items {
            if let Item::Impl(imp) = item
                && imp.interface.is_none()
                && imp.type_params.is_empty()
            {
                let tname = type_head_name(&imp.target_ty);
                for m in &imp.methods {
                    let eff_pure = m.is_pure
                        || inferred_pure_methods.contains(&(tname.clone(), m.name.clone()));
                    if !eff_pure
                        || !m.type_params.is_empty()
                        || m.params.iter().any(|p| p.is_inout)
                    {
                        continue;
                    }
                    let mut full_m = subst_fn_self(m, &imp.target_ty);
                    full_m.is_pure = true;
                    let base_key = format!("{}__{}", tname, m.name);
                    let is_overloaded = inherent_methods
                        .get(&(tname.clone(), m.name.clone()))
                        .is_some_and(|v| v.len() > 1);
                    let smt_key = if is_overloaded {
                        let sig =
                            overload_sig_key(&full_m.params, &full_m.type_params, &type_aliases_arc);
                        mangled_overload_name(&base_key, &sig)
                    } else {
                        base_key
                    };
                    if pure_fns.contains_key(&smt_key) {
                        continue;
                    }
                    pure_smt_candidates.push((
                        smt_key,
                        m.name.clone(),
                        Some((tname.clone(), m.name.clone())),
                        full_m,
                    ));
                }
            }
        }

        let mut smt_pure_fns: BTreeMap<String, FnDecl> = BTreeMap::new();
        let mut smt_pure_overloads: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut smt_pure_methods: BTreeMap<(String, String), Vec<String>> = BTreeMap::new();
        let mut smt_pure_method_names: BTreeSet<String> = BTreeSet::new();
        let mut smt_pure_span_to_key: HashMap<Span, String> = HashMap::new();
        let mut known_float_fns: BTreeMap<String, crate::smt::SmtSort> = BTreeMap::new();
        let mut known_fn_param_sorts: BTreeMap<String, Vec<crate::smt::SmtSort>> = BTreeMap::new();
        fn expr_has_field_call(e: &Expr) -> bool {
            match &e.kind {
                ExprKind::Call { callee, args } => {
                    matches!(&callee.kind, ExprKind::Field { .. })
                        || expr_has_field_call(callee)
                        || args.iter().any(|a| expr_has_field_call(&a.value))
                }
                ExprKind::Binary { left, right, .. } | ExprKind::Index { target: left, index: right } => {
                    expr_has_field_call(left) || expr_has_field_call(right)
                }
                ExprKind::Unary { expr: i, .. }
                | ExprKind::Cast { expr: i, .. }
                | ExprKind::Field { target: i, .. }
                | ExprKind::Old(i)
                | ExprKind::MatchPred { scrutinee: i, .. } => expr_has_field_call(i),
                ExprKind::If { cond, then_block, else_branch } => {
                    expr_has_field_call(cond)
                        || block_has_field_call(then_block)
                        || else_branch.as_deref().is_some_and(expr_has_field_call)
                }
                ExprKind::Match { scrutinee, arms } => {
                    expr_has_field_call(scrutinee)
                        || arms.iter().any(|a| {
                            a.guard.as_ref().is_some_and(expr_has_field_call)
                                || expr_has_field_call(&a.body)
                        })
                }
                ExprKind::Block(b) | ExprKind::Wrapping(b) => block_has_field_call(b),
                ExprKind::Quantifier { lo, hi, body, triggers, .. } => {
                    expr_has_field_call(lo)
                        || expr_has_field_call(hi)
                        || expr_has_field_call(body)
                        || triggers.iter().any(expr_has_field_call)
                }
                _ => false,
            }
        }
        fn block_has_field_call(b: &Block) -> bool {
            b.stmts.iter().any(|s| match s {
                Stmt::Let { value, .. } | Stmt::LetRecord { value, .. } => expr_has_field_call(value),
                Stmt::Return { value: Some(e), .. } | Stmt::Expr { expr: e, .. } => {
                    expr_has_field_call(e)
                }
                Stmt::Assert { cond, proof, .. } => {
                    expr_has_field_call(cond) || proof.as_ref().is_some_and(block_has_field_call)
                }
                _ => false,
            }) || b.tail.as_deref().is_some_and(expr_has_field_call)
        }
        loop {
            let mut added = false;
            for (smt_key, orig_name, method_key, f) in &pure_smt_candidates {
                if smt_pure_fns.contains_key(smt_key) {
                    continue;
                }
                // Preserve original parameter/return types (including refined type aliases such as
                // `Reg`, `Shift2`, `Positive`) so `auto_opaque::collect_param_domain_constraints`
                // emits the complete refinement guard inside universally quantified contract axioms
                // (`DEF-185`: erasing alias types to bare `Int` makes contract axioms vacuously UNSAT).
                if f.ret_ty.as_ref().and_then(&resolve_scalar_smt_ty).is_none()
                    || !f.params.iter().all(|p| resolve_scalar_smt_ty(&p.ty).is_some())
                {
                    continue;
                }
                let mut f_inlined = f.clone();
                f_inlined.name = smt_key.clone();
                let param_bound: BTreeSet<String> =
                    f_inlined.params.iter().map(|p| p.name.clone()).collect();
                inline_int_consts_in_block(&mut f_inlined.body, &consts, &param_bound);
                let mut callees = crate::smt::pure_fn_callees(&f_inlined);
                let needs_overload_canon = !smt_pure_overloads.is_empty()
                    && callees.iter().any(|c| smt_pure_overloads.contains_key(c));
                let has_method_call = (!smt_pure_methods.is_empty() || method_key.is_some())
                    && (block_has_field_call(&f_inlined.body)
                        || f_inlined.requires.iter().any(expr_has_field_call)
                        || f_inlined.ensures.iter().any(expr_has_field_call));
                // Rewrite calls ONLY if this function actually calls an overloaded SMT pure fn or inherent pure method!
                if needs_overload_canon || has_method_call {
                    let mut tmp_fns = smt_pure_fns.clone();
                    let mut tmp_methods = smt_pure_methods.clone();
                    if let Some((tname, mname)) = method_key {
                        tmp_fns.insert(smt_key.clone(), f_inlined.clone());
                        tmp_methods
                            .entry((tname.clone(), mname.clone()))
                            .or_default()
                            .push(smt_key.clone());
                    }
                    let mut tmp_q = crate::smt::SmtQuery::new(tmp_fns)
                        .with_type_aliases(Arc::clone(&type_aliases_arc))
                        .with_pure_fn_overloads(smt_pure_overloads.clone())
                        .with_pure_methods(tmp_methods)
                        .with_adt_registry(Arc::clone(&adt_registry))
                        .with_ptr_width_bits(ptr_width_bits);
                    for p in &f_inlined.params {
                        if let Some(ename) = adt_registry.adt_name_for_type(&p.ty, &type_aliases_arc)
                        {
                            tmp_q.declare_adt(p.name.clone(), ename);
                        } else if let Ok(s) =
                            crate::smt::type_to_smt_sort_enum_with_aliases(&p.ty, &type_aliases_arc)
                        {
                            tmp_q.vars.insert(p.name.clone(), s);
                        }
                        if let TypeExpr::Named { name, args, .. } = &p.ty
                            && args.is_empty()
                        {
                            tmp_q.declare_var_type_name(p.name.clone(), name.clone());
                        }
                    }
                    f_inlined.body =
                        tmp_q.canonicalize_block_calls_with_subst(&f_inlined.body, &BTreeMap::new());
                    for req in &mut f_inlined.requires {
                        *req = tmp_q.canonicalize_expr_calls_with_subst(req, &BTreeMap::new());
                    }
                    for ens in &mut f_inlined.ensures {
                        *ens = tmp_q.canonicalize_expr_calls_with_subst(ens, &BTreeMap::new());
                    }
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
                smt_pure_span_to_key.insert(f_inlined.span, smt_key.clone());
                smt_pure_fns.insert(smt_key.clone(), f_inlined);
                if let Some((tname, mname)) = method_key {
                    smt_pure_methods
                        .entry((tname.clone(), mname.clone()))
                        .or_default()
                        .push(smt_key.clone());
                    smt_pure_method_names.insert(mname.clone());
                } else if smt_key != orig_name {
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

        // Phase 4.2a: Synthesize sound-by-construction definitional `ensures` for simple,
        // non-recursive pure inherent methods without explicit `ensures` (e.g. `SpanRange.width`)
        // so callers and sibling methods prove automatically regardless of declaration order.
        for item in &program.items {
            if let Item::Impl(imp) = item
                && imp.interface.is_none()
                && imp.type_params.is_empty()
            {
                let tname = type_head_name(&imp.target_ty);
                for m in &imp.methods {
                    let eff_pure = m.is_pure
                        || inferred_pure_methods.contains(&(tname.clone(), m.name.clone()));
                    if !eff_pure || !m.ensures.is_empty() || !m.type_params.is_empty() {
                        continue;
                    }
                    let mut full_m = subst_fn_self(m, &imp.target_ty);
                    full_m.is_pure = true;
                    let def_ens = fn_check_pure_summary::infer_definitional_pure_method_ensures(
                        &full_m,
                        &records,
                        &type_aliases_arc,
                        &consts,
                        &smt_pure_fns,
                    );
                    if !def_ens.is_empty()
                        && let Some(cands) =
                            inherent_methods.get_mut(&(tname.clone(), m.name.clone()))
                    {
                        for cand in cands.iter_mut() {
                            if cand.span == m.span && cand.ensures.is_empty() {
                                cand.ensures.extend(def_ens.clone());
                            }
                        }
                    }
                }
            }
        }

        let smt_const_ints: BTreeMap<String, i64> = consts
            .iter()
            .filter_map(|(k, (_, iv, _))| iv.map(|v| (k.clone(), v)))
            .collect();
        let smt_const_int_kinds: BTreeMap<String, ScalarKind> = consts
            .iter()
            .filter_map(|(k, (cdecl, iv, _))| {
                (*iv)?;
                if let TypeExpr::Named { name, .. } = layout.resolve_alias(&cdecl.ty) {
                    ScalarKind::from_name_for_ptr_width(&name, ptr_width_bits)
                        .filter(|sk| sk.is_int())
                        .map(|sk| (k.clone(), sk))
                } else {
                    None
                }
            })
            .collect();
        let smt_bitfields: BTreeMap<String, taut_syntax::layout::BitfieldLayout> = bitfields
            .keys()
            .filter_map(|name| layout.bitfield_layout(name).map(|bfl| (name.clone(), bfl)))
            .collect();

        let mut model_check_fns: BTreeSet<String> = BTreeSet::new();
        let collect_mc_attr = |attrs: &[Attr], out: &mut BTreeSet<String>| {
            for a in attrs {
                if a.name == "verify.model_check" {
                    for arg in &a.args {
                        match &arg.value.kind {
                            ExprKind::Ident(s) | ExprKind::Str(s) => {
                                out.insert(s.clone());
                            }
                            ExprKind::List(es) => {
                                for e in es {
                                    if let ExprKind::Ident(s) | ExprKind::Str(s) = &e.kind {
                                        out.insert(s.clone());
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
        };
        for item in &program.items {
            match item {
                Item::Record(r) => collect_mc_attr(&r.attrs, &mut model_check_fns),
                Item::Fn(f) => {
                    if f.attrs.iter().any(|a| a.name == "verify.model_check") {
                        model_check_fns.insert(f.name.clone());
                    }
                    collect_mc_attr(&f.attrs, &mut model_check_fns);
                }
                Item::Impl(imp) => {
                    collect_mc_attr(&imp.attrs, &mut model_check_fns);
                    for m in &imp.methods {
                        if m.attrs.iter().any(|a| a.name == "verify.model_check") {
                            model_check_fns.insert(m.name.clone());
                        }
                        collect_mc_attr(&m.attrs, &mut model_check_fns);
                    }
                }
                _ => {}
            }
        }

        let mut acc = ProofAccumState::default();
        acc.diagnostics = init_diagnostics;

        Self {
            defs: TypeDefsState {
                type_aliases: type_aliases_arc,
                overridden_distinct_ctors: Arc::new(overridden_distinct_ctors),
                records: Arc::new(records),
                enums: Arc::new(enums),
                enum_variants: Arc::new(enum_variants),
                enum_variants_by_name: Arc::new(enum_variants_by_name),
                bitfields: Arc::new(bitfields),
                unions: Arc::new(unions),
                extern_fns: Arc::new(extern_fns),
                consts: Arc::new(consts),
                layout: Arc::new(layout),
                interfaces: Arc::new(interfaces),
                inherent_methods: Arc::new(inherent_methods),
                aggregated_inherent_bodies: Arc::new(aggregated_inherent_bodies),
                trait_law_method_bodies: Arc::new(trait_law_method_bodies),
                interface_impls: Arc::new(interface_impls),
                from_impls: Arc::new(from_impls),
                from_impl_decls: Arc::new(from_impl_decls),
                try_from_impls: Arc::new(try_from_impls),
                try_from_impl_decls: Arc::new(try_from_impl_decls),
                impl_methods: Arc::new(impl_methods),
                type_assoc_types: Arc::new(type_assoc_types),
                pure_fns: Arc::new(pure_fns),
                pure_fn_overloads: Arc::new(pure_fn_overloads),
                recursive_sccs,
                non_total_fns,
                no_heap_fns: Arc::new(no_heap_fns),
                fip_fns: Arc::new(fip_fns),
                linear_records: Arc::new(linear_records),
                linear_enum_payloads: Arc::new(linear_enum_payloads),
                all_variants_linear_enums: Arc::new(all_variants_linear_enums),
                must_use_types: Arc::new(must_use_types),
                all_fns: Arc::new(all_fns),
                fn_overloads: Arc::new(fn_overloads),
                fn_lowered_syms: Arc::new(fn_lowered_syms),
                method_lowered_syms: Arc::new(method_lowered_syms),
                inferred_pure_fns: Arc::new(inferred_pure_fns),
                inferred_pure_methods: Arc::new(inferred_pure_methods),
                inferred_ghost_fns: Arc::new(inferred_ghost_fns),
                verified_layer3_proof_spans: Arc::new(BTreeSet::new()),
                erased_layer3_proof_spans: Arc::new(erased_layer3_proof_spans),
                fn_modifies: Arc::new(compute_program_fn_modifies(program)),
                async_fns: Arc::new(async_fns),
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
                embedded_dir_consts: Arc::new(program.embedded_dir_consts.clone()),
                duplicate_const_names: Arc::new(duplicate_const_names),
                single_shot_hof_params: Arc::new(single_shot_hof_params),
                non_escaping_hof_slots: Arc::new(
                    taut_syntax::closure_mono::compute_non_escaping_hof_slots(program),
                ),
                model_check_fns: Arc::new(model_check_fns),
                prelude_file_ids: Arc::new(prelude_file_ids),
                no_prelude,
                ptr_width_bits,
            },
            smt: SmtConfigState {
                smt_pure_fns: Arc::new(smt_pure_fns),
                smt_pure_overloads: Arc::new(smt_pure_overloads),
                smt_pure_methods: Arc::new(smt_pure_methods),
                smt_pure_method_names: Arc::new(smt_pure_method_names),
                smt_pure_span_to_key: Arc::new(smt_pure_span_to_key),
                smt_float_fns: Arc::new(known_float_fns),
                smt_fn_param_sorts: Arc::new(known_fn_param_sorts),
                smt_const_ints: Arc::new(smt_const_ints),
                smt_const_int_kinds: Arc::new(smt_const_int_kinds),
                smt_bitfields: Arc::new(smt_bitfields),
                adt_registry,
                collect_semantic: true,
                retain_fn_mem_cache: true,
                record_kernel_witnesses: crate::smt::is_proof_recording(),
                is_worker: false,
                collect_pkg_meta: false,
                audit_branch_reachability: false,
                branch_audit_only: false,
                audit_desugared_nodes: Arc::new(BTreeSet::new()),
            },
            fn_state: FnCheckState::default(),
            acc,
        }
    }

    /// O(1) worker fork sharing all read-only program tables via `Arc::clone` with fresh output accumulators.
    pub(super) fn fork_worker(&self) -> Self {
        Self {
            defs: self.defs.clone_for_worker(),
            smt: self.smt.clone_for_worker(),
            fn_state: FnCheckState::default(),
            acc: ProofAccumState::default(),
        }
    }

    pub(super) fn take_delta(&mut self) -> ItemCheckDelta {
        self.acc.take_delta(&mut self.fn_state.cur_inferred_ensures)
    }

    pub(super) fn apply_delta(&mut self, d: ItemCheckDelta) {
        self.acc.apply_delta(d);
    }

    /// Reclaims transient per-function scratch maps/sets inside a worker immediately after
    /// verifying a single function/method so capacities never accumulate across large workspaces.
    pub(super) fn reset_per_fn_scratch(&mut self) {
        self.fn_state.reset_per_fn_scratch();
    }

    /// Drops all read-only AST/symbol/SMT lookup tables once item verification & generic
    /// instantiation passes finish, freeing tens of MB BEFORE ghost/modelcheck/report assembly.
    pub(super) fn release_readonly_tables(&mut self) {
        self.defs.release_readonly_tables();
        self.smt.release_readonly_tables();
        self.fn_state.reset_per_fn_scratch();
    }
}
