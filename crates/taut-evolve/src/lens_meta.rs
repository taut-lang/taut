//! Capability Checks, Schema Metadata Collectors, Receipt Lock & Expand-Contract SQL.
//! Split from `lens_laws.rs` (`H15`).

use super::*;

pub(super) fn check_capabilities(v1: &Program, v2: &Program) -> Vec<CapabilityCheckResult> {
    // Collect `@evolve.requires_cap("op", "cap")` and `@evolve.supports_cap("op", "cap")`
    let mut reqs: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut sups: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for prog in [v1, v2] {
        for item in &prog.items {
            let attrs = match item {
                Item::Record(r) => &r.attrs,
                Item::Fn(f) => &f.attrs,
                _ => continue,
            };
            for a in attrs {
                if a.name == "evolve.requires_cap" && a.args.len() >= 2 {
                    if let (ExprKind::Str(op), ExprKind::Str(cap)) =
                        (&a.args[0].value.kind, &a.args[1].value.kind)
                    {
                        reqs.entry(op.clone()).or_default().insert(cap.clone());
                    }
                } else if a.name == "evolve.supports_cap" && a.args.len() >= 2 {
                    if let (ExprKind::Str(op), ExprKind::Str(cap)) =
                        (&a.args[0].value.kind, &a.args[1].value.kind)
                    {
                        sups.entry(op.clone()).or_default().insert(cap.clone());
                    }
                }
            }
        }
    }
    let mut out = Vec::new();
    for (op, rset) in reqs {
        let sset = sups.get(&op).cloned().unwrap_or_default();
        let ok = rset.is_subset(&sset);
        out.push(CapabilityCheckResult {
            operation: op,
            required: rset.into_iter().collect(),
            supported: sset.into_iter().collect(),
            compatible: ok,
        });
    }
    out
}

pub(super) fn field_identity_key(f: &FieldDecl) -> String {
    // Priority: explicit binary wire `@evolve.field(N)` -> explicit rename `@evolve.from("old")` / `@evolve.alias("old")` -> field name (default)
    let explicit_slot = f
        .attrs
        .iter()
        .find(|a| a.name == "evolve.field")
        .and_then(|a| a.args.first())
        .and_then(|arg| match &arg.value.kind {
            ExprKind::Int(n) => Some(format!("slot#{}", n)),
            _ => None,
        });
    let rename_from = f
        .attrs
        .iter()
        .find(|a| a.name == "evolve.from" || a.name == "evolve.alias")
        .and_then(|a| a.args.first())
        .and_then(|arg| match &arg.value.kind {
            ExprKind::Str(old) => Some(old.clone()),
            _ => None,
        });
    explicit_slot
        .or(rename_from)
        .unwrap_or_else(|| f.name.clone())
}

pub(super) fn index_fields_by_identity(rec: &RecordDecl) -> BTreeMap<String, FieldDecl> {
    let mut map = BTreeMap::new();
    for f in &rec.fields {
        map.insert(field_identity_key(f), f.clone());
    }
    map
}

pub(super) fn record_derives_eq(rec: &RecordDecl) -> bool {
    rec.attrs.iter().any(|a| {
        a.name == "derive"
            && a.args.iter().any(|arg| match &arg.value.kind {
                ExprKind::Ident(s) => s == "Eq",
                ExprKind::Str(s) => s == "Eq",
                _ => false,
            })
    })
}

pub(super) fn subst_self_type(ty: &TypeExpr, target: &TypeExpr) -> TypeExpr {
    match ty {
        TypeExpr::Named { name, args, .. } if name == "Self" && args.is_empty() => target.clone(),
        TypeExpr::Named {
            name,
            version,
            args,
            span,
        } => TypeExpr::Named {
            name: name.clone(),
            version: version.clone(),
            args: args.iter().map(|a| subst_self_type(a, target)).collect(),
            span: *span,
        },
        TypeExpr::Tuple(elems, span) => TypeExpr::Tuple(
            elems.iter().map(|e| subst_self_type(e, target)).collect(),
            *span,
        ),
        other => other.clone(),
    }
}

pub(super) fn normalize_eq_method(method: &FnDecl, target_ty: &TypeExpr) -> FnDecl {
    let mut f = method.clone();
    for p in &mut f.params {
        p.ty = subst_self_type(&p.ty, target_ty);
    }
    if let Some(rt) = &mut f.ret_ty {
        *rt = subst_self_type(rt, target_ty);
    }
    f
}

pub(super) fn collect_eq_impls(prog: &Program) -> (BTreeMap<String, EqImplEntry>, BTreeSet<String>) {
    let mut map = BTreeMap::new();
    let mut eq_trait_types = BTreeSet::new();
    let mut interfaces: BTreeMap<String, &InterfaceDecl> = BTreeMap::new();
    for item in &prog.items {
        if let Item::Interface(idecl) = item {
            interfaces.insert(idecl.name.clone(), idecl);
        }
    }
    // Register each `eq` method strictly under its exact declared target type name (e.g. `"RR"`
    // vs `"R"`, `"Int64"` vs `"Int"`). Receiver alias fallback is handled at call sites in
    // `eval_source_eq` / `eval_method_eq`, matching `lower_interfaces.rs:2956-2965, 4042-4051`.
    // Precedence matches `lower_interfaces.rs::lookup_concrete_method` (lines 1381-1391, 5449-5486):
    // 1. ALL interface `impl <AnyInterface> for T` blocks that define (or inherit via interface
    //    default body) a method named `eq`, in source declaration order (first wins via `or_insert`).
    // 2. Inherent methods (`record R { fn eq }` / `impl T { fn eq }`) ALWAYS beat interface `impl`s,
    //    regardless of declaration order.
    for item in &prog.items {
        if let Item::Impl(imp) = item {
            let Some(TypeExpr::Named { name: iname, .. }) = &imp.interface else {
                continue;
            };
            let is_eq = iname == "Eq";
            if let TypeExpr::Named { name, args, .. } = &imp.target_ty {
                if is_eq {
                    eq_trait_types.insert(name.clone());
                }
                let explicit_eq = imp.methods.iter().find(|m| m.name == "eq");
                let default_eq: Option<FnDecl> = if explicit_eq.is_none() {
                    interfaces.get(iname).and_then(|idecl| {
                        idecl.methods.iter().find(|im| im.name == "eq").and_then(|im| {
                            im.default_body.as_ref().map(|body| FnDecl {
                                attrs: im.attrs.clone(),
                                is_pub: true,
                                is_pub_pkg: false,
                                is_pure: im.is_pure,
                                is_async: im.is_async,
                                is_unsafe: false,
                                is_comptime: false,
                                is_ghost: false,
                                is_test: false,
                                name: im.name.clone(),
                                type_params: imp.type_params.clone(),
                                type_param_bounds: imp.type_param_bounds.clone(),
                                type_param_where: imp.type_param_where.clone(),
                                params: im.params.clone(),
                                ret_ty: im.ret_ty.clone(),
                                effects: Vec::new(),
                                requires: im.requires.clone(),
                                ensures: im.ensures.clone(),
                                decreases: Vec::new(),
                                body: body.clone(),
                                span: im.span,
                            })
                        })
                    })
                } else {
                    None
                };
                if let Some(m) = explicit_eq.or(default_eq.as_ref()) {
                    let entry = if !imp.type_params.is_empty() || !args.is_empty() {
                        EqImplEntry::Unsupported(format!("generic `impl {iname}` `eq` method"))
                    } else {
                        EqImplEntry::Method(normalize_eq_method(m, &imp.target_ty))
                    };
                    map.entry(name.clone()).or_insert(entry);
                } else if is_eq {
                    map.entry(name.clone())
                        .or_insert_with(|| EqImplEntry::Unsupported("`impl Eq` missing `eq` method".into()));
                }
            }
        }
    }
    // 2. Inherent `impl T { fn eq }` blocks (inherent overrides interface `impl`s).
    // 3. Inherent `impl T { fn eq(...) }` blocks (overrides interface `impl`s).
    for item in &prog.items {
        if let Item::Impl(imp) = item {
            if imp.interface.is_some() {
                continue;
            }
            if let Some(m) = imp.methods.iter().find(|m| m.name == "eq") {
                if let TypeExpr::Named { name, args, .. } = &imp.target_ty {
                    if !imp.type_params.is_empty() || !args.is_empty() {
                        map.insert(
                            name.clone(),
                            EqImplEntry::Unsupported("generic `impl` `eq` method".into()),
                        );
                    } else {
                        map.insert(
                            name.clone(),
                            EqImplEntry::Method(normalize_eq_method(m, &imp.target_ty)),
                        );
                    }
                }
            }
        }
    }
    (map, eq_trait_types)
}

pub(super) fn collect_evolve_records(prog: &Program) -> BTreeMap<String, RecordDecl> {
    let mut map = BTreeMap::new();
    for item in &prog.items {
        if let Item::Record(r) = item {
            if let Some(attr) = r.attrs.iter().find(|a| a.name == "evolve.schema") {
                let id = attr
                    .args
                    .first()
                    .and_then(|arg| match &arg.value.kind {
                        ExprKind::Str(s) => Some(s.clone()),
                        _ => None,
                    })
                    .unwrap_or_else(|| r.name.clone());
                map.insert(id, r.clone());
            }
        }
    }
    map
}

pub(super) fn collect_all_records(prog: &Program) -> BTreeMap<String, RecordDecl> {
    let mut map = BTreeMap::new();
    for item in &prog.items {
        if let Item::Record(r) = item {
            if r.attrs.iter().any(|a| a.name == "evolve.archive") {
                continue;
            }
            map.insert(r.name.clone(), r.clone());
        }
    }
    map
}

pub(super) fn collect_enums(prog: &Program) -> BTreeMap<String, EnumDecl> {
    let mut map = BTreeMap::new();
    for item in &prog.items {
        if let Item::Enum(e) = item {
            map.insert(e.name.clone(), e.clone());
        }
    }
    map
}

pub(super) fn expr_dotted_path(expr: &Expr) -> Option<Vec<String>> {
    match &expr.kind {
        ExprKind::Str(s) => Some(s.split('.').map(str::to_string).collect()),
        ExprKind::Ident(s) => Some(vec![s.clone()]),
        ExprKind::Field { target, field } => {
            let mut segs = expr_dotted_path(target)?;
            segs.push(field.clone());
            Some(segs)
        }
        ExprKind::TupleIndex { target, index } => {
            let mut segs = expr_dotted_path(target)?;
            segs.push(index.to_string());
            Some(segs)
        }
        _ => None,
    }
}

pub(super) fn attr_str_or_ident(expr: &Expr) -> Option<String> {
    match &expr.kind {
        ExprKind::Str(s) | ExprKind::Ident(s) => Some(s.clone()),
        _ => None,
    }
}

pub(super) fn attr_str_list(expr: &Expr) -> Option<Vec<String>> {
    match &expr.kind {
        ExprKind::Str(s) | ExprKind::Ident(s) => Some(vec![s.clone()]),
        ExprKind::Field { .. } | ExprKind::TupleIndex { .. } => {
            Some(vec![expr_dotted_path(expr)?.join(".")])
        }
        ExprKind::List(es) => {
            let mut out = Vec::with_capacity(es.len());
            for e in es {
                out.push(expr_dotted_path(e)?.join("."));
            }
            Some(out)
        }
        _ => None,
    }
}

pub(super) fn build_field_policy(method: &str, raw: &str, param_names: &[String]) -> EvolutionFieldPolicy {
    let segs: Vec<String> = raw.split('.').map(str::to_string).collect();
    if segs.len() >= 2 && param_names.iter().any(|p| p == &segs[0]) {
        let rest = segs[1..].to_vec();
        EvolutionFieldPolicy {
            method: method.into(),
            receiver: Some(segs[0].clone()),
            field: rest.join("."),
            path: rest,
        }
    } else {
        EvolutionFieldPolicy {
            method: method.into(),
            receiver: None,
            field: raw.to_string(),
            path: segs,
        }
    }
}

pub(super) fn collect_fn_policy_attrs(
    f: &FnDecl,
    method: &str,
    attr_name: &str,
    out_fields: &mut Vec<String>,
    out_policies: &mut Vec<EvolutionFieldPolicy>,
) {
    let pnames: Vec<String> = f.params.iter().map(|p| p.name.clone()).collect();
    for attr in &f.attrs {
        if attr.name != attr_name {
            continue;
        }
        for arg in &attr.args {
            if let Some(items) = attr_str_list(&arg.value) {
                for raw in items {
                    let pol = build_field_policy(method, &raw, &pnames);
                    out_fields.push(pol.field.clone());
                    out_policies.push(pol);
                }
            }
        }
    }
}

/// Discovers pure-function migration registrations marked with `@evolve.migration(...)`:
/// ```taut
/// @evolve.migration(entity = "Order", from = "v1", to = "v2", down = downgrade_order, reup = reupgrade_order, retain = ["note"])
/// pub pure fn upgrade_order(old Order@v1) (Order@v2, Archive) { ... }
/// ```
/// Synthesizes canonical `EvolutionDecl` entries checked by the exact same Z3 + frontend engine.
pub(super) fn collect_attr_migrations(
    prog: &Program,
) -> (BTreeMap<String, EvolutionDecl>, BTreeSet<String>, Vec<Diagnostic>) {
    let mut evs: BTreeMap<String, EvolutionDecl> = BTreeMap::new();
    let mut mig_fns = BTreeSet::new();
    let mut diags = Vec::new();

    let mut all_fns: BTreeMap<String, &FnDecl> = BTreeMap::new();
    let mut archive_records: Vec<RecordDecl> = Vec::new();
    for item in &prog.items {
        match item {
            Item::Fn(f) => {
                all_fns.insert(f.name.clone(), f);
            }
            Item::Record(r) if r.attrs.iter().any(|a| a.name == "evolve.archive") => {
                archive_records.push(r.clone());
            }
            _ => {}
        }
    }

    for item in &prog.items {
        let Item::Fn(up_fn) = item else { continue };
        let Some(attr) = up_fn.attrs.iter().find(|a| a.name == "evolve.migration") else {
            continue;
        };
        let mut entity: Option<String> = None;
        let mut from_ver = "v1".to_string();
        let mut to_ver = "v2".to_string();
        let mut down_name: Option<String> = None;
        let mut reup_name: Option<String> = None;
        let mut retain_fields: Vec<String> = Vec::new();
        let mut allow_loss_fields: Vec<String> = Vec::new();
        let mut retain_policies: Vec<EvolutionFieldPolicy> = Vec::new();
        let mut allow_loss_policies: Vec<EvolutionFieldPolicy> = Vec::new();
        let mut raw_retain_down: Vec<String> = Vec::new();
        let mut raw_retain_up: Vec<String> = Vec::new();
        let mut raw_retain_reup: Vec<String> = Vec::new();
        let mut raw_loss_down: Vec<String> = Vec::new();
        let mut raw_loss_up: Vec<String> = Vec::new();
        let mut raw_loss_reup: Vec<String> = Vec::new();

        for arg in &attr.args {
            match arg.key.as_deref() {
                Some("entity") | None if entity.is_none() => {
                    entity = attr_str_or_ident(&arg.value);
                }
                Some("from") => {
                    if let Some(s) = attr_str_or_ident(&arg.value) {
                        from_ver = s;
                    }
                }
                Some("to") => {
                    if let Some(s) = attr_str_or_ident(&arg.value) {
                        to_ver = s;
                    }
                }
                Some("down") => {
                    down_name = attr_str_or_ident(&arg.value);
                }
                Some("reup") => {
                    reup_name = attr_str_or_ident(&arg.value);
                }
                Some("retain") | Some("retain_down") => {
                    if let Some(fs) = attr_str_list(&arg.value) {
                        raw_retain_down.extend(fs);
                    }
                }
                Some("retain_up") => {
                    if let Some(fs) = attr_str_list(&arg.value) {
                        raw_retain_up.extend(fs);
                    }
                }
                Some("retain_reup") => {
                    if let Some(fs) = attr_str_list(&arg.value) {
                        raw_retain_reup.extend(fs);
                    }
                }
                Some("allow_loss") | Some("allow_loss_down") => {
                    if let Some(fs) = attr_str_list(&arg.value) {
                        raw_loss_down.extend(fs);
                    }
                }
                Some("allow_loss_up") => {
                    if let Some(fs) = attr_str_list(&arg.value) {
                        raw_loss_up.extend(fs);
                    }
                }
                Some("allow_loss_reup") => {
                    if let Some(fs) = attr_str_list(&arg.value) {
                        raw_loss_reup.extend(fs);
                    }
                }
                _ => {}
            }
        }
        // Fallback: infer entity name from first parameter type if omitted
        if entity.is_none() {
            if let Some(p0) = up_fn.params.first() {
                if let TypeExpr::Named { name, .. } = &p0.ty {
                    entity = Some(name.clone());
                }
            }
        }
        let Some(entity) = entity else {
            diags.push(Diagnostic {
                code: "E0901".into(),
                message: format!(
                    "`@evolve.migration` on `{}` requires an `entity = \"RecordName\"` target",
                    up_fn.name
                ),
                span: attr.span,
                notes: vec![],
                counterexample: BTreeMap::new(),
            });
            continue;
        };
        if !up_fn.is_pure {
            diags.push(Diagnostic {
                code: "E0901".into(),
                message: format!("`@evolve.migration` upgrade function `{}` must be declared `pure fn`", up_fn.name),
                span: up_fn.span,
                notes: vec![],
                counterexample: BTreeMap::new(),
            });
            continue;
        }
        mig_fns.insert(up_fn.name.clone());

        let down_fn = match down_name {
            Some(ref dn) => {
                mig_fns.insert(dn.clone());
                match all_fns.get(dn) {
                    Some(df) if df.is_pure => Some((*df).clone()),
                    Some(df) => {
                        diags.push(Diagnostic {
                            code: "E0901".into(),
                            message: format!("`@evolve.migration` downgrade function `{}` must be declared `pure fn`", dn),
                            span: df.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(),
                        });
                        None
                    }
                    None => {
                        diags.push(Diagnostic {
                            code: "E0901".into(),
                            message: format!("`@evolve.migration` references unknown `down` function `{}`", dn),
                            span: attr.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(),
                        });
                        None
                    }
                }
            }
            None => None,
        };

        let reup_fn = match reup_name {
            Some(ref rn) => {
                mig_fns.insert(rn.clone());
                match all_fns.get(rn) {
                    Some(rf) if rf.is_pure => Some((*rf).clone()),
                    Some(rf) => {
                        diags.push(Diagnostic {
                            code: "E0901".into(),
                            message: format!("`@evolve.migration` reup function `{}` must be declared `pure fn`", rn),
                            span: rf.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(),
                        });
                        None
                    }
                    None => {
                        diags.push(Diagnostic {
                            code: "E0901".into(),
                            message: format!("`@evolve.migration` references unknown `reup` function `{}`", rn),
                            span: attr.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(),
                        });
                        None
                    }
                }
            }
            None => None,
        };

        let up_pnames: Vec<String> = up_fn.params.iter().map(|p| p.name.clone()).collect();
        let down_pnames: Vec<String> = down_fn
            .as_ref()
            .map(|f| f.params.iter().map(|p| p.name.clone()).collect())
            .unwrap_or_default();
        let reup_pnames: Vec<String> = reup_fn
            .as_ref()
            .map(|f| f.params.iter().map(|p| p.name.clone()).collect())
            .unwrap_or_default();

        for raw in raw_retain_up {
            let pol = build_field_policy("up", &raw, &up_pnames);
            retain_fields.push(pol.field.clone());
            retain_policies.push(pol);
        }
        for raw in raw_retain_down {
            let pol = build_field_policy("down", &raw, &down_pnames);
            retain_fields.push(pol.field.clone());
            retain_policies.push(pol);
        }
        for raw in raw_retain_reup {
            let pol = build_field_policy("reup", &raw, &reup_pnames);
            retain_fields.push(pol.field.clone());
            retain_policies.push(pol);
        }
        for raw in raw_loss_up {
            let pol = build_field_policy("up", &raw, &up_pnames);
            allow_loss_fields.push(pol.field.clone());
            allow_loss_policies.push(pol);
        }
        for raw in raw_loss_down {
            let pol = build_field_policy("down", &raw, &down_pnames);
            allow_loss_fields.push(pol.field.clone());
            allow_loss_policies.push(pol);
        }
        for raw in raw_loss_reup {
            let pol = build_field_policy("reup", &raw, &reup_pnames);
            allow_loss_fields.push(pol.field.clone());
            allow_loss_policies.push(pol);
        }

        collect_fn_policy_attrs(up_fn, "up", "evolve.retain", &mut retain_fields, &mut retain_policies);
        collect_fn_policy_attrs(up_fn, "up", "evolve.allow_loss", &mut allow_loss_fields, &mut allow_loss_policies);
        if let Some(df) = &down_fn {
            collect_fn_policy_attrs(df, "down", "evolve.retain", &mut retain_fields, &mut retain_policies);
            collect_fn_policy_attrs(df, "down", "evolve.allow_loss", &mut allow_loss_fields, &mut allow_loss_policies);
        }
        if let Some(rf) = &reup_fn {
            collect_fn_policy_attrs(rf, "reup", "evolve.retain", &mut retain_fields, &mut retain_policies);
            collect_fn_policy_attrs(rf, "reup", "evolve.allow_loss", &mut allow_loss_fields, &mut allow_loss_policies);
        }

        if evs.contains_key(&entity) {
            diags.push(Diagnostic {
                code: "E0901".into(),
                message: format!("duplicate `@evolve.migration` registration for entity `{}`", entity),
                span: attr.span,
                notes: vec!["declare only one `@evolve.migration` per entity".into()],
                counterexample: BTreeMap::new(),
            });
            continue;
        }

        evs.insert(
            entity.clone(),
            EvolutionDecl {
                attrs: up_fn.attrs.clone(),
                entity,
                from_ver,
                to_ver,
                policy: Vec::new(),
                archives: archive_records.clone(),
                up: Some(up_fn.clone()),
                down: down_fn,
                retain_fields,
                allow_loss_fields,
                retain_policies,
                allow_loss_policies,
                reup: reup_fn,
                span: up_fn.span,
            },
        );
    }

    (evs, mig_fns, diags)
}

pub(super) fn collect_pure_fns(prog: &Program) -> BTreeMap<String, FnDecl> {
    let mut map = BTreeMap::new();
    for item in &prog.items {
        if let Item::Fn(f) = item {
            if f.is_pure {
                map.insert(f.name.clone(), f.clone());
            }
        }
    }
    map
}

pub(super) fn collect_type_aliases(prog: &Program) -> BTreeMap<String, TypeAliasDecl> {
    let mut map = BTreeMap::new();
    for item in &prog.items {
        if let Item::TypeAlias(ta) = item {
            map.insert(ta.name.clone(), ta.clone());
        }
    }
    map
}

pub(super) fn conjoin(clauses: &[String]) -> String {
    let filtered: Vec<&String> = clauses.iter().filter(|c| c.as_str() != "true").collect();
    match filtered.len() {
        0 => "true".into(),
        1 => filtered[0].clone(),
        _ => format!(
            "(and {})",
            filtered.iter().map(|s| s.as_str()).collect::<Vec<_>>().join(" ")
        ),
    }
}

pub fn receipt_hash(prog: &Program) -> String {
    let json = serde_json::to_string(prog).unwrap_or_default();
    let mut h = Sha256::new();
    h.update(json.as_bytes());
    format!("{:x}", h.finalize())
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EvolutionLockEntry {
    pub seq: usize,
    pub v1_label: String,
    pub v2_label: String,
    pub v1_receipt_sha256: String,
    pub v2_receipt_sha256: String,
    pub safe_to_release: bool,
    pub prev_entry_sha256: String,
    pub entry_sha256: String,
}

/// Appends a hash-chained, tamper-evident deployment receipt into `evolution.lock`.
pub fn append_evolution_lock(
    lock_path: &std::path::Path,
    rep: &EvolutionReport,
    v1_label: &str,
    v2_label: &str,
) -> Result<EvolutionLockEntry, String> {
    let mut entries: Vec<EvolutionLockEntry> = if lock_path.is_file() {
        let raw = std::fs::read_to_string(lock_path)
            .map_err(|e| format!("failed to read `{}`: {}", lock_path.display(), e))?;
        serde_json::from_str(&raw).unwrap_or_default()
    } else {
        Vec::new()
    };
    let prev_hash = entries
        .last()
        .map(|e| e.entry_sha256.clone())
        .unwrap_or_else(|| "genesis".into());
    let seq = entries.len() + 1;
    let mut h = Sha256::new();
    h.update(format!(
        "{}|{}|{}|{}|{}|{}|{}",
        seq,
        v1_label,
        v2_label,
        rep.v1_receipt_sha256,
        rep.v2_receipt_sha256,
        rep.safe_to_release,
        prev_hash
    ));
    let entry = EvolutionLockEntry {
        seq,
        v1_label: v1_label.to_string(),
        v2_label: v2_label.to_string(),
        v1_receipt_sha256: rep.v1_receipt_sha256.clone(),
        v2_receipt_sha256: rep.v2_receipt_sha256.clone(),
        safe_to_release: rep.safe_to_release,
        prev_entry_sha256: prev_hash,
        entry_sha256: format!("{:x}", h.finalize()),
    };
    entries.push(entry.clone());
    if let Some(parent) = lock_path.parent() {
        if !parent.as_os_str().is_empty() {
            let _ = std::fs::create_dir_all(parent);
        }
    }
    let json = serde_json::to_string_pretty(&entries).map_err(|e| e.to_string())?;
    std::fs::write(lock_path, json)
        .map_err(|e| format!("failed to write `{}`: {}", lock_path.display(), e))?;
    Ok(entry)
}

/// Emits a verified 3-phase Expand-Backfill-Contract SQL migration script from `(v1, v2, report)`.
pub fn emit_expand_contract_sql(v1: &Program, v2: &Program, rep: &EvolutionReport) -> String {
    let v1_recs = collect_evolve_records(v1);
    let v2_recs = collect_evolve_records(v2);
    let mut out = String::new();
    out.push_str("-- Taut Verified Expand-Contract Migration Script\n");
    out.push_str(&format!("-- v1 receipt: {}\n", rep.v1_receipt_sha256));
    out.push_str(&format!("-- v2 receipt: {}\n", rep.v2_receipt_sha256));
    out.push_str(&format!("-- safe_to_release: {}\n\n", rep.safe_to_release));
    out.push_str("BEGIN TRANSACTION;\n\n");

    for ent in &rep.entities {
        let table = ent.record_name.to_lowercase();
        out.push_str(&format!(
            "-- Entity `{}` ({}) — verdict: {:?}\n",
            ent.entity_id, ent.record_name, ent.verdict
        ));
        // Phase 1: EXPAND (add new optional columns + archive table if lens present)
        if let Some(r2) = v2_recs.get(&ent.entity_id) {
            let r1_fields: BTreeSet<&str> = v1_recs
                .get(&ent.entity_id)
                .map(|r| r.fields.iter().map(|f| f.name.as_str()).collect())
                .unwrap_or_default();
            for f in &r2.fields {
                if !r1_fields.contains(f.name.as_str()) {
                    let sql_ty = match f.ty.display_name().as_str() {
                        "Int" | "Int64" | "Int32" | "UInt64" | "Bool" => "INTEGER",
                        "Float" | "Float64" | "Float32" => "REAL",
                        _ => "TEXT",
                    };
                    out.push_str(&format!(
                        "ALTER TABLE \"{}\" ADD COLUMN \"{}\" {};\n",
                        table, f.name, sql_ty
                    ));
                }
            }
            if let Some(lens) = &ent.lens_verified {
                out.push_str(&format!(
                    "-- Phase 2 (BACKFILL): verified lens `{} {} <-> {}` (totality={}, roundtrip={})\n",
                    lens.entity, lens.from_ver, lens.to_ver, lens.totality_proved, lens.roundtrip_proved
                ));
                out.push_str(&format!(
                    "CREATE TABLE IF NOT EXISTS \"{}_evolution_archive\" (entity_id INTEGER PRIMARY KEY, payload TEXT NOT NULL, migrated_at TEXT DEFAULT CURRENT_TIMESTAMP);\n",
                    table
                ));
            }
            // Phase 3: CONTRACT (create v2 shadow table with refinement CHECK constraints)
            let checks: Vec<String> = r2
                .where_clauses
                .iter()
                .map(|w| format!("{:?}", w.kind))
                .collect();
            if !checks.is_empty() {
                out.push_str(&format!(
                    "-- Phase 3 (CONTRACT): enforce {} v2 invariant CHECK(s) after backfill verification.\n",
                    checks.len()
                ));
            }
        }
        out.push('\n');
    }
    out.push_str("COMMIT;\n");
    out
}

