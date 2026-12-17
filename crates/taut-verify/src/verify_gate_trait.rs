//! Trait / `dyn Trait` `@verify.requires_gate` Liskov & Dominance (`E0504` / `E0763`)
//! and `@verify.gate_only_raw` declaration validation (`E0764`).
//!
//! Keeps `verify_gate.rs` modular and under the `H15` size ceiling while enforcing:
//! 1. `@verify.gate_only_raw` may only annotate `@distinct` type aliases (`E0764`).
//! 2. `trait` (`Item::Interface`) methods may declare `@verify.requires_gate(G, ...)`.
//! 3. `impl Trait for Type` methods MUST satisfy Liskov contravariance (`E0504`): an `impl`
//!    may weaken (require a subset of) the trait's required gates, NEVER strengthen them.
//! 4. Polymorphic calls via `T: Trait`, `dyn Trait`, supertraits, and inherited default trait
//!    methods propagate `E0763` CFG dominance requirements identically to concrete gated sinks.

use crate::checker::Diagnostic;
use crate::verify_gate::{
    ProgramRegistry, impl_target_name, pretty_fn_name, short_type_stem,
};
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

fn has_attr(attrs: &[Attr], canon: &str) -> Option<Span> {
    attrs.iter().find(|a| a.name == canon).map(|a| a.span)
}

/// Validates that `@verify.gate_only_raw` is attached ONLY to nominal `type` declarations (`E0764`).
pub(crate) fn validate_gate_only_raw_decls(program: &Program, diags: &mut Vec<Diagnostic>) {
    for item in &program.items {
        match item {
            Item::TypeAlias(ta) => {
                if let Some(span) = has_attr(&ta.attrs, "verify.gate_only_raw") {
                    if !ta.is_distinct {
                        diags.push(Diagnostic {
                            code: "E0764".into(),
                            message: format!(
                                "`@verify.gate_only_raw` on transparent `alias {}` requires a nominal `type` declaration",
                                short_type_stem(&ta.name)
                            ),
                            span,
                            notes: vec![format!(
                                "declare `{}` with `type` (nominal distinct) instead of `alias` so `.raw()` is the sole boundary unwrap gated by `@verify.gate`",
                                short_type_stem(&ta.name)
                            )],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    }
                    if let Some(attr) = ta.attrs.iter().find(|a| a.name == "verify.gate_only_raw")
                        && !attr.args.is_empty()
                    {
                        diags.push(Diagnostic {
                            code: "E0764".into(),
                            message: format!(
                                "`@verify.gate_only_raw` on `{}` takes no arguments",
                                short_type_stem(&ta.name)
                            ),
                            span: attr.span,
                            notes: vec!["write `@verify.gate_only_raw` without arguments".into()],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    }
                }
            }
            Item::Record(r) => {
                if let Some(span) = has_attr(&r.attrs, "verify.gate_only_raw") {
                    emit_invalid_target_diag(diags, "record", &r.name, span);
                }
            }
            Item::Enum(e) => {
                if let Some(span) = has_attr(&e.attrs, "verify.gate_only_raw") {
                    emit_invalid_target_diag(diags, "enum", &e.name, span);
                }
            }
            Item::Fn(f) => {
                if let Some(span) = has_attr(&f.attrs, "verify.gate_only_raw") {
                    emit_invalid_target_diag(diags, "fn", &f.name, span);
                }
            }
            Item::Interface(i) => {
                if let Some(span) = has_attr(&i.attrs, "verify.gate_only_raw") {
                    emit_invalid_target_diag(diags, "trait", &i.name, span);
                }
            }
            Item::Impl(imp) => {
                if let Some(span) = has_attr(&imp.attrs, "verify.gate_only_raw") {
                    emit_invalid_target_diag(diags, "impl", &imp.target_ty.display_name(), span);
                }
                for m in &imp.methods {
                    if let Some(span) = has_attr(&m.attrs, "verify.gate_only_raw") {
                        emit_invalid_target_diag(diags, "method", &m.name, span);
                    }
                }
            }
            _ => {}
        }
    }
}

fn emit_invalid_target_diag(diags: &mut Vec<Diagnostic>, kind: &str, name: &str, span: Span) {
    diags.push(Diagnostic {
        code: "E0764".into(),
        message: format!(
            "`@verify.gate_only_raw` is only valid on nominal `type` declarations (found on {} `{}`)",
            kind,
            short_type_stem(name)
        ),
        span,
        notes: vec![
            "apply `@verify.gate_only_raw` to a nominal `pub type Name = Base` declaration".into(),
        ],
        counterexample: BTreeMap::new(), counterexample_kind: None,
    });
}

/// Registers `Item::Interface` (`trait`) supertraits and `@verify.requires_gate(...)`
/// declarations on trait method signatures.
///
/// Preserves canonical package-qualified trait identity: short-stem aliases are ONLY
/// registered when globally unambiguous across the program, and every declared trait
/// method stores an explicit canonical entry (including empty `Vec::new()` when ungated)
/// so an ungated `pkg_b.Store.write` can NEVER fall back to `pkg_a.Store.write`.
pub(crate) fn register_trait_method_gates(
    program: &Program,
    reg: &mut ProgramRegistry,
    referenced_gates: &mut BTreeSet<String>,
    diags: &mut Vec<Diagnostic>,
) {
    let mut short_counts: BTreeMap<String, usize> = BTreeMap::new();
    for item in &program.items {
        if let Item::Interface(iface) = item {
            *short_counts
                .entry(short_type_stem(&iface.name).to_string())
                .or_insert(0) += 1;
        }
    }

    for item in &program.items {
        let Item::Interface(iface) = item else {
            continue;
        };
        let pkg_id = program
            .file_packages
            .get(iface.span.file_id as usize)
            .copied()
            .unwrap_or(0);
        let iface_short = short_type_stem(&iface.name).to_string();
        let short_is_unique = short_counts.get(&iface_short).copied() == Some(1);
        let supers: Vec<String> = iface
            .supertraits
            .iter()
            .map(impl_target_name)
            .collect();
        // Always record canonical entry (even if empty) so canonical lookups never fall back.
        reg.trait_supertraits
            .insert(iface.name.clone(), supers.clone());
        if short_is_unique && iface_short != iface.name {
            reg.trait_supertraits.insert(iface_short.clone(), supers);
        }
        for m in &iface.methods {
            let owner_disp = format!("{}.{}", iface_short, m.name);
            let reqs = reg.collect_requires_gate_attrs(
                &m.attrs,
                &owner_disp,
                pkg_id,
                referenced_gates,
                diags,
            );
            // Always record canonical `(iface.name, m.name)` (even when ungated/empty) so
            // `pkg_b.Store.write` is explicitly distinguished from `pkg_a.Store.write`.
            reg.trait_method_gates
                .insert((iface.name.clone(), m.name.clone()), reqs.clone());
            if short_is_unique && iface_short != iface.name {
                reg.trait_method_gates
                    .insert((iface_short.clone(), m.name.clone()), reqs);
            }
        }
    }
}

/// Returns `true` when at least one trait method in the program declares a gate requirement.
pub(crate) fn has_any_trait_gates(reg: &ProgramRegistry) -> bool {
    reg.trait_method_gates.values().any(|v| !v.is_empty())
}

/// Expands a list of trait names transitively across `trait_supertraits`.
pub(crate) fn expand_trait_hierarchy(
    reg: &ProgramRegistry,
    roots: &[String],
) -> Vec<String> {
    let mut visited: BTreeSet<String> = BTreeSet::new();
    let mut ordered: Vec<String> = Vec::new();
    let mut stack: Vec<String> = roots.to_vec();
    while let Some(t) = stack.pop() {
        if !visited.insert(t.clone()) {
            continue;
        }
        ordered.push(t.clone());
        let short = short_type_stem(&t).to_string();
        if let Some(supers) = reg
            .trait_supertraits
            .get(&t)
            .or_else(|| reg.trait_supertraits.get(&short))
        {
            for s in supers {
                if !visited.contains(s) {
                    stack.push(s.clone());
                }
            }
        }
    }
    ordered
}

/// Collects all gates declared on `trait_name.method_name` (including supertraits).
pub(crate) fn lookup_trait_method_gates(
    reg: &ProgramRegistry,
    trait_roots: &[String],
    method_name: &str,
) -> Option<(String, Vec<(String, Span)>)> {
    let chain = expand_trait_hierarchy(reg, trait_roots);
    let mut merged: Vec<(String, Span)> = Vec::new();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut primary_trait: Option<String> = None;
    for t in &chain {
        let short = short_type_stem(t).to_string();
        let reqs_opt = reg
            .trait_method_gates
            .get(&(t.clone(), method_name.to_string()))
            .or_else(|| {
                reg.trait_method_gates
                    .get(&(short.clone(), method_name.to_string()))
            });
        if let Some(reqs) = reqs_opt {
            if primary_trait.is_none() {
                primary_trait = Some(short);
            }
            for (g, sp) in reqs {
                if seen.insert(g.clone()) {
                    merged.push((g.clone(), *sp));
                }
            }
        }
    }
    if merged.is_empty() {
        None
    } else {
        Some((
            format!("{}.{}", primary_trait.unwrap_or_default(), method_name),
            merged,
        ))
    }
}

/// Records `impl Trait for Type` mappings and enforces Liskov contravariance (`E0504`):
/// an `impl` method may NOT require a stricter `@verify.requires_gate(...)` set than the
/// `trait` declares on that method.
pub(crate) fn check_trait_impl_gate_liskov(
    program: &Program,
    reg: &mut ProgramRegistry,
    diags: &mut Vec<Diagnostic>,
) {
    let pkg_of = |fid: u32| -> u32 {
        program.file_packages.get(fid as usize).copied().unwrap_or(0)
    };
    let mut iface_methods: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut inherent_pkg_methods: BTreeMap<(u32, String), BTreeSet<String>> = BTreeMap::new();
    for item in &program.items {
        match item {
            Item::Interface(idecl) => {
                let mnames: Vec<String> = idecl.methods.iter().map(|m| m.name.clone()).collect();
                iface_methods.insert(idecl.name.clone(), mnames.clone());
                iface_methods
                    .entry(short_type_stem(&idecl.name).to_string())
                    .or_insert(mnames);
            }
            Item::Impl(imp) if imp.interface.is_none() => {
                let tn = impl_target_name(&imp.target_ty);
                let pid = pkg_of(imp.span.file_id);
                let entry = inherent_pkg_methods.entry((pid, tn)).or_default();
                for m in &imp.methods {
                    entry.insert(m.name.clone());
                }
            }
            _ => {}
        }
    }
    let mut type_short_counts: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for item in &program.items {
        if let Item::Impl(imp) = item
            && imp.interface.is_some()
        {
            let tn = impl_target_name(&imp.target_ty);
            type_short_counts
                .entry(short_type_stem(&tn).to_string())
                .or_default()
                .insert(tn);
        }
    }
    for item in &program.items {
        let Item::Impl(imp) = item else {
            continue;
        };
        let Some(iface_ty) = &imp.interface else {
            continue;
        };
        let iface_name = impl_target_name(iface_ty);
        let iface_short = short_type_stem(&iface_name).to_string();
        let target_name = impl_target_name(&imp.target_ty);
        let target_short = short_type_stem(&target_name).to_string();

        reg.type_impl_traits
            .entry(target_name.clone())
            .or_default()
            .push(iface_name.clone());
        if target_short != target_name
            && type_short_counts
                .get(&target_short)
                .is_some_and(|s| s.len() == 1)
        {
            reg.type_impl_traits
                .entry(target_short.clone())
                .or_default()
                .push(iface_name.clone());
        }

        let trait_chain = expand_trait_hierarchy(reg, &[iface_name.clone()]);
        let mut check_mnames: BTreeSet<String> =
            imp.methods.iter().map(|m| m.name.clone()).collect();
        let imp_pkg = pkg_of(imp.span.file_id);
        if let Some(inh_set) = inherent_pkg_methods.get(&(imp_pkg, target_name.clone())) {
            for t in &trait_chain {
                let ts = short_type_stem(t).to_string();
                if let Some(mnames) = iface_methods.get(t).or_else(|| iface_methods.get(&ts)) {
                    for mn in mnames {
                        if inh_set.contains(mn) {
                            check_mnames.insert(mn.clone());
                        }
                    }
                }
            }
        }
        for mname in &check_mnames {
            let canon = format!("__m__{}__{}", target_name, mname);
            let Some(impl_reqs) = reg.required_gates.get(&canon) else {
                continue;
            };
            let mut trait_gates: BTreeSet<String> = BTreeSet::new();
            for t in &trait_chain {
                let ts = short_type_stem(t).to_string();
                if let Some(treqs) = reg
                    .trait_method_gates
                    .get(&(t.clone(), mname.clone()))
                    .or_else(|| reg.trait_method_gates.get(&(ts, mname.clone())))
                {
                    for (g, _) in treqs {
                        trait_gates.insert(g.clone());
                    }
                }
            }
            for (gate_canon, attr_span) in impl_reqs {
                if !trait_gates.contains(gate_canon) {
                    diags.push(Diagnostic {
                        code: "E0504".into(),
                        message: format!(
                            "Liskov violation: `impl {} for {}` method `{}` strengthens `@verify.requires_gate({})`, which is not declared on `trait {}`",
                            iface_short,
                            target_short,
                            mname,
                            pretty_fn_name(gate_canon),
                            iface_short
                        ),
                        span: *attr_span,
                        notes: vec![format!(
                            "polymorphic callers via `T: {}` or `dyn {}` only enforce gates declared on `trait {}`; declare `@verify.requires_gate({})` on `{}.{}` or satisfy `{}` internally inside `{}.{}`",
                            iface_short,
                            iface_short,
                            iface_short,
                            pretty_fn_name(gate_canon),
                            iface_short,
                            mname,
                            pretty_fn_name(gate_canon),
                            target_short,
                            mname
                        )],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }
            }
        }
    }
}

/// Resolves `@verify.requires_gate(...)` requirements on polymorphic trait calls:
/// - `dyn Trait` (`TypeExpr::Dyn`),
/// - generic bounded type parameters (`T: Trait`),
/// - inherited default trait methods on concrete types implementing `Trait`.
pub(crate) fn resolve_trait_call_gates(
    reg: &ProgramRegistry,
    hir: &VerifiedHir,
    call_expr: &Expr,
    callee: &Expr,
    type_param_bounds: &BTreeMap<String, Vec<String>>,
    param_tys: &BTreeMap<String, TypeExpr>,
) -> Option<(String, Vec<(String, Span)>)> {
    if !has_any_trait_gates(reg) {
        return None;
    }

    // Extract `(receiver_ty, method_name, resolved_sym)` from HIR first, falling back to
    // syntactic `param.method(...)` lookup if HIR did not record a method call entry.
    let (recv_ty, method_name, has_concrete_sym) = if let Some(mc) = hir.method_calls.get(&call_expr.id) {
        (mc.receiver_ty.clone(), mc.method_name.clone(), mc.resolved_sym.is_some())
    } else if let ExprKind::Field { target, field } = &callee.kind
        && let ExprKind::Ident(v) = &target.kind
        && let Some(pty) = param_tys.get(v)
    {
        (pty.clone(), field.clone(), false)
    } else {
        return None;
    };

    let resolved_recv = reg.resolve_alias_chain_pub(&recv_ty);
    match &resolved_recv {
        TypeExpr::Dyn { interface, .. } => {
            let (disp, gates) =
                lookup_trait_method_gates(reg, &[interface.clone()], &method_name)?;
            Some((format!("dyn {}", disp), gates))
        }
        TypeExpr::Named { name, .. } => {
            if let Some(bounds) = type_param_bounds.get(name)
                && !bounds.is_empty()
            {
                return lookup_trait_method_gates(reg, bounds, &method_name);
            }
            // Inherited default trait method on a concrete type without its own override.
            if !has_concrete_sym {
                let short = short_type_stem(name).to_string();
                if let Some(traits) = reg
                    .type_impl_traits
                    .get(name)
                    .or_else(|| reg.type_impl_traits.get(&short))
                {
                    return lookup_trait_method_gates(reg, traits, &method_name);
                }
            }
            None
        }
        _ => None,
    }
}
