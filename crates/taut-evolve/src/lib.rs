mod lens_laws;
mod lens_meta;
mod policies;
mod sym_eval;

pub use lens_meta::{EvolutionLockEntry, append_evolution_lock, emit_expand_contract_sql};
use lens_laws::*;
use lens_meta::*;
use policies::*;
use sym_eval::*;

use taut_verify::Diagnostic;
use taut_verify::smt::{SmtOutcome, SmtQuery, SmtSort, encode_smt_tdiv};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EvolutionFieldPolicy {
    /// Lens method the clause is attached to (`"up"`, `"down"`, `"reup"`).
    pub method: String,
    /// Optional receiver parameter identifier in `@evolve.allow_loss(recv.field)` / `@evolve.retain(recv.field)`.
    pub receiver: Option<String>,
    /// Dotted field/tuple-index path written in the clause (e.g. `"note"`, `"line.note"`, `"pair.2"`).
    pub field: String,
    /// Path segments after the optional receiver (e.g. `["line", "note"]` or `["pair", "2"]`).
    #[serde(default)]
    pub path: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct EvolutionDecl {
    pub attrs: Vec<Attr>,
    pub entity: String,
    pub from_ver: String,
    pub to_ver: String,
    pub policy: Vec<(String, Expr)>,
    pub archives: Vec<RecordDecl>,
    pub up: Option<FnDecl>,
    pub down: Option<FnDecl>,
    pub retain_fields: Vec<String>,
    pub allow_loss_fields: Vec<String>,
    #[serde(default)]
    pub retain_policies: Vec<EvolutionFieldPolicy>,
    #[serde(default)]
    pub allow_loss_policies: Vec<EvolutionFieldPolicy>,
    pub reup: Option<FnDecl>,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum CompatVerdict {
    HotfixCompatible,
    WideningBackwardSafe,
    NarrowingBreaking,
    DivergentBreaking,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EntityCompatReport {
    pub entity_id: String,
    pub record_name: String,
    pub verdict: CompatVerdict,
    pub upgrade_safe: bool,
    pub downgrade_safe: bool,
    pub counterexample: BTreeMap<String, String>,
    pub residual_domain: Option<String>,
    pub added_optional_fields: Vec<String>,
    pub lens_verified: Option<LensVerification>,
    pub notes: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LensVerification {
    pub entity: String,
    pub from_ver: String,
    pub to_ver: String,
    pub totality_proved: bool,
    pub roundtrip_proved: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reup_proved: Option<bool>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub counterexample: BTreeMap<String, String>,
    pub retained_fields: Vec<String>,
    pub allow_loss_fields: Vec<String>,
    pub details: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EvolutionReport {
    pub v1_receipt_sha256: String,
    pub v2_receipt_sha256: String,
    pub safe_to_release: bool,
    pub entities: Vec<EntityCompatReport>,
    pub capability_checks: Vec<CapabilityCheckResult>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CapabilityCheckResult {
    pub operation: String,
    pub required: Vec<String>,
    pub supported: Vec<String>,
    pub compatible: bool,
}

#[derive(Debug, Clone)]
enum EqImplEntry {
    Method(FnDecl),
    Unsupported(String),
}

#[derive(Clone, Copy)]
struct TypeDefs<'a> {
    pure_fns: &'a BTreeMap<String, FnDecl>,
    aliases: &'a BTreeMap<String, TypeAliasDecl>,
    enums: &'a BTreeMap<String, EnumDecl>,
    records: &'a BTreeMap<String, RecordDecl>,
    archives: &'a BTreeMap<String, RecordDecl>,
    eq_impls: &'a BTreeMap<String, EqImplEntry>,
    eq_trait_types: &'a BTreeSet<String>,
}

/// Compare two program revisions (`v1` deployed basis vs `v2` candidate) using SMT compatibility deduction.
pub fn check_evolution(v1: &Program, v2: &Program) -> EvolutionReport {
    let v1_hash = receipt_hash(v1);
    let v2_hash = receipt_hash(v2);

    // Collect pure-function `@evolve.migration(...)` registrations.
    let (v2_evolutions, migration_fn_names, mut frontend_diags) = collect_attr_migrations(v2);

    // Run the real compiler frontend static checker (`checker.rs`) on `v2` (excluding `@evolve.migration`
    // functions that reference `T@v1` prior to version rewriting) and on each synthesized lens
    // (`up`/`down`/`reup`), so every helper, `impl`, `const`, `record`, and lens body obeys
    // identical E02xx/E03xx/E05xx rules.
    let mut v2_non_mig = v2.clone();
    if !migration_fn_names.is_empty() {
        v2_non_mig
            .items
            .retain(|it| !matches!(it, Item::Fn(f) if migration_fn_names.contains(&f.name)));
    }
    let mut oracle = taut_verify::checker::FrontendTypeOracle::new(&v2_non_mig);
    frontend_diags.extend(oracle.audit_static_diagnostics(&v2_non_mig));
    for ev in v2_evolutions.values() {
        frontend_diags.extend(audit_evolution_block_frontend(v1, &v2_non_mig, ev));
    }

    let v1_pure = collect_pure_fns(v1);
    let v2_pure = collect_pure_fns(v2);
    let v1_aliases = collect_type_aliases(v1);
    let v2_aliases = collect_type_aliases(v2);
    let v1_enums = collect_enums(v1);
    let v2_enums = collect_enums(v2);
    let v1_records = collect_all_records(v1);
    let v2_records = collect_all_records(v2);
    let (v1_eq_impls, v1_eq_trait_types) = collect_eq_impls(v1);
    let (v2_eq_impls, v2_eq_trait_types) = collect_eq_impls(v2);
    let empty_archives = BTreeMap::new();

    let v1_defs = TypeDefs {
        pure_fns: &v1_pure,
        aliases: &v1_aliases,
        enums: &v1_enums,
        records: &v1_records,
        archives: &empty_archives,
        eq_impls: &v1_eq_impls,
        eq_trait_types: &v1_eq_trait_types,
    };
    let v2_defs = TypeDefs {
        pure_fns: &v2_pure,
        aliases: &v2_aliases,
        enums: &v2_enums,
        records: &v2_records,
        archives: &empty_archives,
        eq_impls: &v2_eq_impls,
        eq_trait_types: &v2_eq_trait_types,
    };

    let v1_entities = collect_evolve_records(v1);
    let v2_entities = collect_evolve_records(v2);

    let mut entity_reports = Vec::new();
    let mut all_safe = true;

    for (eid, rec1) in &v1_entities {
        let Some(rec2) = v2_entities.get(eid) else {
            all_safe = false;
            entity_reports.push(EntityCompatReport {
                entity_id: eid.clone(),
                record_name: rec1.name.clone(),
                verdict: CompatVerdict::DivergentBreaking,
                upgrade_safe: false,
                downgrade_safe: false,
                counterexample: BTreeMap::new(),
                residual_domain: Some("entire entity removed".into()),
                added_optional_fields: Vec::new(),
                lens_verified: None,
                notes: vec![format!("entity `{}` removed in candidate v2", eid)],
            });
            continue;
        };

        let report = compare_record_versions(
            eid,
            rec1,
            rec2,
            v1_defs,
            v2_defs,
            v2_evolutions.get(&rec2.name),
        );
        // If an explicit `evolution` lens is declared, release safety ALWAYS requires that lens
        // to verify cleanly (a widening verdict must never mask a broken declared lens).
        let resolved = if let Some(lens) = &report.lens_verified {
            lens.totality_proved && lens.roundtrip_proved && lens.reup_proved.unwrap_or(true)
        } else {
            matches!(
                report.verdict,
                CompatVerdict::HotfixCompatible | CompatVerdict::WideningBackwardSafe
            )
        };
        if !resolved {
            all_safe = false;
        }
        entity_reports.push(report);
    }

    // Check capability subset compatibility (`required(record, op) ⊆ supported(consumer, op)`)
    let capability_checks = check_capabilities(v1, v2);
    if capability_checks.iter().any(|c| !c.compatible) {
        all_safe = false;
    }

    if !frontend_diags.is_empty() {
        all_safe = false;
        let summary_notes: Vec<String> = frontend_diags
            .iter()
            .map(|d| format!("frontend {} (line {}): {}", d.code, d.span.line, d.message))
            .collect();
        if let Some(first_ent) = entity_reports.first_mut() {
            first_ent.notes.extend(summary_notes);
            if let Some(lens) = first_ent.lens_verified.as_mut() {
                lens.totality_proved = false;
                lens.roundtrip_proved = false;
                if lens.reup_proved.is_some() {
                    lens.reup_proved = Some(false);
                }
            }
        } else {
            entity_reports.push(EntityCompatReport {
                entity_id: "<frontend>".into(),
                record_name: "<program>".into(),
                verdict: CompatVerdict::DivergentBreaking,
                upgrade_safe: false,
                downgrade_safe: false,
                counterexample: BTreeMap::new(),
                residual_domain: Some("v2 program failed compiler frontend static checks".into()),
                added_optional_fields: Vec::new(),
                lens_verified: None,
                notes: summary_notes,
            });
        }
    }

    EvolutionReport {
        v1_receipt_sha256: v1_hash,
        v2_receipt_sha256: v2_hash,
        safe_to_release: all_safe,
        entities: entity_reports,
        capability_checks,
    }
}

/// Synthesizes a standard Taut `Program` for an `evolution E: v1 <-> v2` block (mapping V1
/// records to distinct `__evolve_v1_<Name>` records, archives to records, and `up`/`down`/`reup`
/// to regular `Item::Fn`s) and runs the real compiler frontend (`checker.rs`) on the lens bodies.
fn audit_evolution_block_frontend(
    v1: &Program,
    v2: &Program,
    ev: &EvolutionDecl,
) -> Vec<taut_verify::Diagnostic> {
    let v1_records = collect_all_records(v1);
    let v2_records = collect_all_records(v2);
    let v1_enums = collect_enums(v1);
    let v2_enums = collect_enums(v2);
    let v1_prefix = "__evolve_v1_";
    let from_ver = ev.from_ver.as_str();
    let to_ver = ev.to_ver.as_str();

    fn rewrite_ty(
        ty: &TypeExpr,
        from_ver: &str,
        to_ver: &str,
        v1_prefix: &str,
        v1_records: &BTreeMap<String, RecordDecl>,
        v2_records: &BTreeMap<String, RecordDecl>,
        v1_enums: &BTreeMap<String, EnumDecl>,
        v2_enums: &BTreeMap<String, EnumDecl>,
        in_v1_scope: bool,
    ) -> TypeExpr {
        match ty {
            TypeExpr::Named {
                name,
                version,
                args,
                span,
            } => {
                let new_args = args
                    .iter()
                    .map(|a| {
                        rewrite_ty(
                            a,
                            from_ver,
                            to_ver,
                            v1_prefix,
                            v1_records,
                            v2_records,
                            v1_enums,
                            v2_enums,
                            in_v1_scope,
                        )
                    })
                    .collect();
                let new_name = match version.as_deref() {
                    Some(v) if v == from_ver && v1_records.contains_key(name) => {
                        format!("{v1_prefix}{name}")
                    }
                    Some(v) if v == to_ver => name.clone(),
                    None if in_v1_scope
                        && v1_records.contains_key(name)
                        && (!v2_records.contains_key(name)
                            || v1_records[name].fields != v2_records[name].fields) =>
                    {
                        format!("{v1_prefix}{name}")
                    }
                    _ => name.clone(),
                };
                TypeExpr::Named {
                    name: new_name,
                    version: None,
                    args: new_args,
                    span: *span,
                }
            }
            TypeExpr::Tuple(es, sp) => TypeExpr::Tuple(
                es.iter()
                    .map(|e| {
                        rewrite_ty(
                            e,
                            from_ver,
                            to_ver,
                            v1_prefix,
                            v1_records,
                            v2_records,
                            v1_enums,
                            v2_enums,
                            in_v1_scope,
                        )
                    })
                    .collect(),
                *sp,
            ),
            TypeExpr::Array { elem, len, span } => TypeExpr::Array {
                elem: Box::new(rewrite_ty(
                    elem,
                    from_ver,
                    to_ver,
                    v1_prefix,
                    v1_records,
                    v2_records,
                    v1_enums,
                    v2_enums,
                    in_v1_scope,
                )),
                len: *len,
                span: *span,
            },
            other => other.clone(),
        }
    }

    fn rewrite_expr(
        expr: &Expr,
        from_ver: &str,
        to_ver: &str,
        v1_prefix: &str,
        v1_records: &BTreeMap<String, RecordDecl>,
        v2_records: &BTreeMap<String, RecordDecl>,
        v1_enums: &BTreeMap<String, EnumDecl>,
        v2_enums: &BTreeMap<String, EnumDecl>,
        allow_v1_unver: bool,
    ) -> Expr {
        let rw_e = |e: &Expr| {
            rewrite_expr(
                e,
                from_ver,
                to_ver,
                v1_prefix,
                v1_records,
                v2_records,
                v1_enums,
                v2_enums,
                allow_v1_unver,
            )
        };
        let rw_t = |t: &TypeExpr| {
            rewrite_ty(
                t,
                from_ver,
                to_ver,
                v1_prefix,
                v1_records,
                v2_records,
                v1_enums,
                v2_enums,
                false,
            )
        };
        let kind = match &expr.kind {
            ExprKind::RecordLit {
                name,
                version,
                fields,
            } => {
                let new_fields: Vec<(String, Expr)> =
                    fields.iter().map(|(k, v)| (k.clone(), rw_e(v))).collect();
                let new_name = match version.as_deref() {
                    Some(v) if v == from_ver && v1_records.contains_key(name) => {
                        format!("{v1_prefix}{name}")
                    }
                    Some(v) if v == to_ver => name.clone(),
                    None if allow_v1_unver => {
                        let matches_v2 = v2_records.get(name).is_some_and(|r| {
                            r.fields.len() == fields.len()
                                && r.fields
                                    .iter()
                                    .all(|f| fields.iter().any(|(fnm, _)| fnm == &f.name))
                        });
                        if !matches_v2 && v1_records.contains_key(name) {
                            format!("{v1_prefix}{name}")
                        } else {
                            name.clone()
                        }
                    }
                    _ => name.clone(),
                };
                ExprKind::RecordLit {
                    name: new_name,
                    version: None,
                    fields: new_fields,
                }
            }
            ExprKind::Tuple(es) => ExprKind::Tuple(es.iter().map(rw_e).collect()),
            ExprKind::TupleIndex { target, index } => ExprKind::TupleIndex {
                target: Box::new(rw_e(target)),
                index: *index,
            },
            ExprKind::Field { target, field } => ExprKind::Field {
                target: Box::new(rw_e(target)),
                field: field.clone(),
            },
            ExprKind::Unary { op, expr: inner } => ExprKind::Unary {
                op: *op,
                expr: Box::new(rw_e(inner)),
            },
            ExprKind::Binary { op, left, right } => ExprKind::Binary {
                op: *op,
                left: Box::new(rw_e(left)),
                right: Box::new(rw_e(right)),
            },
            ExprKind::Cast { expr: inner, ty } => ExprKind::Cast {
                expr: Box::new(rw_e(inner)),
                ty: rw_t(ty),
            },
            ExprKind::Call { callee, args } => ExprKind::Call {
                callee: Box::new(rw_e(callee)),
                args: args
                    .iter()
                    .map(|a| CallArg {
                        name: a.name.clone(),
                        value: rw_e(&a.value),
                    })
                    .collect(),
            },
            ExprKind::Block(b) => ExprKind::Block(rewrite_block(
                b,
                from_ver,
                to_ver,
                v1_prefix,
                v1_records,
                v2_records,
                v1_enums,
                v2_enums,
                allow_v1_unver,
            )),
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => ExprKind::If {
                cond: Box::new(rw_e(cond)),
                then_block: rewrite_block(
                    then_block,
                    from_ver,
                    to_ver,
                    v1_prefix,
                    v1_records,
                    v2_records,
                    v1_enums,
                    v2_enums,
                    allow_v1_unver,
                ),
                else_branch: else_branch.as_deref().map(|eb| Box::new(rw_e(eb))),
            },
            ExprKind::Match { scrutinee, arms } => ExprKind::Match {
                scrutinee: Box::new(rw_e(scrutinee)),
                arms: arms
                    .iter()
                    .map(|arm| MatchArm {
                        patterns: arm.patterns.clone(),
                        guard: arm.guard.as_ref().map(rw_e),
                        body: rw_e(&arm.body),
                        span: arm.span,
                    })
                    .collect(),
            },
            other => other.clone(),
        };
        Expr {
            kind,
            span: expr.span,
         id: Default::default() }
    }

    #[allow(clippy::too_many_arguments)]
    fn rewrite_block(
        blk: &Block,
        from_ver: &str,
        to_ver: &str,
        v1_prefix: &str,
        v1_records: &BTreeMap<String, RecordDecl>,
        v2_records: &BTreeMap<String, RecordDecl>,
        v1_enums: &BTreeMap<String, EnumDecl>,
        v2_enums: &BTreeMap<String, EnumDecl>,
        allow_v1_unver: bool,
    ) -> Block {
        let stmts = blk
            .stmts
            .iter()
            .map(|s| match s {
                Stmt::Let {
                    name,
                    ty,
                    value,
                    is_mut,
                    span,
                } => Stmt::Let {
                    name: name.clone(),
                    ty: ty.as_ref().map(|t| {
                        rewrite_ty(
                            t,
                            from_ver,
                            to_ver,
                            v1_prefix,
                            v1_records,
                            v2_records,
                            v1_enums,
                            v2_enums,
                            false,
                        )
                    }),
                    value: rewrite_expr(
                        value,
                        from_ver,
                        to_ver,
                        v1_prefix,
                        v1_records,
                        v2_records,
                        v1_enums,
                        v2_enums,
                        allow_v1_unver,
                    ),
                    is_mut: *is_mut,
                    span: *span,
                },
                Stmt::LetTuple {
                    names,
                    ty,
                    value,
                    is_mut,
                    span,
                } => Stmt::LetTuple {
                    names: names.clone(),
                    ty: ty.as_ref().map(|t| {
                        rewrite_ty(
                            t,
                            from_ver,
                            to_ver,
                            v1_prefix,
                            v1_records,
                            v2_records,
                            v1_enums,
                            v2_enums,
                            false,
                        )
                    }),
                    value: rewrite_expr(
                        value,
                        from_ver,
                        to_ver,
                        v1_prefix,
                        v1_records,
                        v2_records,
                        v1_enums,
                        v2_enums,
                        allow_v1_unver,
                    ),
                    is_mut: *is_mut,
                    span: *span,
                },
                other => other.clone(),
            })
            .collect();
        let tail = blk.tail.as_deref().map(|t| {
            Box::new(rewrite_expr(
                t,
                from_ver,
                to_ver,
                v1_prefix,
                v1_records,
                v2_records,
                v1_enums,
                v2_enums,
                allow_v1_unver,
            ))
        });
        Block {
            stmts,
            tail,
            span: blk.span,
        }
    }

    let mut lens_raw_names: BTreeSet<&str> = BTreeSet::new();
    if let Some(f) = &ev.up {
        lens_raw_names.insert(f.name.as_str());
    }
    if let Some(f) = &ev.down {
        lens_raw_names.insert(f.name.as_str());
    }
    if let Some(f) = &ev.reup {
        lens_raw_names.insert(f.name.as_str());
    }
    let mut items: Vec<Item> = v2
        .items
        .iter()
        .filter(|it| {
            !matches!(
                it,
                Item::Fn(f)
                    if lens_raw_names.contains(f.name.as_str())
                        || f.attrs.iter().any(|a| a.name == "evolve.migration")
            )
        })
        .cloned()
        .collect();
    // For evolved enums whose variant sets differ between V1 and V2, merge V1's variants into
    // the synthetic enum declaration so `up`/`down` can construct/match both V1 and V2 variants
    // without false E0201/E0205 errors (version-exact exhaustiveness is proved by Z3 in `eval_match`).
    let mut evolved_enum_names: BTreeSet<String> = BTreeSet::new();
    for (ename, edecl) in &v1_enums {
        if let Some(v2_ed) = v2_enums.get(ename) {
            if v2_ed.variants != edecl.variants {
                evolved_enum_names.insert(ename.clone());
                for it in &mut items {
                    if let Item::Enum(e) = it {
                        if &e.name == ename {
                            for v in &edecl.variants {
                                if !e.variants.iter().any(|ev| ev.name == v.name) {
                                    e.variants.push(v.clone());
                                }
                            }
                        }
                    }
                }
            }
        } else {
            evolved_enum_names.insert(ename.clone());
            items.push(Item::Enum(edecl.clone()));
        }
    }
    for (rname, rdecl) in &v1_records {
        let mut r = rdecl.clone();
        r.name = format!("{v1_prefix}{rname}");
        for f in &mut r.fields {
            f.ty = rewrite_ty(
                &f.ty,
                from_ver,
                to_ver,
                v1_prefix,
                &v1_records,
                &v2_records,
                &v1_enums,
                &v2_enums,
                true,
            );
        }
        items.push(Item::Record(r));
    }
    // Add archive records scoped to this evolution (avoiding clobbering existing top-level records).
    let existing_rec_names: BTreeSet<String> = v2_records.keys().cloned().collect();
    for arch in &ev.archives {
        if !existing_rec_names.contains(&arch.name) {
            items.push(Item::Record(arch.clone()));
        }
    }
    let mut lens_fns = Vec::new();
    for (label, f_opt, allow_v1_unver) in [
        ("up", &ev.up, false),
        ("down", &ev.down, true),
        ("reup", &ev.reup, false),
    ] {
        if let Some(f) = f_opt {
            let mut rf = f.clone();
            rf.name = format!("__evolve_lens_{}_{}", ev.entity, label);
            for p in &mut rf.params {
                p.ty = rewrite_ty(
                    &p.ty,
                    from_ver,
                    to_ver,
                    v1_prefix,
                    &v1_records,
                    &v2_records,
                    &v1_enums,
                    &v2_enums,
                    false,
                );
            }
            rf.ret_ty = rf.ret_ty.as_ref().map(|t| {
                rewrite_ty(
                    t,
                    from_ver,
                    to_ver,
                    v1_prefix,
                    &v1_records,
                    &v2_records,
                    &v1_enums,
                    &v2_enums,
                    false,
                )
            });
            rf.body = rewrite_block(
                &rf.body,
                from_ver,
                to_ver,
                v1_prefix,
                &v1_records,
                &v2_records,
                &v1_enums,
                &v2_enums,
                allow_v1_unver,
            );
            lens_fns.push(rf);
        }
    }
    if lens_fns.is_empty() {
        return Vec::new();
    }
    for lf in lens_fns {
        items.push(Item::Fn(lf));
    }
    let mut synth = v2.clone();
    synth.items = items;
    let mut oracle = taut_verify::checker::FrontendTypeOracle::new(&synth);
    // Only report diagnostics originating inside the synthesized lens functions (`up`/`down`/`reup`),
    // since top-level V2 items were already audited directly on `v2`.
    let lens_spans: Vec<Span> = [&ev.up, &ev.down, &ev.reup]
        .iter()
        .filter_map(|o| o.as_ref().map(|f| f.span))
        .collect();
    oracle
        .audit_static_diagnostics(&synth)
        .into_iter()
        .filter(|d| {
            // Version-exact exhaustiveness for evolved enums is verified by Z3 in `eval_match`.
            if d.code == "E0301"
                && evolved_enum_names
                    .iter()
                    .any(|en| d.message.contains(&format!("`{en}`")))
            {
                return false;
            }
            lens_spans.iter().any(|sp| {
                d.span.file_id == sp.file_id
                    && d.span.start >= sp.start
                    && d.span.end <= sp.end
            })
        })
        .collect()
}

/// Verifies ordinary `pure fn` migration functions (`upgrade`, `downgrade`, optional `reup`)
/// between two record definitions in `program` using the exact same Z3 symbolic verifier used
/// for `evolution` blocks (ADR-0002).
#[allow(clippy::too_many_arguments)]
pub fn verify_pure_migration_fns(
    program: &Program,
    v1_record_name: &str,
    v2_record_name: &str,
    up_fn_name: &str,
    down_fn_name: &str,
    reup_fn_name: Option<&str>,
    retain_fields: &[String],
    allow_loss_fields: &[String],
) -> Result<LensVerification, String> {
    let mut oracle = taut_verify::checker::FrontendTypeOracle::new(program);
    let frontend_diags = oracle.audit_static_diagnostics(program);
    if !frontend_diags.is_empty() {
        let msgs: Vec<String> = frontend_diags
            .iter()
            .map(|d| format!("{} (line {}): {}", d.code, d.span.line, d.message))
            .collect();
        return Err(format!(
            "migration program failed compiler frontend static checks: {}",
            msgs.join("; ")
        ));
    }
    let records = collect_all_records(program);
    let rec1 = records
        .get(v1_record_name)
        .ok_or_else(|| format!("v1 record `{}` not found", v1_record_name))?;
    let rec2 = records
        .get(v2_record_name)
        .ok_or_else(|| format!("v2 record `{}` not found", v2_record_name))?;
    let pure_fns = collect_pure_fns(program);
    let up_fn = pure_fns
        .get(up_fn_name)
        .ok_or_else(|| format!("pure fn `{}` not found", up_fn_name))?;
    let down_fn = pure_fns
        .get(down_fn_name)
        .ok_or_else(|| format!("pure fn `{}` not found", down_fn_name))?;
    let reup_fn = match reup_fn_name {
        Some(nm) => Some(
            pure_fns
                .get(nm)
                .ok_or_else(|| format!("pure fn `{}` not found", nm))?,
        ),
        None => None,
    };
    let aliases = collect_type_aliases(program);
    let enums = collect_enums(program);
    let (eq_impls, eq_trait_types) = collect_eq_impls(program);
    let empty_archives = BTreeMap::new();
    let defs = TypeDefs {
        pure_fns: &pure_fns,
        aliases: &aliases,
        enums: &enums,
        records: &records,
        archives: &empty_archives,
        eq_impls: &eq_impls,
        eq_trait_types: &eq_trait_types,
    };

    // Resolve slot-bound policies and validate exact function signatures before running the solver.
    let policies = resolve_field_policies(
        rec1,
        rec2,
        defs,
        defs,
        up_fn,
        Some(down_fn),
        retain_fields,
        allow_loss_fields,
        None,
        None,
    )?;
    validate_lens_signatures(
        rec1,
        rec2,
        None,
        None,
        up_fn,
        down_fn,
        reup_fn,
        &policies,
    )?;

    let f1_map = index_fields_by_identity(rec1);
    let f2_map = index_fields_by_identity(rec2);
    let added_fields: Vec<String> = f2_map
        .iter()
        .filter(|(slot, _)| !f1_map.contains_key(*slot))
        .map(|(_, f2)| f2.name.clone())
        .collect();

    Ok(verify_lens_core(
        v2_record_name,
        v1_record_name,
        v2_record_name,
        None,
        None,
        rec1,
        rec2,
        defs,
        defs,
        &[],
        Some(up_fn),
        Some(down_fn),
        reup_fn,
        retain_fields,
        allow_loss_fields,
        None,
        None,
        &added_fields,
    ))
}

fn types_equal_exact(a: &TypeExpr, b: &TypeExpr) -> bool {
    match (a, b) {
        (
            TypeExpr::Named {
                name: na,
                version: va,
                args: aa,
                ..
            },
            TypeExpr::Named {
                name: nb,
                version: vb,
                args: ab,
                ..
            },
        ) => {
            let same_name = if na == nb {
                true
            } else if aa.is_empty() && ab.is_empty() && va.is_none() && vb.is_none() {
                matches!(
                    (ScalarKind::from_name(na), ScalarKind::from_name(nb)),
                    (Some(ka), Some(kb)) if ka == kb
                )
            } else {
                false
            };
            same_name
                && va == vb
                && aa.len() == ab.len()
                && aa.iter().zip(ab.iter()).all(|(x, y)| types_equal_exact(x, y))
        }
        (TypeExpr::Tuple(aa, _), TypeExpr::Tuple(ab, _)) => {
            aa.len() == ab.len() && aa.iter().zip(ab.iter()).all(|(x, y)| types_equal_exact(x, y))
        }
        (
            TypeExpr::Array {
                elem: ea, len: la, ..
            },
            TypeExpr::Array {
                elem: eb, len: lb, ..
            },
        ) => la == lb && types_equal_exact(ea, eb),
        (
            TypeExpr::Dyn {
                interface: ia,
                args: aa,
                ..
            },
            TypeExpr::Dyn {
                interface: ib,
                args: ab,
                ..
            },
        ) => {
            ia == ib
                && aa.len() == ab.len()
                && aa.iter().zip(ab.iter()).all(|(x, y)| types_equal_exact(x, y))
        }
        (
            TypeExpr::Fn {
                params: pa,
                ret: ra,
                ..
            },
            TypeExpr::Fn {
                params: pb,
                ret: rb,
                ..
            },
        ) => {
            pa.len() == pb.len()
                && pa.iter().zip(pb.iter()).all(|(x, y)| types_equal_exact(x, y))
                && match (ra, rb) {
                    (Some(x), Some(y)) => types_equal_exact(x, y),
                    (None, None) => true,
                    _ => false,
                }
        }
        _ => false,
    }
}

fn expect_record_type(
    ty: &TypeExpr,
    rec_name: &str,
    expected_ver: Option<&str>,
    role: &str,
) -> Result<(), String> {
    let TypeExpr::Named {
        name,
        version,
        args,
        ..
    } = ty
    else {
        return Err(format!(
            "{role}: expected record type `{rec_name}`, found `{}`",
            ty.display_name()
        ));
    };
    if !args.is_empty() || name != rec_name {
        return Err(format!(
            "{role}: expected record type `{rec_name}`, found `{}`",
            ty.display_name()
        ));
    }
    if let (Some(found_ver), Some(want_ver)) = (version.as_deref(), expected_ver) {
        if found_ver != want_ver {
            return Err(format!(
                "{role}: expected `{rec_name}@{want_ver}`, found `{rec_name}@{found_ver}`"
            ));
        }
    }
    Ok(())
}

fn extract_up_return_types<'a>(
    ret_ty: &'a TypeExpr,
    rec2_name: &str,
    v2_ver: Option<&str>,
    role: &str,
) -> Result<Option<&'a TypeExpr>, String> {
    if let TypeExpr::Tuple(elems, _) = ret_ty {
        if elems.len() != 2 {
            return Err(format!(
                "{role}: expected `{rec2_name}` or `({rec2_name}, Archive)`, found `{}`",
                ret_ty.display_name()
            ));
        }
        expect_record_type(&elems[0], rec2_name, v2_ver, role)?;
        Ok(Some(&elems[1]))
    } else {
        expect_record_type(ret_ty, rec2_name, v2_ver, role)?;
        Ok(None)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ScalarSort {
    Int(ScalarKind),
    Text,
    Bool,
}

impl ScalarSort {
    fn to_smt(self) -> SmtSort {
        match self {
            ScalarSort::Int(_) | ScalarSort::Text => SmtSort::Int,
            ScalarSort::Bool => SmtSort::Bool,
        }
    }
}

fn field_scalar_sort(
    ty: &TypeExpr,
    aliases: &BTreeMap<String, TypeAliasDecl>,
) -> Result<ScalarSort, String> {
    let base = resolve_alias_base(ty, aliases)?;
    let TypeExpr::Named { name, args, .. } = base else {
        return Err(format!(
            "unmodeled scalar type `{}` in evolution verifier",
            ty.display_name()
        ));
    };
    if !args.is_empty() {
        return Err(format!(
            "unmodeled generic scalar type `{}` in evolution verifier",
            ty.display_name()
        ));
    }
    if name == "Bool" {
        Ok(ScalarSort::Bool)
    } else if let Some(k) = ScalarKind::from_name(name).filter(|k| k.is_int()) {
        Ok(ScalarSort::Int(k))
    } else if name == "Text" {
        Ok(ScalarSort::Text)
    } else if ScalarKind::from_name(name).is_some_and(|k| k.is_float()) {
        Err(format!(
            "floating-point field type `{}` is not yet supported in evolution lens SMT",
            name
        ))
    } else {
        Err(format!(
            "unmodeled type `{}` in evolution verifier",
            ty.display_name()
        ))
    }
}

fn resolve_alias_base<'a>(
    ty: &'a TypeExpr,
    aliases: &'a BTreeMap<String, TypeAliasDecl>,
) -> Result<&'a TypeExpr, String> {
    let mut cur = ty;
    let mut seen = BTreeSet::new();
    while let TypeExpr::Named { name, args, .. } = cur {
        if let Some(ta) = aliases.get(name) {
            if !args.is_empty() {
                return Err(format!(
                    "generic type alias `{}` is not supported in evolution verifier",
                    cur.display_name()
                ));
            }
            if !seen.insert(name.as_str()) {
                return Err(format!("recursive type alias `{}`", name));
            }
            cur = &ta.base;
        } else {
            break;
        }
    }
    Ok(cur)
}

// A leading 1 byte makes this encoding injective, including for strings starting with NUL.
fn text_term(text: &str) -> String {
    text.bytes()
        .fold("1".to_owned(), |n, byte| format!("(+ (* {n} 256) {byte})"))
}

fn int_domain(kind: ScalarKind, term: &str) -> String {
    let lo = kind.min_i128().expect("integer kind");
    let hi = kind.max_i128().expect("integer kind");
    let lo = if lo < 0 {
        format!("(- {})", -lo)
    } else {
        lo.to_string()
    };
    format!("(and (<= {lo} {term}) (<= {term} {hi}))")
}

fn is_option_type(ty: &TypeExpr) -> bool {
    matches!(ty, TypeExpr::Named { name, args, .. } if name == "Option" && args.len() == 1)
}

fn option_inner_type(ty: &TypeExpr) -> Option<&TypeExpr> {
    match ty {
        TypeExpr::Named { name, args, .. } if name == "Option" && args.len() == 1 => Some(&args[0]),
        _ => None,
    }
}

fn result_inner_types(ty: &TypeExpr) -> Option<(&TypeExpr, &TypeExpr)> {
    match ty {
        TypeExpr::Named { name, args, .. } if name == "Result" && args.len() == 2 => {
            Some((&args[0], &args[1]))
        }
        _ => None,
    }
}

/// Checks whether two field types from V1 and V2 share a compatible structural carrier
/// so they can be compared directly on a union symbolic domain without a lens.
///
/// Refinements (type aliases, enum variant additions/deletions) are intentionally allowed
/// here so Z3 can distinguish `HotfixCompatible`, `WideningBackwardSafe`, and `NarrowingBreaking`
/// with concrete counterexamples (e.g. deleted enum variant `Legacy`).
/// Machine integer width changes (`Int64` vs `Int8`), distinct scalar sorts, nested record field
/// additions/removals, or mismatched shared enum variant payload shapes are rejected as breaking.
fn types_structurally_compatible(
    ty1: &TypeExpr,
    v1_defs: TypeDefs<'_>,
    ty2: &TypeExpr,
    v2_defs: TypeDefs<'_>,
    allow_int_width_diff: bool,
    visiting: &mut BTreeSet<(String, String)>,
) -> bool {
    let Ok(b1) = resolve_alias_base(ty1, v1_defs.aliases) else {
        return false;
    };
    let Ok(b2) = resolve_alias_base(ty2, v2_defs.aliases) else {
        return false;
    };
    match (b1, b2) {
        (TypeExpr::Tuple(a, _), TypeExpr::Tuple(b, _)) => {
            a.len() == b.len()
                && a.iter().zip(b.iter()).all(|(x, y)| {
                    types_structurally_compatible(
                        x,
                        v1_defs,
                        y,
                        v2_defs,
                        allow_int_width_diff,
                        visiting,
                    )
                })
        }
        (
            TypeExpr::Named {
                name: n1, args: a1, ..
            },
            TypeExpr::Named {
                name: n2, args: a2, ..
            },
        ) => {
            if n1 == "Option" && n2 == "Option" && a1.len() == 1 && a2.len() == 1 {
                return types_structurally_compatible(
                    &a1[0],
                    v1_defs,
                    &a2[0],
                    v2_defs,
                    allow_int_width_diff,
                    visiting,
                );
            }
            if n1 == "Result" && n2 == "Result" && a1.len() == 2 && a2.len() == 2 {
                return types_structurally_compatible(
                    &a1[0],
                    v1_defs,
                    &a2[0],
                    v2_defs,
                    allow_int_width_diff,
                    visiting,
                ) && types_structurally_compatible(
                    &a1[1],
                    v1_defs,
                    &a2[1],
                    v2_defs,
                    allow_int_width_diff,
                    visiting,
                );
            }
            if !a1.is_empty() || !a2.is_empty() {
                return false;
            }
            if n1 == "Bool" && n2 == "Bool" {
                return true;
            }
            if n1 == "Text" && n2 == "Text" {
                return true;
            }
            if let (Some(k1), Some(k2)) = (ScalarKind::from_name(n1), ScalarKind::from_name(n2)) {
                return k1.is_int() && k2.is_int() && (allow_int_width_diff || k1 == k2);
            }
            if n1 != n2 {
                return false;
            }
            let key = (n1.clone(), n2.clone());
            if !visiting.insert(key.clone()) {
                return false;
            }
            let ok = if let (Some(e1), Some(e2)) = (v1_defs.enums.get(n1), v2_defs.enums.get(n2)) {
                let v2_variants: BTreeMap<&str, _> =
                    e2.variants.iter().map(|v| (v.name.as_str(), v)).collect();
                e1.variants.iter().all(|v1| match v2_variants.get(v1.name.as_str()) {
                    None => true,
                    Some(v2) => {
                        v1.fields.len() == v2.fields.len()
                            && v1.fields.iter().zip(v2.fields.iter()).all(|(f1, f2)| {
                                types_structurally_compatible(
                                    &f1.ty,
                                    v1_defs,
                                    &f2.ty,
                                    v2_defs,
                                    allow_int_width_diff,
                                    visiting,
                                )
                            })
                    }
                })
            } else if let (Some(r1), Some(r2)) = (v1_defs.records.get(n1), v2_defs.records.get(n2))
            {
                let f1_map = index_fields_by_identity(r1);
                let f2_map = index_fields_by_identity(r2);
                f1_map.len() == f2_map.len()
                    && f1_map.iter().all(|(slot, f1)| {
                        f2_map.get(slot).is_some_and(|f2| {
                            types_structurally_compatible(
                                &f1.ty,
                                v1_defs,
                                &f2.ty,
                                v2_defs,
                                allow_int_width_diff,
                                visiting,
                            )
                        })
                    })
            } else {
                false
            };
            visiting.remove(&key);
            ok
        }
        _ => false,
    }
}

/// Recursively validates that every record and enum variant reachable from `rec` under `defs`
/// has unique stable field identity slots (`@evolve.field(N)` / `@evolve.from` / field name).
/// Runs up front before any compatibility or lens SMT query so duplicate nested slots can never
/// silently overwrite each other in `index_fields_by_identity`.
fn validate_schema_slot_uniqueness(
    rec: &RecordDecl,
    defs: TypeDefs<'_>,
    label: &str,
) -> Result<(), String> {
    let mut visiting_records = BTreeSet::new();
    let mut visiting_enums = BTreeSet::new();
    validate_record_slots_inner(rec, defs, label, &mut visiting_records, &mut visiting_enums)
}

fn validate_record_slots_inner(
    rec: &RecordDecl,
    defs: TypeDefs<'_>,
    label: &str,
    visiting_records: &mut BTreeSet<String>,
    visiting_enums: &mut BTreeSet<String>,
) -> Result<(), String> {
    let mut seen = BTreeMap::<String, &str>::new();
    for f in &rec.fields {
        let slot = field_identity_key(f);
        if let Some(prev) = seen.insert(slot.clone(), f.name.as_str()) {
            return Err(format!(
                "{label} record `{}` has duplicate stable field identity `{slot}` on `{prev}` and `{}`",
                rec.name, f.name
            ));
        }
    }
    let empty_archives = BTreeMap::new();
    let top_defs = TypeDefs {
        archives: &empty_archives,
        ..defs
    };
    for f in &rec.fields {
        validate_type_slots_inner(&f.ty, top_defs, label, visiting_records, visiting_enums)?;
    }
    Ok(())
}

fn validate_type_slots_inner(
    ty: &TypeExpr,
    defs: TypeDefs<'_>,
    label: &str,
    visiting_records: &mut BTreeSet<String>,
    visiting_enums: &mut BTreeSet<String>,
) -> Result<(), String> {
    let Ok(base) = resolve_alias_base(ty, defs.aliases) else {
        return Ok(());
    };
    match base {
        TypeExpr::Tuple(elems, _) => {
            for e in elems {
                validate_type_slots_inner(e, defs, label, visiting_records, visiting_enums)?;
            }
        }
        TypeExpr::Array { elem, .. } => {
            validate_type_slots_inner(elem, defs, label, visiting_records, visiting_enums)?;
        }
        TypeExpr::Named { args, .. } if !args.is_empty() => {
            for a in args {
                validate_type_slots_inner(a, defs, label, visiting_records, visiting_enums)?;
            }
        }
        TypeExpr::Named { name, args, .. } if args.is_empty() => {
            if let Some(sub_rec) = defs.records.get(name) {
                if visiting_records.insert(name.clone()) {
                    let res = validate_record_slots_inner(
                        sub_rec,
                        defs,
                        label,
                        visiting_records,
                        visiting_enums,
                    );
                    visiting_records.remove(name);
                    res?;
                }
            } else if let Some(ed) = defs.enums.get(name) {
                if visiting_enums.insert(name.clone()) {
                    let res = (|| -> Result<(), String> {
                        for v in &ed.variants {
                            let mut seen = BTreeMap::<String, &str>::new();
                            for pf in &v.fields {
                                let slot = field_identity_key(pf);
                                if let Some(prev) = seen.insert(slot.clone(), pf.name.as_str()) {
                                    return Err(format!(
                                        "{label} enum variant `{}.{}` has duplicate stable field identity `{slot}` on `{prev}` and `{}`",
                                        ed.name, v.name, pf.name
                                    ));
                                }
                            }
                            for pf in &v.fields {
                                validate_type_slots_inner(
                                    &pf.ty,
                                    defs,
                                    label,
                                    visiting_records,
                                    visiting_enums,
                                )?;
                            }
                        }
                        Ok(())
                    })();
                    visiting_enums.remove(name);
                    res?;
                }
            }
        }
        _ => {}
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn compare_record_versions(
    eid: &str,
    rec1: &RecordDecl,
    rec2: &RecordDecl,
    v1_defs: TypeDefs<'_>,
    v2_defs: TypeDefs<'_>,
    evo_lens: Option<&EvolutionDecl>,
) -> EntityCompatReport {
    let mut breaking_schema_changes = Vec::new();
    let mut notes = Vec::new();
    if let Err(msg) = validate_schema_slot_uniqueness(rec1, v1_defs, "V1") {
        breaking_schema_changes.push(msg.clone());
        notes.push(format!("Schema slot check FAILED: {msg}"));
    }
    if let Err(msg) = validate_schema_slot_uniqueness(rec2, v2_defs, "V2") {
        breaking_schema_changes.push(msg.clone());
        notes.push(format!("Schema slot check FAILED: {msg}"));
    }
    let f1_map = index_fields_by_identity(rec1);
    let f2_map = index_fields_by_identity(rec2);

    let mut added_optional = Vec::new();
    let mut added_all = Vec::new();

    for (slot, f2) in &f2_map {
        if !f1_map.contains_key(slot) {
            added_all.push(f2.name.clone());
            let f2_is_option = resolve_alias_base(&f2.ty, v2_defs.aliases)
                .map(is_option_type)
                .unwrap_or(false);
            if f2.default.is_some() || f2_is_option {
                added_optional.push(f2.name.clone());
                notes.push(format!(
                    "field `{}` added with default/Option: backward-compatible, mark `retain_on_downgrade`",
                    f2.name
                ));
            } else {
                breaking_schema_changes.push(format!(
                    "field `{}` added as required without default",
                    f2.name
                ));
                notes.push(format!(
                    "field `{}` added as required without default: breaking upgrade (requires evolution lens)",
                    f2.name
                ));
            }
        }
    }

    for (slot, f1) in &f1_map {
        match f2_map.get(slot) {
            None => {
                breaking_schema_changes.push(format!("field `{}` removed in v2", f1.name));
                notes.push(format!(
                    "field `{}` removed in v2: breaking schema change (requires evolution lens)",
                    f1.name
                ));
            }
            Some(f2) => {
                if !types_structurally_compatible(
                    &f1.ty,
                    v1_defs,
                    &f2.ty,
                    v2_defs,
                    false,
                    &mut BTreeSet::new(),
                ) {
                    breaking_schema_changes.push(format!(
                        "field `{}` changed type from `{}` to `{}`",
                        f1.name,
                        f1.ty.display_name(),
                        f2.ty.display_name()
                    ));
                    notes.push(format!(
                        "field `{}` changed type from `{}` to `{}` between versions: requires verified `evolution` lens",
                        f1.name,
                        f1.ty.display_name(),
                        f2.ty.display_name()
                    ));
                }
            }
        }
    }

    let (upgrade_safe, downgrade_safe, counterexample, residual_domain, verdict) =
        if !breaking_schema_changes.is_empty() {
            (
                false,
                false,
                BTreeMap::new(),
                Some(breaking_schema_changes.join("; ")),
                CompatVerdict::DivergentBreaking,
            )
        } else {
            let mut cmp_eval = LensEval::new(v1_defs, v2_defs, None, None);
            let build_res = (|| -> Result<_, String> {
                let mut v1_fields = BTreeMap::new();
                let mut v2_fields = BTreeMap::new();
                let mut v2_up_fields = BTreeMap::new();

                for (slot, f1) in &f1_map {
                    let f2 = f2_map
                        .get(slot)
                        .ok_or_else(|| format!("missing field `{}` in v2", f1.name))?;
                    let (sym1, sym2) = cmp_eval.fresh_sym_for_union_type(
                        &f1.ty, v1_defs, &f2.ty, v2_defs,
                    )?;
                    v1_fields.insert(f1.name.clone(), sym1);
                    v2_fields.insert(f2.name.clone(), sym2.clone());
                    v2_up_fields.insert(f2.name.clone(), sym2);
                }

                // Include newly added v2 fields so v2 predicates & nested refinements over added
                // fields are encoded (never silently dropped).
                let mut default_obligations = Vec::new();
                for (slot, f2) in &f2_map {
                    if !f1_map.contains_key(slot) {
                        let any_v2 = cmp_eval.fresh_sym_for_type(&f2.ty, v2_defs)?;
                        v2_fields.insert(f2.name.clone(), any_v2.clone());
                        if let Some(def) = &f2.default {
                            let saved = std::mem::take(&mut cmp_eval.safety_obligations);
                            let raw_def = cmp_eval.eval_expr(def, &BTreeMap::new(), v2_defs)?;
                            LensEval::check_param_type_compat(
                                &f2.ty,
                                Some(def),
                                &raw_def,
                                v2_defs,
                                false,
                            )?;
                            let def_val = LensEval::coerce_sym_to_type(&f2.ty, raw_def, v2_defs)?;
                            default_obligations
                                .extend(std::mem::replace(&mut cmp_eval.safety_obligations, saved));
                            v2_up_fields.insert(f2.name.clone(), def_val);
                        } else if resolve_alias_base(&f2.ty, v2_defs.aliases)
                            .map(is_option_type)
                            .unwrap_or(false)
                        {
                            let none_tag = cmp_eval.tag_of("Option", "None");
                            let mut possible_tags = BTreeSet::new();
                            possible_tags.insert(none_tag);
                            let opt_src_ty = match &f2.ty {
                                TypeExpr::Named { name, args, .. } if args.is_empty() => {
                                    Some(name.clone())
                                }
                                _ => None,
                            };
                            v2_up_fields.insert(
                                f2.name.clone(),
                                SymVal::Enum {
                                    enum_name: "Option".into(),
                                    source_ty: opt_src_ty,
                                    decl_ty: Some(f2.ty.clone()),
                                    tag: none_tag.to_string(),
                                    possible_tags,
                                    payloads: BTreeMap::new(),
                                },
                            );
                        } else {
                            v2_up_fields.insert(f2.name.clone(), any_v2);
                        }
                    }
                }

                let v1_rec = SymVal::Record {
                    name: rec1.name.clone(),
                    version: None,
                    source_ty: Some(rec1.name.clone()),
                    fields: v1_fields,
                };
                let v2_up_rec = SymVal::Record {
                    name: rec2.name.clone(),
                    version: None,
                    source_ty: Some(rec2.name.clone()),
                    fields: v2_up_fields,
                };
                let v2_rec = SymVal::Record {
                    name: rec2.name.clone(),
                    version: None,
                    source_ty: Some(rec2.name.clone()),
                    fields: v2_fields,
                };

                let p1 = cmp_eval
                    .collect_obligations(|e| e.check_record_value(rec1, None, &v1_rec, v1_defs))?;
                let p2_up = cmp_eval.collect_obligations(|e| {
                    e.check_record_value(rec2, None, &v2_up_rec, v2_defs)
                })?;
                let p2 = cmp_eval
                    .collect_obligations(|e| e.check_record_value(rec2, None, &v2_rec, v2_defs))?;
                default_obligations.push(p2_up);
                Ok((v1_rec, v2_rec, p1, conjoin(&default_obligations), p2))
            })();

            match build_res {
                Err(err) => {
                    notes.push(format!("SMT unencodable predicate (Fail-Closed): {}", err));
                    (
                        false,
                        false,
                        BTreeMap::new(),
                        Some(format!("unencodable predicate: {}", err)),
                        CompatVerdict::DivergentBreaking,
                    )
                }
                Ok((v1_rec, v2_rec, p1, p2_up_goal, p2)) => {
                    let mut q_up = SmtQuery::new(BTreeMap::new());
                    q_up.vars = cmp_eval.vars.clone();
                    q_up.premises.extend(cmp_eval.extra_premises.clone());
                    q_up.premises.push(p1.clone());
                    q_up.goal = p2_up_goal;
                    let up_res = q_up.solve();

                    let mut q_down = SmtQuery::new(BTreeMap::new());
                    q_down.vars = cmp_eval.vars.clone();
                    q_down.premises.extend(cmp_eval.extra_premises.clone());
                    q_down.premises.push(p2.clone());
                    q_down.goal = p1.clone();
                    let down_res = q_down.solve();

                    let up_ok = matches!(up_res, SmtOutcome::Proved);
                    let down_ok = matches!(down_res, SmtOutcome::Proved) && added_optional.is_empty();

                    let mut ce_out = BTreeMap::new();
                    let mut res_dom = None;
                    let verdict = match (&up_res, &down_res) {
                        (SmtOutcome::Proved, SmtOutcome::Proved) if added_optional.is_empty() => {
                            notes.push(
                                "SMT proved P_v1 <=> P_v2: zero-downtime HotfixCompatible".into(),
                            );
                            CompatVerdict::HotfixCompatible
                        }
                        (SmtOutcome::Proved, _) => {
                            if let SmtOutcome::Counterexample(ce) = down_res {
                                ce_out = cmp_eval.format_record_counterexample(&ce, &v2_rec);
                                notes.push(
                                    "upgrade is safe (P_v1 => P_v2), but downgrade/rolling old-reads-new has counterexample"
                                        .into(),
                                );
                            }
                            CompatVerdict::WideningBackwardSafe
                        }
                        (SmtOutcome::Counterexample(ce), SmtOutcome::Proved) => {
                            ce_out = cmp_eval.format_record_counterexample(&ce, &v1_rec);
                            res_dom = Some(format!("(and {} (not {}))", p1, p2));
                            notes.push(
                                "BREAKING narrowing: P_v1 ⇏ P_v2; requires verified evolution lens covering residual domain Δ"
                                    .into(),
                            );
                            CompatVerdict::NarrowingBreaking
                        }
                        (SmtOutcome::Counterexample(ce), _) => {
                            ce_out = cmp_eval.format_record_counterexample(&ce, &v1_rec);
                            res_dom = Some(format!("(and {} (not {}))", p1, p2));
                            notes.push("BREAKING divergent predicate change".into());
                            CompatVerdict::DivergentBreaking
                        }
                        (SmtOutcome::Unknown(msg), _) => {
                            notes.push(format!("SMT unknown (Fail-Closed): {}", msg));
                            CompatVerdict::DivergentBreaking
                        }
                    };
                    (up_ok, down_ok, ce_out, res_dom, verdict)
                }
            }
        };

    // If a bidirectional `evolution` lens is declared in v2, statically prove Laws 1, 2, and 3!
    let lens_verified = evo_lens.map(|lens| {
        let retain_pols = (!lens.retain_policies.is_empty() || lens.retain_fields.is_empty())
            .then_some(lens.retain_policies.as_slice());
        let loss_pols = (!lens.allow_loss_policies.is_empty() || lens.allow_loss_fields.is_empty())
            .then_some(lens.allow_loss_policies.as_slice());
        verify_lens_core(
            &lens.entity,
            &lens.from_ver,
            &lens.to_ver,
            Some(&lens.from_ver),
            Some(&lens.to_ver),
            rec1,
            rec2,
            v1_defs,
            v2_defs,
            &lens.archives,
            lens.up.as_ref(),
            lens.down.as_ref(),
            lens.reup.as_ref(),
            &lens.retain_fields,
            &lens.allow_loss_fields,
            retain_pols,
            loss_pols,
            &added_all,
        )
    });

    EntityCompatReport {
        entity_id: eid.to_string(),
        record_name: rec2.name.clone(),
        verdict,
        upgrade_safe,
        downgrade_safe,
        counterexample,
        residual_domain,
        added_optional_fields: added_optional,
        lens_verified,
        notes,
    }
}

// ============================================================================
// Sound Symbolic Evaluator & Z3 Verifier for Bidirectional Migration Lenses
// ============================================================================

