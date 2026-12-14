//! Liskov Contract-Aware API Compatibility Checker & Per-Package `E0236` Enforcer (`D-70`).

use crate::api_spec::*;
use crate::toolchain::TautVersion;
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::ast::*;
use taut_syntax::parser::parse_with_file_id;
use taut_syntax::Span;

/// Entailment query passed to an optional SMT solver oracle (e.g. Z3 in `taut-cli`)
/// whenever preconditions (`old_req => new_req`) or postconditions (`old_req ∧ new_ens => old_ens`)
/// differ syntactically after alpha-renaming.
#[derive(Debug, Clone)]
pub struct ContractEntailmentQuery {
    /// Alpha-renamed parameter `(name, type_str)` bindings (`__p0`, `__p1`, ...).
    pub params: Vec<(String, String)>,
    /// Return type (bound as `result` when present).
    pub ret_ty: Option<String>,
    /// Conjunction of assumption expressions in Taut syntax (already alpha-renamed).
    pub assumptions: Vec<String>,
    /// Target goal expression in Taut syntax (already alpha-renamed).
    pub goal: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EntailmentVerdict {
    Proved,
    Refuted(String),
    Unknown(String),
}

/// Classification of an API or formal-contract compatibility violation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ApiBreakKind {
    RemovedSymbol,
    SignatureChanged,
    GuaranteeDropped,
    StrengthenedRequires,
    WeakenedEnsures,
    RecordIncompatible,
    EnumIncompatible,
    TraitIncompatible,
    TypeAliasIncompatible,
    ConstTypeChanged,
    BitfieldOrUnionIncompatible,
    UnregisteredNewApi,
    MissingNextTag,
}

impl ApiBreakKind {
    pub fn as_str(self) -> &'static str {
        match self {
            ApiBreakKind::RemovedSymbol => "removed-symbol",
            ApiBreakKind::SignatureChanged => "signature-changed",
            ApiBreakKind::GuaranteeDropped => "guarantee-dropped",
            ApiBreakKind::StrengthenedRequires => "liskov-strengthened-requires",
            ApiBreakKind::WeakenedEnsures => "liskov-weakened-ensures",
            ApiBreakKind::RecordIncompatible => "record-incompatible",
            ApiBreakKind::EnumIncompatible => "enum-incompatible",
            ApiBreakKind::TraitIncompatible => "trait-incompatible",
            ApiBreakKind::TypeAliasIncompatible => "type-alias-incompatible",
            ApiBreakKind::ConstTypeChanged => "const-type-changed",
            ApiBreakKind::BitfieldOrUnionIncompatible => "bitfield-or-union-incompatible",
            ApiBreakKind::UnregisteredNewApi => "unregistered-new-api",
            ApiBreakKind::MissingNextTag => "missing-next-tag",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ApiViolation {
    pub kind: ApiBreakKind,
    pub pkg: String,
    pub symbol: String,
    pub message: String,
    pub baseline_line: Option<String>,
    pub live_line: Option<String>,
}

#[derive(Debug, Clone, Default)]
pub struct ApiCheckReport {
    pub ok: bool,
    pub baseline_symbols: usize,
    pub live_symbols: usize,
    pub exceptions_applied: usize,
    pub new_symbols: Vec<String>,
    pub liskov_smt_checks: usize,
    pub violations: Vec<ApiViolation>,
}

/// Substitutes identifier occurrences in a Taut expression string using token-boundary-aware
/// replacement (preserving string literals and field accesses after `.`).
pub fn alpha_rename_expr(expr_src: &str, mapping: &BTreeMap<String, String>) -> String {
    if mapping.is_empty() {
        return expr_src.trim().to_string();
    }
    // Parse to AST when possible for 100% lexical accuracy, falling back to token scan.
    let probe = format!("fn __p() Bool {{ {} }}", expr_src);
    if let Ok(prog) = parse_with_file_id(&probe, 1) {
        if let Some(Item::Fn(f)) = prog.items.first() {
            if let Some(mut e) = f.body.tail.clone() {
                rename_expr_idents(&mut e, mapping);
                return format_expr_canon(&e, &BTreeMap::new());
            }
        }
    }
    rename_expr_tokens(expr_src, mapping)
}

fn rename_expr_idents(expr: &mut Expr, mapping: &BTreeMap<String, String>) {
    match &mut expr.kind {
        ExprKind::Ident(id) => {
            if let Some(rep) = mapping.get(id) {
                *id = rep.clone();
            }
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Old(inner)
        | ExprKind::Try(inner)
        | ExprKind::Await(inner)
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. } => rename_expr_idents(inner, mapping),
        ExprKind::Binary { left, right, .. } => {
            rename_expr_idents(left, mapping);
            rename_expr_idents(right, mapping);
        }
        ExprKind::Call { callee, args } => {
            rename_expr_idents(callee, mapping);
            for a in args {
                rename_expr_idents(&mut a.value, mapping);
            }
        }
        ExprKind::GenericInst { expr: inner, .. }
        | ExprKind::Field { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. } => rename_expr_idents(inner, mapping),
        ExprKind::Index { target, index } => {
            rename_expr_idents(target, mapping);
            rename_expr_idents(index, mapping);
        }
        ExprKind::Range { start, end } => {
            rename_expr_idents(start, mapping);
            rename_expr_idents(end, mapping);
        }
        ExprKind::Tuple(es) | ExprKind::List(es) => {
            for e in es {
                rename_expr_idents(e, mapping);
            }
        }
        ExprKind::Quantifier {
            var, lo, hi, body, ..
        } => {
            rename_expr_idents(lo, mapping);
            rename_expr_idents(hi, mapping);
            if !mapping.contains_key(var) {
                rename_expr_idents(body, mapping);
            } else {
                let mut inner_map = mapping.clone();
                inner_map.remove(var);
                rename_expr_idents(body, &inner_map);
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            rename_expr_idents(cond, mapping);
            if let Some(t) = &mut then_block.tail {
                rename_expr_idents(t, mapping);
            }
            if let Some(eb) = else_branch {
                rename_expr_idents(eb, mapping);
            }
        }
        _ => {}
    }
}

fn rename_expr_tokens(src: &str, mapping: &BTreeMap<String, String>) -> String {
    let mut out = String::with_capacity(src.len());
    let chars: Vec<char> = src.chars().collect();
    let mut i = 0;
    let mut in_str = false;
    let mut esc = false;
    while i < chars.len() {
        let ch = chars[i];
        if esc {
            out.push(ch);
            esc = false;
            i += 1;
            continue;
        }
        if in_str {
            out.push(ch);
            if ch == '\\' {
                esc = true;
            } else if ch == '"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if ch == '"' {
            in_str = true;
            out.push(ch);
            i += 1;
            continue;
        }
        if ch.is_ascii_alphabetic() || ch == '_' {
            let start = i;
            while i < chars.len() && (chars[i].is_ascii_alphanumeric() || chars[i] == '_') {
                i += 1;
            }
            let word: String = chars[start..i].iter().collect();
            let prev_is_dot = start > 0 && chars[start - 1] == '.';
            if !prev_is_dot {
                if let Some(rep) = mapping.get(&word) {
                    out.push_str(rep);
                    continue;
                }
            }
            out.push_str(&word);
        } else {
            out.push(ch);
            i += 1;
        }
    }
    out
}

fn build_alpha_map(params: &[ApiParam]) -> (BTreeMap<String, String>, Vec<(String, String)>) {
    let mut map = BTreeMap::new();
    let mut norm_params = Vec::new();
    for (idx, p) in params.iter().enumerate() {
        let canon_name = if p.name == "self" {
            "self".to_string()
        } else {
            format!("__p{}", idx)
        };
        if p.name != canon_name {
            map.insert(p.name.clone(), canon_name.clone());
        }
        norm_params.push((canon_name, p.ty.clone()));
    }
    (map, norm_params)
}

fn split_conjuncts(clauses: &[String]) -> Vec<String> {
    let mut out = Vec::new();
    for c in clauses {
        let t = c.trim();
        if !t.is_empty() {
            out.push(t.to_string());
        }
    }
    out
}

/// Checks syntactic + optional SMT entailment of `assumptions => goal`.
fn check_entailment(
    params: &[(String, String)],
    ret_ty: Option<&str>,
    assumptions: &[String],
    goal: &str,
    oracle: Option<&dyn Fn(&ContractEntailmentQuery) -> EntailmentVerdict>,
    smt_counter: &mut usize,
) -> EntailmentVerdict {
    let g = goal.trim();
    if g == "true" {
        return EntailmentVerdict::Proved;
    }
    if assumptions.iter().any(|a| a.trim() == g) {
        return EntailmentVerdict::Proved;
    }
    if let Some(f) = oracle {
        *smt_counter += 1;
        let query = ContractEntailmentQuery {
            params: params.to_vec(),
            ret_ty: ret_ty.map(String::from),
            assumptions: assumptions.to_vec(),
            goal: g.to_string(),
        };
        f(&query)
    } else {
        EntailmentVerdict::Unknown("no SMT entailment oracle available".to_string())
    }
}

/// Checks full Go-style API compatibility + Liskov formal-contract verification between a
/// frozen `baseline` (`api/taut*.txt` + `api/next/*.txt` minus `api/except.txt`) and `live` `std/`.
pub fn check_api_compat(
    baseline: &ApiBaseline,
    live: &ApiSpec,
    require_next: bool,
    entails_oracle: Option<&dyn Fn(&ContractEntailmentQuery) -> EntailmentVerdict>,
) -> ApiCheckReport {
    let live_map = live.by_key();
    let mut report = ApiCheckReport {
        ok: true,
        baseline_symbols: baseline.effective.len(),
        live_symbols: live_map.len(),
        exceptions_applied: baseline.exceptions.len(),
        new_symbols: Vec::new(),
        liskov_smt_checks: 0,
        violations: Vec::new(),
    };

    // Index live callables by (pkg, kind, recv_base, name) so parameter-type changes produce
    // crisp SignatureChanged diagnostics instead of generic RemovedSymbol errors.
    let mut live_by_name: BTreeMap<(String, ApiKind, Option<String>, String), Vec<&ApiEntry>> =
        BTreeMap::new();
    for e in live_map.values() {
        live_by_name
            .entry((e.pkg.clone(), e.kind, e.key.recv_base.clone(), e.name.clone()))
            .or_default()
            .push(e);
    }

    // 1. Validate every baseline symbol is still present and compatible in live `std/`.
    for (key, old_entry) in &baseline.effective {
        let Some(new_entry) = live_map.get(key) else {
            let name_key = (
                old_entry.pkg.clone(),
                old_entry.kind,
                old_entry.key.recv_base.clone(),
                old_entry.name.clone(),
            );
            if let Some(cands) = live_by_name.get(&name_key) {
                let live_hint = cands
                    .first()
                    .map(|c| c.canonical_line.clone());
                report.violations.push(ApiViolation {
                    kind: ApiBreakKind::SignatureChanged,
                    pkg: old_entry.pkg.clone(),
                    symbol: display_symbol(old_entry),
                    message: format!(
                        "signature changed for `{}` in `{}`",
                        display_symbol(old_entry),
                        old_entry.pkg
                    ),
                    baseline_line: Some(old_entry.canonical_line.clone()),
                    live_line: live_hint,
                });
            } else {
                report.violations.push(ApiViolation {
                    kind: ApiBreakKind::RemovedSymbol,
                    pkg: old_entry.pkg.clone(),
                    symbol: display_symbol(old_entry),
                    message: format!(
                        "removed or renamed public {} `{}` in `{}`",
                        old_entry.kind.as_str(),
                        display_symbol(old_entry),
                        old_entry.pkg
                    ),
                    baseline_line: Some(old_entry.canonical_line.clone()),
                    live_line: None,
                });
            }
            continue;
        };

        // Exact canonical match fast-path: guaranteed 100% compatible!
        if old_entry.canonical_line == new_entry.canonical_line {
            continue;
        }

        compare_entry_compat(
            old_entry,
            new_entry,
            entails_oracle,
            &mut report.liskov_smt_checks,
            &mut report.violations,
        );
    }

    // 2. Check for unregistered new public APIs when `--require-next` is enabled.
    for (key, live_entry) in &live_map {
        if !baseline.effective.contains_key(key)
            && !baseline.exceptions.contains(&live_entry.canonical_line)
            && !baseline.exception_keys.contains(key)
        {
            report.new_symbols.push(live_entry.canonical_line.clone());
            if require_next {
                report.violations.push(ApiViolation {
                    kind: ApiBreakKind::UnregisteredNewApi,
                    pkg: live_entry.pkg.clone(),
                    symbol: display_symbol(live_entry),
                    message: format!(
                        "unregistered new public API `{}` in `{}` (add to `api/next/<id>.txt` with trailing `#<pr-or-decision>`)",
                        display_symbol(live_entry),
                        live_entry.pkg
                    ),
                    baseline_line: None,
                    live_line: Some(live_entry.canonical_line.clone()),
                });
            }
        }
    }

    // 3. When `--require-next` is enabled, ensure every `api/next/*.txt` line carries a `#<id>` tag.
    if require_next {
        for (path, entries) in &baseline.next_files {
            for e in entries {
                if e.tag.as_deref().map(str::trim).unwrap_or("").is_empty() {
                    report.violations.push(ApiViolation {
                        kind: ApiBreakKind::MissingNextTag,
                        pkg: e.pkg.clone(),
                        symbol: display_symbol(e),
                        message: format!(
                            "`{}` entry `{}` is missing required trailing `#<pr-or-decision>` tag",
                            path.display(),
                            display_symbol(e)
                        ),
                        baseline_line: Some(e.canonical_line.clone()),
                        live_line: None,
                    });
                }
            }
        }
    }

    report.ok = report.violations.is_empty();
    report
}

fn display_symbol(e: &ApiEntry) -> String {
    match &e.details {
        ApiDetails::Callable {
            receiver: Some(r), ..
        } => format!("({}).{}", r, e.name),
        _ => e.name.clone(),
    }
}

fn compare_entry_compat(
    old: &ApiEntry,
    new: &ApiEntry,
    oracle: Option<&dyn Fn(&ContractEntailmentQuery) -> EntailmentVerdict>,
    smt_counter: &mut usize,
    violations: &mut Vec<ApiViolation>,
) {
    let sym = display_symbol(old);
    let push_v = |vs: &mut Vec<ApiViolation>, kind: ApiBreakKind, msg: String| {
        vs.push(ApiViolation {
            kind,
            pkg: old.pkg.clone(),
            symbol: sym.clone(),
            message: msg,
            baseline_line: Some(old.canonical_line.clone()),
            live_line: Some(new.canonical_line.clone()),
        });
    };

    match (&old.details, &new.details) {
        (
            ApiDetails::Callable {
                receiver: old_r,
                type_params: old_tp,
                params: old_p,
                ret_ty: old_ret,
                guarantees: old_g,
                requires: old_req,
                ensures: old_ens,
            },
            ApiDetails::Callable {
                receiver: new_r,
                type_params: new_tp,
                params: new_p,
                ret_ty: new_ret,
                guarantees: new_g,
                requires: new_req,
                ensures: new_ens,
            },
        ) => {
            if old_r != new_r || old_tp.len() != new_tp.len() || old_ret != new_ret {
                push_v(
                    violations,
                    ApiBreakKind::SignatureChanged,
                    format!(
                        "callable signature changed for `{}` (expected return `{}`, found `{}`)",
                        sym, old_ret, new_ret
                    ),
                );
                return;
            }
            if old_p.len() != new_p.len()
                || old_p
                    .iter()
                    .zip(new_p.iter())
                    .any(|(a, b)| a.ty != b.ty || a.is_inout != b.is_inout || a.is_variadic != b.is_variadic)
            {
                push_v(
                    violations,
                    ApiBreakKind::SignatureChanged,
                    format!("parameter types/modifiers changed for `{}`", sym),
                );
                return;
            }
            check_guarantees_compat(&sym, old_g, new_g, &mut |k, m| push_v(violations, k, m));
            check_liskov_contracts(
                &sym,
                old_p,
                new_p,
                old_ret,
                old_req,
                new_req,
                old_ens,
                new_ens,
                oracle,
                smt_counter,
                &mut |k, m| push_v(violations, k, m),
            );
        }
        (
            ApiDetails::Record {
                type_params: otp,
                is_linear: olin,
                is_ghost: ogh,
                repr: orepr,
                is_packed: opk,
                is_thread_local: otl,
                exposed_fields: ofields,
                where_clauses: ow,
            },
            ApiDetails::Record {
                type_params: ntp,
                is_linear: nlin,
                is_ghost: ngh,
                repr: nrepr,
                is_packed: npk,
                is_thread_local: ntl,
                exposed_fields: nfields,
                where_clauses: nw,
            },
        ) => {
            if otp.len() != ntp.len() {
                push_v(
                    violations,
                    ApiBreakKind::RecordIncompatible,
                    format!("record `{}` generic parameter count changed", sym),
                );
            }
            if olin != nlin {
                push_v(
                    violations,
                    ApiBreakKind::RecordIncompatible,
                    format!(
                        "record `{}` linear ownership contract changed (`linear` {} -> {})",
                        sym, olin, nlin
                    ),
                );
            }
            if ogh != ngh || orepr != nrepr || opk != npk || otl != ntl {
                push_v(
                    violations,
                    ApiBreakKind::RecordIncompatible,
                    format!("record `{}` layout/memory attributes changed", sym),
                );
            }
            if let Some(old_fs) = ofields {
                match nfields {
                    None => push_v(
                        violations,
                        ApiBreakKind::RecordIncompatible,
                        format!(
                            "record `{}` hid previously exposed `pub` fields (became opaque)",
                            sym
                        ),
                    ),
                    Some(new_fs) => {
                        let nmap: BTreeMap<&str, &ApiRecordField> =
                            new_fs.iter().map(|f| (f.name.as_str(), f)).collect();
                        for of in old_fs {
                            match nmap.get(of.name.as_str()) {
                                None => push_v(
                                    violations,
                                    ApiBreakKind::RecordIncompatible,
                                    format!(
                                        "record `{}` removed or hid `pub` field `{}`",
                                        sym, of.name
                                    ),
                                ),
                                Some(nf) => {
                                    if of.ty != nf.ty {
                                        push_v(
                                            violations,
                                            ApiBreakKind::RecordIncompatible,
                                            format!(
                                                "record `{}` field `{}` changed type `{}` -> `{}`",
                                                sym, of.name, of.ty, nf.ty
                                            ),
                                        );
                                    }
                                    if of.predicate != nf.predicate {
                                        // Tightening a field refinement breaks constructors.
                                        let ok = match (&of.predicate, &nf.predicate) {
                                            (_, None) => true,
                                            (Some(op), Some(np)) => {
                                                let v = check_entailment(
                                                    &[("self".to_string(), of.ty.clone())],
                                                    None,
                                                    std::slice::from_ref(op),
                                                    np,
                                                    oracle,
                                                    smt_counter,
                                                );
                                                v == EntailmentVerdict::Proved
                                            }
                                            (None, Some(_)) => false,
                                        };
                                        if !ok {
                                            push_v(
                                                violations,
                                                ApiBreakKind::RecordIncompatible,
                                                format!(
                                                    "record `{}` field `{}` tightened `where` refinement",
                                                    sym, of.name
                                                ),
                                            );
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if ow != nw {
                // Any new `where` invariant on a record must be implied by old `where` clauses.
                let field_params: Vec<(String, String)> = ofields
                    .as_ref()
                    .map(|fs| fs.iter().map(|f| (f.name.clone(), f.ty.clone())).collect())
                    .unwrap_or_default();
                for nwc in nw {
                    let v = check_entailment(&field_params, None, ow, nwc, oracle, smt_counter);
                    if v != EntailmentVerdict::Proved {
                        push_v(
                            violations,
                            ApiBreakKind::RecordIncompatible,
                            format!(
                                "record `{}` strengthened `where` invariant with `{}`",
                                sym, nwc
                            ),
                        );
                    }
                }
            }
        }
        (
            ApiDetails::Enum {
                type_params: otp,
                repr: orepr,
                variants: ovs,
            },
            ApiDetails::Enum {
                type_params: ntp,
                repr: nrepr,
                variants: nvs,
            },
        ) => {
            if otp.len() != ntp.len() || orepr != nrepr {
                push_v(
                    violations,
                    ApiBreakKind::EnumIncompatible,
                    format!("enum `{}` generic arity or `@ffi.repr` changed", sym),
                );
            }
            let nmap: BTreeMap<&str, &ApiEnumVariant> =
                nvs.iter().map(|v| (v.name.as_str(), v)).collect();
            for ov in ovs {
                match nmap.get(ov.name.as_str()) {
                    None => push_v(
                        violations,
                        ApiBreakKind::EnumIncompatible,
                        format!("enum `{}` removed variant `{}`", sym, ov.name),
                    ),
                    Some(nv) if nv.payload_tys != ov.payload_tys => push_v(
                        violations,
                        ApiBreakKind::EnumIncompatible,
                        format!(
                            "enum `{}` variant `{}` payload changed ({:?} -> {:?})",
                            sym, ov.name, ov.payload_tys, nv.payload_tys
                        ),
                    ),
                    _ => {}
                }
            }
        }
        (
            ApiDetails::Trait {
                type_params: otp,
                supertraits: osup,
                assoc_types: oat,
                methods: oms,
            },
            ApiDetails::Trait {
                type_params: ntp,
                supertraits: nsup,
                assoc_types: nat,
                methods: nms,
            },
        ) => {
            if otp.len() != ntp.len() {
                push_v(
                    violations,
                    ApiBreakKind::TraitIncompatible,
                    format!("trait `{}` generic parameter count changed", sym),
                );
            }
            for s in nsup {
                if !osup.contains(s) {
                    push_v(
                        violations,
                        ApiBreakKind::TraitIncompatible,
                        format!("trait `{}` added new supertrait requirement `{}`", sym, s),
                    );
                }
            }
            for at in oat {
                if !nat.contains(at) {
                    push_v(
                        violations,
                        ApiBreakKind::TraitIncompatible,
                        format!("trait `{}` removed associated type `{}`", sym, at),
                    );
                }
            }
            for at in nat {
                if !oat.contains(at) {
                    push_v(
                        violations,
                        ApiBreakKind::TraitIncompatible,
                        format!(
                            "trait `{}` added new required associated type `{}`",
                            sym, at
                        ),
                    );
                }
            }
            let nmap: BTreeMap<&str, &ApiTraitMethod> =
                nms.iter().map(|m| (m.name.as_str(), m)).collect();
            let omap: BTreeMap<&str, &ApiTraitMethod> =
                oms.iter().map(|m| (m.name.as_str(), m)).collect();
            for om in oms {
                let Some(nm) = nmap.get(om.name.as_str()) else {
                    push_v(
                        violations,
                        ApiBreakKind::TraitIncompatible,
                        format!("trait `{}` removed method `{}`", sym, om.name),
                    );
                    continue;
                };
                let msig = format!("{}.{}", sym, om.name);
                if om.ret_ty != nm.ret_ty
                    || om.params.len() != nm.params.len()
                    || om
                        .params
                        .iter()
                        .zip(nm.params.iter())
                        .any(|(a, b)| a.ty != b.ty || a.is_inout != b.is_inout)
                {
                    push_v(
                        violations,
                        ApiBreakKind::TraitIncompatible,
                        format!("trait method `{}` signature changed", msig),
                    );
                    continue;
                }
                check_guarantees_compat(&msig, &om.guarantees, &nm.guarantees, &mut |k, m| {
                    push_v(violations, k, m)
                });
                check_liskov_contracts(
                    &msig,
                    &om.params,
                    &nm.params,
                    &om.ret_ty,
                    &om.requires,
                    &nm.requires,
                    &om.ensures,
                    &nm.ensures,
                    oracle,
                    smt_counter,
                    &mut |k, m| push_v(violations, k, m),
                );
            }
            for nm in nms {
                if !omap.contains_key(nm.name.as_str()) && !nm.has_default {
                    push_v(
                        violations,
                        ApiBreakKind::TraitIncompatible,
                        format!(
                            "trait `{}` added new required method `{}` without default impl",
                            sym, nm.name
                        ),
                    );
                }
            }
        }
        (
            ApiDetails::TypeAlias {
                is_distinct: od,
                type_params: otp,
                derives: oder,
                base_ty: obase,
                where_pred: ow,
            },
            ApiDetails::TypeAlias {
                is_distinct: nd,
                type_params: ntp,
                derives: nder,
                base_ty: nbase,
                where_pred: nw,
            },
        ) => {
            if od != nd || otp.len() != ntp.len() || obase != nbase {
                push_v(
                    violations,
                    ApiBreakKind::TypeAliasIncompatible,
                    format!(
                        "type alias `{}` base/distinct definition changed (`{}` -> `{}`)",
                        sym, obase, nbase
                    ),
                );
            }
            for d in oder {
                if !nder.contains(d) {
                    push_v(
                        violations,
                        ApiBreakKind::TypeAliasIncompatible,
                        format!("distinct type `{}` dropped `@derive({})`", sym, d),
                    );
                }
            }
            if ow != nw {
                let ok = match (ow, nw) {
                    (_, None) => true,
                    (Some(op), Some(np)) => {
                        check_entailment(
                            &[("self".to_string(), obase.clone())],
                            None,
                            std::slice::from_ref(op),
                            np,
                            oracle,
                            smt_counter,
                        ) == EntailmentVerdict::Proved
                    }
                    (None, Some(_)) => false,
                };
                if !ok {
                    push_v(
                        violations,
                        ApiBreakKind::TypeAliasIncompatible,
                        format!("type `{}` tightened `where` predicate", sym),
                    );
                }
            }
        }
        (ApiDetails::Const { ty: ot }, ApiDetails::Const { ty: nt }) => {
            if ot != nt {
                push_v(
                    violations,
                    ApiBreakKind::ConstTypeChanged,
                    format!("const `{}` type changed `{}` -> `{}`", sym, ot, nt),
                );
            }
        }
        (ApiDetails::Bitfield { .. }, ApiDetails::Bitfield { .. })
        | (ApiDetails::Union { .. }, ApiDetails::Union { .. }) => {
            push_v(
                violations,
                ApiBreakKind::BitfieldOrUnionIncompatible,
                format!("{} `{}` layout changed", old.kind.as_str(), sym),
            );
        }
        _ => {
            push_v(
                violations,
                ApiBreakKind::SignatureChanged,
                format!("public declaration `{}` changed incompatibly", sym),
            );
        }
    }
}

fn check_guarantees_compat(
    sym: &str,
    old_g: &ApiGuarantees,
    new_g: &ApiGuarantees,
    emit: &mut impl FnMut(ApiBreakKind, String),
) {
    if old_g.is_pure && !new_g.is_pure {
        emit(
            ApiBreakKind::GuaranteeDropped,
            format!("`{}` dropped `pure` guarantee", sym),
        );
    }
    if old_g.no_heap && !new_g.no_heap {
        emit(
            ApiBreakKind::GuaranteeDropped,
            format!("`{}` dropped `@mem.no_heap` guarantee", sym),
        );
    }
    if old_g.no_cow && !new_g.no_cow {
        emit(
            ApiBreakKind::GuaranteeDropped,
            format!("`{}` dropped `@mem.no_cow` guarantee", sym),
        );
    }
    if old_g.is_async != new_g.is_async {
        emit(
            ApiBreakKind::SignatureChanged,
            format!("`{}` changed `async` calling convention", sym),
        );
    }
    if !old_g.is_unsafe && new_g.is_unsafe {
        emit(
            ApiBreakKind::GuaranteeDropped,
            format!("`{}` became `unsafe` (breaking safe callers)", sym),
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn check_liskov_contracts(
    sym: &str,
    old_params: &[ApiParam],
    new_params: &[ApiParam],
    ret_ty: &str,
    old_req: &[String],
    new_req: &[String],
    old_ens: &[String],
    new_ens: &[String],
    oracle: Option<&dyn Fn(&ContractEntailmentQuery) -> EntailmentVerdict>,
    smt_counter: &mut usize,
    emit: &mut impl FnMut(ApiBreakKind, String),
) {
    let (old_map, norm_params) = build_alpha_map(old_params);
    let (new_map, _) = build_alpha_map(new_params);

    // Include parameter-level `where` predicates as implicit `requires` clauses!
    let mut old_reqs_norm: Vec<String> = Vec::new();
    for (idx, p) in old_params.iter().enumerate() {
        if let Some(ref wp) = p.where_pred {
            let mut pm = old_map.clone();
            let pname = if p.name == "self" {
                "self".to_string()
            } else {
                format!("__p{}", idx)
            };
            pm.insert("self".to_string(), pname);
            old_reqs_norm.push(alpha_rename_expr(wp, &pm));
        }
    }
    for r in split_conjuncts(old_req) {
        old_reqs_norm.push(alpha_rename_expr(&r, &old_map));
    }

    let mut new_reqs_norm: Vec<String> = Vec::new();
    for (idx, p) in new_params.iter().enumerate() {
        if let Some(ref wp) = p.where_pred {
            let mut pm = new_map.clone();
            let pname = if p.name == "self" {
                "self".to_string()
            } else {
                format!("__p{}", idx)
            };
            pm.insert("self".to_string(), pname);
            new_reqs_norm.push(alpha_rename_expr(wp, &pm));
        }
    }
    for r in split_conjuncts(new_req) {
        new_reqs_norm.push(alpha_rename_expr(&r, &new_map));
    }

    // 1. Contravariant preconditions: MUST prove `old_req => new_req`.
    for nr in &new_reqs_norm {
        match check_entailment(&norm_params, None, &old_reqs_norm, nr, oracle, smt_counter) {
            EntailmentVerdict::Proved => {}
            EntailmentVerdict::Refuted(detail) => emit(
                ApiBreakKind::StrengthenedRequires,
                format!(
                    "Liskov contract break on `{}`: strengthened `requires` `{}` not implied by baseline precondition ({})",
                    sym, nr, detail
                ),
            ),
            EntailmentVerdict::Unknown(reason) => emit(
                ApiBreakKind::StrengthenedRequires,
                format!(
                    "Liskov contract break on `{}`: could not prove baseline `requires` implies new `requires` `{}` ({})",
                    sym, nr, reason
                ),
            ),
        }
    }

    // 2. Covariant postconditions: MUST prove `(old_req && new_ens) => old_ens`.
    let old_ens_norm: Vec<String> = split_conjuncts(old_ens)
        .iter()
        .map(|e| alpha_rename_expr(e, &old_map))
        .collect();
    let new_ens_norm: Vec<String> = split_conjuncts(new_ens)
        .iter()
        .map(|e| alpha_rename_expr(e, &new_map))
        .collect();

    if !old_ens_norm.is_empty() {
        let mut ens_assumptions = old_reqs_norm;
        ens_assumptions.extend(new_ens_norm);
        for oe in &old_ens_norm {
            match check_entailment(
                &norm_params,
                Some(ret_ty),
                &ens_assumptions,
                oe,
                oracle,
                smt_counter,
            ) {
                EntailmentVerdict::Proved => {}
                EntailmentVerdict::Refuted(detail) => emit(
                    ApiBreakKind::WeakenedEnsures,
                    format!(
                        "Liskov contract break on `{}`: weakened `ensures` — baseline guarantee `{}` is no longer implied ({})",
                        sym, oe, detail
                    ),
                ),
                EntailmentVerdict::Unknown(reason) => emit(
                    ApiBreakKind::WeakenedEnsures,
                    format!(
                        "Liskov contract break on `{}`: could not prove new `ensures` implies baseline guarantee `{}` ({})",
                        sym, oe, reason
                    ),
                ),
            }
        }
    }
}

// =========================================================================
// Per-Package `std` API Version Enforcement (`E0236`)
// =========================================================================

/// Checks every non-`std` file in `prog` whose enclosing `taut.toml` declares `taut = "X.Y"`
/// against `api_index`, emitting fail-closed `E0236` diagnostics into `prog.comptime_diagnostics`
/// whenever a package references a stdlib symbol introduced in a newer Taut version (`> X.Y`).
pub fn check_program_std_api_version(
    prog: &mut Program,
    file_taut_ceilings: &BTreeMap<u32, (TautVersion, String)>,
    api_index: &StdApiVersionIndex,
) {
    if file_taut_ceilings.is_empty() || api_index.symbols.is_empty() {
        return;
    }

    // Map stdlib `package_id -> "std.<mod>"` from `source_files` + `file_packages`.
    let mut pkg_id_to_std_name: BTreeMap<u32, String> = BTreeMap::new();
    for (fid, path_str) in prog.source_files.iter().enumerate() {
        if let Some(&pid) = prog.file_packages.get(fid) {
            if let Some(std_pkg) = infer_std_pkg_name(path_str) {
                pkg_id_to_std_name.entry(pid).or_insert(std_pkg);
            }
        }
    }

    let mut emitted: BTreeSet<(u32, String, String)> = BTreeSet::new();
    let mut new_diags: Vec<ComptimeDiagnostic> = Vec::new();

    // 1. Check direct imports (`import std.foo.{Sym}` / `import std.foo.Sym`) recorded in `file_visibility`.
    for (&fid, &(declared_ver, ref manifest_label)) in file_taut_ceilings {
        let Some(vis) = prog.file_visibility.get(fid as usize) else {
            continue;
        };
        for (sym, pids) in &vis.direct_items {
            for pid in pids {
                if let Some(std_pkg) = pkg_id_to_std_name.get(pid) {
                    check_and_emit_e0236(
                        fid,
                        std_pkg,
                        sym,
                        Span::new_in_file(0, 0, 0, 0, fid),
                        declared_ver,
                        manifest_label,
                        api_index,
                        &mut emitted,
                        &mut new_diags,
                    );
                }
            }
        }
    }

    // 2. Walk AST items owned by files with a `taut = "X.Y"` ceiling.
    for item in &prog.items {
        let fid = item_file_id(item);
        let Some(&(declared_ver, ref manifest_label)) = file_taut_ceilings.get(&fid) else {
            continue;
        };
        let Some(vis) = prog.file_visibility.get(fid as usize) else {
            continue;
        };
        let mut ns_to_std: BTreeMap<String, String> = BTreeMap::new();
        for (ns, (_pids, imp_path)) in &vis.imported_namespaces {
            if imp_path == "std" || imp_path.starts_with("std.") {
                ns_to_std.insert(ns.clone(), imp_path.clone());
            }
        }
        let mut glob_std_pkgs: Vec<String> = Vec::new();
        for pid in &vis.glob_pkgs {
            if let Some(sp) = pkg_id_to_std_name.get(pid) {
                if !glob_std_pkgs.contains(sp) {
                    glob_std_pkgs.push(sp.clone());
                }
            }
        }
        let mut direct_sym_to_std: BTreeMap<String, String> = BTreeMap::new();
        for (sym, pids) in &vis.direct_items {
            for pid in pids {
                if let Some(sp) = pkg_id_to_std_name.get(pid) {
                    direct_sym_to_std.insert(sym.clone(), sp.clone());
                }
            }
        }
        if ns_to_std.is_empty() && glob_std_pkgs.is_empty() && direct_sym_to_std.is_empty() {
            continue;
        }
        let mut ctx = StdApiWalkCtx {
            fid,
            declared_ver,
            manifest_label,
            vis,
            pkg_id_to_std_name: &pkg_id_to_std_name,
            ns_to_std: &ns_to_std,
            glob_std_pkgs: &glob_std_pkgs,
            direct_sym_to_std: &direct_sym_to_std,
            api_index,
            emitted: &mut emitted,
            diags: &mut new_diags,
        };
        walk_item_for_std_api(item, &mut ctx);
    }

    prog.comptime_diagnostics.extend(new_diags);
}

fn unmangle_pkg_sym(raw: &str) -> &str {
    if let Some(rest) = raw.strip_prefix("__p") {
        if let Some((digits, tail)) = rest.split_once("__") {
            if !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()) && !tail.is_empty()
            {
                return tail;
            }
        }
    }
    raw
}

fn infer_std_pkg_name(path_str: &str) -> Option<String> {
    let norm = path_str.replace('\\', "/");
    let after = if let Some(idx) = norm.rfind("/std/") {
        &norm[idx + 5..]
    } else if let Some(rest) = norm.strip_prefix("std/") {
        rest
    } else {
        return None;
    };
    let dir_part = after.rsplit_once('/')?.0;
    if dir_part.is_empty() {
        return None;
    }
    Some(format!("std.{}", dir_part.replace('/', ".")))
}

fn item_file_id(item: &Item) -> u32 {
    match item {
        Item::Import { span, .. } | Item::MacroCall { span, .. } => span.file_id,
        Item::Macro(d) => d.span.file_id,
        Item::AttrDecl(d) => d.span.file_id,
        Item::ComptimeBlock(b) => b.span.file_id,
        Item::TypeAlias(d) => d.span.file_id,
        Item::Record(d) => d.span.file_id,
        Item::Enum(d) => d.span.file_id,
        Item::Interface(d) => d.span.file_id,
        Item::Impl(d) => d.span.file_id,
        Item::Fn(d) => d.span.file_id,
        Item::ExternFn(d) => d.span.file_id,
        Item::Bitfield(d) => d.span.file_id,
        Item::Union(d) => d.span.file_id,
        Item::Const(d) => d.span.file_id,
    }
}

#[allow(clippy::too_many_arguments)]
fn check_and_emit_e0236(
    fid: u32,
    std_pkg: &str,
    sym: &str,
    span: Span,
    declared_ver: TautVersion,
    manifest_label: &str,
    api_index: &StdApiVersionIndex,
    emitted: &mut BTreeSet<(u32, String, String)>,
    diags: &mut Vec<ComptimeDiagnostic>,
) {
    let Some(intro_ver) = api_index.introduced_in(std_pkg, sym) else {
        return;
    };
    if declared_ver.allows_api_introduced_in(intro_ver) {
        return;
    }
    let dedup_key = (fid, std_pkg.to_string(), sym.to_string());
    if !emitted.insert(dedup_key) {
        return;
    }
    diags.push(ComptimeDiagnostic {
        code: "E0236".to_string(),
        message: format!(
            "stdlib symbol `{}.{}` requires `taut = \"{}\"` in `taut.toml`, but current package declares `taut = \"{}\"`",
            std_pkg,
            sym,
            intro_ver.major_minor_string(),
            declared_ver
        ),
        span,
        notes: vec![format!(
            "upgrade `taut = \"{}\"` in `{}` to use standard library APIs introduced in Taut {}",
            intro_ver.major_minor_string(),
            manifest_label,
            intro_ver.major_minor_string()
        )],
    });
}

struct StdApiWalkCtx<'a> {
    fid: u32,
    declared_ver: TautVersion,
    manifest_label: &'a str,
    vis: &'a FileVisibility,
    pkg_id_to_std_name: &'a BTreeMap<u32, String>,
    ns_to_std: &'a BTreeMap<String, String>,
    glob_std_pkgs: &'a [String],
    direct_sym_to_std: &'a BTreeMap<String, String>,
    api_index: &'a StdApiVersionIndex,
    emitted: &'a mut BTreeSet<(u32, String, String)>,
    diags: &'a mut Vec<ComptimeDiagnostic>,
}

impl<'a> StdApiWalkCtx<'a> {
    fn check(&mut self, std_pkg: &str, sym: &str, span: Span) {
        let clean = unmangle_pkg_sym(sym);
        check_and_emit_e0236(
            self.fid,
            std_pkg,
            clean,
            span,
            self.declared_ver,
            self.manifest_label,
            self.api_index,
            self.emitted,
            self.diags,
        );
    }

    fn check_qualified_span(&mut self, sym: &str, span: Span) -> bool {
        if let Some(pids) = self.vis.qualified_spans.get(&(span.start, span.end)) {
            let mut matched = false;
            for pid in pids {
                if let Some(sp) = self.pkg_id_to_std_name.get(pid) {
                    let sp = sp.clone();
                    self.check(&sp, sym, span);
                    matched = true;
                }
            }
            if matched {
                return true;
            }
        }
        false
    }

    fn check_unqualified(&mut self, sym: &str, span: Span) {
        if self.check_qualified_span(sym, span) {
            return;
        }
        let clean = unmangle_pkg_sym(sym);
        if let Some(sp) = self.direct_sym_to_std.get(clean).cloned() {
            self.check(&sp, clean, span);
        }
        let globs = self.glob_std_pkgs.to_vec();
        for sp in globs {
            self.check(&sp, clean, span);
        }
    }
}

fn walk_type_for_std_api(ty: &TypeExpr, ctx: &mut StdApiWalkCtx<'_>) {
    match ty {
        TypeExpr::Named {
            name, args, span, ..
        } => {
            if let Some((ns, sym)) = name.split_once('.') {
                if let Some(sp) = ctx.ns_to_std.get(ns).cloned() {
                    ctx.check(&sp, sym, *span);
                }
            } else {
                ctx.check_unqualified(name, *span);
            }
            for a in args {
                walk_type_for_std_api(a, ctx);
            }
        }
        TypeExpr::Dyn {
            interface,
            args,
            span,
        } => {
            if let Some((ns, sym)) = interface.split_once('.') {
                if let Some(sp) = ctx.ns_to_std.get(ns).cloned() {
                    ctx.check(&sp, sym, *span);
                }
            } else {
                ctx.check_unqualified(interface, *span);
            }
            for a in args {
                walk_type_for_std_api(a, ctx);
            }
        }
        TypeExpr::Tuple(ts, _) => {
            for t in ts {
                walk_type_for_std_api(t, ctx);
            }
        }
        TypeExpr::Fn { params, ret, .. } => {
            for p in params {
                walk_type_for_std_api(p, ctx);
            }
            if let Some(r) = ret {
                walk_type_for_std_api(r, ctx);
            }
        }
        TypeExpr::Array { elem, .. } => walk_type_for_std_api(elem, ctx),
    }
}

fn walk_item_for_std_api(item: &Item, ctx: &mut StdApiWalkCtx<'_>) {
    match item {
        Item::Fn(f) => walk_fn_for_std_api(f, ctx),
        Item::Impl(imp) => {
            walk_type_for_std_api(&imp.target_ty, ctx);
            if let Some(iface) = &imp.interface {
                walk_type_for_std_api(iface, ctx);
            }
            for m in &imp.methods {
                walk_fn_for_std_api(m, ctx);
            }
        }
        Item::Record(r) => {
            for f in &r.fields {
                walk_type_for_std_api(&f.ty, ctx);
            }
            for w in &r.where_clauses {
                walk_expr_for_std_api(w, ctx);
            }
        }
        Item::Enum(e) => {
            for v in &e.variants {
                for f in &v.fields {
                    walk_type_for_std_api(&f.ty, ctx);
                }
            }
        }
        Item::TypeAlias(ta) => {
            walk_type_for_std_api(&ta.base, ctx);
            if let Some(p) = &ta.predicate {
                walk_expr_for_std_api(p, ctx);
            }
        }
        Item::Const(c) => {
            walk_type_for_std_api(&c.ty, ctx);
            walk_expr_for_std_api(&c.value, ctx);
        }
        _ => {}
    }
}

fn walk_fn_for_std_api(f: &FnDecl, ctx: &mut StdApiWalkCtx<'_>) {
    for p in &f.params {
        walk_type_for_std_api(&p.ty, ctx);
        if let Some(pred) = &p.predicate {
            walk_expr_for_std_api(pred, ctx);
        }
    }
    if let Some(rt) = &f.ret_ty {
        walk_type_for_std_api(rt, ctx);
    }
    for r in &f.requires {
        walk_expr_for_std_api(r, ctx);
    }
    for e in &f.ensures {
        walk_expr_for_std_api(e, ctx);
    }
    walk_block_for_std_api(&f.body, ctx);
}

fn walk_block_for_std_api(b: &Block, ctx: &mut StdApiWalkCtx<'_>) {
    for s in &b.stmts {
        walk_stmt_for_std_api(s, ctx);
    }
    if let Some(t) = &b.tail {
        walk_expr_for_std_api(t, ctx);
    }
}

fn walk_stmt_for_std_api(s: &Stmt, ctx: &mut StdApiWalkCtx<'_>) {
    match s {
        Stmt::Let { ty, value, .. } | Stmt::LetTuple { ty, value, .. } => {
            if let Some(t) = ty {
                walk_type_for_std_api(t, ctx);
            }
            walk_expr_for_std_api(value, ctx);
        }
        Stmt::Assign { target, value, .. } => {
            walk_expr_for_std_api(target, ctx);
            walk_expr_for_std_api(value, ctx);
        }
        Stmt::Return { value: Some(v), .. } => walk_expr_for_std_api(v, ctx),
        Stmt::Assert { cond, proof, .. } => {
            walk_expr_for_std_api(cond, ctx);
            if let Some(p) = proof {
                walk_block_for_std_api(p, ctx);
            }
        }
        Stmt::Mutate { body, .. }
        | Stmt::Phase { body, .. }
        | Stmt::Defer { body, .. }
        | Stmt::Ghost { body, .. } => walk_block_for_std_api(body, ctx),
        Stmt::While {
            cond,
            invariants,
            body,
            ..
        } => {
            walk_expr_for_std_api(cond, ctx);
            for inv in invariants {
                walk_expr_for_std_api(inv, ctx);
            }
            walk_block_for_std_api(body, ctx);
        }
        Stmt::For {
            iter,
            step,
            invariants,
            body,
            ..
        } => {
            walk_expr_for_std_api(iter, ctx);
            if let Some(st) = step {
                walk_expr_for_std_api(st, ctx);
            }
            for inv in invariants {
                walk_expr_for_std_api(inv, ctx);
            }
            walk_block_for_std_api(body, ctx);
        }
        Stmt::Break { value: Some(v), .. } => walk_expr_for_std_api(v, ctx),
        Stmt::Expr { expr, .. } => walk_expr_for_std_api(expr, ctx),
        _ => {}
    }
}

fn walk_expr_for_std_api(expr: &Expr, ctx: &mut StdApiWalkCtx<'_>) {
    match &expr.kind {
        ExprKind::Ident(name) => {
            ctx.check_unqualified(name, expr.span);
        }
        ExprKind::Field { target, field } => {
            // Pattern 1: `<ns>.<Sym>` (unrewritten)
            if let ExprKind::Ident(ns) = &target.kind {
                if let Some(sp) = ctx.ns_to_std.get(ns).cloned() {
                    ctx.check(&sp, field, expr.span);
                    return;
                }
                // Pattern 2: `<Type>.<method>` (either qualified-rewritten `ns.Type` -> `Type`, direct, or glob!)
                let clean_ty = unmangle_pkg_sym(ns);
                let composite = format!("{}.{}", clean_ty, field);
                if let Some(pids) = ctx
                    .vis
                    .qualified_spans
                    .get(&(target.span.start, target.span.end))
                {
                    for pid in pids {
                        if let Some(sp) = ctx.pkg_id_to_std_name.get(pid) {
                            let sp = sp.clone();
                            ctx.check(&sp, clean_ty, target.span);
                            ctx.check(&sp, &composite, expr.span);
                        }
                    }
                }
                if let Some(sp) = ctx.direct_sym_to_std.get(clean_ty).cloned() {
                    ctx.check(&sp, clean_ty, target.span);
                    ctx.check(&sp, &composite, expr.span);
                }
                let globs = ctx.glob_std_pkgs.to_vec();
                for sp in globs {
                    ctx.check(&sp, &composite, expr.span);
                }
            }
            // Pattern 3: `<ns>.<Type>.<method>`
            if let ExprKind::Field {
                target: inner_t,
                field: ty_name,
            } = &target.kind
            {
                if let ExprKind::Ident(ns) = &inner_t.kind {
                    if let Some(sp) = ctx.ns_to_std.get(ns).cloned() {
                        ctx.check(&sp, ty_name, target.span);
                        ctx.check(&sp, &format!("{}.{}", ty_name, field), expr.span);
                        return;
                    }
                }
            }
            walk_expr_for_std_api(target, ctx);
        }
        ExprKind::Call { callee, args } => {
            walk_expr_for_std_api(callee, ctx);
            for a in args {
                walk_expr_for_std_api(&a.value, ctx);
            }
        }
        ExprKind::GenericInst {
            expr: inner,
            type_args,
        } => {
            walk_expr_for_std_api(inner, ctx);
            for t in type_args {
                walk_type_for_std_api(t, ctx);
            }
        }
        ExprKind::Binary { left, right, .. } => {
            walk_expr_for_std_api(left, ctx);
            walk_expr_for_std_api(right, ctx);
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Try(inner)
        | ExprKind::Await(inner)
        | ExprKind::Old(inner)
        | ExprKind::TupleIndex { target: inner, .. } => walk_expr_for_std_api(inner, ctx),
        ExprKind::Cast { expr: inner, ty } | ExprKind::TryCast { expr: inner, ty } => {
            walk_expr_for_std_api(inner, ctx);
            walk_type_for_std_api(ty, ctx);
        }
        ExprKind::Index { target, index } => {
            walk_expr_for_std_api(target, ctx);
            walk_expr_for_std_api(index, ctx);
        }
        ExprKind::Range { start, end } => {
            walk_expr_for_std_api(start, ctx);
            walk_expr_for_std_api(end, ctx);
        }
        ExprKind::Tuple(es) | ExprKind::List(es) => {
            for e in es {
                walk_expr_for_std_api(e, ctx);
            }
        }
        ExprKind::ArrayRepeat { value, .. } => walk_expr_for_std_api(value, ctx),
        ExprKind::RecordLit { name, fields, .. } => {
            if let Some((ns, sym)) = name.split_once('.') {
                if let Some(sp) = ctx.ns_to_std.get(ns).cloned() {
                    ctx.check(&sp, sym, expr.span);
                }
            } else {
                ctx.check_unqualified(name, expr.span);
            }
            for (_, v) in fields {
                walk_expr_for_std_api(v, ctx);
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            walk_expr_for_std_api(base, ctx);
            for (_, v) in fields {
                walk_expr_for_std_api(v, ctx);
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            walk_expr_for_std_api(cond, ctx);
            walk_block_for_std_api(then_block, ctx);
            if let Some(eb) = else_branch {
                walk_expr_for_std_api(eb, ctx);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            walk_expr_for_std_api(scrutinee, ctx);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    walk_expr_for_std_api(g, ctx);
                }
                walk_expr_for_std_api(&arm.body, ctx);
            }
        }
        ExprKind::Block(b)
        | ExprKind::Unsafe(b)
        | ExprKind::Wrapping(b)
        | ExprKind::Comptime(b) => walk_block_for_std_api(b, ctx),
        ExprKind::Lambda { body, .. } => walk_expr_for_std_api(body, ctx),
        _ => {}
    }
}

/// Scans a parsed contract expression for free identifiers and flattened record field paths
/// (e.g. `self.len`, `__p0.cap`), classifying each symbol as boolean or integer context so
/// standalone SMT Liskov entailment queries can declare all referenced variables cleanly.
pub fn collect_free_contract_syms(
    expr: &Expr,
    bool_ctx: bool,
    bound: &BTreeSet<String>,
    bool_syms: &mut BTreeSet<String>,
    int_syms: &mut BTreeSet<String>,
) {
    match &expr.kind {
        ExprKind::Ident(id) => {
            if !bound.contains(id) {
                if bool_ctx {
                    bool_syms.insert(id.clone());
                } else {
                    int_syms.insert(id.clone());
                }
            }
        }
        ExprKind::Field { target, field } => {
            if let Some(path) = flatten_field_path(target, field) {
                if bool_ctx {
                    bool_syms.insert(path);
                } else {
                    int_syms.insert(path);
                }
            } else {
                collect_free_contract_syms(target, false, bound, bool_syms, int_syms);
            }
        }
        ExprKind::Unary { op, expr: inner } => {
            let child_bool = matches!(op, UnOp::Not);
            collect_free_contract_syms(inner, child_bool, bound, bool_syms, int_syms);
        }
        ExprKind::Binary { op, left, right } => {
            let child_bool = matches!(op, BinOp::And | BinOp::Or);
            collect_free_contract_syms(left, child_bool, bound, bool_syms, int_syms);
            collect_free_contract_syms(right, child_bool, bound, bool_syms, int_syms);
        }
        ExprKind::Cast { expr: inner, .. }
        | ExprKind::Old(inner)
        | ExprKind::Try(inner)
        | ExprKind::Await(inner) => {
            collect_free_contract_syms(inner, false, bound, bool_syms, int_syms);
        }
        ExprKind::Call { callee, args } => {
            if let ExprKind::Field { target, .. } = &callee.kind {
                collect_free_contract_syms(target, false, bound, bool_syms, int_syms);
            }
            for a in args {
                collect_free_contract_syms(&a.value, false, bound, bool_syms, int_syms);
            }
        }
        ExprKind::Index { target, index } => {
            collect_free_contract_syms(target, false, bound, bool_syms, int_syms);
            collect_free_contract_syms(index, false, bound, bool_syms, int_syms);
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            collect_free_contract_syms(cond, true, bound, bool_syms, int_syms);
            if let Some(t) = &then_block.tail {
                collect_free_contract_syms(t, bool_ctx, bound, bool_syms, int_syms);
            }
            if let Some(eb) = else_branch {
                collect_free_contract_syms(eb, bool_ctx, bound, bool_syms, int_syms);
            }
        }
        ExprKind::Quantifier {
            var, lo, hi, body, ..
        } => {
            collect_free_contract_syms(lo, false, bound, bool_syms, int_syms);
            collect_free_contract_syms(hi, false, bound, bool_syms, int_syms);
            let mut inner_b = bound.clone();
            inner_b.insert(var.clone());
            collect_free_contract_syms(body, true, &inner_b, bool_syms, int_syms);
        }
        _ => {}
    }
}

fn flatten_field_path(target: &Expr, field: &str) -> Option<String> {
    match &target.kind {
        ExprKind::Ident(root) => Some(format!("{}.{}", root, field)),
        ExprKind::Field {
            target: inner,
            field: f2,
        } => Some(format!("{}.{}", flatten_field_path(inner, f2)?, field)),
        _ => None,
    }
}
