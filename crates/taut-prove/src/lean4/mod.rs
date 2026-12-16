//! Lean 4 Interoperability Bridge (`taut check --export-lean4 <dir>` & `taut verify-proofs --solver lean4`).
//!
//! Exports Taut pure functions, refined type aliases, record invariants, enums, contracts
//! (`requires`/`ensures`/`old()`), `@verify.lemma` / `@verify.induct` theorems, and ghost views
//! (`GhostSeq`/`GhostMap`/`GhostSet`/`GhostMultiset`) into:
//! 1. `TautSpec.lean` — standalone zero-Mathlib Lean 4 file with concrete named theorems.
//! 2. `lean4_manifest.json` — deterministic SHA-256 obligation manifest (`taut-lean4-bridge-v1`).
//!
//! Also provides strictly fail-closed certificate ingestion & replay (`verify_lean4_certificates_dir`):
//! - Audits `lean4_manifest.json` + either completed `.lean` proof files or signed `lean4_certs.json`
//!   attestation bundles.
//! - Rejects any `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, missing obligation, or
//!   tampered SHA-256 theorem statement digest.
//! - Zero external crate dependencies (100% `wasm32-unknown-unknown` compatible; invokes local
//!   `lean` binary on native targets if installed and requested).

mod audit;
pub mod bridge;
mod export;
mod loops;
mod pkg_export;
mod prelude;
mod synth;
mod synth_transitive;

use crate::dep_kernel::{Level, Term};
use crate::smt::ProofAuditReport;
use crate::tactic::{build_default_proof_kernel_env, check_proof_fn_tactic_block};
use prelude::{LEAN4_BITWISE_PRELUDE, LEAN4_BYTES_PRELUDE, LEAN4_CORE_PRELUDE};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use synth::{PureCalleeInfo, synthesize_lean4_proof};
use taut_syntax::*;

pub const LEAN4_BRIDGE_FORMAT: &str = "taut-lean4-bridge-v1";

/// Maps refined/unrefined `type Alias = Base where pred` names to their resolved base type
/// and normalized predicate list (`self` rewritten to `value`).
pub(super) type RefinedAliasMap = BTreeMap<String, (TypeExpr, Vec<Expr>)>;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Lean4ObligationEntry {
    pub obligation_id: String,
    pub fn_name: String,
    pub kind: String,
    pub lean_theorem_name: String,
    pub lean_statement: String,
    pub statement_sha256: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Lean4Manifest {
    pub format: String,
    pub module_name: String,
    pub spec_file: String,
    pub obligations: Vec<Lean4ObligationEntry>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Lean4ProofCert {
    pub obligation_id: String,
    pub lean_theorem_name: String,
    pub statement_sha256: String,
    pub proof_script: String,
    #[serde(default)]
    pub lean_version: Option<String>,
    pub proof_sha256: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Lean4CertBundle {
    pub format: String,
    pub certs: Vec<Lean4ProofCert>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Lean4ExportOutput {
    pub lean_source: String,
    pub manifest: Lean4Manifest,
}

pub fn sha256_hex(input: &str) -> String {
    let mut h = Sha256::new();
    h.update(input.as_bytes());
    format!("{:x}", h.finalize())
}

pub fn compute_lean4_proof_sha256(
    obligation_id: &str,
    theorem_name: &str,
    statement_sha256: &str,
    proof_script: &str,
) -> String {
    let mut h = Sha256::new();
    h.update(b"taut-lean4-cert-v1\x00");
    h.update(obligation_id.as_bytes());
    h.update(b"\x00");
    h.update(theorem_name.as_bytes());
    h.update(b"\x00");
    h.update(statement_sha256.as_bytes());
    h.update(b"\x00");
    h.update(proof_script.as_bytes());
    format!("{:x}", h.finalize())
}

pub(crate) use pkg_export::{sanitize_lean_ident, sanitize_lean_ident_raw};

/// Rendering context for Lean 4 expression emission (overload resolution, `@distinct` type
/// erasure for `.from`/`.new`/`.raw`, `comptime` layout evaluation, and `@ffi.repr` `.tag()` lowering).
pub(super) struct LeanRenderCtx<'a> {
    pub(super) overloaded: &'a BTreeSet<String>,
    pub(super) distinct_types: &'a BTreeSet<String>,
    pub(super) layout: Option<&'a LayoutEngine>,
    pub(super) local_types: &'a BTreeMap<String, String>,
    pub(super) record_field_types: &'a BTreeMap<(String, String), String>,
    pub(super) repr_tag_fns: &'a BTreeMap<String, String>,
    pub(super) lifted_method_fns: &'a BTreeMap<(String, String), String>,
    pub(super) enum_variant_sets: &'a BTreeMap<String, BTreeSet<String>>,
    pub(super) ret_enum_hint: Option<&'a str>,
}

pub(super) struct CallDepCtx<'a> {
    pub(super) known_globals: &'a BTreeSet<String>,
    pub(super) overloaded: &'a BTreeSet<String>,
    pub(super) layout: Option<&'a LayoutEngine>,
    pub(super) local_types: &'a BTreeMap<String, String>,
    pub(super) record_field_types: &'a BTreeMap<(String, String), String>,
    pub(super) repr_tag_fns: &'a BTreeMap<String, String>,
    pub(super) lifted_method_fns: &'a BTreeMap<(String, String), String>,
}

use pkg_export::{
    block_uses_bitwise, block_uses_bytes_codec, build_enum_variant_sets, build_fn_local_types,
    build_fn_post_local_types,
    build_lifted_method_fn_map, build_record_field_type_map, build_repr_tag_fn_map,
    expr_is_unsigned_int, expr_uses_bitwise, expr_uses_bytes_codec, extract_ret_enum_hint,
    is_supported_lean_builtin_method, is_unsigned_scalar_name, qualify_lean_enum_variant,
    render_lean_method_call, rendered_lean_uses_bitwise_prelude, rendered_lean_uses_bytes_prelude,
    resolve_expr_type_name, resolve_match_scrutinee_enum, short_named_type,
};

fn expr_is_bitfield_value(expr: &Expr, ctx: &LeanRenderCtx<'_>) -> bool {
    let Some(layout) = ctx.layout else {
        return false;
    };
    resolve_expr_type_name(expr, ctx.local_types, ctx.record_field_types, ctx.repr_tag_fns)
        .is_some_and(|ty| {
            let short = ty.rsplit('.').next().unwrap_or(ty.as_str());
            layout.bitfields.contains_key(&ty)
                || layout
                    .bitfields
                    .keys()
                    .any(|k| k.rsplit('.').next() == Some(short))
        })
}

pub(super) fn build_distinct_type_set(program: &Program) -> BTreeSet<String> {
    let mut set = BTreeSet::new();
    for item in &program.items {
        if let Item::TypeAlias(ta) = item
            && ta.is_distinct
        {
            set.insert(ta.name.clone());
            let short = ta.name.rsplit('.').next().unwrap_or(ta.name.as_str());
            set.insert(short.to_string());
        }
    }
    set
}

fn target_distinct_name<'a>(expr: &'a Expr) -> Option<&'a str> {
    match &expr.kind {
        ExprKind::Ident(s) => Some(s.as_str()),
        ExprKind::GenericInst { expr: inner, .. } => target_distinct_name(inner),
        _ => None,
    }
}

pub(super) fn eval_layout_expr(expr: &Expr, layout: Option<&LayoutEngine>) -> Option<i64> {
    let layout = layout?;
    match &expr.kind {
        ExprKind::Comptime(blk) if blk.stmts.is_empty() => {
            blk.tail.as_deref().and_then(|t| eval_layout_expr(t, Some(layout)))
        }
        ExprKind::Call { callee, args } => {
            if let ExprKind::GenericInst { expr: inner, type_args } = &callee.kind
                && let ExprKind::Ident(name) = &inner.kind
            {
                match name.as_str() {
                    "size_of" if type_args.len() == 1 && args.is_empty() => {
                        return Some(layout.size_and_align(&type_args[0]).0 as i64);
                    }
                    "align_of" if type_args.len() == 1 && args.is_empty() => {
                        return Some(layout.size_and_align(&type_args[0]).1 as i64);
                    }
                    "offset_of" if type_args.len() == 2 && args.is_empty() => {
                        if let TypeExpr::Named { name: tname, .. } = &type_args[0]
                            && let TypeExpr::Named {
                                name: field,
                                args: fargs,
                                ..
                            } = &type_args[1]
                            && fargs.is_empty()
                        {
                            return layout.offset_of(tname, field).map(|v| v as i64);
                        }
                    }
                    "offset_of" if type_args.len() == 1 && args.len() == 1 => {
                        if let TypeExpr::Named { name: tname, .. } = &type_args[0]
                            && let ExprKind::Str(field) = &args[0].value.kind
                        {
                            return layout.offset_of(tname, field).map(|v| v as i64);
                        }
                    }
                    _ => {}
                }
            }
            None
        }
        ExprKind::Field { target, field }
            if matches!(field.as_str(), "size" | "size_bytes" | "align" | "align_bytes") =>
        {
            if let ExprKind::Field { target: ty_e, field: f } = &target.kind
                && f == "type"
                && let Some(ty) = taut_syntax::comptime::expr_as_type_expr(ty_e)
            {
                let (sz, al) = layout.size_and_align(&ty);
                return Some(if field.starts_with("size") { sz as i64 } else { al as i64 });
            }
            None
        }
        ExprKind::Cast { expr: inner, .. } => eval_layout_expr(inner, Some(layout)),
        _ => None,
    }
}

pub(super) fn eval_scalar_const_i64(
    expr: &Expr,
    distinct_types: &BTreeSet<String>,
    layout: Option<&LayoutEngine>,
) -> Option<i64> {
    if let Some(v) = eval_layout_expr(expr, layout) {
        return Some(v);
    }
    match &expr.kind {
        ExprKind::Int(iv) => Some(*iv),
        ExprKind::Unary {
            op: UnOp::Neg,
            expr: inner,
        } => eval_scalar_const_i64(inner, distinct_types, layout).and_then(|v| v.checked_neg()),
        ExprKind::Cast { expr: inner, .. } => eval_scalar_const_i64(inner, distinct_types, layout),
        ExprKind::Comptime(blk) if blk.stmts.is_empty() => blk
            .tail
            .as_deref()
            .and_then(|t| eval_scalar_const_i64(t, distinct_types, layout)),
        ExprKind::Call { callee, args } => {
            if let ExprKind::Field { target, field } = &callee.kind {
                if field == "raw" && args.is_empty() {
                    return eval_scalar_const_i64(target, distinct_types, layout);
                }
                if (field == "from" || field == "new")
                    && args.len() == 1
                    && target_distinct_name(target).is_some_and(|n| {
                        let short = n.rsplit('.').next().unwrap_or(n);
                        distinct_types.contains(n) || distinct_types.contains(short)
                    })
                {
                    return eval_scalar_const_i64(&args[0].value, distinct_types, layout);
                }
            }
            None
        }
        _ => None,
    }
}

fn build_refined_alias_map(program: &Program) -> RefinedAliasMap {
    let mut raw: BTreeMap<String, (&TypeExpr, Option<&Expr>)> = BTreeMap::new();
    for item in &program.items {
        if let Item::TypeAlias(ta) = item {
            raw.entry(ta.name.clone())
                .or_insert((&ta.base, ta.predicate.as_ref()));
            let short = ta.name.rsplit('.').next().unwrap_or(ta.name.as_str());
            if short != ta.name {
                raw.entry(short.to_string())
                    .or_insert((&ta.base, ta.predicate.as_ref()));
            }
        }
    }
    let mut resolved = RefinedAliasMap::new();
    for name in raw.keys() {
        let mut cur_name = name.as_str();
        let mut preds: Vec<Expr> = Vec::new();
        let mut visited = BTreeSet::new();
        let mut final_base: Option<TypeExpr> = None;
        while visited.insert(cur_name.to_string()) {
            let Some(&(base, pred)) = raw.get(cur_name) else {
                break;
            };
            if let Some(p) = pred {
                preds.push(subst_ident_in_expr(p, "self", "value"));
            }
            if let TypeExpr::Named {
                name: bname,
                args,
                ..
            } = base
                && args.is_empty()
                && raw.contains_key(bname.as_str())
            {
                cur_name = bname.as_str();
                continue;
            }
            final_base = Some(base.clone());
            break;
        }
        if let Some(base) = final_base {
            preds.reverse();
            resolved.insert(name.clone(), (base, preds));
        }
    }
    resolved
}

fn render_lean_type_inner(ty: &TypeExpr, refined_aliases: Option<&RefinedAliasMap>) -> String {
    match ty {
        TypeExpr::Named { name, args, .. } => {
            if let Some(aliases) = refined_aliases {
                let short = name.rsplit('.').next().unwrap_or(name.as_str());
                if let Some((base, _)) = aliases.get(name).or_else(|| aliases.get(short)) {
                    // Erase both non-generic aliases and phantom-generic `@distinct` aliases
                    // (e.g. `@distinct pub type Id[T] = Int32`).
                    if args.is_empty()
                        || matches!(
                            base,
                            TypeExpr::Named { name: bn, .. }
                                if matches!(
                                    bn.as_str(),
                                    "Int" | "Int64" | "Int32" | "Int16" | "Int8"
                                        | "UInt64" | "UInt32" | "UInt16" | "UInt8"
                                        | "USize" | "ISize" | "Bool" | "Text" | "String"
                                        | "Float" | "Float64" | "Float32" | "Unit" | "Bytes"
                                        | "Ptr" | "MutPtr" | "CStr"
                                )
                        )
                    {
                        return render_lean_type_inner(base, Some(aliases));
                    }
                }
            }
            let base = match name.as_str() {
                "Int" | "Int64" | "Int32" | "Int16" | "Int8" | "UInt64" | "UInt32" | "UInt16"
                | "UInt8" | "USize" | "ISize" | "Float16" | "BFloat16" | "AtomicInt" => {
                    "Int".to_string()
                }
                "Bool" => "Bool".to_string(),
                "Text" | "String" => "String".to_string(),
                "Unit" | "Void" => "Unit".to_string(),
                "Float" | "Float64" | "Float32" => "Float".to_string(),
                "Bytes" => "Bytes".to_string(),
                "BytesSlice" => "BytesSlice".to_string(),
                "Ptr" | "MutPtr" | "CStr" | "Mutex" | "Channel" => return "Int".to_string(),
                "List" | "GhostSeq" | "Deque" | "Span" | "MutSpan" => {
                    let elem = args
                        .first()
                        .map(|a| render_lean_type_inner(a, refined_aliases))
                        .unwrap_or_else(|| "Int".into());
                    return format!("(List {})", elem);
                }
                "Option" => {
                    let elem = args
                        .first()
                        .map(|a| render_lean_type_inner(a, refined_aliases))
                        .unwrap_or_else(|| "Int".into());
                    return format!("(Option {})", elem);
                }
                "Result" => {
                    let ok = args
                        .first()
                        .map(|a| render_lean_type_inner(a, refined_aliases))
                        .unwrap_or_else(|| "Int".into());
                    let err = args
                        .get(1)
                        .map(|a| render_lean_type_inner(a, refined_aliases))
                        .unwrap_or_else(|| "String".into());
                    return format!("(TautResult {} {})", ok, err);
                }
                "Map" => {
                    let k = args
                        .first()
                        .map(|a| render_lean_type_inner(a, refined_aliases))
                        .unwrap_or_else(|| "Int".into());
                    let v = args
                        .get(1)
                        .map(|a| render_lean_type_inner(a, refined_aliases))
                        .unwrap_or_else(|| "Int".into());
                    return format!("(Map {} {})", k, v);
                }
                "Set" => {
                    let k = args
                        .first()
                        .map(|a| render_lean_type_inner(a, refined_aliases))
                        .unwrap_or_else(|| "Int".into());
                    return format!("(Set {})", k);
                }
                "GhostMap" => {
                    let k = args
                        .first()
                        .map(|a| render_lean_type_inner(a, refined_aliases))
                        .unwrap_or_else(|| "Int".into());
                    let v = args
                        .get(1)
                        .map(|a| render_lean_type_inner(a, refined_aliases))
                        .unwrap_or_else(|| "Int".into());
                    return format!("(TautGhostMap {} {})", k, v);
                }
                "GhostSet" => {
                    let k = args
                        .first()
                        .map(|a| render_lean_type_inner(a, refined_aliases))
                        .unwrap_or_else(|| "Int".into());
                    return format!("(TautGhostSet {})", k);
                }
                "GhostMultiset" => {
                    let k = args
                        .first()
                        .map(|a| render_lean_type_inner(a, refined_aliases))
                        .unwrap_or_else(|| "Int".into());
                    return format!("(TautGhostMultiset {})", k);
                }
                other => {
                    let short = other.rsplit('.').next().unwrap_or(other);
                    sanitize_lean_ident(short)
                }
            };
            if args.is_empty() {
                base
            } else {
                let rendered: Vec<String> = args
                    .iter()
                    .map(|a| render_lean_type_inner(a, refined_aliases))
                    .collect();
                format!("({} {})", base, rendered.join(" "))
            }
        }
        TypeExpr::Tuple(es, _) => {
            if es.is_empty() {
                "Unit".to_string()
            } else {
                let parts: Vec<String> = es
                    .iter()
                    .map(|e| render_lean_type_inner(e, refined_aliases))
                    .collect();
                format!("({})", parts.join(" × "))
            }
        }
        TypeExpr::Array { elem, .. } => {
            format!("(List {})", render_lean_type_inner(elem, refined_aliases))
        }
        TypeExpr::Fn { params, ret, .. } => {
            let mut parts: Vec<String> = params
                .iter()
                .map(|p| render_lean_type_inner(p, refined_aliases))
                .collect();
            let r = ret
                .as_deref()
                .map(|t| render_lean_type_inner(t, refined_aliases))
                .unwrap_or_else(|| "Unit".into());
            parts.push(r);
            format!("({})", parts.join(" → "))
        }
        TypeExpr::Dyn { interface, .. } => sanitize_lean_ident(interface),
    }
}

fn render_lean_type(ty: &TypeExpr) -> String {
    render_lean_type_inner(ty, None)
}

pub(super) fn render_lean_type_erased(ty: &TypeExpr, refined_aliases: &RefinedAliasMap) -> String {
    render_lean_type_inner(ty, Some(refined_aliases))
}

fn map_lean_ctor_name(name: &str) -> Option<&'static str> {
    match name {
        "Some" | "Option.Some" => Some("Option.some"),
        "None" | "Option.None" => Some("Option.none"),
        "Ok" | "Result.Ok" => Some("TautResult.Ok"),
        "Err" | "Result.Err" => Some("TautResult.Err"),
        _ => None,
    }
}

fn render_pattern_cond_with_enum(
    sc: &str,
    pat: &Pattern,
    scrutinee_enum: Option<&str>,
    enum_variant_sets: &BTreeMap<String, BTreeSet<String>>,
) -> Option<String> {
    match pat {
        Pattern::Wildcard(_) => Some("True".to_string()),
        Pattern::Int(n, _) => {
            let ns = if *n < 0 { format!("({})", n) } else { n.to_string() };
            Some(format!("({} = {})", sc, ns))
        }
        Pattern::Bool(b, _) => Some(format!("({} = {})", sc, if *b { "true" } else { "false" })),
        Pattern::Str(s, _) => Some(format!("({} = {:?})", sc, s)),
        Pattern::Ident(s, _) => {
            let v = if let Some(mapped) = map_lean_ctor_name(s) {
                mapped.to_string()
            } else if let Some(q) = qualify_lean_enum_variant(s, scrutinee_enum, enum_variant_sets)
            {
                q
            } else {
                sanitize_lean_ident(s)
            };
            Some(format!("({} = {})", sc, v))
        }
        Pattern::Variant {
            name,
            binding: None,
            ..
        } => {
            let v = if let Some(mapped) = map_lean_ctor_name(name) {
                mapped.to_string()
            } else if let Some(q) =
                qualify_lean_enum_variant(name, scrutinee_enum, enum_variant_sets)
            {
                q
            } else {
                name.split('.')
                    .map(sanitize_lean_ident)
                    .collect::<Vec<_>>()
                    .join(".")
            };
            Some(format!("({} = {})", sc, v))
        }
        Pattern::Range {
            start,
            end,
            inclusive,
            ..
        } => {
            let los = if *start < 0 {
                format!("({})", start)
            } else {
                start.to_string()
            };
            let his = if *end < 0 {
                format!("({})", end)
            } else {
                end.to_string()
            };
            let hi_op = if *inclusive { "≤" } else { "<" };
            Some(format!("(({} ≥ {}) ∧ ({} {} {}))", sc, los, sc, hi_op, his))
        }
        Pattern::ConstRange {
            start_const,
            start_int,
            end_const,
            end_int,
            inclusive,
            ..
        } => {
            let los = if let Some(s) = start_const {
                sanitize_lean_ident(s)
            } else if let Some(n) = start_int {
                if *n < 0 { format!("({})", n) } else { n.to_string() }
            } else {
                return None;
            };
            let his = if let Some(e) = end_const {
                sanitize_lean_ident(e)
            } else if let Some(n) = end_int {
                if *n < 0 { format!("({})", n) } else { n.to_string() }
            } else {
                return None;
            };
            let hi_op = if *inclusive { "≤" } else { "<" };
            Some(format!("(({} ≥ {}) ∧ ({} {} {}))", sc, los, sc, hi_op, his))
        }
        _ => None,
    }
}

fn match_needs_if_chain(arms: &[MatchArm]) -> bool {
    arms.iter().any(|arm| {
        arm.patterns.len() > 1
            || arm
                .patterns
                .iter()
                .any(|p| matches!(p, Pattern::Range { .. } | Pattern::ConstRange { .. }))
    })
}

fn disambiguate_fn_key(name: &str, arity: usize, overloaded: &BTreeSet<String>) -> String {
    if overloaded.contains(name) {
        format!("{}_a{}", name, arity)
    } else {
        name.to_string()
    }
}

pub(super) fn render_lean_expr(expr: &Expr, prop_mode: bool) -> String {
    let empty = BTreeSet::new();
    let empty_map = BTreeMap::new();
    let empty_fields = BTreeMap::new();
    let empty_enums = BTreeMap::new();
    let ctx = LeanRenderCtx {
        overloaded: &empty,
        distinct_types: &empty,
        layout: None,
        local_types: &empty_map,
        record_field_types: &empty_fields,
        repr_tag_fns: &empty_map,
        lifted_method_fns: &empty_fields,
        enum_variant_sets: &empty_enums,
        ret_enum_hint: None,
    };
    render_lean_expr_with_ctx(expr, prop_mode, &ctx)
}

pub(super) fn render_lean_expr_with_ctx(
    expr: &Expr,
    prop_mode: bool,
    ctx: &LeanRenderCtx<'_>,
) -> String {
    if let Some(iv) = eval_layout_expr(expr, ctx.layout) {
        return if iv < 0 {
            format!("({})", iv)
        } else {
            iv.to_string()
        };
    }
    let overloaded = ctx.overloaded;
    match &expr.kind {
        ExprKind::Int(n) => {
            if *n < 0 {
                format!("({})", n)
            } else {
                n.to_string()
            }
        }
        ExprKind::Float(f) => format!("{:?}", f),
        ExprKind::Bool(b) => {
            if prop_mode {
                if *b { "True".into() } else { "False".into() }
            } else if *b {
                "true".into()
            } else {
                "false".into()
            }
        }
        ExprKind::Str(s) => format!("{:?}", s),
        ExprKind::CStr(_) => "0".to_string(),
        ExprKind::ByteStr(bytes) => {
            let parts: Vec<String> = bytes.iter().map(|b| b.to_string()).collect();
            format!("[{}]", parts.join(", "))
        }
        ExprKind::Ident(s) => {
            if let Some(mapped) = map_lean_ctor_name(s) {
                mapped.to_string()
            } else if !ctx.local_types.contains_key(s)
                && let Some(q) =
                    qualify_lean_enum_variant(s, ctx.ret_enum_hint, ctx.enum_variant_sets)
            {
                q
            } else {
                sanitize_lean_ident(s)
            }
        }
        ExprKind::Old(inner) => match &inner.kind {
            ExprKind::Ident(s) => format!("{}_old", sanitize_lean_ident_raw(s)),
            ExprKind::Field { target, field } => {
                let target_old = match &target.kind {
                    ExprKind::Ident(s) => format!("{}_old", sanitize_lean_ident_raw(s)),
                    _ => format!("{}_old", render_lean_expr_with_ctx(target, false, ctx)),
                };
                format!("({}.{})", target_old, sanitize_lean_ident(field))
            }
            _ => format!("(/* old */ {})", render_lean_expr_with_ctx(inner, false, ctx)),
        },
        ExprKind::Field { target, field } => {
            if field == "len"
                && let ExprKind::ByteStr(bytes) = &target.kind
            {
                return bytes.len().to_string();
            }
            format!(
                "{}.{}",
                render_lean_expr_with_ctx(target, false, ctx),
                sanitize_lean_ident(field)
            )
        }
        ExprKind::TupleIndex { target, index } => {
            format!(
                "{}.{}",
                render_lean_expr_with_ctx(target, false, ctx),
                index + 1
            )
        }
        ExprKind::Index { target, index } => {
            format!(
                "(tautIdx {} {})",
                render_lean_expr_with_ctx(target, false, ctx),
                render_lean_expr_with_ctx(index, false, ctx)
            )
        }
        ExprKind::Unary { op, expr: inner } => match op {
            UnOp::Neg => format!("(-{})", render_lean_expr_with_ctx(inner, false, ctx)),
            UnOp::Not => {
                if prop_mode {
                    format!("(¬ {})", render_lean_expr_with_ctx(inner, true, ctx))
                } else {
                    format!("(!{})", render_lean_expr_with_ctx(inner, false, ctx))
                }
            }
            UnOp::BitNot => format!("(-{} - 1)", render_lean_expr_with_ctx(inner, false, ctx)),
        },
        ExprKind::Binary { op, left, right } => {
            let eq_peer_enum = |peer: &Expr| -> Option<String> {
                if !matches!(op, BinOp::Eq | BinOp::Ne) || ctx.enum_variant_sets.is_empty() {
                    return None;
                }
                let ty = resolve_expr_type_name(
                    peer,
                    ctx.local_types,
                    ctx.record_field_types,
                    ctx.repr_tag_fns,
                )?;
                let short = ty.rsplit('.').next().unwrap_or(ty.as_str());
                let sanitized = sanitize_lean_ident(short);
                ctx.enum_variant_sets
                    .contains_key(&sanitized)
                    .then_some(sanitized)
            };
            let render_eq_side = |side: &Expr, peer: &Expr| -> String {
                if let ExprKind::Ident(s) = &side.kind
                    && !ctx.local_types.contains_key(s)
                    && let Some(en) = eq_peer_enum(peer)
                    && let Some(q) =
                        qualify_lean_enum_variant(s, Some(&en), ctx.enum_variant_sets)
                {
                    return q;
                }
                render_lean_expr_with_ctx(side, false, ctx)
            };
            let (l, r) = match op {
                BinOp::And | BinOp::Or | BinOp::Implies => (
                    render_lean_expr_with_ctx(left, prop_mode, ctx),
                    render_lean_expr_with_ctx(right, prop_mode, ctx),
                ),
                BinOp::Eq | BinOp::Ne => (render_eq_side(left, right), render_eq_side(right, left)),
                _ => (
                    render_lean_expr_with_ctx(left, false, ctx),
                    render_lean_expr_with_ctx(right, false, ctx),
                ),
            };
            match op {
                BinOp::Add => format!("({} + {})", l, r),
                BinOp::Sub => format!("({} - {})", l, r),
                BinOp::Mul => format!("({} * {})", l, r),
                BinOp::Div => format!("({} / {})", l, r),
                BinOp::Mod => format!("({} % {})", l, r),
                BinOp::Implies => format!("({} → {})", l, r),
                BinOp::MatMul => format!("(tautMatMul {} {})", l, r),
                BinOp::Concat => format!("({} ++ {})", l, r),
                BinOp::Eq => {
                    if prop_mode {
                        format!("({} = {})", l, r)
                    } else {
                        format!("({} == {})", l, r)
                    }
                }
                BinOp::Ne => {
                    if prop_mode {
                        format!("({} ≠ {})", l, r)
                    } else {
                        format!("({} != {})", l, r)
                    }
                }
                BinOp::Lt => {
                    if prop_mode {
                        format!("({} < {})", l, r)
                    } else {
                        format!("(decide ({} < {}))", l, r)
                    }
                }
                BinOp::Le => {
                    if prop_mode {
                        format!("({} ≤ {})", l, r)
                    } else {
                        format!("(decide ({} ≤ {}))", l, r)
                    }
                }
                BinOp::Gt => {
                    if prop_mode {
                        format!("({} > {})", l, r)
                    } else {
                        format!("(decide ({} > {}))", l, r)
                    }
                }
                BinOp::Ge => {
                    if prop_mode {
                        format!("({} ≥ {})", l, r)
                    } else {
                        format!("(decide ({} ≥ {}))", l, r)
                    }
                }
                BinOp::And => {
                    if prop_mode {
                        format!("({} ∧ {})", l, r)
                    } else {
                        format!("({} && {})", l, r)
                    }
                }
                BinOp::Or => {
                    if prop_mode {
                        format!("({} ∨ {})", l, r)
                    } else {
                        format!("({} || {})", l, r)
                    }
                }
                BinOp::BitAnd => format!("(tautBand {} {})", l, r),
                BinOp::BitOr => format!("(tautBor {} {})", l, r),
                BinOp::BitXor => format!("(tautBxor {} {})", l, r),
                BinOp::Shl => format!("(tautShl {} {})", l, r),
                BinOp::Shr => {
                    if expr_is_unsigned_int(left, ctx) {
                        format!("(tautUshr {} {})", l, r)
                    } else {
                        format!("(tautShr {} {})", l, r)
                    }
                }
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            let c = render_lean_expr_with_ctx(cond, true, ctx);
            let t = render_lean_block_with_ctx(then_block, prop_mode, ctx);
            let e = else_branch
                .as_deref()
                .map(|eb| render_lean_expr_with_ctx(eb, prop_mode, ctx))
                .unwrap_or_else(|| if prop_mode { "True".into() } else { "()".into() });
            format!("(if {} then {} else {})", c, t, e)
        }
        ExprKind::MatchPred { scrutinee, patterns } => {
            let d = taut_syntax::desugar_match_pred(scrutinee, patterns, expr.span, expr.id);
            render_lean_expr_with_ctx(&d, prop_mode, ctx)
        }
        ExprKind::Match { scrutinee, arms } => {
            let sc = render_lean_expr_with_ctx(scrutinee, false, ctx);
            let scrutinee_enum = resolve_match_scrutinee_enum(scrutinee, arms, ctx);
            if match_needs_if_chain(arms) {
                let mut acc = if prop_mode {
                    "False".to_string()
                } else {
                    "default".to_string()
                };
                for arm in arms.iter().rev() {
                    let body = render_lean_expr_with_ctx(&arm.body, prop_mode, ctx);
                    let is_catchall = arm.patterns.iter().any(|p| matches!(p, Pattern::Wildcard(_)));
                    if is_catchall {
                        acc = body;
                    } else {
                        let conds: Vec<String> = arm
                            .patterns
                            .iter()
                            .filter_map(|p| {
                                render_pattern_cond_with_enum(
                                    &sc,
                                    p,
                                    scrutinee_enum.as_deref(),
                                    ctx.enum_variant_sets,
                                )
                            })
                            .collect();
                        if conds.is_empty() {
                            acc = body;
                        } else {
                            let cond_str = if conds.len() == 1 {
                                conds[0].clone()
                            } else {
                                format!("({})", conds.join(" ∨ "))
                            };
                            acc = format!("(if {} then {} else {})", cond_str, body, acc);
                        }
                    }
                }
                return acc;
            }
            let mut rendered_arms = Vec::with_capacity(arms.len());
            for arm in arms {
                let pat = arm
                    .patterns
                    .first()
                    .map(|p| {
                        render_lean_pattern_with_enum(
                            p,
                            scrutinee_enum.as_deref(),
                            ctx.enum_variant_sets,
                        )
                    })
                    .unwrap_or_else(|| "_".to_string());
                let body = render_lean_expr_with_ctx(&arm.body, prop_mode, ctx);
                rendered_arms.push(format!("| {} => {}", pat, body));
            }
            format!("(match {} with {})", sc, rendered_arms.join(" "))
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
            render_lean_block_with_ctx(b, prop_mode, ctx)
        }
        ExprKind::Wrapping(b) => {
            let rewritten = rewrite_wrapping_block_for_lean(b);
            render_lean_block_with_ctx(&rewritten, prop_mode, ctx)
        }
        ExprKind::Call { callee, args } => {
            if let ExprKind::Field { target, field } = &callee.kind {
                if field == "raw"
                    && args.is_empty()
                    && !ctx.distinct_types.is_empty()
                    && !expr_is_bitfield_value(target, ctx)
                {
                    return render_lean_expr_with_ctx(target, prop_mode, ctx);
                }
                if (field == "from" || field == "new")
                    && args.len() == 1
                    && target_distinct_name(target).is_some_and(|n| {
                        let short = n.rsplit('.').next().unwrap_or(n);
                        ctx.distinct_types.contains(n) || ctx.distinct_types.contains(short)
                    })
                {
                    return render_lean_expr_with_ctx(&args[0].value, prop_mode, ctx);
                }
                let recv = render_lean_expr_with_ctx(target, false, ctx);
                let rargs: Vec<String> = args
                    .iter()
                    .map(|a| render_lean_expr_with_ctx(&a.value, false, ctx))
                    .collect();
                let target_ty = resolve_expr_type_name(
                    target,
                    ctx.local_types,
                    ctx.record_field_types,
                    ctx.repr_tag_fns,
                );
                return render_lean_method_call(
                    field.as_str(),
                    &recv,
                    &rargs,
                    target_ty.as_deref(),
                    ctx,
                );
            }
            let cname = match &callee.kind {
                ExprKind::Ident(s) => s.as_str(),
                _ => "",
            };
            if (cname == "len" || cname == "bytes_len") && args.len() == 1 {
                if let ExprKind::ByteStr(bytes) = &args[0].value.kind {
                    return bytes.len().to_string();
                }
                return format!(
                    "(Int.ofNat ({}).length)",
                    render_lean_expr_with_ctx(&args[0].value, false, ctx)
                );
            }
            if matches!(
                cname,
                "bytes_read_u16_le" | "bytes_read_u32_le" | "bytes_read_u64_le"
            ) && args.len() == 2
            {
                let lfn = match cname {
                    "bytes_read_u16_le" => "bytesReadU16Le",
                    "bytes_read_u32_le" => "bytesReadU32Le",
                    _ => "bytesReadU64Le",
                };
                return format!(
                    "({} {} {})",
                    lfn,
                    render_lean_expr_with_ctx(&args[0].value, false, ctx),
                    render_lean_expr_with_ctx(&args[1].value, false, ctx)
                );
            }
            if matches!(
                cname,
                "bytes_write_u16_le" | "bytes_write_u32_le" | "bytes_write_u64_le"
            ) && args.len() == 3
            {
                let lfn = match cname {
                    "bytes_write_u16_le" => "bytesWriteU16Le",
                    "bytes_write_u32_le" => "bytesWriteU32Le",
                    _ => "bytesWriteU64Le",
                };
                return format!(
                    "({} {} {} {})",
                    lfn,
                    render_lean_expr_with_ctx(&args[0].value, false, ctx),
                    render_lean_expr_with_ctx(&args[1].value, false, ctx),
                    render_lean_expr_with_ctx(&args[2].value, false, ctx)
                );
            }
            if cname == "implies" && args.len() == 2 && prop_mode {
                return format!(
                    "({} → {})",
                    render_lean_expr_with_ctx(&args[0].value, true, ctx),
                    render_lean_expr_with_ctx(&args[1].value, true, ctx)
                );
            }
            let f = if !cname.is_empty() && overloaded.contains(cname) {
                sanitize_lean_ident(&disambiguate_fn_key(cname, args.len(), overloaded))
            } else {
                render_lean_expr_with_ctx(callee, false, ctx)
            };
            if args.is_empty() {
                f
            } else {
                let rargs: Vec<String> = args
                    .iter()
                    .map(|a| render_lean_expr_with_ctx(&a.value, false, ctx))
                    .collect();
                format!("({} {})", f, rargs.join(" "))
            }
        }
        ExprKind::Quantifier {
            is_forall,
            var,
            var_ty,
            lo,
            hi,
            body,
            ..
        } => {
            let q = if *is_forall { "∀" } else { "∃" };
            let v = sanitize_lean_ident(var);
            let b = render_lean_expr_with_ctx(body, true, ctx);
            if let Some(vt) = var_ty.as_deref() {
                format!("({} ({} : {}), {})", q, v, render_lean_type(vt), b)
            } else {
                let s_str = render_lean_expr_with_ctx(lo, false, ctx);
                let e_str = render_lean_expr_with_ctx(hi, false, ctx);
                if *is_forall {
                    format!(
                        "({} ({} : Int), ({} ≤ {} ∧ {} < {}) → {})",
                        q, v, s_str, v, v, e_str, b
                    )
                } else {
                    format!(
                        "({} ({} : Int), ({} ≤ {} ∧ {} < {}) ∧ {})",
                        q, v, s_str, v, v, e_str, b
                    )
                }
            }
        }
        ExprKind::List(es) => {
            let parts: Vec<String> = es
                .iter()
                .map(|e| render_lean_expr_with_ctx(e, false, ctx))
                .collect();
            format!("[{}]", parts.join(", "))
        }
        ExprKind::Tuple(es) => {
            let parts: Vec<String> = es
                .iter()
                .map(|e| render_lean_expr_with_ctx(e, false, ctx))
                .collect();
            format!("({})", parts.join(", "))
        }
        ExprKind::RecordLit { name, fields, .. } => {
            let rname = sanitize_lean_ident(name.rsplit('.').next().unwrap_or(name));
            let fparts: Vec<String> = fields
                .iter()
                .map(|(k, v)| {
                    format!(
                        "{} := {}",
                        sanitize_lean_ident(k),
                        render_lean_expr_with_ctx(v, false, ctx)
                    )
                })
                .collect();
            format!("({{ {} }} : {})", fparts.join(", "), rname)
        }
        ExprKind::RecordUpdate {
            name, base, fields, ..
        } => {
            let rname = sanitize_lean_ident(name.rsplit('.').next().unwrap_or(name));
            let base_s = render_lean_expr_with_ctx(base, false, ctx);
            let fparts: Vec<String> = fields
                .iter()
                .map(|(k, v)| {
                    format!(
                        "{} := {}",
                        sanitize_lean_ident(k),
                        render_lean_expr_with_ctx(v, false, ctx)
                    )
                })
                .collect();
            format!("({{ {} with {} }} : {})", base_s, fparts.join(", "), rname)
        }
        ExprKind::Cast { expr: inner, .. } | ExprKind::TryCast { expr: inner, .. } => {
            render_lean_expr_with_ctx(inner, prop_mode, ctx)
        }
        ExprKind::GenericInst { expr: inner, .. } => {
            render_lean_expr_with_ctx(inner, prop_mode, ctx)
        }
        _ => {
            if prop_mode {
                "True".to_string()
            } else {
                "0".to_string()
            }
        }
    }
}

fn render_lean_pattern_with_enum(
    pat: &Pattern,
    scrutinee_enum: Option<&str>,
    enum_variant_sets: &BTreeMap<String, BTreeSet<String>>,
) -> String {
    match pat {
        Pattern::Wildcard(_) => "_".to_string(),
        Pattern::Ident(s, _) => {
            if let Some(mapped) = map_lean_ctor_name(s) {
                mapped.to_string()
            } else if let Some(en) = scrutinee_enum
                && enum_variant_sets
                    .get(en)
                    .is_some_and(|vs| vs.contains(s.as_str()))
            {
                format!("{}.{}", en, sanitize_lean_ident(s))
            } else {
                sanitize_lean_ident(s)
            }
        }
        Pattern::Int(n, _) => {
            if *n < 0 {
                format!("({})", n)
            } else {
                n.to_string()
            }
        }
        Pattern::Bool(b, _) => if *b { "true" } else { "false" }.to_string(),
        Pattern::Str(s, _) => format!("{:?}", s),
        Pattern::Variant { name, binding, .. } => {
            let v = if let Some(mapped) = map_lean_ctor_name(name) {
                mapped.to_string()
            } else if let Some(q) =
                qualify_lean_enum_variant(name, scrutinee_enum, enum_variant_sets)
            {
                q
            } else {
                name.split('.')
                    .map(sanitize_lean_ident)
                    .collect::<Vec<_>>()
                    .join(".")
            };
            match binding {
                Some(b) if b != "_" => format!("({} {})", v, sanitize_lean_ident(b)),
                Some(_) => format!("({} _)", v),
                None => v,
            }
        }
        Pattern::VariantMulti { name, patterns, .. } => {
            let v = if let Some(mapped) = map_lean_ctor_name(name) {
                mapped.to_string()
            } else if let Some(q) =
                qualify_lean_enum_variant(name, scrutinee_enum, enum_variant_sets)
            {
                q
            } else {
                name.split('.')
                    .map(sanitize_lean_ident)
                    .collect::<Vec<_>>()
                    .join(".")
            };
            if patterns.is_empty() {
                v
            } else {
                let ps: Vec<String> = patterns
                    .iter()
                    .map(|p| render_lean_pattern_with_enum(p, None, enum_variant_sets))
                    .collect();
                format!("({} {})", v, ps.join(" "))
            }
        }
        Pattern::Tuple(ps, _) => {
            let parts: Vec<String> = ps
                .iter()
                .map(|p| render_lean_pattern_with_enum(p, None, enum_variant_sets))
                .collect();
            format!("({})", parts.join(", "))
        }
        Pattern::Record { fields, .. } => {
            let parts: Vec<String> = fields
                .iter()
                .map(|(k, p)| {
                    format!(
                        "{} := {}",
                        sanitize_lean_ident(k),
                        render_lean_pattern_with_enum(p, None, enum_variant_sets)
                    )
                })
                .collect();
            if parts.is_empty() {
                "_".to_string()
            } else {
                format!("{{ {}, .. }}", parts.join(", "))
            }
        }
        _ => "_".to_string(),
    }
}

fn parse_oop_bytes_write_stmt(expr: &Expr) -> Option<(&str, &'static str, &Expr, &Expr)> {
    let ExprKind::Call { callee, args } = &expr.kind else {
        return None;
    };
    if args.len() != 2 {
        return None;
    }
    let ExprKind::Field { target, field } = &callee.kind else {
        return None;
    };
    let ExprKind::Ident(bname) = &target.kind else {
        return None;
    };
    let lean_fn = match field.as_str() {
        "write_u16_le" => "bytesWriteU16Le",
        "write_u32_le" => "bytesWriteU32Le",
        "write_u64_le" => "bytesWriteU64Le",
        _ => return None,
    };
    Some((bname.as_str(), lean_fn, &args[0].value, &args[1].value))
}

pub(super) fn render_lean_block_with_ctx(
    blk: &Block,
    prop_mode: bool,
    ctx: &LeanRenderCtx<'_>,
) -> String {
    let mut let_parts = Vec::new();
    for st in &blk.stmts {
        match st {
            Stmt::Let { name, value, .. } => {
                let_parts.push(format!(
                    "let {} := {};",
                    sanitize_lean_ident(name),
                    render_lean_expr_with_ctx(value, false, ctx)
                ));
            }
            Stmt::LetRecord { fields, value, .. } => {
                let tmp = format!("__rec_{}", let_parts.len());
                let_parts.push(format!("let {} := {};", tmp, render_lean_expr_with_ctx(value, false, ctx)));
                for (fname, bname, _) in fields {
                    if bname != "_" {
                        let_parts.push(format!("let {} := ({}.{});", sanitize_lean_ident(bname), tmp, sanitize_lean_ident(fname)));
                    }
                }
            }
            Stmt::Expr { expr, .. } => {
                if let Some((bname, lean_fn, off, val)) = parse_oop_bytes_write_stmt(expr) {
                    let b_san = sanitize_lean_ident(bname);
                    let_parts.push(format!(
                        "let {} := ({} {} {} {});",
                        b_san,
                        lean_fn,
                        b_san,
                        render_lean_expr_with_ctx(off, false, ctx),
                        render_lean_expr_with_ctx(val, false, ctx),
                    ));
                }
            }
            Stmt::Return { value: Some(v), .. } => {
                let ret = render_lean_expr_with_ctx(v, prop_mode, ctx);
                if let_parts.is_empty() {
                    return ret;
                }
                return format!("({} {})", let_parts.join(" "), ret);
            }
            _ => {}
        }
    }
    let tail = blk
        .tail
        .as_deref()
        .map(|t| render_lean_expr_with_ctx(t, prop_mode, ctx))
        .unwrap_or_else(|| if prop_mode { "True".into() } else { "()".into() });
    if let_parts.is_empty() {
        tail
    } else {
        format!("({} {})", let_parts.join(" "), tail)
    }
}

fn rewrite_wrapping_expr_for_lean(expr: &Expr) -> Expr {
    let mut e = expr.clone();
    match &mut e.kind {
        ExprKind::Binary { op, left, right } => {
            let nl = rewrite_wrapping_expr_for_lean(left);
            let nr = rewrite_wrapping_expr_for_lean(right);
            if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
                let m = match op {
                    BinOp::Add => "wrapping_add",
                    BinOp::Sub => "wrapping_sub",
                    _ => "wrapping_mul",
                };
                return Expr::new(
                    ExprKind::Call {
                        callee: Box::new(Expr::new(
                            ExprKind::Field {
                                target: Box::new(nl),
                                field: m.to_string(),
                            },
                            e.span,
                        )),
                        args: vec![CallArg {
                            name: None,
                            value: nr,
                        }],
                    },
                    e.span,
                );
            }
            *left = Box::new(nl);
            *right = Box::new(nr);
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. }
        | ExprKind::GenericInst { expr: inner, .. } => {
            *inner = Box::new(rewrite_wrapping_expr_for_lean(inner));
        }
        ExprKind::Call { callee, args } => {
            *callee = Box::new(rewrite_wrapping_expr_for_lean(callee));
            for a in args {
                a.value = rewrite_wrapping_expr_for_lean(&a.value);
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            *cond = Box::new(rewrite_wrapping_expr_for_lean(cond));
            *then_block = rewrite_wrapping_block_for_lean(then_block);
            if let Some(eb) = else_branch {
                *eb = Box::new(rewrite_wrapping_expr_for_lean(eb));
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
            *b = rewrite_wrapping_block_for_lean(b);
        }
        _ => {}
    }
    e
}

fn rewrite_wrapping_block_for_lean(blk: &Block) -> Block {
    let mut b = blk.clone();
    for st in &mut b.stmts {
        match st {
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::LetRecord { value, .. }
            | Stmt::Assign { value, .. }
            | Stmt::Expr { expr: value, .. } => {
                *value = rewrite_wrapping_expr_for_lean(value);
            }
            Stmt::Return { value: Some(v), .. } => {
                *v = rewrite_wrapping_expr_for_lean(v);
            }
            _ => {}
        }
    }
    if let Some(t) = &mut b.tail {
        *t = Box::new(rewrite_wrapping_expr_for_lean(t));
    }
    b
}

fn is_simple_pure_body(blk: &Block) -> bool {
    let mut mut_vars = BTreeSet::new();
    for st in &blk.stmts {
        match st {
            Stmt::Let { is_mut: false, .. }
            | Stmt::LetRecord { is_mut: false, .. }
            | Stmt::Return { .. }
            | Stmt::Ghost { .. }
            | Stmt::Assert { .. } => {}
            Stmt::Let {
                is_mut: true, name, ..
            } => {
                mut_vars.insert(name.as_str());
            }
            Stmt::Expr { expr, .. }
                if parse_oop_bytes_write_stmt(expr)
                    .is_some_and(|(b, _, _, _)| mut_vars.contains(b)) => {}
            _ => return false,
        }
    }
    blk.tail.is_some()
        || blk
            .stmts
            .iter()
            .any(|s| matches!(s, Stmt::Return { value: Some(_), .. }))
}

pub(super) fn expr_mentions_ident(expr: &Expr, target: &str) -> bool {
    match &expr.kind {
        ExprKind::Ident(s) => s == target,
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index {
            target: left,
            index: right,
        }
        | ExprKind::Range {
            start: left,
            end: right,
        } => expr_mentions_ident(left, target) || expr_mentions_ident(right, target),
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Old(e)
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. } => expr_mentions_ident(e, target),
        ExprKind::Call { callee, args } => {
            expr_mentions_ident(callee, target)
                || args.iter().any(|a| expr_mentions_ident(&a.value, target))
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            expr_mentions_ident(cond, target)
                || block_mentions_ident(then_block, target)
                || else_branch
                    .as_deref()
                    .is_some_and(|e| expr_mentions_ident(e, target))
        }
        ExprKind::MatchPred { scrutinee, .. } => expr_mentions_ident(scrutinee, target),
        ExprKind::Match { scrutinee, arms } => {
            expr_mentions_ident(scrutinee, target)
                || arms.iter().any(|a| expr_mentions_ident(&a.body, target))
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
            block_mentions_ident(b, target)
        }
        ExprKind::Quantifier { lo, hi, body, .. } => {
            expr_mentions_ident(lo, target)
                || expr_mentions_ident(hi, target)
                || expr_mentions_ident(body, target)
        }
        ExprKind::List(es) | ExprKind::Tuple(es) => {
            es.iter().any(|e| expr_mentions_ident(e, target))
        }
        ExprKind::RecordLit { fields, .. } => {
            fields.iter().any(|(_, v)| expr_mentions_ident(v, target))
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            expr_mentions_ident(base, target)
                || fields.iter().any(|(_, v)| expr_mentions_ident(v, target))
        }
        _ => false,
    }
}

fn block_mentions_ident(blk: &Block, target: &str) -> bool {
    for st in &blk.stmts {
        match st {
            Stmt::Let { value, .. } => {
                if expr_mentions_ident(value, target) {
                    return true;
                }
            }
            Stmt::Return { value: Some(v), .. } => {
                if expr_mentions_ident(v, target) {
                    return true;
                }
            }
            Stmt::Expr { expr, .. } => {
                if expr_mentions_ident(expr, target) {
                    return true;
                }
            }
            _ => {}
        }
    }
    blk.tail
        .as_deref()
        .is_some_and(|t| expr_mentions_ident(t, target))
}

/// Collects direct function call dependencies and rejects expressions using unmodeled host/stdlib
/// methods (e.g. `Float32.from_bits`, `.to_bits`, `.display`, `.to_text`, unmapped intrinsics)
/// so unrelated transitive helper functions never break Lean 4 compilation.
fn collect_expr_call_deps(
    expr: &Expr,
    dctx: &CallDepCtx<'_>,
    locals: &BTreeSet<String>,
    deps: &mut BTreeSet<String>,
) -> bool {
    let known_globals = dctx.known_globals;
    let overloaded = dctx.overloaded;
    match &expr.kind {
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::CStr(_)
        | ExprKind::ByteStr(_) => true,
        ExprKind::Ident(s) => {
            if locals.contains(s)
                || known_globals.contains(s)
                || map_lean_ctor_name(s).is_some()
                || matches!(s.as_str(), "result" | "self" | "value")
            {
                true
            } else {
                deps.insert(disambiguate_fn_key(s, 0, overloaded));
                true
            }
        }
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index {
            target: left,
            index: right,
        } => {
            collect_expr_call_deps(left, dctx, locals, deps)
                && collect_expr_call_deps(right, dctx, locals, deps)
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Old(e)
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::GenericInst { expr: e, .. } => collect_expr_call_deps(e, dctx, locals, deps),
        ExprKind::Field { target, field } => {
            if let ExprKind::Ident(tname) = &target.kind
                && matches!(
                    tname.as_str(),
                    "Float" | "Float32" | "Float64" | "Int" | "Bytes" | "Text"
                )
            {
                return false;
            }
            if matches!(
                field.as_str(),
                "from_bits" | "to_bits" | "display" | "to_text" | "parse_int" | "slice" | "byte_at"
            ) {
                return false;
            }
            collect_expr_call_deps(target, dctx, locals, deps)
        }
        ExprKind::Call { callee, args } => {
            if let ExprKind::Field { target, field } = &callee.kind {
                if field == "raw" && args.is_empty() {
                    return collect_expr_call_deps(target, dctx, locals, deps);
                }
                if (field == "from" || field == "new")
                    && args.len() == 1
                    && target_distinct_name(target).is_some_and(|n| {
                        let short = n.rsplit('.').next().unwrap_or(n);
                        known_globals.contains(n) || known_globals.contains(short)
                    })
                {
                    return collect_expr_call_deps(&args[0].value, dctx, locals, deps);
                }
                let target_ty = resolve_expr_type_name(
                    target,
                    dctx.local_types,
                    dctx.record_field_types,
                    dctx.repr_tag_fns,
                );
                if field == "tag" && args.is_empty() {
                    if let Some(enum_ty) = target_ty
                        && let Some(tag_fn) = dctx.repr_tag_fns.get(&enum_ty)
                    {
                        deps.insert(tag_fn.clone());
                    }
                    return collect_expr_call_deps(target, dctx, locals, deps);
                }
                if !is_supported_lean_builtin_method(
                    field.as_str(),
                    args.len(),
                    target_ty.as_deref(),
                    dctx.layout,
                ) {
                    if let Some(ty_name) = target_ty.as_deref()
                        && let Some(lifted) =
                            dctx.lifted_method_fns.get(&(ty_name.to_string(), field.clone()))
                    {
                        deps.insert(lifted.clone());
                        return collect_expr_call_deps(target, dctx, locals, deps)
                            && args
                                .iter()
                                .all(|a| collect_expr_call_deps(&a.value, dctx, locals, deps));
                    }
                    return false;
                }
                return collect_expr_call_deps(target, dctx, locals, deps)
                    && args
                        .iter()
                        .all(|a| collect_expr_call_deps(&a.value, dctx, locals, deps));
            }
            if let ExprKind::GenericInst { expr: inner, .. } = &callee.kind
                && let ExprKind::Ident(cname) = &inner.kind
                && matches!(cname.as_str(), "size_of" | "align_of" | "offset_of")
            {
                return true;
            }
            if let ExprKind::Ident(cname) = &callee.kind {
                if !matches!(
                    cname.as_str(),
                    "len"
                        | "bytes_len"
                        | "bytes_read_u16_le"
                        | "bytes_read_u32_le"
                        | "bytes_read_u64_le"
                        | "bytes_write_u16_le"
                        | "bytes_write_u32_le"
                        | "bytes_write_u64_le"
                        | "implies"
                        | "size_of"
                        | "align_of"
                        | "offset_of"
                ) && map_lean_ctor_name(cname).is_none()
                    && !known_globals.contains(cname)
                    && !locals.contains(cname)
                {
                    deps.insert(disambiguate_fn_key(cname, args.len(), overloaded));
                }
            } else if !collect_expr_call_deps(callee, dctx, locals, deps) {
                return false;
            }
            args.iter()
                .all(|a| collect_expr_call_deps(&a.value, dctx, locals, deps))
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            collect_expr_call_deps(cond, dctx, locals, deps)
                && collect_block_call_deps(then_block, dctx, locals, deps)
                && else_branch
                    .as_deref()
                    .is_none_or(|e| collect_expr_call_deps(e, dctx, locals, deps))
        }
        ExprKind::MatchPred { scrutinee, .. } => collect_expr_call_deps(scrutinee, dctx, locals, deps),
        ExprKind::Match { scrutinee, arms } => {
            if !collect_expr_call_deps(scrutinee, dctx, locals, deps) {
                return false;
            }
            for arm in arms {
                let mut arm_locals = locals.clone();
                for pat in &arm.patterns {
                    collect_pattern_bindings(pat, &mut arm_locals);
                }
                if !collect_expr_call_deps(&arm.body, dctx, &arm_locals, deps) {
                    return false;
                }
            }
            true
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
            collect_block_call_deps(b, dctx, locals, deps)
        }
        ExprKind::Quantifier {
            var, lo, hi, body, ..
        } => {
            let mut q_locals = locals.clone();
            q_locals.insert(var.clone());
            collect_expr_call_deps(lo, dctx, locals, deps)
                && collect_expr_call_deps(hi, dctx, locals, deps)
                && collect_expr_call_deps(body, dctx, &q_locals, deps)
        }
        ExprKind::List(es) | ExprKind::Tuple(es) => {
            es.iter().all(|e| collect_expr_call_deps(e, dctx, locals, deps))
        }
        ExprKind::RecordLit { fields, .. } => fields
            .iter()
            .all(|(_, v)| collect_expr_call_deps(v, dctx, locals, deps)),
        ExprKind::RecordUpdate { base, fields, .. } => {
            collect_expr_call_deps(base, dctx, locals, deps)
                && fields
                    .iter()
                    .all(|(_, v)| collect_expr_call_deps(v, dctx, locals, deps))
        }
        _ => false,
    }
}

fn collect_pattern_bindings(pat: &Pattern, out: &mut BTreeSet<String>) {
    match pat {
        Pattern::Ident(s, _) => {
            if map_lean_ctor_name(s).is_none()
                && s.chars().next().is_some_and(|c| c.is_ascii_lowercase())
            {
                out.insert(s.clone());
            }
        }
        Pattern::Variant { binding: Some(b), .. } if b != "_" => {
            out.insert(b.clone());
        }
        Pattern::VariantMulti { patterns, .. } | Pattern::Tuple(patterns, _) => {
            for p in patterns {
                collect_pattern_bindings(p, out);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                collect_pattern_bindings(p, out);
            }
        }
        _ => {}
    }
}

fn collect_block_call_deps(
    blk: &Block,
    dctx: &CallDepCtx<'_>,
    locals: &BTreeSet<String>,
    deps: &mut BTreeSet<String>,
) -> bool {
    let mut cur_locals = locals.clone();
    let mut cur_types = dctx.local_types.clone();
    for st in &blk.stmts {
        let step_ctx = CallDepCtx {
            local_types: &cur_types,
            ..*dctx
        };
        match st {
            Stmt::Let { name, ty, value, .. } => {
                if !collect_expr_call_deps(value, &step_ctx, &cur_locals, deps) {
                    return false;
                }
                cur_locals.insert(name.clone());
                let resolved = ty.as_ref().and_then(short_named_type).or_else(|| {
                    resolve_expr_type_name(
                        value,
                        &cur_types,
                        dctx.record_field_types,
                        dctx.repr_tag_fns,
                    )
                });
                if let Some(t) = resolved {
                    cur_types.insert(name.clone(), t);
                }
            }
            Stmt::LetRecord { fields, value, .. } => {
                if !collect_expr_call_deps(value, &step_ctx, &cur_locals, deps) {
                    return false;
                }
                for (_, bname, _) in fields {
                    if bname != "_" { cur_locals.insert(bname.clone()); }
                }
            }
            Stmt::Return { value: Some(v), .. } => {
                if !collect_expr_call_deps(v, &step_ctx, &cur_locals, deps) {
                    return false;
                }
            }
            Stmt::Expr { expr, .. } => {
                if let Some((bname, _, off, val)) = parse_oop_bytes_write_stmt(expr) {
                    if !cur_locals.contains(bname)
                        || !collect_expr_call_deps(off, &step_ctx, &cur_locals, deps)
                        || !collect_expr_call_deps(val, &step_ctx, &cur_locals, deps)
                    {
                        return false;
                    }
                } else {
                    return false;
                }
            }
            Stmt::Ghost { .. } | Stmt::Assert { .. } | Stmt::Return { value: None, .. } => {}
            _ => return false,
        }
    }
    let tail_ctx = CallDepCtx {
        local_types: &cur_types,
        ..*dctx
    };
    blk.tail
        .as_deref()
        .is_none_or(|t| collect_expr_call_deps(t, &tail_ctx, &cur_locals, deps))
}

pub(super) fn collect_type_named_refs(ty: &TypeExpr, out: &mut BTreeSet<String>) {
    match ty {
        TypeExpr::Named { name, args, .. } => {
            let short = name.rsplit('.').next().unwrap_or(name.as_str());
            out.insert(short.to_string());
            for a in args {
                collect_type_named_refs(a, out);
            }
        }
        TypeExpr::Tuple(es, _) => {
            for e in es {
                collect_type_named_refs(e, out);
            }
        }
        TypeExpr::Array { elem, .. } => collect_type_named_refs(elem, out),
        TypeExpr::Fn { params, ret, .. } => {
            for p in params {
                collect_type_named_refs(p, out);
            }
            if let Some(r) = ret {
                collect_type_named_refs(r, out);
            }
        }
        TypeExpr::Dyn { interface, .. } => {
            out.insert(interface.clone());
        }
    }
}

fn type_contains_fn_or_dyn(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Fn { .. } | TypeExpr::Dyn { .. } => true,
        TypeExpr::Named { args, .. } => args.iter().any(type_contains_fn_or_dyn),
        TypeExpr::Tuple(es, _) => es.iter().any(type_contains_fn_or_dyn),
        TypeExpr::Array { elem, .. } => type_contains_fn_or_dyn(elem),
    }
}

fn render_kernel_term_to_lean4(term: &Term, bvars: &[String]) -> String {
    match term {
        Term::Sort(l) => {
            if l.is_zero() {
                "Prop".to_string()
            } else if l.as_nat() == Some(1) {
                "Type".to_string()
            } else if let Some(n) = l.as_nat() {
                format!("Type {}", n - 1)
            } else {
                format!("Sort {}", render_kernel_level(l))
            }
        }
        Term::BVar(i) => {
            let idx = *i as usize;
            if idx < bvars.len() {
                bvars[bvars.len() - 1 - idx].clone()
            } else {
                format!("_bv{}", i)
            }
        }
        Term::FVar(id) => format!("_fv{}", id),
        Term::Const(name, _) => match name.as_str() {
            "Eq" => "@Eq".to_string(),
            "Eq.refl" => "@Eq.refl".to_string(),
            "Eq.rec" => "@Eq.rec".to_string(),
            "Nat.rec" => "@Nat.rec".to_string(),
            "And.intro" => "@And.intro".to_string(),
            "And.rec" => "@And.rec".to_string(),
            "Or.inl" => "@Or.inl".to_string(),
            "Or.inr" => "@Or.inr".to_string(),
            "Or.rec" => "@Or.rec".to_string(),
            "False.rec" => "@False.rec".to_string(),
            "Exists" => "@Exists".to_string(),
            "Exists.intro" => "@Exists.intro".to_string(),
            "Exists.rec" => "@Exists.rec".to_string(),
            "Nat" | "Nat.zero" | "Nat.succ" | "True" | "True.intro" | "False" | "And" | "Or"
            | "nat_add" | "nat_mul" | "nat_le" => name.clone(),
            other => sanitize_lean_ident(other),
        },
        Term::App(_, _) => {
            let (head, args) = term.split_app();
            let h = render_kernel_term_to_lean4(head, bvars);
            let mut parts = Vec::with_capacity(args.len() + 1);
            parts.push(h);
            for a in args {
                let s = render_kernel_term_to_lean4(a, bvars);
                if s.contains(' ') && !(s.starts_with('(') && s.ends_with(')')) {
                    parts.push(format!("({})", s));
                } else {
                    parts.push(s);
                }
            }
            format!("({})", parts.join(" "))
        }
        Term::Lam(name, dom, body) => {
            let base = if name == "_" || name.is_empty() {
                "x".to_string()
            } else {
                sanitize_lean_ident_raw(name)
            };
            let fresh = format!("_v{}_{}", bvars.len(), base);
            let dom_s = render_kernel_term_to_lean4(dom, bvars);
            let mut next = bvars.to_vec();
            next.push(fresh.clone());
            let body_s = render_kernel_term_to_lean4(body, &next);
            format!("(fun ({} : {}) => {})", fresh, dom_s, body_s)
        }
        Term::Pi(name, dom, cod) => {
            let dom_s = render_kernel_term_to_lean4(dom, bvars);
            let uses_bvar0 = cod.has_loose_bvar(0);
            if !uses_bvar0 {
                let mut next = bvars.to_vec();
                next.push(format!("_u{}", bvars.len()));
                let cod_s = render_kernel_term_to_lean4(cod, &next);
                format!("({} → {})", dom_s, cod_s)
            } else {
                let base = if name == "_" || name.is_empty() {
                    "x".to_string()
                } else {
                    sanitize_lean_ident_raw(name)
                };
                let fresh = format!("_v{}_{}", bvars.len(), base);
                let mut next = bvars.to_vec();
                next.push(fresh.clone());
                let cod_s = render_kernel_term_to_lean4(cod, &next);
                format!("(∀ ({} : {}), {})", fresh, dom_s, cod_s)
            }
        }
        Term::Let(name, ty, val, body) => {
            let base = if name == "_" || name.is_empty() {
                "x".to_string()
            } else {
                sanitize_lean_ident_raw(name)
            };
            let fresh = format!("_v{}_{}", bvars.len(), base);
            let ty_s = render_kernel_term_to_lean4(ty, bvars);
            let val_s = render_kernel_term_to_lean4(val, bvars);
            let mut next = bvars.to_vec();
            next.push(fresh.clone());
            let body_s = render_kernel_term_to_lean4(body, &next);
            format!("(let {} : {} := {}; {})", fresh, ty_s, val_s, body_s)
        }
        Term::Fix { name, .. } => sanitize_lean_ident(name),
    }
}

fn render_kernel_level(l: &Level) -> String {
    match l {
        Level::Zero => "0".to_string(),
        Level::Succ(inner) => {
            if let Some(n) = l.as_nat() {
                n.to_string()
            } else {
                format!("({} + 1)", render_kernel_level(inner))
            }
        }
        Level::Max(a, b) => format!("(max {} {})", render_kernel_level(a), render_kernel_level(b)),
        Level::IMax(a, b) => {
            format!("(imax {} {})", render_kernel_level(a), render_kernel_level(b))
        }
        Level::Param(p) => p.clone(),
    }
}

fn is_layer3_proof_fn(f: &FnDecl) -> bool {
    f.attrs.iter().any(|a| a.name == "proof.fn")
        || (f.body.tail.is_none()
            && !f.body.stmts.is_empty()
            && f.body
                .stmts
                .iter()
                .all(|s| matches!(s, Stmt::Ghost { proof_steps: Some(_), .. })))
}

fn expr_uses_old_recursive(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Old(_) => true,
        ExprKind::Binary { left, right, .. }
        | ExprKind::Range {
            start: left,
            end: right,
        } => expr_uses_old_recursive(left) || expr_uses_old_recursive(right),
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. } => expr_uses_old_recursive(e),
        ExprKind::Index { target, index } => {
            expr_uses_old_recursive(target) || expr_uses_old_recursive(index)
        }
        ExprKind::Call { callee, args } => {
            expr_uses_old_recursive(callee)
                || args.iter().any(|a| expr_uses_old_recursive(&a.value))
        }
        ExprKind::Quantifier { lo, hi, body, .. } => {
            expr_uses_old_recursive(lo)
                || expr_uses_old_recursive(hi)
                || expr_uses_old_recursive(body)
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            expr_uses_old_recursive(cond)
                || then_block
                    .tail
                    .as_deref()
                    .is_some_and(expr_uses_old_recursive)
                || else_branch
                    .as_deref()
                    .is_some_and(expr_uses_old_recursive)
        }
        _ => false,
    }
}



pub(super) fn subst_ident_in_expr(expr: &Expr, from: &str, to: &str) -> Expr {
    let mut out = expr.clone();
    match &mut out.kind {
        ExprKind::Ident(s) if s == from => {
            *s = to.to_string();
        }
        ExprKind::Binary { left, right, .. } => {
            *left = Box::new(subst_ident_in_expr(left, from, to));
            *right = Box::new(subst_ident_in_expr(right, from, to));
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. }
        | ExprKind::Field { target: inner, .. }
        | ExprKind::Old(inner) => {
            *inner = Box::new(subst_ident_in_expr(inner, from, to));
        }
        ExprKind::Call { callee, args } => {
            *callee = Box::new(subst_ident_in_expr(callee, from, to));
            for a in args {
                a.value = subst_ident_in_expr(&a.value, from, to);
            }
        }
        _ => {}
    }
    out
}

fn prefix_record_fields_in_expr(expr: &Expr, fields: &BTreeSet<String>) -> Expr {
    let mut out = expr.clone();
    match &mut out.kind {
        ExprKind::Ident(s) if fields.contains(s.as_str()) => {
            let fname = s.clone();
            out.kind = ExprKind::Field {
                target: Box::new(Expr {
                    kind: ExprKind::Ident("self".into()),
                    span: expr.span,
                    id: Default::default(),
                }),
                field: fname,
            };
        }
        ExprKind::Binary { left, right, .. } => {
            *left = Box::new(prefix_record_fields_in_expr(left, fields));
            *right = Box::new(prefix_record_fields_in_expr(right, fields));
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. }
        | ExprKind::Field { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. } => {
            *inner = Box::new(prefix_record_fields_in_expr(inner, fields));
        }
        ExprKind::Index { target, index } => {
            *target = Box::new(prefix_record_fields_in_expr(target, fields));
            *index = Box::new(prefix_record_fields_in_expr(index, fields));
        }
        ExprKind::Call { callee, args } => {
            if !matches!(&callee.kind, ExprKind::Ident(_)) {
                *callee = Box::new(prefix_record_fields_in_expr(callee, fields));
            }
            for a in args {
                a.value = prefix_record_fields_in_expr(&a.value, fields);
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            *cond = Box::new(prefix_record_fields_in_expr(cond, fields));
            if let Some(t) = &mut then_block.tail {
                *t = Box::new(prefix_record_fields_in_expr(t, fields));
            }
            if let Some(eb) = else_branch {
                *eb = Box::new(prefix_record_fields_in_expr(eb, fields));
            }
        }
        ExprKind::Quantifier { lo, hi, body, .. } => {
            *lo = Box::new(prefix_record_fields_in_expr(lo, fields));
            *hi = Box::new(prefix_record_fields_in_expr(hi, fields));
            *body = Box::new(prefix_record_fields_in_expr(body, fields));
        }
        _ => {}
    }
    out
}

fn topo_sort_indices(n: usize, edges: &[Vec<usize>]) -> Vec<usize> {
    let mut visited = vec![0u8; n];
    let mut order = Vec::with_capacity(n);
    fn dfs(u: usize, edges: &[Vec<usize>], visited: &mut [u8], order: &mut Vec<usize>) {
        if visited[u] != 0 {
            return;
        }
        visited[u] = 1;
        for &dep in &edges[u] {
            dfs(dep, edges, visited, order);
        }
        visited[u] = 2;
        order.push(u);
    }
    for i in 0..n {
        dfs(i, edges, &mut visited, &mut order);
    }
    order
}

pub(super) fn expr_has_unsafe_or_raw_ptr(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Unsafe(_) => true,
        ExprKind::Call { callee, args } => {
            let is_raw = match &callee.kind {
                ExprKind::Ident(s) => {
                    s.starts_with("raw_")
                        || s.starts_with("ptr_")
                        || matches!(
                            s.as_str(),
                            "alloc_raw" | "free_raw" | "mem_copy" | "mem_zero" | "mem_set"
                        )
                }
                _ => false,
            };
            is_raw
                || expr_has_unsafe_or_raw_ptr(callee)
                || args.iter().any(|a| expr_has_unsafe_or_raw_ptr(&a.value))
        }
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index {
            target: left,
            index: right,
        }
        | ExprKind::Range {
            start: left,
            end: right,
        } => expr_has_unsafe_or_raw_ptr(left) || expr_has_unsafe_or_raw_ptr(right),
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Old(e)
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::GenericInst { expr: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. } => expr_has_unsafe_or_raw_ptr(e),
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            expr_has_unsafe_or_raw_ptr(cond)
                || block_has_unsafe_or_raw_ptr(then_block)
                || else_branch
                    .as_deref()
                    .is_some_and(expr_has_unsafe_or_raw_ptr)
        }
        ExprKind::MatchPred { scrutinee, .. } => expr_has_unsafe_or_raw_ptr(scrutinee),
        ExprKind::Match { scrutinee, arms } => {
            expr_has_unsafe_or_raw_ptr(scrutinee)
                || arms.iter().any(|a| {
                    a.guard
                        .as_ref()
                        .is_some_and(expr_has_unsafe_or_raw_ptr)
                        || expr_has_unsafe_or_raw_ptr(&a.body)
                })
        }
        ExprKind::Block(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => block_has_unsafe_or_raw_ptr(b),
        ExprKind::List(es) | ExprKind::Tuple(es) => es.iter().any(expr_has_unsafe_or_raw_ptr),
        ExprKind::ArrayRepeat { value, .. } => expr_has_unsafe_or_raw_ptr(value),
        ExprKind::RecordLit { fields, .. } => {
            fields.iter().any(|(_, v)| expr_has_unsafe_or_raw_ptr(v))
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            expr_has_unsafe_or_raw_ptr(base)
                || fields.iter().any(|(_, v)| expr_has_unsafe_or_raw_ptr(v))
        }
        ExprKind::Lambda { body, .. } => expr_has_unsafe_or_raw_ptr(body),
        ExprKind::Quantifier { lo, hi, body, .. } => {
            expr_has_unsafe_or_raw_ptr(lo)
                || expr_has_unsafe_or_raw_ptr(hi)
                || expr_has_unsafe_or_raw_ptr(body)
        }
        _ => false,
    }
}

pub(super) fn block_has_unsafe_or_raw_ptr(blk: &Block) -> bool {
    blk.stmts.iter().any(|st| match st {
        Stmt::Let { value, .. }
        | Stmt::Expr { expr: value, .. }
        | Stmt::Assign { value, .. } => expr_has_unsafe_or_raw_ptr(value),
        Stmt::LetTuple { value, .. } | Stmt::LetRecord { value, .. } => {
            expr_has_unsafe_or_raw_ptr(value)
        }
        Stmt::Return { value: Some(v), .. } => expr_has_unsafe_or_raw_ptr(v),
        Stmt::Assert { cond, .. } => expr_has_unsafe_or_raw_ptr(cond),
        Stmt::While { cond, body, .. } => {
            expr_has_unsafe_or_raw_ptr(cond) || block_has_unsafe_or_raw_ptr(body)
        }
        Stmt::For { iter, body, .. } => {
            expr_has_unsafe_or_raw_ptr(iter) || block_has_unsafe_or_raw_ptr(body)
        }
        Stmt::Defer { body, .. }
       
        | Stmt::Ghost { body, .. } => block_has_unsafe_or_raw_ptr(body),
        _ => false,
    }) || blk
        .tail
        .as_deref()
        .is_some_and(expr_has_unsafe_or_raw_ptr)
}

pub use bridge::{
    LEAN4_BRIDGE_CERT_FORMAT, Lean4BridgeCert, Lean4BridgeOutcome, Lean4BridgeSpecOutput,
    Lean4FnObligationInfo, VerifyLeanSpec, compute_lean_vc_key, contains_unsound_bridge_token,
    default_taut_lean_spec_path, export_verify_lean_bridge_spec, find_workspace_root_for_file,
    has_verify_lean_attr, is_verify_lean_attr_name, lean_version_tag,
    module_ident_for_program_file, parse_and_validate_print_axioms, parse_verify_lean_attr,
    program_has_verify_lean, resolve_lean_proof_path, scaffold_external_proof_file,
    strip_lean_comments_and_strings, sync_workspace_taut_spec_lean, verify_fn_with_lean4_bridge,
    write_file_if_changed,
};
/// Renders a Taut `Program` into a standalone Lean 4 specification & theorem file (`TautSpec.lean`)
/// together with a deterministic SHA-256 obligation manifest.
#[cfg(test)]
use export::contains_unsound_lean_token;
pub use export::{
    export_program_to_lean4, verify_lean4_certificates_dir,
    verify_lean4_certificates_dir_with_opts, write_lean4_export_dir,
};

#[cfg(test)]
mod tests;
