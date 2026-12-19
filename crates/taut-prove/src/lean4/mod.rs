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

pub mod audit;
pub mod bridge;
mod deps;
mod export;
pub mod inout_proj;
mod inout_proj_emit;
mod inout_proj_lower;
mod loop_infer;
mod loops;
mod pkg_export;
mod prelude;
mod pure_norm;
pub mod receipt;
mod synth;
mod synth_transitive;
pub mod taut_lean;
pub mod taut_lean_worker;
pub mod worker;

pub use inout_proj::{InoutRejectReason, check_single_inout_lean_eligibility};

use crate::dep_kernel::{Level, Term};
use crate::smt::ProofAuditReport;
use crate::tactic::{build_default_proof_kernel_env, check_proof_fn_tactic_block};
use crate::type_domain::{ResolvedTypeDomain, TypeDomainResolver};
use prelude::{
    LEAN4_BITWISE_PRELUDE, LEAN4_BYTES_PRELUDE, LEAN4_CORE_PRELUDE, LEAN4_D80_PRELUDE,
    LEAN4_SLICE_SET_PRELUDE, append_d80_tp_class_binders, build_ret_refinement_expr,
    try_synth_d80_proof,
};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use synth::{PureCalleeInfo, synthesize_lean4_proof};
use taut_syntax::*;

pub const LEAN4_BRIDGE_FORMAT: &str = "taut-lean4-bridge-v1";

/// Entry for a refined/unrefined `type`/`alias` declaration (preserving generic `type_params`
/// so parameterized refinement aliases like `NonNegative[T]` and `Finite[Float]` unfold cleanly).
#[derive(Debug, Clone)]
pub(super) struct RefinedAliasEntry {
    pub(super) type_params: Vec<String>,
    pub(super) base: TypeExpr,
}

/// Maps refined/unrefined `type Alias = Base where pred` names to their resolved entry.
pub(super) type RefinedAliasMap = BTreeMap<String, RefinedAliasEntry>;

pub(super) fn instantiate_refined_alias_base(
    entry: &RefinedAliasEntry,
    args: &[TypeExpr],
) -> TypeExpr {
    if entry.type_params.is_empty() || entry.type_params.len() != args.len() {
        return entry.base.clone();
    }
    let mut subst = BTreeMap::new();
    for (tp, arg) in entry.type_params.iter().zip(args.iter()) {
        subst.insert(tp.clone(), arg.clone());
    }
    subst_type_expr(&entry.base, &subst)
}

pub(super) fn record_has_inv(rec: &RecordDecl) -> bool {
    !rec.where_clauses.is_empty() || rec.fields.iter().any(|f| f.predicate.is_some())
}

pub(super) fn expr_is_lean_float(expr: &Expr, ctx: &LeanRenderCtx<'_>) -> bool {
    match &expr.kind {
        ExprKind::Float(_) => true,
        ExprKind::Unary { expr: inner, .. } => expr_is_lean_float(inner, ctx),
        ExprKind::Binary {
            op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod,
            left,
            right,
        } => expr_is_lean_float(left, ctx) || expr_is_lean_float(right, ctx),
        ExprKind::Cast { ty, .. } => matches!(
            ty,
            TypeExpr::Named { name, .. }
                if matches!(name.rsplit('.').next().unwrap_or(name.as_str()), "Float" | "Float32" | "Float64")
        ),
        _ => resolve_expr_type_name_with_ctx(expr, ctx).is_some_and(|t| {
            let short = t.rsplit('.').next().unwrap_or(t.as_str());
            matches!(short, "Float" | "Float32" | "Float64" | "Finite" | "UnitInterval")
        }),
    }
}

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

/// Optional semantic context shared from `taut-verify` (or custom callers) into the Lean 4
/// exporter: pre-inferred private pure functions (`37_pure_helper`) and verified loop invariants
/// keyed by the loop condition's `NodeId` (`30_loop`).
#[derive(Debug, Clone, Default)]
pub struct Lean4ExportContext {
    pub inferred_pure_fns: Option<BTreeSet<String>>,
    pub inferred_loop_invariants: BTreeMap<NodeId, Vec<Expr>>,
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
    pub(super) fn_ret_types: &'a BTreeMap<String, String>,
    pub(super) repr_tag_fns: &'a BTreeMap<String, String>,
    pub(super) repr_from_tag_fns: &'a BTreeMap<String, String>,
    pub(super) lifted_method_fns: &'a BTreeMap<(String, String), String>,
    pub(super) enum_variant_sets: &'a BTreeMap<String, BTreeSet<String>>,
    pub(super) ret_enum_hint: Option<&'a str>,
    pub(super) known_consts: &'a BTreeSet<String>,
}

use deps::{
    CallDepCtx, collect_block_call_deps, collect_expr_call_deps, collect_type_named_refs,
    type_contains_fn_or_dyn,
};

use pkg_export::{
    block_uses_bitwise, block_uses_bytes_codec, build_enum_variant_sets, build_fn_local_types,
    build_fn_post_local_types, build_fn_ret_type_map, build_lifted_method_fn_map,
    build_record_field_type_map, build_repr_from_tag_fn_map, build_repr_tag_fn_map,
    expr_is_unsigned_int, expr_uses_bitwise, expr_uses_bytes_codec, extract_ret_enum_hint,
    is_int_scalar_name, is_lean_bytes_type, is_unsigned_scalar_name, qualify_lean_enum_variant,
    render_lean_method_call, rendered_lean_uses_bitwise_prelude, rendered_lean_uses_bytes_prelude,
    resolve_expr_type_name, resolve_expr_type_name_with_ctx, resolve_match_scrutinee_enum,
    short_named_type, static_type_target_name,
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
            if args.len() == 1
                && let ExprKind::Field { target, field } = &callee.kind
                && field == "offset_of"
                && let ExprKind::Field { target: ty_e, field: f } = &target.kind
                && f == "type"
                && let Some(ty) = taut_syntax::comptime::expr_as_type_expr(ty_e)
                && let Some(fname) = match &args[0].value.kind {
                    ExprKind::Ident(s) | ExprKind::Str(s) => Some(s.as_str()),
                    _ => None,
                }
            {
                let resolved = layout.resolve_alias(&ty);
                if let TypeExpr::Named { name, .. } = resolved {
                    let off = layout.offset_of(&name, fname).or_else(|| {
                        let short = name.rsplit('.').next()?;
                        (short != name.as_str())
                            .then(|| layout.offset_of(short, fname))
                            .flatten()
                    });
                    return off.map(|v| v as i64);
                }
            }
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
                        let resolved = layout.resolve_alias(&type_args[0]);
                        if let TypeExpr::Named { name: tname, .. } = resolved
                            && let TypeExpr::Named {
                                name: field,
                                args: fargs,
                                ..
                            } = &type_args[1]
                            && fargs.is_empty()
                        {
                            return layout.offset_of(&tname, field).map(|v| v as i64);
                        }
                    }
                    "offset_of" if type_args.len() == 1 && args.len() == 1 => {
                        let resolved = layout.resolve_alias(&type_args[0]);
                        if let TypeExpr::Named { name: tname, .. } = resolved
                            && let ExprKind::Str(field) = &args[0].value.kind
                        {
                            return layout.offset_of(&tname, field).map(|v| v as i64);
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
        ExprKind::Cast { expr: inner, mode, .. } if *mode != CastMode::Wrapping => {
            eval_layout_expr(inner, Some(layout))
        }
        _ => None,
    }
}

pub(super) fn eval_scalar_const_i64(
    expr: &Expr,
    distinct_types: &BTreeSet<String>,
    layout: Option<&LayoutEngine>,
    consts: &BTreeMap<String, i64>,
) -> Option<i64> {
    if let Some(v) = eval_layout_expr(expr, layout) {
        return Some(v);
    }
    match &expr.kind {
        ExprKind::Int(iv) => Some(*iv),
        ExprKind::Ident(name) => {
            let short = name.rsplit('.').next().unwrap_or(name.as_str());
            consts.get(name).or_else(|| consts.get(short)).copied()
        }
        ExprKind::Unary {
            op: UnOp::Neg,
            expr: inner,
        } => eval_scalar_const_i64(inner, distinct_types, layout, consts)
            .and_then(|v| v.checked_neg()),
        ExprKind::Binary { op, left, right } => {
            let l = eval_scalar_const_i64(left, distinct_types, layout, consts)?;
            let r = eval_scalar_const_i64(right, distinct_types, layout, consts)?;
            match op {
                BinOp::Add => l.checked_add(r),
                BinOp::Sub => l.checked_sub(r),
                BinOp::Mul => l.checked_mul(r),
                BinOp::Div if r != 0 => l.checked_div(r),
                BinOp::Mod if r != 0 => l.checked_rem(r),
                BinOp::BitAnd => Some(l & r),
                BinOp::BitOr => Some(l | r),
                BinOp::BitXor => Some(l ^ r),
                BinOp::Shl if (0..64).contains(&r) => Some(l.wrapping_shl(r as u32)),
                BinOp::Shr if (0..64).contains(&r) => Some(l.wrapping_shr(r as u32)),
                _ => None,
            }
        }
        ExprKind::Cast { expr: inner, mode, .. } if *mode != CastMode::Wrapping => {
            eval_scalar_const_i64(inner, distinct_types, layout, consts)
        }
        ExprKind::Comptime(blk) if blk.stmts.is_empty() => blk
            .tail
            .as_deref()
            .and_then(|t| eval_scalar_const_i64(t, distinct_types, layout, consts)),
        ExprKind::Call { callee, args } => {
            if let ExprKind::Field { target, field } = &callee.kind {
                if field == "raw" && args.is_empty() {
                    return eval_scalar_const_i64(target, distinct_types, layout, consts);
                }
                if (field == "from" || field == "new")
                    && args.len() == 1
                    && target_distinct_name(target).is_some_and(|n| {
                        let short = n.rsplit('.').next().unwrap_or(n);
                        distinct_types.contains(n) || distinct_types.contains(short)
                    })
                {
                    return eval_scalar_const_i64(&args[0].value, distinct_types, layout, consts);
                }
            }
            None
        }
        _ => None,
    }
}

fn build_refined_alias_map(program: &Program) -> RefinedAliasMap {
    let mut raw: BTreeMap<String, (Vec<String>, TypeExpr)> = BTreeMap::new();
    if !taut_syntax::prelude::program_has_no_prelude(program) {
        for item in taut_syntax::prelude::prelude_items() {
            if let Item::TypeAlias(ta) = item {
                let entry = (ta.type_params.clone(), ta.base.clone());
                raw.entry(ta.name.clone()).or_insert_with(|| entry.clone());
                let short = ta.name.rsplit('.').next().unwrap_or(ta.name.as_str());
                if short != ta.name {
                    raw.entry(short.to_string()).or_insert(entry);
                }
            }
        }
    }
    for item in &program.items {
        if let Item::TypeAlias(ta) = item {
            let entry = (ta.type_params.clone(), ta.base.clone());
            raw.insert(ta.name.clone(), entry.clone());
            let short = ta.name.rsplit('.').next().unwrap_or(ta.name.as_str());
            if short != ta.name {
                raw.insert(short.to_string(), entry);
            }
        }
    }
    let mut resolved = RefinedAliasMap::new();
    for (name, (orig_tps, orig_base)) in &raw {
        let mut cur_ty = orig_base.clone();
        let mut visited = BTreeSet::new();
        visited.insert(name.clone());
        for _ in 0..16 {
            let TypeExpr::Named {
                name: bname,
                args: bargs,
                ..
            } = &cur_ty
            else {
                break;
            };
            let Some((btps, bbase)) = raw.get(bname.as_str()) else {
                break;
            };
            if !visited.insert(bname.clone()) {
                break;
            }
            if !btps.is_empty() && btps.len() != bargs.len() {
                break;
            }
            let mut subst = BTreeMap::new();
            for (tp, arg) in btps.iter().zip(bargs.iter()) {
                subst.insert(tp.clone(), arg.clone());
            }
            cur_ty = if subst.is_empty() {
                bbase.clone()
            } else {
                subst_type_expr(bbase, &subst)
            };
        }
        resolved.insert(
            name.clone(),
            RefinedAliasEntry {
                type_params: orig_tps.clone(),
                base: cur_ty,
            },
        );
    }
    resolved
}

fn render_lean_type_inner(ty: &TypeExpr, refined_aliases: Option<&RefinedAliasMap>) -> String {
    match ty {
        TypeExpr::Named { name, args, .. } => {
            if let Some(aliases) = refined_aliases {
                let short = name.rsplit('.').next().unwrap_or(name.as_str());
                if let Some(entry) = aliases.get(name).or_else(|| aliases.get(short)) {
                    // Unfold generic refinement aliases (`NonNegative[T]`, `Finite[Float]`, etc.),
                    // non-generic aliases, and phantom-generic `@distinct` aliases (`Id[T] = Int32`).
                    if !entry.type_params.is_empty() && entry.type_params.len() == args.len() {
                        let inst = instantiate_refined_alias_base(entry, args);
                        return render_lean_type_inner(&inst, Some(aliases));
                    }
                    if args.is_empty()
                        || matches!(
                            &entry.base,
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
                        return render_lean_type_inner(&entry.base, Some(aliases));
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

pub(super) fn conjoin_lean_props(parts: &[String]) -> Option<String> {
    let mut it = parts.iter();
    let first = it.next()?.clone();
    Some(it.fold(first, |acc, next| format!("({} ∧ {})", acc, next)))
}

/// Renders the canonical conjoined Lean 4 hypothesis proposition for a refined nominal/alias
/// parameter (underlying machine-integer bounds + all transitive `where` predicates).
/// Returns `None` when the alias has no `where` refinements (preserving exact binder arity for
/// unrefined nominal handles and bare scalars).
pub(super) fn render_domain_alias_prop(
    dom: &ResolvedTypeDomain,
    var_name: &str,
    var_lean: &str,
    render_ctx: &LeanRenderCtx<'_>,
) -> Option<String> {
    if dom.refinements.is_empty() {
        return None;
    }
    let mut parts: Vec<String> = Vec::with_capacity(dom.refinements.len() + 1);
    if let Some(mb) = dom.lean_machine_bounds(var_lean) {
        parts.push(mb);
    }
    for apred in &dom.refinements {
        let s1 = subst_ident_in_expr(apred, "self", var_name);
        let s2 = subst_ident_in_expr(&s1, "value", var_name);
        parts.push(render_lean_expr_with_ctx(&s2, true, render_ctx));
    }
    conjoin_lean_props(&parts)
}

/// Renders the universal element constraint proposition for container types (`List[T]`, `[T; N]`,
/// `Span[T]`, `MutSpan[T]`) combining underlying machine-integer bounds AND transitive `where`
/// predicates of the element domain.
pub(super) fn render_domain_elem_prop(
    elem_dom: &ResolvedTypeDomain,
    arr_name: &str,
    idx_var_name: &str,
    render_ctx: &LeanRenderCtx<'_>,
) -> Option<String> {
    if elem_dom.is_repr_unit_enum {
        return None;
    }
    let arr_idx = Expr::new(
        ExprKind::Index {
            target: Box::new(Expr::new(
                ExprKind::Ident(arr_name.to_string()),
                Span::new(0, 0, 0, 0),
            )),
            index: Box::new(Expr::new(
                ExprKind::Ident(idx_var_name.to_string()),
                Span::new(0, 0, 0, 0),
            )),
        },
        Span::new(0, 0, 0, 0),
    );
    let elem_lean = render_lean_expr_with_ctx(&arr_idx, false, render_ctx);
    let mut parts: Vec<String> = Vec::with_capacity(elem_dom.refinements.len() + 1);
    if let Some(mb) = elem_dom.lean_machine_bounds(&elem_lean) {
        parts.push(mb);
    }
    for apred in &elem_dom.refinements {
        let s1 = taut_syntax::subst_ident_with_expr(apred, "self", &arr_idx);
        let s2 = taut_syntax::subst_ident_with_expr(&s1, "value", &arr_idx);
        parts.push(render_lean_expr_with_ctx(&s2, true, render_ctx));
    }
    conjoin_lean_props(&parts)
}

/// Renders an inline parameter refinement (`fn f(x UInt32 where x < 4)`), conjoining the
/// underlying machine-integer bounds when they were not already emitted via an alias hypothesis.
pub(super) fn render_param_inline_ref_prop(
    dom: &ResolvedTypeDomain,
    pred: &Expr,
    var_name: &str,
    var_lean: &str,
    render_ctx: &LeanRenderCtx<'_>,
) -> String {
    let s1 = subst_ident_in_expr(pred, "self", var_name);
    let s2 = subst_ident_in_expr(&s1, "value", var_name);
    let pred_s = render_lean_expr_with_ctx(&s2, true, render_ctx);
    if dom.refinements.is_empty()
        && let Some(mb) = dom.lean_machine_bounds(var_lean)
    {
        format!("({} ∧ {})", mb, pred_s)
    } else {
        pred_s
    }
}

pub(super) fn map_lean_ctor_name(name: &str) -> Option<&'static str> {
    match name.strip_prefix('.').unwrap_or(name) {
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
                name.strip_prefix('.')
                    .unwrap_or(name)
                    .split('.')
                    .filter(|s| !s.is_empty())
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
                let short = s.rsplit('.').next().unwrap_or(s.as_str());
                sanitize_lean_ident(short)
            } else if let Some(n) = start_int {
                if *n < 0 { format!("({})", n) } else { n.to_string() }
            } else {
                return None;
            };
            let his = if let Some(e) = end_const {
                let short = e.rsplit('.').next().unwrap_or(e.as_str());
                sanitize_lean_ident(short)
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

fn match_needs_if_chain(arms: &[MatchArm], known_consts: &BTreeSet<String>) -> bool {
    arms.iter().any(|arm| {
        arm.patterns.len() > 1
            || arm.patterns.iter().any(|p| match p {
                Pattern::Range { .. } | Pattern::ConstRange { .. } => true,
                Pattern::Variant {
                    name,
                    binding: None,
                    ..
                }
                | Pattern::Ident(name, _) => {
                    let short = name.rsplit('.').next().unwrap_or(name.as_str());
                    known_consts.contains(name) || known_consts.contains(short)
                }
                _ => false,
            })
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
        fn_ret_types: &empty_map,
        repr_tag_fns: &empty_map,
        repr_from_tag_fns: &empty_map,
        lifted_method_fns: &empty_fields,
        enum_variant_sets: &empty_enums,
        ret_enum_hint: None,
        known_consts: &empty,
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
            format!("([{}] : Bytes)", parts.join(", "))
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
            let idx_expr = format!(
                "(tautIdx {} {})",
                render_lean_expr_with_ctx(target, false, ctx),
                render_lean_expr_with_ctx(index, false, ctx)
            );
            // `DEF-206`: `Bytes` / `BytesSlice` are `List UInt8` in Lean while every Taut
            // scalar integer (including `UInt8`) has Lean sort `Int`, so lift byte reads
            // cleanly via `Int.ofNat (...).toNat`.
            if resolve_expr_type_name_with_ctx(target, ctx)
                .is_some_and(|t| is_lean_bytes_type(&t, ctx.layout))
            {
                format!("(Int.ofNat ({}).toNat)", idx_expr)
            } else {
                idx_expr
            }
        }
        ExprKind::Unary { op, expr: inner } => match op {
            UnOp::Neg => format!("(-{})", render_lean_expr_with_ctx(inner, false, ctx)),
            UnOp::Not => {
                if prop_mode {
                    if let ExprKind::Call { callee, args } = &inner.kind {
                        if let ExprKind::Ident(c) = &callee.kind
                            && args.len() == 1
                        {
                            if matches!(c.as_str(), "is_nan" | "float_is_nan") {
                                return format!(
                                    "({}.isNaN = false)",
                                    render_lean_expr_with_ctx(&args[0].value, false, ctx)
                                );
                            }
                            if matches!(c.as_str(), "is_infinite" | "float_is_inf") {
                                return format!(
                                    "({}.isInf = false)",
                                    render_lean_expr_with_ctx(&args[0].value, false, ctx)
                                );
                            }
                        }
                        if let ExprKind::Field { target, field } = &callee.kind
                            && args.is_empty()
                        {
                            if field == "is_nan" {
                                return format!(
                                    "({}.isNaN = false)",
                                    render_lean_expr_with_ctx(target, false, ctx)
                                );
                            }
                            if field == "is_infinite" {
                                return format!(
                                    "({}.isInf = false)",
                                    render_lean_expr_with_ctx(target, false, ctx)
                                );
                            }
                        }
                    }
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
                        if expr_is_lean_float(left, ctx) || expr_is_lean_float(right, ctx) {
                            format!("(tautFloatEq {} {})", l, r)
                        } else {
                            format!("({} = {})", l, r)
                        }
                    } else if expr_is_lean_float(left, ctx) || expr_is_lean_float(right, ctx) {
                        format!("(tautFloatEqb {} {})", l, r)
                    } else {
                        format!("({} == {})", l, r)
                    }
                }
                BinOp::Ne => {
                    if prop_mode {
                        if expr_is_lean_float(left, ctx) || expr_is_lean_float(right, ctx) {
                            format!("(¬ tautFloatEq {} {})", l, r)
                        } else {
                            format!("({} ≠ {})", l, r)
                        }
                    } else if expr_is_lean_float(left, ctx) || expr_is_lean_float(right, ctx) {
                        format!("(!(tautFloatEqb {} {}))", l, r)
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
                    let is_u = expr_is_unsigned_int(left, ctx);
                    if pkg_export::expr_is_32bit_ptr_size(left, ctx) {
                        if is_u {
                            format!("(tautUshr32 {} {})", l, r)
                        } else {
                            format!("(tautShr32 {} {})", l, r)
                        }
                    } else if is_u {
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
            if match_needs_if_chain(arms, ctx.known_consts) {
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
            if args.len() == 1 {
                let head = match &callee.kind {
                    ExprKind::GenericInst { expr: inner, .. } => inner.as_ref(),
                    _ => callee.as_ref(),
                };
                if matches!(&head.kind, ExprKind::Ident(n) if n == "list_view")
                    || matches!(&head.kind, ExprKind::Field { field, .. } if field == "list_view")
                {
                    return format!(
                        "(tautListView {})",
                        render_lean_expr_with_ctx(&args[0].value, false, ctx)
                    );
                }
            }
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
                if field == "from_tag"
                    && args.len() == 1
                    && let Some(tname) = static_type_target_name(target)
                {
                    let short = tname.rsplit('.').next().unwrap_or(tname);
                    if let Some(ft_fn) = ctx
                        .repr_from_tag_fns
                        .get(tname)
                        .or_else(|| ctx.repr_from_tag_fns.get(short))
                    {
                        let arg0 = render_lean_expr_with_ctx(&args[0].value, false, ctx);
                        return format!("({} {})", sanitize_lean_ident(ft_fn), arg0);
                    }
                }
                if args.is_empty() && matches!(field.as_str(), "is_finite" | "is_nan" | "is_infinite") {
                    let r = render_lean_expr_with_ctx(target, false, ctx);
                    return match (field.as_str(), prop_mode) {
                        ("is_finite", true) => format!("(tautFloatIsFinite {})", r),
                        ("is_finite", false) => format!("(!{}.isNaN && !{}.isInf)", r, r),
                        ("is_nan", true) => format!("({}.isNaN = true)", r),
                        ("is_nan", false) => format!("({}.isNaN)", r),
                        ("is_infinite", true) => format!("({}.isInf = true)", r),
                        _ => format!("({}.isInf)", r),
                    };
                }
                let recv = render_lean_expr_with_ctx(target, false, ctx);
                let rargs: Vec<String> = args
                    .iter()
                    .map(|a| render_lean_expr_with_ctx(&a.value, false, ctx))
                    .collect();
                let target_ty = resolve_expr_type_name_with_ctx(target, ctx);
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
            if args.len() == 1
                && matches!(
                    cname,
                    "is_finite" | "float_is_finite" | "is_nan" | "float_is_nan" | "is_infinite" | "float_is_inf"
                )
            {
                let a0 = render_lean_expr_with_ctx(&args[0].value, false, ctx);
                return match (cname, prop_mode) {
                    ("is_finite" | "float_is_finite", true) => format!("(tautFloatIsFinite {})", a0),
                    ("is_finite" | "float_is_finite", false) => {
                        format!("(!{}.isNaN && !{}.isInf)", a0, a0)
                    }
                    ("is_nan" | "float_is_nan", true) => format!("({}.isNaN = true)", a0),
                    ("is_nan" | "float_is_nan", false) => format!("({}.isNaN)", a0),
                    (_, true) => format!("({}.isInf = true)", a0),
                    (_, false) => format!("({}.isInf)", a0),
                };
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
        ExprKind::Cast {
            expr: inner,
            ty,
            mode,
        } => {
            // `DEF-206`: Preserve Lean sort across casts (`Bool <-> Int` and wrapping masks);
            // `Bytes`/`BytesSlice` indexing already lifts `UInt8 -> Int` at `ExprKind::Index`.
            let dst_short = short_named_type(ty);
            let dst_is_int = dst_short
                .as_deref()
                .is_some_and(is_int_scalar_name);
            let dst_is_bool = dst_short.as_deref() == Some("Bool");
            let src_ty = resolve_expr_type_name_with_ctx(inner, ctx);
            let src_is_bool = src_ty.as_deref() == Some("Bool");
            let src_is_int = src_ty.as_deref().is_some_and(is_int_scalar_name);
            let rendered = if dst_is_int && src_is_bool {
                let b_lean = render_lean_expr_with_ctx(inner, false, ctx);
                format!("(if {} then (1 : Int) else 0)", b_lean)
            } else if dst_is_bool && src_is_int {
                let i_lean = render_lean_expr_with_ctx(inner, false, ctx);
                if prop_mode {
                    format!("({} ≠ 0)", i_lean)
                } else {
                    format!("(decide ({} ≠ 0))", i_lean)
                }
            } else {
                render_lean_expr_with_ctx(inner, prop_mode, ctx)
            };
            if *mode == CastMode::Wrapping {
                if let TypeExpr::Named { name, args, .. } = ty
                    && args.is_empty()
                {
                    let short = name.rsplit('.').next().unwrap_or(name.as_str());
                    return match short {
                        "UInt8" | "Byte" => format!("({} % 256)", rendered),
                        "UInt16" => format!("({} % 65536)", rendered),
                        "UInt32" => format!("({} % 4294967296)", rendered),
                        "UInt64" => format!("({} % 18446744073709551616)", rendered),
                        "Int8" => format!("((({} + 128) % 256) - 128)", rendered),
                        "Int16" => format!("((({} + 32768) % 65536) - 32768)", rendered),
                        "Int32" => format!("((({} + 2147483648) % 4294967296) - 2147483648)", rendered),
                        "Int64" | "Int" => format!(
                            "((({} + 9223372036854775808) % 18446744073709551616) - 9223372036854775808)",
                            rendered
                        ),
                        _ => rendered,
                    };
                }
            }
            rendered
        }
        ExprKind::TryCast { expr: inner, .. } => {
            render_lean_expr_with_ctx(inner, prop_mode, ctx)
        }
        ExprKind::GenericInst { expr: inner, .. } => {
            render_lean_expr_with_ctx(inner, prop_mode, ctx)
        }
        ExprKind::Lambda { params, body, .. } => {
            let body_s = render_lean_expr_with_ctx(body, false, ctx);
            if params.is_empty() {
                body_s
            } else {
                let ps: Vec<String> = params
                    .iter()
                    .map(|lp| {
                        let n = sanitize_lean_ident(&lp.name);
                        if let Some(TypeExpr::Named { name, args, .. }) = &lp.ty
                            && args.is_empty()
                            && matches!(
                                name.as_str(),
                                "Int"
                                    | "Int64"
                                    | "Int32"
                                    | "Int16"
                                    | "Int8"
                                    | "UInt64"
                                    | "UInt32"
                                    | "UInt16"
                                    | "UInt8"
                                    | "USize"
                                    | "ISize"
                                    | "Bool"
                            )
                        {
                            let lty = if name == "Bool" { "Bool" } else { "Int" };
                            format!("({} : {})", n, lty)
                        } else {
                            n
                        }
                    })
                    .collect();
                format!("(fun {} => {})", ps.join(" "), body_s)
            }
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

pub(super) fn render_lean_pattern_with_ctx(
    pat: &Pattern,
    scrutinee: &Expr,
    arms: &[MatchArm],
    ctx: &LeanRenderCtx<'_>,
) -> String {
    let scrutinee_enum = resolve_match_scrutinee_enum(scrutinee, arms, ctx);
    render_lean_pattern_with_enum(pat, scrutinee_enum.as_deref(), ctx.enum_variant_sets)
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
                name.strip_prefix('.')
                    .unwrap_or(name)
                    .split('.')
                    .filter(|s| !s.is_empty())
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
                name.strip_prefix('.')
                    .unwrap_or(name)
                    .split('.')
                    .filter(|s| !s.is_empty())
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

struct RewriteWrappingForLean;

impl AstMutVisitor for RewriteWrappingForLean {
    fn visit_type_expr_mut(&mut self, _: &mut TypeExpr) {}
    fn visit_pattern_mut(&mut self, _: &mut Pattern) {}
    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        walk_expr_mut(self, expr);
        match &mut expr.kind {
            ExprKind::Binary { op, left, right }
                if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) =>
            {
                let m = match op {
                    BinOp::Add => "wrapping_add",
                    BinOp::Sub => "wrapping_sub",
                    _ => "wrapping_mul",
                };
                let dummy = || Expr::new(ExprKind::Bool(false), expr.span);
                let nl = std::mem::replace(left.as_mut(), dummy());
                let nr = std::mem::replace(right.as_mut(), dummy());
                expr.kind = ExprKind::Call {
                    callee: Box::new(Expr::new(
                        ExprKind::Field {
                            target: Box::new(nl),
                            field: m.to_string(),
                        },
                        expr.span,
                    )),
                    args: vec![CallArg {
                        name: None,
                        value: nr,
                    }],
                };
            }
            ExprKind::Cast { mode, .. } => *mode = CastMode::Wrapping,
            _ => {}
        }
    }
}

fn rewrite_wrapping_block_for_lean(blk: &Block) -> Block {
    let mut b = blk.clone();
    RewriteWrappingForLean.visit_block_mut(&mut b);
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

struct IdentMentionFinder<'a> {
    target: &'a str,
    found: bool,
}

impl<'ast> AstVisitor<'ast> for IdentMentionFinder<'_> {
    fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
    fn visit_pattern(&mut self, _: &'ast Pattern) {}
    fn visit_expr(&mut self, expr: &'ast Expr) {
        if self.found {
            return;
        }
        if let ExprKind::Ident(s) = &expr.kind
            && s == self.target
        {
            self.found = true;
            return;
        }
        walk_expr(self, expr);
    }
}

pub(super) fn expr_mentions_ident(expr: &Expr, target: &str) -> bool {
    let mut f = IdentMentionFinder { target, found: false };
    f.visit_expr(expr);
    f.found
}

fn block_mentions_ident(blk: &Block, target: &str) -> bool {
    let mut f = IdentMentionFinder { target, found: false };
    f.visit_block(blk);
    f.found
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
    struct OldFinder(bool);
    impl<'ast> AstVisitor<'ast> for OldFinder {
        fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
        fn visit_pattern(&mut self, _: &'ast Pattern) {}
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if self.0 {
                return;
            }
            if matches!(expr.kind, ExprKind::Old(_)) {
                self.0 = true;
                return;
            }
            walk_expr(self, expr);
        }
    }
    let mut f = OldFinder(false);
    f.visit_expr(expr);
    f.0
}

pub(super) use taut_syntax::subst_ident_in_expr;

fn prefix_record_fields_in_expr(expr: &Expr, fields: &BTreeSet<String>) -> Expr {
    struct PrefixRecordFields<'a>(&'a BTreeSet<String>);
    impl AstMutVisitor for PrefixRecordFields<'_> {
        fn visit_type_expr_mut(&mut self, _: &mut TypeExpr) {}
        fn visit_pattern_mut(&mut self, _: &mut Pattern) {}
        fn visit_expr_mut(&mut self, expr: &mut Expr) {
            match &mut expr.kind {
                ExprKind::Ident(s) if self.0.contains(s.as_str()) => {
                    let fname = std::mem::take(s);
                    expr.kind = ExprKind::Field {
                        target: Box::new(Expr::new(ExprKind::Ident("self".into()), expr.span)),
                        field: fname,
                    };
                }
                ExprKind::Call { callee, args } => {
                    if !matches!(&callee.kind, ExprKind::Ident(_)) {
                        self.visit_expr_mut(callee);
                    }
                    for a in args {
                        self.visit_expr_mut(&mut a.value);
                    }
                }
                _ => walk_expr_mut(self, expr),
            }
        }
    }
    let mut out = expr.clone();
    PrefixRecordFields(fields).visit_expr_mut(&mut out);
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

struct UnsafeOrRawPtrVisitor(bool);

impl<'ast> taut_syntax::AstVisitor<'ast> for UnsafeOrRawPtrVisitor {
    fn visit_expr(&mut self, expr: &'ast Expr) {
        if self.0 {
            return;
        }
        match &expr.kind {
            ExprKind::Unsafe(_) => {
                self.0 = true;
                return;
            }
            ExprKind::Call { callee, .. } => {
                if let ExprKind::Ident(s) = &callee.kind
                    && (s.starts_with("raw_")
                        || s.starts_with("ptr_")
                        || matches!(
                            s.as_str(),
                            "alloc_raw" | "free_raw" | "mem_copy" | "mem_zero" | "mem_set"
                        ))
                {
                    self.0 = true;
                    return;
                }
            }
            _ => {}
        }
        taut_syntax::walk_expr(self, expr);
    }
}

pub(super) fn block_has_unsafe_or_raw_ptr(blk: &Block) -> bool {
    let mut v = UnsafeOrRawPtrVisitor(false);
    v.visit_block(blk);
    v.0
}

pub use bridge::{
    LEAN4_BRIDGE_CERT_FORMAT, Lean4BridgeCert, Lean4BridgeOutcome, Lean4BridgeSpecOutput,
    Lean4FnObligationInfo, VerifyLeanSpec, compute_lean_vc_key, contains_unsound_bridge_token,
    default_taut_lean_spec_path, export_verify_lean_bridge_spec, find_workspace_root_for_file,
    has_verify_lean_attr, is_verify_lean_attr_name, is_verify_pin_attr_name, lean_version_tag,
    module_ident_for_program_file, parse_and_validate_print_axioms, parse_verify_lean_attr,
    program_has_verify_lean, resolve_lean_proof_path, scaffold_external_proof_file,
    scaffold_external_proof_file_with_import, strip_lean_comments_and_strings,
    sync_workspace_taut_spec_lean, verify_fn_with_lean4_bridge,
    verify_fn_with_lean4_bridge_with_engine, write_file_if_changed,
};
pub use receipt::{
    LEAN4_DEFAULT_TOOLCHAIN, LEAN4_GENERATED_LAKEFILE_MARKER, LEAN4_RECEIPT_FORMAT, Lean4Receipt,
    Lean4ReceiptEntry, Lean4ReceiptVerdict, collect_local_imported_lean_digests,
    compute_canonical_fn_contract_sha256, compute_lean4_receipt_entry_sha256,
    compute_lean4_receipt_sha256, default_lean4_receipt_path, ensure_lean4_project_files,
    load_and_validate_lean4_receipt, resolve_project_root_for_file, seal_lean4_receipt,
    seal_lean4_receipt_entry, seal_lean4_receipt_entry_with_allowlist,
    verify_external_theorem_with_kernel, verify_fn_against_lean4_receipt,
    write_lean4_receipt_atomic,
};
pub use taut_lean::{
    ALLOWED_TAUT_LEAN_AXIOMS, LeanEngineTheoremOutcome, LeanSyncEngine, TAUT_LEAN_ENGINE_TAG,
    TAUT_LEAN_STRICT_ENGINE_TAG, TautLeanSmtOutcome, TautLeanVerifyResult,
    allowed_axioms_for_receipt_version, audit_lean4_dir_cross_check,
    audit_lean4_dir_with_taut_lean, audit_lean4_dir_with_taut_lean_bin, find_taut_lean_bin,
    is_taut_lean_receipt_version, is_taut_lean_smt2_unsupported, parse_taut_lean_verify_output,
    resolve_taut_lean_bin_strict, run_taut_lean_solve_smt2, run_taut_lean_verify_file,
    run_taut_lean_verify_file_oneshot, run_taut_lean_verify_source,
    run_taut_lean_verify_source_oneshot, seal_and_write_lean4_receipt, shutdown_taut_lean_worker,
    validate_taut_lean_axioms, verify_external_theorem_with_engine,
    verify_external_theorem_with_taut_lean, verify_standalone_lean_file_with_taut_lean,
};
/// Renders a Taut `Program` into a standalone Lean 4 specification & theorem file (`TautSpec.lean`)
/// together with a deterministic SHA-256 obligation manifest.
#[cfg(test)]
use export::contains_unsound_lean_token;
pub use audit::{
    audit_lean4_file_axioms_live, parse_lean4_print_axioms_per_theorem,
    verify_lean4_certificates_dir_with_full_opts,
};
pub use export::{
    export_program_to_lean4, export_program_to_lean4_with_context, verify_lean4_certificates_dir,
    verify_lean4_certificates_dir_with_opts, write_lean4_export_dir,
    write_lean4_export_dir_with_context,
};
pub use worker::{
    LeanWorkerCheckResult, check_lean4_source_auto, check_lean4_source_oneshot,
    check_lean4_source_via_worker_strict, lean_worker_disabled, resolve_lean_bin_for_spawn,
    resolve_lean_binary_and_version, set_lean_worker_disabled, shutdown_resident_lean_workers,
};

#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_def183;
#[cfg(test)]
mod tests_def205_def206;
#[cfg(test)]
mod tests_phase3a2;
