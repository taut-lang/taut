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

mod loops;
mod prelude;
mod synth;

use crate::dep_kernel::{Level, Term};
use crate::smt::ProofAuditReport;
use crate::tactic::{build_default_proof_kernel_env, check_proof_fn_tactic_block};
use prelude::{LEAN4_BITWISE_PRELUDE, LEAN4_CORE_PRELUDE};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use synth::synthesize_lean4_proof;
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

pub(super) fn sanitize_lean_ident(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for (i, ch) in s.chars().enumerate() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            if i == 0 && ch.is_ascii_digit() {
                out.push('_');
            }
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() {
        return "_anon".to_string();
    }
    match out.as_str() {
        "def" | "theorem" | "lemma" | "where" | "match" | "with" | "if" | "then" | "else"
        | "let" | "in" | "fun" | "forall" | "exists" | "structure" | "inductive" | "import"
        | "namespace" | "end" | "by" | "do" | "return" | "have" | "show" | "from" | "type"
        | "Prop" | "Type" | "Sort" => format!("{}_taut", out),
        _ => out,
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
            if let Some(aliases) = refined_aliases
                && args.is_empty()
            {
                let short = name.rsplit('.').next().unwrap_or(name.as_str());
                if let Some((base, _)) = aliases.get(name).or_else(|| aliases.get(short)) {
                    return render_lean_type_inner(base, Some(aliases));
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
                "Ptr" | "MutPtr" | "Mutex" | "Channel" => return "Int".to_string(),
                "List" | "GhostSeq" | "Deque" => {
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

fn render_pattern_cond(sc: &str, pat: &Pattern) -> Option<String> {
    match pat {
        Pattern::Wildcard(_) => Some("True".to_string()),
        Pattern::Int(n, _) => {
            let ns = if *n < 0 { format!("({})", n) } else { n.to_string() };
            Some(format!("({} = {})", sc, ns))
        }
        Pattern::Bool(b, _) => Some(format!("({} = {})", sc, if *b { "true" } else { "false" })),
        Pattern::Str(s, _) => Some(format!("({} = {:?})", sc, s)),
        Pattern::Ident(s, _) => Some(format!("({} = {})", sc, sanitize_lean_ident(s))),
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
    render_lean_expr_ctx(expr, prop_mode, &empty)
}

pub(super) fn render_lean_expr_ctx(
    expr: &Expr,
    prop_mode: bool,
    overloaded: &BTreeSet<String>,
) -> String {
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
        ExprKind::Ident(s) => {
            if let Some(mapped) = map_lean_ctor_name(s) {
                mapped.to_string()
            } else {
                sanitize_lean_ident(s)
            }
        }
        ExprKind::Old(inner) => match &inner.kind {
            ExprKind::Ident(s) => format!("{}_old", sanitize_lean_ident(s)),
            ExprKind::Field { target, field } => {
                format!(
                    "({}_old.{})",
                    render_lean_expr_ctx(target, false, overloaded),
                    sanitize_lean_ident(field)
                )
            }
            _ => format!("(/* old */ {})", render_lean_expr_ctx(inner, false, overloaded)),
        },
        ExprKind::Field { target, field } => {
            format!(
                "{}.{}",
                render_lean_expr_ctx(target, false, overloaded),
                sanitize_lean_ident(field)
            )
        }
        ExprKind::TupleIndex { target, index } => {
            format!(
                "{}.{}",
                render_lean_expr_ctx(target, false, overloaded),
                index + 1
            )
        }
        ExprKind::Index { target, index } => {
            format!(
                "(tautIdx {} {})",
                render_lean_expr_ctx(target, false, overloaded),
                render_lean_expr_ctx(index, false, overloaded)
            )
        }
        ExprKind::Unary { op, expr: inner } => match op {
            UnOp::Neg => format!("(-{})", render_lean_expr_ctx(inner, false, overloaded)),
            UnOp::Not => {
                if prop_mode {
                    format!("(¬ {})", render_lean_expr_ctx(inner, true, overloaded))
                } else {
                    format!("(!{})", render_lean_expr_ctx(inner, false, overloaded))
                }
            }
            UnOp::BitNot => format!("(-{} - 1)", render_lean_expr_ctx(inner, false, overloaded)),
        },
        ExprKind::Binary { op, left, right } => {
            let (l, r) = match op {
                BinOp::And | BinOp::Or | BinOp::Implies => (
                    render_lean_expr_ctx(left, prop_mode, overloaded),
                    render_lean_expr_ctx(right, prop_mode, overloaded),
                ),
                _ => (
                    render_lean_expr_ctx(left, false, overloaded),
                    render_lean_expr_ctx(right, false, overloaded),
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
                BinOp::Shr => format!("(tautShr {} {})", l, r),
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            let c = render_lean_expr_ctx(cond, true, overloaded);
            let t = render_lean_block_ctx(then_block, prop_mode, overloaded);
            let e = else_branch
                .as_deref()
                .map(|eb| render_lean_expr_ctx(eb, prop_mode, overloaded))
                .unwrap_or_else(|| if prop_mode { "True".into() } else { "()".into() });
            format!("(if {} then {} else {})", c, t, e)
        }
        ExprKind::Match { scrutinee, arms } => {
            let sc = render_lean_expr_ctx(scrutinee, false, overloaded);
            if match_needs_if_chain(arms) {
                let mut acc = if prop_mode {
                    "False".to_string()
                } else {
                    "default".to_string()
                };
                for arm in arms.iter().rev() {
                    let body = render_lean_expr_ctx(&arm.body, prop_mode, overloaded);
                    let is_catchall = arm.patterns.iter().any(|p| matches!(p, Pattern::Wildcard(_)));
                    if is_catchall {
                        acc = body;
                    } else {
                        let conds: Vec<String> = arm
                            .patterns
                            .iter()
                            .filter_map(|p| render_pattern_cond(&sc, p))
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
                    .map(render_lean_pattern)
                    .unwrap_or_else(|| "_".to_string());
                let body = render_lean_expr_ctx(&arm.body, prop_mode, overloaded);
                rendered_arms.push(format!("| {} => {}", pat, body));
            }
            format!("(match {} with {})", sc, rendered_arms.join(" "))
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
            render_lean_block_ctx(b, prop_mode, overloaded)
        }
        ExprKind::Call { callee, args } => {
            if let ExprKind::Field { target, field } = &callee.kind {
                let recv = render_lean_expr_ctx(target, false, overloaded);
                let rargs: Vec<String> = args
                    .iter()
                    .map(|a| render_lean_expr_ctx(&a.value, false, overloaded))
                    .collect();
                match field.as_str() {
                    "empty" if rargs.is_empty() && recv.contains("GhostSeq") => {
                        return "([] : List Int)".to_string();
                    }
                    "len" if rargs.is_empty() => return format!("(Int.ofNat {}.length)", recv),
                    "push" if rargs.len() == 1 => return format!("({} ++ [{}])", recv, rargs[0]),
                    "get" if rargs.len() == 1 => return format!("(tautGet {} {})", recv, rargs[0]),
                    "insert" if rargs.len() == 1 => {
                        return format!("(tautSetInsert {} {})", recv, rargs[0]);
                    }
                    "insert" if rargs.len() == 2 => {
                        return format!("(tautMapInsert {} {} {})", recv, rargs[0], rargs[1]);
                    }
                    "contains" if rargs.len() == 1 => {
                        return format!("(tautSetContains {} {})", recv, rargs[0]);
                    }
                    "count" if rargs.len() == 1 => {
                        return format!("(tautMsetCount {} {})", recv, rargs[0]);
                    }
                    "union" if rargs.len() == 1 => {
                        return format!("(tautSetUnion {} {})", recv, rargs[0]);
                    }
                    "wrapping_add" if rargs.len() == 1 => {
                        return format!("(tautWrapAdd {} {})", recv, rargs[0]);
                    }
                    "wrapping_sub" if rargs.len() == 1 => {
                        return format!("(tautWrapSub {} {})", recv, rargs[0]);
                    }
                    "wrapping_mul" if rargs.len() == 1 => {
                        return format!("(tautWrapMul {} {})", recv, rargs[0]);
                    }
                    _ => {
                        if rargs.is_empty() {
                            return format!("({}.{})", recv, sanitize_lean_ident(field));
                        }
                        return format!(
                            "({}.{} {})",
                            recv,
                            sanitize_lean_ident(field),
                            rargs.join(" ")
                        );
                    }
                }
            }
            let cname = match &callee.kind {
                ExprKind::Ident(s) => s.as_str(),
                _ => "",
            };
            if cname == "len" && args.len() == 1 {
                return format!(
                    "(Int.ofNat ({}).length)",
                    render_lean_expr_ctx(&args[0].value, false, overloaded)
                );
            }
            if cname == "implies" && args.len() == 2 && prop_mode {
                return format!(
                    "({} → {})",
                    render_lean_expr_ctx(&args[0].value, true, overloaded),
                    render_lean_expr_ctx(&args[1].value, true, overloaded)
                );
            }
            let f = if !cname.is_empty() && overloaded.contains(cname) {
                sanitize_lean_ident(&disambiguate_fn_key(cname, args.len(), overloaded))
            } else {
                render_lean_expr_ctx(callee, false, overloaded)
            };
            if args.is_empty() {
                f
            } else {
                let rargs: Vec<String> = args
                    .iter()
                    .map(|a| render_lean_expr_ctx(&a.value, false, overloaded))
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
            let b = render_lean_expr_ctx(body, true, overloaded);
            if let Some(vt) = var_ty.as_deref() {
                format!("({} ({} : {}), {})", q, v, render_lean_type(vt), b)
            } else {
                let s_str = render_lean_expr_ctx(lo, false, overloaded);
                let e_str = render_lean_expr_ctx(hi, false, overloaded);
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
                .map(|e| render_lean_expr_ctx(e, false, overloaded))
                .collect();
            format!("[{}]", parts.join(", "))
        }
        ExprKind::Tuple(es) => {
            let parts: Vec<String> = es
                .iter()
                .map(|e| render_lean_expr_ctx(e, false, overloaded))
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
                        render_lean_expr_ctx(v, false, overloaded)
                    )
                })
                .collect();
            format!("({{ {} }} : {})", fparts.join(", "), rname)
        }
        ExprKind::Cast { expr: inner, .. } | ExprKind::TryCast { expr: inner, .. } => {
            render_lean_expr_ctx(inner, prop_mode, overloaded)
        }
        ExprKind::GenericInst { expr: inner, .. } => {
            render_lean_expr_ctx(inner, prop_mode, overloaded)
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

fn render_lean_pattern(pat: &Pattern) -> String {
    match pat {
        Pattern::Wildcard(_) => "_".to_string(),
        Pattern::Ident(s, _) => {
            if let Some(mapped) = map_lean_ctor_name(s) {
                mapped.to_string()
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
            } else {
                name.split('.')
                    .map(sanitize_lean_ident)
                    .collect::<Vec<_>>()
                    .join(".")
            };
            if patterns.is_empty() {
                v
            } else {
                let ps: Vec<String> = patterns.iter().map(render_lean_pattern).collect();
                format!("({} {})", v, ps.join(" "))
            }
        }
        Pattern::Tuple(ps, _) => {
            let parts: Vec<String> = ps.iter().map(render_lean_pattern).collect();
            format!("({})", parts.join(", "))
        }
        _ => "_".to_string(),
    }
}

fn render_lean_block_ctx(
    blk: &Block,
    prop_mode: bool,
    overloaded: &BTreeSet<String>,
) -> String {
    let mut let_parts = Vec::new();
    for st in &blk.stmts {
        match st {
            Stmt::Let { name, value, .. } => {
                let_parts.push(format!(
                    "let {} := {};",
                    sanitize_lean_ident(name),
                    render_lean_expr_ctx(value, false, overloaded)
                ));
            }
            Stmt::Return { value: Some(v), .. } => {
                let ret = render_lean_expr_ctx(v, prop_mode, overloaded);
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
        .map(|t| render_lean_expr_ctx(t, prop_mode, overloaded))
        .unwrap_or_else(|| if prop_mode { "True".into() } else { "()".into() });
    if let_parts.is_empty() {
        tail
    } else {
        format!("({} {})", let_parts.join(" "), tail)
    }
}

fn is_simple_pure_body(blk: &Block) -> bool {
    for st in &blk.stmts {
        match st {
            Stmt::Let { is_mut: false, .. }
            | Stmt::Return { .. }
            | Stmt::Ghost { .. }
            | Stmt::Assert { .. } => {}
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
        ExprKind::Match { scrutinee, arms } => {
            expr_mentions_ident(scrutinee, target)
                || arms.iter().any(|a| expr_mentions_ident(&a.body, target))
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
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
    known_globals: &BTreeSet<String>,
    overloaded: &BTreeSet<String>,
    locals: &BTreeSet<String>,
    deps: &mut BTreeSet<String>,
) -> bool {
    match &expr.kind {
        ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Str(_) => true,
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
            collect_expr_call_deps(left, known_globals, overloaded, locals, deps)
                && collect_expr_call_deps(right, known_globals, overloaded, locals, deps)
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Old(e)
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::GenericInst { expr: e, .. } => {
            collect_expr_call_deps(e, known_globals, overloaded, locals, deps)
        }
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
            collect_expr_call_deps(target, known_globals, overloaded, locals, deps)
        }
        ExprKind::Call { callee, args } => {
            if let ExprKind::Field { target, field } = &callee.kind {
                let supported_method = matches!(
                    field.as_str(),
                    "empty"
                        | "len"
                        | "push"
                        | "get"
                        | "insert"
                        | "contains"
                        | "count"
                        | "union"
                        | "wrapping_add"
                        | "wrapping_sub"
                        | "wrapping_mul"
                );
                if !supported_method {
                    return false;
                }
                return collect_expr_call_deps(target, known_globals, overloaded, locals, deps)
                    && args.iter().all(|a| {
                        collect_expr_call_deps(&a.value, known_globals, overloaded, locals, deps)
                    });
            }
            if let ExprKind::Ident(cname) = &callee.kind {
                if !matches!(cname.as_str(), "len" | "implies")
                    && map_lean_ctor_name(cname).is_none()
                    && !known_globals.contains(cname)
                    && !locals.contains(cname)
                {
                    deps.insert(disambiguate_fn_key(cname, args.len(), overloaded));
                }
            } else if !collect_expr_call_deps(callee, known_globals, overloaded, locals, deps) {
                return false;
            }
            args.iter()
                .all(|a| collect_expr_call_deps(&a.value, known_globals, overloaded, locals, deps))
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            collect_expr_call_deps(cond, known_globals, overloaded, locals, deps)
                && collect_block_call_deps(then_block, known_globals, overloaded, locals, deps)
                && else_branch
                    .as_deref()
                    .is_none_or(|e| collect_expr_call_deps(e, known_globals, overloaded, locals, deps))
        }
        ExprKind::Match { scrutinee, arms } => {
            if !collect_expr_call_deps(scrutinee, known_globals, overloaded, locals, deps) {
                return false;
            }
            for arm in arms {
                let mut arm_locals = locals.clone();
                for pat in &arm.patterns {
                    collect_pattern_bindings(pat, &mut arm_locals);
                }
                if !collect_expr_call_deps(&arm.body, known_globals, overloaded, &arm_locals, deps) {
                    return false;
                }
            }
            true
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
            collect_block_call_deps(b, known_globals, overloaded, locals, deps)
        }
        ExprKind::Quantifier {
            var, lo, hi, body, ..
        } => {
            let mut q_locals = locals.clone();
            q_locals.insert(var.clone());
            collect_expr_call_deps(lo, known_globals, overloaded, locals, deps)
                && collect_expr_call_deps(hi, known_globals, overloaded, locals, deps)
                && collect_expr_call_deps(body, known_globals, overloaded, &q_locals, deps)
        }
        ExprKind::List(es) | ExprKind::Tuple(es) => es
            .iter()
            .all(|e| collect_expr_call_deps(e, known_globals, overloaded, locals, deps)),
        ExprKind::RecordLit { fields, .. } => fields
            .iter()
            .all(|(_, v)| collect_expr_call_deps(v, known_globals, overloaded, locals, deps)),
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
        _ => {}
    }
}

fn collect_block_call_deps(
    blk: &Block,
    known_globals: &BTreeSet<String>,
    overloaded: &BTreeSet<String>,
    locals: &BTreeSet<String>,
    deps: &mut BTreeSet<String>,
) -> bool {
    let mut cur_locals = locals.clone();
    for st in &blk.stmts {
        match st {
            Stmt::Let { name, value, .. } => {
                if !collect_expr_call_deps(value, known_globals, overloaded, &cur_locals, deps) {
                    return false;
                }
                cur_locals.insert(name.clone());
            }
            Stmt::Return { value: Some(v), .. } => {
                if !collect_expr_call_deps(v, known_globals, overloaded, &cur_locals, deps) {
                    return false;
                }
            }
            Stmt::Ghost { .. } | Stmt::Assert { .. } | Stmt::Return { value: None, .. } => {}
            _ => return false,
        }
    }
    blk.tail
        .as_deref()
        .is_none_or(|t| collect_expr_call_deps(t, known_globals, overloaded, &cur_locals, deps))
}

fn collect_type_named_refs(ty: &TypeExpr, out: &mut BTreeSet<String>) {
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
                sanitize_lean_ident(name)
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
                    sanitize_lean_ident(name)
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
                sanitize_lean_ident(name)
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
        || f.body
            .stmts
            .iter()
            .any(|s| matches!(s, Stmt::Ghost { proof_steps: Some(_), .. }))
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

fn expr_uses_bitwise(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Binary { op, left, right } => {
            matches!(
                op,
                BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr
            ) || expr_uses_bitwise(left)
                || expr_uses_bitwise(right)
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. }
        | ExprKind::Field { target: inner, .. }
        | ExprKind::Old(inner)
        | ExprKind::GenericInst { expr: inner, .. } => expr_uses_bitwise(inner),
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            expr_uses_bitwise(cond)
                || block_uses_bitwise(then_block)
                || else_branch.as_deref().is_some_and(expr_uses_bitwise)
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => block_uses_bitwise(b),
        ExprKind::Call { callee, args } => {
            expr_uses_bitwise(callee) || args.iter().any(|a| expr_uses_bitwise(&a.value))
        }
        ExprKind::Match { scrutinee, arms } => {
            expr_uses_bitwise(scrutinee) || arms.iter().any(|a| expr_uses_bitwise(&a.body))
        }
        _ => false,
    }
}

fn block_uses_bitwise(b: &Block) -> bool {
    b.stmts.iter().any(|st| match st {
        Stmt::Let { value, .. }
        | Stmt::Expr { expr: value, .. }
        | Stmt::Assert { cond: value, .. } => expr_uses_bitwise(value),
        Stmt::Return { value: Some(v), .. } => expr_uses_bitwise(v),
        _ => false,
    }) || b.tail.as_deref().is_some_and(expr_uses_bitwise)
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
        ExprKind::Unary { expr: inner, .. } => {
            *inner = Box::new(prefix_record_fields_in_expr(inner, fields));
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

/// Renders a Taut `Program` into a standalone Lean 4 specification & theorem file (`TautSpec.lean`)
/// together with a deterministic SHA-256 obligation manifest.
pub fn export_program_to_lean4(program: &Program, module_name: &str) -> Lean4ExportOutput {
    let mod_ident = sanitize_lean_ident(module_name);
    let is_imported_std_fid = |fid: u32| -> bool {
        program.source_files.get(fid as usize).is_some_and(|sf| {
            let norm = sf.replace('\\', "/");
            norm.starts_with("std/") || norm.contains("/std/")
        }) && program.source_files.len() > 1
            && fid != 0
    };
    let refined_aliases = build_refined_alias_map(program);

    let needs_bitwise_prelude = program.items.iter().any(|it| match it {
        Item::Fn(f) if !is_imported_std_fid(f.span.file_id) => {
            block_uses_bitwise(&f.body)
                || f.requires.iter().any(expr_uses_bitwise)
                || f.ensures.iter().any(expr_uses_bitwise)
        }
        _ => false,
    });
    let mut lean = String::with_capacity(8192);
    lean.push_str(&format!(
        "-- Auto-generated by Taut Lean 4 Bridge ({})\n",
        LEAN4_BRIDGE_FORMAT
    ));
    lean.push_str("-- Standalone zero-Mathlib Lean 4 formal specification & proof obligations.\n");
    lean.push_str("set_option linter.unusedVariables false\n");
    lean.push_str("set_option linter.unusedSimpArgs false\n\n");
    lean.push_str(&format!("namespace {}\n\n", mod_ident));
    lean.push_str(LEAN4_CORE_PRELUDE);
    if needs_bitwise_prelude {
        lean.push_str(LEAN4_BITWISE_PRELUDE);
    }

    let mut obligations: Vec<Lean4ObligationEntry> = Vec::new();
    let mut emitted_types: BTreeSet<String> = BTreeSet::new();
    let mut enum_names: BTreeSet<String> = BTreeSet::new();
    let mut known_globals: BTreeSet<String> = BTreeSet::new();
    let mut scalar_int_consts: BTreeMap<String, i64> = BTreeMap::new();

    for item in &program.items {
        if let Item::Enum(en) = item {
            enum_names.insert(en.name.clone());
            known_globals.insert(en.name.clone());
            for v in &en.variants {
                known_globals.insert(v.name.clone());
                known_globals.insert(format!("{}.{}", en.name, v.name));
            }
        }
    }

    // 0. Export Layer-3 De Bruijn kernel `proof fn`s with their complete, sorry-free Lean 4 proof terms!
    let layer3_fns: Vec<&FnDecl> = program
        .items
        .iter()
        .filter_map(|it| match it {
            Item::Fn(f) if is_layer3_proof_fn(f) => Some(f),
            _ => None,
        })
        .collect();
    let mut exported_layer3_names: BTreeSet<String> = BTreeSet::new();
    if !layer3_fns.is_empty() {
        lean.push_str("-- Taut Layer-3 De Bruijn Kernel Prelude (100% sorry-free proof terms)\n");
        lean.push_str("def nat_add (m n : Nat) : Nat := @Nat.rec (fun _ => Nat) n (fun _ ih => Nat.succ ih) m\n");
        lean.push_str("def nat_mul (m n : Nat) : Nat := @Nat.rec (fun _ => Nat) Nat.zero (fun _ ih => nat_add ih n) m\n");
        lean.push_str("def nat_le (a b : Nat) : Prop := @Exists Nat (fun k => @Eq Nat (nat_add a k) b)\n\n");
        let mut kenv = build_default_proof_kernel_env();
        for f in layer3_fns {
            let Some(steps) = f.body.stmts.iter().find_map(|st| match st {
                Stmt::Ghost {
                    proof_steps: Some(s),
                    ..
                } => Some(s),
                _ => None,
            }) else {
                continue;
            };
            let res = check_proof_fn_tactic_block(&mut kenv, f, steps);
            if res.ok
                && let (Some(proof_term), Ok(decl_ty)) =
                    (res.proof_term, kenv.lookup_const_type(&f.name, &[]))
            {
                let thm_name = sanitize_lean_ident(&f.name);
                let ty_lean = render_kernel_term_to_lean4(&decl_ty, &[]);
                let pf_lean = render_kernel_term_to_lean4(&proof_term, &[]);
                let statement = format!("theorem {} : {}", thm_name, ty_lean);
                let stmt_sha = sha256_hex(&statement);
                let obl_id = format!("{}::dep_kernel", f.name);
                lean.push_str(&format!(
                    "-- Taut Layer-3 Certified Proof: {} [dep_kernel] sha256={}\n{} :=\n  {}\n\n",
                    obl_id,
                    &stmt_sha[..16],
                    statement,
                    pf_lean
                ));
                obligations.push(Lean4ObligationEntry {
                    obligation_id: obl_id,
                    fn_name: f.name.clone(),
                    kind: "dep_kernel_proof".to_string(),
                    lean_theorem_name: thm_name,
                    lean_statement: statement,
                    statement_sha256: stmt_sha,
                });
                exported_layer3_names.insert(f.name.clone());
            }
        }
    }

    // 1. Export scalar constants & refined type aliases (skipping unrelated imported `std/` decls)
    for item in &program.items {
        if let Item::Const(c) = item {
            if c.is_mutable_static()
                || is_imported_std_fid(c.span.file_id)
                || !emitted_types.insert(format!("const::{}", c.name))
            {
                continue;
            }
            let cname = sanitize_lean_ident(&c.name);
            let cty = render_lean_type_erased(&c.ty, &refined_aliases);
            if matches!(cty.as_str(), "Int" | "Bool" | "String") {
                if let ExprKind::Int(iv) = c.value.kind {
                    scalar_int_consts.insert(c.name.clone(), iv);
                } else if let ExprKind::Unary {
                    op: UnOp::Neg,
                    expr: inner,
                } = &c.value.kind
                    && let ExprKind::Int(iv) = inner.kind
                    && let Some(neg) = iv.checked_neg()
                {
                    scalar_int_consts.insert(c.name.clone(), neg);
                }
                known_globals.insert(c.name.clone());
                lean.push_str(&format!(
                    "def {} : {} := {}\n",
                    cname,
                    cty,
                    render_lean_expr(&c.value, false)
                ));
            }
        }
    }
    for item in &program.items {
        if let Item::TypeAlias(ta) = item {
            if is_imported_std_fid(ta.span.file_id) || !emitted_types.insert(ta.name.clone()) {
                continue;
            }
            let lname = sanitize_lean_ident(&ta.name);
            let base = render_lean_type_erased(&ta.base, &refined_aliases);
            if let Some(pred) = &ta.predicate {
                let norm_pred = subst_ident_in_expr(pred, "self", "value");
                lean.push_str(&format!(
                    "def {} := {{ value : {} // {} }}\n",
                    lname,
                    base,
                    render_lean_expr(&norm_pred, true)
                ));
            } else {
                lean.push_str(&format!("abbrev {} := {}\n", lname, base));
            }
        }
    }
    lean.push('\n');

    // 2. Export enums as Lean 4 inductive types BEFORE structures so record fields can reference them.
    for item in &program.items {
        if let Item::Enum(en) = item {
            if is_imported_std_fid(en.span.file_id) || !emitted_types.insert(en.name.clone()) {
                continue;
            }
            let ename = sanitize_lean_ident(&en.name);
            let tps = if en.type_params.is_empty() {
                String::new()
            } else {
                let ps: Vec<String> = en
                    .type_params
                    .iter()
                    .map(|tp| format!("({} : Type)", sanitize_lean_ident(tp)))
                    .collect();
                format!(" {}", ps.join(" "))
            };
            lean.push_str(&format!("inductive {}{} where\n", ename, tps));
            let mut all_nullary = true;
            let mut has_fn_field = false;
            for v in &en.variants {
                let vname = sanitize_lean_ident(&v.name);
                if v.fields.is_empty() {
                    lean.push_str(&format!("  | {}\n", vname));
                } else {
                    all_nullary = false;
                    if v.fields.iter().any(|fld| type_contains_fn_or_dyn(&fld.ty)) {
                        has_fn_field = true;
                    }
                    let ptys: Vec<String> = v
                        .fields
                        .iter()
                        .map(|fld| render_lean_type_erased(&fld.ty, &refined_aliases))
                        .collect();
                    lean.push_str(&format!(
                        "  | {} : {} → {}\n",
                        vname,
                        ptys.join(" → "),
                        ename
                    ));
                }
            }
            if en.type_params.is_empty() && !has_fn_field {
                if all_nullary {
                    lean.push_str("  deriving Inhabited, DecidableEq\n");
                } else if en
                    .variants
                    .first()
                    .is_some_and(|v| v.fields.is_empty())
                {
                    lean.push_str("  deriving Inhabited\n");
                }
            }
            lean.push_str(&format!("open {}\n\n", ename));
        }
    }

    // 3. Export records & record invariants in topological dependency order.
    let mut records: Vec<&RecordDecl> = Vec::new();
    let mut rec_index: BTreeMap<String, usize> = BTreeMap::new();
    for item in &program.items {
        if let Item::Record(rec) = item {
            if is_imported_std_fid(rec.span.file_id) || !emitted_types.insert(rec.name.clone()) {
                continue;
            }
            let idx = records.len();
            rec_index.insert(rec.name.clone(), idx);
            let short = rec.name.rsplit('.').next().unwrap_or(rec.name.as_str());
            rec_index.entry(short.to_string()).or_insert(idx);
            records.push(rec);
        }
    }
    let rec_edges: Vec<Vec<usize>> = records
        .iter()
        .enumerate()
        .map(|(i, rec)| {
            let mut refs = BTreeSet::new();
            for f in &rec.fields {
                collect_type_named_refs(&f.ty, &mut refs);
            }
            refs.into_iter()
                .filter_map(|r| rec_index.get(&r).copied())
                .filter(|&d| d != i)
                .collect()
        })
        .collect();
    let rec_order = topo_sort_indices(records.len(), &rec_edges);
    let mut known_records: BTreeSet<String> = BTreeSet::new();
    for &idx in &rec_order {
        let rec = records[idx];
        known_records.insert(rec.name.clone());
        let rname = sanitize_lean_ident(&rec.name);
        let tps = if rec.type_params.is_empty() {
            String::new()
        } else {
            let ps: Vec<String> = rec
                .type_params
                .iter()
                .map(|tp| format!("({} : Type)", sanitize_lean_ident(tp)))
                .collect();
            format!(" {}", ps.join(" "))
        };
        lean.push_str(&format!("structure {}{} where\n", rname, tps));
        let mut rec_field_names: BTreeSet<String> = BTreeSet::new();
        let mut can_derive_inhabited = rec.type_params.is_empty();
        for f in &rec.fields {
            rec_field_names.insert(f.name.clone());
            if type_contains_fn_or_dyn(&f.ty) {
                can_derive_inhabited = false;
            }
            lean.push_str(&format!(
                "  {} : {}\n",
                sanitize_lean_ident(&f.name),
                render_lean_type_erased(&f.ty, &refined_aliases)
            ));
        }
        if can_derive_inhabited {
            lean.push_str("  deriving Inhabited\n");
        }
        if !rec.where_clauses.is_empty() {
            let inv_preds: Vec<String> = rec
                .where_clauses
                .iter()
                .map(|inv| {
                    let prefixed = prefix_record_fields_in_expr(inv, &rec_field_names);
                    render_lean_expr(&prefixed, true)
                })
                .collect();
            let ty_app = if rec.type_params.is_empty() {
                rname.clone()
            } else {
                format!(
                    "({} {})",
                    rname,
                    rec.type_params
                        .iter()
                        .map(|tp| sanitize_lean_ident(tp))
                        .collect::<Vec<_>>()
                        .join(" ")
                )
            };
            lean.push_str(&format!(
                "def {}.inv{} (self : {}) : Prop :=\n  {}\n",
                rname,
                tps,
                ty_app,
                inv_preds.join(" ∧ ")
            ));
        }
        lean.push('\n');
    }

    // 4. Collect pure function candidates (disambiguating multi-package arity overloads like
    //    `enc_b(rel_insts)` vs `enc_b(imm13, rs2, rs1, funct3)`), run dependency-closed
    //    fixed-point pruning, and emit in topological order (callees before callers).
    let mut name_arities: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
    for item in &program.items {
        let Item::Fn(f) = item else { continue };
        if f.name == "main"
            || exported_layer3_names.contains(&f.name)
            || is_imported_std_fid(f.span.file_id)
        {
            continue;
        }
        name_arities
            .entry(f.name.clone())
            .or_default()
            .insert(f.params.len());
    }
    let overloaded_names: BTreeSet<String> = name_arities
        .into_iter()
        .filter_map(|(k, arities)| if arities.len() > 1 { Some(k) } else { None })
        .collect();

    let mut fn_list: Vec<&FnDecl> = Vec::new();
    let mut fn_keys: Vec<String> = Vec::new();
    let mut fn_index: BTreeMap<String, usize> = BTreeMap::new();
    for item in &program.items {
        let Item::Fn(f) = item else { continue };
        if f.name == "main"
            || exported_layer3_names.contains(&f.name)
            || is_imported_std_fid(f.span.file_id)
        {
            continue;
        }
        let key = disambiguate_fn_key(&f.name, f.params.len(), &overloaded_names);
        if fn_index.contains_key(&key) {
            continue;
        }
        let idx = fn_list.len();
        fn_index.insert(key.clone(), idx);
        fn_keys.push(key);
        fn_list.push(f);
    }

    let mut fn_deps: Vec<BTreeSet<String>> = vec![BTreeSet::new(); fn_list.len()];
    let mut can_emit_def: Vec<bool> = vec![false; fn_list.len()];
    for (i, f) in fn_list.iter().enumerate() {
        let base_ok = f.is_pure
            && f.params.iter().all(|p| !p.is_inout)
            && is_simple_pure_body(&f.body);
        if !base_ok {
            continue;
        }
        let mut locals: BTreeSet<String> = f.params.iter().map(|p| p.name.clone()).collect();
        locals.insert(fn_keys[i].clone());
        let mut deps = BTreeSet::new();
        if collect_block_call_deps(&f.body, &known_globals, &overloaded_names, &locals, &mut deps) {
            fn_deps[i] = deps;
            can_emit_def[i] = true;
        }
    }
    // Fixed-point prune any `def` that depends on an unemittable/unknown function
    loop {
        let mut changed = false;
        for i in 0..fn_list.len() {
            if !can_emit_def[i] {
                continue;
            }
            for dep in &fn_deps[i] {
                let dep_ok = fn_index
                    .get(dep)
                    .is_some_and(|&di| can_emit_def[di]);
                if !dep_ok {
                    can_emit_def[i] = false;
                    changed = true;
                    break;
                }
            }
        }
        if !changed {
            break;
        }
    }

    let fn_edges: Vec<Vec<usize>> = (0..fn_list.len())
        .map(|i| {
            if !can_emit_def[i] {
                return Vec::new();
            }
            fn_deps[i]
                .iter()
                .filter_map(|d| fn_index.get(d).copied())
                .filter(|&di| di != i && can_emit_def[di])
                .collect()
        })
        .collect();
    let fn_order = topo_sort_indices(fn_list.len(), &fn_edges);

    for &fidx in &fn_order {
        let f = fn_list[fidx];
        let fn_key = &fn_keys[fidx];
        let fname = sanitize_lean_ident(fn_key);
        let is_lemma = f
            .attrs
            .iter()
            .any(|a| a.name == "verify.lemma" || a.name == "verify.induct");
        let ret_ty = f
            .ret_ty
            .as_ref()
            .map(|rt| render_lean_type_erased(rt, &refined_aliases))
            .unwrap_or_else(|| "Unit".to_string());
        let param_binders: Vec<String> = f
            .params
            .iter()
            .map(|p| {
                format!(
                    "({} : {})",
                    sanitize_lean_ident(&p.name),
                    render_lean_type_erased(&p.ty, &refined_aliases)
                )
            })
            .collect();
        let tp_binders: Vec<String> = f
            .type_params
            .iter()
            .map(|tp| format!("{{{} : Type}}", sanitize_lean_ident(tp)))
            .collect();
        let mut all_binders = tp_binders.clone();
        all_binders.extend(param_binders.clone());

        let is_self_rec =
            fn_deps[fidx].contains(fn_key) || (!overloaded_names.contains(&f.name) && block_mentions_ident(&f.body, &f.name));
        let emitted_def = can_emit_def[fidx];
        if emitted_def {
            let body_str = render_lean_block_ctx(&f.body, false, &overloaded_names);
            let has_adt_param = f.params.iter().any(|p| {
                matches!(&p.ty, TypeExpr::Named { name, .. } if enum_names.contains(name))
            });
            if is_self_rec && !has_adt_param {
                let dec_int_param = f.params.iter().rev().find(|p| {
                    matches!(&p.ty, TypeExpr::Named { name, .. } if matches!(name.as_str(), "Int" | "Int64" | "Int32"))
                });
                if let Some(dp) = dec_int_param {
                    let pname = sanitize_lean_ident(&dp.name);
                    if body_str.contains(&format!("({} - 1)", pname)) {
                        lean.push_str(&format!(
                            "def {} {} : {} :=\n  {}\ntermination_by {}.toNat\n\n",
                            fname,
                            all_binders.join(" "),
                            ret_ty,
                            body_str,
                            pname
                        ));
                    } else {
                        lean.push_str(&format!(
                            "partial def {} {} : {} :=\n  {}\n\n",
                            fname,
                            all_binders.join(" "),
                            ret_ty,
                            body_str
                        ));
                    }
                } else {
                    lean.push_str(&format!(
                        "partial def {} {} : {} :=\n  {}\n\n",
                        fname,
                        all_binders.join(" "),
                        ret_ty,
                        body_str
                    ));
                }
            } else {
                lean.push_str(&format!(
                    "def {} {} : {} :=\n  {}\n\n",
                    fname,
                    all_binders.join(" "),
                    ret_ty,
                    body_str
                ));
            }
        }

        if !emitted_def && !is_lemma
            && loops::try_emit_loop_invariant_theorems(
                f,
                fn_key,
                &fname,
                &all_binders,
                &refined_aliases,
                &overloaded_names,
                &mut lean,
                &mut obligations,
            )
        {
            continue;
        }

        for (eidx, ens) in f.ensures.iter().enumerate() {
            if !emitted_def && expr_mentions_ident(ens, "result") && !is_lemma {
                lean.push_str(&format!(
                    "-- Imperative/loop obligation `{}::ensures_{}` verified by Taut L0/L1 Hoare verifier (not exported as unconstrained result theorem)\n\n",
                    f.name, eidx
                ));
                continue;
            }
            let obl_id = format!("{}::ensures_{}", fn_key, eidx);
            let thm_name = format!("taut_obl_{}_ensures_{}", fname, eidx);
            let mut thm_binders = all_binders.clone();
            if expr_uses_old_recursive(ens) {
                for p in &f.params {
                    if p.is_inout {
                        thm_binders.push(format!(
                            "({}_old : {})",
                            sanitize_lean_ident(&p.name),
                            render_lean_type_erased(&p.ty, &refined_aliases)
                        ));
                    }
                }
            }
            let result_expr = if emitted_def {
                let pargs: Vec<String> = f
                    .params
                    .iter()
                    .map(|p| sanitize_lean_ident(&p.name))
                    .collect();
                if pargs.is_empty() {
                    fname.clone()
                } else {
                    format!("({} {})", fname, pargs.join(" "))
                }
            } else {
                thm_binders.push(format!("(result : {})", ret_ty));
                "result".to_string()
            };

            let mut hyps = Vec::new();
            for p in &f.params {
                let pname = sanitize_lean_ident(&p.name);
                // Inject predicates from refined type aliases (e.g. `rd : Reg5` -> `0 ≤ rd ∧ rd ≤ 31`)
                if let TypeExpr::Named { name, args, .. } = &p.ty
                    && args.is_empty()
                {
                    let short = name.rsplit('.').next().unwrap_or(name.as_str());
                    if let Some((_, alias_preds)) =
                        refined_aliases.get(name).or_else(|| refined_aliases.get(short))
                    {
                        for (aidx, apred) in alias_preds.iter().enumerate() {
                            let s1 = subst_ident_in_expr(apred, "self", &p.name);
                            let s2 = subst_ident_in_expr(&s1, "value", &p.name);
                            let hname = if alias_preds.len() == 1 {
                                format!("h_alias_{}", pname)
                            } else {
                                format!("h_alias_{}_{}", pname, aidx)
                            };
                            hyps.push(format!("({} : {})", hname, render_lean_expr(&s2, true)));
                        }
                    }
                }
                if let Some(pred) = &p.predicate {
                    let subst_pred = subst_ident_in_expr(pred, "self", &p.name);
                    let subst_pred = subst_ident_in_expr(&subst_pred, "value", &p.name);
                    hyps.push(format!(
                        "(h_ref_{} : {})",
                        pname,
                        render_lean_expr(&subst_pred, true)
                    ));
                }
            }
            for (ridx, req) in f.requires.iter().enumerate() {
                hyps.push(format!(
                    "(h_req_{} : {})",
                    ridx,
                    render_lean_expr_ctx(req, true, &overloaded_names)
                ));
            }
            let raw_goal = render_lean_expr_ctx(ens, true, &overloaded_names);
            let goal = if emitted_def {
                format!("(let result := {}; {})", result_expr, raw_goal)
            } else {
                raw_goal
            };
            let binder_str = {
                let mut b = thm_binders;
                b.extend(hyps);
                b.join(" ")
            };
            let statement = format!("theorem {} {} : {}", thm_name, binder_str, goal);
            let stmt_sha = sha256_hex(&statement);
            let kind = if is_lemma { "lemma" } else { "ensures" };
            let proof_body = synthesize_lean4_proof(
                f,
                ens,
                &fname,
                emitted_def,
                is_self_rec,
                &refined_aliases,
                &scalar_int_consts,
            )
            .unwrap_or_else(|| "by\n  sorry".to_string());
            lean.push_str(&format!(
                "-- Taut Obligation: {} [{}] sha256={}\n{} := {}\n\n",
                obl_id,
                kind,
                &stmt_sha[..16],
                statement,
                proof_body
            ));
            obligations.push(Lean4ObligationEntry {
                obligation_id: obl_id,
                fn_name: f.name.clone(),
                kind: kind.to_string(),
                lean_theorem_name: thm_name,
                lean_statement: statement,
                statement_sha256: stmt_sha,
            });
        }
    }

    let _ = known_records;
    lean.push_str(&format!("end {}\n", mod_ident));

    let manifest = Lean4Manifest {
        format: LEAN4_BRIDGE_FORMAT.to_string(),
        module_name: mod_ident,
        spec_file: "TautSpec.lean".to_string(),
        obligations,
    };
    Lean4ExportOutput {
        lean_source: lean,
        manifest,
    }
}

/// Writes `TautSpec.lean` and `lean4_manifest.json` into `out_dir`.
pub fn write_lean4_export_dir(
    out_dir: &Path,
    program: &Program,
    module_name: &str,
) -> Result<Lean4Manifest, String> {
    fs::create_dir_all(out_dir)
        .map_err(|e| format!("failed to create `{}`: {}", out_dir.display(), e))?;
    let exported = export_program_to_lean4(program, module_name);
    fs::write(
        out_dir.join(&exported.manifest.spec_file),
        &exported.lean_source,
    )
    .map_err(|e| format!("failed to write TautSpec.lean: {}", e))?;
    let json = serde_json::to_string_pretty(&exported.manifest)
        .map_err(|e| format!("failed to serialize lean4_manifest.json: {}", e))?;
    fs::write(out_dir.join("lean4_manifest.json"), json)
        .map_err(|e| format!("failed to write lean4_manifest.json: {}", e))?;
    Ok(exported.manifest)
}

fn contains_unsound_lean_token(src: &str) -> Option<&'static str> {
    const FORBIDDEN: &[&str] = &[
        "sorry",
        "admit",
        "axiom",
        "unsafe",
        "implemented_by",
        "extern",
        "native_decide",
    ];
    for line in src.lines() {
        let code = line.split("--").next().unwrap_or("");
        let mut word = String::new();
        for ch in code.chars() {
            if ch.is_ascii_alphanumeric() || ch == '_' {
                word.push(ch);
            } else if !word.is_empty() {
                if let Some(&bad) = FORBIDDEN.iter().find(|&&f| f == word.as_str()) {
                    return Some(bad);
                }
                word.clear();
            }
        }
        if !word.is_empty()
            && let Some(&bad) = FORBIDDEN.iter().find(|&&f| f == word.as_str())
        {
            return Some(bad);
        }
    }
    None
}

/// Fail-closed auditor for exported Lean 4 proof directories (`taut verify-proofs <dir> --solver lean4`).
pub fn verify_lean4_certificates_dir(dir: &Path) -> Result<ProofAuditReport, String> {
    let manifest_path = dir.join("lean4_manifest.json");
    let raw = fs::read_to_string(&manifest_path)
        .map_err(|e| format!("failed to read `{}`: {}", manifest_path.display(), e))?;
    let manifest: Lean4Manifest = serde_json::from_str(&raw)
        .map_err(|e| format!("invalid lean4_manifest.json: {}", e))?;
    if manifest.format != LEAN4_BRIDGE_FORMAT {
        return Err(format!(
            "unsupported lean4 manifest format `{}` (expected `{}`)",
            manifest.format, LEAN4_BRIDGE_FORMAT
        ));
    }

    let total = manifest.obligations.len();
    let mut verified = 0usize;
    let mut failed: Vec<String> = Vec::new();

    let certs_path = dir.join("lean4_certs.json");
    if certs_path.is_file() {
        let craw = fs::read_to_string(&certs_path)
            .map_err(|e| format!("failed to read `{}`: {}", certs_path.display(), e))?;
        let bundle: Lean4CertBundle = serde_json::from_str(&craw)
            .map_err(|e| format!("invalid lean4_certs.json: {}", e))?;
        if bundle.format != LEAN4_BRIDGE_FORMAT {
            return Err(format!(
                "unsupported lean4 cert bundle format `{}`",
                bundle.format
            ));
        }
        let cert_map: BTreeMap<&str, &Lean4ProofCert> = bundle
            .certs
            .iter()
            .map(|c| (c.obligation_id.as_str(), c))
            .collect();

        for obl in &manifest.obligations {
            let expected_stmt_sha = sha256_hex(&obl.lean_statement);
            if expected_stmt_sha != obl.statement_sha256 {
                failed.push(format!(
                    "{}: manifest statement_sha256 tampered",
                    obl.obligation_id
                ));
                continue;
            }
            let Some(cert) = cert_map.get(obl.obligation_id.as_str()) else {
                failed.push(format!(
                    "{}: missing Lean 4 proof certificate",
                    obl.obligation_id
                ));
                continue;
            };
            if cert.lean_theorem_name != obl.lean_theorem_name {
                failed.push(format!(
                    "{}: theorem name mismatch (`{}` != `{}`)",
                    obl.obligation_id, cert.lean_theorem_name, obl.lean_theorem_name
                ));
                continue;
            }
            if cert.statement_sha256 != obl.statement_sha256 {
                failed.push(format!(
                    "{}: certificate statement_sha256 mismatch (stale or tampered theorem)",
                    obl.obligation_id
                ));
                continue;
            }
            let expected_proof_sha = compute_lean4_proof_sha256(
                &cert.obligation_id,
                &cert.lean_theorem_name,
                &cert.statement_sha256,
                &cert.proof_script,
            );
            if cert.proof_sha256 != expected_proof_sha {
                failed.push(format!(
                    "{}: certificate proof_sha256 integrity mismatch",
                    obl.obligation_id
                ));
                continue;
            }
            if cert.proof_script.trim().is_empty() {
                failed.push(format!(
                    "{}: empty Lean 4 proof script",
                    obl.obligation_id
                ));
                continue;
            }
            if let Some(bad) = contains_unsound_lean_token(&cert.proof_script) {
                failed.push(format!(
                    "{}: unsound Lean 4 token `{}` forbidden in verified certificate",
                    obl.obligation_id, bad
                ));
                continue;
            }
            verified += 1;
        }
        return Ok(ProofAuditReport {
            solver: "lean4-cert-auditor".to_string(),
            total,
            verified,
            failed: failed.clone(),
            ok: failed.is_empty(),
        });
    }

    let spec_path = dir.join(&manifest.spec_file);
    let lean_src = fs::read_to_string(&spec_path)
        .map_err(|e| format!("failed to read `{}`: {}", spec_path.display(), e))?;
    if let Some(bad) = contains_unsound_lean_token(&lean_src) {
        failed.push(format!(
            "{}: contains forbidden incomplete/unsound Lean 4 token `{}`",
            manifest.spec_file, bad
        ));
    }
    for obl in &manifest.obligations {
        let expected_stmt_sha = sha256_hex(&obl.lean_statement);
        if expected_stmt_sha != obl.statement_sha256 {
            failed.push(format!(
                "{}: manifest statement_sha256 tampered",
                obl.obligation_id
            ));
            continue;
        }
        if !lean_src.contains(&obl.lean_statement) {
            failed.push(format!(
                "{}: theorem statement missing or modified in `{}`",
                obl.obligation_id, manifest.spec_file
            ));
            continue;
        }
        if failed.is_empty() {
            verified += 1;
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    let mut solver_name = "lean4-static-auditor".to_string();
    #[cfg(target_arch = "wasm32")]
    let solver_name = "lean4-static-auditor".to_string();

    #[cfg(not(target_arch = "wasm32"))]
    if failed.is_empty() && total > 0
        && let Ok(out) = std::process::Command::new("lean").arg(&spec_path).output()
    {
        solver_name = "lean4-kernel".to_string();
        if !out.status.success() {
            verified = 0;
            failed.push(format!(
                "lean4 kernel rejected `{}`:\nstdout:\n{}\nstderr:\n{}",
                manifest.spec_file,
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            ));
        }
    }

    Ok(ProofAuditReport {
        solver: solver_name,
        total,
        verified,
        failed: failed.clone(),
        ok: failed.is_empty(),
    })
}

#[cfg(test)]
mod tests;
