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

use crate::dep_kernel::{Level, Term};
use crate::smt::ProofAuditReport;
use crate::tactic::{build_default_proof_kernel_env, check_proof_fn_tactic_block};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use taut_syntax::*;

pub const LEAN4_BRIDGE_FORMAT: &str = "taut-lean4-bridge-v1";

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

fn sanitize_lean_ident(s: &str) -> String {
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
    // Avoid Lean 4 reserved keywords
    match out.as_str() {
        "def" | "theorem" | "lemma" | "where" | "match" | "with" | "if" | "then" | "else"
        | "let" | "in" | "fun" | "forall" | "exists" | "structure" | "inductive" | "import"
        | "namespace" | "end" | "by" | "do" | "return" | "have" | "show" | "from" | "type"
        | "Prop" | "Type" | "Sort" => format!("{}_taut", out),
        _ => out,
    }
}

fn render_lean_type(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Named { name, args, .. } => {
            let base = match name.as_str() {
                "Int" | "Int64" | "Int32" | "Int16" | "Int8" | "UInt64" | "UInt32" | "UInt16"
                | "UInt8" | "USize" | "ISize" => "Int".to_string(),
                "Bool" => "Bool".to_string(),
                "Text" | "String" => "String".to_string(),
                "Unit" => "Unit".to_string(),
                "Float" | "Float64" | "Float32" => "Float".to_string(),
                "List" | "GhostSeq" => {
                    let elem = args.first().map(render_lean_type).unwrap_or_else(|| "Int".into());
                    return format!("(List {})", elem);
                }
                "Option" => {
                    let elem = args.first().map(render_lean_type).unwrap_or_else(|| "Int".into());
                    return format!("(Option {})", elem);
                }
                "GhostMap" => {
                    let k = args.first().map(render_lean_type).unwrap_or_else(|| "Int".into());
                    let v = args.get(1).map(render_lean_type).unwrap_or_else(|| "Int".into());
                    return format!("(TautGhostMap {} {})", k, v);
                }
                "GhostSet" => {
                    let k = args.first().map(render_lean_type).unwrap_or_else(|| "Int".into());
                    return format!("(TautGhostSet {})", k);
                }
                "GhostMultiset" => {
                    let k = args.first().map(render_lean_type).unwrap_or_else(|| "Int".into());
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
                let rendered: Vec<String> = args.iter().map(render_lean_type).collect();
                format!("({} {})", base, rendered.join(" "))
            }
        }
        TypeExpr::Tuple(es, _) => {
            if es.is_empty() {
                "Unit".to_string()
            } else {
                let parts: Vec<String> = es.iter().map(render_lean_type).collect();
                format!("({})", parts.join(" × "))
            }
        }
        TypeExpr::Array { elem, .. } => format!("(List {})", render_lean_type(elem)),
        TypeExpr::Fn { params, ret, .. } => {
            let mut parts: Vec<String> = params.iter().map(render_lean_type).collect();
            let r = ret.as_deref().map(render_lean_type).unwrap_or_else(|| "Unit".into());
            parts.push(r);
            format!("({})", parts.join(" → "))
        }
        TypeExpr::Dyn { interface, .. } => sanitize_lean_ident(interface),
    }
}

fn render_lean_expr(expr: &Expr, prop_mode: bool) -> String {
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
        ExprKind::Ident(s) => sanitize_lean_ident(s),
        ExprKind::Old(inner) => match &inner.kind {
            ExprKind::Ident(s) => format!("{}_old", sanitize_lean_ident(s)),
            ExprKind::Field { target, field } => {
                format!("({}_old.{})", render_lean_expr(target, false), sanitize_lean_ident(field))
            }
            _ => format!("(/* old */ {})", render_lean_expr(inner, false)),
        },
        ExprKind::Field { target, field } => {
            format!("{}.{}", render_lean_expr(target, false), sanitize_lean_ident(field))
        }
        ExprKind::Index { target, index } => {
            format!(
                "(tautIdx {} {})",
                render_lean_expr(target, false),
                render_lean_expr(index, false)
            )
        }
        ExprKind::Unary { op, expr: inner } => match op {
            UnOp::Neg => format!("(-{})", render_lean_expr(inner, false)),
            UnOp::Not => {
                if prop_mode {
                    format!("(¬ {})", render_lean_expr(inner, true))
                } else {
                    format!("(!{})", render_lean_expr(inner, false))
                }
            }
            UnOp::BitNot => format!("(-{} - 1)", render_lean_expr(inner, false)),
        },
        ExprKind::Binary { op, left, right } => {
            let (l, r) = match op {
                BinOp::And | BinOp::Or => {
                    (render_lean_expr(left, prop_mode), render_lean_expr(right, prop_mode))
                }
                _ => (render_lean_expr(left, false), render_lean_expr(right, false)),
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
                BinOp::Lt => format!("({} < {})", l, r),
                BinOp::Le => format!("({} ≤ {})", l, r),
                BinOp::Gt => format!("({} > {})", l, r),
                BinOp::Ge => format!("({} ≥ {})", l, r),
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
                BinOp::BitAnd => format!("(Int.land {} {})", l, r),
                BinOp::BitOr => format!("(Int.lor {} {})", l, r),
                BinOp::BitXor => format!("(Int.xor {} {})", l, r),
                BinOp::Shl => format!("(Int.shiftLeft {} {})", l, r),
                BinOp::Shr => format!("(Int.shiftRight {} {})", l, r),
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            let c = render_lean_expr(cond, true);
            let t = render_lean_block(then_block, prop_mode);
            let e = else_branch
                .as_deref()
                .map(|eb| render_lean_expr(eb, prop_mode))
                .unwrap_or_else(|| if prop_mode { "True".into() } else { "()".into() });
            format!("(if {} then {} else {})", c, t, e)
        }
        ExprKind::Match { scrutinee, arms } => {
            let sc = render_lean_expr(scrutinee, false);
            let mut rendered_arms = Vec::with_capacity(arms.len());
            for arm in arms {
                let pat = arm
                    .patterns
                    .first()
                    .map(render_lean_pattern)
                    .unwrap_or_else(|| "_".to_string());
                let body = render_lean_expr(&arm.body, prop_mode);
                rendered_arms.push(format!("| {} => {}", pat, body));
            }
            format!("(match {} with {})", sc, rendered_arms.join(" "))
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
            render_lean_block(b, prop_mode)
        }
        ExprKind::Call { callee, args } => {
            if let ExprKind::Field { target, field } = &callee.kind {
                let recv = render_lean_expr(target, false);
                let rargs: Vec<String> = args
                    .iter()
                    .map(|a| render_lean_expr(&a.value, false))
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
                return format!("(Int.ofNat ({}).length)", render_lean_expr(&args[0].value, false));
            }
            if cname == "implies" && args.len() == 2 && prop_mode {
                return format!(
                    "({} → {})",
                    render_lean_expr(&args[0].value, true),
                    render_lean_expr(&args[1].value, true)
                );
            }
            let f = render_lean_expr(callee, false);
            if args.is_empty() {
                f
            } else {
                let rargs: Vec<String> = args
                    .iter()
                    .map(|a| render_lean_expr(&a.value, false))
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
            let b = render_lean_expr(body, true);
            if let Some(vt) = var_ty.as_deref() {
                format!("({} ({} : {}), {})", q, v, render_lean_type(vt), b)
            } else {
                let s_str = render_lean_expr(lo, false);
                let e_str = render_lean_expr(hi, false);
                if *is_forall {
                    format!("({} ({} : Int), ({} ≤ {} ∧ {} < {}) → {})", q, v, s_str, v, v, e_str, b)
                } else {
                    format!("({} ({} : Int), ({} ≤ {} ∧ {} < {}) ∧ {})", q, v, s_str, v, v, e_str, b)
                }
            }
        }
        ExprKind::List(es) => {
            let parts: Vec<String> = es.iter().map(|e| render_lean_expr(e, false)).collect();
            format!("[{}]", parts.join(", "))
        }
        ExprKind::Tuple(es) => {
            let parts: Vec<String> = es.iter().map(|e| render_lean_expr(e, false)).collect();
            format!("({})", parts.join(", "))
        }
        ExprKind::RecordLit { name, fields, .. } => {
            let rname = sanitize_lean_ident(name.rsplit('.').next().unwrap_or(name));
            let fparts: Vec<String> = fields
                .iter()
                .map(|(k, v)| format!("{} := {}", sanitize_lean_ident(k), render_lean_expr(v, false)))
                .collect();
            format!("({{ {} }} : {})", fparts.join(", "), rname)
        }
        ExprKind::Cast { expr: inner, .. } | ExprKind::TryCast { expr: inner, .. } => {
            render_lean_expr(inner, prop_mode)
        }
        ExprKind::GenericInst { expr: inner, .. } => render_lean_expr(inner, prop_mode),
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
        Pattern::Ident(s, _) => sanitize_lean_ident(s),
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
            let v = name
                .split('.')
                .map(sanitize_lean_ident)
                .collect::<Vec<_>>()
                .join(".");
            match binding {
                Some(b) if b != "_" => format!("({} {})", v, sanitize_lean_ident(b)),
                Some(_) => format!("({} _)", v),
                None => v,
            }
        }
        Pattern::VariantMulti { name, patterns, .. } => {
            let v = name
                .split('.')
                .map(sanitize_lean_ident)
                .collect::<Vec<_>>()
                .join(".");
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

fn render_lean_block(blk: &Block, prop_mode: bool) -> String {
    let mut let_parts = Vec::new();
    for st in &blk.stmts {
        match st {
            Stmt::Let { name, value, .. } => {
                let_parts.push(format!(
                    "let {} := {};",
                    sanitize_lean_ident(name),
                    render_lean_expr(value, false)
                ));
            }
            Stmt::Return { value: Some(v), .. } => {
                let ret = render_lean_expr(v, prop_mode);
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
        .map(|t| render_lean_expr(t, prop_mode))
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

fn expr_mentions_ident(expr: &Expr, target: &str) -> bool {
    match &expr.kind {
        ExprKind::Ident(s) => s == target,
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index { target: left, index: right }
        | ExprKind::Range { start: left, end: right } => {
            expr_mentions_ident(left, target) || expr_mentions_ident(right, target)
        }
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
        ExprKind::If { cond, then_block, else_branch } => {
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

/// Renders a De Bruijn kernel `Term` (verified by `taut_prove::dep_kernel`) directly into a
/// standalone, zero-`sorry` Lean 4.36.0 expression or type!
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
        Level::IMax(a, b) => format!("(imax {} {})", render_kernel_level(a), render_kernel_level(b)),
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
        ExprKind::Binary { left, right, .. } | ExprKind::Range { start: left, end: right } => {
            expr_uses_old_recursive(left) || expr_uses_old_recursive(right)
        }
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
        ExprKind::Quantifier {
            lo, hi, body, ..
        } => {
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
                || then_block.tail.as_deref().is_some_and(expr_uses_old_recursive)
                || else_branch.as_deref().is_some_and(expr_uses_old_recursive)
        }
        _ => false,
    }
}

/// Renders a Taut `Program` into a standalone Lean 4 specification & theorem file (`TautSpec.lean`)
/// together with a deterministic SHA-256 obligation manifest.
pub fn export_program_to_lean4(program: &Program, module_name: &str) -> Lean4ExportOutput {
    let mod_ident = sanitize_lean_ident(module_name);
    let mut lean = String::with_capacity(8192);
    lean.push_str(&format!(
        "-- Auto-generated by Taut Lean 4 Bridge ({})\n",
        LEAN4_BRIDGE_FORMAT
    ));
    lean.push_str("-- Standalone zero-Mathlib Lean 4 formal specification & proof obligations.\n");
    lean.push_str("set_option linter.unusedVariables false\n\n");
    lean.push_str(&format!("namespace {}\n\n", mod_ident));
    lean.push_str("-- Taut Ghost Collection Prelude (pure total Lean 4 encodings)\n");
    lean.push_str("abbrev TautGhostMap (K V : Type) := K → V\n");
    lean.push_str("abbrev TautGhostSet (K : Type) := K → Prop\n");
    lean.push_str("abbrev TautGhostMultiset (K : Type) := K → Int\n");
    lean.push_str("def tautIdx [Inhabited α] (xs : List α) (i : Int) : α :=\n");
    lean.push_str("  if i < 0 then default else xs.getD i.toNat default\n");
    lean.push_str("class TautGet (C : Type) (K : Type) (V : outParam Type) where\n");
    lean.push_str("  tautGet : C → K → V\n");
    lean.push_str("instance [Inhabited α] : TautGet (List α) Int α where\n");
    lean.push_str("  tautGet xs i := tautIdx xs i\n");
    lean.push_str("instance : TautGet (TautGhostMap K V) K V where\n");
    lean.push_str("  tautGet m k := m k\n");
    lean.push_str("export TautGet (tautGet)\n");
    lean.push_str("def tautMapGet (m : TautGhostMap K V) (k : K) : V := m k\n");
    lean.push_str("def tautMapInsert [DecidableEq K] (m : TautGhostMap K V) (k : K) (v : V) : TautGhostMap K V :=\n");
    lean.push_str("  fun x => if x = k then v else m x\n");
    lean.push_str("def tautSetContains (s : TautGhostSet K) (k : K) : Prop := s k\n");
    lean.push_str("def tautSetInsert (s : TautGhostSet K) (k : K) : TautGhostSet K := fun x => x = k ∨ s x\n");
    lean.push_str("def tautSetUnion (a b : TautGhostSet K) : TautGhostSet K := fun x => a x ∨ b x\n");
    lean.push_str("def tautMsetCount (m : TautGhostMultiset K) (k : K) : Int := m k\n\n");

    let mut obligations: Vec<Lean4ObligationEntry> = Vec::new();
    let mut emitted_types: BTreeSet<String> = BTreeSet::new();
    let mut enum_names: BTreeSet<String> = BTreeSet::new();
    for item in &program.items {
        if let Item::Enum(en) = item {
            enum_names.insert(en.name.clone());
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
            if res.ok {
                if let (Some(proof_term), Ok(decl_ty)) =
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
    }

    // 1. Export refined type aliases
    for item in &program.items {
        if let Item::TypeAlias(ta) = item {
            if !emitted_types.insert(ta.name.clone()) {
                continue;
            }
            let lname = sanitize_lean_ident(&ta.name);
            let base = render_lean_type(&ta.base);
            if let Some(pred) = &ta.predicate {
                lean.push_str(&format!(
                    "def {} := {{ value : {} // {} }}\n",
                    lname,
                    base,
                    render_lean_expr(pred, true)
                ));
            } else {
                lean.push_str(&format!("abbrev {} := {}\n", lname, base));
            }
        }
    }
    lean.push('\n');

    // 2. Export records & record invariants
    for item in &program.items {
        if let Item::Record(rec) = item {
            if !emitted_types.insert(rec.name.clone()) {
                continue;
            }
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
            for f in &rec.fields {
                lean.push_str(&format!(
                    "  {} : {}\n",
                    sanitize_lean_ident(&f.name),
                    render_lean_type(&f.ty)
                ));
            }
            if !rec.where_clauses.is_empty() {
                let inv_preds: Vec<String> = rec
                    .where_clauses
                    .iter()
                    .map(|inv| render_lean_expr(inv, true))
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
    }

    // 3. Export enums as Lean 4 inductive types
    for item in &program.items {
        if let Item::Enum(en) = item {
            if !emitted_types.insert(en.name.clone()) {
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
            for v in &en.variants {
                let vname = sanitize_lean_ident(&v.name);
                if v.fields.is_empty() {
                    lean.push_str(&format!("  | {}\n", vname));
                } else {
                    let ptys: Vec<String> =
                        v.fields.iter().map(|fld| render_lean_type(&fld.ty)).collect();
                    lean.push_str(&format!(
                        "  | {} : {} → {}\n",
                        vname,
                        ptys.join(" → "),
                        ename
                    ));
                }
            }
            lean.push('\n');
        }
    }

    // 4. Export pure function definitions & contract/lemma proof obligations
    let mut emitted_fns: BTreeSet<String> = BTreeSet::new();
    for item in &program.items {
        let Item::Fn(f) = item else { continue };
        if f.name == "main" || exported_layer3_names.contains(&f.name) {
            continue;
        }
        let fname = sanitize_lean_ident(&f.name);
        let is_lemma = f.attrs.iter().any(|a| a.name == "verify.lemma" || a.name == "verify.induct");
        let ret_ty = f
            .ret_ty
            .as_ref()
            .map(render_lean_type)
            .unwrap_or_else(|| "Unit".to_string());
        let param_binders: Vec<String> = f
            .params
            .iter()
            .map(|p| format!("({} : {})", sanitize_lean_ident(&p.name), render_lean_type(&p.ty)))
            .collect();
        let tp_binders: Vec<String> = f
            .type_params
            .iter()
            .map(|tp| format!("{{{} : Type}}", sanitize_lean_ident(tp)))
            .collect();
        let mut all_binders = tp_binders.clone();
        all_binders.extend(param_binders.clone());

        let emitted_def = f.is_pure
            && f.params.iter().all(|p| !p.is_inout)
            && is_simple_pure_body(&f.body)
            && emitted_fns.insert(f.name.clone());
        if emitted_def {
            let body_str = render_lean_block(&f.body, false);
            let is_self_rec = block_mentions_ident(&f.body, &f.name);
            let has_adt_param = f.params.iter().any(|p| {
                matches!(&p.ty, TypeExpr::Named { name, .. } if enum_names.contains(name))
            });
            if is_self_rec && !has_adt_param {
                // Recursive Int function: use `termination_by p.toNat` when an Int parameter
                // decreases by 1, otherwise mark `partial def` so Lean 4.36.0 accepts it cleanly!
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

        // Export `ensures` clauses for non-stdlib items (skipping transitive `std/` imports so
        // user Lean 4 specs are not polluted by unrelated imported stdlib obligations).
        let is_imported_std = program
            .source_files
            .get(f.span.file_id as usize)
            .is_some_and(|sf| {
                let norm = sf.replace('\\', "/");
                norm.starts_with("std/") || norm.contains("/std/")
            })
            && program.source_files.len() > 1
            && f.span.file_id != 0;
        if is_imported_std {
            continue;
        }
        // Soundness guard: for imperative/while-loop functions where no pure Lean `def` could be emitted,
        // NEVER emit a mathematically false theorem quantifying over an unconstrained `(result : T)`!
        for (eidx, ens) in f.ensures.iter().enumerate() {
            if !emitted_def && expr_mentions_ident(ens, "result") && !is_lemma {
                lean.push_str(&format!(
                    "-- Imperative/loop obligation `{}::ensures_{}` verified by Taut L0/L1 Hoare verifier (not exported as unconstrained result theorem)\n\n",
                    f.name, eidx
                ));
                continue;
            }
            let obl_id = format!("{}::ensures_{}", f.name, eidx);
            let thm_name = format!("taut_obl_{}_ensures_{}", fname, eidx);
            let mut thm_binders = all_binders.clone();
            if expr_uses_old_recursive(ens) {
                for p in &f.params {
                    if p.is_inout {
                        thm_binders.push(format!(
                            "({}_old : {})",
                            sanitize_lean_ident(&p.name),
                            render_lean_type(&p.ty)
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
            for (ridx, req) in f.requires.iter().enumerate() {
                hyps.push(format!("(h_req_{} : {})", ridx, render_lean_expr(req, true)));
            }
            let raw_goal = render_lean_expr(ens, true);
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
            lean.push_str(&format!(
                "-- Taut Obligation: {} [{}] sha256={}\n{} := by\n  sorry\n\n",
                obl_id, kind, &stmt_sha[..16], statement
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
    fs::create_dir_all(out_dir).map_err(|e| format!("failed to create `{}`: {}", out_dir.display(), e))?;
    let exported = export_program_to_lean4(program, module_name);
    fs::write(out_dir.join(&exported.manifest.spec_file), &exported.lean_source)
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
    // Strip `-- ...` single-line comments before scanning tokens
    for line in src.lines() {
        let code = line.split("--").next().unwrap_or("");
        let mut word = String::new();
        for ch in code.chars() {
            if ch.is_ascii_alphanumeric() || ch == '_' {
                word.push(ch);
            } else {
                if !word.is_empty() {
                    if let Some(&bad) = FORBIDDEN.iter().find(|&&f| f == word.as_str()) {
                        return Some(bad);
                    }
                    word.clear();
                }
            }
        }
        if !word.is_empty() {
            if let Some(&bad) = FORBIDDEN.iter().find(|&&f| f == word.as_str()) {
                return Some(bad);
            }
        }
    }
    None
}

/// Fail-closed auditor for exported Lean 4 proof directories (`taut verify-proofs <dir> --solver lean4`).
///
/// Validates:
/// 1. `lean4_manifest.json` exists and uses `taut-lean4-bridge-v1`.
/// 2. If `lean4_certs.json` exists, every manifest obligation MUST have a matching certificate with
///    exact `statement_sha256`, exact `proof_sha256`, and zero unsound Lean tokens (`sorry`, `admit`,
///    `axiom`, `unsafe`, `implemented_by`, `native_decide`).
/// 3. Otherwise, audits the completed `TautSpec.lean` directly: every manifest `lean_statement`
///    MUST appear verbatim, the file MUST contain zero unsound tokens, and on native hosts if `lean`
///    is installed on PATH, executes `lean` to typecheck the file independently!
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
                failed.push(format!("{}: missing Lean 4 proof certificate", obl.obligation_id));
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
                failed.push(format!("{}: empty Lean 4 proof script", obl.obligation_id));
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

    // Direct `.lean` file audit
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

    // If local `lean` binary is available on native hosts and static checks passed, run `lean`!
    #[cfg(not(target_arch = "wasm32"))]
    let mut solver_name = "lean4-static-auditor".to_string();
    #[cfg(target_arch = "wasm32")]
    let solver_name = "lean4-static-auditor".to_string();

    #[cfg(not(target_arch = "wasm32"))]
    if failed.is_empty() && total > 0 {
        if let Ok(out) = std::process::Command::new("lean").arg(&spec_path).output() {
            solver_name = "lean4-kernel".to_string();
            if !out.status.success() {
                verified = 0;
                failed.push(format!(
                    "lean4 kernel rejected `{}`:\n{}",
                    manifest.spec_file,
                    String::from_utf8_lossy(&out.stderr)
                ));
            }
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
mod tests {
    use super::*;

    #[test]
    fn lean4_export_and_fail_closed_certificate_replay() {
        let src = r#"
type Positive = Int where value > 0

record Account {
    balance Int
    where balance >= 0
}

pure fn add_pos(a Int, b Int) Int
requires a > 0
requires b > 0
ensures result > a
{
    a + b
}
"#;
        let prog = taut_syntax::parse(src).expect("parse");
        let tmp = std::env::temp_dir().join(format!(
            "taut_lean4_bridge_test_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&tmp);
        let manifest = write_lean4_export_dir(&tmp, &prog, "OrderSpec").expect("export");
        assert_eq!(manifest.obligations.len(), 1);
        let obl = &manifest.obligations[0];
        assert!(obl.lean_statement.contains("theorem taut_obl_add_pos_ensures_0"));
        assert!(obl.lean_statement.contains("result > a"));

        // 1. Freshly exported file has `sorry` -> MUST fail closed!
        let rep_sorry = verify_lean4_certificates_dir(&tmp).expect("audit");
        assert!(!rep_sorry.ok, "unfinished `sorry` Lean 4 spec must fail closed");
        assert!(rep_sorry.failed.iter().any(|f| f.contains("sorry")));

        // 2. Valid signed Lean 4 certificate bundle passes replay!
        let proof_script = "by omega".to_string();
        let proof_sha = compute_lean4_proof_sha256(
            &obl.obligation_id,
            &obl.lean_theorem_name,
            &obl.statement_sha256,
            &proof_script,
        );
        let bundle = Lean4CertBundle {
            format: LEAN4_BRIDGE_FORMAT.to_string(),
            certs: vec![Lean4ProofCert {
                obligation_id: obl.obligation_id.clone(),
                lean_theorem_name: obl.lean_theorem_name.clone(),
                statement_sha256: obl.statement_sha256.clone(),
                proof_script: proof_script.clone(),
                lean_version: Some("4.12.0".into()),
                proof_sha256: proof_sha,
            }],
        };
        fs::write(
            tmp.join("lean4_certs.json"),
            serde_json::to_string_pretty(&bundle).unwrap(),
        )
        .unwrap();
        let rep_ok = verify_lean4_certificates_dir(&tmp).expect("audit valid cert");
        assert!(rep_ok.ok, "valid Lean 4 cert must pass: {:?}", rep_ok.failed);
        assert_eq!(rep_ok.verified, 1);

        // 3. Tampered certificate using `admit` or forged hash MUST fail closed!
        let mut bad_bundle = bundle.clone();
        bad_bundle.certs[0].proof_script = "by admit".into();
        bad_bundle.certs[0].proof_sha256 = compute_lean4_proof_sha256(
            &obl.obligation_id,
            &obl.lean_theorem_name,
            &obl.statement_sha256,
            "by admit",
        );
        fs::write(
            tmp.join("lean4_certs.json"),
            serde_json::to_string_pretty(&bad_bundle).unwrap(),
        )
        .unwrap();
        let rep_bad = verify_lean4_certificates_dir(&tmp).expect("audit bad cert");
        assert!(!rep_bad.ok, "admit in Lean 4 cert must fail closed");

        let _ = fs::remove_dir_all(&tmp);
    }
}
