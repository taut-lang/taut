//! Automated zero-`sorry` Lean 4 proof synthesis for decidable pure Taut functions.
//!
//! Covers:
//! - Pattern 1: Bitmask range bounds (`x & (2^k - 1)` -> `0 <= result <= 2^k - 1`).
//! - Pattern 2: 2-field bit-packing `(hi << s) | lo` (`tautPack_hi_lo` & `tautPack_shr_hi_lo`).
//! - Pattern 2b: Universal N-field bit-packing (`pack_bits` / `base | (f1 << s1) | ... | fn`,
//!   including `let` bindings and `if/else` opcode selection) via pure-kernel BitVec algebra
//!   (0 `sorry`, 0 `ofReduceBool`, 0 `native_decide`).
//! - Pattern 3 / 3b / 3c: Linear integer/bool arithmetic, nested `if/else`/`let`, bounded
//!   non-negative products, constant-leaf classifiers, and finite equality-disjunction `requires`.

use super::{RefinedAliasMap, TypeDomainResolver, render_lean_expr, sanitize_lean_ident};
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

pub(super) fn is_pow2_minus_one(n: i64) -> Option<u32> {
    if n <= 0 {
        return None;
    }
    let u = (n as u64).checked_add(1)?;
    if u.is_power_of_two() {
        let k = u.trailing_zeros();
        if (1..=62).contains(&k) {
            return Some(k);
        }
    }
    None
}

fn bits_needed_for_max(max_val: i64) -> Option<u32> {
    if max_val < 0 {
        return None;
    }
    let u = (max_val as u64).checked_add(1)?;
    let k = if u <= 1 {
        1
    } else {
        64 - (u - 1).leading_zeros()
    };
    if (1..=62).contains(&k) {
        Some(k)
    } else {
        None
    }
}

pub(super) fn strip_casts(expr: &Expr) -> &Expr {
    let mut cur = expr;
    loop {
        match &cur.kind {
            ExprKind::Cast { expr: inner, .. }
            | ExprKind::TryCast { expr: inner, .. }
            | ExprKind::GenericInst { expr: inner, .. } => cur = inner,
            ExprKind::Block(b) if b.stmts.is_empty() && b.tail.is_some() => {
                cur = b.tail.as_deref().unwrap();
            }
            _ => return cur,
        }
    }
}

pub(super) fn is_int_or_bool_ty(ty: &TypeExpr, refined_aliases: &RefinedAliasMap) -> bool {
    match ty {
        TypeExpr::Named { name, args, .. } => {
            if args.is_empty()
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
                return true;
            }
            let short = name.rsplit('.').next().unwrap_or(name.as_str());
            if let Some(entry) = refined_aliases.get(name).or_else(|| refined_aliases.get(short)) {
                let base = super::instantiate_refined_alias_base(entry, args);
                return is_int_or_bool_ty(&base, refined_aliases);
            }
            false
        }
        _ => false,
    }
}

pub(super) fn pattern_is_decidable_scalar(pat: &Pattern) -> bool {
    matches!(
        pat,
        Pattern::Wildcard(_)
            | Pattern::Int(_, _)
            | Pattern::Bool(_, _)
            | Pattern::Range { .. }
            | Pattern::ConstRange { .. }
            | Pattern::Variant { binding: None, .. }
            | Pattern::Ident(_, _)
    )
}

pub(super) fn expr_is_pure_decidable_arith(expr: &Expr, allow_nonconst_mul: bool) -> bool {
    match &expr.kind {
        ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Ident(_) => true,
        ExprKind::Unary { op, expr: inner } => {
            matches!(op, UnOp::Neg | UnOp::Not)
                && expr_is_pure_decidable_arith(inner, allow_nonconst_mul)
        }
        ExprKind::Binary { op, left, right } => {
            let op_ok = match op {
                BinOp::Add
                | BinOp::Sub
                | BinOp::Eq
                | BinOp::Ne
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
                | BinOp::And
                | BinOp::Or
                | BinOp::Implies => true,
                BinOp::Mul => {
                    allow_nonconst_mul
                        || matches!(left.kind, ExprKind::Int(_))
                        || matches!(right.kind, ExprKind::Int(_))
                }
                BinOp::Div | BinOp::Mod => matches!(right.kind, ExprKind::Int(d) if d > 0),
                _ => false,
            };
            op_ok
                && expr_is_pure_decidable_arith(left, allow_nonconst_mul)
                && expr_is_pure_decidable_arith(right, allow_nonconst_mul)
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            expr_is_pure_decidable_arith(cond, allow_nonconst_mul)
                && block_is_pure_decidable_arith(then_block, allow_nonconst_mul)
                && else_branch
                    .as_deref()
                    .is_some_and(|e| expr_is_pure_decidable_arith(e, allow_nonconst_mul))
        }
        ExprKind::Block(b) | ExprKind::Comptime(b) => {
            block_is_pure_decidable_arith(b, allow_nonconst_mul)
        }
        ExprKind::MatchPred {
            scrutinee,
            patterns,
        } => {
            !patterns.is_empty()
                && expr_is_pure_decidable_arith(scrutinee, allow_nonconst_mul)
                && patterns.iter().all(pattern_is_decidable_scalar)
        }
        ExprKind::Match { scrutinee, arms } => {
            !arms.is_empty()
                && expr_is_pure_decidable_arith(scrutinee, allow_nonconst_mul)
                && arms.iter().all(|a| {
                    !a.patterns.is_empty()
                        && a.patterns.iter().all(pattern_is_decidable_scalar)
                        && a.guard
                            .as_ref()
                            .is_none_or(|g| expr_is_pure_decidable_arith(g, allow_nonconst_mul))
                        && expr_is_pure_decidable_arith(&a.body, allow_nonconst_mul)
                })
        }
        ExprKind::Cast { expr: inner, .. } | ExprKind::TryCast { expr: inner, .. } => {
            expr_is_pure_decidable_arith(inner, allow_nonconst_mul)
        }
        ExprKind::Field { target, field }
            if (field == "len" && matches!(target.kind, ExprKind::ByteStr(_)))
                || (matches!(
                    field.as_str(),
                    "size" | "size_bytes" | "align" | "align_bytes"
                ) && matches!(&target.kind, ExprKind::Field { field: tf, .. } if tf == "type")) =>
        {
            true
        }
        ExprKind::Call { callee, args } => {
            if let ExprKind::Field { target, field } = &callee.kind {
                if field == "offset_of"
                    && args.len() == 1
                    && matches!(&target.kind, ExprKind::Field { field: tf, .. } if tf == "type")
                {
                    return true;
                }
                if field == "raw" && args.is_empty() {
                    return expr_is_pure_decidable_arith(target, allow_nonconst_mul);
                }
                if (field == "from" || field == "new") && args.len() == 1 {
                    return expr_is_pure_decidable_arith(&args[0].value, allow_nonconst_mul);
                }
            }
            if let ExprKind::GenericInst { expr: inner, .. } = &callee.kind
                && let ExprKind::Ident(name) = &inner.kind
                && matches!(name.as_str(), "size_of" | "align_of" | "offset_of")
            {
                return true;
            }
            false
        }
        _ => false,
    }
}

fn block_is_pure_decidable_arith(b: &Block, allow_nonconst_mul: bool) -> bool {
    b.stmts.iter().all(|st| match st {
        Stmt::Let {
            is_mut: false,
            value,
            ..
        } => expr_is_pure_decidable_arith(value, allow_nonconst_mul),
        _ => false,
    }) && b
        .tail
        .as_deref()
        .is_some_and(|t| expr_is_pure_decidable_arith(t, allow_nonconst_mul))
}

fn collect_nonconst_muls_block(b: &Block, out: &mut Vec<(String, String)>) {
    struct NonConstMulCollector<'a>(&'a mut Vec<(String, String)>);
    impl<'ast> AstVisitor<'ast> for NonConstMulCollector<'_> {
        fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
        fn visit_pattern(&mut self, _: &'ast Pattern) {}
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if let ExprKind::Binary {
                op: BinOp::Mul,
                left,
                right,
            } = &expr.kind
                && !matches!(left.kind, ExprKind::Int(_))
                && !matches!(right.kind, ExprKind::Int(_))
            {
                self.0
                    .push((render_lean_expr(left, false), render_lean_expr(right, false)));
            }
            walk_expr(self, expr);
        }
    }
    NonConstMulCollector(out).visit_block(b);
}

fn expr_all_leaves_bitand_mask(expr: &Expr, mask_val: i64) -> bool {
    match &strip_casts(expr).kind {
        ExprKind::Binary {
            op: BinOp::BitAnd,
            right,
            ..
        } => matches!(strip_casts(right).kind, ExprKind::Int(mv) if mv == mask_val),
        ExprKind::If {
            then_block,
            else_branch,
            ..
        } => {
            block_all_leaves_bitand_mask(then_block, mask_val)
                && else_branch
                    .as_deref()
                    .is_some_and(|e| expr_all_leaves_bitand_mask(e, mask_val))
        }
        ExprKind::Block(b) => block_all_leaves_bitand_mask(b, mask_val),
        _ => false,
    }
}

fn block_all_leaves_bitand_mask(blk: &Block, mask_val: i64) -> bool {
    blk.tail
        .as_deref()
        .is_some_and(|t| expr_all_leaves_bitand_mask(t, mask_val))
}

fn expr_all_leaves_int_lit(expr: &Expr) -> bool {
    match &strip_casts(expr).kind {
        ExprKind::Int(_) => true,
        ExprKind::If {
            then_block,
            else_branch,
            ..
        } => {
            block_all_leaves_int_lit(then_block)
                && else_branch
                    .as_deref()
                    .is_some_and(expr_all_leaves_int_lit)
        }
        ExprKind::Block(b) => block_all_leaves_int_lit(b),
        _ => false,
    }
}

fn block_all_leaves_int_lit(blk: &Block) -> bool {
    blk.tail.as_deref().is_some_and(expr_all_leaves_int_lit)
}

fn finite_eq_disjunction_pattern(expr: &Expr) -> Option<(String, String)> {
    match &expr.kind {
        ExprKind::Binary {
            op: BinOp::Eq,
            left,
            right,
        } => {
            if let ExprKind::Ident(v) = &left.kind
                && matches!(right.kind, ExprKind::Int(_))
            {
                return Some((v.clone(), "_heq".to_string()));
            }
            None
        }
        ExprKind::Binary {
            op: BinOp::Or,
            left,
            right,
        } => {
            let (v1, p1) = finite_eq_disjunction_pattern(left)?;
            let (v2, p2) = finite_eq_disjunction_pattern(right)?;
            if v1 == v2 {
                Some((v1, format!("({} | {})", p1, p2)))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Extracts non-negative inclusive upper bounds `(min_val, max_val)` for each variable from
/// refined parameter types and `requires` clauses.
fn extract_var_bounds_from_pred(
    expr: &Expr,
    self_var: Option<&str>,
    lo: &mut BTreeMap<String, i64>,
    hi: &mut BTreeMap<String, i64>,
) {
    let resolve_var = |e: &Expr| -> Option<String> {
        match &strip_casts(e).kind {
            ExprKind::Ident(s) => {
                if let Some(sv) = self_var
                    && (s == "self" || s == "value")
                {
                    return Some(sv.to_string());
                }
                Some(s.clone())
            }
            _ => None,
        }
    };
    let resolve_int = |e: &Expr| -> Option<i64> {
        match &strip_casts(e).kind {
            ExprKind::Int(n) => Some(*n),
            ExprKind::Unary { op: UnOp::Neg, expr: inner } => {
                if let ExprKind::Int(n) = strip_casts(inner).kind {
                    n.checked_neg()
                } else {
                    None
                }
            }
            _ => None,
        }
    };
    match &expr.kind {
        ExprKind::Binary { op: BinOp::And, left, right } => {
            extract_var_bounds_from_pred(left, self_var, lo, hi);
            extract_var_bounds_from_pred(right, self_var, lo, hi);
        }
        ExprKind::Binary { op: BinOp::Le, left, right } => {
            if let (Some(c), Some(v)) = (resolve_int(left), resolve_var(right)) {
                lo.entry(v).and_modify(|x| *x = (*x).max(c)).or_insert(c);
            } else if let (Some(v), Some(c)) = (resolve_var(left), resolve_int(right)) {
                hi.entry(v).and_modify(|x| *x = (*x).min(c)).or_insert(c);
            }
        }
        ExprKind::Binary { op: BinOp::Lt, left, right } => {
            if let (Some(c), Some(v)) = (resolve_int(left), resolve_var(right))
                && let Some(c1) = c.checked_add(1)
            {
                lo.entry(v).and_modify(|x| *x = (*x).max(c1)).or_insert(c1);
            } else if let (Some(v), Some(c)) = (resolve_var(left), resolve_int(right))
                && let Some(c1) = c.checked_sub(1)
            {
                hi.entry(v).and_modify(|x| *x = (*x).min(c1)).or_insert(c1);
            }
        }
        ExprKind::Binary { op: BinOp::Ge, left, right } => {
            if let (Some(v), Some(c)) = (resolve_var(left), resolve_int(right)) {
                lo.entry(v).and_modify(|x| *x = (*x).max(c)).or_insert(c);
            } else if let (Some(c), Some(v)) = (resolve_int(left), resolve_var(right)) {
                hi.entry(v).and_modify(|x| *x = (*x).min(c)).or_insert(c);
            }
        }
        ExprKind::Binary { op: BinOp::Gt, left, right } => {
            if let (Some(v), Some(c)) = (resolve_var(left), resolve_int(right))
                && let Some(c1) = c.checked_add(1)
            {
                lo.entry(v).and_modify(|x| *x = (*x).max(c1)).or_insert(c1);
            } else if let (Some(c), Some(v)) = (resolve_int(left), resolve_var(right))
                && let Some(c1) = c.checked_sub(1)
            {
                hi.entry(v).and_modify(|x| *x = (*x).min(c1)).or_insert(c1);
            }
        }
        _ => {}
    }
}

fn collect_param_bounds(
    f: &FnDecl,
    domain_resolver: &TypeDomainResolver,
) -> (BTreeMap<String, i64>, BTreeMap<String, i64>) {
    let mut lo = BTreeMap::new();
    let mut hi = BTreeMap::new();
    for p in &f.params {
        let dom = domain_resolver.resolve(&p.ty);
        // Keep synthesized bitpack/bound assumptions strictly synchronized with `export.rs`:
        // `taut_obl_*` only emits `lean_machine_bounds` into `h_alias_*` / `h_ref_*` when the
        // parameter has alias `where` refinements or an inline parameter predicate.
        if (!dom.refinements.is_empty() || p.predicate.is_some())
            && !dom.is_repr_unit_enum
            && let Some(ir) = dom.underlying_int
            && ir.is_narrow_or_unsigned()
        {
            if let Ok(min64) = i64::try_from(ir.min) {
                lo.entry(p.name.clone())
                    .and_modify(|e: &mut i64| *e = (*e).max(min64))
                    .or_insert(min64);
            }
            if let Ok(max64) = i64::try_from(ir.max) {
                hi.entry(p.name.clone())
                    .and_modify(|e: &mut i64| *e = (*e).min(max64))
                    .or_insert(max64);
            }
        }
        for pr in &dom.refinements {
            extract_var_bounds_from_pred(pr, Some(&p.name), &mut lo, &mut hi);
        }
        if let Some(pred) = &p.predicate {
            extract_var_bounds_from_pred(pred, Some(&p.name), &mut lo, &mut hi);
        }
    }
    for req in &f.requires {
        extract_var_bounds_from_pred(req, None, &mut lo, &mut hi);
    }
    (lo, hi)
}

fn collect_param_bit_widths(
    f: &FnDecl,
    domain_resolver: &TypeDomainResolver,
) -> BTreeMap<String, u32> {
    let (lo, hi) = collect_param_bounds(f, domain_resolver);
    let mut widths = BTreeMap::new();
    for (v, &l) in &lo {
        if l >= 0
            && let Some(&h) = hi.get(v)
            && h >= l
            && let Some(k) = bits_needed_for_max(h)
        {
            widths.insert(v.clone(), k);
        }
    }
    widths
}

pub(super) fn eval_const_i64(expr: &Expr, consts: &BTreeMap<String, i64>) -> Option<i64> {
    match &strip_casts(expr).kind {
        ExprKind::Int(n) => Some(*n),
        ExprKind::Ident(s) => consts.get(s).copied(),
        ExprKind::Unary { op: UnOp::Neg, expr: inner } => eval_const_i64(inner, consts)?.checked_neg(),
        ExprKind::Binary { op, left, right } => {
            let l = eval_const_i64(left, consts)?;
            let r = eval_const_i64(right, consts)?;
            match op {
                BinOp::BitAnd => Some(((l as u64) & (r as u64)) as i64),
                BinOp::BitOr => Some(((l as u64) | (r as u64)) as i64),
                BinOp::BitXor => Some(((l as u64) ^ (r as u64)) as i64),
                BinOp::Shl if (0..64).contains(&r) => Some(((l as u64) << (r as u32)) as i64),
                BinOp::Shr if (0..64).contains(&r) => Some(((l as u64) >> (r as u32)) as i64),
                BinOp::Add => l.checked_add(r),
                BinOp::Sub => l.checked_sub(r),
                _ => None,
            }
        }
        _ => None,
    }
}

#[derive(Debug, Clone)]
enum BitTerm {
    Const {
        val: i64,
        /// Exact Lean BitVec 64 expression produced after `simp only [taut_bv_ofInt_*]`
        /// and rewriting `Int.toNat` shifts to `Nat`.
        lean_bv: String,
        const_shifts: Vec<u32>,
    },
    ShiftedVar {
        var: String,
        lean_var: String,
        shift: u32,
        width: u32,
        masked: bool,
    },
    /// Arbitrary expression masked to `k` bits `(expr & (2^k - 1)) << shift` (e.g. `inv = cond ^ 1`,
    /// `sbit = if scaled { 1 } else { 0 }`, `immhi = (imm >> 2) & 524287`). Always disjoint from any
    /// non-overlapping bit window!
    ShiftedMaskedAny {
        shift: u32,
        width: u32,
    },
}

fn render_const_bv64(expr: &Expr, shifts_out: &mut Vec<u32>) -> Option<String> {
    match &strip_casts(expr).kind {
        ExprKind::Int(n) => {
            let ns = if *n < 0 { format!("({})", n) } else { n.to_string() };
            Some(format!("BitVec.ofInt 64 {}", ns))
        }
        ExprKind::Ident(s) => Some(format!("BitVec.ofInt 64 {}", sanitize_lean_ident(s))),
        ExprKind::Binary { op, left, right } => {
            let lb = render_const_bv64(left, shifts_out)?;
            match op {
                BinOp::BitAnd => {
                    let rb = render_const_bv64(right, shifts_out)?;
                    if lb.ends_with(&format!(" &&& {})", rb)) {
                        Some(lb)
                    } else {
                        Some(format!("({} &&& {})", lb, rb))
                    }
                }
                BinOp::BitOr => Some(format!(
                    "({} ||| {})",
                    lb,
                    render_const_bv64(right, shifts_out)?
                )),
                BinOp::BitXor => Some(format!(
                    "({} ^^^ {})",
                    lb,
                    render_const_bv64(right, shifts_out)?
                )),
                BinOp::Shl => {
                    let sh = eval_const_i64(right, &BTreeMap::new())?;
                    if !(0..64).contains(&sh) {
                        return None;
                    }
                    shifts_out.push(sh as u32);
                    Some(format!("({} <<< {})", lb, sh))
                }
                BinOp::Shr => {
                    let sh = eval_const_i64(right, &BTreeMap::new())?;
                    if !(0..64).contains(&sh) {
                        return None;
                    }
                    shifts_out.push(sh as u32);
                    Some(format!("(({}).sshiftRight {})", lb, sh))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn flatten_bit_or_terms(
    expr: &Expr,
    var_widths: &BTreeMap<String, u32>,
    consts: &BTreeMap<String, i64>,
    let_env: &BTreeMap<String, Expr>,
    out: &mut Vec<BitTerm>,
) -> bool {
    let cur = strip_casts(expr);
    if let ExprKind::Ident(name) = &cur.kind
        && let Some(bound) = let_env.get(name)
    {
        return flatten_bit_or_terms(bound, var_widths, consts, let_env, out);
    }
    if let ExprKind::Binary {
        op: BinOp::BitOr,
        left,
        right,
    } = &cur.kind
    {
        return flatten_bit_or_terms(left, var_widths, consts, let_env, out)
            && flatten_bit_or_terms(right, var_widths, consts, let_env, out);
    }
    if let Some(cval) = eval_const_i64(cur, consts) {
        let mut const_shifts = Vec::new();
        let Some(lean_bv) = render_const_bv64(cur, &mut const_shifts) else {
            return false;
        };
        out.push(BitTerm::Const {
            val: cval,
            lean_bv,
            const_shifts,
        });
        return true;
    }
    // Check `(inner << shift)` or unshifted `inner`
    let (inner, shift) = if let ExprKind::Binary {
        op: BinOp::Shl,
        left,
        right,
    } = &cur.kind
        && let Some(sv) = eval_const_i64(right, consts)
        && (0..=62).contains(&sv)
    {
        (strip_casts(left), sv as u32)
    } else {
        (cur, 0u32)
    };
    let inner = if let ExprKind::Ident(name) = &inner.kind
        && let Some(bound) = let_env.get(name)
    {
        strip_casts(bound)
    } else {
        inner
    };
    // Case A: `(inner_masked & (2^k - 1))` (including redundant double masks `((x & M) & M)` from `pack_bits`)
    if let ExprKind::Binary {
        op: BinOp::BitAnd,
        left,
        right,
    } = &inner.kind
        && let Some(mval) = eval_const_i64(right, consts)
        && let Some(k) = is_pow2_minus_one(mval)
    {
        let mut base_e = strip_casts(left);
        while let ExprKind::Binary {
            op: BinOp::BitAnd,
            left: l2,
            right: r2,
        } = &base_e.kind
            && eval_const_i64(r2, consts) == Some(mval)
        {
            base_e = strip_casts(l2);
        }
        if let ExprKind::Ident(vname) = &base_e.kind
            && !let_env.contains_key(vname)
        {
            out.push(BitTerm::ShiftedVar {
                var: vname.clone(),
                lean_var: sanitize_lean_ident(vname),
                shift,
                width: k,
                masked: true,
            });
            return true;
        }
        out.push(BitTerm::ShiftedMaskedAny { shift, width: k });
        return true;
    }
    // Case B: bounded `var` (only actual function params, not `let`-bound locals)
    if let ExprKind::Ident(vname) = &inner.kind
        && !let_env.contains_key(vname)
        && let Some(&k) = var_widths.get(vname)
    {
        out.push(BitTerm::ShiftedVar {
            var: vname.clone(),
            lean_var: sanitize_lean_ident(vname),
            shift,
            width: k,
            masked: false,
        });
        return true;
    }
    false
}

#[derive(Debug, Clone)]
enum BitExtractRhs {
    Var(String),
    MaskedVar(String),
    Const(i64),
}

struct BitExtractGoal {
    shift: u32,
    width: u32,
    mask_val: i64,
    rhs: BitExtractRhs,
}

fn parse_bit_extract_goal(
    ens: &Expr,
    consts: &BTreeMap<String, i64>,
) -> Option<BitExtractGoal> {
    let ExprKind::Binary {
        op: BinOp::Eq,
        left,
        right,
    } = &ens.kind
    else {
        return None;
    };
    let lhs = strip_casts(left);
    let ExprKind::Binary {
        op: BinOp::BitAnd,
        left: shifted,
        right: mask_e,
    } = &lhs.kind
    else {
        return None;
    };
    let mask_val = eval_const_i64(mask_e, consts)?;
    let width = is_pow2_minus_one(mask_val)?;
    let shifted = strip_casts(shifted);
    let shift = if matches!(&shifted.kind, ExprKind::Ident(nm) if nm == "result") {
        0u32
    } else if let ExprKind::Binary {
        op: BinOp::Shr,
        left: res_id,
        right: sh_e,
    } = &shifted.kind
        && matches!(&strip_casts(res_id).kind, ExprKind::Ident(nm) if nm == "result")
        && let Some(sv) = eval_const_i64(sh_e, consts)
        && (0..=62).contains(&sv)
    {
        sv as u32
    } else {
        return None;
    };
    if shift + width > 63 {
        return None;
    }
    let rhs_expr = strip_casts(right);
    let rhs = if let Some(cval) = eval_const_i64(rhs_expr, consts) {
        if cval < 0 || (cval as u64) > (mask_val as u64) {
            return None;
        }
        BitExtractRhs::Const(cval)
    } else if let ExprKind::Ident(vn) = &rhs_expr.kind {
        BitExtractRhs::Var(vn.clone())
    } else if let ExprKind::Binary {
        op: BinOp::BitAnd,
        left: v_e,
        right: m_e,
    } = &rhs_expr.kind
        && let ExprKind::Ident(vn) = &strip_casts(v_e).kind
        && eval_const_i64(m_e, consts) == Some(mask_val)
    {
        BitExtractRhs::MaskedVar(vn.clone())
    } else {
        return None;
    };
    Some(BitExtractGoal {
        shift,
        width,
        mask_val,
        rhs,
    })
}

fn build_bitpack_branch_tactic(
    terms: &[BitTerm],
    goal: &BitExtractGoal,
    var_widths: &BTreeMap<String, u32>,
) -> Option<String> {
    let s = goal.shift;
    let w = goal.width;
    let mask_val = goal.mask_val;

    let mut shifts_to_nat: BTreeSet<u32> = BTreeSet::new();
    let mut masks_to_pow: BTreeSet<(i64, u32)> = BTreeSet::new();
    if s > 0 {
        shifts_to_nat.insert(s);
    }
    masks_to_pow.insert((mask_val, w));

    let mut const_rws: Vec<String> = Vec::new();
    let mut rw_steps: Vec<String> = Vec::new();
    let mut target_hits = 0usize;
    let mut const_target_val: Option<i64> = None;

    for term in terms {
        match term {
            BitTerm::Const {
                val,
                lean_bv,
                const_shifts,
            } => {
                for &csh in const_shifts {
                    shifts_to_nat.insert(csh);
                }
                let extracted = (((*val as u64) >> s) & (mask_val as u64)) as i64;
                // Constant rewrites run BEFORE `masks_to_pow`, so all literals are raw `Int`
                // and cannot collide with `show (127 : Int) = ((2^7 - 1 : Nat) : Int)`!
                // Also account for `taut_bv_and_idem` collapsing `(a &&& M) &&& M -> a &&& M` at `s == 0`.
                let lhs_term = if s > 0 {
                    format!("(({}).sshiftRight {}) &&& BitVec.ofInt 64 {}", lean_bv, s, mask_val)
                } else if lean_bv.ends_with(&format!(" &&& BitVec.ofInt 64 {})", mask_val)) {
                    lean_bv.clone()
                } else {
                    format!("{} &&& BitVec.ofInt 64 {}", lean_bv, mask_val)
                };
                if extracted == 0 {
                    const_rws.push(format!("show {} = 0#64 from rfl", lhs_term));
                } else if let BitExtractRhs::Const(expected) = goal.rhs
                    && extracted == expected
                    && const_target_val.is_none()
                {
                    const_target_val = Some(expected);
                    target_hits += 1;
                    const_rws.push(format!(
                        "show {} = BitVec.ofInt 64 {} from rfl",
                        lhs_term, expected
                    ));
                } else {
                    return None;
                }
            }
            BitTerm::ShiftedMaskedAny { shift: s2, width: k } => {
                let s2 = *s2;
                let k = *k;
                if s2 > 0 {
                    shifts_to_nat.insert(s2);
                }
                let km = (1i64 << k) - 1;
                masks_to_pow.insert((km, k));
                if s + w <= s2 {
                    if s > 0 {
                        rw_steps.push(format!(
                            "taut_bv_disjoint_hi _ {} {} {} (by omega) (by omega)",
                            s2, s, w
                        ));
                    } else {
                        rw_steps.push(format!(
                            "taut_bv_disjoint_hi0 _ {} {} (by omega) (by omega)",
                            s2, w
                        ));
                    }
                    continue;
                }
                if s2 + k <= s {
                    if s2 > 0 {
                        rw_steps.push(format!(
                            "taut_bv_disjoint_lo_masked _ {} {} {} {} (by omega) (by omega) (by omega)",
                            k, s2, s, w
                        ));
                    } else {
                        rw_steps.push(format!(
                            "taut_bv_disjoint_lo_masked0 _ {} {} {} (by omega) (by omega) (by omega)",
                            k, s, w
                        ));
                    }
                    continue;
                }
                return None;
            }
            BitTerm::ShiftedVar {
                var,
                lean_var,
                shift: s2,
                width: k,
                masked,
            } => {
                let s2 = *s2;
                let k = *k;
                if s2 > 0 {
                    shifts_to_nat.insert(s2);
                }
                if *masked {
                    let km = (1i64 << k) - 1;
                    masks_to_pow.insert((km, k));
                }
                // Check if this term is strictly disjoint (higher or lower)
                if s + w <= s2 {
                    if s > 0 {
                        rw_steps.push(format!(
                            "taut_bv_disjoint_hi _ {} {} {} (by omega) (by omega)",
                            s2, s, w
                        ));
                    } else {
                        rw_steps.push(format!(
                            "taut_bv_disjoint_hi0 _ {} {} (by omega) (by omega)",
                            s2, w
                        ));
                    }
                    continue;
                }
                if s2 + k <= s {
                    if *masked {
                        if s2 > 0 {
                            rw_steps.push(format!(
                                "taut_bv_disjoint_lo_masked _ {} {} {} {} (by omega) (by omega) (by omega)",
                                k, s2, s, w
                            ));
                        } else {
                            rw_steps.push(format!(
                                "taut_bv_disjoint_lo_masked0 _ {} {} {} (by omega) (by omega) (by omega)",
                                k, s, w
                            ));
                        }
                    } else if s2 > 0 {
                        rw_steps.push(format!(
                            "taut_bv_disjoint_lo {} {} {} {} {} (by omega) (by omega) (by omega) (by omega)",
                            lean_var, k, s2, s, w
                        ));
                    } else {
                        rw_steps.push(format!(
                            "taut_bv_disjoint_lo0 {} {} {} {} (by omega) (by omega) (by omega) (by omega)",
                            lean_var, k, s, w
                        ));
                    }
                    continue;
                }
                // Otherwise, this MUST be the target field!
                if s2 != s || k != w {
                    return None;
                }
                match &goal.rhs {
                    BitExtractRhs::Var(tvar) if tvar == var => {
                        // Need `0 <= var < 2^w`
                        let &vw = var_widths.get(var)?;
                        if vw > w {
                            return None;
                        }
                        target_hits += 1;
                        if s == 0 {
                            // `taut_bv_and_idem` has already collapsed `(x &&& M) &&& M` -> `x &&& M`.
                            rw_steps.push(format!(
                                "taut_bv_extract_self0 {} {} (by omega) (by omega)",
                                lean_var, w
                            ));
                        } else if *masked {
                            rw_steps.push(format!(
                                "taut_bv_extract_masked_self {} {} {} (by omega) (by omega)",
                                lean_var, s, w
                            ));
                        } else {
                            rw_steps.push(format!(
                                "taut_bv_extract_self {} {} {} (by omega) (by omega)",
                                lean_var, s, w
                            ));
                        }
                    }
                    BitExtractRhs::MaskedVar(tvar) if tvar == var && *masked => {
                        target_hits += 1;
                        if s > 0 {
                            rw_steps.push(format!(
                                "taut_bv_extract_masked _ {} {} (by omega)",
                                s, w
                            ));
                        }
                        // When `s == 0`, `taut_bv_and_idem` already simplified the term to `x &&& M`.
                    }
                    _ => return None,
                }
            }
        }
    }

    // Constant zero goal (`(result & 15) == 0`) succeeds with 0 target_hits (all terms disjoint -> 0#64)!
    let is_zero_const = matches!(goal.rhs, BitExtractRhs::Const(0));
    if is_zero_const {
        if target_hits != 0 {
            return None;
        }
    } else if target_hits != 1 {
        return None;
    }

    let apply_line = match &goal.rhs {
        BitExtractRhs::Var(_) | BitExtractRhs::Const(_) => {
            "apply taut_bv_band_eq_int _ _ _ (by omega)"
        }
        BitExtractRhs::MaskedVar(_) => "apply taut_bv_band_eq_band",
    };
    let distrib_lemma = if s > 0 {
        "taut_bv_extract_or"
    } else {
        "taut_bv_and_or"
    };

    let mut all_rws: Vec<String> = Vec::new();
    for sh in shifts_to_nat {
        all_rws.push(format!("show (({} : Int)).toNat = {} from rfl", sh, sh));
    }
    all_rws.extend(const_rws);
    if !rw_steps.is_empty() {
        for (mv, kw) in masks_to_pow {
            all_rws.push(format!(
                "show ({} : Int) = ((2^{} - 1 : Nat) : Int) from rfl",
                mv, kw
            ));
        }
        all_rws.extend(rw_steps);
    }

    let finish = if is_zero_const {
        "simp only [BitVec.zero_or, BitVec.or_zero]; rfl"
    } else {
        "simp only [BitVec.zero_or, BitVec.or_zero]"
    };

    let rw_line = if all_rws.is_empty() {
        String::new()
    } else {
        format!("\n  rw [{}]", all_rws.join(", "))
    };
    Some(format!(
        "  {}\n  simp only [taut_bv_ofInt_band, taut_bv_ofInt_shr, taut_bv_ofInt_ushr, taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_and_idem, {}]{}\n  {}",
        apply_line,
        distrib_lemma,
        rw_line,
        finish
    ))
}

fn expand_bitor_if_branches(expr: &Expr) -> Option<(Expr, Expr)> {
    match &expr.kind {
        ExprKind::Cast {
            expr: inner,
            ty,
            mode,
        } => {
            let (e1, e2) = expand_bitor_if_branches(inner)?;
            Some((
                Expr {
                    kind: ExprKind::Cast {
                        expr: Box::new(e1),
                        ty: ty.clone(),
                        mode: *mode,
                    },
                    span: expr.span,
                    id: expr.id,
                },
                Expr {
                    kind: ExprKind::Cast {
                        expr: Box::new(e2),
                        ty: ty.clone(),
                        mode: *mode,
                    },
                    span: expr.span,
                    id: expr.id,
                },
            ))
        }
        ExprKind::If {
            then_block,
            else_branch: Some(eb),
            ..
        } if then_block.stmts.is_empty() && then_block.tail.is_some() => Some((
            (**then_block.tail.as_ref().unwrap()).clone(),
            (**eb).clone(),
        )),
        ExprKind::Binary {
            op: BinOp::BitOr,
            left,
            right,
        } => {
            if let Some((l1, l2)) = expand_bitor_if_branches(left) {
                return Some((
                    Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::BitOr,
                            left: Box::new(l1),
                            right: right.clone(),
                        },
                        span: expr.span,
                        id: expr.id,
                    },
                    Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::BitOr,
                            left: Box::new(l2),
                            right: right.clone(),
                        },
                        span: expr.span,
                        id: expr.id,
                    },
                ));
            }
            if let Some((r1, r2)) = expand_bitor_if_branches(right) {
                return Some((
                    Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::BitOr,
                            left: left.clone(),
                            right: Box::new(r1),
                        },
                        span: expr.span,
                        id: expr.id,
                    },
                    Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::BitOr,
                            left: left.clone(),
                            right: Box::new(r2),
                        },
                        span: expr.span,
                        id: expr.id,
                    },
                ));
            }
            None
        }
        _ => None,
    }
}

fn expand_single_if_branches(
    expr: &Expr,
    let_env: &BTreeMap<String, Expr>,
) -> Option<Vec<(BTreeMap<String, Expr>, Expr)>> {
    // Handle `let base = if cond { c1 } else { c2 }; body` OR direct `if cond { b1 } else { b2 }`
    for (k, v) in let_env {
        if let ExprKind::If {
            then_block,
            else_branch: Some(eb),
            ..
        } = &strip_casts(v).kind
            && then_block.stmts.is_empty()
            && let Some(t_tail) = &then_block.tail
        {
            let mut e1 = let_env.clone();
            e1.insert(k.clone(), (**t_tail).clone());
            let mut e2 = let_env.clone();
            e2.insert(k.clone(), (**eb).clone());
            return Some(vec![(e1, expr.clone()), (e2, expr.clone())]);
        }
    }
    if let Some((b1, b2)) = expand_bitor_if_branches(expr) {
        return Some(vec![(let_env.clone(), b1), (let_env.clone(), b2)]);
    }
    if let ExprKind::Match { arms, .. } = &strip_casts(expr).kind
        && arms.len() >= 2
        && arms.len() <= 16
        && arms.iter().all(|a| a.patterns.len() == 1)
    {
        return Some(
            arms.iter()
                .map(|a| (let_env.clone(), a.body.clone()))
                .collect(),
        );
    }
    None
}

/// Structural unfold plan (`DEF-205`): makes it a Rust compile error for any proof
/// synthesis pattern inside `synthesize_lean4_proof_core` to accidentally emit a bare
/// `dsimp only [fname]` while silently dropping transitive `extra_callees`.
///
/// Every pattern must explicitly choose either:
/// - `unfold.combined()` (eagerly unfolds caller + all transitive pure callees), or
/// - `unfold.phased()` (explicitly destructures `(caller, extra_callees)` for phased
///   `split`-then-unfold tactics that unfold `extra_callees` in a later phase).
struct UnfoldPlan<'a> {
    caller: &'a str,
    extra_callees: &'a [String],
    combined: String,
}

impl<'a> UnfoldPlan<'a> {
    fn new(caller: &'a str, extra_callees: &'a [String]) -> Self {
        let combined = if extra_callees.is_empty() {
            caller.to_string()
        } else {
            let mut all = Vec::with_capacity(1 + extra_callees.len());
            all.push(caller.to_string());
            all.extend(extra_callees.iter().cloned());
            all.join(", ")
        };
        Self {
            caller,
            extra_callees,
            combined,
        }
    }

    fn combined(&self) -> &str {
        &self.combined
    }

    fn phased(&self) -> (&'a str, &'a [String]) {
        (self.caller, self.extra_callees)
    }
}

fn synthesize_bitpack_proof(
    f: &FnDecl,
    ens: &Expr,
    unfold: &UnfoldPlan<'_>,
    domain_resolver: &TypeDomainResolver,
    consts: &BTreeMap<String, i64>,
) -> Option<String> {
    let goal = parse_bit_extract_goal(ens, consts)?;
    let var_widths = collect_param_bit_widths(f, domain_resolver);

    // Collect pure `let` bindings from function body
    let mut let_env = BTreeMap::new();
    for st in &f.body.stmts {
        match st {
            Stmt::Let {
                is_mut: false,
                name,
                value,
                ..
            } => {
                let_env.insert(name.clone(), value.clone());
            }
            Stmt::Ghost { .. } | Stmt::Assert { .. } => {}
            _ => return None,
        }
    }
    let tail = f.body.tail.as_deref()?;

    // Case 1: Straight-line multi-field BitOr
    let mut terms = Vec::new();
    if flatten_bit_or_terms(tail, &var_widths, consts, &let_env, &mut terms) && !terms.is_empty() {
        let tactic = build_bitpack_branch_tactic(&terms, &goal, &var_widths)?;
        return Some(format!("by\n  dsimp only [{}]\n{}", unfold.combined(), tactic));
    }

    // Case 2: Single `if/else` or `match` opcode selection
    if let Some(branches) = expand_single_if_branches(tail, &let_env) {
        let mut branch_tactics = Vec::new();
        for (b_env, b_expr) in branches {
            let mut b_terms = Vec::new();
            if !flatten_bit_or_terms(&b_expr, &var_widths, consts, &b_env, &mut b_terms)
                || b_terms.is_empty()
            {
                return None;
            }
            branch_tactics.push(build_bitpack_branch_tactic(&b_terms, &goal, &var_widths)?);
        }
        if !branch_tactics.is_empty() {
            let mut out = format!("by\n  dsimp only [{}]\n  split", unfold.combined());
            for bt in branch_tactics {
                out.push_str("\n  ·\n");
                for l in bt.lines() {
                    out.push_str("  ");
                    out.push_str(l);
                    out.push('\n');
                }
                if out.ends_with('\n') {
                    out.pop();
                }
            }
            return Some(out);
        }
    }

    None
}

/// Metadata about an already-emitted non-recursive pure helper function available for
/// transitive unfolding (`dsimp only [caller, callee]`) or verified `ensures` lemma reuse (`DEF-89`).
pub(super) struct PureCalleeInfo<'a> {
    pub(super) fn_decl: &'a FnDecl,
    pub(super) lean_name: String,
    /// Zero-`sorry` verified `(lean_theorem_name, ensures_expr)` pairs emitted earlier in topo order.
    pub(super) verified_ensures: Vec<(String, &'a Expr)>,
}

/// Synthesizes a complete, zero-`sorry` Lean 4 proof script for decidable pure functions,
/// including `DEF-89` transitive pure-callee unfolding (`dsimp only [caller, callee]`) and
/// verified `taut_obl_<callee>_ensures_k` lemma reuse.
#[allow(clippy::too_many_arguments)]
pub(super) fn synthesize_lean4_proof(
    f: &FnDecl,
    ens: &Expr,
    fname: &str,
    emitted_def: bool,
    is_self_rec: bool,
    refined_aliases: &RefinedAliasMap,
    domain_resolver: &TypeDomainResolver,
    consts: &BTreeMap<String, i64>,
    const_deps: &BTreeMap<String, BTreeSet<String>>,
    repr_tag_fns: &BTreeMap<String, String>,
    pure_callees: &BTreeMap<String, PureCalleeInfo<'_>>,
    render_ctx: &super::LeanRenderCtx<'_>,
) -> Option<String> {
    if let Some(pf) = super::try_synth_d80_proof(
        f,
        ens,
        fname,
        emitted_def,
        render_ctx,
        domain_resolver,
    ) {
        return Some(pf);
    }
    if !emitted_def || is_self_rec || !f.type_params.is_empty() {
        return None;
    }

    // Fast path: direct synthesis on `f` without unfolding callees.
    let direct_unfold = UnfoldPlan::new(fname, &[]);
    if let Some(pf) = synthesize_lean4_proof_core(
        f,
        ens,
        &direct_unfold,
        refined_aliases,
        domain_resolver,
        consts,
        const_deps,
        repr_tag_fns,
        render_ctx,
    ) {
        return Some(pf);
    }

    // DEF-89 Strategy 1: Transitive pure-callee AST inlining across body, requires, predicates,
    // and ensures + phased unfolding (`dsimp only [caller] at *` before `split`, callees after).
    if !pure_callees.is_empty() {
        let (f_inlined, inlined_ens, extra_callees) =
            super::synth_transitive::inline_pure_callees_for_fn(
                f,
                ens,
                domain_resolver,
                pure_callees,
                render_ctx.distinct_types,
            );
        if !extra_callees.is_empty() {
            let transitive_unfold = UnfoldPlan::new(fname, &extra_callees);
            if let Some(pf) = synthesize_lean4_proof_core(
                &f_inlined,
                &inlined_ens,
                &transitive_unfold,
                refined_aliases,
                domain_resolver,
                consts,
                const_deps,
                repr_tag_fns,
                render_ctx,
            ) {
                return Some(pf);
            }
        }

        // DEF-89 Strategy 2: Reuse verified `taut_obl_<callee>_ensures_k` lemmas as `have` hypotheses.
        if let Some(pf) = super::synth_transitive::try_synth_callee_ensures_lemma_reuse(
            f,
            ens,
            fname,
            refined_aliases,
            domain_resolver,
            pure_callees,
            render_ctx,
        ) {
            return Some(pf);
        }
    }

    None
}

#[allow(clippy::too_many_arguments)]
fn synthesize_lean4_proof_core(
    f: &FnDecl,
    ens: &Expr,
    unfold: &UnfoldPlan<'_>,
    refined_aliases: &RefinedAliasMap,
    domain_resolver: &TypeDomainResolver,
    consts: &BTreeMap<String, i64>,
    const_deps: &BTreeMap<String, BTreeSet<String>>,
    repr_tag_fns: &BTreeMap<String, String>,
    render_ctx: &super::LeanRenderCtx<'_>,
) -> Option<String> {
    let combined_unfold = unfold.combined();

    // Pattern 0 (DEF-83): Closed or constant-constrained decidable scalar/bitwise computation (`decide`).
    if let Some(dec_pf) =
        super::synth_transitive::try_synth_closed_bitwise_decide(f, ens, combined_unfold)
    {
        return Some(dec_pf);
    }

    // Pattern 4: Built-in `Bytes` endian read/write algebraic axioms (supports `Bytes` params/returns).
    if let Some(bytes_pf) = try_synth_bytes_endian_proof(f, ens, unfold) {
        return Some(bytes_pf);
    }

    // Pattern 5: Pure record projection / constructor / record update arithmetic & equality
    // (supports `Record` params/returns, e.g. `Handle`, `AttrNode`).
    if try_expr_is_pure_record_arith_body(&f.body)
        && expr_is_pure_record_arith(ens)
        && !f
            .params
            .iter()
            .all(|p| is_int_or_bool_ty(&p.ty, refined_aliases))
    {
        return Some(format!(
            "by\n  dsimp only [{}]\n  repeat (first | rfl | omega | split | decide | (constructor <;> first | rfl | omega))",
            combined_unfold
        ));
    }

    // Pattern 5b (`57_callback`): Higher-order functions taking contract-bearing pure callbacks.
    if let Some(cb_pf) = super::pure_norm::try_synth_callback_proof(
        f,
        ens,
        combined_unfold,
        refined_aliases,
        domain_resolver,
        consts,
        const_deps,
        render_ctx,
    ) {
        return Some(cb_pf);
    }

    // Pattern 6 (DEF-57 / `50_enum_match`): Pure unit-enum `match`/`.match(...)`/`if` with
    // decidable constant/arithmetic arms (covers `@ffi.repr` `.tag()`, postfix/prefix match, OR-patterns).
    {
        let (caller, extra_callees) = unfold.phased();
        if let Some(enum_pf) = super::pure_norm::try_synth_enum_match_proof(
            f,
            ens,
            caller,
            extra_callees,
            refined_aliases,
            domain_resolver,
            consts,
            const_deps,
            render_ctx,
        ) {
            return Some(enum_pf);
        }
    }

    // Pattern 6b (DEF-60): Pure method/function over a `@ffi.repr` unit enum delegating to `.tag()`.
    if let Some(tag_pf) = try_synth_repr_enum_tag_proof(
        f,
        ens,
        unfold,
        refined_aliases,
        consts,
        repr_tag_fns,
    ) {
        return Some(tag_pf);
    }

    // Pattern 7 (DEF-71 / wrapping): Definitional equality (`ensures result == <expr>` where
    // rendered body == rhs for any parameter types, e.g. `Sv39Pte` `.raw()` or `wrapping { ... }`).
    if let Some(rfl_pf) = try_synth_definitional_rfl(f, ens, unfold) {
        return Some(rfl_pf);
    }

    if !f
        .params
        .iter()
        .all(|p| is_int_or_bool_ty(&p.ty, refined_aliases))
    {
        return None;
    }
    if !f
        .ret_ty
        .as_ref()
        .is_some_and(|rt| is_int_or_bool_ty(rt, refined_aliases))
    {
        return None;
    }

    // Pattern 1c: Constant-count right-shift range bounds (`tautUshr32`/`tautShr32`/`tautUshr`/`tautShr`).
    if let Some(shr_pf) =
        super::synth_transitive::try_synth_shr_bounds_proof(f, ens, combined_unfold, consts, render_ctx)
    {
        return Some(shr_pf);
    }

    // Pattern 1: Bitmask range bound where every return leaf ends in `(_ & M)` with `M = 2^k - 1`
    // and `ensures 0 <= result && result <= M`.
    if let ExprKind::Binary {
        op: BinOp::And,
        left: lo_c,
        right: hi_c,
    } = &ens.kind
    {
        let lo_ok = matches!(
            &lo_c.kind,
            ExprKind::Binary { op: BinOp::Le, left, right }
                if matches!(strip_casts(left).kind, ExprKind::Int(0))
                    && matches!(&strip_casts(right).kind, ExprKind::Ident(s) if s == "result")
        ) || matches!(
            &lo_c.kind,
            ExprKind::Binary { op: BinOp::Ge, left, right }
                if matches!(&strip_casts(left).kind, ExprKind::Ident(s) if s == "result")
                    && matches!(strip_casts(right).kind, ExprKind::Int(0))
        );
        if lo_ok
            && let ExprKind::Binary {
                op: BinOp::Le,
                left,
                right,
            } = &hi_c.kind
            && matches!(&strip_casts(left).kind, ExprKind::Ident(s) if s == "result")
            && let ExprKind::Int(mask_val) = strip_casts(right).kind
            && let Some(k) = is_pow2_minus_one(mask_val)
        {
            if block_all_leaves_bitand_mask(&f.body, mask_val) {
                return Some(format!(
                    "by\n  dsimp only [{}]\n  repeat (first | exact tautBand_mask_bounds _ {} (by omega) | split)",
                    combined_unfold, k
                ));
            }
            // Pattern 1b: 2-field shifted bitpack `((hi & (2^w - 1)) << s) | (lo & (2^s - 1))`
            // with `s + w == k` and `ensures 0 <= result && result <= (2^k - 1)`.
            if f.body.stmts.is_empty()
                && let Some(tail) = f.body.tail.as_deref()
                && let ExprKind::Binary {
                    op: BinOp::BitOr,
                    left: shl_e,
                    right: lo_e,
                } = &strip_casts(tail).kind
                && let ExprKind::Binary {
                    op: BinOp::Shl,
                    left: hi_e,
                    right: shift_e,
                } = &strip_casts(shl_e).kind
                && let ExprKind::Int(shift_v) = strip_casts(shift_e).kind
                && shift_v >= 1
                && (shift_v as u32) < k
                && let ExprKind::Binary {
                    op: BinOp::BitAnd,
                    right: hi_mask,
                    ..
                } = &strip_casts(hi_e).kind
                && let ExprKind::Int(hm_v) = strip_casts(hi_mask).kind
                && let Some(w_hi) = is_pow2_minus_one(hm_v)
                && let ExprKind::Binary {
                    op: BinOp::BitAnd,
                    right: lo_mask,
                    ..
                } = &strip_casts(lo_e).kind
                && let ExprKind::Int(lm_v) = strip_casts(lo_mask).kind
                && let Some(w_lo) = is_pow2_minus_one(lm_v)
                && w_lo == (shift_v as u32)
                && w_lo + w_hi == k
            {
                return Some(format!(
                    "by\n  dsimp only [{}]\n  exact tautBor_shl_mask_bounds _ _ {} {} (by omega) (tautBand_mask_bounds _ {} (by omega)) (tautBand_mask_bounds _ {} (by omega))",
                    combined_unfold, w_lo, w_hi, w_hi, w_lo
                ));
            }
        }
    }

    // Pattern 2: 2-field 64-bit bit-pack `(hi << s) | lo` mutual-inverse ensures:
    //   `((result >> s) & (2^w - 1)) == hi`, `(result >> s) == hi`, or `(result & (2^s - 1)) == lo`.
    if let Some(tail) = &f.body.tail {
        let mut let_env = BTreeMap::new();
        let lets_ok = f.body.stmts.iter().all(|st| match st {
            Stmt::Let {
                is_mut: false,
                name,
                value,
                ..
            } => {
                let_env.insert(name.clone(), value.clone());
                true
            }
            Stmt::Ghost { .. } | Stmt::Assert { .. } => true,
            _ => false,
        });
        let resolved_tail = if lets_ok {
            let mut cur: &Expr = strip_casts(tail);
            while let ExprKind::Ident(nm) = &cur.kind
                && let Some(bound) = let_env.get(nm)
            {
                cur = strip_casts(bound);
            }
            Some(cur)
        } else {
            None
        };
        if let Some(rtail) = resolved_tail
        && let ExprKind::Binary {
            op: BinOp::BitOr,
            left: shl_e,
            right: lo_e,
        } = &rtail.kind
        && let ExprKind::Binary {
            op: BinOp::Shl,
            left: hi_e,
            right: shift_e,
        } = &strip_casts(shl_e).kind
        && let ExprKind::Int(shift_val) = strip_casts(shift_e).kind
        && (1..=62).contains(&shift_val)
    {
        let s = shift_val as u32;
        let hi_s = render_lean_expr(strip_casts(hi_e), false);
        let lo_s = render_lean_expr(strip_casts(lo_e), false);
        let field_bound_pf = |e: &Expr, target_w: u32| -> String {
            if let ExprKind::Binary {
                op: BinOp::BitAnd,
                left: inner,
                right: mask_e,
            } = &strip_casts(e).kind
                && let ExprKind::Int(mv) = strip_casts(mask_e).kind
                && let Some(k) = is_pow2_minus_one(mv)
                && k <= target_w
                && k <= 62
            {
                let inner_s = render_lean_expr(strip_casts(inner), false);
                if k == target_w {
                    return format!("(tautBand_mask_bounds ({}) {} (by omega))", inner_s, k);
                }
                return format!(
                    "(by have _hb : 0 ≤ tautBand ({}) {} ∧ tautBand ({}) {} ≤ {} := tautBand_mask_bounds ({}) {} (by omega); omega)",
                    inner_s, mv, inner_s, mv, mv, inner_s, k
                );
            }
            "(by omega)".to_string()
        };
        if let ExprKind::Binary {
            op: BinOp::Eq,
            left: lhs,
            right: rhs,
        } = &ens.kind
        {
            // High-field unmasked extraction: `(result >> s) == hi` (e.g. `pack_u16_pair_bits`)
            if let ExprKind::Binary {
                op: BinOp::Shr,
                left: res_id,
                right: sh_id,
            } = &strip_casts(lhs).kind
                && matches!(&strip_casts(res_id).kind, ExprKind::Ident(nm) if nm == "result")
                && matches!(strip_casts(sh_id).kind, ExprKind::Int(sv) if sv == shift_val)
                && render_lean_expr(strip_casts(rhs), false) == hi_s
            {
                let var_widths = collect_param_bit_widths(f, domain_resolver);
                let hi_w = if let ExprKind::Ident(hv) = &strip_casts(hi_e).kind {
                    var_widths.get(hv).copied().unwrap_or(63 - s)
                } else {
                    63 - s
                };
                if s + hi_w <= 63 && hi_w >= 1 {
                    let hi_pf = field_bound_pf(hi_e, hi_w);
                    let lo_pf = field_bound_pf(lo_e, s);
                    return Some(format!(
                        "by\n  dsimp only [{}]\n  exact tautPack_shr_hi_lo {} {} {} {} (by omega) (by omega) {} {}",
                        combined_unfold, hi_s, lo_s, s, hi_w, hi_pf, lo_pf
                    ));
                }
            }
            // High-field masked extraction: `((result >> s) & M_w) == hi`
            if let ExprKind::Binary {
                op: BinOp::BitAnd,
                left: shr_part,
                right: wmask_e,
            } = &strip_casts(lhs).kind
                && let ExprKind::Int(wmask) = strip_casts(wmask_e).kind
                && let Some(w) = is_pow2_minus_one(wmask)
                && s + w <= 63
                && let ExprKind::Binary {
                    op: BinOp::Shr,
                    left: res_id,
                    right: sh_id,
                } = &strip_casts(shr_part).kind
                && matches!(&strip_casts(res_id).kind, ExprKind::Ident(nm) if nm == "result")
                && matches!(strip_casts(sh_id).kind, ExprKind::Int(sv) if sv == shift_val)
                && render_lean_expr(strip_casts(rhs), false) == hi_s
            {
                let hi_pf = field_bound_pf(hi_e, w);
                let lo_pf = field_bound_pf(lo_e, s);
                return Some(format!(
                    "by\n  dsimp only [{}]\n  exact (tautPack_hi_lo {} {} {} {} (by omega) (by omega) {} {}).1",
                    combined_unfold, hi_s, lo_s, s, w, hi_pf, lo_pf
                ));
            }
            // Low-field extraction: `(result & (2^s - 1)) == lo`
            if let ExprKind::Binary {
                op: BinOp::BitAnd,
                left: res_id,
                right: smask_e,
            } = &strip_casts(lhs).kind
                && matches!(&strip_casts(res_id).kind, ExprKind::Ident(nm) if nm == "result")
                && let ExprKind::Int(smask) = strip_casts(smask_e).kind
                && is_pow2_minus_one(smask) == Some(s)
                && render_lean_expr(strip_casts(rhs), false) == lo_s
            {
                let max_w = 63 - s;
                let hi_pf = field_bound_pf(hi_e, max_w);
                let lo_pf = field_bound_pf(lo_e, s);
                return Some(format!(
                    "by\n  dsimp only [{}]\n  exact (tautPack_hi_lo {} {} {} {} (by omega) (by omega) {} {}).2",
                    combined_unfold, hi_s, lo_s, s, max_w, hi_pf, lo_pf
                ));
            }
        }
        }
    }

    // Pattern 2b: Universal N-field bit-packing (`pack_bits` / `base | (f1 << s1) | ...`)
    if let Some(pf) = synthesize_bitpack_proof(f, ens, unfold, domain_resolver, consts) {
        return Some(pf);
    }

    // Pattern 2c: Signed arithmetic sign-extension roundtrip `(x << s) >> s == x` for
    // `-2^(63 - s) <= x < 2^(63 - s)` (e.g. RISC-V / Xtensa `sext_imm12`).
    if f.body.stmts.is_empty()
        && let Some(tail) = &f.body.tail
        && let ExprKind::Binary {
            op: BinOp::Shr,
            left: shl_e,
            right: shr_amt,
        } = &strip_casts(tail).kind
        && let ExprKind::Binary {
            op: BinOp::Shl,
            left: x_e,
            right: shl_amt,
        } = &strip_casts(shl_e).kind
        && let Some(s1) = eval_const_i64(shl_amt, consts)
        && let Some(s2) = eval_const_i64(shr_amt, consts)
        && s1 == s2
        && (1..=63).contains(&s1)
        && let ExprKind::Ident(x_name) = &strip_casts(x_e).kind
        && let ExprKind::Binary {
            op: BinOp::Eq,
            left: eq_l,
            right: eq_r,
        } = &ens.kind
        && ((matches!(&strip_casts(eq_l).kind, ExprKind::Ident(r) if r == "result")
            && matches!(&strip_casts(eq_r).kind, ExprKind::Ident(v) if v == x_name))
            || (matches!(&strip_casts(eq_r).kind, ExprKind::Ident(r) if r == "result")
                && matches!(&strip_casts(eq_l).kind, ExprKind::Ident(v) if v == x_name)))
    {
        let (lo, hi) = collect_param_bounds(f, domain_resolver);
        let k = (63 - s1) as u32;
        let bound = 1i128 << k;
        if let (Some(&l), Some(&h)) = (lo.get(x_name), hi.get(x_name))
            && (l as i128) >= -bound
            && (h as i128) < bound
        {
            return Some(format!(
                "by\n  dsimp only [{}]\n  exact taut_sext_roundtrip {} {} (by omega) (by omega)",
                combined_unfold,
                sanitize_lean_ident(x_name),
                s1
            ));
        }
    }

    // Pattern 3: Linear integer / boolean arithmetic + nested `if/else` / `let` / `match` / `.match(...)`,
    // optionally with bounded non-negative products (`a * b` where `0 <= a` and `0 <= b` follow from `omega`).
    let reqs_ok = f
        .requires
        .iter()
        .all(|r| expr_is_pure_decidable_arith(r, false));
    let ens_ok = expr_is_pure_decidable_arith(ens, false);
    if reqs_ok && ens_ok && block_is_pure_decidable_arith(&f.body, true) {
        let used_consts = super::pure_norm::collect_used_const_lean_names(
            f,
            Some(ens),
            domain_resolver,
            consts,
            const_deps,
        );
        let (caller, extra_callees) = unfold.phased();
        let callee_step = if extra_callees.is_empty() {
            String::new()
        } else {
            format!(" | dsimp only [{}] at *", extra_callees.join(", "))
        };
        let const_step = if used_consts.is_empty() {
            String::new()
        } else {
            format!(" | dsimp only [{}] at *", used_consts.join(", "))
        };
        let mut muls = Vec::new();
        collect_nonconst_muls_block(&f.body, &mut muls);
        if muls.is_empty() {
            let s = super::pure_norm::LEAN_BOOL_PROP_SIMP;
            return Some(format!(
                "by\n  dsimp only [{caller}] at *\n  repeat' (first | omega | decide | split | apply And.intro | apply Iff.intro | (apply Bool.eq_iff_iff.mpr; try simp only [{s}]) | simp only [{s}] at *{callee_step}{const_step} | intro _h | trivial)"
            ));
        } else if muls.len() == 1 {
            let (a, b) = &muls[0];
            let mut unfold_names: Vec<String> = vec![combined_unfold.to_string()];
            unfold_names.extend(used_consts);
            return Some(format!(
                "by\n  dsimp only [{}] at *\n  repeat (first | omega | (have _hmul : 0 ≤ {} * {} := Int.mul_nonneg (by omega) (by omega); omega) | split)",
                unfold_names.join(", "),
                a,
                b
            ));
        }
    }

    // Pattern 3b: Constant-leaf if/else classifier (conditions may contain bitwise masks/shifts)
    // with linear/disjunctive integer ensures (`1 <= result && result <= 4`, `result == 0 || result == 1`).
    if ens_ok && block_all_leaves_int_lit(&f.body) {
        return Some(format!(
            "by\n  dsimp only [{}]\n  repeat (first | omega | split | decide)",
            combined_unfold
        ));
    }

    // Pattern 3c: Finite constant-equality disjunction in `requires` (`m == 7 || m == 15 || ...`)
    // unlocking linear `omega` on symbolic modulo/division expressions (`used % (m + 1)`).
    for (req_idx, req) in f.requires.iter().enumerate() {
        if matches!(req.kind, ExprKind::Binary { op: BinOp::Or, .. })
            && let Some((_var, rpat)) = finite_eq_disjunction_pattern(req)
        {
            return Some(format!(
                "by\n  dsimp only [{}]\n  rcases h_req_{} with {} <;> subst _heq <;> repeat (first | omega | split | decide)",
                combined_unfold, req_idx, rpat
            ));
        }
    }

    None
}

fn try_synth_definitional_rfl(f: &FnDecl, ens: &Expr, unfold: &UnfoldPlan<'_>) -> Option<String> {
    if f.params.iter().any(|p| p.name == "result") {
        return None;
    }
    let ExprKind::Binary {
        op: BinOp::Eq,
        left,
        right,
    } = &ens.kind
    else {
        return None;
    };
    let other = if matches!(&left.kind, ExprKind::Ident(s) if s == "result") {
        Some(right.as_ref())
    } else if matches!(&right.kind, ExprKind::Ident(s) if s == "result") {
        Some(left.as_ref())
    } else {
        None
    }?;
    let empty_ov = std::collections::BTreeSet::new();
    let empty_map = BTreeMap::new();
    let empty_fields = BTreeMap::new();
    let empty_enums = BTreeMap::new();
    let rctx = super::LeanRenderCtx {
        overloaded: &empty_ov,
        distinct_types: &empty_ov,
        layout: None,
        local_types: &empty_map,
        record_field_types: &empty_fields,
        fn_ret_types: &empty_map,
        repr_tag_fns: &empty_map,
        repr_from_tag_fns: &empty_map,
        lifted_method_fns: &empty_fields,
        enum_variant_sets: &empty_enums,
        ret_enum_hint: None,
        known_consts: &empty_ov,
    };
    let body_lean = super::render_lean_block_with_ctx(&f.body, false, &rctx);
    let rhs_lean = super::render_lean_expr_with_ctx(other, false, &rctx);
    if body_lean == rhs_lean {
        Some(format!(
            "by\n  first | rfl | (dsimp only [{}]; rfl)",
            unfold.combined()
        ))
    } else {
        None
    }
}

fn expr_is_pure_record_arith(expr: &Expr) -> bool {
    match &strip_casts(expr).kind {
        ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Ident(_) => true,
        ExprKind::Field { target, .. } | ExprKind::TupleIndex { target, .. } => {
            expr_is_pure_record_arith(target)
        }
        ExprKind::Unary { op, expr: inner } => {
            matches!(op, UnOp::Neg | UnOp::Not) && expr_is_pure_record_arith(inner)
        }
        ExprKind::Binary { op, left, right } => {
            matches!(
                op,
                BinOp::Add
                    | BinOp::Sub
                    | BinOp::Eq
                    | BinOp::Ne
                    | BinOp::Lt
                    | BinOp::Le
                    | BinOp::Gt
                    | BinOp::Ge
                    | BinOp::And
                    | BinOp::Or
                    | BinOp::Implies
            ) && expr_is_pure_record_arith(left)
                && expr_is_pure_record_arith(right)
        }
        ExprKind::RecordLit { fields, .. } => {
            fields.iter().all(|(_, v)| expr_is_pure_record_arith(v))
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            expr_is_pure_record_arith(base)
                && fields.iter().all(|(_, v)| expr_is_pure_record_arith(v))
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            expr_is_pure_record_arith(cond)
                && try_expr_is_pure_record_arith_body(then_block)
                && else_branch
                    .as_deref()
                    .is_some_and(expr_is_pure_record_arith)
        }
        ExprKind::Block(b) => try_expr_is_pure_record_arith_body(b),
        _ => false,
    }
}

fn try_expr_is_pure_record_arith_body(blk: &Block) -> bool {
    blk.stmts.iter().all(|st| match st {
        Stmt::Let {
            is_mut: false,
            value,
            ..
        } => expr_is_pure_record_arith(value),
        _ => false,
    }) && blk.tail.as_deref().is_some_and(expr_is_pure_record_arith)
}

fn extract_bytes_read_width_expr(e: &Expr) -> Option<u8> {
    match &strip_casts(e).kind {
        ExprKind::Call { callee, .. } => match &callee.kind {
            ExprKind::Ident(s) => match s.as_str() {
                "bytes_read_u16_le" => Some(16),
                "bytes_read_u32_le" => Some(32),
                "bytes_read_u64_le" => Some(64),
                _ => None,
            },
            ExprKind::Field { field, .. } => match field.as_str() {
                "read_u16_le" => Some(16),
                "read_u32_le" => Some(32),
                "read_u64_le" => Some(64),
                _ => None,
            },
            _ => None,
        },
        ExprKind::Block(b) => b.tail.as_deref().and_then(extract_bytes_read_width_expr),
        _ => None,
    }
}

fn try_synth_bytes_endian_proof(
    f: &FnDecl,
    ens: &Expr,
    unfold: &UnfoldPlan<'_>,
) -> Option<String> {
    let unfold_list = unfold.combined();
    let uses_bytes = super::block_uses_bytes_codec(&f.body) || super::expr_uses_bytes_codec(ens);
    if !uses_bytes {
        return None;
    }
    let ExprKind::Binary {
        op: BinOp::Eq,
        left,
        right,
    } = &ens.kind
    else {
        return None;
    };
    let is_len_call = |e: &Expr| -> bool {
        match &strip_casts(e).kind {
            ExprKind::Call { callee, args } => {
                (matches!(&callee.kind, ExprKind::Ident(s) if s == "len" || s == "bytes_len")
                    && args.len() == 1)
                    || (matches!(&callee.kind, ExprKind::Field { field, .. } if matches!(field.as_str(), "len" | "byte_len"))
                        && args.is_empty())
            }
            _ => false,
        }
    };
    if is_len_call(left) && is_len_call(right) {
        return Some(format!(
            "by\n  dsimp only [{}]\n  simp only [bytesLen, bytesWriteU16Le_length, bytesWriteU32Le_length, bytesWriteU64Le_length]",
            unfold_list
        ));
    }
    let is_result_ident = |e: &Expr| {
        matches!(&strip_casts(e).kind, ExprKind::Ident(s) if s == "result")
    };
    let (lhs_width, rhs_expr) = if is_result_ident(left) {
        (
            f.body.tail.as_deref().and_then(extract_bytes_read_width_expr),
            right.as_ref(),
        )
    } else if is_result_ident(right) {
        (
            f.body.tail.as_deref().and_then(extract_bytes_read_width_expr),
            left.as_ref(),
        )
    } else if let Some(w) = extract_bytes_read_width_expr(left) {
        (Some(w), right.as_ref())
    } else if let Some(w) = extract_bytes_read_width_expr(right) {
        (Some(w), left.as_ref())
    } else {
        (None, right.as_ref())
    };
    let w = lhs_width?;
    let peel = format!(
        "  repeat first\n    | rw [bytesReadU{w}Le_writeU16Le_disjoint _ _ _ _ (by omega)]\n    | rw [bytesReadU{w}Le_writeU32Le_disjoint _ _ _ _ (by omega)]\n    | rw [bytesReadU{w}Le_writeU64Le_disjoint _ _ _ _ (by omega)]"
    );
    // Disjoint-frame preservation: RHS is itself a `bytes_read_u{w}_le` call.
    if extract_bytes_read_width_expr(rhs_expr).is_some() {
        return Some(format!(
            "by\n  dsimp only [{unfold_list}]\n  try simp only [bytesLen, Int.ofNat_eq_natCast] at *\n{peel}\n  try rfl"
        ));
    }
    // Roundtrip: dispatch to the exact matching width & RHS shape (avoids `whnf` unfolding timeout).
    let hi_proof = "by try simp only [bytesLen, Int.ofNat_eq_natCast, bytesWriteU16Le_length, bytesWriteU32Le_length, bytesWriteU64Le_length] at *; omega";
    let finish = match &strip_casts(rhs_expr).kind {
        ExprKind::Binary {
            op: BinOp::BitAnd,
            right: mask,
            ..
        } if (w == 16 && matches!(strip_casts(mask).kind, ExprKind::Int(65535)))
            || (w == 32 && matches!(strip_casts(mask).kind, ExprKind::Int(4294967295))) =>
        {
            format!("  exact bytesReadU{w}Le_write_same_mask _ _ _ (by omega) ({hi_proof})")
        }
        ExprKind::Binary { op: BinOp::Mod, .. } => {
            format!("  exact bytesReadU{w}Le_write_same _ _ _ (by omega) ({hi_proof})")
        }
        _ => {
            format!("  exact bytesReadU{w}Le_write_same_bounded _ _ _ (by omega) ({hi_proof}) (by omega)")
        }
    };
    Some(format!(
        "by\n  dsimp only [{unfold_list}]\n  try simp only [bytesLen, Int.ofNat_eq_natCast] at *\n{peel}\n{finish}"
    ))
}

struct ReprTagCallFinder(bool);

impl<'ast> AstVisitor<'ast> for ReprTagCallFinder {
    fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
    fn visit_pattern(&mut self, _: &'ast Pattern) {}
    fn visit_expr(&mut self, expr: &'ast Expr) {
        if self.0 {
            return;
        }
        if let ExprKind::Call { callee, args } = &expr.kind
            && let ExprKind::Field { field, .. } = &callee.kind
            && field == "tag"
            && args.is_empty()
        {
            self.0 = true;
            return;
        }
        walk_expr(self, expr);
    }
}

fn expr_uses_repr_tag_call(expr: &Expr) -> bool {
    let mut f = ReprTagCallFinder(false);
    f.visit_expr(expr);
    f.0
}

fn block_uses_repr_tag_call(b: &Block) -> bool {
    let mut f = ReprTagCallFinder(false);
    f.visit_block(b);
    f.0
}

fn expr_is_decidable_arith_with_enum_tag(
    expr: &Expr,
    enum_param_name: &str,
    repr_tag_fns: &BTreeMap<String, String>,
) -> bool {
    match &strip_casts(expr).kind {
        ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Ident(_) => true,
        ExprKind::Unary { op, expr: inner } => {
            matches!(op, UnOp::Neg | UnOp::Not)
                && expr_is_decidable_arith_with_enum_tag(inner, enum_param_name, repr_tag_fns)
        }
        ExprKind::Binary { op, left, right } => {
            let op_ok = match op {
                BinOp::Add
                | BinOp::Sub
                | BinOp::Eq
                | BinOp::Ne
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
                | BinOp::And
                | BinOp::Or
                | BinOp::Implies => true,
                BinOp::Mul => {
                    matches!(strip_casts(left).kind, ExprKind::Int(_))
                        || matches!(strip_casts(right).kind, ExprKind::Int(_))
                        || expr_uses_repr_tag_call(left)
                        || expr_uses_repr_tag_call(right)
                }
                BinOp::Div | BinOp::Mod => matches!(strip_casts(right).kind, ExprKind::Int(d) if d > 0),
                _ => false,
            };
            op_ok
                && expr_is_decidable_arith_with_enum_tag(left, enum_param_name, repr_tag_fns)
                && expr_is_decidable_arith_with_enum_tag(right, enum_param_name, repr_tag_fns)
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            expr_is_decidable_arith_with_enum_tag(cond, enum_param_name, repr_tag_fns)
                && block_is_decidable_arith_with_enum_tag(then_block, enum_param_name, repr_tag_fns)
                && else_branch.as_deref().is_some_and(|e| {
                    expr_is_decidable_arith_with_enum_tag(e, enum_param_name, repr_tag_fns)
                })
        }
        ExprKind::Block(b) | ExprKind::Comptime(b) => {
            block_is_decidable_arith_with_enum_tag(b, enum_param_name, repr_tag_fns)
        }
        ExprKind::Call { callee, args } => {
            if let ExprKind::Field { target, field } = &callee.kind {
                if field == "tag" && args.is_empty() {
                    let t = strip_casts(target);
                    if matches!(&t.kind, ExprKind::Ident(s) if s == enum_param_name) {
                        return true;
                    }
                    if let ExprKind::Field { target: et, .. } = &t.kind
                        && let ExprKind::Ident(ename) = &et.kind
                        && repr_tag_fns.contains_key(ename)
                    {
                        return true;
                    }
                }
                if field == "raw" && args.is_empty() {
                    return expr_is_decidable_arith_with_enum_tag(
                        target,
                        enum_param_name,
                        repr_tag_fns,
                    );
                }
                if (field == "from" || field == "new") && args.len() == 1 {
                    return expr_is_decidable_arith_with_enum_tag(
                        &args[0].value,
                        enum_param_name,
                        repr_tag_fns,
                    );
                }
            }
            false
        }
        _ => false,
    }
}

fn block_is_decidable_arith_with_enum_tag(
    b: &Block,
    enum_param_name: &str,
    repr_tag_fns: &BTreeMap<String, String>,
) -> bool {
    b.stmts.iter().all(|st| match st {
        Stmt::Let {
            is_mut: false,
            value,
            ..
        } => expr_is_decidable_arith_with_enum_tag(value, enum_param_name, repr_tag_fns),
        _ => false,
    }) && b.tail.as_deref().is_some_and(|t| {
        expr_is_decidable_arith_with_enum_tag(t, enum_param_name, repr_tag_fns)
    })
}

fn try_synth_repr_enum_tag_proof(
    f: &FnDecl,
    ens: &Expr,
    unfold: &UnfoldPlan<'_>,
    refined_aliases: &RefinedAliasMap,
    consts: &BTreeMap<String, i64>,
    repr_tag_fns: &BTreeMap<String, String>,
) -> Option<String> {
    if repr_tag_fns.is_empty() {
        return None;
    }
    if !f
        .ret_ty
        .as_ref()
        .is_some_and(|rt| is_int_or_bool_ty(rt, refined_aliases))
    {
        return None;
    }
    let mut enum_param: Option<(&str, String)> = None;
    for p in &f.params {
        if let Some(short) = super::short_named_type(&p.ty)
            && let Some(tag_fn) = repr_tag_fns.get(&short)
        {
            if enum_param.is_some() {
                return None;
            }
            enum_param = Some((p.name.as_str(), super::sanitize_lean_ident(tag_fn)));
        } else if !is_int_or_bool_ty(&p.ty, refined_aliases) {
            return None;
        }
    }
    let (ep_name, tag_fn_san) = enum_param?;
    if !block_uses_repr_tag_call(&f.body) && !expr_uses_repr_tag_call(ens) {
        return None;
    }
    if !block_is_decidable_arith_with_enum_tag(&f.body, ep_name, repr_tag_fns)
        || !f
            .requires
            .iter()
            .all(|r| expr_is_decidable_arith_with_enum_tag(r, ep_name, repr_tag_fns))
        || !expr_is_decidable_arith_with_enum_tag(ens, ep_name, repr_tag_fns)
    {
        return None;
    }

    let san_ep = sanitize_lean_ident(ep_name);
    let mut unfold_names: Vec<String> = vec![unfold.combined().to_string(), tag_fn_san];
    for cname in consts.keys() {
        if !cname.contains('.') {
            let san = sanitize_lean_ident(cname);
            if !unfold_names.contains(&san)
                && (super::expr_mentions_ident(ens, cname)
                    || f.requires.iter().any(|r| super::expr_mentions_ident(r, cname))
                    || super::block_mentions_ident(&f.body, cname))
            {
                unfold_names.push(san);
            }
        }
    }
    let unfold_list = unfold_names.join(", ");
    Some(format!(
        "by\n  cases {} <;> dsimp only [{}] <;> repeat (first | decide | omega | split)",
        san_ep, unfold_list
    ))
}
