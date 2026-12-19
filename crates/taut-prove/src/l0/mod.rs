mod bitpack;
mod bv_decide;
mod bytes;
mod ctfe;
mod domain;
mod eval;
mod float;
mod grind;
mod relational;
mod rref;
mod simp;

pub use bitpack::{BitPackSpec, BitSegment, BitUnpackProof, BitUnpackWitness};
pub use bv_decide::known_bits_add;
pub use bytes::{
    BytesWriteEntry, bytes_length_preserving_root, is_bytes_read_expr, parse_bytes_endian_suffix,
    parse_bytes_read_call, parse_bytes_read_op_name, parse_bytes_write_call,
    parse_bytes_write_op_name,
};
pub use ctfe::CtfeVal;
pub use domain::{AbsInt, Congruence, Interval};
pub use float::AffineFloat;
use float::FloatPrec;

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use taut_syntax::*;

pub fn key_matches_var(key: &str, name: &str) -> bool {
    if key == name {
        return true;
    }
    if let Some(rest) = key.strip_prefix(name) {
        if rest.starts_with('.') || (name.starts_with("__arr__") && rest.starts_with("__f_")) {
            return true;
        }
    }
    let name_flat = name.replace('.', "__");
    for pfx in ["__len__", "__arr__", "__set__", "__view__"] {
        if let Some(after) = key.strip_prefix(pfx) {
            if after == name_flat
                || after
                    .strip_prefix(&name_flat)
                    .is_some_and(|rest| rest.starts_with("__"))
            {
                return true;
            }
        }
    }
    false
}

pub fn rename_key_var(key: &str, old_var: &str, new_var: &str) -> Option<String> {
    if key == old_var {
        return Some(new_var.to_string());
    }
    if let Some(rest) = key.strip_prefix(old_var) {
        if rest.starts_with('.') {
            return Some(format!("{}{}", new_var, rest));
        }
    }
    let old_flat = old_var.replace('.', "__");
    let new_flat = new_var.replace('.', "__");
    for pfx in ["__len__", "__arr__", "__set__", "__view__"] {
        if let Some(after) = key.strip_prefix(pfx) {
            if after == old_flat {
                return Some(format!("{}{}", pfx, new_flat));
            }
            if let Some(rest) = after.strip_prefix(&old_flat) {
                if rest.starts_with("__") {
                    return Some(format!("{}{}{}", pfx, new_flat, rest));
                }
            }
        }
    }
    None
}

fn rename_proved_call_var(call_key: &str, old_var: &str, new_var: &str) -> Option<String> {
    let open = call_key.find('(')?;
    let close = call_key.rfind(')')?;
    if close <= open {
        return None;
    }
    let mut changed = false;
    let args: Vec<String> = call_key[open + 1..close]
        .split(',')
        .map(|arg| {
            let trimmed = arg.trim();
            if let Some(renamed) = rename_key_var(trimmed, old_var, new_var) {
                changed = true;
                renamed
            } else {
                trimmed.to_string()
            }
        })
        .collect();
    if changed {
        Some(format!("{}({})", &call_key[..open], args.join(",")))
    } else {
        None
    }
}

fn proved_call_mentions_var(call_key: &str, name: &str) -> bool {
    let Some(open) = call_key.find('(') else {
        return false;
    };
    let Some(close) = call_key.rfind(')') else {
        return false;
    };
    if close <= open {
        return false;
    }
    call_key[open + 1..close]
        .split(',')
        .any(|arg| key_matches_var(arg.trim(), name))
}

pub fn collect_pattern_bindings(pat: &Pattern, out: &mut BTreeSet<String>) {
    let mut vars = Vec::new();
    taut_syntax::collect_pattern_bound_vars(pat, &mut vars);
    for v in vars {
        if v != "None" {
            out.insert(v);
        }
    }
}

/// Abstract environment for L0 fast verification.
#[derive(Debug, Clone, Default)]
pub struct L0Env {
    pub ints: BTreeMap<String, AbsInt>,
    pub bools: BTreeMap<String, bool>,
    /// Closed floating-point interval `[min, max]` for fast L0 float refinement checking.
    pub floats: BTreeMap<String, (f64, f64)>,
    /// Float variables statically proved finite (non-NaN, non-Inf) via `is_finite(x)` or bounded intervals.
    pub finite_floats: BTreeSet<String>,
    /// Float variables statically proved non-NaN (e.g. via `!x.is_nan()`, `!float_is_nan(x)`, or `is_finite(x)`).
    pub non_nan_floats: BTreeSet<String>,
    /// Generic variables whose type parameter only implements `PartialEq` (without `Eq`),
    /// so reflexivity (`x == x`) MUST NOT be assumed in L0 (`D-80`).
    pub non_reflexive_eq_vars: BTreeSet<String>,
    /// Target pointer width in bits (`32` or `64`; `0` defaults to `64`) for `ISize`/`USize` (`D-80`).
    pub ptr_width_bits: u8,
    /// Float variables statically proved strictly positive (`x > 0.0`) or strictly negative (`x < 0.0`).
    pub nonzero_floats: BTreeSet<String>,
    /// Known scalar float precision (`F64` / `F32` / `F16` / `BF16`) of variables and record fields.
    pub float_precisions: BTreeMap<String, ScalarKind>,
    /// Known integer scalar width & signedness (`I8..I64`, `U8..U64`) of variables and record fields.
    /// Used by width-sensitive operators such as bitwise complement (`~`) so narrow unsigned values
    /// (`~(0 as UInt8) == 255`) are never unsoundly modeled as signed 64-bit (`-1`).
    pub int_kinds: BTreeMap<String, ScalarKind>,
    /// Known-bits `(must_ones, possible_ones)` abstract domain for non-negative 64-bit integers
    /// (`actual & !possible_ones == 0` and `actual & must_ones == must_ones`), enabling zero-annotation
    /// L0 proofs of disjoint bitfield ORs (`(lhs & rhs) == 0`) and exact narrow-width `UInt32` fits.
    pub bit_masks: BTreeMap<String, (u64, u64)>,
    /// Symbolic multi-segment bitfield pack provenance `packed_var -> BitPackSpec` recording
    /// pairwise-disjoint non-negative bitfield packs (2..N fields, constant opcodes, shifted `let` aliases).
    /// Soundly invalidated in `remove_var_and_fields` whenever `packed_var` or any segment variable changes.
    pub bit_pack_bindings: BTreeMap<String, BitPackSpec>,
    /// Symbolic bitwise/masked expression aliases `var -> expr` (e.g. `let imm19 = rel_insts & 524287`)
    /// so `ensures (((result as Int) >> 5) & 524287) == (rel_insts & 524287)` discharges in `L0Fast`.
    pub bit_expr_aliases: BTreeMap<String, Expr>,
    /// Difference bounds `a - b <= c` stored as `(a, b) -> c`.
    pub diffs: BTreeMap<(String, String), i128>,
    /// Integer disequalities `a != b` stored canonically as `(min(a,b), max(a,b))`.
    pub diseqs: BTreeSet<(String, String)>,
    /// Linear difference aliases `var == a - b + c` stored as `var -> (a, b, c)`
    /// (soundly invalidated in `remove_var_and_fields` whenever `var`, `a`, or `b` changes).
    pub diff_aliases: BTreeMap<String, (String, String, i128)>,
    /// Reduced Row Echelon Form (RREF) exact affine linear equalities `(pivot, row)` where
    /// `row[""] + sum_{k != ""} row[k] * val(k) == 0` and `row[pivot] > 0`.
    /// Discharges conservation laws (`avail + reserved == total`) & `old(...)` equalities 100% in L0!
    pub linear_eqs: Vec<(String, BTreeMap<String, i128>)>,
    /// Multi-variable linear inequalities `row[""] + sum row[k] * k <= 0` for in-process `grind` Farkas/CutSat.
    pub linear_ineqs: Vec<BTreeMap<String, i128>>,
    /// Ground EUF equalities `(lhs_term, rhs_term)` for in-process congruence closure (`EufUnsat`).
    pub euf_eqs: Vec<(String, String)>,
    /// Pure disjunction assumptions `(A, B)` for bounded 1-level disjunction elimination in `L0Fast`.
    pub disj_facts: Vec<(Expr, Expr)>,
    /// Symbolic product lower bounds `var >= a * b` (used to prove 2D row-major `y * w + x < len(grid)` in L0!).
    pub product_lbs: BTreeMap<String, Vec<(String, String)>>,
    /// Element abstract integer intervals for refined `List[RefinedT]` / `[T; N]` bindings (`list_var -> AbsInt`).
    pub elem_ints: BTreeMap<String, AbsInt>,
    /// Exact constant byte sequences bound via `let name = b"..."` (`D-55`) for L0Fast constant indexing.
    pub bytestr_lits: BTreeMap<String, Vec<u8>>,
    /// Flow-sensitively assumed pure predicate calls (e.g. `is_safe_rel_path(p)`).
    pub proved_calls: BTreeSet<String>,
    /// Verified in-bounds endian write log for local `Bytes` bindings (`flat_name -> entries`).
    pub bytes_writes: BTreeMap<String, Vec<BytesWriteEntry>>,
    /// Derived `Bytes` base provenance (`dst_flat -> src_flat`) for disjoint-offset frame proofs.
    pub bytes_base: BTreeMap<String, String>,
    /// Pure function declarations available for bounded CTFE and ensures summaries (shared O(1) clone).
    pub pure_fns: Arc<BTreeMap<String, FnDecl>>,
    /// Overloaded pure function declarations (`name -> [overloads]`) for L0 CTFE & summaries (shared O(1) clone).
    pub pure_fn_overloads: Arc<BTreeMap<String, Vec<FnDecl>>>,
    /// Refined type alias predicates available for callee return-type summaries (shared O(1) clone).
    pub type_aliases: Arc<BTreeMap<String, TypeAliasDecl>>,
    /// Distinct `(type_name, ctor_name)` pairs (`from`/`new`) overridden by user-defined `impl`
    /// methods so L0 never assumes `T.new(x) == x` for a custom constructor.
    pub overridden_distinct_ctors: Arc<BTreeSet<(String, String)>>,
    /// Higher-order function parameter/local return types (`f -> RetTy`) for L0 refinement summaries.
    pub fn_var_ret_tys: BTreeMap<String, TypeExpr>,
    /// Functions explicitly revealed via `reveal(fn_name)` in the active proof scope,
    /// overriding `@verify.opaque` for L0 CTFE as well as SMT.
    pub revealed_fns: BTreeSet<String>,
    /// Functions in the current function's recursive / mutually-recursive call-graph SCC.
    /// L0 MUST NEVER assume `ensures` or refined return types for calls inside this set
    /// (soundness: recursive hypotheses may only be assumed after proving termination).
    pub rec_cycle_fns: BTreeSet<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum L0Result {
    Proved,
    Disproved(String),
    Unknown,
}

impl L0Env {
    fn is_bool_type(&self, ty: &TypeExpr) -> bool {
        let mut cur = ty.clone();
        for _ in 0..8 {
            if let TypeExpr::Named { ref name, ref args, .. } = cur {
                if let Some(a) = self.type_aliases.get(name) {
                    cur = taut_syntax::instantiate_alias_base(a, args);
                    continue;
                }
                if args.is_empty() && name == "Bool" {
                    return true;
                }
            }
            break;
        }
        false
    }

    fn expr_is_bool_like(&self, expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Bool(_) => true,
            ExprKind::Ident(v) => self.bools.contains_key(v),
            ExprKind::Unary { op: UnOp::Not, .. } => true,
            ExprKind::Binary { op, .. } => matches!(
                op,
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::And | BinOp::Or | BinOp::Implies
            ),
            _ => false,
        }
    }

    fn expr_is_float_like(&self, expr: &Expr, self_var: Option<&str>) -> bool {
        if self.expr_float_prec(expr, self_var).is_some() {
            return true;
        }
        match &expr.kind {
            ExprKind::Float(_) => true,
            ExprKind::Ident(v) => {
                let key = if v == "self" {
                    self_var.unwrap_or("self")
                } else {
                    v.as_str()
                };
                self.floats.contains_key(key)
                    || self.finite_floats.contains(key)
                    || self.float_precisions.contains_key(key)
            }
            ExprKind::Unary { op: UnOp::Neg, expr: inner } => self.expr_is_float_like(inner, self_var),
            ExprKind::Binary { op, left, right }
                if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div) =>
            {
                self.expr_is_float_like(left, self_var) || self.expr_is_float_like(right, self_var)
            }
            ExprKind::Cast { ty, .. } => self.resolve_base_scalar(ty).is_some_and(|k| k.is_float()),
            _ => false,
        }
    }

    pub fn resolve_pure_fn<'a>(
        &'a self,
        fname: &str,
        args: &[CallArg],
        self_var: Option<&str>,
    ) -> Option<&'a FnDecl> {
        if let Some(cands) = self.pure_fn_overloads.get(fname) {
            if cands.len() == 1 {
                return Some(&cands[0]);
            }
            let mut matched: Option<&FnDecl> = None;
            for c in cands {
                let Ok(slots) = resolve_call_args(&c.params, args, Span::default()) else {
                    continue;
                };
                let mut ok = true;
                for (p, s) in c.params.iter().zip(slots.iter()) {
                    if s.is_default {
                        continue;
                    }
                    let p_float = self.resolve_base_scalar(&p.ty).is_some_and(|k| k.is_float());
                    let p_int = self.resolve_base_scalar(&p.ty).is_some_and(|k| k.is_int());
                    let p_bool = self.is_bool_type(&p.ty);
                    let a_float = self.expr_is_float_like(&s.arg.value, self_var);
                    let a_bool = self.expr_is_bool_like(&s.arg.value);
                    let a_list = matches!(&s.arg.value.kind, ExprKind::List(_));
                    let a_str = matches!(&s.arg.value.kind, ExprKind::Str(_));
                    if p_float && (!a_float || a_bool || a_list || a_str) {
                        ok = false;
                        break;
                    }
                    if p_int && (a_float || a_bool || a_list || a_str) {
                        ok = false;
                        break;
                    }
                    if p_bool && !a_bool {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    if matched.is_some() {
                        return None;
                    }
                    matched = Some(c);
                }
            }
            return matched;
        }
        self.pure_fns.get(fname)
    }

    /// Centralized `@verify.opaque` body-visibility gate for ALL L0 body-inspecting paths
    /// (predicate unfolding, bitmask body inference, float body summaries, and CTFE).
    /// Returns `true` iff `f` is marked `@verify.opaque` and has NOT been revealed in this scope.
    pub fn is_fn_body_opaque_key(&self, lookup_key: &str, f: &FnDecl) -> bool {
        let has_opaque = f.attrs.iter().any(|a| {
            let n = a.name.as_str();
            n == "verify.opaque" || n == "opaque" || n.ends_with(".opaque")
        });
        has_opaque && !self.revealed_fns.contains(&f.name) && !self.revealed_fns.contains(lookup_key)
    }

    pub fn is_fn_body_opaque(&self, f: &FnDecl) -> bool {
        self.is_fn_body_opaque_key(&f.name, f)
    }

    /// Resolves a pure function ONLY when its body is visible in the current scope (not hidden by
    /// an unrevealed `@verify.opaque` attribute). Use this for any L0 pass that inspects `f.body`.
    pub fn resolve_visible_pure_fn<'a>(
        &'a self,
        fname: &str,
        args: &[CallArg],
        self_var: Option<&str>,
    ) -> Option<&'a FnDecl> {
        self.resolve_pure_fn(fname, args, self_var)
            .filter(|f| !self.is_fn_body_opaque_key(fname, f))
    }

    fn resolve_pure_fn_ctfe<'a>(&'a self, name: &str, vals: &[CtfeVal]) -> Option<&'a FnDecl> {
        if let Some(cands) = self.pure_fn_overloads.get(name) {
            let mut matched: Option<&FnDecl> = None;
            for f in cands {
                if !f.is_pure || f.params.len() != vals.len() {
                    continue;
                }
                let ok = f.params.iter().zip(vals.iter()).all(|(p, v)| match v {
                    CtfeVal::Int(_) => self.resolve_base_scalar(&p.ty).is_some_and(|k| k.is_int()),
                    CtfeVal::Bool(_) => self.is_bool_type(&p.ty),
                    CtfeVal::Unit => false,
                });
                if ok {
                    if matched.is_some() {
                        return None;
                    }
                    matched = Some(f);
                }
            }
            return matched.filter(|f| !self.is_fn_body_opaque_key(name, f));
        }
        self.pure_fns
            .get(name)
            .filter(|f| !self.is_fn_body_opaque_key(name, f))
    }

    /// Resolves the known integer `ScalarKind` (width & signedness) of `expr` for width-sensitive
    /// bitwise operators (`~`). Returns `None` (fail closed) whenever the width/signedness cannot
    /// be determined unambiguously.
    pub fn expr_int_scalar_kind(&self, expr: &Expr, self_var: Option<&str>) -> Option<ScalarKind> {
        match &expr.kind {
            ExprKind::Int(_) | ExprKind::UnitValue { .. } => Some(ScalarKind::I64),
            ExprKind::Cast { ty, .. } => self.resolve_base_scalar(ty).filter(|sk| sk.is_int()),
            ExprKind::Ident(s) => {
                let key = resolve_self(s, self_var);
                self.int_kinds.get(&key).copied()
            }
            ExprKind::Field { .. } | ExprKind::TupleIndex { .. } | ExprKind::Old(_) => {
                expr_var_name(expr, self_var).and_then(|k| self.int_kinds.get(&k).copied())
            }
            ExprKind::Unary {
                op: UnOp::Neg | UnOp::BitNot,
                expr: inner,
            } => self.expr_int_scalar_kind(inner, self_var),
            ExprKind::Binary { op, left, right } => match op {
                BinOp::Shl | BinOp::Shr => self.expr_int_scalar_kind(left, self_var),
                BinOp::Add
                | BinOp::Sub
                | BinOp::Mul
                | BinOp::Div
                | BinOp::Mod
                | BinOp::BitAnd
                | BinOp::BitOr
                | BinOp::BitXor => {
                    let lk = self.expr_int_scalar_kind(left, self_var);
                    let rk = self.expr_int_scalar_kind(right, self_var);
                    match (lk, rk) {
                        (Some(a), Some(b)) if a == b => Some(a),
                        (Some(a), Some(ScalarKind::I64)) if matches!(right.kind, ExprKind::Int(_)) => {
                            Some(a)
                        }
                        (Some(ScalarKind::I64), Some(b)) if matches!(left.kind, ExprKind::Int(_)) => {
                            Some(b)
                        }
                        _ => None,
                    }
                }
                _ => None,
            },
            ExprKind::Call { callee, args } => {
                if let ExprKind::Ident(fname) = &callee.kind {
                    if matches!(fname.as_str(), "len" | "bytes_len") {
                        return Some(ScalarKind::I64);
                    }
                    if let Some(fdecl) = self.resolve_pure_fn(fname, args, self_var) {
                        return fdecl
                            .ret_ty
                            .as_ref()
                            .and_then(|rt| self.resolve_base_scalar(rt))
                            .filter(|sk| sk.is_int());
                    }
                }
                if let ExprKind::Field { target, field } = &callee.kind {
                    if matches!(field.as_str(), "len" | "byte_len" | "size") && args.is_empty() {
                        return Some(ScalarKind::I64);
                    }
                    if (field == "raw" || field == "tag") && args.is_empty() {
                        return self.expr_int_scalar_kind(target, self_var);
                    }
                }
                None
            }
            ExprKind::Block(b) | ExprKind::Wrapping(b) | ExprKind::Unsafe(b)
                if !b.stmts.iter().any(|s| matches!(s, Stmt::Let { .. })) =>
            {
                b.tail
                    .as_deref()
                    .and_then(|t| self.expr_int_scalar_kind(t, self_var))
            }
            ExprKind::If {
                then_block,
                else_branch: Some(eb),
                ..
            } => {
                if then_block
                    .stmts
                    .iter()
                    .any(|s| matches!(s, Stmt::Let { .. }))
                {
                    return None;
                }
                let tk = then_block
                    .tail
                    .as_deref()
                    .and_then(|t| self.expr_int_scalar_kind(t, self_var))?;
                let ek = self.expr_int_scalar_kind(eb, self_var)?;
                if tk == ek { Some(tk) } else { None }
            }
            ExprKind::Match { arms, .. } if !arms.is_empty() => {
                let mut agreed: Option<ScalarKind> = None;
                for arm in arms {
                    let mut bound = BTreeSet::new();
                    for pat in &arm.patterns {
                        collect_pattern_bindings(pat, &mut bound);
                    }
                    if !bound.is_empty() {
                        return None;
                    }
                    let ak = self.expr_int_scalar_kind(&arm.body, self_var)?;
                    match agreed {
                        None => agreed = Some(ak),
                        Some(prev) if prev == ak => {}
                        Some(_) => return None,
                    }
                }
                agreed
            }
            _ => None,
        }
    }

    pub fn set_int(&mut self, name: impl Into<String>, val: AbsInt) {
        self.ints.insert(name.into(), val);
    }

    /// Soundly derives `(must_ones, possible_ones)` from a non-negative closed interval `[lo..=hi]`.
    pub fn interval_bit_mask(lo: u64, hi: u64) -> (u64, u64) {
        if lo > hi {
            return (0, u64::MAX);
        }
        let diff = lo ^ hi;
        let vary = if diff == 0 {
            0
        } else {
            u64::MAX >> diff.leading_zeros()
        };
        (lo & !vary, hi | vary)
    }

    pub(super) fn expr_mentions_var_matching(expr: &Expr, name: &str) -> bool {
        struct VarMention<'a> {
            name: &'a str,
            found: bool,
        }
        impl<'ast> AstVisitor<'ast> for VarMention<'_> {
            fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
            fn visit_pattern(&mut self, _: &'ast Pattern) {}
            fn visit_expr(&mut self, expr: &'ast Expr) {
                if self.found {
                    return;
                }
                if expr_var_name(expr, None).is_some_and(|v| key_matches_var(&v, self.name))
                    || matches!(&expr.kind, ExprKind::Ident(s) if key_matches_var(s, self.name))
                {
                    self.found = true;
                    return;
                }
                walk_expr(self, expr);
            }
        }
        let mut v = VarMention { name, found: false };
        v.visit_expr(expr);
        v.found
    }

    pub fn set_bit_mask(&mut self, name: impl Into<String>, must_ones: u64, possible_ones: u64) {
        if (must_ones & !possible_ones) != 0 {
            return;
        }
        let k = name.into();
        if let Some(&(em, ep)) = self.bit_masks.get(&k) {
            let nm = em | must_ones;
            let np = ep & possible_ones;
            if (nm & !np) == 0 {
                self.bit_masks.insert(k, (nm, np));
                return;
            }
        }
        self.bit_masks.insert(k, (must_ones, possible_ones));
    }

    /// Soundly evaluates `(must_ones, possible_ones)` for a non-negative 64-bit integer expression
    /// (`actual & !possible_ones == 0` and `actual & must_ones == must_ones`), returning `None`
    /// whenever the expression is not statically proved non-negative (`>= 0`) or might exceed `i64::MAX`.
    pub fn eval_bit_mask(&self, expr: &Expr, self_var: Option<&str>) -> Option<(u64, u64)> {
        self.eval_bit_mask_inner(expr, self_var, 0)
    }

    fn eval_bit_mask_inner(
        &self,
        expr: &Expr,
        self_var: Option<&str>,
        depth: usize,
    ) -> Option<(u64, u64)> {
        if depth > 24 {
            return None;
        }
        if let Some(v) = expr_var_name(expr, self_var) {
            let iv = self.get_int(&v).interval;
            let iv_mask = if iv.min >= 0 && iv.max >= iv.min && iv.max <= i64::MAX as i128 {
                Some(Self::interval_bit_mask(iv.min as u64, iv.max as u64))
            } else {
                None
            };
            return match (self.bit_masks.get(&v).copied(), iv_mask) {
                (Some((m1, p1)), Some((m2, p2))) => {
                    let m = m1 | m2;
                    let p = p1 & p2;
                    if (m & !p) == 0 {
                        Some((m, p))
                    } else {
                        Some((m2, p2))
                    }
                }
                (Some(mp), None) => Some(mp),
                (None, Some(mp)) => Some(mp),
                (None, None) => None,
            };
        }
        match &expr.kind {
            ExprKind::Int(n) => {
                if *n >= 0 {
                    let u = *n as u64;
                    Some((u, u))
                } else {
                    None
                }
            }
            ExprKind::Bool(b) => {
                let u = if *b { 1u64 } else { 0u64 };
                Some((u, u))
            }
            ExprKind::Unary { op: UnOp::Not, .. } => Some((0, 1)),
            ExprKind::Binary {
                op:
                    BinOp::Eq
                    | BinOp::Ne
                    | BinOp::Lt
                    | BinOp::Le
                    | BinOp::Gt
                    | BinOp::Ge
                    | BinOp::And
                    | BinOp::Or,
                ..
            } => Some((0, 1)),
            ExprKind::Cast {
                expr: inner,
                ty,
                mode,
            } => {
                let inner_mask = self.eval_bit_mask_inner(inner, self_var, depth + 1);
                if let Some(sk) = self.resolve_base_scalar(ty) {
                    if sk.is_int() {
                        if let (Some(lo), Some(hi)) = (sk.min_i128(), sk.max_i128()) {
                            if let Some((im, ip)) = inner_mask {
                                if (im as i128) >= lo && (ip as i128) <= hi && hi <= i64::MAX as i128 {
                                    return Some((im, ip));
                                }
                                // ONLY explicit wrapping casts truncate out-of-range values to low `w` bits.
                                if *mode == taut_syntax::CastMode::Wrapping
                                    && lo == 0
                                    && hi <= i64::MAX as i128
                                {
                                    let width_mask = hi as u64;
                                    return Some((im & width_mask, ip & width_mask));
                                }
                            }
                            if lo == 0 && hi <= i64::MAX as i128 {
                                return Some((0, hi as u64));
                            }
                            return None;
                        }
                        if *mode == taut_syntax::CastMode::Wrapping {
                            return None;
                        }
                    }
                } else if *mode == taut_syntax::CastMode::Wrapping {
                    return None;
                }
                inner_mask
            }
            ExprKind::Binary { op, left, right } => match op {
                BinOp::Shl => {
                    let k = self.eval_const_int(right, self_var)?;
                    let sk = self.expr_int_scalar_kind(left, self_var)?;
                    let bits = sk.bit_width();
                    if k < 0 || k >= i128::from(bits) || k > 62 {
                        return None;
                    }
                    let (lm, lp) = self.eval_bit_mask_inner(left, self_var, depth + 1)?;
                    let shift = k as u32;
                    // Reject if any possible 1-bit could shift into the operand's sign bit
                    // (for signed `bits`) or overflow bit `bits` / `i64::MAX` (for unsigned `bits`).
                    let non_sign_bits = if sk.is_unsigned() {
                        bits.min(63)
                    } else {
                        bits - 1
                    };
                    if shift >= non_sign_bits || (lp >> (non_sign_bits - shift)) != 0 {
                        return None;
                    }
                    Some((lm << shift, lp << shift))
                }
                BinOp::Shr => {
                    let k = self.eval_const_int(right, self_var)?;
                    let sk = self.expr_int_scalar_kind(left, self_var)?;
                    let bits = sk.bit_width();
                    if k < 0 || k >= i128::from(bits) || k > 63 {
                        return None;
                    }
                    let shift = k as u32;
                    let (lm, lp) = match self.eval_bit_mask_inner(left, self_var, depth + 1) {
                        Some(mask) => mask,
                        // Unsigned `UInt64 >> k` for `1 <= k < 64` always clears the top `k`
                        // bits (so `u >> k <= u64::MAX >> k <= i64::MAX`), even when `left`
                        // itself may exceed `i64::MAX`.
                        None if sk.is_unsigned() && shift >= 1 => {
                            let ty_max = sk.max_i128()?;
                            let iv = self.eval_abs_int(left, self_var).interval;
                            if iv.min >= 0 && iv.min <= iv.max && iv.max <= ty_max {
                                Self::interval_bit_mask(iv.min as u64, iv.max as u64)
                            } else {
                                (0u64, ty_max as u64)
                            }
                        }
                        None => return None,
                    };
                    let out_must = lm >> shift;
                    let out_poss = lp >> shift;
                    if out_poss > i64::MAX as u64 {
                        return None;
                    }
                    Some((out_must, out_poss))
                }
                BinOp::BitAnd => {
                    let l_mask = self.eval_bit_mask_inner(left, self_var, depth + 1);
                    let r_mask = self.eval_bit_mask_inner(right, self_var, depth + 1);
                    match (l_mask, r_mask) {
                        (Some((lm, lp)), Some((rm, rp))) => Some((lm & rm, lp & rp)),
                        // Even when one operand may be negative (arbitrary signed Int, e.g.
                        // `rel_insts & 524287`), masking with a non-negative mask (`<= i64::MAX`)
                        // clears sign bit 63 and soundly bounds all possible 1-bits by that mask.
                        (Some((_, lp)), None) if lp <= i64::MAX as u64 => Some((0, lp)),
                        (None, Some((_, rp))) if rp <= i64::MAX as u64 => Some((0, rp)),
                        _ => None,
                    }
                }
                BinOp::BitOr => {
                    let (lm, lp) = self.eval_bit_mask_inner(left, self_var, depth + 1)?;
                    let (rm, rp) = self.eval_bit_mask_inner(right, self_var, depth + 1)?;
                    let poss = lp | rp;
                    if poss > i64::MAX as u64 {
                        return None;
                    }
                    Some((lm | rm, poss))
                }
                BinOp::BitXor => {
                    let (lm, lp) = self.eval_bit_mask_inner(left, self_var, depth + 1)?;
                    let (rm, rp) = self.eval_bit_mask_inner(right, self_var, depth + 1)?;
                    let must = (lm & !rp) | (rm & !lp);
                    let poss = (lp & !rm) | (rp & !lm);
                    if poss > i64::MAX as u64 {
                        return None;
                    }
                    Some((must, poss))
                }
                _ => {
                    let iv = self.eval_abs_int(expr, self_var).interval;
                    if iv.min >= 0 && iv.max >= iv.min && iv.max <= i64::MAX as i128 {
                        Some(Self::interval_bit_mask(iv.min as u64, iv.max as u64))
                    } else {
                        None
                    }
                }
            },
            ExprKind::Wrapping(_) => None,
            ExprKind::Block(b) => {
                if b.stmts.is_empty() {
                    b.tail
                        .as_deref()
                        .and_then(|t| self.eval_bit_mask_inner(t, self_var, depth + 1))
                } else if depth < 2 {
                    self.eval_bit_mask_let_block(b, self_var, depth + 1)
                } else {
                    None
                }
            }
            ExprKind::If {
                then_block,
                else_branch: Some(eb),
                ..
            } if then_block.stmts.is_empty() => {
                let t_expr = then_block.tail.as_deref()?;
                let (m1, p1) = self.eval_bit_mask_inner(t_expr, self_var, depth + 1)?;
                let (m2, p2) = self.eval_bit_mask_inner(eb, self_var, depth + 1)?;
                let poss = p1 | p2;
                if poss > i64::MAX as u64 {
                    return None;
                }
                Some((m1 & m2, poss))
            }
            ExprKind::Match { arms, .. } if !arms.is_empty() => {
                let mut iter = arms.iter();
                let first = iter.next()?;
                let (mut must, mut poss) =
                    self.eval_bit_mask_inner(&first.body, self_var, depth + 1)?;
                for arm in iter {
                    let (m, p) = self.eval_bit_mask_inner(&arm.body, self_var, depth + 1)?;
                    must &= m;
                    poss |= p;
                }
                if poss > i64::MAX as u64 {
                    return None;
                }
                Some((must, poss))
            }
            ExprKind::Call { callee, args } if depth < 4 => {
                if let ExprKind::Ident(fname) = &callee.kind {
                    if let Some(fdecl) = self.resolve_visible_pure_fn(fname, args, self_var) {
                        if !self.rec_cycle_fns.contains(&fdecl.name)
                            && fdecl.body.stmts.is_empty()
                            && let Some(body_expr) = &fdecl.body.tail
                            && Self::is_bitwise_mask_expr(body_expr)
                            && let Ok(slots) = resolve_call_args(&fdecl.params, args, Span::default())
                        {
                            let mut next_cycle = self.rec_cycle_fns.clone();
                            next_cycle.insert(fdecl.name.clone());
                            let mut call_env = L0Env {
                                pure_fns: self.pure_fns.clone(),
                                pure_fn_overloads: self.pure_fn_overloads.clone(),
                                type_aliases: self.type_aliases.clone(),
                                overridden_distinct_ctors: self.overridden_distinct_ctors.clone(),
                                revealed_fns: self.revealed_fns.clone(),
                                rec_cycle_fns: next_cycle,
                                ..Default::default()
                            };
                            for (p, s) in fdecl.params.iter().zip(slots.iter()) {
                                let a_expr = &s.arg.value;
                                if let Some((am, ap)) = self.eval_bit_mask_inner(a_expr, self_var, depth + 1) {
                                    call_env.set_bit_mask(p.name.clone(), am, ap);
                                    let iv = if let Some(v) = expr_var_name(a_expr, self_var) {
                                        self.get_int(&v)
                                    } else {
                                        AbsInt::from_interval(Interval {
                                            min: am as i128,
                                            max: ap as i128,
                                        })
                                    };
                                    call_env.set_int(p.name.clone(), iv);
                                } else {
                                    call_env.set_int(p.name.clone(), self.eval_abs_int(a_expr, self_var));
                                }
                            }
                            if let Some(res_mask) = call_env.eval_bit_mask_inner(body_expr, None, depth + 1) {
                                return Some(res_mask);
                            }
                        }
                    }
                }
                let iv = self.eval_abs_int(expr, self_var).interval;
                if iv.min >= 0 && iv.max >= iv.min && iv.max <= i64::MAX as i128 {
                    Some(Self::interval_bit_mask(iv.min as u64, iv.max as u64))
                } else {
                    None
                }
            }
            _ => {
                let iv = self.eval_abs_int(expr, self_var).interval;
                if iv.min >= 0 && iv.max >= iv.min && iv.max <= i64::MAX as i128 {
                    Some(Self::interval_bit_mask(iv.min as u64, iv.max as u64))
                } else {
                    None
                }
            }
        }
    }

    fn is_bitwise_mask_expr(expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Int(_) | ExprKind::Ident(_) => true,
            ExprKind::Cast { expr: inner, .. } => Self::is_bitwise_mask_expr(inner),
            ExprKind::Binary { op, left, right } => {
                matches!(
                    op,
                    BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr
                ) && Self::is_bitwise_mask_expr(left)
                    && Self::is_bitwise_mask_expr(right)
            }
            ExprKind::Call { callee, args } => {
                matches!(&callee.kind, ExprKind::Ident(_))
                    && args.iter().all(|a| Self::is_bitwise_mask_expr(&a.value))
            }
            _ => false,
        }
    }

    pub fn record_product_lb(&mut self, var: String, a: String, b: String) {
        let entry = self.product_lbs.entry(var).or_default();
        if !entry.iter().any(|(x, y)| (x == &a && y == &b) || (x == &b && y == &a)) {
            entry.push((a, b));
        }
    }

    pub fn record_diff(&mut self, a: String, b: String, mut bound: i128) {
        if a == b {
            return;
        }
        if bound == 0 && self.has_diseq(&a, &b) {
            bound = -1;
        }
        self.diffs
            .entry((a, b))
            .and_modify(|cur| {
                if bound < *cur {
                    *cur = bound;
                }
            })
            .or_insert(bound);
    }

    /// Shortest-path difference-bound closure up to `max_hops` edges in `self.diffs`.
    /// Returns `(bound, edges)` proving `src - dst <= bound` where each edge `(u, v, d)` satisfies
    /// `u - v <= d` and the chain forms an exact Farkas witness from `src` to `dst`.
    pub fn diff_path_upper_bound(
        &self,
        src: &str,
        dst: &str,
        max_hops: usize,
    ) -> Option<(i128, Vec<(String, String, i128)>)> {
        if src == dst {
            return Some((0, Vec::new()));
        }
        if max_hops == 0 || self.diffs.is_empty() {
            return None;
        }
        if let Some(&d) = self.diffs.get(&(src.to_string(), dst.to_string())) {
            if max_hops == 1 {
                return Some((d, vec![(src.to_string(), dst.to_string(), d)]));
            }
        }
        // Bellman-Ford relaxation bounded by `max_hops` (deterministic over BTreeMap order).
        let mut best: BTreeMap<String, (i128, Vec<(String, String, i128)>)> = BTreeMap::new();
        best.insert(src.to_string(), (0, Vec::new()));
        for _ in 0..max_hops {
            let snapshot: Vec<(String, i128, Vec<(String, String, i128)>)> = best
                .iter()
                .map(|(k, (d, path))| (k.clone(), *d, path.clone()))
                .collect();
            let mut changed = false;
            for (u, dist_u, path_u) in snapshot {
                for ((ea, eb), &w) in &self.diffs {
                    if ea != &u {
                        continue;
                    }
                    // Prevent cyclic vertex reuse in witness chain.
                    if eb == src || path_u.iter().any(|(_, pv, _)| pv == eb) {
                        continue;
                    }
                    let Some(nd) = dist_u.checked_add(w) else {
                        continue;
                    };
                    let improve = best.get(eb).is_none_or(|(cur, _)| nd < *cur);
                    if improve {
                        let mut npath = path_u.clone();
                        npath.push((ea.clone(), eb.clone(), w));
                        best.insert(eb.clone(), (nd, npath));
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        best.remove(dst)
    }

    /// Decomposes an affine expression `v`, `v + c`, `c + v`, `v - c` (including nested constants)
    /// into `(v, offset)`.
    pub fn expr_var_offset(&self, expr: &Expr, self_var: Option<&str>) -> Option<(String, i128)> {
        if let Some(v) = expr_var_name(expr, self_var) {
            return Some((v, 0));
        }
        if let ExprKind::Binary { op, left, right } = &expr.kind {
            match op {
                BinOp::Add => {
                    if let (Some((v, c0)), Some(c)) = (
                        self.expr_var_offset(left, self_var),
                        self.eval_const_int(right, self_var),
                    ) {
                        return c0.checked_add(c).map(|s| (v, s));
                    }
                    if let (Some(c), Some((v, c0))) = (
                        self.eval_const_int(left, self_var),
                        self.expr_var_offset(right, self_var),
                    ) {
                        return c0.checked_add(c).map(|s| (v, s));
                    }
                }
                BinOp::Sub => {
                    if let (Some((v, c0)), Some(c)) = (
                        self.expr_var_offset(left, self_var),
                        self.eval_const_int(right, self_var),
                    ) {
                        return c0.checked_sub(c).map(|s| (v, s));
                    }
                }
                _ => {}
            }
        }
        None
    }

    /// Decomposes `a - b + c` (e.g. `hi - lo + 1`, `hi - lo`, `(hi + 1) - lo`) into `(a, b, c)`.
    fn expr_var_diff_offset(
        &self,
        expr: &Expr,
        self_var: Option<&str>,
    ) -> Option<(String, String, i128)> {
        match &expr.kind {
            ExprKind::Binary {
                op: BinOp::Sub,
                left,
                right,
            } => {
                if let (Some((a, ca)), Some((b, cb))) = (
                    self.expr_var_offset(left, self_var),
                    self.expr_var_offset(right, self_var),
                ) {
                    if a != b {
                        return ca.checked_sub(cb).map(|c| (a, b, c));
                    }
                }
                if let (Some((a, b, c0)), Some(c)) = (
                    self.expr_var_diff_offset(left, self_var),
                    self.eval_const_int(right, self_var),
                ) {
                    return c0.checked_sub(c).map(|s| (a, b, s));
                }
                None
            }
            ExprKind::Binary {
                op: BinOp::Add,
                left,
                right,
            } => {
                if let (Some((a, b, c0)), Some(c)) = (
                    self.expr_var_diff_offset(left, self_var),
                    self.eval_const_int(right, self_var),
                ) {
                    return c0.checked_add(c).map(|s| (a, b, s));
                }
                if let (Some(c), Some((a, b, c0))) = (
                    self.eval_const_int(left, self_var),
                    self.expr_var_diff_offset(right, self_var),
                ) {
                    return c0.checked_add(c).map(|s| (a, b, s));
                }
                None
            }
            _ => None,
        }
    }

    /// Propagates tightened interval bounds on `var` (where `var == a - b + c0`) back into `self.diffs`.
    fn propagate_diff_alias_bounds(&mut self, var: &str) {
        let Some((a, b, c0)) = self.diff_aliases.get(var).cloned() else {
            return;
        };
        let iv = self.get_int(var).interval;
        let lim = (i64::MAX as i128) / 2;
        if iv.min > -lim && iv.min <= lim {
            // a - b + c0 >= iv.min  ==>  b - a <= c0 - iv.min
            if let Some(d_ba) = c0.checked_sub(iv.min) {
                self.record_diff(b.clone(), a.clone(), d_ba);
            }
        }
        if iv.max < lim && iv.max >= -lim {
            // a - b + c0 <= iv.max  ==>  a - b <= iv.max - c0
            if let Some(d_ab) = iv.max.checked_sub(c0) {
                self.record_diff(a, b, d_ab);
            }
        }
    }

    fn unwrap_half_expr<'a>(&self, e: &'a Expr, self_var: Option<&str>) -> Option<&'a Expr> {
        match &e.kind {
            ExprKind::Binary {
                op: BinOp::Div,
                left,
                right,
            } if self.eval_const_int(right, self_var) == Some(2) => Some(left),
            ExprKind::Binary {
                op: BinOp::Shr,
                left,
                right,
            } if self.eval_const_int(right, self_var) == Some(1) => Some(left),
            _ => None,
        }
    }

    /// Recognizes binary-search midpoint expressions:
    /// `lo + (hi - lo) / 2`, `lo + ((hi - lo) >> 1)`, `(lo + hi) / 2`, `(lo + hi) >> 1`.
    fn match_midpoint_expr(&self, expr: &Expr, self_var: Option<&str>) -> Option<(String, String)> {
        // Form 1: `(lo + hi) / 2` or `(lo + hi) >> 1`
        if let Some(inner) = self.unwrap_half_expr(expr, self_var) {
            if let ExprKind::Binary {
                op: BinOp::Add,
                left,
                right,
            } = &inner.kind
            {
                if let (Some(a), Some(b)) = (
                    expr_var_name(left, self_var),
                    expr_var_name(right, self_var),
                ) {
                    if a != b {
                        return Some((a, b));
                    }
                }
            }
        }
        // Form 2: `lo + (hi - lo) / 2` or `(hi - lo) / 2 + lo`
        if let ExprKind::Binary {
            op: BinOp::Add,
            left,
            right,
        } = &expr.kind
        {
            for (base_e, half_e) in [(left, right), (right, left)] {
                if let (Some(lo), Some(inner)) = (
                    expr_var_name(base_e, self_var),
                    self.unwrap_half_expr(half_e, self_var),
                ) {
                    if let ExprKind::Binary {
                        op: BinOp::Sub,
                        left: hi_e,
                        right: lo_e2,
                    } = &inner.kind
                    {
                        if let (Some(hi), Some(lo2)) = (
                            expr_var_name(hi_e, self_var),
                            expr_var_name(lo_e2, self_var),
                        ) {
                            if lo == lo2 && lo != hi {
                                return Some((lo, hi));
                            }
                        }
                    }
                }
            }
        }
        None
    }

    fn var_lt(&self, a: &str, b: &str) -> bool {
        if let Some((d, _)) = self.diff_path_upper_bound(a, b, 4) {
            if d <= -1 {
                return true;
            }
        }
        let ai = self.get_int(a).interval;
        let bi = self.get_int(b).interval;
        ai.max < bi.min
    }

    fn var_non_neg(&self, v: &str) -> bool {
        self.get_int(v).interval.min >= 0
    }

    /// Proves `row * stride + col < bound` when `bound >= stride * height` (or `height * stride`)
    /// and `0 <= row < height && 0 <= col < stride`.
    fn try_prove_2d_index_lt(&self, left: &Expr, right: &Expr, self_var: Option<&str>) -> bool {
        // Decompose `left` as `(p1 * p2) + c` or `c + (p1 * p2)`
        let (mul_a, mul_b, add_c) = match &left.kind {
            ExprKind::Binary {
                op: BinOp::Add,
                left: l,
                right: r,
            } => {
                if let ExprKind::Binary {
                    op: BinOp::Mul,
                    left: ma,
                    right: mb,
                } = &l.kind
                {
                    (ma.as_ref(), mb.as_ref(), r.as_ref())
                } else if let ExprKind::Binary {
                    op: BinOp::Mul,
                    left: ma,
                    right: mb,
                } = &r.kind
                {
                    (ma.as_ref(), mb.as_ref(), l.as_ref())
                } else {
                    return false;
                }
            }
            _ => return false,
        };
        let (Some(a), Some(b), Some(c)) = (
            expr_var_name(mul_a, self_var),
            expr_var_name(mul_b, self_var),
            expr_var_name(add_c, self_var),
        ) else {
            return false;
        };
        if !self.var_non_neg(&a) || !self.var_non_neg(&b) || !self.var_non_neg(&c) {
            return false;
        }
        // Gather candidate `(d1, d2)` products such that `right >= d1 * d2`
        let mut candidates: Vec<(String, String)> = Vec::new();
        if let ExprKind::Binary {
            op: BinOp::Mul,
            left: ra,
            right: rb,
        } = &right.kind
        {
            if let (Some(x), Some(y)) =
                (expr_var_name(ra, self_var), expr_var_name(rb, self_var))
            {
                candidates.push((x, y));
            }
        }
        if let Some(rname) = expr_var_name(right, self_var) {
            if let Some(prods) = self.product_lbs.get(&rname) {
                candidates.extend(prods.iter().cloned());
            }
            // Also check vars `m` with `m <= rname` (diffs[(m, rname)] <= 0)
            for ((m, target), &d) in &self.diffs {
                if target == &rname && d <= 0 {
                    if let Some(prods) = self.product_lbs.get(m) {
                        candidates.extend(prods.iter().cloned());
                    }
                }
            }
        }
        for (d1, d2) in candidates {
            // Orientation 1: `stride` is `b`, `row` is `a`, `col` is `c` -> need `a < h && c < b`
            if b == d1 && self.var_lt(&a, &d2) && self.var_lt(&c, &b) {
                return true;
            }
            if b == d2 && self.var_lt(&a, &d1) && self.var_lt(&c, &b) {
                return true;
            }
            // Orientation 2: `stride` is `a`, `row` is `b`, `col` is `c` -> need `b < h && c < a`
            if a == d1 && self.var_lt(&b, &d2) && self.var_lt(&c, &a) {
                return true;
            }
            if a == d2 && self.var_lt(&b, &d1) && self.var_lt(&c, &a) {
                return true;
            }
        }
        false
    }

    pub fn get_int(&self, name: &str) -> AbsInt {
        let mut out = if let Some(v) = self.ints.get(name) {
            *v
        } else if name.starts_with("__len__") {
            AbsInt {
                interval: Interval {
                    min: 0,
                    max: i64::MAX as i128,
                },
                cong: Congruence::TOP,
                non_zero: false,
            }
        } else {
            AbsInt::unbounded()
        };
        // Sound by static type safety: a variable/field with known integer `ScalarKind` `sk`
        // ALWAYS holds a value within `[sk.min_i128(), sk.max_i128()]`, even if a preceding
        // expression (`List[Int]` index, loop/inout widening, etc.) stored `AbsInt::unbounded()`.
        // Variables NOT in `int_kinds` (unknown scalar width) remain strictly `AbsInt::unbounded()`.
        if let Some(&sk) = self.int_kinds.get(name)
            && let (Some(lo), Some(hi)) = (sk.min_i128(), sk.max_i128())
        {
            out = out.refine_interval(Interval { min: lo, max: hi });
        }
        out
    }

    pub fn set_float(&mut self, name: impl Into<String>, lo: f64, hi: f64) {
        if lo.is_finite() && hi.is_finite() && lo <= hi {
            let n = name.into();
            self.finite_floats.insert(n.clone());
            self.floats.insert(n, (lo, hi));
        }
    }

    /// Clears ALL dynamic value/relational L0 facts keyed by `name` (and dotted fields `name.*` /
    /// `__len__<name>*`) while preserving static scalar type annotations (`int_kinds` and
    /// `float_precisions`). Use for in-place mutation / widening (reassignment, loops, `inout`
    /// calls) where the variable's value changes but its static scalar type cannot change.
    pub fn widen_var_and_fields(&mut self, name: &str) {
        self.ints.retain(|k, _| !key_matches_var(k, name));
        self.bools.retain(|k, _| !key_matches_var(k, name));
        self.floats.retain(|k, _| !key_matches_var(k, name));
        self.finite_floats.retain(|k| !key_matches_var(k, name));
        self.non_nan_floats.retain(|k| !key_matches_var(k, name));
        self.nonzero_floats.retain(|k| !key_matches_var(k, name));
        self.bit_masks.retain(|k, _| !key_matches_var(k, name));
        self.bit_pack_bindings
            .retain(|k, spec| !key_matches_var(k, name) && !spec.mentions_var(name));
        self.bit_expr_aliases
            .retain(|k, e| !key_matches_var(k, name) && !Self::expr_mentions_var_matching(e, name));
        self.diffs
            .retain(|(a, b), _| !key_matches_var(a, name) && !key_matches_var(b, name));
        self.diseqs
            .retain(|(a, b)| !key_matches_var(a, name) && !key_matches_var(b, name));
        self.diff_aliases.retain(|k, (a, b, _)| {
            !key_matches_var(k, name) && !key_matches_var(a, name) && !key_matches_var(b, name)
        });
        self.eliminate_linear_var_matching(name);
        self.eliminate_linear_ineq_var_matching(name);
        self.invalidate_euf_var_matching(name);
        self.invalidate_disj_var_matching(name);
        self.product_lbs.retain(|k, pairs| {
            if key_matches_var(k, name) {
                return false;
            }
            pairs.retain(|(a, b)| !key_matches_var(a, name) && !key_matches_var(b, name));
            !pairs.is_empty()
        });
        self.elem_ints.retain(|k, _| !key_matches_var(k, name));
        self.bytestr_lits.retain(|k, _| !key_matches_var(k, name));
        self.fn_var_ret_tys.retain(|k, _| !key_matches_var(k, name));
        self.proved_calls
            .retain(|c| !proved_call_mentions_var(c, name));
        self.invalidate_bytes_for_var(name);
    }

    /// Removes L0 value facts keyed ONLY by exact `name` (leaving dotted sibling fields `name.*`
    /// intact while still preserving static scalar type annotations). Used when mutating a packed
    /// bitfield field `f.x = v` invalidates packed `f` without discarding sibling `f.y`.
    pub fn widen_exact_var(&mut self, name: &str) {
        self.ints.remove(name);
        self.bools.remove(name);
        self.floats.remove(name);
        self.finite_floats.remove(name);
        self.non_nan_floats.remove(name);
        self.nonzero_floats.remove(name);
        self.bit_masks.remove(name);
        self.bit_pack_bindings
            .retain(|k, spec| k != name && !spec.mentions_var(name));
        self.bit_expr_aliases
            .retain(|k, e| k != name && !Self::expr_mentions_var_matching(e, name));
        self.diffs.retain(|(a, b), _| a != name && b != name);
        self.diseqs.retain(|(a, b)| a != name && b != name);
        self.diff_aliases
            .retain(|k, (a, b, _)| k != name && a != name && b != name);
        self.eliminate_linear_exact_var(name);
        self.eliminate_linear_ineq_exact_var(name);
        self.invalidate_euf_exact_var(name);
        self.invalidate_disj_var_matching(name);
        self.product_lbs.retain(|k, pairs| {
            if k == name {
                return false;
            }
            pairs.retain(|(a, b)| a != name && b != name);
            !pairs.is_empty()
        });
        self.elem_ints.remove(name);
        self.bytestr_lits.remove(name);
        self.fn_var_ret_tys.remove(name);
        self.proved_calls
            .retain(|c| !proved_call_mentions_var(c, name));
        self.invalidate_bytes_for_var(name);
    }

    /// Removes ALL L0 facts keyed by `name` (including static `int_kinds` / `float_precisions`)
    /// as well as any dotted record field (`name.*`) or symbolic length (`__len__<name>*`).
    /// Must be called whenever a variable is shadowed (`let p = other`) or a fresh temp is reset.
    pub fn remove_var_and_fields(&mut self, name: &str) {
        self.widen_var_and_fields(name);
        self.float_precisions.retain(|k, _| !key_matches_var(k, name));
        self.int_kinds.retain(|k, _| !key_matches_var(k, name));
        self.non_reflexive_eq_vars.retain(|k| !key_matches_var(k, name));
    }

    /// Transfers all L0 facts keyed by `old_sym` (including `old_sym.*`, `__len__<old_sym>*`,
    /// `diffs`, `product_lbs`, `proved_calls`) to `new_sym`, merging with any existing facts on `new_sym`.
    pub fn rename_symbol(&mut self, old_sym: &str, new_sym: &str) {
        if old_sym == new_sym {
            return;
        }
        let int_moves: Vec<(String, String, AbsInt)> = self
            .ints
            .iter()
            .filter_map(|(k, &v)| rename_key_var(k, old_sym, new_sym).map(|nk| (k.clone(), nk, v)))
            .collect();
        for (ok, nk, v) in int_moves {
            self.ints.remove(&ok);
            if let Some(existing) = self.ints.get(&nk).copied() {
                let lo = existing.interval.min.max(v.interval.min);
                let hi = existing.interval.max.min(v.interval.max);
                let interval = if lo <= hi {
                    Interval { min: lo, max: hi }
                } else {
                    v.interval
                };
                let cong = if v.cong.modulus > existing.cong.modulus {
                    v.cong
                } else {
                    existing.cong
                };
                self.ints.insert(
                    nk,
                    AbsInt {
                        interval,
                        cong,
                        non_zero: existing.non_zero || v.non_zero || lo > 0 || hi < 0,
                    },
                );
            } else {
                self.ints.insert(nk, v);
            }
        }
        let bool_moves: Vec<(String, String, bool)> = self
            .bools
            .iter()
            .filter_map(|(k, &b)| rename_key_var(k, old_sym, new_sym).map(|nk| (k.clone(), nk, b)))
            .collect();
        for (ok, nk, b) in bool_moves {
            self.bools.remove(&ok);
            self.bools.entry(nk).or_insert(b);
        }
        let float_moves: Vec<(String, String, (f64, f64))> = self
            .floats
            .iter()
            .filter_map(|(k, &iv)| rename_key_var(k, old_sym, new_sym).map(|nk| (k.clone(), nk, iv)))
            .collect();
        for (ok, nk, (lo, hi)) in float_moves {
            self.floats.remove(&ok);
            if let Some(&(elo, ehi)) = self.floats.get(&nk) {
                let nlo = elo.max(lo);
                let nhi = ehi.min(hi);
                if !nlo.is_nan() && !nhi.is_nan() && nlo <= nhi {
                    self.floats.insert(nk, (nlo, nhi));
                }
            } else {
                self.floats.insert(nk, (lo, hi));
            }
        }
        let fin_moves: Vec<(String, String)> = self
            .finite_floats
            .iter()
            .filter_map(|k| rename_key_var(k, old_sym, new_sym).map(|nk| (k.clone(), nk)))
            .collect();
        for (ok, nk) in fin_moves {
            self.finite_floats.remove(&ok);
            self.finite_floats.insert(nk);
        }
        let nn_moves: Vec<(String, String)> = self.non_nan_floats.iter().filter_map(|k| rename_key_var(k, old_sym, new_sym).map(|nk| (k.clone(), nk))).collect();
        for (ok, nk) in nn_moves { self.non_nan_floats.remove(&ok); self.non_nan_floats.insert(nk); }
        let nreq_moves: Vec<(String, String)> = self.non_reflexive_eq_vars.iter().filter_map(|k| rename_key_var(k, old_sym, new_sym).map(|nk| (k.clone(), nk))).collect();
        for (ok, nk) in nreq_moves { self.non_reflexive_eq_vars.remove(&ok); self.non_reflexive_eq_vars.insert(nk); }
        let nz_moves: Vec<(String, String)> = self
            .nonzero_floats
            .iter()
            .filter_map(|k| rename_key_var(k, old_sym, new_sym).map(|nk| (k.clone(), nk)))
            .collect();
        for (ok, nk) in nz_moves {
            self.nonzero_floats.remove(&ok);
            self.nonzero_floats.insert(nk);
        }
        let prec_moves: Vec<(String, String, ScalarKind)> = self
            .float_precisions
            .iter()
            .filter_map(|(k, &sk)| rename_key_var(k, old_sym, new_sym).map(|nk| (k.clone(), nk, sk)))
            .collect();
        for (ok, nk, sk) in prec_moves {
            self.float_precisions.remove(&ok);
            self.float_precisions.entry(nk).or_insert(sk);
        }
        let int_kind_moves: Vec<(String, String, ScalarKind)> = self
            .int_kinds
            .iter()
            .filter_map(|(k, &sk)| rename_key_var(k, old_sym, new_sym).map(|nk| (k.clone(), nk, sk)))
            .collect();
        for (ok, nk, sk) in int_kind_moves {
            self.int_kinds.remove(&ok);
            self.int_kinds.entry(nk).or_insert(sk);
        }
        let mask_moves: Vec<(String, String, (u64, u64))> = self
            .bit_masks
            .iter()
            .filter_map(|(k, &mp)| rename_key_var(k, old_sym, new_sym).map(|nk| (k.clone(), nk, mp)))
            .collect();
        for (ok, nk, (m, p)) in mask_moves {
            self.bit_masks.remove(&ok);
            if let Some(&(em, ep)) = self.bit_masks.get(&nk) {
                let nm = em | m;
                let np = ep & p;
                if (nm & !np) == 0 {
                    self.bit_masks.insert(nk, (nm, np));
                }
            } else {
                self.bit_masks.insert(nk, (m, p));
            }
        }
        self.bit_pack_bindings
            .retain(|k, spec| !key_matches_var(k, old_sym) && !spec.mentions_var(old_sym));
        self.bit_expr_aliases.retain(|k, e| {
            !key_matches_var(k, old_sym) && !Self::expr_mentions_var_matching(e, old_sym)
        });
        let diff_moves: Vec<((String, String), (String, String), i128)> = self
            .diffs
            .iter()
            .filter_map(|((a, b), &c)| {
                let na = rename_key_var(a, old_sym, new_sym);
                let nb = rename_key_var(b, old_sym, new_sym);
                if na.is_some() || nb.is_some() {
                    Some((
                        (a.clone(), b.clone()),
                        (na.unwrap_or_else(|| a.clone()), nb.unwrap_or_else(|| b.clone())),
                        c,
                    ))
                } else {
                    None
                }
            })
            .collect();
        for (ok, nk, c) in diff_moves {
            self.diffs.remove(&ok);
            if nk.0 != nk.1 {
                self.diffs
                    .entry(nk)
                    .and_modify(|prev| *prev = (*prev).min(c))
                    .or_insert(c);
            }
        }
        let old_diseqs = std::mem::take(&mut self.diseqs);
        for (a, b) in old_diseqs {
            let na = rename_key_var(&a, old_sym, new_sym).unwrap_or(a);
            let nb = rename_key_var(&b, old_sym, new_sym).unwrap_or(b);
            let pair = if na <= nb { (na, nb) } else { (nb, na) };
            self.diseqs.insert(pair);
        }
        let old_aliases = std::mem::take(&mut self.diff_aliases);
        for (k, (a, b, c)) in old_aliases {
            let nk = rename_key_var(&k, old_sym, new_sym).unwrap_or(k);
            let na = rename_key_var(&a, old_sym, new_sym).unwrap_or(a);
            let nb = rename_key_var(&b, old_sym, new_sym).unwrap_or(b);
            if nk != na && nk != nb && na != nb {
                self.diff_aliases.insert(nk, (na, nb, c));
            }
        }
        let old_lin = std::mem::take(&mut self.linear_eqs);
        for (_, row) in old_lin {
            let mut nrow: BTreeMap<String, i128> = BTreeMap::new();
            let mut ok = true;
            for (k, c) in row {
                let nk = if k.is_empty() {
                    k
                } else {
                    rename_key_var(&k, old_sym, new_sym).unwrap_or(k)
                };
                let entry = nrow.entry(nk).or_insert(0);
                if let Some(s) = entry.checked_add(c) {
                    *entry = s;
                } else {
                    ok = false;
                    break;
                }
            }
            if ok {
                self.add_linear_eq(nrow);
            }
        }
        self.rename_linear_ineqs(old_sym, new_sym);
        self.rename_euf_eqs(old_sym, new_sym);
        self.invalidate_disj_var_matching(old_sym);
        let old_prods = std::mem::take(&mut self.product_lbs);
        for (k, pairs) in old_prods {
            let nk = rename_key_var(&k, old_sym, new_sym).unwrap_or(k);
            for (a, b) in pairs {
                let na = rename_key_var(&a, old_sym, new_sym).unwrap_or(a);
                let nb = rename_key_var(&b, old_sym, new_sym).unwrap_or(b);
                self.record_product_lb(nk.clone(), na, nb);
            }
        }
        let elem_moves: Vec<(String, String, AbsInt)> = self
            .elem_ints
            .iter()
            .filter_map(|(k, &v)| rename_key_var(k, old_sym, new_sym).map(|nk| (k.clone(), nk, v)))
            .collect();
        for (ok, nk, v) in elem_moves {
            self.elem_ints.remove(&ok);
            self.elem_ints.entry(nk).or_insert(v);
        }
        let bs_moves: Vec<(String, String, Vec<u8>)> = self
            .bytestr_lits
            .iter()
            .filter_map(|(k, v)| rename_key_var(k, old_sym, new_sym).map(|nk| (k.clone(), nk, v.clone())))
            .collect();
        for (ok, nk, v) in bs_moves {
            self.bytestr_lits.remove(&ok);
            self.bytestr_lits.entry(nk).or_insert(v);
        }
        let fn_moves: Vec<(String, String, TypeExpr)> = self
            .fn_var_ret_tys
            .iter()
            .filter_map(|(k, t)| rename_key_var(k, old_sym, new_sym).map(|nk| (k.clone(), nk, t.clone())))
            .collect();
        for (ok, nk, t) in fn_moves {
            self.fn_var_ret_tys.remove(&ok);
            self.fn_var_ret_tys.entry(nk).or_insert(t);
        }
        let call_moves: Vec<(String, String)> = self
            .proved_calls
            .iter()
            .filter_map(|c| rename_proved_call_var(c, old_sym, new_sym).map(|nc| (c.clone(), nc)))
            .collect();
        for (oc, nc) in call_moves {
            self.proved_calls.remove(&oc);
            self.proved_calls.insert(nc);
        }
        self.rename_bytes_symbol(old_sym, new_sym);
    }

    /// Assume a predicate holds (for parameter refinements, `requires`, `if` guards, `assert`).
    pub fn assume_expr(&mut self, expr: &Expr, self_var: Option<&str>) {
        match &expr.kind {
            ExprKind::Binary { op, left, right } => match op {
                BinOp::And => {
                    self.assume_expr(left, self_var);
                    self.assume_expr(right, self_var);
                }
                BinOp::Or => {
                    self.assume_disj_fact(left, right, self_var);
                }
                BinOp::Gt | BinOp::Ge | BinOp::Lt | BinOp::Le | BinOp::Eq | BinOp::Ne => {
                    self.assume_cmp(*op, left, right, self_var);
                }
                _ => {}
            },
            ExprKind::Ident(name) => {
                let key = resolve_self(name, self_var);
                self.bools.insert(key, true);
            }
            ExprKind::MatchPred { scrutinee, patterns } => {
                let mut hull_lo: Option<i128> = None;
                let mut hull_hi: Option<i128> = None;
                let mut all_int = !patterns.is_empty();
                for p in patterns {
                    match p {
                        Pattern::Int(v, _) => {
                            let vi = *v as i128;
                            hull_lo = Some(hull_lo.map_or(vi, |c| c.min(vi)));
                            hull_hi = Some(hull_hi.map_or(vi, |c| c.max(vi)));
                        }
                        Pattern::Range { start, end, inclusive, .. } => {
                            let lo = *start as i128;
                            let hi = if *inclusive { *end as i128 } else { (*end as i128) - 1 };
                            if lo <= hi {
                                hull_lo = Some(hull_lo.map_or(lo, |c| c.min(lo)));
                                hull_hi = Some(hull_hi.map_or(hi, |c| c.max(hi)));
                            }
                        }
                        _ => {
                            all_int = false;
                            break;
                        }
                    }
                }
                if all_int
                    && let (Some(lo), Some(hi)) = (hull_lo, hull_hi)
                    && let (Ok(lo64), Ok(hi64)) = (i64::try_from(lo), i64::try_from(hi))
                {
                    let sp = scrutinee.span;
                    self.assume_cmp(BinOp::Ge, scrutinee, &Expr::new(ExprKind::Int(lo64), sp), self_var);
                    self.assume_cmp(BinOp::Le, scrutinee, &Expr::new(ExprKind::Int(hi64), sp), self_var);
                }
            }
            ExprKind::Call { callee, args } => {
                self.assume_d80_float_call(callee, args, self_var, false);
                if let Some(ck) = canonical_pred_call(callee, args, self_var) {
                    self.proved_calls.insert(ck);
                }
                if let ExprKind::Ident(fname) = &callee.kind
                    && let Some((resolved_name, inlined)) =
                        self.try_unfold_pure_pred_call(fname, args, self_var)
                    && !self.rec_cycle_fns.contains(&resolved_name)
                {
                    let prev = self.rec_cycle_fns.insert(resolved_name.clone());
                    self.assume_expr(&inlined, None);
                    if prev {
                        self.rec_cycle_fns.remove(&resolved_name);
                    }
                }
            }
            ExprKind::Unary {
                op: UnOp::Not,
                expr: inner,
            } => match &inner.kind {
                ExprKind::Ident(name) => {
                    let key = resolve_self(name, self_var);
                    self.bools.insert(key, false);
                }
                ExprKind::Unary { op: UnOp::Not, expr: double } => self.assume_expr(double, self_var),
                ExprKind::Call { callee, args } => self.assume_d80_float_call(callee, args, self_var, true),
                ExprKind::Binary { op, left, right } => match op {
                    BinOp::Or => {
                        let nl = Expr {
                            kind: ExprKind::Unary {
                                op: UnOp::Not,
                                expr: left.clone(),
                            },
                            span: left.span,
                         id: Default::default() };
                        let nr = Expr {
                            kind: ExprKind::Unary {
                                op: UnOp::Not,
                                expr: right.clone(),
                            },
                            span: right.span,
                         id: Default::default() };
                        self.assume_expr(&nl, self_var);
                        self.assume_expr(&nr, self_var);
                    }
                    BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        // IEEE-754 soundness: `!(x < y)` implies `x >= y` ONLY for integers OR when
                        // BOTH floating-point operands are statically proved non-NaN (`is_finite`).
                        // Otherwise `NaN < y` is false (entering `else`) yet `NaN >= y` is ALSO false!
                        let is_float_ord = self.expr_is_float(left, self_var)
                            || self.expr_is_float(right, self_var);
                        if !is_float_ord
                            || (self.eval_is_finite(left, self_var)
                                && self.eval_is_finite(right, self_var))
                        {
                            let flipped = match op {
                                BinOp::Lt => BinOp::Ge,
                                BinOp::Le => BinOp::Gt,
                                BinOp::Gt => BinOp::Le,
                                BinOp::Ge => BinOp::Lt,
                                _ => unreachable!(),
                            };
                            self.assume_cmp(flipped, left, right, self_var);
                        }
                    }
                    BinOp::Eq => self.assume_cmp(BinOp::Ne, left, right, self_var),
                    BinOp::Ne => self.assume_cmp(BinOp::Eq, left, right, self_var),
                    _ => {}
                },
                _ => {}
            },
            _ => {}
        }
    }

    fn assume_cmp(&mut self, op: BinOp, left: &Expr, right: &Expr, self_var: Option<&str>) {
        let is_float_cmp =
            self.expr_is_float(left, self_var) || self.expr_is_float(right, self_var);
        if is_float_cmp {
            // For positive float comparisons (`a < b`, `a <= b`, `a > b`, `a >= b`, `a == b`),
            // neither operand can be `NaN` when the comparison holds, so relational ordering in
            // `self.diffs` is sound; skip integer-only `mod`/interval/product refinements.
            if matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Eq) {
                if let Some(a) = expr_var_name(left, self_var) { self.non_nan_floats.insert(a); }
                if let Some(b) = expr_var_name(right, self_var) { self.non_nan_floats.insert(b); }
            }
            if let (Some(a), Some(b)) = (
                expr_var_name(left, self_var),
                expr_var_name(right, self_var),
            ) {
                match op {
                    BinOp::Le => {
                        self.diffs.insert((a, b), 0);
                    }
                    BinOp::Lt => {
                        self.diffs.insert((a, b), -1);
                    }
                    BinOp::Ge => {
                        self.diffs.insert((b, a), 0);
                    }
                    BinOp::Gt => {
                        self.diffs.insert((b, a), -1);
                    }
                    BinOp::Eq => {
                        self.diffs.insert((a.clone(), b.clone()), 0);
                        self.diffs.insert((b, a), 0);
                    }
                    _ => {}
                }
            }
            return;
        }
        // Record exact affine integer equalities `lhs - rhs == 0` in the RREF linear basis
        // (proves conservation laws like `avail + reserved == total` & `old(...)` relations in L0).
        if op == BinOp::Eq {
            if let (Some(var), Some((m, p))) = (
                expr_var_name(left, self_var),
                self.eval_bit_mask(right, self_var),
            ) {
                self.set_bit_mask(var, m, p);
            } else if let (Some((m, p)), Some(var)) = (
                self.eval_bit_mask(left, self_var),
                expr_var_name(right, self_var),
            ) {
                self.set_bit_mask(var, m, p);
            }
            // Record non-overlapping bitfield packs (`packed == (hi << k) | lo`) and propagate
            // invertible unpacks (`hi == packed >> k`, `lo == packed & ((1 << k) - 1)`) into RREF!
            for (var_side, val_side) in [(left, right), (right, left)] {
                if let Some(var) = expr_var_name(var_side, self_var) {
                    if let Some(pack) = self.extract_bit_pack(val_side, self_var)
                        && !pack.mentions_var(&var)
                    {
                        self.bit_pack_bindings.insert(var.clone(), pack);
                    }
                    let is_bit_alias_rhs = match &val_side.kind {
                        ExprKind::Binary {
                            op: BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr,
                            ..
                        } => true,
                        ExprKind::Cast { mode, .. } => *mode != taut_syntax::CastMode::Wrapping,
                        _ => false,
                    };
                    if is_bit_alias_rhs && !Self::expr_mentions_var_matching(val_side, &var)
                    {
                        self.bit_expr_aliases.insert(var.clone(), val_side.clone());
                    }
                    if let Some(unpacked) = self.simplify_bit_unpack(val_side, self_var) {
                        let u_abs = self.eval_abs_int(&unpacked, self_var);
                        let cur = self.get_int(&var);
                        self.set_int(
                            var.clone(),
                            AbsInt {
                                interval: cur.interval.intersect(u_abs.interval),
                                cong: cur.cong.meet(u_abs.cong),
                                non_zero: cur.non_zero || u_abs.non_zero,
                            },
                        );
                        if let Some((um, up)) = self.eval_bit_mask(&unpacked, self_var) {
                            self.set_bit_mask(var.clone(), um, up);
                        }
                        if let (Some(lf), Some(rf)) = (
                            Self::extract_linear_form(var_side, self_var),
                            Self::extract_linear_form(&unpacked, self_var),
                        ) && let Some(diff) = Self::sub_linear_forms(&lf, &rf)
                        {
                            self.add_linear_eq(diff);
                        }
                    }
                }
            }
            if let (Some(lf), Some(rf)) = (
                Self::extract_linear_form(left, self_var),
                Self::extract_linear_form(right, self_var),
            ) {
                if let Some(diff) = Self::sub_linear_forms(&lf, &rf) {
                    self.add_linear_eq(diff);
                }
            }
            if let (Some(lt), Some(rt)) = (
                self.expr_to_euf_term_str(left, self_var, 0),
                self.expr_to_euf_term_str(right, self_var, 0),
            ) {
                self.record_euf_eq(lt, rt);
            }
            // Propagate 2D row-major index bounds through `let idx = r * cols + j` aliases!
            if !self.product_lbs.is_empty() {
                for (var_side, val_side) in [(left, right), (right, left)] {
                    if let Some(var) = expr_var_name(var_side, self_var) {
                        let prod_keys: Vec<String> = self.product_lbs.keys().cloned().collect();
                        for pk in prod_keys {
                            let pk_e = Expr::new(ExprKind::Ident(pk.clone()), val_side.span);
                            if self.try_prove_2d_index_lt_affine(val_side, &pk_e, self_var) {
                                self.record_diff(var.clone(), pk, -1);
                            }
                        }
                    }
                }
            }
        }
        self.assume_linear_ineq_cmp(op, left, right, self_var);
        // Pattern: `x % m == r` or `x % 2 != 0`
        if let ExprKind::Binary {
            op: BinOp::Mod,
            left: mod_lhs,
            right: mod_rhs,
        } = &left.kind
        {
            if let (Some(var), Some(m), Some(r)) = (
                expr_var_name(mod_lhs, self_var),
                self.eval_const_int(mod_rhs, self_var),
                self.eval_const_int(right, self_var),
            ) {
                if op == BinOp::Eq && m > 0 {
                    if r > -m && r < m {
                        let mut cur = self.get_int(&var).refine_cong(Congruence::new(m, r));
                        if r > 0 {
                            cur = cur.refine_interval(Interval {
                                min: r,
                                max: cur.interval.max,
                            });
                        } else if r < 0 {
                            cur = cur.refine_interval(Interval {
                                min: cur.interval.min,
                                max: r,
                            });
                        }
                        self.set_int(var, cur);
                    }
                    return;
                }
                if op == BinOp::Ne && m == 2 && r == 0 {
                    let cur = self.get_int(&var);
                    self.set_int(var, cur.refine_cong(Congruence::new(2, 1)));
                    return;
                }
                if op == BinOp::Ne && m == 2 && r == 1 {
                    let cur = self.get_int(&var);
                    if cur.interval.min >= 0 {
                        self.set_int(var, cur.refine_cong(Congruence::new(2, 0)));
                    }
                    return;
                }
            }
        }

        // Pattern: `var <op> const` or `const <op> var`
        if let (Some(var), Some(c)) = (
            expr_var_name(left, self_var),
            self.eval_const_int(right, self_var),
        ) {
            let mut cur = self.get_int(&var);
            match op {
                BinOp::Gt => {
                    if let Some(c1) = c.checked_add(1).filter(|&v| v < i128::MAX) {
                        cur = cur.refine_interval(Interval { min: c1, max: cur.interval.max });
                    }
                }
                BinOp::Ge => cur = cur.refine_interval(Interval { min: c, max: cur.interval.max }),
                BinOp::Lt => {
                    if let Some(c1) = c.checked_sub(1).filter(|&v| v > i128::MIN) {
                        cur = cur.refine_interval(Interval { min: cur.interval.min, max: c1 });
                    }
                }
                BinOp::Le => cur = cur.refine_interval(Interval { min: cur.interval.min, max: c }),
                BinOp::Eq => cur = cur.refine_interval(Interval::exact(c)),
                BinOp::Ne => {
                    if c == 0 {
                        cur.non_zero = true;
                    }
                    if cur.interval.min == c && c < cur.interval.max {
                        if let Some(c1) = c.checked_add(1).filter(|&v| v < i128::MAX) {
                            cur = cur.refine_interval(Interval {
                                min: c1,
                                max: cur.interval.max,
                            });
                        }
                    } else if cur.interval.max == c && c > cur.interval.min {
                        if let Some(c1) = c.checked_sub(1).filter(|&v| v > i128::MIN) {
                            cur = cur.refine_interval(Interval {
                                min: cur.interval.min,
                                max: c1,
                            });
                        }
                    }
                }
                _ => {}
            }
            self.set_int(var.clone(), cur);
            self.propagate_diff_alias_bounds(&var);
            return;
        }
        if let (Some(c), Some(var)) = (
            self.eval_const_int(left, self_var),
            expr_var_name(right, self_var),
        ) {
            let flipped = match op {
                BinOp::Gt => BinOp::Lt,
                BinOp::Ge => BinOp::Le,
                BinOp::Lt => BinOp::Gt,
                BinOp::Le => BinOp::Ge,
                other => other,
            };
            self.assume_cmp(flipped, right, left, self_var);
            let _ = (c, var);
            return;
        }

        // Difference bound: `a + ca <op> b + cb` (subsumes `a <= b`, `a < b`, `i == len(xs) - 1`, `j == len(xs)`)
        if let (Some((a, ca)), Some((b, cb))) = (
            self.expr_var_offset(left, self_var),
            self.expr_var_offset(right, self_var),
        ) {
            if a != b {
                match op {
                    BinOp::Le => {
                        if let Some(d) = cb.checked_sub(ca) {
                            self.record_diff(a, b, d);
                        }
                    }
                    BinOp::Lt => {
                        if let Some(d) = cb.checked_sub(ca).and_then(|v| v.checked_sub(1)) {
                            self.record_diff(a, b, d);
                        }
                    }
                    BinOp::Ge => {
                        if let Some(d) = ca.checked_sub(cb) {
                            self.record_diff(b, a, d);
                        }
                    }
                    BinOp::Gt => {
                        if let Some(d) = ca.checked_sub(cb).and_then(|v| v.checked_sub(1)) {
                            self.record_diff(b, a, d);
                        }
                    }
                    BinOp::Eq => {
                        if let Some(d1) = cb.checked_sub(ca) {
                            self.record_diff(a.clone(), b.clone(), d1);
                        }
                        if let Some(d2) = ca.checked_sub(cb) {
                            self.record_diff(b, a, d2);
                        }
                    }
                    BinOp::Ne => {
                        if ca == cb {
                            self.record_diseq(a, b);
                        }
                    }
                    _ => {}
                }
            } else if op == BinOp::Ne && ca == cb {
                self.record_diseq(a, b);
            }
        }

        // Linear difference alias (`let m = hi - lo + 1`) and binary-search midpoint (`let mid = lo + (hi - lo) / 2`)
        if op == BinOp::Eq {
            if let Some(var) = expr_var_name(left, self_var) {
                if let Some((a, b, c0)) = self.expr_var_diff_offset(right, self_var) {
                    if var != a && var != b && a != b {
                        self.diff_aliases.insert(var.clone(), (a.clone(), b.clone(), c0));
                        let mut cur = self.get_int(&var);
                        if let Some((d_ba, _)) = self.diff_path_upper_bound(&b, &a, 3) {
                            // b - a <= d_ba  ==>  a - b >= -d_ba  ==>  var >= c0 - d_ba
                            if let Some(lo_b) = c0.checked_sub(d_ba) {
                                cur = cur.refine_interval(Interval {
                                    min: lo_b,
                                    max: cur.interval.max,
                                });
                            }
                        }
                        if let Some((d_ab, _)) = self.diff_path_upper_bound(&a, &b, 3) {
                            // a - b <= d_ab  ==>  var <= d_ab + c0
                            if let Some(hi_b) = d_ab.checked_add(c0) {
                                cur = cur.refine_interval(Interval {
                                    min: cur.interval.min,
                                    max: hi_b,
                                });
                            }
                        }
                        self.set_int(var.clone(), cur);
                        self.propagate_diff_alias_bounds(&var);
                    }
                } else if let Some((a, b)) = self.match_midpoint_expr(right, self_var) {
                    // Determine ordered `(lo, hi)` pair with `lo >= 0` and `lo <= hi` (or `lo < hi`).
                    let pair = if self.get_int(&a).interval.min >= 0 {
                        if let Some((d, _)) = self.diff_path_upper_bound(&a, &b, 3) {
                            if d <= 0 { Some((a.clone(), b.clone(), d)) } else { None }
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                    .or_else(|| {
                        if self.get_int(&b).interval.min >= 0 {
                            if let Some((d, _)) = self.diff_path_upper_bound(&b, &a, 3) {
                                if d <= 0 { Some((b.clone(), a.clone(), d)) } else { None }
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    });
                    if let Some((lo, hi, d_lo_hi)) = pair {
                        if var != lo && var != hi {
                            self.record_diff(lo.clone(), var.clone(), 0); // lo <= mid
                            if d_lo_hi <= -1 {
                                self.record_diff(var.clone(), hi.clone(), -1); // mid < hi
                            } else {
                                self.record_diff(var.clone(), hi.clone(), 0); // mid <= hi
                            }
                            let lo_min = self.get_int(&lo).interval.min;
                            let hi_max = self.get_int(&hi).interval.max;
                            let max_bound = if d_lo_hi <= -1 && hi_max != i128::MAX {
                                hi_max.checked_sub(1).filter(|&v| v > i128::MIN).unwrap_or(hi_max)
                            } else {
                                hi_max
                            };
                            let cur = self.get_int(&var).refine_interval(Interval {
                                min: lo_min,
                                max: max_bound,
                            });
                            self.set_int(var, cur);
                        }
                    }
                }
            }
        }

        // Symbolic product lower bounds: `var == a * b` / `var >= a * b` (and flipped `a * b == var` / `a * b <= var`)
        if matches!(op, BinOp::Eq | BinOp::Ge) {
            if let Some(lhs_v) = expr_var_name(left, self_var) {
                if let ExprKind::Binary {
                    op: BinOp::Mul,
                    left: m1,
                    right: m2,
                } = &right.kind
                {
                    if let (Some(a), Some(b)) =
                        (expr_var_name(m1, self_var), expr_var_name(m2, self_var))
                    {
                        self.record_product_lb(lhs_v, a, b);
                    }
                }
            }
        }
        if matches!(op, BinOp::Eq | BinOp::Le) {
            if let Some(rhs_v) = expr_var_name(right, self_var) {
                if let ExprKind::Binary {
                    op: BinOp::Mul,
                    left: m1,
                    right: m2,
                } = &left.kind
                {
                    if let (Some(a), Some(b)) =
                        (expr_var_name(m1, self_var), expr_var_name(m2, self_var))
                    {
                        self.record_product_lb(rhs_v, a, b);
                    }
                }
            }
        }

        // Bidirectional relational interval refinement: refines BOTH `left` and `right`
        // (including affine offsets `a + c <op> b + d` and `a == b` congruence/non-zero/bitmask propagation).
        self.refine_both_sides_cmp(op, left, right, self_var);
    }

}

fn canonical_pred_call(callee: &Expr, args: &[CallArg], self_var: Option<&str>) -> Option<String> {
    let ExprKind::Ident(fname) = &callee.kind else {
        return None;
    };
    if args.iter().any(|a| a.name.is_some()) {
        return None;
    }
    let mut parts = Vec::with_capacity(args.len());
    for a in args {
        if let Some(v) = expr_var_name(&a.value, self_var) {
            parts.push(v);
        } else if let ExprKind::Int(n) = &a.value.kind {
            parts.push(n.to_string());
        } else {
            return None;
        }
    }
    Some(format!("{}({})", fname, parts.join(",")))
}

fn resolve_self(name: &str, self_var: Option<&str>) -> String {
    if name == "self" {
        self_var.unwrap_or("self").to_string()
    } else {
        name.to_string()
    }
}

pub fn expr_var_name(expr: &Expr, self_var: Option<&str>) -> Option<String> {
    match &expr.kind {
        ExprKind::Ident(s) => Some(resolve_self(s, self_var)),
        ExprKind::Field { target, field } => {
            let base = expr_var_name(target, self_var)?;
            Some(format!("{}.{}", base, field))
        }
        ExprKind::TupleIndex { target, index } => {
            let base = expr_var_name(target, self_var)?;
            Some(format!("{}.{}", base, index))
        }
        ExprKind::Old(inner) => {
            let base = expr_var_name(inner, self_var)?;
            if let Some(rest) = base.strip_prefix("__len__") {
                Some(format!("__len__old__{}", rest))
            } else if let Some(rest) = base.strip_prefix("__arr__") {
                Some(format!("__arr__old__{}", rest))
            } else if base.starts_with("old__") {
                Some(base)
            } else {
                Some(format!("old__{}", base.replace('.', "__")))
            }
        }
        ExprKind::Call { callee, args }
            if matches!(&callee.kind, ExprKind::Ident(s) if s == "len" || s == "bytes_len")
                && args.len() == 1 =>
        {
            let target = bytes_length_preserving_root(&args[0].value, self_var)?;
            Some(format!("__len__{}", target.replace('.', "__")))
        }
        ExprKind::Call { callee, args } if args.is_empty() => {
            if let ExprKind::Field { target, field } = &callee.kind {
                if field == "raw" || field == "tag" {
                    return expr_var_name(target, self_var);
                }
                if matches!(field.as_str(), "len" | "byte_len") {
                    let t = bytes_length_preserving_root(target, self_var)?;
                    return Some(format!("__len__{}", t.replace('.', "__")));
                }
                if matches!(field.as_str(), "min_value" | "max_value")
                    && let ExprKind::Ident(tname) = &target.kind
                    && crate::IntRangeDomain::from_scalar_name(
                        tname,
                        crate::IntRangeDomain::VALUE_PTR_WIDTH_BITS,
                    )
                    .is_none()
                {
                    return Some(format!("__taut_{}__{}", field, tname));
                }
            }
            None
        }
        _ => None,
    }
}

