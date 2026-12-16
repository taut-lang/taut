//! Sound `L0Fast` abstract domain for `Bytes` endian read/write algebraic axioms.
//!
//! Discharges in O(1) without Z3:
//! 1. Roundtrip: `bytes_read_u{16,32,64}_{le,be}(bytes_write_u{16,32,64}_{le,be}(b, off, x), off) == (x & mask)`
//!    (and `== x` when `0 <= x <= mask` is statically proved, and imperative OOP `b.write_*` / `b.read_*`),
//!    STRICTLY gated on statically proving `0 <= off && off + width <= len(b)` (fail-closed otherwise).
//! 2. Length preservation: `len(bytes_write_*(b, off, x)) == len(b)` / `bytes_len(...) == bytes_len(b)`.
//! 3. Disjoint-offset frame preservation:
//!    `off2 + w2 <= off1 || off1 + w1 <= off2 => read_w2(write_w1(b, off1, x), off2) == read_w2(b, off2)`.

use super::*;

/// Recorded verified in-bounds endian write on a `Bytes` binding.
#[derive(Debug, Clone)]
pub struct BytesWriteEntry {
    pub off: Expr,
    pub width: usize,
    pub is_le: bool,
    pub val: Expr,
    pub val_abs: AbsInt,
}

/// Bitmask for a `Bytes` write/read width (`1`, `2`, `4`, or `8` bytes).
pub(crate) fn bytes_width_mask_u64(width: usize) -> u64 {
    match width {
        1 => 0xff,
        2 => 0xffff,
        4 => 0xffff_ffff,
        8 => u64::MAX,
        _ => 0,
    }
}

/// Parse a `Bytes` endian read call (both `bytes_read_u*` builtin and `b.read_u*` OOP method).
/// Returns `(target_bytes_expr, offset_expr, width_bytes, is_le)`.
pub fn parse_bytes_read_call(expr: &Expr) -> Option<(&Expr, &Expr, usize, bool)> {
    let ExprKind::Call { callee, args } = &expr.kind else {
        return None;
    };
    match &callee.kind {
        ExprKind::Ident(fname) if args.len() == 2 => {
            let (w, le) = parse_bytes_read_op_name(fname)?;
            Some((&args[0].value, &args[1].value, w, le))
        }
        ExprKind::Field { target, field } if args.len() == 1 => {
            let (w, le) = parse_bytes_read_op_name(field)?;
            Some((target.as_ref(), &args[0].value, w, le))
        }
        _ => None,
    }
}

/// Parse a functional `Bytes` endian write call (`bytes_write_u*(b, off, val)` or `bytes_set(b, idx, val)`).
/// Returns `(target_bytes_expr, offset_expr, value_expr, width_bytes, is_le)`.
pub fn parse_bytes_write_call(expr: &Expr) -> Option<(&Expr, &Expr, &Expr, usize, bool)> {
    let ExprKind::Call { callee, args } = &expr.kind else {
        return None;
    };
    let ExprKind::Ident(fname) = &callee.kind else {
        return None;
    };
    if args.len() != 3 {
        return None;
    }
    let (w, le) = parse_bytes_write_op_name(fname)?;
    Some((&args[0].value, &args[1].value, &args[2].value, w, le))
}

pub fn parse_bytes_read_op_name(name: &str) -> Option<(usize, bool)> {
    match name {
        "read_u16_le" | "bytes_read_u16_le" => Some((2, true)),
        "read_u16_be" | "bytes_read_u16_be" => Some((2, false)),
        "read_u32_le" | "bytes_read_u32_le" => Some((4, true)),
        "read_u32_be" | "bytes_read_u32_be" => Some((4, false)),
        "read_u64_le" | "bytes_read_u64_le" => Some((8, true)),
        "read_u64_be" | "bytes_read_u64_be" => Some((8, false)),
        _ => None,
    }
}

pub fn parse_bytes_write_op_name(name: &str) -> Option<(usize, bool)> {
    match name {
        "write_u16_le" | "bytes_write_u16_le" | "__smt_bytes_write_u16_le" => Some((2, true)),
        "write_u16_be" | "bytes_write_u16_be" | "__smt_bytes_write_u16_be" => Some((2, false)),
        "write_u32_le" | "bytes_write_u32_le" | "__smt_bytes_write_u32_le" => Some((4, true)),
        "write_u32_be" | "bytes_write_u32_be" | "__smt_bytes_write_u32_be" => Some((4, false)),
        "write_u64_le" | "bytes_write_u64_le" | "__smt_bytes_write_u64_le" => Some((8, true)),
        "write_u64_be" | "bytes_write_u64_be" | "__smt_bytes_write_u64_be" => Some((8, false)),
        "bytes_set" | "__smt_bytes_set_guarded" => Some((1, true)),
        _ => None,
    }
}

/// Peels any chain of length-preserving `Bytes` writes (`bytes_write_u*` / `bytes_set`) down to
/// the underlying root `Bytes` variable path so `len(bytes_write_*(b, ...))` resolves directly to
/// `__len__<b>` in `L0Fast`.
pub fn bytes_length_preserving_root(expr: &Expr, self_var: Option<&str>) -> Option<String> {
    let mut cur = expr;
    for _ in 0..16 {
        if let Some((inner, _, _, _, _)) = parse_bytes_write_call(cur) {
            cur = inner;
            continue;
        }
        return expr_var_name(cur, self_var);
    }
    None
}

/// Returns `true` if `expr` (after stripping lossless integer widening casts like `as Int`)
/// is a `Bytes` endian read call (`bytes_read_u*` or `b.read_u*`).
pub fn is_bytes_read_expr(expr: &Expr) -> bool {
    parse_bytes_read_call(strip_lossless_int_casts(expr)).is_some()
}

fn strip_lossless_int_casts(expr: &Expr) -> &Expr {
    let mut cur = expr;
    loop {
        match &cur.kind {
            ExprKind::Cast {
                expr: inner,
                ty,
                mode,
            } if *mode != taut_syntax::CastMode::Wrapping => {
                let is_int_cast = matches!(
                    ty,
                    TypeExpr::Named { name, args, .. }
                        if args.is_empty()
                            && matches!(
                                name.as_str(),
                                "Int" | "Int64" | "UInt64" | "USize" | "ISize"
                            )
                );
                if is_int_cast {
                    cur = inner;
                    continue;
                }
                return cur;
            }
            _ => return cur,
        }
    }
}

/// Extracts an exact non-negative unsigned bitmask literal `u64` from an expression,
/// handling both plain `ExprKind::Int(m)` and unsigned-suffixed casts `0xffffffffu32` / `0xffffffffffffffffu64`.
fn extract_unsigned_mask_u64(expr: &Expr) -> Option<u64> {
    match &expr.kind {
        ExprKind::Int(m) if *m >= 0 => Some(*m as u64),
        ExprKind::Cast { expr: inner, ty, .. } => {
            if let ExprKind::Int(m) = inner.kind
                && let TypeExpr::Named { name, args, .. } = ty
                && args.is_empty()
            {
                return match name.as_str() {
                    "UInt8" => Some((m as u8) as u64),
                    "UInt16" => Some((m as u16) as u64),
                    "UInt32" => Some((m as u32) as u64),
                    "UInt64" | "USize" => Some(m as u64),
                    "Int" | "Int64" if m >= 0 => Some(m as u64),
                    _ => None,
                };
            }
            None
        }
        _ => None,
    }
}

fn expr_mentions_any_var_matching(expr: &Expr, name: &str) -> bool {
    L0Env::expr_mentions_var_matching(expr, name)
}

fn expr_syntactically_eq_mod_casts(a: &Expr, b: &Expr, self_var: Option<&str>) -> bool {
    let a = strip_lossless_int_casts(a);
    let b = strip_lossless_int_casts(b);
    match (&a.kind, &b.kind) {
        (ExprKind::Int(x), ExprKind::Int(y)) => x == y,
        (ExprKind::Ident(x), ExprKind::Ident(y)) => {
            resolve_self(x, self_var) == resolve_self(y, self_var)
        }
        (
            ExprKind::Field {
                target: ta,
                field: fa,
            },
            ExprKind::Field {
                target: tb,
                field: fb,
            },
        ) => fa == fb && expr_syntactically_eq_mod_casts(ta, tb, self_var),
        (
            ExprKind::Binary {
                op: oa,
                left: la,
                right: ra,
            },
            ExprKind::Binary {
                op: ob,
                left: lb,
                right: rb,
            },
        ) => {
            oa == ob
                && expr_syntactically_eq_mod_casts(la, lb, self_var)
                && expr_syntactically_eq_mod_casts(ra, rb, self_var)
        }
        (
            ExprKind::Unary {
                op: oa,
                expr: ea,
            },
            ExprKind::Unary {
                op: ob,
                expr: eb,
            },
        ) => oa == ob && expr_syntactically_eq_mod_casts(ea, eb, self_var),
        _ => false,
    }
}

impl L0Env {
    /// Soundly checks whether `[off, off + width)` is provably within `[0, len(flat_target)]`.
    pub fn prove_bytes_range_in_bounds(
        &self,
        flat_target: &str,
        off: &Expr,
        width: usize,
        self_var: Option<&str>,
    ) -> bool {
        let len_key = format!("__len__{}", flat_target.replace('.', "__"));
        let off_abs = self.eval_abs_int(off, self_var);
        if off_abs.interval.min < 0 {
            // Try difference-bound lower bound check (`off >= 0`)
            if let Some((ov, oc)) = self.expr_var_offset(off, self_var) {
                let mut lb_ok = false;
                for (base, base_abs) in &self.ints {
                    if base_abs.interval.min >= 0
                        && let Some((d, _)) = self.diff_path_upper_bound(base, &ov, 4)
                        && base_abs
                            .interval
                            .min
                            .checked_sub(d)
                            .and_then(|v| v.checked_add(oc))
                            .is_some_and(|lb| lb >= 0)
                    {
                        lb_ok = true;
                        break;
                    }
                }
                if !lb_ok {
                    return false;
                }
            } else {
                return false;
            }
        }
        let w = width as i128;
        let len_abs = self.get_int(&len_key);
        if off_abs
            .interval
            .max
            .checked_add(w)
            .is_some_and(|hi| hi <= len_abs.interval.min)
        {
            return true;
        }
        if let Some((ov, oc)) = self.expr_var_offset(off, self_var) {
            // Need `ov + oc + w <= len_key`  <=>  `ov - len_key <= -(oc + w)`
            if let Some(req) = oc.checked_add(w).and_then(|s| s.checked_neg()) {
                if ov == len_key {
                    return req >= 0;
                }
                if let Some((d, _)) = self.diff_path_upper_bound(&ov, &len_key, 4)
                    && d <= req
                {
                    return true;
                }
            }
        }
        false
    }

    fn prove_bytes_expr_in_bounds(
        &self,
        bytes_expr: &Expr,
        off: &Expr,
        width: usize,
        self_var: Option<&str>,
    ) -> bool {
        if let Some(root) = bytes_length_preserving_root(bytes_expr, self_var) {
            return self.prove_bytes_range_in_bounds(&root, off, width, self_var);
        }
        if let ExprKind::Call { callee, args } = &bytes_expr.kind
            && args.len() == 2
            && (matches!(&callee.kind, ExprKind::Ident(f) if f == "bytes_filled")
                || matches!(&callee.kind, ExprKind::Field { target, field }
                    if field == "filled" && matches!(&target.kind, ExprKind::Ident(t) if t == "Bytes")))
        {
            let n_abs = self.eval_abs_int(&args[0].value, self_var);
            let off_abs = self.eval_abs_int(off, self_var);
            return off_abs.interval.min >= 0
                && off_abs
                    .interval
                    .max
                    .checked_add(width as i128)
                    .is_some_and(|hi| hi <= n_abs.interval.min);
        }
        false
    }

    /// Soundly checks whether two offset expressions are provably equal (`a == b`).
    pub fn exprs_provably_eq(&self, a: &Expr, b: &Expr, self_var: Option<&str>) -> bool {
        if expr_syntactically_eq_mod_casts(a, b, self_var) {
            return true;
        }
        if let (Some(ca), Some(cb)) = (
            self.eval_const_int(a, self_var),
            self.eval_const_int(b, self_var),
        ) {
            return ca == cb;
        }
        if let (Some((va, ca)), Some((vb, cb))) = (
            self.expr_var_offset(a, self_var),
            self.expr_var_offset(b, self_var),
        ) {
            if va == vb {
                return ca == cb;
            }
            if let (Some(req_ab), Some(req_ba)) = (cb.checked_sub(ca), ca.checked_sub(cb))
                && self
                    .diff_path_upper_bound(&va, &vb, 4)
                    .is_some_and(|(d, _)| d <= req_ab)
                && self
                    .diff_path_upper_bound(&vb, &va, 4)
                    .is_some_and(|(d, _)| d <= req_ba)
            {
                return true;
            }
        }
        false
    }

    /// Soundly checks whether byte ranges `[off1, off1 + w1)` and `[off2, off2 + w2)` are disjoint:
    /// `off1 + w1 <= off2 || off2 + w2 <= off1`.
    pub fn prove_ranges_disjoint(
        &self,
        off1: &Expr,
        w1: usize,
        off2: &Expr,
        w2: usize,
        self_var: Option<&str>,
    ) -> bool {
        let a1 = self.eval_abs_int(off1, self_var).interval;
        let a2 = self.eval_abs_int(off2, self_var).interval;
        if a1
            .max
            .checked_add(w1 as i128)
            .is_some_and(|hi1| hi1 <= a2.min)
            || a2
                .max
                .checked_add(w2 as i128)
                .is_some_and(|hi2| hi2 <= a1.min)
        {
            return true;
        }
        if let (Some((v1, c1)), Some((v2, c2))) = (
            self.expr_var_offset(off1, self_var),
            self.expr_var_offset(off2, self_var),
        ) {
            if v1 == v2 {
                return c1.checked_add(w1 as i128).is_some_and(|hi1| hi1 <= c2)
                    || c2.checked_add(w2 as i128).is_some_and(|hi2| hi2 <= c1);
            }
            // Need `v1 + c1 + w1 <= v2 + c2` <=> `v1 - v2 <= c2 - c1 - w1`
            if let Some(req12) = c2
                .checked_sub(c1)
                .and_then(|d| d.checked_sub(w1 as i128))
                && self
                    .diff_path_upper_bound(&v1, &v2, 4)
                    .is_some_and(|(d, _)| d <= req12)
            {
                return true;
            }
            // Need `v2 + c2 + w2 <= v1 + c1` <=> `v2 - v1 <= c1 - c2 - w2`
            if let Some(req21) = c1
                .checked_sub(c2)
                .and_then(|d| d.checked_sub(w2 as i128))
                && self
                    .diff_path_upper_bound(&v2, &v1, 4)
                    .is_some_and(|(d, _)| d <= req21)
            {
                return true;
            }
        }
        false
    }

    /// Record an in-place `Bytes` endian write on `flat_target`, soundly evicting any existing
    /// tracked entries not proved disjoint from `[off, off + width)` and recording the new write
    /// ONLY if `0 <= off && off + width <= len(flat_target)` is statically proved.
    pub fn record_bytes_write(
        &mut self,
        flat_target: &str,
        off: &Expr,
        width: usize,
        is_le: bool,
        val: &Expr,
        self_var: Option<&str>,
    ) {
        let flat = flat_target.replace('.', "__");
        let in_bounds = self.prove_bytes_range_in_bounds(&flat, off, width, self_var);
        let canon_off = match self.eval_const_int(off, self_var) {
            Some(c) if (i64::MIN as i128..=i64::MAX as i128).contains(&c) => Expr {
                kind: ExprKind::Int(c as i64),
                span: off.span,
                id: Default::default(),
            },
            _ => off.clone(),
        };
        let val_abs = self.eval_abs_int(val, self_var);
        let canon_val = match self.eval_const_int(val, self_var) {
            Some(c) if (i64::MIN as i128..=i64::MAX as i128).contains(&c) => Expr {
                kind: ExprKind::Int(c as i64),
                span: val.span,
                id: Default::default(),
            },
            _ => val.clone(),
        };

        // Any other Bytes binding that viewed `flat` as its unmodified base is invalidated now
        // because `flat` itself mutated in place!
        self.bytes_base.retain(|k, base| k == &flat || base != &flat);

        // Retain ONLY prior writes proved disjoint from `[off, off + width)`.
        let mut kept: Vec<BytesWriteEntry> = Vec::new();
        let mut evicted_any = false;
        if let Some(prev_entries) = self.bytes_writes.get(&flat) {
            for e in prev_entries {
                if self.prove_ranges_disjoint(&e.off, e.width, &canon_off, width, self_var) {
                    kept.push(e.clone());
                } else {
                    evicted_any = true;
                }
            }
        }
        if !in_bounds || evicted_any {
            // If bounds were not proved (write may or may not have occurred) or an earlier entry
            // was evicted, conservatively drop `bytes_base` for `flat` so frame proofs never skip
            // an unrecorded overlapping write.
            if !in_bounds {
                self.bytes_base.remove(&flat);
            }
        }
        if in_bounds {
            kept.push(BytesWriteEntry {
                off: canon_off,
                width,
                is_le,
                val: canon_val,
                val_abs,
            });
        }
        if kept.is_empty() {
            self.bytes_writes.remove(&flat);
        } else {
            self.bytes_writes.insert(flat, kept);
        }
    }

    /// Copy `Bytes` abstract state from `src_flat` to `dst_flat` (for `let b2 = b` or return binding).
    pub fn copy_bytes_state(&mut self, src_flat: &str, dst_flat: &str) {
        let src = src_flat.replace('.', "__");
        let dst = dst_flat.replace('.', "__");
        if src == dst {
            return;
        }
        if let Some(entries) = self.bytes_writes.get(&src).cloned() {
            self.bytes_writes.insert(dst.clone(), entries);
        } else {
            self.bytes_writes.remove(&dst);
        }
        self.bytes_base.insert(dst, src);
    }

    /// Bind a destination `Bytes` symbol `dst_flat` from a `Bytes`-valued expression
    /// (`bytes_write_u*(b, off, val)` chain or simple variable alias).
    pub fn bind_bytes_from_expr(&mut self, dst_flat: &str, expr: &Expr, self_var: Option<&str>) {
        let dst = dst_flat.replace('.', "__");
        if let Some((inner, off, val, width, is_le)) = parse_bytes_write_call(expr) {
            self.bind_bytes_from_expr(&dst, inner, self_var);
            self.record_bytes_write(&dst, off, width, is_le, val, self_var);
            return;
        }
        if let Some(src) = expr_var_name(expr, self_var) {
            let src_flat = src.replace('.', "__");
            let dst_lk = format!("__len__{}", dst);
            let src_lk = format!("__len__{}", src_flat);
            if dst_lk != src_lk {
                self.set_int(dst_lk.clone(), self.get_int(&src_lk));
                self.diffs.insert((dst_lk.clone(), src_lk.clone()), 0);
                self.diffs.insert((src_lk, dst_lk), 0);
            }
            self.copy_bytes_state(&src_flat, &dst);
        }
    }

    /// Soundly invalidates all `Bytes` abstract entries referencing variable `name`.
    pub fn invalidate_bytes_for_var(&mut self, name: &str) {
        let name_flat = name.replace('.', "__");
        self.bytes_writes
            .retain(|k, _| !key_matches_var(k, name) && !key_matches_var(k, &name_flat));
        self.bytes_base.retain(|k, base| {
            !key_matches_var(k, name)
                && !key_matches_var(k, &name_flat)
                && !key_matches_var(base, name)
                && !key_matches_var(base, &name_flat)
        });
        let mut drop_bases = Vec::new();
        for (target, entries) in &mut self.bytes_writes {
            let before = entries.len();
            entries.retain(|e| {
                !expr_mentions_any_var_matching(&e.off, name)
                    && !expr_mentions_any_var_matching(&e.val, name)
            });
            if entries.len() != before {
                drop_bases.push(target.clone());
            }
        }
        for t in drop_bases {
            self.bytes_base.remove(&t);
        }
        self.bytes_writes.retain(|_, v| !v.is_empty());
    }

    /// Rename `old_sym` to `new_sym` inside `bytes_writes` and `bytes_base`.
    pub fn rename_bytes_symbol(&mut self, old_sym: &str, new_sym: &str) {
        let old_flat = old_sym.replace('.', "__");
        let new_flat = new_sym.replace('.', "__");
        if let Some(entries) = self.bytes_writes.remove(&old_flat) {
            self.bytes_writes.insert(new_flat.clone(), entries);
        }
        if let Some(base) = self.bytes_base.remove(&old_flat) {
            let new_base = if base == old_flat {
                new_flat.clone()
            } else {
                base
            };
            self.bytes_base.insert(new_flat, new_base);
        }
    }

    /// Resolves a `Bytes` read `(target, off, width, is_le)` to a matching recorded write `(val, val_abs)`
    /// if a verified in-bounds matching write dominates `off` with all subsequent writes proved disjoint.
    fn resolve_bytes_read_written(
        &self,
        target: &Expr,
        off: &Expr,
        width: usize,
        is_le: bool,
        self_var: Option<&str>,
    ) -> Option<(Expr, AbsInt)> {
        let mut cur = target;
        for _ in 0..16 {
            if let Some((inner, w_off, w_val, ww, w_le)) = parse_bytes_write_call(cur) {
                if self.exprs_provably_eq(off, w_off, self_var) {
                    if ww == width
                        && w_le == is_le
                        && self.prove_bytes_expr_in_bounds(inner, w_off, ww, self_var)
                    {
                        return Some((w_val.clone(), self.eval_abs_int(w_val, self_var)));
                    }
                    return None;
                }
                if self.prove_ranges_disjoint(off, width, w_off, ww, self_var) {
                    cur = inner;
                    continue;
                }
                return None;
            }
            break;
        }
        let mut cur_name = expr_var_name(cur, self_var)?.replace('.', "__");
        for _ in 0..8 {
            if let Some(entries) = self.bytes_writes.get(&cur_name) {
                for e in entries.iter().rev() {
                    if self.exprs_provably_eq(off, &e.off, self_var) {
                        if e.width == width && e.is_le == is_le {
                            return Some((e.val.clone(), e.val_abs));
                        }
                        return None;
                    }
                    if !self.prove_ranges_disjoint(off, width, &e.off, e.width, self_var) {
                        return None;
                    }
                }
            }
            if let Some(base) = self.bytes_base.get(&cur_name) {
                cur_name = base.clone();
            } else {
                break;
            }
        }
        None
    }

    /// Peels all provably disjoint writes (both functional `bytes_write_u*` and `bytes_base`)
    /// relative to read range `[off, off + width)` to obtain the canonical unmodified root name.
    fn peel_disjoint_bytes_root(
        &self,
        target: &Expr,
        off: &Expr,
        width: usize,
        self_var: Option<&str>,
    ) -> Option<String> {
        let mut cur = target;
        for _ in 0..16 {
            if let Some((inner, w_off, _, ww, _)) = parse_bytes_write_call(cur) {
                if self.prove_ranges_disjoint(off, width, w_off, ww, self_var) {
                    cur = inner;
                    continue;
                }
                return None;
            }
            break;
        }
        let mut cur_name = expr_var_name(cur, self_var)?.replace('.', "__");
        for _ in 0..8 {
            let Some(base) = self.bytes_base.get(&cur_name) else {
                return Some(cur_name);
            };
            let all_disjoint = self.bytes_writes.get(&cur_name).is_none_or(|entries| {
                entries
                    .iter()
                    .all(|e| self.prove_ranges_disjoint(off, width, &e.off, e.width, self_var))
            });
            if all_disjoint {
                cur_name = base.clone();
            } else {
                return Some(cur_name);
            }
        }
        Some(cur_name)
    }

    /// Evaluates the abstract integer range/exact value of a `Bytes` endian read in `L0Fast`.
    pub fn eval_bytes_read_abs_int(&self, expr: &Expr, self_var: Option<&str>) -> Option<AbsInt> {
        let (target, off, width, is_le) = parse_bytes_read_call(expr)?;
        let mask = bytes_width_mask_u64(width);
        let max_val = mask as i128;
        let base_bounds = AbsInt::top().refine_interval(Interval {
            min: 0,
            max: max_val,
        });
        if let Some((_val_expr, val_abs)) =
            self.resolve_bytes_read_written(target, off, width, is_le, self_var)
        {
            if val_abs.interval.min == val_abs.interval.max {
                let c = val_abs.interval.min;
                let masked = ((c as i64 as u64) & mask) as i128;
                return Some(AbsInt::exact(masked));
            }
            if val_abs.interval.min >= 0 && val_abs.interval.max <= max_val {
                return Some(val_abs);
            }
        }
        Some(base_bounds)
    }

    /// Checks whether `rhs` provably equals `(w_val & mask_for_width(width))` in `L0Fast`.
    fn expr_matches_bytes_masked_val(
        &self,
        rhs: &Expr,
        w_val: &Expr,
        w_abs: AbsInt,
        width: usize,
        self_var: Option<&str>,
    ) -> bool {
        let mask = bytes_width_mask_u64(width);
        let max_val = mask as i128;
        let rhs_s = strip_lossless_int_casts(rhs);

        // 1. Explicit masked form `(w_val & mask)` or `(mask & w_val)`
        if let ExprKind::Binary {
            op: BinOp::BitAnd,
            left,
            right,
        } = &rhs_s.kind
        {
            if let Some(m) = extract_unsigned_mask_u64(right)
                && m == mask
                && self.exprs_provably_eq(left, w_val, self_var)
            {
                return true;
            }
            if let Some(m) = extract_unsigned_mask_u64(left)
                && m == mask
                && self.exprs_provably_eq(right, w_val, self_var)
            {
                return true;
            }
        }

        // 2. Direct unmasked form `w_val` (or narrow cast `w_val as UInt16/32/64`) ONLY when
        //    `0 <= w_val <= mask` is statically proved!
        let fits_mask = w_abs.interval.min >= 0 && w_abs.interval.max <= max_val;
        if fits_mask && self.exprs_provably_eq(rhs_s, w_val, self_var) {
            return true;
        }
        // Also handle explicit `w_val as UInt{16,32,64}` matching the exact width!
        if let ExprKind::Cast { expr: inner, ty, .. } = &rhs.kind
            && let TypeExpr::Named { name, args, .. } = ty
            && args.is_empty()
        {
            let cast_matches_width = matches!(
                (width, name.as_str()),
                (1, "UInt8") | (2, "UInt16") | (4, "UInt32") | (8, "UInt64")
            );
            if cast_matches_width && fits_mask && self.exprs_provably_eq(inner, w_val, self_var) {
                return true;
            }
        }

        // 3. Exact constant comparison `(w_val_const & mask) == rhs_const`
        if w_abs.interval.min == w_abs.interval.max
            && let Some(rc) = self.eval_const_int(rhs, self_var)
        {
            let expected = ((w_abs.interval.min as i64 as u64) & mask) as i128;
            return expected == rc;
        }

        false
    }

    /// `L0Fast` comparison hook for `Bytes` endian roundtrip and disjoint-offset frame axioms.
    pub fn check_bytes_cmp_l0(
        &self,
        op: BinOp,
        left: &Expr,
        right: &Expr,
        self_var: Option<&str>,
    ) -> L0Result {
        if !matches!(op, BinOp::Eq | BinOp::Ne) {
            return L0Result::Unknown;
        }
        let l_read = parse_bytes_read_call(strip_lossless_int_casts(left));
        let r_read = parse_bytes_read_call(strip_lossless_int_casts(right));

        // 1. Disjoint-offset frame preservation:
        //    `read_w(write_*(b, off1, x), off2) == read_w(b, off2)` when ranges are disjoint!
        if let (Some((lt, lo, lw, lle)), Some((rt, ro, rw, rle))) = (l_read, r_read)
            && lw == rw
            && lle == rle
            && self.exprs_provably_eq(lo, ro, self_var)
            && let (Some(l_root), Some(r_root)) = (
                self.peel_disjoint_bytes_root(lt, lo, lw, self_var),
                self.peel_disjoint_bytes_root(rt, ro, rw, self_var),
            )
            && l_root == r_root
        {
            return if op == BinOp::Eq {
                L0Result::Proved
            } else {
                L0Result::Disproved("identical disjoint-frame Bytes reads cannot be unequal".into())
            };
        }

        // 2. Roundtrip read-after-write:
        //    `read_u{16,32,64}_le(write_u{16,32,64}_le(b, off, x), off) == (x & mask)`
        if let Some((target, off, width, is_le)) = l_read
            && let Some((w_val, w_abs)) =
                self.resolve_bytes_read_written(target, off, width, is_le, self_var)
        {
            if self.expr_matches_bytes_masked_val(right, &w_val, w_abs, width, self_var) {
                return if op == BinOp::Eq {
                    L0Result::Proved
                } else {
                    L0Result::Disproved("Bytes roundtrip equality refuted `!=`".into())
                };
            }
            if w_abs.interval.min == w_abs.interval.max
                && let Some(rc) = self.eval_const_int(right, self_var)
            {
                let expected = ((w_abs.interval.min as i64 as u64) & bytes_width_mask_u64(width)) as i128;
                if expected != rc {
                    return if op == BinOp::Eq {
                        L0Result::Disproved(format!(
                            "Bytes read constant mismatch: written {} != expected {}",
                            expected, rc
                        ))
                    } else {
                        L0Result::Proved
                    };
                }
            }
        }
        if let Some((target, off, width, is_le)) = r_read
            && let Some((w_val, w_abs)) =
                self.resolve_bytes_read_written(target, off, width, is_le, self_var)
        {
            if self.expr_matches_bytes_masked_val(left, &w_val, w_abs, width, self_var) {
                return if op == BinOp::Eq {
                    L0Result::Proved
                } else {
                    L0Result::Disproved("Bytes roundtrip equality refuted `!=`".into())
                };
            }
            if w_abs.interval.min == w_abs.interval.max
                && let Some(lc) = self.eval_const_int(left, self_var)
            {
                let expected = ((w_abs.interval.min as i64 as u64) & bytes_width_mask_u64(width)) as i128;
                if expected != lc {
                    return if op == BinOp::Eq {
                        L0Result::Disproved(format!(
                            "Bytes read constant mismatch: {} != written {}",
                            lc, expected
                        ))
                    } else {
                        L0Result::Proved
                    };
                }
            }
        }

        L0Result::Unknown
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse_expr(s: &str) -> Expr {
        let wrapped = format!("pure fn _t(b Bytes, off Int, off2 Int, x Int, y Int) Bool {{ {} }}", s);
        let prog = taut_syntax::parse(&wrapped).expect("parse expr");
        let Item::Fn(f) = &prog.items[0] else {
            panic!("expected fn");
        };
        f.body.tail.as_deref().expect("tail expr").clone()
    }

    #[test]
    fn l0_bytes_roundtrip_length_and_disjoint_frame_positive_and_negative() {
        let mut env = L0Env::default();
        env.set_int("__len__b", AbsInt::exact(16));
        env.set_int("x", AbsInt::top());
        env.set_int("y", AbsInt::top());

        // 1. Functional length preservation in L0Fast
        assert_eq!(
            env.check_predicate(&parse_expr("len(bytes_write_u32_le(b, 0, x)) == len(b)"), None),
            L0Result::Proved
        );
        assert_eq!(
            env.check_predicate(
                &parse_expr("bytes_len(bytes_write_u64_le(b, 0, x)) == bytes_len(b)"),
                None
            ),
            L0Result::Proved
        );

        // 2. Functional roundtrip (u16 & u32 with masks, u64 with non-neg x)
        assert_eq!(
            env.check_predicate(
                &parse_expr("bytes_read_u16_le(bytes_write_u16_le(b, 0, x), 0) == (x & 65535)"),
                None
            ),
            L0Result::Proved
        );
        assert_eq!(
            env.check_predicate(
                &parse_expr("bytes_read_u32_le(bytes_write_u32_le(b, 4, x), 4) == (x & 4294967295)"),
                None
            ),
            L0Result::Proved
        );

        // 3. Disjoint-offset frame preservation
        assert_eq!(
            env.check_predicate(
                &parse_expr("bytes_read_u32_le(bytes_write_u32_le(b, 0, x), 4) == bytes_read_u32_le(b, 4)"),
                None
            ),
            L0Result::Proved
        );

        // 4. Negative controls MUST FAIL CLOSED (never Proved!)
        // 4a. Corrupted mask (0xffff on u32 with unbounded x)
        assert_ne!(
            env.check_predicate(
                &parse_expr("bytes_read_u32_le(bytes_write_u32_le(b, 0, x), 0) == (x & 65535)"),
                None
            ),
            L0Result::Proved
        );
        // 4b. Wrong offset (write 0, read 4)
        assert_ne!(
            env.check_predicate(
                &parse_expr("bytes_read_u32_le(bytes_write_u32_le(b, 0, x), 4) == (x & 4294967295)"),
                None
            ),
            L0Result::Proved
        );
        // 4c. Out-of-bounds offset (off = 14, width = 4 > len = 16)
        assert_ne!(
            env.check_predicate(
                &parse_expr("bytes_read_u32_le(bytes_write_u32_le(b, 14, x), 14) == (x & 4294967295)"),
                None
            ),
            L0Result::Proved
        );
        // 4d. Endianness mismatch (write_le vs read_be)
        assert_ne!(
            env.check_predicate(
                &parse_expr("bytes_read_u32_be(bytes_write_u32_le(b, 0, x), 0) == (x & 4294967295)"),
                None
            ),
            L0Result::Proved
        );
        // 4e. Overlapping write clobbering prior write on imperative local Bytes
        let off0 = parse_expr("0");
        let off2 = parse_expr("2");
        let x_expr = parse_expr("x");
        let y_expr = parse_expr("y");
        env.record_bytes_write("b", &off0, 4, true, &x_expr, None);
        assert_eq!(
            env.check_predicate(&parse_expr("b.read_u32_le(0) == (x & 4294967295)"), None),
            L0Result::Proved
        );
        env.record_bytes_write("b", &off2, 2, true, &y_expr, None);
        assert_ne!(
            env.check_predicate(&parse_expr("b.read_u32_le(0) == (x & 4294967295)"), None),
            L0Result::Proved
        );
        // 4f. Variable mutation invalidates tracked write
        env.record_bytes_write("b", &off0, 4, true, &x_expr, None);
        env.remove_var_and_fields("x");
        assert_ne!(
            env.check_predicate(&parse_expr("b.read_u32_le(0) == (x & 4294967295)"), None),
            L0Result::Proved
        );
    }
}
