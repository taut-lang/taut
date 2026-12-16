//! Multi-segment non-overlapping bitfield pack/unpack analysis for `L0Fast`.
//!
//! Decomposes non-negative 64-bit bitwise-OR encodings (e.g. AArch64 / RISC-V / Xtensa
//! 2..N-field instruction words, constant-opcode mixes, intermediate `let` bindings,
//! nested packs, and anonymous return tail expressions) into pairwise-disjoint `BitSegment`s
//! and returns exact `BitUnpackWitness`es certified via `KernelRule::BvBoundsUnsat`.

use super::{L0Env, expr_var_name};
use std::collections::BTreeMap;
use taut_syntax::*;

/// A single non-overlapping bitfield segment inside a packed non-negative 64-bit integer:
/// represents `(expr << shift)` (or constant bits when `expr` is `None`),
/// whose possible 1-bits are strictly contained in `mask` (`mask <= i64::MAX as u64`).
#[derive(Debug, Clone)]
pub struct BitSegment {
    /// Source expression before shifting left by `shift`, or `None` for constant bits (e.g. `0x8b000000`).
    pub expr: Option<Expr>,
    /// Left-shift bit offset (`0..=62`).
    pub shift: u32,
    /// Conservative upper bound of possible 1-bits AFTER shifting left by `shift` (`<= i64::MAX as u64`).
    pub mask: u64,
    /// Exact shifted value lower bound (`<= shifted_hi`).
    pub shifted_lo: u64,
    /// Exact shifted value upper bound (`<= mask`).
    pub shifted_hi: u64,
}

/// Canonical decomposition of a non-negative 64-bit integer expression into pairwise-disjoint
/// bitfield segments (`(seg_i.mask & seg_j.mask) == 0` for all `i != j`).
#[derive(Debug, Clone, Default)]
pub struct BitPackSpec {
    pub segments: Vec<BitSegment>,
    /// Bitwise union of all segment masks (`<= i64::MAX as u64`).
    pub total_mask: u64,
}

impl BitPackSpec {
    pub fn mentions_var(&self, name: &str) -> bool {
        self.segments.iter().any(|seg| {
            seg.expr
                .as_ref()
                .is_some_and(|e| L0Env::expr_mentions_var_matching(e, name))
        })
    }

    fn try_push(&mut self, seg: BitSegment) -> bool {
        if seg.mask == 0 {
            return true;
        }
        if seg.mask > i64::MAX as u64
            || seg.shifted_lo > seg.shifted_hi
            || seg.shifted_hi > seg.mask
            || (self.total_mask & seg.mask) != 0
        {
            return false;
        }
        self.total_mask |= seg.mask;
        self.segments.push(seg);
        true
    }
}

/// Proof witness backing a `L0Fast` bitfield unpack / sign-extension simplification,
/// directly auditable by `KernelRule::BvBoundsUnsat`.
#[derive(Debug, Clone)]
pub enum BitUnpackProof {
    /// Signed/unsigned shift-roundtrip identity `(x << s) >> s == x` at exact operand bit width `bits`,
    /// where `x` fits in `width = bits - s` bits (signed `[-2^(width-1), 2^(width-1)-1]` or unsigned `[0, 2^width - 1]`).
    SignExtIdentity {
        bits: u32,
        signed: bool,
        width: u32,
        x_lo: i128,
        x_hi: i128,
    },
    /// Pairwise-disjoint bitfield extraction:
    /// target segment lies strictly inside `window_mask` (`target_hi <= window_mask <= i64::MAX`),
    /// while all other segments in the pack are bounded by `other_mask` with `(window_mask & other_mask) == 0`.
    DisjointFieldExtract {
        window_mask: u64,
        target_lo: u64,
        target_hi: u64,
        other_mask: u64,
    },
}

/// Simplified expression together with its kernel-auditable bit-vector proof witness.
#[derive(Debug, Clone)]
pub struct BitUnpackWitness {
    pub unpacked: Expr,
    pub proof: BitUnpackProof,
}

impl L0Env {
    fn unwrap_transparent_block<'a>(mut expr: &'a Expr) -> &'a Expr {
        while let ExprKind::Block(b) = &expr.kind {
            if b.stmts.is_empty()
                && let Some(tail) = &b.tail
            {
                expr = tail.as_ref();
            } else {
                break;
            }
        }
        expr
    }

    /// Extracts a non-overlapping multi-segment `BitPackSpec` from:
    /// - a variable already bound in `self.bit_pack_bindings`,
    /// - an inline `BitOr` chain (2..N fields, constant opcodes, or intermediate `let` aliases),
    /// - a single non-negative left shift `(x << k)` (`1 <= k <= 62`), or
    /// - a lossless integer `Cast` wrapping one of the above.
    pub fn extract_bit_pack(&self, expr: &Expr, self_var: Option<&str>) -> Option<BitPackSpec> {
        self.extract_bit_pack_with_inline(expr, self_var, None)
    }

    /// Variant of `extract_bit_pack` that unconditionally inlines segments of `inline_var`
    /// (used when reassigning `w = w | ...` so the new `BitPackSpec` does not self-reference `w`).
    pub fn extract_bit_pack_expanding_var(
        &self,
        expr: &Expr,
        self_var: Option<&str>,
        inline_var: &str,
    ) -> Option<BitPackSpec> {
        self.extract_bit_pack_with_inline(expr, self_var, Some(inline_var))
    }

    /// Evaluates a pure `let`-only block (as emitted by multi-statement hygienic `quote expr { let ...; ... }`
    /// macros) into a cloned child `L0Env`, recording `local_lets` so any returned `BitPackSpec` can inline
    /// out-of-scope hygienic locals back to caller-scope expressions.
    #[inline(never)]
    pub(super) fn eval_let_block_for_bitpack<'a>(
        &self,
        blk: &'a Block,
        self_var: Option<&str>,
    ) -> Option<(Box<L0Env>, BTreeMap<String, Expr>, &'a Expr)> {
        let tail = blk.tail.as_deref()?;
        if blk.stmts.is_empty() || blk.stmts.len() > 24 {
            return None;
        }
        let mut sub = Box::new(self.clone());
        let mut local_lets: BTreeMap<String, Expr> = BTreeMap::new();
        for stmt in &blk.stmts {
            let Stmt::Let {
                name, ty, value, ..
            } = stmt
            else {
                return None;
            };
            let int_sk = ty
                .as_ref()
                .and_then(|t| sub.resolve_base_scalar(t))
                .filter(|s| s.is_int())
                .or_else(|| sub.expr_int_scalar_kind(value, self_var));
            let abs = sub.eval_abs_int(value, self_var);
            let bm = sub.eval_bit_mask(value, self_var);
            let pack = sub
                .extract_bit_pack(value, self_var)
                .filter(|p| !p.mentions_var(name));
            sub.remove_var_and_fields(name);
            sub.set_int(name.clone(), abs);
            if let Some(sk) = int_sk {
                sub.int_kinds.insert(name.clone(), sk);
            }
            if let Some((m, p)) = bm {
                sub.set_bit_mask(name.clone(), m, p);
            }
            if let Some(pk) = pack {
                sub.bit_pack_bindings.insert(name.clone(), pk);
            }
            let eq = Expr::new(
                ExprKind::Binary {
                    op: BinOp::Eq,
                    left: Box::new(Expr::new(ExprKind::Ident(name.clone()), value.span)),
                    right: Box::new(value.clone()),
                },
                value.span,
            );
            sub.assume_expr(&eq, self_var);
            let inlined_val = Self::substitute_block_locals(value, &local_lets, 0);
            local_lets.insert(name.clone(), inlined_val);
        }
        Some((sub, local_lets, tail))
    }

    fn substitute_block_locals(
        expr: &Expr,
        locals: &BTreeMap<String, Expr>,
        depth: usize,
    ) -> Expr {
        if depth > 16 || locals.is_empty() {
            return expr.clone();
        }
        match &expr.kind {
            ExprKind::Ident(v) => locals
                .get(v)
                .cloned()
                .unwrap_or_else(|| expr.clone()),
            ExprKind::Unary { op, expr: inner } => Expr::new(
                ExprKind::Unary {
                    op: *op,
                    expr: Box::new(Self::substitute_block_locals(inner, locals, depth + 1)),
                },
                expr.span,
            ),
            ExprKind::Binary { op, left, right } => Expr::new(
                ExprKind::Binary {
                    op: *op,
                    left: Box::new(Self::substitute_block_locals(left, locals, depth + 1)),
                    right: Box::new(Self::substitute_block_locals(right, locals, depth + 1)),
                },
                expr.span,
            ),
            ExprKind::Cast { expr: inner, ty, mode } => Expr::new(
                ExprKind::Cast {
                    expr: Box::new(Self::substitute_block_locals(inner, locals, depth + 1)),
                    ty: ty.clone(),
                    mode: *mode,
                },
                expr.span,
            ),
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                let mut tb = then_block.clone();
                if tb.stmts.is_empty()
                    && let Some(t) = &tb.tail
                {
                    tb.tail = Some(Box::new(Self::substitute_block_locals(
                        t,
                        locals,
                        depth + 1,
                    )));
                }
                Expr::new(
                    ExprKind::If {
                        cond: Box::new(Self::substitute_block_locals(cond, locals, depth + 1)),
                        then_block: tb,
                        else_branch: else_branch
                            .as_deref()
                            .map(|e| Box::new(Self::substitute_block_locals(e, locals, depth + 1))),
                    },
                    expr.span,
                )
            }
            ExprKind::Block(b) if b.stmts.is_empty() => {
                if let Some(t) = &b.tail {
                    Self::substitute_block_locals(t, locals, depth + 1)
                } else {
                    expr.clone()
                }
            }
            _ => expr.clone(),
        }
    }

    #[inline(never)]
    fn extract_bit_pack_let_block(
        &self,
        blk: &Block,
        self_var: Option<&str>,
        inline_var: Option<&str>,
    ) -> Option<BitPackSpec> {
        let (sub, local_lets, tail) = self.eval_let_block_for_bitpack(blk, self_var)?;
        let mut spec = sub.extract_bit_pack_with_inline(tail, self_var, inline_var)?;
        for seg in &mut spec.segments {
            if let Some(se) = &mut seg.expr {
                *se = Self::substitute_block_locals(se, &local_lets, 0);
            }
        }
        Some(spec)
    }

    fn extract_bit_pack_with_inline(
        &self,
        expr: &Expr,
        self_var: Option<&str>,
        inline_var: Option<&str>,
    ) -> Option<BitPackSpec> {
        let expr = Self::unwrap_transparent_block(expr);
        if let ExprKind::Block(blk) = &expr.kind
            && !blk.stmts.is_empty()
        {
            return self.extract_bit_pack_let_block(blk, self_var, inline_var);
        }
        if let Some(v) = expr_var_name(expr, self_var)
            && let Some(spec) = self.bit_pack_bindings.get(&v)
        {
            return Some(spec.clone());
        }
        if let ExprKind::Cast { expr: inner, ty, .. } = &expr.kind {
            let spec = self.extract_bit_pack_with_inline(inner, self_var, inline_var)?;
            if self.cast_preserves_nonneg_mask(ty, spec.total_mask) {
                return Some(spec);
            }
            return None;
        }
        let has_pack_structure = match &expr.kind {
            ExprKind::Binary {
                op: BinOp::BitOr, ..
            } => true,
            ExprKind::Binary {
                op: BinOp::Shl,
                right,
                ..
            } => self
                .eval_const_int(right, self_var)
                .is_some_and(|k| (1..=62).contains(&k)),
            _ => false,
        };
        if !has_pack_structure {
            return None;
        }
        let mut spec = BitPackSpec::default();
        if self.collect_bit_pack_segments(expr, self_var, inline_var, 0, 0, &mut spec)
            && !spec.segments.is_empty()
        {
            Some(spec)
        } else {
            None
        }
    }

    #[inline(never)]
    pub(super) fn eval_bit_mask_let_block(
        &self,
        blk: &Block,
        self_var: Option<&str>,
        depth: usize,
    ) -> Option<(u64, u64)> {
        let (sub, _, tail) = self.eval_let_block_for_bitpack(blk, self_var)?;
        sub.eval_bit_mask_inner(tail, self_var, depth)
    }

    #[inline(never)]
    fn collect_bit_pack_let_block(
        &self,
        blk: &Block,
        self_var: Option<&str>,
        inline_var: Option<&str>,
        or_depth: usize,
        alias_depth: usize,
        out: &mut BitPackSpec,
    ) -> bool {
        let Some((sub, local_lets, tail)) = self.eval_let_block_for_bitpack(blk, self_var) else {
            return false;
        };
        let mut sub_spec = BitPackSpec::default();
        if sub.collect_bit_pack_segments(
            tail,
            self_var,
            inline_var,
            or_depth + 1,
            alias_depth + 1,
            &mut sub_spec,
        ) {
            for mut seg in sub_spec.segments {
                if let Some(se) = &mut seg.expr {
                    *se = Self::substitute_block_locals(se, &local_lets, 0);
                }
                if !out.try_push(seg) {
                    return false;
                }
            }
            return true;
        }
        false
    }

    fn cast_preserves_nonneg_mask(&self, ty: &TypeExpr, total_mask: u64) -> bool {
        let Some(sk) = self.resolve_base_scalar(ty) else {
            return false;
        };
        if !sk.is_int() {
            return false;
        }
        let (Some(lo), Some(hi)) = (sk.min_i128(), sk.max_i128()) else {
            return false;
        };
        lo <= 0 && i128::from(total_mask) <= hi
    }

    fn collect_bit_pack_segments(
        &self,
        expr: &Expr,
        self_var: Option<&str>,
        inline_var: Option<&str>,
        or_depth: usize,
        alias_depth: usize,
        out: &mut BitPackSpec,
    ) -> bool {
        if or_depth > 32 || alias_depth > 8 {
            return false;
        }
        let expr = Self::unwrap_transparent_block(expr);

        // 0. Pure `let`-only hygienic macro block `{ let a = ...; tail }`.
        if let ExprKind::Block(blk) = &expr.kind
            && !blk.stmts.is_empty()
            && alias_depth < 2
        {
            return self.collect_bit_pack_let_block(
                blk,
                self_var,
                inline_var,
                or_depth,
                alias_depth,
                out,
            );
        }

        // 1. Recursive bitwise-OR flattening.
        if let ExprKind::Binary {
            op: BinOp::BitOr,
            left,
            right,
        } = &expr.kind
        {
            return self.collect_bit_pack_segments(
                left,
                self_var,
                inline_var,
                or_depth + 1,
                alias_depth,
                out,
            ) && self.collect_bit_pack_segments(
                right,
                self_var,
                inline_var,
                or_depth + 1,
                alias_depth,
                out,
            );
        }

        // 2. Lossless integer cast around an inner pack or shifted segment.
        if let ExprKind::Cast { expr: inner, ty, .. } = &expr.kind {
            let mut inner_spec = BitPackSpec::default();
            if self.collect_bit_pack_segments(
                inner,
                self_var,
                inline_var,
                or_depth + 1,
                alias_depth,
                &mut inner_spec,
            ) && self.cast_preserves_nonneg_mask(ty, inner_spec.total_mask)
            {
                for seg in inner_spec.segments {
                    if !out.try_push(seg) {
                        return false;
                    }
                }
                return true;
            }
        }

        // 3. Literal integer constant (e.g. AArch64 opcode `0x8b000000` or `0`).
        if let ExprKind::Int(n) = &expr.kind {
            if *n < 0 {
                return false;
            }
            let u = *n as u64;
            if u == 0 {
                return true;
            }
            return out.try_push(BitSegment {
                expr: None,
                shift: 0,
                mask: u,
                shifted_lo: u,
                shifted_hi: u,
            });
        }

        // 4. Shifted segment `val << k` (supports `k in 0..bits`, `k <= 62`, without wrapping operand width).
        if let ExprKind::Binary {
            op: BinOp::Shl,
            left: val_expr,
            right: shift_expr,
        } = &expr.kind
        {
            let Some(k_i) = self.eval_const_int(shift_expr, self_var) else {
                return false;
            };
            let Some(val_sk) = self.expr_int_scalar_kind(val_expr, self_var) else {
                return false;
            };
            let bits = val_sk.bit_width();
            if k_i < 0 || k_i >= i128::from(bits) || k_i > 62 {
                return false;
            }
            let k = k_i as u32;
            let max_nonneg: u64 = if val_sk.is_unsigned() {
                val_sk.max_i128().unwrap_or(0).min(i64::MAX as i128) as u64
            } else {
                (1u64 << (bits - 1)) - 1
            };
            let val_expr_unwrapped = Self::unwrap_transparent_block(val_expr);
            if let ExprKind::Int(c) = &val_expr_unwrapped.kind {
                if *c < 0 {
                    return false;
                }
                let cu = *c as u64;
                if cu == 0 {
                    return true;
                }
                if cu > (max_nonneg >> k) {
                    return false;
                }
                let shifted = cu << k;
                return out.try_push(BitSegment {
                    expr: None,
                    shift: 0,
                    mask: shifted,
                    shifted_lo: shifted,
                    shifted_hi: shifted,
                });
            }
            let Some((val_must, val_poss)) = self.eval_bit_mask(val_expr_unwrapped, self_var)
            else {
                return false;
            };
            if val_poss > (max_nonneg >> k) {
                return false;
            }
            let val_iv = self.eval_abs_int(val_expr_unwrapped, self_var).interval;
            let lo_u = if val_iv.min >= 0 && val_iv.min <= i128::from(val_poss) {
                (val_iv.min as u64).max(val_must)
            } else {
                val_must
            };
            let hi_u = if val_iv.max >= 0 && val_iv.max < i128::from(val_poss) {
                val_iv.max as u64
            } else {
                val_poss
            };
            if lo_u > hi_u || hi_u > val_poss {
                return false;
            }
            let shifted_mask = val_poss << k;
            let shifted_lo = lo_u << k;
            let shifted_hi = hi_u << k;
            if shifted_mask == 0 {
                // Constant-zero shifted variable: keep zero-mask check sound.
                return true;
            }
            return out.try_push(BitSegment {
                expr: Some(val_expr_unwrapped.clone()),
                shift: k,
                mask: shifted_mask,
                shifted_lo,
                shifted_hi,
            });
        }

        // 5. Variable bound in `bit_pack_bindings` (intermediate `let s = hi << 16` or nested `let p = ...`).
        if let Some(v) = expr_var_name(expr, self_var) {
            if let Some(bound) = self.bit_pack_bindings.get(&v) {
                // Unconditionally inline when expanding a self-reassigned variable (`w = w | ...`)
                // OR when `bound` is a single shifted segment (e.g. `let s = hi << 16`).
                if inline_var == Some(v.as_str())
                    || (bound.segments.len() == 1 && bound.segments[0].shift > 0)
                {
                    for seg in &bound.segments {
                        if !out.try_push(seg.clone()) {
                            return false;
                        }
                    }
                    return true;
                }
                // Multi-segment binding (e.g. `let p = (a << 4) | b`): preserve `p` as a nested
                // segment so BOTH `(w & 255) == p` AND `((w >> 4) & 15) == a` succeed!
                if !bound.segments.is_empty() && bound.total_mask <= i64::MAX as u64 {
                    let v_iv = self.eval_abs_int(expr, self_var).interval;
                    let lo_u = if v_iv.min >= 0 && v_iv.min <= i128::from(bound.total_mask) {
                        v_iv.min as u64
                    } else {
                        0
                    };
                    let hi_u = if v_iv.max >= 0 && v_iv.max < i128::from(bound.total_mask) {
                        v_iv.max as u64
                    } else {
                        bound.total_mask
                    };
                    if lo_u <= hi_u {
                        return out.try_push(BitSegment {
                            expr: Some(expr.clone()),
                            shift: 0,
                            mask: bound.total_mask,
                            shifted_lo: lo_u,
                            shifted_hi: hi_u,
                        });
                    }
                }
            }
            // Constant-zero variable (e.g. `var w = 0; w = w | (op << 20)`): contributes 0 bits.
            if self.eval_const_int(expr, self_var) == Some(0) {
                return true;
            }
        }

        // 6. Unshifted non-negative leaf expression (e.g. `lo`, `rd`, `x & 15`).
        let Some((val_must, val_poss)) = self.eval_bit_mask(expr, self_var) else {
            return false;
        };
        if val_poss > i64::MAX as u64 {
            return false;
        }
        let iv = self.eval_abs_int(expr, self_var).interval;
        let lo_u = if iv.min >= 0 && iv.min <= i128::from(val_poss) {
            (iv.min as u64).max(val_must)
        } else {
            val_must
        };
        let hi_u = if iv.max >= 0 && iv.max < i128::from(val_poss) {
            iv.max as u64
        } else {
            val_poss
        };
        if lo_u > hi_u || hi_u > val_poss {
            return false;
        }
        if val_poss == 0 {
            return true;
        }
        out.try_push(BitSegment {
            expr: Some(expr.clone()),
            shift: 0,
            mask: val_poss,
            shifted_lo: lo_u,
            shifted_hi: hi_u,
        })
    }

    fn extract_field_from_spec(
        &self,
        spec: &BitPackSpec,
        extract_shift: u32,
        window_mask: u64,
        self_var: Option<&str>,
        depth: usize,
    ) -> Option<BitUnpackWitness> {
        if window_mask == 0 || window_mask > i64::MAX as u64 || depth > 6 {
            return None;
        }
        // Pass 1: Direct segment hit at `extract_shift`.
        for seg in &spec.segments {
            let Some(seg_expr) = &seg.expr else {
                continue;
            };
            if seg.shift != extract_shift {
                continue;
            }
            if (seg.mask & !window_mask) != 0 {
                continue;
            }
            let other_mask = spec.total_mask & !seg.mask;
            if (other_mask & window_mask) != 0 {
                continue;
            }
            if seg.shifted_hi > window_mask {
                continue;
            }
            return Some(BitUnpackWitness {
                unpacked: seg_expr.clone(),
                proof: BitUnpackProof::DisjointFieldExtract {
                    window_mask,
                    target_lo: seg.shifted_lo,
                    target_hi: seg.shifted_hi,
                    other_mask,
                },
            });
        }

        // Pass 2: Recursive extraction into a uniquely overlapping nested packed segment
        // (e.g. `let p = (a << 4) | b; let w = (p << 8) | c; ((w >> 12) & 15) == a`).
        if depth >= 6 {
            return None;
        }
        for seg in &spec.segments {
            let Some(seg_expr) = &seg.expr else {
                continue;
            };
            if seg.shift > extract_shift {
                continue;
            }
            if (seg.mask & window_mask) == 0 {
                continue;
            }
            let other_mask_outer = spec.total_mask & !seg.mask;
            if (other_mask_outer & window_mask) != 0 {
                continue;
            }
            let Some(sub_spec) = self.extract_bit_pack(seg_expr, self_var) else {
                continue;
            };
            // Avoid trivial self-loop when a 1-segment spec wraps the exact same expression at shift 0.
            if sub_spec.segments.len() == 1
                && sub_spec.segments[0].shift == 0
                && sub_spec.segments[0]
                    .expr
                    .as_ref()
                    .is_some_and(|e| e.kind == seg_expr.kind)
            {
                continue;
            }
            let rel_shift = extract_shift - seg.shift;
            let rel_window = window_mask >> seg.shift;
            let Some(sub_witness) =
                self.extract_field_from_spec(&sub_spec, rel_shift, rel_window, self_var, depth + 1)
            else {
                continue;
            };
            if let BitUnpackProof::DisjointFieldExtract {
                target_lo: sub_tlo,
                target_hi: sub_thi,
                other_mask: sub_other,
                ..
            } = sub_witness.proof
            {
                let max_unshifted = (i64::MAX as u64) >> seg.shift;
                if sub_thi > max_unshifted || sub_other > max_unshifted {
                    continue;
                }
                let target_lo = sub_tlo << seg.shift;
                let target_hi = sub_thi << seg.shift;
                let combined_other = other_mask_outer | (sub_other << seg.shift);
                if target_lo <= target_hi
                    && target_hi <= window_mask
                    && (combined_other & window_mask) == 0
                {
                    return Some(BitUnpackWitness {
                        unpacked: sub_witness.unpacked,
                        proof: BitUnpackProof::DisjointFieldExtract {
                            window_mask,
                            target_lo,
                            target_hi,
                            other_mask: combined_other,
                        },
                    });
                }
            }
        }
        None
    }

    /// Simplifies invertible multi-segment bitfield unpacks and in-range arithmetic sign-extensions
    /// in `L0Fast`, returning both the simplified expression and a kernel-auditable proof witness:
    /// - `((P >> k) & M)` / `(M & (P >> k))` -> `field`
    /// - `((P & W) >> k)` / `((W & P) >> k)` -> `field`
    /// - `(P >> k)` -> `hi_field`
    /// - `(P & M)` / `(M & P)` -> `lo_field`
    /// - `(x << s) >> s` -> `x` (when `x` fits in signed `64 - s` bits)
    pub fn simplify_bit_unpack_witness(
        &self,
        expr: &Expr,
        self_var: Option<&str>,
    ) -> Option<BitUnpackWitness> {
        let expr = Self::unwrap_transparent_block(expr);
        let ExprKind::Binary { op, left, right } = &expr.kind else {
            return None;
        };
        match op {
            BinOp::Shr => {
                let k_i = self.eval_const_int(right, self_var)?;
                if !(1..=63).contains(&k_i) {
                    return None;
                }
                let k = k_i as u32;
                let left_unwrapped = Self::unwrap_transparent_block(left);
                // Case 1: Sign/zero-extension identity `(x << s) >> s == x` at exact operand width `bits`:
                // - signed `bits`: `x` must fit in signed `w = bits - s` bits (`[-2^(w-1), 2^(w-1)-1]`)
                // - unsigned `bits`: `x` must fit in unsigned `w = bits - s` bits (`[0, 2^w - 1]`)
                // Never assume 64-bit width when `x` is narrow (e.g. `Int8`: `64 << 1 == -128`, `>> 1 == -64 != 64`)
                // or when `x`'s scalar width is unknown!
                if let ExprKind::Binary {
                    op: BinOp::Shl,
                    left: inner_x,
                    right: shl_amt,
                } = &left_unwrapped.kind
                    && self.eval_const_int(shl_amt, self_var) == Some(k_i)
                    && let Some(sk) = self.expr_int_scalar_kind(inner_x, self_var)
                {
                    let bits = sk.bit_width();
                    if k < bits {
                        let w = bits - k;
                        let signed = !sk.is_unsigned();
                        let x_iv = self.eval_abs_int(inner_x, self_var).interval;
                        let fits = if x_iv.is_unbounded_min() || x_iv.is_unbounded_max() {
                            false
                        } else if signed {
                            let half = 1i128 << (w - 1);
                            x_iv.min >= -half && x_iv.max <= half - 1
                        } else {
                            let umax = (1i128 << w) - 1;
                            x_iv.min >= 0 && x_iv.max <= umax
                        };
                        if fits {
                            return Some(BitUnpackWitness {
                                unpacked: inner_x.as_ref().clone(),
                                proof: BitUnpackProof::SignExtIdentity {
                                    bits,
                                    signed,
                                    width: w,
                                    x_lo: x_iv.min,
                                    x_hi: x_iv.max,
                                },
                            });
                        }
                    }
                }
                if k > 62 {
                    return None;
                }
                // Case 2: Mask-then-shift `((P & W) >> k)` or `((W & P) >> k)`.
                if let ExprKind::Binary {
                    op: BinOp::BitAnd,
                    left: al,
                    right: ar,
                } = &left_unwrapped.kind
                {
                    for (packed_side, mask_side) in
                        [(al.as_ref(), ar.as_ref()), (ar.as_ref(), al.as_ref())]
                    {
                        if let Some(w_i) = self.eval_const_int(mask_side, self_var)
                            && w_i > 0
                            && w_i <= i64::MAX as i128
                            && let Some(spec) = self.extract_bit_pack(packed_side, self_var)
                        {
                            let window_mask =
                                (w_i as u64) & (!((1u64 << k) - 1)) & (i64::MAX as u64);
                            if let Some(w) =
                                self.extract_field_from_spec(&spec, k, window_mask, self_var, 0)
                            {
                                return Some(w);
                            }
                        }
                    }
                }
                // Case 3: Unmasked high-field unpack `(P >> k)`.
                if let Some(spec) = self.extract_bit_pack(left_unwrapped, self_var) {
                    let window_mask = (i64::MAX as u64) & (!((1u64 << k) - 1));
                    if let Some(w) =
                        self.extract_field_from_spec(&spec, k, window_mask, self_var, 0)
                    {
                        return Some(w);
                    }
                }
                None
            }
            BinOp::BitAnd => {
                for (val_side, mask_side) in
                    [(left.as_ref(), right.as_ref()), (right.as_ref(), left.as_ref())]
                {
                    let Some(m_i) = self.eval_const_int(mask_side, self_var) else {
                        continue;
                    };
                    if m_i <= 0 || m_i > i64::MAX as i128 {
                        continue;
                    }
                    let m_u = m_i as u64;
                    let val_unwrapped = Self::unwrap_transparent_block(val_side);
                    // Case 4: Shift-then-mask `((P >> k) & M)` (middle/high field extraction!).
                    if let ExprKind::Binary {
                        op: BinOp::Shr,
                        left: packed_side,
                        right: shift_side,
                    } = &val_unwrapped.kind
                        && let Some(k_i) = self.eval_const_int(shift_side, self_var)
                        && (0..=62).contains(&k_i)
                        && let Some(spec) = self.extract_bit_pack(packed_side, self_var)
                    {
                        let k = k_i as u32;
                        let eff_m = m_u & ((i64::MAX as u64) >> k);
                        let window_mask = eff_m << k;
                        if let Some(w) =
                            self.extract_field_from_spec(&spec, k, window_mask, self_var, 0)
                        {
                            return Some(w);
                        }
                    }
                    // Case 5: Low-field unpack `(P & M)` (`k = 0`).
                    if let Some(spec) = self.extract_bit_pack(val_unwrapped, self_var)
                        && let Some(w) =
                            self.extract_field_from_spec(&spec, 0, m_u, self_var, 0)
                    {
                        return Some(w);
                    }
                }
                None
            }
            _ => None,
        }
    }

    /// Convenience wrapper returning only the simplified unpacked expression.
    pub fn simplify_bit_unpack(&self, expr: &Expr, self_var: Option<&str>) -> Option<Expr> {
        self.simplify_bit_unpack_witness(expr, self_var)
            .map(|w| w.unpacked)
    }

    /// Span-insensitive structural equivalence for bitfield/masked expressions in `L0Fast`,
    /// supporting `bit_expr_aliases` expansion (`let imm19 = rel_insts & 524287`), lossless
    /// integer casts (`x as Int`), commutative bitwise/arithmetic ops, constant folding
    /// (`0x7ffff == 524287`), and redundant mask stripping (`x & M == x` when `x_poss <= M`).
    pub fn bit_exprs_equiv(&self, a: &Expr, b: &Expr, self_var: Option<&str>) -> bool {
        self.bit_exprs_equiv_depth(a, b, self_var, 0)
    }

    fn strip_redundant_bit_wrappers<'a>(&self, mut e: &'a Expr, self_var: Option<&str>) -> &'a Expr {
        loop {
            e = Self::unwrap_transparent_block(e);
            if let ExprKind::Cast { expr: inner, ty, .. } = &e.kind {
                if let Some((_, inner_poss)) = self.eval_bit_mask(inner, self_var)
                    && self.cast_preserves_nonneg_mask(ty, inner_poss)
                {
                    e = inner;
                    continue;
                }
                // Widening signed/unsigned integer cast into `Int` (`i64`) preserves all in-range integers.
                if let Some(sk) = self.resolve_base_scalar(ty)
                    && matches!(sk, ScalarKind::I64)
                {
                    let iv = self.eval_abs_int(inner, self_var).interval;
                    if iv.fits_i64() {
                        e = inner;
                        continue;
                    }
                }
            }
            if let ExprKind::Binary {
                op: BinOp::BitAnd,
                left,
                right,
            } = &e.kind
            {
                if let Some(m) = self.eval_const_int(right, self_var)
                    && m >= 0
                    && m <= i64::MAX as i128
                    && let Some((_, lp)) = self.eval_bit_mask(left, self_var)
                    && (lp & !(m as u64)) == 0
                {
                    e = left;
                    continue;
                }
                if let Some(m) = self.eval_const_int(left, self_var)
                    && m >= 0
                    && m <= i64::MAX as i128
                    && let Some((_, rp)) = self.eval_bit_mask(right, self_var)
                    && (rp & !(m as u64)) == 0
                {
                    e = right;
                    continue;
                }
            }
            return e;
        }
    }

    fn bit_exprs_equiv_depth(
        &self,
        a: &Expr,
        b: &Expr,
        self_var: Option<&str>,
        depth: usize,
    ) -> bool {
        if depth > 8 {
            return false;
        }
        let a = self.strip_redundant_bit_wrappers(a, self_var);
        let b = self.strip_redundant_bit_wrappers(b, self_var);

        if let (Some(va), Some(vb)) = (expr_var_name(a, self_var), expr_var_name(b, self_var))
            && va == vb
        {
            return true;
        }
        if let (Some(ca), Some(cb)) = (
            self.eval_const_int(a, self_var),
            self.eval_const_int(b, self_var),
        ) && ca == cb
        {
            return true;
        }
        if let Some(va) = expr_var_name(a, self_var)
            && let Some(alias) = self.bit_expr_aliases.get(&va)
            && self.bit_exprs_equiv_depth(alias, b, self_var, depth + 1)
        {
            return true;
        }
        if let Some(vb) = expr_var_name(b, self_var)
            && let Some(alias) = self.bit_expr_aliases.get(&vb)
            && self.bit_exprs_equiv_depth(a, alias, self_var, depth + 1)
        {
            return true;
        }
        fn unwrap_bool_ite(e: &Expr) -> Option<&Expr> {
            if let ExprKind::If {
                cond,
                then_block,
                else_branch: Some(eb),
            } = &e.kind
            {
                let then_1 = then_block.stmts.is_empty()
                    && matches!(then_block.tail.as_deref().map(|t| &t.kind), Some(ExprKind::Int(1)));
                let else_0 = match &eb.kind {
                    ExprKind::Int(0) => true,
                    ExprKind::Block(blk) => {
                        blk.stmts.is_empty()
                            && matches!(blk.tail.as_deref().map(|t| &t.kind), Some(ExprKind::Int(0)))
                    }
                    _ => false,
                };
                if then_1 && else_0 {
                    return Some(cond);
                }
            }
            None
        }
        if let Some(ca) = unwrap_bool_ite(a)
            && self.bit_exprs_equiv_depth(ca, b, self_var, depth + 1)
        {
            return true;
        }
        if let Some(cb) = unwrap_bool_ite(b)
            && self.bit_exprs_equiv_depth(a, cb, self_var, depth + 1)
        {
            return true;
        }
        match (&a.kind, &b.kind) {
            (ExprKind::Int(x), ExprKind::Int(y)) => x == y,
            (ExprKind::Bool(x), ExprKind::Bool(y)) => x == y,
            (ExprKind::Ident(x), ExprKind::Ident(y)) => x == y,
            (
                ExprKind::Unary {
                    op: op1,
                    expr: e1,
                },
                ExprKind::Unary {
                    op: op2,
                    expr: e2,
                },
            ) => op1 == op2 && self.bit_exprs_equiv_depth(e1, e2, self_var, depth + 1),
            (
                ExprKind::Binary {
                    op: op1,
                    left: l1,
                    right: r1,
                },
                ExprKind::Binary {
                    op: op2,
                    left: l2,
                    right: r2,
                },
            ) if op1 == op2 => {
                if self.bit_exprs_equiv_depth(l1, l2, self_var, depth + 1)
                    && self.bit_exprs_equiv_depth(r1, r2, self_var, depth + 1)
                {
                    return true;
                }
                if matches!(
                    op1,
                    BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Add | BinOp::Mul
                ) {
                    return self.bit_exprs_equiv_depth(l1, r2, self_var, depth + 1)
                        && self.bit_exprs_equiv_depth(r1, l2, self_var, depth + 1);
                }
                false
            }
            (
                ExprKind::Cast {
                    expr: e1,
                    ty: t1,
                    mode: m1,
                },
                ExprKind::Cast {
                    expr: e2,
                    ty: t2,
                    mode: m2,
                },
            ) => {
                m1 == m2
                    && self.resolve_base_scalar(t1) == self.resolve_base_scalar(t2)
                    && self.bit_exprs_equiv_depth(e1, e2, self_var, depth + 1)
            }
            _ => false,
        }
    }
}
