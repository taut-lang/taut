//! Exact fixed-width 64-bit `QF_BV` (`(_ BitVec 64)`) bitvector SMT encoder & solver.
//!
//! Automatically discharges bitwise, bit-packing, shift/mask, `@ffi.repr` C-style `: N` bitfield,
//! wrapping arithmetic, and bounded-arithmetic + bitmask verification obligations (`ensures`,
//! `assert`, `@verify.checkfree`, `pack_bits`) where Z3's mixed `Int` + `int2bv`/`bv2nat` theory
//! combination returns `unknown`.
//!
//! ## Soundness Contract
//! - Encodes signed 64-bit (`Int`/`Int64`/`Int32`/`Int16`/`Int8`/`ISize`) and sub-64-bit unsigned
//!   (`UInt32`/`UInt16`/`UInt8`/`Byte` ⊂ `[0, 2^63 - 1]`) as `Bv64Signed` (`bvashr`, `bvslt`/`bvsle`),
//!   and `UInt64`/`USize` as `Bv64Unsigned` (`bvlshr`, `bvult`/`bvule`).
//! - Wrapping arithmetic (`wrapping_add`/`wrapping_sub`/`wrapping_mul`, `wrapping { ... }`) lowers
//!   directly to exact 64-bit `bvadd`/`bvsub`/`bvmul`.
//! - Checked `+`/`-`/`*` mixed with bitwise operations (e.g. `(x + 7) & ~7`) is ONLY accepted when
//!   every checked arithmetic subexpression is independently proved overflow-free in 65/128-bit
//!   `QF_BV` under the active premises (zero unsound wraparound assumptions).
//! - Rejects (`None`) floats, arrays, ADTs, quantifiers, division/modulo, or opaque/recursive
//!   callees so the caller falls back cleanly to `(set-logic ALL)`.
//! - On `sat`, only emits `SmtOutcome::Counterexample` when every premise in `SmtQuery` was
//!   encoded faithfully (zero dropped premises) AND all checked arithmetic side-obligations hold.

use super::*;
use taut_syntax::layout::BitfieldLayout;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BvSort {
    BvInt { bits: u8, signed: bool },
    Bool,
}

impl BvSort {
    const I64: BvSort = BvSort::BvInt { bits: 64, signed: true };
    const U64: BvSort = BvSort::BvInt { bits: 64, signed: false };

    fn from_scalar_kind(sk: taut_syntax::ScalarKind) -> Option<Self> {
        use taut_syntax::ScalarKind;
        match sk {
            ScalarKind::I8 => Some(BvSort::BvInt { bits: 8, signed: true }),
            ScalarKind::U8 => Some(BvSort::BvInt { bits: 8, signed: false }),
            ScalarKind::I16 => Some(BvSort::BvInt { bits: 16, signed: true }),
            ScalarKind::U16 => Some(BvSort::BvInt { bits: 16, signed: false }),
            ScalarKind::I32 => Some(BvSort::BvInt { bits: 32, signed: true }),
            ScalarKind::U32 => Some(BvSort::BvInt { bits: 32, signed: false }),
            ScalarKind::I64 => Some(BvSort::I64),
            ScalarKind::U64 => Some(BvSort::U64),
            _ => None,
        }
    }

    fn as_str(self) -> &'static str {
        match self {
            BvSort::BvInt { .. } => "(_ BitVec 64)",
            BvSort::Bool => "Bool",
        }
    }

    fn is_bv(self) -> bool {
        matches!(self, BvSort::BvInt { .. })
    }

    /// True ONLY for 64-bit unsigned (`UInt64`/`USize`), whose sign bit (bit 63) is magnitude.
    /// Sub-64-bit unsigned types (`UInt8`/`UInt16`/`UInt32`) fit strictly inside `[0, i64::MAX]`
    /// and interoperate with signed comparisons while preserving their exact narrow width for
    /// width-sensitive operations like `~` (`BitNot`).
    fn is_unsigned_64(self) -> bool {
        matches!(self, BvSort::BvInt { bits: 64, signed: false })
    }

    fn is_unsigned(self) -> bool {
        matches!(self, BvSort::BvInt { signed: false, .. })
    }
}

struct BvEncoder<'a> {
    q: &'a SmtQuery,
    referenced_vars: BTreeMap<String, BvSort>,
    referenced_fns: BTreeSet<String>,
    /// Exact SMT-LIB2 `QF_BV` no-overflow / shift-in-range predicates for checked arithmetic ops
    /// encoded outside `wrapping` contexts. Must be proved valid before trusting `Proved`, and
    /// asserted when extracting a `Counterexample`.
    checked_no_ovf: Vec<String>,
    /// Local SSA counter for straight-line `var` / `=` rebindings inside pure blocks.
    ssa_counter: usize,
    /// Active wrapping-arithmetic mode (suppresses checked-overflow side obligations).
    in_wrapping: bool,
    /// Optional known bitfield type name for encoded local variables.
    local_bitfields: BTreeMap<String, String>,
}

impl<'a> BvEncoder<'a> {
    fn new(q: &'a SmtQuery) -> Self {
        Self {
            q,
            referenced_vars: BTreeMap::new(),
            referenced_fns: BTreeSet::new(),
            checked_no_ovf: Vec::new(),
            ssa_counter: 0,
            in_wrapping: false,
            local_bitfields: BTreeMap::new(),
        }
    }

    fn fresh_ssa(&mut self, base: &str) -> String {
        self.ssa_counter += 1;
        format!("__bv_ssa_{}_{}", base, self.ssa_counter)
    }

    fn resolve_scalar_name(&self, ty: &TypeExpr) -> Option<String> {
        let mut cur = ty.clone();
        for _ in 0..8 {
            match cur {
                TypeExpr::Named { name, args, .. } => {
                    if let Some(alias) = self.q.type_aliases.get(&name) {
                        cur = taut_syntax::instantiate_alias_base(alias, &args);
                        continue;
                    }
                    if args.is_empty() {
                        if let Some(bfl) = self.q.bitfields.get(&name) {
                            return Some(format!("{:?}", bfl.backing));
                        }
                        return Some(name);
                    }
                    return None;
                }
                _ => return None,
            }
        }
        None
    }

    fn bitfield_name_of_ty(&self, ty: &TypeExpr) -> Option<String> {
        if let TypeExpr::Named { name, args, .. } = ty
            && args.is_empty()
            && self.q.bitfields.contains_key(name)
        {
            return Some(name.clone());
        }
        None
    }

    fn bitfield_sort(bfl: &BitfieldLayout) -> BvSort {
        BvSort::from_scalar_kind(bfl.backing).unwrap_or(BvSort::I64)
    }

    fn var_int_bv_sort(&self, name: &str) -> Result<BvSort, String> {
        if let Some(&sk) = self.q.int_var_kinds.get(name)
            && let Some(bs) = BvSort::from_scalar_kind(sk)
        {
            return Ok(bs);
        }
        if self.q.uint64_vars.contains(name) {
            return Ok(BvSort::U64);
        }
        if name.starts_with("__len__") || name.starts_with("__tag__") {
            return Ok(BvSort::I64);
        }
        Err(format!("unknown integer scalar width for `{}` in QF_BV", name))
    }

    /// Normalizes a 64-bit bitvector expression back into the exact width/signedness
    /// representation of `sort` (masking narrow unsigned values, sign-extending narrow signed values).
    fn normalize_bv_sort(expr_s: String, sort: BvSort) -> String {
        match sort {
            BvSort::BvInt { bits, signed: false } if bits < 64 => {
                let mask = (1u64 << bits) - 1;
                format!("(bvand {} {})", expr_s, Self::fmt_bv64_u64(mask))
            }
            BvSort::BvInt { bits, signed: true } if bits < 64 => {
                format!(
                    "((_ sign_extend {}) ((_ extract {} 0) {}))",
                    64 - bits,
                    bits - 1,
                    expr_s
                )
            }
            _ => expr_s,
        }
    }

    fn bitfield_backing_mask(bfl: &BitfieldLayout) -> Option<u64> {
        let bits = bfl.backing.byte_size() * 8;
        if bits == 64 {
            None
        } else if bits > 0 && bits < 64 {
            Some((1u64 << bits) - 1)
        } else {
            None
        }
    }

    fn ty_to_bv_sort(&self, ty: &TypeExpr) -> Result<BvSort, String> {
        if let Some(bfn) = self.bitfield_name_of_ty(ty)
            && let Some(bfl) = self.q.bitfields.get(&bfn)
        {
            return Ok(Self::bitfield_sort(bfl));
        }
        let Some(name) = self.resolve_scalar_name(ty) else {
            return Err("non-scalar type in QF_BV".into());
        };
        match name.as_str() {
            "Bool" => Ok(BvSort::Bool),
            "USize" if self.q.ptr_width_bits == 32 => {
                Ok(BvSort::BvInt { bits: 32, signed: false })
            }
            "ISize" if self.q.ptr_width_bits == 32 => {
                Ok(BvSort::BvInt { bits: 32, signed: true })
            }
            "UInt64" | "USize" | "U64" => Ok(BvSort::U64),
            "Int" | "Int64" | "ISize" | "I64" => Ok(BvSort::I64),
            "UInt32" | "U32" => Ok(BvSort::BvInt { bits: 32, signed: false }),
            "UInt16" | "U16" => Ok(BvSort::BvInt { bits: 16, signed: false }),
            "UInt8" | "Byte" | "U8" => Ok(BvSort::BvInt { bits: 8, signed: false }),
            "Int32" | "I32" => Ok(BvSort::BvInt { bits: 32, signed: true }),
            "Int16" | "I16" => Ok(BvSort::BvInt { bits: 16, signed: true }),
            "Int8" | "I8" => Ok(BvSort::BvInt { bits: 8, signed: true }),
            _ => Err(format!("type `{}` unsupported in exact QF_BV", name)),
        }
    }

    fn fmt_bv64(val: i64) -> String {
        format!("#x{:016x}", val as u64)
    }

    fn fmt_bv64_u64(val: u64) -> String {
        format!("#x{:016x}", val)
    }

    /// Recognizes the checker's synthetic `u64::MAX` AST (`i64::MAX + (i64::MAX + 1)`).
    fn is_u64_max_expr(expr: &Expr) -> bool {
        if let ExprKind::Binary {
            op: BinOp::Add,
            left,
            right,
        } = &expr.kind
            && matches!(left.kind, ExprKind::Int(n) if n == i64::MAX)
            && let ExprKind::Binary {
                op: BinOp::Add,
                left: rl,
                right: rr,
            } = &right.kind
            && matches!(rl.kind, ExprKind::Int(n) if n == i64::MAX)
            && matches!(rr.kind, ExprKind::Int(1))
        {
            return true;
        }
        false
    }

    fn is_nonneg_int_lit(expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Int(n) => *n >= 0,
            ExprKind::Cast { expr: inner, .. } => Self::is_nonneg_int_lit(inner),
            _ => Self::is_u64_max_expr(expr),
        }
    }

    fn encode_const_shift(expr: &Expr) -> Option<u32> {
        match &expr.kind {
            ExprKind::Int(k) if (0..=63).contains(k) => Some(*k as u32),
            ExprKind::Cast { expr: inner, .. } => Self::encode_const_shift(inner),
            _ => None,
        }
    }

    fn push_checked_arith_no_ovf(&mut self, op: BinOp, ls: &str, rs: &str, unsigned: bool) {
        if self.in_wrapping {
            return;
        }
        let guard = match (op, unsigned) {
            (BinOp::Add, false) => format!(
                "(let ((__ov (bvadd ((_ sign_extend 1) {}) ((_ sign_extend 1) {})))) (= ((_ extract 64 64) __ov) ((_ extract 63 63) __ov)))",
                ls, rs
            ),
            (BinOp::Add, true) => format!(
                "(= ((_ extract 64 64) (bvadd ((_ zero_extend 1) {}) ((_ zero_extend 1) {}))) #b0)",
                ls, rs
            ),
            (BinOp::Sub, false) => format!(
                "(let ((__ov (bvsub ((_ sign_extend 1) {}) ((_ sign_extend 1) {})))) (= ((_ extract 64 64) __ov) ((_ extract 63 63) __ov)))",
                ls, rs
            ),
            (BinOp::Sub, true) => format!("(bvuge {} {})", ls, rs),
            (BinOp::Mul, false) => format!(
                "(= ((_ sign_extend 64) (bvmul {} {})) (bvmul ((_ sign_extend 64) {}) ((_ sign_extend 64) {})))",
                ls, rs, ls, rs
            ),
            (BinOp::Mul, true) => format!(
                "(= ((_ zero_extend 64) (bvmul {} {})) (bvmul ((_ zero_extend 64) {}) ((_ zero_extend 64) {})))",
                ls, rs, ls, rs
            ),
            _ => return,
        };
        self.checked_no_ovf.push(guard);
    }

    fn unify_bv_pair_sort(
        left: &Expr,
        l_sort: BvSort,
        right: &Expr,
        r_sort: BvSort,
    ) -> Result<BvSort, String> {
        if !l_sort.is_bv() || !r_sort.is_bv() {
            return Err("expected 64-bit BV operands".into());
        }
        if l_sort == r_sort {
            return Ok(l_sort);
        }
        // A non-negative integer literal (e.g. `0`, `0xFFFF`, `16`) adapts cleanly to `U64`.
        if l_sort.is_unsigned_64() && Self::is_nonneg_int_lit(right) {
            return Ok(BvSort::U64);
        }
        if r_sort.is_unsigned_64() && Self::is_nonneg_int_lit(left) {
            return Ok(BvSort::U64);
        }
        if !l_sort.is_unsigned_64() && !r_sort.is_unsigned_64() {
            // Preserve narrow type when combined with an untyped integer literal.
            if matches!(right.kind, ExprKind::Int(_)) {
                return Ok(l_sort);
            }
            if matches!(left.kind, ExprKind::Int(_)) {
                return Ok(r_sort);
            }
            return Ok(BvSort::I64);
        }
        Err("ambiguous mixed signed/unsigned 64-bit operands in QF_BV".into())
    }

    fn encode_block(
        &mut self,
        blk: &Block,
        subst: &BTreeMap<String, String>,
        locals: &BTreeMap<String, BvSort>,
    ) -> Result<(String, BvSort), String> {
        let tail = blk
            .tail
            .as_deref()
            .ok_or_else(|| "block without tail in QF_BV".to_string())?;
        if blk.stmts.is_empty() {
            return self.encode_expr(tail, subst, locals);
        }
        let mut inner_subst = subst.clone();
        let mut inner_locals = locals.clone();
        let prev_bf = self.local_bitfields.clone();
        let mut bindings: Vec<(String, String)> = Vec::with_capacity(blk.stmts.len());
        for stmt in &blk.stmts {
            match stmt {
                Stmt::Let { name, ty, value, .. } => {
                    let (vs, mut v_sort) = self.encode_expr(value, &inner_subst, &inner_locals)?;
                    if let Some(t) = ty {
                        if let Ok(ts) = self.ty_to_bv_sort(t)
                            && ts.is_bv()
                            && v_sort.is_bv()
                        {
                            v_sort = ts;
                        }
                        if let Some(bfn) = self.bitfield_name_of_ty(t) {
                            self.local_bitfields.insert(name.clone(), bfn);
                        }
                    } else if let ExprKind::RecordLit { name: rname, .. } = &value.kind
                        && self.q.bitfields.contains_key(rname)
                    {
                        self.local_bitfields.insert(name.clone(), rname.clone());
                    }
                    let ssa = self.fresh_ssa(name);
                    inner_subst.insert(name.clone(), ssa.clone());
                    inner_locals.insert(ssa.clone(), v_sort);
                    bindings.push((smt_ident(&ssa), vs));
                }
                Stmt::Assign { target, op, value, .. } => {
                    let ExprKind::Ident(var) = &target.kind else {
                        return Err("non-ident assignment in QF_BV block".into());
                    };
                    let rhs_expr = match op {
                        AssignOp::Set => value.clone(),
                        _ => {
                            let bop = match op {
                                AssignOp::AddSet => BinOp::Add,
                                AssignOp::SubSet => BinOp::Sub,
                                AssignOp::MulSet => BinOp::Mul,
                                AssignOp::BitAndSet => BinOp::BitAnd,
                                AssignOp::BitOrSet => BinOp::BitOr,
                                AssignOp::BitXorSet => BinOp::BitXor,
                                AssignOp::ShlSet => BinOp::Shl,
                                AssignOp::ShrSet => BinOp::Shr,
                                _ => return Err("unsupported compound assignment in QF_BV".into()),
                            };
                            Expr {
                                kind: ExprKind::Binary {
                                    op: bop,
                                    left: Box::new(target.clone()),
                                    right: Box::new(value.clone()),
                                },
                                span: value.span,
                                id: value.id,
                            }
                        }
                    };
                    let (vs, v_sort) = self.encode_expr(&rhs_expr, &inner_subst, &inner_locals)?;
                    let ssa = self.fresh_ssa(var);
                    inner_subst.insert(var.clone(), ssa.clone());
                    inner_locals.insert(ssa.clone(), v_sort);
                    bindings.push((smt_ident(&ssa), vs));
                }
                Stmt::Return { value: Some(v), .. } => {
                    let (mut body_s, ret_sort) = self.encode_expr(v, &inner_subst, &inner_locals)?;
                    for (bname, bval) in bindings.into_iter().rev() {
                        body_s = format!("(let (({} {})) {})", bname, bval, body_s);
                    }
                    self.local_bitfields = prev_bf;
                    return Ok((body_s, ret_sort));
                }
                _ => {
                    self.local_bitfields = prev_bf;
                    return Err("unsupported statement in QF_BV block".into());
                }
            }
        }
        let res = self.encode_expr(tail, &inner_subst, &inner_locals);
        self.local_bitfields = prev_bf;
        let (mut body_s, ret_sort) = res?;
        for (bname, bval) in bindings.into_iter().rev() {
            body_s = format!("(let (({} {})) {})", bname, bval, body_s);
        }
        Ok((body_s, ret_sort))
    }

    fn encode_bitfield_pack(
        &mut self,
        bfl: &BitfieldLayout,
        fields: &[(String, Expr)],
        subst: &BTreeMap<String, String>,
        locals: &BTreeMap<String, BvSort>,
    ) -> Result<(String, BvSort), String> {
        let mut acc = Self::fmt_bv64(0);
        for (fname, fexpr) in fields {
            let fl = bfl
                .fields
                .iter()
                .find(|f| &f.name == fname)
                .ok_or_else(|| format!("unknown bitfield `{}`", fname))?;
            let (fs, fsort) = self.encode_expr(fexpr, subst, locals)?;
            let as_bv = match fsort {
                BvSort::Bool => format!("(ite {} {} {})", fs, Self::fmt_bv64(1), Self::fmt_bv64(0)),
                BvSort::BvInt { .. } => fs,
            };
            let masked = if fl.bit_width < 64 {
                format!("(bvand {} {})", as_bv, Self::fmt_bv64_u64(fl.mask))
            } else {
                as_bv
            };
            let shifted = if fl.bit_offset == 0 {
                masked
            } else {
                format!("(bvshl {} {})", masked, Self::fmt_bv64(fl.bit_offset as i64))
            };
            acc = if acc == Self::fmt_bv64(0) {
                shifted
            } else {
                format!("(bvor {} {})", acc, shifted)
            };
        }
        if let Some(bmask) = Self::bitfield_backing_mask(bfl) {
            acc = format!("(bvand {} {})", acc, Self::fmt_bv64_u64(bmask));
        }
        Ok((acc, Self::bitfield_sort(bfl)))
    }

    fn encode_expr(
        &mut self,
        expr: &Expr,
        subst: &BTreeMap<String, String>,
        locals: &BTreeMap<String, BvSort>,
    ) -> Result<(String, BvSort), String> {
        if Self::is_u64_max_expr(expr) {
            return Ok((Self::fmt_bv64_u64(u64::MAX), BvSort::U64));
        }
        match &expr.kind {
            ExprKind::Int(n) => Ok((Self::fmt_bv64(*n), BvSort::I64)),
            ExprKind::UnitValue { value, unit } => Ok((
                Self::fmt_bv64(taut_syntax::unit_value_scaled(*value, unit)),
                BvSort::I64,
            )),
            ExprKind::Bool(b) => Ok((if *b { "true" } else { "false" }.into(), BvSort::Bool)),
            ExprKind::Ident(raw) => {
                let mapped = subst.get(raw).map(String::as_str).unwrap_or(raw.as_str());
                if let Some(&ls) = locals.get(mapped) {
                    return Ok((smt_ident(mapped), ls));
                }
                if let Some(sort) = self.q.vars.get(mapped).copied() {
                    let bsort = match sort {
                        SmtSort::Int => self.var_int_bv_sort(mapped)?,
                        SmtSort::Bool => BvSort::Bool,
                        other => return Err(format!("non-BV sort {:?} for `{}`", other, mapped)),
                    };
                    self.referenced_vars.insert(mapped.to_string(), bsort);
                    return Ok((smt_ident(mapped), bsort));
                }
                if let Some(&cval) = self.q.const_ints.get(mapped) {
                    let bsort = self
                        .q
                        .int_var_kinds
                        .get(mapped)
                        .or_else(|| self.q.const_int_kinds.get(mapped))
                        .copied()
                        .and_then(BvSort::from_scalar_kind)
                        .ok_or_else(|| {
                            format!("unknown integer scalar width for const `{}` in QF_BV", mapped)
                        })?;
                    return Ok((Self::fmt_bv64(cval), bsort));
                }
                Err(format!("undeclared var `{}` in QF_BV", mapped))
            }
            ExprKind::Old(inner) => {
                let old_roots = derive_old_roots(&self.q.old_roots, &self.q.vars, &self.q.adt_vars);
                let mut imm_vars = self.q.immutable_vars.clone();
                imm_vars.extend(self.q.const_ints.keys().cloned());
                let declared_vars: BTreeSet<String> = self
                    .q
                    .vars
                    .keys()
                    .chain(self.q.adt_vars.keys())
                    .cloned()
                    .collect();
                let local_vec: Vec<String> = locals.keys().cloned().collect();
                let rew = with_active_old_scope(&old_roots, &imm_vars, &declared_vars, || {
                    with_active_local_binders(&local_vec, || {
                        rewrite_old_inner_expr(inner, subst, &self.q.type_aliases)
                    })
                })?;
                self.encode_expr(&rew, subst, locals)
            }
            ExprKind::Field { target, field } => {
                if let ExprKind::Ident(base) = &target.kind {
                    let mapped_base = subst.get(base).map(String::as_str).unwrap_or(base.as_str());
                    let flat_key = format!("{}.{}", mapped_base, field);
                    let flat_smt = smt_ident(&flat_key);
                    if let Some(&ls) = locals.get(&flat_key).or_else(|| locals.get(&flat_smt)) {
                        return Ok((flat_smt, ls));
                    }
                    let lookup_key = if self.q.vars.contains_key(&flat_key) {
                        Some(flat_key.as_str())
                    } else if self.q.vars.contains_key(&flat_smt) {
                        Some(flat_smt.as_str())
                    } else {
                        None
                    };
                    if let Some(lk) = lookup_key
                        && let Some(sort) = self.q.vars.get(lk).copied()
                    {
                        let bsort = match sort {
                            SmtSort::Int => self.var_int_bv_sort(lk)?,
                            SmtSort::Bool => BvSort::Bool,
                            other => {
                                return Err(format!("non-BV sort {:?} for `{}`", other, lk));
                            }
                        };
                        self.referenced_vars.insert(lk.to_string(), bsort);
                        return Ok((smt_ident(lk), bsort));
                    }
                    if let Some(bfn) = self.local_bitfields.get(base).cloned()
                        && let Some(bfl) = self.q.bitfields.get(&bfn)
                        && let Some(fl) = bfl.fields.iter().find(|f| &f.name == field)
                    {
                        let (ts, _) = self.encode_expr(target, subst, locals)?;
                        let shifted = if fl.bit_offset == 0 {
                            ts
                        } else {
                            format!("(bvlshr {} {})", ts, Self::fmt_bv64(fl.bit_offset as i64))
                        };
                        let masked = if fl.bit_width < 64 {
                            format!("(bvand {} {})", shifted, Self::fmt_bv64_u64(fl.mask))
                        } else {
                            shifted
                        };
                        return if fl.is_bool {
                            Ok((format!("(not (= {} {}))", masked, Self::fmt_bv64(0)), BvSort::Bool))
                        } else {
                            Ok((masked, Self::bitfield_sort(bfl)))
                        };
                    }
                }
                Err(format!("unsupported field access `.{}` in QF_BV", field))
            }
            ExprKind::RecordLit { name, fields, .. } => {
                if let Some(bfl) = self.q.bitfields.get(name) {
                    return self.encode_bitfield_pack(bfl, fields, subst, locals);
                }
                Err(format!("non-bitfield record `{}` unsupported in QF_BV", name))
            }
            ExprKind::Block(blk) => self.encode_block(blk, subst, locals),
            ExprKind::Wrapping(blk) => {
                let prev = self.in_wrapping;
                self.in_wrapping = true;
                let res = self.encode_block(blk, subst, locals);
                self.in_wrapping = prev;
                res
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch: Some(eb),
            } => {
                let (cs, c_sort) = self.encode_expr(cond, subst, locals)?;
                if c_sort != BvSort::Bool {
                    return Err("non-Bool condition in QF_BV if".into());
                }
                let (ts, t_sort) = self.encode_block(then_block, subst, locals)?;
                let (es, e_sort) = self.encode_expr(eb, subst, locals)?;
                let out_sort = if t_sort == e_sort {
                    t_sort
                } else if t_sort.is_bv() && e_sort.is_bv() {
                    let t_tail = then_block.tail.as_deref();
                    if t_sort.is_unsigned_64() && Self::is_nonneg_int_lit(eb) {
                        BvSort::U64
                    } else if e_sort.is_unsigned_64()
                        && t_tail.is_some_and(Self::is_nonneg_int_lit)
                    {
                        BvSort::U64
                    } else if !t_sort.is_unsigned_64() && !e_sort.is_unsigned_64() {
                        BvSort::I64
                    } else {
                        return Err("mismatched if branch signedness in QF_BV".into());
                    }
                } else {
                    return Err("mismatched if branch sorts in QF_BV".into());
                };
                Ok((format!("(ite {} {} {})", cs, ts, es), out_sort))
            }
            ExprKind::Match { scrutinee, arms } => {
                let (sc_s, sc_sort) = self.encode_expr(scrutinee, subst, locals)?;
                let mut acc: Option<(String, BvSort)> = None;
                for arm in arms.iter().rev() {
                    if arm.guard.is_some() || arm.patterns.is_empty() {
                        return Err("match arm guard/empty unsupported in QF_BV".into());
                    }
                    let (body_s, body_sort) = self.encode_expr(&arm.body, subst, locals)?;
                    if arm.patterns.iter().any(|p| matches!(p, Pattern::Wildcard(_))) {
                        acc = Some((body_s, body_sort));
                        continue;
                    }
                    let mut conds = Vec::with_capacity(arm.patterns.len());
                    for pat in &arm.patterns {
                        match pat {
                            Pattern::Int(n, _) if sc_sort.is_bv() => {
                                conds.push(format!("(= {} {})", sc_s, Self::fmt_bv64(*n)));
                            }
                            Pattern::Bool(b, _) if sc_sort == BvSort::Bool => {
                                conds.push(if *b {
                                    sc_s.clone()
                                } else {
                                    format!("(not {})", sc_s)
                                });
                            }
                            _ => return Err("unsupported match pattern in QF_BV".into()),
                        }
                    }
                    let cond = if conds.len() == 1 {
                        conds.pop().unwrap()
                    } else {
                        format!("(or {})", conds.join(" "))
                    };
                    if let Some((else_s, else_sort)) = acc {
                        if else_sort != body_sort {
                            return Err("mismatched match arm sorts in QF_BV".into());
                        }
                        acc = Some((format!("(ite {} {} {})", cond, body_s, else_s), body_sort));
                    } else {
                        acc = Some((body_s, body_sort));
                    }
                }
                acc.ok_or_else(|| "empty match in QF_BV".into())
            }
            ExprKind::Unary { op, expr: inner } => match op {
                UnOp::Not => {
                    let (s, sort) = self.encode_expr(inner, subst, locals)?;
                    if sort != BvSort::Bool {
                        return Err("logical not on non-Bool in QF_BV".into());
                    }
                    Ok((format!("(not {})", s), BvSort::Bool))
                }
                UnOp::BitNot => {
                    let (s, sort) = self.encode_expr(inner, subst, locals)?;
                    match sort {
                        BvSort::BvInt { bits, signed } => {
                            if !signed && bits < 64 {
                                let mask = (1u64 << bits) - 1;
                                Ok((
                                    format!("(bvand (bvnot {}) {})", s, Self::fmt_bv64_u64(mask)),
                                    sort,
                                ))
                            } else if signed && bits < 64 {
                                Ok((
                                    format!(
                                        "((_ sign_extend {}) ((_ extract {} 0) (bvnot {})))",
                                        64 - bits,
                                        bits - 1,
                                        s
                                    ),
                                    sort,
                                ))
                            } else {
                                Ok((format!("(bvnot {})", s), sort))
                            }
                        }
                        BvSort::Bool => Err("bitnot on non-BV in QF_BV".into()),
                    }
                }
                UnOp::Neg => {
                    if let ExprKind::Int(n) = inner.kind
                        && n != i64::MIN
                    {
                        return Ok((Self::fmt_bv64(-n), BvSort::I64));
                    }
                    let (s, sort) = self.encode_expr(inner, subst, locals)?;
                    if !sort.is_bv() || sort.is_unsigned() {
                        return Err("unary negation on non-signed-BV in QF_BV".into());
                    }
                    if !self.in_wrapping {
                        self.checked_no_ovf
                            .push(format!("(not (= {} #x8000000000000000))", s));
                    }
                    Ok((format!("(bvneg {})", s), sort))
                }
            },
            ExprKind::MatchPred { scrutinee, patterns } => {
                let desugared = taut_syntax::desugar_match_pred(scrutinee, patterns, expr.span, expr.id);
                self.encode_expr(&desugared, subst, locals)
            }
            ExprKind::Cast { expr: inner, ty, .. } => {
                let Some(tname) = self.resolve_scalar_name(ty) else {
                    return Err("non-scalar cast in QF_BV".into());
                };
                let (is, i_sort) = self.encode_expr(inner, subst, locals)?;
                if tname == "Bool" {
                    return match i_sort {
                        BvSort::Bool => Ok((is, BvSort::Bool)),
                        BvSort::BvInt { .. } => {
                            Ok((format!("(not (= {} {}))", is, Self::fmt_bv64(0)), BvSort::Bool))
                        }
                    };
                }
                let as_bv = match i_sort {
                    BvSort::BvInt { .. } => is,
                    BvSort::Bool => format!("(ite {} {} {})", is, Self::fmt_bv64(1), Self::fmt_bv64(0)),
                };
                match tname.as_str() {
                    "ISize" if self.q.ptr_width_bits == 32 => Ok((
                        format!("((_ sign_extend 32) ((_ extract 31 0) {}))", as_bv),
                        BvSort::BvInt { bits: 32, signed: true },
                    )),
                    "USize" if self.q.ptr_width_bits == 32 => Ok((
                        format!("(bvand {} #x00000000ffffffff)", as_bv),
                        BvSort::BvInt { bits: 32, signed: false },
                    )),
                    "Int" | "Int64" | "ISize" | "I64" => Ok((as_bv, BvSort::I64)),
                    "UInt64" | "USize" | "U64" => Ok((as_bv, BvSort::U64)),
                    "UInt32" | "U32" => Ok((
                        format!("(bvand {} #x00000000ffffffff)", as_bv),
                        BvSort::BvInt { bits: 32, signed: false },
                    )),
                    "UInt16" | "U16" => Ok((
                        format!("(bvand {} #x000000000000ffff)", as_bv),
                        BvSort::BvInt { bits: 16, signed: false },
                    )),
                    "UInt8" | "Byte" | "U8" => Ok((
                        format!("(bvand {} #x00000000000000ff)", as_bv),
                        BvSort::BvInt { bits: 8, signed: false },
                    )),
                    "Int32" | "I32" => Ok((
                        format!("((_ sign_extend 32) ((_ extract 31 0) {}))", as_bv),
                        BvSort::BvInt { bits: 32, signed: true },
                    )),
                    "Int16" | "I16" => Ok((
                        format!("((_ sign_extend 48) ((_ extract 15 0) {}))", as_bv),
                        BvSort::BvInt { bits: 16, signed: true },
                    )),
                    "Int8" | "I8" => Ok((
                        format!("((_ sign_extend 56) ((_ extract 7 0) {}))", as_bv),
                        BvSort::BvInt { bits: 8, signed: true },
                    )),
                    other => Err(format!("cast to `{}` unsupported in QF_BV", other)),
                }
            }
            ExprKind::Binary { op, left, right } => {
                match op {
                    BinOp::Shl => {
                        let (ls, l_sort) = self.encode_expr(left, subst, locals)?;
                        let BvSort::BvInt { bits, .. } = l_sort else {
                            return Err("shl on non-BV".into());
                        };
                        if let Some(k) = Self::encode_const_shift(right) {
                            if k >= bits as u32 {
                                return Err(format!("shift amount {} >= width {}", k, bits));
                            }
                            if k == 0 {
                                return Ok((ls, l_sort));
                            }
                            let shifted = format!("(bvshl {} {})", ls, Self::fmt_bv64(k as i64));
                            return Ok((Self::normalize_bv_sort(shifted, l_sort), l_sort));
                        }
                        let (rs, r_sort) = self.encode_expr(right, subst, locals)?;
                        if !r_sort.is_bv() {
                            return Err("shl amount non-BV".into());
                        }
                        self.checked_no_ovf
                            .push(format!("(bvult {} {})", rs, Self::fmt_bv64(bits as i64)));
                        let shifted = format!("(bvshl {} {})", ls, rs);
                        return Ok((Self::normalize_bv_sort(shifted, l_sort), l_sort));
                    }
                    BinOp::Shr => {
                        let (ls, l_sort) = self.encode_expr(left, subst, locals)?;
                        let BvSort::BvInt { bits, signed } = l_sort else {
                            return Err("shr on non-BV".into());
                        };
                        let shift_op = if !signed { "bvlshr" } else { "bvashr" };
                        if let Some(k) = Self::encode_const_shift(right) {
                            if k >= bits as u32 {
                                return Err(format!("shift amount {} >= width {}", k, bits));
                            }
                            if k == 0 {
                                return Ok((ls, l_sort));
                            }
                            return Ok((
                                format!("({} {} {})", shift_op, ls, Self::fmt_bv64(k as i64)),
                                l_sort,
                            ));
                        }
                        let (rs, r_sort) = self.encode_expr(right, subst, locals)?;
                        if !r_sort.is_bv() {
                            return Err("shr amount non-BV".into());
                        }
                        self.checked_no_ovf
                            .push(format!("(bvult {} {})", rs, Self::fmt_bv64(bits as i64)));
                        return Ok((format!("({} {} {})", shift_op, ls, rs), l_sort));
                    }
                    _ => {}
                }
                let (ls, l_sort) = self.encode_expr(left, subst, locals)?;
                let (rs, r_sort) = self.encode_expr(right, subst, locals)?;
                match op {
                    BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                        if !l_sort.is_bv() || !r_sort.is_bv() {
                            return Err("bitwise op on non-BV".into());
                        }
                        let out_sort = if l_sort == r_sort {
                            l_sort
                        } else if l_sort.is_unsigned_64() || r_sort.is_unsigned_64() {
                            BvSort::U64
                        } else if matches!(right.kind, ExprKind::Int(_)) {
                            l_sort
                        } else if matches!(left.kind, ExprKind::Int(_)) {
                            r_sort
                        } else {
                            BvSort::I64
                        };
                        let sym = match op {
                            BinOp::BitAnd => "bvand",
                            BinOp::BitOr => "bvor",
                            BinOp::BitXor => "bvxor",
                            _ => unreachable!(),
                        };
                        Ok((format!("({} {} {})", sym, ls, rs), out_sort))
                    }
                    BinOp::Add | BinOp::Sub | BinOp::Mul => {
                        let out_sort = Self::unify_bv_pair_sort(left, l_sort, right, r_sort)?;
                        self.push_checked_arith_no_ovf(*op, &ls, &rs, out_sort.is_unsigned_64());
                        let sym = match op {
                            BinOp::Add => "bvadd",
                            BinOp::Sub => "bvsub",
                            BinOp::Mul => "bvmul",
                            _ => unreachable!(),
                        };
                        let raw = format!("({} {} {})", sym, ls, rs);
                        if let BvSort::BvInt { bits, .. } = out_sort
                            && bits < 64
                        {
                            let norm = Self::normalize_bv_sort(raw.clone(), out_sort);
                            if self.in_wrapping {
                                return Ok((norm, out_sort));
                            }
                            self.checked_no_ovf.push(format!("(= {} {})", norm, raw));
                        }
                        Ok((raw, out_sort))
                    }
                    BinOp::And | BinOp::Or | BinOp::Implies => {
                        if l_sort != BvSort::Bool || r_sort != BvSort::Bool {
                            return Err("boolean connective on non-Bool in QF_BV".into());
                        }
                        let sym = match op {
                            BinOp::And => "and",
                            BinOp::Or => "or",
                            BinOp::Implies => "=>",
                            _ => unreachable!(),
                        };
                        Ok((format!("({} {} {})", sym, ls, rs), BvSort::Bool))
                    }
                    BinOp::Eq | BinOp::Ne => {
                        let ok_sorts = l_sort == r_sort
                            || (l_sort.is_bv()
                                && r_sort.is_bv()
                                && Self::unify_bv_pair_sort(left, l_sort, right, r_sort).is_ok());
                        if !ok_sorts {
                            return Err("mismatched equality sorts in QF_BV".into());
                        }
                        if matches!(op, BinOp::Eq) {
                            Ok((format!("(= {} {})", ls, rs), BvSort::Bool))
                        } else {
                            Ok((format!("(not (= {} {}))", ls, rs), BvSort::Bool))
                        }
                    }
                    BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        let cmp_sort = Self::unify_bv_pair_sort(left, l_sort, right, r_sort)?;
                        let sym = match (op, cmp_sort.is_unsigned_64()) {
                            (BinOp::Lt, false) => "bvslt",
                            (BinOp::Le, false) => "bvsle",
                            (BinOp::Gt, false) => "bvsgt",
                            (BinOp::Ge, false) => "bvsge",
                            (BinOp::Lt, true) => "bvult",
                            (BinOp::Le, true) => "bvule",
                            (BinOp::Gt, true) => "bvugt",
                            (BinOp::Ge, true) => "bvuge",
                            _ => unreachable!(),
                        };
                        Ok((format!("({} {} {})", sym, ls, rs), BvSort::Bool))
                    }
                    _ => Err(format!("operator {:?} unsupported in exact QF_BV", op)),
                }
            }
            ExprKind::Call { callee, args } => {
                // Static method calls on bitfields (`ObMeta.from_raw(raw)`) and scalar wrapping methods (`x.wrapping_add(y)` / `m.raw()`)
                if let ExprKind::Field { target, field } = &callee.kind {
                    if let ExprKind::Ident(tname) = &target.kind
                        && field == "from_raw"
                        && args.len() == 1
                        && let Some(bfl) = self.q.bitfields.get(tname)
                    {
                        let (rs, rsort) = self.encode_expr(&args[0].value, subst, locals)?;
                        if !rsort.is_bv() {
                            return Err("from_raw on non-BV".into());
                        }
                        let masked = if let Some(bmask) = Self::bitfield_backing_mask(bfl) {
                            format!("(bvand {} {})", rs, Self::fmt_bv64_u64(bmask))
                        } else {
                            rs
                        };
                        return Ok((masked, Self::bitfield_sort(bfl)));
                    }
                    if field == "raw" && args.is_empty() {
                        let (rs, rsort) = self.encode_expr(target, subst, locals)?;
                        if rsort.is_bv() {
                            return Ok((rs, rsort));
                        }
                    }
                    if matches!(field.as_str(), "from" | "new") && args.len() == 1 {
                        let distinct_name = match &target.kind {
                            ExprKind::Ident(n) => Some(n.as_str()),
                            ExprKind::GenericInst { expr: inner, .. } => match &inner.kind {
                                ExprKind::Ident(n) => Some(n.as_str()),
                                _ => None,
                            },
                            _ => None,
                        };
                        if let Some(dname) = distinct_name
                            && let Some(ta) = self.q.type_aliases.get(dname)
                            && ta.is_distinct
                            && !self.q.adt_registry.is_distinct_ctor_overridden(dname, field)
                        {
                            let target_sort = self.ty_to_bv_sort(&ta.base)?;
                            let (rs, rsort) = self.encode_expr(&args[0].value, subst, locals)?;
                            if rsort.is_bv() {
                                return Ok((Self::normalize_bv_sort(rs, target_sort), target_sort));
                            }
                        }
                    }
                    if matches!(
                        field.as_str(),
                        "wrapping_add" | "wrapping_sub" | "wrapping_mul"
                    ) && args.len() == 1
                    {
                        let (ls, l_sort) = self.encode_expr(target, subst, locals)?;
                        let (rs, r_sort) = self.encode_expr(&args[0].value, subst, locals)?;
                        let out_sort =
                            Self::unify_bv_pair_sort(target, l_sort, &args[0].value, r_sort)?;
                        let sym = match field.as_str() {
                            "wrapping_add" => "bvadd",
                            "wrapping_sub" => "bvsub",
                            "wrapping_mul" => "bvmul",
                            _ => unreachable!(),
                        };
                        return Ok((format!("({} {} {})", sym, ls, rs), out_sort));
                    }
                    return Err(format!("unsupported method call `.{}` in QF_BV", field));
                }
                let ExprKind::Ident(fname) = &callee.kind else {
                    return Err("non-identifier call in QF_BV".into());
                };
                if fname == "__smt_bind_eq" && args.len() == 2 {
                    let (ls, l_sort) = self.encode_expr(&args[0].value, subst, locals)?;
                    let (rs, r_sort) = self.encode_expr(&args[1].value, subst, locals)?;
                    if l_sort != r_sort && !(l_sort.is_bv() && r_sort.is_bv()) {
                        return Err("mismatched __smt_bind_eq sorts in QF_BV".into());
                    }
                    return Ok((format!("(= {} {})", ls, rs), BvSort::Bool));
                }
                if matches!(
                    fname.as_str(),
                    "wrapping_add" | "wrapping_sub" | "wrapping_mul"
                ) && args.len() == 2
                {
                    let (ls, l_sort) = self.encode_expr(&args[0].value, subst, locals)?;
                    let (rs, r_sort) = self.encode_expr(&args[1].value, subst, locals)?;
                    let out_sort =
                        Self::unify_bv_pair_sort(&args[0].value, l_sort, &args[1].value, r_sort)?;
                    let sym = match fname.as_str() {
                        "wrapping_add" => "bvadd",
                        "wrapping_sub" => "bvsub",
                        "wrapping_mul" => "bvmul",
                        _ => unreachable!(),
                    };
                    return Ok((format!("({} {} {})", sym, ls, rs), out_sort));
                }
                let f = self
                    .q
                    .pure_fns
                    .get(fname)
                    .ok_or_else(|| format!("unknown callee `{}` in QF_BV", fname))?;
                if self.q.is_effectively_opaque(f) {
                    return Err(format!("opaque/recursive callee `{}` in QF_BV", fname));
                }
                let slots = resolve_call_args(&f.params, args, expr.span)
                    .map_err(|_| format!("arity mismatch calling `{}` in QF_BV", fname))?;
                let ret_sort = f
                    .ret_ty
                    .as_ref()
                    .ok_or_else(|| format!("missing return type on `{}` in QF_BV", fname))
                    .and_then(|rt| self.ty_to_bv_sort(rt))?;
                let mut enc_args = Vec::with_capacity(slots.len());
                for (p, s) in f.params.iter().zip(slots.iter()) {
                    let p_sort = self.ty_to_bv_sort(&p.ty)?;
                    let (a_s, a_sort) = self.encode_expr(&s.arg.value, subst, locals)?;
                    let compatible = a_sort == p_sort
                        || (a_sort.is_bv()
                            && p_sort.is_bv()
                            && (a_sort.is_unsigned_64() == p_sort.is_unsigned_64()
                                || (p_sort.is_unsigned_64()
                                    && Self::is_nonneg_int_lit(&s.arg.value))));
                    if !compatible {
                        return Err(format!("arg sort mismatch calling `{}` in QF_BV", fname));
                    }
                    enc_args.push(a_s);
                }
                self.referenced_fns.insert(fname.clone());
                let call_str = if enc_args.is_empty() {
                    smt_ident(fname)
                } else {
                    format!("({} {})", smt_ident(fname), enc_args.join(" "))
                };
                Ok((call_str, ret_sort))
            }
            _ => Err("unsupported expression in QF_BV".into()),
        }
    }
}

fn expr_contains_bitwise_op_rec(
    expr: &Expr,
    pure_fns: &BTreeMap<String, FnDecl>,
    bitfields: &BTreeMap<String, BitfieldLayout>,
    visited: &mut BTreeSet<String>,
) -> bool {
    struct BitwiseOpFinder<'a> {
        pure_fns: &'a BTreeMap<String, FnDecl>,
        bitfields: &'a BTreeMap<String, BitfieldLayout>,
        visited: &'a mut BTreeSet<String>,
        found: bool,
    }
    impl<'ast> AstVisitor<'ast> for BitwiseOpFinder<'_> {
        fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
        fn visit_stmt(&mut self, stmt: &'ast Stmt) {
            if !self.found
                && let Stmt::Let { value, .. }
                | Stmt::Assign { value, .. }
                | Stmt::Return { value: Some(value), .. } = stmt
            {
                self.visit_expr(value);
            }
        }
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if self.found {
                return;
            }
            match &expr.kind {
                ExprKind::Binary {
                    op: BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr,
                    ..
                }
                | ExprKind::Unary { op: UnOp::BitNot, .. }
                | ExprKind::Cast { mode: taut_syntax::CastMode::Wrapping, .. }
                | ExprKind::Wrapping(_) => self.found = true,
                ExprKind::RecordLit { name, .. } if self.bitfields.contains_key(name) => {
                    self.found = true;
                }
                ExprKind::Match { scrutinee, arms } => {
                    self.visit_expr(scrutinee);
                    arms.iter().for_each(|a| self.visit_expr(&a.body));
                }
                ExprKind::Call { callee, args } => {
                    if let ExprKind::Field { target, field } = &callee.kind {
                        if matches!(
                            field.as_str(),
                            "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "raw" | "from_raw"
                        ) {
                            self.found = true;
                            return;
                        }
                        self.visit_expr(target);
                        if self.found {
                            return;
                        }
                    }
                    for a in args {
                        self.visit_expr(&a.value);
                        if self.found {
                            return;
                        }
                    }
                    if let ExprKind::Ident(fname) = &callee.kind {
                        if matches!(fname.as_str(), "wrapping_add" | "wrapping_sub" | "wrapping_mul")
                        {
                            self.found = true;
                        } else if self.visited.insert(fname.clone())
                            && let Some(f) = self.pure_fns.get(fname)
                        {
                            self.visit_block(&f.body);
                        }
                    }
                }
                ExprKind::Binary { .. }
                | ExprKind::Unary { .. }
                | ExprKind::Cast { .. }
                | ExprKind::MatchPred { .. }
                | ExprKind::RecordLit { .. }
                | ExprKind::If { .. }
                | ExprKind::Block(_) => walk_expr(self, expr),
                _ => {}
            }
        }
    }
    let mut f = BitwiseOpFinder { pure_fns, bitfields, visited, found: false };
    f.visit_expr(expr);
    f.found
}

/// Returns `true` when the query's goal, bindings, premises, or transitively called pure helpers
/// contain bitwise, bit-packing, bitfield, or wrapping operations suited for exact 64-bit `QF_BV`.
pub(super) fn query_prefers_qfbv(q: &SmtQuery) -> bool {
    if q.uses_ieee_fp()
        || !q.adt_vars.is_empty()
        || q.goal.contains("TautAdt_")
        || q.goal.contains("TautCtor_")
        || q.premises
            .iter()
            .any(|p| p.contains("TautAdt_") || p.contains("TautCtor_"))
    {
        return false;
    }
    let Some((goal_expr, _)) = q.raw_goal.as_ref() else {
        return false;
    };
    let mut visited = BTreeSet::new();
    expr_contains_bitwise_op_rec(goal_expr, &q.pure_fns, &q.bitfields, &mut visited)
        || q.raw_bindings
            .iter()
            .any(|(_, e, _)| expr_contains_bitwise_op_rec(e, &q.pure_fns, &q.bitfields, &mut visited))
        || q.raw_premises
            .iter()
            .any(|(e, _)| expr_contains_bitwise_op_rec(e, &q.pure_fns, &q.bitfields, &mut visited))
}

fn format_qfbv_counterexample(
    mut ce: BTreeMap<String, String>,
    uint64_vars: &BTreeSet<String>,
) -> BTreeMap<String, String> {
    for (k, v) in ce.iter_mut() {
        if uint64_vars.contains(k)
            && let Ok(signed) = v.parse::<i64>()
            && signed < 0
        {
            *v = (signed as u64).to_string();
        }
    }
    ce
}

/// Rewrites `@ffi.repr(<IntTy>)` `: N` bitfield `RecordLit` and `<Bf>.from_raw(e)` expressions
/// into equivalent shift-mask-OR AST so `(set-logic ALL)` fallback encoding stays aligned with
/// `QF_BV` and `add_binding_eq` preserves bitfield bindings in `raw_bindings` (`DEF-66`).
pub(super) fn expand_bitfield_expr_for_smt(
    bitfields: &BTreeMap<String, BitfieldLayout>,
    expr: &Expr,
) -> Expr {
    if bitfields.is_empty() {
        return expr.clone();
    }
    struct BitfieldExpander<'a>(&'a BTreeMap<String, BitfieldLayout>);
    impl AstMutVisitor for BitfieldExpander<'_> {
        fn visit_type_expr_mut(&mut self, _: &mut TypeExpr) {}
        fn visit_block_mut(&mut self, block: &mut Block) {
            if let Some(t) = &mut block.tail {
                self.visit_expr_mut(t);
            }
        }
        fn visit_expr_mut(&mut self, expr: &mut Expr) {
            let sp = expr.span;
            let mk_int = |n: i64| Expr { kind: ExprKind::Int(n), span: sp, id: Default::default() };
            let mk_bin = |op: BinOp, l: Expr, r: Expr| Expr {
                kind: ExprKind::Binary { op, left: Box::new(l), right: Box::new(r) },
                span: sp,
                id: Default::default(),
            };
            match &mut expr.kind {
                ExprKind::RecordLit { name, fields, .. } if self.0.contains_key(name) => {
                    let bfl = &self.0[name];
                    let mut acc: Option<Expr> = None;
                    for (fname, fexpr) in fields.iter_mut() {
                        let Some(fl) = bfl.fields.iter().find(|f| &f.name == fname) else {
                            continue;
                        };
                        self.visit_expr_mut(fexpr);
                        let inner = fexpr.clone();
                        let as_int = if fl.is_bool {
                            Expr {
                                kind: ExprKind::If {
                                    cond: Box::new(inner),
                                    then_block: Block {
                                        stmts: vec![],
                                        tail: Some(Box::new(mk_int(1))),
                                        span: sp,
                                    },
                                    else_branch: Some(Box::new(mk_int(0))),
                                },
                                span: sp,
                                id: Default::default(),
                            }
                        } else {
                            inner
                        };
                        let masked = if fl.bit_width < 64 && fl.mask <= i64::MAX as u64 {
                            mk_bin(BinOp::BitAnd, as_int, mk_int(fl.mask as i64))
                        } else {
                            as_int
                        };
                        let shifted = if fl.bit_offset == 0 {
                            masked
                        } else {
                            mk_bin(BinOp::Shl, masked, mk_int(fl.bit_offset as i64))
                        };
                        acc = Some(match acc {
                            None => shifted,
                            Some(prev) => mk_bin(BinOp::BitOr, prev, shifted),
                        });
                    }
                    let packed = acc.unwrap_or_else(|| mk_int(0));
                    *expr = if bfl.backing.bit_width() < 64 {
                        mk_bin(BinOp::BitAnd, packed, mk_int(bfl.backing.mask_u64() as i64))
                    } else {
                        packed
                    };
                }
                ExprKind::Call { callee, args } => {
                    if let ExprKind::Field { target, field } = &mut callee.kind {
                        if field == "from_raw"
                            && args.len() == 1
                            && let ExprKind::Ident(tn) = &target.kind
                            && let Some(bfl) = self.0.get(tn)
                        {
                            self.visit_expr_mut(&mut args[0].value);
                            let inner = args[0].value.clone();
                            *expr = if bfl.backing.bit_width() < 64 {
                                mk_bin(BinOp::BitAnd, inner, mk_int(bfl.backing.mask_u64() as i64))
                            } else {
                                inner
                            };
                            return;
                        }
                        if field == "raw" && args.is_empty() {
                            self.visit_expr_mut(target);
                            *expr = target.as_ref().clone();
                            return;
                        }
                    }
                    walk_expr_mut(self, expr);
                }
                ExprKind::Binary { .. }
                | ExprKind::Unary { .. }
                | ExprKind::Cast { .. }
                | ExprKind::MatchPred { .. }
                | ExprKind::If { .. } => walk_expr_mut(self, expr),
                _ => {}
            }
        }
    }
    let mut out = expr.clone();
    BitfieldExpander(bitfields).visit_expr_mut(&mut out);
    out
}

/// Attempts to solve a bitwise / bit-packing / bitfield `SmtQuery` in exact fixed-width `QF_BV`
/// (`(_ BitVec 64)` + `Bool`). Returns `None` if the query is outside the strictly exact
/// `QF_BV` fragment (so the caller falls back cleanly to `(set-logic ALL)`).
pub(super) fn try_solve_exact_qfbv(q: &SmtQuery) -> Option<SmtOutcome> {
    if !query_prefers_qfbv(q) {
        return None;
    }
    let (goal_expr, goal_subst) = q.raw_goal.as_ref()?;

    let mut enc = BvEncoder::new(q);
    let empty_locals = BTreeMap::new();
    let mut bv_assertions: Vec<String> = Vec::new();
    let mut all_premises_encoded =
        q.premises.len() == q.raw_premises.len() + q.raw_bindings.len();

    for (p, s) in &q.raw_premises {
        let ovf_before = enc.checked_no_ovf.len();
        match enc.encode_expr(p, s, &empty_locals) {
            Ok((ps, BvSort::Bool)) => bv_assertions.push(ps),
            _ => {
                enc.checked_no_ovf.truncate(ovf_before);
                all_premises_encoded = false;
            }
        }
    }
    for (lhs, rhs, s) in &q.raw_bindings {
        let lhs_sort = match q.vars.get(lhs).copied() {
            Some(SmtSort::Int) => match enc.var_int_bv_sort(lhs) {
                Ok(bs) => bs,
                Err(_) => {
                    all_premises_encoded = false;
                    continue;
                }
            },
            Some(SmtSort::Bool) => BvSort::Bool,
            _ => {
                all_premises_encoded = false;
                continue;
            }
        };
        let ovf_before = enc.checked_no_ovf.len();
        match enc.encode_expr(rhs, s, &empty_locals) {
            Ok((rs, r_sort)) if r_sort == lhs_sort || (r_sort.is_bv() && lhs_sort.is_bv()) => {
                enc.referenced_vars.insert(lhs.clone(), lhs_sort);
                bv_assertions.push(format!("(= {} {})", smt_ident(lhs), rs));
            }
            _ => {
                enc.checked_no_ovf.truncate(ovf_before);
                all_premises_encoded = false;
            }
        }
    }
    let (goal_s, goal_sort) = enc.encode_expr(goal_expr, goal_subst, &empty_locals).ok()?;
    if goal_sort != BvSort::Bool {
        return None;
    }

    // Transitively collect & topologically encode referenced non-recursive pure helper functions.
    let mut fn_worklist: Vec<String> = enc.referenced_fns.iter().cloned().collect();
    let mut all_fn_names: BTreeSet<String> = enc.referenced_fns.clone();
    while let Some(fname) = fn_worklist.pop() {
        let f = q.pure_fns.get(&fname)?;
        let mut deps = Vec::new();
        collect_calls_in_block(&f.body, &mut deps);
        if deps.iter().any(|d| d == &fname) {
            return None; // recursive pure fn outside pure QF_BV
        }
        for d in deps {
            if q.pure_fns.contains_key(&d) && all_fn_names.insert(d.clone()) {
                fn_worklist.push(d);
            }
        }
    }

    let subset: BTreeMap<String, FnDecl> = all_fn_names
        .iter()
        .filter_map(|n| q.pure_fns.get(n).map(|f| (n.clone(), f.clone())))
        .collect();
    let ordered = order_pure_fns(&subset);
    let mut fn_defs = String::new();
    for f in ordered {
        if q.is_effectively_opaque(&f) {
            return None;
        }
        let ret_sort = f.ret_ty.as_ref().and_then(|rt| enc.ty_to_bv_sort(rt).ok())?;
        let mut param_locals = BTreeMap::new();
        let mut param_sig = Vec::with_capacity(f.params.len());
        let prev_bf = enc.local_bitfields.clone();
        for p in &f.params {
            let ps = enc.ty_to_bv_sort(&p.ty).ok()?;
            param_locals.insert(p.name.clone(), ps);
            if let Some(bfn) = enc.bitfield_name_of_ty(&p.ty) {
                enc.local_bitfields.insert(p.name.clone(), bfn);
            }
            param_sig.push(format!("({} {})", smt_ident(&p.name), ps.as_str()));
        }
        let ovf_before = enc.checked_no_ovf.len();
        let body_res = enc.encode_block(&f.body, &BTreeMap::new(), &param_locals);
        enc.local_bitfields = prev_bf;
        let (body_s, body_sort) = body_res.ok()?;
        // Helper bodies must not depend on unguarded checked arithmetic (variables inside helper
        // scopes cannot be asserted globally at top-level without instantiation).
        if enc.checked_no_ovf.len() != ovf_before {
            return None;
        }
        if body_sort != ret_sort && !(body_sort.is_bv() && ret_sort.is_bv()) {
            return None;
        }
        fn_defs.push_str(&format!(
            "(define-fun {} ({}) {} {})\n",
            smt_ident(&f.name),
            param_sig.join(" "),
            ret_sort.as_str(),
            body_s
        ));
    }

    let mut preamble = String::new();
    preamble.push_str("(set-logic QF_BV)\n");
    preamble.push_str(&format!("(set-option :rlimit {})\n", q.rlimit));
    preamble.push_str(&format!(
        "(set-option :smt.random_seed {})\n",
        super::effective_smt_random_seed()
    ));
    preamble.push_str(&fn_defs);
    let mut model_vars: BTreeMap<String, SmtSort> = BTreeMap::new();
    for (vname, bsort) in &enc.referenced_vars {
        preamble.push_str(&format!(
            "(declare-const {} {})\n",
            smt_ident(vname),
            bsort.as_str()
        ));
        model_vars.insert(
            vname.clone(),
            match bsort {
                BvSort::BvInt { .. } => SmtSort::Int,
                BvSort::Bool => SmtSort::Bool,
            },
        );
    }
    for a in &bv_assertions {
        preamble.push_str(&format!("(assert {})\n", a));
    }

    let mut script = preamble.clone();
    script.push_str(&format!("(assert (not {}))\n", goal_s));
    script.push_str("(check-sat)\n");

    let fetch_model = q.need_model && !q.speculative;
    let bv_kind = if q.speculative { "bv_exact_spec" } else { "bv_exact" };
    match solve_raw_smtlib_with_ctx(
        &script,
        &model_vars,
        fetch_model,
        fetch_model,
        q.speculative,
        bv_kind,
        0,
    ) {
        SmtOutcome::Proved => {
            // Soundness gate: if any checked `+`/`-`/`*` or variable shift was encoded into 64-bit
            // BV, independently prove EVERY such op is overflow/range-safe under `bv_assertions`!
            if !enc.checked_no_ovf.is_empty() {
                let mut ovf_script = preamble;
                let all_ok = if enc.checked_no_ovf.len() == 1 {
                    enc.checked_no_ovf[0].clone()
                } else {
                    format!("(and {})", enc.checked_no_ovf.join(" "))
                };
                ovf_script.push_str(&format!("(assert (not {}))\n", all_ok));
                ovf_script.push_str("(check-sat)\n");
                if solve_raw_smtlib_with_ctx(
                    &ovf_script,
                    &BTreeMap::new(),
                    false,
                    false,
                    q.speculative,
                    "bv_ovf",
                    0,
                ) != SmtOutcome::Proved
                {
                    return None;
                }
            }
            Some(SmtOutcome::Proved)
        }
        SmtOutcome::Counterexample(ce) => {
            if !all_premises_encoded {
                return None;
            }
            if !enc.checked_no_ovf.is_empty() {
                // Ensure the counterexample does not rely on wraparound of a checked arithmetic op.
                let mut safe_ce_script = preamble;
                for g in &enc.checked_no_ovf {
                    safe_ce_script.push_str(&format!("(assert {})\n", g));
                }
                safe_ce_script.push_str(&format!("(assert (not {}))\n", goal_s));
                safe_ce_script.push_str("(check-sat)\n");
                return match solve_raw_smtlib_with_ctx(
                    &safe_ce_script,
                    &model_vars,
                    fetch_model,
                    fetch_model,
                    q.speculative,
                    "bv_ce",
                    0,
                ) {
                    SmtOutcome::Counterexample(safe_ce) => {
                        Some(SmtOutcome::Counterexample(format_qfbv_counterexample(
                            safe_ce,
                            &q.uint64_vars,
                        )))
                    }
                    _ => None,
                };
            }
            Some(SmtOutcome::Counterexample(format_qfbv_counterexample(
                ce,
                &q.uint64_vars,
            )))
        }
        SmtOutcome::Unknown(_) => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use taut_syntax::parse;

    #[test]
    fn qfbv_proves_aarch64_encoding_spindle_ob_meta_and_align_mask_and_refutes_mutants() {
        // 1. Kova AArch64 instruction-encoding bit-packing round-trip + mutant refutation
        let mut q_arm_ok = SmtQuery::new(BTreeMap::new());
        for v in ["opc", "rn", "rd", "insn"] {
            q_arm_ok.declare_int(v);
            q_arm_ok.set_int_var_kind(v, taut_syntax::ScalarKind::I64);
        }
        let prog_ok = parse(
            "fn f(opc Int, rn Int, rd Int) Int {\n\
                let insn = ((opc & 1023) << 21) | ((rn & 31) << 5) | (rd & 31)\n\
                insn\n\
            }\n",
        )
        .unwrap();
        let Item::Fn(f_ok) = &prog_ok.items[0] else { unreachable!() };
        let Stmt::Let { value: insn_expr, .. } = &f_ok.body.stmts[0] else { unreachable!() };
        let p_range = parse(
            "fn g(opc Int, rn Int, rd Int, insn Int) Bool {\n\
                (0 <= opc && opc <= 1023) && (0 <= rn && rn <= 31) && (0 <= rd && rd <= 31)\n\
            }\n",
        )
        .unwrap();
        let Item::Fn(fg) = &p_range.items[0] else { unreachable!() };
        q_arm_ok.add_premise_expr(fg.body.tail.as_deref().unwrap(), &BTreeMap::new()).unwrap();
        q_arm_ok.add_binding_eq("insn", insn_expr, &BTreeMap::new()).unwrap();
        let goal_ok = parse(
            "fn g(opc Int, rn Int, rd Int, insn Int) Bool {\n\
                (((insn >> 21) & 1023) == opc) && (((insn >> 5) & 31) == rn) && ((insn & 31) == rd)\n\
            }\n",
        )
        .unwrap();
        let Item::Fn(fgoal) = &goal_ok.items[0] else { unreachable!() };
        q_arm_ok.set_goal_expr(fgoal.body.tail.as_deref().unwrap(), &BTreeMap::new()).unwrap();
        assert_eq!(try_solve_exact_qfbv(&q_arm_ok), Some(SmtOutcome::Proved));

        // Mutant: swap rn and rd in encoding -> MUST refute with concrete counterexample!
        let mut q_arm_mut = SmtQuery::new(BTreeMap::new());
        for v in ["opc", "rn", "rd", "insn"] {
            q_arm_mut.declare_int(v);
            q_arm_mut.set_int_var_kind(v, taut_syntax::ScalarKind::I64);
        }
        q_arm_mut.add_premise_expr(fg.body.tail.as_deref().unwrap(), &BTreeMap::new()).unwrap();
        let prog_mut = parse(
            "fn f(opc Int, rn Int, rd Int) Int {\n\
                ((opc & 1023) << 21) | ((rd & 31) << 5) | (rn & 31)\n\
            }\n",
        )
        .unwrap();
        let Item::Fn(f_mut) = &prog_mut.items[0] else { unreachable!() };
        q_arm_mut.add_binding_eq("insn", f_mut.body.tail.as_deref().unwrap(), &BTreeMap::new()).unwrap();
        q_arm_mut.set_goal_expr(fgoal.body.tail.as_deref().unwrap(), &BTreeMap::new()).unwrap();
        match try_solve_exact_qfbv(&q_arm_mut) {
            Some(SmtOutcome::Counterexample(ce)) => {
                let rn_v: i64 = ce.get("rn").and_then(|s| s.parse().ok()).unwrap_or(0);
                let rd_v: i64 = ce.get("rd").and_then(|s| s.parse().ok()).unwrap_or(0);
                assert_ne!(rn_v, rd_v, "mutant counterexample must distinguish rn != rd: {:?}", ce);
            }
            other => panic!("expected concrete QF_BV Counterexample on mutant, got {:?}", other),
        }

        // 2. Spindle `ob_meta` 64-bit unsigned (`UInt64`) bit-packing `(kind & 0xFFFF) | (gc << 16)`
        let mut q_meta = SmtQuery::new(BTreeMap::new());
        for v in ["kind", "gc", "meta"] {
            q_meta.declare_int(v);
            q_meta.mark_uint64_var(v);
        }
        let p_meta = parse(
            "fn m(kind UInt64, gc UInt64, meta UInt64) Bool {\n\
                (kind <= 65535) && (gc <= 255)\n\
            }\n",
        )
        .unwrap();
        let Item::Fn(fm) = &p_meta.items[0] else { unreachable!() };
        let b_meta = parse(
            "fn m(kind UInt64, gc UInt64) UInt64 {\n\
                (kind & 65535) | (gc << 16)\n\
            }\n",
        )
        .unwrap();
        let Item::Fn(fbm) = &b_meta.items[0] else { unreachable!() };
        let g_meta = parse(
            "fn m(kind UInt64, gc UInt64, meta UInt64) Bool {\n\
                ((meta & 65535) == kind) && (((meta >> 16) & 255) == gc)\n\
            }\n",
        )
        .unwrap();
        let Item::Fn(fgm) = &g_meta.items[0] else { unreachable!() };
        q_meta.add_premise_expr(fm.body.tail.as_deref().unwrap(), &BTreeMap::new()).unwrap();
        q_meta.add_binding_eq("meta", fbm.body.tail.as_deref().unwrap(), &BTreeMap::new()).unwrap();
        q_meta.set_goal_expr(fgm.body.tail.as_deref().unwrap(), &BTreeMap::new()).unwrap();
        assert_eq!(try_solve_exact_qfbv(&q_meta), Some(SmtOutcome::Proved));

        // 3. Bounded arithmetic + bitmask `(x + 7) & ~7` proves 8-byte alignment & `>= x` in QF_BV!
        let mut q_align = SmtQuery::new(BTreeMap::new());
        q_align.declare_int("x");
        q_align.set_int_var_kind("x", taut_syntax::ScalarKind::I64);
        q_align.declare_int("aligned");
        q_align.set_int_var_kind("aligned", taut_syntax::ScalarKind::I64);
        let p_al = parse("fn a(x Int) Bool { 0 <= x && x <= 1000000 }").unwrap();
        let b_al = parse("fn a(x Int) Int { (x + 7) & (~7) }").unwrap();
        let g_al = parse("fn a(x Int, aligned Int) Bool { (aligned & 7) == 0 && aligned >= x && aligned <= x + 7 }").unwrap();
        let (Item::Fn(fpa), Item::Fn(fba), Item::Fn(fga)) = (&p_al.items[0], &b_al.items[0], &g_al.items[0]) else { unreachable!() };
        q_align.add_premise_expr(fpa.body.tail.as_deref().unwrap(), &BTreeMap::new()).unwrap();
        q_align.add_binding_eq("aligned", fba.body.tail.as_deref().unwrap(), &BTreeMap::new()).unwrap();
        q_align.set_goal_expr(fga.body.tail.as_deref().unwrap(), &BTreeMap::new()).unwrap();
        assert_eq!(try_solve_exact_qfbv(&q_align), Some(SmtOutcome::Proved));
    }

    #[test]
    fn qfbv_def66_bitfield_record_raw_proves_wx_and_refutes_unguarded_mutant() {
        let decl_src = r#"
@ffi.repr(UInt64)
pub record Sv39Pte {
    valid UInt64 : 1,
    read UInt64 : 1,
    write UInt64 : 1,
    exec UInt64 : 1,
    ppn UInt64 : 44,
    reserved UInt64 : 16,
}
"#;
        let decl_prog = parse(decl_src).unwrap();
        let bfl = taut_syntax::layout::LayoutEngine::from_program(&decl_prog)
            .bitfield_layout("Sv39Pte")
            .unwrap();
        let mut bitfields = BTreeMap::new();
        bitfields.insert("Sv39Pte".to_string(), bfl);

        let fn_src = r#"
fn sv39_check(ppn UInt64, w Bool, x Bool) UInt64 {
    let wb = if w { 1.as(UInt64) } else { 0.as(UInt64) }
    let xb = if x { 1.as(UInt64) } else { 0.as(UInt64) }
    let pte = Sv39Pte {
        valid = 1.as(UInt64),
        read = 1.as(UInt64),
        write = wb,
        exec = xb,
        ppn = ppn & (17592186044415.as(UInt64)),
        reserved = 0.as(UInt64),
    }
    pte.raw()
}
"#;
        let fn_prog = parse(fn_src).unwrap();
        let Item::Fn(f) = &fn_prog.items[0] else { unreachable!() };
        let Stmt::Let { value: wb_expr, .. } = &f.body.stmts[0] else { unreachable!() };
        let Stmt::Let { value: xb_expr, .. } = &f.body.stmts[1] else { unreachable!() };
        let Stmt::Let { value: pte_expr, .. } = &f.body.stmts[2] else { unreachable!() };
        let raw_expr = f.body.tail.as_deref().unwrap();

        let p_wx = parse("fn p(w Bool, x Bool) Bool { !(w && x) }").unwrap();
        let g_wx = parse("fn g(result UInt64) Bool { ((result & 4u64) == 0u64) || ((result & 8u64) == 0u64) }").unwrap();
        let (Item::Fn(fp), Item::Fn(fg)) = (&p_wx.items[0], &g_wx.items[0]) else { unreachable!() };

        // Positive: `requires !(w && x)` proves `pte.raw()` never has both write (bit 2) and exec (bit 3) set!
        let mut q_ok = SmtQuery::new(BTreeMap::new()).with_bitfields(bitfields.clone());
        q_ok.declare_bool("w");
        q_ok.declare_bool("x");
        for v in ["ppn", "wb", "xb", "pte", "result"] {
            q_ok.declare_int(v);
            q_ok.mark_uint64_var(v);
        }
        q_ok.add_premise_expr(fp.body.tail.as_deref().unwrap(), &BTreeMap::new()).unwrap();
        q_ok.add_binding_eq("wb", wb_expr, &BTreeMap::new()).unwrap();
        q_ok.add_binding_eq("xb", xb_expr, &BTreeMap::new()).unwrap();
        q_ok.add_binding_eq("pte", pte_expr, &BTreeMap::new()).unwrap();
        q_ok.add_binding_eq("result", raw_expr, &BTreeMap::new()).unwrap();
        q_ok.set_goal_expr(fg.body.tail.as_deref().unwrap(), &BTreeMap::new()).unwrap();
        assert_eq!(try_solve_exact_qfbv(&q_ok), Some(SmtOutcome::Proved));

        // Negative control: drop `!(w && x)` -> QF_BV MUST refute with `w = true, x = true`!
        let mut q_bad = SmtQuery::new(BTreeMap::new()).with_bitfields(bitfields);
        q_bad.declare_bool("w");
        q_bad.declare_bool("x");
        for v in ["ppn", "wb", "xb", "pte", "result"] {
            q_bad.declare_int(v);
            q_bad.mark_uint64_var(v);
        }
        q_bad.add_binding_eq("wb", wb_expr, &BTreeMap::new()).unwrap();
        q_bad.add_binding_eq("xb", xb_expr, &BTreeMap::new()).unwrap();
        q_bad.add_binding_eq("pte", pte_expr, &BTreeMap::new()).unwrap();
        q_bad.add_binding_eq("result", raw_expr, &BTreeMap::new()).unwrap();
        q_bad.set_goal_expr(fg.body.tail.as_deref().unwrap(), &BTreeMap::new()).unwrap();
        match try_solve_exact_qfbv(&q_bad) {
            Some(SmtOutcome::Counterexample(ce)) => {
                assert_eq!(ce.get("w").map(String::as_str), Some("true"));
                assert_eq!(ce.get("x").map(String::as_str), Some("true"));
            }
            other => panic!("DEF-66: expected QF_BV counterexample (w=true, x=true), got {:?}", other),
        }
    }

    #[test]
    fn qfbv_p0_04_fails_closed_on_unknown_width_and_tracks_const_kinds_and_narrow_shifts() {
        // 1. Unknown integer variable width (declared via `declare_int` without `set_int_var_kind`)
        //    MUST fail closed in BOTH Int-theory encoding (`set_goal_expr`) AND QF_BV (`try_solve_exact_qfbv`)
        //    instead of silently assuming signed 64-bit!
        let mut q_unk = SmtQuery::new(BTreeMap::new());
        q_unk.declare_int("u");
        let p_unk = parse("fn f(u UInt64) Bool { (~u) >= 0 }").unwrap();
        let Item::Fn(fu) = &p_unk.items[0] else { unreachable!() };
        let unk_goal = fu.body.tail.as_deref().unwrap().clone();
        assert!(
            q_unk.set_goal_expr(&unk_goal, &BTreeMap::new()).is_err(),
            "P0-04: Int-theory SMT encoder must fail closed on `~u` when scalar width is unknown"
        );
        q_unk.raw_goal = Some((unk_goal, BTreeMap::new()));
        assert_eq!(
            try_solve_exact_qfbv(&q_unk),
            None,
            "P0-04: QF_BV must fail closed when variable scalar width is unknown"
        );

        // 2. Named `const Z UInt8 = 0` with `const_int_kinds["Z"] = U8` MUST prove `((~Z) as Int) == 255`
        //    and refute `((~Z) as Int) < 0`!
        let mut cints = BTreeMap::new();
        cints.insert("Z".to_string(), 0i64);
        let mut ckinds = BTreeMap::new();
        ckinds.insert("Z".to_string(), taut_syntax::ScalarKind::U8);

        let p_ok = parse("fn g() Bool { (~Z).as(Int) == 255 }").unwrap();
        let Item::Fn(fg_ok) = &p_ok.items[0] else { unreachable!() };
        let mut q_c_ok = SmtQuery::new(BTreeMap::new())
            .with_const_ints(cints.clone())
            .with_const_int_kinds(ckinds.clone());
        q_c_ok.set_goal_expr(fg_ok.body.tail.as_deref().unwrap(), &BTreeMap::new()).unwrap();
        assert_eq!(try_solve_exact_qfbv(&q_c_ok), Some(SmtOutcome::Proved));

        let p_bad = parse("fn g() Bool { (~Z).as(Int) < 0 }").unwrap();
        let Item::Fn(fg_bad) = &p_bad.items[0] else { unreachable!() };
        let mut q_c_bad = SmtQuery::new(BTreeMap::new())
            .with_const_ints(cints)
            .with_const_int_kinds(ckinds);
        q_c_bad.set_goal_expr(fg_bad.body.tail.as_deref().unwrap(), &BTreeMap::new()).unwrap();
        assert!(
            matches!(try_solve_exact_qfbv(&q_c_bad), Some(SmtOutcome::Counterexample(_))),
            "P0-04: `((~Z) as Int) < 0` for `const Z UInt8 = 0` MUST be refuted in QF_BV!"
        );

        // 3. Narrow `Int8` shift wrap: `((~((64 as Int8) << 1)) as Int) == 127`, NOT `-129`!
        let p_shl_ok = parse("fn h() Bool { (~(64i8 << 1)).as(Int) == 127 }").unwrap();
        let Item::Fn(fh_ok) = &p_shl_ok.items[0] else { unreachable!() };
        let mut q_shl_ok = SmtQuery::new(BTreeMap::new());
        q_shl_ok.set_goal_expr(fh_ok.body.tail.as_deref().unwrap(), &BTreeMap::new()).unwrap();
        assert_eq!(try_solve_exact_qfbv(&q_shl_ok), Some(SmtOutcome::Proved));

        let p_shl_bad = parse("fn h() Bool { (~(64i8 << 1)).as(Int) == -129 }").unwrap();
        let Item::Fn(fh_bad) = &p_shl_bad.items[0] else { unreachable!() };
        let mut q_shl_bad = SmtQuery::new(BTreeMap::new());
        q_shl_bad.set_goal_expr(fh_bad.body.tail.as_deref().unwrap(), &BTreeMap::new()).unwrap();
        assert!(
            matches!(try_solve_exact_qfbv(&q_shl_bad), Some(SmtOutcome::Counterexample(_))),
            "P0-04: `((~((64 as Int8) << 1)) as Int) == -129` MUST be refuted in QF_BV!"
        );

        // 4. P0-04 Round-3 regression: `(x | 0) >= 0` with unknown scalar width MUST fail closed
        //    in Int-theory encoding (never encode unsigned `bv2nat` on unknown width!), AND with
        //    signed `I64` MUST be refuted (`x = -1`) in BOTH Int-theory AND QF_BV!
        let p_or = parse("fn o(x Int) Bool { (x | 0) >= 0 }").unwrap();
        let Item::Fn(fo) = &p_or.items[0] else { unreachable!() };
        let or_goal = fo.body.tail.as_deref().unwrap();
        let mut q_or_unk = SmtQuery::new(BTreeMap::new());
        q_or_unk.declare_int("x");
        assert!(
            q_or_unk.set_goal_expr(or_goal, &BTreeMap::new()).is_err(),
            "P0-04: `(x | 0) >= 0` with unknown scalar width MUST fail closed in Int-theory encoder!"
        );
        let mut q_or_i64 = SmtQuery::new(BTreeMap::new());
        q_or_i64.declare_int("x");
        q_or_i64.set_int_var_kind("x", taut_syntax::ScalarKind::I64);
        q_or_i64.set_goal_expr(or_goal, &BTreeMap::new()).unwrap();
        assert!(
            !matches!(q_or_i64.solve_rendered(), SmtOutcome::Proved),
            "P0-04: `(x | 0) >= 0` for signed `Int` MUST NOT be proved in Int-theory!"
        );
        assert!(
            matches!(try_solve_exact_qfbv(&q_or_i64), Some(SmtOutcome::Counterexample(_))),
            "P0-04: `(x | 0) >= 0` for signed `Int` MUST NOT be proved in QF_BV!"
        );

        // 5. P0-04 Round-5 (Item 1): Bounded quantifier `forall i in lo..hi` ALWAYS has checker
        //    binder type `Int` (`I64`), NEVER unsigned `UInt64` inferred from `lo`/`hi` endpoints!
        //    So `forall i in (0 as UInt64)..(1 as UInt64) { (~i) >= 0 }` MUST NOT prove true (`~0 == -1`)!
        let p_bq = parse("fn bq() Bool { forall i in 0u64..1u64 { (~i) >= 0 } }")
            .unwrap();
        let Item::Fn(fbq) = &p_bq.items[0] else { unreachable!() };
        let mut q_bq = SmtQuery::new(BTreeMap::new());
        q_bq.set_goal_expr(fbq.body.tail.as_deref().unwrap(), &BTreeMap::new()).unwrap();
        assert!(
            !matches!(q_bq.solve_rendered(), SmtOutcome::Proved),
            "P0-04 R5 #1: bounded quantifier `forall i in 0u64..1u64 {{ (~i) >= 0 }}` MUST use signed Int binder (~0 == -1)!"
        );

        // 6. P0-04 Round-5/6 (Item 1b): Fresh-renamed quantifier binder preserves outer raw-name
        //    kind AND keeps inner binder signed (isolated into two separate assertions so neither
        //    conjunct can mask the other!).
        //    6a. Outer `y -> x: UInt64` keeps unsigned kind (`~y = u64::MAX - x >= 0`) -> MUST PROVE!
        let p_ren_outer = parse("fn r1(y UInt64) Bool { forall x Int { (~y) >= 0 } }").unwrap();
        let Item::Fn(fren_outer) = &p_ren_outer.items[0] else { unreachable!() };
        let mut q_ren_outer = SmtQuery::new(BTreeMap::new());
        q_ren_outer.declare_int("x");
        q_ren_outer.set_int_var_kind("x", taut_syntax::ScalarKind::U64);
        q_ren_outer.premises.push("(>= x 0)".into());
        q_ren_outer.premises.push(format!("(<= x {})", u64::MAX));
        let mut ren_subst = BTreeMap::new();
        ren_subst.insert("y".to_string(), "x".to_string());
        q_ren_outer.set_goal_expr(fren_outer.body.tail.as_deref().unwrap(), &ren_subst).unwrap();
        assert!(
            matches!(q_ren_outer.solve_rendered(), SmtOutcome::Proved),
            "P0-04 R6 #1a: fresh-renamed `forall x Int` MUST preserve outer `x: UInt64` for `y -> x`!"
        );
        //    6b. Inner fresh-renamed `x: Int` MUST stay signed (`~x >= 0` is false at x = 0) -> MUST NOT PROVE!
        let p_ren_inner = parse("fn r2(y UInt64) Bool { forall x Int { (~x) >= 0 } }").unwrap();
        let Item::Fn(fren_inner) = &p_ren_inner.items[0] else { unreachable!() };
        let mut q_ren_inner = SmtQuery::new(BTreeMap::new());
        q_ren_inner.declare_int("x");
        q_ren_inner.set_int_var_kind("x", taut_syntax::ScalarKind::U64);
        q_ren_inner.set_goal_expr(fren_inner.body.tail.as_deref().unwrap(), &ren_subst).unwrap();
        assert!(
            !matches!(q_ren_inner.solve_rendered(), SmtOutcome::Proved),
            "P0-04 R6 #1b: fresh-renamed `forall x Int` MUST NOT inherit outer `x: UInt64`!"
        );

        // 7. P0-04 Round-5 (Item 2): Bounded quantifier range endpoint capture:
        //    With `i > 0`, `forall i in 0..i { false }` MUST alpha-rename bound `i` and NEVER
        //    become vacuously true via `i < i`!
        let p_cap = parse("fn cap(i Int) Bool { forall i in 0..i { false } }").unwrap();
        let Item::Fn(fcap) = &p_cap.items[0] else { unreachable!() };
        let mut q_cap = SmtQuery::new(BTreeMap::new());
        q_cap.declare_int("i");
        q_cap.set_int_var_kind("i", taut_syntax::ScalarKind::I64);
        q_cap.premises.push("(> i 0)".into());
        q_cap.set_goal_expr(fcap.body.tail.as_deref().unwrap(), &BTreeMap::new()).unwrap();
        assert!(
            !matches!(q_cap.solve_rendered(), SmtOutcome::Proved),
            "P0-04 R5 #2: `forall i in 0..i {{ false }}` with `i > 0` MUST alpha-rename bound `i` and NEVER prove vacuously!"
        );

        // 8. Round-6 Item 2: SMT keyword-mangled substitution capture (`y -> select`)!
        //    Both `forall select Int { y == select }` and `{ let select = 0; y == select }` MUST
        //    detect capture after canonical SMT identifier encoding (`__tn_kw_select`)!
        let p_kw_q = parse("fn kwq(y Int) Bool { forall select Int { y == select } }").unwrap();
        let Item::Fn(fkwq) = &p_kw_q.items[0] else { unreachable!() };
        let mut q_kw_q = SmtQuery::new(BTreeMap::new());
        q_kw_q.declare_int("select");
        let mut kw_subst = BTreeMap::new();
        kw_subst.insert("y".to_string(), "select".to_string());
        q_kw_q.set_goal_expr(fkwq.body.tail.as_deref().unwrap(), &kw_subst).unwrap();
        assert!(
            !matches!(q_kw_q.solve_rendered(), SmtOutcome::Proved),
            "R6 #2a: `forall select Int {{ y == select }}` with `y -> select` MUST alpha-rename and NEVER become a tautology!"
        );
        let p_kw_l = parse("fn kwl(y Int) Bool { let select = 0\n y == select }").unwrap();
        let Item::Fn(fkwl) = &p_kw_l.items[0] else { unreachable!() };
        let mut q_kw_l = SmtQuery::new(BTreeMap::new());
        q_kw_l.declare_int("select");
        let blk_expr = Expr::new(ExprKind::Block(fkwl.body.clone()), Span::default());
        q_kw_l.set_goal_expr(&blk_expr, &kw_subst).unwrap();
        assert!(
            !matches!(q_kw_l.solve_rendered(), SmtOutcome::Proved),
            "R6 #2b: `let select = 0; y == select` with `y -> select` MUST alpha-rename and NEVER become a tautology!"
        );

        // 9. Round-6/7 Item 3: Branch-local shadowing in BOTH `if` branches MUST NOT inherit outer
        //    signed `x: Int` kind for `~(if ... { let x = 0.as(UInt8); x } else { let x = 0.as(UInt8); x })`!
        let p_if_shad = parse(
            "fn ish() Bool { forall x Int { (~(if x == 0 { let x = 0.as(UInt8)\n x } else { let x = 0.as(UInt8)\n x })) < 0 } }",
        )
        .unwrap();
        let Item::Fn(fish) = &p_if_shad.items[0] else { unreachable!() };
        let mut q_if_shad = SmtQuery::new(BTreeMap::new());
        let set_res = q_if_shad.set_goal_expr(fish.body.tail.as_deref().unwrap(), &BTreeMap::new());
        assert!(
            set_res.is_err() || !matches!(q_if_shad.solve_rendered(), SmtOutcome::Proved),
            "R7 Part A #1a: `if` branches shadowing `x: Int` with `let x = 0.as(UInt8)` MUST NOT prove `~(...) < 0`!"
        );

        // 10. Round-7 P0-1: Shadowing an SMT keyword quantifier binder (`select`) with a `let`
        //     whose initializer scalar kind is unknown (`None`) MUST remove BOTH raw `select` AND
        //     canonical `__tn_kw_select` from active int kinds (never recover stale signed `I64`)!
        let p_kw_shad = parse(
            "fn kwsh() Bool { forall select Int { let select = if true { let a = 0.as(UInt8)\n a } else { 0.as(UInt8) }\n (~select) < 0 } }",
        )
        .unwrap();
        let Item::Fn(fkwsh) = &p_kw_shad.items[0] else { unreachable!() };
        let mut q_kw_shad = SmtQuery::new(BTreeMap::new());
        let kw_res =
            q_kw_shad.set_goal_expr(fkwsh.body.tail.as_deref().unwrap(), &BTreeMap::new());
        assert!(
            kw_res.is_err() || !matches!(q_kw_shad.solve_rendered(), SmtOutcome::Proved),
            "R7 Part A P0-1: shadowing SMT keyword `select` with unknown-kind `let` MUST clear `__tn_kw_select` and NOT prove `(~select) < 0`!"
        );
    }
}
