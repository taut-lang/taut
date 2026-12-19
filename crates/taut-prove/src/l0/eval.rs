use super::*;

impl L0Env {
    /// Extract the single argument of a `@distinct` scalar constructor call (`T.from(x)`,
    /// `T.new(x)`, `m.T.from(x)`, or `T[A].from(x)`), returning `None` for non-distinct types.
    pub fn distinct_ctor_arg<'a>(&self, expr: &'a Expr) -> Option<&'a Expr> {
        let ExprKind::Call { callee, args } = &expr.kind else {
            return None;
        };
        if args.len() != 1 {
            return None;
        }
        let ExprKind::Field { target, field } = &callee.kind else {
            return None;
        };
        if field != "from" && field != "new" {
            return None;
        }
        let dname = Self::extract_type_target_name(target)?;
        if self.is_distinct_type_name(dname) && !self.is_distinct_ctor_overridden(dname, field) {
            Some(&args[0].value)
        } else {
            None
        }
    }

    pub(super) fn is_distinct_ctor_overridden(&self, name: &str, field: &str) -> bool {
        if self
            .overridden_distinct_ctors
            .contains(&(name.to_string(), field.to_string()))
            || self.pure_fns.contains_key(&format!("{}.{}", name, field))
        {
            return true;
        }
        if !self.type_aliases.contains_key(name) {
            let suffix = format!("__{}", name);
            if self
                .overridden_distinct_ctors
                .iter()
                .any(|(k, f)| f == field && k.starts_with("__p") && k.ends_with(&suffix))
            {
                return true;
            }
        }
        false
    }

    pub(super) fn extract_type_target_name(target: &Expr) -> Option<&str> {
        match &target.kind {
            ExprKind::Ident(n) => Some(n.as_str()),
            ExprKind::Field {
                target: inner,
                field,
            } => {
                // Only lowercase module-qualified paths (`mod.Type` / `a.b.Type`) refer to a type;
                // uppercase prefixes (`State.Ready`) are enum variants / associated values.
                let mut cur = inner.as_ref();
                loop {
                    match &cur.kind {
                        ExprKind::Ident(seg) => {
                            if seg.starts_with(|c: char| c.is_ascii_uppercase()) {
                                return None;
                            }
                            break;
                        }
                        ExprKind::Field {
                            target: t,
                            field: seg,
                        } => {
                            if seg.starts_with(|c: char| c.is_ascii_uppercase()) {
                                return None;
                            }
                            cur = t.as_ref();
                        }
                        _ => return None,
                    }
                }
                Some(field.as_str())
            }
            ExprKind::GenericInst { expr: inner, .. } => Self::extract_type_target_name(inner),
            _ => None,
        }
    }

    pub(super) fn is_distinct_type_name(&self, name: &str) -> bool {
        if let Some(ta) = self.type_aliases.get(name) {
            return ta.is_distinct;
        }
        let suffix = format!("__{}", name);
        let mut found = false;
        for (k, ta) in self.type_aliases.iter() {
            if k.starts_with("__p") && k.ends_with(&suffix) {
                if !ta.is_distinct {
                    return false;
                }
                found = true;
            }
        }
        found
    }

    /// Resolve a pure associated method `Type.method(...)` or `mod.Type.method(...)` registered
    /// in `self.pure_fns` under `Type::method`.
    pub(super) fn resolve_assoc_pure_fn<'a>(
        &'a self,
        target: &Expr,
        field: &str,
    ) -> Option<(String, &'a FnDecl)> {
        let tname = Self::extract_type_target_name(target)?;
        let key = format!("{}::{}", tname, field);
        if let Some(fdecl) = self.pure_fns.get(&key)
            && fdecl.is_pure
        {
            return Some((key, fdecl));
        }
        None
    }

    pub(super) fn l0_block_always_diverges(blk: &Block) -> bool {
        if blk.stmts.iter().any(|s| match s {
            Stmt::Return { .. } | Stmt::Break { .. } | Stmt::Continue { .. } => true,
            Stmt::Expr { expr, .. } => Self::l0_expr_always_diverges(expr),
            _ => false,
        }) {
            return true;
        }
        blk.tail
            .as_deref()
            .is_some_and(Self::l0_expr_always_diverges)
    }

    pub(super) fn l0_expr_always_diverges(expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Block(b) => Self::l0_block_always_diverges(b),
            ExprKind::Call { callee, .. } => {
                matches!(&callee.kind, ExprKind::Ident(n) if n == "panic" || n == "unreachable")
            }
            ExprKind::If {
                then_block,
                else_branch: Some(eb),
                ..
            } => Self::l0_block_always_diverges(then_block) && Self::l0_expr_always_diverges(eb),
            ExprKind::Match { arms, .. } => {
                !arms.is_empty() && arms.iter().all(|a| Self::l0_expr_always_diverges(&a.body))
            }
            _ => false,
        }
    }

    /// Soundly truncates a raw bit-pattern (from shift/bitwise arithmetic) into the exact
    /// mathematical integer value represented by `sk` (matching MIR `truncate_to_int_width`).
    fn truncate_i64_to_scalar(v: i64, sk: ScalarKind) -> i128 {
        match sk {
            ScalarKind::I8 => (v as i8) as i128,
            ScalarKind::I16 => (v as i16) as i128,
            ScalarKind::I32 => (v as i32) as i128,
            ScalarKind::I64 => v as i128,
            ScalarKind::U8 => (v as u8) as i128,
            ScalarKind::U16 => (v as u16) as i128,
            ScalarKind::U32 => (v as u32) as i128,
            ScalarKind::U64 => (v as u64) as i128,
            _ => v as i128,
        }
    }

    /// Returns the sound full range for `expr` if its integer `ScalarKind` is known,
    /// or genuinely unbounded `AbsInt::unbounded()` (`[-∞, +∞]`) when unknown.
    fn fallback_abs_int(&self, expr: &Expr, self_var: Option<&str>) -> AbsInt {
        if let Some(sk) = self.expr_int_scalar_kind(expr, self_var)
            && let (Some(lo), Some(hi)) = (sk.min_i128(), sk.max_i128())
        {
            AbsInt::from_interval(Interval { min: lo, max: hi })
        } else {
            AbsInt::unbounded()
        }
    }

    fn eval_pure_fn_call_summary(
        &self,
        fdecl: &FnDecl,
        args: &[CallArg],
        precomputed_pos_abs: Option<&[AbsInt]>,
        self_var: Option<&str>,
    ) -> AbsInt {
        if self.rec_cycle_fns.contains(&fdecl.name) {
            if let Some(rt) = &fdecl.ret_ty
                && let Some(sk) = self.resolve_base_scalar(rt).filter(|sk| sk.is_int())
                && let (Some(lo), Some(hi)) = (sk.min_i128(), sk.max_i128())
            {
                return AbsInt::from_interval(Interval { min: lo, max: hi });
            }
            return AbsInt::unbounded();
        }
        // Resolve & evaluate every argument's `AbsInt` ONCE (never 3x — eliminates 4^D
        // exponential blowup on nested pure call chains like `f(f(f(...)))`!).
        let resolved_slots = resolve_call_args(&fdecl.params, args, Span::default()).ok();
        let can_reuse_pos = precomputed_pos_abs.is_some_and(|pa| {
            resolved_slots.as_ref().is_some_and(|slots| {
                pa.len() == slots.len()
                    && args.len() == slots.len()
                    && args.iter().all(|a| a.name.is_none())
                    && slots.iter().all(|s| !s.is_default)
            })
        });
        let slot_abs: Vec<AbsInt> = match (&resolved_slots, precomputed_pos_abs) {
            (Some(_), Some(pa)) if can_reuse_pos => pa.to_vec(),
            (Some(slots), _) => slots
                .iter()
                .map(|s| self.eval_abs_int(&s.arg.value, self_var))
                .collect(),
            (None, _) => Vec::new(),
        };
        let mut next_cycle = self.rec_cycle_fns.clone();
        next_cycle.insert(fdecl.name.clone());
        let mut summary_env = L0Env {
            pure_fns: self.pure_fns.clone(),
            pure_fn_overloads: self.pure_fn_overloads.clone(),
            type_aliases: self.type_aliases.clone(),
            overridden_distinct_ctors: self.overridden_distinct_ctors.clone(),
            revealed_fns: self.revealed_fns.clone(),
            rec_cycle_fns: next_cycle.clone(),
            ..Default::default()
        };
        if let Some(slots) = &resolved_slots {
            for ((p, _s), abs) in fdecl.params.iter().zip(slots.iter()).zip(slot_abs.iter()) {
                if !p.is_inout && p.name != "result" && p.name != "self" {
                    summary_env.set_int(p.name.clone(), abs.clone());
                    if let Some(sk) = self.resolve_base_scalar(&p.ty).filter(|sk| sk.is_int()) {
                        summary_env.int_kinds.insert(p.name.clone(), sk);
                    }
                }
            }
        }
        if let Some(rt) = &fdecl.ret_ty {
            if let Some(sk) = self.resolve_base_scalar(rt)
                && sk.is_int()
                && let (Some(lo), Some(hi)) = (sk.min_i128(), sk.max_i128())
            {
                summary_env.set_int("result", AbsInt::from_interval(Interval { min: lo, max: hi }));
                summary_env.int_kinds.insert("result".into(), sk);
            }
            if let TypeExpr::Named { name: rty, args: rargs, .. } = rt
                && let Some(alias) = self.type_aliases.get(rty)
                && let Some(pred) = instantiate_alias_predicate(alias, rargs)
            {
                summary_env.assume_expr(&pred, Some("result"));
            }
        }
        for ens in &fdecl.ensures {
            summary_env.assume_expr(ens, Some("result"));
        }
        let mut out = summary_env.get_int("result");
        if !self.is_fn_body_opaque(fdecl)
            && self.rec_cycle_fns.len() < 4
            && fdecl.body.stmts.is_empty()
            && fdecl.params.iter().all(|p| !p.is_inout)
            && let Some(body_expr) = &fdecl.body.tail
            && let Some(slots) = &resolved_slots
        {
            let body_is_bitwise = Self::is_bitwise_mask_expr(body_expr);
            let mut call_env = L0Env {
                pure_fns: self.pure_fns.clone(),
                pure_fn_overloads: self.pure_fn_overloads.clone(),
                type_aliases: self.type_aliases.clone(),
                overridden_distinct_ctors: self.overridden_distinct_ctors.clone(),
                revealed_fns: self.revealed_fns.clone(),
                rec_cycle_fns: next_cycle,
                ..Default::default()
            };
            for ((p, s), abs) in fdecl.params.iter().zip(slots.iter()).zip(slot_abs.iter()) {
                call_env.set_int(p.name.clone(), abs.clone());
                if let Some(sk) = self.resolve_base_scalar(&p.ty).filter(|sk| sk.is_int()) {
                    call_env.int_kinds.insert(p.name.clone(), sk);
                }
                let iv_mask = if abs.interval.min >= 0
                    && abs.interval.max >= abs.interval.min
                    && abs.interval.max <= i64::MAX as i128
                {
                    Some(Self::interval_bit_mask(
                        abs.interval.min as u64,
                        abs.interval.max as u64,
                    ))
                } else {
                    None
                };
                let arg_mask = if let Some(v) = expr_var_name(&s.arg.value, self_var) {
                    match (self.bit_masks.get(&v).copied(), iv_mask) {
                        (Some((m1, p1)), Some((m2, p2))) => {
                            let m = m1 | m2;
                            let p = p1 & p2;
                            if (m & !p) == 0 { Some((m, p)) } else { Some((m2, p2)) }
                        }
                        (Some(mp), None) => Some(mp),
                        (None, Some(mp)) => Some(mp),
                        (None, None) => None,
                    }
                } else if body_is_bitwise
                    && matches!(
                        &s.arg.value.kind,
                        ExprKind::Binary {
                            op: BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr,
                            ..
                        }
                    )
                {
                    self.eval_bit_mask_inner(&s.arg.value, self_var, 2).or(iv_mask)
                } else {
                    iv_mask
                };
                if let Some((am, ap)) = arg_mask {
                    call_env.set_bit_mask(p.name.clone(), am, ap);
                }
            }
            let body_abs = call_env.eval_abs_int(body_expr, None);
            if body_abs.interval.min <= body_abs.interval.max {
                out = out.refine_interval(body_abs.interval);
            }
            if body_is_bitwise
                && let Some((rm, rp)) = call_env.eval_bit_mask_inner(body_expr, None, 1)
                && rp <= i64::MAX as u64
            {
                out = out.refine_interval(Interval {
                    min: rm as i128,
                    max: rp as i128,
                });
            }
        }
        out
    }

    /// Evaluate abstract integer semantics of an expression.
    pub fn eval_abs_int(&self, expr: &Expr, self_var: Option<&str>) -> AbsInt {
        match &expr.kind {
            ExprKind::Int(n) => AbsInt::exact(*n as i128),
            ExprKind::UnitValue { value, unit } => {
                AbsInt::exact(taut_syntax::unit_value_scaled(*value, unit) as i128)
            }
            ExprKind::Cast {
                expr: inner,
                ty,
                mode,
            } => {
                let a = self.eval_abs_int(inner, self_var);
                if let Some(sk) = self.resolve_base_scalar(ty) {
                    if sk.is_int() {
                        if let (Some(lo), Some(hi)) = (sk.min_i128(), sk.max_i128()) {
                            if a.interval.min >= lo && a.interval.max <= hi {
                                return a;
                            }
                            if *mode == taut_syntax::CastMode::Wrapping
                                && a.interval.min == a.interval.max
                            {
                                let v = a.interval.min;
                                let wrapped = match sk {
                                    taut_syntax::ScalarKind::U8 => Some((v as u8) as i128),
                                    taut_syntax::ScalarKind::U16 => Some((v as u16) as i128),
                                    taut_syntax::ScalarKind::U32 => Some((v as u32) as i128),
                                    taut_syntax::ScalarKind::U64 => Some((v as u64) as i128),
                                    taut_syntax::ScalarKind::I8 => Some((v as i8) as i128),
                                    taut_syntax::ScalarKind::I16 => Some((v as i16) as i128),
                                    taut_syntax::ScalarKind::I32 => Some((v as i32) as i128),
                                    taut_syntax::ScalarKind::I64 => Some((v as i64) as i128),
                                    _ => None,
                                };
                                if let Some(w) = wrapped {
                                    return AbsInt::exact(w);
                                }
                            }
                            if sk == taut_syntax::ScalarKind::U64 {
                                if let ExprKind::Int(n) = &inner.kind {
                                    return AbsInt::exact((*n as u64) as i128);
                                }
                            }
                            return AbsInt {
                                interval: Interval { min: lo, max: hi },
                                cong: Congruence::TOP,
                                non_zero: false,
                            };
                        }
                        if *mode == taut_syntax::CastMode::Wrapping {
                            return AbsInt::unbounded();
                        }
                    }
                } else if *mode == taut_syntax::CastMode::Wrapping {
                    return AbsInt::unbounded();
                }
                a
            }
            ExprKind::Ident(s) => {
                let key = resolve_self(s, self_var);
                self.get_int(&key)
            }
            ExprKind::Old(_) => {
                if let Some(k) = expr_var_name(expr, self_var) {
                    self.get_int(&k)
                } else {
                    AbsInt::unbounded()
                }
            }
            ExprKind::Call { callee, args }
                if matches!(&callee.kind, ExprKind::Field { field, .. } if field == "raw" || field == "tag")
                    && args.is_empty() =>
            {
                if let ExprKind::Field { target, .. } = &callee.kind {
                    return self.eval_abs_int(target, self_var);
                }
                AbsInt::unbounded()
            }
            ExprKind::Call { .. } if self.distinct_ctor_arg(expr).is_some() => {
                let arg0 = self.distinct_ctor_arg(expr).unwrap();
                self.eval_abs_int(arg0, self_var)
            }
            ExprKind::Call { callee, args }
                if (matches!(&callee.kind, ExprKind::Ident(s) if s == "len" || s == "bytes_len")
                    && args.len() == 1)
                    || (matches!(&callee.kind, ExprKind::Field { field, .. } if matches!(field.as_str(), "len" | "byte_len"))
                        && args.is_empty()) =>
            {
                let target_expr = match &callee.kind {
                    ExprKind::Field { target, .. } => target.as_ref(),
                    _ => &args[0].value,
                };
                if let ExprKind::List(elems) = &target_expr.kind {
                    return AbsInt::exact(elems.len() as i128);
                }
                if let ExprKind::Str(s) = &target_expr.kind {
                    return AbsInt::exact(s.len() as i128);
                }
                if let ExprKind::ByteStr(bytes) = &target_expr.kind {
                    return AbsInt::exact(bytes.len() as i128);
                }
                if let Some(k) = expr_var_name(expr, self_var) {
                    self.get_int(&k)
                } else {
                    AbsInt {
                        interval: Interval {
                            min: 0,
                            max: i64::MAX as i128,
                        },
                        cong: Congruence::TOP,
                        non_zero: false,
                    }
                }
            }
            ExprKind::Index { target, index } => {
                if let ExprKind::ByteStr(bytes) = &target.kind {
                    let idx_abs = self.eval_abs_int(index, self_var);
                    if idx_abs.interval.min == idx_abs.interval.max
                        && idx_abs.interval.min >= 0
                        && (idx_abs.interval.min as usize) < bytes.len()
                    {
                        return AbsInt::exact(bytes[idx_abs.interval.min as usize] as i128);
                    }
                    let lo = bytes.iter().copied().min().unwrap_or(0) as i128;
                    let hi = bytes.iter().copied().max().unwrap_or(255) as i128;
                    return AbsInt {
                        interval: Interval { min: lo, max: hi },
                        cong: if lo == hi {
                            Congruence::exact(lo)
                        } else {
                            Congruence::TOP
                        },
                        non_zero: lo > 0,
                    };
                }
                if let Some(base) = expr_var_name(target, self_var) {
                    if let Some(bytes) = self.bytestr_lits.get(&base) {
                        let idx_abs = self.eval_abs_int(index, self_var);
                        if idx_abs.interval.min == idx_abs.interval.max
                            && idx_abs.interval.min >= 0
                            && (idx_abs.interval.min as usize) < bytes.len()
                        {
                            return AbsInt::exact(bytes[idx_abs.interval.min as usize] as i128);
                        }
                    }
                    if let Some(elem_abs) = self.elem_ints.get(&base) {
                        return *elem_abs;
                    }
                }
                AbsInt::unbounded()
            }
            ExprKind::Field { target, field } => {
                if field == "len"
                    && let ExprKind::ByteStr(bytes) = &target.kind
                {
                    return AbsInt::exact(bytes.len() as i128);
                }
                if let Some(base) = expr_var_name(target, self_var) {
                    let key = format!("{}.{}", base, field);
                    self.get_int(&key)
                } else {
                    AbsInt::unbounded()
                }
            }
            ExprKind::TupleIndex { target, index } => {
                if let Some(base) = expr_var_name(target, self_var) {
                    let key = format!("{}.{}", base, index);
                    self.get_int(&key)
                } else {
                    AbsInt::unbounded()
                }
            }
            ExprKind::Unary {
                op: UnOp::Neg,
                expr: inner,
            } => {
                let a = self.eval_abs_int(inner, self_var);
                AbsInt {
                    interval: a.interval.neg(),
                    cong: Congruence::exact(-1).mul(a.cong),
                    non_zero: a.non_zero,
                }
            }
            ExprKind::Unary {
                op: UnOp::BitNot,
                expr: inner,
            } => {
                let Some(sk) = self.expr_int_scalar_kind(inner, self_var) else {
                    // Fail closed with genuinely unbounded `[-∞, +∞]`: never assume signed 64-bit
                    // `FULL_I64` when operand scalar width/signedness is unknown!
                    return AbsInt::unbounded();
                };
                let a = self.eval_abs_int(inner, self_var);
                if sk.is_unsigned() {
                    let max_u = sk.max_i128().unwrap_or(u64::MAX as i128);
                    if a.interval.min >= 0 && a.interval.max <= max_u {
                        let iv = Interval::exact(max_u).sub(a.interval);
                        let cg = Congruence::exact(max_u).sub(a.cong);
                        AbsInt {
                            interval: iv,
                            cong: cg,
                            non_zero: iv.min > 0 || iv.max < 0,
                        }
                    } else {
                        AbsInt::from_interval(Interval { min: 0, max: max_u })
                    }
                } else {
                    let ty_min = sk.min_i128().unwrap_or(i64::MIN as i128);
                    let ty_max = sk.max_i128().unwrap_or(i64::MAX as i128);
                    if a.interval.min >= ty_min && a.interval.max <= ty_max {
                        let iv = Interval::exact(-1).sub(a.interval);
                        let cg = Congruence::exact(-1).sub(a.cong);
                        AbsInt {
                            interval: iv,
                            cong: cg,
                            non_zero: iv.min > 0 || iv.max < 0,
                        }
                    } else {
                        AbsInt::from_interval(Interval {
                            min: ty_min,
                            max: ty_max,
                        })
                    }
                }
            }
            ExprKind::Binary { op, left, right } => {
                let l = self.eval_abs_int(left, self_var);
                let r = self.eval_abs_int(right, self_var);
                match op {
                    BinOp::Add => {
                        let iv = l.interval.add(r.interval);
                        let cg = l.cong.add(r.cong);
                        let nz = iv.min > 0 || iv.max < 0 || (cg.modulus > 1 && cg.rem != 0);
                        AbsInt {
                            interval: iv,
                            cong: cg,
                            non_zero: nz,
                        }
                    }
                    BinOp::Sub => {
                        let mut iv = l.interval.sub(r.interval);
                        let mut rel_nz = false;
                        if let (Some((a, ca)), Some((b, cb))) = (
                            self.expr_var_offset(left, self_var),
                            self.expr_var_offset(right, self_var),
                        ) {
                            if let Some(c) = ca.checked_sub(cb) {
                                if a == b {
                                    iv = Interval::exact(c);
                                } else {
                                    if c == 0 && self.has_diseq(&a, &b) {
                                        rel_nz = true;
                                    }
                                    if let Some((d, _)) = self.diff_path_upper_bound(&b, &a, 3) {
                                        if let Some(lb) = d.checked_neg().and_then(|nd| nd.checked_add(c)) {
                                            let safe_lb = lb.min(i128::MAX - 1);
                                            if safe_lb <= iv.max {
                                                iv.min = iv.min.max(safe_lb);
                                            }
                                        }
                                    }
                                    if let Some((d, _)) = self.diff_path_upper_bound(&a, &b, 3) {
                                        if let Some(ub) = d.checked_add(c) {
                                            let safe_ub = ub.max(i128::MIN + 1);
                                            if safe_ub >= iv.min {
                                                iv.max = iv.max.min(safe_ub);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        let cg = l.cong.sub(r.cong);
                        let nz = rel_nz || iv.min > 0 || iv.max < 0 || (cg.modulus > 1 && cg.rem != 0);
                        AbsInt {
                            interval: iv,
                            cong: cg,
                            non_zero: nz,
                        }
                    }
                    BinOp::Mul => {
                        let iv = l.interval.mul(r.interval);
                        let cg = l.cong.mul(r.cong);
                        let nz = (l.non_zero && r.non_zero)
                            || iv.min > 0
                            || iv.max < 0
                            || (cg.modulus > 1 && cg.rem != 0);
                        AbsInt {
                            interval: iv,
                            cong: cg,
                            non_zero: nz,
                        }
                    }
                    BinOp::Div => {
                        if let Some(d) = r.interval.is_exact()
                            && d != 0
                        {
                            let iv = l.interval.div_const(d);
                            return AbsInt {
                                interval: iv,
                                cong: match iv.is_exact() {
                                    Some(q) => Congruence::exact(q),
                                    None => Congruence::TOP,
                                },
                                non_zero: iv.min > 0 || iv.max < 0,
                            };
                        }
                        // Sound non-constant positive-divisor interval division (`l >= 0, r >= 1 => 0 <= l / r <= l.max / r.min`).
                        if !l.interval.is_empty() && !r.interval.is_empty() && r.interval.min >= 1 {
                            if l.interval.min >= 0 {
                                let q_min = if r.interval.is_unbounded_max() {
                                    0
                                } else {
                                    l.interval.min / r.interval.max
                                };
                                let q_max = if l.interval.is_unbounded_max() {
                                    i128::MAX
                                } else {
                                    l.interval.max / r.interval.min
                                };
                                let iv = Interval {
                                    min: q_min,
                                    max: q_max,
                                };
                                return AbsInt {
                                    interval: iv,
                                    cong: match iv.is_exact() {
                                        Some(q) => Congruence::exact(q),
                                        None => Congruence::TOP,
                                    },
                                    non_zero: iv.min > 0,
                                };
                            }
                        }
                        self.fallback_abs_int(expr, self_var)
                    }
                    BinOp::Mod => {
                        if let Some(m) = r.interval.is_exact()
                            && m > 0
                        {
                            if l.cong.modulus == 0 {
                                return AbsInt::exact(l.cong.rem % m);
                            }
                            if l.cong.modulus % m == 0 {
                                let rem = l.cong.rem.rem_euclid(m);
                                if rem == 0 {
                                    return AbsInt::exact(0);
                                }
                                if l.interval.min >= 0 {
                                    return AbsInt::exact(rem);
                                }
                                if l.interval.max <= 0 {
                                    return AbsInt::exact(rem - m);
                                }
                                return AbsInt {
                                    interval: Interval {
                                        min: rem - m,
                                        max: rem,
                                    },
                                    cong: Congruence::new(m, rem),
                                    non_zero: true,
                                };
                            }
                            return AbsInt {
                                interval: Interval {
                                    min: if l.interval.min >= 0 { 0 } else { -(m - 1) },
                                    max: if l.interval.max <= 0 { 0 } else { m - 1 },
                                },
                                cong: Congruence::TOP,
                                non_zero: false,
                            };
                        }
                        self.fallback_abs_int(expr, self_var)
                    }
                    BinOp::BitAnd => {
                        // Invertible low-field bitfield unpack `((a << k) | b) & ((1 << k) - 1) == b`:
                        if let Some(lo_expr) = self.simplify_bit_unpack(expr, self_var) {
                            return self.eval_abs_int(&lo_expr, self_var);
                        }
                        if let (Some((lm, lp)), Some((rm, rp))) = (
                            self.eval_bit_mask(left, self_var),
                            self.eval_bit_mask(right, self_var),
                        ) {
                            let lo = (lm & rm) as i128;
                            let mut hi = (lp & rp) as i128;
                            if l.interval.min >= 0 && l.interval.max < hi {
                                hi = l.interval.max;
                            }
                            if r.interval.min >= 0 && r.interval.max < hi {
                                hi = r.interval.max;
                            }
                            if lo <= hi {
                                return AbsInt {
                                    interval: Interval { min: lo, max: hi },
                                    cong: Congruence::TOP,
                                    non_zero: lo > 0,
                                };
                            }
                        }
                        if r.interval.min >= 0 && r.interval.max <= i64::MAX as i128 {
                            return AbsInt {
                                interval: Interval {
                                    min: 0,
                                    max: r.interval.max,
                                },
                                cong: Congruence::TOP,
                                non_zero: false,
                            };
                        }
                        if l.interval.min >= 0 && l.interval.max <= i64::MAX as i128 {
                            return AbsInt {
                                interval: Interval {
                                    min: 0,
                                    max: l.interval.max,
                                },
                                cong: Congruence::TOP,
                                non_zero: false,
                            };
                        }
                        self.fallback_abs_int(expr, self_var)
                    }
                    BinOp::BitOr => {
                        if let (Some((lm, lp)), Some((rm, rp))) = (
                            self.eval_bit_mask(left, self_var),
                            self.eval_bit_mask(right, self_var),
                        ) {
                            let poss = lp | rp;
                            if poss <= i64::MAX as u64 {
                                let lo = ((lm | rm) as i128)
                                    .max(l.interval.min.max(r.interval.min));
                                let hi = poss as i128;
                                if lo <= hi {
                                    return AbsInt {
                                        interval: Interval { min: lo, max: hi },
                                        cong: Congruence::TOP,
                                        non_zero: lo > 0,
                                    };
                                }
                            }
                        }
                        if l.interval.min >= 0
                            && r.interval.min >= 0
                            && l.interval.min <= l.interval.max
                            && r.interval.min <= r.interval.max
                            && l.interval.max <= u64::MAX as i128
                            && r.interval.max <= u64::MAX as i128
                        {
                            let combined = (l.interval.max as u64) | (r.interval.max as u64);
                            let hi = if combined == 0 {
                                0u64
                            } else {
                                u64::MAX >> combined.leading_zeros()
                            } as i128;
                            let lo = l.interval.min.max(r.interval.min);
                            if lo <= hi {
                                return AbsInt {
                                    interval: Interval { min: lo, max: hi },
                                    cong: Congruence::TOP,
                                    non_zero: lo > 0,
                                };
                            }
                        }
                        self.fallback_abs_int(expr, self_var)
                    }
                    BinOp::BitXor => {
                        if let (Some((lm, lp)), Some((rm, rp))) = (
                            self.eval_bit_mask(left, self_var),
                            self.eval_bit_mask(right, self_var),
                        ) {
                            let must = (lm & !rp) | (rm & !lp);
                            let poss = (lp & !rm) | (rp & !lm);
                            if poss <= i64::MAX as u64 && must <= poss {
                                return AbsInt {
                                    interval: Interval {
                                        min: must as i128,
                                        max: poss as i128,
                                    },
                                    cong: Congruence::TOP,
                                    non_zero: must > 0,
                                };
                            }
                        }
                        if l.interval.min >= 0
                            && r.interval.min >= 0
                            && l.interval.min <= l.interval.max
                            && r.interval.min <= r.interval.max
                            && l.interval.max <= u64::MAX as i128
                            && r.interval.max <= u64::MAX as i128
                        {
                            let combined = (l.interval.max as u64) | (r.interval.max as u64);
                            let hi = if combined == 0 {
                                0u64
                            } else {
                                u64::MAX >> combined.leading_zeros()
                            } as i128;
                            return AbsInt {
                                interval: Interval { min: 0, max: hi },
                                cong: Congruence::TOP,
                                non_zero: false,
                            };
                        }
                        self.fallback_abs_int(expr, self_var)
                    }
                    BinOp::Shr => {
                        let sk_opt = self.expr_int_scalar_kind(left, self_var);
                        if let Some(k) = r.interval.is_exact()
                            && let Some(sk) = sk_opt
                            && sk.is_int()
                        {
                            let bits = (sk.byte_size() * 8) as i128;
                            // Signed immediate arithmetic sign-extension `(x << s) >> s` for `s in 1..bits`:
                            // exact output width is `w = bits - s`, bounded in `[-2^(w-1), 2^(w-1) - 1]`.
                            if !sk.is_unsigned()
                                && k >= 1
                                && k < bits
                                && let ExprKind::Binary {
                                    op: BinOp::Shl,
                                    left: inner_x,
                                    right: shl_amt,
                                } = &left.kind
                                && self.eval_const_int(shl_amt, self_var) == Some(k)
                            {
                                let w = (bits - k) as u32;
                                let half = 1i128 << (w - 1);
                                let sext_lo = -half;
                                let sext_hi = half - 1;
                                let x_abs = self.eval_abs_int(inner_x, self_var);
                                if x_abs.interval.min >= sext_lo && x_abs.interval.max <= sext_hi {
                                    return x_abs;
                                }
                                return AbsInt {
                                    interval: Interval {
                                        min: sext_lo,
                                        max: sext_hi,
                                    },
                                    cong: Congruence::TOP,
                                    non_zero: false,
                                };
                            }
                            // Invertible bitfield unpack `(P >> k)` or `((P & W) >> k)` (64-bit):
                            if bits == 64
                                && (1..=62).contains(&k)
                                && let Some(unpacked) = self.simplify_bit_unpack(expr, self_var)
                            {
                                return self.eval_abs_int(&unpacked, self_var);
                            }
                            if (0..bits).contains(&k) {
                                let shift = k as u32;
                                if sk.is_unsigned()
                                    && let Some(ty_max) = sk.max_i128()
                                    && l.interval.min >= 0
                                    && l.interval.max <= ty_max
                                {
                                    let lo = ((l.interval.min as u64) >> shift) as i128;
                                    let hi = ((l.interval.max as u64) >> shift) as i128;
                                    return AbsInt::from_interval(Interval { min: lo, max: hi });
                                }
                                if !sk.is_unsigned()
                                    && let (Some(ty_min), Some(ty_max)) = (sk.min_i128(), sk.max_i128())
                                    && l.interval.min >= ty_min
                                    && l.interval.max <= ty_max
                                {
                                    let lo = ((l.interval.min as i64) >> shift) as i128;
                                    let hi = ((l.interval.max as i64) >> shift) as i128;
                                    return AbsInt::from_interval(Interval { min: lo, max: hi });
                                }
                            }
                        }
                        self.fallback_abs_int(expr, self_var)
                    }
                    BinOp::Shl => {
                        let sk_opt = self.expr_int_scalar_kind(left, self_var);
                        if let Some(sk) = sk_opt
                            && sk.is_int()
                        {
                            let bits = (sk.byte_size() * 8) as i128;
                            if let Some(k) = r.interval.is_exact()
                                && (0..bits).contains(&k)
                            {
                                // Exact singleton operand: wrap/truncate identically to MIR (`truncate_to_int_width`)!
                                if let Some(lv) = l.interval.is_exact()
                                    && let (Some(ty_min), Some(ty_max)) = (sk.min_i128(), sk.max_i128())
                                    && lv >= ty_min
                                    && lv <= ty_max
                                {
                                    let raw = (lv as i64).wrapping_shl(k as u32);
                                    return AbsInt::exact(Self::truncate_i64_to_scalar(raw, sk));
                                }
                            }
                            // Bounded non-negative shift range (`0 <= k_lo <= k_hi < min(bits, 63)`):
                            // monotonic and wrap-free iff `l.min >= 0` and `l.max * 2^k_hi <= ty_max`!
                            if !r.interval.is_unbounded_min()
                                && !r.interval.is_unbounded_max()
                                && r.interval.min >= 0
                                && r.interval.min <= r.interval.max
                                && r.interval.max < bits
                                && r.interval.max < 63
                                && l.interval.min >= 0
                                && l.interval.min <= l.interval.max
                                && !l.interval.is_unbounded_max()
                                && let Some(ty_max) = sk.max_i128()
                            {
                                let f_lo = 1i128 << (r.interval.min as u32);
                                let f_hi = 1i128 << (r.interval.max as u32);
                                if let (Some(lo), Some(hi)) = (
                                    l.interval.min.checked_mul(f_lo),
                                    l.interval.max.checked_mul(f_hi),
                                ) && hi <= ty_max
                                {
                                    return AbsInt {
                                        interval: Interval { min: lo, max: hi },
                                        cong: Congruence::TOP,
                                        non_zero: lo > 0,
                                    };
                                }
                            }
                        }
                        self.fallback_abs_int(expr, self_var)
                    }
                    _ => self.fallback_abs_int(expr, self_var),
                }
            }
            ExprKind::Call { callee, args } => {
                if let Some(bytes_abs) = self.eval_bytes_read_abs_int(expr, self_var) {
                    return bytes_abs;
                }
                if let ExprKind::GenericInst { expr: inner, .. } = &callee.kind {
                    if matches!(&inner.kind, ExprKind::Ident(n) if n == "refine_cast") && args.len() == 1 {
                        return self.eval_abs_int(&args[0].value, self_var);
                    }
                }
                if let ExprKind::Field { target, field } = &callee.kind {
                    if matches!(field.as_str(), "len" | "byte_len" | "size") && args.is_empty() {
                        return AbsInt::top().refine_interval(Interval {
                            min: 0,
                            max: i64::MAX as i128,
                        });
                    }
                    if field == "byte_at" && args.len() == 1 {
                        return AbsInt::top().refine_interval(Interval { min: -1, max: 255 });
                    }
                    if args.is_empty()
                        && let ExprKind::Ident(tname) = &target.kind
                    {
                        if let Some(ir) = crate::IntRangeDomain::from_scalar_name(
                            tname,
                            if self.ptr_width_bits == 32 {
                                32
                            } else {
                                crate::IntRangeDomain::VALUE_PTR_WIDTH_BITS
                            },
                        ) {
                            match field.as_str() {
                                "min_value" => return AbsInt::exact(ir.min),
                                "max_value" => return AbsInt::exact(ir.max),
                                "shift_mask" => return AbsInt::exact((ir.bits as i128) - 1),
                                "zero" => return AbsInt::exact(0),
                                "one" => return AbsInt::exact(1),
                                _ => {}
                            }
                        } else if field == "zero" {
                            return AbsInt::exact(0);
                        } else if field == "one" {
                            return AbsInt::exact(1);
                        }
                    }
                    if let Some((assoc_key, fdecl)) = self.resolve_assoc_pure_fn(target, field) {
                        let mut arg_abs = Vec::with_capacity(args.len());
                        let mut const_args = Vec::with_capacity(args.len());
                        let mut all_const = true;
                        for a in args {
                            let abs = self.eval_abs_int(&a.value, self_var);
                            if all_const {
                                if let Some(v) = abs.interval.is_exact() {
                                    const_args.push(CtfeVal::Int(v));
                                } else if self.expr_is_bool_like(&a.value)
                                    && let Some(b) = self.eval_const_bool(&a.value, self_var)
                                {
                                    const_args.push(CtfeVal::Bool(b));
                                } else {
                                    all_const = false;
                                }
                            }
                            arg_abs.push(abs);
                        }
                        if all_const {
                            if let Some(CtfeVal::Int(v)) = self.ctfe_call(&assoc_key, &const_args, 256) {
                                return AbsInt::exact(v);
                            }
                        }
                        return self.eval_pure_fn_call_summary(fdecl, args, Some(&arg_abs), self_var);
                    }
                }
                if let ExprKind::Ident(fname) = &callee.kind {
                    // Built-in core domain facts: `len(x) >= 0`, `byte_at(s, i) in [-1, 255]`
                    if fname == "len" && args.len() == 1 {
                        return AbsInt::top().refine_interval(Interval {
                            min: 0,
                            max: i64::MAX as i128,
                        });
                    }
                    if fname == "byte_at" && args.len() == 2 {
                        return AbsInt::top().refine_interval(Interval { min: -1, max: 255 });
                    }
                    // 1. Evaluate every argument ONCE for both bounded CTFE and pure-fn summary
                    //    (eliminates 4^D exponential re-evaluation on nested pure calls!).
                    if self.pure_fns.contains_key(fname) || self.pure_fn_overloads.contains_key(fname) {
                        let mut arg_abs = Vec::with_capacity(args.len());
                        let mut const_args = Vec::with_capacity(args.len());
                        let mut all_const = true;
                        for a in args {
                            let abs = self.eval_abs_int(&a.value, self_var);
                            if all_const {
                                if let Some(v) = abs.interval.is_exact() {
                                    const_args.push(CtfeVal::Int(v));
                                } else if self.expr_is_bool_like(&a.value)
                                    && let Some(b) = self.eval_const_bool(&a.value, self_var)
                                {
                                    const_args.push(CtfeVal::Bool(b));
                                } else {
                                    all_const = false;
                                }
                            }
                            arg_abs.push(abs);
                        }
                        if all_const {
                            if let Some(CtfeVal::Int(v)) = self.ctfe_call(fname, &const_args, 256) {
                                return AbsInt::exact(v);
                            }
                        }
                        // 2. Otherwise use callee return-type refinement & `ensures` summary bounds on `result`
                        // (strictly gated outside the caller's recursive SCC to prevent circular soundness bugs!).
                        if let Some(fdecl) = self.resolve_pure_fn(fname, args, self_var) {
                            return self.eval_pure_fn_call_summary(fdecl, args, Some(&arg_abs), self_var);
                        }
                    }
                    // 3. Higher-order function value call `f(args)` -> apply declared return refinement!
                    if let Some(TypeExpr::Named { name: rty, args: rargs, .. }) =
                        self.fn_var_ret_tys.get(fname)
                    {
                        if let Some(alias) = self.type_aliases.get(rty) {
                            if let Some(pred) = instantiate_alias_predicate(alias, rargs) {
                                let mut summary_env = L0Env {
                                    pure_fns: self.pure_fns.clone(),
                                    pure_fn_overloads: self.pure_fn_overloads.clone(),
                                    type_aliases: self.type_aliases.clone(),
                                    overridden_distinct_ctors: self.overridden_distinct_ctors.clone(),
                                    ..Default::default()
                                };
                                summary_env.assume_expr(&pred, Some("result"));
                                return summary_env.get_int("result");
                            }
                        }
                    }
                }
                self.fallback_abs_int(expr, self_var)
            }
            ExprKind::Block(blk) => {
                let Some(benv) = self.eval_block_env(blk, self_var) else {
                    return self.fallback_abs_int(expr, self_var);
                };
                if let Some(tail) = &blk.tail {
                    benv.eval_abs_int(tail, self_var)
                } else {
                    self.fallback_abs_int(expr, self_var)
                }
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                let mut then_env = self.clone();
                then_env.assume_expr(cond, self_var);
                let then_val = then_env
                    .eval_block_env(then_block, self_var)
                    .and_then(|tb_env| then_block.tail.as_deref().map(|e| tb_env.eval_abs_int(e, self_var)))
                    .unwrap_or_else(|| self.fallback_abs_int(expr, self_var));
                if let Some(eb) = else_branch {
                    let mut else_env = self.clone();
                    let neg_cond = Expr {
                        kind: ExprKind::Unary {
                            op: UnOp::Not,
                            expr: cond.clone(),
                        },
                        span: cond.span,
                     id: Default::default() };
                    else_env.assume_expr(&neg_cond, self_var);
                    let else_val = else_env.eval_abs_int(eb, self_var);
                    then_val.join(else_val)
                } else {
                    self.fallback_abs_int(expr, self_var)
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                let sc_ident = match &scrutinee.kind {
                    ExprKind::Ident(s) => Some(s.as_str()),
                    _ => None,
                };
                let mut joined: Option<AbsInt> = None;
                for arm in arms {
                    // Skip diverging arm bodies (`return ...`, `break`, `continue`, exhaustive diverging `if`/`match`)
                    if Self::l0_expr_always_diverges(&arm.body) {
                        continue;
                    }
                    let mut bound = BTreeSet::new();
                    for pat in &arm.patterns {
                        collect_pattern_bindings(pat, &mut bound);
                    }
                    // Narrow integer scrutinee interval across literal / range patterns when all
                    // arm patterns are numeric (strictly sound: only tightens inside the matching arm).
                    let pat_narrow: Option<Interval> = if let Some(sc_name) = sc_ident {
                        if !bound.contains(sc_name) && !arm.patterns.is_empty() {
                            let mut acc: Option<Interval> = None;
                            let mut all_numeric = true;
                            for pat in &arm.patterns {
                                let piv = match pat {
                                    Pattern::Int(n, _) => Some(Interval::exact(*n as i128)),
                                    Pattern::Range {
                                        start,
                                        end,
                                        inclusive,
                                        ..
                                    } => {
                                        let hi = if *inclusive {
                                            *end as i128
                                        } else {
                                            (*end as i128).saturating_sub(1)
                                        };
                                        if (*start as i128) <= hi {
                                            Some(Interval {
                                                min: *start as i128,
                                                max: hi,
                                            })
                                        } else {
                                            None
                                        }
                                    }
                                    _ => None,
                                };
                                if let Some(p) = piv {
                                    acc = Some(match acc {
                                        Some(prev) => prev.join(p),
                                        None => p,
                                    });
                                } else {
                                    all_numeric = false;
                                    break;
                                }
                            }
                            if all_numeric { acc } else { None }
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                    let av = if bound.is_empty() && pat_narrow.is_none() {
                        self.eval_abs_int(&arm.body, self_var)
                    } else {
                        let mut arm_env = self.clone();
                        for b in &bound {
                            arm_env.remove_var_and_fields(b);
                        }
                        if let (Some(sc_name), Some(piv)) = (sc_ident, pat_narrow) {
                            let prev = arm_env.get_int(sc_name);
                            let inter = prev.interval.intersect(piv);
                            if inter.min > inter.max {
                                // Unreachable arm under current scrutinee bounds
                                continue;
                            }
                            arm_env.set_int(sc_name.to_string(), prev.refine_interval(piv));
                        }
                        arm_env.eval_abs_int(&arm.body, self_var)
                    };
                    joined = Some(match joined {
                        Some(acc) => acc.join(av),
                        None => av,
                    });
                }
                joined.unwrap_or_else(|| self.fallback_abs_int(expr, self_var))
            }
            _ => self.fallback_abs_int(expr, self_var),
        }
    }

    pub fn eval_const_int(&self, expr: &Expr, self_var: Option<&str>) -> Option<i128> {
        self.eval_abs_int(expr, self_var).interval.is_exact()
    }

    pub fn eval_const_bool(&self, expr: &Expr, self_var: Option<&str>) -> Option<bool> {
        match &expr.kind {
            ExprKind::Bool(b) => Some(*b),
            ExprKind::Ident(s) => self.bools.get(&resolve_self(s, self_var)).copied(),
            _ => match self.check_predicate(expr, self_var) {
                L0Result::Proved => Some(true),
                L0Result::Disproved(_) => Some(false),
                L0Result::Unknown => None,
            },
        }
    }

    /// Unfolds a call to a non-opaque, non-recursive pure boolean predicate helper
    /// (e.g. `reg_form(result, is64, set_flags, rd, rn, rm)`) into its substituted body expression
    /// so `L0Fast` proves/disproves shared pure predicates identically to inline conjunctions.
    pub(super) fn try_unfold_pure_pred_call(
        &self,
        fname: &str,
        args: &[CallArg],
        self_var: Option<&str>,
    ) -> Option<(String, Expr)> {
        let fdecl = self.resolve_visible_pure_fn(fname, args, self_var)?;
        if self.rec_cycle_fns.contains(&fdecl.name) || !fdecl.body.stmts.is_empty() {
            return None;
        }
        let body_tail = fdecl.body.tail.as_deref()?;
        let slots = resolve_call_args(&fdecl.params, args, Span::default()).ok()?;
        let mut subst = BTreeMap::new();
        for (p, s) in fdecl.params.iter().zip(slots.iter()) {
            let arg_expr = if let Some(sv) = self_var {
                taut_syntax::subst_ident_in_expr(&s.arg.value, "self", sv)
            } else {
                s.arg.value.clone()
            };
            subst.insert(p.name.clone(), arg_expr);
        }
        Some((
            fdecl.name.clone(),
            taut_syntax::subst_expr_map(body_tail, &subst),
        ))
    }

    /// Check whether `pred` is statically proved or disproved by L0 (<1ms, zero Z3!).
    pub fn check_predicate(&self, pred: &Expr, self_var: Option<&str>) -> L0Result {
        let mut active_fns = Vec::new();
        let res = self.check_predicate_inner(pred, self_var, 0, &mut active_fns);
        if res != L0Result::Unknown {
            return res;
        }
        // S3 Confluent `simp` normalization retry when direct L0 returned `Unknown`.
        let simplified = self.simp_expr(pred, self_var);
        if !simp::expr_struct_eq(&simplified, pred) {
            let mut simp_fns = Vec::new();
            let sres = self.check_predicate_inner(&simplified, self_var, 0, &mut simp_fns);
            if sres != L0Result::Unknown {
                return sres;
            }
        }
        // S3 Bounded 1-level disjunction elimination over recorded `A || B` assumptions.
        if !self.disj_facts.is_empty() {
            let mut pred_vars = BTreeSet::new();
            simp::collect_expr_ident_roots(&simplified, self_var, &mut pred_vars);
            if !pred_vars.is_empty() {
                for (a, b) in &self.disj_facts {
                    let mut dvars = BTreeSet::new();
                    simp::collect_expr_ident_roots(a, None, &mut dvars);
                    simp::collect_expr_ident_roots(b, None, &mut dvars);
                    if !pred_vars.iter().any(|v| dvars.contains(v)) {
                        continue;
                    }
                    let mut e1 = self.clone();
                    e1.disj_facts.clear();
                    e1.assume_expr(a, None);
                    if !matches!(e1.check_predicate(&simplified, self_var), L0Result::Proved) {
                        continue;
                    }
                    let mut e2 = self.clone();
                    e2.disj_facts.clear();
                    e2.assume_expr(b, None);
                    if matches!(e2.check_predicate(&simplified, self_var), L0Result::Proved) {
                        return L0Result::Proved;
                    }
                }
            }
        }
        L0Result::Unknown
    }

    fn check_predicate_inner(
        &self,
        pred: &Expr,
        self_var: Option<&str>,
        depth: usize,
        active_fns: &mut Vec<String>,
    ) -> L0Result {
        match &pred.kind {
            ExprKind::Bool(true) => L0Result::Proved,
            ExprKind::Bool(false) => L0Result::Disproved("constant `false`".into()),
            ExprKind::Ident(name) => {
                let key = resolve_self(name, self_var);
                match self.bools.get(&key) {
                    Some(true) => L0Result::Proved,
                    Some(false) => L0Result::Disproved(format!("`{}` is known false", key)),
                    None => L0Result::Unknown,
                }
            }
            ExprKind::MatchPred { scrutinee, patterns } => {
                if patterns.iter().any(|p| matches!(p, Pattern::Wildcard(_))) {
                    return L0Result::Proved;
                }
                let a = self.eval_abs_int(scrutinee, self_var);
                if a.interval.min > i128::MIN / 4 && a.interval.max < i128::MAX / 4 {
                    let mut all_int_pats = !patterns.is_empty();
                    let mut ranges: Vec<(i128, i128)> = Vec::new();
                    for p in patterns {
                        match p {
                            Pattern::Int(v, _) => ranges.push((*v as i128, *v as i128)),
                            Pattern::Range { start, end, inclusive, .. } => {
                                let hi = if *inclusive { *end as i128 } else { (*end as i128) - 1 };
                                if (*start as i128) <= hi {
                                    ranges.push((*start as i128, hi));
                                }
                            }
                            _ => {
                                all_int_pats = false;
                                break;
                            }
                        }
                    }
                    if all_int_pats {
                        if ranges.iter().any(|&(lo, hi)| a.interval.min >= lo && a.interval.max <= hi) {
                            return L0Result::Proved;
                        }
                        if ranges.iter().all(|&(lo, hi)| a.interval.max < lo || a.interval.min > hi) {
                            return L0Result::Disproved("scrutinee interval disjoint from `.match(...)` patterns".into());
                        }
                    }
                }
                L0Result::Unknown
            }
            ExprKind::Unary {
                op: UnOp::Not,
                expr: inner,
            } => match self.check_predicate_inner(inner, self_var, depth, active_fns) {
                L0Result::Proved => L0Result::Disproved("negated predicate is true".into()),
                L0Result::Disproved(_) => L0Result::Proved,
                L0Result::Unknown => L0Result::Unknown,
            },
            ExprKind::Binary { op, left, right } => match op {
                BinOp::And => match self.check_predicate_inner(left, self_var, depth, active_fns) {
                    L0Result::Disproved(r) => L0Result::Disproved(r),
                    L0Result::Proved => self.check_predicate_inner(right, self_var, depth, active_fns),
                    L0Result::Unknown => match self.check_predicate_inner(right, self_var, depth, active_fns) {
                        L0Result::Disproved(r) => L0Result::Disproved(r),
                        _ => L0Result::Unknown,
                    },
                },
                BinOp::Or => match self.check_predicate_inner(left, self_var, depth, active_fns) {
                    L0Result::Proved => L0Result::Proved,
                    L0Result::Disproved(r1) => match self.check_predicate_inner(right, self_var, depth, active_fns) {
                        L0Result::Proved => L0Result::Proved,
                        L0Result::Disproved(r2) => {
                            L0Result::Disproved(format!("both branches false: {}; {}", r1, r2))
                        }
                        L0Result::Unknown => L0Result::Unknown,
                    },
                    L0Result::Unknown => match self.check_predicate_inner(right, self_var, depth, active_fns) {
                        L0Result::Proved => L0Result::Proved,
                        _ if depth < 2 => {
                            // Classical `A || B` <=> `!A => B` (safe even for floats because
                            // `assume_expr(!A)` refuses to flip NaN-ambiguous float comparisons).
                            let not_l = Expr::new(
                                ExprKind::Unary {
                                    op: UnOp::Not,
                                    expr: left.clone(),
                                },
                                left.span,
                            );
                            let mut b1 = self.clone();
                            b1.assume_expr(&not_l, self_var);
                            if matches!(
                                b1.check_predicate_inner(right, self_var, depth + 1, active_fns),
                                L0Result::Proved
                            ) {
                                return L0Result::Proved;
                            }
                            let not_r = Expr::new(
                                ExprKind::Unary {
                                    op: UnOp::Not,
                                    expr: right.clone(),
                                },
                                right.span,
                            );
                            let mut b2 = self.clone();
                            b2.assume_expr(&not_r, self_var);
                            if matches!(
                                b2.check_predicate_inner(left, self_var, depth + 1, active_fns),
                                L0Result::Proved
                            ) {
                                return L0Result::Proved;
                            }
                            L0Result::Unknown
                        }
                        _ => L0Result::Unknown,
                    },
                },
                BinOp::Implies => {
                    let mut branch = self.clone();
                    branch.assume_expr(left, self_var);
                    branch.check_predicate_inner(right, self_var, depth, active_fns)
                }
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    let res = self.check_cmp(*op, left, right, self_var);
                    if res != L0Result::Unknown {
                        return res;
                    }
                    // S3 bounded pure-`if` case split (`x == if c { a } else { b }`)
                    if depth < 2
                        && let Some((cond, p_then, p_else)) = simp::split_first_pure_if(pred, 0)
                    {
                        return match self.check_predicate_inner(&cond, self_var, depth + 1, active_fns) {
                            L0Result::Proved => {
                                self.check_predicate_inner(&p_then, self_var, depth + 1, active_fns)
                            }
                            L0Result::Disproved(_) => {
                                self.check_predicate_inner(&p_else, self_var, depth + 1, active_fns)
                            }
                            L0Result::Unknown => {
                                let mut et = self.clone();
                                et.assume_expr(&cond, self_var);
                                if matches!(
                                    et.check_predicate_inner(&p_then, self_var, depth + 1, active_fns),
                                    L0Result::Proved
                                ) {
                                    let not_c = Expr::new(
                                        ExprKind::Unary {
                                            op: UnOp::Not,
                                            expr: Box::new(cond),
                                        },
                                        pred.span,
                                    );
                                    let mut ee = self.clone();
                                    ee.assume_expr(&not_c, self_var);
                                    if matches!(
                                        ee.check_predicate_inner(&p_else, self_var, depth + 1, active_fns),
                                        L0Result::Proved
                                    ) {
                                        return L0Result::Proved;
                                    }
                                }
                                L0Result::Unknown
                            }
                        };
                    }
                    L0Result::Unknown
                }
                _ => L0Result::Unknown,
            },
            ExprKind::Call { callee, args } => {
                if matches!(&callee.kind, ExprKind::Ident(f) if f == "is_finite") && args.len() == 1 {
                    if self.eval_is_finite(&args[0].value, self_var) {
                        return L0Result::Proved;
                    }
                    if let ExprKind::Float(x) = args[0].value.kind {
                        if !x.is_finite() {
                            return L0Result::Disproved("floating-point literal is NaN or Inf".into());
                        }
                    }
                } else if args.is_empty()
                    && let ExprKind::Field { target, field } = &callee.kind
                    && field == "is_finite"
                {
                    if self.eval_is_finite(target, self_var) {
                        return L0Result::Proved;
                    }
                    if let ExprKind::Float(x) = target.kind {
                        if !x.is_finite() {
                            return L0Result::Disproved("floating-point literal is NaN or Inf".into());
                        }
                    }
                }
                if let Some(ck) = canonical_pred_call(callee, args, self_var) {
                    if self.proved_calls.contains(&ck) {
                        return L0Result::Proved;
                    }
                }
                if let ExprKind::Ident(fname) = &callee.kind {
                    let mut const_args = Vec::new();
                    let mut all_const = true;
                    for a in args {
                        if let Some(v) = self.eval_const_int(&a.value, self_var) {
                            const_args.push(CtfeVal::Int(v));
                        } else if let Some(b) = self.eval_const_bool(&a.value, self_var) {
                            const_args.push(CtfeVal::Bool(b));
                        } else {
                            all_const = false;
                            break;
                        }
                    }
                    if all_const
                        && let Some(CtfeVal::Bool(b)) = self.ctfe_call(fname, &const_args, 256)
                    {
                        return if b {
                            L0Result::Proved
                        } else {
                            L0Result::Disproved(format!("evaluated `{}(...) == false`", fname))
                        };
                    }
                    if depth < 4
                        && let Some((resolved_name, inlined)) =
                            self.try_unfold_pure_pred_call(fname, args, self_var)
                        && !active_fns.contains(&resolved_name)
                    {
                        active_fns.push(resolved_name);
                        let res = self.check_predicate_inner(&inlined, None, depth + 1, active_fns);
                        active_fns.pop();
                        return res;
                    }
                }
                L0Result::Unknown
            }
            ExprKind::Quantifier {
                is_forall: true,
                var_ty: None,
                lo,
                hi,
                ..
            } => {
                // Bounded half-open `forall v in lo..hi: P` is vacuously true whenever `lo >= hi`.
                if matches!(self.check_cmp(BinOp::Ge, lo, hi, self_var), L0Result::Proved) {
                    return L0Result::Proved;
                }
                L0Result::Unknown
            }
            ExprKind::Block(b) if b.stmts.is_empty() => {
                if let Some(t) = b.tail.as_deref() {
                    self.check_predicate_inner(t, self_var, depth, active_fns)
                } else {
                    L0Result::Unknown
                }
            }
            _ => L0Result::Unknown,
        }
    }

    fn check_cmp(&self, op: BinOp, left: &Expr, right: &Expr, self_var: Option<&str>) -> L0Result {
        // 1. Congruence check for `expr % m == r` or `expr % m != r`
        if let ExprKind::Binary {
            op: BinOp::Mod,
            left: mod_lhs,
            right: mod_rhs,
        } = &left.kind
        {
            if let (Some(m), Some(r)) = (
                self.eval_const_int(mod_rhs, self_var),
                self.eval_const_int(right, self_var),
            ) {
                let lhs_abs = self.eval_abs_int(mod_lhs, self_var);
                if let Some(is_eq) = lhs_abs.implies_trunc_rem_eq(m, r) {
                    return match op {
                        BinOp::Eq => {
                            if is_eq {
                                L0Result::Proved
                            } else {
                                L0Result::Disproved(format!(
                                    "congruence mismatch: expected ≡ {} (mod {}), got ≡ {} (mod {})",
                                    r, m, lhs_abs.cong.rem, lhs_abs.cong.modulus
                                ))
                            }
                        }
                        BinOp::Ne => {
                            if !is_eq {
                                L0Result::Proved
                            } else {
                                L0Result::Disproved(format!(
                                    "congruence violation: value is ≡ {} (mod {})",
                                    r, m
                                ))
                            }
                        }
                        _ => L0Result::Unknown,
                    };
                }
            }
        }

        // 2. Multi-hop offset-aware difference bound check (`a + ca <op> b + cb`)
        let is_float_cmp =
            self.expr_is_float(left, self_var) || self.expr_is_float(right, self_var);
        let has_non_refl_eq = !self.non_reflexive_eq_vars.is_empty()
            && (self.expr_uses_non_reflexive_eq(left, self_var)
                || self.expr_uses_non_reflexive_eq(right, self_var));
        if !is_float_cmp && !has_non_refl_eq {
            if let (Some((a, ca)), Some((b, cb))) = (
                self.expr_var_offset(left, self_var),
                self.expr_var_offset(right, self_var),
            ) {
                if a == b {
                    let ok = match op {
                        BinOp::Eq => ca == cb,
                        BinOp::Ne => ca != cb,
                        BinOp::Le => ca <= cb,
                        BinOp::Lt => ca < cb,
                        BinOp::Ge => ca >= cb,
                        BinOp::Gt => ca > cb,
                        _ => false,
                    };
                    return if ok {
                        L0Result::Proved
                    } else {
                        L0Result::Disproved(format!("`{} + {} {} {} + {}` is always false", a, ca, op.symbol(), b, cb))
                    };
                }
                match self.check_relational_cmp(op, &a, ca, &b, cb) {
                    L0Result::Unknown => {}
                    res => return res,
                }
            } else if let (Some((a, ca)), Some(c)) = (
                self.expr_var_offset(left, self_var),
                self.eval_const_int(right, self_var),
            ) {
                // Relational lower bound: `b >= lo` and `b - a <= d` ==> `a + ca >= lo - d + ca`
                if matches!(op, BinOp::Ge | BinOp::Gt) {
                    let target_opt = if op == BinOp::Gt {
                        c.checked_add(1).filter(|&v| v < i128::MAX)
                    } else {
                        Some(c)
                    };
                    if let Some(target) = target_opt {
                        for (b, b_abs) in &self.ints {
                            if b == &a || b_abs.interval.min <= (i64::MIN as i128) / 2 {
                                continue;
                            }
                            if let Some((d, _)) = self.diff_path_upper_bound(b, &a, 3) {
                                if let Some(lb) = b_abs.interval.min.checked_sub(d).and_then(|v| v.checked_add(ca)) {
                                    if lb >= target {
                                        return L0Result::Proved;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        } else if let (Some(a), Some(b)) = (
            expr_var_name(left, self_var),
            expr_var_name(right, self_var),
        ) {
            if a == b {
                let non_refl = self.non_reflexive_eq_vars.contains(&a);
                let may_be_nan = non_refl
                    || (is_float_cmp
                        && !self.eval_is_finite(left, self_var)
                        && !self.non_nan_floats.contains(&a));
                if may_be_nan {
                    return match op {
                        BinOp::Lt | BinOp::Gt => {
                            L0Result::Disproved(format!("`{} {} {}` is always false", a, op.symbol(), b))
                        }
                        _ => L0Result::Unknown,
                    };
                }
                return match op {
                    BinOp::Eq | BinOp::Le | BinOp::Ge => L0Result::Proved,
                    BinOp::Ne | BinOp::Lt | BinOp::Gt => {
                        L0Result::Disproved(format!("`{} {} {}` is always false", a, op.symbol(), b))
                    }
                    _ => L0Result::Unknown,
                };
            }
            let float_diffs_sound = !is_float_cmp
                || ((self.eval_is_finite(left, self_var) || self.non_nan_floats.contains(&a))
                    && (self.eval_is_finite(right, self_var) || self.non_nan_floats.contains(&b)));
            if float_diffs_sound && let Some(&bound) = self.diffs.get(&(a.clone(), b.clone())) {
                match op {
                    BinOp::Le if bound <= 0 => return L0Result::Proved,
                    BinOp::Lt if bound <= -1 => return L0Result::Proved,
                    _ => {}
                }
            }
            if float_diffs_sound && let Some(&bound) = self.diffs.get(&(b.clone(), a.clone())) {
                match op {
                    BinOp::Ge if bound <= 0 => return L0Result::Proved,
                    BinOp::Gt if bound <= -1 => return L0Result::Proved,
                    _ => {}
                }
            }
        }

        // 2b. 2D Row-Major Index In-Bounds Theorem:
        // If `0 <= row < h` and `0 <= col < w`, then `row * w + col < w * h` (and `< bound` whenever `bound >= w * h`)!
        if !is_float_cmp && !has_non_refl_eq {
            // 2a. Exact RREF Affine Linear Equality Prover (`avail + reserved == total`, `old(...)` conservation)
            if !self.linear_eqs.is_empty() {
                if let (Some(lf), Some(rf)) = (
                    Self::extract_linear_form(left, self_var),
                    Self::extract_linear_form(right, self_var),
                ) {
                    if let Some(diff) = Self::sub_linear_forms(&lf, &rf) {
                        if let Some(red) = self.reduce_linear_form(&diff) {
                            let vars: Vec<(&String, &i128)> =
                                red.iter().filter(|(k, v)| !k.is_empty() && **v != 0).collect();
                            let c0 = red.get("").copied().unwrap_or(0);
                            if vars.is_empty() {
                                return match op {
                                    BinOp::Eq => {
                                        if c0 == 0 {
                                            L0Result::Proved
                                        } else {
                                            L0Result::Disproved("linear equality refuted in L0".into())
                                        }
                                    }
                                    BinOp::Ne => {
                                        if c0 != 0 {
                                            L0Result::Proved
                                        } else {
                                            L0Result::Disproved("linear inequality refuted in L0".into())
                                        }
                                    }
                                    BinOp::Le => {
                                        if c0 <= 0 {
                                            L0Result::Proved
                                        } else {
                                            L0Result::Disproved("linear bound refuted in L0".into())
                                        }
                                    }
                                    BinOp::Lt => {
                                        if c0 < 0 {
                                            L0Result::Proved
                                        } else {
                                            L0Result::Disproved("linear bound refuted in L0".into())
                                        }
                                    }
                                    BinOp::Ge => {
                                        if c0 >= 0 {
                                            L0Result::Proved
                                        } else {
                                            L0Result::Disproved("linear bound refuted in L0".into())
                                        }
                                    }
                                    BinOp::Gt => {
                                        if c0 > 0 {
                                            L0Result::Proved
                                        } else {
                                            L0Result::Disproved("linear bound refuted in L0".into())
                                        }
                                    }
                                    _ => L0Result::Unknown,
                                };
                            } else if vars.len() == 2 {
                                // Check if `red` has the form `k * (u - v) + c0` with `k > 0` (so `u - v` bound decides!)
                                let (k1, &c1) = vars[0];
                                let (k2, &c2) = vars[1];
                                if c1.checked_add(c2) == Some(0) && c1 != 0 {
                                    let (u, v, scale) = if c1 > 0 {
                                        (k1.as_str(), k2.as_str(), c1)
                                    } else {
                                        (k2.as_str(), k1.as_str(), c2)
                                    };
                                    // `red = scale * (u - v) + c0`, with `scale > 0`.
                                    if matches!(op, BinOp::Ge | BinOp::Gt) {
                                        // Need `scale * (u - v) + c0 >= 0` (or `> 0`), i.e., `scale * (v - u) <= c0` (or `< c0`).
                                        if let Some((d, _)) = self.diff_path_upper_bound(v, u, 3) {
                                            if let Some(lhs_ub) = scale.checked_mul(d) {
                                                if (op == BinOp::Ge && lhs_ub <= c0)
                                                    || (op == BinOp::Gt && lhs_ub < c0)
                                                {
                                                    return L0Result::Proved;
                                                }
                                            }
                                        }
                                    } else if matches!(op, BinOp::Le | BinOp::Lt) {
                                        // Need `scale * (u - v) + c0 <= 0` (or `< 0`).
                                        if let Some((d, _)) = self.diff_path_upper_bound(u, v, 3) {
                                            if let Some(lhs_ub) =
                                                scale.checked_mul(d).and_then(|x| x.checked_add(c0))
                                            {
                                                if (op == BinOp::Le && lhs_ub <= 0)
                                                    || (op == BinOp::Lt && lhs_ub < 0)
                                                {
                                                    return L0Result::Proved;
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if op == BinOp::Lt
                && (self.try_prove_2d_index_lt(left, right, self_var)
                    || self.try_prove_2d_index_lt_affine(left, right, self_var))
            {
                return L0Result::Proved;
            }
            if op == BinOp::Gt
                && (self.try_prove_2d_index_lt(right, left, self_var)
                    || self.try_prove_2d_index_lt_affine(right, left, self_var))
            {
                return L0Result::Proved;
            }
        }

        // 2c. Float interval comparison check (`NonNegFloat` / `FiniteFloat` bounds in <0.01ms!)
        if is_float_cmp {
            let cmp_prec = Self::combine_float_prec(
                self.expr_float_prec(left, self_var),
                self.expr_float_prec(right, self_var),
            );
            if cmp_prec == Some(FloatPrec::SubF32) {
                return L0Result::Unknown;
            }
            let cmp_sk = match cmp_prec {
                Some(FloatPrec::F32) => Some(ScalarKind::F32),
                _ => Some(ScalarKind::F64),
            };
            if let (Some((l0, l1)), Some((r0, r1))) = (
                self.eval_abs_float_with_prec(left, self_var, cmp_sk),
                self.eval_abs_float_with_prec(right, self_var, cmp_sk),
            ) {
                let left_nz = expr_var_name(left, self_var)
                    .is_some_and(|v| self.nonzero_floats.contains(&v));
                let right_nz = expr_var_name(right, self_var)
                    .is_some_and(|v| self.nonzero_floats.contains(&v));
                match op {
                    BinOp::Ge if l0 >= r1 => return L0Result::Proved,
                    BinOp::Gt
                        if l0 > r1 || (l0 >= 0.0 && r1 <= 0.0 && (left_nz || right_nz)) =>
                    {
                        return L0Result::Proved;
                    }
                    BinOp::Le if l1 <= r0 => return L0Result::Proved,
                    BinOp::Lt
                        if l1 < r0 || (l1 <= 0.0 && r0 >= 0.0 && (left_nz || right_nz)) =>
                    {
                        return L0Result::Proved;
                    }
                    _ => {}
                }
            }
            // Never fall through to integer `eval_abs_int` for floating-point comparisons!
            return L0Result::Unknown;
        }

        // 2d. Built-in `Bytes` endian read/write algebraic axioms (roundtrip + disjoint-offset frame)
        if !is_float_cmp {
            match self.check_bytes_cmp_l0(op, left, right, self_var) {
                L0Result::Unknown => {}
                res => return res,
            }
        }

        // 3. Interval check
        let l = self.eval_abs_int(left, self_var);
        let r = self.eval_abs_int(right, self_var);
        let li = l.interval;
        let ri = r.interval;

        let iv_res = match op {
            BinOp::Lt => {
                if !li.is_unbounded_max() && !ri.is_unbounded_min() && li.max < ri.min {
                    L0Result::Proved
                } else if !li.is_unbounded_min() && !ri.is_unbounded_max() && li.min >= ri.max {
                    L0Result::Disproved(format!("`{} < {}` is false", li.min, ri.max))
                } else {
                    L0Result::Unknown
                }
            }
            BinOp::Le => {
                if !li.is_unbounded_max() && !ri.is_unbounded_min() && li.max <= ri.min {
                    L0Result::Proved
                } else if !li.is_unbounded_min() && !ri.is_unbounded_max() && li.min > ri.max {
                    L0Result::Disproved(format!("`{} <= {}` is false", li.min, ri.max))
                } else {
                    L0Result::Unknown
                }
            }
            BinOp::Gt => {
                if !li.is_unbounded_min() && !ri.is_unbounded_max() && li.min > ri.max {
                    L0Result::Proved
                } else if !li.is_unbounded_max() && !ri.is_unbounded_min() && li.max <= ri.min {
                    L0Result::Disproved(format!("`{} > {}` is false", li.max, ri.min))
                } else {
                    L0Result::Unknown
                }
            }
            BinOp::Ge => {
                if !li.is_unbounded_min() && !ri.is_unbounded_max() && li.min >= ri.max {
                    L0Result::Proved
                } else if !li.is_unbounded_max() && !ri.is_unbounded_min() && li.max < ri.min {
                    L0Result::Disproved(format!("`{} >= {}` is false", li.max, ri.min))
                } else {
                    L0Result::Unknown
                }
            }
            BinOp::Eq => {
                // Bitfield pack/unpack invertibility & in-range sign-extension identity in `L0Fast`:
                // e.g. `((a << k) | b) >> k == a`, `((a << k) | b) & ((1 << k) - 1) == b`, `((x << s) >> s) == x`.
                let l_eff = self.simplify_bit_unpack(left, self_var);
                let r_eff = self.simplify_bit_unpack(right, self_var);
                if l_eff.is_some() || r_eff.is_some() {
                    let le = l_eff.as_ref().unwrap_or(left);
                    let re = r_eff.as_ref().unwrap_or(right);
                    if self.bit_exprs_equiv(le, re, self_var) {
                        return L0Result::Proved;
                    }
                    if let (Some(lf), Some(rf)) = (
                        Self::extract_linear_form(le, self_var),
                        Self::extract_linear_form(re, self_var),
                    ) && let Some(diff) = Self::sub_linear_forms(&lf, &rf)
                        && self.linear_implies_zero(&diff)
                    {
                        return L0Result::Proved;
                    }
                }
                if let (Some(lv), Some(rv)) = (li.is_exact(), ri.is_exact())
                    && lv == rv
                {
                    L0Result::Proved
                } else if (!li.is_unbounded_max() && !ri.is_unbounded_min() && li.max < ri.min)
                    || (!ri.is_unbounded_max() && !li.is_unbounded_min() && ri.max < li.min)
                {
                    L0Result::Disproved(format!(
                        "disjoint intervals `[{}..={}] == [{}..={}]`",
                        li.min, li.max, ri.min, ri.max
                    ))
                } else {
                    L0Result::Unknown
                }
            }
            BinOp::Ne => {
                if (ri.is_exact() == Some(0) && l.non_zero)
                    || (li.is_exact() == Some(0) && r.non_zero)
                    || (!li.is_unbounded_max() && !ri.is_unbounded_min() && li.max < ri.min)
                    || (!ri.is_unbounded_max() && !li.is_unbounded_min() && ri.max < li.min)
                {
                    L0Result::Proved
                } else if let (Some(lv), Some(rv)) = (li.is_exact(), ri.is_exact())
                    && lv == rv
                {
                    L0Result::Disproved(format!("`{} != {}` is false", lv, rv))
                } else {
                    L0Result::Unknown
                }
            }
            _ => L0Result::Unknown,
        };
        if iv_res != L0Result::Unknown {
            return iv_res;
        }
        // 4. S3 In-Process `bv_decide` + `grind` (EUF + Rational Farkas + CutSat)
        // Soundness (`D-80`): NEVER apply integer/EUF reflexivity to IEEE-754 floats or bare `PartialEq` generics!
        if !is_float_cmp && !has_non_refl_eq {
            if let Some((bv_res, _)) = self.bv_decide_cmp(op, left, right, self_var)
                && bv_res != L0Result::Unknown
            {
                return bv_res;
            }
            if op == BinOp::Eq && self.grind_prove_euf_eq(left, right, self_var).is_some() {
                return L0Result::Proved;
            }
            if self.grind_prove_cmp_farkas_all(op, left, right, self_var).is_some() {
                return L0Result::Proved;
            }
            if self.grind_prove_cmp_cutsat(op, left, right, self_var) {
                return L0Result::Proved;
            }
        }
        L0Result::Unknown
    }

    fn expr_uses_non_reflexive_eq(&self, expr: &Expr, self_var: Option<&str>) -> bool {
        if let Some(v) = expr_var_name(expr, self_var)
            && self.non_reflexive_eq_vars.contains(&v)
        {
            return true;
        }
        match &expr.kind {
            ExprKind::Unary { expr: inner, .. } | ExprKind::Old(inner) => {
                self.expr_uses_non_reflexive_eq(inner, self_var)
            }
            ExprKind::Binary { left, right, .. } => {
                self.expr_uses_non_reflexive_eq(left, self_var)
                    || self.expr_uses_non_reflexive_eq(right, self_var)
            }
            ExprKind::Block(b) if b.stmts.is_empty() => b
                .tail
                .as_deref()
                .is_some_and(|t| self.expr_uses_non_reflexive_eq(t, self_var)),
            _ => false,
        }
    }
}

#[cfg(test)]
mod def101_l0_tests {
    use super::*;

    #[test]
    fn def101_text_match_with_diverging_guard_and_distinct_ctor_eval_in_l0() {
        let src = r#"
pub type RegId = Int where self >= -1 && self <= 31

pub pure fn f(name Text) Int {
    match name {
        "ZERO" => 0
        "X1" => 1
        "S0" | "FP" => 8
        _ => {
            if name.len() >= 2 && (name.byte_at(0).as!(Int)) == 88 {
                return 15
            }
            -1
        }
    }
}

pub pure fn g() RegId { RegId.from(31) }
pub pure fn h() RegId { core.RegId.from(7) }
"#;
        let prog = taut_syntax::parse(src).expect("parse");
        let mut type_aliases = BTreeMap::new();
        let mut fns = BTreeMap::new();
        for item in &prog.items {
            match item {
                Item::TypeAlias(ta) => {
                    type_aliases.insert(ta.name.clone(), ta.clone());
                }
                Item::Fn(f) => {
                    fns.insert(f.name.clone(), f.clone());
                }
                _ => {}
            }
        }
        let env = L0Env {
            type_aliases: Arc::new(type_aliases),
            ..Default::default()
        };
        let f_tail = fns["f"].body.tail.as_ref().unwrap();
        let f_abs = env.eval_abs_int(f_tail, None);
        assert_eq!(f_abs.interval, Interval { min: -1, max: 8 });

        let g_tail = fns["g"].body.tail.as_ref().unwrap();
        assert_eq!(env.eval_abs_int(g_tail, None).interval, Interval::exact(31));

        let h_tail = fns["h"].body.tail.as_ref().unwrap();
        assert_eq!(env.eval_abs_int(h_tail, None).interval, Interval::exact(7));
    }
}
