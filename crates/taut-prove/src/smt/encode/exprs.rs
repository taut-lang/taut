use super::*;

pub fn encode_expr(expr: &Expr, subst: &BTreeMap<String, String>) -> Result<String, String> {
    encode_expr_with_float_env(expr, subst, &BTreeMap::new(), &BTreeMap::new(), None)
}

pub fn encode_expr_with_reals(
    expr: &Expr,
    subst: &BTreeMap<String, String>,
    real_vars: &BTreeSet<String>,
) -> Result<String, String> {
    let fvars: BTreeMap<String, SmtSort> = real_vars
        .iter()
        .map(|v| (v.clone(), SmtSort::Real))
        .collect();
    encode_expr_with_float_env(expr, subst, &fvars, &BTreeMap::new(), None)
}

pub fn encode_expr_with_real_env(
    expr: &Expr,
    subst: &BTreeMap<String, String>,
    real_vars: &BTreeSet<String>,
    real_fns: &BTreeSet<String>,
) -> Result<String, String> {
    let fvars: BTreeMap<String, SmtSort> = real_vars
        .iter()
        .map(|v| (v.clone(), SmtSort::Real))
        .collect();
    let ffns: BTreeMap<String, SmtSort> = real_fns
        .iter()
        .map(|v| (v.clone(), SmtSort::Real))
        .collect();
    encode_expr_with_float_env(expr, subst, &fvars, &ffns, None)
}

pub(in crate::smt) fn encode_fp_to_int_rtz(encoded_fp: &str, ty_name: &str) -> String {
    match ty_name {
        "UInt8" => format!("(bv2nat ((_ fp.to_ubv 8) RTZ {}))", encoded_fp),
        "UInt16" => format!("(bv2nat ((_ fp.to_ubv 16) RTZ {}))", encoded_fp),
        "UInt32" => format!("(bv2nat ((_ fp.to_ubv 32) RTZ {}))", encoded_fp),
        "UInt64" | "USize" => format!("(bv2nat ((_ fp.to_ubv 64) RTZ {}))", encoded_fp),
        "Int8" => format!(
            "(let ((__tn_bv ((_ fp.to_sbv 8) RTZ {}))) (ite (bvslt __tn_bv #x00) (- (bv2nat __tn_bv) 256) (bv2nat __tn_bv)))",
            encoded_fp
        ),
        "Int16" => format!(
            "(let ((__tn_bv ((_ fp.to_sbv 16) RTZ {}))) (ite (bvslt __tn_bv #x0000) (- (bv2nat __tn_bv) 65536) (bv2nat __tn_bv)))",
            encoded_fp
        ),
        "Int32" => format!(
            "(let ((__tn_bv ((_ fp.to_sbv 32) RTZ {}))) (ite (bvslt __tn_bv #x00000000) (- (bv2nat __tn_bv) 4294967296) (bv2nat __tn_bv)))",
            encoded_fp
        ),
        _ => format!(
            "(let ((__tn_bv ((_ fp.to_sbv 64) RTZ {}))) (ite (bvslt __tn_bv #x0000000000000000) (- (bv2nat __tn_bv) 18446744073709551616) (bv2nat __tn_bv)))",
            encoded_fp
        ),
    }
}

pub fn encode_expr_with_float_env(
    expr: &Expr,
    subst: &BTreeMap<String, String>,
    float_vars: &BTreeMap<String, SmtSort>,
    float_fns: &BTreeMap<String, SmtSort>,
    default_fp: Option<SmtSort>,
) -> Result<String, String> {
    let empty_params = BTreeMap::new();
    encode_expr_with_float_env_and_params(
        expr,
        subst,
        float_vars,
        float_fns,
        &empty_params,
        default_fp,
    )
}

pub fn encode_expr_with_float_env_and_params(
    expr: &Expr,
    subst: &BTreeMap<String, String>,
    float_vars: &BTreeMap<String, SmtSort>,
    float_fns: &BTreeMap<String, SmtSort>,
    fn_param_sorts: &BTreeMap<String, Vec<SmtSort>>,
    default_fp: Option<SmtSort>,
) -> Result<String, String> {
    encode_expr_with_float_env_and_aliases(
        expr,
        subst,
        float_vars,
        float_fns,
        fn_param_sorts,
        &BTreeMap::new(),
        default_fp,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn encode_expr_with_float_env_and_aliases(
    expr: &Expr,
    subst: &BTreeMap<String, String>,
    float_vars: &BTreeMap<String, SmtSort>,
    float_fns: &BTreeMap<String, SmtSort>,
    fn_param_sorts: &BTreeMap<String, Vec<SmtSort>>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
    default_fp: Option<SmtSort>,
) -> Result<String, String> {
    encode_expr_with_mode(
        expr,
        subst,
        float_vars,
        float_fns,
        fn_param_sorts,
        type_aliases,
        default_fp,
        BlockMode::ValueExpr,
    )
}

#[allow(clippy::too_many_arguments)]
pub(in crate::smt) fn encode_expr_with_mode(
    expr: &Expr,
    subst: &BTreeMap<String, String>,
    float_vars: &BTreeMap<String, SmtSort>,
    float_fns: &BTreeMap<String, SmtSort>,
    fn_param_sorts: &BTreeMap<String, Vec<SmtSort>>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
    default_fp: Option<SmtSort>,
    mode: BlockMode,
) -> Result<String, String> {
    if mode == BlockMode::MustReturn
        && !matches!(
            &expr.kind,
            ExprKind::If { .. } | ExprKind::Match { .. } | ExprKind::Block(_) | ExprKind::Wrapping(_)
        )
    {
        return Err("non-returning tail expression in statement-position branch".into());
    }
    match &expr.kind {
        ExprKind::Int(n) => {
            if *n < 0 {
                Ok(format!("(- {})", -(*n as i128)))
            } else {
                Ok(n.to_string())
            }
        }
        ExprKind::UnitValue { value, unit } => {
            let n = taut_syntax::unit_value_scaled(*value, unit);
            if n < 0 {
                Ok(format!("(- {})", -(n as i128)))
            } else {
                Ok(n.to_string())
            }
        }
        ExprKind::Float(x) => format_fp_literal(*x, default_fp.unwrap_or(SmtSort::Real)),
        ExprKind::Bool(b) => Ok(if *b { "true".into() } else { "false".into() }),
        ExprKind::Ident(s) => {
            if s == "None" {
                return Ok("TN_None".into());
            }
            if let Some(rep) = subst.get(s) {
                Ok(subst_val_to_smt(rep))
            } else {
                if let Some(reg) = super::adt::active_adt_registry() {
                    if let Some(vi) = reg.lookup_variant(s) {
                        if vi.field_sorts.is_empty() {
                            return Ok(vi.ctor_sym.clone());
                        }
                    }
                }
                Ok(smt_ident(s))
            }
        }
        ExprKind::Old(inner) => match &inner.kind {
            ExprKind::Ident(s) => Ok(smt_ident(&format!("old__{}", s))),
            ExprKind::Field { target, field } => {
                if let ExprKind::Ident(base) = &target.kind {
                    Ok(smt_ident(&format!("old__{}__{}", base, field)))
                } else {
                    Err("complex old(...) target in SMT".into())
                }
            }
            _ => Err("old(...) expects variable or field in SMT".into()),
        },
        ExprKind::Cast { expr: inner, ty } => {
            let resolved_name = resolve_alias_base_name(ty, type_aliases)
                .map(ToString::to_string)
                .unwrap_or_else(|| ty.display_name());
            // NEVER propagate a narrowing destination precision (e.g. `as Float32`) down into
            // compound inner arithmetic expressions! `(16777217.0 - 16777216.0) as Float32`
            // evaluates the subtraction in Float64 (= 1.0) first and ONLY THEN narrows to Float32.
            let inner_hint = match &inner.kind {
                ExprKind::Float(_)
                    if resolved_name == "Float32" && default_fp.is_some_and(|s| s.is_fp()) =>
                {
                    Some(SmtSort::Float32)
                }
                ExprKind::Float(_)
                    if matches!(resolved_name.as_str(), "Float" | "Float64")
                        && default_fp.is_some_and(|s| s.is_fp()) =>
                {
                    Some(SmtSort::Float64)
                }
                _ => {
                    if default_fp.is_some_and(|s| s.is_fp()) {
                        Some(SmtSort::Float64)
                    } else {
                        default_fp
                    }
                }
            };
            let inner_sort = expr_float_sort_with_aliases(
                inner,
                subst,
                float_vars,
                float_fns,
                type_aliases,
                inner_hint,
            );
            let s = encode_expr_with_float_env_and_aliases(
                inner,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                inner_hint,
            )?;
            match resolved_name.as_str() {
                "Float" | "Float64" => {
                    let tgt = if default_fp.is_some_and(|d| d.is_fp()) {
                        SmtSort::Float64
                    } else {
                        SmtSort::Real
                    };
                    Ok(coerce_to_float_sort(s, inner_sort, tgt))
                }
                "Float32" => {
                    let tgt = if default_fp.is_some_and(|d| d.is_fp()) {
                        SmtSort::Float32
                    } else {
                        SmtSort::Real
                    };
                    Ok(coerce_to_float_sort(s, inner_sort, tgt))
                }
                "Float16" | "BFloat16" => {
                    Err(format!("unsupported `{}` cast in SMT (Fail-Closed)", resolved_name))
                }
                "Int" | "Int64" | "Int32" | "Int16" | "Int8" | "UInt8" | "UInt16" | "UInt32"
                | "UInt64" | "USize" | "ISize" => match inner_sort {
                    Some(SmtSort::Float64 | SmtSort::Float32) => {
                        // Taut runtime (Cranelift `fcvt_to_sint_sat` & LLVM `fptosi`/`fptoui`)
                        // truncates toward zero (`RTZ`), NEVER floors (`to_int`)!
                        Ok(encode_fp_to_int_rtz(&s, resolved_name.as_str()))
                    }
                    Some(SmtSort::Real) => Ok(format!(
                        "(let ((__tn_r {})) (ite (>= __tn_r 0.0) (to_int __tn_r) (- (to_int (- __tn_r)))))",
                        s
                    )),
                    _ => {
                        if matches!(resolved_name.as_str(), "UInt64" | "USize")
                            && let ExprKind::Int(n) = inner.kind
                            && n < 0
                        {
                            return Ok((n as u64).to_string());
                        }
                        Ok(s)
                    }
                },
                _ => Ok(s),
            }
        }
        ExprKind::Field { target, field } => {
            if let ExprKind::Ident(base) = &target.kind {
                let full = format!("{}.{}", base, field);
                if let Some(rep) = subst.get(&full) {
                    return Ok(rep.clone());
                }
                if base == "self" {
                    if let Some(prefix) = subst.get("self") {
                        return Ok(smt_ident(&format!("{}.{}", prefix, field)));
                    }
                    return Ok(smt_ident(field));
                }
                if let Some(prefix) = subst.get(base) {
                    if !prefix.starts_with('(') {
                        return Ok(smt_ident(&format!("{}.{}", prefix, field)));
                    }
                }
                if let Some(reg) = super::adt::active_adt_registry() {
                    if let Some(vi) = reg.lookup_qualified(base, field) {
                        if vi.field_sorts.is_empty() {
                            return Ok(vi.ctor_sym.clone());
                        }
                    }
                }
                return Ok(smt_ident(&full));
            }
            if let Some((full, is_raw)) = resolve_smt_field_path(expr, subst) {
                if is_raw {
                    return Ok(full);
                }
                return Ok(smt_ident(&full));
            }
            Err("complex field projection in SMT".into())
        }
        ExprKind::TupleIndex { target, index } => {
            if let ExprKind::Ident(base) = &target.kind {
                let full = format!("{}.{}", base, index);
                if let Some(rep) = subst.get(&full) {
                    return Ok(rep.clone());
                }
                if let Some(prefix) = subst.get(base) {
                    if !prefix.starts_with('(') {
                        return Ok(smt_ident(&format!("{}.{}", prefix, index)));
                    }
                }
                return Ok(smt_ident(&full));
            }
            if let Some((full, is_raw)) = resolve_smt_field_path(expr, subst) {
                if is_raw {
                    return Ok(full);
                }
                return Ok(smt_ident(&full));
            }
            Err("complex tuple projection in SMT".into())
        }
        ExprKind::Unary { op, expr } => {
            let inner_sort = expr_float_sort_with_aliases(
                expr,
                subst,
                float_vars,
                float_fns,
                type_aliases,
                default_fp,
            );
            let inner = encode_expr_with_float_env_and_aliases(
                expr,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                default_fp,
            )?;
            match op {
                UnOp::Neg => {
                    if inner_sort.is_some_and(|s| s.is_fp()) {
                        Ok(format!("(fp.neg {})", inner))
                    } else {
                        Ok(format!("(- {})", inner))
                    }
                }
                UnOp::Not => {
                    let inner_b = coerce_smt_term_to_bool(expr, inner);
                    Ok(format!("(not {})", inner_b))
                }
                UnOp::BitNot => {
                    match infer_smt_int_scalar_kind(expr, subst, type_aliases) {
                        Some(sk) if sk.is_unsigned() => {
                            let max_u = sk.max_i128().unwrap_or(u64::MAX as i128);
                            Ok(format!("(- {} {})", max_u, inner))
                        }
                        Some(_) => Ok(format!("(- (- 1) {})", inner)),
                        None => Err("bitwise complement `~` on unknown integer width unsupported in Int theory".into()),
                    }
                }
            }
        }
        ExprKind::Binary { op, left, right } => {
            let supports_float_coercion = matches!(
                op,
                BinOp::Add
                    | BinOp::Sub
                    | BinOp::Mul
                    | BinOp::Div
                    | BinOp::Eq
                    | BinOp::Ne
                    | BinOp::Lt
                    | BinOp::Le
                    | BinOp::Gt
                    | BinOp::Ge
            );
            let ieee_fp_mode = default_fp.is_some_and(|s| s.is_fp());
            let ls_raw = expr_float_sort_core(
                left,
                subst,
                float_vars,
                float_fns,
                type_aliases,
                ieee_fp_mode,
                None,
            );
            let rs_raw = expr_float_sort_core(
                right,
                subst,
                float_vars,
                float_fns,
                type_aliases,
                ieee_fp_mode,
                None,
            );
            let target_float = if supports_float_coercion {
                combine_float_sorts(ls_raw, rs_raw, default_fp)
            } else {
                None
            };
            let op_default = target_float.or(default_fp);
            let left_sort = expr_float_sort_with_aliases(
                left,
                subst,
                float_vars,
                float_fns,
                type_aliases,
                op_default,
            );
            let right_sort = expr_float_sort_with_aliases(
                right,
                subst,
                float_vars,
                float_fns,
                type_aliases,
                op_default,
            );
            let mut l = encode_expr_with_float_env_and_aliases(
                left,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                op_default,
            )?;
            let mut r = encode_expr_with_float_env_and_aliases(
                right,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                op_default,
            )?;
            if let Some(tf) = target_float {
                l = coerce_to_float_sort(l, left_sort, tf);
                r = coerce_to_float_sort(r, right_sort, tf);
            }
            if target_float.is_some_and(|s| s.is_fp()) {
                return match op {
                    BinOp::Add => Ok(format!("(fp.add RNE {} {})", l, r)),
                    BinOp::Sub => Ok(format!("(fp.sub RNE {} {})", l, r)),
                    BinOp::Mul => Ok(format!("(fp.mul RNE {} {})", l, r)),
                    BinOp::Div => Ok(format!("(fp.div RNE {} {})", l, r)),
                    BinOp::Lt => Ok(format!("(fp.lt {} {})", l, r)),
                    BinOp::Le => Ok(format!("(fp.leq {} {})", l, r)),
                    BinOp::Gt => Ok(format!("(fp.gt {} {})", l, r)),
                    BinOp::Ge => Ok(format!("(fp.geq {} {})", l, r)),
                    BinOp::Eq => Ok(format!("(fp.eq {} {})", l, r)),
                    BinOp::Ne => Ok(format!("(not (fp.eq {} {}))", l, r)),
                    _ => Err(format!("unsupported IEEE-754 SMT op {:?}", op)),
                };
            }
            match op {
                BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                    let Some(sk) = infer_smt_int_scalar_kind(expr, subst, type_aliases) else {
                        return Err(format!(
                            "bitwise {:?} on unknown integer width unsupported in Int theory",
                            op
                        ));
                    };
                    let bits = sk.bit_width();
                    let modulus: u128 = 1u128 << bits;
                    let half: u128 = 1u128 << (bits - 1);
                    if *op == BinOp::BitAnd {
                        // Pure-LIA exact encoding for constant power-of-two masks `x & (2^k - 1)`:
                        // Valid iff `2^k` clears the sign bit (signed: `2^k <= 2^(bits-1)`) or fits
                        // within `2^bits` (unsigned: `2^k <= 2^bits`).
                        let max_mod: u128 = if sk.is_unsigned() { modulus } else { half };
                        if let Some(m) = extract_smt_pow2_bitand_modulus(right) {
                            if m == 0 {
                                return Ok("0".into());
                            }
                            if m <= max_mod {
                                return Ok(format!("(mod {} {})", l, m));
                            }
                        }
                        if let Some(m) = extract_smt_pow2_bitand_modulus(left) {
                            if m == 0 {
                                return Ok("0".into());
                            }
                            if m <= max_mod {
                                return Ok(format!("(mod {} {})", r, m));
                            }
                        }
                    }
                    let bv_op = match op {
                        BinOp::BitAnd => "bvand",
                        BinOp::BitOr => "bvor",
                        BinOp::BitXor => "bvxor",
                        _ => unreachable!(),
                    };
                    let raw = format!(
                        "(bv2nat ({} ((_ int2bv {}) {}) ((_ int2bv {}) {})))",
                        bv_op, bits, l, bits, r
                    );
                    if sk.is_unsigned() {
                        return Ok(raw);
                    }
                    return Ok(format!(
                        "(let ((__bv {})) (ite (>= __bv {}) (- __bv {}) __bv))",
                        raw, half, modulus
                    ));
                }
                BinOp::Shl => {
                    let Some(sk) = infer_smt_int_scalar_kind(left, subst, type_aliases) else {
                        return Err("left shift `<<` on unknown integer width unsupported in Int theory".into());
                    };
                    let bits = sk.bit_width();
                    let modulus: u128 = 1u128 << bits;
                    let half: u128 = 1u128 << (bits - 1);
                    let wrap_signed = |raw: String| -> String {
                        if sk.is_unsigned() {
                            raw
                        } else {
                            format!(
                                "(let ((__sh {})) (ite (>= __sh {}) (- __sh {}) __sh))",
                                raw, half, modulus
                            )
                        }
                    };
                    // Exact pure-LIA two's-complement `bits`-bit left shift for constant `k in 0..bits` (`k <= 62`):
                    if let ExprKind::Int(k) = right.kind {
                        if k >= 0 && k < bits as i64 && k <= 62 {
                            let raw = if k == 0 {
                                format!("(mod {} {})", l, modulus)
                            } else {
                                let mult = 1u128 << (k as u32);
                                format!("(mod (* {} {}) {})", l, mult, modulus)
                            };
                            return Ok(wrap_signed(raw));
                        }
                    }
                    let raw = format!(
                        "(bv2nat (bvshl ((_ int2bv {}) {}) ((_ int2bv {}) {})))",
                        bits, l, bits, r
                    );
                    return Ok(wrap_signed(raw));
                }
                BinOp::Shr => {
                    let Some(sk) = infer_smt_int_scalar_kind(left, subst, type_aliases) else {
                        return Err("right shift `>>` on unknown integer width unsupported in Int theory".into());
                    };
                    let bits = sk.bit_width();
                    let modulus: u128 = 1u128 << bits;
                    let half: u128 = 1u128 << (bits - 1);
                    // Pure-LIA exact encoding for constant right shift `x >> k` (`0 <= k < bits`, `k <= 62`):
                    // Arithmetic right shift for signed values and logical right shift for non-negative
                    // unsigned values both equal SMT-LIB Euclidean `(div x 2^k)`!
                    if let ExprKind::Int(k) = right.kind {
                        if k == 0 {
                            return Ok(l);
                        }
                        if k >= 1 && k < bits as i64 && k <= 62 {
                            let d = 1u128 << (k as u32);
                            return Ok(format!("(div {} {})", l, d));
                        }
                    }
                    if sk.is_unsigned() {
                        return Ok(format!(
                            "(bv2nat (bvlshr ((_ int2bv {}) {}) ((_ int2bv {}) {})))",
                            bits, l, bits, r
                        ));
                    }
                    return Ok(format!(
                        "(let ((__sr (bv2nat (bvashr ((_ int2bv {}) {}) ((_ int2bv {}) {}))))) (ite (>= __sr {}) (- __sr {}) __sr))",
                        bits, l, bits, r, half, modulus
                    ));
                }
                _ => {}
            }
            let sym = match op {
                BinOp::And => {
                    let lb = coerce_smt_term_to_bool(left, l);
                    let rb = coerce_smt_term_to_bool(right, r);
                    return Ok(format!("(and {} {})", lb, rb));
                }
                BinOp::Or => {
                    let lb = coerce_smt_term_to_bool(left, l);
                    let rb = coerce_smt_term_to_bool(right, r);
                    return Ok(format!("(or {} {})", lb, rb));
                }
                BinOp::Implies => {
                    let lb = coerce_smt_term_to_bool(left, l);
                    let rb = coerce_smt_term_to_bool(right, r);
                    return Ok(format!("(=> {} {})", lb, rb));
                }
                BinOp::Eq => {
                    let (lb, rb) = align_bool_int_pair(left, l, right, r);
                    return Ok(format!("(= {} {})", lb, rb));
                }
                BinOp::Ne => {
                    let (lb, rb) = align_bool_int_pair(left, l, right, r);
                    return Ok(format!("(not (= {} {}))", lb, rb));
                }
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                BinOp::Add => "+",
                BinOp::Sub => "-",
                BinOp::Mul => "*",
                BinOp::Div => {
                    if target_float.is_some() {
                        "/"
                    } else {
                        return Ok(encode_smt_tdiv(&l, &r));
                    }
                }
                BinOp::Mod => return Ok(encode_smt_tmod(&l, &r)),
                _ => return Err(format!("unsupported SMT op {:?}", op)),
            };
            Ok(format!("({} {} {})", sym, l, r))
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            let c = coerce_smt_term_to_bool(
                cond,
                encode_expr_with_mode(
                    cond,
                    subst,
                    float_vars,
                    float_fns,
                    fn_param_sorts,
                    type_aliases,
                    default_fp,
                    BlockMode::ValueExpr,
                )?,
            );
            let t = encode_stmts(
                &then_block.stmts,
                then_block.tail.as_deref(),
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                default_fp,
                mode,
            )?;
            let e = match else_branch {
                Some(eb) => encode_expr_with_mode(
                    eb,
                    subst,
                    float_vars,
                    float_fns,
                    fn_param_sorts,
                    type_aliases,
                    default_fp,
                    mode,
                )?,
                None => return Err("if without else in pure SMT expression".into()),
            };
            let (t, e) = match (then_block.tail.as_deref(), else_branch.as_deref()) {
                (Some(te), Some(ee)) => align_bool_int_pair(te, t, ee, e),
                _ => (t, e),
            };
            Ok(format!("(ite {} {} {})", c, t, e))
        }
        ExprKind::Match { scrutinee, arms } => {
            let sc = encode_expr_with_mode(
                scrutinee,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                default_fp,
                BlockMode::ValueExpr,
            )?;
            let sc_float_sort = expr_float_sort_with_aliases(
                scrutinee,
                subst,
                float_vars,
                float_fns,
                type_aliases,
                default_fp,
            );
            // Bind evaluated scrutinee once in a fresh non-colliding SMT binder so pattern
            // variables (`match x { v => { let x = 99; v } }`) can NEVER be captured by inner `let`!
            let mut used = BTreeSet::new();
            for a in arms {
                for p in &a.patterns {
                    collect_smt_idents_pat(p, &mut used);
                }
                if let Some(g) = &a.guard {
                    collect_smt_idents_expr(g, &mut used);
                }
                collect_smt_idents_expr(&a.body, &mut used);
            }
            for (k, val) in subst {
                used.insert(k.clone());
                collect_smt_tokens(val, &mut used);
            }
            let sc_var = fresh_smt_binder("__tn_match", &used);
            let mut match_floats = float_vars.clone();
            if let Some(fs) = sc_float_sort {
                match_floats.insert(sc_var.clone(), fs);
            }
            let body = encode_match_arms(
                &sc_var,
                arms,
                subst,
                &match_floats,
                float_fns,
                fn_param_sorts,
                type_aliases,
                default_fp,
                mode,
            )?;
            Ok(format!("(let (({} {})) {})", sc_var, sc, body))
        }
        ExprKind::Block(blk) => encode_stmts(
            &blk.stmts,
            blk.tail.as_deref(),
            subst,
            float_vars,
            float_fns,
            fn_param_sorts,
            type_aliases,
            default_fp,
            mode,
        ),
        ExprKind::Index { target, index } => {
            let idx_s = encode_expr_with_float_env_and_aliases(
                index,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                None,
            )?;
            match &target.kind {
                ExprKind::Ident(v) if v.starts_with("__arr__") => {
                    let arr_s = subst
                        .get(v)
                        .map(|r| smt_ident(r))
                        .unwrap_or_else(|| smt_ident(v));
                    Ok(format!("(select {} {})", arr_s, idx_s))
                }
                ExprKind::Ident(v) => {
                    let v_res = subst.get(v).map(|s| s.as_str()).unwrap_or(v.as_str());
                    let flat = v_res.replace('.', "__");
                    let ak = format!("__arr__{}", flat);
                    let lk = format!("__len__{}", flat);
                    let arr_s = subst
                        .get(&ak)
                        .map(|r| smt_ident(r))
                        .unwrap_or_else(|| smt_ident(&ak));
                    let len_s = subst
                        .get(&lk)
                        .map(|r| smt_ident(r))
                        .unwrap_or_else(|| smt_ident(&lk));
                    // Runtime list indexing returns `0` when `idx < 0 || idx >= len(list)`!
                    Ok(encode_list_get_guarded(&arr_s, &len_s, &idx_s))
                }
                ExprKind::Field { .. } => {
                    if let Some(flat) = flatten_smt_field_path(target, subst) {
                        let ak = format!("__arr__{}", flat);
                        let lk = format!("__len__{}", flat);
                        let arr_s = subst
                            .get(&ak)
                            .map(|r| smt_ident(r))
                            .unwrap_or_else(|| smt_ident(&ak));
                        let len_s = subst
                            .get(&lk)
                            .map(|r| smt_ident(r))
                            .unwrap_or_else(|| smt_ident(&lk));
                        Ok(encode_list_get_guarded(&arr_s, &len_s, &idx_s))
                    } else {
                        Err("complex array field target in SMT".into())
                    }
                }
                _ => Err("complex array target in SMT".into()),
            }
        }
        ExprKind::Quantifier {
            is_forall,
            var,
            var_ty,
            triggers,
            lo,
            hi,
            body,
        } => {
            // Encode range endpoints first in the OUTER scope so endpoint capture (e.g.
            // `forall i in 0..i { false }`) is detected BEFORE choosing the SMT binder name!
            let range_bounds = if var_ty.is_none() {
                let lo_s = encode_expr_with_float_env_and_aliases(
                    lo,
                    subst,
                    float_vars,
                    float_fns,
                    fn_param_sorts,
                    type_aliases,
                    default_fp,
                )?;
                let hi_s = encode_expr_with_float_env_and_aliases(
                    hi,
                    subst,
                    float_vars,
                    float_fns,
                    fn_param_sorts,
                    type_aliases,
                    default_fp,
                )?;
                Some((lo_s, hi_s))
            } else {
                None
            };
            let mut inner_subst = subst.clone();
            inner_subst.retain(|k, _| !smt_key_matches_var(k, var));
            let raw_v_s = smt_ident(var);
            let captures_subst = inner_subst
                .values()
                .any(|val| smt_text_mentions_ident(&subst_val_to_smt(val), &raw_v_s));
            let captures_bounds = range_bounds.as_ref().is_some_and(|(lo_s, hi_s)| {
                smt_text_mentions_ident(lo_s, &raw_v_s) || smt_text_mentions_ident(hi_s, &raw_v_s)
            });
            let is_fresh_renamed = captures_subst || captures_bounds;
            let v_s = if is_fresh_renamed {
                let mut used = BTreeSet::new();
                collect_smt_idents_expr(body, &mut used);
                for t in triggers {
                    collect_smt_idents_expr(t, &mut used);
                }
                for (k, val) in &inner_subst {
                    used.insert(k.clone());
                    used.insert(smt_ident(k));
                    collect_smt_tokens(&subst_val_to_smt(val), &mut used);
                }
                if let Some((lo_s, hi_s)) = &range_bounds {
                    collect_smt_tokens(lo_s, &mut used);
                    collect_smt_tokens(hi_s, &mut used);
                }
                let fresh = fresh_smt_binder("__tn_q", &used);
                inner_subst.insert(var.clone(), fresh.clone());
                fresh
            } else {
                raw_v_s
            };
            let qsort = var_ty
                .as_deref()
                .map(|t| type_to_smt_sort_enum_with_aliases(t, type_aliases))
                .transpose()?
                .unwrap_or(SmtSort::Int);
            let mut inner_sorts = float_vars.clone();
            if is_fresh_renamed {
                inner_sorts.retain(|k, _| !smt_key_matches_var(k, &v_s));
                if qsort.is_float_like() || qsort.is_ghost_view() {
                    inner_sorts.insert(v_s.clone(), qsort);
                }
            } else if qsort.is_float_like() || qsort.is_ghost_view() {
                inner_sorts.retain(|k, _| !smt_key_matches_var_or_ident(k, var, &v_s));
                inner_sorts.insert(var.clone(), qsort);
                inner_sorts.insert(v_s.clone(), qsort);
            } else {
                inner_sorts.retain(|k, _| !smt_key_matches_var_or_ident(k, var, &v_s));
            }
            // Scope integer scalar kinds strictly across the quantifier binder:
            // - Bounded quantifiers (`forall i in lo..hi`) ALWAYS have checker type `Int` (`I64`),
            //   never inferred from unsigned `lo`/`hi` endpoints!
            // - When `v_s` is fresh-renamed, preserve outer `var` in `inner_int_kinds` so outer
            //   substitutions mapping another name -> `var` keep the outer kind, while bound `var`
            //   maps via `inner_subst` to `v_s` and receives `binder_int_sk`!
            let binder_int_sk = if let Some(t) = var_ty.as_deref() {
                resolve_smt_scalar_kind(t, type_aliases).filter(|sk| sk.is_int())
            } else {
                Some(taut_syntax::ScalarKind::I64)
            };
            let mut inner_int_kinds = clone_active_int_var_kinds();
            if is_fresh_renamed {
                inner_int_kinds.retain(|k, _| !smt_key_matches_var(k, &v_s));
                if let Some(sk) = binder_int_sk {
                    inner_int_kinds.insert(v_s.clone(), sk);
                }
            } else {
                inner_int_kinds.retain(|k, _| !smt_key_matches_var_or_ident(k, var, &v_s));
                if let Some(sk) = binder_int_sk {
                    inner_int_kinds.insert(var.clone(), sk);
                    inner_int_kinds.insert(v_s.clone(), sk);
                }
            }
            let binder_elem_sk = var_ty
                .as_deref()
                .and_then(|t| resolve_smt_elem_scalar_kind(t, type_aliases));
            let mut inner_elem_kinds = clone_active_elem_int_kinds();
            if is_fresh_renamed {
                inner_elem_kinds.retain(|k, _| !smt_key_matches_var(k, &v_s));
                if let Some(esk) = binder_elem_sk {
                    inner_elem_kinds.insert(v_s.clone(), esk);
                }
            } else {
                inner_elem_kinds.retain(|k, _| !smt_key_matches_var_or_ident(k, var, &v_s));
                if let Some(esk) = binder_elem_sk {
                    inner_elem_kinds.insert(var.clone(), esk);
                    inner_elem_kinds.insert(v_s.clone(), esk);
                }
            }
            let body_s = with_active_int_var_kinds(&inner_int_kinds, || {
                with_active_elem_int_kinds(&inner_elem_kinds, || {
                    encode_expr_with_float_env_and_aliases(
                        body, &inner_subst, &inner_sorts, float_fns, fn_param_sorts, type_aliases, default_fp,
                    )
                })
            })?;
            let guarded_body = if let Some((lo_s, hi_s)) = range_bounds {
                if *is_forall {
                    format!("(=> (and (<= {} {}) (< {} {})) {})", lo_s, v_s, v_s, hi_s, body_s)
                } else {
                    format!("(and (<= {} {}) (< {} {}) {})", lo_s, v_s, v_s, hi_s, body_s)
                }
            } else {
                body_s
            };
            let final_body = if triggers.is_empty() {
                guarded_body
            } else {
                let enc_trigs = with_active_int_var_kinds(&inner_int_kinds, || {
                    with_active_elem_int_kinds(&inner_elem_kinds, || {
                        let mut out = Vec::with_capacity(triggers.len());
                        for t in triggers {
                            out.push(encode_expr_with_float_env_and_aliases(
                                t, &inner_subst, &inner_sorts, float_fns, fn_param_sorts, type_aliases, default_fp,
                            )?);
                        }
                        Ok::<Vec<String>, String>(out)
                    })
                })?;
                format!("(! {} :pattern ({}))", guarded_body, enc_trigs.join(" "))
            };
            let qkw = if *is_forall { "forall" } else { "exists" };
            Ok(format!("({} (({} {})) {})", qkw, v_s, qsort.as_str(), final_body))
        }
        ExprKind::Call { callee, args } => {
            if let ExprKind::Field { target, field } = &callee.kind {
                if field == "raw" && args.is_empty() {
                    return encode_expr_with_float_env_and_aliases(
                        target,
                        subst,
                        float_vars,
                        float_fns,
                        fn_param_sorts,
                        type_aliases,
                        default_fp,
                    );
                }
                if (field == "from" || field == "new") && args.len() == 1 {
                    let distinct_name = match &target.kind {
                        ExprKind::Ident(n) => Some(n.as_str()),
                        ExprKind::GenericInst { expr: inner, .. } => match &inner.kind {
                            ExprKind::Ident(n) => Some(n.as_str()),
                            _ => None,
                        },
                        _ => None,
                    };
                    if distinct_name
                        .and_then(|n| type_aliases.get(n))
                        .is_some_and(|ta| ta.is_distinct)
                    {
                        return encode_expr_with_float_env_and_aliases(
                            &args[0].value,
                            subst,
                            float_vars,
                            float_fns,
                            fn_param_sorts,
                            type_aliases,
                            default_fp,
                        );
                    }
                }
            }
            if let ExprKind::Field { target, field } = &callee.kind
                && field == "is_empty"
                && args.is_empty()
            {
                let len_s = match &target.kind {
                    ExprKind::List(elems) => Some(elems.len().to_string()),
                    ExprKind::Str(s) => Some(s.len().to_string()),
                    ExprKind::Ident(var) => {
                        let resolved = subst.get(var).map(|s| s.as_str()).unwrap_or(var.as_str());
                        Some(smt_ident(&format!("__len__{}", resolved.replace('.', "__"))))
                    }
                    ExprKind::Field { .. } => flatten_smt_field_path(target, subst)
                        .map(|full| smt_ident(&format!("__len__{}", full.replace('.', "__")))),
                    _ => None,
                };
                if let Some(ls) = len_s {
                    return Ok(format!("(= {} 0)", ls));
                }
            }
            let len_target_opt = match &callee.kind {
                ExprKind::Ident(fname)
                    if (fname == "len" || fname == "bytes_len") && args.len() == 1 =>
                {
                    Some(&args[0].value)
                }
                ExprKind::Field { target, field }
                    if matches!(field.as_str(), "len" | "byte_len") && args.is_empty() =>
                {
                    Some(target.as_ref())
                }
                _ => None,
            };
            if let Some(len_target) = len_target_opt {
                if infer_ghost_view_sort(len_target, subst, float_vars) == Some(SmtSort::IntSeq) {
                    let t_s = encode_expr_with_float_env_and_aliases(
                        len_target,
                        subst,
                        float_vars,
                        float_fns,
                        fn_param_sorts,
                        type_aliases,
                        None,
                    )?;
                    return Ok(format!("(seq.len {})", t_s));
                }
                if let ExprKind::List(elems) = &len_target.kind {
                    return Ok(elems.len().to_string());
                }
                if let ExprKind::Str(s) = &len_target.kind {
                    return Ok(s.len().to_string());
                }
                if let ExprKind::Ident(var) = &len_target.kind {
                    let resolved = subst.get(var).map(|s| s.as_str()).unwrap_or(var.as_str());
                    return Ok(smt_ident(&format!("__len__{}", resolved.replace('.', "__"))));
                }
                if let ExprKind::Field { target, field } = &len_target.kind {
                    if let ExprKind::Ident(base) = &target.kind {
                        let resolved_base = subst.get(base).map(|s| s.as_str()).unwrap_or(base.as_str());
                        let full = format!("{}.{}", resolved_base, field);
                        let resolved = subst.get(&full).map(|s| s.as_str()).unwrap_or(full.as_str());
                        return Ok(smt_ident(&format!("__len__{}", resolved.replace('.', "__"))));
                    }
                }
                if let Ok((_, l_s)) = encode_bytes_expr_arr_len(
                    len_target,
                    subst,
                    float_vars,
                    float_fns,
                    fn_param_sorts,
                    type_aliases,
                ) {
                    return Ok(l_s);
                }
            }
            if let ExprKind::Ident(fname) = &callee.kind {
                if fname == "is_finite" && args.len() == 1 {
                    let arg_sort = expr_float_sort_with_aliases(
                        &args[0].value,
                        subst,
                        float_vars,
                        float_fns,
                        type_aliases,
                        default_fp,
                    );
                    let arg_s = encode_expr_with_float_env_and_aliases(
                        &args[0].value,
                        subst,
                        float_vars,
                        float_fns,
                        fn_param_sorts,
                        type_aliases,
                        default_fp,
                    )?;
                    return match arg_sort {
                        Some(SmtSort::Float64 | SmtSort::Float32) => Ok(format!(
                            "(and (not (fp.isNaN {})) (not (fp.isInfinite {})))",
                            arg_s, arg_s
                        )),
                        Some(SmtSort::Real) => Ok("true".into()),
                        _ => {
                            if matches!(&args[0].value.kind, ExprKind::Int(_)) {
                                Ok("true".into())
                            } else {
                                Err("is_finite argument has unresolved/non-FP SMT sort (Fail-Closed)".into())
                            }
                        }
                    };
                }
                if fname == "__smt_bind_eq" && args.len() == 2 {
                    let ieee_fp_mode = default_fp.is_some_and(|s| s.is_fp());
                    let ls = expr_float_sort_core(
                        &args[0].value,
                        subst,
                        float_vars,
                        float_fns,
                        type_aliases,
                        ieee_fp_mode,
                        None,
                    );
                    let rs = expr_float_sort_core(
                        &args[1].value,
                        subst,
                        float_vars,
                        float_fns,
                        type_aliases,
                        ieee_fp_mode,
                        None,
                    );
                    let target = combine_float_sorts(ls, rs, default_fp);
                    let eff = target.or(default_fp);
                    let l = encode_expr_with_float_env_and_aliases(
                        &args[0].value,
                        subst,
                        float_vars,
                        float_fns,
                        fn_param_sorts,
                        type_aliases,
                        eff,
                    )?;
                    let r = encode_expr_with_float_env_and_aliases(
                        &args[1].value,
                        subst,
                        float_vars,
                        float_fns,
                        fn_param_sorts,
                        type_aliases,
                        eff,
                    )?;
                    let l_s = expr_float_sort_with_aliases(
                        &args[0].value,
                        subst,
                        float_vars,
                        float_fns,
                        type_aliases,
                        eff,
                    );
                    let r_s = expr_float_sort_with_aliases(
                        &args[1].value,
                        subst,
                        float_vars,
                        float_fns,
                        type_aliases,
                        eff,
                    );
                    let (lf, rf) = if let Some(tf) = target {
                        (
                            coerce_to_float_sort(l, l_s, tf),
                            coerce_to_float_sort(r, r_s, tf),
                        )
                    } else {
                        (l, r)
                    };
                    return Ok(format!("(= {} {})", lf, rf));
                }
                if fname == "__smt_const_array" && args.len() == 1 {
                    let v_s = encode_expr_with_float_env_and_aliases(
                        &args[0].value,
                        subst,
                        float_vars,
                        float_fns,
                        fn_param_sorts,
                        type_aliases,
                        None,
                    )?;
                    return Ok(format!("((as const (Array Int Int)) {})", v_s));
                }
                if fname == "__smt_store" && args.len() == 3 {
                    let a_s = encode_expr_with_float_env_and_aliases(
                        &args[0].value,
                        subst,
                        float_vars,
                        float_fns,
                        fn_param_sorts,
                        type_aliases,
                        None,
                    )?;
                    let i_s = encode_expr_with_float_env_and_aliases(
                        &args[1].value,
                        subst,
                        float_vars,
                        float_fns,
                        fn_param_sorts,
                        type_aliases,
                        None,
                    )?;
                    let v_s = encode_expr_with_float_env_and_aliases(
                        &args[2].value,
                        subst,
                        float_vars,
                        float_fns,
                        fn_param_sorts,
                        type_aliases,
                        None,
                    )?;
                    return Ok(format!("(store {} {} {})", a_s, i_s, v_s));
                }
                if fname == "__smt_list_get" && args.len() == 3 {
                    let a_s = encode_expr_with_float_env_and_aliases(
                        &args[0].value,
                        subst,
                        float_vars,
                        float_fns,
                        fn_param_sorts,
                        type_aliases,
                        None,
                    )?;
                    let l_s = encode_expr_with_float_env_and_aliases(
                        &args[1].value,
                        subst,
                        float_vars,
                        float_fns,
                        fn_param_sorts,
                        type_aliases,
                        None,
                    )?;
                    let i_s = encode_expr_with_float_env_and_aliases(
                        &args[2].value,
                        subst,
                        float_vars,
                        float_fns,
                        fn_param_sorts,
                        type_aliases,
                        None,
                    )?;
                    return Ok(encode_list_get_guarded(&a_s, &l_s, &i_s));
                }
                if let Some((width, is_le)) = parse_smt_bytes_read_helper(fname)
                    && args.len() == 3
                {
                    let a_s = encode_expr_with_float_env_and_aliases(
                        &args[0].value, subst, float_vars, float_fns, fn_param_sorts, type_aliases, None,
                    )?;
                    let l_s = encode_expr_with_float_env_and_aliases(
                        &args[1].value, subst, float_vars, float_fns, fn_param_sorts, type_aliases, None,
                    )?;
                    let off_s = encode_expr_with_float_env_and_aliases(
                        &args[2].value, subst, float_vars, float_fns, fn_param_sorts, type_aliases, None,
                    )?;
                    return Ok(encode_bytes_read_smt(&a_s, &l_s, &off_s, width, is_le));
                }
                if let Some((width, is_le)) = parse_smt_bytes_write_helper(fname)
                    && args.len() == 4
                {
                    let a_s = encode_expr_with_float_env_and_aliases(
                        &args[0].value, subst, float_vars, float_fns, fn_param_sorts, type_aliases, None,
                    )?;
                    let l_s = encode_expr_with_float_env_and_aliases(
                        &args[1].value, subst, float_vars, float_fns, fn_param_sorts, type_aliases, None,
                    )?;
                    let off_s = encode_expr_with_float_env_and_aliases(
                        &args[2].value, subst, float_vars, float_fns, fn_param_sorts, type_aliases, None,
                    )?;
                    let val_s = encode_expr_with_float_env_and_aliases(
                        &args[3].value, subst, float_vars, float_fns, fn_param_sorts, type_aliases, None,
                    )?;
                    return Ok(encode_bytes_write_guarded_smt(&a_s, &l_s, &off_s, &val_s, width, is_le));
                }
                if let Some((width, is_le)) = parse_smt_bytes_push_helper(fname)
                    && args.len() == 3
                {
                    let a_s = encode_expr_with_float_env_and_aliases(
                        &args[0].value, subst, float_vars, float_fns, fn_param_sorts, type_aliases, None,
                    )?;
                    let off_s = encode_expr_with_float_env_and_aliases(
                        &args[1].value, subst, float_vars, float_fns, fn_param_sorts, type_aliases, None,
                    )?;
                    let val_s = encode_expr_with_float_env_and_aliases(
                        &args[2].value, subst, float_vars, float_fns, fn_param_sorts, type_aliases, None,
                    )?;
                    return Ok(encode_bytes_write_stores_smt(&a_s, &off_s, &val_s, width, is_le));
                }
                if fname == "__smt_bytes_set_guarded" && args.len() == 4 {
                    let a_s = encode_expr_with_float_env_and_aliases(
                        &args[0].value, subst, float_vars, float_fns, fn_param_sorts, type_aliases, None,
                    )?;
                    let l_s = encode_expr_with_float_env_and_aliases(
                        &args[1].value, subst, float_vars, float_fns, fn_param_sorts, type_aliases, None,
                    )?;
                    let idx_s = encode_expr_with_float_env_and_aliases(
                        &args[2].value, subst, float_vars, float_fns, fn_param_sorts, type_aliases, None,
                    )?;
                    let val_s = encode_expr_with_float_env_and_aliases(
                        &args[3].value, subst, float_vars, float_fns, fn_param_sorts, type_aliases, None,
                    )?;
                    return Ok(encode_bytes_write_guarded_smt(&a_s, &l_s, &idx_s, &val_s, 1, true));
                }
                if let Some((width, is_le)) = parse_bytes_read_name(fname)
                    && args.len() == 2
                {
                    let (a_s, l_s) = encode_bytes_expr_arr_len(
                        &args[0].value, subst, float_vars, float_fns, fn_param_sorts, type_aliases,
                    )?;
                    let off_s = encode_expr_with_float_env_and_aliases(
                        &args[1].value, subst, float_vars, float_fns, fn_param_sorts, type_aliases, None,
                    )?;
                    return Ok(encode_bytes_read_smt(&a_s, &l_s, &off_s, width, is_le));
                }
                if fname == "bytes_get" && args.len() == 2 {
                    let (a_s, l_s) = encode_bytes_expr_arr_len(
                        &args[0].value, subst, float_vars, float_fns, fn_param_sorts, type_aliases,
                    )?;
                    let idx_s = encode_expr_with_float_env_and_aliases(
                        &args[1].value, subst, float_vars, float_fns, fn_param_sorts, type_aliases, None,
                    )?;
                    return Ok(encode_list_get_guarded(&a_s, &l_s, &idx_s));
                }
                // Algebraic Datatype constructors (`Option[Int]` / `Result[Int, Int]`)
                if fname == "Some" && args.len() == 1 {
                    let v_s = encode_expr_with_float_env_and_aliases(
                        &args[0].value,
                        subst,
                        float_vars,
                        float_fns,
                        fn_param_sorts,
                        type_aliases,
                        default_fp,
                    )?;
                    return Ok(format!("(TN_Some {})", v_s));
                }
                if fname == "Ok" && args.len() == 1 {
                    let v_s = encode_expr_with_float_env_and_aliases(
                        &args[0].value,
                        subst,
                        float_vars,
                        float_fns,
                        fn_param_sorts,
                        type_aliases,
                        default_fp,
                    )?;
                    return Ok(format!("(TN_Ok {})", v_s));
                }
                if fname == "Err" && args.len() == 1 {
                    let v_s = encode_expr_with_float_env_and_aliases(
                        &args[0].value,
                        subst,
                        float_vars,
                        float_fns,
                        fn_param_sorts,
                        type_aliases,
                        default_fp,
                    )?;
                    return Ok(format!("(TN_Err {})", v_s));
                }
                // User-defined Algebraic Datatype constructors (`Cons(h, t)`, `Add(l, r)`, `Lit(n)`, ...)
                if let Some(reg) = super::adt::active_adt_registry() {
                    if let Some(vi) = reg.lookup_variant(fname) {
                        if vi.field_sorts.len() == args.len() {
                            if args.is_empty() {
                                return Ok(vi.ctor_sym.clone());
                            }
                            let mut enc_args = Vec::with_capacity(args.len());
                            for a in args {
                                enc_args.push(encode_expr_with_float_env_and_aliases(
                                    &a.value,
                                    subst,
                                    float_vars,
                                    float_fns,
                                    fn_param_sorts,
                                    type_aliases,
                                    None,
                                )?);
                            }
                            return Ok(format!("({} {})", vi.ctor_sym, enc_args.join(" ")));
                        }
                    }
                }
                // Z3 Set / Map theories (`(Array Int Bool)` & `(Array Int Int)`)
                if fname == "set_contains" && args.len() == 2 {
                    if let ExprKind::Ident(svar) = &args[0].value.kind {
                        let k_s = encode_expr_with_float_env_and_aliases(
                            &args[1].value,
                            subst,
                            float_vars,
                            float_fns,
                            fn_param_sorts,
                            type_aliases,
                            None,
                        )?;
                        return Ok(format!("(select {} {})", smt_ident(&format!("__set__{}", svar)), k_s));
                    }
                }
                if fname == "set_insert" && args.len() == 2 {
                    if let ExprKind::Ident(svar) = &args[0].value.kind {
                        let k_s = encode_expr_with_float_env_and_aliases(
                            &args[1].value,
                            subst,
                            float_vars,
                            float_fns,
                            fn_param_sorts,
                            type_aliases,
                            None,
                        )?;
                        return Ok(format!("(store {} {} true)", smt_ident(&format!("__set__{}", svar)), k_s));
                    }
                }
                if fname == "set_remove" && args.len() == 2 {
                    if let ExprKind::Ident(svar) = &args[0].value.kind {
                        let k_s = encode_expr_with_float_env_and_aliases(
                            &args[1].value,
                            subst,
                            float_vars,
                            float_fns,
                            fn_param_sorts,
                            type_aliases,
                            None,
                        )?;
                        return Ok(format!("(store {} {} false)", smt_ident(&format!("__set__{}", svar)), k_s));
                    }
                }
                if fname == "map_get" && args.len() == 2 {
                    if let ExprKind::Ident(mvar) = &args[0].value.kind {
                        let k_s = encode_expr_with_float_env_and_aliases(
                            &args[1].value,
                            subst,
                            float_vars,
                            float_fns,
                            fn_param_sorts,
                            type_aliases,
                            None,
                        )?;
                        return Ok(format!("(select {} {})", smt_ident(&format!("__arr__{}", mvar)), k_s));
                    }
                }
                if fname == "map_contains" && args.len() == 2 {
                    if let ExprKind::Ident(mvar) = &args[0].value.kind {
                        let k_s = encode_expr_with_float_env_and_aliases(
                            &args[1].value,
                            subst,
                            float_vars,
                            float_fns,
                            fn_param_sorts,
                            type_aliases,
                            None,
                        )?;
                        return Ok(format!("(select {} {})", smt_ident(&format!("__set__{}", mvar)), k_s));
                    }
                }
                let call_name = subst
                    .get(&format!("__fn__{}", fname))
                    .cloned()
                    .unwrap_or_else(|| smt_ident(fname));
                let param_sorts = fn_param_sorts.get(fname);
                let mut enc_args = Vec::new();
                for (idx, a) in args.iter().enumerate() {
                    let expected_sort = param_sorts.and_then(|ps| ps.get(idx)).copied();
                    let arg_default = expected_sort
                        .filter(|s| s.is_float_like())
                        .or(default_fp);
                    let actual_sort = expr_float_sort_with_aliases(
                        &a.value,
                        subst,
                        float_vars,
                        float_fns,
                        type_aliases,
                        arg_default,
                    );
                    let mut arg_s = encode_expr_with_float_env_and_aliases(
                        &a.value,
                        subst,
                        float_vars,
                        float_fns,
                        fn_param_sorts,
                        type_aliases,
                        arg_default,
                    )?;
                    if let Some(exp) = expected_sort {
                        if exp.is_float_like() {
                            arg_s = coerce_to_float_sort(arg_s, actual_sort, exp);
                        }
                    }
                    enc_args.push(arg_s);
                }
                if enc_args.is_empty() {
                    Ok(call_name)
                } else {
                    Ok(format!("({} {})", call_name, enc_args.join(" ")))
                }
            } else if let ExprKind::Field { target, field } = &callee.kind {
                // Ghost Mathematical Views (`GhostSeq`, `GhostMap`, `GhostSet`, `GhostMultiset`) ->
                // native SMT-LIB2 `(Seq Int)`, `(Array Int Int)`, `(Array Int Bool)` theories!
                if field == "empty" && args.is_empty() {
                    if let Some(gv) = ghost_view_kind_of_type_expr(target) {
                        return Ok(match gv {
                            SmtSort::IntSeq => "(as seq.empty (Seq Int))".into(),
                            SmtSort::IntArray | SmtSort::IntMultiset => {
                                "((as const (Array Int Int)) 0)".into()
                            }
                            SmtSort::IntSet => "((as const (Array Int Bool)) false)".into(),
                            _ => unreachable!(),
                        });
                    }
                }
                if is_ghost_view_method_name(field, args.len()) {
                    if let Some(t_sort) = infer_ghost_view_sort(target, subst, float_vars) {
                        let t_s = encode_expr_with_float_env_and_aliases(
                            target,
                            subst,
                            float_vars,
                            float_fns,
                            fn_param_sorts,
                            type_aliases,
                            None,
                        )?;
                        let mut a_s = Vec::with_capacity(args.len());
                        for a in args {
                            a_s.push(encode_expr_with_float_env_and_aliases(
                                &a.value,
                                subst,
                                float_vars,
                                float_fns,
                                fn_param_sorts,
                                type_aliases,
                                None,
                            )?);
                        }
                        match (field.as_str(), a_s.len(), t_sort) {
                            ("push", 1, SmtSort::IntSeq) => {
                                return Ok(format!("(seq.++ {} (seq.unit {}))", t_s, a_s[0]));
                            }
                            ("concat", 1, SmtSort::IntSeq) => {
                                return Ok(format!("(seq.++ {} {})", t_s, a_s[0]));
                            }
                            ("slice", 2, SmtSort::IntSeq) => {
                                return Ok(format!(
                                    "(seq.extract {} {} (- {} {}))",
                                    t_s, a_s[0], a_s[1], a_s[0]
                                ));
                            }
                            ("set", 2, SmtSort::IntSeq) => {
                                return Ok(format!(
                                    "(seq.update {} {} (seq.unit {}))",
                                    t_s, a_s[0], a_s[1]
                                ));
                            }
                            ("get", 1, SmtSort::IntSeq) => {
                                return Ok(format!("(seq.nth {} {})", t_s, a_s[0]));
                            }
                            ("get", 1, SmtSort::IntArray) => {
                                return Ok(format!("(select {} {})", t_s, a_s[0]));
                            }
                            ("insert", 2, SmtSort::IntArray) => {
                                return Ok(format!("(store {} {} {})", t_s, a_s[0], a_s[1]));
                            }
                            ("insert", 1, SmtSort::IntMultiset) => {
                                return Ok(format!(
                                    "(store {} {} (+ (select {} {}) 1))",
                                    t_s, a_s[0], t_s, a_s[0]
                                ));
                            }
                            ("insert", 1, SmtSort::IntSet) => {
                                return Ok(format!("(store {} {} true)", t_s, a_s[0]));
                            }
                            ("remove", 1, SmtSort::IntMultiset) => {
                                return Ok(format!(
                                    "(store {} {} (ite (> (select {} {}) 0) (- (select {} {}) 1) 0))",
                                    t_s, a_s[0], t_s, a_s[0], t_s, a_s[0]
                                ));
                            }
                            ("remove", 1, SmtSort::IntArray) => {
                                return Ok(format!("(store {} {} 0)", t_s, a_s[0]));
                            }
                            ("remove", 1, SmtSort::IntSet) => {
                                return Ok(format!("(store {} {} false)", t_s, a_s[0]));
                            }
                            ("contains", 1, SmtSort::IntArray) => {
                                return Ok(format!("(not (= (select {} {}) 0))", t_s, a_s[0]));
                            }
                            ("contains", 1, SmtSort::IntSet) => {
                                return Ok(format!("(select {} {})", t_s, a_s[0]));
                            }
                            ("count", 1, SmtSort::IntMultiset) => {
                                return Ok(format!("(select {} {})", t_s, a_s[0]));
                            }
                            ("union", 1, SmtSort::IntMultiset) => {
                                return Ok(format!("((_ map +) {} {})", t_s, a_s[0]));
                            }
                            ("union", 1, SmtSort::IntSet) => {
                                return Ok(format!("((_ map or) {} {})", t_s, a_s[0]));
                            }
                            ("intersect", 1, SmtSort::IntSet) => {
                                return Ok(format!("((_ map and) {} {})", t_s, a_s[0]));
                            }
                            ("subset", 1, SmtSort::IntSet) => {
                                return Ok(format!(
                                    "(forall ((__tn_sub Int)) (=> (select {} __tn_sub) (select {} __tn_sub)))",
                                    t_s, a_s[0]
                                ));
                            }
                            _ => {}
                        }
                    }
                }
                if let Some((width, is_le)) = parse_bytes_read_name(field)
                    && args.len() == 1
                {
                    let (a_s, l_s) = encode_bytes_expr_arr_len(
                        target, subst, float_vars, float_fns, fn_param_sorts, type_aliases,
                    )?;
                    let off_s = encode_expr_with_float_env_and_aliases(
                        &args[0].value, subst, float_vars, float_fns, fn_param_sorts, type_aliases, None,
                    )?;
                    return Ok(encode_bytes_read_smt(&a_s, &l_s, &off_s, width, is_le));
                }
                if field == "get" && args.len() == 1
                    && let Ok((a_s, l_s)) = encode_bytes_expr_arr_len(
                        target, subst, float_vars, float_fns, fn_param_sorts, type_aliases,
                    )
                {
                    let idx_s = encode_expr_with_float_env_and_aliases(
                        &args[0].value, subst, float_vars, float_fns, fn_param_sorts, type_aliases, None,
                    )?;
                    return Ok(encode_list_get_guarded(&a_s, &l_s, &idx_s));
                }
                if let ExprKind::Ident(ename) = &target.kind {
                    if let Some(reg) = super::adt::active_adt_registry() {
                        if let Some(vi) = reg.lookup_qualified(ename, field) {
                            if vi.field_sorts.len() == args.len() {
                                if args.is_empty() {
                                    return Ok(vi.ctor_sym.clone());
                                }
                                let mut enc_args = Vec::with_capacity(args.len());
                                for a in args {
                                    enc_args.push(encode_expr_with_float_env_and_aliases(
                                        &a.value,
                                        subst,
                                        float_vars,
                                        float_fns,
                                        fn_param_sorts,
                                        type_aliases,
                                        None,
                                    )?);
                                }
                                return Ok(format!("({} {})", vi.ctor_sym, enc_args.join(" ")));
                            }
                        }
                    }
                }
                Err("indirect call in SMT".into())
            } else {
                Err("indirect call in SMT".into())
            }
        }
        _ => Err(format!("unsupported expr in SMT: {:?}", expr.kind)),
    }
}

#[allow(clippy::too_many_arguments)]
pub(in crate::smt) fn encode_match_arms(
    scrutinee: &str,
    arms: &[MatchArm],
    subst: &BTreeMap<String, String>,
    float_vars: &BTreeMap<String, SmtSort>,
    float_fns: &BTreeMap<String, SmtSort>,
    fn_param_sorts: &BTreeMap<String, Vec<SmtSort>>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
    default_fp: Option<SmtSort>,
    mode: BlockMode,
) -> Result<String, String> {
    if arms.is_empty() {
        return Err("empty match".into());
    }
    let last = arms.last().unwrap();
    if last.guard.is_some() {
        return Err("guarded final match arm in SMT".into());
    }
    let mut last_subst = subst.clone();
    let mut last_floats = float_vars.clone();
    if last.patterns.len() == 1 {
        match &last.patterns[0] {
            Pattern::Ident(v, _) if v != "_" && v != "None" => {
                let vs = smt_ident(v);
                last_subst.insert(v.clone(), scrutinee.to_string());
                last_floats.retain(|k, _| !smt_key_matches_var_or_ident(k, v, &vs));
                if let Some(&fs) = float_vars.get(scrutinee) {
                    last_floats.insert(v.clone(), fs);
                }
            }
            Pattern::Variant { name, binding: Some(b), .. } if name == "Some" => {
                if b != "_" {
                    let bs = smt_ident(b);
                    last_subst.insert(b.clone(), format!("(tn_some_val {})", scrutinee));
                    last_floats.retain(|k, _| !smt_key_matches_var_or_ident(k, b, &bs));
                }
            }
            Pattern::Variant { name, binding: Some(b), .. } if name == "Ok" => {
                if b != "_" {
                    let bs = smt_ident(b);
                    last_subst.insert(b.clone(), format!("(tn_ok_val {})", scrutinee));
                    last_floats.retain(|k, _| !smt_key_matches_var_or_ident(k, b, &bs));
                }
            }
            Pattern::Variant { name, binding: Some(b), .. } if name == "Err" => {
                if b != "_" {
                    let bs = smt_ident(b);
                    last_subst.insert(b.clone(), format!("(tn_err_val {})", scrutinee));
                    last_floats.retain(|k, _| !smt_key_matches_var_or_ident(k, b, &bs));
                }
            }
            Pattern::Variant { name, binding: Some(b), .. } => {
                if let Some(reg) = super::adt::active_adt_registry() {
                    if let Some(vi) = reg.lookup_variant(name) {
                        if vi.field_selectors.len() == 1 && b != "_" {
                            let bs = smt_ident(b);
                            last_subst.insert(b.clone(), format!("({} {})", vi.field_selectors[0], scrutinee));
                            last_floats.retain(|k, _| !smt_key_matches_var_or_ident(k, b, &bs));
                        }
                    }
                }
            }
            Pattern::VariantMulti { name, patterns, .. } => {
                if let Some(reg) = super::adt::active_adt_registry() {
                    if let Some(vi) = reg.lookup_variant(name) {
                        if vi.field_selectors.len() == patterns.len() {
                            for (sel, sp) in vi.field_selectors.iter().zip(patterns.iter()) {
                                if let Pattern::Ident(b, _) = sp {
                                    if b != "_" {
                                        let bs = smt_ident(b);
                                        last_subst.insert(b.clone(), format!("({} {})", sel, scrutinee));
                                        last_floats.retain(|k, _| !smt_key_matches_var_or_ident(k, b, &bs));
                                    }
                                }
                            }
                        }
                    }
                }
            }
            Pattern::Wildcard(_) | Pattern::Ident(_, _) | Pattern::Bool(_, _) | Pattern::Variant { .. } => {}
            _ if arms.len() == 1 => return Err("non-exhaustive single-arm match in SMT".into()),
            _ => {}
        }
    }
    let mut acc = encode_expr_with_mode(
        &last.body,
        &last_subst,
        &last_floats,
        float_fns,
        fn_param_sorts,
        type_aliases,
        default_fp,
        mode,
    )?;
    for arm in arms[..arms.len() - 1].iter().rev() {
        let mut arm_subst = subst.clone();
        let mut arm_floats = float_vars.clone();
        let mut conds = Vec::new();
        for pat in &arm.patterns {
            match pat {
                Pattern::Int(n, _) => {
                    let lit = if *n < 0 {
                        format!("(- {})", -(*n as i128))
                    } else {
                        n.to_string()
                    };
                    conds.push(format!("(= {} {})", scrutinee, lit));
                }
                Pattern::Range {
                    start,
                    end,
                    inclusive,
                    ..
                } => {
                    let lo = if *start < 0 {
                        format!("(- {})", -(*start as i128))
                    } else {
                        start.to_string()
                    };
                    let hi = if *end < 0 {
                        format!("(- {})", -(*end as i128))
                    } else {
                        end.to_string()
                    };
                    let cmp_hi = if *inclusive { "<=" } else { "<" };
                    conds.push(format!(
                        "(and (<= {} {}) ({} {} {}))",
                        lo, scrutinee, cmp_hi, scrutinee, hi
                    ));
                }
                Pattern::Bool(b, _) => {
                    conds.push(format!("(= {} {})", scrutinee, if *b { "true" } else { "false" }))
                }
                Pattern::Wildcard(_) => conds.push("true".into()),
                Pattern::Ident(v, _) if v == "_" => conds.push("true".into()),
                Pattern::Ident(v, _) if v == "None" => {
                    conds.push(format!("((_ is TN_None) {})", scrutinee))
                }
                Pattern::Ident(v, _)
                    if super::adt::active_adt_registry()
                        .and_then(|reg| {
                            reg.lookup_variant(v)
                                .filter(|vi| vi.field_sorts.is_empty())
                                .map(|vi| vi.ctor_sym.clone())
                        })
                        .is_some() =>
                {
                    let ctor = super::adt::active_adt_registry()
                        .unwrap()
                        .lookup_variant(v)
                        .unwrap()
                        .ctor_sym
                        .clone();
                    conds.push(format!("((_ is {}) {})", ctor, scrutinee));
                }
                Pattern::Ident(v, _) if arm.patterns.len() == 1 => {
                    let vs = smt_ident(v);
                    conds.push("true".into());
                    arm_subst.insert(v.clone(), scrutinee.to_string());
                    arm_floats.retain(|k, _| !smt_key_matches_var_or_ident(k, v, &vs));
                    if let Some(&fs) = float_vars.get(scrutinee) {
                        arm_floats.insert(v.clone(), fs);
                    }
                }
                Pattern::Variant { name, binding, .. } if name == "None" && binding.is_none() => {
                    conds.push(format!("((_ is TN_None) {})", scrutinee));
                }
                Pattern::Variant { name, binding, .. } if name == "Some" => {
                    conds.push(format!("((_ is TN_Some) {})", scrutinee));
                    if let Some(b) = binding {
                        if b != "_" {
                            let bs = smt_ident(b);
                            arm_subst.insert(b.clone(), format!("(tn_some_val {})", scrutinee));
                            arm_floats.retain(|k, _| !smt_key_matches_var_or_ident(k, b, &bs));
                        }
                    }
                }
                Pattern::Variant { name, binding, .. } if name == "Ok" => {
                    conds.push(format!("((_ is TN_Ok) {})", scrutinee));
                    if let Some(b) = binding {
                        if b != "_" {
                            let bs = smt_ident(b);
                            arm_subst.insert(b.clone(), format!("(tn_ok_val {})", scrutinee));
                            arm_floats.retain(|k, _| !smt_key_matches_var_or_ident(k, b, &bs));
                        }
                    }
                }
                Pattern::Variant { name, binding, .. } if name == "Err" => {
                    conds.push(format!("((_ is TN_Err) {})", scrutinee));
                    if let Some(b) = binding {
                        if b != "_" {
                            let bs = smt_ident(b);
                            arm_subst.insert(b.clone(), format!("(tn_err_val {})", scrutinee));
                            arm_floats.retain(|k, _| !smt_key_matches_var_or_ident(k, b, &bs));
                        }
                    }
                }
                Pattern::Variant { name, binding, .. } => {
                    let Some(reg) = super::adt::active_adt_registry() else {
                        return Err(format!("unsupported variant pattern `{}` in SMT match", name));
                    };
                    let Some(vi) = reg.lookup_variant(name) else {
                        return Err(format!("unknown ADT variant pattern `{}` in SMT match", name));
                    };
                    conds.push(format!("((_ is {}) {})", vi.ctor_sym, scrutinee));
                    if let Some(b) = binding {
                        if vi.field_selectors.len() != 1 {
                            return Err(format!("ADT variant `{}` arity mismatch in SMT match", name));
                        }
                        if b != "_" {
                            let bs = smt_ident(b);
                            arm_subst.insert(b.clone(), format!("({} {})", vi.field_selectors[0], scrutinee));
                            arm_floats.retain(|k, _| !smt_key_matches_var_or_ident(k, b, &bs));
                        }
                    }
                }
                Pattern::VariantMulti { name, patterns, .. } => {
                    let Some(reg) = super::adt::active_adt_registry() else {
                        return Err(format!("unsupported multi-field variant `{}` in SMT match", name));
                    };
                    let Some(vi) = reg.lookup_variant(name) else {
                        return Err(format!("unknown ADT variant `{}` in SMT match", name));
                    };
                    if vi.field_selectors.len() != patterns.len() {
                        return Err(format!("ADT variant `{}` arity mismatch in SMT match", name));
                    }
                    let mut parts = vec![format!("((_ is {}) {})", vi.ctor_sym, scrutinee)];
                    for (sel, sp) in vi.field_selectors.iter().zip(patterns.iter()) {
                        let sel_expr = format!("({} {})", sel, scrutinee);
                        match sp {
                            Pattern::Wildcard(_) => {}
                            Pattern::Ident(b, _) if b == "_" => {}
                            Pattern::Ident(b, _) => {
                                if let Some(svi) = reg.lookup_variant(b) {
                                    if svi.field_sorts.is_empty() {
                                        parts.push(format!("((_ is {}) {})", svi.ctor_sym, sel_expr));
                                        continue;
                                    }
                                }
                                let bs = smt_ident(b);
                                arm_subst.insert(b.clone(), sel_expr);
                                arm_floats.retain(|k, _| !smt_key_matches_var_or_ident(k, b, &bs));
                            }
                            Pattern::Int(n, _) => {
                                let lit = if *n < 0 { format!("(- {})", -(*n as i128)) } else { n.to_string() };
                                parts.push(format!("(= {} {})", sel_expr, lit));
                            }
                            Pattern::Bool(b, _) => {
                                parts.push(format!("(= {} {})", sel_expr, if *b { "true" } else { "false" }));
                            }
                            _ => return Err("nested complex pattern inside ADT variant in SMT match".into()),
                        }
                    }
                    if parts.len() == 1 {
                        conds.push(parts.pop().unwrap());
                    } else {
                        conds.push(format!("(and {})", parts.join(" ")));
                    }
                }
                _ => return Err("unsupported pattern in SMT match".into()),
            }
        }
        let body = encode_expr_with_mode(
            &arm.body,
            &arm_subst,
            &arm_floats,
            float_fns,
            fn_param_sorts,
            type_aliases,
            default_fp,
            mode,
        )?;
        let pat_cond = if conds.len() == 1 {
            conds.pop().unwrap()
        } else {
            format!("(or {})", conds.join(" "))
        };
        let cond = if let Some(guard) = &arm.guard {
            let guard_s = coerce_smt_term_to_bool(
                guard,
                encode_expr_with_mode(
                    guard,
                    &arm_subst,
                    &arm_floats,
                    float_fns,
                    fn_param_sorts,
                    type_aliases,
                    default_fp,
                    BlockMode::ValueExpr,
                )?,
            );
            if pat_cond == "true" {
                guard_s
            } else {
                format!("(and {} {})", pat_cond, guard_s)
            }
        } else {
            pat_cond
        };
        acc = format!("(ite {} {} {})", cond, body, acc);
    }
    Ok(acc)
}

std::thread_local! {
    static ACTIVE_SMT_INT_KINDS: std::cell::RefCell<Option<*const BTreeMap<String, taut_syntax::ScalarKind>>> =
        const { std::cell::RefCell::new(None) };
}

pub(in crate::smt) fn with_active_int_var_kinds<R>(
    int_kinds: &BTreeMap<String, taut_syntax::ScalarKind>,
    f: impl FnOnce() -> R,
) -> R {
    let ptr: *const BTreeMap<String, taut_syntax::ScalarKind> = int_kinds;
    ACTIVE_SMT_INT_KINDS.with(|cell| {
        let prev = cell.replace(Some(ptr));
        struct Reset<'a>(
            &'a std::cell::RefCell<Option<*const BTreeMap<String, taut_syntax::ScalarKind>>>,
            Option<*const BTreeMap<String, taut_syntax::ScalarKind>>,
        );
        impl Drop for Reset<'_> {
            fn drop(&mut self) {
                self.0.replace(self.1);
            }
        }
        let _guard = Reset(cell, prev);
        f()
    })
}

pub(in crate::smt) fn clone_active_int_var_kinds() -> BTreeMap<String, taut_syntax::ScalarKind> {
    ACTIVE_SMT_INT_KINDS.with(|cell| {
        cell.borrow()
            .map(|ptr| {
                // SAFETY: `with_active_int_var_kinds` restores the previous pointer via RAII guard before returning.
                unsafe { (&*ptr).clone() }
            })
            .unwrap_or_default()
    })
}

fn active_int_var_kind(name: &str) -> Option<taut_syntax::ScalarKind> {
    ACTIVE_SMT_INT_KINDS.with(|cell| {
        cell.borrow().and_then(|ptr| {
            // SAFETY: `with_active_int_var_kinds` restores the previous pointer via RAII guard before returning.
            let map = unsafe { &*ptr };
            map.get(name).copied()
        })
    })
}

pub(in crate::smt) fn resolve_smt_scalar_kind(
    ty: &TypeExpr,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
) -> Option<taut_syntax::ScalarKind> {
    let mut cur = ty;
    for _ in 0..8 {
        if let TypeExpr::Named { name, args, .. } = cur {
            if args.is_empty() {
                if let Some(sk) = taut_syntax::ScalarKind::from_name(name) {
                    return Some(sk);
                }
            }
            if let Some(alias) = type_aliases.get(name) {
                cur = &alias.base;
                continue;
            }
        }
        break;
    }
    None
}

pub(in crate::smt) fn infer_smt_int_scalar_kind(
    expr: &Expr,
    subst: &BTreeMap<String, String>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
) -> Option<taut_syntax::ScalarKind> {
    use taut_syntax::ScalarKind;
    match &expr.kind {
        ExprKind::Int(_) | ExprKind::UnitValue { .. } => Some(ScalarKind::I64),
        ExprKind::Cast { ty, .. } => resolve_smt_scalar_kind(ty, type_aliases).filter(|sk| sk.is_int()),
        ExprKind::Ident(raw) => {
            if let Some(mapped) = subst.get(raw) {
                active_int_var_kind(mapped)
                    .or_else(|| active_int_var_kind(&subst_val_to_smt(mapped)))
            } else {
                active_int_var_kind(raw).or_else(|| active_int_var_kind(&smt_ident(raw)))
            }
        }
        ExprKind::Field { .. } | ExprKind::TupleIndex { .. } => {
            let (path, _) = resolve_smt_field_path(expr, subst)?;
            active_int_var_kind(&path)
        }
        ExprKind::Index { .. } | ExprKind::Call { .. } => {
            infer_smt_index_elem_scalar_kind(expr, subst)
        }
        ExprKind::Unary {
            op: UnOp::Neg | UnOp::BitNot,
            expr: inner,
        } => infer_smt_int_scalar_kind(inner, subst, type_aliases),
        ExprKind::Binary { op, left, right } => match op {
            BinOp::Shl | BinOp::Shr => infer_smt_int_scalar_kind(left, subst, type_aliases),
            BinOp::Add
            | BinOp::Sub
            | BinOp::Mul
            | BinOp::Div
            | BinOp::Mod
            | BinOp::BitAnd
            | BinOp::BitOr
            | BinOp::BitXor => {
                let lk = infer_smt_int_scalar_kind(left, subst, type_aliases);
                let rk = infer_smt_int_scalar_kind(right, subst, type_aliases);
                match (lk, rk) {
                    (Some(a), Some(b)) if a == b => Some(a),
                    (Some(a), Some(ScalarKind::I64)) if matches!(right.kind, ExprKind::Int(_)) => Some(a),
                    (Some(ScalarKind::I64), Some(b)) if matches!(left.kind, ExprKind::Int(_)) => Some(b),
                    _ => None,
                }
            }
            _ => None,
        },
        ExprKind::If {
            then_block,
            else_branch: Some(eb),
            ..
        } if !then_block
            .stmts
            .iter()
            .any(|s| matches!(s, Stmt::Let { .. } | Stmt::LetTuple { .. })) =>
        {
            let tk = then_block
                .tail
                .as_deref()
                .and_then(|e| infer_smt_int_scalar_kind(e, subst, type_aliases))?;
            let ek = infer_smt_int_scalar_kind(eb, subst, type_aliases)?;
            (tk == ek).then_some(tk)
        }
        ExprKind::Block(b) | ExprKind::Wrapping(b) | ExprKind::Unsafe(b)
            if !b
                .stmts
                .iter()
                .any(|s| matches!(s, Stmt::Let { .. } | Stmt::LetTuple { .. })) =>
        {
            b.tail
                .as_deref()
                .and_then(|e| infer_smt_int_scalar_kind(e, subst, type_aliases))
        }
        _ => None,
    }
}

std::thread_local! {
    static ACTIVE_SMT_BOOL_VARS: std::cell::RefCell<Option<*const BTreeSet<String>>> =
        const { std::cell::RefCell::new(None) };
}

/// Runs `f` with `bool_vars` installed as the active set of SMT `Bool`-sorted variables,
/// allowing sort alignment when `List[Bool]` indexing (`flags[i]`, encoded as SMT `Int`)
/// is compared against or merged with a `Bool` variable.
pub(in crate::smt) fn with_active_bool_vars<R>(
    bool_vars: &BTreeSet<String>,
    f: impl FnOnce() -> R,
) -> R {
    let ptr: *const BTreeSet<String> = bool_vars;
    ACTIVE_SMT_BOOL_VARS.with(|cell| {
        let prev = cell.replace(Some(ptr));
        struct Reset<'a>(&'a std::cell::RefCell<Option<*const BTreeSet<String>>>, Option<*const BTreeSet<String>>);
        impl Drop for Reset<'_> {
            fn drop(&mut self) {
                self.0.replace(self.1);
            }
        }
        let _guard = Reset(cell, prev);
        f()
    })
}

fn is_active_bool_var(name: &str) -> bool {
    ACTIVE_SMT_BOOL_VARS.with(|cell| {
        cell.borrow().is_some_and(|ptr| {
            // SAFETY: `with_active_bool_vars` restores the previous pointer via RAII guard before returning.
            let set = unsafe { &*ptr };
            set.contains(name)
        })
    })
}

/// Returns `true` when `expr` encodes to an SMT `Int` term even when Taut types it as `Bool`
/// (e.g. `flags[i]` on `List[Bool]`, which lowers via `(Array Int Int)` with `0`/`1`, or
/// `__smt_list_get(...)`).
pub(in crate::smt) fn expr_encodes_as_int_in_bool_ctx(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Index { .. } => true,
        ExprKind::Call { callee, .. } => {
            matches!(&callee.kind, ExprKind::Ident(f) if f == "__smt_list_get")
        }
        ExprKind::Block(b) => b
            .tail
            .as_deref()
            .is_some_and(expr_encodes_as_int_in_bool_ctx),
        ExprKind::If {
            then_block,
            else_branch,
            ..
        } => {
            let t_int = then_block
                .tail
                .as_deref()
                .is_some_and(expr_encodes_as_int_in_bool_ctx);
            let e_int = else_branch
                .as_deref()
                .is_some_and(expr_encodes_as_int_in_bool_ctx);
            t_int && e_int
        }
        _ => false,
    }
}

fn expr_encodes_as_bool_term(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Bool(_) => true,
        ExprKind::Ident(v) => is_active_bool_var(v),
        ExprKind::Unary { op: UnOp::Not, .. } => true,
        ExprKind::Binary { op, .. } => matches!(
            op,
            BinOp::And
                | BinOp::Or
                | BinOp::Implies
                | BinOp::Eq
                | BinOp::Ne
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
        ),
        ExprKind::Block(b) | ExprKind::Wrapping(b) => b
            .tail
            .as_deref()
            .is_some_and(expr_encodes_as_bool_term),
        ExprKind::If {
            then_block,
            else_branch,
            ..
        } => {
            then_block
                .tail
                .as_deref()
                .is_some_and(expr_encodes_as_bool_term)
                || else_branch
                    .as_deref()
                    .is_some_and(expr_encodes_as_bool_term)
        }
        _ => false,
    }
}

/// Coerces an SMT term produced for `expr` to SMT sort `Bool` when `expr` encodes as `Int`
/// (e.g. `List[Bool]` indexing `flags[i]` -> `(not (= <term> 0))`).
pub(in crate::smt) fn coerce_smt_term_to_bool(expr: &Expr, term: String) -> String {
    if expr_encodes_as_int_in_bool_ctx(expr) {
        format!("(not (= {} 0))", term)
    } else {
        term
    }
}

fn align_bool_int_pair(le: &Expr, l: String, re: &Expr, r: String) -> (String, String) {
    if expr_encodes_as_bool_term(le) && expr_encodes_as_int_in_bool_ctx(re) {
        (l, format!("(not (= {} 0))", r))
    } else if expr_encodes_as_bool_term(re) && expr_encodes_as_int_in_bool_ctx(le) {
        (format!("(not (= {} 0))", l), r)
    } else {
        (l, r)
    }
}
