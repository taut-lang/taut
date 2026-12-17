use super::*;

pub(in crate::smt) fn smt_text_mentions_ident(s: &str, ident: &str) -> bool {
    s.split(|c: char| c == '(' || c == ')' || c.is_whitespace())
        .any(|tok| tok == ident)
}

pub(in crate::smt) fn collect_smt_tokens(s: &str, out: &mut BTreeSet<String>) {
    for tok in s.split(|c: char| c == '(' || c == ')' || c.is_whitespace()) {
        if !tok.is_empty() {
            out.insert(tok.to_string());
        }
    }
}

pub(in crate::smt) fn collect_smt_idents_pat(pat: &Pattern, out: &mut BTreeSet<String>) {
    match pat {
        Pattern::Ident(s, _) => {
            out.insert(s.clone());
            out.insert(smt_ident(s));
        }
        Pattern::Variant { binding: Some(b), .. } => {
            out.insert(b.clone());
            out.insert(smt_ident(b));
        }
        Pattern::VariantMulti { patterns, .. } | Pattern::Tuple(patterns, _) => {
            for p in patterns {
                collect_smt_idents_pat(p, out);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                collect_smt_idents_pat(p, out);
            }
        }
        Pattern::Bind { name, pat, .. } => {
            if name != "_" {
                out.insert(name.clone());
                out.insert(smt_ident(name));
            }
            collect_smt_idents_pat(pat, out);
        }
        _ => {}
    }
}

pub(in crate::smt) fn collect_smt_idents_stmts(stmts: &[Stmt], tail: Option<&Expr>, out: &mut BTreeSet<String>) {
    for s in stmts {
        match s {
            Stmt::Let { name, value, .. } => {
                out.insert(name.clone());
                out.insert(smt_ident(name));
                collect_smt_idents_expr(value, out);
            }
            Stmt::LetTuple { names, value, .. } => {
                for n in names {
                    out.insert(n.clone());
                    out.insert(smt_ident(n));
                }
                collect_smt_idents_expr(value, out);
            }
            Stmt::LetRecord { fields, value, .. } => {
                for (_, b, _) in fields {
                    if b != "_" {
                        out.insert(b.clone());
                        out.insert(smt_ident(b));
                    }
                }
                collect_smt_idents_expr(value, out);
            }
            Stmt::Assign { target, value, .. } => {
                collect_smt_idents_expr(target, out);
                collect_smt_idents_expr(value, out);
            }
            Stmt::Return { value: Some(e), .. }
            | Stmt::Assert { cond: e, .. }
            | Stmt::Expr { expr: e, .. } => collect_smt_idents_expr(e, out),
            Stmt::While { cond, body, .. } => {
                collect_smt_idents_expr(cond, out);
                collect_smt_idents_stmts(&body.stmts, body.tail.as_deref(), out);
            }
            Stmt::For { iter, body, .. } => {
                collect_smt_idents_expr(iter, out);
                collect_smt_idents_stmts(&body.stmts, body.tail.as_deref(), out);
            }
            Stmt::Phase { target, body, .. } => {
                out.insert(target.clone());
                out.insert(smt_ident(target));
                collect_smt_idents_stmts(&body.stmts, body.tail.as_deref(), out);
            }
            Stmt::Defer { body, .. } | Stmt::Ghost { body, .. } => {
                collect_smt_idents_stmts(&body.stmts, body.tail.as_deref(), out);
            }
            _ => {}
        }
    }
    if let Some(t) = tail {
        collect_smt_idents_expr(t, out);
    }
}

pub(in crate::smt) fn collect_smt_idents_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    match &expr.kind {
        ExprKind::Ident(s) => {
            out.insert(s.clone());
            out.insert(smt_ident(s));
        }
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index { target: left, index: right }
        | ExprKind::Range { start: left, end: right } => {
            collect_smt_idents_expr(left, out);
            collect_smt_idents_expr(right, out);
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. }
        | ExprKind::Try(inner)
        | ExprKind::Await(inner)
        | ExprKind::Old(inner)
        | ExprKind::Field { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. }
        | ExprKind::ArrayRepeat { value: inner, .. }
        | ExprKind::GenericInst { expr: inner, .. } => collect_smt_idents_expr(inner, out),
        ExprKind::Call { callee, args } => {
            collect_smt_idents_expr(callee, out);
            for a in args {
                collect_smt_idents_expr(&a.value, out);
            }
        }
        ExprKind::Tuple(es) | ExprKind::List(es) | ExprKind::MacroCall { args: es, .. } => {
            for e in es {
                collect_smt_idents_expr(e, out);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, e) in fields {
                collect_smt_idents_expr(e, out);
            }
        }
        ExprKind::If { cond, then_block, else_branch }
        | ExprKind::ComptimeIf { cond, then_block, else_branch } => {
            collect_smt_idents_expr(cond, out);
            collect_smt_idents_stmts(&then_block.stmts, then_block.tail.as_deref(), out);
            if let Some(eb) = else_branch {
                collect_smt_idents_expr(eb, out);
            }
        }
        ExprKind::MatchPred { scrutinee, patterns } => {
            collect_smt_idents_expr(scrutinee, out);
            for p in patterns {
                collect_smt_idents_pat(p, out);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_smt_idents_expr(scrutinee, out);
            for a in arms {
                for p in &a.patterns {
                    collect_smt_idents_pat(p, out);
                }
                if let Some(g) = &a.guard {
                    collect_smt_idents_expr(g, out);
                }
                collect_smt_idents_expr(&a.body, out);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
            collect_smt_idents_stmts(&b.stmts, b.tail.as_deref(), out);
        }
        ExprKind::Quantifier { var, lo, hi, body, .. } => {
            out.insert(var.clone());
            out.insert(smt_ident(var));
            collect_smt_idents_expr(lo, out);
            collect_smt_idents_expr(hi, out);
            collect_smt_idents_expr(body, out);
        }
        _ => {}
    }
}

pub(in crate::smt) fn fresh_smt_binder(prefix: &str, used: &BTreeSet<String>) -> String {
    let mut i = 0usize;
    loop {
        let cand = format!("{}_{}", prefix, i);
        if !used.contains(&cand) {
            return cand;
        }
        i += 1;
    }
}

#[allow(clippy::too_many_arguments)]
pub(in crate::smt) fn encode_stmts(
    stmts: &[Stmt],
    tail: Option<&Expr>,
    subst: &BTreeMap<String, String>,
    float_vars: &BTreeMap<String, SmtSort>,
    float_fns: &BTreeMap<String, SmtSort>,
    fn_param_sorts: &BTreeMap<String, Vec<SmtSort>>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
    default_fp: Option<SmtSort>,
    mode: BlockMode,
) -> Result<String, String> {
    let Some((first, rest)) = stmts.split_first() else {
        return match tail {
            Some(e) => encode_expr_with_mode(
                e,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                default_fp,
                mode,
            ),
            None => Err("empty block in pure SMT function".into()),
        };
    };
    match first {
        Stmt::Let {
            name, ty, value, ..
        } => {
            let let_int_sk = ty
                .as_ref()
                .and_then(|t| resolve_smt_scalar_kind(t, type_aliases))
                .filter(|sk| sk.is_int())
                .or_else(|| infer_smt_int_scalar_kind(value, subst, type_aliases));
            let let_elem_sk = ty
                .as_ref()
                .and_then(|t| resolve_smt_elem_scalar_kind(t, type_aliases))
                .or_else(|| infer_smt_container_elem_kind(value, subst));
            let v = encode_expr_with_mode(
                value,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                default_fp,
                BlockMode::ValueExpr,
            )?;
            if name == "_" {
                return encode_stmts(
                    rest,
                    tail,
                    subst,
                    float_vars,
                    float_fns,
                    fn_param_sorts,
                    type_aliases,
                    default_fp,
                    mode,
                );
            }
            let mut next_subst = subst.clone();
            next_subst.retain(|k, _| !smt_key_matches_var(k, name));
            let name_smt = smt_ident(name);
            let captures_subst = next_subst
                .values()
                .any(|val| smt_text_mentions_ident(&subst_val_to_smt(val), &name_smt));
            let binder = if captures_subst {
                let mut used = BTreeSet::new();
                collect_smt_idents_stmts(rest, tail, &mut used);
                for (k, val) in &next_subst {
                    used.insert(k.clone());
                    used.insert(smt_ident(k));
                    collect_smt_tokens(&subst_val_to_smt(val), &mut used);
                }
                let fresh = fresh_smt_binder("__tn_let", &used);
                next_subst.insert(name.clone(), fresh.clone());
                fresh
            } else {
                name_smt
            };
            let mut next_floats = float_vars.clone();
            if captures_subst {
                next_floats.retain(|k, _| !smt_key_matches_var(k, &binder));
            } else {
                next_floats.retain(|k, _| !smt_key_matches_var_or_ident(k, name, &binder));
            }
            if let Some(fs) = expr_float_sort_with_aliases(
                value,
                subst,
                float_vars,
                float_fns,
                type_aliases,
                default_fp,
            ) {
                if !captures_subst {
                    next_floats.insert(name.clone(), fs);
                }
                next_floats.insert(binder.clone(), fs);
            }
            let mut next_int_kinds = clone_active_int_var_kinds();
            if captures_subst {
                next_int_kinds.retain(|k, _| !smt_key_matches_var(k, &binder));
                if let Some(sk) = let_int_sk {
                    next_int_kinds.insert(binder.clone(), sk);
                }
            } else {
                next_int_kinds.retain(|k, _| !smt_key_matches_var_or_ident(k, name, &binder));
                if let Some(sk) = let_int_sk {
                    next_int_kinds.insert(name.clone(), sk);
                    next_int_kinds.insert(binder.clone(), sk);
                }
            }
            let mut next_elem_kinds = clone_active_elem_int_kinds();
            if captures_subst {
                next_elem_kinds.retain(|k, _| !smt_key_matches_var(k, &binder));
                if let Some(esk) = let_elem_sk {
                    next_elem_kinds.insert(binder.clone(), esk);
                }
            } else {
                next_elem_kinds.retain(|k, _| !smt_key_matches_var_or_ident(k, name, &binder));
                if let Some(esk) = let_elem_sk {
                    next_elem_kinds.insert(name.clone(), esk);
                    next_elem_kinds.insert(binder.clone(), esk);
                }
            }
            let body = with_active_int_var_kinds(&next_int_kinds, || {
                with_active_elem_int_kinds(&next_elem_kinds, || {
                    encode_stmts(
                        rest,
                        tail,
                        &next_subst,
                        &next_floats,
                        float_fns,
                        fn_param_sorts,
                        type_aliases,
                        default_fp,
                        mode,
                    )
                })
            })?;
            Ok(format!("(let (({} {})) {})", binder, v, body))
        }
        Stmt::LetRecord {
            fields,
            value,
            span,
            ..
        } => {
            // Desugar `let Rec { f1 = b1, ... } = val; rest` inline into sequential SMT `let` bindings.
            let mut desugared: Vec<Stmt> = Vec::with_capacity(fields.len() + 1 + rest.len());
            let mut used = BTreeSet::new();
            collect_smt_idents_stmts(rest, tail, &mut used);
            let tmp = fresh_smt_binder("__tn_rec", &used);
            desugared.push(Stmt::Let {
                name: tmp.clone(),
                ty: None,
                value: value.clone(),
                is_mut: false,
                span: *span,
            });
            for (fname, bname, fsp) in fields {
                if bname == "_" {
                    continue;
                }
                desugared.push(Stmt::Let {
                    name: bname.clone(),
                    ty: None,
                    value: Expr {
                        kind: ExprKind::Field {
                            target: Box::new(Expr {
                                kind: ExprKind::Ident(tmp.clone()),
                                span: *fsp,
                                id: Default::default(),
                            }),
                            field: fname.clone(),
                        },
                        span: *fsp,
                        id: Default::default(),
                    },
                    is_mut: false,
                    span: *fsp,
                });
            }
            desugared.extend_from_slice(rest);
            encode_stmts(
                &desugared,
                tail,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                default_fp,
                mode,
            )
        }
        Stmt::Return { value: Some(e), .. } => {
            if mode == BlockMode::ValueExpr {
                return Err("early return inside value-position expression in SMT".into());
            }
            encode_expr_with_mode(
                e,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                default_fp,
                BlockMode::ValueExpr,
            )
        }
        Stmt::Expr {
            expr:
                Expr {
                    kind:
                        ExprKind::If {
                            cond,
                            then_block,
                            else_branch,
                        },
                    ..
                },
            ..
        } => {
            if mode == BlockMode::ValueExpr {
                return Err("statement-position if inside value-position block in SMT".into());
            }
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
            // A statement-position `if` can only short-circuit the enclosing function when
            // `then_block` explicitly returns on EVERY path (`BlockMode::MustReturn`).
            let t = encode_stmts(
                &then_block.stmts,
                then_block.tail.as_deref(),
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                default_fp,
                BlockMode::MustReturn,
            )?;
            let e = match else_branch {
                None => encode_stmts(
                    rest,
                    tail,
                    subst,
                    float_vars,
                    float_fns,
                    fn_param_sorts,
                    type_aliases,
                    default_fp,
                    mode,
                )?,
                Some(eb) => encode_expr_with_mode(
                    eb,
                    subst,
                    float_vars,
                    float_fns,
                    fn_param_sorts,
                    type_aliases,
                    default_fp,
                    BlockMode::MustReturn,
                )?,
            };
            Ok(format!("(ite {} {} {})", c, t, e))
        }
        _ => Err("unsupported statement in pure SMT function".into()),
    }
}

/// Computes the exact decimal representation of `mant * 2^shift` (zero precision loss, zero scientific notation).
pub(in crate::smt) fn big_mul_pow2_dec(mant: u64, shift: u32) -> String {
    const BASE: u64 = 1_000_000_000;
    let mut limbs: Vec<u32> = Vec::new();
    let mut v = mant;
    if v == 0 {
        return "0".into();
    }
    while v > 0 {
        limbs.push((v % BASE) as u32);
        v /= BASE;
    }
    let mut rem = shift;
    while rem > 0 {
        let step = rem.min(28);
        let mult = 1u64 << step;
        let mut carry: u64 = 0;
        for d in &mut limbs {
            let cur = (*d as u64) * mult + carry;
            *d = (cur % BASE) as u32;
            carry = cur / BASE;
        }
        while carry > 0 {
            limbs.push((carry % BASE) as u32);
            carry /= BASE;
        }
        rem -= step;
    }
    let mut s = limbs.pop().unwrap().to_string();
    for d in limbs.into_iter().rev() {
        s.push_str(&format!("{:09}", d));
    }
    s
}

/// Exact SMT-LIB2 `Real` representation of any finite IEEE-754 `f64` (exact dyadic rational,
/// ZERO decimal truncation or scientific notation).
pub(in crate::smt) fn format_smt_real(x: f64) -> Result<String, String> {
    if !x.is_finite() {
        return Err("non-finite float in SMT Real".into());
    }
    if x == 0.0 {
        return Ok("0.0".into());
    }
    let neg = x.is_sign_negative();
    let abs = x.abs();
    let mag = if abs.fract() == 0.0 && abs < 9_007_199_254_740_992.0 {
        format!("{:.1}", abs)
    } else {
        let bits = abs.to_bits();
        let raw_exp = ((bits >> 52) & 0x7ff) as i32;
        let frac = bits & ((1u64 << 52) - 1);
        let (mut mant, mut exp2) = if raw_exp == 0 {
            (frac, 1 - 1023 - 52)
        } else {
            ((1u64 << 52) | frac, raw_exp - 1023 - 52)
        };
        let tz = mant.trailing_zeros() as i32;
        mant >>= tz;
        exp2 += tz;
        if exp2 >= 0 {
            format!("{}.0", big_mul_pow2_dec(mant, exp2 as u32))
        } else {
            format!("(/ {}.0 {}.0)", mant, big_mul_pow2_dec(1, (-exp2) as u32))
        }
    };
    if neg {
        Ok(format!("(- {})", mag))
    } else {
        Ok(mag)
    }
}

/// Bit-exact IEEE-754 SMT-LIB2 literal encoder: encodes `Float64` / `Float32` directly from
/// their exact IEEE-754 bit patterns `(fp #bS #bE #bM)` so tiny literals like `1e-13` are NEVER rounded!
pub(in crate::smt) fn format_fp_literal(x: f64, sort: SmtSort) -> Result<String, String> {
    match sort {
        SmtSort::Float64 => {
            let bits = x.to_bits();
            let sign = (bits >> 63) & 1;
            let exp = (bits >> 52) & 0x7ff;
            let sig = bits & 0x000f_ffff_ffff_ffff;
            Ok(format!("(fp #b{} #b{:011b} #b{:052b})", sign, exp, sig))
        }
        SmtSort::Float32 => {
            let bits = (x as f32).to_bits();
            let sign = (bits >> 31) & 1;
            let exp = (bits >> 23) & 0xff;
            let sig = bits & 0x007f_ffff;
            Ok(format!("(fp #b{} #b{:08b} #b{:023b})", sign, exp, sig))
        }
        _ => format_smt_real(x),
    }
}

pub(in crate::smt) fn coerce_to_float_sort(encoded: String, from: Option<SmtSort>, target: SmtSort) -> String {
    if from == Some(target) {
        return encoded;
    }
    match target {
        SmtSort::Real => match from {
            Some(SmtSort::Float64 | SmtSort::Float32) => format!("(fp.to_real {})", encoded),
            _ => format!("(to_real {})", encoded),
        },
        SmtSort::Float64 => match from {
            Some(SmtSort::Float32 | SmtSort::Real) => format!("((_ to_fp 11 53) RNE {})", encoded),
            _ => format!("((_ to_fp 11 53) RNE (to_real {}))", encoded),
        },
        SmtSort::Float32 => match from {
            Some(SmtSort::Float64 | SmtSort::Real) => format!("((_ to_fp 8 24) RNE {})", encoded),
            _ => format!("((_ to_fp 8 24) RNE (to_real {}))", encoded),
        },
        _ => encoded,
    }
}

pub(in crate::smt) fn split_smt_sexpr_args(sexpr: &str) -> Vec<&str> {
    let trimmed = sexpr.trim();
    let Some(inner) = trimmed.strip_prefix('(').and_then(|s| s.strip_suffix(')')) else {
        return Vec::new();
    };
    let bytes = inner.as_bytes();
    let mut parts = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= bytes.len() {
            break;
        }
        let start = i;
        if bytes[i] == b'(' {
            let mut depth = 0usize;
            while i < bytes.len() {
                if bytes[i] == b'(' {
                    depth += 1;
                } else if bytes[i] == b')' {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        i += 1;
                        break;
                    }
                }
                i += 1;
            }
        } else {
            while i < bytes.len() && !bytes[i].is_ascii_whitespace() && bytes[i] != b'(' && bytes[i] != b')' {
                i += 1;
            }
        }
        if i > start {
            parts.push(&inner[start..i]);
        }
    }
    parts
}

pub(in crate::smt) fn smt_term_float_sort(
    term: &str,
    float_vars: &BTreeMap<String, SmtSort>,
    float_fns: &BTreeMap<String, SmtSort>,
) -> Option<SmtSort> {
    let t = term.trim();
    if t.is_empty() {
        return None;
    }
    if let Some(&s) = float_vars.get(t).or_else(|| float_vars.get(&smt_ident(t))) {
        if s.is_float_like() {
            return Some(s);
        }
        return None;
    }
    if t.contains('.') && t.parse::<f64>().is_ok() {
        return Some(SmtSort::Real);
    }
    if t.starts_with('(') {
        let parts = split_smt_sexpr_args(t);
        let &head = parts.first()?;
        if let Some(&fs) = float_fns.get(head) {
            return Some(fs);
        }
        if head == "fp" && parts.len() == 4 {
            if parts[2].len() == 13 {
                return Some(SmtSort::Float64);
            }
            if parts[2].len() == 10 {
                return Some(SmtSort::Float32);
            }
        }
        if head == "(_ to_fp 11 53)" {
            return Some(SmtSort::Float64);
        }
        if head == "(_ to_fp 8 24)" {
            return Some(SmtSort::Float32);
        }
        return match head {
            "to_real" | "fp.to_real" => Some(SmtSort::Real),
            "fp.add" | "fp.sub" | "fp.mul" | "fp.div" if parts.len() >= 4 => {
                smt_term_float_sort(parts[2], float_vars, float_fns)
                    .or_else(|| smt_term_float_sort(parts[3], float_vars, float_fns))
            }
            "fp.neg" if parts.len() == 2 => smt_term_float_sort(parts[1], float_vars, float_fns),
            "+" | "-" | "*" | "/" => parts[1..]
                .iter()
                .find_map(|arg| smt_term_float_sort(arg, float_vars, float_fns)),
            "ite" if parts.len() == 4 => smt_term_float_sort(parts[2], float_vars, float_fns)
                .or_else(|| smt_term_float_sort(parts[3], float_vars, float_fns)),
            "let" if parts.len() == 3 => smt_term_float_sort(parts[2], float_vars, float_fns),
            _ => None,
        };
    }
    None
}

pub(in crate::smt) fn block_float_sort(
    blk: &Block,
    subst: &BTreeMap<String, String>,
    float_vars: &BTreeMap<String, SmtSort>,
    float_fns: &BTreeMap<String, SmtSort>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
    ieee_fp_mode: bool,
    literal_fp: Option<SmtSort>,
) -> Option<SmtSort> {
    let mut cur_subst = subst.clone();
    let mut cur_floats = float_vars.clone();
    for stmt in &blk.stmts {
        match stmt {
            Stmt::Let { name, value, .. } => {
                let fs = expr_float_sort_core(
                    value,
                    &cur_subst,
                    &cur_floats,
                    float_fns,
                    type_aliases,
                    ieee_fp_mode,
                    literal_fp,
                );
                let binder = smt_ident(name);
                cur_subst.retain(|k, _| !smt_key_matches_var_or_ident(k, name, &binder));
                cur_floats.retain(|k, _| !smt_key_matches_var_or_ident(k, name, &binder));
                if let Some(s) = fs {
                    cur_floats.insert(name.clone(), s);
                }
            }
            Stmt::Return { value: Some(e), .. } => {
                return expr_float_sort_core(
                    e,
                    &cur_subst,
                    &cur_floats,
                    float_fns,
                    type_aliases,
                    ieee_fp_mode,
                    literal_fp,
                );
            }
            _ => {}
        }
    }
    blk.tail.as_deref().and_then(|e| {
        expr_float_sort_core(
            e,
            &cur_subst,
            &cur_floats,
            float_fns,
            type_aliases,
            ieee_fp_mode,
            literal_fp,
        )
    })
}

pub fn expr_float_sort(
    expr: &Expr,
    subst: &BTreeMap<String, String>,
    float_vars: &BTreeMap<String, SmtSort>,
    float_fns: &BTreeMap<String, SmtSort>,
    default_fp: Option<SmtSort>,
) -> Option<SmtSort> {
    expr_float_sort_with_aliases(
        expr,
        subst,
        float_vars,
        float_fns,
        &BTreeMap::new(),
        default_fp,
    )
}

pub fn expr_float_sort_with_aliases(
    expr: &Expr,
    subst: &BTreeMap<String, String>,
    float_vars: &BTreeMap<String, SmtSort>,
    float_fns: &BTreeMap<String, SmtSort>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
    default_fp: Option<SmtSort>,
) -> Option<SmtSort> {
    expr_float_sort_core(
        expr,
        subst,
        float_vars,
        float_fns,
        type_aliases,
        default_fp.is_some_and(|s| s.is_fp()),
        default_fp,
    )
}

#[allow(clippy::too_many_arguments)]
pub(in crate::smt) fn expr_float_sort_core(
    expr: &Expr,
    subst: &BTreeMap<String, String>,
    float_vars: &BTreeMap<String, SmtSort>,
    float_fns: &BTreeMap<String, SmtSort>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
    ieee_fp_mode: bool,
    literal_fp: Option<SmtSort>,
) -> Option<SmtSort> {
    match &expr.kind {
        ExprKind::Float(_) => Some(literal_fp.unwrap_or(SmtSort::Real)),
        ExprKind::Ident(s) => {
            if let Some(rep) = subst.get(s) {
                smt_term_float_sort(rep, float_vars, float_fns)
            } else {
                float_vars
                    .get(s)
                    .or_else(|| float_vars.get(&smt_ident(s)))
                    .copied()
                    .filter(|sr| sr.is_float_like())
            }
        }
        ExprKind::Field { target, field } => {
            if let ExprKind::Ident(base) = &target.kind {
                let full = format!("{}.{}", base, field);
                if let Some(rep) = subst.get(&full) {
                    return smt_term_float_sort(rep, float_vars, float_fns);
                }
                if base == "self" {
                    if let Some(prefix) = subst.get("self") {
                        let resolved = format!("{}.{}", prefix, field);
                        return float_vars
                            .get(&resolved)
                            .or_else(|| float_vars.get(&smt_ident(&resolved)))
                            .copied()
                            .filter(|sr| sr.is_float_like());
                    }
                    return float_vars
                        .get(field)
                        .or_else(|| float_vars.get(&smt_ident(field)))
                        .copied()
                        .filter(|sr| sr.is_float_like());
                }
                if let Some(prefix) = subst.get(base) {
                    if !prefix.starts_with('(') {
                        let resolved = format!("{}.{}", prefix, field);
                        return float_vars
                            .get(&resolved)
                            .or_else(|| float_vars.get(&smt_ident(&resolved)))
                            .copied()
                            .filter(|sr| sr.is_float_like());
                    }
                }
                return float_vars
                    .get(&full)
                    .or_else(|| float_vars.get(&smt_ident(&full)))
                    .copied()
                    .filter(|sr| sr.is_float_like());
            }
            if let Some((full, is_raw)) = resolve_smt_field_path(
                &Expr {
                    kind: ExprKind::Field {
                        target: target.clone(),
                        field: field.clone(),
                    },
                    span: expr.span,
                 id: Default::default() },
                subst,
            ) {
                if is_raw {
                    return smt_term_float_sort(&full, float_vars, float_fns);
                }
                return float_vars
                    .get(&full)
                    .or_else(|| float_vars.get(&smt_ident(&full)))
                    .copied()
                    .filter(|sr| sr.is_float_like());
            }
            None
        }
        ExprKind::TupleIndex { .. } => {
            if let Some((full, is_raw)) = resolve_smt_field_path(expr, subst) {
                if is_raw {
                    return smt_term_float_sort(&full, float_vars, float_fns);
                }
                return float_vars
                    .get(&full)
                    .or_else(|| float_vars.get(&smt_ident(&full)))
                    .copied()
                    .filter(|sr| sr.is_float_like());
            }
            None
        }
        ExprKind::Old(inner) => match &inner.kind {
            ExprKind::Ident(s) => {
                let old_name = format!("old__{}", s);
                float_vars.get(&old_name).copied().filter(|sr| sr.is_float_like()).or_else(|| {
                    expr_float_sort_core(
                        inner,
                        subst,
                        float_vars,
                        float_fns,
                        type_aliases,
                        ieee_fp_mode,
                        literal_fp,
                    )
                })
            }
            ExprKind::Field { target, field } => {
                if let ExprKind::Ident(base) = &target.kind {
                    let old_name = format!("old__{}__{}", base, field);
                    float_vars.get(&old_name).copied().filter(|sr| sr.is_float_like()).or_else(|| {
                        expr_float_sort_core(
                            inner,
                            subst,
                            float_vars,
                            float_fns,
                            type_aliases,
                            ieee_fp_mode,
                            literal_fp,
                        )
                    })
                } else {
                    expr_float_sort_core(
                        inner,
                        subst,
                        float_vars,
                        float_fns,
                        type_aliases,
                        ieee_fp_mode,
                        literal_fp,
                    )
                }
            }
            _ => expr_float_sort_core(
                inner,
                subst,
                float_vars,
                float_fns,
                type_aliases,
                ieee_fp_mode,
                literal_fp,
            ),
        },
        ExprKind::Unary {
            op: UnOp::Neg,
            expr: inner,
        } => expr_float_sort_core(
            inner,
            subst,
            float_vars,
            float_fns,
            type_aliases,
            ieee_fp_mode,
            literal_fp,
        ),
        ExprKind::Unary { .. } => None,
        ExprKind::Binary { op, left, right } => match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div => {
                let ls = expr_float_sort_core(
                    left,
                    subst,
                    float_vars,
                    float_fns,
                    type_aliases,
                    ieee_fp_mode,
                    None,
                );
                let rs = expr_float_sort_core(
                    right,
                    subst,
                    float_vars,
                    float_fns,
                    type_aliases,
                    ieee_fp_mode,
                    None,
                );
                combine_float_sorts(ls, rs, literal_fp)
            }
            _ => None,
        },
        ExprKind::If {
            then_block,
            else_branch,
            ..
        } => block_float_sort(
            then_block,
            subst,
            float_vars,
            float_fns,
            type_aliases,
            ieee_fp_mode,
            literal_fp,
        )
        .or_else(|| {
            else_branch.as_deref().and_then(|e| {
                expr_float_sort_core(
                    e,
                    subst,
                    float_vars,
                    float_fns,
                    type_aliases,
                    ieee_fp_mode,
                    literal_fp,
                )
            })
        }),
        ExprKind::Block(blk) | ExprKind::Wrapping(blk) => block_float_sort(
            blk,
            subst,
            float_vars,
            float_fns,
            type_aliases,
            ieee_fp_mode,
            literal_fp,
        ),
        ExprKind::Call { callee, .. } => {
            if let ExprKind::Ident(fname) = &callee.kind {
                float_fns
                    .get(fname)
                    .or_else(|| float_fns.get(&smt_ident(fname)))
                    .copied()
            } else {
                None
            }
        }
        ExprKind::Cast { ty, .. } => match resolve_alias_base_name(ty, type_aliases) {
            Some("Float32") => Some(if ieee_fp_mode {
                SmtSort::Float32
            } else {
                SmtSort::Real
            }),
            Some("Float" | "Float64") => Some(if ieee_fp_mode {
                SmtSort::Float64
            } else {
                SmtSort::Real
            }),
            _ => None,
        },
        _ => None,
    }
}

pub(in crate::smt) fn combine_float_sorts(
    ls: Option<SmtSort>,
    rs: Option<SmtSort>,
    default_fp: Option<SmtSort>,
) -> Option<SmtSort> {
    match (ls, rs) {
        (Some(SmtSort::Float32), Some(SmtSort::Float32)) => Some(SmtSort::Float32),
        (Some(SmtSort::Float32), Some(SmtSort::Real))
        | (Some(SmtSort::Real), Some(SmtSort::Float32))
        | (Some(SmtSort::Float32), None)
        | (None, Some(SmtSort::Float32)) => Some(SmtSort::Float32),
        (Some(SmtSort::Float64), _) | (_, Some(SmtSort::Float64)) => Some(SmtSort::Float64),
        (Some(SmtSort::Real), _) | (_, Some(SmtSort::Real)) => {
            Some(default_fp.unwrap_or(SmtSort::Real))
        }
        (None, None) => None,
        _ => None,
    }
}

pub fn expr_is_real_in(
    expr: &Expr,
    subst: &BTreeMap<String, String>,
    real_vars: &BTreeSet<String>,
    real_fns: &BTreeSet<String>,
) -> bool {
    let fvars: BTreeMap<String, SmtSort> = real_vars
        .iter()
        .map(|v| (v.clone(), SmtSort::Real))
        .collect();
    let ffns: BTreeMap<String, SmtSort> = real_fns
        .iter()
        .map(|v| (v.clone(), SmtSort::Real))
        .collect();
    expr_float_sort(expr, subst, &fvars, &ffns, None).is_some()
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
        struct Reset<'a>(
            &'a std::cell::RefCell<Option<*const BTreeSet<String>>>,
            Option<*const BTreeSet<String>>,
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

pub(super) fn is_active_bool_var(name: &str) -> bool {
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

pub(super) fn expr_encodes_as_bool_term_with_subst(
    expr: &Expr,
    subst: &BTreeMap<String, String>,
) -> bool {
    match &expr.kind {
        ExprKind::Ident(v) => {
            if let Some(rep) = subst.get(v) {
                return rep == "true" || rep == "false" || is_active_bool_var(rep);
            }
            is_active_bool_var(v)
        }
        ExprKind::Block(b) | ExprKind::Wrapping(b) => b
            .tail
            .as_deref()
            .is_some_and(|t| expr_encodes_as_bool_term_with_subst(t, subst)),
        ExprKind::If {
            then_block,
            else_branch,
            ..
        } => {
            then_block
                .tail
                .as_deref()
                .is_some_and(|t| expr_encodes_as_bool_term_with_subst(t, subst))
                || else_branch
                    .as_deref()
                    .is_some_and(|e| expr_encodes_as_bool_term_with_subst(e, subst))
        }
        _ => expr_encodes_as_bool_term(expr),
    }
}

pub(super) fn expr_encodes_as_bool_term(expr: &Expr) -> bool {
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

pub(super) fn align_bool_int_pair(le: &Expr, l: String, re: &Expr, r: String) -> (String, String) {
    if expr_encodes_as_bool_term(le) && expr_encodes_as_int_in_bool_ctx(re) {
        (l, format!("(not (= {} 0))", r))
    } else if expr_encodes_as_bool_term(re) && expr_encodes_as_int_in_bool_ctx(le) {
        (format!("(not (= {} 0))", l), r)
    } else {
        (l, r)
    }
}

