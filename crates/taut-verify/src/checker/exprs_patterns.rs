use super::*;

impl CheckerCtx {
    /// Returns `true` if `attrs` carries `@deny(wildcard_match)` (or `@deny(E0302)`),
    /// forbidding catch-all wildcard `_` arms in `match` expressions.
    pub(super) fn has_deny_wildcard_match(attrs: &[Attr]) -> bool {
        attrs.iter().any(|a| {
            a.name == "deny"
                && a.args.iter().any(|arg| {
                    let name = match &arg.value.kind {
                        ExprKind::Ident(s) | ExprKind::Str(s) => Some(s.as_str()),
                        _ => None,
                    };
                    matches!(name, Some("wildcard_match" | "E0302" | "e0302"))
                })
        })
    }

    pub(super) fn finite_constructors_for_type(&self, ty: &TypeExpr) -> Option<Vec<(String, Vec<TypeExpr>)>> {
        let base = self.resolve_base_type(ty);
        match &base {
            TypeExpr::Named { name: tname, .. } => {
                if tname == "Option" {
                    Some(vec![
                        (
                            "Some".into(),
                            self.resolve_variant_payload_tys(&base, "Some"),
                        ),
                        ("None".into(), vec![]),
                    ])
                } else if tname == "Result" {
                    Some(vec![
                        ("Ok".into(), self.resolve_variant_payload_tys(&base, "Ok")),
                        ("Err".into(), self.resolve_variant_payload_tys(&base, "Err")),
                    ])
                } else if tname == "Bool" {
                    Some(vec![("true".into(), vec![]), ("false".into(), vec![])])
                } else if let Some(ed) = self.defs.enums.get(tname) {
                    Some(
                        ed.variants
                            .iter()
                            .map(|v| {
                                (
                                    v.name.clone(),
                                    self.resolve_variant_payload_tys(&base, &v.name),
                                )
                            })
                            .collect(),
                    )
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    pub(super) fn type_has_finite_structure(&self, ty: &TypeExpr) -> bool {
        let base = self.resolve_base_type(ty);
        match &base {
            TypeExpr::Tuple(elems, _) => elems.iter().any(|e| self.type_has_finite_structure(e)),
            _ => self.finite_constructors_for_type(&base).is_some(),
        }
    }

    fn check_unresolved_const_or_variant_pat(
        &mut self,
        pat: &Pattern,
        scrutinee_base: &TypeExpr,
        finite_ctors: Option<&[(String, Vec<TypeExpr>)]>,
    ) {
        match pat {
            Pattern::Variant {
                name,
                binding: None,
                span,
            } => {
                let short = name.rsplit('.').next().unwrap_or(name.as_str());
                let is_builtin = matches!(short, "Some" | "None" | "Ok" | "Err");
                let is_known_enum_var = self.defs.enum_variants.contains_key(name)
                    || self.defs.enum_variants.contains_key(short)
                    || finite_ctors
                        .is_some_and(|cs| cs.iter().any(|(cn, _)| cn == short));
                if !is_builtin && !is_known_enum_var {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0303".into(),
                        message: format!(
                            "unknown enum variant or constant `{}` in `match` pattern on `{}`",
                            name,
                            scrutinee_base.display_name()
                        ),
                        span: *span,
                        notes: vec![format!(
                            "declare a scalar `const {} = ...` (or import it) to match by constant value, or use a lowercase identifier to bind a variable",
                            short
                        )],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }
            }
            Pattern::Bind { pat: inner, .. } => {
                self.check_unresolved_const_or_variant_pat(inner, scrutinee_base, finite_ctors);
            }
            _ => {}
        }
    }

    pub(super) fn pat_is_wildcard_for_exhaustiveness(&self, pat: &Pattern) -> bool {
        match pat {
            Pattern::Wildcard(_) => true,
            Pattern::Ident(s, _) => s != "None" && !self.defs.enum_variants.contains_key(s),
            Pattern::Bind { pat, .. } => self.pat_is_wildcard_for_exhaustiveness(pat),
            _ => false,
        }
    }

    /// Maranget-style recursive pattern-matrix witness finder for tuples, nested tuples,
    /// enums, Option, Result, Bool, and payload variants. Returns up to `max_witnesses`
    /// concrete missing pattern vectors (one string per column in `tys`).
    pub(super) fn find_missing_pattern_rows(
        &self,
        tys: &[TypeExpr],
        rows: &[Vec<Pattern>],
        max_witnesses: usize,
        depth: usize,
    ) -> Vec<Vec<String>> {
        if max_witnesses == 0 || depth > 12 {
            return Vec::new();
        }
        if tys.is_empty() {
            return if rows.is_empty() {
                vec![Vec::new()]
            } else {
                Vec::new()
            };
        }
        if rows.is_empty() {
            return vec![vec!["_".into(); tys.len()]];
        }
        let head_ty = self.resolve_base_type(&tys[0]);
        let tail_tys = &tys[1..];
        let wild = Pattern::Wildcard(Span::default());

        // Case 1: Tuple column — unpack tuple elements into leading columns and re-wrap witnesses.
        if let TypeExpr::Tuple(elem_tys, _) = &head_ty {
            let k = elem_tys.len();
            let mut sub_tys = Vec::with_capacity(k + tail_tys.len());
            sub_tys.extend(elem_tys.iter().cloned());
            sub_tys.extend(tail_tys.iter().cloned());

            let mut sub_rows = Vec::with_capacity(rows.len());
            for row in rows {
                let mut nr = Vec::with_capacity(k + row.len().saturating_sub(1));
                let mut head_p = &row[0];
                while let Pattern::Bind { pat, .. } = head_p {
                    head_p = pat;
                }
                match head_p {
                    Pattern::Tuple(ps, _) if ps.len() == k => {
                        nr.extend(ps.iter().cloned());
                    }
                    p if self.pat_is_wildcard_for_exhaustiveness(p) => {
                        for _ in 0..k {
                            nr.push(wild.clone());
                        }
                    }
                    _ => continue,
                }
                nr.extend(row[1..].iter().cloned());
                sub_rows.push(nr);
            }
            let sub_missing =
                self.find_missing_pattern_rows(&sub_tys, &sub_rows, max_witnesses, depth + 1);
            return sub_missing
                .into_iter()
                .map(|mut w| {
                    let rest = w.split_off(k);
                    let tup = format!("({})", w.join(", "));
                    let mut out = Vec::with_capacity(1 + rest.len());
                    out.push(tup);
                    out.extend(rest);
                    out
                })
                .collect();
        }

        // Case 2: Finite enum / Option / Result / Bool column — specialize per constructor.
        if let Some(ctors) = self.finite_constructors_for_type(&head_ty) {
            let is_bool = matches!(&head_ty, TypeExpr::Named { name, .. } if name == "Bool");
            let mut missing = Vec::new();
            for (cname, payload_tys) in ctors {
                if missing.len() >= max_witnesses {
                    break;
                }
                let arity = payload_tys.len();
                let mut sub_tys = Vec::with_capacity(arity + tail_tys.len());
                sub_tys.extend(payload_tys.iter().cloned());
                sub_tys.extend(tail_tys.iter().cloned());

                let mut sub_rows = Vec::new();
                for row in rows {
                    let mut p0 = &row[0];
                    while let Pattern::Bind { pat, .. } = p0 {
                        p0 = pat;
                    }
                    if self.pat_is_wildcard_for_exhaustiveness(p0) {
                        let mut nr = vec![wild.clone(); arity];
                        nr.extend(row[1..].iter().cloned());
                        sub_rows.push(nr);
                        continue;
                    }
                    if is_bool {
                        if let Pattern::Bool(b, _) = p0 {
                            if (*b && cname == "true") || (!*b && cname == "false") {
                                sub_rows.push(row[1..].to_vec());
                            }
                        }
                        continue;
                    }
                    match p0 {
                        Pattern::Variant { name, binding, .. } => {
                            let short = name.rsplit('.').next().unwrap_or(name);
                            if short == cname {
                                let mut nr = Vec::with_capacity(arity + row.len().saturating_sub(1));
                                if arity == 1 {
                                    if let Some(bn) = binding {
                                        nr.push(Pattern::Ident(bn.clone(), Span::default()));
                                    } else {
                                        nr.push(wild.clone());
                                    }
                                } else {
                                    for _ in 0..arity {
                                        nr.push(wild.clone());
                                    }
                                }
                                nr.extend(row[1..].iter().cloned());
                                sub_rows.push(nr);
                            }
                        }
                        Pattern::VariantMulti { name, patterns, .. } => {
                            let short = name.rsplit('.').next().unwrap_or(name);
                            if short == cname && patterns.len() == arity {
                                let mut nr = Vec::with_capacity(arity + row.len().saturating_sub(1));
                                nr.extend(patterns.iter().cloned());
                                nr.extend(row[1..].iter().cloned());
                                sub_rows.push(nr);
                            }
                        }
                        Pattern::Record { name, fields, .. } => {
                            let short = name.rsplit('.').next().unwrap_or(name);
                            if short == cname
                                && let Some((_, vd, _)) =
                                    self.resolve_enum_variant_in_pattern(&head_ty, name)
                                && vd.fields.len() == arity
                            {
                                let mut nr = Vec::with_capacity(arity + row.len().saturating_sub(1));
                                for fd in &vd.fields {
                                    if let Some((_, fp)) = fields.iter().find(|(k, _)| k == &fd.name)
                                    {
                                        nr.push(fp.clone());
                                    } else {
                                        nr.push(wild.clone());
                                    }
                                }
                                nr.extend(row[1..].iter().cloned());
                                sub_rows.push(nr);
                            }
                        }
                        Pattern::Ident(s, _) if s == &cname => {
                            let mut nr = vec![wild.clone(); arity];
                            nr.extend(row[1..].iter().cloned());
                            sub_rows.push(nr);
                        }
                        _ => {}
                    }
                }

                let rem = max_witnesses - missing.len();
                let sub_missing =
                    self.find_missing_pattern_rows(&sub_tys, &sub_rows, rem, depth + 1);
                for mut w in sub_missing {
                    let rest = w.split_off(arity);
                    let head_str = if arity == 0 {
                        cname.clone()
                    } else {
                        format!("{}({})", cname, w.join(", "))
                    };
                    let mut out = Vec::with_capacity(1 + rest.len());
                    out.push(head_str);
                    out.extend(rest);
                    missing.push(out);
                }
            }
            return missing;
        }

        // Case 3: Bounded integer domain coverage via integer + range patterns (e.g. UInt8 `0..=127 | 128..=255`).
        if tail_tys.is_empty() {
            if let TypeExpr::Named { name, .. } = &head_ty {
                let dom_bounds: Option<(i128, i128)> = taut_prove::IntRangeDomain::from_scalar_name(
                    name,
                    taut_prove::IntRangeDomain::VALUE_PTR_WIDTH_BITS,
                )
                .map(|d| (d.min, d.max));
                if let Some((dom_lo, dom_hi)) = dom_bounds {
                    let mut ivs: Vec<(i128, i128)> = Vec::new();
                    for row in rows {
                        let mut p0 = &row[0];
                        while let Pattern::Bind { pat, .. } = p0 {
                            p0 = pat;
                        }
                        if self.pat_is_wildcard_for_exhaustiveness(p0) {
                            ivs.push((dom_lo, dom_hi));
                        } else if let Pattern::Int(n, _) = p0 {
                            ivs.push((*n as i128, *n as i128));
                        } else if let Pattern::Range { start, end, inclusive, .. } = p0 {
                            let lo = *start as i128;
                            let hi = if *inclusive { *end as i128 } else { (*end as i128) - 1 };
                            if lo <= hi {
                                ivs.push((lo, hi));
                            }
                        }
                    }
                    ivs.sort_unstable();
                    let mut cov_end: Option<i128> = None;
                    for (lo, hi) in ivs {
                        let clo = lo.max(dom_lo);
                        let chi = hi.min(dom_hi);
                        if clo > chi {
                            continue;
                        }
                        match cov_end {
                            None => {
                                if clo == dom_lo {
                                    cov_end = Some(chi);
                                }
                            }
                            Some(cur) => {
                                if clo <= cur + 1 {
                                    cov_end = Some(cur.max(chi));
                                }
                            }
                        }
                    }
                    if cov_end == Some(dom_hi) {
                        return Vec::new();
                    }
                    let witness = match cov_end {
                        None => dom_lo,
                        Some(cur) => cur + 1,
                    };
                    return vec![vec![witness.to_string()]];
                }
            }
        }

        // Case 4: Infinite domain (Int, Text, Float, Record, etc.) — default matrix of wildcard rows.
        let head_rec_name = match &head_ty {
            TypeExpr::Named { name, .. } if self.defs.records.contains_key(name) => Some(name.as_str()),
            _ => None,
        };
        let default_rows: Vec<Vec<Pattern>> = rows
            .iter()
            .filter(|r| {
                let mut p0 = &r[0];
                while let Pattern::Bind { pat, .. } = p0 {
                    p0 = pat;
                }
                self.pat_is_wildcard_for_exhaustiveness(p0)
                    || matches!(
                        (p0, head_rec_name),
                        (Pattern::Record { name, fields, .. }, Some(rn))
                            if (name == rn || name.rsplit('.').next() == Some(rn))
                                && fields.iter().all(|(_, p)| self.pat_is_wildcard_for_exhaustiveness(p))
                    )
            })
            .map(|r| r[1..].to_vec())
            .collect();
        let sub_missing =
            self.find_missing_pattern_rows(tail_tys, &default_rows, max_witnesses, depth + 1);
        sub_missing
            .into_iter()
            .map(|rest| {
                let mut out = Vec::with_capacity(1 + rest.len());
                out.push("_".into());
                out.extend(rest);
                out
            })
            .collect()
    }

    /// Enum-only constructor table (Option, Result, and user `enum` declarations — excludes `Bool`).
    fn enum_constructors_for_type(
        &self,
        base: &TypeExpr,
    ) -> Option<(String, Vec<(String, Vec<TypeExpr>)>)> {
        let TypeExpr::Named { name: tname, .. } = base else {
            return None;
        };
        if tname == "Option" {
            Some((
                tname.clone(),
                vec![
                    ("Some".into(), self.resolve_variant_payload_tys(base, "Some")),
                    ("None".into(), vec![]),
                ],
            ))
        } else if tname == "Result" {
            Some((
                tname.clone(),
                vec![
                    ("Ok".into(), self.resolve_variant_payload_tys(base, "Ok")),
                    ("Err".into(), self.resolve_variant_payload_tys(base, "Err")),
                ],
            ))
        } else if let Some(ed) = self.defs.enums.get(tname) {
            Some((
                tname.clone(),
                ed.variants
                    .iter()
                    .map(|v| (v.name.clone(), self.resolve_variant_payload_tys(base, &v.name)))
                    .collect(),
            ))
        } else {
            None
        }
    }

    /// DEF-123 (`D-71`): Validate EVERY `Pattern::Variant` (unit or single-payload) and
    /// `Pattern::VariantMulti` against the scrutinee type, rejecting mismatched enum/non-enum
    /// scrutinees, wrong qualifiers, and payload arity mismatches fail-closed with `E0205`.
    fn validate_variant_pattern(
        &mut self,
        ty: &TypeExpr,
        name: &str,
        single_binding: bool,
        subpats: Option<&[Pattern]>,
        span: Span,
    ) {
        let base = self.resolve_base_type(ty);
        let is_bare_tparam = matches!(
            &base,
            TypeExpr::Named { name: bn, args, .. }
                if args.is_empty() && self.fn_state.cur_type_params.contains(bn)
        );
        if base.display_name() == "Any" || is_bare_tparam {
            return;
        }
        let short = name.rsplit('.').next().unwrap_or(name);
        let has_payload = single_binding || subpats.is_some();
        let pat_disp = if has_payload {
            format!("{}(..)", name)
        } else {
            name.to_string()
        };
        let is_builtin = matches!(short, "Some" | "None" | "Ok" | "Err");
        let is_known_enum_var = self.defs.enum_variants.contains_key(name)
            || self.defs.enum_variants.contains_key(short);

        let is_dot_shorthand = name.starts_with('.');
        let Some((enum_tname, ctors)) = self.enum_constructors_for_type(&base) else {
            if has_payload || is_builtin || is_known_enum_var || is_dot_shorthand {
                let mut notes = Vec::new();
                if matches!(short, "Ok" | "Err") {
                    notes.push(format!(
                        "`Ok`/`Err` patterns require a `Result[T, E]` scrutinee, not `{}`",
                        base.display_name()
                    ));
                } else if matches!(short, "Some" | "None") {
                    notes.push(format!(
                        "`Some`/`None` patterns require an `Option[T]` scrutinee, not `{}`",
                        base.display_name()
                    ));
                }
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0205".into(),
                    message: format!(
                        "pattern `{}` does not match scrutinee type `{}`",
                        pat_disp,
                        base.display_name()
                    ),
                    span,
                    notes,
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
            return;
        };

        // Check explicit enum qualifier mismatch (e.g. `OtherEnum.Var`, `Result.Ok` on `Option`).
        if let Some((pfx, _)) = name.rsplit_once('.')
            && !pfx.is_empty()
        {
            let qual = pfx.rsplit('.').next().unwrap_or(pfx);
            let unmangled_scrut = strip_pkg_prefix(&enum_tname);
            let unmangled_qual = strip_pkg_prefix(qual);
            if qual != enum_tname && unmangled_qual != unmangled_scrut {
                let qual_is_other_enum = matches!(unmangled_qual, "Option" | "Result")
                    || self.defs.enums.contains_key(qual)
                    || self
                        .defs
                        .enums
                        .keys()
                        .any(|k| strip_pkg_prefix(k) == unmangled_qual);
                if qual_is_other_enum {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0205".into(),
                        message: format!(
                            "pattern `{}` does not match scrutinee type `{}`",
                            pat_disp,
                            base.display_name()
                        ),
                        span,
                        notes: vec![format!(
                            "expected a variant of enum `{}`",
                            base.display_name()
                        )],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                    return;
                }
            }
        }

        let Some((_, payload_tys)) = ctors.iter().find(|(cn, _)| cn == short) else {
            if has_payload || is_builtin || is_known_enum_var || is_dot_shorthand {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0205".into(),
                    message: format!(
                        "pattern `{}` does not match scrutinee type `{}`",
                        pat_disp,
                        base.display_name()
                    ),
                    span,
                    notes: vec![format!(
                        "`{}` is not a variant of `{}`",
                        short,
                        base.display_name()
                    )],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
            return;
        };

        if single_binding {
            if payload_tys.is_empty() {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0205".into(),
                    message: format!("unit variant `{}` takes 0 payload fields, found 1", name),
                    span,
                    notes: vec![format!("match `{}` without parentheses", name)],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            } else if payload_tys.len() > 1 {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0205".into(),
                    message: format!(
                        "variant `{}` expects {} payload fields, found 1",
                        name,
                        payload_tys.len()
                    ),
                    span,
                    notes: vec![],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
        } else if let Some(sps) = subpats {
            if sps.len() != payload_tys.len() {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0205".into(),
                    message: format!(
                        "variant `{}` expects {} payload field(s), found {}",
                        name,
                        payload_tys.len(),
                        sps.len()
                    ),
                    span,
                    notes: vec![],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            } else {
                for (pty, sp) in payload_tys.iter().zip(sps.iter()) {
                    self.validate_single_pattern(pty, sp);
                }
            }
        }
    }

    #[inline(never)]
    pub(super) fn validate_match_patterns(&mut self, scrutinee_ty: &TypeExpr, arms: &[MatchArm]) {
        for arm in arms {
            for pat in &arm.patterns {
                self.validate_single_pattern(scrutinee_ty, pat);
            }
        }
    }

    #[inline(never)]
    pub(super) fn validate_single_pattern(&mut self, ty: &TypeExpr, pat: &Pattern) {
        let base = self.resolve_base_type(ty);
        match pat {
            Pattern::Tuple(ps, _) => {
                if let TypeExpr::Tuple(es, _) = base {
                    for (p, e) in ps.iter().zip(es.iter()) {
                        self.validate_single_pattern(e, p);
                    }
                }
            }
            Pattern::Range { start, end, inclusive, span } => {
                let base_name = base.display_name();
                let ok_int = base_name == "Any"
                    || self.fn_state.cur_type_params.contains(&base_name)
                    || matches!(
                        base_name.as_str(),
                        "Int" | "Int64" | "Int32" | "Int16" | "Int8" | "ISize"
                            | "UInt64" | "UInt32" | "UInt16" | "UInt8" | "USize" | "Byte" | "AnyInt"
                    );
                if !ok_int {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0205".into(),
                        message: format!(
                            "range pattern `{}..{}{}` requires an integer scrutinee, found `{}`",
                            start,
                            if *inclusive { "=" } else { "" },
                            end,
                            base_name
                        ),
                        span: *span,
                        notes: vec![],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }
            }
            Pattern::Bind { pat, .. } => {
                self.validate_single_pattern(ty, pat);
            }
            Pattern::Variant { name, binding, span } => {
                self.validate_variant_pattern(ty, name, binding.is_some(), None, *span);
            }
            Pattern::VariantMulti { name, patterns, span } => {
                self.validate_variant_pattern(ty, name, false, Some(patterns.as_slice()), *span);
            }
            Pattern::Record { name, fields, has_rest, span } => {
                if self.validate_enum_variant_record_pattern(ty, name, fields, *has_rest, *span) {
                    return;
                }
                let rec_lookup = if self.defs.records.contains_key(name) {
                    Some(name.clone())
                } else {
                    let short = name.rsplit('.').next().unwrap_or(name);
                    if self.defs.records.contains_key(short) {
                        Some(short.to_string())
                    } else {
                        None
                    }
                };
                let (scrut_name, scrut_args) = match &base {
                    TypeExpr::Named { name: sn, args, .. } => (sn.clone(), args.clone()),
                    _ => (base.display_name(), Vec::new()),
                };
                if scrut_name != "Any" && !self.fn_state.cur_type_params.contains(&scrut_name) {
                    let short_pat = name.rsplit('.').next().unwrap_or(name);
                    let short_scrut = scrut_name.rsplit('.').next().unwrap_or(&scrut_name);
                    if short_pat != short_scrut {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0205".into(),
                            message: format!(
                                "record pattern `{}` does not match scrutinee type `{}`",
                                name,
                                base.display_name()
                            ),
                            span: *span,
                            notes: vec![],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                        return;
                    }
                }
                let Some(rkey) = rec_lookup else {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0204".into(),
                        message: format!("unknown record `{}` in match pattern", name),
                        span: *span,
                        notes: vec![],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                    return;
                };
                let Some(rec) = self.defs.records.get(&rkey).cloned() else {
                    return;
                };
                let mut tsubst = BTreeMap::new();
                for (tp, ta) in rec.type_params.iter().zip(scrut_args.iter()) {
                    tsubst.insert(tp.clone(), ta.clone());
                }
                let mut seen = BTreeSet::new();
                for (fname, fpat) in fields {
                    seen.insert(fname.clone());
                    if let Some(fd) = rec.fields.iter().find(|f| &f.name == fname) {
                        self.check_record_field_visible(&rec, fd, *span);
                        let fty = subst_type_expr(&fd.ty, &tsubst);
                        self.validate_single_pattern(&fty, fpat);
                    } else {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0204".into(),
                            message: format!(
                                "record `{}` has no field `{}` in match pattern",
                                rec.name, fname
                            ),
                            span: *span,
                            notes: vec![],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    }
                }
                if !*has_rest {
                    let missing: Vec<&str> = rec
                        .fields
                        .iter()
                        .filter(|f| !seen.contains(&f.name))
                        .map(|f| f.name.as_str())
                        .collect();
                    if !missing.is_empty() {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0204".into(),
                            message: format!(
                                "record pattern `{}` omits field(s) {}; list them or add `..`",
                                rec.name,
                                missing.join(", ")
                            ),
                            span: *span,
                            notes: vec![format!("use `{} {{ {}, .. }}` to ignore omitted fields", rec.name, fields.iter().map(|(k, _)| k.as_str()).collect::<Vec<_>>().join(", "))],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    }
                }
            }
            _ => {}
        }
    }

    pub(super) fn check_match_exhaustiveness(
        &mut self,
        scrutinee_ty: &TypeExpr,
        arms: &[MatchArm],
        cur_fn: &FnDecl,
        span: Span,
    ) {
        let base = self.resolve_base_type(scrutinee_ty);
        // Reject unresolved uppercase/qualified `Pattern::Variant { name, binding: None }` (e.g. a typo
        // for a `const` like `OP_ADDD` or an unknown enum variant) instead of silently compiling stale tags.
        if base.display_name() != "Any" && !self.type_depends_on_active_tparam(&base) {
            let finite_ctors = self.finite_constructors_for_type(&base);
            for arm in arms {
                for pat in &arm.patterns {
                    self.check_unresolved_const_or_variant_pat(pat, &base, finite_ctors.as_deref());
                }
            }
        }
        let has_range_pat = arms.iter().any(|a| {
            a.patterns.iter().any(|p| {
                let mut cur = p;
                while let Pattern::Bind { pat, .. } = cur {
                    cur = pat;
                }
                matches!(cur, Pattern::Range { .. })
            })
        });
        let is_bounded_int = matches!(
            &base,
            TypeExpr::Named { name, .. }
                if matches!(
                    name.as_str(),
                    "UInt8" | "Byte" | "Int8" | "UInt16" | "Int16" | "UInt32" | "Int32" | "Int" | "Int64" | "ISize"
                )
        );
        if !self.type_has_finite_structure(&base) && !(has_range_pat && is_bounded_int) {
            return;
        }

        let has_deny_wildcard =
            Self::has_deny_wildcard_match(&cur_fn.attrs) || self.fn_state.cur_deny_wildcard_match;
        let has_legacy_strict_match = cur_fn.attrs.iter().any(|a| a.name == "verify.strict_match");
        if has_deny_wildcard || has_legacy_strict_match {
            let attr_label = if has_deny_wildcard {
                "`@deny(wildcard_match)`"
            } else {
                "`@verify.strict_match`"
            };
            for arm in arms {
                if arm.guard.is_none()
                    && arm
                        .patterns
                        .iter()
                        .any(|p| self.pat_is_wildcard_for_exhaustiveness(p))
                {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0302".into(),
                        message: format!(
                            "{} forbids catch-all wildcard pattern on `{}`: enumerate all cases explicitly",
                            attr_label,
                            base.display_name()
                        ),
                        span: arm.span,
                        notes: vec![format!(
                            "remove the catch-all `_` arm or remove {} if a fallback policy is intended",
                            attr_label
                        )],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }
            }
        }

        let unguarded_rows: Vec<Vec<Pattern>> = arms
            .iter()
            .filter(|a| a.guard.is_none())
            .flat_map(|a| a.patterns.iter())
            .map(|p| vec![p.clone()])
            .collect();

        let missing = self.find_missing_pattern_rows(&[base.clone()], &unguarded_rows, 16, 0);
        if missing.is_empty() {
            let ob = format!("exhaustive match on `{}`", base.display_name());
            let n_cases = unguarded_rows.len().clamp(1, 32) as i32;
            let mut clauses: Vec<Vec<i32>> = Vec::with_capacity(n_cases as usize + 1);
            clauses.push((1..=n_cases).collect());
            for v in 1..=n_cases {
                clauses.push(vec![-v]);
            }
            let rup = taut_prove::proof_kernel::KernelRule::ResolutionUnsat {
                clauses,
                rup_lemmas: vec![vec![]],
            };
            if taut_prove::proof_kernel::verify_kernel_rule(&rup, None).is_ok() {
                self.record_farkas_audit(ob.clone(), rup);
            }
            self.push_proof(
                ObligationKind::Safety,
                ObligationCategory::MatchExhaustive,
                ProofTier::L0Fast,
                span,
                ob,
            );
        } else {
            let formatted: Vec<String> = missing
                .into_iter()
                .filter_map(|mut row| row.pop())
                .collect();
            self.acc.diagnostics.push(Diagnostic {
                code: "E0301".into(),
                message: format!(
                    "non-exhaustive `match` on `{}`: missing pattern(s) {}",
                    base.display_name(),
                    formatted.join(", ")
                ),
                span,
                notes: vec!["handle all variants explicitly or add a wildcard `_ => ...` arm".into()],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_predicate_obligation(
        &mut self,
        pred: &Expr,
        self_val_expr: Option<&Expr>,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        context: &str,
        fail_code: &str,
        unknown_code: &str,
        span: Span,
    ) {
        let pred_anf = self.replace_call_ret_syms(pred);
        let self_val_anf = self_val_expr.map(|se| self.replace_call_ret_syms(se));
        let mut check_env = env.clone();
        let val_sym = self.alloc_val_symbol();
        let self_var_name = if let Some(se) = self_val_anf.as_ref() {
            check_env.remove_var_and_fields(&val_sym);
            let abs = env.eval_abs_int(se, None);
            check_env.set_int(val_sym.clone(), abs);
            if let Some(sk) = env.expr_float_scalar(se, None) {
                check_env.float_precisions.insert(val_sym.clone(), sk);
            }
            if let Some((lo, hi)) = env.eval_abs_float(se, None) {
                check_env.floats.insert(val_sym.clone(), (lo, hi));
            }
            if env.eval_is_finite(se, None) {
                check_env.finite_floats.insert(val_sym.clone());
            }
            Some(val_sym.as_str())
        } else {
            None
        };

        match check_env.check_predicate(&pred_anf, self_var_name) {
            L0Result::Proved => {
                self.audit_l0_predicate_kernel(
                    pred,
                    self_var_name,
                    &check_env,
                    smt_premises,
                    context,
                );
                let (kind, cat) = obligation_kind_from_diag_code(fail_code, pred);
                self.push_proof(kind, cat, ProofTier::L0Fast, span, context);
            }
            L0Result::Disproved(reason) => {
                self.acc.diagnostics.push(Diagnostic {
                    code: fail_code.into(),
                    message: format!("{} violated", context),
                    span,
                    notes: vec![reason],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
            L0Result::Unknown => {
                let mut q = self.new_smt_query();
                self.declare_query_vars(&mut q, smt_int_vars);
                let mut subst = BTreeMap::new();
                if let Some(se) = self_val_expr {
                    let fvars = q.float_var_sorts();
                    let ffns = q.float_fn_sorts();
                    match crate::smt::expr_float_sort_with_aliases(
                        se,
                        &BTreeMap::new(),
                        &fvars,
                        &ffns,
                        &self.defs.type_aliases,
                        Some(crate::smt::SmtSort::Float64),
                    ) {
                        Some(crate::smt::SmtSort::Float32) => q.declare_f32(val_sym.clone()),
                        Some(crate::smt::SmtSort::Float64 | crate::smt::SmtSort::Real) => {
                            q.declare_f64(val_sym.clone());
                        }
                        _ => {
                            let is_bool = matches!(&se.kind, ExprKind::Bool(_))
                                || matches!(&se.kind, ExprKind::Ident(n) if self.fn_state.cur_bool_vars.contains(n));
                            if is_bool {
                                q.declare_bool(val_sym.clone());
                            } else {
                                q.declare_int(val_sym.clone());
                            }
                        }
                    }
                    subst.insert("self".into(), val_sym.clone());
                    let se_bind = self_val_anf.as_ref().unwrap_or(se);
                    if q.add_binding_eq(&val_sym, se_bind, &BTreeMap::new()).is_err()
                        && q.add_binding_eq(&val_sym, se, &BTreeMap::new()).is_err()
                    {
                        self.acc.diagnostics.push(Diagnostic {
                            code: unknown_code.into(),
                            message: format!("unproved {} (Fail-Closed)", context),
                            span,
                            notes: vec!["expression outside supported SMT fragment".into()],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                        return;
                    }
                }
                let mut dropped_call_contract_premise = false;
                for (p, s) in smt_premises {
                    if q.add_premise_expr(p, s).is_err()
                        && s.is_empty()
                        && expr_mentions_call_ret_sym(p)
                    {
                        dropped_call_contract_premise = true;
                    }
                }
                if dropped_call_contract_premise {
                    q.allow_concrete_probe = false;
                }
                if let Err(e) = q.set_goal_expr(&pred_anf, &subst) {
                    self.acc.diagnostics.push(Diagnostic {
                        code: unknown_code.into(),
                        message: format!("unproved {} (Fail-Closed)", context),
                        span,
                        notes: vec![e],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                    return;
                }
                if let Some(ce) = q.try_probe_counterexample() {
                    let mut diag = Diagnostic {
                        code: fail_code.into(),
                        message: format!("{} may be violated", context),
                        span,
                        notes: vec!["concrete counterexample found by L0 verifier".into()],
                        counterexample: ce, counterexample_kind: None,
                    };
                    let mut ce_exprs: Vec<&Expr> = vec![pred];
                    if let Some(se) = self_val_expr { ce_exprs.push(se); }
                    self.annotate_counterexample_diag(&mut diag, &ce_exprs);
                    self.acc.diagnostics.push(diag);
                    return;
                }
                match q.solve() {
                    SmtOutcome::Proved => {
                        if let Some(euf_rule) =
                            self.try_audit_euf_congruence_kernel(&pred_anf, self_var_name, &check_env, smt_premises)
                        {
                            self.record_farkas_audit(format!("EUF congruence: {}", context), euf_rule);
                        } else if let Some(rup_rule) =
                            self.try_audit_resolution_rup_kernel(&pred_anf, self_var_name, smt_premises)
                        {
                            self.record_farkas_audit(format!("SAT/RUP resolution: {}", context), rup_rule);
                        }
                        let (kind, cat) = obligation_kind_from_diag_code(fail_code, pred);
                        self.push_proof(kind, cat, ProofTier::L1Smt, span, context);
                    }
                    SmtOutcome::Counterexample(ce) => {
                        if dropped_call_contract_premise {
                            self.acc.diagnostics.push(Diagnostic {
                                code: unknown_code.into(),
                                message: format!("unproved {} (Fail-Closed)", context),
                                span,
                                notes: vec![
                                    "callee contract premise could not be encoded in SMT; refusing unvalidated counterexample (Fail-Closed)".into(),
                                ],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        } else {
                            let mut diag = Diagnostic {
                                code: fail_code.into(),
                                message: format!("{} may be violated", context),
                                span,
                                notes: vec!["counterexample found by L1 SMT (Z3)".into()],
                                counterexample: ce, counterexample_kind: None,
                            };
                            let mut ce_exprs: Vec<&Expr> = vec![pred];
                            if let Some(se) = self_val_expr { ce_exprs.push(se); }
                            self.annotate_counterexample_diag(&mut diag, &ce_exprs);
                            self.acc.diagnostics.push(diag);
                        }
                    }
                    SmtOutcome::Unknown(msg) => self.acc.diagnostics.push(Diagnostic {
                        code: unknown_code.into(),
                        message: format!("unproved {} (Fail-Closed)", context),
                        span,
                        notes: vec![msg],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    }),
                }
            }
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_bitfield_lit(
        &mut self,
        bf: &BitfieldDecl,
        fields: &[(String, Expr)],
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        var_types: &BTreeMap<String, TypeExpr>,
        span: Span,
    ) {
        let mut provided_map: BTreeMap<&str, &Expr> = BTreeMap::new();
        let mut width_ok_map: BTreeMap<&str, bool> = BTreeMap::new();
        for (fname, fval) in fields {
            provided_map.insert(fname.as_str(), fval);
            if let Some(bfd) = bf.fields.iter().find(|f| f.name == *fname) {
                let expected_fty = bfd
                    .ty
                    .clone()
                    .unwrap_or_else(|| bf.backing_ty.clone());
                let actual_ty =
                    self.infer_expr_type_expected(fval, Some(&expected_fty), var_types);
                if !self.types_compatible(&expected_fty, &actual_ty) {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0205".into(),
                        message: format!(
                            "field `{}` of bitfield `{}` expects `{}`, found `{}`",
                            fname,
                            bf.name,
                            expected_fty.display_name(),
                            actual_ty.display_name()
                        ),
                        span: fval.span,
                        notes: vec![],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                    width_ok_map.insert(fname.as_str(), false);
                } else if !self.is_bool_ty(&expected_fty) {
                    let abs = self.eval_checked_expr_abs_int(fval, env);
                    let wok = self.prove_bitfield_width_fit(
                        &bf.name,
                        fname,
                        bfd.bits,
                        &expected_fty,
                        fval,
                        abs,
                        env,
                        smt_int_vars,
                        smt_premises,
                        fval.span,
                    );
                    width_ok_map.insert(fname.as_str(), wok);
                } else {
                    width_ok_map.insert(fname.as_str(), true);
                }
            } else {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0204".into(),
                    message: format!(
                        "unknown field `{}` in bitfield `{}` literal",
                        fname, bf.name
                    ),
                    span: fval.span,
                    notes: vec![],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
        }
        for bfd in &bf.fields {
            let expected_fty = bfd
                .ty
                .clone()
                .unwrap_or_else(|| bf.backing_ty.clone());
            let is_bool = self.is_bool_ty(&expected_fty);
            let val_expr = provided_map
                .get(bfd.name.as_str())
                .copied()
                .or(bfd.default.as_ref());
            let default_fallback = Expr {
                kind: if is_bool {
                    ExprKind::Bool(false)
                } else {
                    ExprKind::Int(0)
                },
                span,
                id: Default::default(),
            };
            let eff = val_expr.unwrap_or(&default_fallback);
            let babs = if is_bool {
                AbsInt::unbounded()
            } else {
                self.eval_checked_expr_abs_int(eff, env)
            };
            let width_ok = if let Some(&ok) = width_ok_map.get(bfd.name.as_str()) {
                ok
            } else if is_bool {
                true
            } else {
                self.prove_bitfield_width_fit(
                    &bf.name,
                    &bfd.name,
                    bfd.bits,
                    &expected_fty,
                    eff,
                    babs,
                    env,
                    smt_int_vars,
                    smt_premises,
                    eff.span,
                )
            };
            if bfd.predicate.is_some() && width_ok {
                self.verify_bitfield_field_predicate(
                    bf,
                    bfd,
                    eff,
                    babs,
                    env,
                    smt_int_vars,
                    smt_premises,
                    var_types,
                    eff.span,
                );
            }
        }
    }

    /// Fail-closed bitfield width-fit check (`0 <= eff <= (1 << bits) - 1`).
    /// Must succeed BEFORE any `where` predicate is verified against the untruncated expression
    /// so partially out-of-range values (e.g. `[15, 16]` on a 4-bit field where `16 & 15 == 0`)
    /// can NEVER certify a refinement via untruncated arithmetic!
    #[allow(clippy::too_many_arguments)]
    pub(super) fn prove_bitfield_width_fit(
        &mut self,
        owner_name: &str,
        field_name: &str,
        bits: u32,
        expected_fty: &TypeExpr,
        eff: &Expr,
        babs: AbsInt,
        _env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        diag_span: Span,
    ) -> bool {
        let max_v: i128 = if bits >= 64 {
            u64::MAX as i128
        } else {
            ((1u64 << bits) - 1) as i128
        };
        if babs.interval.min >= 0 && babs.interval.max <= max_v {
            return true;
        }
        if babs.interval.max < 0 || babs.interval.min > max_v {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0410".into(),
                message: format!(
                    "bitfield `{}.{}` ({}-bit) value out of range 0..={}",
                    owner_name, field_name, bits, max_v
                ),
                span: diag_span,
                notes: vec![],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
            return false;
        }
        // Uncertain L0 interval (e.g. `[15, 16]` or symbolic): verify exact fit in SMT fail-closed!
        let bsym = self.fresh_internal_name(&format!("__bfw_{}", field_name));
        let field_sk = self
            .repr_scalar_kind_of_ty(expected_fty)
            .filter(|sk| sk.is_int());
        let mut local_vars = smt_int_vars.clone();
        local_vars.insert(bsym.clone());
        let resolved_eff = self.replace_call_ret_syms(eff);
        let mut local_premises = smt_premises.to_vec();
        local_premises.push((
            Self::make_bind_eq(bsym.clone(), resolved_eff, eff.span),
            BTreeMap::new(),
        ));
        let mut q = self.new_smt_query();
        self.declare_query_vars(&mut q, &local_vars);
        if let Some(sk) = field_sk {
            q.set_int_var_kind(bsym.clone(), sk);
        }
        for (p, sm) in &local_premises {
            let _ = q.add_premise_expr(p, sm);
        }
        let ge_zero = Expr {
            kind: ExprKind::Binary {
                op: BinOp::Ge,
                left: Box::new(Expr {
                    kind: ExprKind::Ident(bsym.clone()),
                    span: diag_span,
                    id: Default::default(),
                }),
                right: Box::new(Expr {
                    kind: ExprKind::Int(0),
                    span: diag_span,
                    id: Default::default(),
                }),
            },
            span: diag_span,
            id: Default::default(),
        };
        let goal = if bits < 64 {
            let le_max = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Le,
                    left: Box::new(Expr {
                        kind: ExprKind::Ident(bsym),
                        span: diag_span,
                        id: Default::default(),
                    }),
                    right: Box::new(Expr {
                        kind: ExprKind::Int(max_v as i64),
                        span: diag_span,
                        id: Default::default(),
                    }),
                },
                span: diag_span,
                id: Default::default(),
            };
            Expr {
                kind: ExprKind::Binary {
                    op: BinOp::And,
                    left: Box::new(ge_zero),
                    right: Box::new(le_max),
                },
                span: diag_span,
                id: Default::default(),
            }
        } else {
            ge_zero
        };
        if let Err(e) = q.set_goal_expr(&goal, &BTreeMap::new()) {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0410".into(),
                message: format!(
                    "bitfield `{}.{}` ({}-bit) value not proved in range 0..={}",
                    owner_name, field_name, bits, max_v
                ),
                span: diag_span,
                notes: vec![e],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
            return false;
        }
        if let Some(ce) = q.try_probe_counterexample() {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0410".into(),
                message: format!(
                    "bitfield `{}.{}` ({}-bit) value out of range 0..={}",
                    owner_name, field_name, bits, max_v
                ),
                span: diag_span,
                notes: vec!["concrete counterexample violates bitfield width".into()],
                counterexample: ce, counterexample_kind: None,
            });
            return false;
        }
        match q.solve() {
            SmtOutcome::Proved => true,
            SmtOutcome::Counterexample(ce) => {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0410".into(),
                    message: format!(
                        "bitfield `{}.{}` ({}-bit) value out of range 0..={}",
                        owner_name, field_name, bits, max_v
                    ),
                    span: diag_span,
                    notes: vec!["value may overflow bitfield width and truncate".into()],
                    counterexample: ce, counterexample_kind: None,
                });
                false
            }
            SmtOutcome::Unknown(reason) => {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0410".into(),
                    message: format!(
                        "bitfield `{}.{}` ({}-bit) value not proved in range 0..={}",
                        owner_name, field_name, bits, max_v
                    ),
                    span: diag_span,
                    notes: vec![reason],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
                false
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn verify_bitfield_field_predicate(
        &mut self,
        bf: &BitfieldDecl,
        bfd: &BitfieldFieldDecl,
        eff: &Expr,
        babs: AbsInt,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        var_types: &BTreeMap<String, TypeExpr>,
        diag_span: Span,
    ) {
        let Some(pred) = &bfd.predicate else {
            return;
        };
        let bsym = self.fresh_internal_name(&format!("__bf_{}", bfd.name));
        let expected_fty = bfd.ty.clone().unwrap_or_else(|| bf.backing_ty.clone());
        let is_bool = self.is_bool_ty(&expected_fty);
        let field_sk = if is_bool {
            None
        } else {
            self.repr_scalar_kind_of_ty(&expected_fty)
                .filter(|sk| sk.is_int())
        };

        // Capture-avoidingly rewrite BOTH `self` and bare field name `bfd.name` -> fresh `bsym`
        // so bitfield predicates NEVER capture a same-named outer variable in L0, Farkas, or SMT!
        let mut bf_subst = BTreeMap::new();
        let bsym_expr = Expr {
            kind: ExprKind::Ident(bsym.clone()),
            span: eff.span,
            id: Default::default(),
        };
        bf_subst.insert("self".to_string(), bsym_expr.clone());
        bf_subst.insert(bfd.name.clone(), bsym_expr);
        let mut bf_nc = BTreeSet::new();
        bf_nc.insert("self".to_string());
        bf_nc.insert(bfd.name.clone());
        let mut repl_nc = non_callable_idents_from_type_map(var_types);
        repl_nc.insert(bsym.clone());
        let pred_hygienic =
            substitute_expr_idents_with_non_callable_env(pred, &bf_subst, &bf_nc, &repl_nc);

        let mut local_env = env.clone();
        local_env.remove_var_and_fields(&bsym);
        if is_bool {
            if let Some(bv) = env.eval_const_bool(eff, None) {
                local_env.bools.insert(bsym.clone(), bv);
            }
        } else {
            local_env.set_int(bsym.clone(), babs);
            if let Some(sk) = field_sk {
                local_env.int_kinds.insert(bsym.clone(), sk);
            }
        }

        match local_env.check_predicate(&pred_hygienic, Some(&bsym)) {
            L0Result::Proved => {
                let ob = format!("bitfield `{}` field `{}` refinement", bf.name, bfd.name);
                if !is_bool {
                    self.audit_l0_predicate_kernel(
                        &pred_hygienic,
                        Some(&bsym),
                        &local_env,
                        smt_premises,
                        &ob,
                    );
                }
                self.push_proof(
                    ObligationKind::Safety,
                    ObligationCategory::OtherSafety,
                    ProofTier::L0Fast,
                    diag_span,
                    ob,
                );
            }
            L0Result::Disproved(reason) => {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0412".into(),
                    message: format!(
                        "refinement constraint not satisfied for bitfield field `{}` of `{}`",
                        bfd.name, bf.name
                    ),
                    span: diag_span,
                    notes: vec![reason],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
            L0Result::Unknown => {
                let mut local_vars = smt_int_vars.clone();
                if !is_bool {
                    local_vars.insert(bsym.clone());
                }
                let resolved_eff = self.replace_call_ret_syms(eff);
                let mut local_premises = smt_premises.to_vec();
                local_premises.push((
                    Self::make_bind_eq(bsym.clone(), resolved_eff, eff.span),
                    BTreeMap::new(),
                ));
                let mut q = self.new_smt_query();
                self.declare_query_vars(&mut q, &local_vars);
                if is_bool {
                    q.declare_bool(bsym.clone());
                } else if let Some(sk) = field_sk {
                    q.set_int_var_kind(bsym.clone(), sk);
                }
                for (p, sm) in &local_premises {
                    let _ = q.add_premise_expr(p, sm);
                }
                if let Err(e) = q.set_goal_expr(&pred_hygienic, &BTreeMap::new()) {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0413".into(),
                        message: format!(
                            "cannot statically prove refinement for bitfield `{}.{}` (Fail-Closed)",
                            bf.name, bfd.name
                        ),
                        span: diag_span,
                        notes: vec![e],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                } else if let Some(ce) = q.try_probe_counterexample() {
                    let mut diag = Diagnostic {
                        code: "E0412".into(),
                        message: format!("refinement constraint not satisfied for bitfield field `{}` of `{}`", bfd.name, bf.name),
                        span: diag_span,
                        notes: vec!["concrete counterexample found by L0 verifier".into()],
                        counterexample: ce, counterexample_kind: None,
                    };
                    self.annotate_counterexample_diag(&mut diag, &[eff]);
                    self.acc.diagnostics.push(diag);
                } else {
                    match q.solve() {
                        SmtOutcome::Proved => {
                            self.push_proof(
                                ObligationKind::Safety,
                                ObligationCategory::OtherSafety,
                                ProofTier::L1Smt,
                                diag_span,
                                format!(
                                    "bitfield `{}` field `{}` refinement (SMT)",
                                    bf.name, bfd.name
                                ),
                            );
                        }
                        SmtOutcome::Counterexample(ce) => {
                            let mut diag = Diagnostic {
                                code: "E0412".into(),
                                message: format!("refinement constraint not satisfied for bitfield field `{}` of `{}`", bfd.name, bf.name),
                                span: diag_span,
                                notes: vec!["counterexample found by L1 SMT (Z3)".into()],
                                counterexample: ce, counterexample_kind: None,
                            };
                            self.annotate_counterexample_diag(&mut diag, &[eff]);
                            self.acc.diagnostics.push(diag);
                        }
                        SmtOutcome::Unknown(msg) => {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0413".into(),
                                message: format!(
                                    "could not prove refinement for bitfield field `{}` of `{}`",
                                    bfd.name, bf.name
                                ),
                                span: diag_span,
                                notes: vec![msg],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                    }
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_record_construction(
        &mut self,
        rec: &RecordDecl,
        provided: &[(String, Expr)],
        bf_width_failed: &BTreeSet<String>,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        var_types: &BTreeMap<String, TypeExpr>,
        span: Span,
    ) {
        let mut local_env = env.clone();
        let mut local_vars = smt_int_vars.clone();
        let mut local_int_kinds: BTreeMap<String, ScalarKind> = BTreeMap::new();
        let mut local_elem_kinds: BTreeMap<String, ScalarKind> = BTreeMap::new();
        let mut local_bool_vars: BTreeSet<String> = BTreeSet::new();
        let mut local_float_sorts: BTreeMap<String, crate::smt::SmtSort> = BTreeMap::new();
        let mut local_adt_vars: BTreeMap<String, String> = BTreeMap::new();
        let mut local_premises = smt_premises.to_vec();
        let mut field_exprs: BTreeMap<String, Expr> = BTreeMap::new();

        for (fname, fexpr) in provided {
            field_exprs.insert(fname.clone(), fexpr.clone());
        }
        for f in &rec.fields {
            if !field_exprs.contains_key(&f.name)
                && let Some(def) = &f.default
            {
                field_exprs.insert(f.name.clone(), def.clone());
            }
        }

        // Allocate fresh hygienic symbols `__rf_<field>_<k>` for every record field so field
        // refinements & `where` invariants NEVER inherit stale outer `int_kinds`, `float_precisions`,
        // `smt_premises`, or `cur_int_var_kinds` from a same-named outer variable (e.g. `make(x UInt8, y Int) R { R { x = y } }`)
        // and sequential field evaluations (`R { x = y, y = x }`) always read caller's unmodified `env`!
        let mut field_syms: BTreeMap<String, String> = BTreeMap::new();
        let mut field_subst: BTreeMap<String, Expr> = BTreeMap::new();
        let mut field_nc: BTreeSet<String> = BTreeSet::new();
        for f in &rec.fields {
            let fsym = self.fresh_internal_name(&format!("__rf_{}", f.name));
            local_env.remove_var_and_fields(&fsym);
            field_subst.insert(
                f.name.clone(),
                Expr {
                    kind: ExprKind::Ident(fsym.clone()),
                    span,
                    id: Default::default(),
                },
            );
            if !matches!(self.resolve_base_type(&f.ty), TypeExpr::Fn { .. }) {
                field_nc.insert(f.name.clone());
            }
            field_syms.insert(f.name.clone(), fsym);
        }
        let outer_nc = non_callable_idents_from_type_map(var_types);
        let mut repl_nc = outer_nc;
        for (fname, fsym) in &field_syms {
            if field_nc.contains(fname) {
                repl_nc.insert(fsym.clone());
            }
        }

        // First validate every field initializer against its declared type in the caller's UNMODIFIED scope
        // (skipping bitfield fields that already failed width-fit `E0410` so untruncated values never certify refinements).
        for f in &rec.fields {
            if bf_width_failed.contains(&f.name) {
                continue;
            }
            let Some(val_expr) = field_exprs.get(&f.name) else {
                continue;
            };
            self.check_expr_satisfies_type(
                val_expr,
                &f.ty,
                env,
                smt_int_vars,
                smt_premises,
                var_types,
                &format!("field `{}` of `{}`", f.name, rec.name),
                val_expr.span,
            );
        }

        for f in &rec.fields {
            let Some(val_expr) = field_exprs.get(&f.name) else {
                continue;
            };
            let fsym = field_syms[&f.name].clone();
            let width_failed = bf_width_failed.contains(&f.name);
            let abs = if width_failed
                && let Some(bw) = f.bit_width
                && !self.is_bool_ty(&f.ty)
            {
                let max_v: i128 = if bw >= 64 {
                    u64::MAX as i128
                } else {
                    ((1u64 << bw) - 1) as i128
                };
                AbsInt::top().refine_interval(Interval { min: 0, max: max_v })
            } else {
                env.eval_abs_int(val_expr, None)
            };
            local_env.set_int(fsym.clone(), abs);
            if let Some(sk) = self.repr_scalar_kind_of_ty(&f.ty) {
                if sk.is_int() {
                    local_env.int_kinds.insert(fsym.clone(), sk);
                    local_int_kinds.insert(fsym.clone(), sk);
                } else if sk.is_float() {
                    local_env.float_precisions.insert(fsym.clone(), sk);
                    if let Some((lo, hi)) = env.eval_abs_float_with_prec(val_expr, None, Some(sk)) {
                        local_env.floats.insert(fsym.clone(), (lo, hi));
                    }
                    if env.eval_is_finite_with_prec(val_expr, None, Some(sk)) {
                        local_env.finite_floats.insert(fsym.clone());
                    }
                }
            }
            if let Some(esk) = self.container_elem_scalar_kind(&f.ty) {
                local_elem_kinds.insert(fsym.clone(), esk);
            }
            if let ExprKind::Ident(vname) = &val_expr.kind {
                let extra: Vec<String> = env
                    .proved_calls
                    .iter()
                    .filter_map(|c| {
                        let pat = format!("({})", vname);
                        if c.ends_with(&pat) {
                            Some(format!("{}({})", &c[..c.len() - pat.len()], fsym))
                        } else {
                            None
                        }
                    })
                    .collect();
                for e in extra {
                    local_env.proved_calls.insert(e);
                }
            }
            let resolved_val_expr = self.replace_call_ret_syms(val_expr);
            let repr_fty = self.resolve_repr_type(&f.ty);
            let is_smt_scalar_field = if self.is_bool_ty(&repr_fty) {
                local_vars.remove(&fsym);
                local_bool_vars.insert(fsym.clone());
                if let ExprKind::Bool(b) = &val_expr.kind {
                    local_env.bools.insert(fsym.clone(), *b);
                }
                true
            } else if let Some(fsort) = self.float_sort_of_ty(&repr_fty) {
                local_vars.remove(&fsym);
                local_float_sorts.insert(fsym.clone(), fsort);
                true
            } else if let TypeExpr::Named { name: ename, args, .. } = &repr_fty
                && args.is_empty()
                && self.smt.adt_registry.enums.contains_key(ename)
            {
                local_vars.remove(&fsym);
                local_adt_vars.insert(fsym.clone(), ename.clone());
                true
            } else if self.is_repr_int_ty(&f.ty) {
                local_vars.insert(fsym.clone());
                true
            } else {
                false
            };
            if is_smt_scalar_field && !width_failed {
                // Use SMT structural binding (`__smt_bind_eq` -> `(= field val)`), NEVER `BinOp::Eq`:
                // for IEEE-754 floats, `BinOp::Eq` lowers to `fp.eq`, which is false on `NaN` and
                // would unsoundly exclude `NaN` from record invariants like `where lo <= hi`!
                local_premises.push((
                    Self::make_bind_eq(fsym.clone(), resolved_val_expr.clone(), val_expr.span),
                    BTreeMap::new(),
                ));
            }
            // DEF-94: Propagate `@distinct` field `where` invariants & scalar bounds onto `fsym`
            // so record `where` clauses calling `field.raw()` have `field` declared & constrained.
            if self.distinct_type_info(&f.ty).is_some() {
                let mut tmp_reals = BTreeSet::new();
                self.assume_type_facts_readonly(
                    &fsym,
                    &f.ty,
                    &mut local_env,
                    &mut local_vars,
                    &mut tmp_reals,
                    &mut local_premises,
                );
            }
            if self.is_repr_int_ty(&f.ty) && !width_failed {
                local_env.apply_linear_assign(&fsym, &resolved_val_expr, None);
            }
            // Propagate list/text/array length equality (`len(field) == len(val_var)`) for record invariants
            if matches!(
                self.resolve_base_type(&f.ty),
                TypeExpr::Named { ref name, .. } if name == "List" || name == "Text" || name == "Bytes"
            ) || matches!(self.resolve_base_type(&f.ty), TypeExpr::Array { .. })
            {
                let mk_len = |arg: Expr| Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(Expr {
                            kind: ExprKind::Ident("len".into()),
                            span: val_expr.span,
                         id: Default::default() }),
                        args: vec![CallArg {
                            name: None,
                            value: arg,
                        }],
                    },
                    span: val_expr.span,
                 id: Default::default() };
                if let Some(src_var) = expr_simple_path(val_expr) {
                    let src_len = format!("len({})", src_var);
                    let dst_len = format!("len({})", fsym);
                    local_env.set_int(dst_len.clone(), env.get_int(&src_len));
                    local_env.diffs.insert((dst_len.clone(), src_len.clone()), 0);
                    local_env.diffs.insert((src_len.clone(), dst_len.clone()), 0);
                    let src_lk = format!("__len__{}", src_var.replace('.', "__"));
                    let dst_lk = format!("__len__{}", fsym);
                    local_env.set_int(dst_lk.clone(), env.get_int(&src_lk));
                    local_env.diffs.insert((dst_lk.clone(), src_lk.clone()), 0);
                    local_env.diffs.insert((src_lk.clone(), dst_lk.clone()), 0);
                    local_vars.insert(src_lk);
                    local_vars.insert(dst_lk);
                    local_premises.push((
                        Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Eq,
                                left: Box::new(mk_len(Expr {
                                    kind: ExprKind::Ident(fsym.clone()),
                                    span: val_expr.span,
                                 id: Default::default() })),
                                right: Box::new(mk_len(val_expr.clone())),
                            },
                            span: val_expr.span,
                         id: Default::default() },
                        BTreeMap::new(),
                    ));
                } else if let ExprKind::ArrayRepeat { len, .. } = &val_expr.kind {
                    let n = *len as i64;
                    local_env.set_int(format!("len({})", fsym), AbsInt::exact(n as i128));
                    local_env.set_int(format!("__len__{}", fsym), AbsInt::exact(n as i128));
                    local_vars.insert(format!("__len__{}", fsym));
                    local_premises.push((
                        Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Eq,
                                left: Box::new(mk_len(Expr {
                                    kind: ExprKind::Ident(fsym.clone()),
                                    span: val_expr.span,
                                    id: Default::default(),
                                })),
                                right: Box::new(Expr { kind: ExprKind::Int(n), span: val_expr.span, id: Default::default() }),
                            },
                            span: val_expr.span,
                            id: Default::default(),
                        },
                        BTreeMap::new(),
                    ));
                } else if let ExprKind::List(elems) = &val_expr.kind {
                    let n = elems.len() as i64;
                    local_env.set_int(format!("len({})", fsym), AbsInt::exact(n as i128));
                    local_env.set_int(format!("__len__{}", fsym), AbsInt::exact(n as i128));
                    local_vars.insert(format!("__len__{}", fsym));
                    local_premises.push((
                        Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Eq,
                                left: Box::new(mk_len(Expr {
                                    kind: ExprKind::Ident(fsym.clone()),
                                    span: val_expr.span,
                                 id: Default::default() })),
                                right: Box::new(Expr { kind: ExprKind::Int(n), span: val_expr.span , id: Default::default() }),
                            },
                            span: val_expr.span,
                         id: Default::default() },
                        BTreeMap::new(),
                    ));
                } else if let ExprKind::Call { callee, args } = &val_expr.kind {
                    if is_list_filled_callee(callee)
                        && args.len() == 2
                        && self.expr_smt_encodable(&args[0].value)
                    {
                            let n_expr = &args[0].value;
                            let n_abs = env.eval_abs_int(n_expr, None);
                            let fl_min = n_abs.interval.min.max(0);
                            let fl_max = n_abs.interval.max.max(0);
                            local_env.set_int(
                                format!("__len__{}", fsym),
                                AbsInt::top().refine_interval(Interval { min: fl_min, max: fl_max }),
                            );
                            let rhs_len = if n_abs.interval.min >= 0 {
                                n_expr.clone()
                            } else {
                                Expr {
                                    kind: ExprKind::If {
                                        cond: Box::new(Expr {
                                            kind: ExprKind::Binary {
                                                op: BinOp::Ge,
                                                left: Box::new(n_expr.clone()),
                                                right: Box::new(Expr { kind: ExprKind::Int(0), span: val_expr.span , id: Default::default() }),
                                            },
                                            span: val_expr.span,
                                         id: Default::default() }),
                                        then_block: Block {
                                            stmts: vec![],
                                            tail: Some(Box::new(n_expr.clone())),
                                            span: val_expr.span,
                                        },
                                        else_branch: Some(Box::new(Expr { kind: ExprKind::Int(0), span: val_expr.span , id: Default::default() })),
                                    },
                                    span: val_expr.span,
                                 id: Default::default() }
                            };
                            local_premises.push((
                                Expr {
                                    kind: ExprKind::Binary {
                                        op: BinOp::Eq,
                                        left: Box::new(mk_len(Expr {
                                            kind: ExprKind::Ident(fsym.clone()),
                                            span: val_expr.span,
                                         id: Default::default() })),
                                        right: Box::new(rhs_len),
                                    },
                                    span: val_expr.span,
                                 id: Default::default() },
                                BTreeMap::new(),
                            ));
                    }
                }
            }
            // Propagate nested record field facts (e.g. `weight = Parameter.new(...)` -> `weight.rows == in_features`)
            if let TypeExpr::Named { name: sub_rname, .. } = self.resolve_base_type(&f.ty) {
                if let Some(sub_rec) = self.defs.records.get(&sub_rname).cloned() {
                    let src_pfx = self
                        .fn_state.cur_call_ret_syms
                        .get(&(val_expr.span.start, val_expr.span.end))
                        .cloned()
                        .or_else(|| expr_simple_path(val_expr));
                    if let Some(spfx) = src_pfx {
                        for sf in &sub_rec.fields {
                            let src_k = format!("{}.{}", spfx, sf.name);
                            let dst_k = format!("{}.{}", fsym, sf.name);
                            local_env.set_int(dst_k.clone(), env.get_int(&src_k));
                            if let Some(sk) = self.repr_scalar_kind_of_ty(&sf.ty) {
                                if sk.is_int() {
                                    local_env.int_kinds.insert(dst_k.clone(), sk);
                                    local_int_kinds.insert(dst_k.clone(), sk);
                                } else if sk.is_float() {
                                    local_env.float_precisions.insert(dst_k.clone(), sk);
                                }
                            }
                            if self.is_repr_int_ty(&sf.ty) {
                                local_env.diffs.insert((dst_k.clone(), src_k.clone()), 0);
                                local_env.diffs.insert((src_k.clone(), dst_k.clone()), 0);
                                local_vars.insert(dst_k.clone());
                                local_premises.push((
                                    Expr {
                                        kind: ExprKind::Binary {
                                            op: BinOp::Eq,
                                            left: Box::new(Expr {
                                                kind: ExprKind::Ident(dst_k),
                                                span: val_expr.span,
                                             id: Default::default() }),
                                            right: Box::new(Expr {
                                                kind: ExprKind::Ident(src_k),
                                                span: val_expr.span,
                                             id: Default::default() }),
                                        },
                                        span: val_expr.span,
                                     id: Default::default() },
                                    BTreeMap::new(),
                                ));
                            }
                        }
                    }
                }
            }

            if !width_failed
                && let Some(pred) = &f.predicate
            {
                let pred_hygienic = substitute_expr_idents_with_non_callable_env(
                    pred,
                    &field_subst,
                    &field_nc,
                    &repl_nc,
                );
                match local_env.check_predicate(&pred_hygienic, Some(&fsym)) {
                    L0Result::Proved => {
                        let ob = format!("record `{}` field `{}` refinement", rec.name, f.name);
                        self.audit_l0_predicate_kernel(
                            &pred_hygienic,
                            Some(&fsym),
                            &local_env,
                            &local_premises,
                            &ob,
                        );
                        self.push_proof(
                            ObligationKind::FunctionalContract,
                            ObligationCategory::Invariant,
                            ProofTier::L0Fast,
                            val_expr.span,
                            ob,
                        );
                    }
                    L0Result::Disproved(reason) => {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0412".into(),
                            message: format!(
                                "refinement constraint not satisfied for field `{}` of `{}`",
                                f.name, rec.name
                            ),
                            span: val_expr.span,
                            notes: vec![
                                reason,
                                format!("hint: use `{}.parse(...)` for unchecked runtime inputs", rec.name),
                            ],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    }
                    L0Result::Unknown => {
                        let mut q = self.new_smt_query();
                        self.declare_query_vars(&mut q, &local_vars);
                        for (ik_v, &sk) in &local_int_kinds {
                            q.set_int_var_kind(ik_v.clone(), sk);
                        }
                        for (ek_v, &esk) in &local_elem_kinds {
                            q.set_elem_int_kind(ek_v.clone(), esk);
                        }
                        for bv in &local_bool_vars {
                            q.declare_bool(bv.clone());
                        }
                        for (fv, fs) in &local_float_sorts {
                            match fs {
                                crate::smt::SmtSort::Float32 => q.declare_f32(fv.clone()),
                                _ => q.declare_f64(fv.clone()),
                            }
                        }
                        for (av, an) in &local_adt_vars {
                            q.declare_adt(av.clone(), an.clone());
                        }
                        for (p, s) in &local_premises {
                            let _ = q.add_premise_expr(p, s);
                        }
                        let mut subst = BTreeMap::new();
                        subst.insert("self".into(), fsym.clone());
                        if let Err(e) = q.set_goal_expr(&pred_hygienic, &subst) {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0413".into(),
                                message: format!(
                                    "cannot statically prove refinement for `{}.{}` (Fail-Closed)",
                                    rec.name, f.name
                                ),
                                span: val_expr.span,
                                notes: vec![e],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                            continue;
                        }
                        if let Some(ce) = q.try_probe_counterexample() {
                            let mut diag = Diagnostic {
                                code: "E0412".into(),
                                message: format!("refinement constraint not satisfied for field `{}` of `{}`", f.name, rec.name),
                                span: val_expr.span,
                                notes: vec!["concrete counterexample found by L0 verifier".into(), format!("hint: use `{}.parse(...)` for unchecked runtime inputs", rec.name)],
                                counterexample: ce, counterexample_kind: None,
                            };
                            self.annotate_counterexample_diag(&mut diag, &[val_expr]);
                            self.acc.diagnostics.push(diag);
                            continue;
                        }
                        match q.solve() {
                            SmtOutcome::Proved => {
                                self.push_proof(
                                    ObligationKind::FunctionalContract,
                                    ObligationCategory::Invariant,
                                    ProofTier::L1Smt,
                                    val_expr.span,
                                    format!(
                                        "record `{}` field `{}` refinement",
                                        rec.name, f.name
                                    ),
                                );
                            }
                            SmtOutcome::Counterexample(ce) => {
                                let mut diag = Diagnostic {
                                    code: "E0412".into(),
                                    message: format!("refinement constraint not satisfied for field `{}` of `{}`", f.name, rec.name),
                                    span: val_expr.span,
                                    notes: vec!["counterexample found by L1 SMT (Z3)".into(), format!("hint: use `{}.parse(...)` for unchecked runtime inputs", rec.name)],
                                    counterexample: ce, counterexample_kind: None,
                                };
                                self.annotate_counterexample_diag(&mut diag, &[val_expr]);
                                self.acc.diagnostics.push(diag);
                            }
                            SmtOutcome::Unknown(msg) => {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0413".into(),
                                    message: format!(
                                        "unproved refinement for `{}.{}` (Fail-Closed)",
                                        rec.name, f.name
                                    ),
                                    span: val_expr.span,
                                    notes: vec![msg],
                                    counterexample: BTreeMap::new(), counterexample_kind: None,
                                });
                            }
                        }
                    }
                }
            }
        }

        if !bf_width_failed.is_empty() {
            return;
        }
        for wc in &rec.where_clauses {
            let rewritten_self = substitute_self_fields(wc);
            let rewritten = substitute_expr_idents_with_non_callable_env(
                &rewritten_self,
                &field_subst,
                &field_nc,
                &repl_nc,
            );
            match local_env.check_predicate(&rewritten, None) {
                L0Result::Proved => {
                    let ob = format!("record `{}` invariant", rec.name);
                    self.audit_l0_predicate_kernel(
                        &rewritten,
                        None,
                        &local_env,
                        &local_premises,
                        &ob,
                    );
                    self.push_proof(
                        ObligationKind::FunctionalContract,
                        ObligationCategory::Invariant,
                        ProofTier::L0Fast,
                        span,
                        ob,
                    );
                }
                L0Result::Disproved(reason) => {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0414".into(),
                        message: format!("record invariant not satisfied for `{}`", rec.name),
                        span,
                        notes: vec![reason],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }
                L0Result::Unknown => {
                    let mut q = self.new_smt_query();
                    self.declare_query_vars(&mut q, &local_vars);
                    for (ik_v, &sk) in &local_int_kinds {
                        q.set_int_var_kind(ik_v.clone(), sk);
                    }
                    for (ek_v, &esk) in &local_elem_kinds {
                        q.set_elem_int_kind(ek_v.clone(), esk);
                    }
                    for bv in &local_bool_vars {
                        q.declare_bool(bv.clone());
                    }
                    for (fv, fs) in &local_float_sorts {
                        match fs {
                            crate::smt::SmtSort::Float32 => q.declare_f32(fv.clone()),
                            _ => q.declare_f64(fv.clone()),
                        }
                    }
                    for (av, an) in &local_adt_vars {
                        q.declare_adt(av.clone(), an.clone());
                    }
                    for (p, s) in &local_premises {
                        let _ = q.add_premise_expr(p, s);
                    }
                    match q.set_goal_expr(&rewritten, &BTreeMap::new()) {
                        Ok(()) => {
                            if let Some(ce) = q.try_probe_counterexample() {
                                let mut diag = Diagnostic {
                                    code: "E0414".into(),
                                    message: format!("record invariant not satisfied for `{}`", rec.name),
                                    span,
                                    notes: vec!["concrete counterexample found by L0 verifier".into()],
                                    counterexample: ce, counterexample_kind: None,
                                };
                                self.annotate_counterexample_diag(&mut diag, &[&rewritten]);
                                self.acc.diagnostics.push(diag);
                                continue;
                            }
                            match q.solve() {
                                SmtOutcome::Proved => self.push_proof(
                                    ObligationKind::FunctionalContract,
                                    ObligationCategory::Invariant,
                                    ProofTier::L1Smt,
                                    span,
                                    format!("record `{}` invariant", rec.name),
                                ),
                                SmtOutcome::Counterexample(ce) => {
                                    let mut diag = Diagnostic {
                                        code: "E0414".into(),
                                        message: format!("record invariant not satisfied for `{}`", rec.name),
                                        span,
                                        notes: vec!["counterexample found by L1 SMT (Z3)".into()],
                                        counterexample: ce, counterexample_kind: None,
                                    };
                                    self.annotate_counterexample_diag(&mut diag, &[&rewritten]);
                                    self.acc.diagnostics.push(diag);
                                }
                                SmtOutcome::Unknown(msg) => self.acc.diagnostics.push(Diagnostic {
                                    code: "E0415".into(),
                                    message: format!("unproved record invariant for `{}` (Fail-Closed)", rec.name),
                                    span,
                                    notes: vec![msg],
                                    counterexample: BTreeMap::new(), counterexample_kind: None,
                                }),
                            }
                        }
                        Err(err_msg) => self.acc.diagnostics.push(Diagnostic {
                            code: "E0415".into(),
                            message: format!(
                                "cannot statically prove record invariant for `{}` (Fail-Closed)",
                                rec.name
                            ),
                            span,
                            notes: vec![err_msg],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        }),
                    }
                }
            }
        }
    }


}
