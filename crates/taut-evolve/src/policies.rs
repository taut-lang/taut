use super::*;

#[derive(Debug, Clone)]
pub(super) struct ResolvedRetainedField {
    /// Display path (e.g. `"note"`, `"line.note"`, `"pair.2"`).
    pub(super) display_path: String,
    /// Field/tuple-index segments on V2 record (e.g. `["line", "note"]`, `["pair", "2"]`).
    pub(super) segments: Vec<String>,
    /// Stable slot path (e.g. `["slot#1", "slot#2"]`, `["slot#1", ".2"]`).
    pub(super) slot_path: Vec<String>,
    /// Declared V2 type of the leaf field/element.
    pub(super) ty: TypeExpr,
    /// Optional leaf field predicate (`f.predicate`).
    pub(super) predicate: Option<Expr>,
}

#[derive(Debug, Clone)]
pub(super) struct AddedV2Path {
    pub(super) display_path: String,
    pub(super) slot_path: Vec<String>,
    /// True when the path traverses only records/tuples (so `retain(...)` is directly valid);
    /// false when it crosses a conditional `Option`/`Result`/`Enum` variant.
    pub(super) direct_retainable: bool,
}

#[derive(Debug, Clone)]
pub(super) struct ResolvedPathTarget {
    pub(super) slot_path: Vec<String>,
    /// Leaf type when the path ends at a field/element/payload, or `None` when it names a whole enum variant.
    pub(super) ty: Option<TypeExpr>,
    pub(super) predicate: Option<Expr>,
    /// True when the path traverses only records/tuples (no conditional `Option`/`Result`/`Enum` variant).
    pub(super) direct_retainable: bool,
}

#[derive(Debug, Clone, Default)]
pub(super) struct ResolvedFieldPolicies {
    /// Stable slot paths of V1 explicitly allowed to lose data during upgrade/round-trip/reup.
    pub(super) v1_allowed_loss_slot_paths: BTreeSet<Vec<String>>,
    /// Stable slot paths of V2 explicitly allowed to be dropped during downgrade.
    pub(super) v2_allowed_loss_slot_paths: BTreeSet<Vec<String>>,
    /// Stable slot paths of V2 explicitly retained across rollback/reup.
    pub(super) v2_retained_slot_paths: BTreeSet<Vec<String>>,
    /// Retained V2 fields (top-level or nested) whose V2 slot path is not also `allow_loss`.
    pub(super) v2_retained_fields: Vec<ResolvedRetainedField>,
}

pub(super) fn slot_path_covered(slot_path: &[String], allowed: &BTreeSet<Vec<String>>) -> bool {
    for len in 1..=slot_path.len() {
        if allowed.contains(&slot_path[..len]) {
            return true;
        }
    }
    false
}

/// Validates a dotted/indexed policy path against a record schema, supporting:
/// - Record fields (`.field`),
/// - Tuple elements (`.0`, `.1`, ...),
/// - `Option` payload (`.Some`),
/// - `Result` payloads (`.Ok`, `.Err`),
/// - User `Enum` variants (`.Variant`) and their payload fields (`.Variant.field` or `.Variant.0`).
pub(super) fn resolve_record_path(
    rec: &RecordDecl,
    defs: TypeDefs<'_>,
    segments: &[String],
) -> Result<ResolvedPathTarget, String> {
    if segments.is_empty() {
        return Err("empty field path in evolution policy".into());
    }
    let mut seen_slots = BTreeSet::new();
    let mut first_field: Option<&FieldDecl> = None;
    for f in &rec.fields {
        let slot = field_identity_key(f);
        if !seen_slots.insert(slot) {
            return Err(format!(
                "record `{}` has duplicate field identity slot",
                rec.name
            ));
        }
        if f.name == segments[0] {
            first_field = Some(f);
        }
    }
    let Some(first) = first_field else {
        return Err(format!(
            "unknown field `{}` on record `{}`",
            segments[0], rec.name
        ));
    };
    let mut slot_path = vec![field_identity_key(first)];
    let mut cur_ty = first.ty.clone();
    let mut cur_pred = first.predicate.clone();
    let mut direct_retainable = true;

    let mut idx = 1usize;
    while idx < segments.len() {
        let seg = &segments[idx];
        let base = resolve_alias_base(&cur_ty, defs.aliases)?;
        match base {
            TypeExpr::Named { name, args, .. } if name == "Option" && args.len() == 1 => {
                if seg == "None" {
                    slot_path.push("None".into());
                    direct_retainable = false;
                    idx += 1;
                    if idx < segments.len() {
                        return Err(format!(
                            "cannot traverse `.{}` inside zero-payload variant `Option.None`",
                            segments[idx]
                        ));
                    }
                    return Ok(ResolvedPathTarget {
                        slot_path,
                        ty: None,
                        predicate: None,
                        direct_retainable,
                    });
                }
                if seg != "Some" {
                    return Err(format!(
                        "cannot traverse `.{seg}` on `Option` type `{}` (expected `.Some` or `.None`)",
                        cur_ty.display_name()
                    ));
                }
                slot_path.push("Some".into());
                cur_ty = args[0].clone();
                cur_pred = None;
                direct_retainable = false;
                idx += 1;
            }
            TypeExpr::Named { name, args, .. } if name == "Result" && args.len() == 2 => {
                if seg == "Ok" {
                    slot_path.push("Ok".into());
                    cur_ty = args[0].clone();
                } else if seg == "Err" {
                    slot_path.push("Err".into());
                    cur_ty = args[1].clone();
                } else {
                    return Err(format!(
                        "cannot traverse `.{seg}` on `Result` type `{}` (expected `.Ok` or `.Err`)",
                        cur_ty.display_name()
                    ));
                }
                cur_pred = None;
                direct_retainable = false;
                idx += 1;
            }
            TypeExpr::Named { name, args, .. } if args.is_empty() => {
                if let Some(sub_rec) = defs.records.get(name) {
                    let mut sub_slots = BTreeSet::new();
                    let mut next_field: Option<&FieldDecl> = None;
                    for sf in &sub_rec.fields {
                        let s = field_identity_key(sf);
                        if !sub_slots.insert(s) {
                            return Err(format!(
                                "nested record `{}` has duplicate field identity slot",
                                sub_rec.name
                            ));
                        }
                        if sf.name == *seg {
                            next_field = Some(sf);
                        }
                    }
                    let Some(nf) = next_field else {
                        return Err(format!(
                            "nested record `{}` has no field `{seg}`",
                            sub_rec.name
                        ));
                    };
                    slot_path.push(field_identity_key(nf));
                    cur_ty = nf.ty.clone();
                    cur_pred = nf.predicate.clone();
                    idx += 1;
                } else if let Some(ed) = defs.enums.get(name) {
                    let Some(vdecl) = ed.variants.iter().find(|v| v.name == *seg) else {
                        return Err(format!("enum `{}` has no variant `{seg}`", ed.name));
                    };
                    slot_path.push(vdecl.name.clone());
                    direct_retainable = false;
                    idx += 1;
                    if idx == segments.len() {
                        // Policy targets this whole enum variant (e.g. `allow_loss(n.mode.Config)`).
                        return Ok(ResolvedPathTarget {
                            slot_path,
                            ty: None,
                            predicate: None,
                            direct_retainable: false,
                        });
                    }
                    let fseg = &segments[idx];
                    let matched_pf = vdecl.fields.iter().find(|pf| pf.name == *fseg).or_else(|| {
                        fseg.parse::<usize>()
                            .ok()
                            .and_then(|pos| vdecl.fields.get(pos))
                    });
                    let Some(pf) = matched_pf else {
                        return Err(format!(
                            "enum variant `{}.{}` has no payload field `{fseg}`",
                            ed.name, vdecl.name
                        ));
                    };
                    slot_path.push(field_identity_key(pf));
                    cur_ty = pf.ty.clone();
                    cur_pred = pf.predicate.clone();
                    idx += 1;
                } else {
                    return Err(format!(
                        "cannot traverse `.{seg}` on non-composite type `{}`",
                        cur_ty.display_name()
                    ));
                }
            }
            TypeExpr::Tuple(elems, _) => {
                let t_idx: usize = seg.parse().map_err(|_| {
                    format!(
                        "invalid tuple index `.{seg}` on tuple type `{}`",
                        cur_ty.display_name()
                    )
                })?;
                let Some(et) = elems.get(t_idx) else {
                    return Err(format!(
                        "tuple index `.{t_idx}` out of bounds for `{}`",
                        cur_ty.display_name()
                    ));
                };
                slot_path.push(format!(".{t_idx}"));
                cur_ty = et.clone();
                cur_pred = None;
                idx += 1;
            }
            _ => {
                return Err(format!(
                    "cannot traverse `.{seg}` on type `{}`",
                    cur_ty.display_name()
                ));
            }
        }
    }

    Ok(ResolvedPathTarget {
        slot_path,
        ty: Some(cur_ty),
        predicate: cur_pred,
        direct_retainable,
    })
}

/// Checks whether a resolved stable slot path exists in `rec` under `defs`
/// (supporting nested records, tuples, `Option.Some`, `Result.Ok/Err`, and `Enum.Variant(.field)`).
pub(super) fn slot_path_exists_in_record(
    rec: &RecordDecl,
    defs: TypeDefs<'_>,
    slot_path: &[String],
) -> bool {
    let Some(first_slot) = slot_path.first() else {
        return false;
    };
    let f_map = index_fields_by_identity(rec);
    let Some(first) = f_map.get(first_slot) else {
        return false;
    };
    let mut cur_ty = first.ty.clone();
    let mut idx = 1usize;
    while idx < slot_path.len() {
        let seg = &slot_path[idx];
        let Ok(base) = resolve_alias_base(&cur_ty, defs.aliases) else {
            return false;
        };
        match base {
            TypeExpr::Named { name, args, .. } if name == "Option" && args.len() == 1 => {
                if seg == "None" {
                    return idx + 1 == slot_path.len();
                }
                if seg != "Some" {
                    return false;
                }
                cur_ty = args[0].clone();
                idx += 1;
            }
            TypeExpr::Named { name, args, .. } if name == "Result" && args.len() == 2 => {
                if seg == "Ok" {
                    cur_ty = args[0].clone();
                } else if seg == "Err" {
                    cur_ty = args[1].clone();
                } else {
                    return false;
                }
                idx += 1;
            }
            TypeExpr::Named { name, args, .. } if args.is_empty() => {
                if let Some(sub_rec) = defs.records.get(name) {
                    let sub_map = index_fields_by_identity(sub_rec);
                    let Some(sub_f) = sub_map.get(seg) else {
                        return false;
                    };
                    cur_ty = sub_f.ty.clone();
                    idx += 1;
                } else if let Some(ed) = defs.enums.get(name) {
                    let Some(vdecl) = ed.variants.iter().find(|v| v.name == *seg) else {
                        return false;
                    };
                    idx += 1;
                    if idx == slot_path.len() {
                        return true;
                    }
                    let fseg = &slot_path[idx];
                    let Some(pf) = vdecl.fields.iter().find(|pf| field_identity_key(pf) == *fseg)
                    else {
                        return false;
                    };
                    cur_ty = pf.ty.clone();
                    idx += 1;
                } else {
                    return false;
                }
            }
            TypeExpr::Tuple(elems, _) => {
                let Some(idx_str) = seg.strip_prefix('.') else {
                    return false;
                };
                let Ok(t_idx) = idx_str.parse::<usize>() else {
                    return false;
                };
                let Some(et) = elems.get(t_idx) else {
                    return false;
                };
                cur_ty = et.clone();
                idx += 1;
            }
            _ => return false,
        }
    }
    true
}

/// Recursively collects ALL V2-only newly added fields/elements/variants across the entity's
/// schema tree (top-level fields, nested records even when renamed, expanded tuples,
/// `Option`/`Result` payloads, newly added enum variants, and enum variant payload fields)
/// so Law 3a never lets downgrade silently drop nested V2 data.
pub(super) fn collect_added_v2_paths(
    rec1: &RecordDecl,
    v1_defs: TypeDefs<'_>,
    rec2: &RecordDecl,
    v2_defs: TypeDefs<'_>,
) -> Vec<AddedV2Path> {
    let f1_map = index_fields_by_identity(rec1);
    let f2_map = index_fields_by_identity(rec2);
    let mut out = Vec::new();
    let mut visiting = BTreeSet::new();
    for (slot, f2) in &f2_map {
        if let Some(f1) = f1_map.get(slot) {
            collect_added_type_paths(
                &f1.ty,
                v1_defs,
                &f2.ty,
                v2_defs,
                &f2.name,
                &[slot.clone()],
                true,
                &mut out,
                &mut visiting,
            );
        } else {
            out.push(AddedV2Path {
                display_path: f2.name.clone(),
                slot_path: vec![slot.clone()],
                direct_retainable: true,
            });
        }
    }
    out
}

#[allow(clippy::too_many_arguments)]
pub(super) fn collect_added_type_paths(
    ty1: &TypeExpr,
    v1_defs: TypeDefs<'_>,
    ty2: &TypeExpr,
    v2_defs: TypeDefs<'_>,
    display_prefix: &str,
    slot_prefix: &[String],
    direct_retainable: bool,
    out: &mut Vec<AddedV2Path>,
    visiting: &mut BTreeSet<(String, String)>,
) {
    let Ok(b1) = resolve_alias_base(ty1, v1_defs.aliases) else {
        return;
    };
    let Ok(b2) = resolve_alias_base(ty2, v2_defs.aliases) else {
        return;
    };
    match (b1, b2) {
        (TypeExpr::Tuple(a, _), TypeExpr::Tuple(b, _)) => {
            let shared = a.len().min(b.len());
            for idx in 0..shared {
                let mut sp = slot_prefix.to_vec();
                sp.push(format!(".{idx}"));
                collect_added_type_paths(
                    &a[idx],
                    v1_defs,
                    &b[idx],
                    v2_defs,
                    &format!("{display_prefix}.{idx}"),
                    &sp,
                    direct_retainable,
                    out,
                    visiting,
                );
            }
            for idx in shared..b.len() {
                let mut sp = slot_prefix.to_vec();
                sp.push(format!(".{idx}"));
                out.push(AddedV2Path {
                    display_path: format!("{display_prefix}.{idx}"),
                    slot_path: sp,
                    direct_retainable,
                });
            }
        }
        (
            TypeExpr::Named {
                name: n1, args: a1, ..
            },
            TypeExpr::Named {
                name: n2, args: a2, ..
            },
        ) => {
            if n1 == "Option" && n2 == "Option" && a1.len() == 1 && a2.len() == 1 {
                let mut sp = slot_prefix.to_vec();
                sp.push("Some".into());
                collect_added_type_paths(
                    &a1[0],
                    v1_defs,
                    &a2[0],
                    v2_defs,
                    &format!("{display_prefix}.Some"),
                    &sp,
                    false,
                    out,
                    visiting,
                );
                return;
            }
            if n1 == "Result" && n2 == "Result" && a1.len() == 2 && a2.len() == 2 {
                let mut sp_ok = slot_prefix.to_vec();
                sp_ok.push("Ok".into());
                collect_added_type_paths(
                    &a1[0],
                    v1_defs,
                    &a2[0],
                    v2_defs,
                    &format!("{display_prefix}.Ok"),
                    &sp_ok,
                    false,
                    out,
                    visiting,
                );
                let mut sp_err = slot_prefix.to_vec();
                sp_err.push("Err".into());
                collect_added_type_paths(
                    &a1[1],
                    v1_defs,
                    &a2[1],
                    v2_defs,
                    &format!("{display_prefix}.Err"),
                    &sp_err,
                    false,
                    out,
                    visiting,
                );
                return;
            }
            if !a1.is_empty() || !a2.is_empty() {
                return;
            }
            let key = (n1.clone(), n2.clone());
            if !visiting.insert(key.clone()) {
                return;
            }
            if let (Some(r1), Some(r2)) = (v1_defs.records.get(n1), v2_defs.records.get(n2)) {
                let f1_sub = index_fields_by_identity(r1);
                let f2_sub = index_fields_by_identity(r2);
                for (sub_slot, sub_f2) in &f2_sub {
                    let mut sp = slot_prefix.to_vec();
                    sp.push(sub_slot.clone());
                    let dp = format!("{display_prefix}.{}", sub_f2.name);
                    if let Some(sub_f1) = f1_sub.get(sub_slot) {
                        collect_added_type_paths(
                            &sub_f1.ty,
                            v1_defs,
                            &sub_f2.ty,
                            v2_defs,
                            &dp,
                            &sp,
                            direct_retainable,
                            out,
                            visiting,
                        );
                    } else {
                        out.push(AddedV2Path {
                            display_path: dp,
                            slot_path: sp,
                            direct_retainable,
                        });
                    }
                }
            } else if let (Some(e1), Some(e2)) = (v1_defs.enums.get(n1), v2_defs.enums.get(n2)) {
                let v1_map: BTreeMap<&str, _> =
                    e1.variants.iter().map(|v| (v.name.as_str(), v)).collect();
                for v2 in &e2.variants {
                    if let Some(v1) = v1_map.get(v2.name.as_str()) {
                        let vf1_map: BTreeMap<String, &FieldDecl> = v1
                            .fields
                            .iter()
                            .map(|f| (field_identity_key(f), f))
                            .collect();
                        for pf2 in &v2.fields {
                            let sub_slot = field_identity_key(pf2);
                            let mut sp = slot_prefix.to_vec();
                            sp.push(v2.name.clone());
                            sp.push(sub_slot.clone());
                            let dp = format!("{display_prefix}.{}.{}", v2.name, pf2.name);
                            if let Some(pf1) = vf1_map.get(&sub_slot) {
                                collect_added_type_paths(
                                    &pf1.ty, v1_defs, &pf2.ty, v2_defs, &dp, &sp, false, out,
                                    visiting,
                                );
                            } else {
                                out.push(AddedV2Path {
                                    display_path: dp,
                                    slot_path: sp,
                                    direct_retainable: false,
                                });
                            }
                        }
                    } else {
                        // V2 added a brand-new enum variant (e.g. `Mode.Config(Int)`):
                        // require explicit `allow_loss(mode.Config)` so downgrade cannot silently drop it!
                        let mut sp = slot_prefix.to_vec();
                        sp.push(v2.name.clone());
                        out.push(AddedV2Path {
                            display_path: format!("{display_prefix}.{}", v2.name),
                            slot_path: sp,
                            direct_retainable: false,
                        });
                    }
                }
            }
            visiting.remove(&key);
        }
        _ => {}
    }
}

/// Binds `retain(...)` and `allow_loss(...)` clauses to their target schema version and stable
/// field identity slot path so a V2 field's loss permission never accidentally exempts a different
/// V1 slot that happens to share the same field name, and nested V2 fields are tracked accurately.
#[allow(clippy::too_many_arguments)]
pub(super) fn resolve_field_policies(
    rec1: &RecordDecl,
    rec2: &RecordDecl,
    v1_defs: TypeDefs<'_>,
    v2_defs: TypeDefs<'_>,
    up_fn: &FnDecl,
    down_fn: Option<&FnDecl>,
    retain_fields: &[String],
    allow_loss_fields: &[String],
    retain_policies: Option<&[EvolutionFieldPolicy]>,
    allow_loss_policies: Option<&[EvolutionFieldPolicy]>,
) -> Result<ResolvedFieldPolicies, String> {
    // Reject duplicate identity slots up front on both schemas.
    let mut v1_slots: BTreeSet<String> = BTreeSet::new();
    for f in &rec1.fields {
        let slot = field_identity_key(f);
        if !v1_slots.insert(slot.clone()) {
            return Err(format!(
                "V1 record `{}` has duplicate field identity slot `{slot}`",
                rec1.name
            ));
        }
    }
    let mut v2_slots: BTreeSet<String> = BTreeSet::new();
    for f in &rec2.fields {
        let slot = field_identity_key(f);
        if !v2_slots.insert(slot.clone()) {
            return Err(format!(
                "V2 record `{}` has duplicate field identity slot `{slot}`",
                rec2.name
            ));
        }
    }

    let policy_segments = |p: &EvolutionFieldPolicy| -> Vec<String> {
        if !p.path.is_empty() {
            p.path.clone()
        } else {
            p.field.split('.').map(str::to_string).collect()
        }
    };

    let mut out = ResolvedFieldPolicies::default();
    let mut raw_retained: Vec<ResolvedRetainedField> = Vec::new();

    if let Some(r_pols) = retain_policies {
        for p in r_pols {
            if p.method != "down" {
                return Err(format!(
                    "`retain({})` must be declared on `down`, not `{}`",
                    p.field, p.method
                ));
            }
            let Some(down) = down_fn else {
                return Err(format!("`retain({})` requires a `down` function", p.field));
            };
            if let Some(recv) = &p.receiver {
                let expected = down
                    .params
                    .first()
                    .map(|param| param.name.as_str())
                    .unwrap_or("");
                if recv != expected {
                    return Err(format!(
                        "`retain({recv}.{})` receiver `{recv}` does not match `down` V2 parameter `{expected}`",
                        p.field
                    ));
                }
            }
            let segs = policy_segments(p);
            let target = resolve_record_path(rec2, v2_defs, &segs)?;
            if !target.direct_retainable || target.ty.is_none() {
                return Err(format!(
                    "`retain({})` cannot retain a conditional variant path directly; use `allow_loss({})` or retain the enclosing field",
                    p.field, p.field
                ));
            }
            out.v2_retained_slot_paths.insert(target.slot_path.clone());
            raw_retained.push(ResolvedRetainedField {
                display_path: segs.join("."),
                segments: segs,
                slot_path: target.slot_path,
                ty: target.ty.unwrap(),
                predicate: target.predicate,
            });
        }
    } else {
        for rf in retain_fields {
            let segs: Vec<String> = rf.split('.').map(str::to_string).collect();
            let target = resolve_record_path(rec2, v2_defs, &segs)?;
            if !target.direct_retainable || target.ty.is_none() {
                return Err(format!(
                    "`retain({rf})` cannot retain a conditional variant path directly; use `allow_loss({rf})` or retain the enclosing field"
                ));
            }
            out.v2_retained_slot_paths.insert(target.slot_path.clone());
            raw_retained.push(ResolvedRetainedField {
                display_path: segs.join("."),
                segments: segs,
                slot_path: target.slot_path,
                ty: target.ty.unwrap(),
                predicate: target.predicate,
            });
        }
    }

    if let Some(l_pols) = allow_loss_policies {
        for p in l_pols {
            let segs = policy_segments(p);
            match p.method.as_str() {
                "down" => {
                    let Some(down) = down_fn else {
                        return Err(format!(
                            "`allow_loss({})` requires a `down` function",
                            p.field
                        ));
                    };
                    if let Some(recv) = &p.receiver {
                        let expected = down
                            .params
                            .first()
                            .map(|param| param.name.as_str())
                            .unwrap_or("");
                        if recv != expected {
                            return Err(format!(
                                "`allow_loss({recv}.{})` receiver `{recv}` does not match `down` V2 parameter `{expected}`",
                                p.field
                            ));
                        }
                    }
                    let target = resolve_record_path(rec2, v2_defs, &segs)?;
                    out.v2_allowed_loss_slot_paths
                        .insert(target.slot_path.clone());
                    // Only exempt a V1 field/path if the EXACT SAME stable slot path exists in V1!
                    if slot_path_exists_in_record(rec1, v1_defs, &target.slot_path) {
                        out.v1_allowed_loss_slot_paths.insert(target.slot_path);
                    }
                }
                "up" => {
                    if let Some(recv) = &p.receiver {
                        let expected = up_fn
                            .params
                            .first()
                            .map(|param| param.name.as_str())
                            .unwrap_or("");
                        if recv != expected {
                            return Err(format!(
                                "`allow_loss({recv}.{})` receiver `{recv}` does not match `up` V1 parameter `{expected}`",
                                p.field
                            ));
                        }
                    }
                    let target = resolve_record_path(rec1, v1_defs, &segs)?;
                    out.v1_allowed_loss_slot_paths.insert(target.slot_path);
                }
                other => {
                    return Err(format!(
                        "`allow_loss({})` is only valid on `up` or `down`, not `{other}`",
                        p.field
                    ));
                }
            }
        }
    } else {
        for lf in allow_loss_fields {
            let segs: Vec<String> = lf.split('.').map(str::to_string).collect();
            if let Ok(target) = resolve_record_path(rec2, v2_defs, &segs) {
                out.v2_allowed_loss_slot_paths
                    .insert(target.slot_path.clone());
                if slot_path_exists_in_record(rec1, v1_defs, &target.slot_path) {
                    out.v1_allowed_loss_slot_paths.insert(target.slot_path);
                }
            } else if let Ok(target) = resolve_record_path(rec1, v1_defs, &segs) {
                out.v1_allowed_loss_slot_paths.insert(target.slot_path);
            } else {
                return Err(format!(
                    "`allow_loss({})` references unknown field on `{}`/`{}`",
                    lf, rec1.name, rec2.name
                ));
            }
        }
    }

    let mut seen_retained = BTreeSet::new();
    for rf in raw_retained {
        if !slot_path_covered(&rf.slot_path, &out.v2_allowed_loss_slot_paths)
            && seen_retained.insert(rf.slot_path.clone())
        {
            out.v2_retained_fields.push(rf);
        }
    }

    Ok(out)
}

#[derive(Debug, Clone)]
pub(super) struct ReupParamPlan {
    /// Maps each non-allow_loss retained V2 field display path -> parameter index in `reup.params` (>= 1).
    pub(super) retained_param_index: BTreeMap<String, usize>,
    /// Optional parameter index in `reup.params` (>= 1) for the previous archive input.
    pub(super) prev_arch_param_index: Option<usize>,
}

pub(super) struct ValidatedLensSig<'a> {
    pub(super) archive_ty: Option<&'a TypeExpr>,
    pub(super) reup_plan: Option<ReupParamPlan>,
}

/// Canonical two-pass resolver for `reup` parameters, shared identically by signature
/// validation and Law 3b verification so both stages always agree on parameter roles.
pub(super) fn resolve_reup_params(
    reup: &FnDecl,
    rec2: &RecordDecl,
    archive_ty: Option<&TypeExpr>,
    policies: &ResolvedFieldPolicies,
) -> Result<ReupParamPlan, String> {
    let mut remaining_retained: Vec<&ResolvedRetainedField> =
        policies.v2_retained_fields.iter().collect();
    let mut retained_param_index: BTreeMap<String, usize> = BTreeMap::new();
    let mut assigned_params: BTreeSet<usize> = BTreeSet::new();

    let name_matches = |pname: &str, rf: &ResolvedRetainedField| -> bool {
        let flat = rf.display_path.replace('.', "_");
        if pname == rf.display_path
            || pname == format!("retained_{}", rf.display_path)
            || pname == flat
            || pname == format!("retained_{flat}")
        {
            return true;
        }
        if let Some(leaf) = rf.segments.last() {
            if pname == leaf || pname == format!("retained_{leaf}") {
                return true;
            }
        }
        false
    };

    // Pass 1: Bind explicit name matches (`<field>`, `retained_<field>`, `<parent>_<field>`,
    // or unique leaf name) first so they always take precedence over type-based matching.
    for (idx, p) in reup.params.iter().enumerate().skip(1) {
        let matched: Vec<usize> = remaining_retained
            .iter()
            .enumerate()
            .filter(|(_, rf)| name_matches(&p.name, rf))
            .map(|(pos, _)| pos)
            .collect();
        if matched.len() > 1 {
            return Err(format!(
                "reup (`{}`) retained parameter `{}` matches multiple retained fields; disambiguate its name",
                reup.name, p.name
            ));
        }
        if let Some(&pos) = matched.first() {
            let rf = remaining_retained[pos];
            if !types_equal_exact(&rf.ty, &p.ty) {
                return Err(format!(
                    "reup (`{}`) retained parameter `{}`: type `{}` does not match `{}.{}` (`{}`)",
                    reup.name,
                    p.name,
                    p.ty.display_name(),
                    rec2.name,
                    rf.display_path,
                    rf.ty.display_name()
                ));
            }
            retained_param_index.insert(rf.display_path.clone(), idx);
            assigned_params.insert(idx);
            remaining_retained.remove(pos);
        }
    }

    // Pass 2: Resolve remaining parameters against `prev_arch` and any unnamed retained fields.
    // If an unnamed parameter matches BOTH `prev_arch` and an unassigned retained field, reject
    // as ambiguous rather than guessing.
    let mut prev_arch_param_index: Option<usize> = None;
    for (idx, p) in reup.params.iter().enumerate().skip(1) {
        if assigned_params.contains(&idx) {
            continue;
        }
        let matches_arch = prev_arch_param_index.is_none()
            && archive_ty.is_some_and(|at| types_equal_exact(&p.ty, at));
        let matching_retained: Vec<usize> = remaining_retained
            .iter()
            .enumerate()
            .filter(|(_, rf)| types_equal_exact(&rf.ty, &p.ty))
            .map(|(pos, _)| pos)
            .collect();

        if matches_arch && !matching_retained.is_empty() {
            let rf = remaining_retained[matching_retained[0]];
            return Err(format!(
                "reup (`{}`) parameter `{}` is ambiguous between previous archive and retained field `{}`; name retained inputs `retained_<field>`",
                reup.name, p.name, rf.display_path
            ));
        }
        if matches_arch {
            prev_arch_param_index = Some(idx);
            assigned_params.insert(idx);
        } else if matching_retained.len() > 1 {
            return Err(format!(
                "reup (`{}`) parameter `{}` is ambiguous; name it `retained_<field>`",
                reup.name, p.name
            ));
        } else if matching_retained.len() == 1 {
            let pos = matching_retained[0];
            let rf = remaining_retained.remove(pos);
            retained_param_index.insert(rf.display_path.clone(), idx);
            assigned_params.insert(idx);
        } else {
            return Err(format!(
                "reup (`{}`) unexpected parameter `{}` of type `{}`",
                reup.name,
                p.name,
                p.ty.display_name()
            ));
        }
    }

    if let Some(missing) = remaining_retained.first() {
        return Err(format!(
            "reup (`{}`): missing retained input parameter for `{}`",
            reup.name, missing.display_path
        ));
    }

    Ok(ReupParamPlan {
        retained_param_index,
        prev_arch_param_index,
    })
}

#[allow(clippy::too_many_arguments)]
pub(super) fn validate_lens_signatures<'a>(
    rec1: &RecordDecl,
    rec2: &RecordDecl,
    v1_ver: Option<&str>,
    v2_ver: Option<&str>,
    up_fn: &'a FnDecl,
    down_fn: &FnDecl,
    reup_fn: Option<&FnDecl>,
    policies: &ResolvedFieldPolicies,
) -> Result<ValidatedLensSig<'a>, String> {
    for (label, f) in [("up", up_fn), ("down", down_fn)] {
        if !f.type_params.is_empty() || f.is_async {
            return Err(format!(
                "{label} (`{}`): generic or async migration functions are unsupported",
                f.name
            ));
        }
        if f.params.iter().any(|p| p.is_inout) {
            return Err(format!(
                "{label} (`{}`): `inout` parameters are unsupported",
                f.name
            ));
        }
    }

    if up_fn.params.len() != 1 {
        return Err(format!(
            "up (`{}`): expected 1 parameter of type `{}`, found {}",
            up_fn.name,
            rec1.name,
            up_fn.params.len()
        ));
    }
    expect_record_type(
        &up_fn.params[0].ty,
        &rec1.name,
        v1_ver,
        &format!("up (`{}`) parameter `{}`", up_fn.name, up_fn.params[0].name),
    )?;
    let up_ret = up_fn
        .ret_ty
        .as_ref()
        .ok_or_else(|| format!("up (`{}`): missing return type", up_fn.name))?;
    let archive_ty = extract_up_return_types(
        up_ret,
        &rec2.name,
        v2_ver,
        &format!("up (`{}`) return type", up_fn.name),
    )?;

    let expected_down_arity = if archive_ty.is_some() { 2 } else { 1 };
    if down_fn.params.len() != expected_down_arity {
        return Err(format!(
            "down (`{}`): expected {} parameter(s), found {}",
            down_fn.name,
            expected_down_arity,
            down_fn.params.len()
        ));
    }
    expect_record_type(
        &down_fn.params[0].ty,
        &rec2.name,
        v2_ver,
        &format!(
            "down (`{}`) parameter `{}`",
            down_fn.name, down_fn.params[0].name
        ),
    )?;
    if let Some(arch_ty) = archive_ty {
        if !types_equal_exact(&down_fn.params[1].ty, arch_ty) {
            return Err(format!(
                "down (`{}`) archive parameter `{}`: expected `{}`, found `{}`",
                down_fn.name,
                down_fn.params[1].name,
                arch_ty.display_name(),
                down_fn.params[1].ty.display_name()
            ));
        }
    }
    let down_ret = down_fn
        .ret_ty
        .as_ref()
        .ok_or_else(|| format!("down (`{}`): missing return type", down_fn.name))?;
    expect_record_type(
        down_ret,
        &rec1.name,
        v1_ver,
        &format!("down (`{}`) return type", down_fn.name),
    )?;

    let mut reup_plan = None;
    if let Some(reup) = reup_fn {
        if !reup.type_params.is_empty() || reup.is_async {
            return Err(format!(
                "reup (`{}`): generic or async migration functions are unsupported",
                reup.name
            ));
        }
        if reup.params.iter().any(|p| p.is_inout) {
            return Err(format!(
                "reup (`{}`): `inout` parameters are unsupported",
                reup.name
            ));
        }
        if reup.params.is_empty() {
            return Err(format!(
                "reup (`{}`): expected first parameter of type `{}`",
                reup.name, rec1.name
            ));
        }
        expect_record_type(
            &reup.params[0].ty,
            &rec1.name,
            v1_ver,
            &format!("reup (`{}`) parameter `{}`", reup.name, reup.params[0].name),
        )?;
        let reup_ret = reup
            .ret_ty
            .as_ref()
            .ok_or_else(|| format!("reup (`{}`): missing return type", reup.name))?;
        let reup_arch_ty = extract_up_return_types(
            reup_ret,
            &rec2.name,
            v2_ver,
            &format!("reup (`{}`) return type", reup.name),
        )?;
        match (archive_ty, reup_arch_ty) {
            (Some(a), Some(b)) if types_equal_exact(a, b) => {}
            (None, None) => {}
            _ => {
                return Err(format!(
                    "reup (`{}`) archive return type does not match up (`{}`)",
                    reup.name, up_fn.name
                ));
            }
        }
        reup_plan = Some(resolve_reup_params(
            reup,
            rec2,
            archive_ty,
            policies,
        )?);
    }

    Ok(ValidatedLensSig {
        archive_ty,
        reup_plan,
    })
}

