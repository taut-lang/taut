use super::llvm_eval::{
    check_unnamed_addr_binop, check_unnamed_addr_cast, has_balanced_parens_outside_quotes,
    record_llvm_div_rem_definedness,
};
use super::llvm_intrinsics::{
    eval_llvm_sym_handle, eval_llvm_sym_handle_with_taint, eval_llvm_value_expr, norm_width,
    parse_llvm_bv64_bits, parse_llvm_int_bits, validate_llvm_struct_fields_bv64,
};
use super::llvm_ir_parse::{
    LlvmMemState, RET_FLAG_PTRTOINT_ANY, RET_FLAG_UNNAMED_ADDR, canon_llvm_local_sym,
    downgrade_taint_to_derived, find_llvm_at_outside_quotes, find_matching_paren, join_taints,
    parse_llvm_operand, parse_llvm_struct_type, scan_llvm_at_symbol, scan_llvm_quoted_end,
    scan_llvm_token, split_top_level_commas,
};
use super::*;

/// Quote-aware LLVM `phi` incoming pair parser (`[ <val>, %<pred> ], ...`).
/// Skips `"..."`, `%"..."`, and `@"..."` quoted spans so a quoted SSA identifier like
/// `%"x[7, %entry]y"` can NEVER split on internal `[`, `,`, or `]`!
pub(super) fn parse_llvm_phi_incoming_pairs(rest: &str) -> Vec<(&str, &str)> {
    let bytes = rest.as_bytes();
    let n = bytes.len();
    let mut out = Vec::new();
    let mut i = 0usize;
    let mut bracket_depth = 0usize;
    let mut sub_depth = 0usize;
    let mut pair_start = 0usize;
    let mut last_comma: Option<usize> = None;
    while i < n {
        if (bytes[i] == b'%' || bytes[i] == b'@') && i + 1 < n && bytes[i + 1] == b'"' {
            i = scan_llvm_quoted_end(bytes, i + 1);
            continue;
        }
        if bytes[i] == b'"' {
            i = scan_llvm_quoted_end(bytes, i);
            continue;
        }
        match bytes[i] {
            b'[' => {
                if bracket_depth == 0 {
                    pair_start = i + 1;
                    last_comma = None;
                    sub_depth = 0;
                }
                bracket_depth += 1;
            }
            b']' if bracket_depth > 0 => {
                bracket_depth -= 1;
                if bracket_depth == 0
                    && let Some(cpos) = last_comma
                {
                    out.push((rest[pair_start..cpos].trim(), rest[cpos + 1..i].trim()));
                }
            }
            b'(' | b'{' if bracket_depth > 0 => {
                sub_depth += 1;
            }
            b')' | b'}' if bracket_depth > 0 => {
                sub_depth = sub_depth.saturating_sub(1);
            }
            b',' if bracket_depth == 1 && sub_depth == 0 => {
                last_comma = Some(i);
            }
            _ => {}
        }
        i += 1;
    }
    out
}

/// Shared strict `insertvalue { ... } <agg>, <ty> <val>, <idx>` evaluator (used by both
/// `llvm_eval.rs` and `loop_cutpoint.rs`). Inserting `poison` or `undef` leaves field `idx`
/// explicitly ABSENT (undefined) in `mem.agg_fields` so any subsequent `extractvalue` fails closed!
pub(super) fn eval_llvm_insertvalue(
    rest: &str,
    dst: &str,
    regs: &mut BTreeMap<String, BvExpr>,
    mem: &mut LlvmMemState,
) -> Result<bool, String> {
    let Some((struct_fields, after_ty)) = parse_llvm_struct_type(rest) else {
        return Ok(false);
    };
    validate_llvm_struct_fields_bv64(&struct_fields)?;
    let parts = split_top_level_commas(after_ty);
    if parts.len() != 3 {
        return Ok(false);
    }
    let agg_tok = canon_llvm_local_sym(parts[0]);
    let val_tok = parts[1].split_whitespace().last().unwrap_or("");
    let Ok(idx_i) = parts[2].parse::<i64>() else {
        return Ok(false);
    };
    let is_undef_val = val_tok == "undef" || val_tok == "poison";
    let (val_opt, val_flags) = if is_undef_val {
        (None, 0u8)
    } else {
        let (_, after_vty) = scan_llvm_token(parts[1])
            .ok_or_else(|| format!("malformed insertvalue val `{}`", parts[1]))?;
        let (v, f) = eval_llvm_value_expr(after_vty, regs, mem)?;
        (Some(v.simplify()), f)
    };
    let new_aid = mem.alloc_agg_id();
    if agg_tok == "undef" || agg_tok == "poison" {
        // Start with empty aggregate fields.
    } else if agg_tok == "zeroinitializer" {
        for fi in 0..(struct_fields.len() as i64) {
            mem.agg_fields.insert((new_aid, fi), BvExpr::Const(0));
        }
    } else if let Some(old_h) = mem.agg_handles.get(&agg_tok).cloned() {
        match old_h {
            BvExpr::Const(old_aid) => {
                let existing: Vec<(i64, BvExpr, u8, Option<BvExpr>)> = mem
                    .agg_fields
                    .range((old_aid, i64::MIN)..=(old_aid, i64::MAX))
                    .map(|(&(_, k), v)| {
                        (
                            k,
                            v.clone(),
                            mem.agg_field_taints.get(&(old_aid, k)).copied().unwrap_or(0),
                            mem.agg_field_defined.get(&(old_aid, k)).cloned(),
                        )
                    })
                    .collect();
                for (k, v, t, d) in existing {
                    mem.agg_fields.insert((new_aid, k), v);
                    if t != 0 {
                        mem.agg_field_taints.insert((new_aid, k), t);
                    }
                    if let Some(dp) = d {
                        mem.agg_field_defined.insert((new_aid, k), dp);
                    }
                }
            }
            ref sym_h => {
                for fi in 0..(struct_fields.len() as i64) {
                    if fi == idx_i {
                        continue;
                    }
                    if let Some((fv, ft)) = eval_llvm_sym_handle_with_taint(sym_h, &|aid| {
                        mem.agg_fields.get(&(aid, fi)).cloned().map(|v| {
                            let t = mem.agg_field_taints.get(&(aid, fi)).copied().unwrap_or(0);
                            (v, t)
                        })
                    }) {
                        mem.agg_fields.insert((new_aid, fi), fv);
                        if ft != 0 {
                            mem.agg_field_taints.insert((new_aid, fi), ft);
                        }
                    }
                }
            }
        }
    } else {
        return Err(format!(
            "{}unresolved aggregate operand `{}` in insertvalue (fail closed)",
            TV_HARD_FAIL_PREFIX, agg_tok
        ));
    }
    if let Some(val) = val_opt {
        mem.agg_fields.insert((new_aid, idx_i), val);
        if val_flags != 0 {
            mem.agg_field_taints.insert((new_aid, idx_i), val_flags);
        } else {
            mem.agg_field_taints.remove(&(new_aid, idx_i));
        }
        mem.agg_field_defined.remove(&(new_aid, idx_i));
    } else {
        // Explicitly clear field `idx_i` when inserting `poison`/`undef` — NEVER fabricate `0`!
        mem.agg_fields.remove(&(new_aid, idx_i));
        mem.agg_field_taints.remove(&(new_aid, idx_i));
        mem.agg_field_defined.remove(&(new_aid, idx_i));
    }
    mem.agg_handles.insert(dst.to_string(), BvExpr::Const(new_aid));
    mem.set_reg_taint(dst, 0);
    regs.remove(dst);
    Ok(true)
}

/// Shared strict `extractvalue { ... } <agg>, <idx>` evaluator (used by both `llvm_eval.rs` and
/// `loop_cutpoint.rs`): resolves strictly across ALL reachable arms, failing closed on missing or
/// poison/undef fields!
pub(super) fn eval_llvm_extractvalue(
    rest: &str,
    dst: &str,
    regs: &mut BTreeMap<String, BvExpr>,
    mem: &mut LlvmMemState,
) -> Result<bool, String> {
    let Some((struct_fields, after_ty)) = parse_llvm_struct_type(rest) else {
        return Ok(false);
    };
    validate_llvm_struct_fields_bv64(&struct_fields)?;
    let Some((agg_part, idx_part)) = after_ty.split_once(',') else {
        return Ok(false);
    };
    let Ok(idx_i) = idx_part.trim().parse::<i64>() else {
        return Ok(false);
    };
    let agg_tok = canon_llvm_local_sym(agg_part);
    if let Some(agg_h) = mem.agg_handles.get(&agg_tok).cloned()
        && let Some((ev, mut flags)) = eval_llvm_sym_handle_with_taint(&agg_h, &|aid| {
            mem.agg_fields.get(&(aid, idx_i)).cloned().map(|v| {
                let t = mem.agg_field_taints.get(&(aid, idx_i)).copied().unwrap_or(0);
                (v, t)
            })
        })
    {
        if mem.expr_mentions_unnamed_addr(&ev) {
            flags |= RET_FLAG_UNNAMED_ADDR;
        }
        mem.set_reg_taint(dst, flags);
        regs.insert(dst.to_string(), ev);
        return Ok(true);
    }
    Err(format!(
        "{}unresolved aggregate extractvalue `{}` field {}",
        TV_HARD_FAIL_PREFIX, agg_tok, idx_i
    ))
}

fn resolve_agg_operand(
    tok: &str,
    struct_fields: &[String],
    mem: &mut LlvmMemState,
) -> Result<BvExpr, String> {
    let t = canon_llvm_local_sym(tok);
    if t == "undef" || t == "poison" {
        let aid = mem.alloc_agg_id();
        return Ok(BvExpr::Const(aid));
    }
    if t == "zeroinitializer" {
        let aid = mem.alloc_agg_id();
        for fi in 0..(struct_fields.len() as i64) {
            mem.agg_fields.insert((aid, fi), BvExpr::Const(0));
        }
        return Ok(BvExpr::Const(aid));
    }
    mem.agg_handles.get(&t).cloned().ok_or_else(|| {
        format!(
            "{}select on unknown aggregate `{}`",
            TV_HARD_FAIL_PREFIX, t
        )
    })
}

/// Shared `select` evaluator handling BOTH `{ ... }` aggregates and scalar values (used by both
/// `llvm_eval.rs` and `loop_cutpoint.rs`).
pub(super) fn eval_llvm_select(
    rest: &str,
    dst: &str,
    regs: &mut BTreeMap<String, BvExpr>,
    mem: &mut LlvmMemState,
) -> Result<bool, String> {
    let Some((cond_part, after_cond)) = rest.split_once(',') else {
        return Ok(false);
    };
    let cond_tok = cond_part.split_whitespace().last().unwrap_or("");
    let c = parse_llvm_operand(cond_tok, regs)?.simplify();
    let cond_flags = mem.operand_taints(cond_tok, &c);
    if (cond_flags & RET_FLAG_UNNAMED_ADDR) != 0 {
        return Err(format!(
            "{}branching (`select`) on `unnamed_addr` global address `{}` is unspecified in LLVM (fail closed)",
            TV_HARD_FAIL_PREFIX, cond_tok
        ));
    }
    if (cond_flags & RET_FLAG_PTRTOINT_ANY) != 0 {
        return Err(format!(
            "{}address-dependent `select` condition on synthetic `ptrtoint` value `{}` (fail closed)",
            TV_HARD_FAIL_PREFIX, cond_tok
        ));
    }
    if let Some((t_fields, after_t_ty)) = parse_llvm_struct_type(after_cond)
        && let Some((t_tok, after_t)) = after_t_ty.split_once(',')
        && let Some((e_fields, e_tok)) = parse_llvm_struct_type(after_t)
    {
        validate_llvm_struct_fields_bv64(&t_fields)?;
        validate_llvm_struct_fields_bv64(&e_fields)?;
        let chosen = if let BvExpr::Const(cv) = c {
            if cv != 0 {
                resolve_agg_operand(t_tok, &t_fields, mem)?
            } else {
                resolve_agg_operand(e_tok, &e_fields, mem)?
            }
        } else {
            let t = resolve_agg_operand(t_tok, &t_fields, mem)?;
            let e = resolve_agg_operand(e_tok, &e_fields, mem)?;
            BvExpr::Ite(Box::new(c), Box::new(t), Box::new(e))
        };
        mem.agg_handles.insert(dst.to_string(), chosen);
        mem.set_reg_taint(dst, 0);
        regs.remove(dst);
        return Ok(true);
    }
    let parts = split_top_level_commas(rest);
    if parts.len() == 3 {
        if let Some((ty_tok, _)) = scan_llvm_token(parts[1])
            && parse_llvm_int_bits(ty_tok).is_some()
        {
            let _ = parse_llvm_bv64_bits(ty_tok)?;
        }
        let (_, after_t_ty) = scan_llvm_token(parts[1])
            .ok_or_else(|| format!("malformed select true arm `{}`", parts[1]))?;
        let (_, after_e_ty) = scan_llvm_token(parts[2])
            .ok_or_else(|| format!("malformed select false arm `{}`", parts[2]))?;
        let (chosen, flags) = if let BvExpr::Const(cv) = c {
            if cv != 0 {
                let (tv, tf) = eval_llvm_value_expr(after_t_ty, regs, mem)?;
                (tv.simplify(), tf)
            } else {
                let (ev, ef) = eval_llvm_value_expr(after_e_ty, regs, mem)?;
                (ev.simplify(), ef)
            }
        } else {
            let (t, tf) = eval_llvm_value_expr(after_t_ty, regs, mem)?;
            let (e, ef) = eval_llvm_value_expr(after_e_ty, regs, mem)?;
            let jf = join_taints(tf, &t, ef, &e);
            (BvExpr::Ite(Box::new(c), Box::new(t), Box::new(e)).simplify(), jf)
        };
        mem.set_reg_taint(dst, flags);
        regs.insert(dst.to_string(), chosen);
        return Ok(true);
    }
    Ok(false)
}

/// Extracts the pointer operand token from `ptr %slot[, align 8]` cleanly without retaining
/// trailing commas or splitting quoted `%"..."` / `@"..."` names, and strictly rejects compound
/// pointer constant expressions (`ptr getelementptr (...)`, `ptr inttoptr (...)`, `ptr null`)
/// fail-closed so memory updates/invalidations can NEVER target a fictitious base!
pub(super) fn extract_llvm_ptr_operand<'a>(ptr_part: &'a str, line: &str) -> Result<&'a str, String> {
    let head = split_top_level_commas(ptr_part)
        .into_iter()
        .next()
        .unwrap_or("")
        .trim();
    let (ty_tok, after_ty) =
        scan_llvm_token(head).ok_or_else(|| format!("malformed ptr operand in `{}`", line))?;
    if ty_tok != "ptr" {
        return Err(format!(
            "{}expected `ptr` operand in `{}` (fail closed)",
            TV_HARD_FAIL_PREFIX, line
        ));
    }
    let (ptr_tok, trailing) =
        scan_llvm_token(after_ty).ok_or_else(|| format!("malformed ptr operand in `{}`", line))?;
    if !trailing.trim().is_empty() {
        return Err(format!(
            "{}unsupported compound pointer expression `{}` in `{}` (fail closed)",
            TV_HARD_FAIL_PREFIX,
            after_ty.trim(),
            line
        ));
    }
    if ptr_tok == "poison" || ptr_tok == "undef" {
        return Err(format!(
            "{}reachable LLVM memory access through `ptr {}` (fail closed)",
            TV_HARD_FAIL_PREFIX, ptr_tok
        ));
    }
    if !(ptr_tok.starts_with('%') || ptr_tok.starts_with('@')) {
        return Err(format!(
            "{}unsupported non-register/global pointer operand `{}` in `{}` (fail closed)",
            TV_HARD_FAIL_PREFIX, ptr_tok, line
        ));
    }
    Ok(ptr_tok)
}

/// Shared aggregate `store { ... } %agg, ptr %slot[, align N]` evaluator.
/// Conservatively invalidates BOTH all scalar slots AND all prior aggregate handles for `base`
/// before inserting the new aggregate handle at `(base, off)` so overlapping aggregate writes
/// (e.g. storing `{ i64 }` at offset 1 over `{ i64, i64 }` at offset 0) NEVER leave stale handles!
pub(super) fn eval_llvm_agg_store(
    rest: &str,
    line: &str,
    mem: &mut LlvmMemState,
) -> Result<bool, String> {
    let Some((fields, after_ty)) = parse_llvm_struct_type(rest) else {
        return Ok(false);
    };
    validate_llvm_struct_fields_bv64(&fields)?;
    let Some((val_part, ptr_part)) = after_ty.split_once(',') else {
        return Ok(false);
    };
    let val_tok = val_part.trim();
    let ptr_tok = extract_llvm_ptr_operand(ptr_part, line)?;
    let (base, off) = mem.resolve_ptr(ptr_tok);
    let key = LlvmMemState::slot_key(&base, off);
    let agg_h = resolve_agg_operand(val_tok, &fields, mem)?;
    mem.invalidate_scalar_slots_for_base(&base);
    mem.invalidate_agg_slots_for_base(&base);
    mem.agg_slot_handles.insert(key, agg_h);
    Ok(true)
}

/// Shared aggregate `load { ... }, ptr %slot[, align N]` evaluator.
pub(super) fn eval_llvm_agg_load(
    rest: &str,
    line: &str,
    dst: &str,
    regs: &mut BTreeMap<String, BvExpr>,
    mem: &mut LlvmMemState,
) -> Result<bool, String> {
    let Some((fields, after_ty)) = parse_llvm_struct_type(rest) else {
        return Ok(false);
    };
    validate_llvm_struct_fields_bv64(&fields)?;
    let Some(ptr_part) = after_ty.strip_prefix(',').map(str::trim) else {
        return Ok(false);
    };
    let ptr_tok = extract_llvm_ptr_operand(ptr_part, line)?;
    let (base, off) = mem.resolve_ptr(ptr_tok);
    let key = LlvmMemState::slot_key(&base, off);
    let agg_h = mem
        .agg_slot_handles
        .get(&key)
        .cloned()
        .ok_or_else(|| {
            format!(
                "{}load of aggregate from uninitialized or scalar-clobbered/overwritten slot `{}`",
                TV_HARD_FAIL_PREFIX, ptr_tok
            )
        })?;
    mem.agg_handles.insert(dst.to_string(), agg_h);
    mem.set_reg_taint(dst, 0);
    regs.remove(dst);
    Ok(true)
}

/// Parses a fixed-width integer LLVM vector type `<N x iB>` (`1 <= N <= 16`, `1 <= B <= 64`,
/// never scalable `<vscale x ...>`), returning `Ok(Some((lanes, bits, remainder)))`.
fn parse_llvm_vec_type(s: &str) -> Result<Option<(usize, u8, &str)>, String> {
    let s = s.trim_start();
    let Some(rest) = s.strip_prefix('<') else {
        return Ok(None);
    };
    let Some(close) = rest.find('>') else {
        return Ok(None);
    };
    let inner = rest[..close].trim();
    let Some((lhs, rhs)) = inner.split_once(" x ") else {
        return Ok(None);
    };
    let lhs_t = lhs.trim();
    let rhs_t = rhs.trim();
    if lhs_t.starts_with("vscale") {
        return Err(format!(
            "{}scalable LLVM vector type `<{}>` unsupported (fail closed)",
            TV_HARD_FAIL_PREFIX, inner
        ));
    }
    let Ok(lanes) = lhs_t.parse::<usize>() else {
        return Ok(None);
    };
    if lanes == 0 || lanes > 16 {
        return Err(format!(
            "{}LLVM vector width {} outside supported range 1..=16 (fail closed)",
            TV_HARD_FAIL_PREFIX, lanes
        ));
    }
    if parse_llvm_int_bits(rhs_t).is_none() {
        return Ok(None);
    }
    let bits = parse_llvm_bv64_bits(rhs_t)?;
    Ok(Some((lanes, bits, &rest[close + 1..])))
}

/// Per-lane vector representation: `(value, taint_flags, defined_pred)`.
/// `None` denotes an unconditionally `poison`/`undef` lane; `defined_pred` (`Const(1)` when
/// unconditionally defined) carries lazy poison obligations (`nsw`/`nuw`/`exact`/`disjoint`)
/// discharged strictly when a lane is consumed (`extractelement` / `vector.reduce` / `div`!).
type VecLane = Option<(BvExpr, u8, BvExpr)>;

/// Resolves an LLVM fixed-width integer vector operand into `lanes` `VecLane` entries.
fn resolve_llvm_vec_lanes(
    raw: &str,
    lanes: usize,
    bits: u8,
    regs: &BTreeMap<String, BvExpr>,
    mem: &mut LlvmMemState,
) -> Result<Vec<VecLane>, String> {
    let mut tok = raw.trim();
    while let Some(after) = tok.strip_prefix("noundef ") {
        tok = after.trim_start();
    }
    if tok == "poison" || tok == "undef" {
        return Ok(vec![None; lanes]);
    }
    if tok == "zeroinitializer" {
        return Ok(vec![Some((BvExpr::Const(0), 0, BvExpr::Const(1))); lanes]);
    }
    if let Some(after_splat) = tok.strip_prefix("splat")
        && let Some(inner) = after_splat
            .trim_start()
            .strip_prefix('(')
            .and_then(|s| s.strip_suffix(')'))
    {
        let Some((ty_tok, val_part)) = scan_llvm_token(inner) else {
            return Err(format!("{}malformed LLVM splat `{}`", TV_HARD_FAIL_PREFIX, tok));
        };
        if parse_llvm_bv64_bits(ty_tok)? != bits {
            return Err(format!(
                "{}mismatched element type `{}` in `splat` (expected i{})",
                TV_HARD_FAIL_PREFIX, ty_tok, bits
            ));
        }
        let vt = val_part.trim();
        if vt == "poison" || vt == "undef" {
            return Ok(vec![None; lanes]);
        }
        let (v, flags) = eval_llvm_value_expr(vt, regs, mem)?;
        let nv = norm_width(v, bits, false);
        let nf = if bits < 64 { downgrade_taint_to_derived(flags) } else { flags };
        return Ok(vec![Some((nv, nf, BvExpr::Const(1))); lanes]);
    }
    if let Some(inner) = tok.strip_prefix('<').and_then(|s| s.strip_suffix('>')) {
        let elems = split_top_level_commas(inner);
        if elems.len() != lanes {
            return Err(format!(
                "{}vector literal lane count mismatch: expected {}, got {}",
                TV_HARD_FAIL_PREFIX,
                lanes,
                elems.len()
            ));
        }
        let mut out = Vec::with_capacity(lanes);
        for el in elems {
            let Some((ty_tok, val_part)) = scan_llvm_token(el) else {
                return Err(format!("{}malformed vector element `{}`", TV_HARD_FAIL_PREFIX, el));
            };
            if parse_llvm_bv64_bits(ty_tok)? != bits {
                return Err(format!(
                    "{}mismatched vector element type `{}` (expected i{})",
                    TV_HARD_FAIL_PREFIX, ty_tok, bits
                ));
            }
            let vt = val_part.trim();
            if vt == "poison" || vt == "undef" {
                out.push(None);
            } else {
                let (v, flags) = eval_llvm_value_expr(vt, regs, mem)?;
                let nf = if bits < 64 { downgrade_taint_to_derived(flags) } else { flags };
                out.push(Some((norm_width(v, bits, false), nf, BvExpr::Const(1))));
            }
        }
        return Ok(out);
    }
    if tok.starts_with('%') {
        let canon = canon_llvm_local_sym(tok);
        let agg_h = mem.agg_handles.get(&canon).cloned().ok_or_else(|| {
            format!("{}unresolved vector register `{}` (fail closed)", TV_HARD_FAIL_PREFIX, tok)
        })?;
        let mut out = Vec::with_capacity(lanes);
        for k in 0..lanes {
            let lane_v = eval_llvm_sym_handle_with_taint(&agg_h, &|aid| {
                mem.agg_fields.get(&(aid, k as i64)).cloned().map(|v| {
                    let t = mem.agg_field_taints.get(&(aid, k as i64)).copied().unwrap_or(0);
                    (v, t)
                })
            });
            if let Some((v, mut flags)) = lane_v {
                if mem.expr_mentions_unnamed_addr(&v) {
                    flags |= RET_FLAG_UNNAMED_ADDR;
                }
                let def_p = eval_llvm_sym_handle(&agg_h, &|aid| {
                    Some(
                        mem.agg_field_defined
                            .get(&(aid, k as i64))
                            .cloned()
                            .unwrap_or(BvExpr::Const(1)),
                    )
                })
                .unwrap_or(BvExpr::Const(1));
                out.push(Some((v, flags, def_p)));
            } else {
                out.push(None);
            }
        }
        return Ok(out);
    }
    Err(format!(
        "{}unsupported LLVM vector operand `{}` (fail closed)",
        TV_HARD_FAIL_PREFIX, tok
    ))
}

fn store_vec_lanes(
    dst: &str,
    lane_vals: Vec<VecLane>,
    regs: &mut BTreeMap<String, BvExpr>,
    mem: &mut LlvmMemState,
) {
    let aid = mem.alloc_agg_id();
    for (k, entry) in lane_vals.into_iter().enumerate() {
        if let Some((v, flags, def_p)) = entry {
            mem.agg_fields.insert((aid, k as i64), v);
            if flags != 0 {
                mem.agg_field_taints.insert((aid, k as i64), flags);
            }
            let dp = def_p.simplify();
            if dp != BvExpr::Const(1) {
                mem.agg_field_defined.insert((aid, k as i64), dp);
            }
        }
    }
    mem.agg_handles.insert(dst.to_string(), BvExpr::Const(aid));
    mem.set_reg_taint(dst, 0);
    regs.remove(dst);
}

fn parse_const_vec_lane_index(
    idx_part: &str,
    lanes: usize,
    regs: &BTreeMap<String, BvExpr>,
    op_name: &str,
) -> Result<usize, String> {
    let Some((idx_ty, after_idx_ty)) = scan_llvm_token(idx_part) else {
        return Err(format!("{}malformed `{}` index `{}`", TV_HARD_FAIL_PREFIX, op_name, idx_part));
    };
    let _ = parse_llvm_bv64_bits(idx_ty)?;
    let it = after_idx_ty.trim();
    if it == "poison" || it == "undef" {
        return Err(format!(
            "{}poison/undef lane index in `{}` (fail closed)",
            TV_HARD_FAIL_PREFIX, op_name
        ));
    }
    let iv = parse_llvm_operand(it, regs)?.simplify();
    let BvExpr::Const(k) = iv else {
        return Err(format!("symbolic lane index in `{}` outside TV subset", op_name));
    };
    if k < 0 || (k as usize) >= lanes {
        return Err(format!(
            "{}out-of-bounds lane index {} for <{} x ...> in `{}` (fail closed)",
            TV_HARD_FAIL_PREFIX, k, lanes, op_name
        ));
    }
    Ok(k as usize)
}

/// Evaluates fixed-width LLVM integer vector instructions produced by `-O2` SLP vectorization:
/// `insertelement`, `extractelement`, `shufflevector`, lane-wise integer binary ops, and
/// `@llvm.vector.reduce.{add,mul,and,or,xor}.v<N>i<B>`. Poison/undef lanes are tracked
/// explicitly per lane and ALWAYS fail closed if read or divided by!
pub(super) fn try_eval_llvm_vec_inst(
    rhs: &str,
    dst: &str,
    regs: &mut BTreeMap<String, BvExpr>,
    mem: &mut LlvmMemState,
    path_cond: &BvExpr,
    emitted_assume_checks: &mut Vec<BvExpr>,
) -> Result<bool, String> {
    if let Some(rest) = rhs.strip_prefix("insertelement ")
        && let Some((lanes, bits, after_vty)) = parse_llvm_vec_type(rest)?
    {
        let parts = split_top_level_commas(after_vty);
        if parts.len() != 3 {
            return Err(format!("{}malformed `insertelement`: `{}`", TV_HARD_FAIL_PREFIX, rhs));
        }
        let mut vec_lanes = resolve_llvm_vec_lanes(parts[0], lanes, bits, regs, mem)?;
        let Some((val_ty, after_val_ty)) = scan_llvm_token(parts[1]) else {
            return Err(format!("{}malformed `insertelement` value: `{}`", TV_HARD_FAIL_PREFIX, rhs));
        };
        if parse_llvm_bv64_bits(val_ty)? != bits {
            return Err(format!(
                "{}mismatched `insertelement` value type `{}` (expected i{})",
                TV_HARD_FAIL_PREFIX, val_ty, bits
            ));
        }
        let lane_idx = parse_const_vec_lane_index(parts[2], lanes, regs, "insertelement")?;
        let vt = after_val_ty.trim();
        vec_lanes[lane_idx] = if vt == "poison" || vt == "undef" {
            None
        } else {
            let (v, flags) = eval_llvm_value_expr(vt, regs, mem)?;
            let nf = if bits < 64 { downgrade_taint_to_derived(flags) } else { flags };
            Some((norm_width(v, bits, false), nf, BvExpr::Const(1)))
        };
        store_vec_lanes(dst, vec_lanes, regs, mem);
        return Ok(true);
    }

    if let Some(rest) = rhs.strip_prefix("extractelement ")
        && let Some((lanes, bits, after_vty)) = parse_llvm_vec_type(rest)?
    {
        let parts = split_top_level_commas(after_vty);
        if parts.len() != 2 {
            return Err(format!("{}malformed `extractelement`: `{}`", TV_HARD_FAIL_PREFIX, rhs));
        }
        let vec_lanes = resolve_llvm_vec_lanes(parts[0], lanes, bits, regs, mem)?;
        let lane_idx = parse_const_vec_lane_index(parts[1], lanes, regs, "extractelement")?;
        let (v, flags, def_p) = vec_lanes[lane_idx].clone().ok_or_else(|| {
            format!(
                "{}extractelement reads poison/undef lane {} (fail closed)",
                TV_HARD_FAIL_PREFIX, lane_idx
            )
        })?;
        let obl = BvExpr::Ite(
            Box::new(path_cond.clone()),
            Box::new(def_p),
            Box::new(BvExpr::Const(1)),
        )
        .simplify();
        if obl != BvExpr::Const(1) && !emitted_assume_checks.contains(&obl) {
            emitted_assume_checks.push(obl);
        }
        mem.set_reg_taint(dst, flags);
        regs.insert(dst.to_string(), v);
        return Ok(true);
    }

    if let Some(rest) = rhs.strip_prefix("shufflevector ")
        && let Some((lanes, bits, after_vty1)) = parse_llvm_vec_type(rest)?
    {
        let parts = split_top_level_commas(after_vty1);
        if parts.len() != 3 {
            return Err(format!("{}malformed `shufflevector`: `{}`", TV_HARD_FAIL_PREFIX, rhs));
        }
        let v1 = resolve_llvm_vec_lanes(parts[0], lanes, bits, regs, mem)?;
        let Some((lanes2, bits2, after_vty2)) = parse_llvm_vec_type(parts[1])? else {
            return Err(format!("{}malformed `shufflevector` 2nd operand: `{}`", TV_HARD_FAIL_PREFIX, rhs));
        };
        if lanes2 != lanes || bits2 != bits {
            return Err(format!("{}mismatched `shufflevector` input vector types", TV_HARD_FAIL_PREFIX));
        }
        let v2 = resolve_llvm_vec_lanes(after_vty2, lanes, bits, regs, mem)?;
        let Some((out_lanes, mask_bits, after_mty)) = parse_llvm_vec_type(parts[2])? else {
            return Err(format!("{}malformed `shufflevector` mask: `{}`", TV_HARD_FAIL_PREFIX, rhs));
        };
        if mask_bits != 32 {
            return Err(format!("{}expected i32 `shufflevector` mask, got i{}", TV_HARD_FAIL_PREFIX, mask_bits));
        }
        let mask_lanes = resolve_llvm_vec_lanes(after_mty, out_lanes, 32, regs, mem)?;
        let mut out = Vec::with_capacity(out_lanes);
        for m in mask_lanes {
            match m {
                None => out.push(None),
                Some((BvExpr::Const(k), _, _)) if k >= 0 && (k as usize) < 2 * lanes => {
                    let ku = k as usize;
                    out.push(if ku < lanes { v1[ku].clone() } else { v2[ku - lanes].clone() });
                }
                _ => {
                    return Err(format!(
                        "{}invalid/out-of-bounds `shufflevector` mask lane (fail closed)",
                        TV_HARD_FAIL_PREFIX
                    ));
                }
            }
        }
        store_vec_lanes(dst, out, regs, mem);
        return Ok(true);
    }

    // Vector reduction intrinsics: `call iB @llvm.vector.reduce.{add,mul,and,or,xor}.v<N>i<B>(<N x iB> %v)`
    let after_call = rhs
        .strip_prefix("tail call ")
        .or_else(|| rhs.strip_prefix("musttail call "))
        .or_else(|| rhs.strip_prefix("notail call "))
        .or_else(|| rhs.strip_prefix("call "));
    if let Some(ac) = after_call
        && let Some(at_pos) = find_llvm_at_outside_quotes(ac)
        && has_balanced_parens_outside_quotes(&ac[..at_pos])
        && let Some((end_pos, sym)) = scan_llvm_at_symbol(ac, at_pos)
        && let Some(red_rest) = sym.strip_prefix("llvm.vector.reduce.")
    {
        let Some((red_op, suffix)) = red_rest.split_once(".v") else {
            return Err(format!("{}unsupported vector reduction `@{}`", TV_HARD_FAIL_PREFIX, sym));
        };
        let smt_op = match red_op {
            "add" => "bvadd",
            "mul" => "bvmul",
            "and" => "bvand",
            "or" => "bvor",
            "xor" => "bvxor",
            other => {
                return Err(format!(
                    "{}unsupported vector reduction op `{}` in `@{}`",
                    TV_HARD_FAIL_PREFIX, other, sym
                ));
            }
        };
        let Some((lanes_s, bits_s)) = suffix.split_once('i') else {
            return Err(format!("{}malformed vector reduction suffix `@{}`", TV_HARD_FAIL_PREFIX, sym));
        };
        let lanes = lanes_s.parse::<usize>().map_err(|_| {
            format!("{}bad lane count in `@{}`", TV_HARD_FAIL_PREFIX, sym)
        })?;
        let bits = parse_llvm_bv64_bits(&format!("i{}", bits_s))?;
        let ret_ty_tok = ac[..at_pos].split_whitespace().last().unwrap_or("");
        if parse_llvm_bv64_bits(ret_ty_tok)? != bits {
            return Err(format!(
                "{}vector reduction return type `{}` != i{}",
                TV_HARD_FAIL_PREFIX, ret_ty_tok, bits
            ));
        }
        let call_tail = ac[end_pos..].trim_start();
        if !call_tail.starts_with('(') {
            return Err(format!("{}malformed vector reduction call `{}`", TV_HARD_FAIL_PREFIX, rhs));
        }
        let lp = 0usize;
        let Some(rp) = find_matching_paren(call_tail, lp) else {
            return Err(format!("{}unclosed vector reduction call `{}`", TV_HARD_FAIL_PREFIX, rhs));
        };
        let arg_inner = call_tail[lp + 1..rp].trim();
        if split_top_level_commas(arg_inner).len() != 1 {
            return Err(format!("{}unexpected arity in vector reduction `{}`", TV_HARD_FAIL_PREFIX, rhs));
        }
        let Some((arg_lanes, arg_bits, arg_val)) = parse_llvm_vec_type(arg_inner)? else {
            return Err(format!("{}malformed vector reduction arg `{}`", TV_HARD_FAIL_PREFIX, arg_inner));
        };
        if arg_lanes != lanes || arg_bits != bits {
            return Err(format!(
                "{}vector reduction arg `<{} x i{}>` != `@{}`",
                TV_HARD_FAIL_PREFIX, arg_lanes, arg_bits, sym
            ));
        }
        let vec_lanes = resolve_llvm_vec_lanes(arg_val, lanes, bits, regs, mem)?;
        let mut acc: Option<BvExpr> = None;
        let mut acc_flags: u8 = 0;
        for (k, lane) in vec_lanes.into_iter().enumerate() {
            let (lv, lflags, def_p) = lane.ok_or_else(|| {
                format!(
                    "{}vector reduction `@{}` reads poison/undef lane {} (fail closed)",
                    TV_HARD_FAIL_PREFIX, sym, k
                )
            })?;
            if (lflags & RET_FLAG_UNNAMED_ADDR) != 0 {
                check_unnamed_addr_cast("", &lv, mem)?;
                return Err(format!(
                    "{}vector reduction `@{}` on `unnamed_addr` global address is unspecified in LLVM (fail closed)",
                    TV_HARD_FAIL_PREFIX, sym
                ));
            }
            let obl = BvExpr::Ite(
                Box::new(path_cond.clone()),
                Box::new(def_p),
                Box::new(BvExpr::Const(1)),
            )
            .simplify();
            if obl != BvExpr::Const(1) && !emitted_assume_checks.contains(&obl) {
                emitted_assume_checks.push(obl);
            }
            acc_flags |= downgrade_taint_to_derived(lflags);
            acc = Some(match acc {
                None => norm_width(lv, bits, false),
                Some(prev) => norm_width(
                    BvExpr::Bin(smt_op, Box::new(prev), Box::new(lv)),
                    bits,
                    false,
                ),
            });
        }
        let res = acc.ok_or_else(|| format!("{}empty vector reduction `@{}`", TV_HARD_FAIL_PREFIX, sym))?;
        mem.set_reg_taint(dst, acc_flags);
        regs.insert(dst.to_string(), res);
        return Ok(true);
    }

    // Lane-wise integer vector binary ops: `<op> [nsw|nuw|exact|disjoint]* <N x iB> <lhs>, <rhs>`
    let Some((op_tok, mut rem)) = scan_llvm_token(rhs) else {
        return Ok(false);
    };
    let smt_op = match op_tok {
        "add" => "bvadd",
        "sub" => "bvsub",
        "mul" => "bvmul",
        "sdiv" => "bvsdiv",
        "udiv" => "bvudiv",
        "srem" => "bvsrem",
        "urem" => "bvurem",
        "and" => "bvand",
        "or" => "bvor",
        "xor" => "bvxor",
        "shl" => "bvshl",
        "ashr" => "bvashr",
        "lshr" => "bvlshr",
        _ => return Ok(false),
    };
    let mut has_nsw = false;
    let mut has_nuw = false;
    let mut has_exact = false;
    let mut has_disjoint = false;
    loop {
        let trimmed = rem.trim_start();
        if trimmed.starts_with('<') {
            rem = trimmed;
            break;
        }
        let Some((flag, next)) = scan_llvm_token(trimmed) else {
            return Ok(false);
        };
        match flag {
            "nsw" => {
                has_nsw = true;
                rem = next;
            }
            "nuw" => {
                has_nuw = true;
                rem = next;
            }
            "exact" => {
                has_exact = true;
                rem = next;
            }
            "disjoint" => {
                has_disjoint = true;
                rem = next;
            }
            _ => return Ok(false),
        }
    }
    let Some((lanes, bits, after_vty)) = parse_llvm_vec_type(rem)? else {
        return Ok(false);
    };
    if has_nsw
        && !(matches!(op_tok, "add" | "sub") || (op_tok == "mul" && bits == 64))
    {
        return Err(format!(
            "{}unsupported poison-generating `nsw` flag on vector `{}` i{} (fail closed)",
            TV_HARD_FAIL_PREFIX, op_tok, bits
        ));
    }
    if has_nuw
        && !(matches!(op_tok, "add" | "sub") || (op_tok == "mul" && bits == 64))
    {
        return Err(format!(
            "{}unsupported poison-generating `nuw` flag on vector `{}` i{} (fail closed)",
            TV_HARD_FAIL_PREFIX, op_tok, bits
        ));
    }
    if has_exact && !matches!(op_tok, "sdiv" | "udiv" | "lshr" | "ashr") {
        return Err(format!(
            "{}unsupported poison-generating `exact` flag on vector `{}` (fail closed)",
            TV_HARD_FAIL_PREFIX, op_tok
        ));
    }
    if has_disjoint && op_tok != "or" {
        return Err(format!(
            "{}unsupported poison-generating `disjoint` flag on vector `{}` (fail closed)",
            TV_HARD_FAIL_PREFIX, op_tok
        ));
    }
    let parts = split_top_level_commas(after_vty);
    if parts.len() != 2 {
        return Err(format!("{}malformed vector binary op `{}`", TV_HARD_FAIL_PREFIX, rhs));
    }
    let lhs_lanes = resolve_llvm_vec_lanes(parts[0], lanes, bits, regs, mem)?;
    let rhs_lanes = resolve_llvm_vec_lanes(parts[1], lanes, bits, regs, mem)?;
    let is_div = matches!(smt_op, "bvsdiv" | "bvsrem" | "bvudiv" | "bvurem");
    let is_shift = matches!(smt_op, "bvshl" | "bvashr" | "bvlshr");
    let signed_inputs = matches!(smt_op, "bvashr" | "bvsdiv" | "bvsrem");
    let push_obl = |cond_ok: BvExpr, checks: &mut Vec<BvExpr>| {
        let obl = BvExpr::Ite(
            Box::new(path_cond.clone()),
            Box::new(cond_ok),
            Box::new(BvExpr::Const(1)),
        )
        .simplify();
        if obl != BvExpr::Const(1) && !checks.contains(&obl) {
            checks.push(obl);
        }
    };
    let mut out = Vec::with_capacity(lanes);
    for k in 0..lanes {
        match (&lhs_lanes[k], &rhs_lanes[k]) {
            (Some((la, la_f, la_def)), Some((rb, rb_f, rb_def))) => {
                if ((la_f | rb_f) & RET_FLAG_UNNAMED_ADDR) != 0 {
                    if (la_f & RET_FLAG_UNNAMED_ADDR) != 0 {
                        check_unnamed_addr_cast("", la, mem)?;
                    }
                    if (rb_f & RET_FLAG_UNNAMED_ADDR) != 0 {
                        check_unnamed_addr_cast("", rb, mem)?;
                    }
                    let _ = check_unnamed_addr_binop(smt_op, "", la, "", rb, mem)?;
                    return Err(format!(
                        "{}vector `{}` on `unnamed_addr` global address is unspecified in LLVM (fail closed)",
                        TV_HARD_FAIL_PREFIX, op_tok
                    ));
                }
                let a = if bits < 64 { norm_width(la.clone(), bits, signed_inputs) } else { la.clone() };
                let b = if bits < 64 { norm_width(rb.clone(), bits, signed_inputs) } else { rb.clone() };
                if is_div {
                    // Division by 0, INT_MIN / -1, dividing by poison, or signed division of a
                    // conditionally poisoned dividend by -1 is IMMEDIATE UB (eager!).
                    record_llvm_div_rem_definedness(smt_op, bits, &a, &b, path_cond, emitted_assume_checks);
                    if *rb_def != BvExpr::Const(1) {
                        push_obl(rb_def.clone(), emitted_assume_checks);
                    }
                    if signed_inputs && *la_def != BvExpr::Const(1) {
                        let not_neg1_or_def = bv_or_bool(
                            BvExpr::Cmp("ne", Box::new(b.clone()), Box::new(BvExpr::Const(-1))),
                            la_def.clone(),
                        );
                        push_obl(not_neg1_or_def, emitted_assume_checks);
                    }
                }
                // Carry poison-producing flags (`nsw`/`nuw`/`exact`/`disjoint`/shift>=bits) LAZILY
                // per lane so unused poison lanes never trigger false rejections!
                let mut lane_def = bv_and_bool(la_def.clone(), rb_def.clone()).simplify();
                if is_shift {
                    let b_u = norm_width(b.clone(), bits, false).simplify();
                    if let BvExpr::Const(sc) = b_u {
                        if (sc as u64) >= (bits as u64) {
                            out.push(None);
                            continue;
                        }
                    } else {
                        lane_def = bv_and_bool(
                            lane_def,
                            BvExpr::Cmp("bvult", Box::new(b_u.clone()), Box::new(BvExpr::Const(bits as i64))),
                        );
                    }
                    if has_exact {
                        let shifted = norm_width(
                            BvExpr::Bin(smt_op, Box::new(a.clone()), Box::new(b_u.clone())),
                            bits,
                            signed_inputs,
                        );
                        let back = norm_width(
                            BvExpr::Bin("bvshl", Box::new(shifted), Box::new(b_u)),
                            bits,
                            signed_inputs,
                        );
                        lane_def = bv_and_bool(
                            lane_def,
                            BvExpr::Cmp("eq", Box::new(back), Box::new(a.clone())),
                        );
                    }
                }
                if has_nsw {
                    let a_s = norm_width(la.clone(), bits, true);
                    let b_s = norm_width(rb.clone(), bits, true);
                    let ov = match op_tok {
                        "add" => BvExpr::AddOverflow { lhs: Box::new(a_s), rhs: Box::new(b_s), bits, signed: true },
                        "sub" => BvExpr::SubOverflow { lhs: Box::new(a_s), rhs: Box::new(b_s), bits, signed: true },
                        "mul" => BvExpr::MulOverflow { lhs: Box::new(a_s), rhs: Box::new(b_s), signed: true },
                        _ => unreachable!(),
                    };
                    lane_def = bv_and_bool(lane_def, BvExpr::BoolNot(Box::new(ov)));
                }
                if has_nuw {
                    let a_u = norm_width(la.clone(), bits, false);
                    let b_u = norm_width(rb.clone(), bits, false);
                    let ov = match op_tok {
                        "add" => BvExpr::AddOverflow { lhs: Box::new(a_u), rhs: Box::new(b_u), bits, signed: false },
                        "sub" => BvExpr::SubOverflow { lhs: Box::new(a_u), rhs: Box::new(b_u), bits, signed: false },
                        "mul" => BvExpr::MulOverflow { lhs: Box::new(a_u), rhs: Box::new(b_u), signed: false },
                        _ => unreachable!(),
                    };
                    lane_def = bv_and_bool(lane_def, BvExpr::BoolNot(Box::new(ov)));
                }
                if has_disjoint {
                    let a_u = norm_width(la.clone(), bits, false);
                    let b_u = norm_width(rb.clone(), bits, false);
                    lane_def = bv_and_bool(
                        lane_def,
                        BvExpr::Cmp(
                            "eq",
                            Box::new(BvExpr::Bin("bvand", Box::new(a_u), Box::new(b_u))),
                            Box::new(BvExpr::Const(0)),
                        ),
                    );
                }
                if has_exact && !is_shift {
                    let rem_op = if op_tok == "sdiv" { "bvsrem" } else { "bvurem" };
                    lane_def = bv_and_bool(
                        lane_def,
                        BvExpr::Cmp(
                            "eq",
                            Box::new(BvExpr::Bin(rem_op, Box::new(a.clone()), Box::new(b.clone()))),
                            Box::new(BvExpr::Const(0)),
                        ),
                    );
                }
                let lane_def = lane_def.simplify();
                if lane_def == BvExpr::Const(0) {
                    out.push(None);
                    continue;
                }
                let res = norm_width(BvExpr::Bin(smt_op, Box::new(a), Box::new(b)), bits, false);
                let out_f = downgrade_taint_to_derived(la_f | rb_f);
                out.push(Some((res, out_f, lane_def)));
            }
            (None, Some((rb, rb_f, rb_def))) if is_div => {
                // Constant-poison dividend: divisor checks (`b != 0`, `rb_def`, and for signed
                // `sdiv`/`srem` `b != -1` because poison can represent `INT_MIN`) are eager
                // immediate UB; otherwise the poisoned dividend propagates lazily as `None`.
                if (rb_f & RET_FLAG_UNNAMED_ADDR) != 0 {
                    check_unnamed_addr_cast("", rb, mem)?;
                    return Err(format!(
                        "{}vector `{}` on `unnamed_addr` global address is unspecified in LLVM (fail closed)",
                        TV_HARD_FAIL_PREFIX, op_tok
                    ));
                }
                let b = if bits < 64 { norm_width(rb.clone(), bits, signed_inputs) } else { rb.clone() };
                push_obl(
                    BvExpr::Cmp("ne", Box::new(b.clone()), Box::new(BvExpr::Const(0))),
                    emitted_assume_checks,
                );
                if *rb_def != BvExpr::Const(1) {
                    push_obl(rb_def.clone(), emitted_assume_checks);
                }
                if signed_inputs {
                    push_obl(
                        BvExpr::Cmp("ne", Box::new(b), Box::new(BvExpr::Const(-1))),
                        emitted_assume_checks,
                    );
                }
                out.push(None);
            }
            (_, None) if is_div => {
                return Err(format!(
                    "{}vector `{}` divides by poison/undef lane {} (immediate UB, fail closed)",
                    TV_HARD_FAIL_PREFIX, op_tok, k
                ));
            }
            _ => out.push(None),
        }
    }
    store_vec_lanes(dst, out, regs, mem);
    Ok(true)
}
