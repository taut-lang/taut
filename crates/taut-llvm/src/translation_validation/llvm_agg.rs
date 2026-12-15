use super::llvm_intrinsics::{
    parse_llvm_bv64_bits, parse_llvm_int_bits, validate_llvm_struct_fields_bv64,
};
use super::llvm_ir_parse::{
    LlvmMemState, canon_llvm_local_sym, eval_llvm_sym_handle, parse_llvm_operand,
    parse_llvm_struct_type, scan_llvm_quoted_end, scan_llvm_token, split_top_level_commas,
    sym_handle_any,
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
    let (val_opt, val_tainted) = if is_undef_val {
        (None, false)
    } else {
        let v = parse_llvm_operand(val_tok, regs)?.simplify();
        let t = mem.is_operand_unnamed_addr(val_tok, &v);
        (Some(v), t)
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
                let existing: Vec<(i64, BvExpr, bool)> = mem
                    .agg_fields
                    .range((old_aid, i64::MIN)..=(old_aid, i64::MAX))
                    .map(|(&(_, k), v)| {
                        (k, v.clone(), mem.unnamed_addr_agg_fields.contains(&(old_aid, k)))
                    })
                    .collect();
                for (k, v, t) in existing {
                    mem.agg_fields.insert((new_aid, k), v);
                    if t {
                        mem.unnamed_addr_agg_fields.insert((new_aid, k));
                    }
                }
            }
            ref sym_h => {
                for fi in 0..(struct_fields.len() as i64) {
                    if fi == idx_i {
                        continue;
                    }
                    if let Some(fv) = eval_llvm_sym_handle(sym_h, &|aid| {
                        mem.agg_fields.get(&(aid, fi)).cloned()
                    }) {
                        mem.agg_fields.insert((new_aid, fi), fv);
                        if sym_handle_any(sym_h, &|aid| {
                            mem.unnamed_addr_agg_fields.contains(&(aid, fi))
                        }) {
                            mem.unnamed_addr_agg_fields.insert((new_aid, fi));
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
        if val_tainted {
            mem.unnamed_addr_agg_fields.insert((new_aid, idx_i));
        } else {
            mem.unnamed_addr_agg_fields.remove(&(new_aid, idx_i));
        }
    } else {
        // Explicitly clear field `idx_i` when inserting `poison`/`undef` — NEVER fabricate `0`!
        mem.agg_fields.remove(&(new_aid, idx_i));
        mem.unnamed_addr_agg_fields.remove(&(new_aid, idx_i));
    }
    mem.agg_handles.insert(dst.to_string(), BvExpr::Const(new_aid));
    mem.set_reg_unnamed_addr(dst, false);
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
        && let Some(ev) =
            eval_llvm_sym_handle(&agg_h, &|aid| mem.agg_fields.get(&(aid, idx_i)).cloned())
    {
        let tainted = sym_handle_any(&agg_h, &|aid| {
            mem.unnamed_addr_agg_fields.contains(&(aid, idx_i))
        }) || mem.expr_mentions_unnamed_addr(&ev);
        mem.set_reg_unnamed_addr(dst, tainted);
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
    if mem.is_operand_unnamed_addr(cond_tok, &c) {
        return Err(format!(
            "{}branching (`select`) on `unnamed_addr` global address `{}` is unspecified in LLVM (fail closed)",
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
        mem.set_reg_unnamed_addr(dst, false);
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
        let t_tok = parts[1].split_whitespace().last().unwrap_or("");
        let e_tok = parts[2].split_whitespace().last().unwrap_or("");
        let (chosen, tainted) = if let BvExpr::Const(cv) = c {
            if cv != 0 {
                let tv = parse_llvm_operand(t_tok, regs)?.simplify();
                let tt = mem.is_operand_unnamed_addr(t_tok, &tv);
                (tv, tt)
            } else {
                let ev = parse_llvm_operand(e_tok, regs)?.simplify();
                let et = mem.is_operand_unnamed_addr(e_tok, &ev);
                (ev, et)
            }
        } else {
            let t = parse_llvm_operand(t_tok, regs)?;
            let e = parse_llvm_operand(e_tok, regs)?;
            let tainted = mem.is_operand_unnamed_addr(t_tok, &t)
                || mem.is_operand_unnamed_addr(e_tok, &e);
            (BvExpr::Ite(Box::new(c), Box::new(t), Box::new(e)).simplify(), tainted)
        };
        mem.set_reg_unnamed_addr(dst, tainted);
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
    mem.set_reg_unnamed_addr(dst, false);
    regs.remove(dst);
    Ok(true)
}
