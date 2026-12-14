//! Module-Wide Fail-Closed Kova KIR Validators (`DEF-75`, `DEF-139`).
//!
//! Independently audits emitted KIR text across every defined function:
//!   1. `validate_module_no_stack_slot_tailcall` (`DEF-139`): forbids any `tailcall`
//!      that passes a `stack_slot`-derived pointer (directly or transitively via
//!      `ptr_add`/arithmetic/casts/block-params/`%bcast` roundtrip) or runs in a
//!      function where a `stack_slot` address escaped into non-local memory or a call.
//!   2. `validate_module_extern_call_sigs` (`DEF-75`): checks `extern fn` call-site
//!      arity and parameter types against their module declarations.

use std::collections::{BTreeMap, BTreeSet};

use taut_mir::{MirFunction, MirInst, MirVal};

use super::types::{FnSig, resolve_method_sig};

/// Returns `true` iff `sym` is a compiler/runtime primitive whose ABI guarantees it never
/// captures or retains a caller `stack_slot` pointer past the call's return:
///   - `kova_taut_*`: C/KIR runtime helpers (copy/hash/compare/RC primitives).
///   - `__kova_mk_flat_pod_push*` / `__kova_mk_flat_pod_set*`: compiler-generated flat-POD
///     read-copy microkernels that copy words out of a scratch stack buffer into the list buffer.
fn is_non_capturing_rt_sym(sym: &str) -> bool {
    sym.starts_with("kova_taut_")
        || sym.starts_with("__kova_mk_flat_pod_push")
        || sym.starts_with("__kova_mk_flat_pod_set")
}

/// Conservative pre-lowering predicate (`DEF-139` / `DEF-143`): returns `true` whenever a
/// function may allocate a `stack_slot` whose address escapes into non-local memory or is passed
/// to any non-runtime call (including `AddrOfLocal`, `ptr_of`/`mut_ptr_of`, `stack_promoted`
/// records, call-passed `agg_slots`/`flat_load_slots`, `inout_spill_slots`, OR any direct
/// `Call`/`MethodCall` targeting a callee with `inout` parameters where a local `slot_regs`
/// `stack_slot` address is passed to the callee, as in `pivot`'s `@taut_fn_bi_make` -> `bi_trim`).
/// When `true`, `lower.rs` MUST NOT emit `tailcall` in this function so the stack frame stays
/// live across every subsequent call and matches `validate_module_no_stack_slot_tailcall`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn fn_has_escaping_stack_slot(
    f: &MirFunction,
    sigs: &BTreeMap<String, FnSig>,
    val_ty_names: &BTreeMap<MirVal, String>,
    escaping_locals: &BTreeSet<String>,
    ptr_of_spill_slots: &BTreeMap<MirVal, String>,
    inout_spill_slots: &BTreeMap<(MirVal, usize), String>,
    agg_slots: &BTreeMap<MirVal, String>,
    flat_load_slots: &BTreeMap<MirVal, (String, usize)>,
    call_passed_vals: &BTreeSet<MirVal>,
    escaped_vals: &BTreeSet<MirVal>,
    uses_taut_rt: bool,
) -> bool {
    if !escaping_locals.is_empty()
        || !ptr_of_spill_slots.is_empty()
        || !inout_spill_slots.is_empty()
        || (!uses_taut_rt && !agg_slots.is_empty())
        || agg_slots
            .keys()
            .any(|v| call_passed_vals.contains(v) || escaped_vals.contains(v))
        || flat_load_slots
            .keys()
            .any(|v| call_passed_vals.contains(v) || escaped_vals.contains(v))
    {
        return true;
    }
    f.blocks.iter().any(|b| {
        b.insts.iter().any(|i| match i {
            MirInst::AddrOfLocal { .. }
            | MirInst::AllocRecord {
                stack_promoted: true,
                ..
            } => true,
            MirInst::Call { callee, .. } => {
                matches!(callee.as_str(), "ptr_of" | "mut_ptr_of")
                    || sigs
                        .get(callee)
                        .is_some_and(|csig| !csig.inout_indices.is_empty())
            }
            MirInst::MethodCall {
                receiver, method, ..
            } => resolve_method_sig(
                sigs,
                val_ty_names.get(receiver).map(String::as_str),
                method,
            )
            .is_some_and(|msig| !msig.inout_indices.is_empty()),
            _ => false,
        })
    })
}

/// Fail-closed KIR validator (`DEF-139`): rejects any `tailcall` that passes a `stack_slot`-derived
/// pointer (directly or transitively via `ptr_add`/arithmetic/casts/block-params/`%bcast` roundtrip)
/// or occurs in a function where a `stack_slot` address escaped into non-local memory or a call.
pub(crate) fn validate_module_no_stack_slot_tailcall(kir_text: &str) -> Result<(), String> {
    fn check_fn<'a>(fname: &str, lines: &[&'a str]) -> Result<(), String> {
        let mut has_tc = false;
        let mut has_slot = false;
        for &l in lines {
            if l.starts_with("tailcall ") || l.starts_with("tailcall.") {
                has_tc = true;
            } else if l.contains("= stack_slot") {
                has_slot = true;
            }
        }
        if !has_tc || !has_slot {
            return Ok(());
        }
        let mut block_params: BTreeMap<&'a str, Vec<&'a str>> = BTreeMap::new();
        let mut direct_slots: BTreeSet<&'a str> = BTreeSet::new();
        let mut stack_regs: BTreeSet<&'a str> = BTreeSet::new();
        let mut tainted_slots: BTreeSet<&'a str> = BTreeSet::new();
        for &l in lines {
            if l.ends_with(':') {
                if let Some((lbl, rest)) = l.split_once('(')
                    && let Some((ps, _)) = rest.rsplit_once(')')
                {
                    let regs: Vec<&'a str> = ps
                        .split(',')
                        .filter_map(|p| p.split_whitespace().last().filter(|t| t.starts_with('%')))
                        .collect();
                    block_params.insert(lbl.trim(), regs);
                }
            } else if let Some((lhs, rhs)) = l.split_once(" = ")
                && rhs.trim_start().starts_with("stack_slot")
            {
                let reg = lhs.trim();
                direct_slots.insert(reg);
                stack_regs.insert(reg);
            }
        }
        let mut escaped = false;
        let mut changed = true;
        while changed {
            changed = false;
            for &l in lines {
                if l.starts_with("store ") || l.starts_with("store.") {
                    if let Some((_, rest)) = l.split_once(' ') {
                        let mut parts = rest.split(',');
                        let dst = parts.next().map(str::trim).unwrap_or("");
                        let val = parts.next().map(str::trim).unwrap_or("");
                        if stack_regs.contains(val) {
                            if direct_slots.contains(dst) {
                                if tainted_slots.insert(dst) {
                                    changed = true;
                                }
                            } else if !escaped {
                                escaped = true;
                                changed = true;
                            }
                        }
                    }
                } else if let Some((lhs, rhs)) = l.split_once(" = ") {
                    let dst = lhs.trim();
                    let rhs = rhs.trim();
                    let op = rhs.split_whitespace().next().unwrap_or("");
                    if op.starts_with("load.") {
                        let ptr = rhs
                            .split(|c: char| c.is_whitespace() || c == ',')
                            .find(|t| t.starts_with('%'))
                            .unwrap_or("");
                        if tainted_slots.contains(ptr) && stack_regs.insert(dst) {
                            changed = true;
                        }
                    } else if op.starts_with("call.") {
                        if let Some((_, after)) = rhs.split_once('@')
                            && let Some((sym, rest)) = after.split_once('(')
                            && !is_non_capturing_rt_sym(sym)
                            && let Some((args_s, _)) = rest.split_once(')')
                            && args_s.split(',').any(|a| stack_regs.contains(a.trim()))
                            && !escaped
                        {
                            escaped = true;
                            changed = true;
                        }
                    } else if op.starts_with("call_indirect.") {
                        if let Some((_, rest)) = rhs.split_once('(')
                            && let Some((args_s, _)) = rest.split_once(')')
                            && args_s.split(',').any(|a| stack_regs.contains(a.trim()))
                            && !escaped
                        {
                            escaped = true;
                            changed = true;
                        }
                    } else if !matches!(op, "stack_slot" | "const" | "sym_addr")
                        && !op.starts_with("stack_slot.")
                        && !op.starts_with("const.")
                        && !op.starts_with("sym_addr.")
                        && !op.starts_with("icmp.")
                        && !op.starts_with("fcmp.")
                    {
                        let has_tainted_op = rhs
                            .split(|c: char| c.is_whitespace() || matches!(c, ',' | '(' | ')'))
                            .any(|t| t.starts_with('%') && stack_regs.contains(t));
                        if has_tainted_op && stack_regs.insert(dst) {
                            changed = true;
                        }
                    }
                } else if l.starts_with("call.") {
                    if let Some((_, after)) = l.split_once('@')
                        && let Some((sym, rest)) = after.split_once('(')
                        && !is_non_capturing_rt_sym(sym)
                        && let Some((args_s, _)) = rest.split_once(')')
                        && args_s.split(',').any(|a| stack_regs.contains(a.trim()))
                        && !escaped
                    {
                        escaped = true;
                        changed = true;
                    }
                } else if l.starts_with("call_indirect.") {
                    if let Some((_, rest)) = l.split_once('(')
                        && let Some((args_s, _)) = rest.split_once(')')
                        && args_s.split(',').any(|a| stack_regs.contains(a.trim()))
                        && !escaped
                    {
                        escaped = true;
                        changed = true;
                    }
                } else if l.starts_with("jmp ") || l.starts_with("br ") || l.starts_with("switch ")
                {
                    let mut rest = l;
                    while let Some(lp) = rest.find('(') {
                        let prefix = rest[..lp].trim_end();
                        let lbl = prefix
                            .rsplit(|c: char| c.is_whitespace() || c == ',')
                            .next()
                            .unwrap_or("");
                        if let Some(rp) = rest[lp + 1..].find(')') {
                            let args_s = &rest[lp + 1..lp + 1 + rp];
                            if let Some(params) = block_params.get(lbl) {
                                for (p, a) in params.iter().zip(args_s.split(',').map(str::trim)) {
                                    if stack_regs.contains(a) && stack_regs.insert(p) {
                                        changed = true;
                                    }
                                }
                            }
                            rest = &rest[lp + 1 + rp + 1..];
                        } else {
                            break;
                        }
                    }
                }
            }
        }
        for &l in lines {
            if !(l.starts_with("tailcall ") || l.starts_with("tailcall.")) {
                continue;
            }
            if let Some((_, after)) = l.split_once('@')
                && let Some((sym, rest)) = after.split_once('(')
                && let Some((args_s, _)) = rest.split_once(')')
            {
                for arg in args_s.split(',').map(str::trim).filter(|a| !a.is_empty()) {
                    if stack_regs.contains(arg) {
                        return Err(format!(
                            "DEF-139 Kova KIR stack-use-after-return in `@{}`: `tailcall @{}` passes stack-slot-derived pointer `{}` after frame teardown",
                            fname, sym, arg
                        ));
                    }
                }
                if escaped {
                    return Err(format!(
                        "DEF-139 Kova KIR stack-use-after-return in `@{}`: `tailcall @{}` in function with escaped stack-slot address",
                        fname, sym
                    ));
                }
            }
        }
        Ok(())
    }

    let mut cur_fn: Option<&str> = None;
    let mut fn_lines: Vec<&str> = Vec::new();
    for line in kir_text.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with(';') {
            continue;
        }
        if trimmed == "}" {
            if let Some(fname) = cur_fn.take() {
                check_fn(fname, &fn_lines)?;
            }
            fn_lines.clear();
            continue;
        }
        if cur_fn.is_none() {
            if let Some(first_tok) = trimmed.split_whitespace().next()
                && (first_tok == "fn" || first_tok.starts_with("fn."))
                && trimmed.ends_with('{')
                && let Some(at_pos) = trimmed.find('@')
                && let Some((fname, _)) = trimmed[at_pos + 1..].split_once('(')
            {
                cur_fn = Some(fname);
                fn_lines.clear();
            }
            continue;
        }
        fn_lines.push(trimmed);
    }
    Ok(())
}

/// Fail-closed module-wide KIR `extern fn` call-site arity & parameter type verifier (`DEF-75`).
///
/// Catches any collision or signature drift between internal runtime declarations and user
/// `extern "C" fn` declarations (such as `extern fn @free(ptr<as0>)` colliding with user
/// `extern "C" fn free(ptr UInt64)`) directly at KIR emission time with a concrete diagnostic
/// rather than letting `libkova` fail downstream with an opaque `-3` verify code.
pub(crate) fn validate_module_extern_call_sigs(kir_text: &str) -> Result<(), String> {
    fn normalize_kir_ty(raw: &str) -> Option<&'static str> {
        match raw.trim() {
            "i64" => Some("i64"),
            "i32" => Some("i32"),
            "i16" => Some("i16"),
            "i8" => Some("i8"),
            "i1" => Some("i1"),
            "f64" => Some("f64"),
            "f32" => Some("f32"),
            "ptr<as0>" | "ptr" => Some("ptr<as0>"),
            _ => None,
        }
    }

    fn infer_rhs_ty(rhs: &str) -> Option<&'static str> {
        let op = rhs.split_whitespace().next()?;
        for suffix in [
            ".ptr<as0>",
            ".i64",
            ".i32",
            ".i16",
            ".i8",
            ".i1",
            ".f64",
            ".f32",
        ] {
            if op.ends_with(suffix) {
                return normalize_kir_ty(&suffix[1..]);
            }
        }
        None
    }

    // DEF-139: Always verify no function tears down a live `stack_slot` across `tailcall`
    // (even in pure modules with zero `extern fn` declarations).
    validate_module_no_stack_slot_tailcall(kir_text)?;

    // 1. Collect all `extern fn @sym(p0, p1, ...) -> (...)` signatures.
    let mut ext_sigs: BTreeMap<&str, (Vec<&'static str>, bool)> = BTreeMap::new();
    for line in kir_text.lines() {
        let trimmed = line.trim();
        let Some(rest) = trimmed.strip_prefix("extern fn @") else {
            continue;
        };
        let Some((sym, after_sym)) = rest.split_once('(') else {
            continue;
        };
        let Some((params_s, _)) = after_sym.split_once(')') else {
            continue;
        };
        let mut params = Vec::new();
        let mut is_variadic = false;
        for raw_p in params_s.split(',') {
            let p = raw_p.trim();
            if p.is_empty() {
                continue;
            }
            if p == "..." {
                is_variadic = true;
                continue;
            }
            if let Some(ty) = normalize_kir_ty(p) {
                params.push(ty);
            } else {
                params.clear();
                is_variadic = true;
                break;
            }
        }
        ext_sigs.insert(sym, (params, is_variadic));
    }
    if ext_sigs.is_empty() {
        return Ok(());
    }

    // 2. Walk every defined function, tracking SSA register types and checking calls to externs.
    let mut cur_fn: Option<&str> = None;
    let mut reg_tys: BTreeMap<&str, &'static str> = BTreeMap::new();

    for line in kir_text.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with(';') {
            continue;
        }
        if trimmed == "}" {
            cur_fn = None;
            reg_tys.clear();
            continue;
        }
        if cur_fn.is_none() {
            if let Some(first_tok) = trimmed.split_whitespace().next()
                && (first_tok == "fn" || first_tok.starts_with("fn."))
                && trimmed.ends_with('{')
                && let Some(at_pos) = trimmed.find('@')
            {
                let after_at = &trimmed[at_pos + 1..];
                if let Some((fname, _)) = after_at.split_once('(') {
                    cur_fn = Some(fname);
                    reg_tys.clear();
                }
            }
            continue;
        }
        let Some(fname) = cur_fn else {
            continue;
        };

        if trimmed.ends_with(':') {
            if let Some(lp) = trimmed.find('(')
                && let Some(rp) = trimmed.rfind(')')
                && rp > lp
            {
                for raw_p in trimmed[lp + 1..rp].split(',') {
                    let toks: Vec<&str> = raw_p.split_whitespace().collect();
                    if toks.len() >= 2 {
                        let reg = toks[toks.len() - 1];
                        let ty_tok = toks[toks.len() - 2];
                        if reg.starts_with('%')
                            && let Some(ty) = normalize_kir_ty(ty_tok)
                        {
                            reg_tys.insert(reg, ty);
                        }
                    }
                }
            }
            continue;
        }

        let rhs = if let Some((lhs, r)) = trimmed.split_once(" = ") {
            let lhs_reg = lhs.trim();
            if lhs_reg.starts_with('%')
                && let Some(ty) = infer_rhs_ty(r.trim())
            {
                reg_tys.insert(lhs_reg, ty);
            }
            r.trim()
        } else {
            trimmed
        };

        if !(rhs.starts_with("call.") || rhs.starts_with("tailcall ") || rhs.starts_with("tailcall."))
        {
            continue;
        }
        let Some(at_pos) = rhs.find(" @") else {
            continue;
        };
        let after_at = &rhs[at_pos + 2..];
        let Some((sym, after_sym)) = after_at.split_once('(') else {
            continue;
        };
        let Some((expected_params, is_variadic)) = ext_sigs.get(sym) else {
            continue;
        };
        let Some((args_s, _)) = after_sym.split_once(')') else {
            continue;
        };
        let args: Vec<&str> = args_s
            .split(',')
            .map(str::trim)
            .filter(|a| !a.is_empty())
            .collect();
        if (!*is_variadic && args.len() != expected_params.len())
            || (*is_variadic && args.len() < expected_params.len())
        {
            return Err(format!(
                "DEF-75 Kova KIR extern arity mismatch in `@{}`: call `@{}` passed {} arg(s), expected {}{}",
                fname,
                sym,
                args.len(),
                if *is_variadic { ">=" } else { "" },
                expected_params.len()
            ));
        }
        for (i, (arg, &exp_ty)) in args.iter().zip(expected_params.iter()).enumerate() {
            if let Some(&actual_ty) = reg_tys.get(arg)
                && actual_ty != exp_ty
            {
                return Err(format!(
                    "DEF-75 Kova KIR extern arg type mismatch in `@{}`: call `@{}` arg #{} (`{}`) has type `{}`, expected `{}`",
                    fname, sym, i, arg, actual_ty, exp_ty
                ));
            }
        }
    }
    Ok(())
}
