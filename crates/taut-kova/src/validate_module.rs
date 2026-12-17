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

/// Returns `true` iff `sym` is a compiler-generated 1-arg `-> ()` Perceus destructor helper
/// emitted by `drop_ir.rs` / `rc_cleanup.rs` (`DEF-149` / `DEF-174`).
///
/// Every helper in this set only reads the `ptr[-8]` RC header (`-2` = non-escaping stack
/// `agg_slots` frame buffer), drops child fields synchronously without freeing the stack slot,
/// and returns `()` without capturing or retaining `%p` past return.
///
/// Pointer-returning helpers such as `@__kova_drop_pop_list_*` are intentionally EXCLUDED.
fn is_non_capturing_void_drop_sym(sym: &str) -> bool {
    sym == "__kova_drop_flat_shell"
        || sym.starts_with("__kova_drop_rec_")
        || sym.starts_with("__kova_drop_tuple_")
        || sym.starts_with("__kova_drop_enum_")
        || sym.starts_with("__kova_drop_list_")
        || sym.starts_with("__kova_drop_chan_")
}

/// Returns `true` iff `sym` is a compiler-generated flat-POD read-copy microkernel or cold
/// trampoline whose final pointer argument is a scratch stack buffer (`%pkbuf` / `agg_slot` /
/// `flat_load_slot`) copied by value into the heap list buffer without capturing the pointer.
///
/// Value-word variants (`__kova_mk_flat_pod_push_vals*`, `__kova_mk_flat_pod_push_slow*`) are
/// intentionally EXCLUDED because their trailing `i64` arguments are copied verbatim as field
/// values (which could capture a bitcast stack pointer into heap memory).
fn is_non_capturing_flat_pod_src_sym(sym: &str) -> bool {
    sym == "__kova_cold_flat_pod_push"
        || sym == "__kova_cold_flat_pod_set"
        || sym.starts_with("__kova_mk_flat_pod_set_")
        || sym.strip_prefix("__kova_mk_flat_pod_push_").is_some_and(|rest| {
            let digits = rest.strip_prefix("uniq_").unwrap_or(rest);
            !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())
        })
}

/// Returns `true` iff passing a `stack_slot`-derived register at argument position `arg_idx`
/// (out of `arg_count` arguments) to a `kova_taut_*` runtime helper is provably non-capturing
/// (`DEF-139` / `DEF-174` P1-4 & P1-5).
///
/// Explicitly EXCLUDES every capturing/storing/pointer-returning helper (`kova_taut_push_ptr`,
/// `kova_taut_index_set_*`, `kova_taut_list_filled_*`, `kova_taut_closure_set`,
/// `kova_taut_cell_alloc*`, `kova_taut_cell_set_val`, `kova_taut_box_dyn`,
/// `kova_taut_ptr_write_*`, `kova_taut_c_call_ptr_pair_*`, `kova_taut_ensure_unique`, etc.)
/// and fails closed on any unknown `kova_taut_*` symbol.
fn is_non_capturing_kova_taut_call_arg(
    sym: &str,
    arg_idx: usize,
    arg_count: usize,
    arg_points_to_tainted_slot: bool,
) -> bool {
    if matches!(
        sym,
        "kova_taut_rc_inc"
            | "kova_taut_rc_inc_n"
            | "kova_taut_rc_dec"
            | "kova_taut_rc_dec_unless_last"
            | "kova_taut_rc_dec_if_rec_unique"
            | "kova_taut_rc_inc_if_rec_shared"
            | "kova_taut_rc_inc_if_any_rec_shared"
            | "kova_taut_rc_is_unique"
            | "kova_taut_rc_is_immortal"
            | "kova_taut_rc_freeze_immortal"
            | "kova_taut_rec_rc_inc"
            | "kova_taut_rec_rc_dec_shared"
            | "kova_taut_rec_is_immortal"
            | "kova_taut_free_words"
            | "kova_taut_libc_free"
            | "kova_taut_mark_rec_shared"
            | "kova_taut_mark_rec_shared_if_container_shared"
            | "kova_taut_mark_rec_shared_if_slot_owned"
            | "kova_taut_mark_rec_slot_owned"
            | "kova_taut_mark_rec_slot_owned_field"
            | "kova_taut_mark_rec_slot_owned_list"
            | "kova_taut_mark_rec_slot_owned_rmw"
            | "kova_taut_promote_rec_to_local"
            | "kova_taut_borrow_slot_rec"
            | "kova_taut_release_rec_borrow"
            | "kova_taut_drop_parent_rec_cows"
            | "kova_taut_drop_exclusive_rec_cows"
            | "kova_taut_mark_list_cows_shared"
            | "kova_taut_mark_list_cows_shared_if_shared"
            | "kova_taut_mark_list_records_shared"
            | "kova_taut_mark_list_records_shared_if_shared"
            | "kova_taut_rc_inc_and_share_list_if_rec_shared"
            | "kova_taut_len"
            | "kova_taut_ptr_eq"
            | "kova_taut_ptr_cmp"
            | "kova_taut_text_cmp"
            | "kova_taut_print_text"
            | "kova_taut_println_text"
            | "kova_taut_eprint_text"
            | "kova_taut_eprintln_text"
            | "kova_taut_panic"
            | "kova_taut_parse_float"
            | "kova_taut_parse_f32"
            | "kova_taut_bytes_read_u16_le"
            | "kova_taut_bytes_read_u32_le"
            | "kova_taut_bytes_read_u64_le"
    ) {
        return true;
    }
    if arg_points_to_tainted_slot {
        return false;
    }
    if matches!(sym, "kova_taut_flat_pod_push" | "kova_taut_flat_pod_set") {
        return arg_count >= 3 && arg_idx + 1 == arg_count;
    }
    if sym == "kova_taut_flat_enum_push" {
        return arg_count == 5 && arg_idx == 2;
    }
    if sym == "kova_taut_flat_enum_set" {
        return arg_count == 6 && arg_idx == 3;
    }
    if sym == "kova_taut_flat_enum_load" {
        return arg_count == 4 && arg_idx == 0;
    }
    if matches!(
        sym,
        "kova_taut_text_new"
            | "kova_taut_text_from_cstr"
            | "kova_taut_text_to_bytes"
            | "kova_taut_bytes_to_text"
            | "kova_taut_ptr_read_u8"
            | "kova_taut_ptr_read_i8"
            | "kova_taut_ptr_read_u16"
            | "kova_taut_ptr_read_i16"
            | "kova_taut_ptr_read_u32"
            | "kova_taut_ptr_read_i32"
            | "kova_taut_ptr_read_i64"
            | "kova_taut_ptr_read_f32"
            | "kova_taut_ptr_read_f64"
            | "kova_taut_volatile_read_u8"
            | "kova_taut_volatile_read_i8"
            | "kova_taut_volatile_read_u16"
            | "kova_taut_volatile_read_i16"
            | "kova_taut_volatile_read_u32"
            | "kova_taut_volatile_read_i32"
            | "kova_taut_volatile_read_i64"
            | "kova_taut_volatile_read_f32"
            | "kova_taut_volatile_read_f64"
    ) {
        return arg_idx == 0;
    }
    false
}

/// Returns `true` iff passing a `stack_slot`-derived register at argument position `arg_idx`
/// (out of `arg_count` arguments) to `sym` may escape, capture, or return that stack address:
///   - Explicit non-capturing `kova_taut_*` runtime helpers (`is_non_capturing_kova_taut_call_arg`).
///   - 1-arg `call.void @__kova_drop_{flat_shell,rec_*,tuple_*,enum_*,list_*,chan_*}`:
///     Perceus destructors dropping children of stack `agg_slots` (`ptr[-8] == -2`) synchronously.
///   - Final `src` pointer arg of flat-POD read-copy microkernels & cold trampolines, ONLY when
///     the source slot is NOT tainted with any `stack_slot` pointer (`!arg_points_to_tainted_slot`).
fn call_arg_may_escape_stack_slot(
    sym: &str,
    is_void_call: bool,
    arg_idx: usize,
    arg_count: usize,
    arg_points_to_tainted_slot: bool,
) -> bool {
    if is_non_capturing_kova_taut_call_arg(sym, arg_idx, arg_count, arg_points_to_tainted_slot) {
        return false;
    }
    if is_void_call && arg_count == 1 && is_non_capturing_void_drop_sym(sym) {
        return false;
    }
    if !arg_points_to_tainted_slot
        && is_non_capturing_flat_pod_src_sym(sym)
        && arg_count >= 2
        && arg_idx + 1 == arg_count
    {
        return false;
    }
    true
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
        let mut tainted_slot_regs: BTreeSet<&'a str> = BTreeSet::new();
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
                                    tainted_slot_regs.insert(dst);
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
                        if tainted_slots.contains(ptr) || tainted_slot_regs.contains(ptr) {
                            if stack_regs.insert(dst) {
                                changed = true;
                            }
                            if tainted_slot_regs.insert(dst) {
                                changed = true;
                            }
                        }
                    } else if op.starts_with("call.") {
                        if let Some((_, after)) = rhs.split_once('@')
                            && let Some((sym, rest)) = after.split_once('(')
                            && let Some((args_s, _)) = rest.split_once(')')
                        {
                            let args: Vec<&str> = args_s
                                .split(',')
                                .map(str::trim)
                                .filter(|a| !a.is_empty())
                                .collect();
                            if args.iter().enumerate().any(|(idx, a)| {
                                stack_regs.contains(a)
                                    && call_arg_may_escape_stack_slot(
                                        sym,
                                        false,
                                        idx,
                                        args.len(),
                                        tainted_slot_regs.contains(a),
                                    )
                            }) && !escaped
                            {
                                escaped = true;
                                changed = true;
                            }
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
                        let mut has_stack_op = false;
                        let mut has_tainted_slot_op = false;
                        for t in rhs.split(|c: char| c.is_whitespace() || matches!(c, ',' | '(' | ')')) {
                            if t.starts_with('%') {
                                if stack_regs.contains(t) {
                                    has_stack_op = true;
                                }
                                if tainted_slot_regs.contains(t) {
                                    has_tainted_slot_op = true;
                                }
                            }
                        }
                        if has_stack_op && stack_regs.insert(dst) {
                            changed = true;
                        }
                        if has_tainted_slot_op && tainted_slot_regs.insert(dst) {
                            changed = true;
                        }
                    }
                } else if l.starts_with("call.") {
                    let op = l.split_whitespace().next().unwrap_or("");
                    let is_void_call = op == "call.void" || op.ends_with(".void");
                    if let Some((_, after)) = l.split_once('@')
                        && let Some((sym, rest)) = after.split_once('(')
                        && let Some((args_s, _)) = rest.split_once(')')
                    {
                        let args: Vec<&str> = args_s
                            .split(',')
                            .map(str::trim)
                            .filter(|a| !a.is_empty())
                            .collect();
                        if args.iter().enumerate().any(|(idx, a)| {
                            stack_regs.contains(a)
                                && call_arg_may_escape_stack_slot(
                                    sym,
                                    is_void_call,
                                    idx,
                                    args.len(),
                                    tainted_slot_regs.contains(a),
                                )
                        }) && !escaped
                        {
                            escaped = true;
                            changed = true;
                        }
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
                                    if tainted_slot_regs.contains(a) && tainted_slot_regs.insert(p) {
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

    // DEF-173: Reject any function whose entry block unconditionally calls itself without any
    // conditional branch (e.g. a broken runtime/bridge wrapper colliding with its own export).
    validate_module_no_unconditional_self_call(kir_text)?;

    // DEF-208: Reject any function that stores a stack `agg_slot` (`%aggraw_*` -> `%mK`) inside
    // a CFG loop into a Perceus-managed local slot dropped via `@__kova_drop_{rec,enum,tuple}_*`
    // (re-executing the aggregate constructor clobbers live children before overwrite drop).
    validate_module_no_loop_agg_slot_managed_store(kir_text)?;

    // 1. Collect all `extern fn @sym(p0, p1, ...) -> (...)` signatures.
    let mut ext_sigs: std::collections::HashMap<&str, (Vec<&'static str>, bool)> =
        std::collections::HashMap::new();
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
    let mut reg_tys: std::collections::HashMap<&str, &'static str> =
        std::collections::HashMap::with_capacity(256);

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
                    let mut it = raw_p.split_whitespace().rev();
                    if let (Some(reg), Some(ty_tok)) = (it.next(), it.next())
                        && reg.starts_with('%')
                        && let Some(ty) = normalize_kir_ty(ty_tok)
                    {
                        reg_tys.insert(reg, ty);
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
        let arg_count = args_s
            .split(',')
            .filter(|a| !a.trim().is_empty())
            .count();
        if (!*is_variadic && arg_count != expected_params.len())
            || (*is_variadic && arg_count < expected_params.len())
        {
            return Err(format!(
                "DEF-75 Kova KIR extern arity mismatch in `@{}`: call `@{}` passed {} arg(s), expected {}{}",
                fname,
                sym,
                arg_count,
                if *is_variadic { ">=" } else { "" },
                expected_params.len()
            ));
        }
        let mut arg_idx = 0usize;
        for raw_a in args_s.split(',') {
            let arg = raw_a.trim();
            if arg.is_empty() {
                continue;
            }
            if let Some(&exp_ty) = expected_params.get(arg_idx)
                && let Some(&actual_ty) = reg_tys.get(arg)
                && actual_ty != exp_ty
            {
                return Err(format!(
                    "DEF-75 Kova KIR extern arg type mismatch in `@{}`: call `@{}` arg #{} (`{}`) has type `{}`, expected `{}`",
                    fname, sym, arg_idx, arg, actual_ty, exp_ty
                ));
            }
            arg_idx += 1;
        }
    }
    Ok(())
}

/// Recognizes a KIR basic-block header (`<ident>:` or `<ident>(<typed params>):`) without
/// rejecting labels starting with instruction prefixes such as `bridge():` or `jmp_target:`.
pub(crate) fn parse_kir_block_label(line: &str) -> Option<&str> {
    let hdr = line.strip_suffix(':')?.trim();
    if hdr.is_empty() || hdr.contains('=') {
        return None;
    }
    let (lbl, rest) = match hdr.find('(') {
        Some(idx) => (&hdr[..idx], Some(&hdr[idx..])),
        None => (hdr, None),
    };
    if lbl.is_empty()
        || !lbl
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'.')
        || lbl.bytes().next().is_some_and(|b| b.is_ascii_digit())
    {
        return None;
    }
    if let Some(params) = rest
        && !params.ends_with(')')
    {
        return None;
    }
    Some(lbl)
}

/// Fail-closed check (`DEF-173`): rejects any KIR function whose entry path unconditionally calls
/// itself (`call.* @self(...)` or `tailcall.* @self(...)`) before encountering any conditional
/// branch (`br`, `br.cold`, `switch`), which guarantees infinite self-recursion / `b _self`!
pub(crate) fn validate_module_no_unconditional_self_call(kir_text: &str) -> Result<(), String> {
    let lines: Vec<&str> = kir_text.lines().collect();
    let mut i = 0usize;
    while i < lines.len() {
        let trimmed = lines[i].trim();
        let Some(fname) = (!trimmed.starts_with("extern ") && trimmed.contains("fn "))
            .then(|| {
                let at = trimmed.find(" @")?;
                let after = &trimmed[at + 2..];
                let (sym, _) = after.split_once('(')?;
                Some(sym.trim())
            })
            .flatten()
        else {
            i += 1;
            continue;
        };
        i += 1;
        let mut entry_lbl: Option<String> = None;
        let mut cur_lbl: Option<String> = None;
        let mut blocks: BTreeMap<String, Vec<&str>> = BTreeMap::new();
        while i < lines.len() {
            let bl = lines[i].trim();
            i += 1;
            if bl == "}" {
                break;
            }
            if bl.is_empty() || bl.starts_with(';') {
                continue;
            }
            if let Some(lbl_str) = parse_kir_block_label(bl) {
                let lbl = lbl_str.to_string();
                if entry_lbl.is_none() {
                    entry_lbl = Some(lbl.clone());
                }
                blocks.entry(lbl.clone()).or_default();
                cur_lbl = Some(lbl);
            } else if let Some(lbl) = &cur_lbl {
                blocks.entry(lbl.clone()).or_default().push(bl);
            }
        }
        let Some(mut lbl) = entry_lbl else {
            continue;
        };
        let mut visited: BTreeSet<String> = BTreeSet::new();
        let self_call_needle = format!(" @{}(", fname);
        while visited.insert(lbl.clone()) {
            let Some(blines) = blocks.get(&lbl) else {
                break;
            };
            let mut next_jmp: Option<String> = None;
            for &bl in blines {
                let rhs = bl
                    .split_once('=')
                    .map(|(_, r)| r.trim())
                    .unwrap_or(bl);
                if (rhs.starts_with("call.") || rhs.starts_with("tailcall ") || rhs.starts_with("tailcall."))
                    && rhs.contains(&self_call_needle)
                {
                    return Err(format!(
                        "DEF-173 Kova KIR soundness error in `@{}`: unconditional self-call `{}` on entry path without any conditional branch (infinite recursion / self-branch)",
                        fname, bl
                    ));
                }
                if let Some(rest) = bl.strip_prefix("jmp ") {
                    let tgt = rest.trim().split('(').next().unwrap_or("").trim();
                    if !tgt.is_empty() {
                        next_jmp = Some(tgt.to_string());
                    }
                    break;
                }
                if bl.starts_with("br ")
                    || bl.starts_with("br.cold ")
                    || bl.starts_with("switch ")
                    || bl.starts_with("ret")
                    || bl.starts_with("trap")
                    || bl.starts_with("unreachable")
                {
                    break;
                }
            }
            if let Some(tgt) = next_jmp {
                lbl = tgt;
            } else {
                break;
            }
        }
    }
    Ok(())
}

/// Static KIR soundness validator (`DEF-208`): rejects any function that stores a stack
/// `agg_slot` (`%aggraw_*` -> `%mK`) inside a CFG loop block into a local stack slot whose
/// contents are dropped by a Perceus child-dropping destructor (`@__kova_drop_rec_*`,
/// `@__kova_drop_enum_*`, or `@__kova_drop_tuple_*`).
pub(crate) fn validate_module_no_loop_agg_slot_managed_store(kir_text: &str) -> Result<(), String> {
    let lines: Vec<&str> = kir_text.lines().collect();
    let mut i = 0usize;
    while i < lines.len() {
        let trimmed = lines[i].trim();
        let Some(rest) = trimmed.strip_prefix("fn @") else {
            i += 1;
            continue;
        };
        let fname = rest.split('(').next().unwrap_or("").trim();
        i += 1;
        let mut fn_lines: Vec<&str> = Vec::new();
        while i < lines.len() {
            let l = lines[i].trim();
            i += 1;
            if l == "}" {
                break;
            }
            if !l.is_empty() && !l.starts_with(';') {
                fn_lines.push(l);
            }
        }
        let mut blocks: BTreeMap<String, Vec<&str>> = BTreeMap::new();
        let mut cur_lbl: Option<String> = None;
        let mut agg_raws: BTreeSet<String> = BTreeSet::new();
        let mut agg_ptrs: BTreeSet<String> = BTreeSet::new();
        let mut load_from_slot: BTreeMap<String, String> = BTreeMap::new();
        let mut managed_drop_slots: BTreeSet<String> = BTreeSet::new();
        for &bl in &fn_lines {
            if let Some(lbl_str) = parse_kir_block_label(bl) {
                let lbl = lbl_str.to_string();
                blocks.entry(lbl.clone()).or_default();
                cur_lbl = Some(lbl);
                continue;
            }
            if let Some(lbl) = &cur_lbl {
                blocks.entry(lbl.clone()).or_default().push(bl);
            }
            if let Some((lhs_raw, rhs_raw)) = bl.split_once('=') {
                let lhs = lhs_raw.trim();
                let rhs = rhs_raw.trim();
                if lhs.starts_with("%aggraw_") && rhs.starts_with("stack_slot") {
                    agg_raws.insert(lhs.to_string());
                } else if let Some(after) = rhs.strip_prefix("ptr_add.ptr<as0> ") {
                    let base = after.split(',').next().unwrap_or("").trim();
                    if agg_raws.contains(base) {
                        agg_ptrs.insert(lhs.to_string());
                    }
                } else if let Some(after) = rhs.strip_prefix("load.ptr<as0> ") {
                    let src = after.split(',').next().unwrap_or("").trim();
                    if src.starts_with('%') {
                        load_from_slot.insert(lhs.to_string(), src.to_string());
                    }
                }
            } else if let Some(after) = bl.strip_prefix("call.void @__kova_drop_") {
                if (after.starts_with("rec_")
                    || after.starts_with("enum_")
                    || after.starts_with("tuple_"))
                    && let Some((_, arg_part)) = after.split_once('(')
                {
                    let arg = arg_part.trim_end_matches(')').trim();
                    if let Some(slot) = load_from_slot.get(arg) {
                        managed_drop_slots.insert(slot.clone());
                    }
                }
            }
        }
        if agg_ptrs.is_empty() || managed_drop_slots.is_empty() {
            continue;
        }
        let mut succs: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for (lbl, blines) in &blocks {
            let mut ss: Vec<String> = Vec::new();
            let push_tgt = |ss: &mut Vec<String>, raw: &str| {
                let t = raw.trim().split('(').next().unwrap_or("").trim();
                if !t.is_empty() && !ss.iter().any(|s| s == t) {
                    ss.push(t.to_string());
                }
            };
            for &bl in blines {
                if let Some(r) = bl.strip_prefix("jmp ") {
                    push_tgt(&mut ss, r);
                } else if let Some(r) = bl
                    .strip_prefix("br.cold ")
                    .or_else(|| bl.strip_prefix("br "))
                {
                    let mut parts = r.splitn(2, ',');
                    let _ = parts.next();
                    if let Some(rest_targets) = parts.next() {
                        // Parse `<lbl1>(...), <lbl2>(...)` safely even when args contain commas.
                        let mut depth = 0usize;
                        let mut split_at = None;
                        for (idx, ch) in rest_targets.char_indices() {
                            match ch {
                                '(' => depth += 1,
                                ')' => depth = depth.saturating_sub(1),
                                ',' if depth == 0 => {
                                    split_at = Some(idx);
                                    break;
                                }
                                _ => {}
                            }
                        }
                        if let Some(pos) = split_at {
                            push_tgt(&mut ss, &rest_targets[..pos]);
                            push_tgt(&mut ss, &rest_targets[pos + 1..]);
                        }
                    }
                } else if let Some(r) = bl.strip_prefix("switch ") {
                    if let Some((_, after_val)) = r.split_once(',') {
                        if let Some((def_part, cases_part)) = after_val.split_once('[') {
                            push_tgt(&mut ss, def_part.trim_end_matches(',').trim());
                            let inner = cases_part.trim_end_matches(']');
                            for seg in inner.split("=>").skip(1) {
                                push_tgt(&mut ss, seg);
                            }
                        }
                    }
                }
            }
            succs.insert(lbl.clone(), ss);
        }
        let mut loop_blocks: BTreeSet<String> = BTreeSet::new();
        for lbl in blocks.keys() {
            let mut seen: BTreeSet<String> = BTreeSet::new();
            let mut stack: Vec<String> = succs.get(lbl).cloned().unwrap_or_default();
            while let Some(cur) = stack.pop() {
                if &cur == lbl {
                    loop_blocks.insert(lbl.clone());
                    break;
                }
                if seen.insert(cur.clone())
                    && let Some(ns) = succs.get(&cur)
                {
                    stack.extend(ns.iter().cloned());
                }
            }
        }
        for lbl in &loop_blocks {
            let Some(blines) = blocks.get(lbl) else {
                continue;
            };
            for &bl in blines {
                if let Some(after) = bl.strip_prefix("store ") {
                    let mut parts = after.split(',');
                    let dst_slot = parts.next().unwrap_or("").trim();
                    let stored_val = parts.next().unwrap_or("").trim();
                    if managed_drop_slots.contains(dst_slot) && agg_ptrs.contains(stored_val) {
                        return Err(format!(
                            "DEF-208 Kova KIR soundness error in `@{}`: loop block `{}` stores stack agg_slot `{}` into Perceus-managed local slot `{}` (re-executing constructor clobbers live children before overwrite drop)",
                            fname, lbl, stored_val, dst_slot
                        ));
                    }
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{
        validate_module_no_loop_agg_slot_managed_store, validate_module_no_stack_slot_tailcall,
    };

    #[test]
    fn def174_validator_allows_void_perceus_drop_on_stack_agg_slot_and_rejects_unsound_escapes() {
        // 1. Positive (exact Pivot `@taut_fn_call_m3_stdlib_fn` pattern): non-escaping stack
        //    `agg_slot` tuple (`ptr[-8] == -2`) dropped via 1-arg `call.void @__kova_drop_tuple_*`,
        //    alongside an unrelated branch that emits `tailcall`.
        let ok_tuple_drop_and_tc = "\
fn @taut_fn_call_m3_stdlib_fn(i64, ptr<as0>) -> (ptr<as0>) cc(c) {
entry(i64 %sid, ptr<as0> %args):
    %aggraw_365 = stack_slot.noescape.ptr<as0> 24, align 8
    %agg1_365 = const.i64 -2
    store %aggraw_365, %agg1_365, align 8
    %agg8_365 = const.i64 8
    %m365 = ptr_add.ptr<as0> %aggraw_365, %agg8_365
    %c940 = const.i64 940
    %ge = icmp.sge.i1 %sid, %c940
    br %ge, bb1(), bb2()
bb1():
    tailcall @taut_fn_call_m3_data_stdlib_fn(%sid, %args)
bb2():
    call.void @__kova_drop_tuple__Option_Int___Option_Int__(%m365)
    ret %args
}
";
        validate_module_no_stack_slot_tailcall(ok_tuple_drop_and_tc)
            .expect("DEF-174: 1-arg void Perceus tuple drop on stack agg_slot MUST allow tailcall");

        // 2. Positive: all 1-arg void Perceus destructor families + flat-POD cold trampolines
        //    (final read-copy src ptr arg only).
        let ok_all_void_drops_and_cold_pod = "\
fn @ok_drops_and_pod(i64, ptr<as0>) -> (ptr<as0>) cc(c) {
entry(i64 %k, ptr<as0> %xs):
    %r0 = stack_slot.noescape.ptr<as0> 24, align 8
    %c8 = const.i64 8
    %p0 = ptr_add.ptr<as0> %r0, %c8
    %pk = stack_slot.noescape.ptr<as0> 16, align 8
    %z = const.i64 0
    %eb = const.i64 16
    %go = icmp.eq.i1 %k, %z
    br %go, do_tc(), do_work()
do_tc():
    tailcall @finish(%xs)
do_work():
    call.void @__kova_drop_flat_shell(%p0)
    call.void @__kova_drop_rec_Box(%p0)
    call.void @__kova_drop_enum_Option_Text_(%p0)
    call.void @__kova_drop_list_Box(%p0)
    call.void @__kova_drop_chan_Box(%p0)
    %xs1 = call.ptr<as0> @__kova_cold_flat_pod_push(%xs, %eb, %pk)
    %xs2 = call.ptr<as0> @__kova_cold_flat_pod_set(%xs1, %z, %eb, %pk)
    ret %xs2
}
";
        validate_module_no_stack_slot_tailcall(ok_all_void_drops_and_cold_pod)
            .expect("DEF-174: 1-arg void Perceus drops and flat-POD cold src args MUST allow tailcall");

        // 3. Negative soundness control: stack `agg_slot` dropped via `@__kova_drop_tuple_*` AND
        //    ALSO passed directly to `tailcall` MUST STILL BE REJECTED!
        let bad_drop_then_tc_slot = "\
fn @bad_drop_then_tc(ptr<as0>) -> (ptr<as0>) cc(c) {
entry(ptr<as0> %x):
    %aggraw_1 = stack_slot.noescape.ptr<as0> 24, align 8
    %c8 = const.i64 8
    %m1 = ptr_add.ptr<as0> %aggraw_1, %c8
    call.void @__kova_drop_tuple__Option_Int___Option_Int__(%m1)
    tailcall @consume(%m1)
}
";
        let e_tc_arg = validate_module_no_stack_slot_tailcall(bad_drop_then_tc_slot)
            .expect_err("DEF-139: passing stack agg_slot to tailcall MUST remain rejected");
        assert!(e_tc_arg.contains("DEF-139"), "unexpected error: {e_tc_arg}");

        // 4. Negative soundness control: pointer-returning `@__kova_drop_pop_list_*` or forged
        //    value-returning `@__kova_drop_rec_*` MUST STILL BE REJECTED!
        let bad_pop_drop_ret = "\
fn @bad_pop_drop_ret(ptr<as0>) -> (ptr<as0>) cc(c) {
entry(ptr<as0> %x):
    %s = stack_slot.ptr<as0> 16, align 8
    %r = call.ptr<as0> @__kova_drop_pop_list_Box(%s)
    tailcall @consume(%x)
}
";
        let e_pop = validate_module_no_stack_slot_tailcall(bad_pop_drop_ret)
            .expect_err("DEF-139: pointer-returning __kova_drop_pop_list_* MUST remain rejected");
        assert!(e_pop.contains("DEF-139"), "unexpected error: {e_pop}");

        let bad_nonvoid_drop = "\
fn @bad_nonvoid_drop(ptr<as0>) -> (ptr<as0>) cc(c) {
entry(ptr<as0> %x):
    %s = stack_slot.ptr<as0> 16, align 8
    %r = call.ptr<as0> @__kova_drop_rec_Box(%s)
    tailcall @consume(%x)
}
";
        let e_nv = validate_module_no_stack_slot_tailcall(bad_nonvoid_drop)
            .expect_err("DEF-139: value-returning __kova_drop_rec_* MUST remain rejected");
        assert!(e_nv.contains("DEF-139"), "unexpected error: {e_nv}");

        // 5. Negative soundness control: user helper or multi-arg `__kova_drop_*` MUST remain
        //    rejected!
        let bad_user_drop = "\
fn @bad_user_drop(ptr<as0>) -> (ptr<as0>) cc(c) {
entry(ptr<as0> %x):
    %s = stack_slot.ptr<as0> 24, align 8
    call.void @taut_fn_user_drop(%s)
    tailcall @consume(%x)
}
";
        let e_usr = validate_module_no_stack_slot_tailcall(bad_user_drop)
            .expect_err("DEF-139: user helper taking stack_slot + tailcall MUST remain rejected");
        assert!(e_usr.contains("DEF-139"), "unexpected error: {e_usr}");

        let bad_multiarg_drop = "\
fn @bad_multiarg_drop(ptr<as0>) -> (ptr<as0>) cc(c) {
entry(ptr<as0> %x):
    %s = stack_slot.ptr<as0> 24, align 8
    call.void @__kova_drop_rec_Box(%s, %x)
    tailcall @consume(%x)
}
";
        let e_ma = validate_module_no_stack_slot_tailcall(bad_multiarg_drop)
            .expect_err("DEF-139: multi-arg __kova_drop_rec_* MUST remain rejected");
        assert!(e_ma.contains("DEF-139"), "unexpected error: {e_ma}");

        // 6. Negative soundness control: flat-POD value-word push (`_vals_`) copying a bitcast
        //    stack pointer into heap, OR stack slot passed as arg 0 (list handle) MUST remain
        //    rejected!
        let bad_pod_vals = "\
fn @bad_pod_vals(ptr<as0>) -> (ptr<as0>) cc(c) {
entry(ptr<as0> %xs):
    %s = stack_slot.ptr<as0> 8, align 8
    %b = stack_slot.ptr<as0> 8, align 8
    store %b, %s, align 8
    %si = load.i64 %b, align 8
    %z = const.i64 0
    %xs2 = call.ptr<as0> @__kova_mk_flat_pod_push_vals_2(%xs, %si, %z)
    tailcall @finish(%xs2)
}
";
        let e_vals = validate_module_no_stack_slot_tailcall(bad_pod_vals)
            .expect_err("DEF-139: __kova_mk_flat_pod_push_vals_* capturing stack ptr MUST remain rejected");
        assert!(e_vals.contains("DEF-139"), "unexpected error: {e_vals}");

        let bad_pod_arg0 = "\
fn @bad_pod_arg0(ptr<as0>) -> (ptr<as0>) cc(c) {
entry(ptr<as0> %src):
    %s = stack_slot.ptr<as0> 64, align 8
    %xs2 = call.ptr<as0> @__kova_mk_flat_pod_push_uniq_2(%s, %src)
    tailcall @finish(%xs2)
}
";
        let e_a0 = validate_module_no_stack_slot_tailcall(bad_pod_arg0)
            .expect_err("DEF-139: stack_slot passed as arg 0 list handle MUST remain rejected");
        assert!(e_a0.contains("DEF-139"), "unexpected error: {e_a0}");

        // 7. End-to-end MIR -> KIR emission regression reproducing exact Pivot `call_m3_stdlib_fn`:
        //    early tail-position call + stack-allocated `(Option[Int], Option[Int])` match tuple.
        let src = r#"
fn fallback_dispatch(sid Int, xs List[Int]) Result[Int, Text] {
    Ok(sid + len(xs))
}

fn next_opt(x Int) Option[Int] {
    if x > 0 { Some(x * 2) } else { None }
}

pub fn dispatch_with_tuple_match(sid Int, xs List[Int]) Result[Int, Text] {
    if sid >= 940 {
        return fallback_dispatch(sid, xs)
    }
    var acc = 0
    var i = 0
    while i < len(xs) {
        let k_opt = next_opt(xs[i])
        let v_opt = next_opt(xs[i] + 1)
        match (k_opt, v_opt) {
            (Some(kv), Some(vv)) => { acc = acc + kv + vv }
            _ => {}
        }
        i += 1
    }
    Ok(acc)
}

pub fn main() Int {
    let xs List[Int] = [1, 0, 3]
    let a = match dispatch_with_tuple_match(950, xs) {
        Ok(v) => v
        Err(_) => -1
    }
    let b = match dispatch_with_tuple_match(10, xs) {
        Ok(v) => v
        Err(_) => -1
    }
    a + b
}
"#;
        let prog = taut_syntax::parse(src).expect("parse DEF-174 lowering test");
        let rep = taut_verify::check_program(&prog);
        assert!(rep.ok, "DEF-174 verify failed: {:?}", rep.diagnostics);
        let (mir, meta) =
            crate::prepare_ssa_mir_and_meta_for_kova(&prog, &rep, None).expect("prep DEF-174 MIR");
        let kir = crate::emit_kir_from_mir(
            &mir,
            &crate::KirEmitOptions {
                module_name: "def174_tuple_drop_and_tailcall".into(),
                meta: Some(meta),
                ..crate::KirEmitOptions::default()
            },
        )
        .expect("DEF-174 KIR emit + fail-closed DEF-139 validator MUST pass");

        let marker = "fn @taut_fn_dispatch_with_tuple_match(";
        let start = kir
            .kir_text
            .find(marker)
            .unwrap_or_else(|| panic!("expected `{marker}` in KIR:\n{}", kir.kir_text));
        let rest = &kir.kir_text[start..];
        let end = rest.find("\n}\n").unwrap_or(rest.len());
        let body = &rest[..end];
        assert!(
            body.contains("tailcall @taut_fn_fallback_dispatch("),
            "DEF-174: expected preserved tailcall in `dispatch_with_tuple_match`:\n{body}"
        );
        assert!(
            body.contains("call.void @__kova_drop_tuple_"),
            "DEF-174: expected Perceus tuple drop helper call on stack agg_slot:\n{body}"
        );
    }

    #[test]
    fn def174_r2_validator_rejects_tainted_flat_pod_src_and_capturing_kova_taut_helpers() {
        // P1-4: A `stack_slot` that has another `stack_slot` pointer stored into it (`tainted_slots`)
        // MUST NOT be exempted as a flat-POD read-copy `src` (neither directly nor via `ptr_add`).
        let bad_tainted_cold = "\
fn @bad_tainted_cold(ptr<as0>) -> (ptr<as0>) cc(c) {
entry(ptr<as0> %xs):
    %inner = stack_slot.ptr<as0> 8, align 8
    %pkbuf = stack_slot.ptr<as0> 16, align 8
    store %pkbuf, %inner, align 8
    %w = const.i64 16
    %xs2 = call.ptr<as0> @__kova_cold_flat_pod_push(%xs, %w, %pkbuf)
    tailcall @finish(%xs2)
}
";
        assert!(
            validate_module_no_stack_slot_tailcall(bad_tainted_cold)
                .expect_err("P1-4: tainted stack_slot in __kova_cold_flat_pod_push MUST be rejected")
                .contains("DEF-139")
        );

        let bad_tainted_derived = "\
fn @bad_tainted_derived(ptr<as0>) -> (ptr<as0>) cc(c) {
entry(ptr<as0> %xs):
    %inner = stack_slot.ptr<as0> 8, align 8
    %pkbuf = stack_slot.ptr<as0> 16, align 8
    store %pkbuf, %inner, align 8
    %z = const.i64 0
    %alias = ptr_add.ptr<as0> %pkbuf, %z
    %xs2 = call.ptr<as0> @__kova_mk_flat_pod_push_2(%xs, %alias)
    tailcall @finish(%xs2)
}
";
        assert!(
            validate_module_no_stack_slot_tailcall(bad_tainted_derived)
                .expect_err("P1-4: ptr_add alias of tainted stack_slot MUST be rejected")
                .contains("DEF-139")
        );

        let bad_tainted_rt_pod = "\
fn @bad_tainted_rt_pod(ptr<as0>) -> (ptr<as0>) cc(c) {
entry(ptr<as0> %xs):
    %inner = stack_slot.ptr<as0> 8, align 8
    %pkbuf = stack_slot.ptr<as0> 16, align 8
    store %pkbuf, %inner, align 8
    %w = const.i64 16
    %xs2 = call.ptr<as0> @kova_taut_flat_pod_push(%xs, %w, %pkbuf)
    tailcall @finish(%xs2)
}
";
        assert!(
            validate_module_no_stack_slot_tailcall(bad_tainted_rt_pod)
                .expect_err("P1-4: tainted stack_slot in kova_taut_flat_pod_push MUST be rejected")
                .contains("DEF-139")
        );

        // Positive P1-4: untainted scratch slot with scalar value stored into it is safe.
        let ok_untainted_pod = "\
fn @ok_untainted_pod(ptr<as0>, i64) -> (ptr<as0>) cc(c) {
entry(ptr<as0> %xs, i64 %v):
    %pkbuf = stack_slot.noescape.ptr<as0> 16, align 8
    store %pkbuf, %v, align 8
    %w = const.i64 16
    %xs2 = call.ptr<as0> @kova_taut_flat_pod_push(%xs, %w, %pkbuf)
    tailcall @finish(%xs2)
}
";
        validate_module_no_stack_slot_tailcall(ok_untainted_pod)
            .expect("P1-4 positive: untainted stack_slot in kova_taut_flat_pod_push must pass");

        // P1-5: Capturing/storing/unknown `kova_taut_*` helpers MUST be rejected!
        for (label, call_line) in [
            ("push_ptr", "%r = call.ptr<as0> @kova_taut_push_ptr(%xs, %s)"),
            ("index_set_ptr", "%r = call.ptr<as0> @kova_taut_index_set_ptr(%xs, %z, %s)"),
            ("closure_set", "call.void @kova_taut_closure_set(%xs, %z, %s)"),
            ("cell_set_val", "call.void @kova_taut_cell_set_val(%xs, %s)"),
            ("cell_alloc", "%r = call.ptr<as0> @kova_taut_cell_alloc(%z, %s)"),
            ("box_dyn", "%r = call.ptr<as0> @kova_taut_box_dyn(%s, %z, %z)"),
            ("ptr_write", "call.void @kova_taut_ptr_write_i64(%xs, %s)"),
            ("ensure_unique", "%r = call.ptr<as0> @kova_taut_ensure_unique(%s)"),
            ("unknown_kova_taut", "%r = call.ptr<as0> @kova_taut_future_capture(%s)"),
            ("prefix_spoof_mark_list", "call.void @kova_taut_mark_list_records_shared_capture(%s)"),
            ("prefix_spoof_rc_share", "call.void @kova_taut_rc_inc_and_share_list_if_rec_shared_capture(%xs, %s)"),
            ("prefix_spoof_ptr_read", "%r = call.i64 @kova_taut_ptr_read_capture(%s)"),
            ("prefix_spoof_vol_read", "%r = call.i64 @kova_taut_volatile_read_capture(%s)"),
        ] {
            let kir = format!(
                "fn @bad_{label}(ptr<as0>) -> (i64) cc(c) {{\n\
                 entry(ptr<as0> %xs):\n\
                     %s = stack_slot.ptr<as0> 16, align 8\n\
                     %z = const.i64 0\n\
                     {call_line}\n\
                     tailcall @finish(%z)\n\
                 }}\n"
            );
            let err = validate_module_no_stack_slot_tailcall(&kir).expect_err(&format!(
                "P1-5: capturing kova_taut helper `{label}` MUST be rejected with DEF-139"
            ));
            assert!(err.contains("DEF-139"), "unexpected error for `{label}`: {err}");
        }

        // R3 P1 (tainted load alias): `store %buf, %inner` -> zero-offset `ptr_add` alias -> `load`
        // MUST propagate `stack_regs` through `tainted_slot_regs` and reject `tailcall`!
        let bad_load_via_alias = "\
fn @bad_load_via_alias() -> (ptr<as0>) cc(c) {
entry():
    %inner = stack_slot.ptr<as0> 8, align 8
    %buf = stack_slot.ptr<as0> 8, align 8
    store %buf, %inner, align 8
    %z = const.i64 0
    %alias = ptr_add.ptr<as0> %buf, %z
    %loaded = load.ptr<as0> %alias, align 8
    tailcall @finish(%loaded)
}
";
        assert!(
            validate_module_no_stack_slot_tailcall(bad_load_via_alias)
                .expect_err("R3: load from ptr_add alias of tainted stack_slot MUST be rejected")
                .contains("DEF-139")
        );

        // Positive P1-5: genuinely non-capturing RC/query helpers stay allowed.
        let ok_rc_and_len = "\
fn @ok_rc_and_len(i64) -> (i64) cc(c) {
entry(i64 %n):
    %s = stack_slot.noescape.ptr<as0> 24, align 8
    call.void @kova_taut_rec_rc_inc(%s)
    %l = call.i64 @kova_taut_len(%s)
    %r = add.i64 %n, %l
    tailcall @finish(%r)
}
";
        validate_module_no_stack_slot_tailcall(ok_rc_and_len)
            .expect("P1-5 positive: non-capturing kova_taut_{rec_rc_inc,len} must remain allowed");
    }

    #[test]
    fn def173_rejects_unconditional_self_calling_wrapper_and_allows_branched_recursion() {
        use super::validate_module_no_unconditional_self_call;

        // Exact shape of the old broken `@taut_rotl64` wrapper (unconditional self-call!).
        let bad_rotl = "\
fn @taut_rotl64(i64, i64) -> (i64) cc(c) {
entry(i64 %x, i64 %n):
    %m = const.i64 63
    %k = and.i64 %n, %m
    %r = call.i64 @taut_rotl64(%x, %k)
    ret %r
}
";
        let err = validate_module_no_unconditional_self_call(bad_rotl)
            .expect_err("unconditional self-calling @taut_rotl64 MUST be rejected");
        assert!(err.contains("DEF-173") && err.contains("taut_rotl64"), "{err}");

        // Direct unconditional self tailcall across a jmp bridge must also be rejected,
        // including labels starting with `br` / `jmp` / `switch` (e.g., `bridge():`, `jmp_target:`).
        for lbl in ["go", "bridge", "jmp_target", "switch_entry"] {
            let bad_tail = format!(
                "fn @taut_rotr64(i64, i64) -> (i64) cc(c) {{\n\
                 entry(i64 %x, i64 %n):\n\
                     jmp {lbl}()\n\
                 {lbl}():\n\
                     tailcall @taut_rotr64(%x, %n)\n\
                 }}\n"
            );
            let err2 = validate_module_no_unconditional_self_call(&bad_tail)
                .unwrap_err();
            assert!(
                err2.contains("DEF-173") && err2.contains("taut_rotr64"),
                "unconditional self-tailcall through `{lbl}():` MUST be rejected, got: {err2}"
            );
        }

        // Legitimate recursive function with a base-case branch MUST pass.
        let ok_rec = "\
fn @fact(i64) -> (i64) cc(c) {
entry(i64 %n):
    %c1 = const.i64 1
    %done = icmp.sle.i1 %n, %c1
    br %done, base(), step()
base():
    ret %c1
step():
    %nm1 = sub.i64 %n, %c1
    %r = call.i64 @fact(%nm1)
    %p = mul.i64 %n, %r
    ret %p
}
";
        validate_module_no_unconditional_self_call(ok_rec)
            .expect("legitimate branched recursion must pass DEF-173 validator");
    }

    #[test]
    fn def208_validator_rejects_loop_agg_slot_managed_store_and_allows_non_loop() {
        let bad_loop_agg = "\
fn @check_loop(ptr<as0>) -> () cc(c) {
entry(ptr<as0> %p):
    %slot6 = stack_slot.noescape.ptr<as0> 8, align 8
    %aggraw_30 = stack_slot.ptr<as0> 40, align 8
    %c8 = const.i64 8
    %m30 = ptr_add.ptr<as0> %aggraw_30, %c8
    jmp bb1()
bb1():
    %c = const.i1 1
    br %c, bb2(), bb3()
bb2():
    %old = load.ptr<as0> %slot6, align 8
    call.void @__kova_drop_rec_Problem(%old)
    store %slot6, %m30, align 8
    jmp bb1()
bb3():
    %fin = load.ptr<as0> %slot6, align 8
    call.void @__kova_drop_rec_Problem(%fin)
    ret
}
";
        let err = validate_module_no_loop_agg_slot_managed_store(bad_loop_agg)
            .expect_err("DEF-208: storing stack agg_slot into managed Perceus slot inside a loop MUST fail closed");
        assert!(err.contains("DEF-208") && err.contains("%m30") && err.contains("%slot6"), "{err}");

        // Non-loop function storing stack agg_slot once into managed slot is safe.
        let ok_non_loop = "\
fn @check_once(ptr<as0>) -> () cc(c) {
entry(ptr<as0> %p):
    %slot6 = stack_slot.noescape.ptr<as0> 8, align 8
    %aggraw_30 = stack_slot.ptr<as0> 40, align 8
    %c8 = const.i64 8
    %m30 = ptr_add.ptr<as0> %aggraw_30, %c8
    store %slot6, %m30, align 8
    %fin = load.ptr<as0> %slot6, align 8
    call.void @__kova_drop_rec_Problem(%fin)
    ret
}
";
        validate_module_no_loop_agg_slot_managed_store(ok_non_loop)
            .expect("non-loop agg_slot store must pass DEF-208 validator");
    }
}
