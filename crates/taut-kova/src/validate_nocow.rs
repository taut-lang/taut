//! Static KIR Invariant Gate for `@mem.no_cow` Sole-Owned `inout` Projections (`DEF-215`).
//!
//! Fail-closed compile-time structural check (Check 7 of `validate_fn_kir_soundness`):
//! inside any `@mem.no_cow` function using the Taut runtime, an `inout`-rooted or moved-out
//! projection (`%p<pi>` loads, transitive field/index loads of `inout` roots, or
//! `mvs_cow.kova_move_out_loads` SSA values) MUST NOT emit an unconditional hot-path
//! `@kova_taut_rec_rc_inc` / `@kova_taut_rc_inc` (outside cold shared-fallback blocks
//! `mo_sh_*` / `tmo_sh_*` / `emo_sh_*` / `rclone_slow_*` / `eu_slow_*`) that flows directly
//! or through a temp stack slot into a uniqueness check (`ptr[-8]` check branching to
//! `rclone_slow_*` / `eu_slow_*` / `*mo_uniq_*` / `*mo_sh_*`, or `@kova_taut_ensure_unique` /
//! mutating COW runtime call) without an intervening release/overwrite.

use std::collections::{BTreeMap, BTreeSet};
use taut_mir::MirFunction;

use super::types::reg_name;
use super::validate::MvsCowInfo;

fn is_cold_shared_fallback_block(lbl: &str) -> bool {
    lbl.starts_with("mo_sh_")
        || lbl.starts_with("tmo_sh_")
        || lbl.starts_with("emo_sh_")
        || lbl.starts_with("rclone_slow_")
        || lbl.starts_with("eu_slow_")
}

fn is_uniqueness_branch_target(tok: &str) -> bool {
    tok.starts_with("rclone_slow_")
        || tok.starts_with("eu_slow_")
        || tok.starts_with("mo_uniq_")
        || tok.starts_with("mo_sh_")
        || tok.starts_with("tmo_uniq_")
        || tok.starts_with("tmo_sh_")
        || tok.starts_with("emo_uniq_")
        || tok.starts_with("emo_sh_")
}

fn is_uniqueness_or_cow_mut_callee(callee: &str) -> bool {
    matches!(
        callee,
        "kova_taut_ensure_unique"
            | "__kova_cold_ensure_unique"
            | "kova_taut_rc_is_unique"
            | "kova_taut_bytes_set"
            | "kova_taut_bytes_push"
            | "kova_taut_bytes_append"
            | "kova_taut_bytes_append_range"
            | "kova_taut_bytes_clear"
            | "kova_taut_bytes_write_u16_le"
            | "kova_taut_bytes_write_u32_le"
            | "kova_taut_bytes_write_u64_le"
            | "kova_taut_list_pop_shrink"
            | "kova_taut_list_clear"
            | "kova_taut_list_extend"
    ) || callee.starts_with("kova_taut_push_")
        || callee.starts_with("__kova_cold_push_")
        || callee.starts_with("__kova_mk_flat_pod_push_")
        || callee.starts_with("kova_taut_index_set_")
        || callee.starts_with("__kova_cold_index_set_")
        || callee.starts_with("__kova_mk_flat_pod_set_")
}

fn extract_call_callee_and_first_arg(expr: &str) -> Option<(&str, &str)> {
    let at_pos = expr.find('@')?;
    let after_at = &expr[at_pos + 1..];
    let lparen = after_at.find('(')?;
    let callee = after_at[..lparen].trim();
    let inner = after_at[lparen + 1..].strip_suffix(')')?;
    let first_arg = inner.split(',').next()?.trim();
    if first_arg.starts_with('%') {
        Some((callee, first_arg))
    } else {
        None
    }
}

fn alias_closure(seed: &str, alias_adj: &BTreeMap<String, Vec<String>>) -> BTreeSet<String> {
    let mut visited = BTreeSet::new();
    let mut stack = vec![seed.to_string()];
    while let Some(cur) = stack.pop() {
        if visited.insert(cur.clone())
            && let Some(ns) = alias_adj.get(&cur)
        {
            for n in ns {
                if !visited.contains(n) {
                    stack.push(n.clone());
                }
            }
        }
    }
    visited
}

/// Check 7: Fail-closed compile-time KIR gate for `@mem.no_cow` sole-owned `inout` roots.
pub(crate) fn validate_no_cow_inout_kir(
    fn_kir: &str,
    f: &MirFunction,
    mvs_cow: &MvsCowInfo,
    uses_taut_rt: bool,
) -> Result<(), String> {
    if !uses_taut_rt || !f.is_no_cow {
        return Ok(());
    }
    if f.inout_params.is_empty() && mvs_cow.kova_move_out_loads.is_empty() {
        return Ok(());
    }

    let mut inout_slots: BTreeSet<String> = BTreeSet::new();
    for &pi in &f.inout_params {
        inout_slots.insert(format!("%p{}", pi));
    }

    let mut inout_rooted: BTreeSet<String> = BTreeSet::new();
    for mv in mvs_cow.kova_move_out_loads.keys() {
        inout_rooted.insert(reg_name(*mv));
    }

    let mut alias_adj: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut consts: BTreeMap<String, i64> = BTreeMap::new();
    // ptr_reg -> (base_reg, optional exact const byte offset)
    let mut ptr_add_base: BTreeMap<String, (String, Option<i64>)> = BTreeMap::new();
    // hdr_reg / cmp_reg -> (base_ptr_reg, hdr_load_line)
    let mut hdr_flow_base: BTreeMap<String, (String, usize)> = BTreeMap::new();

    // Hot-path unconditional `rc_inc` tracking: reg -> (inc_line, inc_blk, inc_callee).
    let mut hot_inced: BTreeMap<String, (usize, String, &'static str)> = BTreeMap::new();
    let mut slot_hot_inced: BTreeMap<String, (usize, String, &'static str)> = BTreeMap::new();
    let mut slot_holds_inout_root: BTreeSet<String> = BTreeSet::new();

    let mut cur_blk = String::new();
    let mut in_cold = false;

    let check_not_hot_inced = |target: &str,
                               check_desc: &str,
                               chk_line: usize,
                               cur_blk: &str,
                               hot_inced: &BTreeMap<String, (usize, String, &'static str)>,
                               alias_adj: &BTreeMap<String, Vec<String>>|
     -> Result<(), String> {
        for a in alias_closure(target, alias_adj) {
            if let Some((inc_line, inc_blk, inc_callee)) = hot_inced.get(&a) {
                return Err(format!(
                    "Kova KIR @mem.no_cow validation failed (DEF-215) in `{}`: spurious hot-path `@{}` on sole-owned `inout` projection `{}` at line {} (block `{}`) precedes uniqueness check ({}) on `{}` at line {} (block `{}`)",
                    f.name,
                    inc_callee,
                    a,
                    inc_line,
                    inc_blk,
                    check_desc,
                    target,
                    chk_line,
                    cur_blk
                ));
            }
        }
        Ok(())
    };

    for (line_idx, raw) in fn_kir.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty()
            || crate::translation_validation::parse_kir_fn_def_header_sym(line).is_some()
            || line == "}"
        {
            continue;
        }
        if line.ends_with(':') {
            let lbl = line.split('(').next().unwrap_or("").trim().to_string();
            in_cold = is_cold_shared_fallback_block(&lbl);
            cur_blk = lbl;
            continue;
        }

        // Branch terminator: check if a `-8` header uniqueness check targets a CoW/move-out branch.
        if line.starts_with("br ") || line.starts_with("br.cold ") {
            if !in_cold {
                let rest = line
                    .strip_prefix("br.cold ")
                    .or_else(|| line.strip_prefix("br "))
                    .unwrap_or("");
                if let Some((cond_s, targets_s)) = rest.split_once(',') {
                    let cond = cond_s.trim();
                    let has_uniq_target = targets_s
                        .split(|c: char| !c.is_alphanumeric() && c != '_')
                        .any(is_uniqueness_branch_target);
                    if has_uniq_target
                        && let Some((base_reg, _)) = hdr_flow_base.get(cond)
                    {
                        check_not_hot_inced(
                            base_reg,
                            "ptr[-8] uniqueness branch",
                            line_idx,
                            &cur_blk,
                            &hot_inced,
                            &alias_adj,
                        )?;
                    }
                }
            }
            continue;
        }

        // Void calls: track hot-path `rc_inc` / `rec_rc_inc`, balancing drops, and void COW mutators.
        if line.starts_with("call.void ") {
            if let Some((callee, arg0)) = extract_call_callee_and_first_arg(line) {
                if !in_cold {
                    if matches!(callee, "kova_taut_rec_rc_inc" | "kova_taut_rc_inc") {
                        let closure = alias_closure(arg0, &alias_adj);
                        if closure.iter().any(|r| inout_rooted.contains(r)) {
                            let tag = if callee == "kova_taut_rec_rc_inc" {
                                "kova_taut_rec_rc_inc"
                            } else {
                                "kova_taut_rc_inc"
                            };
                            for r in closure {
                                hot_inced.insert(r, (line_idx, cur_blk.clone(), tag));
                            }
                        }
                    } else if callee == "kova_taut_rc_dec"
                        || callee == "kova_taut_rec_rc_dec_shared"
                        || callee.starts_with("__kova_drop_")
                    {
                        for r in alias_closure(arg0, &alias_adj) {
                            hot_inced.remove(&r);
                        }
                    } else if is_uniqueness_or_cow_mut_callee(callee) {
                        check_not_hot_inced(
                            arg0,
                            &format!("call @{}", callee),
                            line_idx,
                            &cur_blk,
                            &hot_inced,
                            &alias_adj,
                        )?;
                    }
                }
            }
            continue;
        }

        // Store instruction: propagate or clear slot-carried hot-inced & inout-root state.
        if let Some(rest) = line.strip_prefix("store ") {
            if !in_cold {
                let parts: Vec<&str> = rest.split(',').map(str::trim).collect();
                if parts.len() >= 2 && parts[0].starts_with('%') {
                    let slot = parts[0];
                    let val = parts[1];
                    let val_aliases = alias_closure(val, &alias_adj);
                    if val_aliases.iter().any(|r| inout_rooted.contains(r)) {
                        slot_holds_inout_root.insert(slot.to_string());
                    } else {
                        slot_holds_inout_root.remove(slot);
                    }
                    if let Some(info) = val_aliases.iter().find_map(|r| hot_inced.get(r).cloned()) {
                        slot_hot_inced.insert(slot.to_string(), info);
                    } else {
                        slot_hot_inced.remove(slot);
                    }
                }
            }
            continue;
        }

        // Value-defining instructions (`%dst = ...`).
        let Some((lhs, rhs)) = line.split_once(" = ") else {
            continue;
        };
        let dst = lhs.trim();
        let rhs = rhs.trim();

        if let Some(val_s) = rhs.strip_prefix("const.i64 ") {
            if let Ok(k) = val_s.trim().parse::<i64>() {
                consts.insert(dst.to_string(), k);
            }
            continue;
        }

        if let Some(src_s) = rhs
            .strip_prefix("freeze.ptr<as0> ")
            .or_else(|| rhs.strip_prefix("bitcast.ptr<as0> "))
        {
            let src = src_s.trim();
            alias_adj
                .entry(dst.to_string())
                .or_default()
                .push(src.to_string());
            alias_adj
                .entry(src.to_string())
                .or_default()
                .push(dst.to_string());
            let closure = alias_closure(src, &alias_adj);
            if closure.iter().any(|r| inout_rooted.contains(r)) {
                for r in &closure {
                    inout_rooted.insert(r.clone());
                }
            }
            if !in_cold
                && let Some(info) = closure.iter().find_map(|r| hot_inced.get(r).cloned())
            {
                hot_inced.insert(dst.to_string(), info);
            }
            continue;
        }

        if let Some(rest) = rhs.strip_prefix("ptr_add.ptr<as0> ")
            && let Some((base_s, off_s)) = rest.split_once(',')
        {
            let base = base_s.trim();
            let off_reg = off_s.trim();
            let off_k = consts.get(off_reg).copied();
            ptr_add_base.insert(dst.to_string(), (base.to_string(), off_k));
            continue;
        }

        if let Some(rest) = rhs
            .strip_prefix("load.ptr<as0> ")
            .or_else(|| rhs.strip_prefix("load.invariant.ptr<as0> "))
        {
            let src = rest.split(',').next().unwrap_or("").trim();
            let is_from_inout_slot = inout_slots.contains(src)
                || slot_holds_inout_root.contains(src)
                || ptr_add_base
                    .get(src)
                    .is_some_and(|(b, _)| inout_rooted.contains(b));
            if is_from_inout_slot {
                inout_rooted.insert(dst.to_string());
            }
            if !in_cold
                && let Some(info) = slot_hot_inced.get(src).cloned()
            {
                hot_inced.insert(dst.to_string(), info);
            }
            continue;
        }

        if let Some(rest) = rhs
            .strip_prefix("load.i64 ")
            .or_else(|| rhs.strip_prefix("load.invariant.i64 "))
        {
            let src = rest.split(',').next().unwrap_or("").trim();
            if let Some((base, Some(-8))) = ptr_add_base.get(src) {
                hdr_flow_base.insert(dst.to_string(), (base.clone(), line_idx));
            }
            continue;
        }

        if rhs.starts_with("icmp.") || rhs.starts_with("and.i1 ") || rhs.starts_with("or.i1 ") {
            if let Some((_, ops)) = rhs.split_once(' ') {
                for op in ops.split(',').map(str::trim) {
                    if let Some(flow) = hdr_flow_base.get(op).cloned() {
                        hdr_flow_base.insert(dst.to_string(), flow);
                        break;
                    }
                }
            }
            continue;
        }

        if rhs.starts_with("call.")
            && let Some((callee, arg0)) = extract_call_callee_and_first_arg(rhs)
        {
            if matches!(callee, "kova_taut_index_get_ptr" | "kova_taut_list_get_ptr")
                && alias_closure(arg0, &alias_adj)
                    .iter()
                    .any(|r| inout_rooted.contains(r))
            {
                inout_rooted.insert(dst.to_string());
            } else if !in_cold && is_uniqueness_or_cow_mut_callee(callee) {
                check_not_hot_inced(
                    arg0,
                    &format!("call @{}", callee),
                    line_idx,
                    &cur_blk,
                    &hot_inced,
                    &alias_adj,
                )?;
            }
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use taut_mir::{BasicBlock, BlockId, MirTerminator, MirType, MirVal};

    fn make_nocow_fn(is_no_cow: bool, inout_params: Vec<usize>) -> MirFunction {
        MirFunction {
            name: "step_nocow".to_string(),
            params: vec![("s".to_string(), "State".to_string())],
            param_types: vec![MirType::Any],
            inout_params,
            call_inout_writebacks: BTreeMap::new(),
            inout_move_out_loads: BTreeMap::new(),
            ret_ty: "Unit".to_string(),
            ret_mir_ty: MirType::Unit,
            is_arena: false,
            is_no_cow,
            is_fip: false,
            is_no_heap_alloc: false,
            is_checkfree: false,
            link_section: None,
            is_naked: false,
            is_used: false,
            blocks: vec![BasicBlock {
                id: BlockId(0),
                label: "entry".to_string(),
                params: Vec::new(),
                insts: Vec::new(),
                term: MirTerminator::Return(None),
            }],
            loops: vec![],
            val_types: BTreeMap::new(),
            val_int_widths: BTreeMap::new(),
            val_lines: BTreeMap::new(),
            val_spans: BTreeMap::new(),
            inst_spans: BTreeMap::new(),
            term_spans: BTreeMap::new(),
            val_origins: BTreeMap::new(),
            proved_no_overflow_vals: BTreeSet::new(),
            text_cmp_vals: BTreeSet::new(),
            unit_enum_eq_vals: BTreeSet::new(),
            local_types: BTreeMap::new(),
            local_type_names: BTreeMap::new(),
            val_type_names: BTreeMap::new(),
            local_stack_arrays: BTreeMap::new(),
            val_stack_arrays: BTreeMap::new(),
            last_use_move_nodes: BTreeSet::new(),
            stack_promoted_locals: BTreeSet::new(),
            fbip_reuse_pairs: BTreeMap::new(),
            async_frame_vars: BTreeSet::new(),
            folded_constants: 0,
            dce_removed: 0,
        }
    }

    #[test]
    fn def215_nocow_gate_accepts_clean_move_out_and_readonly_copy() {
        let f = make_nocow_fn(true, vec![0]);
        let mut mvs_cow = MvsCowInfo::default();
        mvs_cow.kova_move_out_loads.insert(MirVal(5), vec![MirVal(1)]);

        // Positive 1: Clean nested `inout` move-out (`rec_rc_inc` ONLY inside cold `mo_sh_*`).
        let clean_kir = "fn @taut_fn_step_nocow(ptr<as0>) -> () cc(c) {\n\
            entry(ptr<as0> %p0):\n\
                %m1 = load.ptr<as0> %p0, align 8\n\
                %foff = const.i64 8\n\
                %fptr = ptr_add.ptr<as0> %m1, %foff\n\
                %m5 = load.ptr<as0> %fptr, align 8\n\
                %m8 = const.i64 -8\n\
                %hp = ptr_add.ptr<as0> %m1, %m8\n\
                %h = load.i64 %hp, align 8\n\
                %c1 = const.i64 1\n\
                %u = icmp.eq.i1 %h, %c1\n\
                br %u, mo_uniq_0_0(), mo_sh_0_0()\n\
            mo_uniq_0_0():\n\
                %z = const.i64 0\n\
                store %fptr, %z, align 8\n\
                jmp mo_done_0_0()\n\
            mo_sh_0_0():\n\
                call.void @kova_taut_rec_rc_inc(%m5)\n\
                jmp mo_done_0_0()\n\
            mo_done_0_0():\n\
                %rm8 = const.i64 -8\n\
                %rhp = ptr_add.ptr<as0> %m5, %rm8\n\
                %rrc = load.i64 %rhp, align 8\n\
                %rc1 = const.i64 1\n\
                %rsh = icmp.ne.i1 %rrc, %rc1\n\
                br.cold %rsh, rclone_slow_0_1(), rclone_done_0_1(%m5)\n\
            rclone_slow_0_1():\n\
                jmp rclone_done_0_1(%m5)\n\
            rclone_done_0_1(ptr<as0> %rcur):\n\
                ret\n\
            }\n";
        validate_no_cow_inout_kir(clean_kir, &f, &mvs_cow, true)
            .expect("clean move-out with cold mo_sh rc_inc must pass");

        // Positive 2: Legitimate read-only snapshot copy of a sibling field (`s.a` gets `rc_inc`,
        // while uniqueness check runs on parent `s`, NOT on `s.a`) must NOT false-positive.
        let ro_copy_kir = "fn @taut_fn_step_nocow(ptr<as0>) -> () cc(c) {\n\
            entry(ptr<as0> %p0):\n\
                %m1 = load.ptr<as0> %p0, align 8\n\
                %foff = const.i64 8\n\
                %fptr = ptr_add.ptr<as0> %m1, %foff\n\
                %snap = load.ptr<as0> %fptr, align 8\n\
                call.void @kova_taut_rec_rc_inc(%snap)\n\
                %rm8 = const.i64 -8\n\
                %rhp = ptr_add.ptr<as0> %m1, %rm8\n\
                %rrc = load.i64 %rhp, align 8\n\
                %rc1 = const.i64 1\n\
                %rsh = icmp.ne.i1 %rrc, %rc1\n\
                br.cold %rsh, rclone_slow_0_0(), rclone_done_0_0(%m1)\n\
            rclone_slow_0_0():\n\
                jmp rclone_done_0_0(%m1)\n\
            rclone_done_0_0(ptr<as0> %rcur):\n\
                ret\n\
            }\n";
        validate_no_cow_inout_kir(ro_copy_kir, &f, &MvsCowInfo::default(), true)
            .expect("read-only copy of sibling field must not trigger false positive");
    }

    #[test]
    fn def215_nocow_gate_rejects_spurious_hot_rc_inc_before_uniqueness_check() {
        let f = make_nocow_fn(true, vec![0]);
        let mut mvs_cow = MvsCowInfo::default();
        mvs_cow.kova_move_out_loads.insert(MirVal(5), vec![MirVal(1)]);

        // Negative 1: Direct hot-path `@kova_taut_rec_rc_inc` on `inout` root before `rclone_slow_*`.
        let bad_direct = "fn @taut_fn_step_nocow(ptr<as0>) -> () cc(c) {\n\
            entry(ptr<as0> %p0):\n\
                %cur = load.ptr<as0> %p0, align 8\n\
                call.void @kova_taut_rec_rc_inc(%cur)\n\
                %rm8 = const.i64 -8\n\
                %rhp = ptr_add.ptr<as0> %cur, %rm8\n\
                %rrc = load.i64 %rhp, align 8\n\
                %rc1 = const.i64 1\n\
                %rsh = icmp.ne.i1 %rrc, %rc1\n\
                br.cold %rsh, rclone_slow_0_0(), rclone_done_0_0(%cur)\n\
            rclone_slow_0_0():\n\
                jmp rclone_done_0_0(%cur)\n\
            rclone_done_0_0(ptr<as0> %out):\n\
                ret\n\
            }\n";
        let err1 = validate_no_cow_inout_kir(bad_direct, &f, &MvsCowInfo::default(), true)
            .expect_err("must reject hot-path rec_rc_inc before rclone_slow on inout root");
        assert!(err1.contains("DEF-215"), "unexpected error: {}", err1);

        // Negative 2: Exact DEF-215a / DEF-199 shape — hot-path `rec_rc_inc(%m5)` on moved-out
        // `inout` projection stored into a temp slot `%s_io` and reloaded before `rclone_slow_*`.
        let bad_slot_roundtrip = "fn @taut_fn_step_nocow(ptr<as0>) -> () cc(c) {\n\
            entry(ptr<as0> %p0):\n\
                %s_io = stack_slot.noescape.ptr<as0> 8, align 8\n\
                %m1 = load.ptr<as0> %p0, align 8\n\
                %foff = const.i64 8\n\
                %fptr = ptr_add.ptr<as0> %m1, %foff\n\
                %m5 = load.ptr<as0> %fptr, align 8\n\
                call.void @kova_taut_rec_rc_inc(%m5)\n\
                store %s_io, %m5, align 8\n\
                %m6 = load.ptr<as0> %s_io, align 8\n\
                %rm8 = const.i64 -8\n\
                %rhp = ptr_add.ptr<as0> %m6, %rm8\n\
                %rrc = load.i64 %rhp, align 8\n\
                %rc1 = const.i64 1\n\
                %rsh = icmp.ne.i1 %rrc, %rc1\n\
                br.cold %rsh, rclone_slow_0_0(), rclone_done_0_0(%m6)\n\
            rclone_slow_0_0():\n\
                jmp rclone_done_0_0(%m6)\n\
            rclone_done_0_0(ptr<as0> %out):\n\
                ret\n\
            }\n";
        let err2 = validate_no_cow_inout_kir(bad_slot_roundtrip, &f, &mvs_cow, true)
            .expect_err("must reject hot-path rec_rc_inc flowing through temp slot into rclone_slow");
        assert!(err2.contains("DEF-215"), "unexpected error: {}", err2);

        // Negative 3: Hot-path `@kova_taut_rc_inc` on `inout` COW projection before `ensure_unique`.
        let bad_cow_eu = "fn @taut_fn_step_nocow(ptr<as0>) -> () cc(c) {\n\
            entry(ptr<as0> %p0):\n\
                %m1 = load.ptr<as0> %p0, align 8\n\
                %foff = const.i64 8\n\
                %fptr = ptr_add.ptr<as0> %m1, %foff\n\
                %m5 = load.ptr<as0> %fptr, align 8\n\
                call.void @kova_taut_rc_inc(%m5)\n\
                %u = call.ptr<as0> @kova_taut_ensure_unique(%m5)\n\
                ret\n\
            }\n";
        let err3 = validate_no_cow_inout_kir(bad_cow_eu, &f, &mvs_cow, true)
            .expect_err("must reject hot-path rc_inc before ensure_unique on inout projection");
        assert!(err3.contains("DEF-215"), "unexpected error: {}", err3);

        // Negative control: same KIR in a non-`@mem.no_cow` function passes.
        let non_nocow = make_nocow_fn(false, vec![0]);
        validate_no_cow_inout_kir(bad_direct, &non_nocow, &MvsCowInfo::default(), true)
            .expect("non-@mem.no_cow function must not be rejected by Check 7");
    }
}
