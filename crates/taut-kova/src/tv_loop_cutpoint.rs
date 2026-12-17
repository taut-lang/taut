//! Inductive 1-Step Loop-Cutpoint Equivalence for Unbounded Single-Loop MIR <-> KIR TV.
//! Extracted from `translation_validation.rs` to keep modules concise (`H15`).

use std::collections::BTreeMap;
use taut_mir::{MirFunction, MirInst, MirTerminator, MirType, MirVal};

use super::translation_validation::{
    BvExpr, KirTvStatus, MAX_STEPS, ParsedKirFn, canonical_param_bv, eval_kir_non_term_line,
    eval_kir_operand, eval_mir_inst, parse_kir_target_and_args, run_z3_equivalence_query,
    split_top_level_commas,
};
use super::tv_trap::{KirTvOptions, bv_bool, bv_or};

type MirSegResult = (Option<BTreeMap<String, BvExpr>>, Option<BvExpr>, BvExpr);
type KirSegResult = (Option<(BTreeMap<String, BvExpr>, Vec<BvExpr>)>, Option<BvExpr>, BvExpr);

/// Evaluates a loop-free MIR segment stopping at `stop_bb`, returning `(locals_at_stop, ret_val, trap)`.
#[allow(clippy::too_many_arguments)]
fn eval_mir_seg(
    f: &MirFunction,
    bb_idx: usize,
    stop_bb: Option<usize>,
    mut locals: BTreeMap<String, BvExpr>,
    mut vals: BTreeMap<MirVal, BvExpr>,
    mut trap: BvExpr,
    mir_fns: &BTreeMap<String, &MirFunction>,
    opts: &KirTvOptions,
    steps: usize,
) -> Result<MirSegResult, String> {
    if steps > MAX_STEPS {
        return Err("MIR cutpoint segment exceeded step limit".into());
    }
    if stop_bb == Some(bb_idx) {
        return Ok((Some(locals), None, bv_bool(trap)));
    }
    let bb = f
        .blocks
        .get(bb_idx)
        .ok_or_else(|| format!("invalid block {}", bb_idx))?;
    for inst in &bb.insts {
        if matches!(inst, MirInst::Trap { .. }) {
            return Ok((None, None, BvExpr::Const(1)));
        }
        eval_mir_inst(f, inst, &mut locals, &mut vals, &mut trap, mir_fns, opts, 0)?;
    }
    match &bb.term {
        MirTerminator::Return(Some(v)) => Ok((
            None,
            Some(vals.get(v).cloned().ok_or("missing ret")?.simplify()),
            bv_bool(trap),
        )),
        MirTerminator::Return(None) => Ok((None, Some(BvExpr::Const(0)), bv_bool(trap))),
        MirTerminator::Jump { target, args } => {
            if stop_bb == Some(target.0 as usize) {
                return Ok((Some(locals), None, bv_bool(trap)));
            }
            let tbb = &f.blocks[target.0 as usize];
            for (bp, av) in tbb.params.iter().zip(args.iter()) {
                vals.insert(bp.val, vals.get(av).cloned().ok_or("missing arg")?);
            }
            eval_mir_seg(
                f,
                target.0 as usize,
                stop_bb,
                locals,
                vals,
                trap,
                mir_fns,
                opts,
                steps + 1,
            )
        }
        MirTerminator::Branch {
            cond,
            then_bb,
            then_args,
            else_bb,
            else_args,
        } => {
            let cv = vals.get(cond).cloned().ok_or("missing cond")?.simplify();
            let eval_arm = |tgt: usize, targs: &[MirVal], arm_trap: BvExpr| {
                let mut av = vals.clone();
                if stop_bb != Some(tgt) {
                    let tbb = &f.blocks[tgt];
                    for (bp, a) in tbb.params.iter().zip(targs.iter()) {
                        av.insert(bp.val, vals.get(a).cloned().ok_or("missing arm arg")?);
                    }
                }
                eval_mir_seg(
                    f,
                    tgt,
                    stop_bb,
                    locals.clone(),
                    av,
                    arm_trap,
                    mir_fns,
                    opts,
                    steps + 1,
                )
            };
            let is_pure_mir_trap_blk = |idx: usize| {
                stop_bb != Some(idx)
                    && f.blocks.get(idx).is_some_and(|b| {
                        b.insts.first().is_some_and(|i| matches!(i, MirInst::Trap { .. }))
                            || (b.insts.is_empty() && matches!(b.term, MirTerminator::Unreachable))
                    })
            };
            if is_pure_mir_trap_blk(then_bb.0 as usize) {
                let next_trap = bv_or(trap, bv_bool(cv));
                return eval_arm(else_bb.0 as usize, else_args, next_trap);
            }
            if is_pure_mir_trap_blk(else_bb.0 as usize) {
                let next_trap = bv_or(trap, BvExpr::BoolNot(Box::new(cv)).simplify());
                return eval_arm(then_bb.0 as usize, then_args, next_trap);
            }
            let (tl, tr, tt) = eval_arm(then_bb.0 as usize, then_args, trap.clone())?;
            let (el, er, et) = eval_arm(else_bb.0 as usize, else_args, trap)?;
            let merged_trap = bv_bool(BvExpr::Ite(Box::new(cv.clone()), Box::new(tt), Box::new(et)).simplify());
            match (tl, tr, el, er) {
                (Some(mut tm), None, Some(em), None) => {
                    for (k, ev) in em {
                        let tv = tm.get(&k).cloned().unwrap_or(BvExpr::Const(0));
                        tm.insert(k, BvExpr::Ite(Box::new(cv.clone()), Box::new(tv), Box::new(ev)).simplify());
                    }
                    Ok((Some(tm), None, merged_trap))
                }
                (None, Some(tv), None, Some(ev)) => Ok((
                    None,
                    Some(BvExpr::Ite(Box::new(cv), Box::new(tv), Box::new(ev)).simplify()),
                    merged_trap,
                )),
                (Some(tm), None, None, None) | (None, None, Some(tm), None) => {
                    Ok((Some(tm), None, merged_trap))
                }
                (None, Some(rv), None, None) | (None, None, None, Some(rv)) => {
                    Ok((None, Some(rv), merged_trap))
                }
                (None, None, None, None) => Ok((None, None, merged_trap)),
                _ => Err("mixed return/continue branch in MIR cutpoint".into()),
            }
        }
        MirTerminator::Unreachable => Ok((None, None, BvExpr::Const(1))),
    }
}

#[allow(clippy::too_many_arguments)]
fn eval_kir_seg(
    kfn: &ParsedKirFn,
    lbl: &str,
    stop_lbl: Option<&str>,
    mut regs: BTreeMap<String, BvExpr>,
    mut reg_widths: BTreeMap<String, u8>,
    mut slots: BTreeMap<String, BvExpr>,
    mut trap: BvExpr,
    kir_fns: &BTreeMap<String, ParsedKirFn>,
    steps: usize,
) -> Result<KirSegResult, String> {
    if steps > MAX_STEPS {
        return Err("KIR cutpoint segment exceeded step limit".into());
    }
    if stop_lbl == Some(lbl) {
        return Ok((Some((slots, Vec::new())), None, bv_bool(trap)));
    }
    let bb = kfn.blocks.get(lbl).ok_or("missing KIR block")?;
    for line in &bb.lines {
        if !eval_kir_non_term_line(line, &mut regs, &mut reg_widths, &mut slots, &mut trap, kir_fns, 0)? {
            continue;
        }
        if line == "ret" {
            return Ok((None, Some(BvExpr::Const(0)), bv_bool(trap)));
        }
        if let Some(rv) = line.strip_prefix("ret ") {
            return Ok((None, Some(eval_kir_operand(rv, &regs)?.simplify()), bv_bool(trap)));
        }
        if let Some(rest) = line.strip_prefix("jmp ") {
            let (tgt, args) = parse_kir_target_and_args(rest)?;
            let mut eval_args = Vec::with_capacity(args.len());
            for an in &args {
                eval_args.push(eval_kir_operand(an, &regs)?.simplify());
            }
            if stop_lbl == Some(tgt.as_str()) {
                return Ok((Some((slots, eval_args)), None, bv_bool(trap)));
            }
            let tbb = kfn.blocks.get(&tgt).ok_or("missing jmp target")?;
            let mut nregs = regs.clone();
            let mut nw = reg_widths.clone();
            for (pn, av) in tbb.params.iter().zip(eval_args.into_iter()) {
                nregs.insert(pn.clone(), av);
                nw.insert(pn.clone(), 64);
            }
            return eval_kir_seg(kfn, &tgt, stop_lbl, nregs, nw, slots, trap, kir_fns, steps + 1);
        }
        if let Some(rest) = line
            .strip_prefix("br.cold ")
            .or_else(|| line.strip_prefix("br "))
        {
            let parts = split_top_level_commas(rest);
            if parts.len() != 3 {
                return Err("malformed br".into());
            }
            let cv = eval_kir_operand(parts[0], &regs)?.simplify();
            let (t_lbl, t_args) = parse_kir_target_and_args(parts[1])?;
            let (e_lbl, e_args) = parse_kir_target_and_args(parts[2])?;
            let eval_arm = |tgt: &str, a_list: &[String], arm_trap: BvExpr| {
                let mut eval_args = Vec::with_capacity(a_list.len());
                for an in a_list {
                    eval_args.push(eval_kir_operand(an, &regs)?.simplify());
                }
                if stop_lbl == Some(tgt) {
                    return Ok((Some((slots.clone(), eval_args)), None, bv_bool(arm_trap)));
                }
                let mut nregs = regs.clone();
                let mut nw = reg_widths.clone();
                let tbb = kfn.blocks.get(tgt).ok_or("missing br target")?;
                for (pn, av) in tbb.params.iter().zip(eval_args.into_iter()) {
                    nregs.insert(pn.clone(), av);
                    nw.insert(pn.clone(), 64);
                }
                eval_kir_seg(
                    kfn,
                    tgt,
                    stop_lbl,
                    nregs,
                    nw,
                    slots.clone(),
                    arm_trap,
                    kir_fns,
                    steps + 1,
                )
            };
            let is_pure_trap_blk = |lbl_name: &str| {
                kfn.blocks.get(lbl_name).is_some_and(|b| {
                    b.lines.len() == 1
                        && (b.lines[0].starts_with("trap") || b.lines[0].starts_with("unreachable"))
                })
            };
            if is_pure_trap_blk(&t_lbl) {
                let next_trap = bv_or(trap, bv_bool(cv));
                return eval_arm(&e_lbl, &e_args, next_trap);
            }
            if is_pure_trap_blk(&e_lbl) {
                let next_trap = bv_or(trap, BvExpr::BoolNot(Box::new(cv)).simplify());
                return eval_arm(&t_lbl, &t_args, next_trap);
            }
            let (tl, tr, tt) = eval_arm(&t_lbl, &t_args, trap.clone())?;
            let (el, er, et) = eval_arm(&e_lbl, &e_args, trap)?;
            let merged_trap = bv_bool(BvExpr::Ite(Box::new(cv.clone()), Box::new(tt), Box::new(et)).simplify());
            return match (tl, tr, el, er) {
                (Some((mut tm, tpa)), None, Some((em, epa)), None) => {
                    for (k, ev) in em {
                        let tv = tm.get(&k).cloned().unwrap_or(BvExpr::Const(0));
                        tm.insert(k, BvExpr::Ite(Box::new(cv.clone()), Box::new(tv), Box::new(ev)).simplify());
                    }
                    let mpa: Vec<BvExpr> = tpa
                        .into_iter()
                        .zip(epa)
                        .map(|(t, e)| BvExpr::Ite(Box::new(cv.clone()), Box::new(t), Box::new(e)).simplify())
                        .collect();
                    Ok((Some((tm, mpa)), None, merged_trap))
                }
                (None, Some(tv), None, Some(ev)) => Ok((
                    None,
                    Some(BvExpr::Ite(Box::new(cv), Box::new(tv), Box::new(ev)).simplify()),
                    merged_trap,
                )),
                _ => Err("mixed return/continue branch in KIR cutpoint".into()),
            };
        }
        return Err(format!("unsupported KIR terminator in cutpoint `{}`", line));
    }
    Err("KIR cutpoint block lacked terminator".into())
}

/// Inductive 1-step loop-cutpoint `QF_BV` equivalence check for unbounded single-loop MIR <-> KIR.
/// Supports both stack-slot-carried and SSA block-parameter-carried KIR loops, including trap parity!
pub(crate) fn try_validate_kir_loop_cutpoint(
    mfn: &MirFunction,
    kfn: &ParsedKirFn,
    mir_fns: &BTreeMap<String, &MirFunction>,
    kir_fns: &BTreeMap<String, ParsedKirFn>,
    opts: &KirTvOptions,
) -> Result<Option<KirTvStatus>, String> {
    let mut mir_hdrs = Vec::new();
    for bb in &mfn.blocks {
        let tgts: Vec<usize> = match &bb.term {
            MirTerminator::Jump { target, .. } => vec![target.0 as usize],
            MirTerminator::Branch { then_bb, else_bb, .. } => {
                vec![then_bb.0 as usize, else_bb.0 as usize]
            }
            _ => vec![],
        };
        for t in tgts {
            if t <= bb.id.0 as usize && !mir_hdrs.contains(&t) {
                mir_hdrs.push(t);
            }
        }
    }
    if mir_hdrs.len() != 1 {
        return Ok(None);
    }
    let mir_hdr = mir_hdrs[0];

    let mut kir_hdrs = Vec::new();
    for (lbl, bb) in &kfn.blocks {
        let cur_ord = kfn.block_order[lbl];
        for l in &bb.lines {
            if let Some(rest) = l.strip_prefix("jmp ")
                && let Ok((tgt, _)) = parse_kir_target_and_args(rest)
                && let Some(&t_ord) = kfn.block_order.get(&tgt)
                && t_ord <= cur_ord
                && !kir_hdrs.contains(&tgt)
            {
                kir_hdrs.push(tgt);
            }
        }
    }
    if kir_hdrs.len() != 1 {
        return Ok(None);
    }
    let kir_hdr = &kir_hdrs[0];
    if !mfn.blocks[mir_hdr].params.is_empty() {
        return Ok(None);
    }

    // 1. Pre-header evaluation (entry -> loop header)
    let mut init_mir = BTreeMap::new();
    for (i, (pname, _)) in mfn.params.iter().enumerate() {
        let pty = mfn.param_types.get(i).copied().unwrap_or(MirType::Int);
        init_mir.insert(pname.clone(), canonical_param_bv(i, pty));
    }
    let Ok((Some(mir_pre), None, mir_pre_trap)) = eval_mir_seg(
        mfn,
        0,
        Some(mir_hdr),
        init_mir,
        BTreeMap::new(),
        BvExpr::Const(0),
        mir_fns,
        opts,
        0,
    ) else {
        return Ok(None);
    };
    let mut init_kregs = BTreeMap::new();
    for (i, p) in kfn.params.iter().enumerate() {
        let pty = mfn.param_types.get(i).copied().unwrap_or(MirType::Int);
        init_kregs.insert(p.clone(), canonical_param_bv(i, pty));
    }
    let Ok((Some((kir_pre_slots, kir_pre_pargs)), None, kir_pre_trap)) = eval_kir_seg(
        kfn,
        &kfn.entry_lbl,
        Some(kir_hdr),
        init_kregs.clone(),
        BTreeMap::new(),
        BTreeMap::new(),
        BvExpr::Const(0),
        kir_fns,
        0,
    ) else {
        return Ok(None);
    };

    // Unify KIR loop-carried state (both `%slot*` and header block params `%p*`) into one state map.
    let hdr_params = &kfn.blocks[kir_hdr].params;
    let mut kir_pre_state: BTreeMap<String, BvExpr> = kir_pre_slots.clone();
    for (pn, pv) in hdr_params.iter().zip(kir_pre_pargs.iter()) {
        kir_pre_state.insert(pn.clone(), pv.clone());
    }

    // Map each MIR loop-carried local to its corresponding KIR slot or header block param.
    // Ignore read-only MIR params that are kept directly in KIR entry param registers (`%p0..`).
    let mut mir_to_kstate: BTreeMap<String, String> = BTreeMap::new();
    let mut used_kkeys: Vec<String> = Vec::new();
    for (mname, mval) in &mir_pre {
        if let Some((kk, _)) = kir_pre_state
            .iter()
            .find(|(kk, kv)| !used_kkeys.contains(kk) && *kv == mval)
        {
            mir_to_kstate.insert(mname.clone(), kk.clone());
            used_kkeys.push(kk.clone());
        } else if matches!(mval, BvExpr::Param(_)) {
            // Read-only parameter kept directly in KIR `%p<i>` register.
            continue;
        }
    }
    if mir_to_kstate.is_empty() {
        return Ok(None);
    }

    let num_params = mfn.params.len();
    let var_names: Vec<String> = mir_to_kstate.keys().cloned().collect();
    let total_syms = num_params + var_names.len();
    let mut sym_mir = mir_pre.clone();
    let mut sym_kslots = kir_pre_slots.clone();
    let mut sym_kregs = init_kregs.clone();
    for (k, vn) in var_names.iter().enumerate() {
        let sym = BvExpr::Param(num_params + k);
        sym_mir.insert(vn.clone(), sym.clone());
        let kk = &mir_to_kstate[vn];
        if hdr_params.contains(kk) {
            sym_kregs.insert(kk.clone(), sym);
        } else {
            sym_kslots.insert(kk.clone(), sym);
        }
    }

    // 2. Evaluate header guard in both MIR and KIR
    let mut mh_locals = sym_mir.clone();
    let mut mh_vals = BTreeMap::new();
    let mut mh_trap = BvExpr::Const(0);
    for inst in &mfn.blocks[mir_hdr].insts {
        if eval_mir_inst(mfn, inst, &mut mh_locals, &mut mh_vals, &mut mh_trap, mir_fns, opts, 0).is_err() {
            return Ok(None);
        }
    }
    let MirTerminator::Branch { cond: mc, then_bb: m_body, else_bb: m_exit, .. } = &mfn.blocks[mir_hdr].term else {
        return Ok(None);
    };
    let Some(mir_cond) = mh_vals.get(mc).cloned().map(BvExpr::simplify) else {
        return Ok(None);
    };

    let mut kh_regs = sym_kregs.clone();
    let mut kh_widths = BTreeMap::new();
    let mut kh_slots = sym_kslots.clone();
    let mut kh_trap = BvExpr::Const(0);
    let mut kir_hdr_branch = None;
    for l in &kfn.blocks[kir_hdr].lines {
        match eval_kir_non_term_line(l, &mut kh_regs, &mut kh_widths, &mut kh_slots, &mut kh_trap, kir_fns, 0) {
            Ok(false) => continue,
            Ok(true) => {
                if let Some(rest) = l.strip_prefix("br.cold ").or_else(|| l.strip_prefix("br ")) {
                    let parts = split_top_level_commas(rest);
                    if parts.len() == 3
                        && let Ok(cv) = eval_kir_operand(parts[0], &kh_regs)
                        && let Ok((tb, ta)) = parse_kir_target_and_args(parts[1])
                        && let Ok((eb, ea)) = parse_kir_target_and_args(parts[2])
                    {
                        kir_hdr_branch = Some((cv.simplify(), tb, ta, eb, ea));
                    }
                }
                break;
            }
            Err(_) => return Ok(None),
        }
    }
    let Some((kir_cond, k_body, k_body_args, k_exit, k_exit_args)) = kir_hdr_branch else {
        return Ok(None);
    };

    let bind_edge = |tgt: &str, a_list: &[String], base_regs: &BTreeMap<String, BvExpr>| -> Option<BTreeMap<String, BvExpr>> {
        let tbb = kfn.blocks.get(tgt)?;
        let mut out = base_regs.clone();
        for (pn, an) in tbb.params.iter().zip(a_list.iter()) {
            out.insert(pn.clone(), eval_kir_operand(an, base_regs).ok()?);
        }
        Some(out)
    };
    let Some(k_body_regs) = bind_edge(&k_body, &k_body_args, &kh_regs) else {
        return Ok(None);
    };
    let Some(k_exit_regs) = bind_edge(&k_exit, &k_exit_args, &kh_regs) else {
        return Ok(None);
    };

    // 3. Evaluate 1-step body transition (body -> header)
    let Ok((Some(mir_next), None, mir_body_trap)) = eval_mir_seg(
        mfn,
        m_body.0 as usize,
        Some(mir_hdr),
        sym_mir.clone(),
        BTreeMap::new(),
        BvExpr::Const(0),
        mir_fns,
        opts,
        0,
    ) else {
        return Ok(None);
    };
    let Ok((Some((kir_next_slots, kir_next_pargs)), None, kir_body_trap)) = eval_kir_seg(
        kfn,
        &k_body,
        Some(kir_hdr),
        k_body_regs,
        BTreeMap::new(),
        sym_kslots.clone(),
        BvExpr::Const(0),
        kir_fns,
        0,
    ) else {
        return Ok(None);
    };
    let mut kir_next_state = kir_next_slots;
    for (pn, pv) in hdr_params.iter().zip(kir_next_pargs.iter()) {
        kir_next_state.insert(pn.clone(), pv.clone());
    }

    // 4. Evaluate post-loop exit (exit -> ret)
    let Ok((None, Some(mir_exit), mir_exit_trap)) = eval_mir_seg(
        mfn,
        m_exit.0 as usize,
        None,
        sym_mir,
        BTreeMap::new(),
        BvExpr::Const(0),
        mir_fns,
        opts,
        0,
    ) else {
        return Ok(None);
    };
    let Ok((None, Some(kir_exit), kir_exit_trap)) = eval_kir_seg(
        kfn,
        &k_exit,
        None,
        k_exit_regs,
        BTreeMap::new(),
        sym_kslots,
        BvExpr::Const(0),
        kir_fns,
        0,
    ) else {
        return Ok(None);
    };

    let mut uses_fp = mir_cond.uses_fp()
        || kir_cond.uses_fp()
        || mir_exit.uses_fp()
        || kir_exit.uses_fp()
        || mir_pre_trap.uses_fp()
        || kir_pre_trap.uses_fp()
        || mir_body_trap.uses_fp()
        || kir_body_trap.uses_fp()
        || mir_exit_trap.uses_fp()
        || kir_exit_trap.uses_fp();
    for vn in &var_names {
        let kk = &mir_to_kstate[vn];
        if mir_next[vn].uses_fp() || kir_next_state.get(kk).is_some_and(BvExpr::uses_fp) {
            uses_fp = true;
        }
    }

    let mut extra = String::new();
    extra.push_str(&format!(
        "(define-fun mir_cond () Bool (not (= {} #x0000000000000000)))\n",
        mir_cond.to_smt_kova()
    ));
    extra.push_str(&format!(
        "(define-fun kir_cond () Bool (not (= {} #x0000000000000000)))\n",
        kir_cond.to_smt_kova()
    ));
    extra.push_str(&format!("(define-fun mir_ret () (_ BitVec 64) {})\n", mir_exit.to_smt_kova()));
    extra.push_str(&format!("(define-fun kir_ret () (_ BitVec 64) {})\n", kir_exit.to_smt_kova()));
    extra.push_str(&format!("(define-fun mir_btrap () (_ BitVec 64) {})\n", mir_body_trap.to_smt_kova()));
    extra.push_str(&format!("(define-fun kir_btrap () (_ BitVec 64) {})\n", kir_body_trap.to_smt_kova()));

    let mut disjuncts = Vec::new();
    if mir_pre_trap != kir_pre_trap {
        disjuncts.push(format!("(not (= {} {}))", mir_pre_trap.to_smt_kova(), kir_pre_trap.to_smt_kova()));
    }
    if mh_trap != kh_trap {
        disjuncts.push(format!("(not (= {} {}))", mh_trap.to_smt_kova(), kh_trap.to_smt_kova()));
    }
    if mir_cond != kir_cond {
        disjuncts.push("(not (= mir_cond kir_cond))".to_string());
    }
    if mir_body_trap != kir_body_trap {
        disjuncts.push("(and mir_cond (not (= mir_btrap kir_btrap)))".to_string());
    }
    for vn in &var_names {
        let mn = &mir_next[vn];
        let Some(kn) = kir_next_state.get(&mir_to_kstate[vn]) else {
            return Ok(None);
        };
        if mn != kn {
            disjuncts.push(format!(
                "(and mir_cond (= mir_btrap #x0000000000000000) (not (= {} {})))",
                mn.to_smt_kova(),
                kn.to_smt_kova()
            ));
        }
    }
    if mir_exit_trap != kir_exit_trap {
        disjuncts.push(format!(
            "(and (not mir_cond) (not (= {} {})))",
            mir_exit_trap.to_smt_kova(),
            kir_exit_trap.to_smt_kova()
        ));
    }
    if mir_exit != kir_exit {
        disjuncts.push(format!(
            "(and (not mir_cond) (= {} #x0000000000000000) (not (= mir_ret kir_ret)))",
            mir_exit_trap.to_smt_kova()
        ));
    }

    let status = run_z3_equivalence_query(
        total_syms,
        uses_fp,
        &extra,
        &disjuncts,
        "mir_cond kir_cond mir_ret kir_ret mir_btrap kir_btrap",
    )?;
    Ok(Some(status))
}
