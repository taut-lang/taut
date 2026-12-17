//! MIR Verifier Milestone 4–5 Extension (`verify_program_via_mir_m5`).
//!
//! Extends the MIR CFG verifier (`taut_mir::lower_program_to_mir` + `verify_mir_fn`) with
//! strictly Fail-Closed Z3 SMT verification over:
//! 1. Arbitrarily nested records and record `where` invariants (assumed on params, proved on construction)
//! 2. Algebraic `enum` ADTs (`AllocEnum`, `EnumTagEq`, `EnumFieldLoad`) and tag-discriminated `match`
//! 3. `List[T]` length tracking (`len(xs) >= 0`) and mandatory bounds-safe indexing (`0 <= idx < len(xs)`)
//! 4. Exact IEEE-754 `Float`/`Float64` (`(_ FloatingPoint 11 53)`) and `Float32` (`(_ FloatingPoint 8 24)`)
//!    arithmetic with Fail-Closed `is_finite`/`NaN`/`Inf` enforcement
//! 5. Self-recursive `pure fn` with well-founded `@verify.decreases(measure)` termination + inductive `ensures`
//! 6. `inout` parameters with `old(...)` pre-state snapshots in `ensures`

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use taut_mir::{
    BlockId, MirFunction, MirInst, MirLoopInfo, MirProgram, MirTerminator, MirVal,
    lower_program_to_mir, verify::terminator_edges, verify_mir_fn,
};
use taut_syntax::*;

use crate::mir_verify::{
    I64_MAX_SMT, I64_MIN_SMT, MirFnVerifyResult, MirVerifyOutcome, MirVerifyReport,
    conjoin_cond, encode_cast_int_smt, encode_wrap64_add, encode_wrap64_neg,
    encode_wrap64_sub,
};


use crate::smt::{SmtOutcome, SmtSort, encode_smt_tdiv, encode_smt_tmod, smt_ident, solve_raw_smtlib};

mod contracts;
mod smt_builder;
mod verify_fn;

use contracts::*;
pub(super) use smt_builder::M5Ctx;
use smt_builder::*;
pub(super) use verify_fn::verify_single_fn_m5;

/// Runs Milestone 4–5 MIR verification across every top-level function in `program`.
pub fn verify_program_via_mir_m5(program: &Program) -> MirVerifyReport {
    let mono_owned;
    let program = if taut_syntax::closure_mono::program_has_fn_params(program) {
        let mut p = program.clone();
        taut_syntax::closure_mono::monomorphize_non_escaping_closures(&mut p);
        mono_owned = p;
        &mono_owned
    } else {
        program
    };
    let mir_prog: MirProgram = lower_program_to_mir(program);
    let mut decl_map = BTreeMap::new();
    let mut type_aliases = BTreeMap::new();
    let mut records = BTreeMap::new();
    let mut enums = BTreeMap::new();
    let mut bitfields = BTreeMap::new();
    let mut consts = BTreeMap::new();
    let has_bf = program.items.iter().any(|it| matches!(it, Item::Bitfield(_)));
    let bf_eng = if has_bf {
        Some(taut_syntax::layout::LayoutEngine::from_program(program))
    } else {
        None
    };
    for item in &program.items {
        match item {
            Item::Fn(f) => {
                decl_map.insert(f.name.clone(), f);
            }
            Item::Impl(imp) if imp.type_params.is_empty() => {
                let tname = imp.target_ty.display_name();
                if !tname.contains('[') {
                    for m in &imp.methods {
                        if m.type_params.is_empty() && !m.is_ghost {
                            decl_map.insert(format!("{}.{}", tname, m.name), m);
                        }
                    }
                }
            }
            Item::TypeAlias(ta) => {
                type_aliases.insert(ta.name.clone(), ta);
            }
            Item::Record(r) => {
                records.insert(r.name.clone(), r);
            }
            Item::Enum(e) => {
                enums.insert(e.name.clone(), e);
            }
            Item::Bitfield(bf) => {
                if let Some(ref eng) = bf_eng
                    && let Some(bfl) = eng.bitfield_layout(&bf.name)
                {
                    bitfields.insert(bf.name.clone(), bfl);
                }
            }
            Item::Const(c) if !c.is_mutable_static() => {
                consts.insert(c.name.clone(), c);
            }
            _ => {}
        }
    }
    let ctx = M5Ctx {
        decl_map: &decl_map,
        type_aliases: &type_aliases,
        records: &records,
        enums: &enums,
        bitfields: &bitfields,
        consts: &consts,
    };
    let mut results = Vec::new();
    for mf in &mir_prog.functions {
        let Some(decl) = decl_map.get(&mf.name).copied() else {
            continue;
        };
        let outcome = verify_single_fn_m5(decl, mf, &ctx, false);
        results.push(MirFnVerifyResult {
            fn_name: mf.name.clone(),
            outcome,
        });
    }
    MirVerifyReport { results }
}

pub(super) fn verify_single_fn_via_mir_m5_hybrid(
    decl: &FnDecl,
    mf: &MirFunction,
    ctx: &M5Ctx<'_>,
) -> MirVerifyOutcome {
    verify_single_fn_m5(decl, mf, ctx, true)
}

fn extract_list_elem_preds(ty: &TypeExpr, ctx: &M5Ctx<'_>) -> Vec<Expr> {
    if let TypeExpr::Named { name, args, .. } = ty {
        if name == "List" && args.len() == 1 {
            if let Ok((_, preds)) = resolve_m5_type(&args[0], ctx, 0) {
                return preds;
            }
        }
    }
    Vec::new()
}

fn extract_enum_variant_preds(ty: &TypeExpr, ctx: &M5Ctx<'_>) -> Vec<(usize, Vec<Expr>)> {
    if let TypeExpr::Named { name, args, .. } = ty {
        if name == "Option" && args.len() == 1 {
            if let Ok((_, preds)) = resolve_m5_type(&args[0], ctx, 0) {
                if !preds.is_empty() {
                    return vec![(0, preds)];
                }
            }
        } else if name == "Result" && args.len() == 2 {
            let mut out = Vec::new();
            if let Ok((_, opreds)) = resolve_m5_type(&args[0], ctx, 0) {
                if !opreds.is_empty() {
                    out.push((0, opreds));
                }
            }
            if let Ok((_, epreds)) = resolve_m5_type(&args[1], ctx, 0) {
                if !epreds.is_empty() {
                    out.push((1, epreds));
                }
            }
            return out;
        }
    }
    Vec::new()
}

fn collect_local_list_elem_preds(
    blk: &Block,
    ctx: &M5Ctx<'_>,
    out: &mut BTreeMap<String, Vec<Expr>>,
) {
    for stmt in &blk.stmts {
        match stmt {
            Stmt::Let { name, ty: Some(t), .. } => {
                let preds = extract_list_elem_preds(t, ctx);
                if !preds.is_empty() {
                    out.insert(name.clone(), preds);
                }
            }
            Stmt::Expr { expr, .. } => {
                if let ExprKind::If { then_block, else_branch, .. } = &expr.kind {
                    collect_local_list_elem_preds(then_block, ctx, out);
                    if let Some(eb) = else_branch {
                        if let ExprKind::Block(eblk) = &eb.kind {
                            collect_local_list_elem_preds(eblk, ctx, out);
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

fn shape_has_record_invariant(shape: &M5Shape, ctx: &M5Ctx<'_>) -> bool {
    match shape {
        M5Shape::Record { name, fields } => {
            if let Some(rd) = ctx.records.get(name) {
                if !rd.where_clauses.is_empty()
                    || rd.fields.iter().any(|f| f.predicate.is_some())
                {
                    return true;
                }
            }
            fields.values().any(|fs| shape_has_record_invariant(fs, ctx))
        }
        M5Shape::Enum { variants, .. } => variants
            .iter()
            .any(|(_, ps)| ps.iter().any(|p| shape_has_record_invariant(p, ctx))),
        M5Shape::Tuple(es) => es.iter().any(|e| shape_has_record_invariant(e, ctx)),
        M5Shape::List { elem } => shape_has_record_invariant(elem, ctx),
        _ => false,
    }
}

fn m5_detect_unit_for_idx_slot(mf: &MirFunction, lp: &MirLoopInfo) -> Option<String> {
    let hdr_bb = mf.blocks.get(lp.hdr_bb.0 as usize)?;
    if !hdr_bb.label.starts_with("for_hdr") {
        return None;
    }
    let idx_slot = hdr_bb.insts.iter().find_map(|inst| match inst {
        MirInst::LoadLocal { name, .. } if name.starts_with("__for_idx") => Some(name.clone()),
        _ => None,
    })?;
    // Verify the only write to `idx_slot` inside `lp.loop_blocks` is a unit `+ 1` step in `for_step`.
    let mut step_writes = 0usize;
    for &bid in &lp.loop_blocks {
        let bb = mf.blocks.get(bid.0 as usize)?;
        for (i, inst) in bb.insts.iter().enumerate() {
            if let MirInst::StoreLocal { name, val } = inst
                && name == &idx_slot
            {
                if !bb.label.starts_with("for_step") {
                    return None;
                }
                let is_plus_one = i >= 2
                    && matches!(
                        (&bb.insts[i - 2], &bb.insts[i - 1]),
                        (
                            MirInst::ConstInt { dst: one_v, val: 1 },
                            MirInst::BinOp {
                                dst: add_v,
                                op,
                                rhs,
                                ..
                            }
                        ) if add_v == val && op == "Add" && rhs == one_v
                    );
                if !is_plus_one {
                    return None;
                }
                step_writes += 1;
            }
        }
    }
    (step_writes == 1).then_some(idx_slot)
}

fn m5_topological_order(mf: &MirFunction) -> Result<(Vec<usize>, BTreeMap<usize, usize>), String> {
    let mut loop_by_hdr: BTreeMap<usize, usize> = BTreeMap::new();
    let mut all_loop_blocks: BTreeSet<BlockId> = BTreeSet::new();
    for (li, lp) in mf.loops.iter().enumerate() {
        if lp.has_nested_loop {
            return Err("nested loop not supported in M5 MIR verifier".into());
        }
        if lp.has_break || lp.has_continue {
            return Err("loop with break/continue not supported in M5 MIR verifier".into());
        }
        if lp.cond_has_side_effect_or_exit {
            return Err("loop condition with side effects not supported in M5 MIR verifier".into());
        }
        if lp.invariants.is_empty() {
            return Err("loop without explicit `invariant` clause not supported in M5 MIR verifier".into());
        }
        if lp.decreases.is_none() && m5_detect_unit_for_idx_slot(mf, lp).is_none() {
            return Err("loop without explicit `decreases` (or unit-step `for`) not supported in M5 MIR verifier".into());
        }
        let hdr_idx = lp.hdr_bb.0 as usize;
        if loop_by_hdr.insert(hdr_idx, li).is_some() {
            return Err("duplicate loop header block in MIR".into());
        }
        for &b in &lp.loop_blocks {
            if !all_loop_blocks.insert(b) {
                return Err("overlapping loop blocks not supported in M5 MIR verifier".into());
            }
        }
    }
    let n = mf.blocks.len();
    let mut indeg = vec![0usize; n];
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (bi, bb) in mf.blocks.iter().enumerate() {
        for (target, _) in terminator_edges(&bb.term) {
            let ti = target.0 as usize;
            if ti < n {
                if let Some(&li) = loop_by_hdr.get(&ti)
                    && mf.loops[li].loop_blocks.contains(&BlockId(bi as u32))
                {
                    continue;
                }
                adj[bi].push(ti);
                indeg[ti] += 1;
            }
        }
    }
    let mut q = VecDeque::new();
    for (bi, &d) in indeg.iter().enumerate() {
        if d == 0 {
            q.push_back(bi);
        }
    }
    let mut topo = Vec::with_capacity(n);
    while let Some(u) = q.pop_front() {
        topo.push(u);
        for &v in &adj[u] {
            indeg[v] -= 1;
            if indeg[v] == 0 {
                q.push_back(v);
            }
        }
    }
    if topo.len() != n {
        return Err("CFG has cycle not covered by declared M5 loops".into());
    }
    Ok((topo, loop_by_hdr))
}

fn build_m5_loop_env(
    slots: &BTreeMap<String, M5Sym>,
    var_map: &BTreeMap<String, String>,
) -> BTreeMap<String, M5Sym> {
    let mut env = slots.clone();
    for (src_name, slot_name) in var_map {
        if let Some(sv) = slots.get(slot_name) {
            env.insert(src_name.clone(), sv.clone());
        }
    }
    env
}


fn parse_smt_int_literal(s: &str) -> Option<i64> {
    let t = s.trim();
    if let Ok(v) = t.parse::<i64>() {
        return Some(v);
    }
    if let Some(inner) = t.strip_prefix("(- ").and_then(|r| r.strip_suffix(')')) {
        if let Ok(mag) = inner.trim().parse::<u64>() {
            if mag == (1u64 << 63) {
                return Some(i64::MIN);
            }
            if mag < (1u64 << 63) {
                return Some(-(mag as i64));
            }
        }
    }
    None
}

fn u64_norm_smt(term: &str, bits: u8, signed: bool) -> String {
    if bits == 64 && !signed {
        term.to_string()
    } else if let Ok(v) = term.parse::<u64>() {
        v.to_string()
    } else {
        format!("(mod {} 18446744073709551616)", term)
    }
}

fn encode_m5_bv64_binop(
    bv_op: &str,
    l: &str,
    r: &str,
    unsigned_out: bool,
    b: &mut M5SmtBuilder,
) -> String {
    let lbv = b.bv64_of(l);
    let rbv = b.bv64_of(r);
    let bv = b.bind_fresh("bv", "(_ BitVec 64)", format!("({} {} {})", bv_op, lbv, rbv));
    let expr = if unsigned_out {
        format!("(bv2nat {})", bv)
    } else {
        format!(
            "(ite (bvslt {} #x0000000000000000) (- (bv2nat {}) 18446744073709551616) (bv2nat {}))",
            bv, bv, bv
        )
    };
    let bvi = b.bind_fresh("bvi", "Int", expr);
    b.bv_terms.insert(bvi.clone(), bv);
    bvi
}

/// For any integer `x` and positive integers `k, M` with `k | M`, Euclidean modulo satisfies
/// `(mod (mod x M) k) == (mod x k)`. Unwraps a top-level `(mod <inner> <M>)` when `<M>` is a
/// positive numeral divisible by `modulus`.
pub(super) fn strip_redundant_outer_mod(term: &str, modulus: u128) -> &str {
    let mut cur = term.trim();
    while let Some(rest) = cur.strip_prefix("(mod ").and_then(|s| s.strip_suffix(')')) {
        let Some((inner, big_m_str)) = rest.rsplit_once(' ') else {
            break;
        };
        let mut depth = 0i32;
        let mut balanced = true;
        for ch in inner.chars() {
            match ch {
                '(' => depth += 1,
                ')' => {
                    depth -= 1;
                    if depth < 0 {
                        balanced = false;
                        break;
                    }
                }
                _ => {}
            }
        }
        if !balanced || depth != 0 {
            break;
        }
        let Ok(big_m) = big_m_str.parse::<u128>() else {
            break;
        };
        if modulus > 0 && big_m >= modulus && big_m % modulus == 0 {
            cur = inner.trim();
        } else {
            break;
        }
    }
    cur
}

fn encode_m5_mir_binop(
    op: &str,
    lv: M5Sym,
    rv: M5Sym,
    rc: &str,
    b: &mut M5SmtBuilder,
    obligations: &mut Vec<(String, String)>,
    mul_obligations: &mut Vec<(String, String)>,
) -> Result<M5Sym, String> {
    match (lv, rv) {
        (
            M5Sym::Int {
                term: l,
                bits: lb,
                signed: ls,
            },
            M5Sym::Int {
                term: r,
                bits: rb,
                signed: rs,
            },
        ) => {
            let is_u64 = (lb == 64 && !ls) || (rb == 64 && !rs);
            match op {
            "Add" | "+" => {
                // When both operands have provably non-negative bitmasks whose sum stays `< 2^63`,
                // `l + r` cannot overflow either signed i64 or unsigned u64 — emit plain LIA `(+ l r)`
                // with zero wrap-branch `ite` and propagate the resulting non-negative mask!
                if let (Some(ml), Some(mr)) = (b.bit_mask_of(&l), b.bit_mask_of(&r))
                    && (ml as u128) + (mr as u128) < (1u128 << 63)
                {
                    let sum_max = ml + mr;
                    let term = b.bind_fresh("add", "Int", format!("(+ {} {})", l, r));
                    let out_mask = if (ml & mr) == 0 {
                        ml | mr
                    } else if sum_max == 0 {
                        0
                    } else {
                        u64::MAX >> sum_max.leading_zeros()
                    };
                    if out_mask < (1u64 << 63) {
                        b.nonneg_bit_masks.insert(term.clone(), out_mask);
                    }
                    return Ok(M5Sym::Int {
                        term,
                        bits: 64,
                        signed: !is_u64,
                    });
                }
                let expr = if is_u64 {
                    format!(
                        "(let ((__us (+ {} {}))) (ite (>= __us 18446744073709551616) (- __us 18446744073709551616) __us))",
                        l, r
                    )
                } else {
                    encode_wrap64_add(&l, &r)
                };
                let term = b.bind_fresh("add", "Int", expr);
                Ok(M5Sym::Int {
                    term,
                    bits: 64,
                    signed: !is_u64,
                })
            }
            "Sub" | "-" => {
                let expr = if is_u64 {
                    format!(
                        "(let ((__ud (- {} {}))) (ite (< __ud 0) (+ __ud 18446744073709551616) __ud))",
                        l, r
                    )
                } else {
                    encode_wrap64_sub(&l, &r)
                };
                let term = b.bind_fresh("sub", "Int", expr);
                Ok(M5Sym::Int {
                    term,
                    bits: 64,
                    signed: !is_u64,
                })
            }
            "Mul" | "*" => {
                let l_lit = parse_smt_int_literal(&l);
                let r_lit = parse_smt_int_literal(&r);
                if l_lit.is_none() && r_lit.is_none() {
                    b.uses_nia = true;
                }
                if l_lit == Some(0) || r_lit == Some(0) {
                    return Ok(M5Sym::Int {
                        term: "0".into(),
                        bits: 64,
                        signed: !is_u64,
                    });
                }
                let prod = b.bind_fresh("mul", "Int", format!("(* {} {})", l, r));
                let mut statically_in_range = false;
                if let Some((ml, c)) = b
                    .bit_mask_of(&l)
                    .zip(r_lit.filter(|&k| k > 0))
                    .or_else(|| b.bit_mask_of(&r).zip(l_lit.filter(|&k| k > 0)))
                {
                    let max_prod = (ml as u128) * (c as u128);
                    if max_prod < (1u128 << 63) {
                        statically_in_range = true;
                        let cu = c as u64;
                        let out_mask = if cu.is_power_of_two() {
                            ml << cu.trailing_zeros()
                        } else {
                            let mp = max_prod as u64;
                            if mp == 0 { 0 } else { u64::MAX >> mp.leading_zeros() }
                        };
                        if out_mask < (1u64 << 63) {
                            b.nonneg_bit_masks.insert(prod.clone(), out_mask);
                        }
                    }
                }
                if !statically_in_range {
                    let bound = if is_u64 {
                        format!("(and (<= 0 {}) (<= {} 18446744073709551615))", prod, prod)
                    } else {
                        format!("(and (<= {} {}) (<= {} {}))", I64_MIN_SMT, prod, prod, I64_MAX_SMT)
                    };
                    mul_obligations.push((
                        "integer multiplication overflow check".into(),
                        implies_cond(rc, &bound),
                    ));
                }
                Ok(M5Sym::Int {
                    term: prod,
                    bits: 64,
                    signed: !is_u64,
                })
            }
            "Div" | "/" => {
                if parse_smt_int_literal(&r).is_none() {
                    b.uses_nia = true;
                }
                obligations.push((
                    "integer division safety check (rhs != 0 && !(INT_MIN / -1))".into(),
                    implies_cond(
                        rc,
                        &format!(
                            "(and (not (= {} 0)) (not (and (= {} {}) (= {} (- 1)))))",
                            r, l, I64_MIN_SMT, r
                        ),
                    ),
                ));
                Ok(M5Sym::Int {
                    term: encode_smt_tdiv(&l, &r),
                    bits: 64,
                    signed: true,
                })
            }
            "Mod" | "%" => {
                if parse_smt_int_literal(&r).is_none() {
                    b.uses_nia = true;
                }
                obligations.push((
                    "integer modulo safety check (rhs != 0)".into(),
                    implies_cond(rc, &format!("(not (= {} 0))", r)),
                ));
                Ok(M5Sym::Int {
                    term: encode_smt_tmod(&l, &r),
                    bits: 64,
                    signed: true,
                })
            }
            "UDiv" => {
                if parse_smt_int_literal(&r).is_none() {
                    b.uses_nia = true;
                }
                let lu = u64_norm_smt(&l, lb, ls);
                let ru = u64_norm_smt(&r, rb, rs);
                obligations.push((
                    "unsigned 64-bit division safety check (rhs != 0)".into(),
                    implies_cond(rc, &format!("(not (= {} 0))", ru)),
                ));
                let term = b.bind_fresh("udiv", "Int", format!("(div {} {})", lu, ru));
                Ok(M5Sym::Int {
                    term,
                    bits: 64,
                    signed: false,
                })
            }
            "UMod" => {
                if parse_smt_int_literal(&r).is_none() {
                    b.uses_nia = true;
                }
                let lu = u64_norm_smt(&l, lb, ls);
                let ru = u64_norm_smt(&r, rb, rs);
                obligations.push((
                    "unsigned 64-bit modulo safety check (rhs != 0)".into(),
                    implies_cond(rc, &format!("(not (= {} 0))", ru)),
                ));
                let term = b.bind_fresh("umod", "Int", format!("(mod {} {})", lu, ru));
                Ok(M5Sym::Int {
                    term,
                    bits: 64,
                    signed: false,
                })
            }
            "BitAnd" | "&" => {
                if l == r {
                    return Ok(M5Sym::Int {
                        term: l,
                        bits: 64,
                        signed: !is_u64,
                    });
                }
                if let Some(m) = parse_smt_int_literal(&r) {
                    if m == 0 {
                        return Ok(M5Sym::Int {
                            term: "0".into(),
                            bits: 64,
                            signed: !is_u64,
                        });
                    }
                    if m > 0 && m <= (1i64 << 60) && (m & (m + 1)) == 0 {
                        if let Some(ml) = b.bit_mask_of(&l)
                            && (ml & !(m as u64)) == 0
                        {
                            return Ok(M5Sym::Int {
                                term: l,
                                bits: 64,
                                signed: !is_u64,
                            });
                        }
                        let modulus = (m as u128) + 1;
                        let base_l = strip_redundant_outer_mod(&l, modulus);
                        let term = b.bind_fresh("band", "Int", format!("(mod {} {})", base_l, modulus));
                        let out_mask = b
                            .bit_mask_of(&l)
                            .map(|ml| ml & (m as u64))
                            .unwrap_or(m as u64);
                        b.nonneg_bit_masks.insert(term.clone(), out_mask);
                        return Ok(M5Sym::Int {
                            term,
                            bits: 64,
                            signed: !is_u64,
                        });
                    }
                    // Pure-LIA contiguous bitfield clear on a provably non-negative term:
                    // `l & !(((1 << w) - 1) << off) == l - (((l / 2^off) mod 2^w) * 2^off)`.
                    if m < 0
                        && let Some(ml) = b.bit_mask_of(&l)
                    {
                        let inv = !(m as u64);
                        if inv > 0 {
                            let off = inv.trailing_zeros();
                            let wmask = inv >> off;
                            if off <= 62 && wmask <= (1u64 << 60) && (wmask & (wmask + 1)) == 0 {
                                let wmod = (wmask as u128) + 1;
                                let clear_expr = if off == 0 {
                                    format!("(- {} (mod {} {}))", l, l, wmod)
                                } else {
                                    let mult = 1u128 << off;
                                    format!("(- {} (* (mod (div {} {}) {}) {}))", l, l, mult, wmod, mult)
                                };
                                let term = b.bind_fresh("bclr", "Int", clear_expr);
                                b.nonneg_bit_masks.insert(term.clone(), ml & (m as u64));
                                return Ok(M5Sym::Int {
                                    term,
                                    bits: 64,
                                    signed: !is_u64,
                                });
                            }
                        }
                    }
                }
                if let Some(m) = parse_smt_int_literal(&l) {
                    if m == 0 {
                        return Ok(M5Sym::Int {
                            term: "0".into(),
                            bits: 64,
                            signed: !is_u64,
                        });
                    }
                    if m > 0 && m <= (1i64 << 60) && (m & (m + 1)) == 0 {
                        if let Some(mr) = b.bit_mask_of(&r)
                            && (mr & !(m as u64)) == 0
                        {
                            return Ok(M5Sym::Int {
                                term: r,
                                bits: 64,
                                signed: !is_u64,
                            });
                        }
                        let modulus = (m as u128) + 1;
                        let base_r = strip_redundant_outer_mod(&r, modulus);
                        let term = b.bind_fresh("band", "Int", format!("(mod {} {})", base_r, modulus));
                        let out_mask = b
                            .bit_mask_of(&r)
                            .map(|mr| mr & (m as u64))
                            .unwrap_or(m as u64);
                        b.nonneg_bit_masks.insert(term.clone(), out_mask);
                        return Ok(M5Sym::Int {
                            term,
                            bits: 64,
                            signed: !is_u64,
                        });
                    }
                }
                b.uses_bv = true;
                let term = encode_m5_bv64_binop("bvand", &l, &r, is_u64, b);
                Ok(M5Sym::Int {
                    term,
                    bits: 64,
                    signed: !is_u64,
                })
            }
            "BitOr" | "|" => {
                if l == r || parse_smt_int_literal(&r) == Some(0) {
                    return Ok(M5Sym::Int {
                        term: l,
                        bits: 64,
                        signed: !is_u64,
                    });
                }
                if parse_smt_int_literal(&l) == Some(0) {
                    return Ok(M5Sym::Int {
                        term: r,
                        bits: 64,
                        signed: !is_u64,
                    });
                }
                // Sound pure-LIA disjoint bit-range OR:
                // if `0 <= l <= ml`, `0 <= r <= mr`, `(ml & mr) == 0`, and `(ml | mr) < 2^63`,
                // then binary addition has zero carry at every bit so `l | r == l + r` exactly!
                if let (Some(ml), Some(mr)) = (b.bit_mask_of(&l), b.bit_mask_of(&r))
                    && (ml & mr) == 0
                    && (ml | mr) < (1u64 << 63)
                {
                    let term = b.bind_fresh("bor", "Int", format!("(+ {} {})", l, r));
                    b.nonneg_bit_masks.insert(term.clone(), ml | mr);
                    return Ok(M5Sym::Int {
                        term,
                        bits: 64,
                        signed: !is_u64,
                    });
                }
                b.uses_bv = true;
                let term = encode_m5_bv64_binop("bvor", &l, &r, is_u64, b);
                Ok(M5Sym::Int {
                    term,
                    bits: 64,
                    signed: !is_u64,
                })
            }
            "BitXor" | "^" => {
                if l == r {
                    return Ok(M5Sym::Int {
                        term: "0".into(),
                        bits: 64,
                        signed: !is_u64,
                    });
                }
                if parse_smt_int_literal(&r) == Some(0) {
                    return Ok(M5Sym::Int {
                        term: l,
                        bits: 64,
                        signed: !is_u64,
                    });
                }
                if parse_smt_int_literal(&l) == Some(0) {
                    return Ok(M5Sym::Int {
                        term: r,
                        bits: 64,
                        signed: !is_u64,
                    });
                }
                b.uses_bv = true;
                let term = encode_m5_bv64_binop("bvxor", &l, &r, is_u64, b);
                Ok(M5Sym::Int {
                    term,
                    bits: 64,
                    signed: !is_u64,
                })
            }
            "Shl" | "<<" | "Shr" | ">>" | "UShr" => {
                obligations.push((
                    "shift amount in bounds (0 <= rhs < 64)".into(),
                    implies_cond(rc, &format!("(and (<= 0 {}) (< {} 64))", r, r)),
                ));
                let is_unsigned_shift = op == "UShr" || (is_u64 && matches!(op, "Shl" | "<<"));
                if let Some(k) = parse_smt_int_literal(&r)
                    && (0..=63).contains(&k)
                {
                    if k == 0 {
                        let term = if op == "UShr" {
                            u64_norm_smt(&l, lb, ls)
                        } else {
                            l
                        };
                        return Ok(M5Sym::Int {
                            term,
                            bits: 64,
                            signed: !is_unsigned_shift,
                        });
                    }
                    let mult = 1u128 << (k as u32);
                    if matches!(op, "Shl" | "<<") {
                        // When `l` has a known non-negative bitmask whose shifted value stays `< 2^63`,
                        // `l << k == l * 2^k` with zero wrapping or sign-bit fold.
                        if let Some(ml) = b.bit_mask_of(&l)
                            && (k as u32) < 63
                            && ((ml as u128) << (k as u32)) < (1u128 << 63)
                        {
                            let term = b.bind_fresh("shl", "Int", format!("(* {} {})", l, mult));
                            b.nonneg_bit_masks.insert(term.clone(), ml << (k as u32));
                            return Ok(M5Sym::Int {
                                term,
                                bits: 64,
                                signed: !is_unsigned_shift,
                            });
                        }
                        let raw = format!("(mod (* {} {}) 18446744073709551616)", l, mult);
                        let expr = if is_unsigned_shift {
                            raw
                        } else {
                            format!(
                                "(let ((__sh {})) (ite (>= __sh 9223372036854775808) (- __sh 18446744073709551616) __sh))",
                                raw
                            )
                        };
                        let term = b.bind_fresh("shl", "Int", expr);
                        return Ok(M5Sym::Int {
                            term,
                            bits: 64,
                            signed: !is_unsigned_shift,
                        });
                    } else if op == "UShr" {
                        let lu = u64_norm_smt(&l, lb, ls);
                        let term = b.bind_fresh("ushr", "Int", format!("(div {} {})", lu, mult));
                        return Ok(M5Sym::Int {
                            term,
                            bits: 64,
                            signed: false,
                        });
                    } else {
                        // Signed arithmetic right shift is exact Euclidean floor division by 2^k!
                        let term = b.bind_fresh("ashr", "Int", format!("(div {} {})", l, mult));
                        return Ok(M5Sym::Int {
                            term,
                            bits: 64,
                            signed: true,
                        });
                    }
                }
                b.uses_bv = true;
                let bv_op = match op {
                    "Shl" | "<<" => "bvshl",
                    "UShr" => "bvlshr",
                    _ => "bvashr",
                };
                let term = encode_m5_bv64_binop(bv_op, &l, &r, is_unsigned_shift, b);
                Ok(M5Sym::Int {
                    term,
                    bits: 64,
                    signed: !is_unsigned_shift,
                })
            }
            "Eq" | "==" => Ok(M5Sym::Bool(format!("(= {} {})", l, r))),
            "Ne" | "!=" => Ok(M5Sym::Bool(format!("(not (= {} {}))", l, r))),
            "Lt" | "<" => Ok(M5Sym::Bool(format!("(< {} {})", l, r))),
            "Le" | "<=" => Ok(M5Sym::Bool(format!("(<= {} {})", l, r))),
            "Gt" | ">" => Ok(M5Sym::Bool(format!("(> {} {})", l, r))),
            "Ge" | ">=" => Ok(M5Sym::Bool(format!("(>= {} {})", l, r))),
            "ULt" | "ULe" | "UGt" | "UGe" => {
                let lu = u64_norm_smt(&l, lb, ls);
                let ru = u64_norm_smt(&r, rb, rs);
                let pred = match op {
                    "ULt" => "<",
                    "ULe" => "<=",
                    "UGt" => ">",
                    _ => ">=",
                };
                Ok(M5Sym::Bool(format!("({} {} {})", pred, lu, ru)))
            }
            _ => Err(format!("unsupported int MIR binop `{}`", op)),
            }
        }
        (M5Sym::Bool(l), M5Sym::Bool(r)) => match op {
            "And" | "&&" => Ok(M5Sym::Bool(format!("(and {} {})", l, r))),
            "Or" | "||" => Ok(M5Sym::Bool(format!("(or {} {})", l, r))),
            "Eq" | "==" => Ok(M5Sym::Bool(format!("(= {} {})", l, r))),
            "Ne" | "!=" => Ok(M5Sym::Bool(format!("(not (= {} {}))", l, r))),
            _ => Err(format!("unsupported bool MIR binop `{}`", op)),
        },
        (
            M5Sym::Float {
                term: l,
                is_f32: lf,
            },
            M5Sym::Float {
                term: r,
                is_f32: rf,
            },
        ) => {
            b.uses_fp = true;
            let (lt, rt, is_f32) = if lf == rf {
                (l, r, lf)
            } else if lf {
                (l, format!("((_ to_fp 8 24) RNE {})", r), true)
            } else {
                (format!("((_ to_fp 8 24) RNE {})", l), r, true)
            };
            match op {
                "Add" | "+" => Ok(M5Sym::Float {
                    term: format!("(fp.add RNE {} {})", lt, rt),
                    is_f32,
                }),
                "Sub" | "-" => Ok(M5Sym::Float {
                    term: format!("(fp.sub RNE {} {})", lt, rt),
                    is_f32,
                }),
                "Mul" | "*" => Ok(M5Sym::Float {
                    term: format!("(fp.mul RNE {} {})", lt, rt),
                    is_f32,
                }),
                "Div" | "/" => {
                    let zero = format_fp_const(0.0, is_f32)?;
                    obligations.push((
                        "floating-point division by zero / non-finite denominator check".into(),
                        implies_cond(
                            rc,
                            &format!(
                                "(and (not (fp.isNaN {})) (not (fp.isInfinite {})) (not (fp.eq {} {})))",
                                rt, rt, rt, zero
                            ),
                        ),
                    ));
                    Ok(M5Sym::Float {
                        term: format!("(fp.div RNE {} {})", lt, rt),
                        is_f32,
                    })
                }
                "Eq" | "==" => Ok(M5Sym::Bool(format!("(fp.eq {} {})", lt, rt))),
                "Ne" | "!=" => Ok(M5Sym::Bool(format!("(not (fp.eq {} {}))", lt, rt))),
                "Lt" | "<" => Ok(M5Sym::Bool(format!("(fp.lt {} {})", lt, rt))),
                "Le" | "<=" => Ok(M5Sym::Bool(format!("(fp.leq {} {})", lt, rt))),
                "Gt" | ">" => Ok(M5Sym::Bool(format!("(fp.gt {} {})", lt, rt))),
                "Ge" | ">=" => Ok(M5Sym::Bool(format!("(fp.geq {} {})", lt, rt))),
                _ => Err(format!("unsupported float MIR binop `{}`", op)),
            }
        }
        (M5Sym::Text(l), M5Sym::Text(r)) => {
            b.uses_str = true;
            match op {
                "Eq" | "==" => Ok(M5Sym::Bool(format!("(= {} {})", l, r))),
                "Ne" | "!=" => Ok(M5Sym::Bool(format!("(not (= {} {}))", l, r))),
                "Concat" | "++" => Ok(M5Sym::Text(format!("(str.++ {} {})", l, r))),
                _ => Err(format!("unsupported Text MIR binop `{}`", op)),
            }
        }
        (
            M5Sym::List {
                elem_shape: le,
                len: ll,
                ..
            },
            M5Sym::List {
                elem_shape: re,
                len: rl,
                ..
            },
        ) if le == re && matches!(op, "Concat" | "++") => {
            b.uses_array = true;
            let combined_len = format!("(+ {} {})", ll, rl);
            let fresh_pfx = b.fresh("lcat");
            let fresh_list = b.declare_shape(&fresh_pfx, &M5Shape::List { elem: Box::new(le.clone()) }, false)?;
            if let M5Sym::List { len: flen, storage, elem_shape } = fresh_list {
                b.assert_formula(format!("(= {} {})", flen, combined_len));
                Ok(M5Sym::List {
                    elem_shape,
                    len: flen,
                    storage,
                })
            } else {
                Err("list concat shape error".into())
            }
        }
        (a, c) => Err(format!(
            "mismatched MIR binop operands {:?} vs {:?}",
            a.shape(),
            c.shape()
        )),
    }
}

fn encode_m5_list_push(list_sym: M5Sym, elem_sym: &M5Sym) -> Result<M5Sym, String> {
    let M5Sym::List {
        elem_shape,
        len,
        storage: M5ListStorage::Scalar(arr),
    } = list_sym
    else {
        return Err("push() on non-scalar List".into());
    };
    let nterm = match elem_sym {
        M5Sym::Int { term, .. } | M5Sym::Float { term, .. } => term.clone(),
        M5Sym::Bool(t) | M5Sym::Text(t) => t.clone(),
        _ => return Err("non-scalar push elem".into()),
    };
    Ok(M5Sym::List {
        elem_shape,
        len: format!("(+ {} 1)", len),
        storage: M5ListStorage::Scalar(format!("(store {} {} {})", arr, len, nterm)),
    })
}

#[cfg(test)]
mod wave6a_m5_closure_tests {
    use super::*;

    #[test]
    fn wave6a_mir_m5_closure_bitfield_quantifier_text_trycast_positive_and_negative() {
        let src = r#"
pub record CtrlFlags {
    mode    UInt8 : 4
    level   UInt8 : 3
    enabled Bool  : 1
}

// Positive controls (must all return MirVerifyOutcome::Proved)
pub pure fn bf_ok(m Int) CtrlFlags
    requires m >= 0 && m <= 15
    ensures result.mode == m && result.enabled == true
{
    var f = CtrlFlags { mode = m.as(UInt8), level = 2u8, enabled = true }
    f
}

pub pure fn bf_all_sym_ok(m Int, lvl Int, en Bool) CtrlFlags
    requires m >= 0 && m <= 15 && lvl >= 0 && lvl <= 7
    ensures result.mode == m && result.level == lvl && result.enabled == en
{
    CtrlFlags { mode = m.as(UInt8), level = lvl.as(UInt8), enabled = en }
}

pub pure fn bf_update_ok(m Int) Int
    requires m >= 0 && m <= 15
    ensures result == m
{
    var f = CtrlFlags { mode = 0u8, level = 1u8, enabled = false }
    f.mode = m.as(UInt8)
    f.enabled = true
    if f.enabled { f.mode.as(Int) } else { -1 }
}

pub pure fn quant_forall_ok(xs List[Int]) Int
    requires len(xs) >= 2 && (forall i in 0..len(xs): xs[i] >= 10)
    ensures result >= 10
{
    xs[1]
}

pub pure fn quant_exists_ok(n Int) Int
    requires n >= 3 && (exists i in 0..n: i == 2)
    ensures result >= 3
{
    n
}

pub pure fn text_concat_ok(a Text, b Text) Text
    ensures len(result) == len(a) + len(b)
{
    a ++ b
}

pub pure fn text_lit_eq_ok() Text
    ensures result == "hello" && len(result) == 5
{
    "he" ++ "llo"
}

pub pure fn text_match_ok(s Text) Int
    ensures result >= 0 && result <= 2
{
    match s {
        "ok" => 1
        "done" => 2
        _ => 0
    }
}

pub pure fn try_cast_ok(x Int) Int
    ensures result >= -1 && result <= 255
{
    match x.as?(UInt8) {
        Some(v) => v.as(Int)
        None => -1
    }
}

// Negative controls (must all fail closed with MirVerifyOutcome::Refuted)
pub pure fn bf_bad(m Int) CtrlFlags
    requires m >= 0 && m <= 14
    ensures result.mode == m + 1
{
    CtrlFlags { mode = m.as(UInt8), level = 0u8, enabled = true }
}

pub pure fn quant_bad(xs List[Int]) Int
    requires len(xs) >= 1 && (forall i in 0..len(xs): xs[i] >= 0)
    ensures result > 0
{
    xs[0]
}

pub pure fn text_concat_bad(a Text, b Text) Text
    ensures len(result) == len(a)
{
    a ++ b
}

pub pure fn text_match_bad(s Text) Int
    ensures result == 1
{
    match s {
        "ok" => 1
        _ => 0
    }
}

pub pure fn try_cast_bad(x Int) Int
    ensures result >= 0
{
    match x.as?(UInt8) {
        Some(v) => v.as(Int)
        None => -1
    }
}
"#;
        let prog = taut_syntax::parse(src).expect("parse wave6a m5 suite");
        let rep = verify_program_via_mir_m5(&prog);

        for ok_fn in [
            "bf_ok",
            "bf_all_sym_ok",
            "bf_update_ok",
            "quant_forall_ok",
            "quant_exists_ok",
            "text_concat_ok",
            "text_lit_eq_ok",
            "text_match_ok",
            "try_cast_ok",
        ] {
            assert_eq!(
                rep.outcome_of(ok_fn),
                Some(&MirVerifyOutcome::Proved),
                "positive M5 control `{}` must be Proved, got {:?}",
                ok_fn,
                rep.outcome_of(ok_fn)
            );
        }

        for bad_fn in [
            "bf_bad",
            "quant_bad",
            "text_concat_bad",
            "text_match_bad",
            "try_cast_bad",
        ] {
            assert!(
                matches!(rep.outcome_of(bad_fn), Some(MirVerifyOutcome::Refuted { .. })),
                "negative M5 control `{}` must be Refuted, got {:?}",
                bad_fn,
                rep.outcome_of(bad_fn)
            );
        }
    }

    #[test]
    fn ext_mir_verifier_proves_lists_floats_refined_records_bitwise_and_catches_bugs() {
        use crate::mir_verify::run_mir_hybrid_pass;
        let ok_prog = taut_syntax::parse(
            r#"
pub alias Positive = Int where self >= 1
pub alias NonNegative = Int where self >= 0
pub alias FiniteFloat = Float where is_finite(self)

pub record Box2D {
    min_x FiniteFloat where -1000.0 <= self && self <= 1000.0
    max_x FiniteFloat where -1000.0 <= self && self <= 1000.0
    where min_x <= max_x
}

pub pure fn box_width(b Box2D) Float
    ensures result >= 0.0
{
    b.max_x - b.min_x
}

pub pure fn fill_and_push_len(n Positive) Int
    ensures result == n + 1
{
    var xs = list_filled(n, 0.0)
    xs = push(xs, 1.0)
    len(xs)
}

pub pure fn mask_nonneg(x NonNegative, mask NonNegative) NonNegative {
    x & mask
}
"#,
        )
        .unwrap();
        let (diags, summary) = run_mir_hybrid_pass(&ok_prog);
        assert!(diags.is_empty(), "expected valid M5 MIR program to pass: {:?}", diags);
        assert!(
            summary.mir_proved >= 3,
            "expected >=3 functions proved via M5 MIR CFG, got: {:?}",
            summary
        );

        // IEEE-754 soundness regression: unbounded Float subtraction `-Inf - (-Inf) = NaN`
        // must NOT be falsely proved by MIR verifier!
        let nan_prog = taut_syntax::parse(
            r#"
pub record UnboundedBox {
    lo Float
    hi Float
    where lo <= hi
}
pub pure fn unsafe_width(b UnboundedBox) Float
    ensures result >= 0.0
{
    b.hi - b.lo
}
"#,
        )
        .unwrap();
        let (_nan_diags, nan_sum) = run_mir_hybrid_pass(&nan_prog);
        assert_eq!(nan_sum.mir_proved, 0, "M5 MIR must NOT falsely prove unbounded Float arithmetic");
    }

    #[test]
    fn r3_ext_mir_cast_u64_to_i64_wraps_signed_and_refutes_checkfree_neg_min() {
        let mut prog = taut_syntax::parse(
            r#"
import std.verify

@verify.checkfree
pub pure fn bad_ext_u64_wrap_neg(x Int) Int
    ensures true
{
    let u = wrapping { x.as!(UInt64) }
    let y = wrapping { u.as!(Int) }
    -y
}
"#,
        )
        .unwrap();
        taut_syntax::expand_program(&mut prog).unwrap();
        let rep = verify_program_via_mir_m5(&prog);
        let outcome = rep.outcome_of("bad_ext_u64_wrap_neg");
        assert!(
            matches!(outcome, Some(MirVerifyOutcome::Refuted { .. })),
            "M5 MIR MUST wrap u64->i64 signed and refute `-y` at i64::MIN, got: {:?}",
            outcome
        );
    }
}
