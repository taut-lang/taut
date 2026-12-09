//! Pure-Rust `taut-mir` -> Kova KIR v0.1 Lowering Pass.
//!
//! Maps Taut's verified Block-Parameter SSA MIR directly to Kova's canonical `.kir` format:
//! - Preserves formal overflow proofs (`proved_no_overflow` -> `add.nsw.i64` vs `add.ovf.i64`)
//! - Lowers local slots via entry-block `stack_slot.noescape.ptr<as0>` + typed `load`/`store`
//! - Automatically promotes directly-returned user calls with matching signatures to `tailcall`
//! - Lowers `__mir_assert` to conditional `br` -> `trap 1`
//! - Lowers scalar `print` intrinsics to universal Ring 1 `extern fn @kova_rt_*` declarations
//! - Fails closed cleanly on constructs outside Kova KIR v0.1's current scalar/stack core

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;
use taut_mir::{BasicBlock, BlockId, MirFunction, MirInst, MirProgram, MirTerminator, MirType, MirVal};

#[derive(Debug, Clone)]
pub struct KirEmitOptions {
    pub module_name: String,
    pub checked_overflow: bool,
    /// When true, renames `fn main` to `@taut_main` so a C host entry shim can provide `int main`.
    pub rename_main_for_c_entry: bool,
    /// Optional root functions for reachability pruning (e.g. `vec!["main"]`); `None` emits all.
    pub root_fns: Option<Vec<String>>,
}

impl Default for KirEmitOptions {
    fn default() -> Self {
        Self {
            module_name: "taut_mod".to_string(),
            checked_overflow: true,
            rename_main_for_c_entry: false,
            root_fns: None,
        }
    }
}

#[derive(Debug, Clone)]
pub struct KirModuleOutput {
    pub kir_text: String,
    pub entry_fn: Option<String>,
    pub entry_returns_unit: bool,
    pub entry_returns_bool: bool,
    pub emitted_fns: Vec<String>,
    pub extern_fns: Vec<String>,
    pub nsw_ops: usize,
    pub ovf_ops: usize,
    pub tailcalls: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum KirScalar {
    I64,
    I1,
}

impl KirScalar {
    fn kir_name(self) -> &'static str {
        match self {
            KirScalar::I64 => "i64",
            KirScalar::I1 => "i1",
        }
    }

    fn align(self) -> usize {
        match self {
            KirScalar::I64 => 8,
            KirScalar::I1 => 1,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum KirRet {
    Void,
    Scalar(KirScalar),
}

fn sanitize_kir_ident(name: &str) -> String {
    let mut out = String::with_capacity(name.len());
    for (i, ch) in name.chars().enumerate() {
        let ok = ch.is_ascii_alphanumeric() || ch == '_' || (i > 0 && ch == '.');
        if ok {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() || out.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        format!("fn_{}", out)
    } else {
        out
    }
}

fn mir_ty_to_kir_scalar(ty: MirType, ctx: &str) -> Result<KirScalar, String> {
    match ty {
        MirType::Int | MirType::Unit => Ok(KirScalar::I64),
        MirType::Bool => Ok(KirScalar::I1),
        MirType::Float => Err(format!(
            "Kova KIR v0.1 backend does not yet support Float ({ctx})"
        )),
        MirType::Text => Err(format!(
            "Kova KIR v0.1 backend does not yet support heap Text ({ctx})"
        )),
        MirType::Any => Err(format!(
            "Kova KIR v0.1 backend does not yet support dynamic/aggregate type `Any` ({ctx})"
        )),
    }
}

fn mir_ty_to_kir_ret(ty: MirType, ctx: &str) -> Result<KirRet, String> {
    match ty {
        MirType::Unit => Ok(KirRet::Void),
        other => Ok(KirRet::Scalar(mir_ty_to_kir_scalar(other, ctx)?)),
    }
}

#[derive(Debug, Clone)]
struct FnSig {
    kir_name: String,
    params: Vec<KirScalar>,
    ret: KirRet,
}

fn select_reachable_functions<'a>(
    mir: &'a MirProgram,
    root_fns: Option<&[String]>,
) -> Vec<&'a MirFunction> {
    let Some(roots) = root_fns else {
        return mir.functions.iter().collect();
    };
    let fn_map: BTreeMap<&str, &MirFunction> = mir
        .functions
        .iter()
        .map(|f| (f.name.as_str(), f))
        .collect();
    let mut visited: BTreeSet<&str> = BTreeSet::new();
    let mut queue: VecDeque<&str> = VecDeque::new();
    for r in roots {
        if fn_map.contains_key(r.as_str()) && visited.insert(r.as_str()) {
            queue.push_back(r.as_str());
        }
    }
    while let Some(name) = queue.pop_front() {
        let Some(mf) = fn_map.get(name) else {
            continue;
        };
        for bb in &mf.blocks {
            for inst in &bb.insts {
                if let MirInst::Call { callee, .. } = inst {
                    if fn_map.contains_key(callee.as_str()) && visited.insert(callee.as_str()) {
                        queue.push_back(callee.as_str());
                    }
                }
            }
        }
    }
    mir.functions
        .iter()
        .filter(|f| visited.contains(f.name.as_str()))
        .collect()
}

/// Infer concrete `KirScalar` for every `MirVal` and local variable slot in `f`.
fn infer_func_types(
    f: &MirFunction,
    sigs: &BTreeMap<String, FnSig>,
) -> Result<(BTreeMap<MirVal, KirScalar>, BTreeMap<String, KirScalar>), String> {
    let mut local_tys: BTreeMap<String, KirScalar> = BTreeMap::new();
    for ((pname, _), pty) in f.params.iter().zip(f.param_types.iter()) {
        let kt = mir_ty_to_kir_scalar(*pty, &format!("param `{}` of `{}`", pname, f.name))?;
        local_tys.insert(pname.clone(), kt);
    }
    for (lname, lty) in &f.local_types {
        if *lty != MirType::Any {
            let kt = mir_ty_to_kir_scalar(*lty, &format!("local `{}` of `{}`", lname, f.name))?;
            local_tys.entry(lname.clone()).or_insert(kt);
        }
    }

    let mut val_tys: BTreeMap<MirVal, KirScalar> = BTreeMap::new();
    for (v, ty) in &f.val_types {
        if *ty != MirType::Any {
            val_tys.insert(*v, mir_ty_to_kir_scalar(*ty, &format!("val %{} in `{}`", v.0, f.name))?);
        }
    }

    // Refine types from instructions & block params (2 passes handles StoreLocal -> LoadLocal).
    for _ in 0..3 {
        for bb in &f.blocks {
            for bp in &bb.params {
                if bp.ty != MirType::Any {
                    val_tys.insert(
                        bp.val,
                        mir_ty_to_kir_scalar(bp.ty, &format!("bb{} param in `{}`", bb.id.0, f.name))?,
                    );
                }
            }
            for inst in &bb.insts {
                match inst {
                    MirInst::ConstInt { dst, .. } | MirInst::ConstUnit { dst } => {
                        val_tys.insert(*dst, KirScalar::I64);
                    }
                    MirInst::ConstBool { dst, .. } => {
                        val_tys.insert(*dst, KirScalar::I1);
                    }
                    MirInst::CastInt { dst, .. } => {
                        val_tys.insert(*dst, KirScalar::I64);
                    }
                    MirInst::UnaryOp { dst, op, .. } => {
                        let kt = if op == "Not" { KirScalar::I1 } else { KirScalar::I64 };
                        val_tys.insert(*dst, kt);
                    }
                    MirInst::BinOp { dst, op, .. } => {
                        let kt = match op.as_str() {
                            "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" | "ULt" | "ULe" | "UGt"
                            | "UGe" | "And" | "Or" | "Implies" => KirScalar::I1,
                            _ => KirScalar::I64,
                        };
                        val_tys.insert(*dst, kt);
                    }
                    MirInst::StoreLocal { name, val } => {
                        if let Some(&vt) = val_tys.get(val) {
                            local_tys.entry(name.clone()).or_insert(vt);
                        }
                    }
                    MirInst::LoadLocal { dst, name, ty, .. } => {
                        if let Some(&lt) = local_tys.get(name) {
                            val_tys.insert(*dst, lt);
                        } else if *ty != MirType::Any {
                            let kt = mir_ty_to_kir_scalar(
                                *ty,
                                &format!("load local `{}` in `{}`", name, f.name),
                            )?;
                            local_tys.insert(name.clone(), kt);
                            val_tys.insert(*dst, kt);
                        }
                    }
                    MirInst::Call { dst, callee, ty, .. } => {
                        if let Some(sig) = sigs.get(callee) {
                            let kt = match sig.ret {
                                KirRet::Void => KirScalar::I64,
                                KirRet::Scalar(s) => s,
                            };
                            val_tys.insert(*dst, kt);
                        } else if matches!(
                            callee.as_str(),
                            "__mir_assert"
                                | "__print_int"
                                | "__print_bool"
                                | "__print_int_part"
                                | "__print_bool_part"
                                | "print"
                                | "wrapping_add"
                                | "wrapping_sub"
                                | "wrapping_mul"
                                | "__mir_to_int"
                        ) {
                            val_tys.insert(*dst, KirScalar::I64);
                        } else if *ty != MirType::Any {
                            val_tys.insert(
                                *dst,
                                mir_ty_to_kir_scalar(*ty, &format!("call `{}` in `{}`", callee, f.name))?,
                            );
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    Ok((val_tys, local_tys))
}

fn reachable_block_ids(f: &MirFunction) -> BTreeSet<BlockId> {
    let mut visited = BTreeSet::new();
    let Some(entry) = f.blocks.first() else {
        return visited;
    };
    let mut queue = VecDeque::new();
    visited.insert(entry.id);
    queue.push_back(entry.id);
    let blk_map: BTreeMap<BlockId, &BasicBlock> = f.blocks.iter().map(|b| (b.id, b)).collect();
    while let Some(bid) = queue.pop_front() {
        let Some(bb) = blk_map.get(&bid) else {
            continue;
        };
        match &bb.term {
            MirTerminator::Jump { target, .. } => {
                if visited.insert(*target) {
                    queue.push_back(*target);
                }
            }
            MirTerminator::Branch { then_bb, else_bb, .. } => {
                if visited.insert(*then_bb) {
                    queue.push_back(*then_bb);
                }
                if visited.insert(*else_bb) {
                    queue.push_back(*else_bb);
                }
            }
            MirTerminator::Return(_) | MirTerminator::Unreachable => {}
        }
    }
    visited
}

fn is_kir_tailcall_chain(
    bb: &BasicBlock,
    call_idx: usize,
    dst: MirVal,
    caller_ret: KirRet,
    blk_by_id: &BTreeMap<BlockId, &BasicBlock>,
) -> bool {
    // Allow trailing no-op `RcMove` instructions after the tail call
    if bb.insts[call_idx + 1..]
        .iter()
        .any(|inst| !matches!(inst, MirInst::RcMove { .. }))
    {
        return false;
    }
    let mut tracked = Some(dst);
    let mut cur_term = &bb.term;
    for _ in 0..8 {
        match cur_term {
            MirTerminator::Return(Some(rv)) => {
                return match caller_ret {
                    KirRet::Void => true,
                    KirRet::Scalar(_) => tracked == Some(*rv),
                };
            }
            MirTerminator::Return(None) => return caller_ret == KirRet::Void,
            MirTerminator::Jump { target, args } => {
                let Some(next_bb) = blk_by_id.get(target) else {
                    return false;
                };
                if next_bb
                    .insts
                    .iter()
                    .any(|inst| !matches!(inst, MirInst::RcMove { .. }))
                {
                    return false;
                }
                if args.len() != next_bb.params.len() {
                    return false;
                }
                if let Some(tv) = tracked {
                    if let Some(pos) = args.iter().position(|a| *a == tv) {
                        tracked = Some(next_bb.params[pos].val);
                    } else {
                        tracked = None;
                    }
                }
                cur_term = &next_bb.term;
            }
            _ => return false,
        }
    }
    false
}

fn reg_name(v: MirVal) -> String {
    format!("%m{}", v.0)
}

fn blk_label(id: BlockId) -> String {
    format!("bb{}", id.0)
}

pub fn emit_kir_from_mir(
    mir: &MirProgram,
    opts: &KirEmitOptions,
) -> Result<KirModuleOutput, String> {
    let funcs = select_reachable_functions(mir, opts.root_fns.as_deref());
    if funcs.is_empty() {
        return Err("Kova backend: no reachable MIR functions to emit".to_string());
    }

    // Build signature table for all selected functions first
    let mut sigs: BTreeMap<String, FnSig> = BTreeMap::new();
    let mut entry_fn: Option<String> = None;
    let mut entry_returns_unit = false;
    let mut entry_returns_bool = false;

    for f in &funcs {
        if !f.inout_params.is_empty() || !f.call_inout_writebacks.is_empty() {
            return Err(format!(
                "Kova KIR v0.1 backend does not yet support `inout` parameters in `{}`",
                f.name
            ));
        }
        if f.params.len() > 8 {
            return Err(format!(
                "Kova KIR v0.1 backend currently supports at most 8 parameters (function `{}` has {})",
                f.name,
                f.params.len()
            ));
        }
        let kir_name = if f.name == "main" && opts.rename_main_for_c_entry {
            "taut_main".to_string()
        } else {
            sanitize_kir_ident(&f.name)
        };
        let mut params = Vec::with_capacity(f.param_types.len());
        for (idx, pty) in f.param_types.iter().enumerate() {
            params.push(mir_ty_to_kir_scalar(
                *pty,
                &format!("param #{} of `{}`", idx, f.name),
            )?);
        }
        let ret = mir_ty_to_kir_ret(f.ret_mir_ty, &format!("return of `{}`", f.name))?;
        if f.name == "main" {
            entry_fn = Some(kir_name.clone());
            entry_returns_unit = ret == KirRet::Void;
            entry_returns_bool = ret == KirRet::Scalar(KirScalar::I1);
        }
        sigs.insert(f.name.clone(), FnSig { kir_name, params, ret });
    }

    let mut extern_decls: BTreeMap<String, String> = BTreeMap::new();
    let mut body_out = String::new();
    let mut emitted_fns = Vec::new();
    let mut nsw_ops = 0usize;
    let mut ovf_ops = 0usize;
    let mut tailcalls = 0usize;

    for f in &funcs {
        let sig = sigs[&f.name].clone();
        let (val_tys, local_tys) = infer_func_types(f, &sigs)?;
        let reachable = reachable_block_ids(f);
        let Some(first_bb) = f.blocks.first() else {
            return Err(format!("MIR function `{}` has no basic blocks", f.name));
        };
        if !first_bb.params.is_empty() {
            return Err(format!(
                "MIR function `{}` entry block unexpectedly has {} block params",
                f.name,
                first_bb.params.len()
            ));
        }

        // Function header
        let param_list: Vec<&str> = sig.params.iter().map(|s| s.kir_name()).collect();
        let ret_str = match sig.ret {
            KirRet::Void => "".to_string(),
            KirRet::Scalar(s) => s.kir_name().to_string(),
        };
        let _ = writeln!(
            body_out,
            "\nfn @{}({}) -> ({}) cc(c) {{",
            sig.kir_name,
            param_list.join(", "),
            ret_str
        );

        // Synthetic entry block: allocate all local stack slots & store incoming parameters
        let entry_params: Vec<String> = sig
            .params
            .iter()
            .enumerate()
            .map(|(i, s)| format!("{} %p{}", s.kir_name(), i))
            .collect();
        let _ = writeln!(body_out, "entry({}):", entry_params.join(", "));

        let mut slot_regs: BTreeMap<String, (String, KirScalar)> = BTreeMap::new();
        for (slot_idx, (lname, &lty)) in local_tys.iter().enumerate() {
            let sreg = format!("%slot{}", slot_idx);
            let _ = writeln!(body_out, "    {} = stack_slot.noescape.ptr<as0> 8, align 8", sreg);
            slot_regs.insert(lname.clone(), (sreg, lty));
        }
        for (pi, (pname, _)) in f.params.iter().enumerate() {
            let (sreg, lty) = &slot_regs[pname];
            let _ = writeln!(body_out, "    store {}, %p{}, align {}", sreg, pi, lty.align());
        }
        let _ = writeln!(body_out, "    jmp {}()", blk_label(first_bb.id));

        let mut tmp_counter = 0usize;
        let mut next_tmp = |prefix: &str| -> String {
            let id = tmp_counter;
            tmp_counter += 1;
            format!("%{}_{}", prefix, id)
        };
        let mut split_counter = 0usize;

        // Pre-identify trivial return-trampoline blocks (`bb(x): ret x` or `bb(): ret`)
        // so `if cond { base } else { recurse(...) }` promotes to guaranteed O(1)-stack `tailcall`!
        let blk_by_id: BTreeMap<BlockId, &BasicBlock> =
            f.blocks.iter().map(|b| (b.id, b)).collect();

        // Emit each reachable MIR block
        for bb in &f.blocks {
            if !reachable.contains(&bb.id) {
                continue;
            }
            let bparams: Vec<String> = bb
                .params
                .iter()
                .map(|bp| {
                    let kt = val_tys
                        .get(&bp.val)
                        .copied()
                        .unwrap_or(KirScalar::I64);
                    format!("{} {}", kt.kir_name(), reg_name(bp.val))
                })
                .collect();
            let _ = writeln!(body_out, "{}({}):", blk_label(bb.id), bparams.join(", "));

            // Detect tail-call opportunity (direct `call; ret` or multi-hop `if/else/match` forwarding chain!)
            let tailcall_idx: Option<usize> = bb
                .insts
                .iter()
                .rposition(|inst| !matches!(inst, MirInst::RcMove { .. }))
                .filter(|&idx| {
                    if let MirInst::Call { dst, callee, .. } = &bb.insts[idx] {
                        sigs.get(callee).is_some_and(|csig| {
                            csig.ret == sig.ret
                                && is_kir_tailcall_chain(bb, idx, *dst, sig.ret, &blk_by_id)
                        })
                    } else {
                        false
                    }
                });

            let mut emitted_tail = false;

            for (ii, inst) in bb.insts.iter().enumerate() {
                if tailcall_idx == Some(ii) {
                    if let MirInst::Call { callee, args, .. } = inst {
                        let csig = &sigs[callee];
                        let arg_s: Vec<String> = args.iter().map(|a| reg_name(*a)).collect();
                        let _ = writeln!(
                            body_out,
                            "    tailcall @{}({})",
                            csig.kir_name,
                            arg_s.join(", ")
                        );
                        tailcalls += 1;
                        emitted_tail = true;
                        break;
                    }
                }

                match inst {
                    MirInst::ConstInt { dst, val } => {
                        let _ = writeln!(body_out, "    {} = const.i64 {}", reg_name(*dst), val);
                    }
                    MirInst::ConstBool { dst, val } => {
                        let _ = writeln!(
                            body_out,
                            "    {} = const.i1 {}",
                            reg_name(*dst),
                            if *val { 1 } else { 0 }
                        );
                    }
                    MirInst::ConstUnit { dst } => {
                        let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                    }
                    MirInst::LoadLocal { dst, name, .. } => {
                        let Some((sreg, lty)) = slot_regs.get(name) else {
                            return Err(format!(
                                "Kova backend: undeclared local `{}` in `{}`",
                                name, f.name
                            ));
                        };
                        let _ = writeln!(
                            body_out,
                            "    {} = load.{} {}, align {}",
                            reg_name(*dst),
                            lty.kir_name(),
                            sreg,
                            lty.align()
                        );
                    }
                    MirInst::StoreLocal { name, val } => {
                        let Some((sreg, lty)) = slot_regs.get(name) else {
                            return Err(format!(
                                "Kova backend: undeclared local `{}` in `{}`",
                                name, f.name
                            ));
                        };
                        let _ = writeln!(
                            body_out,
                            "    store {}, {}, align {}",
                            sreg,
                            reg_name(*val),
                            lty.align()
                        );
                    }
                    MirInst::UnaryOp { dst, op, operand, .. } => match op.as_str() {
                        "Neg" => {
                            let use_nsw = !opts.checked_overflow
                                || f.proved_no_overflow_vals.contains(dst);
                            if use_nsw {
                                nsw_ops += 1;
                                let _ = writeln!(
                                    body_out,
                                    "    {} = neg.nsw.i64 {}",
                                    reg_name(*dst),
                                    reg_name(*operand)
                                );
                            } else {
                                ovf_ops += 1;
                                let _ = writeln!(
                                    body_out,
                                    "    {} = neg.ovf.i64 {}",
                                    reg_name(*dst),
                                    reg_name(*operand)
                                );
                            }
                        }
                        "Not" => {
                            let one = next_tmp("one");
                            let _ = writeln!(body_out, "    {} = const.i1 1", one);
                            let _ = writeln!(
                                body_out,
                                "    {} = xor.i1 {}, {}",
                                reg_name(*dst),
                                reg_name(*operand),
                                one
                            );
                        }
                        "BitNot" => {
                            let m1 = next_tmp("m1");
                            let _ = writeln!(body_out, "    {} = const.i64 -1", m1);
                            let _ = writeln!(
                                body_out,
                                "    {} = xor.i64 {}, {}",
                                reg_name(*dst),
                                reg_name(*operand),
                                m1
                            );
                        }
                        other => {
                            return Err(format!(
                                "Kova backend: unsupported unary op `{}` in `{}`",
                                other, f.name
                            ));
                        }
                    },
                    MirInst::BinOp {
                        dst,
                        op,
                        lhs,
                        rhs,
                        proved_no_overflow,
                        ..
                    } => {
                        let lreg = reg_name(*lhs);
                        let rreg = reg_name(*rhs);
                        let dreg = reg_name(*dst);
                        let use_nsw = !opts.checked_overflow || *proved_no_overflow;
                        match op.as_str() {
                            "Add" | "Sub" | "Mul" => {
                                let mnem = match op.as_str() {
                                    "Add" => "add",
                                    "Sub" => "sub",
                                    _ => "mul",
                                };
                                let flag = if use_nsw {
                                    nsw_ops += 1;
                                    "nsw"
                                } else {
                                    ovf_ops += 1;
                                    "ovf"
                                };
                                let _ = writeln!(
                                    body_out,
                                    "    {} = {}.{}.i64 {}, {}",
                                    dreg, mnem, flag, lreg, rreg
                                );
                            }
                            "Div" => {
                                let _ = writeln!(body_out, "    {} = sdiv.i64 {}, {}", dreg, lreg, rreg);
                            }
                            "UDiv" => {
                                let _ = writeln!(body_out, "    {} = udiv.i64 {}, {}", dreg, lreg, rreg);
                            }
                            "Mod" => {
                                let _ = writeln!(body_out, "    {} = srem.i64 {}, {}", dreg, lreg, rreg);
                            }
                            "UMod" => {
                                let _ = writeln!(body_out, "    {} = urem.i64 {}, {}", dreg, lreg, rreg);
                            }
                            "BitAnd" => {
                                let ty = val_tys.get(dst).copied().unwrap_or(KirScalar::I64);
                                let _ = writeln!(body_out, "    {} = and.{} {}, {}", dreg, ty.kir_name(), lreg, rreg);
                            }
                            "BitOr" => {
                                let ty = val_tys.get(dst).copied().unwrap_or(KirScalar::I64);
                                let _ = writeln!(body_out, "    {} = or.{} {}, {}", dreg, ty.kir_name(), lreg, rreg);
                            }
                            "BitXor" => {
                                let ty = val_tys.get(dst).copied().unwrap_or(KirScalar::I64);
                                let _ = writeln!(body_out, "    {} = xor.{} {}, {}", dreg, ty.kir_name(), lreg, rreg);
                            }
                            "Shl" => {
                                let _ = writeln!(body_out, "    {} = shl.i64 {}, {}", dreg, lreg, rreg);
                            }
                            "Shr" => {
                                let _ = writeln!(body_out, "    {} = ashr.i64 {}, {}", dreg, lreg, rreg);
                            }
                            "UShr" => {
                                let _ = writeln!(body_out, "    {} = lshr.i64 {}, {}", dreg, lreg, rreg);
                            }
                            "And" => {
                                let _ = writeln!(body_out, "    {} = and.i1 {}, {}", dreg, lreg, rreg);
                            }
                            "Or" => {
                                let _ = writeln!(body_out, "    {} = or.i1 {}, {}", dreg, lreg, rreg);
                            }
                            "Implies" => {
                                let one = next_tmp("one");
                                let nl = next_tmp("notl");
                                let _ = writeln!(body_out, "    {} = const.i1 1", one);
                                let _ = writeln!(body_out, "    {} = xor.i1 {}, {}", nl, lreg, one);
                                let _ = writeln!(body_out, "    {} = or.i1 {}, {}", dreg, nl, rreg);
                            }
                            "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" | "ULt" | "ULe" | "UGt"
                            | "UGe" => {
                                let pred = match op.as_str() {
                                    "Eq" => "eq",
                                    "Ne" => "ne",
                                    "Lt" => "slt",
                                    "Le" => "sle",
                                    "Gt" => "sgt",
                                    "Ge" => "sge",
                                    "ULt" => "ult",
                                    "ULe" => "ule",
                                    "UGt" => "ugt",
                                    _ => "uge",
                                };
                                let _ = writeln!(
                                    body_out,
                                    "    {} = icmp.{}.i1 {}, {}",
                                    dreg, pred, lreg, rreg
                                );
                            }
                            other => {
                                return Err(format!(
                                    "Kova backend: unsupported binop `{}` in `{}`",
                                    other, f.name
                                ));
                            }
                        }
                    }
                    MirInst::CastInt {
                        dst,
                        operand,
                        bits,
                        signed,
                    } => {
                        let oreg = reg_name(*operand);
                        let dreg = reg_name(*dst);
                        match *bits {
                            64 => {
                                let _ = writeln!(body_out, "    {} = freeze.i64 {}", dreg, oreg);
                            }
                            8 | 16 | 32 => {
                                let tr = next_tmp("tr");
                                let ext_op = if *signed { "sext" } else { "zext" };
                                let _ = writeln!(body_out, "    {} = trunc.i{} {}", tr, bits, oreg);
                                let _ = writeln!(body_out, "    {} = {}.i64 {}", dreg, ext_op, tr);
                            }
                            other => {
                                return Err(format!(
                                    "Kova backend: unsupported CastInt bit width {} in `{}`",
                                    other, f.name
                                ));
                            }
                        }
                    }
                    MirInst::Call {
                        dst, callee, args, ..
                    } => {
                        if callee == "__mir_assert" && args.len() == 1 {
                            let sid = split_counter;
                            split_counter += 1;
                            let trap_lbl = format!("assert_trap_{}_{}", bb.id.0, sid);
                            let cont_lbl = format!("assert_ok_{}_{}", bb.id.0, sid);
                            let _ = writeln!(
                                body_out,
                                "    br {}, {}(), {}()",
                                reg_name(args[0]),
                                cont_lbl,
                                trap_lbl
                            );
                            let _ = writeln!(body_out, "{}():", trap_lbl);
                            let _ = writeln!(body_out, "    trap 1");
                            let _ = writeln!(body_out, "{}():", cont_lbl);
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                        } else if matches!(
                            callee.as_str(),
                            "__print_int" | "print" | "__print_int_part"
                        ) && args.len() == 1
                        {
                            let arg_ty = val_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64);
                            let (ext_name, ext_sig) = match (callee.as_str(), arg_ty) {
                                ("__print_int_part", _) => (
                                    "kova_rt_print_i64",
                                    "extern fn @kova_rt_print_i64(i64) -> () cc(c)",
                                ),
                                ("print", KirScalar::I1) => (
                                    "kova_rt_println_bool",
                                    "extern fn @kova_rt_println_bool(i1) -> () cc(c)",
                                ),
                                _ => (
                                    "kova_rt_println_i64",
                                    "extern fn @kova_rt_println_i64(i64) -> () cc(c)",
                                ),
                            };
                            extern_decls.insert(ext_name.to_string(), ext_sig.to_string());
                            let _ = writeln!(
                                body_out,
                                "    call.void @{}({})",
                                ext_name,
                                reg_name(args[0])
                            );
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                        } else if matches!(callee.as_str(), "__print_bool" | "__print_bool_part")
                            && args.len() == 1
                        {
                            let (ext_name, ext_sig) = if callee == "__print_bool_part" {
                                (
                                    "kova_rt_print_bool",
                                    "extern fn @kova_rt_print_bool(i1) -> () cc(c)",
                                )
                            } else {
                                (
                                    "kova_rt_println_bool",
                                    "extern fn @kova_rt_println_bool(i1) -> () cc(c)",
                                )
                            };
                            extern_decls.insert(ext_name.to_string(), ext_sig.to_string());
                            let _ = writeln!(
                                body_out,
                                "    call.void @{}({})",
                                ext_name,
                                reg_name(args[0])
                            );
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                        } else if matches!(
                            callee.as_str(),
                            "wrapping_add" | "wrapping_sub" | "wrapping_mul"
                        ) && args.len() == 2
                        {
                            let op = match callee.as_str() {
                                "wrapping_add" => "add",
                                "wrapping_sub" => "sub",
                                _ => "mul",
                            };
                            let _ = writeln!(
                                body_out,
                                "    {} = {}.wrap.i64 {}, {}",
                                reg_name(*dst),
                                op,
                                reg_name(args[0]),
                                reg_name(args[1])
                            );
                        } else if callee == "__mir_to_int" && args.len() == 1 {
                            let arg_ty = val_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64);
                            if arg_ty == KirScalar::I1 {
                                let _ = writeln!(
                                    body_out,
                                    "    {} = zext.i64 {}",
                                    reg_name(*dst),
                                    reg_name(args[0])
                                );
                            } else {
                                let _ = writeln!(
                                    body_out,
                                    "    {} = freeze.i64 {}",
                                    reg_name(*dst),
                                    reg_name(args[0])
                                );
                            }
                        } else if let Some(csig) = sigs.get(callee) {
                            let arg_s: Vec<String> = args.iter().map(|a| reg_name(*a)).collect();
                            match csig.ret {
                                KirRet::Void => {
                                    let _ = writeln!(
                                        body_out,
                                        "    call.void @{}({})",
                                        csig.kir_name,
                                        arg_s.join(", ")
                                    );
                                    let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                                }
                                KirRet::Scalar(s) => {
                                    let _ = writeln!(
                                        body_out,
                                        "    {} = call.{} @{}({})",
                                        reg_name(*dst),
                                        s.kir_name(),
                                        csig.kir_name,
                                        arg_s.join(", ")
                                    );
                                }
                            }
                        } else {
                            return Err(format!(
                                "Kova backend: unsupported callee `{}` in `{}`",
                                callee, f.name
                            ));
                        }
                    }
                    MirInst::RcMove { .. } => {
                        // Pure scalar/stack values require no RC traffic.
                    }
                    MirInst::Unsupported { reason, .. } => {
                        return Err(format!(
                            "Kova backend: MIR contains unsupported construct in `{}`: {}",
                            f.name, reason
                        ));
                    }
                    other => {
                        return Err(format!(
                            "Kova KIR v0.1 backend does not yet support MIR instruction `{:?}` in `{}`",
                            std::mem::discriminant(other),
                            f.name
                        ));
                    }
                }
            }

            if !emitted_tail {
                match &bb.term {
                    MirTerminator::Jump { target, args } => {
                        let a: Vec<String> = args.iter().map(|v| reg_name(*v)).collect();
                        let _ = writeln!(body_out, "    jmp {}({})", blk_label(*target), a.join(", "));
                    }
                    MirTerminator::Branch {
                        cond,
                        then_bb,
                        then_args,
                        else_bb,
                        else_args,
                    } => {
                        let ta: Vec<String> = then_args.iter().map(|v| reg_name(*v)).collect();
                        let ea: Vec<String> = else_args.iter().map(|v| reg_name(*v)).collect();
                        let _ = writeln!(
                            body_out,
                            "    br {}, {}({}), {}({})",
                            reg_name(*cond),
                            blk_label(*then_bb),
                            ta.join(", "),
                            blk_label(*else_bb),
                            ea.join(", ")
                        );
                    }
                    MirTerminator::Return(opt_val) => match sig.ret {
                        KirRet::Void => {
                            let _ = writeln!(body_out, "    ret");
                        }
                        KirRet::Scalar(_) => {
                            let Some(rv) = opt_val else {
                                return Err(format!(
                                    "Kova backend: missing return value in non-void `{}`",
                                    f.name
                                ));
                            };
                            let _ = writeln!(body_out, "    ret {}", reg_name(*rv));
                        }
                    },
                    MirTerminator::Unreachable => {
                        let _ = writeln!(body_out, "    unreachable");
                    }
                }
            }
        }

        let _ = writeln!(body_out, "}}");
        emitted_fns.push(sig.kir_name);
    }

    let mut kir_text = String::with_capacity(body_out.len() + 256);
    let _ = writeln!(kir_text, "module \"{}\"", opts.module_name);
    let mut extern_fns = Vec::new();
    for (name, decl) in &extern_decls {
        let _ = writeln!(kir_text, "{}", decl);
        extern_fns.push(name.clone());
    }
    kir_text.push_str(&body_out);

    Ok(KirModuleOutput {
        kir_text,
        entry_fn,
        entry_returns_unit,
        entry_returns_bool,
        emitted_fns,
        extern_fns,
        nsw_ops,
        ovf_ops,
        tailcalls,
    })
}
