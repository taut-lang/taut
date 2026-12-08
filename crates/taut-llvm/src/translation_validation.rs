//! MIR -> LLVM IR Translation Validation (`taut build --validate-lowering`).
//!
//! Independently verifies that the emitted LLVM IR for each scalar/control-flow Taut function
//! is bit-for-bit semantically equivalent (`QF_BV`, 64-bit two's complement) to its formal
//! `taut-mir` operational semantics across all `2^(64 * k)` inputs!
//!
//! - Parses each `define ... @taut_fn_<name>(...)` directly from the emitted LLVM IR text.
//! - Symbolically encodes BOTH the `MirFunction` CFG and the LLVM IR CFG into exact SMT-LIB2
//!   `(_ BitVec 64)` expressions (`mir_ret` and `llvm_ret`).
//! - Queries Z3 `(assert (not (= mir_ret llvm_ret)))`:
//!   * `unsat` => `TvStatus::ProvedEquivalent`
//!   * `sat`   => `TvStatus::Mismatch` with a concrete counterexample (FAIL-CLOSED: blocks build!)
//!   * Functions using heap/loops/external calls outside the bounded acyclic scalar subset are
//!     reported transparently as `TvStatus::SkippedUnsupported`.

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use taut_mir::{BasicBlock, MirFunction, MirInst, MirProgram, MirTerminator, MirType, MirVal};
use taut_syntax::Program;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum TvStatus {
    ProvedEquivalent,
    Mismatch { counterexample: String },
    SkippedUnsupported { reason: String },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TvFnResult {
    pub fn_name: String,
    pub llvm_symbol: String,
    pub status: TvStatus,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TranslationValidationReport {
    pub ok: bool,
    pub proved: usize,
    pub skipped: usize,
    pub failed: usize,
    pub functions: Vec<TvFnResult>,
}

// =================================================================================================
// 1. Symbolic BitVec64 Expression AST (Shared by MIR and LLVM IR Evaluators)
// =================================================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
enum BvExpr {
    Param(usize),
    Const(i64),
    Neg(Box<BvExpr>),
    BitNot(Box<BvExpr>),
    BoolNot(Box<BvExpr>),
    Bin(&'static str, Box<BvExpr>, Box<BvExpr>),
    /// 1-bit comparison lifted to 64-bit (`0` or `1`) via `(ite (cmp a b) #x0000000000000001 #x0000000000000000)`
    Cmp(&'static str, Box<BvExpr>, Box<BvExpr>),
    /// 64-bit conditional: `(ite (not (= cond 0)) then_e else_e)`
    Ite(Box<BvExpr>, Box<BvExpr>, Box<BvExpr>),
    /// Sign/zero truncation to `bits` width then re-extension to 64 bits
    CastInt { expr: Box<BvExpr>, bits: u8, signed: bool },
}

impl BvExpr {
    fn to_smt(&self) -> String {
        match self {
            BvExpr::Param(i) => format!("arg_{}", i),
            BvExpr::Const(v) => format!("#x{:016x}", *v as u64),
            BvExpr::Neg(e) => format!("(bvneg {})", e.to_smt()),
            BvExpr::BitNot(e) => format!("(bvnot {})", e.to_smt()),
            BvExpr::BoolNot(e) => format!(
                "(ite (= {} #x0000000000000000) #x0000000000000001 #x0000000000000000)",
                e.to_smt()
            ),
            BvExpr::Bin(op, a, b) => format!("({} {} {})", op, a.to_smt(), b.to_smt()),
            BvExpr::Cmp(op, a, b) => {
                let (pred_open, pred_close) = match *op {
                    "ne" => ("(not (= ", "))"),
                    "eq" => ("(= ", ")"),
                    other => return format!(
                        "(ite ({} {} {}) #x0000000000000001 #x0000000000000000)",
                        other,
                        a.to_smt(),
                        b.to_smt()
                    ),
                };
                format!(
                    "(ite {}{} {}{} #x0000000000000001 #x0000000000000000)",
                    pred_open,
                    a.to_smt(),
                    b.to_smt(),
                    pred_close
                )
            }
            BvExpr::Ite(c, t, e) => format!(
                "(ite (not (= {} #x0000000000000000)) {} {})",
                c.to_smt(),
                t.to_smt(),
                e.to_smt()
            ),
            BvExpr::CastInt { expr, bits, signed } => {
                let b = (*bits).clamp(1, 64);
                if b == 64 {
                    expr.to_smt()
                } else {
                    let ext = if *signed { "sign_extend" } else { "zero_extend" };
                    format!(
                        "((_ {} {}) ((_ extract {} 0) {}))",
                        ext,
                        64 - b,
                        b - 1,
                        expr.to_smt()
                    )
                }
            }
        }
    }
}

// =================================================================================================
// 2. Formal MIR Operational Semantics -> BvExpr
// =================================================================================================

fn encode_mir_fn(f: &MirFunction) -> Result<BvExpr, String> {
    if !f.inout_params.is_empty() {
        return Err("inout params outside scalar TV subset".into());
    }
    if f.param_types
        .iter()
        .any(|t| !matches!(t, MirType::Int | MirType::Bool))
    {
        return Err("non-scalar parameter type".into());
    }
    if !matches!(f.ret_mir_ty, MirType::Int | MirType::Bool | MirType::Unit) {
        return Err("non-scalar return type".into());
    }
    if f.blocks.is_empty() {
        return Err("empty MIR function".into());
    }
    let mut locals: BTreeMap<String, BvExpr> = BTreeMap::new();
    for (idx, (pname, _)) in f.params.iter().enumerate() {
        locals.insert(pname.clone(), BvExpr::Param(idx));
    }
    let vals: BTreeMap<MirVal, BvExpr> = BTreeMap::new();
    let visited: BTreeSet<u32> = BTreeSet::new();
    eval_mir_block(f, 0, locals, vals, &visited, 0)
}

fn eval_mir_block(
    f: &MirFunction,
    bb_idx: u32,
    mut locals: BTreeMap<String, BvExpr>,
    mut vals: BTreeMap<MirVal, BvExpr>,
    visited: &BTreeSet<u32>,
    depth: usize,
) -> Result<BvExpr, String> {
    if depth > 32 || visited.contains(&bb_idx) {
        return Err("loop or cyclic CFG outside acyclic TV subset".into());
    }
    let bb: &BasicBlock = f
        .blocks
        .iter()
        .find(|b| b.id.0 == bb_idx)
        .ok_or_else(|| format!("missing MIR block bb{}", bb_idx))?;

    let mut next_vis = visited.clone();
    next_vis.insert(bb_idx);

    for inst in &bb.insts {
        match inst {
            MirInst::ConstInt { dst, val } => {
                vals.insert(*dst, BvExpr::Const(*val));
            }
            MirInst::ConstBool { dst, val } => {
                vals.insert(*dst, BvExpr::Const(if *val { 1 } else { 0 }));
            }
            MirInst::ConstUnit { dst } => {
                vals.insert(*dst, BvExpr::Const(0));
            }
            MirInst::LoadLocal { dst, name, .. } => {
                let v = locals
                    .get(name)
                    .cloned()
                    .ok_or_else(|| format!("uninitialized MIR local `{}`", name))?;
                vals.insert(*dst, v);
            }
            MirInst::StoreLocal { name, val } => {
                let v = vals
                    .get(val)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR value {:?}", val))?;
                locals.insert(name.clone(), v);
            }
            MirInst::UnaryOp { dst, op, operand, .. } => {
                let v = vals
                    .get(operand)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR operand {:?}", operand))?;
                let res = match op.as_str() {
                    "-" | "Neg" => BvExpr::Neg(Box::new(v)),
                    "!" | "Not" => BvExpr::BoolNot(Box::new(v)),
                    "~" | "BitNot" => BvExpr::BitNot(Box::new(v)),
                    other => return Err(format!("unsupported MIR unary op `{}`", other)),
                };
                vals.insert(*dst, res);
            }
            MirInst::BinOp { dst, op, lhs, rhs, .. } => {
                let l = vals
                    .get(lhs)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR lhs {:?}", lhs))?;
                let r = vals
                    .get(rhs)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR rhs {:?}", rhs))?;
                let res = match op.as_str() {
                    "+" | "Add" => BvExpr::Bin("bvadd", Box::new(l), Box::new(r)),
                    "-" | "Sub" => BvExpr::Bin("bvsub", Box::new(l), Box::new(r)),
                    "*" | "Mul" => BvExpr::Bin("bvmul", Box::new(l), Box::new(r)),
                    "/" | "Div" => BvExpr::Bin("bvsdiv", Box::new(l), Box::new(r)),
                    "%" | "Mod" => BvExpr::Bin("bvsrem", Box::new(l), Box::new(r)),
                    "&" | "BitAnd" => BvExpr::Bin("bvand", Box::new(l), Box::new(r)),
                    "|" | "BitOr" => BvExpr::Bin("bvor", Box::new(l), Box::new(r)),
                    "^" | "BitXor" => BvExpr::Bin("bvxor", Box::new(l), Box::new(r)),
                    "<<" | "Shl" => BvExpr::Bin("bvshl", Box::new(l), Box::new(r)),
                    ">>" | "Shr" => BvExpr::Bin("bvashr", Box::new(l), Box::new(r)),
                    "==" | "Eq" => BvExpr::Cmp("eq", Box::new(l), Box::new(r)),
                    "!=" | "Ne" => BvExpr::Cmp("ne", Box::new(l), Box::new(r)),
                    "<" | "Lt" => BvExpr::Cmp("bvslt", Box::new(l), Box::new(r)),
                    "<=" | "Le" => BvExpr::Cmp("bvsle", Box::new(l), Box::new(r)),
                    ">" | "Gt" => BvExpr::Cmp("bvsgt", Box::new(l), Box::new(r)),
                    ">=" | "Ge" => BvExpr::Cmp("bvsge", Box::new(l), Box::new(r)),
                    "&&" | "And" => BvExpr::Ite(
                        Box::new(l),
                        Box::new(BvExpr::Cmp("ne", Box::new(r), Box::new(BvExpr::Const(0)))),
                        Box::new(BvExpr::Const(0)),
                    ),
                    "||" | "Or" => BvExpr::Ite(
                        Box::new(l),
                        Box::new(BvExpr::Const(1)),
                        Box::new(BvExpr::Cmp("ne", Box::new(r), Box::new(BvExpr::Const(0)))),
                    ),
                    other => return Err(format!("unsupported MIR binop `{}`", other)),
                };
                vals.insert(*dst, res);
            }
            MirInst::CastInt { dst, operand, bits, signed } => {
                let v = vals
                    .get(operand)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR cast operand {:?}", operand))?;
                vals.insert(
                    *dst,
                    BvExpr::CastInt {
                        expr: Box::new(v),
                        bits: *bits,
                        signed: *signed,
                    },
                );
            }
            MirInst::RcMove { .. } => {}
            other => return Err(format!("MIR inst outside scalar TV subset: {:?}", other)),
        }
    }

    match &bb.term {
        MirTerminator::Return(Some(v)) => vals
            .get(v)
            .cloned()
            .ok_or_else(|| format!("missing MIR return val {:?}", v)),
        MirTerminator::Return(None) => Ok(BvExpr::Const(0)),
        MirTerminator::Jump { target, args } => {
            let mut nvals = vals;
            if let Some(tbb) = f.blocks.iter().find(|b| b.id == *target) {
                for (bp, a) in tbb.params.iter().zip(args.iter()) {
                    if let Some(av) = nvals.get(a).cloned() {
                        nvals.insert(bp.val, av);
                    }
                }
            }
            eval_mir_block(f, target.0, locals, nvals, &next_vis, depth + 1)
        }
        MirTerminator::Branch {
            cond,
            then_bb,
            then_args,
            else_bb,
            else_args,
        } => {
            let c = vals
                .get(cond)
                .cloned()
                .ok_or_else(|| format!("missing MIR branch cond {:?}", cond))?;
            let mut t_vals = vals.clone();
            if let Some(tbb) = f.blocks.iter().find(|b| b.id == *then_bb) {
                for (bp, a) in tbb.params.iter().zip(then_args.iter()) {
                    if let Some(av) = vals.get(a).cloned() {
                        t_vals.insert(bp.val, av);
                    }
                }
            }
            let mut e_vals = vals.clone();
            if let Some(ebb) = f.blocks.iter().find(|b| b.id == *else_bb) {
                for (bp, a) in ebb.params.iter().zip(else_args.iter()) {
                    if let Some(av) = vals.get(a).cloned() {
                        e_vals.insert(bp.val, av);
                    }
                }
            }
            let tv = eval_mir_block(f, then_bb.0, locals.clone(), t_vals, &next_vis, depth + 1)?;
            let ev = eval_mir_block(f, else_bb.0, locals, e_vals, &next_vis, depth + 1)?;
            Ok(BvExpr::Ite(Box::new(c), Box::new(tv), Box::new(ev)))
        }
        MirTerminator::Unreachable => Err("unreachable MIR terminator".into()),
    }
}

// =================================================================================================
// 3. Formal LLVM IR Text Parser & Operational Semantics -> BvExpr
// =================================================================================================

#[derive(Debug, Clone)]
struct LlvmBlock {
    label: String,
    lines: Vec<String>,
}

fn extract_llvm_fn_blocks(ir: &str, sym: &str) -> Result<(Vec<String>, Vec<LlvmBlock>), String> {
    let needle = format!("@{}(", sym);
    let mut lines = ir.lines();
    let mut params: Vec<String> = Vec::new();
    let mut found = false;
    for line in lines.by_ref() {
        let t = line.trim();
        if t.starts_with("define ") && t.contains(&needle) && t.ends_with('{') {
            found = true;
            if let (Some(lp), Some(rp)) = (t.find('('), t.find(')')) {
                let pstr = &t[lp + 1..rp];
                for part in pstr.split(',') {
                    let pt = part.trim();
                    if pt.is_empty() {
                        continue;
                    }
                    if let Some(pname) = pt.split_whitespace().last() {
                        params.push(pname.to_string());
                    }
                }
            }
            break;
        }
    }
    if !found {
        return Err(format!("LLVM function `@{}` not found in IR", sym));
    }

    let mut blocks: Vec<LlvmBlock> = Vec::new();
    let mut cur_label = "entry".to_string();
    let mut cur_lines: Vec<String> = Vec::new();
    for line in lines {
        let t = line.trim();
        if t == "}" {
            if !cur_lines.is_empty() || !blocks.is_empty() {
                blocks.push(LlvmBlock {
                    label: cur_label,
                    lines: cur_lines,
                });
            }
            break;
        }
        if t.is_empty() || t.starts_with(';') {
            continue;
        }
        if let Some(lbl) = t.strip_suffix(':') {
            if !cur_lines.is_empty() {
                blocks.push(LlvmBlock {
                    label: cur_label,
                    lines: cur_lines,
                });
                cur_lines = Vec::new();
            }
            cur_label = lbl.trim().to_string();
        } else {
            cur_lines.push(t.to_string());
        }
    }
    Ok((params, blocks))
}

fn parse_llvm_operand(tok: &str, regs: &BTreeMap<String, BvExpr>) -> Result<BvExpr, String> {
    let t = tok.trim().trim_end_matches(',');
    if let Some(v) = regs.get(t) {
        return Ok(v.clone());
    }
    if t == "true" {
        return Ok(BvExpr::Const(1));
    }
    if t == "false" || t == "undef" || t == "poison" {
        return Ok(BvExpr::Const(0));
    }
    if let Ok(k) = t.parse::<i64>() {
        return Ok(BvExpr::Const(k));
    }
    Err(format!("unresolved LLVM operand `{}`", t))
}

fn eval_llvm_block(
    blocks: &BTreeMap<String, Vec<String>>,
    label: &str,
    mut regs: BTreeMap<String, BvExpr>,
    mut mem: BTreeMap<String, BvExpr>,
    visited: &BTreeSet<String>,
    depth: usize,
) -> Result<BvExpr, String> {
    if depth > 32 || visited.contains(label) {
        return Err(format!("cyclic LLVM CFG at `%{}` outside acyclic TV subset", label));
    }
    let lines = blocks
        .get(label)
        .ok_or_else(|| format!("missing LLVM block `%{}`", label))?;
    let mut next_vis = visited.clone();
    next_vis.insert(label.to_string());

    for raw_line in lines {
        // Strip trailing metadata `, !tbaa ...` / `, !dbg ...`
        let line = raw_line.split(", !").next().unwrap_or(raw_line).trim();
        if line.starts_with("call void @llvm.assume(") {
            continue;
        }
        if let Some(rest) = line.strip_prefix("ret ") {
            let toks: Vec<&str> = rest.split_whitespace().collect();
            if toks.first() == Some(&"void") {
                return Ok(BvExpr::Const(0));
            }
            if toks.len() >= 2 {
                return parse_llvm_operand(toks[1], &regs);
            }
            return Err(format!("malformed LLVM ret: `{}`", line));
        }
        if let Some(rest) = line.strip_prefix("br label %") {
            let tgt = rest.trim();
            return eval_llvm_block(blocks, tgt, regs, mem, &next_vis, depth + 1);
        }
        if let Some(rest) = line.strip_prefix("br i1 ") {
            // `br i1 %c, label %t, label %e`
            let parts: Vec<&str> = rest.split(',').map(|s| s.trim()).collect();
            if parts.len() != 3 {
                return Err(format!("malformed LLVM conditional br: `{}`", line));
            }
            let c = parse_llvm_operand(parts[0], &regs)?;
            let t_lbl = parts[1]
                .strip_prefix("label %")
                .ok_or_else(|| format!("bad br target `{}`", parts[1]))?;
            let e_lbl = parts[2]
                .strip_prefix("label %")
                .ok_or_else(|| format!("bad br target `{}`", parts[2]))?;
            let tv = eval_llvm_block(blocks, t_lbl, regs.clone(), mem.clone(), &next_vis, depth + 1)?;
            let ev = eval_llvm_block(blocks, e_lbl, regs, mem, &next_vis, depth + 1)?;
            return Ok(BvExpr::Ite(Box::new(c), Box::new(tv), Box::new(ev)));
        }
        if let Some(rest) = line.strip_prefix("store ") {
            // `store i64 %v, ptr %slot`
            let parts: Vec<&str> = rest.split(',').map(|s| s.trim()).collect();
            if parts.len() >= 2 {
                let val_tok = parts[0]
                    .split_whitespace()
                    .nth(1)
                    .ok_or_else(|| format!("malformed store val: `{}`", line))?;
                let ptr_tok = parts[1]
                    .split_whitespace()
                    .nth(1)
                    .ok_or_else(|| format!("malformed store ptr: `{}`", line))?;
                let v = parse_llvm_operand(val_tok, &regs)?;
                mem.insert(ptr_tok.to_string(), v);
                continue;
            }
        }
        if let Some((lhs_raw, rhs_raw)) = line.split_once(" = ") {
            let dst = lhs_raw.trim().to_string();
            let rhs = rhs_raw.trim();
            if rhs.starts_with("alloca ") {
                mem.entry(dst.clone()).or_insert(BvExpr::Const(0));
                continue;
            }
            if let Some(rest) = rhs.strip_prefix("load ") {
                // `load i64, ptr %slot`
                let parts: Vec<&str> = rest.split(',').map(|s| s.trim()).collect();
                if parts.len() >= 2 {
                    let ptr_tok = parts[1]
                        .split_whitespace()
                        .nth(1)
                        .ok_or_else(|| format!("malformed load ptr: `{}`", line))?;
                    let v = mem
                        .get(ptr_tok)
                        .cloned()
                        .ok_or_else(|| format!("load from unknown slot `{}`", ptr_tok))?;
                    regs.insert(dst, v);
                    continue;
                }
            }
            if let Some(rest) = rhs.strip_prefix("zext ") {
                // `zext i1 %x to i64` or `zext i8 %x to i64`
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() >= 4 {
                    let v = parse_llvm_operand(toks[1], &regs)?;
                    let src_bits: u8 = toks[0]
                        .strip_prefix('i')
                        .and_then(|s| s.parse().ok())
                        .unwrap_or(64);
                    let res = if src_bits == 1 {
                        BvExpr::Cmp("ne", Box::new(v), Box::new(BvExpr::Const(0)))
                    } else {
                        BvExpr::CastInt {
                            expr: Box::new(v),
                            bits: src_bits,
                            signed: false,
                        }
                    };
                    regs.insert(dst, res);
                    continue;
                }
            }
            if let Some(rest) = rhs.strip_prefix("sext ") {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() >= 4 {
                    let v = parse_llvm_operand(toks[1], &regs)?;
                    let src_bits: u8 = toks[0]
                        .strip_prefix('i')
                        .and_then(|s| s.parse().ok())
                        .unwrap_or(64);
                    regs.insert(
                        dst,
                        BvExpr::CastInt {
                            expr: Box::new(v),
                            bits: src_bits,
                            signed: true,
                        },
                    );
                    continue;
                }
            }
            if let Some(rest) = rhs.strip_prefix("trunc ") {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() >= 4 {
                    let v = parse_llvm_operand(toks[1], &regs)?;
                    let dst_bits: u8 = toks[3]
                        .strip_prefix('i')
                        .and_then(|s| s.parse().ok())
                        .unwrap_or(64);
                    regs.insert(
                        dst,
                        BvExpr::CastInt {
                            expr: Box::new(v),
                            bits: dst_bits,
                            signed: false,
                        },
                    );
                    continue;
                }
            }
            if let Some(rest) = rhs.strip_prefix("icmp ") {
                // `icmp slt i64 %a, %b`
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() >= 4 {
                    let pred = toks[0];
                    let a = parse_llvm_operand(toks[2], &regs)?;
                    let b = parse_llvm_operand(toks[3], &regs)?;
                    let smt_pred = match pred {
                        "eq" => "eq",
                        "ne" => "ne",
                        "slt" => "bvslt",
                        "sle" => "bvsle",
                        "sgt" => "bvsgt",
                        "sge" => "bvsge",
                        "ult" => "bvult",
                        "ule" => "bvule",
                        "ugt" => "bvugt",
                        "uge" => "bvuge",
                        other => return Err(format!("unsupported icmp pred `{}`", other)),
                    };
                    regs.insert(dst, BvExpr::Cmp(smt_pred, Box::new(a), Box::new(b)));
                    continue;
                }
            }
            if let Some(rest) = rhs.strip_prefix("select ") {
                // `select i1 %c, i64 %t, i64 %e`
                let parts: Vec<&str> = rest.split(',').map(|s| s.trim()).collect();
                if parts.len() == 3 {
                    let c = parse_llvm_operand(parts[0].split_whitespace().nth(1).unwrap_or(""), &regs)?;
                    let t = parse_llvm_operand(parts[1].split_whitespace().nth(1).unwrap_or(""), &regs)?;
                    let e = parse_llvm_operand(parts[2].split_whitespace().nth(1).unwrap_or(""), &regs)?;
                    regs.insert(dst, BvExpr::Ite(Box::new(c), Box::new(t), Box::new(e)));
                    continue;
                }
            }
            // Binary arithmetic/bitwise ops: `<op> [nsw] [nuw] [exact] i64 %a, %b`
            let toks: Vec<&str> = rhs.split_whitespace().collect();
            if !toks.is_empty() {
                let op = toks[0];
                let smt_op = match op {
                    "add" => Some("bvadd"),
                    "sub" => Some("bvsub"),
                    "mul" => Some("bvmul"),
                    "sdiv" => Some("bvsdiv"),
                    "srem" => Some("bvsrem"),
                    "and" => Some("bvand"),
                    "or" => Some("bvor"),
                    "xor" => Some("bvxor"),
                    "shl" => Some("bvshl"),
                    "ashr" => Some("bvashr"),
                    "lshr" => Some("bvlshr"),
                    _ => None,
                };
                if let Some(sop) = smt_op {
                    // Skip flags `nsw`, `nuw`, `exact` until type token `i64`/`i32`...
                    let mut ti = 1usize;
                    while ti < toks.len()
                        && matches!(toks[ti], "nsw" | "nuw" | "exact" | "disjoint")
                    {
                        ti += 1;
                    }
                    if ti + 2 < toks.len() {
                        let a = parse_llvm_operand(toks[ti + 1], &regs)?;
                        let b = parse_llvm_operand(toks[ti + 2], &regs)?;
                        regs.insert(dst, BvExpr::Bin(sop, Box::new(a), Box::new(b)));
                        continue;
                    }
                }
            }
            return Err(format!("unsupported LLVM instruction in TV subset: `{}`", line));
        }
        return Err(format!("unsupported LLVM statement in TV subset: `{}`", line));
    }
    Err(format!("LLVM block `%{}` fell through without terminator", label))
}

fn encode_llvm_fn(ir: &str, sym: &str) -> Result<BvExpr, String> {
    let (params, blocks_vec) = extract_llvm_fn_blocks(ir, sym)?;
    if blocks_vec.is_empty() {
        return Err(format!("empty LLVM function `@{}`", sym));
    }
    let entry_lbl = blocks_vec[0].label.clone();
    let mut blocks = BTreeMap::new();
    for b in blocks_vec {
        blocks.insert(b.label, b.lines);
    }
    let mut regs = BTreeMap::new();
    for (idx, p) in params.iter().enumerate() {
        regs.insert(p.clone(), BvExpr::Param(idx));
    }
    eval_llvm_block(&blocks, &entry_lbl, regs, BTreeMap::new(), &BTreeSet::new(), 0)
}

// =================================================================================================
// 4. SMT-LIB2 `QF_BV` Equivalence Solver (`∀ args : BV64. mir_ret == llvm_ret`)
// =================================================================================================

fn check_bv64_equivalence(
    num_params: usize,
    mir_expr: &BvExpr,
    llvm_expr: &BvExpr,
) -> Result<TvStatus, String> {
    if mir_expr == llvm_expr {
        return Ok(TvStatus::ProvedEquivalent);
    }
    let mut smt = String::with_capacity(1024);
    smt.push_str("(set-logic QF_BV)\n");
    for i in 0..num_params {
        smt.push_str(&format!("(declare-const arg_{} (_ BitVec 64))\n", i));
    }
    smt.push_str(&format!(
        "(define-fun mir_ret () (_ BitVec 64) {})\n",
        mir_expr.to_smt()
    ));
    smt.push_str(&format!(
        "(define-fun llvm_ret () (_ BitVec 64) {})\n",
        llvm_expr.to_smt()
    ));
    smt.push_str("(assert (not (= mir_ret llvm_ret)))\n");
    smt.push_str("(check-sat)\n(get-value (mir_ret llvm_ret");
    for i in 0..num_params {
        smt.push_str(&format!(" arg_{}", i));
    }
    smt.push_str("))\n");

    #[cfg(not(target_arch = "wasm32"))]
    {
        use std::io::Write;
        use std::process::{Command, Stdio};
        let mut child = Command::new("z3")
            .args(["-smt2", "-in", "-T:5"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| format!("translation validation requires `z3` on PATH: {}", e))?;
        if let Some(mut stdin) = child.stdin.take() {
            let _ = stdin.write_all(smt.as_bytes());
        }
        let out = child
            .wait_with_output()
            .map_err(|e| format!("failed to read z3 output: {}", e))?;
        let stdout = String::from_utf8_lossy(&out.stdout);
        let first_line = stdout.lines().next().unwrap_or("").trim();
        match first_line {
            "unsat" => Ok(TvStatus::ProvedEquivalent),
            "sat" => {
                let model = stdout.lines().skip(1).collect::<Vec<_>>().join(" ");
                Ok(TvStatus::Mismatch {
                    counterexample: model.trim().to_string(),
                })
            }
            other => Err(format!(
                "Z3 translation validation returned `{}` (stderr: {})",
                other,
                String::from_utf8_lossy(&out.stderr)
            )),
        }
    }
    #[cfg(target_arch = "wasm32")]
    {
        let _ = smt;
        Ok(TvStatus::SkippedUnsupported {
            reason: "WASM target cannot invoke native Z3 for QF_BV equivalence".into(),
        })
    }
}

fn sanitize_llvm_fn_sym(name: &str) -> String {
    let mut s = String::from("taut_fn_");
    for ch in name.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            s.push(ch);
        } else {
            s.push('_');
        }
    }
    s
}

/// Validates MIR -> LLVM IR lowering equivalence for every scalar/control-flow function
/// in `program` against the emitted `llvm_ir` module text!
pub fn validate_program_lowering(
    program: &Program,
    llvm_ir: &str,
) -> Result<TranslationValidationReport, String> {
    let mir_prog: MirProgram = taut_mir::lower_program_to_mir(program);
    let mut results = Vec::new();
    let mut proved = 0usize;
    let mut skipped = 0usize;
    let mut failed = 0usize;

    for mfn in &mir_prog.functions {
        if mfn.name.starts_with("__") {
            continue;
        }
        let llvm_sym = sanitize_llvm_fn_sym(&mfn.name);
        let mir_res = encode_mir_fn(mfn);
        let status = match mir_res {
            Err(reason) => TvStatus::SkippedUnsupported { reason },
            Ok(mir_bv) => match encode_llvm_fn(llvm_ir, &llvm_sym) {
                Err(reason) => TvStatus::SkippedUnsupported { reason },
                Ok(llvm_bv) => check_bv64_equivalence(mfn.params.len(), &mir_bv, &llvm_bv)?,
            },
        };
        match &status {
            TvStatus::ProvedEquivalent => proved += 1,
            TvStatus::SkippedUnsupported { .. } => skipped += 1,
            TvStatus::Mismatch { .. } => failed += 1,
        }
        results.push(TvFnResult {
            fn_name: mfn.name.clone(),
            llvm_symbol: llvm_sym,
            status,
        });
    }

    Ok(TranslationValidationReport {
        ok: failed == 0,
        proved,
        skipped,
        failed,
        functions: results,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::llvm_aot::emit_llvm_ir_with_options;

    #[test]
    fn translation_validation_proves_valid_lowering_and_catches_fault_injection() {
        let src = r#"
pub pure fn clamp_and_mix(a Int, b Int) Int {
    var x = (a + b) * 3 - (a ^ b)
    if x < 0 {
        x = -x + 1
    } else {
        x = x + 7
    }
    x
}

pub pure fn abs_diff(a Int, b Int) Int {
    if a >= b {
        a - b
    } else {
        b - a
    }
}

pub fn main() Int {
    clamp_and_mix(10, 20) + abs_diff(5, 12)
}
"#;
        let prog = taut_syntax::parse(src).expect("parse");
        let ir = emit_llvm_ir_with_options(&prog, false).expect("emit llvm ir");

        // 1. Positive: real Taut -> LLVM IR lowering MUST pass `QF_BV` equivalence for every scalar fn!
        let rep = validate_program_lowering(&prog, &ir).expect("run TV");
        assert!(rep.ok, "valid lowering failed translation validation: {:?}", rep);
        assert!(
            rep.proved >= 2,
            "expected at least 2 proved functions (`clamp_and_mix`, `abs_diff`), got: {:?}",
            rep
        );

        // 2. Fault Injection #1: corrupt `sub` -> `add` inside `abs_diff` -> MUST FAIL CLOSED with counterexample!
        let bad_ir = ir.replacen("sub i64", "add i64", 1);
        assert_ne!(bad_ir, ir, "expected to inject fault into sub i64");
        let rep_bad = validate_program_lowering(&prog, &bad_ir).expect("run TV on corrupted IR");
        assert!(
            !rep_bad.ok && rep_bad.failed >= 1,
            "fault-injected `sub -> add` miscompilation MUST be caught: {:?}",
            rep_bad
        );
        let mismatch = rep_bad
            .functions
            .iter()
            .find(|f| matches!(f.status, TvStatus::Mismatch { .. }))
            .expect("expected concrete mismatch");
        if let TvStatus::Mismatch { counterexample } = &mismatch.status {
            assert!(
                counterexample.contains("mir_ret") && counterexample.contains("llvm_ret"),
                "expected concrete counterexample values, got: {}",
                counterexample
            );
        }

        // 3. Fault Injection #2: corrupt `icmp sge` -> `icmp sgt` (off-by-one) or `icmp slt` -> `icmp sle`!
        let bad_cmp_ir = ir.replacen("icmp slt i64", "icmp sle i64", 1);
        assert_ne!(bad_cmp_ir, ir, "expected to inject icmp fault");
        let rep_bad_cmp =
            validate_program_lowering(&prog, &bad_cmp_ir).expect("run TV on corrupted icmp");
        assert!(
            !rep_bad_cmp.ok && rep_bad_cmp.failed >= 1,
            "fault-injected `slt -> sle` boundary miscompilation MUST be caught: {:?}",
            rep_bad_cmp
        );
    }
}
