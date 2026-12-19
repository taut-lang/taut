//! `QF_ABV` Translation Validation for Single-`inout` Sequential Slice (`List[UInt64]`/`List[Int]`)
//! Functions in Kova KIR (`taut build --backend kova --validate-lowering`).
//!
//! Independently encodes BOTH:
//! - The formal `taut-mir` operational semantics of a sequential single-`inout` 64-bit scalar slice
//!   function (`LoadIndex`, `StoreIndex`, `len`, scalar arithmetic, acyclic control flow), AND
//! - The ACTUAL emitted Kova KIR instructions (Perceus CoW ensure-unique prologue/slot writeback,
//!   header `+0` rc / `+16` len / `+40 + (idx << 3)` 8-byte aligned payload loads & stores,
//!   bounds-check traps, and explicitly allowlisted CoW helpers — strictly failing closed on any
//!   unrecognized external call, wrong offset/stride/alignment, or unsupported instruction).
//!
//! Proves via Z3 `QF_ABV` (over ALL lengths `0 <= len0 < 2^60`, ALL initial slice arrays
//! `mem0 : Array BV64 BV64`, ALL initial refcount states `rc0`, ALL scalar arguments, and ALL
//! witness indices `watch <u len0`) that:
//! 1. `trap_kir == trap_mir` (exact trap equivalence),
//! 2. `!trap => ret_kir == ret_mir` (bit-for-bit return value equivalence),
//! 3. `!trap => len_kir == len_mir` (bit-for-bit slice length equivalence),
//! 4. `!trap /\ watch <u len0 => select(mem_kir, watch) == select(mem_mir, watch)`
//!    (complete post-state slice equivalence, covering BOTH target writes AND untouched frame).
//!
//! Soundness preconditions modeled explicitly:
//! - Non-aliasing between the `inout` handle slot `%p_inout`, the `TautObj` header (`+0..+39`),
//!   and the 8-byte element payload (`+40 + 8*i`), matching Kova's `noalias` + Perceus layout ABI.
//! - Valid 64-bit addressable slice length (`0 <=_s len0 < 2^60`, preventing `idx << 3` byte-offset
//!   wraparound) plus any frontend-discharged `proved_in_bounds` MIR access preconditions.
//! - Allowlisted Perceus CoW runtime helpers (`@__kova_cold_ensure_unique`,
//!   `@kova_taut_ensure_unique`, `@__kova_cold_index_set_i64`, `@kova_taut_index_set_i64`,
//!   `@kova_taut_index_get_i64`) are modeled by their exact logical slice semantics.

use std::collections::BTreeMap;
use taut_mir::{MirFunction, MirInst, MirTerminator, MirType, MirVal};

use super::translation_validation::{
    KirTvOptions, KirTvStatus, ParsedKirFn, parse_kir_target_and_args, split_top_level_commas,
};

const MAX_CFG_DEPTH: usize = 32;
const MAIN_THREAD_UNIQUE_RC: i64 = 4_294_967_297; // (1 << 32) | 1

#[derive(Debug, Clone, PartialEq, Eq)]
enum SliceBv {
    Arg(usize),
    Len0,
    Rc0,
    Const(i64),
    Select(Box<SliceMem>, Box<SliceBv>),
    Neg(Box<SliceBv>),
    BitNot(Box<SliceBv>),
    BoolNot(Box<SliceBv>),
    Bin(&'static str, Box<SliceBv>, Box<SliceBv>),
    Cmp(&'static str, Box<SliceBv>, Box<SliceBv>),
    CastInt {
        expr: Box<SliceBv>,
        bits: u8,
        signed: bool,
    },
    Ite(Box<SliceBv>, Box<SliceBv>, Box<SliceBv>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum SliceMem {
    Init,
    Store(Box<SliceMem>, Box<SliceBv>, Box<SliceBv>),
    Ite(Box<SliceBv>, Box<SliceMem>, Box<SliceMem>),
}

impl SliceBv {
    fn simplify(self) -> Self {
        match self {
            SliceBv::Bin(op, a, b) => {
                let la = a.simplify();
                let rb = b.simplify();
                if let (SliceBv::Const(x), SliceBv::Const(y)) = (&la, &rb) {
                    let folded = match op {
                        "bvadd" => Some(x.wrapping_add(*y)),
                        "bvsub" => Some(x.wrapping_sub(*y)),
                        "bvmul" => Some(x.wrapping_mul(*y)),
                        "bvand" => Some(x & y),
                        "bvor" => Some(x | y),
                        "bvxor" => Some(x ^ y),
                        "bvshl" => Some(x.wrapping_shl((*y as u64 & 63) as u32)),
                        "bvlshr" => Some(((*x as u64).wrapping_shr((*y as u64 & 63) as u32)) as i64),
                        "bvashr" => Some(x.wrapping_shr((*y as u64 & 63) as u32)),
                        _ => None,
                    };
                    if let Some(v) = folded {
                        return SliceBv::Const(v);
                    }
                }
                if op == "bvadd" && matches!(rb, SliceBv::Const(0)) {
                    return la;
                }
                if op == "bvadd" && matches!(la, SliceBv::Const(0)) {
                    return rb;
                }
                if op == "bvor" && matches!(rb, SliceBv::Const(0)) {
                    return la;
                }
                if op == "bvor" && matches!(la, SliceBv::Const(0)) {
                    return rb;
                }
                SliceBv::Bin(op, Box::new(la), Box::new(rb))
            }
            SliceBv::Ite(c, t, e) => {
                let sc = c.simplify();
                let st = t.simplify();
                let se = e.simplify();
                if st == se {
                    return st;
                }
                match sc {
                    SliceBv::Const(0) => se,
                    SliceBv::Const(_) => st,
                    other => SliceBv::Ite(Box::new(other), Box::new(st), Box::new(se)),
                }
            }
            SliceBv::CastInt { expr, bits, signed } => {
                let se = expr.simplify();
                if bits == 0 || bits >= 64 {
                    se
                } else {
                    SliceBv::CastInt {
                        expr: Box::new(se),
                        bits,
                        signed,
                    }
                }
            }
            other => other,
        }
    }

    fn to_smt(&self) -> String {
        match self {
            SliceBv::Arg(i) => format!("arg_{}", i),
            SliceBv::Len0 => "len0".to_string(),
            SliceBv::Rc0 => "rc0".to_string(),
            SliceBv::Const(v) => format!("#x{:016x}", *v as u64),
            SliceBv::Select(m, idx) => format!("(select {} {})", m.to_smt(), idx.to_smt()),
            SliceBv::Neg(x) => format!("(bvneg {})", x.to_smt()),
            SliceBv::BitNot(x) => format!("(bvnot {})", x.to_smt()),
            SliceBv::BoolNot(x) => format!(
                "(ite (= {} #x0000000000000000) #x0000000000000001 #x0000000000000000)",
                x.to_smt()
            ),
            SliceBv::Bin(op, a, b) => format!("({} {} {})", op, a.to_smt(), b.to_smt()),
            SliceBv::Cmp(op, a, b) => {
                let pred = match *op {
                    "eq" => format!("(= {} {})", a.to_smt(), b.to_smt()),
                    "ne" => format!("(not (= {} {}))", a.to_smt(), b.to_smt()),
                    other => format!("({} {} {})", other, a.to_smt(), b.to_smt()),
                };
                format!("(ite {} #x0000000000000001 #x0000000000000000)", pred)
            }
            SliceBv::CastInt { expr, bits, signed } => {
                if *bits == 0 || *bits >= 64 {
                    expr.to_smt()
                } else {
                    let hi = bits - 1;
                    let pad = 64 - bits;
                    let ext = if *signed { "sign_extend" } else { "zero_extend" };
                    format!(
                        "((_ {} {}) ((_ extract {} 0) {}))",
                        ext,
                        pad,
                        hi,
                        expr.to_smt()
                    )
                }
            }
            SliceBv::Ite(c, t, e) => format!(
                "(ite (not (= {} #x0000000000000000)) {} {})",
                c.to_smt(),
                t.to_smt(),
                e.to_smt()
            ),
        }
    }
}

impl SliceMem {
    fn simplify(self) -> Self {
        match self {
            SliceMem::Ite(c, t, e) => {
                let sc = c.simplify();
                let st = t.simplify();
                let se = e.simplify();
                if st == se {
                    return st;
                }
                match sc {
                    SliceBv::Const(0) => se,
                    SliceBv::Const(_) => st,
                    other => SliceMem::Ite(Box::new(other), Box::new(st), Box::new(se)),
                }
            }
            SliceMem::Store(m, i, v) => {
                SliceMem::Store(Box::new(m.simplify()), Box::new(i.simplify()), Box::new(v.simplify()))
            }
            SliceMem::Init => SliceMem::Init,
        }
    }

    fn to_smt(&self) -> String {
        match self {
            SliceMem::Init => "mem0".to_string(),
            SliceMem::Store(m, idx, val) => {
                format!("(store {} {} {})", m.to_smt(), idx.to_smt(), val.to_smt())
            }
            SliceMem::Ite(c, t, e) => format!(
                "(ite (not (= {} #x0000000000000000)) {} {})",
                c.to_smt(),
                t.to_smt(),
                e.to_smt()
            ),
        }
    }
}

#[derive(Debug, Clone)]
struct SliceOutcome {
    ret: SliceBv,
    len: SliceBv,
    mem: SliceMem,
    trap: SliceBv,
    assumed_bounds: Vec<String>,
}

fn bv_or(a: SliceBv, b: SliceBv) -> SliceBv {
    SliceBv::Bin("bvor", Box::new(a), Box::new(b)).simplify()
}

fn canonical_slice_param_bv(idx: usize, ty: MirType) -> SliceBv {
    let base = SliceBv::Arg(idx);
    if ty == MirType::Bool {
        SliceBv::CastInt {
            expr: Box::new(base),
            bits: 1,
            signed: false,
        }
    } else if let Some((bits @ (8 | 16 | 32), signed)) = ty.int_spec() {
        SliceBv::CastInt {
            expr: Box::new(base),
            bits,
            signed,
        }
    } else {
        base
    }
}

fn is_scalar_word_list_ty(ty_str: &str) -> bool {
    let t = ty_str.trim();
    let Some(inner) = t.strip_prefix("List[").and_then(|s| s.strip_suffix(']')) else {
        return false;
    };
    matches!(
        inner.trim(),
        "UInt64" | "Int" | "Int64" | "USize" | "ISize"
    )
}

fn is_scalar_int_or_bool(ty: MirType) -> bool {
    ty.is_int_like() || ty == MirType::Bool
}

// =================================================================================================
// 1. Symbolic MIR Evaluator (Single-`inout` 64-bit Scalar Slice)
// =================================================================================================

#[derive(Debug, Clone)]
enum MirSliceVal {
    SliceHandle,
    Bv(SliceBv),
}

fn expect_mir_bv(vals: &BTreeMap<MirVal, MirSliceVal>, v: MirVal) -> Result<SliceBv, String> {
    match vals.get(&v) {
        Some(MirSliceVal::Bv(e)) => Ok(e.clone()),
        Some(MirSliceVal::SliceHandle) => {
            Err(format!("expected scalar MIR val, got slice handle {:?}", v))
        }
        None => Err(format!("undefined MIR val {:?}", v)),
    }
}

fn eval_mir_slice_block(
    f: &MirFunction,
    bb_idx: usize,
    slice_local: &str,
    mut locals: BTreeMap<String, MirSliceVal>,
    mut vals: BTreeMap<MirVal, MirSliceVal>,
    len: SliceBv,
    mut mem: SliceMem,
    mut trap: SliceBv,
    mut assumed_bounds: Vec<String>,
    opts: &KirTvOptions,
    steps: usize,
) -> Result<SliceOutcome, String> {
    if steps > MAX_CFG_DEPTH {
        return Err("single-inout slice MIR CFG depth exceeded".into());
    }
    let bb = f
        .blocks
        .get(bb_idx)
        .ok_or_else(|| format!("missing MIR block {}", bb_idx))?;

    for inst in &bb.insts {
        match inst {
            MirInst::ConstInt { dst, val } => {
                vals.insert(*dst, MirSliceVal::Bv(SliceBv::Const(*val)));
            }
            MirInst::ConstBool { dst, val } => {
                vals.insert(*dst, MirSliceVal::Bv(SliceBv::Const(if *val { 1 } else { 0 })));
            }
            MirInst::ConstUnit { dst } => {
                vals.insert(*dst, MirSliceVal::Bv(SliceBv::Const(0)));
            }
            MirInst::LoadLocal { dst, name, .. } => {
                let v = locals
                    .get(name)
                    .cloned()
                    .ok_or_else(|| format!("undefined MIR local `{}`", name))?;
                vals.insert(*dst, v);
            }
            MirInst::StoreLocal { name, val } => {
                let v = vals
                    .get(val)
                    .cloned()
                    .ok_or_else(|| format!("undefined MIR val {:?}", val))?;
                if name == slice_local {
                    if !matches!(v, MirSliceVal::SliceHandle) {
                        return Err("cannot rebind `inout` slice local to non-slice value".into());
                    }
                } else {
                    locals.insert(name.clone(), v);
                }
            }
            MirInst::LoadIndex {
                dst,
                target,
                index,
                proved_in_bounds,
            } => {
                if !matches!(vals.get(target), Some(MirSliceVal::SliceHandle)) {
                    return Err("LoadIndex on non-inout container outside slice TV subset".into());
                }
                let idx = expect_mir_bv(&vals, *index)?;
                if *proved_in_bounds {
                    assumed_bounds.push(format!("(bvult {} {})", idx.to_smt(), len.to_smt()));
                } else {
                    let oob = SliceBv::Cmp("bvuge", Box::new(idx.clone()), Box::new(len.clone()));
                    trap = bv_or(trap, oob);
                }
                let elem = SliceBv::Select(Box::new(mem.clone()), Box::new(idx)).simplify();
                vals.insert(*dst, MirSliceVal::Bv(elem));
            }
            MirInst::StoreIndex {
                target,
                index,
                val,
                proved_in_bounds,
            } => {
                if target != slice_local {
                    return Err(format!(
                        "StoreIndex on `{}` outside single-inout slice `{}`",
                        target, slice_local
                    ));
                }
                let idx = expect_mir_bv(&vals, *index)?;
                let v = expect_mir_bv(&vals, *val)?;
                if *proved_in_bounds {
                    assumed_bounds.push(format!("(bvult {} {})", idx.to_smt(), len.to_smt()));
                } else {
                    let oob = SliceBv::Cmp("bvuge", Box::new(idx.clone()), Box::new(len.clone()));
                    trap = bv_or(trap, oob);
                }
                mem = SliceMem::Store(Box::new(mem), Box::new(idx), Box::new(v)).simplify();
            }
            MirInst::UnaryOp {
                dst, op, operand, ..
            } => {
                let v = expect_mir_bv(&vals, *operand)?;
                let res = match op.as_str() {
                    "Neg" => {
                        if opts.checked_overflow && !f.proved_no_overflow_vals.contains(dst) {
                            return Err("checked unary Neg in slice TV".into());
                        }
                        SliceBv::Neg(Box::new(v))
                    }
                    "BitNot" => SliceBv::BitNot(Box::new(v)),
                    "Not" => SliceBv::BoolNot(Box::new(v)),
                    other => return Err(format!("unsupported MIR unary `{}` in slice TV", other)),
                };
                vals.insert(*dst, MirSliceVal::Bv(res.simplify()));
            }
            MirInst::BinOp {
                dst,
                op,
                lhs,
                rhs,
                proved_no_overflow,
                ..
            } => {
                let l = expect_mir_bv(&vals, *lhs)?;
                let r = expect_mir_bv(&vals, *rhs)?;
                let res = match op.as_str() {
                    "Eq" | "==" => SliceBv::Cmp("eq", Box::new(l), Box::new(r)),
                    "Ne" | "!=" => SliceBv::Cmp("ne", Box::new(l), Box::new(r)),
                    "Lt" | "<" => SliceBv::Cmp("bvslt", Box::new(l), Box::new(r)),
                    "Le" | "<=" => SliceBv::Cmp("bvsle", Box::new(l), Box::new(r)),
                    "Gt" | ">" => SliceBv::Cmp("bvsgt", Box::new(l), Box::new(r)),
                    "Ge" | ">=" => SliceBv::Cmp("bvsge", Box::new(l), Box::new(r)),
                    "ULt" => SliceBv::Cmp("bvult", Box::new(l), Box::new(r)),
                    "ULe" => SliceBv::Cmp("bvule", Box::new(l), Box::new(r)),
                    "UGt" => SliceBv::Cmp("bvugt", Box::new(l), Box::new(r)),
                    "UGe" => SliceBv::Cmp("bvuge", Box::new(l), Box::new(r)),
                    "BitAnd" | "&" | "And" | "&&" => SliceBv::Bin("bvand", Box::new(l), Box::new(r)),
                    "BitOr" | "|" | "Or" | "||" => SliceBv::Bin("bvor", Box::new(l), Box::new(r)),
                    "BitXor" | "^" => SliceBv::Bin("bvxor", Box::new(l), Box::new(r)),
                    "WrapAdd" => SliceBv::Bin("bvadd", Box::new(l), Box::new(r)),
                    "WrapSub" => SliceBv::Bin("bvsub", Box::new(l), Box::new(r)),
                    "WrapMul" => SliceBv::Bin("bvmul", Box::new(l), Box::new(r)),
                    "Add" | "+" | "Sub" | "-" | "Mul" | "*" => {
                        if opts.checked_overflow && !*proved_no_overflow {
                            return Err(format!("checked MIR binop `{}` in slice TV", op));
                        }
                        let sop = match op.as_str() {
                            "Add" | "+" => "bvadd",
                            "Sub" | "-" => "bvsub",
                            _ => "bvmul",
                        };
                        SliceBv::Bin(sop, Box::new(l), Box::new(r))
                    }
                    other => return Err(format!("unsupported MIR binop `{}` in slice TV", other)),
                };
                vals.insert(*dst, MirSliceVal::Bv(res.simplify()));
            }
            MirInst::CastInt {
                dst,
                operand,
                bits,
                signed,
            } => {
                let v = expect_mir_bv(&vals, *operand)?;
                let res = SliceBv::CastInt {
                    expr: Box::new(v),
                    bits: *bits,
                    signed: *signed,
                }
                .simplify();
                vals.insert(*dst, MirSliceVal::Bv(res));
            }
            MirInst::Call {
                dst, callee, args, ..
            } if callee == "len" && args.len() == 1 => {
                if !matches!(vals.get(&args[0]), Some(MirSliceVal::SliceHandle)) {
                    return Err("len() call on non-inout container in slice TV".into());
                }
                vals.insert(*dst, MirSliceVal::Bv(len.clone()));
            }
            MirInst::MethodCall {
                dst,
                receiver,
                method,
                args,
                ..
            } if method == "len" && args.is_empty() => {
                if !matches!(vals.get(receiver), Some(MirSliceVal::SliceHandle)) {
                    return Err(".len() call on non-inout container in slice TV".into());
                }
                vals.insert(*dst, MirSliceVal::Bv(len.clone()));
            }
            MirInst::Trap { .. } => {
                return Ok(SliceOutcome {
                    ret: SliceBv::Const(0),
                    len: len.simplify(),
                    mem: mem.simplify(),
                    trap: SliceBv::Const(1),
                    assumed_bounds,
                });
            }
            MirInst::RcMove { .. } | MirInst::DropLocal { .. } => {}
            other => {
                return Err(format!(
                    "unsupported MIR instruction `{:?}` in single-inout slice TV",
                    std::mem::discriminant(other)
                ));
            }
        }
    }

    match &bb.term {
        MirTerminator::Return(rv) => {
            let ret = match rv {
                Some(v) => expect_mir_bv(&vals, *v)?,
                None => SliceBv::Const(0),
            };
            Ok(SliceOutcome {
                ret: ret.simplify(),
                len: len.simplify(),
                mem: mem.simplify(),
                trap: trap.simplify(),
                assumed_bounds,
            })
        }
        MirTerminator::Jump { target, args } => {
            let t_idx = f
                .blocks
                .iter()
                .position(|b| b.id == *target)
                .ok_or_else(|| format!("missing MIR jump target {:?}", target))?;
            let tbb = &f.blocks[t_idx];
            if tbb.params.len() != args.len() {
                return Err("MIR jump arg arity mismatch".into());
            }
            let mut next_vals = vals;
            for (bp, a) in tbb.params.iter().zip(args.iter()) {
                let av = next_vals
                    .get(a)
                    .cloned()
                    .ok_or_else(|| format!("undefined jump arg {:?}", a))?;
                next_vals.insert(bp.val, av);
            }
            eval_mir_slice_block(
                f,
                t_idx,
                slice_local,
                locals,
                next_vals,
                len,
                mem,
                trap,
                assumed_bounds,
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
            let cv = expect_mir_bv(&vals, *cond)?;
            let t_idx = f
                .blocks
                .iter()
                .position(|b| b.id == *then_bb)
                .ok_or("missing MIR then_bb")?;
            let e_idx = f
                .blocks
                .iter()
                .position(|b| b.id == *else_bb)
                .ok_or("missing MIR else_bb")?;
            let mut t_vals = vals.clone();
            for (bp, a) in f.blocks[t_idx].params.iter().zip(then_args.iter()) {
                let av = t_vals.get(a).cloned().ok_or("undefined then arg")?;
                t_vals.insert(bp.val, av);
            }
            let mut e_vals = vals;
            for (bp, a) in f.blocks[e_idx].params.iter().zip(else_args.iter()) {
                let av = e_vals.get(a).cloned().ok_or("undefined else arg")?;
                e_vals.insert(bp.val, av);
            }
            let t_out = eval_mir_slice_block(
                f,
                t_idx,
                slice_local,
                locals.clone(),
                t_vals,
                len.clone(),
                mem.clone(),
                trap.clone(),
                Vec::new(),
                opts,
                steps + 1,
            )?;
            let e_out = eval_mir_slice_block(
                f,
                e_idx,
                slice_local,
                locals,
                e_vals,
                len,
                mem,
                trap,
                Vec::new(),
                opts,
                steps + 1,
            )?;
            let c_smt = cv.to_smt();
            for b in t_out.assumed_bounds {
                assumed_bounds.push(format!("(=> (not (= {} #x0000000000000000)) {})", c_smt, b));
            }
            for b in e_out.assumed_bounds {
                assumed_bounds.push(format!("(=> (= {} #x0000000000000000) {})", c_smt, b));
            }
            Ok(SliceOutcome {
                ret: SliceBv::Ite(Box::new(cv.clone()), Box::new(t_out.ret), Box::new(e_out.ret))
                    .simplify(),
                len: SliceBv::Ite(Box::new(cv.clone()), Box::new(t_out.len), Box::new(e_out.len))
                    .simplify(),
                mem: SliceMem::Ite(Box::new(cv.clone()), Box::new(t_out.mem), Box::new(e_out.mem))
                    .simplify(),
                trap: SliceBv::Ite(Box::new(cv), Box::new(t_out.trap), Box::new(e_out.trap))
                    .simplify(),
                assumed_bounds,
            })
        }
        other => Err(format!(
            "unsupported MIR terminator `{:?}` in single-inout slice TV",
            std::mem::discriminant(other)
        )),
    }
}

// =================================================================================================
// 2. Symbolic KIR Evaluator (Perceus CoW Handle + 8-Byte Word Slice Memory)
// =================================================================================================

#[derive(Debug, Clone)]
struct KirHandleState {
    len: SliceBv,
    mem: SliceMem,
    rc: SliceBv,
}

#[derive(Debug, Clone)]
enum KirSliceVal {
    SlotPtr,
    ListPtr { handle_id: usize, byte_off: SliceBv },
    Bv(SliceBv, u8),
}

fn eval_kir_bv_tok(tok: &str, regs: &BTreeMap<String, KirSliceVal>) -> Result<(SliceBv, u8), String> {
    let t = tok.trim().trim_end_matches(',');
    if let Some(v) = regs.get(t) {
        return match v {
            KirSliceVal::Bv(e, w) => Ok((e.clone(), *w)),
            _ => Err(format!("expected BV operand in KIR, found pointer `{}`", t)),
        };
    }
    if let Ok(n) = t.parse::<i64>() {
        return Ok((SliceBv::Const(n), 64));
    }
    if let Ok(u) = t.parse::<u64>() {
        return Ok((SliceBv::Const(u as i64), 64));
    }
    Err(format!("unresolved KIR operand `{}`", t))
}

fn eval_kir_val_tok(tok: &str, regs: &BTreeMap<String, KirSliceVal>) -> Result<KirSliceVal, String> {
    let t = tok.trim().trim_end_matches(',');
    if let Some(v) = regs.get(t) {
        return Ok(v.clone());
    }
    let (e, w) = eval_kir_bv_tok(t, regs)?;
    Ok(KirSliceVal::Bv(e, w))
}

/// Extracts logical word index `idx` from a `TautObj` list data byte offset `40 + (idx << 3)`
/// (or `40 + idx * 8`, or constant `40 + 8*k`). Fails closed (`None`) on any other offset/stride!
fn extract_word_index(byte_off: &SliceBv) -> Option<SliceBv> {
    match byte_off {
        SliceBv::Const(c) if *c >= 40 && (*c - 40) % 8 == 0 => {
            Some(SliceBv::Const((*c - 40) / 8))
        }
        SliceBv::Bin("bvadd", a, b) => {
            let scaled = match (a.as_ref(), b.as_ref()) {
                (SliceBv::Const(40), other) | (other, SliceBv::Const(40)) => other,
                _ => return None,
            };
            match scaled {
                SliceBv::Bin("bvshl", idx, sh) if **sh == SliceBv::Const(3) => {
                    Some((**idx).clone())
                }
                SliceBv::Bin("bvmul", idx, m) if **m == SliceBv::Const(8) => {
                    Some((**idx).clone())
                }
                SliceBv::Bin("bvmul", m, idx) if **m == SliceBv::Const(8) => {
                    Some((**idx).clone())
                }
                SliceBv::Const(off) if *off >= 0 && *off % 8 == 0 => {
                    Some(SliceBv::Const(*off / 8))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn parse_align(s: &str) -> Option<u64> {
    s.trim().strip_prefix("align ").and_then(|v| v.trim().parse().ok())
}

fn eval_kir_slice_block(
    kfn: &ParsedKirFn,
    lbl: &str,
    mut regs: BTreeMap<String, KirSliceVal>,
    mut handles: Vec<KirHandleState>,
    mut slot_handle_id: usize,
    mut trap: SliceBv,
    steps: usize,
) -> Result<SliceOutcome, String> {
    if steps > MAX_CFG_DEPTH {
        return Err("single-inout slice KIR CFG depth exceeded".into());
    }
    let bb = kfn
        .blocks
        .get(lbl)
        .ok_or_else(|| format!("missing KIR block `{}`", lbl))?;

    for line in &bb.lines {
        if line == "ret" {
            let hs = &handles[slot_handle_id];
            return Ok(SliceOutcome {
                ret: SliceBv::Const(0),
                len: hs.len.clone().simplify(),
                mem: hs.mem.clone().simplify(),
                trap: trap.simplify(),
                assumed_bounds: Vec::new(),
            });
        }
        if let Some(rv) = line.strip_prefix("ret ") {
            let (ret_bv, _) = eval_kir_bv_tok(rv, &regs)?;
            let hs = &handles[slot_handle_id];
            return Ok(SliceOutcome {
                ret: ret_bv.simplify(),
                len: hs.len.clone().simplify(),
                mem: hs.mem.clone().simplify(),
                trap: trap.simplify(),
                assumed_bounds: Vec::new(),
            });
        }
        if line.starts_with("trap ") || line == "trap" || line == "unreachable" {
            let hs = &handles[slot_handle_id];
            return Ok(SliceOutcome {
                ret: SliceBv::Const(0),
                len: hs.len.clone().simplify(),
                mem: hs.mem.clone().simplify(),
                trap: SliceBv::Const(1),
                assumed_bounds: Vec::new(),
            });
        }
        if let Some(rest) = line.strip_prefix("jmp ") {
            let (t_lbl, t_args) = parse_kir_target_and_args(rest)?;
            let tbb = kfn
                .blocks
                .get(&t_lbl)
                .ok_or_else(|| format!("missing KIR jmp target `{}`", t_lbl))?;
            if tbb.params.len() != t_args.len() {
                return Err(format!("KIR jmp arg arity mismatch at `{}`", line));
            }
            let arg_vals: Vec<KirSliceVal> = t_args
                .iter()
                .map(|a| eval_kir_val_tok(a, &regs))
                .collect::<Result<_, _>>()?;
            for (p, v) in tbb.params.iter().zip(arg_vals) {
                regs.insert(p.clone(), v);
            }
            return eval_kir_slice_block(kfn, &t_lbl, regs, handles, slot_handle_id, trap, steps + 1);
        }
        if let Some(rest) = line
            .strip_prefix("br.cold ")
            .or_else(|| line.strip_prefix("br "))
        {
            let parts = split_top_level_commas(rest);
            if parts.len() != 3 {
                return Err(format!("malformed KIR br `{}`", line));
            }
            let (cv, _) = eval_kir_bv_tok(parts[0], &regs)?;
            let (t_lbl, t_args) = parse_kir_target_and_args(parts[1])?;
            let (e_lbl, e_args) = parse_kir_target_and_args(parts[2])?;
            let tbb = kfn
                .blocks
                .get(&t_lbl)
                .ok_or_else(|| format!("missing KIR then target `{}`", t_lbl))?;
            let ebb = kfn
                .blocks
                .get(&e_lbl)
                .ok_or_else(|| format!("missing KIR else target `{}`", e_lbl))?;
            if tbb.params.len() != t_args.len() || ebb.params.len() != e_args.len() {
                return Err(format!("KIR br block arg arity mismatch at `{}`", line));
            }
            let t_arg_vals: Vec<KirSliceVal> = t_args
                .iter()
                .map(|a| eval_kir_val_tok(a, &regs))
                .collect::<Result<_, _>>()?;
            let e_arg_vals: Vec<KirSliceVal> = e_args
                .iter()
                .map(|a| eval_kir_val_tok(a, &regs))
                .collect::<Result<_, _>>()?;

            let mut t_regs = regs.clone();
            for (p, v) in tbb.params.iter().zip(t_arg_vals) {
                t_regs.insert(p.clone(), v);
            }
            let mut e_regs = regs;
            for (p, v) in ebb.params.iter().zip(e_arg_vals) {
                e_regs.insert(p.clone(), v);
            }

            let t_out = eval_kir_slice_block(
                kfn,
                &t_lbl,
                t_regs,
                handles.clone(),
                slot_handle_id,
                trap.clone(),
                steps + 1,
            )?;
            let e_out = eval_kir_slice_block(
                kfn,
                &e_lbl,
                e_regs,
                handles,
                slot_handle_id,
                trap,
                steps + 1,
            )?;
            return Ok(SliceOutcome {
                ret: SliceBv::Ite(Box::new(cv.clone()), Box::new(t_out.ret), Box::new(e_out.ret))
                    .simplify(),
                len: SliceBv::Ite(Box::new(cv.clone()), Box::new(t_out.len), Box::new(e_out.len))
                    .simplify(),
                mem: SliceMem::Ite(Box::new(cv.clone()), Box::new(t_out.mem), Box::new(e_out.mem))
                    .simplify(),
                trap: SliceBv::Ite(Box::new(cv), Box::new(t_out.trap), Box::new(e_out.trap))
                    .simplify(),
                assumed_bounds: Vec::new(),
            });
        }
        if let Some(rest) = line.strip_prefix("store ") {
            let parts = split_top_level_commas(rest);
            if parts.len() != 3 {
                return Err(format!("malformed KIR store `{}`", line));
            }
            let align = parse_align(parts[2])
                .ok_or_else(|| format!("malformed KIR store align `{}`", line))?;
            if align != 8 {
                return Err(format!(
                    "unexpected KIR store align {} (expected 8) in `{}`",
                    align, line
                ));
            }
            let ptr_v = regs
                .get(parts[0].trim())
                .cloned()
                .ok_or_else(|| format!("unknown KIR store pointer `{}`", parts[0]))?;
            let val_v = eval_kir_val_tok(parts[1], &regs)?;
            match (ptr_v, val_v) {
                (
                    KirSliceVal::SlotPtr,
                    KirSliceVal::ListPtr {
                        handle_id,
                        byte_off: SliceBv::Const(0),
                    },
                ) => {
                    slot_handle_id = handle_id;
                    continue;
                }
                (KirSliceVal::ListPtr { handle_id, byte_off }, KirSliceVal::Bv(val_bv, _)) => {
                    let Some(idx) = extract_word_index(&byte_off) else {
                        return Err(format!(
                            "KIR store to unexpected list offset `{:?}` (expected +40 + idx*8)",
                            byte_off
                        ));
                    };
                    let hs = handles
                        .get_mut(handle_id)
                        .ok_or("invalid KIR handle id in store")?;
                    hs.mem = SliceMem::Store(
                        Box::new(hs.mem.clone()),
                        Box::new(idx),
                        Box::new(val_bv),
                    )
                    .simplify();
                    continue;
                }
                _ => {
                    return Err(format!("unsupported KIR store `{}` in slice TV", line));
                }
            }
        }
        if line.starts_with("call.") {
            return Err(format!("unmodeled void KIR call `{}` in slice TV", line));
        }
        if let Some((lhs_raw, rhs_raw)) = line.split_once('=') {
            let dst = lhs_raw.trim().to_string();
            let rhs = rhs_raw.trim();
            let mut toks = rhs.split_whitespace();
            let op = toks.next().ok_or("empty KIR rhs")?;
            let rest = rhs[op.len()..].trim();

            if op == "const.i64" || op == "const.i32" || op == "const.i16" || op == "const.i8" || op == "const.i1" {
                let w = match op {
                    "const.i1" => 1,
                    "const.i8" => 8,
                    "const.i16" => 16,
                    "const.i32" => 32,
                    _ => 64,
                };
                let n = rest
                    .parse::<i64>()
                    .or_else(|_| rest.parse::<u64>().map(|u| u as i64))
                    .map_err(|_| format!("bad KIR const `{}`", line))?;
                regs.insert(dst, KirSliceVal::Bv(SliceBv::Const(n), w));
                continue;
            }
            if op == "ptr_add.ptr<as0>" {
                let parts = split_top_level_commas(rest);
                if parts.len() != 2 {
                    return Err(format!("malformed KIR ptr_add `{}`", line));
                }
                let (handle_id, base_off) = match regs.get(parts[0].trim()) {
                    Some(KirSliceVal::ListPtr {
                        handle_id,
                        byte_off,
                    }) => (*handle_id, byte_off.clone()),
                    _ => {
                        return Err(format!(
                            "KIR ptr_add on non-list pointer `{}`",
                            parts[0]
                        ));
                    }
                };
                let (delta, _) = eval_kir_bv_tok(parts[1], &regs)?;
                let next = SliceBv::Bin("bvadd", Box::new(base_off), Box::new(delta)).simplify();
                regs.insert(
                    dst,
                    KirSliceVal::ListPtr {
                        handle_id,
                        byte_off: next,
                    },
                );
                continue;
            }
            if let Some(load_ty_raw) = op.strip_prefix("load.") {
                let load_ty = load_ty_raw.strip_prefix("invariant.").unwrap_or(load_ty_raw);
                let parts = split_top_level_commas(rest);
                if parts.len() < 2 {
                    return Err(format!("malformed KIR load `{}`", line));
                }
                let align = parse_align(parts[1])
                    .ok_or_else(|| format!("malformed KIR load align `{}`", line))?;
                if align != 8 {
                    return Err(format!(
                        "unexpected KIR load align {} (expected 8) in `{}`",
                        align, line
                    ));
                }
                let ptr_v = regs
                    .get(parts[0].trim())
                    .cloned()
                    .ok_or_else(|| format!("unknown KIR load pointer `{}`", parts[0]))?;
                match (load_ty, ptr_v) {
                    ("ptr<as0>", KirSliceVal::SlotPtr) => {
                        regs.insert(
                            dst,
                            KirSliceVal::ListPtr {
                                handle_id: slot_handle_id,
                                byte_off: SliceBv::Const(0),
                            },
                        );
                        continue;
                    }
                    ("i64", KirSliceVal::ListPtr { handle_id, byte_off }) => {
                        let hs = handles
                            .get(handle_id)
                            .ok_or("invalid KIR handle id in load")?;
                        if byte_off == SliceBv::Const(0) {
                            regs.insert(dst, KirSliceVal::Bv(hs.rc.clone(), 64));
                            continue;
                        }
                        if byte_off == SliceBv::Const(16) {
                            regs.insert(dst, KirSliceVal::Bv(hs.len.clone(), 64));
                            continue;
                        }
                        let Some(idx) = extract_word_index(&byte_off) else {
                            return Err(format!(
                                "KIR load from unexpected list offset `{:?}`",
                                byte_off
                            ));
                        };
                        let elem = SliceBv::Select(Box::new(hs.mem.clone()), Box::new(idx)).simplify();
                        regs.insert(dst, KirSliceVal::Bv(elem, 64));
                        continue;
                    }
                    _ => {
                        return Err(format!("unsupported KIR load `{}` in slice TV", line));
                    }
                }
            }
            if op.starts_with("call.") {
                let (sym, args) = parse_kir_call_sym_and_args(rest)?;
                match sym.as_str() {
                    "__kova_cold_ensure_unique" | "kova_taut_ensure_unique" if args.len() == 1 => {
                        let KirSliceVal::ListPtr {
                            handle_id,
                            byte_off: SliceBv::Const(0),
                        } = eval_kir_val_tok(&args[0], &regs)?
                        else {
                            return Err(format!(
                                "ensure_unique called on non-list handle in `{}`",
                                line
                            ));
                        };
                        let cloned = KirHandleState {
                            len: handles[handle_id].len.clone(),
                            mem: handles[handle_id].mem.clone(),
                            rc: SliceBv::Const(MAIN_THREAD_UNIQUE_RC),
                        };
                        let new_id = handles.len();
                        handles.push(cloned);
                        regs.insert(
                            dst,
                            KirSliceVal::ListPtr {
                                handle_id: new_id,
                                byte_off: SliceBv::Const(0),
                            },
                        );
                        continue;
                    }
                    "__kova_cold_index_set_i64" | "kova_taut_index_set_i64" if args.len() == 3 => {
                        let KirSliceVal::ListPtr {
                            handle_id,
                            byte_off: SliceBv::Const(0),
                        } = eval_kir_val_tok(&args[0], &regs)?
                        else {
                            return Err(format!("index_set called on non-list handle in `{}`", line));
                        };
                        let (idx, _) = eval_kir_bv_tok(&args[1], &regs)?;
                        let (val, _) = eval_kir_bv_tok(&args[2], &regs)?;
                        let hs = &handles[handle_id];
                        let oob = SliceBv::Cmp("bvuge", Box::new(idx.clone()), Box::new(hs.len.clone()));
                        trap = bv_or(trap, oob);
                        let updated = KirHandleState {
                            len: hs.len.clone(),
                            mem: SliceMem::Store(Box::new(hs.mem.clone()), Box::new(idx), Box::new(val))
                                .simplify(),
                            rc: SliceBv::Const(MAIN_THREAD_UNIQUE_RC),
                        };
                        let new_id = handles.len();
                        handles.push(updated);
                        regs.insert(
                            dst,
                            KirSliceVal::ListPtr {
                                handle_id: new_id,
                                byte_off: SliceBv::Const(0),
                            },
                        );
                        continue;
                    }
                    "kova_taut_index_get_i64" if args.len() == 2 => {
                        let KirSliceVal::ListPtr {
                            handle_id,
                            byte_off: SliceBv::Const(0),
                        } = eval_kir_val_tok(&args[0], &regs)?
                        else {
                            return Err(format!("index_get called on non-list handle in `{}`", line));
                        };
                        let (idx, _) = eval_kir_bv_tok(&args[1], &regs)?;
                        let hs = &handles[handle_id];
                        let oob = SliceBv::Cmp("bvuge", Box::new(idx.clone()), Box::new(hs.len.clone()));
                        trap = bv_or(trap, oob);
                        let elem = SliceBv::Select(Box::new(hs.mem.clone()), Box::new(idx)).simplify();
                        regs.insert(dst, KirSliceVal::Bv(elem, 64));
                        continue;
                    }
                    other => {
                        return Err(format!(
                            "unmodeled external KIR call `@{}` in single-inout slice TV",
                            other
                        ));
                    }
                }
            }
            if let Some(cmp_rest) = op.strip_prefix("icmp.") {
                let pred = cmp_rest.strip_suffix(".i1").unwrap_or(cmp_rest);
                let parts = split_top_level_commas(rest);
                if parts.len() != 2 {
                    return Err(format!("malformed KIR icmp `{}`", line));
                }
                let (a, _) = eval_kir_bv_tok(parts[0], &regs)?;
                let (b, _) = eval_kir_bv_tok(parts[1], &regs)?;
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
                    _ => return Err(format!("unsupported KIR icmp `{}`", line)),
                };
                regs.insert(
                    dst,
                    KirSliceVal::Bv(SliceBv::Cmp(smt_pred, Box::new(a), Box::new(b)).simplify(), 1),
                );
                continue;
            }
            if op == "zext.i64" || op == "sext.i64" || op == "trunc.i32" || op == "trunc.i16" || op == "trunc.i8" || op == "trunc.i1" {
                let (v, vw) = eval_kir_bv_tok(rest, &regs)?;
                let (out_expr, out_w) = match op {
                    "zext.i64" => (
                        SliceBv::CastInt {
                            expr: Box::new(v),
                            bits: vw,
                            signed: false,
                        },
                        64,
                    ),
                    "sext.i64" => (
                        SliceBv::CastInt {
                            expr: Box::new(v),
                            bits: vw,
                            signed: true,
                        },
                        64,
                    ),
                    "trunc.i32" => (v, 32),
                    "trunc.i16" => (v, 16),
                    "trunc.i8" => (v, 8),
                    _ => (v, 1),
                };
                regs.insert(dst, KirSliceVal::Bv(out_expr.simplify(), out_w));
                continue;
            }
            if op == "select.i64" || op == "select.i1" {
                let parts = split_top_level_commas(rest);
                if parts.len() != 3 {
                    return Err(format!("malformed KIR select `{}`", line));
                }
                let (c, _) = eval_kir_bv_tok(parts[0], &regs)?;
                let (t, tw) = eval_kir_bv_tok(parts[1], &regs)?;
                let (e, _) = eval_kir_bv_tok(parts[2], &regs)?;
                regs.insert(
                    dst,
                    KirSliceVal::Bv(
                        SliceBv::Ite(Box::new(c), Box::new(t), Box::new(e)).simplify(),
                        tw,
                    ),
                );
                continue;
            }
            if op.starts_with("freeze.") {
                let v = eval_kir_val_tok(rest, &regs)?;
                regs.insert(dst, v);
                continue;
            }
            let base_op = op.split('.').next().unwrap_or("");
            if matches!(
                base_op,
                "add" | "sub" | "mul" | "and" | "or" | "xor" | "shl" | "lshr" | "ashr"
            ) {
                let parts = split_top_level_commas(rest);
                if parts.len() != 2 {
                    return Err(format!("malformed KIR binop `{}`", line));
                }
                let (a, _) = eval_kir_bv_tok(parts[0], &regs)?;
                let (b, _) = eval_kir_bv_tok(parts[1], &regs)?;
                let smt_op = match base_op {
                    "add" => "bvadd",
                    "sub" => "bvsub",
                    "mul" => "bvmul",
                    "and" => "bvand",
                    "or" => "bvor",
                    "xor" => "bvxor",
                    "shl" => "bvshl",
                    "lshr" => "bvlshr",
                    _ => "bvashr",
                };
                let w = if op.ends_with(".i1") { 1 } else { 64 };
                regs.insert(
                    dst,
                    KirSliceVal::Bv(SliceBv::Bin(smt_op, Box::new(a), Box::new(b)).simplify(), w),
                );
                continue;
            }
            return Err(format!("unsupported KIR instruction `{}` in slice TV", line));
        }
        return Err(format!("unrecognized KIR line `{}` in slice TV", line));
    }

    Err(format!("KIR block `{}` lacked terminator", lbl))
}

fn parse_kir_call_sym_and_args(rest: &str) -> Result<(String, Vec<String>), String> {
    let r = rest.trim();
    let Some(at_pos) = r.find('@') else {
        return Err(format!("missing `@sym` in KIR call `{}`", rest));
    };
    let after_at = &r[at_pos + 1..];
    let Some(lp) = after_at.find('(') else {
        return Err(format!("missing `(` in KIR call `{}`", rest));
    };
    let Some(rp) = after_at.rfind(')') else {
        return Err(format!("missing `)` in KIR call `{}`", rest));
    };
    let sym = after_at[..lp].trim().to_string();
    let args_str = after_at[lp + 1..rp].trim();
    let args = if args_str.is_empty() {
        Vec::new()
    } else {
        split_top_level_commas(args_str)
            .into_iter()
            .map(|a| a.trim().to_string())
            .collect()
    };
    Ok((sym, args))
}

// =================================================================================================
// 3. Z3 `QF_ABV` Post-State Equivalence Query
// =================================================================================================

fn run_z3_slice_equivalence(
    scalar_param_indices: &[usize],
    mir_out: &SliceOutcome,
    kir_out: &SliceOutcome,
) -> Result<KirTvStatus, String> {
    let mut smt = String::with_capacity(2048);
    smt.push_str("(set-logic QF_ABV)\n");
    smt.push_str("(declare-const len0 (_ BitVec 64))\n");
    smt.push_str("(declare-const rc0 (_ BitVec 64))\n");
    smt.push_str("(declare-const mem0 (Array (_ BitVec 64) (_ BitVec 64)))\n");
    smt.push_str("(declare-const watch (_ BitVec 64))\n");
    for &i in scalar_param_indices {
        smt.push_str(&format!("(declare-const arg_{} (_ BitVec 64))\n", i));
    }
    // Valid 64-bit addressable slice length: 0 <=_s len0 < 2^60 (so `idx << 3` never wraps).
    smt.push_str("(assert (bvsge len0 #x0000000000000000))\n");
    smt.push_str("(assert (bvult len0 #x1000000000000000))\n");
    for b in &mir_out.assumed_bounds {
        smt.push_str(&format!("(assert {})\n", b));
    }
    smt.push_str(&format!(
        "(define-fun mir_trap () (_ BitVec 64) {})\n\
         (define-fun kir_trap () (_ BitVec 64) {})\n\
         (define-fun mir_ret () (_ BitVec 64) {})\n\
         (define-fun kir_ret () (_ BitVec 64) {})\n\
         (define-fun mir_len () (_ BitVec 64) {})\n\
         (define-fun kir_len () (_ BitVec 64) {})\n\
         (define-fun mir_elem () (_ BitVec 64) (select {} watch))\n\
         (define-fun kir_elem () (_ BitVec 64) (select {} watch))\n",
        mir_out.trap.to_smt(),
        kir_out.trap.to_smt(),
        mir_out.ret.to_smt(),
        kir_out.ret.to_smt(),
        mir_out.len.to_smt(),
        kir_out.len.to_smt(),
        mir_out.mem.to_smt(),
        kir_out.mem.to_smt(),
    ));
    smt.push_str(
        "(assert (or\n\
           (not (= mir_trap kir_trap))\n\
           (and (= mir_trap #x0000000000000000) (not (= mir_ret kir_ret)))\n\
           (and (= mir_trap #x0000000000000000) (not (= mir_len kir_len)))\n\
           (and (= mir_trap #x0000000000000000) (bvult watch len0) (not (= mir_elem kir_elem)))))\n",
    );
    let mut get_vals: Vec<String> = vec!["len0".into(), "rc0".into(), "watch".into()];
    for &i in scalar_param_indices {
        get_vals.push(format!("arg_{}", i));
    }
    get_vals.extend([
        "mir_trap".into(),
        "kir_trap".into(),
        "mir_ret".into(),
        "kir_ret".into(),
        "mir_len".into(),
        "kir_len".into(),
        "mir_elem".into(),
        "kir_elem".into(),
    ]);
    smt.push_str(&format!("(check-sat)\n(get-value ({}))\n", get_vals.join(" ")));

    #[cfg(not(target_arch = "wasm32"))]
    {
        use std::io::Write;
        use std::process::{Command, Stdio};
        let mut child = Command::new("z3")
            .args(["-smt2", "-in", "-T:30"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| format!("Kova slice TV requires `z3` on PATH: {}", e))?;
        if let Some(mut stdin) = child.stdin.take() {
            let _ = stdin.write_all(smt.as_bytes());
        }
        let out = child
            .wait_with_output()
            .map_err(|e| format!("failed to read z3 output: {}", e))?;
        let stdout = String::from_utf8_lossy(&out.stdout);
        let first = stdout.lines().next().unwrap_or("").trim();
        match first {
            "unsat" => Ok(KirTvStatus::ProvedEquivalent),
            "sat" => {
                let model = stdout.lines().skip(1).collect::<Vec<_>>().join(" ");
                Ok(KirTvStatus::Mismatch {
                    counterexample: model.trim().to_string(),
                })
            }
            other => Ok(KirTvStatus::Unknown {
                reason: format!("z3 returned `{}`", other),
            }),
        }
    }
    #[cfg(target_arch = "wasm32")]
    {
        let _ = smt;
        Ok(KirTvStatus::SkippedUnsupported {
            reason: "z3 unavailable on wasm32".into(),
        })
    }
}

// =================================================================================================
// 4. Public Entrypoint Called from `translation_validation.rs`
// =================================================================================================

/// Attempts `QF_ABV` MIR <-> KIR translation validation for a sequential single-`inout`
/// 64-bit scalar slice (`List[UInt64]`/`List[Int]`/`List[Int64]`/`List[USize]`/`List[ISize]`)
/// function.
///
/// Returns:
/// - `Ok(None)` if the function signature is not a single-`inout` scalar slice function (caller
///   falls back to normal `non_scalar_sig` handling).
/// - `Ok(Some(status))` when matched as a single-`inout` scalar slice function (`ProvedEquivalent`,
///   `Mismatch` with concrete Z3 counterexample, `Unknown`, or `SkippedUnsupported` fail-closed).
pub(crate) fn try_validate_single_inout_slice_fn(
    mfn: &MirFunction,
    kfn: &ParsedKirFn,
    opts: &KirTvOptions,
) -> Result<Option<KirTvStatus>, String> {
    if mfn.inout_params.len() != 1 || kfn.params.len() != mfn.params.len() {
        return Ok(None);
    }
    let inout_idx = mfn.inout_params[0];
    let Some((slice_local, slice_ty_str)) = mfn.params.get(inout_idx) else {
        return Ok(None);
    };
    if !is_scalar_word_list_ty(slice_ty_str) {
        return Ok(None);
    }
    if !(is_scalar_int_or_bool(mfn.ret_mir_ty) || mfn.ret_mir_ty == MirType::Unit) {
        return Ok(None);
    }
    let mut scalar_param_indices = Vec::new();
    for (i, &pty) in mfn.param_types.iter().enumerate() {
        if i == inout_idx {
            continue;
        }
        if !is_scalar_int_or_bool(pty) {
            return Ok(None);
        }
        scalar_param_indices.push(i);
    }

    let mut init_mir: BTreeMap<String, MirSliceVal> = BTreeMap::new();
    for (i, (pname, _)) in mfn.params.iter().enumerate() {
        if i == inout_idx {
            init_mir.insert(pname.clone(), MirSliceVal::SliceHandle);
        } else {
            let pty = mfn.param_types.get(i).copied().unwrap_or(MirType::Int);
            init_mir.insert(pname.clone(), MirSliceVal::Bv(canonical_slice_param_bv(i, pty)));
        }
    }

    let mut init_kregs: BTreeMap<String, KirSliceVal> = BTreeMap::new();
    for (i, p) in kfn.params.iter().enumerate() {
        if i == inout_idx {
            init_kregs.insert(p.clone(), KirSliceVal::SlotPtr);
        } else {
            let pty = mfn.param_types.get(i).copied().unwrap_or(MirType::Int);
            let w = if pty == MirType::Bool { 1 } else { 64 };
            init_kregs.insert(p.clone(), KirSliceVal::Bv(canonical_slice_param_bv(i, pty), w));
        }
    }
    let init_handles = vec![KirHandleState {
        len: SliceBv::Len0,
        mem: SliceMem::Init,
        rc: SliceBv::Rc0,
    }];

    let mir_res = eval_mir_slice_block(
        mfn,
        0,
        slice_local,
        init_mir,
        BTreeMap::new(),
        SliceBv::Len0,
        SliceMem::Init,
        SliceBv::Const(0),
        Vec::new(),
        opts,
        0,
    );
    let kir_res = eval_kir_slice_block(
        kfn,
        &kfn.entry_lbl,
        init_kregs,
        init_handles,
        0,
        SliceBv::Const(0),
        0,
    );

    let status = match (mir_res, kir_res) {
        (Ok(mir_out), Ok(kir_out)) => {
            run_z3_slice_equivalence(&scalar_param_indices, &mir_out, &kir_out)?
        }
        (Err(reason), _) | (_, Err(reason)) => KirTvStatus::SkippedUnsupported { reason },
    };
    Ok(Some(status))
}
