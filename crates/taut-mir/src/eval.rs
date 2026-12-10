//! Independent Reference & Model-Checking Evaluator for `taut-mir` (`eval_mir_fn`).
//!
//! Directly executes MIR CFG basic blocks with MLIR-style block arguments and explicit local
//! variable slots so control-flow, exact two's-complement integer arithmetic, records, enums,
//! tuples, lists, and canonical value-semantic `Map`/`Set` operations share ONE semantics across
//! Cranelift JIT, LLVM AOT, and the executable `StateMachine` model checker.

use crate::eval_builtins::{
    eval_binop_with_width, eval_method_call, truncate_to_int_width, try_eval_builtin_call,
};
use crate::{MirFunction, MirInst, MirProgram, MirTerminator, MirVal};
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone)]
pub enum MirValue {
    Int(i64),
    Bool(bool),
    Float(f64),
    Text(String),
    Record {
        name: String,
        fields: BTreeMap<String, MirValue>,
    },
    Enum {
        enum_name: String,
        variant: String,
        fields: Vec<MirValue>,
    },
    Tuple(Vec<MirValue>),
    List(Vec<MirValue>),
    Map(BTreeMap<MirValue, MirValue>),
    Set(BTreeSet<MirValue>),
    Bytes(Vec<u8>),
    BytesSlice {
        data: Vec<u8>,
        start: usize,
        len: usize,
    },
    Unit,
}

impl MirValue {
    fn tag_rank(&self) -> u8 {
        match self {
            MirValue::Unit => 0,
            MirValue::Bool(_) => 1,
            MirValue::Int(_) => 2,
            MirValue::Float(_) => 3,
            MirValue::Text(_) => 4,
            MirValue::Tuple(_) => 5,
            MirValue::List(_) => 6,
            MirValue::Set(_) => 7,
            MirValue::Map(_) => 8,
            MirValue::Enum { .. } => 9,
            MirValue::Record { .. } => 10,
            MirValue::Bytes(_) => 11,
            MirValue::BytesSlice { .. } => 12,
        }
    }

    pub fn as_i64(&self) -> Result<i64, String> {
        match self {
            MirValue::Int(n) => Ok(*n),
            MirValue::Bool(b) => Ok(if *b { 1 } else { 0 }),
            other => Err(format!("expected Int, found {:?}", other)),
        }
    }

    pub fn as_f64(&self) -> Result<f64, String> {
        match self {
            MirValue::Float(x) => Ok(*x),
            MirValue::Int(n) => Ok(*n as f64),
            other => Err(format!("expected Float, found {:?}", other)),
        }
    }

    pub fn as_bool(&self) -> Result<bool, String> {
        match self {
            MirValue::Bool(b) => Ok(*b),
            MirValue::Int(n) => Ok(*n != 0),
            other => Err(format!("expected Bool, found {:?}", other)),
        }
    }

    /// Format a `MirValue` as valid, human-readable Taut expression syntax (used for
    /// counterexample trace display and compiled replay code generation).
    pub fn format_taut_expr(&self) -> String {
        match self {
            MirValue::Int(n) => n.to_string(),
            MirValue::Bool(b) => if *b { "true" } else { "false" }.into(),
            MirValue::Float(x) => format!("{:?}", x),
            MirValue::Text(s) => format!("{:?}", s),
            MirValue::Unit => "()".into(),
            MirValue::Tuple(es) => {
                let parts: Vec<String> = es.iter().map(|e| e.format_taut_expr()).collect();
                format!("({})", parts.join(", "))
            }
            MirValue::List(es) => {
                let parts: Vec<String> = es.iter().map(|e| e.format_taut_expr()).collect();
                format!("[{}]", parts.join(", "))
            }
            MirValue::Set(es) => {
                let parts: Vec<String> = es.iter().map(|e| e.format_taut_expr()).collect();
                format!("{{{}}}", parts.join(", "))
            }
            MirValue::Map(m) => {
                let parts: Vec<String> = m
                    .iter()
                    .map(|(k, v)| format!("{}: {}", k.format_taut_expr(), v.format_taut_expr()))
                    .collect();
                format!("{{{}}}", parts.join(", "))
            }
            MirValue::Enum {
                variant, fields, ..
            } => {
                if fields.is_empty() {
                    variant.clone()
                } else {
                    let parts: Vec<String> = fields.iter().map(|e| e.format_taut_expr()).collect();
                    format!("{}({})", variant, parts.join(", "))
                }
            }
            MirValue::Record { name, fields } => {
                let parts: Vec<String> = fields
                    .iter()
                    .map(|(k, v)| format!("{} = {}", k, v.format_taut_expr()))
                    .collect();
                format!("{} {{ {} }}", name, parts.join(", "))
            }
            MirValue::Bytes(bs) => format!("Bytes(len={})", bs.len()),
            MirValue::BytesSlice { len, .. } => format!("BytesSlice(len={})", len),
        }
    }
}

impl PartialEq for MirValue {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (MirValue::Unit, MirValue::Unit) => true,
            (MirValue::Bool(a), MirValue::Bool(b)) => a == b,
            (MirValue::Int(a), MirValue::Int(b)) => a == b,
            (MirValue::Float(a), MirValue::Float(b)) => a.to_bits() == b.to_bits(),
            (MirValue::Text(a), MirValue::Text(b)) => a == b,
            (MirValue::Bytes(a), MirValue::Bytes(b)) => a == b,
            (
                MirValue::BytesSlice {
                    data: da,
                    start: sa,
                    len: la,
                },
                MirValue::BytesSlice {
                    data: db,
                    start: sb,
                    len: lb,
                },
            ) => &da[*sa..(*sa + *la)] == &db[*sb..(*sb + *lb)],
            (MirValue::Tuple(a), MirValue::Tuple(b)) => a == b,
            (MirValue::List(a), MirValue::List(b)) => a == b,
            (MirValue::Set(a), MirValue::Set(b)) => a == b,
            (MirValue::Map(a), MirValue::Map(b)) => a == b,
            (
                MirValue::Enum {
                    enum_name: ea,
                    variant: va,
                    fields: fa,
                },
                MirValue::Enum {
                    enum_name: eb,
                    variant: vb,
                    fields: fb,
                },
            ) => ea == eb && va == vb && fa == fb,
            (
                MirValue::Record {
                    name: na,
                    fields: fa,
                },
                MirValue::Record {
                    name: nb,
                    fields: fb,
                },
            ) => na == nb && fa == fb,
            _ => false,
        }
    }
}

impl Eq for MirValue {}

impl PartialOrd for MirValue {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for MirValue {
    fn cmp(&self, other: &Self) -> Ordering {
        let ra = self.tag_rank();
        let rb = other.tag_rank();
        if ra != rb {
            return ra.cmp(&rb);
        }
        match (self, other) {
            (MirValue::Unit, MirValue::Unit) => Ordering::Equal,
            (MirValue::Bool(a), MirValue::Bool(b)) => a.cmp(b),
            (MirValue::Int(a), MirValue::Int(b)) => a.cmp(b),
            (MirValue::Float(a), MirValue::Float(b)) => a.to_bits().cmp(&b.to_bits()),
            (MirValue::Text(a), MirValue::Text(b)) => a.cmp(b),
            (MirValue::Bytes(a), MirValue::Bytes(b)) => a.cmp(b),
            (
                MirValue::BytesSlice {
                    data: da,
                    start: sa,
                    len: la,
                },
                MirValue::BytesSlice {
                    data: db,
                    start: sb,
                    len: lb,
                },
            ) => da[*sa..(*sa + *la)].cmp(&db[*sb..(*sb + *lb)]),
            (MirValue::Tuple(a), MirValue::Tuple(b)) => a.cmp(b),
            (MirValue::List(a), MirValue::List(b)) => a.cmp(b),
            (MirValue::Set(a), MirValue::Set(b)) => a.cmp(b),
            (MirValue::Map(a), MirValue::Map(b)) => a.cmp(b),
            (
                MirValue::Enum {
                    enum_name: ea,
                    variant: va,
                    fields: fa,
                },
                MirValue::Enum {
                    enum_name: eb,
                    variant: vb,
                    fields: fb,
                },
            ) => ea.cmp(eb).then_with(|| va.cmp(vb)).then_with(|| fa.cmp(fb)),
            (
                MirValue::Record {
                    name: na,
                    fields: fa,
                },
                MirValue::Record {
                    name: nb,
                    fields: fb,
                },
            ) => na.cmp(nb).then_with(|| fa.cmp(fb)),
            _ => Ordering::Equal,
        }
    }
}

pub(crate) fn opt_some(v: MirValue) -> MirValue {
    MirValue::Enum {
        enum_name: "Option".into(),
        variant: "Some".into(),
        fields: vec![v],
    }
}

pub(crate) fn opt_none() -> MirValue {
    MirValue::Enum {
        enum_name: "Option".into(),
        variant: "None".into(),
        fields: Vec::new(),
    }
}

thread_local! {
    static MIR_CHECKED_OVERFLOW: std::cell::Cell<bool> = const { std::cell::Cell::new(true) };
}

fn mir_checked_overflow() -> bool {
    MIR_CHECKED_OVERFLOW.with(|c| c.get())
}

pub fn eval_mir_fn(
    prog: &MirProgram,
    fn_name: &str,
    args: &[MirValue],
) -> Result<MirValue, String> {
    let (val, _) = eval_mir_fn_with_output(prog, fn_name, args)?;
    Ok(val)
}

/// Evaluates `fn_name(args)` in `--unchecked-overflow` mode (wrapping integer arithmetic,
/// matching `checked_overflow = false` in Cranelift JIT and LLVM AOT).
pub fn eval_mir_fn_unchecked(
    prog: &MirProgram,
    fn_name: &str,
    args: &[MirValue],
) -> Result<MirValue, String> {
    let prev = MIR_CHECKED_OVERFLOW.with(|c| c.replace(false));
    let res = eval_mir_fn(prog, fn_name, args);
    MIR_CHECKED_OVERFLOW.with(|c| c.set(prev));
    res
}

/// Evaluates `fn_name(args)` on `MirProgram`, capturing any stdout lines emitted via
/// `print`, `sys_write_stdout`, or `sys_write_stderr` (used by the browser WASM playground
/// and MIR execution tests).
/// Evaluates `fn_name` in MIR and returns BOTH the result AND all `print(...)` lines
/// produced prior to normal return or runtime trap (preserving pre-trap observable stdout parity).
pub fn eval_mir_fn_with_output_or_err(
    prog: &MirProgram,
    fn_name: &str,
    args: &[MirValue],
) -> (Result<MirValue, String>, Vec<String>) {
    let mut steps_left = 1_000_000usize;
    let mut output = Vec::new();
    let mut bufs: Vec<Vec<u8>> = Vec::new();
    let res = eval_mir_fn_bounded(prog, fn_name, args, &mut steps_left, &mut output, &mut bufs);
    (res, output)
}

pub fn eval_mir_fn_with_output(
    prog: &MirProgram,
    fn_name: &str,
    args: &[MirValue],
) -> Result<(MirValue, Vec<String>), String> {
    let (res, output) = eval_mir_fn_with_output_or_err(prog, fn_name, args);
    Ok((res?, output))
}

fn eval_mir_fn_bounded(
    prog: &MirProgram,
    fn_name: &str,
    args: &[MirValue],
    steps_left: &mut usize,
    output: &mut Vec<String>,
    bufs: &mut Vec<Vec<u8>>,
) -> Result<MirValue, String> {
    let (rv, _) = eval_mir_fn_bounded_out(prog, fn_name, args, steps_left, output, bufs)?;
    Ok(rv)
}

pub(crate) fn eval_mir_fn_bounded_out(
    prog: &MirProgram,
    fn_name: &str,
    args: &[MirValue],
    steps_left: &mut usize,
    output: &mut Vec<String>,
    bufs: &mut Vec<Vec<u8>>,
) -> Result<(MirValue, Option<MirValue>), String> {
    let (rv, inout_outs) =
        eval_mir_fn_bounded_inout(prog, fn_name, args, steps_left, output, bufs)?;
    let self_out = inout_outs.into_iter().find(|(i, _)| *i == 0).map(|(_, v)| v);
    Ok((rv, self_out))
}

/// Checks whether `MirInst::Call { dst, .. }` at `(bb_idx, inst_idx)` is in tail position.
///
/// Recognizes direct returns (`Return(Some(dst))`, `Return(None)`) as well as multi-hop
/// `if`/`else`/`match` merge-block forwarding chains (`Jump target(%dst) -> ... -> Return`),
/// ignoring no-op `RcMove` instructions along the tail path.
///
/// Returns:
/// - `Some(false)` when the callee's return value is returned directly to the caller;
/// - `Some(true)` when the caller discards the return value via `Return(None)` (`Unit`);
/// - `None` when the call is not in tail position.
fn is_tail_call_return_mode(
    f: &MirFunction,
    bb_idx: usize,
    inst_idx: usize,
    dst: MirVal,
) -> Option<bool> {
    let bb = f.blocks.get(bb_idx)?;
    if bb.insts[inst_idx + 1..]
        .iter()
        .any(|inst| !matches!(inst, MirInst::RcMove { .. }))
    {
        return None;
    }
    let mut tracked = Some(dst);
    let mut cur_term = &bb.term;
    for _ in 0..8 {
        match cur_term {
            MirTerminator::Return(Some(rv)) => {
                return if tracked == Some(*rv) {
                    Some(false)
                } else {
                    None
                };
            }
            MirTerminator::Return(None) => {
                return Some(true);
            }
            MirTerminator::Jump { target, args } => {
                let next_bb = f.blocks.get(target.0 as usize)?;
                if next_bb
                    .insts
                    .iter()
                    .any(|inst| !matches!(inst, MirInst::RcMove { .. }))
                {
                    return None;
                }
                if args.len() != next_bb.params.len() {
                    return None;
                }
                if let Some(tv) = tracked {
                    if let Some(pos) = args.iter().position(|a| *a == tv) {
                        tracked = Some(next_bb.params[pos].val);
                    } else {
                        // `dst` is not forwarded; only valid if the forwarding chain ends in `Return(None)`.
                        tracked = None;
                    }
                }
                cur_term = &next_bb.term;
            }
            _ => return None,
        }
    }
    None
}

#[inline]
fn fn_has_inout_or_self(f: &MirFunction) -> bool {
    !f.inout_params.is_empty() || f.params.first().is_some_and(|(n, _)| n == "self")
}

pub(crate) fn eval_mir_fn_bounded_inout(
    prog: &MirProgram,
    fn_name: &str,
    args: &[MirValue],
    steps_left: &mut usize,
    output: &mut Vec<String>,
    bufs: &mut Vec<Vec<u8>>,
) -> Result<(MirValue, Vec<(usize, MirValue)>), String> {
    let mut cur_fn_name = fn_name.to_string();
    let mut cur_args: Vec<MirValue> = args.to_vec();
    let mut locals: BTreeMap<String, MirValue> = BTreeMap::new();
    let mut vals: BTreeMap<MirVal, MirValue> = BTreeMap::new();
    let mut trampolined = false;
    let mut force_unit_return = false;

    'trampoline: loop {
        // Handle built-in & canonical stdlib static constructors before looking up MIR functions
        if let Some(res) = try_eval_builtin_call(&cur_fn_name, &cur_args, output, bufs)? {
            let rv = if force_unit_return { MirValue::Unit } else { res };
            return Ok((rv, Vec::new()));
        }

        let f: &MirFunction = prog
            .functions
            .iter()
            .find(|f| f.name == cur_fn_name)
            .ok_or_else(|| format!("MIR function `{}` not found", cur_fn_name))?;

        'self_tail: loop {
            if f.params.len() != cur_args.len() {
                return Err(format!(
                    "MIR function `{}` expects {} arg(s), got {}",
                    f.name,
                    f.params.len(),
                    cur_args.len()
                ));
            }
            locals.clear();
            for ((pname, _), aval) in f.params.iter().zip(cur_args.drain(..)) {
                locals.insert(pname.clone(), aval);
            }
            vals.clear();
            let mut cur_bb = 0usize;

            loop {
                if *steps_left == 0 {
                    return Err(format!(
                        "MIR evaluator step budget exceeded in `{}`",
                        f.name
                    ));
                }
                *steps_left -= 1;
                let bb = f
                    .blocks
                    .get(cur_bb)
                    .ok_or_else(|| format!("invalid block bb{} in `{}`", cur_bb, f.name))?;
                for (inst_idx, inst) in bb.insts.iter().enumerate() {
                    match inst {
                        MirInst::ConstInt { dst, val } => {
                            vals.insert(*dst, MirValue::Int(*val));
                        }
                        MirInst::ConstFloat { dst, val } => {
                            vals.insert(*dst, MirValue::Float(*val));
                        }
                        MirInst::ConstBool { dst, val } => {
                            vals.insert(*dst, MirValue::Bool(*val));
                        }
                        MirInst::ConstText { dst, val } => {
                            vals.insert(*dst, MirValue::Text(val.clone()));
                        }
                        MirInst::ConstUnit { dst } => {
                            vals.insert(*dst, MirValue::Unit);
                        }
                        MirInst::LoadLocal { dst, name, .. } => {
                            let v = locals.get(name).cloned().ok_or_else(|| {
                                format!("load of uninitialized local `${}` in `{}`", name, f.name)
                            })?;
                            vals.insert(*dst, v);
                        }
                MirInst::StoreLocal { name, val } => {
                    let v = vals
                        .get(val)
                        .cloned()
                        .ok_or_else(|| format!("undefined SSA value %{} in store", val.0))?;
                    locals.insert(name.clone(), v);
                }
                MirInst::UnaryOp { dst, op, operand, .. } => {
                    let ov = vals
                        .get(operand)
                        .cloned()
                        .ok_or_else(|| format!("undefined SSA value %{} in unary", operand.0))?;
                    let res = match (op.as_str(), ov) {
                        ("Neg", MirValue::Int(n)) => {
                            if mir_checked_overflow() {
                                let width = f.val_int_widths.get(dst).copied();
                                match width {
                                    Some((bits @ (8 | 16 | 32), true)) => {
                                        let min_v = -(1i64 << (bits - 1));
                                        if n == min_v {
                                            return Err(format!(
                                                "TAUT INTEGER OVERFLOW TRAP: signed {}-bit negation overflow (-{})",
                                                bits, n
                                            ));
                                        }
                                        MirValue::Int(n.wrapping_neg())
                                    }
                                    Some((_, false)) => {
                                        if n != 0 {
                                            return Err(format!(
                                                "TAUT INTEGER OVERFLOW TRAP: unsigned negation overflow (-{})",
                                                n
                                            ));
                                        }
                                        MirValue::Int(0)
                                    }
                                    _ => {
                                        if n == i64::MIN {
                                            return Err(
                                                "TAUT INTEGER OVERFLOW TRAP: signed 64-bit negation overflow"
                                                    .to_string(),
                                            );
                                        }
                                        MirValue::Int(n.wrapping_neg())
                                    }
                                }
                            } else {
                                MirValue::Int(n.wrapping_neg())
                            }
                        }
                        ("Neg", MirValue::Float(x)) => MirValue::Float(-x),
                        ("Not", MirValue::Bool(b)) => MirValue::Bool(!b),
                        ("BitNot", MirValue::Int(n)) => {
                            let v = match f.val_int_widths.get(dst).copied() {
                                Some((bits, signed)) if bits < 64 => {
                                    truncate_to_int_width(!n, bits, signed)
                                }
                                _ => !n,
                            };
                            MirValue::Int(v)
                        }
                        (other, v) => {
                            return Err(format!("unsupported MIR unary op `{}` on {:?}", other, v));
                        }
                    };
                    vals.insert(*dst, res);
                }
                MirInst::BinOp { dst, op, lhs, rhs, .. } => {
                    let lv = vals
                        .get(lhs)
                        .cloned()
                        .ok_or_else(|| format!("undefined SSA value %{} in binop lhs", lhs.0))?;
                    let rv = vals
                        .get(rhs)
                        .cloned()
                        .ok_or_else(|| format!("undefined SSA value %{} in binop rhs", rhs.0))?;
                    let width = f.val_int_widths.get(dst).copied();
                    let res = eval_binop_with_width(op, lv, rv, width, mir_checked_overflow())?;
                    vals.insert(*dst, res);
                }
                MirInst::CastInt { dst, operand, bits, signed } => {
                    let ov = vals
                        .get(operand)
                        .cloned()
                        .ok_or_else(|| format!("undefined SSA value %{} in cast", operand.0))?;
                    let MirValue::Int(n) = ov else {
                        return Err(format!("CastInt expected Int operand, got {:?}", ov));
                    };
                    let res = crate::eval_cast_int(n, *bits, *signed)?;
                    vals.insert(*dst, MirValue::Int(res));
                }
                MirInst::LoadIndex { dst, target, index, .. } => {
                    let tv = vals
                        .get(target)
                        .cloned()
                        .ok_or_else(|| format!("undefined SSA value %{} in LoadIndex target", target.0))?;
                    let iv = vals
                        .get(index)
                        .cloned()
                        .ok_or_else(|| format!("undefined SSA value %{} in LoadIndex index", index.0))?;
                    match (tv, iv) {
                        (MirValue::List(xs), MirValue::Int(i)) => {
                            if i < 0 || (i as usize) >= xs.len() {
                                return Err(format!("list index {} out of bounds (len={})", i, xs.len()));
                            }
                            vals.insert(*dst, xs[i as usize].clone());
                        }
                        (MirValue::Bytes(bs), MirValue::Int(i)) => {
                            let v = if i >= 0 && (i as usize) < bs.len() { bs[i as usize] as i64 } else { 0 };
                            vals.insert(*dst, MirValue::Int(v));
                        }
                        (MirValue::BytesSlice { data, start, len }, MirValue::Int(i)) => {
                            let v = if i >= 0 && (i as usize) < len && start + (i as usize) < data.len() {
                                data[start + (i as usize)] as i64
                            } else {
                                0
                            };
                            vals.insert(*dst, MirValue::Int(v));
                        }
                        (MirValue::Map(m), key) => {
                            let v = m
                                .get(&key)
                                .cloned()
                                .ok_or_else(|| format!("map key `{}` not found", key.format_taut_expr()))?;
                            vals.insert(*dst, v);
                        }
                        (t @ MirValue::Record { .. }, key) => {
                            let (rv, _) = eval_method_call(prog, t, "index", &[key], None, steps_left, output, bufs)?;
                            vals.insert(*dst, rv);
                        }
                        (t, i) => {
                            return Err(format!("unsupported LoadIndex on ({:?})[{:?}]", t, i));
                        }
                    }
                }
                MirInst::StoreIndex { target, index, val, .. } => {
                    let iv = vals
                        .get(index)
                        .cloned()
                        .ok_or_else(|| format!("undefined SSA value %{} in StoreIndex index", index.0))?;
                    let nv = vals
                        .get(val)
                        .cloned()
                        .ok_or_else(|| format!("undefined SSA value %{} in StoreIndex val", val.0))?;
                    let cur = locals
                        .get(target)
                        .cloned()
                        .ok_or_else(|| format!("StoreIndex on uninitialized local `${}`", target))?;
                    match (cur, iv) {
                        (MirValue::List(mut xs), MirValue::Int(i)) => {
                            if i < 0 || (i as usize) >= xs.len() {
                                return Err(format!("list store index {} out of bounds (len={})", i, xs.len()));
                            }
                            xs[i as usize] = nv;
                            locals.insert(target.clone(), MirValue::List(xs));
                        }
                        (MirValue::Bytes(mut bs), MirValue::Int(i)) => {
                            if i >= 0 && (i as usize) < bs.len() {
                                bs[i as usize] = (nv.as_i64()? & 0xFF) as u8;
                            }
                            locals.insert(target.clone(), MirValue::Bytes(bs));
                        }
                        (MirValue::Map(mut m), key) => {
                            m.insert(key, nv);
                            locals.insert(target.clone(), MirValue::Map(m));
                        }
                        (t @ MirValue::Record { .. }, key) => {
                            let (_, updated) =
                                eval_method_call(prog, t, "index_set", &[key, nv], None, steps_left, output, bufs)?;
                            if let Some(new_r) = updated {
                                locals.insert(target.clone(), new_r);
                            }
                        }
                        (t, i) => {
                            return Err(format!("unsupported StoreIndex on ({:?})[{:?}]", t, i));
                        }
                    }
                }
                MirInst::AllocRecord { dst, record, fields, .. } => {
                    let mut map = BTreeMap::new();
                    for (fname, fval) in fields {
                        let v = vals
                            .get(fval)
                            .cloned()
                            .ok_or_else(|| format!("undefined SSA value %{} in record field `{}`", fval.0, fname))?;
                        map.insert(fname.clone(), v);
                    }
                    vals.insert(
                        *dst,
                        MirValue::Record {
                            name: record.clone(),
                            fields: map,
                        },
                    );
                }
                MirInst::AllocEnum { dst, enum_name, variant, fields } => {
                    let mut fvs = Vec::with_capacity(fields.len());
                    for fv in fields {
                        fvs.push(
                            vals.get(fv)
                                .cloned()
                                .ok_or_else(|| format!("undefined SSA value %{} in enum field", fv.0))?,
                        );
                    }
                    vals.insert(
                        *dst,
                        MirValue::Enum {
                            enum_name: enum_name.clone(),
                            variant: variant.clone(),
                            fields: fvs,
                        },
                    );
                }
                MirInst::EnumTagEq { dst, target, variant } => {
                    let tv = vals
                        .get(target)
                        .cloned()
                        .ok_or_else(|| format!("undefined SSA value %{} in EnumTagEq", target.0))?;
                    let matched = match tv {
                        MirValue::Enum { variant: v, .. } => v == *variant,
                        _ => false,
                    };
                    vals.insert(*dst, MirValue::Bool(matched));
                }
                MirInst::EnumFieldLoad { dst, target, index, .. } => {
                    let tv = vals
                        .get(target)
                        .cloned()
                        .ok_or_else(|| format!("undefined SSA value %{} in EnumFieldLoad", target.0))?;
                    let MirValue::Enum { variant, fields, .. } = tv else {
                        return Err(format!("EnumFieldLoad on non-enum {:?}", tv));
                    };
                    let fv = fields
                        .get(*index)
                        .cloned()
                        .ok_or_else(|| format!("enum variant `{}` has no field index {}", variant, index))?;
                    vals.insert(*dst, fv);
                }
                MirInst::AllocTuple { dst, elems } => {
                    let mut es = Vec::with_capacity(elems.len());
                    for e in elems {
                        es.push(
                            vals.get(e)
                                .cloned()
                                .ok_or_else(|| format!("undefined SSA value %{} in tuple elem", e.0))?,
                        );
                    }
                    vals.insert(*dst, MirValue::Tuple(es));
                }
                MirInst::TupleLoad { dst, target, index, .. } => {
                    let tv = vals
                        .get(target)
                        .cloned()
                        .ok_or_else(|| format!("undefined SSA value %{} in TupleLoad", target.0))?;
                    let MirValue::Tuple(es) = tv else {
                        return Err(format!("TupleLoad on non-tuple {:?}", tv));
                    };
                    let ev = es
                        .get(*index)
                        .cloned()
                        .ok_or_else(|| format!("tuple index {} out of bounds (len={})", index, es.len()))?;
                    vals.insert(*dst, ev);
                }
                MirInst::AllocList { dst, elems } => {
                    let mut es = Vec::with_capacity(elems.len());
                    for e in elems {
                        es.push(
                            vals.get(e)
                                .cloned()
                                .ok_or_else(|| format!("undefined SSA value %{} in list elem", e.0))?,
                        );
                    }
                    vals.insert(*dst, MirValue::List(es));
                }
                MirInst::FieldLoad { dst, target, field, .. } => {
                    let tv = vals
                        .get(target)
                        .cloned()
                        .ok_or_else(|| format!("undefined SSA value %{} in field load", target.0))?;
                    let MirValue::Record { name, fields } = tv else {
                        return Err(format!("FieldLoad `{}` on non-record {:?}", field, tv));
                    };
                    let fv = fields
                        .get(field)
                        .cloned()
                        .ok_or_else(|| format!("record `{}` has no field `{}`", name, field))?;
                    vals.insert(*dst, fv);
                }
                MirInst::FieldStore { dst, target, field, val } => {
                    let tv = vals
                        .get(target)
                        .cloned()
                        .ok_or_else(|| format!("undefined SSA value %{} in field store", target.0))?;
                    let nv = vals
                        .get(val)
                        .cloned()
                        .ok_or_else(|| format!("undefined SSA value %{} in field store value", val.0))?;
                    let MirValue::Record { name, mut fields } = tv else {
                        return Err(format!("FieldStore `{}` on non-record {:?}", field, tv));
                    };
                    if !fields.contains_key(field) {
                        return Err(format!("record `{}` has no field `{}`", name, field));
                    }
                    fields.insert(field.clone(), nv);
                    vals.insert(*dst, MirValue::Record { name, fields });
                }
                MirInst::Call { dst, callee, args, .. } => {
                    let mut cargs = Vec::with_capacity(args.len());
                    for a in args {
                        cargs.push(
                            vals.get(a)
                                .cloned()
                                .ok_or_else(|| format!("undefined SSA value %{} in call", a.0))?,
                        );
                    }
                    let can_trampoline = (trampolined || !fn_has_inout_or_self(f))
                        && !f.call_inout_writebacks.contains_key(dst);
                    if can_trampoline
                        && let Some(discard_to_unit) =
                            is_tail_call_return_mode(f, cur_bb, inst_idx, *dst)
                    {
                        trampolined = true;
                        force_unit_return |= discard_to_unit;
                        cur_args = cargs;
                        if callee == &f.name {
                            continue 'self_tail;
                        }
                        cur_fn_name.clear();
                        cur_fn_name.push_str(callee);
                        continue 'trampoline;
                    }
                    let (rv, inout_outs) = eval_mir_fn_bounded_inout(
                        prog, callee, &cargs, steps_left, output, bufs,
                    )?;
                    if let Some(wbs) = f.call_inout_writebacks.get(dst) {
                        for (pidx, slot) in wbs {
                            if let Some((_, updated_v)) =
                                inout_outs.iter().find(|(i, _)| i == pidx)
                            {
                                locals.insert(slot.clone(), updated_v.clone());
                            }
                        }
                    }
                    vals.insert(*dst, rv);
                }
                MirInst::MethodCall {
                    dst,
                    receiver,
                    method,
                    args,
                    inout_slot,
                    inout_field,
                    ..
                } => {
                    let rv = vals
                        .get(receiver)
                        .cloned()
                        .ok_or_else(|| format!("undefined SSA value %{} in method receiver", receiver.0))?;
                    let mut margs = Vec::with_capacity(args.len());
                    for a in args {
                        margs.push(
                            vals.get(a)
                                .cloned()
                                .ok_or_else(|| format!("undefined SSA value %{} in method arg", a.0))?,
                        );
                    }
                    let int_width = f
                        .val_int_widths
                        .get(dst)
                        .or_else(|| f.val_int_widths.get(receiver))
                        .copied();
                    let (ret_val, updated_recv) =
                        eval_method_call(prog, rv, method, &margs, int_width, steps_left, output, bufs)?;
                    if let Some(new_r) = updated_recv {
                        if let Some(slot) = inout_slot {
                            locals.insert(slot.clone(), new_r);
                        } else if let Some((slot, fname)) = inout_field {
                            let cur = locals.get(slot).cloned().ok_or_else(|| {
                                format!("inout field writeback on missing local `${}`", slot)
                            })?;
                            let MirValue::Record { name, mut fields } = cur else {
                                return Err(format!(
                                    "inout field `{}.{}` writeback on non-record",
                                    slot, fname
                                ));
                            };
                            fields.insert(fname.clone(), new_r);
                            locals.insert(slot.clone(), MirValue::Record { name, fields });
                        }
                    }
                    vals.insert(*dst, ret_val);
                }
                MirInst::RcMove { .. } => {}
                MirInst::Trap { reason } => {
                    return Err(format!("MIR trap in `{}`: {}", f.name, reason));
                }
                MirInst::Unsupported { reason, .. } => {
                    return Err(format!("unsupported MIR op in `{}`: {}", f.name, reason));
                }
            }
        }
        match &bb.term {
            MirTerminator::Jump { target, args } => {
                let ti = target.0 as usize;
                let next_bb = f
                    .blocks
                    .get(ti)
                    .ok_or_else(|| format!("invalid jump target bb{}", target.0))?;
                if args.len() != next_bb.params.len() {
                    return Err(format!(
                        "jump bb{} -> bb{} arg count mismatch ({} vs {})",
                        cur_bb,
                        ti,
                        args.len(),
                        next_bb.params.len()
                    ));
                }
                let mut eval_args = Vec::with_capacity(args.len());
                for a in args {
                    eval_args.push(
                        vals.get(a)
                            .cloned()
                            .ok_or_else(|| format!("undefined edge arg %{}", a.0))?,
                    );
                }
                for (bp, av) in next_bb.params.iter().zip(eval_args.into_iter()) {
                    vals.insert(bp.val, av);
                }
                cur_bb = ti;
            }
            MirTerminator::Branch {
                cond,
                then_bb,
                then_args,
                else_bb,
                else_args,
            } => {
                let cv = vals
                    .get(cond)
                    .ok_or_else(|| format!("undefined branch cond %{}", cond.0))?
                    .as_bool()?;
                let (target, edge_args) = if cv {
                    (*then_bb, then_args.as_slice())
                } else {
                    (*else_bb, else_args.as_slice())
                };
                let ti = target.0 as usize;
                let next_bb = f
                    .blocks
                    .get(ti)
                    .ok_or_else(|| format!("invalid branch target bb{}", target.0))?;
                if edge_args.len() != next_bb.params.len() {
                    return Err(format!(
                        "branch bb{} -> bb{} arg count mismatch ({} vs {})",
                        cur_bb,
                        ti,
                        edge_args.len(),
                        next_bb.params.len()
                    ));
                }
                let mut eval_args = Vec::with_capacity(edge_args.len());
                for a in edge_args {
                    eval_args.push(
                        vals.get(a)
                            .cloned()
                            .ok_or_else(|| format!("undefined edge arg %{}", a.0))?,
                    );
                }
                for (bp, av) in next_bb.params.iter().zip(eval_args.into_iter()) {
                    vals.insert(bp.val, av);
                }
                cur_bb = ti;
            }
            MirTerminator::Return(Some(v)) => {
                let mut rv = vals
                    .get(v)
                    .cloned()
                    .ok_or_else(|| format!("undefined return value %{}", v.0))?;
                if force_unit_return {
                    rv = MirValue::Unit;
                }
                if trampolined {
                    return Ok((rv, Vec::new()));
                }
                let mut inout_outs = Vec::new();
                for &pidx in &f.inout_params {
                    if let Some((pname, _)) = f.params.get(pidx) {
                        if let Some(pv) = locals.get(pname) {
                            inout_outs.push((pidx, pv.clone()));
                        }
                    }
                }
                if inout_outs.is_empty() {
                    if let Some((n, _)) = f.params.first().filter(|(n, _)| n == "self") {
                        if let Some(pv) = locals.get(n) {
                            inout_outs.push((0, pv.clone()));
                        }
                    }
                }
                return Ok((rv, inout_outs));
            }
            MirTerminator::Return(None) => {
                if trampolined {
                    return Ok((MirValue::Unit, Vec::new()));
                }
                let mut inout_outs = Vec::new();
                for &pidx in &f.inout_params {
                    if let Some((pname, _)) = f.params.get(pidx) {
                        if let Some(pv) = locals.get(pname) {
                            inout_outs.push((pidx, pv.clone()));
                        }
                    }
                }
                if inout_outs.is_empty() {
                    if let Some((n, _)) = f.params.first().filter(|(n, _)| n == "self") {
                        if let Some(pv) = locals.get(n) {
                            inout_outs.push((0, pv.clone()));
                        }
                    }
                }
                return Ok((MirValue::Unit, inout_outs));
            }
            MirTerminator::Unreachable => {
                return Err(format!("executed unreachable block bb{} in `{}`", cur_bb, f.name));
            }
        }
            }
        }
    }
}


#[cfg(test)]
mod tailcall_tests {
    use super::*;
    use crate::lower_program_to_mir;

    #[test]
    fn tailcall_trampoline_handles_100k_self_mutual_and_unit_recursion() {
        let src = r#"
pub fn sum_tail(n Int, acc Int) Int {
    if n <= 0 {
        acc
    } else {
        sum_tail(n - 1, acc + n)
    }
}

pub fn sum_match_tail(n Int, acc Int) Int {
    match n {
        0 => acc
        _ => sum_match_tail(n - 1, acc + n)
    }
}

pub fn is_even(n Int) Bool {
    if n == 0 { true } else { is_odd(n - 1) }
}

pub fn is_odd(n Int) Bool {
    if n == 0 { false } else { is_even(n - 1) }
}

pub fn countdown_unit(n Int) {
    if n <= 0 {
        return
    }
    countdown_unit(n - 1)
}

pub fn add_inout(inout x Int, delta Int) Int {
    x = x + delta
    x
}

pub fn caller_with_inout_and_tail(seed Int) Int {
    var v = seed
    let _r = add_inout(v, 7)
    sum_tail(10000, v)
}

pub fn bump_then_tail(inout x Int) Int {
    x = x + 10
    sum_tail(10000, x)
}

pub fn verify_inout_tail_caller(seed Int) Int {
    var v = seed
    let s = bump_then_tail(v)
    // v must be written back to seed+10 (not lost to trampoline!), and s = 50_005_000 + (seed+10)
    s + v
}

pub fn unit_discarding_int_tail(n Int) {
    if n <= 0 {
        return
    }
    sum_tail(n, 0)
}

pub fn spin_forever(n Int) Int {
    spin_forever(n + 1)
}
"#;
        let prog = taut_syntax::parse(src).expect("parse tailcall program");
        let mir = lower_program_to_mir(&prog);

        // 100,000-deep if/else merge-block self-tail recursion (O(1) Rust stack!)
        assert_eq!(
            eval_mir_fn(&mir, "sum_tail", &[MirValue::Int(100_000), MirValue::Int(0)]).unwrap(),
            MirValue::Int(5_000_050_000)
        );
        // 50,000-deep match-arm merge-block self-tail recursion
        assert_eq!(
            eval_mir_fn(&mir, "sum_match_tail", &[MirValue::Int(50_000), MirValue::Int(0)])
                .unwrap(),
            MirValue::Int(1_250_025_000)
        );
        // 50,000-deep mutual tail recursion (even <-> odd)
        assert_eq!(
            eval_mir_fn(&mir, "is_even", &[MirValue::Int(50_000)]).unwrap(),
            MirValue::Bool(true)
        );
        assert_eq!(
            eval_mir_fn(&mir, "is_odd", &[MirValue::Int(50_001)]).unwrap(),
            MirValue::Bool(true)
        );
        // 25,000-deep Unit-returning tail recursion
        assert_eq!(
            eval_mir_fn(&mir, "countdown_unit", &[MirValue::Int(25_000)]).unwrap(),
            MirValue::Unit
        );
        // Soundness: inout writeback preserved both before and across a function with inout + tailcall
        assert_eq!(
            eval_mir_fn(&mir, "caller_with_inout_and_tail", &[MirValue::Int(3)]).unwrap(),
            MirValue::Int(50_005_010)
        );
        assert_eq!(
            eval_mir_fn(&mir, "verify_inout_tail_caller", &[MirValue::Int(5)]).unwrap(),
            MirValue::Int(50_005_030)
        );
        // Soundness: Unit function ending in Int-returning tail call still returns Unit
        assert_eq!(
            eval_mir_fn(&mir, "unit_discarding_int_tail", &[MirValue::Int(10_000)]).unwrap(),
            MirValue::Unit
        );
        // Infinite tail recursion cleanly hits step budget instead of overflowing the stack
        let err = eval_mir_fn(&mir, "spin_forever", &[MirValue::Int(0)])
            .expect_err("infinite tail recursion must hit step budget");
        assert!(
            err.contains("step budget exceeded"),
            "unexpected error: {}",
            err
        );
    }
}
