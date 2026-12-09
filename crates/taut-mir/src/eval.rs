//! Independent Reference & Model-Checking Evaluator for `taut-mir` (`eval_mir_fn`).
//!
//! Directly executes MIR CFG basic blocks with MLIR-style block arguments and explicit local
//! variable slots so control-flow, exact two's-complement integer arithmetic, records, enums,
//! tuples, lists, and canonical value-semantic `Map`/`Set` operations share ONE semantics across
//! Cranelift JIT, LLVM AOT, and the executable `StateMachine` model checker.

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

fn opt_some(v: MirValue) -> MirValue {
    MirValue::Enum {
        enum_name: "Option".into(),
        variant: "Some".into(),
        fields: vec![v],
    }
}

fn opt_none() -> MirValue {
    MirValue::Enum {
        enum_name: "Option".into(),
        variant: "None".into(),
        fields: Vec::new(),
    }
}

pub fn eval_mir_fn(
    prog: &MirProgram,
    fn_name: &str,
    args: &[MirValue],
) -> Result<MirValue, String> {
    let (val, _) = eval_mir_fn_with_output(prog, fn_name, args)?;
    Ok(val)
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

fn eval_mir_fn_bounded_out(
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

fn eval_mir_fn_bounded_inout(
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
                        ("Neg", MirValue::Int(n)) => MirValue::Int(n.wrapping_neg()),
                        ("Neg", MirValue::Float(x)) => MirValue::Float(-x),
                        ("Not", MirValue::Bool(b)) => MirValue::Bool(!b),
                        ("BitNot", MirValue::Int(n)) => MirValue::Int(!n),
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
                    let res = eval_binop(op, lv, rv)?;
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
                            let (rv, _) = eval_method_call(prog, t, "index", &[key], steps_left, output, bufs)?;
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
                                eval_method_call(prog, t, "index_set", &[key, nv], steps_left, output, bufs)?;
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
                    let (ret_val, updated_recv) =
                        eval_method_call(prog, rv, method, &margs, steps_left, output, bufs)?;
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

#[inline(never)]
fn try_eval_builtin_call(
    fn_name: &str,
    args: &[MirValue],
    output: &mut Vec<String>,
    bufs: &mut Vec<Vec<u8>>,
) -> Result<Option<MirValue>, String> {
    match fn_name {
        "print" | "__print_int" | "__print_float" | "__print_bool" | "__print_text"
            if !args.is_empty() =>
        {
            let parts: Vec<String> = args
                .iter()
                .map(|a| match a {
                    MirValue::Int(n) => n.to_string(),
                    MirValue::Float(x) => {
                        let clean = if *x == 0.0 { 0.0 } else { *x };
                        format!("{}", clean)
                    }
                    MirValue::Bool(b) => (if *b { "true" } else { "false" }).to_string(),
                    MirValue::Text(s) => s.clone(),
                    other => other.format_taut_expr(),
                })
                .collect();
            output.push(parts.join(" "));
            Ok(Some(MirValue::Unit))
        }
        "__print_int_part"
        | "__print_float_part"
        | "__print_bool_part"
        | "__print_text_part"
            if args.len() == 1 =>
        {
            let part = match &args[0] {
                MirValue::Int(n) => n.to_string(),
                MirValue::Float(x) => {
                    let clean = if *x == 0.0 { 0.0 } else { *x };
                    format!("{}", clean)
                }
                MirValue::Bool(b) => (if *b { "true" } else { "false" }).to_string(),
                MirValue::Text(s) => s.clone(),
                other => other.format_taut_expr(),
            };
            if let Some(last) = output.last_mut() {
                if !last.is_empty() {
                    last.push(' ');
                }
                last.push_str(&part);
            } else {
                output.push(part);
            }
            Ok(Some(MirValue::Unit))
        }
        "__mir_assert" if args.len() == 1 => {
            if matches!(args[0], MirValue::Bool(true)) {
                Ok(Some(MirValue::Unit))
            } else {
                Err(format!("assertion failed (value={})", args[0].format_taut_expr()))
            }
        }
        "__mir_to_int" if args.len() == 1 => match &args[0] {
            MirValue::Int(n) => Ok(Some(MirValue::Int(*n))),
            MirValue::Float(f) => Ok(Some(MirValue::Int(*f as i64))),
            MirValue::Bool(b) => Ok(Some(MirValue::Int(if *b { 1 } else { 0 }))),
            other => Err(format!("cannot cast `{}` to Int", other.format_taut_expr())),
        },
        "__mir_to_float" if args.len() == 1 => match &args[0] {
            MirValue::Float(f) => Ok(Some(MirValue::Float(*f))),
            MirValue::Int(n) => Ok(Some(MirValue::Float(*n as f64))),
            other => Err(format!("cannot cast `{}` to Float", other.format_taut_expr())),
        },
        "__mir_to_f32" if args.len() == 1 => match &args[0] {
            MirValue::Float(f) => Ok(Some(MirValue::Float((*f as f32) as f64))),
            MirValue::Int(n) => Ok(Some(MirValue::Float((*n as f32) as f64))),
            other => Err(format!("cannot cast `{}` to Float32", other.format_taut_expr())),
        },
        "sys_write_stdout" | "sys_write_stderr" if args.len() == 1 => {
            let text = match &args[0] {
                MirValue::Text(s) => s.clone(),
                other => other.format_taut_expr(),
            };
            let n = text.len() as i64;
            output.push(text);
            Ok(Some(MirValue::Int(n)))
        }
        "panic" if args.len() == 1 => {
            let msg = match &args[0] {
                MirValue::Text(s) => s.clone(),
                other => other.format_taut_expr(),
            };
            Err(format!("panic: {}", msg))
        }
        "Ok" if args.len() == 1 => Ok(Some(MirValue::Enum {
            enum_name: "Result".into(),
            variant: "Ok".into(),
            fields: vec![args[0].clone()],
        })),
        "Err" if args.len() == 1 => Ok(Some(MirValue::Enum {
            enum_name: "Result".into(),
            variant: "Err".into(),
            fields: vec![args[0].clone()],
        })),
        "Some" if args.len() == 1 => Ok(Some(opt_some(args[0].clone()))),
        "str_concat" if args.len() == 2 => match (&args[0], &args[1]) {
            (MirValue::Text(a), MirValue::Text(b)) => Ok(Some(MirValue::Text(format!("{a}{b}")))),
            _ => Err("`str_concat` expects (Text, Text)".into()),
        },
        "byte_at" if args.len() == 2 => match (&args[0], &args[1]) {
            (MirValue::Text(s), MirValue::Int(i)) => {
                if *i < 0 || (*i as usize) >= s.len() {
                    Ok(Some(MirValue::Int(-1)))
                } else {
                    Ok(Some(MirValue::Int(s.as_bytes()[*i as usize] as i64)))
                }
            }
            _ => Err("`byte_at` expects (Text, Int)".into()),
        },
        "str_slice" if args.len() == 3 => match (&args[0], &args[1], &args[2]) {
            (MirValue::Text(s), MirValue::Int(a), MirValue::Int(b)) => {
                let start = (*a).clamp(0, s.len() as i64) as usize;
                let end = (*b).clamp(start as i64, s.len() as i64) as usize;
                Ok(Some(MirValue::Text(
                    String::from_utf8_lossy(&s.as_bytes()[start..end]).into_owned(),
                )))
            }
            _ => Err("`str_slice` expects (Text, Int, Int)".into()),
        },
        "byte_to_text" if args.len() == 1 => {
            let b = (args[0].as_i64()? & 0xff) as u8;
            Ok(Some(MirValue::Text(
                String::from_utf8_lossy(&[b]).into_owned(),
            )))
        }
        "int_to_float" if args.len() == 1 => {
            Ok(Some(MirValue::Float(args[0].as_i64()? as f64)))
        }
        "int_to_f32" if args.len() == 1 => {
            Ok(Some(MirValue::Float((args[0].as_i64()? as f32) as f64)))
        }
        "float_to_f32" if args.len() == 1 => match &args[0] {
            MirValue::Float(x) => Ok(Some(MirValue::Float((*x as f32) as f64))),
            MirValue::Int(n) => Ok(Some(MirValue::Float((*n as f32) as f64))),
            other => Err(format!("`float_to_f32` expects Float, got {:?}", other)),
        },
        "float_to_int" if args.len() == 1 => match &args[0] {
            MirValue::Float(x) => Ok(Some(MirValue::Int(*x as i64))),
            other => Err(format!("`float_to_int` expects Float, got {:?}", other)),
        },
        "int_to_text" if args.len() == 1 => Ok(Some(MirValue::Text(args[0].as_i64()?.to_string()))),
        "int_fmt_radix" if args.len() == 4 => {
            let n = args[0].as_i64()?;
            let radix = args[1].as_i64()?;
            let upper = args[2].as_i64()? != 0;
            let min_width = args[3].as_i64()?.clamp(0, 64) as usize;
            let base: u64 = match radix {
                2 | 8 | 10 | 16 => radix as u64,
                _ => 10,
            };
            let neg = n < 0;
            let mut v = n.unsigned_abs();
            let digits = if upper { b"0123456789ABCDEF" } else { b"0123456789abcdef" };
            let mut buf = Vec::new();
            loop {
                buf.push(digits[(v % base) as usize] as char);
                v /= base;
                if v == 0 {
                    break;
                }
            }
            buf.reverse();
            let mut out = String::new();
            if neg {
                out.push('-');
            }
            let cur = buf.len() + usize::from(neg);
            for _ in cur..min_width {
                out.push('0');
            }
            for ch in buf {
                out.push(ch);
            }
            Ok(Some(MirValue::Text(out)))
        }
        "float_to_text" if args.len() == 1 => match &args[0] {
            MirValue::Float(x) => {
                let clean = if *x == 0.0 { 0.0 } else { *x };
                Ok(Some(MirValue::Text(format!("{}", clean))))
            }
            other => Err(format!("`float_to_text` expects Float, got {:?}", other)),
        },
        "float_fmt_fixed" if args.len() == 2 => match &args[0] {
            MirValue::Float(x) => {
                let p = args[1].as_i64()?.clamp(0, 12) as usize;
                let s = if x.is_nan() {
                    "nan".to_string()
                } else if x.is_infinite() {
                    if x.is_sign_negative() { "-inf".to_string() } else { "inf".to_string() }
                } else {
                    let mut s = format!("{:.*}", p, x);
                    if s.starts_with('-') && s[1..].bytes().all(|b| b == b'0' || b == b'.') {
                        s.remove(0);
                    }
                    s
                };
                Ok(Some(MirValue::Text(s)))
            }
            other => Err(format!("`float_fmt_fixed` expects Float, got {:?}", other)),
        },
        "f32_to_text" if args.len() == 1 => match &args[0] {
            MirValue::Float(x) => {
                let v = *x as f32;
                let clean = if v == 0.0 { 0.0f32 } else { v };
                Ok(Some(MirValue::Text(format!("{}", clean))))
            }
            other => Err(format!("`f32_to_text` expects Float32, got {:?}", other)),
        },
        "parse_int" if args.len() == 1 => match &args[0] {
            MirValue::Text(s) => Ok(Some(MirValue::Int(s.trim().parse::<i64>().unwrap_or(0)))),
            other => Err(format!("`parse_int` expects Text, got {:?}", other)),
        },
        "parse_float" if args.len() == 1 => match &args[0] {
            MirValue::Text(s) => {
                let v = s.trim().parse::<f64>().unwrap_or(f64::NAN);
                Ok(Some(MirValue::Float(v)))
            }
            other => Err(format!("`parse_float` expects Text, got {:?}", other)),
        },
        "parse_f32" if args.len() == 1 => match &args[0] {
            MirValue::Text(s) => {
                let v = s.trim().parse::<f32>().unwrap_or(f32::NAN) as f64;
                Ok(Some(MirValue::Float(v)))
            }
            other => Err(format!("`parse_f32` expects Text, got {:?}", other)),
        },
        "float_is_nan" if args.len() == 1 => match &args[0] {
            MirValue::Float(x) => Ok(Some(MirValue::Bool(x.is_nan()))),
            other => Err(format!("`float_is_nan` expects Float, got {:?}", other)),
        },
        "float_is_finite" if args.len() == 1 => match &args[0] {
            MirValue::Float(x) => Ok(Some(MirValue::Bool(x.is_finite()))),
            other => Err(format!("`float_is_finite` expects Float, got {:?}", other)),
        },
        "f32_from_bits" if args.len() == 1 => Ok(Some(MirValue::Float(
            f32::from_bits(args[0].as_i64()? as u32) as f64,
        ))),
        "f32_to_bits" if args.len() == 1 => match &args[0] {
            MirValue::Float(x) => Ok(Some(MirValue::Int((*x as f32).to_bits() as i64))),
            MirValue::Int(n) => Ok(Some(MirValue::Int((*n as f32).to_bits() as i64))),
            other => Err(format!("`f32_to_bits` expects Float32, got {:?}", other)),
        },
        "f64_from_bits" if args.len() == 1 => Ok(Some(MirValue::Float(f64::from_bits(
            args[0].as_i64()? as u64,
        )))),
        "f64_to_bits" | "float_bits" if args.len() == 1 => match &args[0] {
            MirValue::Float(x) => Ok(Some(MirValue::Int(x.to_bits() as i64))),
            MirValue::Int(n) => Ok(Some(MirValue::Int((*n as f64).to_bits() as i64))),
            other => Err(format!("`f64_to_bits` expects Float, got {:?}", other)),
        },
        "display" if args.len() == 1 => Ok(Some(MirValue::Text(mir_value_display(&args[0])))),
        "hash" if args.len() == 1 => Ok(Some(MirValue::Int(mir_value_hash(&args[0])))),
        "eq" if args.len() == 2 => Ok(Some(MirValue::Bool(args[0] == args[1]))),
        "clz" if args.len() == 1 => Ok(Some(MirValue::Int(
            (args[0].as_i64()? as u64).leading_zeros() as i64,
        ))),
        "ctz" if args.len() == 1 => Ok(Some(MirValue::Int(
            (args[0].as_i64()? as u64).trailing_zeros() as i64,
        ))),
        "popcnt" if args.len() == 1 => Ok(Some(MirValue::Int(
            (args[0].as_i64()? as u64).count_ones() as i64,
        ))),
        "bswap16" if args.len() == 1 => Ok(Some(MirValue::Int(
            (args[0].as_i64()? as u16).swap_bytes() as i64,
        ))),
        "bswap32" if args.len() == 1 => Ok(Some(MirValue::Int(
            (args[0].as_i64()? as u32).swap_bytes() as i64,
        ))),
        "bswap64" if args.len() == 1 => Ok(Some(MirValue::Int(
            (args[0].as_i64()? as u64).swap_bytes() as i64,
        ))),
        "rotl64" if args.len() == 2 => Ok(Some(MirValue::Int(
            (args[0].as_i64()? as u64).rotate_left((args[1].as_i64()? as u32) & 63) as i64,
        ))),
        "rotr64" if args.len() == 2 => Ok(Some(MirValue::Int(
            (args[0].as_i64()? as u64).rotate_right((args[1].as_i64()? as u32) & 63) as i64,
        ))),
        "math_sqrt" | "gpu_sqrt" if args.len() == 1 => match &args[0] {
            MirValue::Float(x) => Ok(Some(MirValue::Float(x.sqrt()))),
            MirValue::Int(n) => Ok(Some(MirValue::Float((*n as f64).sqrt()))),
            other => Err(format!("`{fn_name}` expects Float, got {:?}", other)),
        },
        "gpu_rsqrt" if args.len() == 1 => match &args[0] {
            MirValue::Float(x) => Ok(Some(MirValue::Float(1.0 / x.sqrt()))),
            other => Err(format!("`gpu_rsqrt` expects Float, got {:?}", other)),
        },
        "math_exp" | "gpu_exp" if args.len() == 1 => match &args[0] {
            MirValue::Float(x) => Ok(Some(MirValue::Float(x.exp()))),
            other => Err(format!("`{fn_name}` expects Float, got {:?}", other)),
        },
        "math_log" if args.len() == 1 => match &args[0] {
            MirValue::Float(x) => Ok(Some(MirValue::Float(x.ln()))),
            other => Err(format!("`math_log` expects Float, got {:?}", other)),
        },
        "math_sin" | "gpu_sin" if args.len() == 1 => match &args[0] {
            MirValue::Float(x) => Ok(Some(MirValue::Float(x.sin()))),
            other => Err(format!("`{fn_name}` expects Float, got {:?}", other)),
        },
        "math_cos" | "gpu_cos" if args.len() == 1 => match &args[0] {
            MirValue::Float(x) => Ok(Some(MirValue::Float(x.cos()))),
            other => Err(format!("`{fn_name}` expects Float, got {:?}", other)),
        },
        "math_tanh" | "gpu_tanh" if args.len() == 1 => match &args[0] {
            MirValue::Float(x) => Ok(Some(MirValue::Float(x.tanh()))),
            other => Err(format!("`{fn_name}` expects Float, got {:?}", other)),
        },
        "math_pow" | "gpu_pow" if args.len() == 2 => match (&args[0], &args[1]) {
            (MirValue::Float(a), MirValue::Float(b)) => Ok(Some(MirValue::Float(a.powf(*b)))),
            _ => Err(format!("`{fn_name}` expects (Float, Float)")),
        },
        "gpu_fma" if args.len() == 3 => match (&args[0], &args[1], &args[2]) {
            (MirValue::Float(a), MirValue::Float(b), MirValue::Float(c)) => {
                Ok(Some(MirValue::Float((*a as f32).mul_add(*b as f32, *c as f32) as f64)))
            }
            _ => Err("`gpu_fma` expects (Float32, Float32, Float32)".into()),
        },
        "math_fma" if args.len() == 3 => match (&args[0], &args[1], &args[2]) {
            (MirValue::Float(a), MirValue::Float(b), MirValue::Float(c)) => {
                Ok(Some(MirValue::Float(a.mul_add(*b, *c))))
            }
            _ => Err("`math_fma` expects (Float, Float, Float)".into()),
        },
        "buf_new" if args.is_empty() => {
            bufs.push(Vec::new());
            Ok(Some(MirValue::Int(bufs.len() as i64)))
        }
        "buf_push_str" if args.len() == 2 => {
            let h = args[0].as_i64()?;
            let MirValue::Text(s) = &args[1] else {
                return Err("`buf_push_str` expects (Int, Text)".into());
            };
            if h >= 1 && (h as usize) <= bufs.len() {
                let b = &mut bufs[(h - 1) as usize];
                b.extend_from_slice(s.as_bytes());
                Ok(Some(MirValue::Int(b.len() as i64)))
            } else {
                Ok(Some(MirValue::Int(0)))
            }
        }
        "buf_push_slice" if args.len() == 4 => {
            let h = args[0].as_i64()?;
            let MirValue::Text(s) = &args[1] else {
                return Err("`buf_push_slice` expects (Int, Text, Int, Int)".into());
            };
            let st = args[2].as_i64()?.clamp(0, s.len() as i64) as usize;
            let en = args[3].as_i64()?.clamp(st as i64, s.len() as i64) as usize;
            if h >= 1 && (h as usize) <= bufs.len() {
                let b = &mut bufs[(h - 1) as usize];
                b.extend_from_slice(&s.as_bytes()[st..en]);
                Ok(Some(MirValue::Int(b.len() as i64)))
            } else {
                Ok(Some(MirValue::Int(0)))
            }
        }
        "buf_push_bytes_range" if args.len() == 4 => {
            let h = args[0].as_i64()?;
            let MirValue::Bytes(src) = &args[1] else {
                return Err("`buf_push_bytes_range` expects (Int, Bytes, Int, Int)".into());
            };
            let st = args[2].as_i64()?.clamp(0, src.len() as i64) as usize;
            let en = args[3].as_i64()?.clamp(st as i64, src.len() as i64) as usize;
            if h >= 1 && (h as usize) <= bufs.len() {
                let b = &mut bufs[(h - 1) as usize];
                b.extend_from_slice(&src[st..en]);
                Ok(Some(MirValue::Int(b.len() as i64)))
            } else {
                Ok(Some(MirValue::Int(0)))
            }
        }
        "buf_push_byte" if args.len() == 2 => {
            let h = args[0].as_i64()?;
            let bv = (args[1].as_i64()? & 0xFF) as u8;
            if h >= 1 && (h as usize) <= bufs.len() {
                let b = &mut bufs[(h - 1) as usize];
                b.push(bv);
                Ok(Some(MirValue::Int(b.len() as i64)))
            } else {
                Ok(Some(MirValue::Int(0)))
            }
        }
        "buf_push_int" if args.len() == 2 => {
            let h = args[0].as_i64()?;
            let iv = args[1].as_i64()?;
            if h >= 1 && (h as usize) <= bufs.len() {
                let b = &mut bufs[(h - 1) as usize];
                b.extend_from_slice(iv.to_string().as_bytes());
                Ok(Some(MirValue::Int(b.len() as i64)))
            } else {
                Ok(Some(MirValue::Int(0)))
            }
        }
        "buf_finish" if args.len() == 1 => {
            let h = args[0].as_i64()?;
            if h >= 1 && (h as usize) <= bufs.len() {
                let raw = std::mem::take(&mut bufs[(h - 1) as usize]);
                Ok(Some(MirValue::Text(String::from_utf8_lossy(&raw).into_owned())))
            } else {
                Ok(Some(MirValue::Text(String::new())))
            }
        }
        "bytes_new" | "Bytes.new" if args.is_empty() || args.len() == 1 => {
            let cap = if args.is_empty() {
                0
            } else {
                args[0].as_i64()?.max(0) as usize
            };
            Ok(Some(MirValue::Bytes(Vec::with_capacity(cap.min(1 << 20)))))
        }
        "bytes_filled" | "Bytes.filled" if args.len() == 2 => {
            let n = args[0].as_i64()?.max(0) as usize;
            let fill = (args[1].as_i64()? & 0xFF) as u8;
            Ok(Some(MirValue::Bytes(vec![fill; n])))
        }
        "Bytes.from_text" if args.len() == 1 => match &args[0] {
            MirValue::Text(s) => Ok(Some(MirValue::Bytes(s.as_bytes().to_vec()))),
            other => Err(format!("`Bytes.from_text` expects Text, got {:?}", other)),
        },
        "Text.from_int" if args.len() == 1 => {
            Ok(Some(MirValue::Text(args[0].as_i64()?.to_string())))
        }
        "Text.from_float" if args.len() == 1 => {
            let x = args[0].as_f64()?;
            let clean = if x == 0.0 { 0.0 } else { x };
            Ok(Some(MirValue::Text(format!("{}", clean))))
        }
        "Text.from_f32" if args.len() == 1 => {
            let x = args[0].as_f64()? as f32;
            let clean = if x == 0.0 { 0.0f32 } else { x };
            Ok(Some(MirValue::Text(format!("{}", clean))))
        }
        "Text.from_byte" if args.len() == 1 => {
            let b = (args[0].as_i64()? & 0xFF) as u8;
            Ok(Some(MirValue::Text(char::from(b).to_string())))
        }
        "Float.from_bits" | "Float64.from_bits" if args.len() == 1 => {
            Ok(Some(MirValue::Float(f64::from_bits(args[0].as_i64()? as u64))))
        }
        "Float32.from_bits" if args.len() == 1 => {
            Ok(Some(MirValue::Float(f32::from_bits(args[0].as_i64()? as u32) as f64)))
        }
        "Float.parse_lossy" | "Float64.parse_lossy" if args.len() == 1 => match &args[0] {
            MirValue::Text(s) => {
                let v = s.trim().parse::<f64>().unwrap_or(f64::NAN);
                Ok(Some(MirValue::Float(v)))
            }
            other => Err(format!("`Float.parse_lossy` expects Text, got {:?}", other)),
        },
        "Float32.parse_lossy" if args.len() == 1 => match &args[0] {
            MirValue::Text(s) => {
                let v = s.trim().parse::<f32>().unwrap_or(f32::NAN) as f64;
                Ok(Some(MirValue::Float(v)))
            }
            other => Err(format!("`Float32.parse_lossy` expects Text, got {:?}", other)),
        },
        "Ptr.null" | "MutPtr.null" if args.is_empty() => Ok(Some(MirValue::Int(0))),
        "bytes_len" if args.len() == 1 => match &args[0] {
            MirValue::Bytes(bs) => Ok(Some(MirValue::Int(bs.len() as i64))),
            other => Err(format!("`bytes_len` expects Bytes, got {:?}", other)),
        },
        "bytes_get" if args.len() == 2 => match &args[0] {
            MirValue::Bytes(bs) => {
                let idx = args[1].as_i64()?;
                let v = if idx >= 0 && (idx as usize) < bs.len() {
                    bs[idx as usize] as i64
                } else {
                    0
                };
                Ok(Some(MirValue::Int(v)))
            }
            other => Err(format!("`bytes_get` expects Bytes, got {:?}", other)),
        },
        "bytes_set" if args.len() == 3 => match &args[0] {
            MirValue::Bytes(bs) => {
                let mut out = bs.clone();
                let idx = args[1].as_i64()?;
                let bv = (args[2].as_i64()? & 0xFF) as u8;
                if idx >= 0 && (idx as usize) < out.len() {
                    out[idx as usize] = bv;
                }
                Ok(Some(MirValue::Bytes(out)))
            }
            other => Err(format!("`bytes_set` expects Bytes, got {:?}", other)),
        },
        "bytes_push" if args.len() == 2 => match &args[0] {
            MirValue::Bytes(bs) => {
                let mut out = bs.clone();
                out.push((args[1].as_i64()? & 0xFF) as u8);
                Ok(Some(MirValue::Bytes(out)))
            }
            other => Err(format!("`bytes_push` expects Bytes, got {:?}", other)),
        },
        "bytes_read_u16_le" | "bytes_read_u16_be" if args.len() == 2 => match &args[0] {
            MirValue::Bytes(bs) => {
                let off = args[1].as_i64()?;
                let v = if off >= 0 && (off as usize) + 2 <= bs.len() {
                    let s = &bs[off as usize..(off as usize) + 2];
                    if fn_name.ends_with("_le") {
                        u16::from_le_bytes([s[0], s[1]]) as i64
                    } else {
                        u16::from_be_bytes([s[0], s[1]]) as i64
                    }
                } else {
                    0
                };
                Ok(Some(MirValue::Int(v)))
            }
            other => Err(format!("`{fn_name}` expects Bytes, got {:?}", other)),
        },
        "bytes_read_u32_le" | "bytes_read_u32_be" if args.len() == 2 => match &args[0] {
            MirValue::Bytes(bs) => {
                let off = args[1].as_i64()?;
                let v = if off >= 0 && (off as usize) + 4 <= bs.len() {
                    let s = &bs[off as usize..(off as usize) + 4];
                    if fn_name.ends_with("_le") {
                        u32::from_le_bytes([s[0], s[1], s[2], s[3]]) as i64
                    } else {
                        u32::from_be_bytes([s[0], s[1], s[2], s[3]]) as i64
                    }
                } else {
                    0
                };
                Ok(Some(MirValue::Int(v)))
            }
            other => Err(format!("`{fn_name}` expects Bytes, got {:?}", other)),
        },
        "bytes_read_u64_le" | "bytes_read_u64_be" if args.len() == 2 => match &args[0] {
            MirValue::Bytes(bs) => {
                let off = args[1].as_i64()?;
                let v = if off >= 0 && (off as usize) + 8 <= bs.len() {
                    let mut arr = [0u8; 8];
                    arr.copy_from_slice(&bs[off as usize..(off as usize) + 8]);
                    if fn_name.ends_with("_le") {
                        u64::from_le_bytes(arr) as i64
                    } else {
                        u64::from_be_bytes(arr) as i64
                    }
                } else {
                    0
                };
                Ok(Some(MirValue::Int(v)))
            }
            other => Err(format!("`{fn_name}` expects Bytes, got {:?}", other)),
        },
        "bytes_write_u16_le" | "bytes_write_u16_be" if args.len() == 3 => match &args[0] {
            MirValue::Bytes(bs) => {
                let mut out = bs.clone();
                let off = args[1].as_i64()?;
                let val = args[2].as_i64()? as u16;
                if off >= 0 && (off as usize) + 2 <= out.len() {
                    let enc = if fn_name.ends_with("_le") {
                        val.to_le_bytes()
                    } else {
                        val.to_be_bytes()
                    };
                    out[off as usize..(off as usize) + 2].copy_from_slice(&enc);
                }
                Ok(Some(MirValue::Bytes(out)))
            }
            other => Err(format!("`{fn_name}` expects Bytes, got {:?}", other)),
        },
        "bytes_write_u32_le" | "bytes_write_u32_be" if args.len() == 3 => match &args[0] {
            MirValue::Bytes(bs) => {
                let mut out = bs.clone();
                let off = args[1].as_i64()?;
                let val = args[2].as_i64()? as u32;
                if off >= 0 && (off as usize) + 4 <= out.len() {
                    let enc = if fn_name.ends_with("_le") {
                        val.to_le_bytes()
                    } else {
                        val.to_be_bytes()
                    };
                    out[off as usize..(off as usize) + 4].copy_from_slice(&enc);
                }
                Ok(Some(MirValue::Bytes(out)))
            }
            other => Err(format!("`{fn_name}` expects Bytes, got {:?}", other)),
        },
        "bytes_write_u64_le" | "bytes_write_u64_be" if args.len() == 3 => match &args[0] {
            MirValue::Bytes(bs) => {
                let mut out = bs.clone();
                let off = args[1].as_i64()?;
                let val = args[2].as_i64()? as u64;
                if off >= 0 && (off as usize) + 8 <= out.len() {
                    let enc = if fn_name.ends_with("_le") {
                        val.to_le_bytes()
                    } else {
                        val.to_be_bytes()
                    };
                    out[off as usize..(off as usize) + 8].copy_from_slice(&enc);
                }
                Ok(Some(MirValue::Bytes(out)))
            }
            other => Err(format!("`{fn_name}` expects Bytes, got {:?}", other)),
        },
        "bytes_slice" if args.len() == 3 => match &args[0] {
            MirValue::Bytes(bs) => {
                let st = args[1].as_i64()?.clamp(0, bs.len() as i64) as usize;
                let en = args[2].as_i64()?.clamp(st as i64, bs.len() as i64) as usize;
                Ok(Some(MirValue::BytesSlice {
                    data: bs.clone(),
                    start: st,
                    len: en - st,
                }))
            }
            other => Err(format!("`bytes_slice` expects Bytes, got {:?}", other)),
        },
        "slice_len" if args.len() == 1 => match &args[0] {
            MirValue::BytesSlice { len, .. } => Ok(Some(MirValue::Int(*len as i64))),
            other => Err(format!("`slice_len` expects BytesSlice, got {:?}", other)),
        },
        "slice_get" if args.len() == 2 => match &args[0] {
            MirValue::BytesSlice { data, start, len } => {
                let idx = args[1].as_i64()?;
                let v = if idx >= 0 && (idx as usize) < *len {
                    data[*start + idx as usize] as i64
                } else {
                    0
                };
                Ok(Some(MirValue::Int(v)))
            }
            other => Err(format!("`slice_get` expects BytesSlice, got {:?}", other)),
        },
        "bytes_to_text" if args.len() == 1 => match &args[0] {
            MirValue::Bytes(bs) => Ok(Some(MirValue::Text(
                String::from_utf8_lossy(bs).into_owned(),
            ))),
            other => Err(format!("`bytes_to_text` expects Bytes, got {:?}", other)),
        },
        "bytes_slice_to_text" if args.len() == 3 => match &args[0] {
            MirValue::Bytes(bs) => {
                let st = args[1].as_i64()?.clamp(0, bs.len() as i64) as usize;
                let en = args[2].as_i64()?.clamp(st as i64, bs.len() as i64) as usize;
                Ok(Some(MirValue::Text(
                    String::from_utf8_lossy(&bs[st..en]).into_owned(),
                )))
            }
            other => Err(format!("`bytes_slice_to_text` expects Bytes, got {:?}", other)),
        },
        "bytes_eq_range" if args.len() == 5 => match (&args[0], &args[2]) {
            (MirValue::Bytes(a), MirValue::Bytes(b)) => {
                let ao = args[1].as_i64()?;
                let bo = args[3].as_i64()?;
                let n = args[4].as_i64()?;
                let eq = if n <= 0 {
                    true
                } else if ao < 0 || bo < 0 {
                    false
                } else {
                    let (au, bu, nu) = (ao as usize, bo as usize, n as usize);
                    au + nu <= a.len() && bu + nu <= b.len() && a[au..au + nu] == b[bu..bu + nu]
                };
                Ok(Some(MirValue::Bool(eq)))
            }
            _ => Err("`bytes_eq_range` expects (Bytes, Int, Bytes, Int, Int)".into()),
        },
        "bytes_eq_text_range" if args.len() == 4 => match (&args[0], &args[3]) {
            (MirValue::Bytes(b), MirValue::Text(s)) => {
                let off = args[1].as_i64()?;
                let n = args[2].as_i64()?;
                let sb = s.as_bytes();
                let eq = if n != sb.len() as i64 {
                    false
                } else if n <= 0 {
                    true
                } else if off < 0 {
                    false
                } else {
                    let (ou, nu) = (off as usize, n as usize);
                    ou + nu <= b.len() && &b[ou..ou + nu] == sb
                };
                Ok(Some(MirValue::Bool(eq)))
            }
            _ => Err("`bytes_eq_text_range` expects (Bytes, Int, Int, Text)".into()),
        },
        "bytes_copy_range" if args.len() == 5 => match (&args[0], &args[2]) {
            (MirValue::Bytes(dst), MirValue::Bytes(src)) => {
                let mut out = dst.clone();
                let doff = args[1].as_i64()?;
                let soff = args[3].as_i64()?;
                let n = args[4].as_i64()?;
                if n > 0 && doff >= 0 && soff >= 0 {
                    let (du, su, nu) = (doff as usize, soff as usize, n as usize);
                    if du + nu <= out.len() && su + nu <= src.len() {
                        out[du..du + nu].copy_from_slice(&src[su..su + nu]);
                    }
                }
                Ok(Some(MirValue::Bytes(out)))
            }
            _ => Err("`bytes_copy_range` expects (Bytes, Int, Bytes, Int, Int)".into()),
        },
        "bytes_append" if args.len() == 2 => match (&args[0], &args[1]) {
            (MirValue::Bytes(dst), MirValue::Bytes(src)) => {
                let mut out = dst.clone();
                out.extend_from_slice(src);
                Ok(Some(MirValue::Bytes(out)))
            }
            _ => Err("`bytes_append` expects (Bytes, Bytes)".into()),
        },
        "bytes_push_text" if args.len() == 2 => match (&args[0], &args[1]) {
            (MirValue::Bytes(dst), MirValue::Text(s)) => {
                let mut out = dst.clone();
                out.extend_from_slice(s.as_bytes());
                Ok(Some(MirValue::Bytes(out)))
            }
            _ => Err("`bytes_push_text` expects (Bytes, Text)".into()),
        },
        "bytes_append_range" if args.len() == 4 => match (&args[0], &args[1]) {
            (MirValue::Bytes(dst), MirValue::Bytes(src)) => {
                let mut start = args[2].as_i64()?;
                let mut count = args[3].as_i64()?;
                let mut out = dst.clone();
                if start < 0 {
                    count += start;
                    start = 0;
                }
                if count > 0 && (start as usize) < src.len() {
                    let s = start as usize;
                    let n = (count as usize).min(src.len() - s);
                    out.extend_from_slice(&src[s..s + n]);
                }
                Ok(Some(MirValue::Bytes(out)))
            }
            _ => Err("`bytes_append_range` expects (Bytes, Bytes, Int, Int)".into()),
        },
        "bytes_clear" if args.len() == 1 => match &args[0] {
            MirValue::Bytes(_) => Ok(Some(MirValue::Bytes(Vec::new()))),
            other => Err(format!("`bytes_clear` expects Bytes, got {:?}", other)),
        },
        "bytes_push_u16_le" | "bytes_push_u16_be" if args.len() == 2 => match &args[0] {
            MirValue::Bytes(dst) => {
                let v = args[1].as_i64()? as u16;
                let mut out = dst.clone();
                if fn_name == "bytes_push_u16_le" {
                    out.extend_from_slice(&v.to_le_bytes());
                } else {
                    out.extend_from_slice(&v.to_be_bytes());
                }
                Ok(Some(MirValue::Bytes(out)))
            }
            other => Err(format!("`{fn_name}` expects Bytes, got {:?}", other)),
        },
        "bytes_push_u32_le" | "bytes_push_u32_be" if args.len() == 2 => match &args[0] {
            MirValue::Bytes(dst) => {
                let v = args[1].as_i64()? as u32;
                let mut out = dst.clone();
                if fn_name == "bytes_push_u32_le" {
                    out.extend_from_slice(&v.to_le_bytes());
                } else {
                    out.extend_from_slice(&v.to_be_bytes());
                }
                Ok(Some(MirValue::Bytes(out)))
            }
            other => Err(format!("`{fn_name}` expects Bytes, got {:?}", other)),
        },
        "bytes_push_u64_le" | "bytes_push_u64_be" if args.len() == 2 => match &args[0] {
            MirValue::Bytes(dst) => {
                let v = args[1].as_i64()? as u64;
                let mut out = dst.clone();
                if fn_name == "bytes_push_u64_le" {
                    out.extend_from_slice(&v.to_le_bytes());
                } else {
                    out.extend_from_slice(&v.to_be_bytes());
                }
                Ok(Some(MirValue::Bytes(out)))
            }
            other => Err(format!("`{fn_name}` expects Bytes, got {:?}", other)),
        },
        "list_slice" if args.len() == 3 => match &args[0] {
            MirValue::List(xs) => {
                let len = xs.len() as i64;
                let st = args[1].as_i64()?.clamp(0, len) as usize;
                let en = args[2].as_i64()?.clamp(0, len) as usize;
                let out = if st < en { xs[st..en].to_vec() } else { Vec::new() };
                Ok(Some(MirValue::List(out)))
            }
            other => Err(format!("`list_slice` expects List, got {:?}", other)),
        },
        "__mir_slice" if args.len() == 3 => {
            let start = args[1].as_i64()?;
            let end = args[2].as_i64()?;
            match &args[0] {
                MirValue::Text(s) => {
                    let b = s.as_bytes();
                    let len = b.len() as i64;
                    let st = start.clamp(0, len) as usize;
                    let en = end.clamp(0, len) as usize;
                    let sub = if st < en {
                        String::from_utf8_lossy(&b[st..en]).into_owned()
                    } else {
                        String::new()
                    };
                    Ok(Some(MirValue::Text(sub)))
                }
                MirValue::Bytes(bs) => {
                    let len = bs.len() as i64;
                    let st = start.clamp(0, len) as usize;
                    let en = end.clamp(0, len) as usize;
                    let sub = if st < en { bs[st..en].to_vec() } else { Vec::new() };
                    Ok(Some(MirValue::Bytes(sub)))
                }
                MirValue::List(xs) => {
                    let len = xs.len() as i64;
                    let st = start.clamp(0, len) as usize;
                    let en = end.clamp(0, len) as usize;
                    let sub = if st < en { xs[st..en].to_vec() } else { Vec::new() };
                    Ok(Some(MirValue::List(sub)))
                }
                other => Err(format!("unsupported range slice on {:?}", other)),
            }
        }
        "list_pop_shrink" if args.len() == 1 => match &args[0] {
            MirValue::List(xs) => {
                let mut out = xs.clone();
                out.pop();
                Ok(Some(MirValue::List(out)))
            }
            other => Err(format!("`list_pop_shrink` expects List, got {:?}", other)),
        },
        "list_clear" if args.len() == 1 => match &args[0] {
            MirValue::List(_) => Ok(Some(MirValue::List(Vec::new()))),
            other => Err(format!("`list_clear` expects List, got {:?}", other)),
        },
        "list_extend" if args.len() == 2 => match (&args[0], &args[1]) {
            (MirValue::List(xs), MirValue::List(ys)) => {
                let mut out = xs.clone();
                out.extend(ys.iter().cloned());
                Ok(Some(MirValue::List(out)))
            }
            _ => Err("`list_extend` expects (List, List)".into()),
        },
        "text_to_bytes" if args.len() == 1 => match &args[0] {
            MirValue::Text(s) => Ok(Some(MirValue::Bytes(s.as_bytes().to_vec()))),
            other => Err(format!("`text_to_bytes` expects Text, got {:?}", other)),
        },
        "Map.new" | "Map.with_capacity" | "Map.with_seed" | "OrderedMap.new" => {
            Ok(Some(MirValue::Map(BTreeMap::new())))
        }
        "Set.new" | "Set.with_capacity" | "Set.with_seed" | "OrderedSet.new" => {
            Ok(Some(MirValue::Set(BTreeSet::new())))
        }
        "Set.from_list" | "OrderedSet.from_list" => {
            if args.len() != 1 {
                return Err(format!("`{}` expects 1 arg, got {}", fn_name, args.len()));
            }
            let MirValue::List(xs) = &args[0] else {
                return Err(format!("`{}` expects List, got {:?}", fn_name, args[0]));
            };
            let set: BTreeSet<MirValue> = xs.iter().cloned().collect();
            Ok(Some(MirValue::Set(set)))
        }
        "len" => {
            if args.len() != 1 {
                return Err(format!("`len` expects 1 arg, got {}", args.len()));
            }
            let n = match &args[0] {
                MirValue::List(xs) => xs.len() as i64,
                MirValue::Set(s) => s.len() as i64,
                MirValue::Map(m) => m.len() as i64,
                MirValue::Text(t) => t.len() as i64,
                MirValue::Bytes(bs) => bs.len() as i64,
                MirValue::BytesSlice { len, .. } => *len as i64,
                other => return Err(format!("`len` unsupported on {:?}", other)),
            };
            Ok(Some(MirValue::Int(n)))
        }
        "push" => {
            if args.len() != 2 {
                return Err(format!("`push` expects 2 args, got {}", args.len()));
            }
            let MirValue::List(mut xs) = args[0].clone() else {
                return Err(format!("`push` expects List first arg, got {:?}", args[0]));
            };
            xs.push(args[1].clone());
            Ok(Some(MirValue::List(xs)))
        }
        "list_filled" | "List.filled" => {
            if args.len() != 2 {
                return Err(format!("`list_filled` expects 2 args, got {}", args.len()));
            }
            let n = args[0].as_i64()?;
            if n < 0 {
                return Err(format!("`list_filled` negative length {}", n));
            }
            Ok(Some(MirValue::List(vec![args[1].clone(); n as usize])))
        }
        "wrapping_add" if args.len() == 2 => match (&args[0], &args[1]) {
            (MirValue::Int(a), MirValue::Int(b)) => Ok(Some(MirValue::Int(a.wrapping_add(*b)))),
            _ => Ok(None),
        },
        "wrapping_sub" if args.len() == 2 => match (&args[0], &args[1]) {
            (MirValue::Int(a), MirValue::Int(b)) => Ok(Some(MirValue::Int(a.wrapping_sub(*b)))),
            _ => Ok(None),
        },
        "wrapping_mul" if args.len() == 2 => match (&args[0], &args[1]) {
            (MirValue::Int(a), MirValue::Int(b)) => Ok(Some(MirValue::Int(a.wrapping_mul(*b)))),
            _ => Ok(None),
        },
        "saturating_add" if args.len() == 2 => match (&args[0], &args[1]) {
            (MirValue::Int(a), MirValue::Int(b)) => Ok(Some(MirValue::Int(a.saturating_add(*b)))),
            _ => Ok(None),
        },
        "saturating_sub" if args.len() == 2 => match (&args[0], &args[1]) {
            (MirValue::Int(a), MirValue::Int(b)) => Ok(Some(MirValue::Int(a.saturating_sub(*b)))),
            _ => Ok(None),
        },
        "saturating_mul" if args.len() == 2 => match (&args[0], &args[1]) {
            (MirValue::Int(a), MirValue::Int(b)) => Ok(Some(MirValue::Int(a.saturating_mul(*b)))),
            _ => Ok(None),
        },
        _ => Ok(None),
    }
}

/// Evaluates `recv.method(args)`. Returns `(return_value, Option<updated_receiver>)`.
fn eval_method_call(
    prog: &MirProgram,
    recv: MirValue,
    method: &str,
    args: &[MirValue],
    steps_left: &mut usize,
    output: &mut Vec<String>,
    bufs: &mut Vec<Vec<u8>>,
) -> Result<(MirValue, Option<MirValue>), String> {
    match recv {
        MirValue::Map(mut m) => match method {
            "len" => Ok((MirValue::Int(m.len() as i64), None)),
            "is_empty" => Ok((MirValue::Bool(m.is_empty()), None)),
            "has" | "contains_key" => {
                if args.len() != 1 {
                    return Err(format!("Map.{} expects 1 arg", method));
                }
                Ok((MirValue::Bool(m.contains_key(&args[0])), None))
            }
            "get" => {
                if args.len() != 1 {
                    return Err("Map.get expects 1 arg".into());
                }
                let out = match m.get(&args[0]) {
                    Some(v) => opt_some(v.clone()),
                    None => opt_none(),
                };
                Ok((out, None))
            }
            "get_or" => {
                if args.len() != 2 {
                    return Err("Map.get_or expects 2 args".into());
                }
                let out = m.get(&args[0]).cloned().unwrap_or_else(|| args[1].clone());
                Ok((out, None))
            }
            "with" => {
                if args.len() != 2 {
                    return Err("Map.with expects 2 args".into());
                }
                m.insert(args[0].clone(), args[1].clone());
                Ok((MirValue::Map(m), None))
            }
            "set" => {
                if args.len() != 2 {
                    return Err("Map.set expects 2 args".into());
                }
                m.insert(args[0].clone(), args[1].clone());
                Ok((MirValue::Unit, Some(MirValue::Map(m))))
            }
            "insert" => {
                if args.len() != 2 {
                    return Err("Map.insert expects 2 args".into());
                }
                let prev = m.insert(args[0].clone(), args[1].clone());
                let out = match prev {
                    Some(v) => opt_some(v),
                    None => opt_none(),
                };
                Ok((out, Some(MirValue::Map(m))))
            }
            "remove" => {
                if args.len() != 1 {
                    return Err("Map.remove expects 1 arg".into());
                }
                let prev = m.remove(&args[0]);
                let out = match prev {
                    Some(v) => opt_some(v),
                    None => opt_none(),
                };
                Ok((out, Some(MirValue::Map(m))))
            }
            "clear" => {
                m.clear();
                Ok((MirValue::Unit, Some(MirValue::Map(m))))
            }
            "keys" => Ok((MirValue::List(m.keys().cloned().collect()), None)),
            "values" => Ok((MirValue::List(m.values().cloned().collect()), None)),
            "extend" => {
                if args.len() != 1 {
                    return Err("Map.extend expects 1 arg".into());
                }
                let MirValue::Map(other) = &args[0] else {
                    return Err("Map.extend expects Map arg".into());
                };
                for (k, v) in other {
                    m.insert(k.clone(), v.clone());
                }
                Ok((MirValue::Unit, Some(MirValue::Map(m))))
            }
            other => Err(format!("unsupported Map method `.{}` in MIR evaluator", other)),
        },
        MirValue::Set(mut s) => match method {
            "len" => Ok((MirValue::Int(s.len() as i64), None)),
            "is_empty" => Ok((MirValue::Bool(s.is_empty()), None)),
            "contains" => {
                if args.len() != 1 {
                    return Err("Set.contains expects 1 arg".into());
                }
                Ok((MirValue::Bool(s.contains(&args[0])), None))
            }
            "insert" => {
                if args.len() != 1 {
                    return Err("Set.insert expects 1 arg".into());
                }
                let added = s.insert(args[0].clone());
                Ok((MirValue::Bool(added), Some(MirValue::Set(s))))
            }
            "remove" => {
                if args.len() != 1 {
                    return Err("Set.remove expects 1 arg".into());
                }
                let removed = s.remove(&args[0]);
                Ok((MirValue::Bool(removed), Some(MirValue::Set(s))))
            }
            "clear" => {
                s.clear();
                Ok((MirValue::Unit, Some(MirValue::Set(s))))
            }
            "union_with" => {
                if args.len() != 1 {
                    return Err("Set.union_with expects 1 arg".into());
                }
                let MirValue::Set(o) = &args[0] else {
                    return Err("Set.union_with expects Set arg".into());
                };
                let u: BTreeSet<MirValue> = s.union(o).cloned().collect();
                Ok((MirValue::Set(u), None))
            }
            "intersection" => {
                if args.len() != 1 {
                    return Err("Set.intersection expects 1 arg".into());
                }
                let MirValue::Set(o) = &args[0] else {
                    return Err("Set.intersection expects Set arg".into());
                };
                let inter: BTreeSet<MirValue> = s.intersection(o).cloned().collect();
                Ok((MirValue::Set(inter), None))
            }
            "difference" => {
                if args.len() != 1 {
                    return Err("Set.difference expects 1 arg".into());
                }
                let MirValue::Set(o) = &args[0] else {
                    return Err("Set.difference expects Set arg".into());
                };
                let diff: BTreeSet<MirValue> = s.difference(o).cloned().collect();
                Ok((MirValue::Set(diff), None))
            }
            "symmetric_difference" => {
                if args.len() != 1 {
                    return Err("Set.symmetric_difference expects 1 arg".into());
                }
                let MirValue::Set(o) = &args[0] else {
                    return Err("Set.symmetric_difference expects Set arg".into());
                };
                let sd: BTreeSet<MirValue> = s.symmetric_difference(o).cloned().collect();
                Ok((MirValue::Set(sd), None))
            }
            "is_subset" => {
                if args.len() != 1 {
                    return Err("Set.is_subset expects 1 arg".into());
                }
                let MirValue::Set(o) = &args[0] else {
                    return Err("Set.is_subset expects Set arg".into());
                };
                Ok((MirValue::Bool(s.is_subset(o)), None))
            }
            "is_superset" => {
                if args.len() != 1 {
                    return Err("Set.is_superset expects 1 arg".into());
                }
                let MirValue::Set(o) = &args[0] else {
                    return Err("Set.is_superset expects Set arg".into());
                };
                Ok((MirValue::Bool(s.is_superset(o)), None))
            }
            "is_disjoint" => {
                if args.len() != 1 {
                    return Err("Set.is_disjoint expects 1 arg".into());
                }
                let MirValue::Set(o) = &args[0] else {
                    return Err("Set.is_disjoint expects Set arg".into());
                };
                Ok((MirValue::Bool(s.is_disjoint(o)), None))
            }
            "extend" => {
                if args.len() != 1 {
                    return Err("Set.extend expects 1 arg".into());
                }
                let MirValue::Set(o) = &args[0] else {
                    return Err("Set.extend expects Set arg".into());
                };
                for x in o {
                    s.insert(x.clone());
                }
                Ok((MirValue::Unit, Some(MirValue::Set(s))))
            }
            "items" => Ok((MirValue::List(s.into_iter().collect()), None)),
            other => Err(format!("unsupported Set method `.{}` in MIR evaluator", other)),
        },
        MirValue::List(mut xs) => match method {
            "len" => Ok((MirValue::Int(xs.len() as i64), None)),
            "is_empty" => Ok((MirValue::Bool(xs.is_empty()), None)),
            "get" => {
                if args.len() != 1 {
                    return Err("List.get expects 1 arg".into());
                }
                let idx = args[0].as_i64()?;
                if idx < 0 || (idx as usize) >= xs.len() {
                    Ok((opt_none(), None))
                } else {
                    Ok((opt_some(xs[idx as usize].clone()), None))
                }
            }
            "set" => {
                if args.len() != 2 {
                    return Err("List.set expects 2 args".into());
                }
                let idx = args[0].as_i64()?;
                if idx < 0 || (idx as usize) >= xs.len() {
                    Ok((MirValue::Bool(false), None))
                } else {
                    xs[idx as usize] = args[1].clone();
                    Ok((MirValue::Bool(true), Some(MirValue::List(xs))))
                }
            }
            "first" => match xs.first() {
                Some(v) => Ok((opt_some(v.clone()), None)),
                None => Ok((opt_none(), None)),
            },
            "last" => match xs.last() {
                Some(v) => Ok((opt_some(v.clone()), None)),
                None => Ok((opt_none(), None)),
            },
            "push" => {
                if args.len() != 1 {
                    return Err("List.push expects 1 arg".into());
                }
                xs.push(args[0].clone());
                Ok((MirValue::Unit, Some(MirValue::List(xs))))
            }
            "pop" => match xs.pop() {
                Some(v) => Ok((opt_some(v), Some(MirValue::List(xs)))),
                None => Ok((opt_none(), Some(MirValue::List(xs)))),
            },
            "clear" => {
                xs.clear();
                Ok((MirValue::Unit, Some(MirValue::List(xs))))
            }
            "extend" => {
                if args.len() != 1 {
                    return Err("List.extend expects 1 arg".into());
                }
                let MirValue::List(ys) = &args[0] else {
                    return Err("List.extend expects List arg".into());
                };
                xs.extend(ys.iter().cloned());
                Ok((MirValue::Unit, Some(MirValue::List(xs))))
            }
            "contains" => {
                if args.len() != 1 {
                    return Err("List.contains expects 1 arg".into());
                }
                Ok((MirValue::Bool(xs.contains(&args[0])), None))
            }
            other => Err(format!("unsupported List method `.{}` in MIR evaluator", other)),
        },
        MirValue::Record { ref name, .. } => {
            let qname = format!("{}.{}", name, method);
            let mut full_args = Vec::with_capacity(args.len() + 1);
            full_args.push(recv);
            full_args.extend(args.iter().cloned());
            eval_mir_fn_bounded_out(prog, &qname, &full_args, steps_left, output, bufs)
        }
        MirValue::Enum { ref enum_name, ref variant, ref fields } => {
            if enum_name == "Option" {
                match (method, args.len()) {
                    ("is_some", 0) => return Ok((MirValue::Bool(variant == "Some"), None)),
                    ("is_none", 0) => return Ok((MirValue::Bool(variant == "None"), None)),
                    ("unwrap_or", 1) => {
                        return Ok((
                            if variant == "Some" {
                                fields.first().cloned().unwrap_or(MirValue::Unit)
                            } else {
                                args[0].clone()
                            },
                            None,
                        ));
                    }
                    ("ok_or", 1) => {
                        return Ok((
                            if variant == "Some" {
                                MirValue::Enum {
                                    enum_name: "Result".into(),
                                    variant: "Ok".into(),
                                    fields: vec![fields.first().cloned().unwrap_or(MirValue::Unit)],
                                }
                            } else {
                                MirValue::Enum {
                                    enum_name: "Result".into(),
                                    variant: "Err".into(),
                                    fields: vec![args[0].clone()],
                                }
                            },
                            None,
                        ));
                    }
                    _ => {}
                }
            } else if enum_name == "Result" {
                match (method, args.len()) {
                    ("is_ok", 0) => return Ok((MirValue::Bool(variant == "Ok"), None)),
                    ("is_err", 0) => return Ok((MirValue::Bool(variant == "Err"), None)),
                    ("unwrap_or", 1) => {
                        return Ok((
                            if variant == "Ok" {
                                fields.first().cloned().unwrap_or(MirValue::Unit)
                            } else {
                                args[0].clone()
                            },
                            None,
                        ));
                    }
                    ("ok", 0) => {
                        return Ok((
                            if variant == "Ok" {
                                opt_some(fields.first().cloned().unwrap_or(MirValue::Unit))
                            } else {
                                opt_none()
                            },
                            None,
                        ));
                    }
                    ("err", 0) => {
                        return Ok((
                            if variant == "Err" {
                                opt_some(fields.first().cloned().unwrap_or(MirValue::Unit))
                            } else {
                                opt_none()
                            },
                            None,
                        ));
                    }
                    _ => {}
                }
            }
            let qname = format!("{}.{}", enum_name, method);
            let mut full_args = Vec::with_capacity(args.len() + 1);
            full_args.push(recv);
            full_args.extend(args.iter().cloned());
            eval_mir_fn_bounded_out(prog, &qname, &full_args, steps_left, output, bufs)
        }
        MirValue::Int(n) => match method {
            "display" | "to_text" if args.is_empty() => Ok((MirValue::Text(n.to_string()), None)),
            "clz" if args.is_empty() => Ok((MirValue::Int((n as u64).leading_zeros() as i64), None)),
            "ctz" if args.is_empty() => Ok((MirValue::Int((n as u64).trailing_zeros() as i64), None)),
            "popcnt" if args.is_empty() => Ok((MirValue::Int((n as u64).count_ones() as i64), None)),
            "bswap" if args.is_empty() => Ok((MirValue::Int((n as u64).swap_bytes() as i64), None)),
            "rotl" if args.len() == 1 => {
                let k = (args[0].as_i64()? as u32) & 63;
                Ok((MirValue::Int((n as u64).rotate_left(k) as i64), None))
            }
            "rotr" if args.len() == 1 => {
                let k = (args[0].as_i64()? as u32) & 63;
                Ok((MirValue::Int((n as u64).rotate_right(k) as i64), None))
            }
            "wrapping_add" if args.len() == 1 => {
                Ok((MirValue::Int(n.wrapping_add(args[0].as_i64()?)), None))
            }
            "wrapping_sub" if args.len() == 1 => {
                Ok((MirValue::Int(n.wrapping_sub(args[0].as_i64()?)), None))
            }
            "wrapping_mul" if args.len() == 1 => {
                Ok((MirValue::Int(n.wrapping_mul(args[0].as_i64()?)), None))
            }
            "saturating_add" if args.len() == 1 => {
                Ok((MirValue::Int(n.saturating_add(args[0].as_i64()?)), None))
            }
            "saturating_sub" if args.len() == 1 => {
                Ok((MirValue::Int(n.saturating_sub(args[0].as_i64()?)), None))
            }
            "saturating_mul" if args.len() == 1 => {
                Ok((MirValue::Int(n.saturating_mul(args[0].as_i64()?)), None))
            }
            _ => Err(format!("unsupported method call `.{}` on Int", method)),
        },
        MirValue::Float(x) => match method {
            "display" | "to_text" if args.is_empty() => {
                let clean = if x == 0.0 { 0.0 } else { x };
                Ok((MirValue::Text(format!("{}", clean)), None))
            }
            "to_bits" if args.is_empty() => Ok((MirValue::Int(x.to_bits() as i64), None)),
            "is_nan" if args.is_empty() => Ok((MirValue::Bool(x.is_nan()), None)),
            "is_finite" if args.is_empty() => Ok((MirValue::Bool(x.is_finite()), None)),
            "abs" if args.is_empty() => Ok((MirValue::Float(x.abs()), None)),
            "sqrt" if args.is_empty() => Ok((MirValue::Float(x.sqrt()), None)),
            "rsqrt" if args.is_empty() => Ok((MirValue::Float(1.0 / x.sqrt()), None)),
            "exp" if args.is_empty() => Ok((MirValue::Float(x.exp()), None)),
            "ln" if args.is_empty() => Ok((MirValue::Float(x.ln()), None)),
            "sin" if args.is_empty() => Ok((MirValue::Float(x.sin()), None)),
            "cos" if args.is_empty() => Ok((MirValue::Float(x.cos()), None)),
            "tanh" if args.is_empty() => Ok((MirValue::Float(x.tanh()), None)),
            "pow" if args.len() == 1 => Ok((MirValue::Float(x.powf(args[0].as_f64()?)), None)),
            "fma" if args.len() == 2 => {
                Ok((MirValue::Float(x.mul_add(args[0].as_f64()?, args[1].as_f64()?)), None))
            }
            _ => Err(format!("unsupported method call `.{}` on Float", method)),
        },
        MirValue::Bool(b) if matches!(method, "display" | "to_text") && args.is_empty() => {
            Ok((MirValue::Text(if b { "true" } else { "false" }.into()), None))
        }
        MirValue::Text(s) if method == "display" && args.is_empty() => {
            Ok((MirValue::Text(s), None))
        }
        MirValue::Text(s) if method == "len" && args.is_empty() => {
            Ok((MirValue::Int(s.len() as i64), None))
        }
        MirValue::Text(s) if method == "is_empty" && args.is_empty() => {
            Ok((MirValue::Bool(s.is_empty()), None))
        }
        MirValue::Text(s) if method == "byte_at" && args.len() == 1 => {
            let idx = args[0].as_i64()?;
            let b = s.as_bytes();
            let v = if idx >= 0 && (idx as usize) < b.len() {
                b[idx as usize] as i64
            } else {
                -1
            };
            Ok((MirValue::Int(v), None))
        }
        MirValue::Text(s) if method == "to_bytes" && args.is_empty() => {
            Ok((MirValue::Bytes(s.into_bytes()), None))
        }
        MirValue::Bytes(mut bs) => match method {
            "len" if args.is_empty() => Ok((MirValue::Int(bs.len() as i64), None)),
            "is_empty" if args.is_empty() => Ok((MirValue::Bool(bs.is_empty()), None)),
            "to_text" if args.is_empty() => Ok((
                MirValue::Text(String::from_utf8_lossy(&bs).into_owned()),
                None,
            )),
            "push" if args.len() == 1 => {
                bs.push((args[0].as_i64()? & 0xFF) as u8);
                Ok((MirValue::Unit, Some(MirValue::Bytes(bs))))
            }
            "push_u16_le" | "push_u16_be" if args.len() == 1 => {
                let v = args[0].as_i64()? as u16;
                if method == "push_u16_le" {
                    bs.extend_from_slice(&v.to_le_bytes());
                } else {
                    bs.extend_from_slice(&v.to_be_bytes());
                }
                Ok((MirValue::Unit, Some(MirValue::Bytes(bs))))
            }
            "push_u32_le" | "push_u32_be" if args.len() == 1 => {
                let v = args[0].as_i64()? as u32;
                if method == "push_u32_le" {
                    bs.extend_from_slice(&v.to_le_bytes());
                } else {
                    bs.extend_from_slice(&v.to_be_bytes());
                }
                Ok((MirValue::Unit, Some(MirValue::Bytes(bs))))
            }
            "push_u64_le" | "push_u64_be" if args.len() == 1 => {
                let v = args[0].as_i64()? as u64;
                if method == "push_u64_le" {
                    bs.extend_from_slice(&v.to_le_bytes());
                } else {
                    bs.extend_from_slice(&v.to_be_bytes());
                }
                Ok((MirValue::Unit, Some(MirValue::Bytes(bs))))
            }
            "read_u16_le" | "read_u16_be" if args.len() == 1 => {
                let off = args[0].as_i64()?;
                let v = if off >= 0 && (off as usize) + 2 <= bs.len() {
                    let s = off as usize;
                    let b2 = [bs[s], bs[s + 1]];
                    (if method == "read_u16_le" { u16::from_le_bytes(b2) } else { u16::from_be_bytes(b2) }) as i64
                } else {
                    0
                };
                Ok((MirValue::Int(v), None))
            }
            "read_u32_le" | "read_u32_be" if args.len() == 1 => {
                let off = args[0].as_i64()?;
                let v = if off >= 0 && (off as usize) + 4 <= bs.len() {
                    let s = off as usize;
                    let b4 = [bs[s], bs[s + 1], bs[s + 2], bs[s + 3]];
                    (if method == "read_u32_le" { u32::from_le_bytes(b4) } else { u32::from_be_bytes(b4) }) as i64
                } else {
                    0
                };
                Ok((MirValue::Int(v), None))
            }
            "read_u64_le" | "read_u64_be" if args.len() == 1 => {
                let off = args[0].as_i64()?;
                let v = if off >= 0 && (off as usize) + 8 <= bs.len() {
                    let s = off as usize;
                    let mut b8 = [0u8; 8];
                    b8.copy_from_slice(&bs[s..s + 8]);
                    (if method == "read_u64_le" { u64::from_le_bytes(b8) } else { u64::from_be_bytes(b8) }) as i64
                } else {
                    0
                };
                Ok((MirValue::Int(v), None))
            }
            "write_u16_le" | "write_u16_be" if args.len() == 2 => {
                let off = args[0].as_i64()?;
                let v = args[1].as_i64()? as u16;
                if off >= 0 && (off as usize) + 2 <= bs.len() {
                    let s = off as usize;
                    let enc = if method == "write_u16_le" { v.to_le_bytes() } else { v.to_be_bytes() };
                    bs[s..s + 2].copy_from_slice(&enc);
                }
                Ok((MirValue::Unit, Some(MirValue::Bytes(bs))))
            }
            "write_u32_le" | "write_u32_be" if args.len() == 2 => {
                let off = args[0].as_i64()?;
                let v = args[1].as_i64()? as u32;
                if off >= 0 && (off as usize) + 4 <= bs.len() {
                    let s = off as usize;
                    let enc = if method == "write_u32_le" { v.to_le_bytes() } else { v.to_be_bytes() };
                    bs[s..s + 4].copy_from_slice(&enc);
                }
                Ok((MirValue::Unit, Some(MirValue::Bytes(bs))))
            }
            "write_u64_le" | "write_u64_be" if args.len() == 2 => {
                let off = args[0].as_i64()?;
                let v = args[1].as_i64()? as u64;
                if off >= 0 && (off as usize) + 8 <= bs.len() {
                    let s = off as usize;
                    let enc = if method == "write_u64_le" { v.to_le_bytes() } else { v.to_be_bytes() };
                    bs[s..s + 8].copy_from_slice(&enc);
                }
                Ok((MirValue::Unit, Some(MirValue::Bytes(bs))))
            }
            "append" if args.len() == 1 => match &args[0] {
                MirValue::Bytes(other) => {
                    bs.extend_from_slice(other);
                    Ok((MirValue::Unit, Some(MirValue::Bytes(bs))))
                }
                _ => Err("Bytes.append expects Bytes".into()),
            },
            "append_range" if args.len() == 3 => match &args[0] {
                MirValue::Bytes(src) => {
                    let mut start = args[1].as_i64()?;
                    let mut count = args[2].as_i64()?;
                    if start < 0 {
                        count += start;
                        start = 0;
                    }
                    if count > 0 && (start as usize) < src.len() {
                        let s = start as usize;
                        let n = (count as usize).min(src.len() - s);
                        bs.extend_from_slice(&src[s..s + n]);
                    }
                    Ok((MirValue::Unit, Some(MirValue::Bytes(bs))))
                }
                _ => Err("Bytes.append_range expects (Bytes, Int, Int)".into()),
            },
            "push_text" | "append_text" if args.len() == 1 => match &args[0] {
                MirValue::Text(s) => {
                    bs.extend_from_slice(s.as_bytes());
                    Ok((MirValue::Unit, Some(MirValue::Bytes(bs))))
                }
                _ => Err("Bytes.push_text expects Text".into()),
            },
            "clear" if args.is_empty() => {
                bs.clear();
                Ok((MirValue::Unit, Some(MirValue::Bytes(bs))))
            }
            "get" if args.len() == 1 => {
                let idx = args[0].as_i64()?;
                let v = if idx >= 0 && (idx as usize) < bs.len() {
                    bs[idx as usize] as i64
                } else {
                    0
                };
                Ok((MirValue::Int(v), None))
            }
            "slice_to_text" if args.len() == 2 => {
                let st = args[0].as_i64()?.clamp(0, bs.len() as i64) as usize;
                let en = args[1].as_i64()?.clamp(st as i64, bs.len() as i64) as usize;
                Ok((
                    MirValue::Text(String::from_utf8_lossy(&bs[st..en]).into_owned()),
                    None,
                ))
            }
            "copy_range" if args.len() == 4 => match &args[1] {
                MirValue::Bytes(src) => {
                    let dst_off = args[0].as_i64()?.max(0) as usize;
                    let src_off = args[2].as_i64()?.max(0) as usize;
                    let cnt = args[3].as_i64()?.max(0) as usize;
                    for i in 0..cnt {
                        if dst_off + i < bs.len() && src_off + i < src.len() {
                            bs[dst_off + i] = src[src_off + i];
                        }
                    }
                    Ok((MirValue::Unit, Some(MirValue::Bytes(bs))))
                }
                _ => Err("Bytes.copy_range expects (Int, Bytes, Int, Int)".into()),
            },
            "eq_range" if args.len() == 4 => match &args[1] {
                MirValue::Bytes(other) => {
                    let a_off = args[0].as_i64()?;
                    let b_off = args[2].as_i64()?;
                    let cnt = args[3].as_i64()?;
                    let ok = a_off >= 0
                        && b_off >= 0
                        && cnt >= 0
                        && (a_off as usize) + (cnt as usize) <= bs.len()
                        && (b_off as usize) + (cnt as usize) <= other.len()
                        && bs[a_off as usize..a_off as usize + cnt as usize]
                            == other[b_off as usize..b_off as usize + cnt as usize];
                    Ok((MirValue::Bool(ok), None))
                }
                _ => Err("Bytes.eq_range expects (Int, Bytes, Int, Int)".into()),
            },
            "eq_text_range" if args.len() == 3 => match &args[1] {
                MirValue::Text(other) => {
                    let a_off = args[0].as_i64()?;
                    let cnt = args[2].as_i64()?;
                    let ob = other.as_bytes();
                    let ok = a_off >= 0
                        && cnt >= 0
                        && (cnt as usize) == ob.len()
                        && (a_off as usize) + (cnt as usize) <= bs.len()
                        && bs[a_off as usize..a_off as usize + cnt as usize] == *ob;
                    Ok((MirValue::Bool(ok), None))
                }
                _ => Err("Bytes.eq_text_range expects (Int, Text, Int)".into()),
            },
            _ => Err(format!("unsupported method call `.{}` on Bytes", method)),
        },
        MirValue::BytesSlice { len, .. } if method == "len" && args.is_empty() => {
            Ok((MirValue::Int(len as i64), None))
        }
        other => Err(format!(
            "unsupported method call `.{}` on {:?}",
            method, other
        )),
    }
}

fn eval_binop(op: &str, lhs: MirValue, rhs: MirValue) -> Result<MirValue, String> {
    match (op, lhs, rhs) {
        ("Add", MirValue::Int(a), MirValue::Int(b)) => a
            .checked_add(b)
            .map(MirValue::Int)
            .ok_or_else(|| format!("TAUT INTEGER OVERFLOW TRAP: signed 64-bit addition overflow ({} + {})", a, b)),
        ("Sub", MirValue::Int(a), MirValue::Int(b)) => a
            .checked_sub(b)
            .map(MirValue::Int)
            .ok_or_else(|| format!("TAUT INTEGER OVERFLOW TRAP: signed 64-bit subtraction overflow ({} - {})", a, b)),
        ("Mul", MirValue::Int(a), MirValue::Int(b)) => a
            .checked_mul(b)
            .map(MirValue::Int)
            .ok_or_else(|| format!("TAUT INTEGER OVERFLOW TRAP: signed 64-bit multiplication overflow ({} * {})", a, b)),
        ("Div", MirValue::Int(a), MirValue::Int(b)) => {
            if b == 0 || (a == i64::MIN && b == -1) {
                Err(format!("TAUT INTEGER OVERFLOW TRAP: invalid integer division {} / {} in MIR evaluator", a, b))
            } else {
                Ok(MirValue::Int(a.wrapping_div(b)))
            }
        }
        ("UDiv", MirValue::Int(a), MirValue::Int(b)) => {
            if b == 0 {
                Err(format!("TAUT INTEGER OVERFLOW TRAP: invalid unsigned 64-bit division {} / 0 in MIR evaluator", a as u64))
            } else {
                Ok(MirValue::Int(((a as u64) / (b as u64)) as i64))
            }
        }
        ("Mod", MirValue::Int(a), MirValue::Int(b)) => {
            if b == 0 || (a == i64::MIN && b == -1) {
                Err(format!("TAUT INTEGER OVERFLOW TRAP: invalid integer modulo {} % {} in MIR evaluator", a, b))
            } else {
                Ok(MirValue::Int(a.wrapping_rem(b)))
            }
        }
        ("UMod", MirValue::Int(a), MirValue::Int(b)) => {
            if b == 0 {
                Err(format!("TAUT INTEGER OVERFLOW TRAP: invalid unsigned 64-bit modulo {} % 0 in MIR evaluator", a as u64))
            } else {
                Ok(MirValue::Int(((a as u64) % (b as u64)) as i64))
            }
        }
        ("BitAnd", MirValue::Int(a), MirValue::Int(b)) => Ok(MirValue::Int(a & b)),
        ("BitOr", MirValue::Int(a), MirValue::Int(b)) => Ok(MirValue::Int(a | b)),
        ("BitXor", MirValue::Int(a), MirValue::Int(b)) => Ok(MirValue::Int(a ^ b)),
        ("Shl", MirValue::Int(a), MirValue::Int(b)) => {
            if !(0..64).contains(&b) {
                Err(format!("TAUT INTEGER OVERFLOW TRAP: shift amount {} out of range 0..64 in MIR evaluator", b))
            } else {
                Ok(MirValue::Int(a.wrapping_shl(b as u32)))
            }
        }
        ("Shr", MirValue::Int(a), MirValue::Int(b)) => {
            if !(0..64).contains(&b) {
                Err(format!("TAUT INTEGER OVERFLOW TRAP: shift amount {} out of range 0..64 in MIR evaluator", b))
            } else {
                Ok(MirValue::Int(a.wrapping_shr(b as u32)))
            }
        }
        ("UShr", MirValue::Int(a), MirValue::Int(b)) => {
            if !(0..64).contains(&b) {
                Err(format!("TAUT INTEGER OVERFLOW TRAP: unsigned shift amount {} out of range 0..64 in MIR evaluator", b))
            } else {
                Ok(MirValue::Int(((a as u64).wrapping_shr(b as u32)) as i64))
            }
        }
        ("Lt", MirValue::Int(a), MirValue::Int(b)) => Ok(MirValue::Bool(a < b)),
        ("Le", MirValue::Int(a), MirValue::Int(b)) => Ok(MirValue::Bool(a <= b)),
        ("Gt", MirValue::Int(a), MirValue::Int(b)) => Ok(MirValue::Bool(a > b)),
        ("Ge", MirValue::Int(a), MirValue::Int(b)) => Ok(MirValue::Bool(a >= b)),
        ("ULt", MirValue::Int(a), MirValue::Int(b)) => Ok(MirValue::Bool((a as u64) < (b as u64))),
        ("ULe", MirValue::Int(a), MirValue::Int(b)) => Ok(MirValue::Bool((a as u64) <= (b as u64))),
        ("UGt", MirValue::Int(a), MirValue::Int(b)) => Ok(MirValue::Bool((a as u64) > (b as u64))),
        ("UGe", MirValue::Int(a), MirValue::Int(b)) => Ok(MirValue::Bool((a as u64) >= (b as u64))),
        ("And", MirValue::Bool(a), MirValue::Bool(b)) => Ok(MirValue::Bool(a && b)),
        ("Or", MirValue::Bool(a), MirValue::Bool(b)) => Ok(MirValue::Bool(a || b)),
        ("Implies", MirValue::Bool(a), MirValue::Bool(b)) => Ok(MirValue::Bool(!a || b)),
        ("Add", MirValue::Float(a), MirValue::Float(b)) => Ok(MirValue::Float(a + b)),
        ("Sub", MirValue::Float(a), MirValue::Float(b)) => Ok(MirValue::Float(a - b)),
        ("Mul", MirValue::Float(a), MirValue::Float(b)) => Ok(MirValue::Float(a * b)),
        ("Div", MirValue::Float(a), MirValue::Float(b)) => Ok(MirValue::Float(a / b)),
        ("Lt", MirValue::Float(a), MirValue::Float(b)) => Ok(MirValue::Bool(a < b)),
        ("Le", MirValue::Float(a), MirValue::Float(b)) => Ok(MirValue::Bool(a <= b)),
        ("Gt", MirValue::Float(a), MirValue::Float(b)) => Ok(MirValue::Bool(a > b)),
        ("Ge", MirValue::Float(a), MirValue::Float(b)) => Ok(MirValue::Bool(a >= b)),
        ("Concat", MirValue::Text(a), MirValue::Text(b)) => Ok(MirValue::Text(format!("{}{}", a, b))),
        // Structural value equality across all Taut types (IEEE-754 for Float)
        ("Eq", MirValue::Float(a), MirValue::Float(b)) => Ok(MirValue::Bool(a == b)),
        ("Ne", MirValue::Float(a), MirValue::Float(b)) => Ok(MirValue::Bool(a != b)),
        ("Eq", l, r) => Ok(MirValue::Bool(l == r)),
        ("Ne", l, r) => Ok(MirValue::Bool(l != r)),
        (other, l, r) => Err(format!("unsupported MIR binop `{}` on ({:?}, {:?})", other, l, r)),
    }
}

fn mir_value_display(v: &MirValue) -> String {
    match v {
        MirValue::Text(s) => s.clone(),
        MirValue::Int(n) => n.to_string(),
        MirValue::Float(x) => {
            let clean = if *x == 0.0 { 0.0 } else { *x };
            format!("{}", clean)
        }
        MirValue::Bool(b) => if *b { "true" } else { "false" }.into(),
        MirValue::Unit => "()".into(),
        MirValue::Bytes(bs) => format!("Bytes({})", bs.len()),
        MirValue::Tuple(es) => {
            let parts: Vec<String> = es.iter().map(mir_value_display).collect();
            format!("({})", parts.join(", "))
        }
        MirValue::List(xs) => {
            let parts: Vec<String> = xs.iter().map(mir_value_display).collect();
            format!("[{}]", parts.join(", "))
        }
        MirValue::Enum { variant, fields, .. } => {
            if fields.is_empty() {
                variant.clone()
            } else {
                let parts: Vec<String> = fields.iter().map(mir_value_display).collect();
                format!("{}({})", variant, parts.join(", "))
            }
        }
        MirValue::Record { name, fields } => {
            let parts: Vec<String> = fields
                .iter()
                .map(|(k, v)| format!("{}={}", k, mir_value_display(v)))
                .collect();
            format!("{}({})", name, parts.join(", "))
        }
        other => other.format_taut_expr(),
    }
}

fn mir_value_hash(v: &MirValue) -> i64 {
    const MASK: i64 = 9_223_372_036_854_775_807;
    fn mix(h: i64, x: i64) -> i64 {
        (h ^ x).wrapping_mul(16_777_619)
    }
    match v {
        MirValue::Int(n) => mix(2_166_136_261, *n) & MASK,
        MirValue::Bool(b) => if *b { 1 } else { 0 },
        MirValue::Float(x) => mix(2_166_136_261, x.to_bits() as i64) & MASK,
        MirValue::Text(s) => {
            let mut h = 2_166_136_261i64;
            for &b in s.as_bytes() {
                h = mix(h, b as i64);
            }
            h & MASK
        }
        MirValue::Bytes(bs) => {
            let mut h = 2_166_136_261i64;
            for &b in bs {
                h = mix(h, b as i64);
            }
            h & MASK
        }
        MirValue::Tuple(es) | MirValue::List(es) => {
            let mut h = 2_166_136_261i64;
            for e in es {
                h = mix(h, mir_value_hash(e));
            }
            h & MASK
        }
        MirValue::Enum { variant, fields, .. } => {
            let mut h = mix(2_166_136_261, mir_value_hash(&MirValue::Text(variant.clone())));
            for f in fields {
                h = mix(h, mir_value_hash(f));
            }
            h & MASK
        }
        _ => 0,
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
