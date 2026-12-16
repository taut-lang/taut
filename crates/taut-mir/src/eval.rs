//! Independent Reference & Model-Checking Evaluator for `taut-mir` (`eval_mir_fn`).
//!
//! Directly executes MIR CFG basic blocks with MLIR-style block arguments and explicit local
//! variable slots so control-flow, exact two's-complement integer arithmetic, records, enums,
//! tuples, lists, and canonical value-semantic `Map`/`Set` operations share ONE semantics across
//! Cranelift JIT, LLVM AOT, and the executable `StateMachine` model checker.

use crate::eval_builtins::{
    eval_binop_with_width, eval_method_call, eval_method_call_inout, eval_saturating_int_op,
    truncate_to_int_width, try_eval_builtin_call,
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
const MIR_STACK_BASE_ADDR: i64 = 0x1000_0000;
const MIR_STACK_CELL_STRIDE: i64 = 16;
const MIR_RODATA_BASE_ADDR: i64 = 0x4000_0000;

/// Safe byte-addressable simulated stack & `.rodata` memory for D-37 / D-55 MIR evaluation
/// (`AddrOfLocal`, `ConstCStr`, `MemLoad`, `MemStore`). Each address-taken local gets an 8-byte
/// little-endian cell separated by an 8-byte redzone, freed on frame return to catch OOB &
/// dangling derefs in 100% safe Rust.
#[derive(Debug, Default)]
pub(crate) struct MirStackMem {
    next_addr: i64,
    cells: BTreeMap<i64, [u8; 8]>,
    next_rodata_addr: i64,
    rodata: Vec<(i64, Vec<u8>)>,
}

impl MirStackMem {
    pub(crate) fn new() -> Self {
        Self {
            next_addr: MIR_STACK_BASE_ADDR,
            cells: BTreeMap::new(),
            next_rodata_addr: MIR_RODATA_BASE_ADDR,
            rodata: Vec::new(),
        }
    }

    fn intern_rodata(&mut self, bytes: &[u8]) -> i64 {
        for (addr, existing) in &self.rodata {
            if existing.as_slice() == bytes {
                return *addr;
            }
        }
        let addr = self.next_rodata_addr;
        let stride = ((bytes.len() as i64).max(1) + 31) & !15;
        self.next_rodata_addr = self.next_rodata_addr.saturating_add(stride);
        self.rodata.push((addr, bytes.to_vec()));
        addr
    }

    fn alloc_cell(&mut self) -> i64 {
        let addr = self.next_addr;
        self.next_addr = self.next_addr.saturating_add(MIR_STACK_CELL_STRIDE);
        self.cells.insert(addr, [0u8; 8]);
        addr
    }

    fn free_cells(&mut self, addrs: &[i64]) {
        for a in addrs {
            self.cells.remove(a);
        }
    }

    fn locate_cell(&self, ptr: i64, width: u8) -> Result<(i64, usize), String> {
        let w = width as usize;
        if !matches!(w, 1 | 2 | 4 | 8) {
            return Err(format!("MIR eval: invalid raw memory access width {}", width));
        }
        if ptr < MIR_STACK_BASE_ADDR {
            return Err(format!(
                "MIR eval: null or invalid raw pointer dereference (addr=0x{:x})",
                ptr
            ));
        }
        let off = ptr - MIR_STACK_BASE_ADDR;
        let base = MIR_STACK_BASE_ADDR + (off / MIR_STACK_CELL_STRIDE) * MIR_STACK_CELL_STRIDE;
        let in_cell = (off % MIR_STACK_CELL_STRIDE) as usize;
        if in_cell + w > 8 || !self.cells.contains_key(&base) {
            return Err(format!(
                "MIR eval: out-of-bounds or dangling raw memory access (addr=0x{:x}, width={})",
                ptr, width
            ));
        }
        Ok((base, in_cell))
    }

    fn read_bytes(&self, ptr: i64, width: u8) -> Result<[u8; 8], String> {
        let w = width as usize;
        if !matches!(w, 1 | 2 | 4 | 8) {
            return Err(format!("MIR eval: invalid raw memory access width {}", width));
        }
        if ptr >= MIR_RODATA_BASE_ADDR {
            for (base, blob) in &self.rodata {
                if ptr >= *base {
                    let off = (ptr - *base) as usize;
                    if off.checked_add(w).is_some_and(|end| end <= blob.len()) {
                        let mut out = [0u8; 8];
                        out[..w].copy_from_slice(&blob[off..off + w]);
                        return Ok(out);
                    }
                }
            }
            return Err(format!(
                "MIR eval: out-of-bounds read from .rodata (addr=0x{:x}, width={})",
                ptr, width
            ));
        }
        let (base, in_cell) = self.locate_cell(ptr, width)?;
        let cell = &self.cells[&base];
        let mut out = [0u8; 8];
        out[..w].copy_from_slice(&cell[in_cell..in_cell + w]);
        Ok(out)
    }

    fn write_bytes(&mut self, ptr: i64, width: u8, bytes: &[u8; 8]) -> Result<(), String> {
        if ptr >= MIR_RODATA_BASE_ADDR {
            return Err(format!(
                "MIR eval: cannot write to immutable .rodata literal (addr=0x{:x})",
                ptr
            ));
        }
        let (base, in_cell) = self.locate_cell(ptr, width)?;
        let cell = self.cells.get_mut(&base).unwrap();
        let w = width as usize;
        cell[in_cell..in_cell + w].copy_from_slice(&bytes[..w]);
        Ok(())
    }
}

fn encode_scalar_le(val: &MirValue, width: u8, is_float: bool) -> Result<[u8; 8], String> {
    if is_float && width == 8 {
        Ok(val.as_f64()?.to_bits().to_le_bytes())
    } else if is_float && width == 4 {
        let bits = (val.as_f64()? as f32).to_bits() as u64;
        Ok(bits.to_le_bytes())
    } else {
        Ok(val.as_i64()?.to_le_bytes())
    }
}

fn decode_scalar_le(
    raw: [u8; 8],
    width: u8,
    signed: bool,
    is_float: bool,
    is_bool: bool,
) -> Result<MirValue, String> {
    if is_bool {
        return Ok(MirValue::Bool(raw[0] != 0));
    }
    if is_float && width == 8 {
        return Ok(MirValue::Float(f64::from_le_bytes(raw)));
    }
    if is_float && width == 4 {
        let f = f32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]);
        return Ok(MirValue::Float(f as f64));
    }
    let iv = match (width, signed) {
        (1, true) => (raw[0] as i8) as i64,
        (1, false) => raw[0] as i64,
        (2, true) => (u16::from_le_bytes([raw[0], raw[1]]) as i16) as i64,
        (2, false) => u16::from_le_bytes([raw[0], raw[1]]) as i64,
        (4, true) => (u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]) as i32) as i64,
        (4, false) => u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]) as i64,
        (8, _) => i64::from_le_bytes(raw),
        _ => return Err(format!("MIR eval: unsupported scalar load width {}", width)),
    };
    Ok(MirValue::Int(iv))
}

pub fn eval_mir_fn_with_output_or_err(
    prog: &MirProgram,
    fn_name: &str,
    args: &[MirValue],
) -> (Result<MirValue, String>, Vec<String>) {
    let mut steps_left = 1_000_000usize;
    let mut output = Vec::new();
    let mut bufs: Vec<Vec<u8>> = Vec::new();
    let mut stack_mem = MirStackMem::new();
    let res = eval_mir_fn_bounded(
        prog,
        fn_name,
        args,
        &mut steps_left,
        &mut output,
        &mut bufs,
        &mut stack_mem,
    );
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
    stack_mem: &mut MirStackMem,
) -> Result<MirValue, String> {
    let (rv, _) = eval_mir_fn_bounded_out(prog, fn_name, args, steps_left, output, bufs, stack_mem)?;
    Ok(rv)
}

pub(crate) fn eval_mir_fn_bounded_out(
    prog: &MirProgram,
    fn_name: &str,
    args: &[MirValue],
    steps_left: &mut usize,
    output: &mut Vec<String>,
    bufs: &mut Vec<Vec<u8>>,
    stack_mem: &mut MirStackMem,
) -> Result<(MirValue, Option<MirValue>), String> {
    let (rv, inout_outs) =
        eval_mir_fn_bounded_inout(prog, fn_name, args, steps_left, output, bufs, stack_mem)?;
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
        .any(|inst| !matches!(inst, MirInst::RcMove { .. } | MirInst::DropLocal { .. }))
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
                    .any(|inst| !matches!(inst, MirInst::RcMove { .. } | MirInst::DropLocal { .. }))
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

fn write_record_field_path(
    cur: &mut MirValue,
    path: &[String],
    updated: MirValue,
) -> Result<(), String> {
    let Some((first, rest)) = path.split_first() else {
        *cur = updated;
        return Ok(());
    };
    let MirValue::Record { name, fields } = cur else {
        return Err(format!("inout field `{}` writeback on non-record", first));
    };
    let entry = fields
        .get_mut(first)
        .ok_or_else(|| format!("record `{}` has no field `{}`", name, first))?;
    write_record_field_path(entry, rest, updated)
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
    stack_mem: &mut MirStackMem,
) -> Result<(MirValue, Vec<(usize, MirValue)>), String> {
    let mut cur_fn_name = fn_name.to_string();
    let mut cur_args: Vec<MirValue> = args.to_vec();
    let mut locals: BTreeMap<String, MirValue> = BTreeMap::new();
    let mut vals: BTreeMap<MirVal, MirValue> = BTreeMap::new();
    let mut val_place_path: BTreeMap<MirVal, (String, Vec<String>)> = BTreeMap::new();
    let mut frame_cells: BTreeMap<String, (i64, u8, bool, bool, bool)> = BTreeMap::new();
    let mut frame_cell_addrs: Vec<i64> = Vec::new();
    let mut trampolined = false;
    let mut force_unit_return = false;

    'trampoline: loop {
        if !frame_cell_addrs.is_empty() {
            stack_mem.free_cells(&frame_cell_addrs);
            frame_cell_addrs.clear();
            frame_cells.clear();
        }
        // Handle built-in & canonical stdlib static constructors before looking up MIR functions,
        // without hijacking a user-defined shadowing `fn len(...)` present in `prog.functions`.
        let shadowed_len_fn =
            cur_fn_name == "len" && prog.functions.iter().any(|f| f.name == "len");
        if !shadowed_len_fn
            && let Some(res) = try_eval_builtin_call(&cur_fn_name, &cur_args, output, bufs)?
        {
            let rv = if force_unit_return { MirValue::Unit } else { res };
            return Ok((rv, Vec::new()));
        }

        let f: &MirFunction = prog
            .functions
            .iter()
            .find(|f| f.name == cur_fn_name)
            .ok_or_else(|| format!("MIR function `{}` not found", cur_fn_name))?;

        'self_tail: loop {
            if !frame_cell_addrs.is_empty() {
                stack_mem.free_cells(&frame_cell_addrs);
                frame_cell_addrs.clear();
                frame_cells.clear();
            }
            if f.params.len() != cur_args.len() {
                return Err(format!(
                    "MIR function `{}` expects {} arg(s), got {}",
                    f.name,
                    f.params.len(),
                    cur_args.len()
                ));
            }
            for bb in &f.blocks {
                for inst in &bb.insts {
                    if let MirInst::AddrOfLocal {
                        name,
                        width_bytes,
                        signed,
                        is_float,
                        ..
                    } = inst
                    {
                        if !frame_cells.contains_key(name) {
                            let is_bool = f.local_types.get(name) == Some(&crate::MirType::Bool);
                            let addr = stack_mem.alloc_cell();
                            frame_cell_addrs.push(addr);
                            frame_cells.insert(
                                name.clone(),
                                (addr, *width_bytes, *signed, *is_float, is_bool),
                            );
                        }
                    }
                }
            }
            locals.clear();
            for (p_idx, ((pname, _), mut aval)) in
                f.params.iter().zip(cur_args.drain(..)).enumerate()
            {
                if f.param_types.get(p_idx) == Some(&crate::MirType::Float32)
                    && let MirValue::Float(x) = aval
                {
                    aval = MirValue::Float((x as f32) as f64);
                }
                if let Some(&(addr, _w, _s, is_f, _is_b)) = frame_cells.get(pname) {
                    let enc = encode_scalar_le(&aval, if is_f { _w } else { 8 }, is_f)?;
                    stack_mem.write_bytes(addr, 8, &enc)?;
                }
                locals.insert(pname.clone(), aval);
            }
            vals.clear();
            val_place_path.clear();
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
                            let v = if f.val_types.get(dst) == Some(&crate::MirType::Float32) {
                                (*val as f32) as f64
                            } else {
                                *val
                            };
                            vals.insert(*dst, MirValue::Float(v));
                        }
                        MirInst::ConstBool { dst, val } => {
                            vals.insert(*dst, MirValue::Bool(*val));
                        }
                        MirInst::ConstText { dst, val } => {
                            vals.insert(*dst, MirValue::Text(val.clone()));
                        }
                        MirInst::ConstCStr { dst, bytes } => {
                            let addr = stack_mem.intern_rodata(bytes);
                            vals.insert(*dst, MirValue::Int(addr));
                        }
                        MirInst::ConstUnit { dst } => {
                            vals.insert(*dst, MirValue::Unit);
                        }
                        MirInst::LoadLocal { dst, name, .. } => {
                            let v = if let Some(&(addr, w, signed, is_f, is_b)) =
                                frame_cells.get(name)
                            {
                                let raw = stack_mem.read_bytes(addr, w)?;
                                decode_scalar_le(raw, w, signed, is_f, is_b)?
                            } else {
                                locals.get(name).cloned().ok_or_else(|| {
                                    format!("load of uninitialized local `${}` in `{}`", name, f.name)
                                })?
                            };
                            vals.insert(*dst, v);
                            val_place_path.insert(*dst, (name.clone(), Vec::new()));
                        }
                MirInst::StoreLocal { name, val } => {
                    let v = vals
                        .get(val)
                        .cloned()
                        .ok_or_else(|| format!("undefined SSA value %{} in store", val.0))?;
                    if let Some(&(addr, w, _s, is_f, _is_b)) = frame_cells.get(name) {
                        let enc = encode_scalar_le(&v, if is_f { w } else { 8 }, is_f)?;
                        stack_mem.write_bytes(addr, 8, &enc)?;
                    }
                    locals.insert(name.clone(), v);
                }
                MirInst::AddrOfLocal { dst, name, .. } => {
                    let &(addr, _, _, _, _) = frame_cells.get(name).ok_or_else(|| {
                        format!("MIR eval: AddrOfLocal `${}` missing stack cell", name)
                    })?;
                    vals.insert(*dst, MirValue::Int(addr));
                }
                MirInst::MemLoad {
                    dst,
                    ptr,
                    width_bytes,
                    signed,
                    is_float,
                    is_bool,
                    ..
                } => {
                    let p = vals
                        .get(ptr)
                        .ok_or_else(|| format!("undefined SSA ptr %{} in MemLoad", ptr.0))?
                        .as_i64()?;
                    let raw = stack_mem.read_bytes(p, *width_bytes)?;
                    let v = decode_scalar_le(raw, *width_bytes, *signed, *is_float, *is_bool)?;
                    vals.insert(*dst, v);
                }
                MirInst::MemStore {
                    ptr,
                    val,
                    width_bytes,
                    is_float,
                    ..
                } => {
                    let p = vals
                        .get(ptr)
                        .ok_or_else(|| format!("undefined SSA ptr %{} in MemStore", ptr.0))?
                        .as_i64()?;
                    let v = vals
                        .get(val)
                        .ok_or_else(|| format!("undefined SSA val %{} in MemStore", val.0))?;
                    let enc = encode_scalar_le(v, *width_bytes, *is_float)?;
                    stack_mem.write_bytes(p, *width_bytes, &enc)?;
                }
                MirInst::UnaryOp { dst, op, operand, ty } => {
                    let ov = vals
                        .get(operand)
                        .cloned()
                        .ok_or_else(|| format!("undefined SSA value %{} in unary", operand.0))?;
                    let is_f32 = *ty == crate::MirType::Float32
                        || f.val_types.get(dst) == Some(&crate::MirType::Float32)
                        || f.val_types.get(operand) == Some(&crate::MirType::Float32);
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
                        ("Neg", MirValue::Float(x)) => {
                            if is_f32 {
                                MirValue::Float((-(x as f32)) as f64)
                            } else {
                                MirValue::Float(-x)
                            }
                        }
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
                MirInst::BinOp { dst, op, lhs, rhs, ty, .. } => {
                    let lv = vals
                        .get(lhs)
                        .cloned()
                        .ok_or_else(|| format!("undefined SSA value %{} in binop lhs", lhs.0))?;
                    let rv = vals
                        .get(rhs)
                        .cloned()
                        .ok_or_else(|| format!("undefined SSA value %{} in binop rhs", rhs.0))?;
                    let width = f.val_int_widths.get(dst).copied();
                    let is_f32 = *ty == crate::MirType::Float32
                        || f.val_types.get(dst) == Some(&crate::MirType::Float32)
                        || f.val_types.get(lhs) == Some(&crate::MirType::Float32)
                        || f.val_types.get(rhs) == Some(&crate::MirType::Float32);
                    let res = if f.text_cmp_vals.contains(dst) {
                        match (&lv, &rv) {
                            (MirValue::Text(a), MirValue::Text(b)) => {
                                let ord = a.as_bytes().cmp(b.as_bytes());
                                MirValue::Bool(match op.as_str() {
                                    "Lt" => ord.is_lt(),
                                    "Le" => ord.is_le(),
                                    "Gt" => ord.is_gt(),
                                    "Ge" => ord.is_ge(),
                                    other => {
                                        return Err(format!(
                                            "VerifiedHir text comparison received unexpected op `{}`",
                                            other
                                        ));
                                    }
                                })
                            }
                            _ => {
                                return Err(format!(
                                    "VerifiedHir text comparison (`{}`) expected Text operands, got ({:?}, {:?})",
                                    op, lv, rv
                                ));
                            }
                        }
                    } else if is_f32
                        && matches!((&lv, &rv), (MirValue::Float(_), MirValue::Float(_)))
                    {
                        crate::eval_builtins::eval_f32_binop(op, lv, rv)?
                    } else {
                        eval_binop_with_width(op, lv, rv, width, mir_checked_overflow())?
                    };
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
                            let (rv, _) = eval_method_call(prog, t, "index", &[key], None, steps_left, output, bufs, stack_mem)?;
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
                                eval_method_call(prog, t, "index_set", &[key, nv], None, steps_left, output, bufs, stack_mem)?;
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
                    if let Some((root_slot, path)) = val_place_path.get(target).cloned() {
                        let mut next_path = path;
                        next_path.push(field.clone());
                        val_place_path.insert(*dst, (root_slot, next_path));
                    }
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
                    if let Some((tname, _proved)) = crate::parse_rodata_load_callee(callee)
                        && cargs.len() == 1
                    {
                        let MirValue::Int(idx) = &cargs[0] else {
                            return Err("__mir_rodata_load expects Int index".into());
                        };
                        let spec = prog.rodata_arrays.get(tname).ok_or_else(|| {
                            format!("missing .rodata array `{}` in MirProgram", tname)
                        })?;
                        if *idx < 0 || (*idx as usize) >= spec.len {
                            return Err(format!(
                                "rodata array `{}` index {} out of bounds 0..{}",
                                tname, idx, spec.len
                            ));
                        }
                        let i = *idx as usize;
                        let out = if spec.is_float {
                            MirValue::Float(spec.read_float(i).unwrap_or(0.0))
                        } else if spec.is_bool {
                            MirValue::Bool(spec.read_int(i).unwrap_or(0) != 0)
                        } else {
                            MirValue::Int(spec.read_int(i).unwrap_or(0))
                        };
                        vals.insert(*dst, out);
                        continue;
                    }
                    if matches!(
                        callee.as_str(),
                        "saturating_add" | "saturating_sub" | "saturating_mul"
                    ) && cargs.len() == 2
                        && let (MirValue::Int(a), MirValue::Int(b)) = (&cargs[0], &cargs[1])
                        && !prog.functions.iter().any(|pf| pf.name == *callee)
                    {
                        let width = f
                            .val_int_widths
                            .get(dst)
                            .copied()
                            .or_else(|| args.first().and_then(|v| f.val_int_widths.get(v).copied()))
                            .or_else(|| f.val_types.get(dst).and_then(|t| t.int_spec()));
                        if let Some(res) = eval_saturating_int_op(callee, *a, *b, width) {
                            vals.insert(*dst, MirValue::Int(res));
                            continue;
                        }
                    }
                    let has_field_inout = args
                        .iter()
                        .any(|a| val_place_path.get(a).is_some_and(|(_, p)| !p.is_empty()));
                    let needs_narrow_wrap = matches!(
                        callee.as_str(),
                        "wrapping_add" | "wrapping_sub" | "wrapping_mul"
                    ) && f.val_int_widths.contains_key(dst);
                    let can_trampoline = (trampolined || !fn_has_inout_or_self(f))
                        && frame_cell_addrs.is_empty()
                        && !f.call_inout_writebacks.contains_key(dst)
                        && !has_field_inout
                        && !needs_narrow_wrap;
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
                        prog, callee, &cargs, steps_left, output, bufs, stack_mem,
                    )?;
                    if !inout_outs.is_empty() {
                        let wb_slots = f.call_inout_writebacks.get(dst);
                        for (pidx, updated_v) in &inout_outs {
                            if let Some((_, slot)) = wb_slots
                                .and_then(|wbs| wbs.iter().find(|(i, _)| i == pidx))
                            {
                                if let Some(&(addr, w, _s, is_f, _is_b)) = frame_cells.get(slot) {
                                    let enc =
                                        encode_scalar_le(updated_v, if is_f { w } else { 8 }, is_f)?;
                                    stack_mem.write_bytes(addr, 8, &enc)?;
                                }
                                locals.insert(slot.clone(), updated_v.clone());
                            } else if let Some((root_slot, path)) =
                                args.get(*pidx).and_then(|a| val_place_path.get(a))
                                && !path.is_empty()
                            {
                                let cur = locals.get_mut(root_slot).ok_or_else(|| {
                                    format!("inout field writeback on missing local `${}`", root_slot)
                                })?;
                                write_record_field_path(cur, path, updated_v.clone())?;
                            }
                        }
                    }
                    let rv = if needs_narrow_wrap {
                        match (rv, f.val_int_widths.get(dst).copied()) {
                            (MirValue::Int(n), Some((bits, signed))) => {
                                MirValue::Int(truncate_to_int_width(n, bits, signed))
                            }
                            (other, _) => other,
                        }
                    } else {
                        rv
                    };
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
                    let (ret_val, updated_recv, extra_inout_outs) = eval_method_call_inout(
                        prog,
                        rv,
                        method,
                        &margs,
                        int_width,
                        steps_left,
                        output,
                        bufs,
                        stack_mem,
                    )?;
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
                    if !extra_inout_outs.is_empty() {
                        let wb_slots = f.call_inout_writebacks.get(dst);
                        for (pidx, updated_v) in &extra_inout_outs {
                            if let Some((_, slot)) = wb_slots
                                .and_then(|wbs| wbs.iter().find(|(i, _)| i == pidx))
                            {
                                if let Some(&(addr, w, _s, is_f, _is_b)) = frame_cells.get(slot) {
                                    let enc =
                                        encode_scalar_le(updated_v, if is_f { w } else { 8 }, is_f)?;
                                    stack_mem.write_bytes(addr, 8, &enc)?;
                                }
                                locals.insert(slot.clone(), updated_v.clone());
                            }
                        }
                    }
                    vals.insert(*dst, ret_val);
                }
                MirInst::RcMove { .. } | MirInst::DropLocal { .. } => {}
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
                    stack_mem.free_cells(&frame_cell_addrs);
                    return Ok((rv, Vec::new()));
                }
                let mut inout_outs = Vec::new();
                for &pidx in &f.inout_params {
                    if let Some((pname, _)) = f.params.get(pidx) {
                        let pv = if let Some(&(addr, w, signed, is_f, is_b)) = frame_cells.get(pname)
                        {
                            let raw = stack_mem.read_bytes(addr, w)?;
                            Some(decode_scalar_le(raw, w, signed, is_f, is_b)?)
                        } else {
                            locals.get(pname).cloned()
                        };
                        if let Some(pv) = pv {
                            inout_outs.push((pidx, pv));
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
                stack_mem.free_cells(&frame_cell_addrs);
                return Ok((rv, inout_outs));
            }
            MirTerminator::Return(None) => {
                if trampolined {
                    stack_mem.free_cells(&frame_cell_addrs);
                    return Ok((MirValue::Unit, Vec::new()));
                }
                let mut inout_outs = Vec::new();
                for &pidx in &f.inout_params {
                    if let Some((pname, _)) = f.params.get(pidx) {
                        let pv = if let Some(&(addr, w, signed, is_f, is_b)) = frame_cells.get(pname)
                        {
                            let raw = stack_mem.read_bytes(addr, w)?;
                            Some(decode_scalar_le(raw, w, signed, is_f, is_b)?)
                        } else {
                            locals.get(pname).cloned()
                        };
                        if let Some(pv) = pv {
                            inout_outs.push((pidx, pv));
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
                stack_mem.free_cells(&frame_cell_addrs);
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

    #[test]
    fn mir_eval_p1_01_float32_rounds_to_ieee754_binary32() {
        let src = r#"
pub pure fn f32_ulp_loss(a Float32, b Float32) Float32 {
    (a + b) - a
}

pub pure fn f64_ulp_keep(a Float, b Float) Float {
    (a + b) - a
}
"#;
        let prog = taut_syntax::parse(src).expect("parse float32 program");
        let mir = lower_program_to_mir(&prog);

        // In IEEE-754 binary32, 2^24 = 16777216.0 has ULP = 2.0, so (16777216.0f32 + 1.0f32) rounds
        // back to 16777216.0f32 and subtracting 16777216.0f32 MUST yield 0.0 (matching Cranelift/LLVM/Kova!).
        let r32 = eval_mir_fn(
            &mir,
            "f32_ulp_loss",
            &[MirValue::Float(16777216.0), MirValue::Float(1.0)],
        )
        .expect("eval f32_ulp_loss");
        assert_eq!(
            r32,
            MirValue::Float(0.0),
            "P1-01: Float32 arithmetic MUST round to binary32, got {:?}",
            r32
        );

        // In IEEE-754 binary64, 16777216.0 + 1.0 is exact -> subtracting 16777216.0 yields 1.0.
        let r64 = eval_mir_fn(
            &mir,
            "f64_ulp_keep",
            &[MirValue::Float(16777216.0), MirValue::Float(1.0)],
        )
        .expect("eval f64_ulp_keep");
        assert_eq!(r64, MirValue::Float(1.0));

        // P1-01 Round-2: Float32 binary32 remainder (`5.5 % 2.0 == 1.5`) supported cleanly in MIR!
        let rem_src = "pub pure fn f32_rem(a Float32, b Float32) Float32 { a % b }\n";
        let rem_mir = lower_program_to_mir(&taut_syntax::parse(rem_src).expect("parse f32_rem"));
        let r_rem = eval_mir_fn(
            &rem_mir,
            "f32_rem",
            &[MirValue::Float(5.5), MirValue::Float(2.0)],
        )
        .expect("eval f32_rem");
        assert_eq!(r_rem, MirValue::Float(1.5));
    }
}
