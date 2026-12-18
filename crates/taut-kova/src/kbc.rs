//! Compact Binary `.kbc` v1 Wire Encoder (Rust mirror of Kova's `ir/parser.taut` + `ir/binary.taut`).
//!
//! Converts canonical KIR v0.1 text emitted by `lower.rs` into Kova's 16-byte flat-POD
//! `.kbc` v1 binary wire format (`KBC\0` magic `0x0043424B`, LE) in compiled Rust (~10–20ms
//! for 200K-line modules), eliminating ~40% wire volume and text lexing/parsing inside Kova.

use std::collections::HashMap;

pub const KBC_MAGIC: u32 = 0x0043_424B; // "KBC\0" LE
pub const KBC_VERSION: u32 = 1;
const KBC_FLAG_HAS_EXT_META: u32 = 1;
const KBC_FLAG_HAS_DATA_SYM_FLAGS: u32 = 2;
const KBC_FLAG_HAS_WAVE7_META: u32 = 8;
const SYM_LINK_LOCAL: u32 = 1 << 0;
const SYM_LINK_WEAK: u32 = 1 << 1;
const SYM_VIS_HIDDEN: u32 = 1 << 2;
const SYM_PRESERVE_MOST: u32 = 1 << 6;
const SYM_PRESERVE_ALL: u32 = 1 << 7;
const SYM_LINK_COMMON: u32 = 1 << 8;
const SYM_NAKED: u32 = 1 << 10;
const SYM_USED: u32 = 1 << 11;

const INTRIN_ASM_BARRIER: u16 = 94;
const INTRIN_ASM_NOP: u16 = 95;
const INTRIN_ASM_WORD: u16 = 96;

// TypeId constants matching `kova/ir/types.taut`
const TY_VOID: u16 = 0;
const TY_I1: u16 = 1;
const TY_I8: u16 = 2;
const TY_I16: u16 = 3;
const TY_I32: u16 = 4;
const TY_I64: u16 = 5;
const TY_F16: u16 = 6;
const TY_BF16: u16 = 7;
const TY_F32: u16 = 8;
const TY_F64: u16 = 9;
const TY_PTR_AS0: u16 = 10;
const TY_PTR_IRAM: u16 = 11;
const TY_PTR_FLASH: u16 = 12;
const TY_PTR_MMIO: u16 = 13;
const TY_PTR_SHARED: u16 = 14;
const TY_PTR_LOCAL: u16 = 15;
const TY_V128: u16 = 16;

// Calling conventions
const CC_FAST: u16 = 0;
const CC_C: u16 = 1;
const CC_TAILCC: u16 = 2;
const CC_INTERRUPT: u16 = 3;
const CC_STDCALL: u16 = 4;
const CC_WIN64: u16 = 5;
const CC_SYSV: u16 = 6;

// Instruction flags
const FLAG_WRAP: u16 = 1;
const FLAG_NSW: u16 = 2;
const FLAG_NUW: u16 = 4;
const FLAG_OVF: u16 = 8;
const FLAG_HOT: u16 = 16;
const FLAG_COLD: u16 = 32;
const FLAG_NOESCAPE: u16 = 64;
const FLAG_VOLATILE: u16 = 128;
const FLAG_NOALIAS: u16 = 256;
const FLAG_READONLY: u16 = 512;
const FLAG_INVARIANT: u16 = 1024;
const FLAG_PRECOND: u16 = 8192;

// Core KIR v0.1 Opcodes
const OP_PARAM: u16 = 1;
const OP_CONST_INT: u16 = 2;
const OP_CONST_FLOAT: u16 = 3;
const OP_POISON: u16 = 4;
const OP_FREEZE: u16 = 5;

const OP_ADD: u16 = 10;
const OP_SUB: u16 = 11;
const OP_MUL: u16 = 12;
const OP_SDIV: u16 = 13;
const OP_UDIV: u16 = 14;
const OP_SREM: u16 = 15;
const OP_UREM: u16 = 16;
const OP_NEG: u16 = 17;

const OP_AND: u16 = 20;
const OP_OR: u16 = 21;
const OP_XOR: u16 = 22;
const OP_SHL: u16 = 23;
const OP_LSHR: u16 = 24;
const OP_ASHR: u16 = 25;

const OP_ICMP: u16 = 30;
const OP_SELECT: u16 = 31;

const OP_ZEXT: u16 = 35;
const OP_SEXT: u16 = 36;
const OP_TRUNC: u16 = 37;

const OP_STACK_SLOT: u16 = 40;
const OP_PTR_ADD: u16 = 41;
const OP_LOAD: u16 = 42;
const OP_STORE: u16 = 43;
const OP_BARRIER: u16 = 44;
const OP_SYM_ADDR: u16 = 45;

const OP_CALL: u16 = 50;
const OP_RET_VAL: u16 = 51;
const OP_CALL_INDIRECT: u16 = 52;

const OP_JMP: u16 = 60;
const OP_BR: u16 = 61;
const OP_SWITCH: u16 = 62;
const OP_TAILCALL: u16 = 63;
const OP_RET: u16 = 64;
const OP_TRAP: u16 = 65;
const OP_UNREACHABLE: u16 = 66;
const OP_ASSUME: u16 = 98;

const OP_FADD: u16 = 70;
const OP_FSUB: u16 = 71;
const OP_FMUL: u16 = 72;
const OP_FDIV: u16 = 73;
const OP_FNEG: u16 = 74;
const OP_FCMP: u16 = 75;
const OP_SITOFP: u16 = 76;
const OP_FPTOSI: u16 = 77;
const OP_FEXT: u16 = 78;
const OP_FTRUNC: u16 = 79;

const OP_V128_SPLAT_I32: u16 = 80;
const OP_V128_ADD_I32: u16 = 81;
const OP_V128_MUL_I32: u16 = 82;
const OP_V128_ADD_F32: u16 = 83;
const OP_V128_EXTRACT_I32: u16 = 84;
const OP_UITOFP: u16 = 85;
const OP_FPTOUI: u16 = 86;
const OP_BITCAST: u16 = 87;

const OP_ATOMIC_LOAD: u16 = 90;
const OP_ATOMIC_STORE: u16 = 91;
const OP_ATOMIC_ADD: u16 = 92;
const OP_ATOMIC_CAS: u16 = 93;
const OP_INTRIN: u16 = 96;

const SCOPE_THREAD: u16 = 0;
const SCOPE_WARP: u16 = 1;
const SCOPE_BLOCK: u16 = 2;
const SCOPE_DEVICE: u16 = 3;
const SCOPE_SYSTEM: u16 = 4;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TokKind {
    Eof,
    Ident,
    Reg,
    Global,
    Int,
    Str,
    LParen,
    RParen,
    LBrace,
    RBrace,
    Comma,
    Colon,
    Eq,
    Arrow,
    LBrack,
    RBrack,
    FatArrow,
}

#[derive(Debug, Clone, Copy)]
struct Tok<'a> {
    kind: TokKind,
    text: &'a str,
    line: u32,
}

#[derive(Debug, Clone, Copy)]
struct InstData {
    op_flags: i32,
    ty_extra: i32,
    arg0: i32,
    arg1: i32,
}

#[derive(Debug, Clone, Copy)]
struct BlockData {
    inst_start: i32,
    inst_count: i32,
    param_count: i32,
    flags: i32,
}

#[derive(Debug, Clone, Copy)]
struct KbcDbgVar<'a> {
    name: &'a str,
    ty: u16,
    val_id: i32,
    is_param: bool,
    line: u32,
}

struct KbcFunc<'a> {
    name: &'a str,
    cc: u16,
    sym_flags: u32,
    section_name: &'a str,
    is_extern: bool,
    param_tys: Vec<u16>,
    ret_tys: Vec<u16>,
    consts: Vec<i64>,
    arg_pool: Vec<i32>,
    blocks: Vec<BlockData>,
    insts: Vec<InstData>,
    dbg_vars: Vec<KbcDbgVar<'a>>,
}

impl<'a> KbcFunc<'a> {
    fn new(
        name: &'a str,
        cc: u16,
        sym_flags: u32,
        section_name: &'a str,
        is_extern: bool,
        param_tys: Vec<u16>,
        ret_tys: Vec<u16>,
    ) -> Self {
        Self {
            name,
            cc,
            sym_flags,
            section_name,
            is_extern,
            param_tys,
            ret_tys,
            consts: Vec::new(),
            arg_pool: Vec::new(),
            blocks: Vec::new(),
            insts: Vec::new(),
            dbg_vars: Vec::new(),
        }
    }

    fn add_block(&mut self, param_tys: &[u16], param_flags: &[u16]) -> usize {
        let bid = self.blocks.len();
        let start = self.insts.len();
        for (i, &ty) in param_tys.iter().enumerate() {
            let fl = param_flags.get(i).copied().unwrap_or(0);
            self.insts.push(make_inst(OP_PARAM, fl, ty, 0, i as i32, bid as i32));
        }
        self.blocks.push(BlockData {
            inst_start: start as i32,
            inst_count: param_tys.len() as i32,
            param_count: param_tys.len() as i32,
            flags: 0,
        });
        bid
    }

    fn emit(&mut self, inst: InstData) -> usize {
        let vid = self.insts.len();
        self.insts.push(inst);
        if let Some(last) = self.blocks.last_mut() {
            last.inst_count += 1;
        }
        vid
    }

    fn add_const(&mut self, v: i64) -> i32 {
        let idx = self.consts.len() as i32;
        self.consts.push(v);
        idx
    }

    fn push_args(&mut self, vals: &[i32]) -> i32 {
        let start = self.arg_pool.len() as i32;
        self.arg_pool.extend_from_slice(vals);
        start
    }
}

struct KbcDataBlob<'a> {
    name: &'a str,
    kind: u8, // 0=Rodata, 1=Data, 2=Bss, 3=Tls
    align: u16,
    sym_flags: u32,
    section_name: &'a str,
    bytes: Vec<u8>,
    bss_size: u32,
    relocs: Vec<(u32, &'a str, i64)>,
}

#[inline]
fn make_inst(op: u16, flags: u16, ty: u16, extra: u16, arg0: i32, arg1: i32) -> InstData {
    InstData {
        op_flags: ((op as u32) | ((flags as u32) << 16)) as i32,
        ty_extra: ((ty as u32) | ((extra as u32) << 16)) as i32,
        arg0,
        arg1,
    }
}

#[inline]
fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

#[inline]
fn is_ident_cont(b: u8) -> bool {
    is_ident_start(b) || b.is_ascii_digit() || matches!(b, b'.' | b'<' | b'>')
}

#[inline]
fn is_name_cont(b: u8) -> bool {
    is_ident_start(b) || b.is_ascii_digit() || b == b'.'
}

fn tokenize(src: &str) -> Result<Vec<Tok<'_>>, String> {
    let bytes = src.as_bytes();
    let n = bytes.len();
    let mut toks = Vec::with_capacity(n / 6 + 16);
    let mut i = 0usize;
    let mut line = 1u32;

    while i < n {
        let b = bytes[i];
        match b {
            b'\n' => {
                line += 1;
                i += 1;
            }
            b' ' | b'\t' | b'\r' => {
                i += 1;
            }
            b';' => {
                while i < n && bytes[i] != b'\n' {
                    i += 1;
                }
            }
            b'/' if i + 1 < n && bytes[i + 1] == b'/' => {
                while i < n && bytes[i] != b'\n' {
                    i += 1;
                }
            }
            b'(' => { toks.push(Tok { kind: TokKind::LParen, text: "(", line }); i += 1; }
            b')' => { toks.push(Tok { kind: TokKind::RParen, text: ")", line }); i += 1; }
            b'{' => { toks.push(Tok { kind: TokKind::LBrace, text: "{", line }); i += 1; }
            b'}' => { toks.push(Tok { kind: TokKind::RBrace, text: "}", line }); i += 1; }
            b',' => { toks.push(Tok { kind: TokKind::Comma, text: ",", line }); i += 1; }
            b':' => { toks.push(Tok { kind: TokKind::Colon, text: ":", line }); i += 1; }
            b'[' => { toks.push(Tok { kind: TokKind::LBrack, text: "[", line }); i += 1; }
            b']' => { toks.push(Tok { kind: TokKind::RBrack, text: "]", line }); i += 1; }
            b'=' if i + 1 < n && bytes[i + 1] == b'>' => {
                toks.push(Tok { kind: TokKind::FatArrow, text: "=>", line });
                i += 2;
            }
            b'=' => { toks.push(Tok { kind: TokKind::Eq, text: "=", line }); i += 1; }
            b'-' if i + 1 < n && bytes[i + 1] == b'>' => {
                toks.push(Tok { kind: TokKind::Arrow, text: "->", line });
                i += 2;
            }
            b'"' => {
                i += 1;
                let st = i;
                while i < n && bytes[i] != b'"' {
                    if bytes[i] == b'\n' {
                        return Err(format!("kbc line {}: unterminated string literal", line));
                    }
                    if bytes[i] == b'\\' && i + 1 < n {
                        i += 2;
                    } else {
                        i += 1;
                    }
                }
                if i >= n {
                    return Err(format!("kbc line {}: unterminated string literal", line));
                }
                toks.push(Tok { kind: TokKind::Str, text: &src[st..i], line });
                i += 1;
            }
            b'%' => {
                i += 1;
                let st = i;
                while i < n && is_name_cont(bytes[i]) {
                    i += 1;
                }
                if i == st {
                    return Err(format!("kbc line {}: expected register name after '%'", line));
                }
                toks.push(Tok { kind: TokKind::Reg, text: &src[st..i], line });
            }
            b'@' => {
                i += 1;
                let st = i;
                while i < n && is_name_cont(bytes[i]) {
                    i += 1;
                }
                if i == st {
                    return Err(format!("kbc line {}: expected global name after '@'", line));
                }
                toks.push(Tok { kind: TokKind::Global, text: &src[st..i], line });
            }
            b'0'..=b'9' => {
                let st = i;
                while i < n && (bytes[i].is_ascii_hexdigit() || matches!(bytes[i], b'x' | b'X' | b'.')) {
                    i += 1;
                }
                toks.push(Tok { kind: TokKind::Int, text: &src[st..i], line });
            }
            b'-' if i + 1 < n && bytes[i + 1].is_ascii_digit() => {
                let st = i;
                i += 1;
                while i < n && (bytes[i].is_ascii_hexdigit() || matches!(bytes[i], b'x' | b'X' | b'.')) {
                    i += 1;
                }
                toks.push(Tok { kind: TokKind::Int, text: &src[st..i], line });
            }
            _ if is_ident_start(b) => {
                let st = i;
                while i < n && is_ident_cont(bytes[i]) {
                    i += 1;
                }
                toks.push(Tok { kind: TokKind::Ident, text: &src[st..i], line });
            }
            _ => {
                return Err(format!("kbc line {}: unexpected byte {}", line, b));
            }
        }
    }
    toks.push(Tok { kind: TokKind::Eof, text: "", line });
    Ok(toks)
}

fn parse_type_name(s: &str) -> Option<u16> {
    Some(match s {
        "void" => TY_VOID,
        "i1" => TY_I1,
        "i8" => TY_I8,
        "i16" => TY_I16,
        "i32" => TY_I32,
        "i64" => TY_I64,
        "f16" => TY_F16,
        "bf16" => TY_BF16,
        "f32" => TY_F32,
        "f64" => TY_F64,
        "v128" => TY_V128,
        "ptr" | "ptr<as0>" | "ptr<dram>" => TY_PTR_AS0,
        "ptr<iram>" => TY_PTR_IRAM,
        "ptr<flash>" => TY_PTR_FLASH,
        "ptr<mmio>" => TY_PTR_MMIO,
        "ptr<shared>" => TY_PTR_SHARED,
        "ptr<local>" => TY_PTR_LOCAL,
        _ => return None,
    })
}

fn parse_cc_name(s: &str) -> Option<u16> {
    Some(match s {
        "fast" => CC_FAST,
        "c" | "C" => CC_C,
        "tailcc" => CC_TAILCC,
        "interrupt" => CC_INTERRUPT,
        "stdcall" => CC_STDCALL,
        "win64" => CC_WIN64,
        "sysv" => CC_SYSV,
        _ => return None,
    })
}

fn parse_flag_part(s: &str) -> Option<u16> {
    Some(match s {
        "wrap" => FLAG_WRAP,
        "nsw" => FLAG_NSW,
        "nuw" => FLAG_NUW,
        "ovf" => FLAG_OVF,
        "hot" => FLAG_HOT,
        "cold" => FLAG_COLD,
        "noescape" => FLAG_NOESCAPE,
        "volatile" => FLAG_VOLATILE,
        "noalias" => FLAG_NOALIAS,
        "readonly" => FLAG_READONLY,
        "invariant" => FLAG_INVARIANT,
        "precond" => FLAG_PRECOND,
        _ => return None,
    })
}

fn parse_flags_slice(parts: &[&str], line: u32) -> Result<u16, String> {
    let mut flags = 0u16;
    for &p in parts {
        let f = parse_flag_part(p)
            .ok_or_else(|| format!("kbc line {}: unknown flag `{}`", line, p))?;
        flags |= f;
    }
    Ok(flags)
}

fn parse_binop_name(s: &str) -> Option<u16> {
    Some(match s {
        "add" => OP_ADD,
        "sub" => OP_SUB,
        "mul" => OP_MUL,
        "sdiv" => OP_SDIV,
        "udiv" => OP_UDIV,
        "srem" => OP_SREM,
        "urem" => OP_UREM,
        "and" => OP_AND,
        "or" => OP_OR,
        "xor" => OP_XOR,
        "shl" => OP_SHL,
        "lshr" => OP_LSHR,
        "ashr" => OP_ASHR,
        "fadd" => OP_FADD,
        "fsub" => OP_FSUB,
        "fmul" => OP_FMUL,
        "fdiv" => OP_FDIV,
        _ => return None,
    })
}

fn parse_icmp_pred(s: &str) -> Option<u16> {
    Some(match s {
        "eq" => 0,
        "ne" => 1,
        "slt" => 2,
        "sle" => 3,
        "sgt" => 4,
        "sge" => 5,
        "ult" => 6,
        "ule" => 7,
        "ugt" => 8,
        "uge" => 9,
        _ => return None,
    })
}

fn parse_fcmp_pred(s: &str) -> Option<u16> {
    Some(match s {
        "oeq" | "eq" => 0,
        "one" | "ne" => 1,
        "olt" | "lt" => 2,
        "ole" | "le" => 3,
        "ogt" | "gt" => 4,
        "oge" | "ge" => 5,
        _ => return None,
    })
}

fn parse_scope_name(s: &str) -> Option<u16> {
    Some(match s {
        "thread" => SCOPE_THREAD,
        "warp" => SCOPE_WARP,
        "block" => SCOPE_BLOCK,
        "device" => SCOPE_DEVICE,
        "system" => SCOPE_SYSTEM,
        _ => return None,
    })
}

fn parse_mem_order(s: &str) -> Option<u16> {
    Some(match s {
        "relaxed" => 0,
        "acquire" => 1,
        "release" => 2,
        "acq_rel" => 3,
        "seq_cst" => 4,
        _ => return None,
    })
}

fn parse_int_lit(s: &str) -> Result<i64, String> {
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16)
            .map(|u| u as i64)
            .map_err(|_| format!("invalid hex int `{}`", s))
    } else {
        s.parse::<i64>()
            .map_err(|_| format!("invalid int `{}`", s))
    }
}

fn parse_float_bits_lit(s: &str, ty: u16) -> Result<i64, String> {
    if !s.contains('.') {
        return parse_int_lit(s);
    }
    if ty == TY_F32 {
        s.parse::<f32>()
            .map(|v| v.to_bits() as i64)
            .map_err(|_| format!("invalid f32 `{}`", s))
    } else {
        s.parse::<f64>()
            .map(|v| v.to_bits() as i64)
            .map_err(|_| format!("invalid f64 `{}`", s))
    }
}

fn parse_hex_digit(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

fn unescape_data_bytes(s: &str) -> Result<Vec<u8>, String> {
    let bytes = s.as_bytes();
    let n = bytes.len();
    let mut out = Vec::with_capacity(n);
    let mut i = 0;
    while i < n {
        if bytes[i] == b'\\' && i + 1 < n {
            match bytes[i + 1] {
                b'n' => { out.push(b'\n'); i += 2; }
                b'r' => { out.push(b'\r'); i += 2; }
                b't' => { out.push(b'\t'); i += 2; }
                b'"' => { out.push(b'"'); i += 2; }
                b'\\' => { out.push(b'\\'); i += 2; }
                b'0' => { out.push(0); i += 2; }
                b'x' => {
                    if i + 3 >= n {
                        return Err("truncated \\xHH escape in data blob".to_string());
                    }
                    let hi = parse_hex_digit(bytes[i + 2])
                        .ok_or_else(|| "invalid \\xHH escape in data blob".to_string())?;
                    let lo = parse_hex_digit(bytes[i + 3])
                        .ok_or_else(|| "invalid \\xHH escape in data blob".to_string())?;
                    out.push((hi << 4) | lo);
                    i += 4;
                }
                other => { out.push(other); i += 2; }
            }
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    Ok(out)
}

#[inline]
fn tok_at<'a>(toks: &[Tok<'a>], pos: usize) -> Tok<'a> {
    toks.get(pos).copied().unwrap_or(Tok { kind: TokKind::Eof, text: "", line: 0 })
}

fn expect_tok<'a>(toks: &[Tok<'a>], pos: &mut usize, kind: TokKind, desc: &str) -> Result<Tok<'a>, String> {
    let t = tok_at(toks, *pos);
    if t.kind != kind {
        return Err(format!("kbc line {}: expected {}, found `{}`", t.line, desc, t.text));
    }
    *pos += 1;
    Ok(t)
}

fn resolve_reg(reg_map: &HashMap<&str, i32>, name: &str, line: u32) -> Result<i32, String> {
    reg_map
        .get(name)
        .copied()
        .ok_or_else(|| format!("kbc line {}: undefined SSA value `%{}`", line, name))
}

fn parse_reg_args_paren<'a>(
    toks: &[Tok<'a>],
    pos: &mut usize,
    f: &mut KbcFunc<'a>,
    reg_map: &HashMap<&'a str, i32>,
) -> Result<(i32, i32), String> {
    expect_tok(toks, pos, TokKind::LParen, "`(`")?;
    let mut vals = Vec::new();
    if tok_at(toks, *pos).kind != TokKind::RParen {
        loop {
            let rt = expect_tok(toks, pos, TokKind::Reg, "SSA value `%...`")?;
            vals.push(resolve_reg(reg_map, rt.text, rt.line)?);
            if tok_at(toks, *pos).kind == TokKind::Comma {
                *pos += 1;
            } else {
                break;
            }
        }
    }
    expect_tok(toks, pos, TokKind::RParen, "`)`")?;
    let start = f.push_args(&vals);
    Ok((start, vals.len() as i32))
}

fn parse_align_clause<'a>(toks: &[Tok<'a>], pos: &mut usize) -> Result<u16, String> {
    if tok_at(toks, *pos).kind != TokKind::Comma {
        return Ok(1);
    }
    *pos += 1;
    let kw = expect_tok(toks, pos, TokKind::Ident, "`align`")?;
    if kw.text != "align" {
        return Err(format!("kbc line {}: expected `align`, found `{}`", kw.line, kw.text));
    }
    let nt = expect_tok(toks, pos, TokKind::Int, "alignment integer")?;
    let al = parse_int_lit(nt.text)?;
    if !(1..=65535).contains(&al) {
        return Err(format!("kbc line {}: invalid alignment {}", nt.line, al));
    }
    Ok(al as u16)
}

/// Encode canonical KIR v0.1 text directly into Kova's `.kbc` v1 compact binary wire format.
/// Output bytes are 100% bit-for-bit identical to `kova/ir/binary.taut::encode_module(parse_module(src))`.
pub fn encode_kir_text_to_kbc(src: &str) -> Result<Vec<u8>, String> {
    let toks = tokenize(src)?;
    let mut pos = 0usize;
    let mut mod_name = "main";

    if tok_at(&toks, pos).kind == TokKind::Ident && tok_at(&toks, pos).text == "module" {
        pos += 1;
        let st = expect_tok(&toks, &mut pos, TokKind::Str, "module name string")?;
        mod_name = st.text;
    }

    let mut funcs: Vec<KbcFunc<'_>> = Vec::new();
    let mut fn_index: HashMap<&str, usize> = HashMap::new();
    let mut data_blobs: Vec<KbcDataBlob<'_>> = Vec::new();
    let mut data_index: HashMap<&str, usize> = HashMap::new();
    let mut call_fixups: Vec<(usize, usize, &str)> = Vec::new();
    let mut data_fixups: Vec<(usize, usize, &str)> = Vec::new();

    while tok_at(&toks, pos).kind != TokKind::Eof {
        let mut sym_flags = 0u32;
        let mut sec_name: &str = "";
        let mut is_extern = false;
        while tok_at(&toks, pos).kind == TokKind::Ident {
            match tok_at(&toks, pos).text {
                "local" => {
                    sym_flags |= SYM_LINK_LOCAL;
                    pos += 1;
                }
                "weak" => {
                    sym_flags |= SYM_LINK_WEAK;
                    pos += 1;
                }
                "hidden" => {
                    sym_flags |= SYM_VIS_HIDDEN;
                    pos += 1;
                }
                "common" => {
                    sym_flags |= SYM_LINK_COMMON;
                    pos += 1;
                }
                "naked" => {
                    sym_flags |= SYM_NAKED;
                    pos += 1;
                }
                "used" => {
                    sym_flags |= SYM_USED;
                    pos += 1;
                }
                "section" => {
                    pos += 1;
                    let st = expect_tok(&toks, &mut pos, TokKind::Str, "section name string")?;
                    sec_name = st.text;
                }
                "extern" => {
                    is_extern = true;
                    pos += 1;
                }
                _ => break,
            }
        }
        let cur = tok_at(&toks, pos);
        if cur.kind == TokKind::Ident
            && matches!(
                cur.text,
                "data" | "data.used" | "data.mut" | "data.mut.used" | "tls" | "tls.used"
            )
        {
            let kind = match cur.text {
                "data.mut" | "data.mut.used" => 1u8,
                "tls" | "tls.used" => 3u8,
                _ => 0u8,
            };
            if matches!(cur.text, "data.used" | "data.mut.used" | "tls.used") {
                sym_flags |= SYM_USED;
            }
            pos += 1;
            if tok_at(&toks, pos).kind == TokKind::Ident && tok_at(&toks, pos).text == "section" {
                pos += 1;
                let st = expect_tok(&toks, &mut pos, TokKind::Str, "section name string")?;
                sec_name = st.text;
            }
            let dname = expect_tok(&toks, &mut pos, TokKind::Global, "data blob `@name`")?;
            expect_tok(&toks, &mut pos, TokKind::Eq, "`=`")?;
            let dstr = expect_tok(&toks, &mut pos, TokKind::Str, "data string literal")?;
            let dbytes = unescape_data_bytes(dstr.text)?;
            let dalign = parse_align_clause(&toks, &mut pos)?;
            let mut relocs: Vec<(u32, &str, i64)> = Vec::new();
            while tok_at(&toks, pos).kind == TokKind::Comma
                && tok_at(&toks, pos + 1).kind == TokKind::Ident
                && tok_at(&toks, pos + 1).text == "reloc"
            {
                pos += 2;
                let ot = expect_tok(&toks, &mut pos, TokKind::Int, "reloc byte offset")?;
                let roff = parse_int_lit(ot.text)? as u32;
                let st = expect_tok(&toks, &mut pos, TokKind::Global, "reloc target `@sym`")?;
                relocs.push((roff, st.text, 0));
            }
            let idx = data_blobs.len();
            data_index.entry(dname.text).or_insert(idx);
            data_blobs.push(KbcDataBlob {
                name: dname.text,
                kind,
                align: dalign,
                sym_flags,
                section_name: sec_name,
                bytes: dbytes,
                bss_size: 0,
                relocs,
            });
            continue;
        }
        if cur.kind == TokKind::Ident && matches!(cur.text, "bss" | "bss.used") {
            if cur.text == "bss.used" {
                sym_flags |= SYM_USED;
            }
            pos += 1;
            if tok_at(&toks, pos).kind == TokKind::Ident && tok_at(&toks, pos).text == "section" {
                pos += 1;
                let st = expect_tok(&toks, &mut pos, TokKind::Str, "section name string")?;
                sec_name = st.text;
            }
            let dname = expect_tok(&toks, &mut pos, TokKind::Global, "bss blob `@name`")?;
            expect_tok(&toks, &mut pos, TokKind::Eq, "`=`")?;
            let sz_tok = expect_tok(&toks, &mut pos, TokKind::Int, "bss byte size")?;
            let bsz = parse_int_lit(sz_tok.text)?;
            let dalign = parse_align_clause(&toks, &mut pos)?;
            let idx = data_blobs.len();
            data_index.entry(dname.text).or_insert(idx);
            data_blobs.push(KbcDataBlob {
                name: dname.text,
                kind: 2,
                align: dalign,
                sym_flags,
                section_name: sec_name,
                bytes: Vec::new(),
                bss_size: bsz as u32,
                relocs: Vec::new(),
            });
            continue;
        }

        let fn_kw = expect_tok(&toks, &mut pos, TokKind::Ident, "`fn`")?;
        let fn_parts: Vec<&str> = fn_kw.text.split('.').collect();
        if fn_parts.first().copied() != Some("fn") {
            return Err(format!("kbc line {}: expected `fn`, found `{}`", fn_kw.line, fn_kw.text));
        }
        for &part in &fn_parts[1..] {
            match part {
                "naked" => sym_flags |= SYM_NAKED,
                "used" => sym_flags |= SYM_USED,
                other => {
                    return Err(format!("kbc line {}: unknown fn modifier `.{}`", fn_kw.line, other));
                }
            }
        }
        if tok_at(&toks, pos).kind == TokKind::Ident && tok_at(&toks, pos).text == "section" {
            pos += 1;
            let st = expect_tok(&toks, &mut pos, TokKind::Str, "section name string")?;
            sec_name = st.text;
        }
        let fn_name_tok = expect_tok(&toks, &mut pos, TokKind::Global, "function name `@...`")?;

        expect_tok(&toks, &mut pos, TokKind::LParen, "`(`")?;
        let mut param_tys = Vec::new();
        if tok_at(&toks, pos).kind != TokKind::RParen {
            loop {
                let tt = expect_tok(&toks, &mut pos, TokKind::Ident, "parameter type")?;
                let ty = parse_type_name(tt.text)
                    .ok_or_else(|| format!("kbc line {}: unknown type `{}`", tt.line, tt.text))?;
                param_tys.push(ty);
                if tok_at(&toks, pos).kind == TokKind::Reg {
                    pos += 1;
                }
                if tok_at(&toks, pos).kind == TokKind::Comma {
                    pos += 1;
                } else {
                    break;
                }
            }
        }
        expect_tok(&toks, &mut pos, TokKind::RParen, "`)`")?;

        let mut ret_tys = Vec::new();
        if tok_at(&toks, pos).kind == TokKind::Arrow {
            pos += 1;
            if tok_at(&toks, pos).kind == TokKind::LParen {
                pos += 1;
                if tok_at(&toks, pos).kind != TokKind::RParen {
                    loop {
                        let rt = expect_tok(&toks, &mut pos, TokKind::Ident, "return type")?;
                        let ty = parse_type_name(rt.text)
                            .ok_or_else(|| format!("kbc line {}: unknown return type `{}`", rt.line, rt.text))?;
                        if ty != TY_VOID {
                            ret_tys.push(ty);
                        }
                        if tok_at(&toks, pos).kind == TokKind::Comma {
                            pos += 1;
                        } else {
                            break;
                        }
                    }
                }
                expect_tok(&toks, &mut pos, TokKind::RParen, "`)`")?;
            } else {
                let rt = expect_tok(&toks, &mut pos, TokKind::Ident, "return type")?;
                let ty = parse_type_name(rt.text)
                    .ok_or_else(|| format!("kbc line {}: unknown return type `{}`", rt.line, rt.text))?;
                if ty != TY_VOID {
                    ret_tys.push(ty);
                }
            }
        }

        let mut cc = CC_FAST;
        if tok_at(&toks, pos).kind == TokKind::Ident && tok_at(&toks, pos).text == "cc" {
            pos += 1;
            expect_tok(&toks, &mut pos, TokKind::LParen, "`(`")?;
            let cct = expect_tok(&toks, &mut pos, TokKind::Ident, "calling convention name")?;
            cc = parse_cc_name(cct.text)
                .ok_or_else(|| format!("kbc line {}: unknown cc `{}`", cct.line, cct.text))?;
            expect_tok(&toks, &mut pos, TokKind::RParen, "`)`")?;
        }

        if tok_at(&toks, pos).kind == TokKind::Ident && tok_at(&toks, pos).text == "preserve" {
            pos += 1;
            expect_tok(&toks, &mut pos, TokKind::LParen, "`(`")?;
            let pt = expect_tok(&toks, &mut pos, TokKind::Ident, "`most` or `all`")?;
            match pt.text {
                "most" => sym_flags |= SYM_PRESERVE_MOST,
                "all" => sym_flags |= SYM_PRESERVE_ALL,
                other => {
                    return Err(format!(
                        "kbc line {}: unknown preserve mode `{}`",
                        pt.line, other
                    ));
                }
            }
            expect_tok(&toks, &mut pos, TokKind::RParen, "`)`")?;
        }

        if is_extern {
            let fi = funcs.len();
            fn_index.entry(fn_name_tok.text).or_insert(fi);
            funcs.push(KbcFunc::new(
                fn_name_tok.text,
                cc,
                sym_flags,
                sec_name,
                true,
                param_tys,
                ret_tys,
            ));
            continue;
        }

        expect_tok(&toks, &mut pos, TokKind::LBrace, "`{`")?;
        let fn_idx = funcs.len();
        let mut f = KbcFunc::new(
            fn_name_tok.text,
            cc,
            sym_flags,
            sec_name,
            false,
            param_tys,
            ret_tys,
        );
        let mut reg_map: HashMap<&str, i32> = HashMap::new();
        let mut blk_map: HashMap<&str, usize> = HashMap::new();
        // (inst_idx, is_br_pool, pool_pos, blk_name, line)
        let mut blk_fixups: Vec<(usize, bool, usize, &str, u32)> = Vec::new();

        while tok_at(&toks, pos).kind != TokKind::RBrace && tok_at(&toks, pos).kind != TokKind::Eof {
            let lbl = expect_tok(&toks, &mut pos, TokKind::Ident, "basic block label")?;
            let mut b_param_tys = Vec::new();
            let mut b_param_flags = Vec::new();
            let mut b_param_names = Vec::new();
            if tok_at(&toks, pos).kind == TokKind::LParen {
                pos += 1;
                if tok_at(&toks, pos).kind != TokKind::RParen {
                    loop {
                        let mut pflag = 0u16;
                        if tok_at(&toks, pos).kind == TokKind::Ident && tok_at(&toks, pos).text == "noalias" {
                            pflag = FLAG_NOALIAS;
                            pos += 1;
                        }
                        let ptt = expect_tok(&toks, &mut pos, TokKind::Ident, "block param type")?;
                        let pty = parse_type_name(ptt.text)
                            .ok_or_else(|| format!("kbc line {}: unknown block param type `{}`", ptt.line, ptt.text))?;
                        let pnt = expect_tok(&toks, &mut pos, TokKind::Reg, "block param `%name`")?;
                        b_param_tys.push(pty);
                        b_param_flags.push(pflag);
                        b_param_names.push(pnt.text);
                        if tok_at(&toks, pos).kind == TokKind::Comma {
                            pos += 1;
                        } else {
                            break;
                        }
                    }
                }
                expect_tok(&toks, &mut pos, TokKind::RParen, "`)`")?;
            }
            expect_tok(&toks, &mut pos, TokKind::Colon, "`:`")?;

            let first_val = f.insts.len() as i32;
            let bid = f.add_block(&b_param_tys, &b_param_flags);
            blk_map.insert(lbl.text, bid);
            for (pi, &pname) in b_param_names.iter().enumerate() {
                reg_map.insert(pname, first_val + pi as i32);
            }

            while tok_at(&toks, pos).kind != TokKind::RBrace && tok_at(&toks, pos).kind != TokKind::Eof {
                let t0 = tok_at(&toks, pos);
                let t1 = tok_at(&toks, pos + 1);
                if t0.kind == TokKind::Ident && matches!(t1.kind, TokKind::Colon | TokKind::LParen) {
                    break;
                }

                let mut dst_name: Option<&str> = None;
                if t0.kind == TokKind::Reg {
                    dst_name = Some(t0.text);
                    pos += 1;
                    expect_tok(&toks, &mut pos, TokKind::Eq, "`=`")?;
                }

                let op_tok = expect_tok(&toks, &mut pos, TokKind::Ident, "instruction mnemonic")?;
                let parts: Vec<&str> = op_tok.text.split('.').collect();
                let head = parts[0];
                let nparts = parts.len();
                // DWARF v5 debug variable binding metadata (zero KIR instruction emitted!):
                //   `dbg.var "<name>" <ty> %val [param|local] [line <N>]`
                if head == "dbg" && nparts == 2 && parts[1] == "var" {
                    let nt = tok_at(&toks, pos);
                    if !matches!(nt.kind, TokKind::Str | TokKind::Ident) {
                        return Err(format!(
                            "kbc line {}: expected debug variable name string or ident",
                            nt.line
                        ));
                    }
                    pos += 1;
                    if tok_at(&toks, pos).kind == TokKind::Comma {
                        pos += 1;
                    }
                    let tt = expect_tok(&toks, &mut pos, TokKind::Ident, "dbg.var type")?;
                    let dty = parse_type_name(tt.text).ok_or_else(|| {
                        format!("kbc line {}: unknown dbg.var type `{}`", tt.line, tt.text)
                    })?;
                    if tok_at(&toks, pos).kind == TokKind::Comma {
                        pos += 1;
                    }
                    let vt = expect_tok(&toks, &mut pos, TokKind::Reg, "dbg.var value `%v`")?;
                    let vv = resolve_reg(&reg_map, vt.text, vt.line)?;
                    let mut is_param = false;
                    let mut dline = op_tok.line;
                    while matches!(tok_at(&toks, pos).kind, TokKind::Comma | TokKind::Ident) {
                        if tok_at(&toks, pos).kind == TokKind::Comma {
                            pos += 1;
                            continue;
                        }
                        match tok_at(&toks, pos).text {
                            "param" => {
                                is_param = true;
                                pos += 1;
                            }
                            "local" => {
                                is_param = false;
                                pos += 1;
                            }
                            "line" => {
                                pos += 1;
                                let lt =
                                    expect_tok(&toks, &mut pos, TokKind::Int, "dbg.var line number")?;
                                dline = parse_int_lit(lt.text)? as u32;
                            }
                            _ => break,
                        }
                    }
                    f.dbg_vars.push(KbcDbgVar {
                        name: nt.text,
                        ty: dty,
                        val_id: vv,
                        is_param,
                        line: dline,
                    });
                    continue;
                }
                let vid: usize;

                match head {
                    "const" => {
                        if nparts != 2 { return Err(format!("kbc line {}: expected const.<ty>", op_tok.line)); }
                        let ty = parse_type_name(parts[1]).ok_or_else(|| format!("kbc line {}: unknown const ty", op_tok.line))?;
                        let vt = expect_tok(&toks, &mut pos, TokKind::Int, "constant literal")?;
                        if matches!(ty, TY_F16 | TY_BF16 | TY_F32 | TY_F64) {
                            let fbits = parse_float_bits_lit(vt.text, ty)?;
                            let cidx = f.add_const(fbits);
                            vid = f.emit(make_inst(OP_CONST_FLOAT, 0, ty, 0, cidx, 0));
                        } else {
                            let cval = parse_int_lit(vt.text)?;
                            let cidx = f.add_const(cval);
                            vid = f.emit(make_inst(OP_CONST_INT, 0, ty, 0, cidx, 0));
                        }
                    }
                    "sym_addr" => {
                        if nparts != 2 { return Err(format!("kbc line {}: expected sym_addr.<ptr>", op_tok.line)); }
                        let ty = parse_type_name(parts[1]).ok_or_else(|| format!("kbc line {}: unknown sym_addr ty", op_tok.line))?;
                        let sym = expect_tok(&toks, &mut pos, TokKind::Global, "symbol `@name`")?;
                        vid = f.emit(make_inst(OP_SYM_ADDR, 0, ty, 0, 0, 0));
                        data_fixups.push((fn_idx, vid, sym.text));
                    }
                    "fneg" => {
                        if nparts != 2 { return Err(format!("kbc line {}: expected fneg.<ty>", op_tok.line)); }
                        let ty = parse_type_name(parts[1]).ok_or_else(|| format!("kbc line {}: unknown fneg ty", op_tok.line))?;
                        let r0 = expect_tok(&toks, &mut pos, TokKind::Reg, "operand")?;
                        let v0 = resolve_reg(&reg_map, r0.text, r0.line)?;
                        vid = f.emit(make_inst(OP_FNEG, 0, ty, 0, v0, 0));
                    }
                    "fcmp" => {
                        if !(2..=3).contains(&nparts) { return Err(format!("kbc line {}: expected fcmp.<pred>", op_tok.line)); }
                        let pred = parse_fcmp_pred(parts[1]).ok_or_else(|| format!("kbc line {}: unknown fcmp pred", op_tok.line))?;
                        let ty = if nparts == 3 {
                            parse_type_name(parts[2]).ok_or_else(|| format!("kbc line {}: unknown fcmp ty", op_tok.line))?
                        } else { TY_I1 };
                        let r0 = expect_tok(&toks, &mut pos, TokKind::Reg, "lhs")?;
                        expect_tok(&toks, &mut pos, TokKind::Comma, "`,`")?;
                        let r1 = expect_tok(&toks, &mut pos, TokKind::Reg, "rhs")?;
                        let v0 = resolve_reg(&reg_map, r0.text, r0.line)?;
                        let v1 = resolve_reg(&reg_map, r1.text, r1.line)?;
                        vid = f.emit(make_inst(OP_FCMP, 0, ty, pred, v0, v1));
                    }
                    "sitofp" | "uitofp" | "fptosi" | "fptoui" | "fext" | "ftrunc" | "bitcast" => {
                        if nparts != 2 { return Err(format!("kbc line {}: expected {}.<ty>", op_tok.line, head)); }
                        let ty = parse_type_name(parts[1]).ok_or_else(|| format!("kbc line {}: unknown cast ty", op_tok.line))?;
                        let r0 = expect_tok(&toks, &mut pos, TokKind::Reg, "operand")?;
                        let v0 = resolve_reg(&reg_map, r0.text, r0.line)?;
                        let cop = match head {
                            "sitofp" => OP_SITOFP,
                            "uitofp" => OP_UITOFP,
                            "fptosi" => OP_FPTOSI,
                            "fptoui" => OP_FPTOUI,
                            "fext" => OP_FEXT,
                            "ftrunc" => OP_FTRUNC,
                            _ => OP_BITCAST,
                        };
                        vid = f.emit(make_inst(cop, 0, ty, 0, v0, 0));
                    }
                    "v128" => {
                        if nparts != 3 { return Err(format!("kbc line {}: expected v128.<op>.<ty>", op_tok.line)); }
                        let (sub, lane_ty) = (parts[1], parts[2]);
                        if sub == "splat" && lane_ty == "i32" {
                            let r0 = expect_tok(&toks, &mut pos, TokKind::Reg, "scalar")?;
                            let v0 = resolve_reg(&reg_map, r0.text, r0.line)?;
                            vid = f.emit(make_inst(OP_V128_SPLAT_I32, 0, TY_V128, 0, v0, 0));
                        } else if matches!(sub, "add" | "mul") && matches!(lane_ty, "i32" | "f32") {
                            let r0 = expect_tok(&toks, &mut pos, TokKind::Reg, "lhs")?;
                            expect_tok(&toks, &mut pos, TokKind::Comma, "`,`")?;
                            let r1 = expect_tok(&toks, &mut pos, TokKind::Reg, "rhs")?;
                            let v0 = resolve_reg(&reg_map, r0.text, r0.line)?;
                            let v1 = resolve_reg(&reg_map, r1.text, r1.line)?;
                            let vop = if sub == "mul" { OP_V128_MUL_I32 } else if lane_ty == "f32" { OP_V128_ADD_F32 } else { OP_V128_ADD_I32 };
                            vid = f.emit(make_inst(vop, 0, TY_V128, 0, v0, v1));
                        } else if sub == "extract" && lane_ty == "i32" {
                            let r0 = expect_tok(&toks, &mut pos, TokKind::Reg, "v128")?;
                            expect_tok(&toks, &mut pos, TokKind::Comma, "`,`")?;
                            let lt = expect_tok(&toks, &mut pos, TokKind::Int, "lane")?;
                            let lane = parse_int_lit(lt.text)?;
                            let v0 = resolve_reg(&reg_map, r0.text, r0.line)?;
                            vid = f.emit(make_inst(OP_V128_EXTRACT_I32, 0, TY_I32, lane as u16, v0, 0));
                        } else {
                            return Err(format!("kbc line {}: unknown v128 op `{}`", op_tok.line, op_tok.text));
                        }
                    }
                    "poison" => {
                        if nparts != 2 { return Err(format!("kbc line {}: expected poison.<ty>", op_tok.line)); }
                        let ty = parse_type_name(parts[1]).ok_or_else(|| format!("kbc line {}: unknown poison ty", op_tok.line))?;
                        vid = f.emit(make_inst(OP_POISON, 0, ty, 0, 0, 0));
                    }
                    "freeze" => {
                        if nparts != 2 { return Err(format!("kbc line {}: expected freeze.<ty>", op_tok.line)); }
                        let ty = parse_type_name(parts[1]).ok_or_else(|| format!("kbc line {}: unknown freeze ty", op_tok.line))?;
                        let r0 = expect_tok(&toks, &mut pos, TokKind::Reg, "operand")?;
                        let v0 = resolve_reg(&reg_map, r0.text, r0.line)?;
                        vid = f.emit(make_inst(OP_FREEZE, 0, ty, 0, v0, 0));
                    }
                    "neg" => {
                        if nparts < 2 { return Err(format!("kbc line {}: expected neg.<ty>", op_tok.line)); }
                        let flags = parse_flags_slice(&parts[1..nparts - 1], op_tok.line)?;
                        let ty = parse_type_name(parts[nparts - 1]).ok_or_else(|| format!("kbc line {}: unknown neg ty", op_tok.line))?;
                        let r0 = expect_tok(&toks, &mut pos, TokKind::Reg, "operand")?;
                        let v0 = resolve_reg(&reg_map, r0.text, r0.line)?;
                        vid = f.emit(make_inst(OP_NEG, flags, ty, 0, v0, 0));
                    }
                    "icmp" => {
                        if !(2..=3).contains(&nparts) { return Err(format!("kbc line {}: expected icmp.<pred>", op_tok.line)); }
                        let pred = parse_icmp_pred(parts[1]).ok_or_else(|| format!("kbc line {}: unknown icmp pred", op_tok.line))?;
                        let ty = if nparts == 3 {
                            parse_type_name(parts[2]).ok_or_else(|| format!("kbc line {}: unknown icmp ty", op_tok.line))?
                        } else { TY_I1 };
                        let r0 = expect_tok(&toks, &mut pos, TokKind::Reg, "lhs")?;
                        expect_tok(&toks, &mut pos, TokKind::Comma, "`,`")?;
                        let r1 = expect_tok(&toks, &mut pos, TokKind::Reg, "rhs")?;
                        let v0 = resolve_reg(&reg_map, r0.text, r0.line)?;
                        let v1 = resolve_reg(&reg_map, r1.text, r1.line)?;
                        vid = f.emit(make_inst(OP_ICMP, 0, ty, pred, v0, v1));
                    }
                    "select" => {
                        if nparts != 2 { return Err(format!("kbc line {}: expected select.<ty>", op_tok.line)); }
                        let ty = parse_type_name(parts[1]).ok_or_else(|| format!("kbc line {}: unknown select ty", op_tok.line))?;
                        let rc = expect_tok(&toks, &mut pos, TokKind::Reg, "cond")?;
                        expect_tok(&toks, &mut pos, TokKind::Comma, "`,`")?;
                        let rt = expect_tok(&toks, &mut pos, TokKind::Reg, "tval")?;
                        expect_tok(&toks, &mut pos, TokKind::Comma, "`,`")?;
                        let rf = expect_tok(&toks, &mut pos, TokKind::Reg, "fval")?;
                        let vc = resolve_reg(&reg_map, rc.text, rc.line)?;
                        let vt = resolve_reg(&reg_map, rt.text, rt.line)?;
                        let vf = resolve_reg(&reg_map, rf.text, rf.line)?;
                        let ps = f.push_args(&[vc, vt, vf]);
                        vid = f.emit(make_inst(OP_SELECT, 0, ty, 0, ps, 3));
                    }
                    "zext" | "sext" | "trunc" => {
                        if nparts != 2 { return Err(format!("kbc line {}: expected {}.<ty>", op_tok.line, head)); }
                        let ty = parse_type_name(parts[1]).ok_or_else(|| format!("kbc line {}: unknown cast ty", op_tok.line))?;
                        let r0 = expect_tok(&toks, &mut pos, TokKind::Reg, "operand")?;
                        let v0 = resolve_reg(&reg_map, r0.text, r0.line)?;
                        let cop = match head { "zext" => OP_ZEXT, "sext" => OP_SEXT, _ => OP_TRUNC };
                        vid = f.emit(make_inst(cop, 0, ty, 0, v0, 0));
                    }
                    "stack_slot" => {
                        if nparts < 2 { return Err(format!("kbc line {}: expected stack_slot.<ptr>", op_tok.line)); }
                        let flags = parse_flags_slice(&parts[1..nparts - 1], op_tok.line)?;
                        let ty = parse_type_name(parts[nparts - 1]).ok_or_else(|| format!("kbc line {}: unknown slot ty", op_tok.line))?;
                        let szt = expect_tok(&toks, &mut pos, TokKind::Int, "byte size")?;
                        let sz = parse_int_lit(szt.text)? as i32;
                        let al = parse_align_clause(&toks, &mut pos)? as i32;
                        vid = f.emit(make_inst(OP_STACK_SLOT, flags, ty, 0, sz, al));
                    }
                    "ptr_add" => {
                        if nparts != 2 { return Err(format!("kbc line {}: expected ptr_add.<ptr>", op_tok.line)); }
                        let ty = parse_type_name(parts[1]).ok_or_else(|| format!("kbc line {}: unknown ptr_add ty", op_tok.line))?;
                        let r0 = expect_tok(&toks, &mut pos, TokKind::Reg, "base")?;
                        expect_tok(&toks, &mut pos, TokKind::Comma, "`,`")?;
                        let r1 = expect_tok(&toks, &mut pos, TokKind::Reg, "off")?;
                        let v0 = resolve_reg(&reg_map, r0.text, r0.line)?;
                        let v1 = resolve_reg(&reg_map, r1.text, r1.line)?;
                        vid = f.emit(make_inst(OP_PTR_ADD, 0, ty, 0, v0, v1));
                    }
                    "load" => {
                        if nparts < 2 { return Err(format!("kbc line {}: expected load.<ty>", op_tok.line)); }
                        let flags = parse_flags_slice(&parts[1..nparts - 1], op_tok.line)?;
                        let ty = parse_type_name(parts[nparts - 1]).ok_or_else(|| format!("kbc line {}: unknown load ty", op_tok.line))?;
                        let r0 = expect_tok(&toks, &mut pos, TokKind::Reg, "ptr")?;
                        let v0 = resolve_reg(&reg_map, r0.text, r0.line)?;
                        let al = parse_align_clause(&toks, &mut pos)?;
                        vid = f.emit(make_inst(OP_LOAD, flags, ty, al, v0, 0));
                    }
                    "store" => {
                        let flags = parse_flags_slice(&parts[1..], op_tok.line)?;
                        let r0 = expect_tok(&toks, &mut pos, TokKind::Reg, "ptr")?;
                        expect_tok(&toks, &mut pos, TokKind::Comma, "`,`")?;
                        let r1 = expect_tok(&toks, &mut pos, TokKind::Reg, "val")?;
                        let v0 = resolve_reg(&reg_map, r0.text, r0.line)?;
                        let v1 = resolve_reg(&reg_map, r1.text, r1.line)?;
                        let al = parse_align_clause(&toks, &mut pos)?;
                        vid = f.emit(make_inst(OP_STORE, flags, TY_VOID, al, v0, v1));
                    }
                    "barrier" => {
                        let sc = if nparts == 2 {
                            parse_scope_name(parts[1]).ok_or_else(|| format!("kbc line {}: unknown barrier scope", op_tok.line))?
                        } else { SCOPE_BLOCK };
                        vid = f.emit(make_inst(OP_BARRIER, 0, TY_VOID, sc, 0, 0));
                    }
                    "call" => {
                        let mut cflags: u16 = 0;
                        let mut ty = TY_VOID;
                        if nparts >= 2 {
                            if let Some(last_ty) = parse_type_name(parts[nparts - 1]) {
                                ty = last_ty;
                                if nparts > 2 {
                                    cflags = parse_flags_slice(&parts[1..nparts - 1], op_tok.line)?;
                                }
                            } else {
                                cflags = parse_flags_slice(&parts[1..], op_tok.line)?;
                            }
                        }
                        let ct = expect_tok(&toks, &mut pos, TokKind::Global, "callee `@name`")?;
                        let (a_st, a_cnt) = parse_reg_args_paren(&toks, &mut pos, &mut f, &reg_map)?;
                        vid = f.emit(make_inst(OP_CALL, cflags, ty, 0, a_st, a_cnt));
                        call_fixups.push((fn_idx, vid, ct.text));
                    }
                    "ret_val" => {
                        if nparts != 2 { return Err(format!("kbc line {}: expected ret_val.<ty>", op_tok.line)); }
                        let ty = parse_type_name(parts[1]).ok_or_else(|| format!("kbc line {}: unknown ret_val ty", op_tok.line))?;
                        let r0 = expect_tok(&toks, &mut pos, TokKind::Reg, "call inst")?;
                        expect_tok(&toks, &mut pos, TokKind::Comma, "`,`")?;
                        let kt = expect_tok(&toks, &mut pos, TokKind::Int, "tuple idx")?;
                        let kidx = parse_int_lit(kt.text)? as u16;
                        let v0 = resolve_reg(&reg_map, r0.text, r0.line)?;
                        vid = f.emit(make_inst(OP_RET_VAL, 0, ty, kidx, v0, 0));
                    }
                    "jmp" => {
                        let bt = expect_tok(&toks, &mut pos, TokKind::Ident, "target block")?;
                        let (a_st, a_cnt) = if tok_at(&toks, pos).kind == TokKind::LParen {
                            parse_reg_args_paren(&toks, &mut pos, &mut f, &reg_map)?
                        } else { (0, 0) };
                        vid = f.emit(make_inst(OP_JMP, 0, TY_VOID, 0, a_st, a_cnt));
                        blk_fixups.push((vid, false, 0, bt.text, bt.line));
                    }
                    "br" => {
                        let flags = parse_flags_slice(&parts[1..], op_tok.line)?;
                        let rc = expect_tok(&toks, &mut pos, TokKind::Reg, "cond")?;
                        let vc = resolve_reg(&reg_map, rc.text, rc.line)?;
                        expect_tok(&toks, &mut pos, TokKind::Comma, "`,`")?;
                        let tb_tok = expect_tok(&toks, &mut pos, TokKind::Ident, "then block")?;
                        let (t_st, t_cnt) = if tok_at(&toks, pos).kind == TokKind::LParen {
                            parse_reg_args_paren(&toks, &mut pos, &mut f, &reg_map)?
                        } else { (0, 0) };
                        expect_tok(&toks, &mut pos, TokKind::Comma, "`,`")?;
                        let fb_tok = expect_tok(&toks, &mut pos, TokKind::Ident, "else block")?;
                        let (f_st, f_cnt) = if tok_at(&toks, pos).kind == TokKind::LParen {
                            parse_reg_args_paren(&toks, &mut pos, &mut f, &reg_map)?
                        } else { (0, 0) };
                        let desc_pos = f.push_args(&[0, t_st, t_cnt, 0, f_st, f_cnt]);
                        vid = f.emit(make_inst(OP_BR, flags, TY_VOID, 0, vc, desc_pos));
                        blk_fixups.push((vid, true, desc_pos as usize, tb_tok.text, tb_tok.line));
                        blk_fixups.push((vid, true, (desc_pos + 3) as usize, fb_tok.text, fb_tok.line));
                    }
                    "call_indirect" => {
                        if nparts < 2 { return Err(format!("kbc line {}: expected call_indirect.<ty>", op_tok.line)); }
                        let ty = parse_type_name(parts[1]).ok_or_else(|| format!("kbc line {}: unknown call_indirect ty", op_tok.line))?;
                        let fn_tok = expect_tok(&toks, &mut pos, TokKind::Reg, "fn ptr")?;
                        let vfp = resolve_reg(&reg_map, fn_tok.text, fn_tok.line)?;
                        let (a_st, a_cnt) = parse_reg_args_paren(&toks, &mut pos, &mut f, &reg_map)?;
                        vid = f.emit(make_inst(OP_CALL_INDIRECT, 0, ty, a_cnt as u16, vfp, a_st));
                    }
                    "atomic_load" => {
                        if nparts < 3 { return Err(format!("kbc line {}: expected atomic_load.<ord>.<ty>", op_tok.line)); }
                        let ord = parse_mem_order(parts[1]).ok_or_else(|| format!("kbc line {}: unknown ord", op_tok.line))?;
                        let ty = parse_type_name(parts[2]).ok_or_else(|| format!("kbc line {}: unknown ty", op_tok.line))?;
                        let rp = expect_tok(&toks, &mut pos, TokKind::Reg, "ptr")?;
                        let vp = resolve_reg(&reg_map, rp.text, rp.line)?;
                        vid = f.emit(make_inst(OP_ATOMIC_LOAD, 0, ty, ord, vp, 0));
                    }
                    "atomic_store" => {
                        if nparts < 3 { return Err(format!("kbc line {}: expected atomic_store.<ord>.<ty>", op_tok.line)); }
                        let ord = parse_mem_order(parts[1]).ok_or_else(|| format!("kbc line {}: unknown ord", op_tok.line))?;
                        let _ty = parse_type_name(parts[2]).ok_or_else(|| format!("kbc line {}: unknown ty", op_tok.line))?;
                        let rp = expect_tok(&toks, &mut pos, TokKind::Reg, "ptr")?;
                        expect_tok(&toks, &mut pos, TokKind::Comma, "`,`")?;
                        let rv = expect_tok(&toks, &mut pos, TokKind::Reg, "val")?;
                        let vp = resolve_reg(&reg_map, rp.text, rp.line)?;
                        let vv = resolve_reg(&reg_map, rv.text, rv.line)?;
                        vid = f.emit(make_inst(OP_ATOMIC_STORE, 0, TY_VOID, ord, vp, vv));
                    }
                    "atomic_add" => {
                        if nparts < 3 { return Err(format!("kbc line {}: expected atomic_add.<ord>.<ty>", op_tok.line)); }
                        let ord = parse_mem_order(parts[1]).ok_or_else(|| format!("kbc line {}: unknown ord", op_tok.line))?;
                        let ty = parse_type_name(parts[2]).ok_or_else(|| format!("kbc line {}: unknown ty", op_tok.line))?;
                        let rp = expect_tok(&toks, &mut pos, TokKind::Reg, "ptr")?;
                        expect_tok(&toks, &mut pos, TokKind::Comma, "`,`")?;
                        let rv = expect_tok(&toks, &mut pos, TokKind::Reg, "delta")?;
                        let vp = resolve_reg(&reg_map, rp.text, rp.line)?;
                        let vv = resolve_reg(&reg_map, rv.text, rv.line)?;
                        vid = f.emit(make_inst(OP_ATOMIC_ADD, 0, ty, ord, vp, vv));
                    }
                    "atomic_cas" => {
                        if nparts < 3 { return Err(format!("kbc line {}: expected atomic_cas.<ord>.<ty>", op_tok.line)); }
                        let ord = parse_mem_order(parts[1]).ok_or_else(|| format!("kbc line {}: unknown ord", op_tok.line))?;
                        let ty = parse_type_name(parts[2]).ok_or_else(|| format!("kbc line {}: unknown ty", op_tok.line))?;
                        let rp = expect_tok(&toks, &mut pos, TokKind::Reg, "ptr")?;
                        expect_tok(&toks, &mut pos, TokKind::Comma, "`,`")?;
                        let re = expect_tok(&toks, &mut pos, TokKind::Reg, "expected")?;
                        expect_tok(&toks, &mut pos, TokKind::Comma, "`,`")?;
                        let rd = expect_tok(&toks, &mut pos, TokKind::Reg, "desired")?;
                        let vp = resolve_reg(&reg_map, rp.text, rp.line)?;
                        let ve = resolve_reg(&reg_map, re.text, re.line)?;
                        let vd = resolve_reg(&reg_map, rd.text, rd.line)?;
                        let pstart = f.push_args(&[ve, vd]);
                        vid = f.emit(make_inst(OP_ATOMIC_CAS, 0, ty, ord, vp, pstart));
                    }
                    "switch" => {
                        let rs = expect_tok(&toks, &mut pos, TokKind::Reg, "scrutinee")?;
                        let vs = resolve_reg(&reg_map, rs.text, rs.line)?;
                        expect_tok(&toks, &mut pos, TokKind::Comma, "`,`")?;
                        let def_tok = expect_tok(&toks, &mut pos, TokKind::Ident, "default block")?;
                        if tok_at(&toks, pos).kind == TokKind::LParen {
                            expect_tok(&toks, &mut pos, TokKind::LParen, "`(`")?;
                            expect_tok(&toks, &mut pos, TokKind::RParen, "`)`")?;
                        }
                        expect_tok(&toks, &mut pos, TokKind::Comma, "`,`")?;
                        expect_tok(&toks, &mut pos, TokKind::LBrack, "`[`")?;
                        let mut pool_items = vec![0i32];
                        let mut case_blks: Vec<Tok<'_>> = Vec::new();
                        if tok_at(&toks, pos).kind != TokKind::RBrack {
                            loop {
                                let ctok = expect_tok(&toks, &mut pos, TokKind::Int, "case int")?;
                                let cval = parse_int_lit(ctok.text)? as i32;
                                expect_tok(&toks, &mut pos, TokKind::FatArrow, "`=>`")?;
                                let btok = expect_tok(&toks, &mut pos, TokKind::Ident, "case block")?;
                                if tok_at(&toks, pos).kind == TokKind::LParen {
                                    expect_tok(&toks, &mut pos, TokKind::LParen, "`(`")?;
                                    expect_tok(&toks, &mut pos, TokKind::RParen, "`)`")?;
                                }
                                pool_items.push(cval);
                                pool_items.push(0);
                                case_blks.push(btok);
                                if tok_at(&toks, pos).kind == TokKind::Comma {
                                    pos += 1;
                                    if tok_at(&toks, pos).kind == TokKind::RBrack {
                                        break;
                                    }
                                } else {
                                    break;
                                }
                            }
                        }
                        expect_tok(&toks, &mut pos, TokKind::RBrack, "`]`")?;
                        let pstart = f.push_args(&pool_items);
                        let ncases = case_blks.len();
                        vid = f.emit(make_inst(OP_SWITCH, 0, TY_VOID, ncases as u16, vs, pstart));
                        blk_fixups.push((vid, true, pstart as usize, def_tok.text, def_tok.line));
                        for (ci, bt) in case_blks.iter().enumerate() {
                            blk_fixups.push((vid, true, (pstart as usize) + 2 + ci * 2, bt.text, bt.line));
                        }
                    }
                    "tailcall" => {
                        let ct = expect_tok(&toks, &mut pos, TokKind::Global, "callee `@name`")?;
                        let (a_st, a_cnt) = parse_reg_args_paren(&toks, &mut pos, &mut f, &reg_map)?;
                        vid = f.emit(make_inst(OP_TAILCALL, 0, TY_VOID, 0, a_st, a_cnt));
                        call_fixups.push((fn_idx, vid, ct.text));
                    }
                    "ret" => {
                        let mut rvals = Vec::new();
                        if tok_at(&toks, pos).kind == TokKind::Reg {
                            loop {
                                let rv = expect_tok(&toks, &mut pos, TokKind::Reg, "ret val")?;
                                rvals.push(resolve_reg(&reg_map, rv.text, rv.line)?);
                                if tok_at(&toks, pos).kind == TokKind::Comma {
                                    pos += 1;
                                } else {
                                    break;
                                }
                            }
                        }
                        let st = f.push_args(&rvals);
                        vid = f.emit(make_inst(OP_RET, 0, TY_VOID, 0, st, rvals.len() as i32));
                    }
                    "trap" => {
                        let mut code = 0i32;
                        if tok_at(&toks, pos).kind == TokKind::Int {
                            let ct = tok_at(&toks, pos);
                            pos += 1;
                            code = parse_int_lit(ct.text)? as i32;
                        }
                        vid = f.emit(make_inst(OP_TRAP, 0, TY_VOID, 0, code, 0));
                    }
                    "intrin" => {
                        if nparts < 2 {
                            return Err(format!("kbc line {}: expected intrin.<name>[.<flags>][.<ty>]", op_tok.line));
                        }
                        let (iid, arity) = match parts[1] {
                            "clz" => (10u16, 1usize),
                            "ctz" => (11u16, 1usize),
                            "popcnt" => (12u16, 1usize),
                            "bitrev" => (13u16, 1usize),
                            "bswap" => (14u16, 1usize),
                            "rotl" => (15u16, 2usize),
                            "rotr" => (16u16, 2usize),
                            "umulh" => (17u16, 2usize),
                            "abs" => (23u16, 1usize),
                            "fsqrt" => (31u16, 1usize),
                            "fabs" => (32u16, 1usize),
                            "v128_cmpeq_mask16" => (76u16, 2usize),
                            "asm_barrier" => (INTRIN_ASM_BARRIER, 0usize),
                            "asm_nop" => (INTRIN_ASM_NOP, 0usize),
                            "asm_word" => (INTRIN_ASM_WORD, 1usize),
                            other => return Err(format!("kbc line {}: unsupported intrin `{}`", op_tok.line, other)),
                        };
                        let mut ty = TY_VOID;
                        let mut flags = 0u16;
                        if nparts >= 3 {
                            if let Some(last_ty) = parse_type_name(parts[nparts - 1]) {
                                ty = last_ty;
                                flags = parse_flags_slice(&parts[2..nparts - 1], op_tok.line)?;
                            } else {
                                flags = parse_flags_slice(&parts[2..nparts], op_tok.line)?;
                            }
                        }
                        if iid == INTRIN_ASM_WORD && tok_at(&toks, pos).kind == TokKind::Int {
                            let wt = tok_at(&toks, pos);
                            pos += 1;
                            let wv = parse_int_lit(wt.text)?;
                            let wc = f.add_const(wv);
                            let wvid = f.emit(make_inst(OP_CONST_INT, 0, TY_I32, 0, wc, 0));
                            let pstart = f.push_args(&[wvid as i32]);
                            vid = f.emit(make_inst(OP_INTRIN, flags, TY_VOID, INTRIN_ASM_WORD, pstart, 1));
                        } else {
                            let mut ivals = Vec::with_capacity(arity);
                            for ai in 0..arity {
                                if ai > 0 {
                                    expect_tok(&toks, &mut pos, TokKind::Comma, "`,`")?;
                                }
                                let rt = expect_tok(&toks, &mut pos, TokKind::Reg, "intrinsic operand `%v`")?;
                                ivals.push(resolve_reg(&reg_map, rt.text, rt.line)?);
                            }
                            let pstart = f.push_args(&ivals);
                            vid = f.emit(make_inst(OP_INTRIN, flags, ty, iid, pstart, ivals.len() as i32));
                        }
                    }
                    "unreachable" => {
                        vid = f.emit(make_inst(OP_UNREACHABLE, 0, TY_VOID, 0, 0, 0));
                    }
                    "assume" => {
                        let flags = parse_flags_slice(&parts[1..], op_tok.line)?;
                        let ct = expect_tok(&toks, &mut pos, TokKind::Reg, "assume condition `%c`")?;
                        let cv = resolve_reg(&reg_map, ct.text, ct.line)?;
                        vid = f.emit(make_inst(OP_ASSUME, flags, TY_VOID, 0, cv, 0));
                    }
                    _ => {
                        let bop = parse_binop_name(head)
                            .ok_or_else(|| format!("kbc line {}: unknown instruction `{}`", op_tok.line, op_tok.text))?;
                        if nparts < 2 {
                            return Err(format!("kbc line {}: expected {}.<ty>", op_tok.line, head));
                        }
                        let flags = parse_flags_slice(&parts[1..nparts - 1], op_tok.line)?;
                        let ty = parse_type_name(parts[nparts - 1])
                            .ok_or_else(|| format!("kbc line {}: unknown type `{}`", op_tok.line, parts[nparts - 1]))?;
                        let r0 = expect_tok(&toks, &mut pos, TokKind::Reg, "lhs")?;
                        expect_tok(&toks, &mut pos, TokKind::Comma, "`,`")?;
                        let r1 = expect_tok(&toks, &mut pos, TokKind::Reg, "rhs")?;
                        let v0 = resolve_reg(&reg_map, r0.text, r0.line)?;
                        let v1 = resolve_reg(&reg_map, r1.text, r1.line)?;
                        vid = f.emit(make_inst(bop, flags, ty, 0, v0, v1));
                    }
                }

                if let Some(dn) = dst_name {
                    reg_map.insert(dn, vid as i32);
                }
            }
        }
        expect_tok(&toks, &mut pos, TokKind::RBrace, "`}`")?;

        // Patch intra-function basic-block targets
        for (inst_idx, is_br, pool_pos, bname, line) in blk_fixups {
            let target_bid = *blk_map
                .get(bname)
                .ok_or_else(|| format!("kbc line {}: undefined block `{}` in @{}", line, bname, f.name))?;
            if is_br {
                f.arg_pool[pool_pos] = target_bid as i32;
            } else {
                if target_bid > u16::MAX as usize {
                    return Err(format!(
                        "kbc line {}: OP_JMP target block `{}` (bb{}) in @{} exceeds 16-bit target limit (65535)",
                        line, bname, target_bid, f.name
                    ));
                }
                let old = f.insts[inst_idx];
                let ty = (old.ty_extra as u32) & 0xffff;
                f.insts[inst_idx].ty_extra = (ty | ((target_bid as u32) << 16)) as i32;
            }
        }

        fn_index.entry(f.name).or_insert(fn_idx);
        funcs.push(f);
    }

    // Patch module-wide forward function references
    for (fi, ii, callee) in call_fixups {
        let callee_idx = *fn_index
            .get(callee)
            .ok_or_else(|| format!("kbc: undefined callee `@{}`", callee))?;
        if callee_idx > u16::MAX as usize {
            return Err(format!(
                "kbc: callee `@{}` (fn#{}) exceeds 16-bit call target limit (65535)",
                callee, callee_idx
            ));
        }
        let old = funcs[fi].insts[ii];
        let ty = (old.ty_extra as u32) & 0xffff;
        funcs[fi].insts[ii].ty_extra = (ty | ((callee_idx as u32) << 16)) as i32;
    }

    // Patch module-wide static data blob OR function symbol references
    for (fi, ii, sym) in data_fixups {
        let (target_idx, is_fn_sym) = if let Some(&bi) = data_index.get(sym) {
            (bi, 0i32)
        } else if let Some(&target_fi) = fn_index.get(sym) {
            (target_fi, 1i32)
        } else {
            return Err(format!("kbc: undefined data or function symbol `@{}`", sym));
        };
        if target_idx > u16::MAX as usize {
            return Err(format!(
                "kbc: symbol `@{}` (idx#{}) exceeds 16-bit sym_addr index limit (65535)",
                sym, target_idx
            ));
        }
        let old = funcs[fi].insts[ii];
        let ty = (old.ty_extra as u32) & 0xffff;
        funcs[fi].insts[ii].ty_extra = (ty | ((target_idx as u32) << 16)) as i32;
        funcs[fi].insts[ii].arg0 = is_fn_sym;
    }

    // Serialize into exact `.kbc` v1 binary format matching `kova/ir/binary.taut`
    let has_ext = funcs.iter().any(|f| f.sym_flags != 0)
        || data_blobs.iter().any(|db| !db.relocs.is_empty());
    let has_dsf = data_blobs.iter().any(|db| db.sym_flags != 0);
    let has_w7 = funcs
        .iter()
        .any(|f| !f.section_name.is_empty() || !f.dbg_vars.is_empty())
        || data_blobs.iter().any(|db| !db.section_name.is_empty());
    let kbc_flags = (if has_ext { KBC_FLAG_HAS_EXT_META } else { 0 })
        | (if has_dsf { KBC_FLAG_HAS_DATA_SYM_FLAGS } else { 0 })
        | (if has_w7 { KBC_FLAG_HAS_WAVE7_META } else { 0 });
    let mut out = Vec::with_capacity(src.len() / 2 + 256);
    push_u32(&mut out, KBC_MAGIC);
    push_u32(&mut out, KBC_VERSION);
    push_u32(&mut out, kbc_flags);
    push_u32(&mut out, funcs.len() as u32);
    push_lp_str(&mut out, mod_name);

    for f in &funcs {
        push_lp_str(&mut out, f.name);
        let cc_word = (f.cc as u32) | if f.is_extern { 65536 } else { 0 };
        push_u32(&mut out, cc_word);

        push_u32(&mut out, f.param_tys.len() as u32);
        for &t in &f.param_tys {
            out.extend_from_slice(&t.to_le_bytes());
        }

        push_u32(&mut out, f.ret_tys.len() as u32);
        for &t in &f.ret_tys {
            out.extend_from_slice(&t.to_le_bytes());
        }

        push_u32(&mut out, f.consts.len() as u32);
        for &c in &f.consts {
            out.extend_from_slice(&c.to_le_bytes());
        }

        push_u32(&mut out, f.arg_pool.len() as u32);
        for &a in &f.arg_pool {
            out.extend_from_slice(&a.to_le_bytes());
        }

        push_u32(&mut out, f.blocks.len() as u32);
        for b in &f.blocks {
            out.extend_from_slice(&b.inst_start.to_le_bytes());
            out.extend_from_slice(&b.inst_count.to_le_bytes());
            out.extend_from_slice(&b.param_count.to_le_bytes());
            out.extend_from_slice(&b.flags.to_le_bytes());
        }

        push_u32(&mut out, f.insts.len() as u32);
        for inst in &f.insts {
            out.extend_from_slice(&inst.op_flags.to_le_bytes());
            out.extend_from_slice(&inst.ty_extra.to_le_bytes());
            out.extend_from_slice(&inst.arg0.to_le_bytes());
            out.extend_from_slice(&inst.arg1.to_le_bytes());
        }
    }

    if !data_blobs.is_empty() || has_ext || has_dsf || has_w7 {
        push_u32(&mut out, data_blobs.len() as u32);
        for db in &data_blobs {
            push_lp_str(&mut out, db.name);
            let kind_align = ((db.kind as u32) << 16) | (db.align as u32);
            push_u32(&mut out, kind_align);
            if db.kind == 2 {
                push_u32(&mut out, db.bss_size);
            } else {
                push_u32(&mut out, db.bytes.len() as u32);
                out.extend_from_slice(&db.bytes);
            }
        }
    }

    if has_ext {
        push_u32(&mut out, 0); // pinned_reg_count
        for f in &funcs {
            push_u32(&mut out, f.sym_flags);
            push_u32(&mut out, (-1i32) as u32); // fixed_param_count = -1 (non-variadic)
            push_u32(&mut out, 0); // param_attrs len
            push_u32(&mut out, 0); // ret_attrs len
        }
        for db in &data_blobs {
            push_u32(&mut out, db.relocs.len() as u32);
            for &(roff, rsym, radd) in &db.relocs {
                push_u32(&mut out, roff);
                push_lp_str(&mut out, rsym);
                out.extend_from_slice(&radd.to_le_bytes());
            }
        }
        push_u32(&mut out, 0); // target_op_names len
    }

    if has_dsf {
        for db in &data_blobs {
            push_u32(&mut out, db.sym_flags);
        }
    }

    if has_w7 {
        for f in &funcs {
            push_lp_str(&mut out, f.section_name);
            push_u32(&mut out, f.dbg_vars.len() as u32);
            for dv in &f.dbg_vars {
                push_lp_str(&mut out, dv.name);
                push_u32(&mut out, dv.ty as u32);
                push_u32(&mut out, dv.val_id as u32);
                out.push(if dv.is_param { 1u8 } else { 0u8 });
                push_u32(&mut out, dv.line);
            }
        }
        for db in &data_blobs {
            push_lp_str(&mut out, db.section_name);
        }
    }

    Ok(out)
}

#[inline]
fn push_u32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}

#[inline]
fn push_lp_str(out: &mut Vec<u8>, s: &str) {
    push_u32(out, s.len() as u32);
    out.extend_from_slice(s.as_bytes());
}

#[cfg(test)]
mod tests {
    use super::encode_kir_text_to_kbc;
    use std::fmt::Write as _;

    #[test]
    fn kbc_rejects_op_jmp_target_exceeding_16bit_limit_fail_closed() {
        let mut kir = String::with_capacity(2_000_000);
        kir.push_str("module \"kbc_u16_guard\"\nfn @big() -> () cc(c) {\nentry():\n    jmp b65536()\n");
        for i in 1..=65536usize {
            let _ = writeln!(kir, "b{i}():\n    ret");
        }
        kir.push_str("}\n");
        let err = encode_kir_text_to_kbc(&kir)
            .expect_err("OP_JMP target bb65536 MUST fail closed instead of wrapping to bb0");
        assert!(
            err.contains("16-bit target limit (65535)") && err.contains("bb65536"),
            "unexpected kbc error: {err}"
        );
    }
}
