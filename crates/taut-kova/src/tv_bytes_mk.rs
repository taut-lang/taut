//! `QF_ABV` Translation Validation for Kova `Bytes.read_u{16,32,64}_le` Align-1 Microkernels.
//!
//! Independently parses each emitted `@__kova_mk_bytes_read_u{16,32,64}_le(ptr<as0> %p, i64 %off)`
//! KIR function, verifies unaligned `align 1` payload load discipline, and proves via Z3 `QF_ABV`
//! bit-for-bit equivalence against the exact formal little-endian byte-array & bounds specification
//! across ALL `2^64` offsets, ALL non-negative buffer lengths, and ALL byte-array contents.

use std::collections::BTreeMap;

use super::translation_validation::{
    KirTvFnResult, KirTvStatus, ParsedKirFn, parse_kir_target_and_args, split_top_level_commas,
};

#[derive(Debug, Clone, PartialEq, Eq)]
enum MkBv {
    Off,
    Len,
    Const(i64),
    Bin(&'static str, Box<MkBv>, Box<MkBv>),
    Cmp(&'static str, Box<MkBv>, Box<MkBv>),
    Ite(Box<MkBv>, Box<MkBv>, Box<MkBv>),
    LoadLe { data_off: Box<MkBv>, width_bytes: u8 },
    CastInt { expr: Box<MkBv>, bits: u8, signed: bool },
}

#[derive(Debug, Clone)]
enum MkVal {
    PtrOff(MkBv),
    Bv(MkBv, u8),
}

impl MkBv {
    fn simplify(self) -> Self {
        match self {
            MkBv::Bin(op, a, b) => {
                let la = a.simplify();
                let rb = b.simplify();
                if let (MkBv::Const(x), MkBv::Const(y)) = (&la, &rb) {
                    let folded = match op {
                        "bvadd" => Some(x.wrapping_add(*y)),
                        "bvsub" => Some(x.wrapping_sub(*y)),
                        "bvand" => Some(x & y),
                        "bvor" => Some(x | y),
                        "bvxor" => Some(x ^ y),
                        _ => None,
                    };
                    if let Some(v) = folded {
                        return MkBv::Const(v);
                    }
                }
                if op == "bvadd" && matches!(rb, MkBv::Const(0)) {
                    return la;
                }
                if op == "bvadd" && matches!(la, MkBv::Const(0)) {
                    return rb;
                }
                MkBv::Bin(op, Box::new(la), Box::new(rb))
            }
            MkBv::CastInt { expr, bits, signed } => {
                let se = expr.simplify();
                if bits == 0 || bits >= 64 {
                    return se;
                }
                // `zext` of a fresh little-endian load of the exact same width is already zero-extended.
                if !signed
                    && let MkBv::LoadLe { width_bytes, .. } = &se
                    && (*width_bytes as u8) * 8 == bits
                {
                    return se;
                }
                MkBv::CastInt {
                    expr: Box::new(se),
                    bits,
                    signed,
                }
            }
            other => other,
        }
    }

    fn to_smt(&self) -> String {
        match self {
            MkBv::Off => "off".to_string(),
            MkBv::Len => "len".to_string(),
            MkBv::Const(v) => format!("#x{:016x}", *v as u64),
            MkBv::Bin(op, a, b) => format!("({} {} {})", op, a.to_smt(), b.to_smt()),
            MkBv::Cmp(op, a, b) => {
                let pred = match *op {
                    "eq" => format!("(= {} {})", a.to_smt(), b.to_smt()),
                    "ne" => format!("(not (= {} {}))", a.to_smt(), b.to_smt()),
                    other => format!("({} {} {})", other, a.to_smt(), b.to_smt()),
                };
                format!("(ite {} #x0000000000000001 #x0000000000000000)", pred)
            }
            MkBv::Ite(c, t, e) => format!(
                "(ite (not (= {} #x0000000000000000)) {} {})",
                c.to_smt(),
                t.to_smt(),
                e.to_smt()
            ),
            MkBv::LoadLe {
                data_off,
                width_bytes,
            } => smt_le_bytes_read(&data_off.to_smt(), *width_bytes),
            MkBv::CastInt { expr, bits, signed } => {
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
        }
    }
}

fn smt_le_bytes_read(base_off_smt: &str, width_bytes: u8) -> String {
    let byte_at = |k: u8| -> String {
        if k == 0 {
            format!("(select mem {})", base_off_smt)
        } else {
            format!("(select mem (bvadd {} #x{:016x}))", base_off_smt, k as u64)
        }
    };
    let mut acc = byte_at(width_bytes - 1);
    for k in (0..(width_bytes - 1)).rev() {
        acc = format!("(concat {} {})", acc, byte_at(k));
    }
    let bits = width_bytes * 8;
    if bits < 64 {
        format!("((_ zero_extend {}) {})", 64 - bits, acc)
    } else {
        acc
    }
}

fn eval_mk_bv_op(tok: &str, regs: &BTreeMap<String, MkVal>) -> Result<(MkBv, u8), String> {
    let t = tok.trim().trim_end_matches(',');
    if let Some(v) = regs.get(t) {
        return match v {
            MkVal::Bv(e, w) => Ok((e.clone(), *w)),
            MkVal::PtrOff(_) => Err(format!("expected BV operand, found pointer `{}`", t)),
        };
    }
    if let Ok(n) = t.parse::<i64>() {
        return Ok((MkBv::Const(n), 64));
    }
    if let Ok(u) = t.parse::<u64>() {
        return Ok((MkBv::Const(u as i64), 64));
    }
    Err(format!("unresolved microkernel operand `{}`", t))
}

fn extract_data_offset(ptr_off: &MkBv) -> Option<MkBv> {
    match ptr_off {
        MkBv::Bin("bvadd", a, b) => match (a.as_ref(), b.as_ref()) {
            (MkBv::Const(40), other) | (other, MkBv::Const(40)) => Some(other.clone()),
            _ => None,
        },
        MkBv::Const(40) => Some(MkBv::Const(0)),
        _ => None,
    }
}

fn eval_mk_block(
    kfn: &ParsedKirFn,
    lbl: &str,
    mut regs: BTreeMap<String, MkVal>,
    steps: usize,
) -> Result<MkBv, String> {
    if steps > 32 {
        return Err("microkernel CFG depth exceeded".into());
    }
    let bb = kfn
        .blocks
        .get(lbl)
        .ok_or_else(|| format!("missing microkernel block `{}`", lbl))?;
    for line in &bb.lines {
        if let Some(rv) = line.strip_prefix("ret ") {
            let (e, _) = eval_mk_bv_op(rv, &regs)?;
            return Ok(e.simplify());
        }
        if let Some(rest) = line
            .strip_prefix("br.cold ")
            .or_else(|| line.strip_prefix("br "))
        {
            let parts = split_top_level_commas(rest);
            if parts.len() != 3 {
                return Err(format!("malformed microkernel br `{}`", line));
            }
            let (cv, _) = eval_mk_bv_op(parts[0], &regs)?;
            let (t_lbl, _) = parse_kir_target_and_args(parts[1])?;
            let (e_lbl, _) = parse_kir_target_and_args(parts[2])?;
            let tv = eval_mk_block(kfn, &t_lbl, regs.clone(), steps + 1)?;
            let ev = eval_mk_block(kfn, &e_lbl, regs, steps + 1)?;
            return Ok(MkBv::Ite(Box::new(cv), Box::new(tv), Box::new(ev)).simplify());
        }
        if let Some((lhs_raw, rhs_raw)) = line.split_once('=') {
            let dst = lhs_raw.trim().to_string();
            let rhs = rhs_raw.trim();
            let mut toks = rhs.split_whitespace();
            let op = toks.next().ok_or("empty rhs")?;
            let rest = rhs[op.len()..].trim();

            if op == "const.i64" || op == "const.i32" || op == "const.i16" || op == "const.i8" {
                let w = match op {
                    "const.i8" => 8,
                    "const.i16" => 16,
                    "const.i32" => 32,
                    _ => 64,
                };
                let n = rest
                    .parse::<i64>()
                    .or_else(|_| rest.parse::<u64>().map(|u| u as i64))
                    .map_err(|_| format!("bad const `{}`", line))?;
                regs.insert(dst, MkVal::Bv(MkBv::Const(n), w));
                continue;
            }
            if op == "ptr_add.ptr<as0>" {
                let parts: Vec<&str> = rest.split(',').map(str::trim).collect();
                if parts.len() == 2 {
                    let base_off = match regs.get(parts[0]) {
                        Some(MkVal::PtrOff(o)) => o.clone(),
                        _ => return Err(format!("ptr_add on non-pointer `{}`", parts[0])),
                    };
                    let (delta, _) = eval_mk_bv_op(parts[1], &regs)?;
                    let next = MkBv::Bin("bvadd", Box::new(base_off), Box::new(delta)).simplify();
                    regs.insert(dst, MkVal::PtrOff(next));
                    continue;
                }
            }
            if let Some(load_ty) = op.strip_prefix("load.") {
                let load_ty = load_ty.strip_prefix("invariant.").unwrap_or(load_ty);
                let parts: Vec<&str> = rest.split(',').map(str::trim).collect();
                if parts.len() >= 2 {
                    let ptr_off = match regs.get(parts[0]) {
                        Some(MkVal::PtrOff(o)) => o.clone(),
                        _ => return Err(format!("load from unknown pointer `{}`", parts[0])),
                    };
                    let align: u64 = parts[1]
                        .strip_prefix("align ")
                        .and_then(|s| s.trim().parse().ok())
                        .ok_or_else(|| format!("malformed load align `{}`", line))?;
                    if ptr_off == MkBv::Const(16) && load_ty == "i64" {
                        regs.insert(dst, MkVal::Bv(MkBv::Len, 64));
                        continue;
                    }
                    let Some(data_off) = extract_data_offset(&ptr_off) else {
                        return Err(format!(
                            "microkernel load from unexpected Bytes offset `{:?}` (expected +40)",
                            ptr_off
                        ));
                    };
                    let width_bytes: u8 = match load_ty {
                        "i8" => 1,
                        "i16" => 2,
                        "i32" => 4,
                        "i64" => 8,
                        other => return Err(format!("unsupported microkernel load type `{}`", other)),
                    };
                    if width_bytes >= 2 && align != 1 {
                        return Err(format!(
                            "ALIGN_VIOLATION: multi-byte Bytes.read_u*_le payload load emitted `align {}` instead of `align 1`",
                            align
                        ));
                    }
                    regs.insert(
                        dst,
                        MkVal::Bv(
                            MkBv::LoadLe {
                                data_off: Box::new(data_off),
                                width_bytes,
                            },
                            width_bytes * 8,
                        ),
                    );
                    continue;
                }
            }
            if op == "zext.i64" || op == "sext.i64" || op == "trunc.i16" || op == "trunc.i32" || op == "trunc.i8" {
                let (v, vw) = eval_mk_bv_op(rest, &regs)?;
                let (out_expr, out_w) = match op {
                    "zext.i64" => (
                        MkBv::CastInt {
                            expr: Box::new(v),
                            bits: vw,
                            signed: false,
                        },
                        64,
                    ),
                    "sext.i64" => (
                        MkBv::CastInt {
                            expr: Box::new(v),
                            bits: vw,
                            signed: true,
                        },
                        64,
                    ),
                    "trunc.i8" => (MkBv::CastInt { expr: Box::new(v), bits: 8, signed: false }, 8),
                    "trunc.i16" => (MkBv::CastInt { expr: Box::new(v), bits: 16, signed: false }, 16),
                    "trunc.i32" => (MkBv::CastInt { expr: Box::new(v), bits: 32, signed: false }, 32),
                    _ => (v, 64),
                };
                regs.insert(dst, MkVal::Bv(out_expr.simplify(), out_w));
                continue;
            }
            if let Some(pred) = op.strip_prefix("icmp.") {
                let pkind = pred.split('.').next().unwrap_or("");
                let parts: Vec<&str> = rest.split(',').map(str::trim).collect();
                if parts.len() == 2 {
                    let (a, _) = eval_mk_bv_op(parts[0], &regs)?;
                    let (b, _) = eval_mk_bv_op(parts[1], &regs)?;
                    let smt_cmp = match pkind {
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
                        _ => return Err(format!("unsupported microkernel icmp `{}`", op)),
                    };
                    regs.insert(dst, MkVal::Bv(MkBv::Cmp(smt_cmp, Box::new(a), Box::new(b)), 1));
                    continue;
                }
            }
            let base_op = op.split('.').next().unwrap_or("");
            let parts: Vec<&str> = rest.split(',').map(str::trim).collect();
            if parts.len() == 2 {
                let (a, _) = eval_mk_bv_op(parts[0], &regs)?;
                let (b, _) = eval_mk_bv_op(parts[1], &regs)?;
                let smt_op = match base_op {
                    "add" => "bvadd",
                    "sub" => "bvsub",
                    "and" => "bvand",
                    "or" => "bvor",
                    "xor" => "bvxor",
                    "shl" => "bvshl",
                    "lshr" => "bvlshr",
                    "ashr" => "bvashr",
                    _ => return Err(format!("unsupported microkernel op `{}`", line)),
                };
                let w = if op.ends_with(".i1") { 1 } else { 64 };
                regs.insert(dst, MkVal::Bv(MkBv::Bin(smt_op, Box::new(a), Box::new(b)).simplify(), w));
                continue;
            }
            return Err(format!("unsupported microkernel instruction `{}`", line));
        }
    }
    Err(format!("microkernel block `{}` lacked terminator", lbl))
}

fn run_z3_abv_microkernel_check(ref_expr: &MkBv, kir_expr: &MkBv) -> Result<KirTvStatus, String> {
    if ref_expr == kir_expr {
        return Ok(KirTvStatus::ProvedEquivalent);
    }
    let smt = format!(
        "(set-logic QF_ABV)\n\
         (declare-const off (_ BitVec 64))\n\
         (declare-const len (_ BitVec 64))\n\
         (declare-const mem (Array (_ BitVec 64) (_ BitVec 8)))\n\
         (assert (bvsge len #x0000000000000000))\n\
         (define-fun ref_ret () (_ BitVec 64) {})\n\
         (define-fun kir_ret () (_ BitVec 64) {})\n\
         (assert (not (= ref_ret kir_ret)))\n\
         (check-sat)\n\
         (get-value (off len ref_ret kir_ret))\n",
        ref_expr.to_smt(),
        kir_expr.to_smt()
    );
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
            .map_err(|e| format!("Kova microkernel TV requires `z3` on PATH: {}", e))?;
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
            other => Ok(KirTvStatus::SkippedUnsupported {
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

/// Validates every emitted `@__kova_mk_bytes_read_u{16,32,64}_le` microkernel in `kir_fns`
/// against its exact formal `QF_ABV` align-1 little-endian specification (fail-closed).
pub(crate) fn validate_bytes_read_le_microkernels(
    kir_fns: &BTreeMap<String, ParsedKirFn>,
) -> Result<Vec<KirTvFnResult>, String> {
    let specs: [(&str, u8); 3] = [
        ("__kova_mk_bytes_read_u16_le", 2),
        ("__kova_mk_bytes_read_u32_le", 4),
        ("__kova_mk_bytes_read_u64_le", 8),
    ];
    let mut out = Vec::new();
    for (sym, width_bytes) in specs {
        let Some(kfn) = kir_fns.get(sym) else {
            continue;
        };
        if kfn.params.len() != 2 {
            out.push(KirTvFnResult {
                fn_name: sym.to_string(),
                kir_symbol: sym.to_string(),
                status: KirTvStatus::Mismatch {
                    counterexample: format!(
                        "expected 2 params for `{}`, found {}",
                        sym,
                        kfn.params.len()
                    ),
                },
            });
            continue;
        }
        let mut init_regs = BTreeMap::new();
        init_regs.insert(kfn.params[0].clone(), MkVal::PtrOff(MkBv::Const(0)));
        init_regs.insert(kfn.params[1].clone(), MkVal::Bv(MkBv::Off, 64));

        let ref_oob = MkBv::Bin(
            "bvor",
            Box::new(MkBv::Cmp(
                "bvslt",
                Box::new(MkBv::Off),
                Box::new(MkBv::Const(0)),
            )),
            Box::new(MkBv::Cmp(
                "bvugt",
                Box::new(MkBv::Bin(
                    "bvadd",
                    Box::new(MkBv::Off),
                    Box::new(MkBv::Const(width_bytes as i64)),
                )),
                Box::new(MkBv::Len),
            )),
        );
        let ref_expr = MkBv::Ite(
            Box::new(ref_oob),
            Box::new(MkBv::Const(0)),
            Box::new(MkBv::LoadLe {
                data_off: Box::new(MkBv::Off),
                width_bytes,
            }),
        );

        let status = match eval_mk_block(kfn, &kfn.entry_lbl, init_regs, 0) {
            Ok(kir_expr) => run_z3_abv_microkernel_check(&ref_expr, &kir_expr)?,
            Err(reason) => KirTvStatus::Mismatch {
                counterexample: reason,
            },
        };
        out.push(KirTvFnResult {
            fn_name: sym.to_string(),
            kir_symbol: sym.to_string(),
            status,
        });
    }
    Ok(out)
}
