//! Built-in function, method, operator, and hashing evaluation helpers for `taut-mir::eval`.

use super::eval::{
    MirStackMem, MirValue, eval_mir_fn_bounded_inout, eval_mir_fn_bounded_out, opt_none, opt_some,
};
use crate::MirProgram;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Mutex, OnceLock};

fn mir_cov_store() -> &'static Mutex<BTreeMap<i64, u64>> {
    static STORE: OnceLock<Mutex<BTreeMap<i64, u64>>> = OnceLock::new();
    STORE.get_or_init(|| Mutex::new(BTreeMap::new()))
}

/// Reset MIR-evaluator coverage counters before a `taut test --backend=mir --coverage` run.
pub fn reset_cov_counts() {
    if let Ok(mut g) = mir_cov_store().lock() {
        g.clear();
    }
}

/// Snapshot MIR-evaluator coverage hit counts collected by `taut_cov_hit(site_id)`.
pub fn snapshot_cov_counts() -> BTreeMap<i64, u64> {
    mir_cov_store()
        .lock()
        .map(|g| g.clone())
        .unwrap_or_default()
}

#[inline(never)]
pub(crate) fn try_eval_builtin_call(
    fn_name: &str,
    args: &[MirValue],
    output: &mut Vec<String>,
    bufs: &mut Vec<Vec<u8>>,
) -> Result<Option<MirValue>, String> {
    match fn_name {
        "taut_cov_hit" if args.len() == 1 => {
            if let MirValue::Int(site_id) = args[0]
                && site_id >= 0
                && let Ok(mut g) = mir_cov_store().lock()
            {
                *g.entry(site_id).or_insert(0) += 1;
            }
            Ok(Some(MirValue::Unit))
        }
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
        "__mir_to_bf16" if args.len() == 1 => {
            let f = match &args[0] {
                MirValue::Float(x) => *x as f32,
                MirValue::Int(n) => *n as f32,
                other => return Err(format!("cannot cast `{}` to BFloat16", other.format_taut_expr())),
            };
            let bits = f.to_bits();
            let round = 0x7FFF_u32 + ((bits >> 16) & 1);
            let bf16 = if f.is_nan() { 0x7FC0_u32 } else { bits.wrapping_add(round) >> 16 };
            Ok(Some(MirValue::Int((bf16 & 0xFFFF) as i64)))
        }
        "__mir_bf16_to_f64" if args.len() == 1 => {
            let raw = match &args[0] {
                MirValue::Int(n) => (*n as u32) & 0xFFFF,
                MirValue::Float(x) => return Ok(Some(MirValue::Float(*x))),
                other => return Err(format!("cannot cast `{}` from BFloat16", other.format_taut_expr())),
            };
            Ok(Some(MirValue::Float(f32::from_bits(raw << 16) as f64)))
        }
        "__mir_to_f16" if args.len() == 1 => {
            let f = match &args[0] {
                MirValue::Float(x) => *x as f32,
                MirValue::Int(n) => *n as f32,
                other => return Err(format!("cannot cast `{}` to Float16", other.format_taut_expr())),
            };
            let b = f.to_bits();
            let sign = ((b >> 16) & 0x8000) as u16;
            let exp = ((b >> 23) & 0xFF) as i32;
            let mant = b & 0x7FFFFF;
            let h = if exp == 255 {
                if mant != 0 { sign | 0x7E00 } else { sign | 0x7C00 }
            } else {
                let unbiased = exp - 127 + 15;
                if unbiased >= 31 {
                    sign | 0x7C00
                } else if unbiased <= 0 {
                    sign
                } else {
                    sign | ((unbiased as u16) << 10) | ((mant >> 13) as u16)
                }
            };
            Ok(Some(MirValue::Int(h as i64)))
        }
        "__mir_f16_to_f64" if args.len() == 1 => {
            let h = match &args[0] {
                MirValue::Int(n) => (*n as u32) & 0xFFFF,
                MirValue::Float(x) => return Ok(Some(MirValue::Float(*x))),
                other => return Err(format!("cannot cast `{}` from Float16", other.format_taut_expr())),
            };
            let sign = (h & 0x8000) << 16;
            let exp = (h >> 10) & 0x1F;
            let mant = h & 0x03FF;
            let f32_bits = if exp == 0 {
                if mant == 0 { sign } else { ((mant as f32) * 2.0_f32.powi(-24)).to_bits() | sign }
            } else if exp == 31 {
                sign | 0x7F80_0000 | (mant << 13)
            } else {
                sign | ((exp + 112) << 23) | (mant << 13)
            };
            Ok(Some(MirValue::Float(f32::from_bits(f32_bits) as f64)))
        }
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
        "u64_to_f32" if args.len() == 1 => {
            Ok(Some(MirValue::Float(((args[0].as_i64()? as u64) as f32) as f64)))
        }
        "u64_to_f64" if args.len() == 1 => {
            Ok(Some(MirValue::Float((args[0].as_i64()? as u64) as f64)))
        }
        "float_to_f32" if args.len() == 1 => match &args[0] {
            MirValue::Float(x) => Ok(Some(MirValue::Float((*x as f32) as f64))),
            MirValue::Int(n) => Ok(Some(MirValue::Float((*n as f32) as f64))),
            other => Err(format!("`float_to_f32` expects Float, got {:?}", other)),
        },
        "f32_to_f64" if args.len() == 1 => match &args[0] {
            MirValue::Float(x) => Ok(Some(MirValue::Float((*x as f32) as f64))),
            MirValue::Int(n) => Ok(Some(MirValue::Float((*n as f32) as f64))),
            other => Err(format!("`f32_to_f64` expects Float32, got {:?}", other)),
        },
        "float_to_int" if args.len() == 1 => match &args[0] {
            MirValue::Float(x) => Ok(Some(MirValue::Int(*x as i64))),
            other => Err(format!("`float_to_int` expects Float, got {:?}", other)),
        },
        "float_to_uint" if args.len() == 1 => match &args[0] {
            MirValue::Float(x) => Ok(Some(MirValue::Int((*x as u64) as i64))),
            other => Err(format!("`float_to_uint` expects Float, got {:?}", other)),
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
        "is_finite" | "float_is_finite" if args.len() == 1 => match &args[0] {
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
        "ct_barrier_int" if args.len() == 1 => Ok(Some(MirValue::Int(args[0].as_i64()?))),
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
                MirValue::Record { name, fields }
                    if name == "Span"
                        || name == "MutSpan"
                        || name.starts_with("Span__")
                        || name.starts_with("MutSpan__") =>
                {
                    match fields.get("len") {
                        Some(MirValue::Int(n)) => *n,
                        other => return Err(format!("`len` on `{}` expected Int len field, got {:?}", name, other)),
                    }
                }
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
        "rc_freeze_immortal" if args.len() == 1 => Ok(Some(args[0].clone())),
        "rc_is_immortal" if args.len() == 1 => Ok(Some(MirValue::Bool(true))),
        "raw_asm" if args.len() == 1 => {
            std::sync::atomic::fence(std::sync::atomic::Ordering::SeqCst);
            Ok(Some(MirValue::Unit))
        }
        "asm_memory_barrier" if args.is_empty() => {
            std::sync::atomic::fence(std::sync::atomic::Ordering::SeqCst);
            Ok(Some(MirValue::Unit))
        }
        "atomic_fence" if args.len() == 1 => {
            std::sync::atomic::fence(std::sync::atomic::Ordering::SeqCst);
            Ok(Some(MirValue::Int(0)))
        }
        _ => Ok(None),
    }
}

/// Truncate/sign-extend a 64-bit integer to exact narrow width `(bits, signed)` matching LLVM.
pub(crate) fn truncate_to_int_width(v: i64, bits: u8, signed: bool) -> i64 {
    if bits >= 64 {
        return v;
    }
    if signed {
        let shift = 64 - (bits as u32);
        (v << shift) >> shift
    } else {
        let mask = (1u64 << (bits as u32)) - 1;
        ((v as u64) & mask) as i64
    }
}

fn saturate_to_int_width(v: i128, bits: u8, signed: bool) -> i64 {
    if bits >= 64 {
        if signed {
            return v.clamp(i64::MIN as i128, i64::MAX as i128) as i64;
        }
        return (v.clamp(0, u64::MAX as i128) as u64) as i64;
    }
    if signed {
        let min_v = -(1i128 << (bits - 1));
        let max_v = (1i128 << (bits - 1)) - 1;
        v.clamp(min_v, max_v) as i64
    } else {
        let max_v = (1i128 << bits) - 1;
        v.clamp(0, max_v) as i64
    }
}

/// Evaluates `saturating_add` / `saturating_sub` / `saturating_mul` with exact width and
/// signedness `(bits, signed)` across all 8 integer widths (`Int8..UInt64`).
pub(crate) fn eval_saturating_int_op(
    op: &str,
    a: i64,
    b: i64,
    width: Option<(u8, bool)>,
) -> Option<i64> {
    let (bits, signed) = width.unwrap_or((64, true));
    let res = match op {
        "saturating_add" => {
            if !signed && bits == 64 {
                ((a as u64).saturating_add(b as u64)) as i64
            } else {
                let a128 = if signed { a as i128 } else { (a as u64) as i128 };
                let b128 = if signed { b as i128 } else { (b as u64) as i128 };
                saturate_to_int_width(a128 + b128, bits, signed)
            }
        }
        "saturating_sub" => {
            if !signed && bits == 64 {
                ((a as u64).saturating_sub(b as u64)) as i64
            } else {
                let a128 = if signed { a as i128 } else { (a as u64) as i128 };
                let b128 = if signed { b as i128 } else { (b as u64) as i128 };
                saturate_to_int_width(a128 - b128, bits, signed)
            }
        }
        "saturating_mul" => {
            if !signed && bits == 64 {
                ((a as u64).saturating_mul(b as u64)) as i64
            } else {
                let a128 = if signed { a as i128 } else { (a as u64) as i128 };
                let b128 = if signed { b as i128 } else { (b as u64) as i128 };
                saturate_to_int_width(a128 * b128, bits, signed)
            }
        }
        _ => return None,
    };
    Some(res)
}

/// Evaluates `recv.method(args)` returning `(return_value, Option<updated_receiver>, extra_inout_outs)`
/// so user methods with additional `inout` parameters (`pidx >= 1`) write back cleanly in MIR eval.
#[allow(clippy::too_many_arguments)]
pub(crate) fn eval_method_call_inout(
    prog: &MirProgram,
    recv: MirValue,
    method: &str,
    args: &[MirValue],
    int_width: Option<(u8, bool)>,
    steps_left: &mut usize,
    output: &mut Vec<String>,
    bufs: &mut Vec<Vec<u8>>,
    stack_mem: &mut MirStackMem,
) -> Result<(MirValue, Option<MirValue>, Vec<(usize, MirValue)>), String> {
    let user_qname = match &recv {
        MirValue::Record { name, .. } => Some(format!("{}.{}", name, method)),
        MirValue::Enum { enum_name, .. } => {
            let is_builtin_opt_res = (enum_name == "Option"
                && matches!(method, "is_some" | "is_none" | "unwrap_or" | "ok_or"))
                || (enum_name == "Result"
                    && matches!(method, "is_ok" | "is_err" | "unwrap_or" | "ok" | "err"));
            if is_builtin_opt_res {
                None
            } else {
                Some(format!("{}.{}", enum_name, method))
            }
        }
        _ => None,
    };
    if let Some(qname) = user_qname {
        let mut full_args = Vec::with_capacity(args.len() + 1);
        full_args.push(recv);
        full_args.extend(args.iter().cloned());
        let (rv, outs) = eval_mir_fn_bounded_inout(
            prog,
            &qname,
            &full_args,
            steps_left,
            output,
            bufs,
            stack_mem,
        )?;
        let mut updated_recv = None;
        let mut extra_outs = Vec::new();
        for (pidx, val) in outs {
            if pidx == 0 {
                updated_recv = Some(val);
            } else {
                extra_outs.push((pidx, val));
            }
        }
        return Ok((rv, updated_recv, extra_outs));
    }
    let (rv, updated_recv) = eval_method_call(
        prog,
        recv,
        method,
        args,
        int_width,
        steps_left,
        output,
        bufs,
        stack_mem,
    )?;
    Ok((rv, updated_recv, Vec::new()))
}

/// Evaluates `recv.method(args)`. Returns `(return_value, Option<updated_receiver>)`.
pub(crate) fn eval_method_call(
    prog: &MirProgram,
    recv: MirValue,
    method: &str,
    args: &[MirValue],
    int_width: Option<(u8, bool)>,
    steps_left: &mut usize,
    output: &mut Vec<String>,
    bufs: &mut Vec<Vec<u8>>,
    stack_mem: &mut MirStackMem,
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
            eval_mir_fn_bounded_out(prog, &qname, &full_args, steps_left, output, bufs, stack_mem)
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
            eval_mir_fn_bounded_out(prog, &qname, &full_args, steps_left, output, bufs, stack_mem)
        }
        MirValue::Int(n) => {
            let (bits, signed) = int_width.unwrap_or((64, true));
            match method {
                "display" | "to_text" if args.is_empty() => Ok((MirValue::Text(n.to_string()), None)),
                "clz" if args.is_empty() => Ok((MirValue::Int((n as u64).leading_zeros() as i64), None)),
                "ctz" if args.is_empty() => Ok((MirValue::Int((n as u64).trailing_zeros() as i64), None)),
                "popcnt" if args.is_empty() => Ok((MirValue::Int((n as u64).count_ones() as i64), None)),
                "bswap" if args.is_empty() => Ok((MirValue::Int((n as u64).swap_bytes() as i64), None)),
                "rotl" if args.len() == 1 => {
                    let raw_k = args[0].as_i64()? as u32;
                    let res = match bits {
                        8 => truncate_to_int_width((n as u8).rotate_left(raw_k & 7) as i64, 8, signed),
                        16 => truncate_to_int_width((n as u16).rotate_left(raw_k & 15) as i64, 16, signed),
                        32 => truncate_to_int_width((n as u32).rotate_left(raw_k & 31) as i64, 32, signed),
                        _ => (n as u64).rotate_left(raw_k & 63) as i64,
                    };
                    Ok((MirValue::Int(res), None))
                }
                "rotr" if args.len() == 1 => {
                    let raw_k = args[0].as_i64()? as u32;
                    let res = match bits {
                        8 => truncate_to_int_width((n as u8).rotate_right(raw_k & 7) as i64, 8, signed),
                        16 => truncate_to_int_width((n as u16).rotate_right(raw_k & 15) as i64, 16, signed),
                        32 => truncate_to_int_width((n as u32).rotate_right(raw_k & 31) as i64, 32, signed),
                        _ => (n as u64).rotate_right(raw_k & 63) as i64,
                    };
                    Ok((MirValue::Int(res), None))
                }
                "wrapping_add" if args.len() == 1 => {
                    let b = args[0].as_i64()?;
                    Ok((MirValue::Int(truncate_to_int_width(n.wrapping_add(b), bits, signed)), None))
                }
                "wrapping_sub" if args.len() == 1 => {
                    let b = args[0].as_i64()?;
                    Ok((MirValue::Int(truncate_to_int_width(n.wrapping_sub(b), bits, signed)), None))
                }
                "wrapping_mul" if args.len() == 1 => {
                    let b = args[0].as_i64()?;
                    Ok((MirValue::Int(truncate_to_int_width(n.wrapping_mul(b), bits, signed)), None))
                }
                "saturating_add" | "saturating_sub" | "saturating_mul" if args.len() == 1 => {
                    let b = args[0].as_i64()?;
                    let res = eval_saturating_int_op(method, n, b, Some((bits, signed)))
                        .expect("matched saturating op");
                    Ok((MirValue::Int(res), None))
                }
                _ => Err(format!("unsupported method call `.{}` on Int", method)),
            }
        }
        MirValue::Float(x) => match method {
            "display" | "to_text" if args.is_empty() => {
                let clean = if x == 0.0 { 0.0 } else { x };
                Ok((MirValue::Text(format!("{}", clean)), None))
            }
            "to_bits" if args.is_empty() => Ok((MirValue::Int(x.to_bits() as i64), None)),
            "is_nan" if args.is_empty() => Ok((MirValue::Bool(x.is_nan()), None)),
            "is_finite" if args.is_empty() => Ok((MirValue::Bool(x.is_finite()), None)),
            "trunc_as_int" | "floor_as_int" | "ceil_as_int" | "round_as_int"
                if args.is_empty() =>
            {
                let res = if !(-9223372036854775808.0..9223372036854775808.0).contains(&x) {
                    MirValue::Enum {
                        enum_name: "Option".into(),
                        variant: "None".into(),
                        fields: Vec::new(),
                    }
                } else {
                    let v = match method {
                        "trunc_as_int" => x.trunc(),
                        "floor_as_int" => x.floor(),
                        "ceil_as_int" => x.ceil(),
                        _ => x.round(),
                    };
                    if !(-9223372036854775808.0..9223372036854775808.0).contains(&v) {
                        MirValue::Enum {
                            enum_name: "Option".into(),
                            variant: "None".into(),
                            fields: Vec::new(),
                        }
                    } else {
                        MirValue::Enum {
                            enum_name: "Option".into(),
                            variant: "Some".into(),
                            fields: vec![MirValue::Int(v as i64)],
                        }
                    }
                };
                Ok((res, None))
            }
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

pub(crate) fn eval_binop_with_width(
    op: &str,
    lhs: MirValue,
    rhs: MirValue,
    width: Option<(u8, bool)>,
    checked: bool,
) -> Result<MirValue, String> {
    if let (MirValue::Int(a), MirValue::Int(b)) = (&lhs, &rhs) {
        let (a, b) = (*a, *b);
        match (op, width) {
            ("Add" | "Sub" | "Mul", Some((64, false))) if !checked => {
                let (ua, ub) = (a as u64, b as u64);
                let out = match op {
                    "Add" => ua.wrapping_add(ub),
                    "Sub" => ua.wrapping_sub(ub),
                    _ => ua.wrapping_mul(ub),
                };
                return Ok(MirValue::Int(out as i64));
            }
            ("Add" | "Sub" | "Mul", Some((bits @ (8 | 16 | 32), signed))) if !checked => {
                let raw = match op {
                    "Add" => a.wrapping_add(b),
                    "Sub" => a.wrapping_sub(b),
                    _ => a.wrapping_mul(b),
                };
                return Ok(MirValue::Int(truncate_to_int_width(raw, bits, signed)));
            }
            ("Add" | "Sub" | "Mul", None | Some((64, true))) if !checked => {
                let raw = match op {
                    "Add" => a.wrapping_add(b),
                    "Sub" => a.wrapping_sub(b),
                    _ => a.wrapping_mul(b),
                };
                return Ok(MirValue::Int(raw));
            }
            ("Add" | "Sub" | "Mul", Some((64, false))) if checked => {
                let (ua, ub) = (a as u64, b as u64);
                let out = match op {
                    "Add" => ua.checked_add(ub),
                    "Sub" => ua.checked_sub(ub),
                    _ => ua.checked_mul(ub),
                };
                return out
                    .map(|v| MirValue::Int(v as i64))
                    .ok_or_else(|| {
                        format!(
                            "TAUT INTEGER OVERFLOW TRAP: unsigned 64-bit {} overflow ({}, {})",
                            op, ua, ub
                        )
                    });
            }
            ("Add" | "Sub" | "Mul", Some((bits @ (8 | 16 | 32), true))) if checked => {
                let lo = -(1i128 << (bits - 1));
                let hi = (1i128 << (bits - 1)) - 1;
                let res = match op {
                    "Add" => (a as i128) + (b as i128),
                    "Sub" => (a as i128) - (b as i128),
                    _ => (a as i128) * (b as i128),
                };
                if res < lo || res > hi {
                    return Err(format!(
                        "TAUT INTEGER OVERFLOW TRAP: signed {}-bit {} overflow ({}, {})",
                        bits, op, a, b
                    ));
                }
                return Ok(MirValue::Int(res as i64));
            }
            ("Add" | "Sub" | "Mul", Some((bits @ (8 | 16 | 32), false))) if checked => {
                let hi = (1u128 << bits) - 1;
                let (ua, ub) = (a as u64 as u128, b as u64 as u128);
                let res = match op {
                    "Add" => Some(ua + ub),
                    "Sub" => ua.checked_sub(ub),
                    _ => Some(ua * ub),
                };
                match res {
                    Some(v) if v <= hi => return Ok(MirValue::Int(v as i64)),
                    _ => {
                        return Err(format!(
                            "TAUT INTEGER OVERFLOW TRAP: unsigned {}-bit {} overflow ({}, {})",
                            bits, op, ua, ub
                        ));
                    }
                }
            }
            ("Div" | "Mod", Some((bits @ (8 | 16 | 32), true))) => {
                let min_v = -(1i64 << (bits - 1));
                if b == 0 || (a == min_v && b == -1) {
                    return Err(format!(
                        "TAUT INTEGER OVERFLOW TRAP: invalid signed {}-bit {} ({}, {})",
                        bits, op, a, b
                    ));
                }
                return Ok(MirValue::Int(if op == "Mod" {
                    a.wrapping_rem(b)
                } else {
                    a.wrapping_div(b)
                }));
            }
            ("Shl" | "Shr" | "UShr", Some((bits, signed))) if bits < 64 => {
                let limit = bits as i64;
                if !(0..limit).contains(&b) {
                    return Err(format!(
                        "TAUT INTEGER OVERFLOW TRAP: shift amount {} out of range 0..{} in MIR evaluator",
                        b, limit
                    ));
                }
                let out = match op {
                    "Shl" => truncate_to_int_width(a.wrapping_shl(b as u32), bits, signed),
                    "UShr" => {
                        let mask = (1u64 << (bits as u32)) - 1;
                        (((a as u64) & mask).wrapping_shr(b as u32)) as i64
                    }
                    _ => truncate_to_int_width(a, bits, signed).wrapping_shr(b as u32),
                };
                return Ok(MirValue::Int(out));
            }
            _ => {}
        }
    }
    eval_binop(op, lhs, rhs)
}

/// Evaluates binary32 (`Float32`) arithmetic and comparisons with exact IEEE-754 `f32` rounding,
/// matching Cranelift / LLVM / Kova `f32` hardware semantics (e.g. `(16777216.0 + 1.0) - 16777216.0 == 0.0`).
pub(crate) fn eval_f32_binop(op: &str, lhs: MirValue, rhs: MirValue) -> Result<MirValue, String> {
    match (op, lhs, rhs) {
        ("Add", MirValue::Float(a), MirValue::Float(b)) => {
            Ok(MirValue::Float(((a as f32) + (b as f32)) as f64))
        }
        ("Sub", MirValue::Float(a), MirValue::Float(b)) => {
            Ok(MirValue::Float(((a as f32) - (b as f32)) as f64))
        }
        ("Mul", MirValue::Float(a), MirValue::Float(b)) => {
            Ok(MirValue::Float(((a as f32) * (b as f32)) as f64))
        }
        ("Div", MirValue::Float(a), MirValue::Float(b)) => {
            Ok(MirValue::Float(((a as f32) / (b as f32)) as f64))
        }
        ("Mod", MirValue::Float(a), MirValue::Float(b)) => {
            Ok(MirValue::Float(((a as f32) % (b as f32)) as f64))
        }
        ("Lt", MirValue::Float(a), MirValue::Float(b)) => Ok(MirValue::Bool((a as f32) < (b as f32))),
        ("Le", MirValue::Float(a), MirValue::Float(b)) => Ok(MirValue::Bool((a as f32) <= (b as f32))),
        ("Gt", MirValue::Float(a), MirValue::Float(b)) => Ok(MirValue::Bool((a as f32) > (b as f32))),
        ("Ge", MirValue::Float(a), MirValue::Float(b)) => Ok(MirValue::Bool((a as f32) >= (b as f32))),
        ("Eq", MirValue::Float(a), MirValue::Float(b)) => Ok(MirValue::Bool((a as f32) == (b as f32))),
        ("Ne", MirValue::Float(a), MirValue::Float(b)) => Ok(MirValue::Bool((a as f32) != (b as f32))),
        (other, l, r) => Err(format!(
            "unsupported MIR Float32 binop `{}` on ({:?}, {:?})",
            other, l, r
        )),
    }
}

pub(crate) fn eval_binop(op: &str, lhs: MirValue, rhs: MirValue) -> Result<MirValue, String> {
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
        ("Mod", MirValue::Float(a), MirValue::Float(b)) => Ok(MirValue::Float(a % b)),
        ("Lt", MirValue::Float(a), MirValue::Float(b)) => Ok(MirValue::Bool(a < b)),
        ("Le", MirValue::Float(a), MirValue::Float(b)) => Ok(MirValue::Bool(a <= b)),
        ("Gt", MirValue::Float(a), MirValue::Float(b)) => Ok(MirValue::Bool(a > b)),
        ("Ge", MirValue::Float(a), MirValue::Float(b)) => Ok(MirValue::Bool(a >= b)),
        ("Lt", MirValue::Text(a), MirValue::Text(b)) => Ok(MirValue::Bool(a < b)),
        ("Le", MirValue::Text(a), MirValue::Text(b)) => Ok(MirValue::Bool(a <= b)),
        ("Gt", MirValue::Text(a), MirValue::Text(b)) => Ok(MirValue::Bool(a > b)),
        ("Ge", MirValue::Text(a), MirValue::Text(b)) => Ok(MirValue::Bool(a >= b)),
        ("Concat", MirValue::Text(a), MirValue::Text(b)) => Ok(MirValue::Text(format!("{}{}", a, b))),
        // Structural value equality across all Taut types (IEEE-754 for Float)
        ("Eq", MirValue::Float(a), MirValue::Float(b)) => Ok(MirValue::Bool(a == b)),
        ("Ne", MirValue::Float(a), MirValue::Float(b)) => Ok(MirValue::Bool(a != b)),
        ("Eq", l, r) => Ok(MirValue::Bool(l == r)),
        ("Ne", l, r) => Ok(MirValue::Bool(l != r)),
        (other, l, r) => Err(format!("unsupported MIR binop `{}` on ({:?}, {:?})", other, l, r)),
    }
}

pub(crate) fn mir_value_display(v: &MirValue) -> String {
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

pub(crate) fn mir_value_hash(v: &MirValue) -> i64 {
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

