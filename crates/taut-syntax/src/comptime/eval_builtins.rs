//! Built-in and function-call evaluation for compile-time (`comptime`) execution.

use super::eval::{Evaluator, expect_float, expect_int, expect_text, extract_attr_entry_field, extract_attr_named_arg};
use super::*;

impl<'a> Evaluator<'a> {
    #[inline(never)]
    fn eval_portable_builtin(&mut self, fname: &str, vals: &[CtVal]) -> Result<Option<CtVal>, Flow> {
        match fname {
            "str_concat" if vals.len() == 2 => {
                let a = expect_text(&vals[0])?;
                let b = expect_text(&vals[1])?;
                return Ok(Some(CtVal::Text(format!("{a}{b}"))));
            }
            "byte_to_text" if vals.len() == 1 => {
                let b = (expect_int(&vals[0])? & 0xFF) as u8;
                return Ok(Some(CtVal::Text(String::from_utf8_lossy(&[b]).into_owned())));
            }
            "int_to_float" if vals.len() == 1 => {
                return Ok(Some(CtVal::Float(expect_int(&vals[0])? as f64)));
            }
            "float_to_int" if vals.len() == 1 => {
                return Ok(Some(CtVal::Int(expect_float(&vals[0])? as i64)));
            }
            "f32_to_text" if vals.len() == 1 => {
                let v = expect_float(&vals[0])? as f32;
                let clean = if v == 0.0 { 0.0f32 } else { v };
                return Ok(Some(CtVal::Text(format!("{}", clean))));
            }
            "parse_int" if vals.len() == 1 => {
                let s = expect_text(&vals[0])?;
                return Ok(Some(CtVal::Int(s.trim().parse::<i64>().unwrap_or(0))));
            }
            "parse_float" if vals.len() == 1 => {
                let s = expect_text(&vals[0])?;
                return Ok(Some(CtVal::Float(s.trim().parse::<f64>().unwrap_or(f64::NAN))));
            }
            "parse_f32" if vals.len() == 1 => {
                let s = expect_text(&vals[0])?;
                return Ok(Some(CtVal::Float(s.trim().parse::<f32>().unwrap_or(f32::NAN) as f64)));
            }
            "float_is_nan" if vals.len() == 1 => {
                return Ok(Some(CtVal::Bool(expect_float(&vals[0])?.is_nan())));
            }
            "float_is_finite" if vals.len() == 1 => {
                return Ok(Some(CtVal::Bool(expect_float(&vals[0])?.is_finite())));
            }
            "clz" if vals.len() == 1 => {
                return Ok(Some(CtVal::Int((expect_int(&vals[0])? as u64).leading_zeros() as i64)));
            }
            "ctz" if vals.len() == 1 => {
                return Ok(Some(CtVal::Int((expect_int(&vals[0])? as u64).trailing_zeros() as i64)));
            }
            "popcnt" if vals.len() == 1 => {
                return Ok(Some(CtVal::Int((expect_int(&vals[0])? as u64).count_ones() as i64)));
            }
            "bswap16" if vals.len() == 1 => {
                return Ok(Some(CtVal::Int((expect_int(&vals[0])? as u16).swap_bytes() as i64)));
            }
            "bswap32" if vals.len() == 1 => {
                return Ok(Some(CtVal::Int((expect_int(&vals[0])? as u32).swap_bytes() as i64)));
            }
            "bswap64" if vals.len() == 1 => {
                return Ok(Some(CtVal::Int((expect_int(&vals[0])? as u64).swap_bytes() as i64)));
            }
            "rotl64" if vals.len() == 2 => {
                let x = expect_int(&vals[0])? as u64;
                let n = (expect_int(&vals[1])? as u32) & 63;
                return Ok(Some(CtVal::Int(x.rotate_left(n) as i64)));
            }
            "rotr64" if vals.len() == 2 => {
                let x = expect_int(&vals[0])? as u64;
                let n = (expect_int(&vals[1])? as u32) & 63;
                return Ok(Some(CtVal::Int(x.rotate_right(n) as i64)));
            }
            "ct_barrier_int" if vals.len() == 1 => {
                return Ok(Some(CtVal::Int(expect_int(&vals[0])?)));
            }
            "math_sqrt" | "gpu_sqrt" if vals.len() == 1 => {
                return Ok(Some(CtVal::Float(expect_float(&vals[0])?.sqrt())));
            }
            "math_exp" | "gpu_exp" if vals.len() == 1 => {
                return Ok(Some(CtVal::Float(expect_float(&vals[0])?.exp())));
            }
            "math_log" if vals.len() == 1 => {
                return Ok(Some(CtVal::Float(expect_float(&vals[0])?.ln())));
            }
            "math_sin" | "gpu_sin" if vals.len() == 1 => {
                return Ok(Some(CtVal::Float(expect_float(&vals[0])?.sin())));
            }
            "math_cos" | "gpu_cos" if vals.len() == 1 => {
                return Ok(Some(CtVal::Float(expect_float(&vals[0])?.cos())));
            }
            "math_tanh" | "gpu_tanh" if vals.len() == 1 => {
                return Ok(Some(CtVal::Float(expect_float(&vals[0])?.tanh())));
            }
            "math_pow" | "gpu_pow" if vals.len() == 2 => {
                return Ok(Some(CtVal::Float(expect_float(&vals[0])?.powf(expect_float(&vals[1])?))));
            }
            "math_fma" | "gpu_fma" if vals.len() == 3 => {
                return Ok(Some(CtVal::Float(
                    expect_float(&vals[0])?.mul_add(expect_float(&vals[1])?, expect_float(&vals[2])?),
                )));
            }
            "buf_new" if vals.is_empty() => {
                self.bufs.push(Vec::new());
                return Ok(Some(CtVal::Int(self.bufs.len() as i64)));
            }
            "builder_new" if vals.is_empty() => {
                self.bufs.push(Vec::new());
                let mut flds = BTreeMap::new();
                flds.insert("handle".into(), CtVal::Int(self.bufs.len() as i64));
                return Ok(Some(CtVal::Record {
                    name: "TextBuilder".into(),
                    fields: flds,
                }));
            }
            "buf_push_str" if vals.len() == 2 => {
                let h = expect_int(&vals[0])?;
                let s = expect_text(&vals[1])?;
                if h >= 1 && (h as usize) <= self.bufs.len() {
                    let b = &mut self.bufs[(h - 1) as usize];
                    b.extend_from_slice(s.as_bytes());
                    return Ok(Some(CtVal::Int(b.len() as i64)));
                }
                return Ok(Some(CtVal::Int(0)));
            }
            "buf_push_slice" if vals.len() == 4 => {
                let h = expect_int(&vals[0])?;
                let s = expect_text(&vals[1])?;
                let st = expect_int(&vals[2])?.clamp(0, s.len() as i64) as usize;
                let en = expect_int(&vals[3])?.clamp(st as i64, s.len() as i64) as usize;
                if h >= 1 && (h as usize) <= self.bufs.len() {
                    let b = &mut self.bufs[(h - 1) as usize];
                    b.extend_from_slice(&s.as_bytes()[st..en]);
                    return Ok(Some(CtVal::Int(b.len() as i64)));
                }
                return Ok(Some(CtVal::Int(0)));
            }
            "buf_push_bytes_range" if vals.len() == 4 => {
                let h = expect_int(&vals[0])?;
                let CtVal::Bytes(src) = &vals[1] else {
                    return Err(Flow::Err("buf_push_bytes_range expects Bytes".into()));
                };
                let st = expect_int(&vals[2])?.clamp(0, src.len() as i64) as usize;
                let en = expect_int(&vals[3])?.clamp(st as i64, src.len() as i64) as usize;
                if h >= 1 && (h as usize) <= self.bufs.len() {
                    let b = &mut self.bufs[(h - 1) as usize];
                    b.extend_from_slice(&src[st..en]);
                    return Ok(Some(CtVal::Int(b.len() as i64)));
                }
                return Ok(Some(CtVal::Int(0)));
            }
            "buf_push_byte" if vals.len() == 2 => {
                let h = expect_int(&vals[0])?;
                let bv = (expect_int(&vals[1])? & 0xFF) as u8;
                if h >= 1 && (h as usize) <= self.bufs.len() {
                    let b = &mut self.bufs[(h - 1) as usize];
                    b.push(bv);
                    return Ok(Some(CtVal::Int(b.len() as i64)));
                }
                return Ok(Some(CtVal::Int(0)));
            }
            "buf_push_int" if vals.len() == 2 => {
                let h = expect_int(&vals[0])?;
                let iv = expect_int(&vals[1])?;
                if h >= 1 && (h as usize) <= self.bufs.len() {
                    let b = &mut self.bufs[(h - 1) as usize];
                    b.extend_from_slice(iv.to_string().as_bytes());
                    return Ok(Some(CtVal::Int(b.len() as i64)));
                }
                return Ok(Some(CtVal::Int(0)));
            }
            "buf_finish" if vals.len() == 1 => {
                let h = expect_int(&vals[0])?;
                if h >= 1 && (h as usize) <= self.bufs.len() {
                    let raw = std::mem::take(&mut self.bufs[(h - 1) as usize]);
                    return Ok(Some(CtVal::Text(String::from_utf8_lossy(&raw).into_owned())));
                }
                return Ok(Some(CtVal::Text(String::new())));
            }
            "bytes_new" if vals.len() == 1 => {
                let cap = expect_int(&vals[0])?.max(0) as usize;
                return Ok(Some(CtVal::Bytes(Box::new(Vec::with_capacity(cap.min(1 << 20))))));
            }
            "bytes_filled" if vals.len() == 2 => {
                let n = expect_int(&vals[0])?.max(0) as usize;
                let fill = (expect_int(&vals[1])? & 0xFF) as u8;
                return Ok(Some(CtVal::Bytes(Box::new(vec![fill; n]))));
            }
            "bytes_len" if vals.len() == 1 => match &vals[0] {
                CtVal::Bytes(bs) => return Ok(Some(CtVal::Int(bs.len() as i64))),
                other => return Err(Flow::Err(format!("bytes_len expects Bytes, got {:?}", other))),
            },
            "bytes_get" if vals.len() == 2 => match &vals[0] {
                CtVal::Bytes(bs) => {
                    let idx = expect_int(&vals[1])?;
                    let v = if idx >= 0 && (idx as usize) < bs.len() {
                        bs[idx as usize] as i64
                    } else {
                        0
                    };
                    return Ok(Some(CtVal::Int(v)));
                }
                other => return Err(Flow::Err(format!("bytes_get expects Bytes, got {:?}", other))),
            },
            "bytes_set" if vals.len() == 3 => match &vals[0] {
                CtVal::Bytes(bs) => {
                    let mut out = bs.as_ref().clone();
                    let idx = expect_int(&vals[1])?;
                    let bv = (expect_int(&vals[2])? & 0xFF) as u8;
                    if idx >= 0 && (idx as usize) < out.len() {
                        out[idx as usize] = bv;
                    }
                    return Ok(Some(CtVal::Bytes(Box::new(out))));
                }
                other => return Err(Flow::Err(format!("bytes_set expects Bytes, got {:?}", other))),
            },
            "bytes_push" if vals.len() == 2 => match &vals[0] {
                CtVal::Bytes(bs) => {
                    let mut out = bs.as_ref().clone();
                    out.push((expect_int(&vals[1])? & 0xFF) as u8);
                    return Ok(Some(CtVal::Bytes(Box::new(out))));
                }
                other => return Err(Flow::Err(format!("bytes_push expects Bytes, got {:?}", other))),
            },
            "bytes_read_u16_le" | "bytes_read_u16_be" if vals.len() == 2 => match &vals[0] {
                CtVal::Bytes(bs) => {
                    let off = expect_int(&vals[1])?;
                    let v = if off >= 0 && (off as usize) + 2 <= bs.len() {
                        let s = &bs[off as usize..(off as usize) + 2];
                        if fname.ends_with("_le") {
                            u16::from_le_bytes([s[0], s[1]]) as i64
                        } else {
                            u16::from_be_bytes([s[0], s[1]]) as i64
                        }
                    } else {
                        0
                    };
                    return Ok(Some(CtVal::Int(v)));
                }
                other => return Err(Flow::Err(format!("{fname} expects Bytes, got {:?}", other))),
            },
            "bytes_read_u32_le" | "bytes_read_u32_be" if vals.len() == 2 => match &vals[0] {
                CtVal::Bytes(bs) => {
                    let off = expect_int(&vals[1])?;
                    let v = if off >= 0 && (off as usize) + 4 <= bs.len() {
                        let s = &bs[off as usize..(off as usize) + 4];
                        if fname.ends_with("_le") {
                            u32::from_le_bytes([s[0], s[1], s[2], s[3]]) as i64
                        } else {
                            u32::from_be_bytes([s[0], s[1], s[2], s[3]]) as i64
                        }
                    } else {
                        0
                    };
                    return Ok(Some(CtVal::Int(v)));
                }
                other => return Err(Flow::Err(format!("{fname} expects Bytes, got {:?}", other))),
            },
            "bytes_read_u64_le" | "bytes_read_u64_be" if vals.len() == 2 => match &vals[0] {
                CtVal::Bytes(bs) => {
                    let off = expect_int(&vals[1])?;
                    let v = if off >= 0 && (off as usize) + 8 <= bs.len() {
                        let mut arr = [0u8; 8];
                        arr.copy_from_slice(&bs[off as usize..(off as usize) + 8]);
                        if fname.ends_with("_le") {
                            u64::from_le_bytes(arr) as i64
                        } else {
                            u64::from_be_bytes(arr) as i64
                        }
                    } else {
                        0
                    };
                    return Ok(Some(CtVal::Int(v)));
                }
                other => return Err(Flow::Err(format!("{fname} expects Bytes, got {:?}", other))),
            },
            "bytes_write_u16_le" | "bytes_write_u16_be" if vals.len() == 3 => match &vals[0] {
                CtVal::Bytes(bs) => {
                    let mut out = bs.as_ref().clone();
                    let off = expect_int(&vals[1])?;
                    let val = expect_int(&vals[2])? as u16;
                    if off >= 0 && (off as usize) + 2 <= out.len() {
                        let enc = if fname.ends_with("_le") { val.to_le_bytes() } else { val.to_be_bytes() };
                        out[off as usize..(off as usize) + 2].copy_from_slice(&enc);
                    }
                    return Ok(Some(CtVal::Bytes(Box::new(out))));
                }
                other => return Err(Flow::Err(format!("{fname} expects Bytes, got {:?}", other))),
            },
            "bytes_write_u32_le" | "bytes_write_u32_be" if vals.len() == 3 => match &vals[0] {
                CtVal::Bytes(bs) => {
                    let mut out = bs.as_ref().clone();
                    let off = expect_int(&vals[1])?;
                    let val = expect_int(&vals[2])? as u32;
                    if off >= 0 && (off as usize) + 4 <= out.len() {
                        let enc = if fname.ends_with("_le") { val.to_le_bytes() } else { val.to_be_bytes() };
                        out[off as usize..(off as usize) + 4].copy_from_slice(&enc);
                    }
                    return Ok(Some(CtVal::Bytes(Box::new(out))));
                }
                other => return Err(Flow::Err(format!("{fname} expects Bytes, got {:?}", other))),
            },
            "bytes_write_u64_le" | "bytes_write_u64_be" if vals.len() == 3 => match &vals[0] {
                CtVal::Bytes(bs) => {
                    let mut out = bs.as_ref().clone();
                    let off = expect_int(&vals[1])?;
                    let val = expect_int(&vals[2])? as u64;
                    if off >= 0 && (off as usize) + 8 <= out.len() {
                        let enc = if fname.ends_with("_le") { val.to_le_bytes() } else { val.to_be_bytes() };
                        out[off as usize..(off as usize) + 8].copy_from_slice(&enc);
                    }
                    return Ok(Some(CtVal::Bytes(Box::new(out))));
                }
                other => return Err(Flow::Err(format!("{fname} expects Bytes, got {:?}", other))),
            },
            "bytes_slice" if vals.len() == 3 => match &vals[0] {
                CtVal::Bytes(bs) => {
                    let st = expect_int(&vals[1])?.clamp(0, bs.len() as i64) as usize;
                    let en = expect_int(&vals[2])?.clamp(st as i64, bs.len() as i64) as usize;
                    return Ok(Some(CtVal::BytesSlice(Box::new((bs.as_ref().clone(), st, en - st)))));
                }
                other => return Err(Flow::Err(format!("bytes_slice expects Bytes, got {:?}", other))),
            },
            "slice_len" if vals.len() == 1 => match &vals[0] {
                CtVal::BytesSlice(sl) => return Ok(Some(CtVal::Int(sl.2 as i64))),
                other => return Err(Flow::Err(format!("slice_len expects BytesSlice, got {:?}", other))),
            },
            "slice_get" if vals.len() == 2 => match &vals[0] {
                CtVal::BytesSlice(sl) => {
                    let idx = expect_int(&vals[1])?;
                    let v = if idx >= 0 && (idx as usize) < sl.2 {
                        sl.0[sl.1 + idx as usize] as i64
                    } else {
                        0
                    };
                    return Ok(Some(CtVal::Int(v)));
                }
                other => return Err(Flow::Err(format!("slice_get expects BytesSlice, got {:?}", other))),
            },
            "bytes_to_text" if vals.len() == 1 => match &vals[0] {
                CtVal::Bytes(bs) => return Ok(Some(CtVal::Text(String::from_utf8_lossy(bs).into_owned()))),
                other => return Err(Flow::Err(format!("bytes_to_text expects Bytes, got {:?}", other))),
            },
            "bytes_slice_to_text" if vals.len() == 3 => match &vals[0] {
                CtVal::Bytes(bs) => {
                    let st = expect_int(&vals[1])?.clamp(0, bs.len() as i64) as usize;
                    let en = expect_int(&vals[2])?.clamp(st as i64, bs.len() as i64) as usize;
                    return Ok(Some(CtVal::Text(String::from_utf8_lossy(&bs[st..en]).into_owned())));
                }
                other => return Err(Flow::Err(format!("bytes_slice_to_text expects Bytes, got {:?}", other))),
            },
            "bytes_eq_range" if vals.len() == 5 => match (&vals[0], &vals[2]) {
                (CtVal::Bytes(a), CtVal::Bytes(b)) => {
                    let ao = expect_int(&vals[1])?;
                    let bo = expect_int(&vals[3])?;
                    let n = expect_int(&vals[4])?;
                    let eq = if n <= 0 { true } else if ao < 0 || bo < 0 { false } else {
                        let (au, bu, nu) = (ao as usize, bo as usize, n as usize);
                        au + nu <= a.len() && bu + nu <= b.len() && a[au..au + nu] == b[bu..bu + nu]
                    };
                    return Ok(Some(CtVal::Bool(eq)));
                }
                _ => return Err(Flow::Err("bytes_eq_range expects (Bytes, Int, Bytes, Int, Int)".into())),
            },
            "bytes_eq_text_range" if vals.len() == 4 => match &vals[0] {
                CtVal::Bytes(b) => {
                    let off = expect_int(&vals[1])?;
                    let n = expect_int(&vals[2])?;
                    let s = expect_text(&vals[3])?;
                    let sb = s.as_bytes();
                    let eq = if n != sb.len() as i64 { false } else if n <= 0 { true } else if off < 0 { false } else {
                        let (ou, nu) = (off as usize, n as usize);
                        ou + nu <= b.len() && &b[ou..ou + nu] == sb
                    };
                    return Ok(Some(CtVal::Bool(eq)));
                }
                _ => return Err(Flow::Err("bytes_eq_text_range expects Bytes".into())),
            },
            "bytes_copy_range" if vals.len() == 5 => match (&vals[0], &vals[2]) {
                (CtVal::Bytes(dst), CtVal::Bytes(src)) => {
                    let mut out = dst.as_ref().clone();
                    let doff = expect_int(&vals[1])?;
                    let soff = expect_int(&vals[3])?;
                    let n = expect_int(&vals[4])?;
                    if n > 0 && doff >= 0 && soff >= 0 {
                        let (du, su, nu) = (doff as usize, soff as usize, n as usize);
                        if du + nu <= out.len() && su + nu <= src.len() {
                            out[du..du + nu].copy_from_slice(&src[su..su + nu]);
                        }
                    }
                    return Ok(Some(CtVal::Bytes(Box::new(out))));
                }
                _ => return Err(Flow::Err("bytes_copy_range expects Bytes".into())),
            },
            "bytes_append" if vals.len() == 2 => match (&vals[0], &vals[1]) {
                (CtVal::Bytes(dst), CtVal::Bytes(src)) => {
                    let mut out = dst.as_ref().clone();
                    out.extend_from_slice(src);
                    return Ok(Some(CtVal::Bytes(Box::new(out))));
                }
                _ => return Err(Flow::Err("bytes_append expects (Bytes, Bytes)".into())),
            },
            "bytes_push_text" if vals.len() == 2 => match &vals[0] {
                CtVal::Bytes(dst) => {
                    let s = expect_text(&vals[1])?;
                    let mut out = dst.as_ref().clone();
                    out.extend_from_slice(s.as_bytes());
                    return Ok(Some(CtVal::Bytes(Box::new(out))));
                }
                _ => return Err(Flow::Err("bytes_push_text expects (Bytes, Text)".into())),
            },
            "bytes_append_range" if vals.len() == 4 => match (&vals[0], &vals[1]) {
                (CtVal::Bytes(dst), CtVal::Bytes(src)) => {
                    let mut start = expect_int(&vals[2])?;
                    let mut count = expect_int(&vals[3])?;
                    let mut out = dst.as_ref().clone();
                    if start < 0 {
                        count += start;
                        start = 0;
                    }
                    if count > 0 && (start as usize) < src.len() {
                        let s = start as usize;
                        let n = (count as usize).min(src.len() - s);
                        out.extend_from_slice(&src[s..s + n]);
                    }
                    return Ok(Some(CtVal::Bytes(Box::new(out))));
                }
                _ => return Err(Flow::Err("bytes_append_range expects (Bytes, Bytes, Int, Int)".into())),
            },
            "bytes_clear" if vals.len() == 1 => match &vals[0] {
                CtVal::Bytes(_) => return Ok(Some(CtVal::Bytes(Box::new(Vec::new())))),
                _ => return Err(Flow::Err("bytes_clear expects Bytes".into())),
            },
            "bytes_push_u16_le" if vals.len() == 2 => match &vals[0] {
                CtVal::Bytes(dst) => {
                    let v = expect_int(&vals[1])? as u16;
                    let mut out = dst.as_ref().clone();
                    out.extend_from_slice(&v.to_le_bytes());
                    return Ok(Some(CtVal::Bytes(Box::new(out))));
                }
                _ => return Err(Flow::Err("bytes_push_u16_le expects (Bytes, Int)".into())),
            },
            "bytes_push_u16_be" if vals.len() == 2 => match &vals[0] {
                CtVal::Bytes(dst) => {
                    let v = expect_int(&vals[1])? as u16;
                    let mut out = dst.as_ref().clone();
                    out.extend_from_slice(&v.to_be_bytes());
                    return Ok(Some(CtVal::Bytes(Box::new(out))));
                }
                _ => return Err(Flow::Err("bytes_push_u16_be expects (Bytes, Int)".into())),
            },
            "bytes_push_u32_le" if vals.len() == 2 => match &vals[0] {
                CtVal::Bytes(dst) => {
                    let v = expect_int(&vals[1])? as u32;
                    let mut out = dst.as_ref().clone();
                    out.extend_from_slice(&v.to_le_bytes());
                    return Ok(Some(CtVal::Bytes(Box::new(out))));
                }
                _ => return Err(Flow::Err("bytes_push_u32_le expects (Bytes, Int)".into())),
            },
            "bytes_push_u32_be" if vals.len() == 2 => match &vals[0] {
                CtVal::Bytes(dst) => {
                    let v = expect_int(&vals[1])? as u32;
                    let mut out = dst.as_ref().clone();
                    out.extend_from_slice(&v.to_be_bytes());
                    return Ok(Some(CtVal::Bytes(Box::new(out))));
                }
                _ => return Err(Flow::Err("bytes_push_u32_be expects (Bytes, Int)".into())),
            },
            "bytes_push_u64_le" if vals.len() == 2 => match &vals[0] {
                CtVal::Bytes(dst) => {
                    let v = expect_int(&vals[1])? as u64;
                    let mut out = dst.as_ref().clone();
                    out.extend_from_slice(&v.to_le_bytes());
                    return Ok(Some(CtVal::Bytes(Box::new(out))));
                }
                _ => return Err(Flow::Err("bytes_push_u64_le expects (Bytes, Int)".into())),
            },
            "bytes_push_u64_be" if vals.len() == 2 => match &vals[0] {
                CtVal::Bytes(dst) => {
                    let v = expect_int(&vals[1])? as u64;
                    let mut out = dst.as_ref().clone();
                    out.extend_from_slice(&v.to_be_bytes());
                    return Ok(Some(CtVal::Bytes(Box::new(out))));
                }
                _ => return Err(Flow::Err("bytes_push_u64_be expects (Bytes, Int)".into())),
            },
            "list_slice" if vals.len() == 3 => match &vals[0] {
                CtVal::List(xs) => {
                    let len = xs.len() as i64;
                    let st = expect_int(&vals[1])?.clamp(0, len) as usize;
                    let en = expect_int(&vals[2])?.clamp(0, len) as usize;
                    let out = if st < en { xs[st..en].to_vec() } else { Vec::new() };
                    return Ok(Some(CtVal::List(out)));
                }
                _ => return Err(Flow::Err("list_slice expects (List, Int, Int)".into())),
            },
            "list_filled" if vals.len() == 2 => {
                let n = expect_int(&vals[0])?;
                let count = if n < 0 { 0 } else { n as usize };
                if count > 1_000_000 {
                    return Err(Flow::Err("list_filled count exceeds comptime limit".into()));
                }
                return Ok(Some(CtVal::List(vec![vals[1].clone(); count])));
            }
            "list_pop_shrink" if vals.len() == 1 => match &vals[0] {
                CtVal::List(xs) => {
                    let mut out = xs.clone();
                    out.pop();
                    return Ok(Some(CtVal::List(out)));
                }
                _ => return Err(Flow::Err("list_pop_shrink expects List".into())),
            },
            "list_clear" if vals.len() == 1 => match &vals[0] {
                CtVal::List(_) => return Ok(Some(CtVal::List(Vec::new()))),
                _ => return Err(Flow::Err("list_clear expects List".into())),
            },
            "list_extend" if vals.len() == 2 => match (&vals[0], &vals[1]) {
                (CtVal::List(xs), CtVal::List(ys)) => {
                    let mut out = xs.clone();
                    out.extend(ys.iter().cloned());
                    return Ok(Some(CtVal::List(out)));
                }
                _ => return Err(Flow::Err("list_extend expects (List, List)".into())),
            },
            "text_to_bytes" if vals.len() == 1 => {
                let s = expect_text(&vals[0])?;
                return Ok(Some(CtVal::Bytes(Box::new(s.as_bytes().to_vec()))));
            }
            _ => Ok(None),
        }
    }

    #[inline(never)]
    fn eval_call_builtins(
        &mut self,
        fname: &str,
        vals: &mut Vec<CtVal>,
        callee_span: Span,
    ) -> Result<Option<CtVal>, Flow> {
        if let Some(res) = self.eval_portable_builtin(fname, vals)? {
            return Ok(Some(res));
        }
        match fname {
            "f32_from_bits" if vals.len() == 1 => {
                let bits = expect_int(&vals[0])? as u32;
                return Ok(Some(CtVal::Float(f32::from_bits(bits) as f64)));
            }
            "f32_to_bits" if vals.len() == 1 => {
                let f = match &vals[0] {
                    CtVal::Float(x) => *x as f32,
                    CtVal::Int(n) => *n as f32,
                    other => return Err(Flow::Err(format!("f32_to_bits expects float, got {:?}", other))),
                };
                return Ok(Some(CtVal::Int(f.to_bits() as i64)));
            }
            "f64_from_bits" if vals.len() == 1 => {
                let bits = expect_int(&vals[0])? as u64;
                return Ok(Some(CtVal::Float(f64::from_bits(bits))));
            }
            "f64_to_bits" | "float_bits" if vals.len() == 1 => {
                let f = match &vals[0] {
                    CtVal::Float(x) => *x,
                    CtVal::Int(n) => *n as f64,
                    other => return Err(Flow::Err(format!("f64_to_bits expects float, got {:?}", other))),
                };
                return Ok(Some(CtVal::Int(f.to_bits() as i64)));
            }
            "fns_with_attr" | "annotated_fns" if vals.len() == 1 => {
                self.used_whole_program_reflection = true;
                let aname = expect_text(&vals[0])?;
                return Ok(Some(CtVal::List(self.ctx.fns_with_attr_of_program(&aname))));
            }
            "all_fns" if vals.is_empty() => {
                self.used_whole_program_reflection = true;
                return Ok(Some(CtVal::List(self.ctx.all_fns_of_program())));
            }
            "records_with_attr" if vals.len() == 1 => {
                self.used_whole_program_reflection = true;
                let aname = expect_text(&vals[0])?;
                return Ok(Some(CtVal::List(self.ctx.records_with_attr_of_program(&aname))));
            }
            "enums_with_attr" if vals.len() == 1 => {
                self.used_whole_program_reflection = true;
                let aname = expect_text(&vals[0])?;
                return Ok(Some(CtVal::List(self.ctx.enums_with_attr_of_program(&aname))));
            }
            "types_with_attr" if vals.len() == 1 => {
                self.used_whole_program_reflection = true;
                let aname = expect_text(&vals[0])?;
                return Ok(Some(CtVal::List(self.ctx.types_with_attr_of_program(&aname))));
            }
            "impls_with_attr" if vals.len() == 1 => {
                self.used_whole_program_reflection = true;
                let aname = expect_text(&vals[0])?;
                return Ok(Some(CtVal::List(self.ctx.impls_with_attr_of_program(&aname))));
            }
            "all_impls" if vals.is_empty() => {
                self.used_whole_program_reflection = true;
                return Ok(Some(CtVal::List(self.ctx.all_impls_of_program())));
            }
            "callees_of" if vals.len() == 1 => {
                self.used_whole_program_reflection = true;
                return Ok(Some(CtVal::List(self.ctx.callees_of_val(&vals[0]))));
            }
            "all_records" if vals.is_empty() => {
                self.used_whole_program_reflection = true;
                return Ok(Some(CtVal::List(self.ctx.all_records_of_program())));
            }
            "all_enums" if vals.is_empty() => {
                self.used_whole_program_reflection = true;
                return Ok(Some(CtVal::List(self.ctx.all_enums_of_program())));
            }
            "type_info_of" if vals.len() == 1 => {
                self.used_whole_program_reflection = true;
                let tname = expect_text(&vals[0])?;
                return Ok(Some(self.ctx.type_info_val(&TypeExpr::Named {
                    name: tname,
                    version: None,
                    args: Vec::new(),
                    span: callee_span,
                })));
            }
            "type_of" if vals.len() == 1 => {
                let src = expect_text(&vals[0])?;
                let ty = parse_type_str(&src, callee_span.file_id)
                    .map_err(|e| Flow::Err(format!("type_of(`{}`) parse error: {}", src, e)))?;
                return Ok(Some(CtVal::Type(ty)));
            }
            "parse_expr" if vals.len() == 1 => {
                let src = expect_text(&vals[0])?;
                let e = parse_expr_str(&src, callee_span.file_id)
                    .map_err(|e| Flow::Err(format!("parse_expr(`{}`) parse error: {}", src, e)))?;
                return Ok(Some(CtVal::QuoteExpr(Block {
                    stmts: Vec::new(),
                    tail: Some(Box::new(e)),
                    span: callee_span,
                })));
            }
            "parse_items" if vals.len() == 1 => {
                let src = expect_text(&vals[0])?;
                if src.trim().is_empty() {
                    return Ok(Some(CtVal::QuoteItems(Vec::new())));
                }
                let p = parse_with_file_id(&src, callee_span.file_id)
                    .map_err(|e| Flow::Err(format!("parse_items parse error: {}", e)))?;
                return Ok(Some(CtVal::QuoteItems(p.items)));
            }
            "type_alias_info" if vals.len() == 1 => {
                let tname = expect_text(&vals[0])?;
                return Ok(Some(self.ctx.type_alias_info_val(&tname)));
            }
            "type_generic_parts" if vals.len() == 1 => {
                let src = expect_text(&vals[0])?;
                let (head, gargs) = match parse_type_str(&src, callee_span.file_id) {
                    Ok(TypeExpr::Named { name, args, .. }) => (
                        name,
                        args.iter()
                            .map(|a| CtVal::Text(a.display_name()))
                            .collect::<Vec<_>>(),
                    ),
                    _ => (src, Vec::new()),
                };
                let mut m = BTreeMap::new();
                m.insert("head".into(), CtVal::Text(head));
                m.insert("args".into(), CtVal::List(gargs));
                return Ok(Some(CtVal::Record {
                    name: "TypeParts".into(),
                    fields: m,
                }));
            }
            "extract_const_bounds" if vals.len() == 1 => {
                let src = expect_text(&vals[0])?;
                let (mn, mx) = if src.trim().is_empty() {
                    (None, None)
                } else {
                    parse_expr_str(&src, callee_span.file_id)
                        .map(|e| extract_const_int_bounds(&e))
                        .unwrap_or((None, None))
                };
                let mut m = BTreeMap::new();
                m.insert("has_min".into(), CtVal::Bool(mn.is_some()));
                m.insert("min_val".into(), CtVal::Int(mn.unwrap_or(0)));
                m.insert("has_max".into(), CtVal::Bool(mx.is_some()));
                m.insert("max_val".into(), CtVal::Int(mx.unwrap_or(0)));
                return Ok(Some(CtVal::Record {
                    name: "IntBounds".into(),
                    fields: m,
                }));
            }
            "subst_ident_src" if vals.len() == 3 => {
                let src = expect_text(&vals[0])?;
                let from = expect_text(&vals[1])?;
                let to = expect_text(&vals[2])?;
                let mut repl = BTreeMap::new();
                repl.insert(from, to);
                let out = match parse_expr_str(&src, callee_span.file_id) {
                    Ok(e) => format_expr_src(&subst_ident_in_expr(&e, &repl)),
                    Err(_) => src,
                };
                return Ok(Some(CtVal::Text(out)));
            }
            "subst_ident_map_src" if vals.len() == 3 => {
                let src = expect_text(&vals[0])?;
                let CtVal::List(froms) = &vals[1] else {
                    return Err(Flow::Err("subst_ident_map_src expects List[Text] as 2nd arg".into()));
                };
                let CtVal::List(tos) = &vals[2] else {
                    return Err(Flow::Err("subst_ident_map_src expects List[Text] as 3rd arg".into()));
                };
                let mut repl = BTreeMap::new();
                for (f, t) in froms.iter().zip(tos.iter()) {
                    repl.insert(expect_text(f)?, expect_text(t)?);
                }
                let out = match parse_expr_str(&src, callee_span.file_id) {
                    Ok(e) => format_expr_src(&subst_ident_in_expr(&e, &repl)),
                    Err(_) => src,
                };
                return Ok(Some(CtVal::Text(out)));
            }
            "offset_of" | "offset_of_c" if vals.len() == 2 => {
                let tname = match &vals[0] {
                    CtVal::Type(t) => t.display_name(),
                    CtVal::Text(s) => s.clone(),
                    other => {
                        return Err(Flow::Err(format!(
                            "offset_of expects a Type or Text type name as first arg, got {:?}",
                            other
                        )));
                    }
                };
                let field_name = expect_text(&vals[1])?;
                return match self.ctx.layout.offset_of(&tname, &field_name) {
                    Some(off) => Ok(Some(CtVal::Int(off as i64))),
                    None => Err(Flow::Err(format!(
                        "unknown field `{}` on type `{}` in comptime offset_of",
                        field_name, tname
                    ))),
                };
            }
            "has_attr" if vals.len() == 2 => {
                let target = expect_text(&vals[1])?;
                let found = match &vals[0] {
                    CtVal::Record { fields, .. } => match fields.get("attrs") {
                        Some(CtVal::List(xs)) => xs
                            .iter()
                            .any(|x| matches!(x, CtVal::Text(s) if s == &target)),
                        _ => false,
                    },
                    _ => false,
                };
                return Ok(Some(CtVal::Bool(found)));
            }
            "attr_arg" if vals.len() == 2 => {
                let target = expect_text(&vals[1])?;
                let found = extract_attr_entry_field(&vals[0], &target, "arg")
                    .and_then(|v| match v {
                        CtVal::Text(s) => Some(s),
                        _ => None,
                    })
                    .unwrap_or_default();
                return Ok(Some(CtVal::Text(found)));
            }
            "attr_args" if vals.len() == 2 => {
                let target = expect_text(&vals[1])?;
                let found = extract_attr_entry_field(&vals[0], &target, "args")
                    .and_then(|v| match v {
                        CtVal::List(xs) => Some(xs),
                        _ => None,
                    })
                    .unwrap_or_default();
                return Ok(Some(CtVal::List(found)));
            }
            "attr_named_arg" if vals.len() == 3 => {
                let target = expect_text(&vals[1])?;
                let key = expect_text(&vals[2])?;
                let found = extract_attr_named_arg(&vals[0], &target, &key).unwrap_or_default();
                return Ok(Some(CtVal::Text(found)));
            }
            "compile_error" if vals.len() == 1 => {
                let msg = expect_text(&vals[0])?;
                return Err(Flow::Err(format!("compile_error: {}", msg)));
            }
            "compile_error_at" if vals.len() == 3 || vals.len() == 4 => {
                self.used_whole_program_reflection = true;
                let span = ctval_to_span(&vals[0]);
                let code = expect_text(&vals[1])?;
                let message = expect_text(&vals[2])?;
                let mut notes = Vec::new();
                if vals.len() == 4 {
                    if let CtVal::List(ns) = &vals[3] {
                        for n in ns {
                            notes.push(expect_text(n)?);
                        }
                    }
                }
                self.diagnostics.push(ComptimeDiagnostic {
                    code,
                    message,
                    span,
                    notes,
                    is_warning: false,
                });
                return Ok(Some(CtVal::Unit));
            }
            "comptime_emit_artifact" if vals.len() == 2 => {
                self.used_whole_program_reflection = true;
                let key = expect_text(&vals[0])?;
                let payload = expect_text(&vals[1])?;
                merge_comptime_artifact(&mut self.artifacts, key, payload);
                return Ok(Some(CtVal::Unit));
            }
            "parse_int_or" if vals.len() == 2 => {
                let s = expect_text(&vals[0])?;
                let fallback = expect_int(&vals[1])?;
                let parsed = s.trim().parse::<i64>().unwrap_or(fallback);
                return Ok(Some(CtVal::Int(parsed)));
            }
            "json_escape" if vals.len() == 1 => {
                let s = expect_text(&vals[0])?;
                return Ok(Some(CtVal::Text(json_escape_str(&s))));
            }
            "comptime_assert" if vals.len() == 2 => {
                let ok = matches!(vals[0], CtVal::Bool(true));
                let msg = expect_text(&vals[1])?;
                if !ok {
                    return Err(Flow::Err(format!("comptime assertion failed: {}", msg)));
                }
                return Ok(Some(CtVal::Unit));
            }
            "join" if vals.len() == 2 => {
                let sep = expect_text(&vals[1])?;
                let CtVal::List(xs) = &vals[0] else {
                    return Err(Flow::Err("join() expects List[Text] in comptime".into()));
                };
                let mut parts = Vec::with_capacity(xs.len());
                for x in xs {
                    parts.push(expect_text(x)?);
                }
                return Ok(Some(CtVal::Text(parts.join(&sep))));
            }
            "index_of" if vals.len() == 2 => {
                let hay = expect_text(&vals[0])?;
                let needle = expect_text(&vals[1])?;
                let pos = hay.find(&needle).map(|i| i as i64).unwrap_or(-1);
                return Ok(Some(CtVal::Int(pos)));
            }
            "str_repeat" if vals.len() == 2 => {
                let s = expect_text(&vals[0])?;
                let n = expect_int(&vals[1])?.max(0) as usize;
                return Ok(Some(CtVal::Text(s.repeat(n.min(4096)))));
            }
            "config" if vals.len() == 1 => {
                let k = expect_text(&vals[0])?;
                return Ok(Some(CtVal::Text(
                    self.ctx.build_config.get(&k).cloned().unwrap_or_default(),
                )));
            }
            "target_os" => return Ok(Some(CtVal::Text(crate::active_target_cfg().os))),
            "target_arch" => return Ok(Some(CtVal::Text(crate::active_target_cfg().arch))),
            "target_pointer_width" => {
                return Ok(Some(CtVal::Int(crate::active_target_cfg().pointer_width as i64)));
            }
            "len" if vals.len() == 1 => match &vals[0] {
                CtVal::Text(s) => return Ok(Some(CtVal::Int(s.len() as i64))),
                CtVal::List(xs) => return Ok(Some(CtVal::Int(xs.len() as i64))),
                CtVal::Bytes(bs) => return Ok(Some(CtVal::Int(bs.len() as i64))),
                CtVal::BytesSlice(sl) => return Ok(Some(CtVal::Int(sl.2 as i64))),
                _ => return Err(Flow::Err("len() expects Text, List, or Bytes in comptime".into())),
            },
            "push" if vals.len() == 2 => {
                let mut xs = match vals.remove(0) {
                    CtVal::List(l) => l,
                    _ => return Err(Flow::Err("push() expects List in comptime".into())),
                };
                xs.push(vals.remove(0));
                return Ok(Some(CtVal::List(xs)));
            }
            "int_to_text" if vals.len() == 1 => {
                return Ok(Some(CtVal::Text(expect_int(&vals[0])?.to_string())));
            }
            "int_fmt_radix" if vals.len() == 4 => {
                let n = expect_int(&vals[0])?;
                let radix = expect_int(&vals[1])?;
                let upper = expect_int(&vals[2])? != 0;
                let min_width = expect_int(&vals[3])?.clamp(0, 64) as usize;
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
                return Ok(Some(CtVal::Text(out)));
            }
            "float_to_text" if vals.len() == 1 => {
                return Ok(Some(CtVal::Text(expect_float(&vals[0])?.to_string())));
            }
            "float_fmt_fixed" if vals.len() == 2 => {
                let x = expect_float(&vals[0])?;
                let p = expect_int(&vals[1])?.clamp(0, 12) as usize;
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
                return Ok(Some(CtVal::Text(s)));
            }
            "bool_to_text" if vals.len() == 1 => {
                return Ok(Some(CtVal::Text(if matches!(vals[0], CtVal::Bool(true)) {
                    "true".into()
                } else {
                    "false".into()
                })));
            }
            "str_slice" if vals.len() == 3 => {
                let s = expect_text(&vals[0])?;
                let a = (expect_int(&vals[1])?.max(0) as usize).min(s.len());
                let b = (expect_int(&vals[2])?.max(0) as usize).min(s.len()).max(a);
                return Ok(Some(CtVal::Text(s[a..b].to_string())));
            }
            "byte_at" if vals.len() == 2 => {
                let s = expect_text(&vals[0])?;
                let idx = expect_int(&vals[1])?;
                if idx < 0 || (idx as usize) >= s.len() {
                    return Ok(Some(CtVal::Int(-1)));
                }
                return Ok(Some(CtVal::Int(s.as_bytes()[idx as usize] as i64)));
            }
            "contains" if vals.len() == 2 => {
                let a = expect_text(&vals[0])?;
                let b = expect_text(&vals[1])?;
                return Ok(Some(CtVal::Bool(a.contains(&b))));
            }
            "replace" if vals.len() == 3 => {
                let s = expect_text(&vals[0])?;
                let from = expect_text(&vals[1])?;
                let to = expect_text(&vals[2])?;
                return Ok(Some(CtVal::Text(s.replace(&from, &to))));
            }
            "Some" if vals.len() == 1 => {
                return Ok(Some(CtVal::Enum {
                    name: "Option".into(),
                    variant: "Some".into(),
                    payload: std::mem::take(vals),
                }));
            }
            "Ok" if vals.len() == 1 => {
                return Ok(Some(CtVal::Enum {
                    name: "Result".into(),
                    variant: "Ok".into(),
                    payload: std::mem::take(vals),
                }));
            }
            "Err" if vals.len() == 1 => {
                return Ok(Some(CtVal::Enum {
                    name: "Result".into(),
                    variant: "Err".into(),
                    payload: std::mem::take(vals),
                }));
            }
            _ => {}
        }
        Ok(None)
    }

    #[inline(never)]
    fn eval_generic_inst_call(
        &mut self,
        inner: &Expr,
        type_args: &[TypeExpr],
        args: &[CallArg],
        env: &mut BTreeMap<String, CtVal>,
    ) -> Result<Option<CtVal>, Flow> {
        if let ExprKind::Ident(fname) = &inner.kind {
            if let Some(ty) = type_args.first() {
                match fname.as_str() {
                    "type_name" => return Ok(Some(CtVal::Text(ty.display_name()))),
                    "type_kind" => return Ok(Some(CtVal::Text(self.ctx.type_kind_str(ty)))),
                    "fields_of" => return Ok(Some(CtVal::List(self.ctx.fields_of_type(ty)))),
                    "field_count" => {
                        return Ok(Some(CtVal::Int(self.ctx.fields_of_type(ty).len() as i64)));
                    }
                    "field_names" => {
                        let names = self
                            .ctx
                            .fields_of_type(ty)
                            .into_iter()
                            .filter_map(|v| match v {
                                CtVal::Record { fields, .. } => fields.get("name").cloned(),
                                _ => None,
                            })
                            .collect();
                        return Ok(Some(CtVal::List(names)));
                    }
                    "has_field" if args.len() == 1 => {
                        let target = expect_text(&self.eval_expr_env(&args[0].value, env)?)?;
                        let found = self.ctx.fields_of_type(ty).into_iter().any(|v| {
                            matches!(v, CtVal::Record { fields, .. } if matches!(fields.get("name"), Some(CtVal::Text(n)) if n == &target))
                        });
                        return Ok(Some(CtVal::Bool(found)));
                    }
                    "implements" if type_args.len() == 2 => {
                        let iface = type_args[1].display_name();
                        return Ok(Some(CtVal::Bool(self.ctx.type_implements(ty, &iface))));
                    }
                    "is_subtype" if type_args.len() == 2 => {
                        let sub = self.ctx.is_refinement_subtype(ty, &type_args[1]);
                        return Ok(Some(CtVal::Bool(sub)));
                    }
                    "type_info" => {
                        return Ok(Some(self.ctx.type_info_val(ty)));
                    }
                    "size_of" | "size_of_c" => {
                        let (sz, _) = self.ctx.layout.size_and_align(ty);
                        return Ok(Some(CtVal::Int(sz as i64)));
                    }
                    "align_of" | "align_of_c" => {
                        let (_, al) = self.ctx.layout.size_and_align(ty);
                        return Ok(Some(CtVal::Int(al as i64)));
                    }
                    "offset_of" | "offset_of_c" if args.is_empty() && type_args.len() == 2 => {
                        let tname = ty.display_name();
                        let field_name = type_args[1].display_name();
                        return match self.ctx.layout.offset_of(&tname, &field_name) {
                            Some(off) => Ok(Some(CtVal::Int(off as i64))),
                            None => Err(Flow::Err(format!(
                                "unknown field `{}` on type `{}` in comptime offset_of",
                                field_name, tname
                            ))),
                        };
                    }
                    "offset_of" | "offset_of_c" if args.len() == 1 => {
                        let field_name = expect_text(&self.eval_expr_env(&args[0].value, env)?)?;
                        let tname = ty.display_name();
                        return match self.ctx.layout.offset_of(&tname, &field_name) {
                            Some(off) => Ok(Some(CtVal::Int(off as i64))),
                            None => Err(Flow::Err(format!(
                                "unknown field `{}` on type `{}` in comptime offset_of",
                                field_name, tname
                            ))),
                        };
                    }
                    _ => {}
                }
            }
        }
        Ok(None)
    }

    #[inline(never)]
    fn eval_method_call(
        &mut self,
        target: &Expr,
        field: &str,
        args: &[CallArg],
        env: &mut BTreeMap<String, CtVal>,
    ) -> Result<Option<CtVal>, Flow> {
        if field == "offset_of" && args.len() == 1 {
            if let Ok(CtVal::Record { name, fields }) = self.eval_expr_env(target, env)
                && name == "TypeInfo"
                && let Some(CtVal::Text(tname)) = fields.get("name")
            {
                let field_name = match &args[0].value.kind {
                    ExprKind::Ident(s) => s.clone(),
                    ExprKind::Str(s) => s.clone(),
                    _ => expect_text(&self.eval_expr_env(&args[0].value, env)?)?,
                };
                return match self.ctx.layout.offset_of(tname, &field_name) {
                    Some(off) => Ok(Some(CtVal::Int(off as i64))),
                    None => Err(Flow::Err(format!(
                        "unknown field `{}` on type `{}` in `.type.offset_of`",
                        field_name, tname
                    ))),
                };
            }
        }
        if field == "raw" && args.is_empty() {
            return Ok(Some(self.eval_expr_env(target, env)?));
        }
        if (field == "from" || field == "new") && args.len() == 1 {
            let distinct_name = match &target.kind {
                ExprKind::Ident(n) => Some(n.as_str()),
                ExprKind::GenericInst { expr: inner, .. } => match &inner.kind {
                    ExprKind::Ident(n) => Some(n.as_str()),
                    _ => None,
                },
                _ => None,
            };
            if distinct_name
                .and_then(|n| self.ctx.aliases.get(n))
                .is_some_and(|ta| ta.is_distinct)
            {
                return Ok(Some(self.eval_expr_env(&args[0].value, env)?));
            }
        }
        if matches!(
            &target.kind,
            ExprKind::Field { field: tf, .. } if tf == "TextBuilder"
        ) && field == "new"
            && args.is_empty()
        {
            self.bufs.push(Vec::new());
            let mut flds = BTreeMap::new();
            flds.insert("handle".into(), CtVal::Int(self.bufs.len() as i64));
            return Ok(Some(CtVal::Record {
                name: "TextBuilder".into(),
                fields: flds,
            }));
        }
        if let ExprKind::Ident(ename) = &target.kind {
            if ename == "TextBuilder" && field == "new" && args.is_empty() {
                self.bufs.push(Vec::new());
                let mut flds = BTreeMap::new();
                flds.insert("handle".into(), CtVal::Int(self.bufs.len() as i64));
                return Ok(Some(CtVal::Record {
                    name: "TextBuilder".into(),
                    fields: flds,
                }));
            }
            if ename == "Text" && args.len() == 1 {
                match field {
                    "from_int" => {
                        let n = expect_int(&self.eval_expr_env(&args[0].value, env)?)?;
                        return Ok(Some(CtVal::Text(n.to_string())));
                    }
                    "from_float" | "from_f32" => {
                        let x = expect_float(&self.eval_expr_env(&args[0].value, env)?)?;
                        return Ok(Some(CtVal::Text(format!("{}", x))));
                    }
                    "from_byte" => {
                        let b = expect_int(&self.eval_expr_env(&args[0].value, env)?)?;
                        let ch = char::from((b & 0xFF) as u8);
                        return Ok(Some(CtVal::Text(ch.to_string())));
                    }
                    _ => {}
                }
            }
            if ename == "List" && field == "filled" && args.len() == 2 {
                let n = expect_int(&self.eval_expr_env(&args[0].value, env)?)?.max(0) as usize;
                let v = self.eval_expr_env(&args[1].value, env)?;
                return Ok(Some(CtVal::List(vec![v; n])));
            }
            if (ename == "Float" || ename == "Float64" || ename == "Float32")
                && field == "parse_lossy"
                && args.len() == 1
            {
                let s = expect_text(&self.eval_expr_env(&args[0].value, env)?)?;
                let v = s.trim().parse::<f64>().unwrap_or(f64::NAN);
                return Ok(Some(CtVal::Float(v)));
            }
            if (ename == "Float" || ename == "Float64") && field == "from_bits" && args.len() == 1 {
                let b = expect_int(&self.eval_expr_env(&args[0].value, env)?)?;
                return Ok(Some(CtVal::Float(f64::from_bits(b as u64))));
            }
            if ename == "Float32" && field == "from_bits" && args.len() == 1 {
                let b = expect_int(&self.eval_expr_env(&args[0].value, env)?)?;
                return Ok(Some(CtVal::Float(f32::from_bits(b as u32) as f64)));
            }
            if let Some(ed) = self.ctx.lookup_enum(ename) {
                if ed.variants.iter().any(|v| v.name == field) {
                    let mut vals = Vec::new();
                    for a in args {
                        vals.push(self.eval_expr_env(&a.value, env)?);
                    }
                    return Ok(Some(CtVal::Enum {
                        name: ed.name.clone(),
                        variant: field.to_string(),
                        payload: vals,
                    }));
                }
            }
            // Associated static methods on user-defined records/enums (`MyRec.new(...)`, `MyEnum.from_int(...)`)
            if !env.contains_key(ename)
                && let Some(m) = self.ctx.lookup_method(ename, field, false)
            {
                let mut vals = Vec::with_capacity(args.len());
                for a in args {
                    vals.push(self.eval_expr_env(&a.value, env)?);
                }
                return Ok(Some(self.call_fn(m, vals).map_err(Flow::Err)?));
            }
            // Mutating `List` methods in comptime (`xs.push(v)`, `xs.extend(other)`, `xs.pop()`)
            if field == "push" && args.len() == 1 && matches!(env.get(ename), Some(CtVal::List(_))) {
                let elem = self.eval_expr_env(&args[0].value, env)?;
                if let Some(CtVal::List(xs)) = env.get_mut(ename) {
                    xs.push(elem);
                    return Ok(Some(CtVal::Unit));
                }
            }
            if field == "extend" && args.len() == 1 && matches!(env.get(ename), Some(CtVal::List(_))) {
                let other = self.eval_expr_env(&args[0].value, env)?;
                if let CtVal::List(more) = other {
                    if let Some(CtVal::List(xs)) = env.get_mut(ename) {
                        xs.extend(more);
                        return Ok(Some(CtVal::Unit));
                    }
                }
            }
            if field == "pop" && args.is_empty() && matches!(env.get(ename), Some(CtVal::List(_))) {
                if let Some(CtVal::List(xs)) = env.get_mut(ename) {
                    return Ok(Some(match xs.pop() {
                        Some(v) => CtVal::Enum {
                            name: "Option".into(),
                            variant: "Some".into(),
                            payload: vec![v],
                        },
                        None => CtVal::Enum {
                            name: "Option".into(),
                            variant: "None".into(),
                            payload: Vec::new(),
                        },
                    }));
                }
            }
        }
        // Module-qualified enum variant constructor or static type method (`pkg.MyEnum.Add(x)`, `pkg.MyRec.new(...)`)
        if let ExprKind::Field { field: tname, .. } = &target.kind {
            if let Some(ed) = self.ctx.lookup_enum(tname) {
                if ed.variants.iter().any(|v| v.name == field) {
                    let mut vals = Vec::with_capacity(args.len());
                    for a in args {
                        vals.push(self.eval_expr_env(&a.value, env)?);
                    }
                    return Ok(Some(CtVal::Enum {
                        name: ed.name.clone(),
                        variant: field.to_string(),
                        payload: vals,
                    }));
                }
            }
            if let Some(m) = self.ctx.lookup_method(tname, field, false) {
                let mut vals = Vec::with_capacity(args.len());
                for a in args {
                    vals.push(self.eval_expr_env(&a.value, env)?);
                }
                return Ok(Some(self.call_fn(m, vals).map_err(Flow::Err)?));
            }
        }
        let recv = self.eval_expr_env(target, env)?;
        let mut vals = Vec::new();
        for a in args {
            vals.push(self.eval_expr_env(&a.value, env)?);
        }
        match (&recv, field) {
            (CtVal::Text(s), "len" | "byte_len") => return Ok(Some(CtVal::Int(s.len() as i64))),
            (CtVal::List(xs), "len") => return Ok(Some(CtVal::Int(xs.len() as i64))),
            (CtVal::Text(s), "is_empty") => return Ok(Some(CtVal::Bool(s.is_empty()))),
            (CtVal::List(xs), "is_empty") => return Ok(Some(CtVal::Bool(xs.is_empty()))),
            (CtVal::Text(s), "to_lower") => return Ok(Some(CtVal::Text(s.to_ascii_lowercase()))),
            (CtVal::Text(s), "to_upper") => return Ok(Some(CtVal::Text(s.to_ascii_uppercase()))),
            (CtVal::Text(s), "contains") if vals.len() == 1 => {
                return Ok(Some(CtVal::Bool(s.contains(&expect_text(&vals[0])?))));
            }
            (CtVal::Text(s), "starts_with") if vals.len() == 1 => {
                return Ok(Some(CtVal::Bool(s.starts_with(&expect_text(&vals[0])?))));
            }
            (CtVal::Text(s), "ends_with") if vals.len() == 1 => {
                return Ok(Some(CtVal::Bool(s.ends_with(&expect_text(&vals[0])?))));
            }
            (CtVal::Text(s), "replace") if vals.len() == 2 => {
                return Ok(Some(CtVal::Text(
                    s.replace(&expect_text(&vals[0])?, &expect_text(&vals[1])?),
                )));
            }
            (CtVal::Text(s), "split") if vals.len() == 1 => {
                let sep = expect_text(&vals[0])?;
                let parts = if sep.is_empty() {
                    s.chars().map(|c| CtVal::Text(c.to_string())).collect()
                } else {
                    s.split(&sep).map(|p| CtVal::Text(p.to_string())).collect()
                };
                return Ok(Some(CtVal::List(parts)));
            }
            (CtVal::Text(s), "trim") => return Ok(Some(CtVal::Text(s.trim().to_string()))),
            (CtVal::Text(s), "display") if vals.is_empty() => return Ok(Some(CtVal::Text(s.clone()))),
            (CtVal::Int(n), "display" | "to_text") if vals.is_empty() => return Ok(Some(CtVal::Text(n.to_string()))),
            (CtVal::Float(x), "display" | "to_text") if vals.is_empty() => return Ok(Some(CtVal::Text(format!("{}", x)))),
            (CtVal::Bool(b), "display" | "to_text") if vals.is_empty() => {
                return Ok(Some(CtVal::Text(if *b { "true" } else { "false" }.to_string())));
            }
            (CtVal::Text(s), "byte_at") if vals.len() == 1 => {
                let idx = expect_int(&vals[0])?;
                let b = if idx >= 0 && (idx as usize) < s.len() {
                    s.as_bytes()[idx as usize] as i64
                } else {
                    0
                };
                return Ok(Some(CtVal::Int(b)));
            }
            (CtVal::Record { name, fields }, "push_byte")
                if name == "TextBuilder" && vals.len() == 1 =>
            {
                if let Some(CtVal::Int(h)) = fields.get("handle") {
                    let bv = expect_int(&vals[0])?;
                    if *h >= 1 && (*h as usize) <= self.bufs.len() {
                        self.bufs[(*h - 1) as usize].push((bv & 0xFF) as u8);
                    }
                }
                return Ok(Some(CtVal::Unit));
            }
            (CtVal::Record { name, fields }, "push" | "push_str")
                if name == "TextBuilder" && vals.len() == 1 =>
            {
                if let Some(CtVal::Int(h)) = fields.get("handle") {
                    let s = expect_text(&vals[0])?;
                    if *h >= 1 && (*h as usize) <= self.bufs.len() {
                        self.bufs[(*h - 1) as usize].extend_from_slice(s.as_bytes());
                    }
                }
                return Ok(Some(CtVal::Unit));
            }
            (CtVal::Record { name, fields }, "push_line")
                if name == "TextBuilder" && vals.len() == 1 =>
            {
                if let Some(CtVal::Int(h)) = fields.get("handle") {
                    let s = expect_text(&vals[0])?;
                    if *h >= 1 && (*h as usize) <= self.bufs.len() {
                        let b = &mut self.bufs[(*h - 1) as usize];
                        b.extend_from_slice(s.as_bytes());
                        b.push(b'\n');
                    }
                }
                return Ok(Some(CtVal::Unit));
            }
            (CtVal::Record { name, fields }, "len")
                if name == "TextBuilder" && vals.is_empty() =>
            {
                let n = match fields.get("handle") {
                    Some(CtVal::Int(h)) if *h >= 1 && (*h as usize) <= self.bufs.len() => {
                        self.bufs[(*h - 1) as usize].len() as i64
                    }
                    _ => 0,
                };
                return Ok(Some(CtVal::Int(n)));
            }
            (CtVal::Record { name, fields }, "is_empty")
                if name == "TextBuilder" && vals.is_empty() =>
            {
                let emp = match fields.get("handle") {
                    Some(CtVal::Int(h)) if *h >= 1 && (*h as usize) <= self.bufs.len() => {
                        self.bufs[(*h - 1) as usize].is_empty()
                    }
                    _ => true,
                };
                return Ok(Some(CtVal::Bool(emp)));
            }
            (CtVal::Record { name, fields }, "finish")
                if name == "TextBuilder" && vals.is_empty() =>
            {
                let s = match fields.get("handle") {
                    Some(CtVal::Int(h)) if *h >= 1 && (*h as usize) <= self.bufs.len() => {
                        let raw = std::mem::take(&mut self.bufs[(*h - 1) as usize]);
                        String::from_utf8_lossy(&raw).into_owned()
                    }
                    _ => String::new(),
                };
                return Ok(Some(CtVal::Text(s)));
            }
            _ => {}
        }
        // User-defined `impl` instance methods on custom `Record` and `Enum` values in comptime
        let custom_ty_name = match &recv {
            CtVal::Record { name, .. } | CtVal::Enum { name, .. } => Some(name.as_str()),
            _ => None,
        };
        if let Some(tname) = custom_ty_name {
            if let Some(m) = self.ctx.lookup_method(tname, field, true) {
                let mut full_args = Vec::with_capacity(1 + vals.len());
                full_args.push(recv);
                full_args.extend(vals);
                return Ok(Some(self.call_fn(m, full_args).map_err(Flow::Err)?));
            }
            if let CtVal::Enum { variant, .. } = &recv
                && matches!(field, "name" | "display")
                && vals.is_empty()
            {
                return Ok(Some(CtVal::Text(variant.clone())));
            }
        }
        Ok(None)
    }

    #[inline(never)]
    pub(super) fn eval_call(
        &mut self,
        callee: &Expr,
        args: &[CallArg],
        env: &mut BTreeMap<String, CtVal>,
    ) -> Result<CtVal, Flow> {
        // 1. Generic reflection calls: `type_name[T]()`, `fields_of[T]()`, etc.
        if let ExprKind::GenericInst {
            expr: inner,
            type_args,
        } = &callee.kind
            && let Some(res) = self.eval_generic_inst_call(inner, type_args, args, env)?
        {
            return Ok(res);
        }

        // 2. Method calls on `Text` / `List` / `TextBuilder` (e.g. `TextBuilder.new()`, `tb.push(s)`, `s.len()`)
        if let ExprKind::Field { target, field } = &callee.kind
            && let Some(res) = self.eval_method_call(target, field, args, env)?
        {
            return Ok(res);
        }

        // 3. Direct function & built-in calls
        let ExprKind::Ident(fname) = &callee.kind else {
            return Err(Flow::Err("unsupported callee in comptime call".into()));
        };
        // Special-case `attr_id(sym)` before evaluating arguments so bare/qualified attribute symbols
        // resolve cleanly in both multi-file (`project.rs`) and standalone single-file comptime!
        if fname == "attr_id" && args.len() == 1 {
            if let ExprKind::Str(s) = &args[0].value.kind {
                return Ok(CtVal::Text(s.clone()));
            }
            if let Some(raw) = flatten_attr_id_expr(&args[0].value) {
                if let Some(decl) = self.ctx.attr_decls.get(&raw) {
                    return Ok(CtVal::Text(decl.canonical().to_string()));
                }
                return Ok(CtVal::Text(raw));
            }
        }
        let mut vals = Vec::with_capacity(args.len());
        for a in args {
            vals.push(self.eval_expr_env(&a.value, env)?);
        }

        if let Some(res) = self.eval_call_builtins(fname, &mut vals, callee.span)? {
            return Ok(res);
        }

        if let Some(fdecl) = self.ctx.fns.get(fname) {
            return self.call_fn(fdecl, vals).map_err(Flow::Err);
        }
        // Check enum variant constructor
        for ed in self.ctx.enums.values() {
            if ed.variants.iter().any(|v| v.name == *fname) {
                return Ok(CtVal::Enum {
                    name: ed.name.clone(),
                    variant: fname.clone(),
                    payload: vals,
                });
            }
        }
        Err(Flow::Err(format!(
            "unknown function `{}` in comptime evaluation",
            fname
        )))
    }
}
