//! Enum Constructor & SIMD Builtin JIT Lowering.
//! Split from `jit/exprs.rs` (`H15`).

use super::*;

impl<'a, 'b> FnLower<'a, 'b> {
    pub(super) fn lower_enum_ctor(
        &mut self,
        tag: i64,
        payload_tys: &[TypeExpr],
        args: &[CallArg],
    ) -> Result<Value, String> {
        let mut rc_mask = 0u64;
        let mut rc_indices: Vec<usize> = Vec::new();
        for (idx, a) in args.iter().enumerate() {
            let pty = payload_tys.get(idx);
            let is_rc = pty.is_some_and(|t| self.type_is_rc(t)) || self.expr_produces_rc(&a.value);
            if is_rc {
                rc_indices.push(idx);
                if idx < 64 {
                    rc_mask |= 1u64 << idx;
                }
            }
        }
        let obj = if rc_indices.iter().any(|&i| i >= 64) {
            let num_words = args.len().div_ceil(64).max(1);
            let mut words = vec![0u64; num_words];
            for idx in rc_indices {
                words[idx >> 6] |= 1u64 << (idx & 63);
            }
            let boxed: Box<[u64]> = words.into_boxed_slice();
            let bm_ptr = boxed.as_ptr() as usize as i64;
            self.overflow_rc_masks.push(boxed);
            let tv = self.builder.ins().iconst(types::I64, tag);
            let lv = self.builder.ins().iconst(types::I64, args.len() as i64);
            let bv = self.builder.ins().iconst(types::I64, bm_ptr);
            self.call_rt_3(self.rt.rc_alloc_overflow, tv, lv, bv)
        } else {
            let o = self.call_rt_2(self.rt.rc_alloc, tag, args.len() as i64);
            if rc_mask != 0 {
                let mv = self.builder.ins().iconst(types::I64, rc_mask as i64);
                self.call_rt_2_void(self.rt.rc_set_rc_mask, o, mv);
            }
            o
        };
        self.temp_rc_scopes.push(vec![obj]);
        for (idx, a) in args.iter().enumerate() {
            let pty = payload_tys.get(idx);
            let is_rc = pty.is_some_and(|t| self.type_is_rc(t)) || self.expr_produces_rc(&a.value);
            let av = if is_rc {
                self.lower_expr_owned(&a.value, pty)?
            } else {
                let mut temps = Vec::new();
                let v = self.lower_expr_borrowed(&a.value, &mut temps)?;
                if !self.terminated {
                    self.flush_temps(&temps);
                }
                v
            };
            if self.terminated {
                self.temp_rc_scopes.pop();
                return Ok(av);
            }
            self.call_rt_3_void(self.rt.rc_set_field, obj, idx as i64, av);
        }
        self.temp_rc_scopes.pop();
        Ok(obj)
    }

    /// Emits native Cranelift vector SIMD IR (`types::I8X16`, `types::F32X4`) directly in JIT
    /// without FFI calls or intermediate heap boxing for hot SwissTable/JSON/vector primitives.
    pub(super) fn try_emit_simd_jit_builtin(
        &mut self,
        fname: &str,
        args: &[CallArg],
    ) -> Result<Option<Value>, String> {
        if !fname.starts_with("simd_") {
            return Ok(None);
        }
        match fname {
            "simd_bytes_cmpeq_mask16" | "simd_bytes_cmplt_mask16" | "simd_bytes_cmpgt_mask16"
                if args.len() == 3 =>
            {
                let mut temps = Vec::new();
                let buf = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                if self.terminated {
                    return Ok(Some(buf));
                }
                let tscope = self.temp_rc_scopes.len();
                self.temp_rc_scopes.push(temps);
                let mut t1 = Vec::new();
                let off = self.lower_expr_borrowed(&args[1].value, &mut t1)?;
                if self.terminated {
                    self.temp_rc_scopes.pop();
                    return Ok(Some(off));
                }
                self.temp_rc_scopes[tscope].extend(t1);
                let mut t2 = Vec::new();
                let tgt = self.lower_expr_borrowed(&args[2].value, &mut t2)?;
                let mut all_temps = self.temp_rc_scopes.pop().unwrap();
                all_temps.extend(t2);
                if self.terminated {
                    return Ok(Some(tgt));
                }

                let cc = match fname {
                    "simd_bytes_cmpeq_mask16" => IntCC::Equal,
                    "simd_bytes_cmplt_mask16" => IntCC::UnsignedLessThan,
                    _ => IntCC::UnsignedGreaterThan,
                };
                let chk_b = self.builder.create_block();
                let ok_b = self.builder.create_block();
                let oob_b = self.builder.create_block();
                let end_b = self.builder.create_block();
                self.builder.append_block_param(end_b, types::I64);

                let zero = self.builder.ins().iconst(types::I64, 0);
                let nz = self.builder.ins().icmp(IntCC::NotEqual, buf, zero);
                let ge0 = self.builder.ins().icmp(IntCC::SignedGreaterThanOrEqual, off, zero);
                let pre = self.builder.ins().band(nz, ge0);
                self.builder.ins().brif(pre, chk_b, &[], oob_b, &[]);

                self.builder.switch_to_block(chk_b);
                self.builder.seal_block(chk_b);
                let len_v = self.builder.ins().load(types::I64, MemFlags::new(), buf, 16);
                let end_off = self.builder.ins().iadd_imm(off, 16);
                let in_b = self.builder.ins().icmp(IntCC::UnsignedLessThanOrEqual, end_off, len_v);
                self.builder.ins().brif(in_b, ok_b, &[], oob_b, &[]);

                self.builder.switch_to_block(ok_b);
                self.builder.seal_block(ok_b);
                let data_p = self.builder.ins().iadd_imm(buf, 40);
                let ep = self.builder.ins().iadd(data_p, off);
                let vec = self.builder.ins().load(types::I8X16, MemFlags::new(), ep, 0);
                let t8 = self.builder.ins().ireduce(types::I8, tgt);
                let splat = self.builder.ins().splat(types::I8X16, t8);
                let cmp = self.builder.ins().icmp(cc, vec, splat);
                let m16 = self.builder.ins().vhigh_bits(types::I16, cmp);
                let m64 = self.builder.ins().uextend(types::I64, m16);
                self.builder.ins().jump(end_b, &[m64.into()]);

                self.builder.switch_to_block(oob_b);
                self.builder.seal_block(oob_b);
                let z0 = self.builder.ins().iconst(types::I64, 0);
                self.builder.ins().jump(end_b, &[z0.into()]);

                self.builder.switch_to_block(end_b);
                self.builder.seal_block(end_b);
                let out = self.builder.block_params(end_b)[0];
                self.flush_temps(&all_temps);
                Ok(Some(out))
            }
            "simd_u8x16_cmpeq_mask" | "simd_u8x16_cmplt_mask" if args.len() == 2 => {
                let mut temps = Vec::new();
                let vh = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                if self.terminated {
                    return Ok(Some(vh));
                }
                self.temp_rc_scopes.push(temps);
                let mut t1 = Vec::new();
                let tgt = self.lower_expr_borrowed(&args[1].value, &mut t1)?;
                let mut all_temps = self.temp_rc_scopes.pop().unwrap();
                all_temps.extend(t1);
                if self.terminated {
                    return Ok(Some(tgt));
                }

                let cc = if fname == "simd_u8x16_cmpeq_mask" {
                    IntCC::Equal
                } else {
                    IntCC::UnsignedLessThan
                };
                let ok_b = self.builder.create_block();
                let oob_b = self.builder.create_block();
                let end_b = self.builder.create_block();
                self.builder.append_block_param(end_b, types::I64);
                let zero = self.builder.ins().iconst(types::I64, 0);
                let nz = self.builder.ins().icmp(IntCC::NotEqual, vh, zero);
                self.builder.ins().brif(nz, ok_b, &[], oob_b, &[]);

                self.builder.switch_to_block(ok_b);
                self.builder.seal_block(ok_b);
                let vec = self.builder.ins().load(types::I8X16, MemFlags::new(), vh, 40);
                let t8 = self.builder.ins().ireduce(types::I8, tgt);
                let splat = self.builder.ins().splat(types::I8X16, t8);
                let cmp = self.builder.ins().icmp(cc, vec, splat);
                let m16 = self.builder.ins().vhigh_bits(types::I16, cmp);
                let m64 = self.builder.ins().uextend(types::I64, m16);
                self.builder.ins().jump(end_b, &[m64.into()]);

                self.builder.switch_to_block(oob_b);
                self.builder.seal_block(oob_b);
                let z0 = self.builder.ins().iconst(types::I64, 0);
                self.builder.ins().jump(end_b, &[z0.into()]);

                self.builder.switch_to_block(end_b);
                self.builder.seal_block(end_b);
                let out = self.builder.block_params(end_b)[0];
                self.flush_temps(&all_temps);
                Ok(Some(out))
            }
            "simd_u8x16_cmpeq_vec_mask" if args.len() == 2 => {
                let mut temps = Vec::new();
                let ah = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                if self.terminated {
                    return Ok(Some(ah));
                }
                self.temp_rc_scopes.push(temps);
                let mut t1 = Vec::new();
                let bh = self.lower_expr_borrowed(&args[1].value, &mut t1)?;
                let mut all_temps = self.temp_rc_scopes.pop().unwrap();
                all_temps.extend(t1);
                if self.terminated {
                    return Ok(Some(bh));
                }

                let ok_b = self.builder.create_block();
                let oob_b = self.builder.create_block();
                let end_b = self.builder.create_block();
                self.builder.append_block_param(end_b, types::I64);
                let zero = self.builder.ins().iconst(types::I64, 0);
                let anz = self.builder.ins().icmp(IntCC::NotEqual, ah, zero);
                let bnz = self.builder.ins().icmp(IntCC::NotEqual, bh, zero);
                let both = self.builder.ins().band(anz, bnz);
                self.builder.ins().brif(both, ok_b, &[], oob_b, &[]);

                self.builder.switch_to_block(ok_b);
                self.builder.seal_block(ok_b);
                let va = self.builder.ins().load(types::I8X16, MemFlags::new(), ah, 40);
                let vb = self.builder.ins().load(types::I8X16, MemFlags::new(), bh, 40);
                let cmp = self.builder.ins().icmp(IntCC::Equal, va, vb);
                let m16 = self.builder.ins().vhigh_bits(types::I16, cmp);
                let m64 = self.builder.ins().uextend(types::I64, m16);
                self.builder.ins().jump(end_b, &[m64.into()]);

                self.builder.switch_to_block(oob_b);
                self.builder.seal_block(oob_b);
                let z0 = self.builder.ins().iconst(types::I64, 0);
                self.builder.ins().jump(end_b, &[z0.into()]);

                self.builder.switch_to_block(end_b);
                self.builder.seal_block(end_b);
                let out = self.builder.block_params(end_b)[0];
                self.flush_temps(&all_temps);
                Ok(Some(out))
            }
            "simd_f32x4_dot" if args.len() == 2 => {
                let mut temps = Vec::new();
                let ah = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                if self.terminated {
                    return Ok(Some(ah));
                }
                self.temp_rc_scopes.push(temps);
                let mut t1 = Vec::new();
                let bh = self.lower_expr_borrowed(&args[1].value, &mut t1)?;
                let mut all_temps = self.temp_rc_scopes.pop().unwrap();
                all_temps.extend(t1);
                if self.terminated {
                    return Ok(Some(bh));
                }

                let ok_b = self.builder.create_block();
                let oob_b = self.builder.create_block();
                let end_b = self.builder.create_block();
                self.builder.append_block_param(end_b, types::I64);
                let zero = self.builder.ins().iconst(types::I64, 0);
                let anz = self.builder.ins().icmp(IntCC::NotEqual, ah, zero);
                let bnz = self.builder.ins().icmp(IntCC::NotEqual, bh, zero);
                let both = self.builder.ins().band(anz, bnz);
                self.builder.ins().brif(both, ok_b, &[], oob_b, &[]);

                self.builder.switch_to_block(ok_b);
                self.builder.seal_block(ok_b);
                let va = self.builder.ins().load(types::F32X4, MemFlags::new(), ah, 40);
                let vb = self.builder.ins().load(types::F32X4, MemFlags::new(), bh, 40);
                let prod = self.builder.ins().fmul(va, vb);
                let l0 = self.builder.ins().extractlane(prod, 0);
                let l1 = self.builder.ins().extractlane(prod, 1);
                let l2 = self.builder.ins().extractlane(prod, 2);
                let l3 = self.builder.ins().extractlane(prod, 3);
                let s01 = self.builder.ins().fadd(l0, l1);
                let s23 = self.builder.ins().fadd(l2, l3);
                let sum = self.builder.ins().fadd(s01, s23);
                let bits = self.builder.ins().bitcast(types::I32, MemFlags::new(), sum);
                let out64 = self.builder.ins().uextend(types::I64, bits);
                self.builder.ins().jump(end_b, &[out64.into()]);

                self.builder.switch_to_block(oob_b);
                self.builder.seal_block(oob_b);
                let z0 = self.builder.ins().iconst(types::I64, 0);
                self.builder.ins().jump(end_b, &[z0.into()]);

                self.builder.switch_to_block(end_b);
                self.builder.seal_block(end_b);
                let out = self.builder.block_params(end_b)[0];
                self.flush_temps(&all_temps);
                Ok(Some(out))
            }
            "simd_f32x4_reduce_sum" if args.len() == 1 => {
                let mut temps = Vec::new();
                let vh = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                if self.terminated {
                    return Ok(Some(vh));
                }
                let ok_b = self.builder.create_block();
                let oob_b = self.builder.create_block();
                let end_b = self.builder.create_block();
                self.builder.append_block_param(end_b, types::I64);
                let zero = self.builder.ins().iconst(types::I64, 0);
                let nz = self.builder.ins().icmp(IntCC::NotEqual, vh, zero);
                self.builder.ins().brif(nz, ok_b, &[], oob_b, &[]);

                self.builder.switch_to_block(ok_b);
                self.builder.seal_block(ok_b);
                let vec = self.builder.ins().load(types::F32X4, MemFlags::new(), vh, 40);
                let l0 = self.builder.ins().extractlane(vec, 0);
                let l1 = self.builder.ins().extractlane(vec, 1);
                let l2 = self.builder.ins().extractlane(vec, 2);
                let l3 = self.builder.ins().extractlane(vec, 3);
                let s01 = self.builder.ins().fadd(l0, l1);
                let s23 = self.builder.ins().fadd(l2, l3);
                let sum = self.builder.ins().fadd(s01, s23);
                let bits = self.builder.ins().bitcast(types::I32, MemFlags::new(), sum);
                let out64 = self.builder.ins().uextend(types::I64, bits);
                self.builder.ins().jump(end_b, &[out64.into()]);

                self.builder.switch_to_block(oob_b);
                self.builder.seal_block(oob_b);
                let z0 = self.builder.ins().iconst(types::I64, 0);
                self.builder.ins().jump(end_b, &[z0.into()]);

                self.builder.switch_to_block(end_b);
                self.builder.seal_block(end_b);
                let out = self.builder.block_params(end_b)[0];
                self.flush_temps(&temps);
                Ok(Some(out))
            }
            _ => Ok(None),
        }
    }
}
