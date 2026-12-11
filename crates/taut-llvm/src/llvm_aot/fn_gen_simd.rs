use super::*;

impl<'a> LlvmFnGen<'a> {
    pub(super) fn simd_elem_info(&self, ty: &TypeExpr) -> Option<(&'static str, usize, i64)> {
        match resolve_alias_ty(ty, self.alias_bases) {
            TypeExpr::Named { name, .. } => match name.as_str() {
                "Float64x4" => Some(("<4 x double>", 32, 18)),
                "Float32x8" => Some(("<8 x float>", 32, 18)),
                "Int64x4" => Some(("<4 x i64>", 32, 18)),
                "Float32x4" => Some(("<4 x float>", 16, 17)),
                "Float16x8" => Some(("<8 x half>", 16, 17)),
                "Int32x4" => Some(("<4 x i32>", 16, 17)),
                "UInt8x16" => Some(("<16 x i8>", 16, 17)),
                _ => None,
            },
            _ => None,
        }
    }

    /// Zero-alloc direct 16-byte SIMD comparison bitmask on `Text` or `Bytes` (`pred`: "eq", "ult", "ugt").
    fn emit_simd_bytes_cmp_mask16(
        &mut self,
        buf: &str,
        off: &str,
        target: &str,
        pred: &str,
    ) -> String {
        self.slot_id += 1;
        let rslot = format!("%sbmask_{}", self.slot_id);
        self.entry_allocas
            .push_str(&format!("  {} = alloca i64, align 8\n", rslot));
        let chk_l = self.fresh_lbl("sbmask_chk");
        let ok_l = self.fresh_lbl("sbmask_ok");
        let oob_l = self.fresh_lbl("sbmask_oob");
        let end_l = self.fresh_lbl("sbmask_end");
        let nz = self.fresh_tmp();
        let ge0 = self.fresh_tmp();
        let pre_ok = self.fresh_tmp();
        let base = self.fresh_tmp();
        let lp = self.fresh_tmp();
        let len_v = self.fresh_tmp();
        let end_off = self.fresh_tmp();
        let in_b = self.fresh_tmp();
        let data = self.fresh_tmp();
        let ep = self.fresh_tmp();
        let vec = self.fresh_tmp();
        let t8 = self.fresh_tmp();
        let s0 = self.fresh_tmp();
        let splat = self.fresh_tmp();
        let cmp = self.fresh_tmp();
        let m16 = self.fresh_tmp();
        let m64 = self.fresh_tmp();
        let out = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = icmp ne i64 {}, 0\n  {} = icmp sge i64 {}, 0\n  {} = and i1 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8, !tbaa !8\n  {} = add i64 {}, 16\n  {} = icmp ule i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = getelementptr inbounds i8, ptr {}, i64 40\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n  {} = load <16 x i8>, ptr {}, align 1, !tbaa !16\n  {} = trunc i64 {} to i8\n  {} = insertelement <16 x i8> undef, i8 {}, i32 0\n  {} = shufflevector <16 x i8> {}, <16 x i8> undef, <16 x i32> zeroinitializer\n  {} = icmp {} <16 x i8> {}, {}\n  {} = bitcast <16 x i1> {} to i16\n  {} = zext i16 {} to i64\n  store i64 {}, ptr {}, align 8\n  br label %{}\n{}:\n  store i64 0, ptr {}, align 8\n  br label %{}\n{}:\n  {} = load i64, ptr {}, align 8\n",
            nz, buf, ge0, off, pre_ok, nz, ge0, pre_ok, chk_l, oob_l,
            chk_l, base, buf, lp, base, len_v, lp, end_off, off, in_b, end_off, len_v, in_b, ok_l, oob_l,
            ok_l, data, base, ep, data, off, vec, ep, t8, target, s0, t8, splat, s0, cmp, pred, vec, splat, m16, cmp, m64, m16, m64, rslot, end_l,
            oob_l, rslot, end_l,
            end_l, out, rslot
        ));
        out
    }

    /// Loads `lanes` contiguous elements of size `elem_bytes` from a Taut `Text`/`Bytes`/`List`
    /// starting at element index `off` directly into an LLVM vector SSA register (`vec_ty`),
    /// with a zero-overhead full-vector fast path and safe zero-padded partial/OOB fallback.
    fn emit_simd_mem_load_reg(
        &mut self,
        buf: &str,
        off: &str,
        vec_ty: &str,
        lanes: usize,
        elem_bytes: usize,
        align: usize,
    ) -> String {
        self.slot_id += 1;
        let rslot = format!("%sload_{}", self.slot_id);
        self.entry_allocas
            .push_str(&format!("  {} = alloca {}, align {}\n", rslot, vec_ty, align.max(8)));
        let chk_l = self.fresh_lbl("sload_chk");
        let full_l = self.fresh_lbl("sload_full");
        let tail_chk_l = self.fresh_lbl("sload_tchk");
        let tail_l = self.fresh_lbl("sload_tail");
        let oob_l = self.fresh_lbl("sload_oob");
        let end_l = self.fresh_lbl("sload_end");
        let nz = self.fresh_tmp();
        let ge0 = self.fresh_tmp();
        let pre_ok = self.fresh_tmp();
        let base = self.fresh_tmp();
        let lp = self.fresh_tmp();
        let len_v = self.fresh_tmp();
        let end_off = self.fresh_tmp();
        let full_ok = self.fresh_tmp();
        let data = self.fresh_tmp();
        let boff = self.fresh_tmp();
        let ep = self.fresh_tmp();
        let fv = self.fresh_tmp();
        let has_tail = self.fresh_tmp();
        let avail = self.fresh_tmp();
        let abytes = self.fresh_tmp();
        let tdata = self.fresh_tmp();
        let tboff = self.fresh_tmp();
        let tep = self.fresh_tmp();
        let out = self.fresh_tmp();
        let memcpy_stmt = if self.c_abi_arch.pointer_bits() == 32 {
            let ab32 = self.fresh_tmp();
            format!(
                "  {} = trunc i64 {} to i32\n  call void @llvm.memcpy.p0.p0.i32(ptr {}, ptr {}, i32 {}, i1 false)\n",
                ab32, abytes, rslot, tep, ab32
            )
        } else {
            format!(
                "  call void @llvm.memcpy.p0.p0.i64(ptr {}, ptr {}, i64 {}, i1 false)\n",
                rslot, tep, abytes
            )
        };
        self.code.push_str(&format!(
            "  {} = icmp ne i64 {}, 0\n  {} = icmp sge i64 {}, 0\n  {} = and i1 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8, !tbaa !8\n  {} = add i64 {}, {}\n  {} = icmp ule i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = getelementptr inbounds i8, ptr {}, i64 40\n  {} = mul i64 {}, {}\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n  {} = load {}, ptr {}, align {}\n  store {} {}, ptr {}, align {}\n  br label %{}\n{}:\n  {} = icmp ult i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  store {} zeroinitializer, ptr {}, align {}\n  {} = sub i64 {}, {}\n  {} = mul i64 {}, {}\n  {} = getelementptr inbounds i8, ptr {}, i64 40\n  {} = mul i64 {}, {}\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n{}  br label %{}\n{}:\n  store {} zeroinitializer, ptr {}, align {}\n  br label %{}\n{}:\n  {} = load {}, ptr {}, align {}\n",
            nz, buf, ge0, off, pre_ok, nz, ge0, pre_ok, chk_l, oob_l,
            chk_l, base, buf, lp, base, len_v, lp, end_off, off, lanes, full_ok, end_off, len_v, full_ok, full_l, tail_chk_l,
            full_l, data, base, boff, off, elem_bytes, ep, data, boff, fv, vec_ty, ep, align, vec_ty, fv, rslot, align.max(8), end_l,
            tail_chk_l, has_tail, off, len_v, has_tail, tail_l, oob_l,
            tail_l, vec_ty, rslot, align.max(8), avail, len_v, off, abytes, avail, elem_bytes, tdata, base, tboff, off, elem_bytes, tep, tdata, tboff, memcpy_stmt, end_l,
            oob_l, vec_ty, rslot, align.max(8), end_l,
            end_l, out, vec_ty, rslot, align.max(8)
        ));
        out
    }

    fn emit_simd_float_binop_reg(
        &mut self,
        va: &str,
        vb: &str,
        op_expr: &Expr,
        vec_ty: &str,
        intrinsic_suffix: &str,
        temps: &mut Vec<String>,
    ) -> Result<String, String> {
        let op_const = match &op_expr.kind {
            ExprKind::Int(n) => Some(*n),
            _ => None,
        };
        let res = self.fresh_tmp();
        match op_const {
            Some(0) => self.code.push_str(&format!("  {} = fadd {} {}, {}\n", res, vec_ty, va, vb)),
            Some(1) => self.code.push_str(&format!("  {} = fsub {} {}, {}\n", res, vec_ty, va, vb)),
            Some(2) => self.code.push_str(&format!("  {} = fmul {} {}, {}\n", res, vec_ty, va, vb)),
            Some(3) => self.code.push_str(&format!("  {} = fdiv {} {}, {}\n", res, vec_ty, va, vb)),
            Some(4) => self.code.push_str(&format!(
                "  {} = call {} @llvm.minnum.{}({} {}, {} {})\n",
                res, vec_ty, intrinsic_suffix, vec_ty, va, vec_ty, vb
            )),
            Some(_) => self.code.push_str(&format!(
                "  {} = call {} @llvm.maxnum.{}({} {}, {} {})\n",
                res, vec_ty, intrinsic_suffix, vec_ty, va, vec_ty, vb
            )),
            None => {
                let opv = self.lower_expr_borrowed(op_expr, temps)?;
                let r0 = self.fresh_tmp();
                let r1 = self.fresh_tmp();
                let r2 = self.fresh_tmp();
                let r3 = self.fresh_tmp();
                let r4 = self.fresh_tmp();
                let r5 = self.fresh_tmp();
                let c0 = self.fresh_tmp();
                let c1 = self.fresh_tmp();
                let c2 = self.fresh_tmp();
                let c3 = self.fresh_tmp();
                let c4 = self.fresh_tmp();
                let s1 = self.fresh_tmp();
                let s2 = self.fresh_tmp();
                let s3 = self.fresh_tmp();
                let s4 = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = fadd {} {}, {}\n  {} = fsub {} {}, {}\n  {} = fmul {} {}, {}\n  {} = fdiv {} {}, {}\n  {} = call {} @llvm.minnum.{}({} {}, {} {})\n  {} = call {} @llvm.maxnum.{}({} {}, {} {})\n  {} = icmp eq i64 {}, 0\n  {} = icmp eq i64 {}, 1\n  {} = icmp eq i64 {}, 2\n  {} = icmp eq i64 {}, 3\n  {} = icmp eq i64 {}, 4\n  {} = select i1 {}, {} {}, {} {}\n  {} = select i1 {}, {} {}, {} {}\n  {} = select i1 {}, {} {}, {} {}\n  {} = select i1 {}, {} {}, {} {}\n  {} = select i1 {}, {} {}, {} {}\n",
                    r0, vec_ty, va, vb, r1, vec_ty, va, vb, r2, vec_ty, va, vb, r3, vec_ty, va, vb,
                    r4, vec_ty, intrinsic_suffix, vec_ty, va, vec_ty, vb,
                    r5, vec_ty, intrinsic_suffix, vec_ty, va, vec_ty, vb,
                    c0, opv, c1, opv, c2, opv, c3, opv, c4, opv,
                    s1, c4, vec_ty, r4, vec_ty, r5,
                    s2, c3, vec_ty, r3, vec_ty, s1,
                    s3, c2, vec_ty, r2, vec_ty, s2,
                    s4, c1, vec_ty, r1, vec_ty, s3,
                    res, c0, vec_ty, r0, vec_ty, s4
                ));
            }
        }
        Ok(res)
    }

    fn emit_simd_select_reg(&mut self, mask: &str, va: &str, vb: &str, vec_ty: &str, lanes: usize) -> String {
        let mt = self.fresh_tmp();
        let mv = self.fresh_tmp();
        let res = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = trunc i64 {} to i{}\n  {} = bitcast i{} {} to <{} x i1>\n  {} = select <{} x i1> {}, {} {}, {} {}\n",
            mt, mask, lanes, mv, lanes, mt, lanes, res, lanes, mv, vec_ty, va, vec_ty, vb
        ));
        res
    }

    /// Evaluates a SIMD vector expression directly into an LLVM vector SSA register (`<4 x double>`, etc.)
    /// without intermediate heap boxing:
    /// - `a[j]` on a flat `List[SimdVec]` emits a direct contiguous vector `load` (`!tbaa !10`)!
    /// - `simd_*_new(...)` / `simd_*_splat(...)` constructs the vector directly in registers!
    pub(super) fn lower_simd_vec_reg(
        &mut self,
        expr: &Expr,
        vec_ty: &str,
        elem_bytes: usize,
        temps: &mut Vec<String>,
    ) -> Result<String, String> {
        // Fast path 1: contiguous unboxed vector load from flat `List[SimdVec]`
        if let ExprKind::Index { target, index } = &expr.kind {
            let tty = self.infer_expr_type(target);
            if let Some((f_vty, f_bytes, _)) = self.flat_simd_list_info(&tty) {
                if f_vty == vec_ty && f_bytes == elem_bytes {
                    let t = self.lower_expr_borrowed(target, temps)?;
                    let idx = self.lower_expr_borrowed(index, temps)?;
                    let is_safe = self.is_index_proved_safe(expr.id);
                    if is_safe {
                        let base = self.fresh_tmp();
                        let data = self.fresh_tmp();
                        let ep = self.fresh_tmp();
                        let v = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 64\n  {} = getelementptr inbounds {}, ptr {}, i64 {}\n  {} = load {}, ptr {}, align 16, !tbaa !16\n",
                            base, t, data, base, ep, vec_ty, data, idx, v, vec_ty, ep
                        ));
                        return Ok(v);
                    } else {
                        let res_slot = format!("%fsimd_{}", { self.slot_id += 1; self.slot_id });
                        self.entry_allocas
                            .push_str(&format!("  {} = alloca {}, align 16\n", res_slot, vec_ty));
                        let ok_l = self.fresh_lbl("fsimd_ok");
                        let oob_l = self.fresh_lbl("fsimd_oob");
                        let end_l = self.fresh_lbl("fsimd_end");
                        let nz = self.fresh_tmp();
                        let base = self.fresh_tmp();
                        let lp = self.fresh_tmp();
                        let len_v = self.fresh_tmp();
                        let in_b = self.fresh_tmp();
                        let ok_all = self.fresh_tmp();
                        let data = self.fresh_tmp();
                        let ep = self.fresh_tmp();
                        let lv = self.fresh_tmp();
                        let out = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}_chk, label %{}\n{}_chk:\n  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8, !tbaa !8\n  {} = icmp ult i64 {}, {}\n  {} = and i1 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = getelementptr inbounds i8, ptr {}, i64 64\n  {} = getelementptr inbounds {}, ptr {}, i64 {}\n  {} = load {}, ptr {}, align 16, !tbaa !16\n  store {} {}, ptr {}, align 16\n  br label %{}\n{}:\n  store {} zeroinitializer, ptr {}, align 16\n  br label %{}\n{}:\n  {} = load {}, ptr {}, align 16\n",
                            nz, t, nz, ok_l, oob_l,
                            ok_l, base, t, lp, base, len_v, lp, in_b, idx, len_v, ok_all, nz, in_b, ok_all, ok_l, oob_l,
                            ok_l, data, base, ep, vec_ty, data, idx, lv, vec_ty, ep, vec_ty, lv, res_slot, end_l,
                            oob_l, vec_ty, res_slot, end_l,
                            end_l, out, vec_ty, res_slot
                        ));
                        return Ok(out);
                    }
                }
            }
        }
        // Fast path 2: construct SIMD vector directly in registers (zero heap allocation!)
        if let ExprKind::Call { callee, args } = &expr.kind {
            if let ExprKind::Ident(fname) = &callee.kind {
                match (fname.as_str(), vec_ty) {
                    ("simd_f64x4_new", "<4 x double>") if args.len() == 4 => {
                        let mut ds = Vec::new();
                        for a in args {
                            let raw = self.lower_expr_borrowed(&a.value, temps)?;
                            let d = self.fresh_tmp();
                            self.code.push_str(&format!("  {} = bitcast i64 {} to double\n", d, raw));
                            ds.push(d);
                        }
                        let v0 = self.fresh_tmp();
                        let v1 = self.fresh_tmp();
                        let v2 = self.fresh_tmp();
                        let v3 = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = insertelement <4 x double> undef, double {}, i32 0\n  {} = insertelement <4 x double> {}, double {}, i32 1\n  {} = insertelement <4 x double> {}, double {}, i32 2\n  {} = insertelement <4 x double> {}, double {}, i32 3\n",
                            v0, ds[0], v1, v0, ds[1], v2, v1, ds[2], v3, v2, ds[3]
                        ));
                        return Ok(v3);
                    }
                    ("simd_f64x4_splat", "<4 x double>") if args.len() == 1 => {
                        let raw = self.lower_expr_borrowed(&args[0].value, temps)?;
                        let d = self.fresh_tmp();
                        let v0 = self.fresh_tmp();
                        let vs = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = bitcast i64 {} to double\n  {} = insertelement <4 x double> undef, double {}, i32 0\n  {} = shufflevector <4 x double> {}, <4 x double> undef, <4 x i32> zeroinitializer\n",
                            d, raw, v0, d, vs, v0
                        ));
                        return Ok(vs);
                    }
                    ("simd_f32x4_new", "<4 x float>") if args.len() == 4 => {
                        let mut fs = Vec::new();
                        for a in args {
                            let raw = self.lower_expr_borrowed(&a.value, temps)?;
                            let t = self.fresh_tmp();
                            let f = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = trunc i64 {} to i32\n  {} = bitcast i32 {} to float\n",
                                t, raw, f, t
                            ));
                            fs.push(f);
                        }
                        let v0 = self.fresh_tmp();
                        let v1 = self.fresh_tmp();
                        let v2 = self.fresh_tmp();
                        let v3 = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = insertelement <4 x float> undef, float {}, i32 0\n  {} = insertelement <4 x float> {}, float {}, i32 1\n  {} = insertelement <4 x float> {}, float {}, i32 2\n  {} = insertelement <4 x float> {}, float {}, i32 3\n",
                            v0, fs[0], v1, v0, fs[1], v2, v1, fs[2], v3, v2, fs[3]
                        ));
                        return Ok(v3);
                    }
                    ("simd_f32x4_splat", "<4 x float>") if args.len() == 1 => {
                        let raw = self.lower_expr_borrowed(&args[0].value, temps)?;
                        let t = self.fresh_tmp();
                        let f = self.fresh_tmp();
                        let v0 = self.fresh_tmp();
                        let vs = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = trunc i64 {} to i32\n  {} = bitcast i32 {} to float\n  {} = insertelement <4 x float> undef, float {}, i32 0\n  {} = shufflevector <4 x float> {}, <4 x float> undef, <4 x i32> zeroinitializer\n",
                            t, raw, f, t, v0, f, vs, v0
                        ));
                        return Ok(vs);
                    }
                    ("simd_i64x4_new", "<4 x i64>") if args.len() == 4 => {
                        let mut vs = Vec::new();
                        for a in args {
                            vs.push(self.lower_expr_borrowed(&a.value, temps)?);
                        }
                        let v0 = self.fresh_tmp();
                        let v1 = self.fresh_tmp();
                        let v2 = self.fresh_tmp();
                        let v3 = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = insertelement <4 x i64> undef, i64 {}, i32 0\n  {} = insertelement <4 x i64> {}, i64 {}, i32 1\n  {} = insertelement <4 x i64> {}, i64 {}, i32 2\n  {} = insertelement <4 x i64> {}, i64 {}, i32 3\n",
                            v0, vs[0], v1, v0, vs[1], v2, v1, vs[2], v3, v2, vs[3]
                        ));
                        return Ok(v3);
                    }
                    ("simd_i64x4_splat", "<4 x i64>") if args.len() == 1 => {
                        let raw = self.lower_expr_borrowed(&args[0].value, temps)?;
                        let v0 = self.fresh_tmp();
                        let vs = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = insertelement <4 x i64> undef, i64 {}, i32 0\n  {} = shufflevector <4 x i64> {}, <4 x i64> undef, <4 x i32> zeroinitializer\n",
                            v0, raw, vs, v0
                        ));
                        return Ok(vs);
                    }
                    ("simd_i32x4_new", "<4 x i32>") if args.len() == 4 => {
                        let mut vs = Vec::new();
                        for a in args {
                            let raw = self.lower_expr_borrowed(&a.value, temps)?;
                            let t = self.fresh_tmp();
                            self.code.push_str(&format!("  {} = trunc i64 {} to i32\n", t, raw));
                            vs.push(t);
                        }
                        let v0 = self.fresh_tmp();
                        let v1 = self.fresh_tmp();
                        let v2 = self.fresh_tmp();
                        let v3 = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = insertelement <4 x i32> undef, i32 {}, i32 0\n  {} = insertelement <4 x i32> {}, i32 {}, i32 1\n  {} = insertelement <4 x i32> {}, i32 {}, i32 2\n  {} = insertelement <4 x i32> {}, i32 {}, i32 3\n",
                            v0, vs[0], v1, v0, vs[1], v2, v1, vs[2], v3, v2, vs[3]
                        ));
                        return Ok(v3);
                    }
                    ("simd_i32x4_splat", "<4 x i32>") if args.len() == 1 => {
                        let raw = self.lower_expr_borrowed(&args[0].value, temps)?;
                        let t = self.fresh_tmp();
                        let v0 = self.fresh_tmp();
                        let vs = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = trunc i64 {} to i32\n  {} = insertelement <4 x i32> undef, i32 {}, i32 0\n  {} = shufflevector <4 x i32> {}, <4 x i32> undef, <4 x i32> zeroinitializer\n",
                            t, raw, v0, t, vs, v0
                        ));
                        return Ok(vs);
                    }
                    ("simd_u8x16_splat", "<16 x i8>") if args.len() == 1 => {
                        let raw = self.lower_expr_borrowed(&args[0].value, temps)?;
                        let t = self.fresh_tmp();
                        let v0 = self.fresh_tmp();
                        let vs = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = trunc i64 {} to i8\n  {} = insertelement <16 x i8> undef, i8 {}, i32 0\n  {} = shufflevector <16 x i8> {}, <16 x i8> undef, <16 x i32> zeroinitializer\n",
                            t, raw, v0, t, vs, v0
                        ));
                        return Ok(vs);
                    }
                    ("simd_u8x16_load_bytes", "<16 x i8>") if args.len() == 2 => {
                        let buf = self.lower_expr_borrowed(&args[0].value, temps)?;
                        let off = self.lower_expr_borrowed(&args[1].value, temps)?;
                        return Ok(self.emit_simd_mem_load_reg(&buf, &off, "<16 x i8>", 16, 1, 1));
                    }
                    ("simd_f32x4_load", "<4 x float>") if args.len() == 2 => {
                        let xs = self.lower_expr_borrowed(&args[0].value, temps)?;
                        let off = self.lower_expr_borrowed(&args[1].value, temps)?;
                        return Ok(self.emit_simd_mem_load_reg(&xs, &off, "<4 x float>", 4, 4, 4));
                    }
                    ("simd_f64x4_load", "<4 x double>") if args.len() == 2 => {
                        let xs = self.lower_expr_borrowed(&args[0].value, temps)?;
                        let off = self.lower_expr_borrowed(&args[1].value, temps)?;
                        return Ok(self.emit_simd_mem_load_reg(&xs, &off, "<4 x double>", 4, 8, 8));
                    }
                    ("simd_f32x8_splat", "<8 x float>") if args.len() == 1 => {
                        let raw = self.lower_expr_borrowed(&args[0].value, temps)?;
                        let t = self.fresh_tmp();
                        let f = self.fresh_tmp();
                        let v0 = self.fresh_tmp();
                        let vs = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = trunc i64 {} to i32\n  {} = bitcast i32 {} to float\n  {} = insertelement <8 x float> undef, float {}, i32 0\n  {} = shufflevector <8 x float> {}, <8 x float> undef, <8 x i32> zeroinitializer\n",
                            t, raw, f, t, v0, f, vs, v0
                        ));
                        return Ok(vs);
                    }
                    ("simd_f32x8_from_halves", "<8 x float>") if args.len() == 2 => {
                        let vlo = self.lower_simd_vec_reg(&args[0].value, "<4 x float>", 16, temps)?;
                        let vhi = self.lower_simd_vec_reg(&args[1].value, "<4 x float>", 16, temps)?;
                        let v8 = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = shufflevector <4 x float> {}, <4 x float> {}, <8 x i32> <i32 0, i32 1, i32 2, i32 3, i32 4, i32 5, i32 6, i32 7>\n",
                            v8, vlo, vhi
                        ));
                        return Ok(v8);
                    }
                    ("simd_f32x8_load", "<8 x float>") if args.len() == 2 => {
                        let xs = self.lower_expr_borrowed(&args[0].value, temps)?;
                        let off = self.lower_expr_borrowed(&args[1].value, temps)?;
                        return Ok(self.emit_simd_mem_load_reg(&xs, &off, "<8 x float>", 8, 4, 4));
                    }
                    ("simd_f32x4_binop", "<4 x float>") if args.len() == 3 => {
                        let va = self.lower_simd_vec_reg(&args[0].value, "<4 x float>", 16, temps)?;
                        let vb = self.lower_simd_vec_reg(&args[1].value, "<4 x float>", 16, temps)?;
                        return self.emit_simd_float_binop_reg(&va, &vb, &args[2].value, "<4 x float>", "v4f32", temps);
                    }
                    ("simd_f64x4_binop", "<4 x double>") if args.len() == 3 => {
                        let va = self.lower_simd_vec_reg(&args[0].value, "<4 x double>", 32, temps)?;
                        let vb = self.lower_simd_vec_reg(&args[1].value, "<4 x double>", 32, temps)?;
                        return self.emit_simd_float_binop_reg(&va, &vb, &args[2].value, "<4 x double>", "v4f64", temps);
                    }
                    ("simd_f32x8_binop", "<8 x float>") if args.len() == 3 => {
                        let va = self.lower_simd_vec_reg(&args[0].value, "<8 x float>", 32, temps)?;
                        let vb = self.lower_simd_vec_reg(&args[1].value, "<8 x float>", 32, temps)?;
                        return self.emit_simd_float_binop_reg(&va, &vb, &args[2].value, "<8 x float>", "v8f32", temps);
                    }
                    ("simd_f32x4_fma", "<4 x float>") if args.len() == 3 => {
                        let va = self.lower_simd_vec_reg(&args[0].value, "<4 x float>", 16, temps)?;
                        let vb = self.lower_simd_vec_reg(&args[1].value, "<4 x float>", 16, temps)?;
                        let vc = self.lower_simd_vec_reg(&args[2].value, "<4 x float>", 16, temps)?;
                        let res = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = call <4 x float> @llvm.fma.v4f32(<4 x float> {}, <4 x float> {}, <4 x float> {})\n",
                            res, va, vb, vc
                        ));
                        return Ok(res);
                    }
                    ("simd_f64x4_fma", "<4 x double>") if args.len() == 3 => {
                        let va = self.lower_simd_vec_reg(&args[0].value, "<4 x double>", 32, temps)?;
                        let vb = self.lower_simd_vec_reg(&args[1].value, "<4 x double>", 32, temps)?;
                        let vc = self.lower_simd_vec_reg(&args[2].value, "<4 x double>", 32, temps)?;
                        let res = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = call <4 x double> @llvm.fma.v4f64(<4 x double> {}, <4 x double> {}, <4 x double> {})\n",
                            res, va, vb, vc
                        ));
                        return Ok(res);
                    }
                    ("simd_f32x8_fma", "<8 x float>") if args.len() == 3 => {
                        let va = self.lower_simd_vec_reg(&args[0].value, "<8 x float>", 32, temps)?;
                        let vb = self.lower_simd_vec_reg(&args[1].value, "<8 x float>", 32, temps)?;
                        let vc = self.lower_simd_vec_reg(&args[2].value, "<8 x float>", 32, temps)?;
                        let res = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = call <8 x float> @llvm.fma.v8f32(<8 x float> {}, <8 x float> {}, <8 x float> {})\n",
                            res, va, vb, vc
                        ));
                        return Ok(res);
                    }
                    ("simd_f32x4_select", "<4 x float>") if args.len() == 3 => {
                        let m = self.lower_expr_borrowed(&args[0].value, temps)?;
                        let va = self.lower_simd_vec_reg(&args[1].value, "<4 x float>", 16, temps)?;
                        let vb = self.lower_simd_vec_reg(&args[2].value, "<4 x float>", 16, temps)?;
                        return Ok(self.emit_simd_select_reg(&m, &va, &vb, "<4 x float>", 4));
                    }
                    ("simd_f64x4_select", "<4 x double>") if args.len() == 3 => {
                        let m = self.lower_expr_borrowed(&args[0].value, temps)?;
                        let va = self.lower_simd_vec_reg(&args[1].value, "<4 x double>", 32, temps)?;
                        let vb = self.lower_simd_vec_reg(&args[2].value, "<4 x double>", 32, temps)?;
                        return Ok(self.emit_simd_select_reg(&m, &va, &vb, "<4 x double>", 4));
                    }
                    ("simd_f32x8_select", "<8 x float>") if args.len() == 3 => {
                        let m = self.lower_expr_borrowed(&args[0].value, temps)?;
                        let va = self.lower_simd_vec_reg(&args[1].value, "<8 x float>", 32, temps)?;
                        let vb = self.lower_simd_vec_reg(&args[2].value, "<8 x float>", 32, temps)?;
                        return Ok(self.emit_simd_select_reg(&m, &va, &vb, "<8 x float>", 8));
                    }
                    ("simd_i32x4_binop", "<4 x i32>") if args.len() == 3 => {
                        let va = self.lower_simd_vec_reg(&args[0].value, "<4 x i32>", 16, temps)?;
                        let vb = self.lower_simd_vec_reg(&args[1].value, "<4 x i32>", 16, temps)?;
                        if let ExprKind::Int(op) = &args[2].value.kind {
                            let res = self.fresh_tmp();
                            let ins = match op { 0 => "add", 1 => "sub", _ => "mul" };
                            self.code.push_str(&format!("  {} = {} <4 x i32> {}, {}\n", res, ins, va, vb));
                            return Ok(res);
                        }
                    }
                    ("simd_i64x4_binop", "<4 x i64>") if args.len() == 3 => {
                        let va = self.lower_simd_vec_reg(&args[0].value, "<4 x i64>", 32, temps)?;
                        let vb = self.lower_simd_vec_reg(&args[1].value, "<4 x i64>", 32, temps)?;
                        if let ExprKind::Int(op) = &args[2].value.kind {
                            let res = self.fresh_tmp();
                            let ins = match op { 0 => "add", 1 => "sub", _ => "mul" };
                            self.code.push_str(&format!("  {} = {} <4 x i64> {}, {}\n", res, ins, va, vb));
                            return Ok(res);
                        }
                    }
                    ("simd_u8x16_binop", "<16 x i8>") if args.len() == 3 => {
                        let va = self.lower_simd_vec_reg(&args[0].value, "<16 x i8>", 16, temps)?;
                        let vb = self.lower_simd_vec_reg(&args[1].value, "<16 x i8>", 16, temps)?;
                        if let ExprKind::Int(op) = &args[2].value.kind {
                            let res = self.fresh_tmp();
                            let ins = match op { 0 => "add", 1 => "sub", _ => "xor" };
                            self.code.push_str(&format!("  {} = {} <16 x i8> {}, {}\n", res, ins, va, vb));
                            return Ok(res);
                        }
                    }
                    _ => {}
                }
            }
        }
        // Fallback: load vector from boxed SIMD handle
        let vh = self.lower_expr_borrowed(expr, temps)?;
        let di = self.fresh_tmp();
        let dp = self.fresh_tmp();
        let v = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n  {} = load {}, ptr {}, align 8\n",
            di, vh, dp, di, v, vec_ty, dp
        ));
        Ok(v)
    }

    /// Native LLVM SIMD Vector IR emitter (`<4 x float>`, `<4 x double>`, `<4 x i32>`, `<4 x i64>`, `<16 x i8>`).
    pub(super) fn try_emit_simd_builtin(
        &mut self,
        fname: &str,
        args: &[CallArg],
        expected_ty: Option<&TypeExpr>,
    ) -> Result<Option<String>, String> {
        if !fname.starts_with("simd_") {
            return Ok(None);
        }
        let mut temps = Vec::new();
        let alloc_vec = |cg: &mut Self, bytes: usize| -> (String, String) {
            let obj = cg.fresh_tmp();
            let di = cg.fresh_tmp();
            let dp = cg.fresh_tmp();
            cg.code.push_str(&format!(
                "  {} = call i64 @taut_cstruct_alloc(i64 {})\n  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n",
                obj, bytes, di, obj, dp, di
            ));
            (obj, dp)
        };

        let out = match fname {
            "simd_f32x4_new" if args.len() == 4 => {
                let mut fs = Vec::new();
                for a in args {
                    let raw = self.lower_expr_borrowed(&a.value, &mut temps)?;
                    let t = self.fresh_tmp();
                    let f = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = trunc i64 {} to i32\n  {} = bitcast i32 {} to float\n",
                        t, raw, f, t
                    ));
                    fs.push(f);
                }
                let (obj, dp) = alloc_vec(self, 16);
                let v0 = self.fresh_tmp();
                let v1 = self.fresh_tmp();
                let v2 = self.fresh_tmp();
                let v3 = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = insertelement <4 x float> undef, float {}, i32 0\n  {} = insertelement <4 x float> {}, float {}, i32 1\n  {} = insertelement <4 x float> {}, float {}, i32 2\n  {} = insertelement <4 x float> {}, float {}, i32 3\n  store <4 x float> {}, ptr {}, align 8\n",
                    v0, fs[0], v1, v0, fs[1], v2, v1, fs[2], v3, v2, fs[3], v3, dp
                ));
                obj
            }
            "simd_f32x4_splat" if args.len() == 1 => {
                let raw = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                let t = self.fresh_tmp();
                let f = self.fresh_tmp();
                let v0 = self.fresh_tmp();
                let vs = self.fresh_tmp();
                let (obj, dp) = alloc_vec(self, 16);
                self.code.push_str(&format!(
                    "  {} = trunc i64 {} to i32\n  {} = bitcast i32 {} to float\n  {} = insertelement <4 x float> undef, float {}, i32 0\n  {} = shufflevector <4 x float> {}, <4 x float> undef, <4 x i32> zeroinitializer\n  store <4 x float> {}, ptr {}, align 8\n",
                    t, raw, f, t, v0, f, vs, v0, vs, dp
                ));
                obj
            }
            "simd_f32x4_lane" if args.len() == 2 => {
                let v = self.lower_simd_vec_reg(&args[0].value, "<4 x float>", 16, &mut temps)?;
                let idx = self.lower_expr_borrowed(&args[1].value, &mut temps)?;
                let i32x = self.fresh_tmp();
                let f = self.fresh_tmp();
                let b = self.fresh_tmp();
                let z = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = trunc i64 {} to i32\n  {} = extractelement <4 x float> {}, i32 {}\n  {} = bitcast float {} to i32\n  {} = zext i32 {} to i64\n",
                    i32x, idx, f, v, i32x, b, f, z, b
                ));
                z
            }
            "simd_f32x4_binop" if args.len() == 3 => {
                let va = self.lower_simd_vec_reg(&args[0].value, "<4 x float>", 16, &mut temps)?;
                let vb = self.lower_simd_vec_reg(&args[1].value, "<4 x float>", 16, &mut temps)?;
                let (obj, dp) = alloc_vec(self, 16);
                let op_const = match &args[2].value.kind {
                    ExprKind::Int(n) => Some(*n),
                    _ => None,
                };
                let res = self.fresh_tmp();
                match op_const {
                    Some(0) => self.code.push_str(&format!("  {} = fadd <4 x float> {}, {}\n", res, va, vb)),
                    Some(1) => self.code.push_str(&format!("  {} = fsub <4 x float> {}, {}\n", res, va, vb)),
                    Some(2) => self.code.push_str(&format!("  {} = fmul <4 x float> {}, {}\n", res, va, vb)),
                    Some(3) => self.code.push_str(&format!("  {} = fdiv <4 x float> {}, {}\n", res, va, vb)),
                    Some(4) => self.code.push_str(&format!("  {} = call <4 x float> @llvm.minnum.v4f32(<4 x float> {}, <4 x float> {})\n", res, va, vb)),
                    Some(_) => self.code.push_str(&format!("  {} = call <4 x float> @llvm.maxnum.v4f32(<4 x float> {}, <4 x float> {})\n", res, va, vb)),
                    None => {
                        let opv = self.lower_expr_borrowed(&args[2].value, &mut temps)?;
                        let r0 = self.fresh_tmp();
                        let r1 = self.fresh_tmp();
                        let r2 = self.fresh_tmp();
                        let r3 = self.fresh_tmp();
                        let r4 = self.fresh_tmp();
                        let r5 = self.fresh_tmp();
                        let c0 = self.fresh_tmp();
                        let c1 = self.fresh_tmp();
                        let c2 = self.fresh_tmp();
                        let c3 = self.fresh_tmp();
                        let c4 = self.fresh_tmp();
                        let s1 = self.fresh_tmp();
                        let s2 = self.fresh_tmp();
                        let s3 = self.fresh_tmp();
                        let s4 = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = fadd <4 x float> {}, {}\n  {} = fsub <4 x float> {}, {}\n  {} = fmul <4 x float> {}, {}\n  {} = fdiv <4 x float> {}, {}\n  {} = call <4 x float> @llvm.minnum.v4f32(<4 x float> {}, <4 x float> {})\n  {} = call <4 x float> @llvm.maxnum.v4f32(<4 x float> {}, <4 x float> {})\n  {} = icmp eq i64 {}, 0\n  {} = icmp eq i64 {}, 1\n  {} = icmp eq i64 {}, 2\n  {} = icmp eq i64 {}, 3\n  {} = icmp eq i64 {}, 4\n  {} = select i1 {}, <4 x float> {}, <4 x float> {}\n  {} = select i1 {}, <4 x float> {}, <4 x float> {}\n  {} = select i1 {}, <4 x float> {}, <4 x float> {}\n  {} = select i1 {}, <4 x float> {}, <4 x float> {}\n  {} = select i1 {}, <4 x float> {}, <4 x float> {}\n",
                            r0, va, vb, r1, va, vb, r2, va, vb, r3, va, vb, r4, va, vb, r5, va, vb,
                            c0, opv, c1, opv, c2, opv, c3, opv, c4, opv,
                            s1, c4, r4, r5, s2, c3, r3, s1, s3, c2, r2, s2, s4, c1, r1, s3, res, c0, r0, s4
                        ));
                    }
                }
                self.code.push_str(&format!("  store <4 x float> {}, ptr {}, align 8\n", res, dp));
                obj
            }
            "simd_f32x4_fma" if args.len() == 3 => {
                let va = self.lower_simd_vec_reg(&args[0].value, "<4 x float>", 16, &mut temps)?;
                let vb = self.lower_simd_vec_reg(&args[1].value, "<4 x float>", 16, &mut temps)?;
                let vc = self.lower_simd_vec_reg(&args[2].value, "<4 x float>", 16, &mut temps)?;
                let (obj, dp) = alloc_vec(self, 16);
                let res = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = call <4 x float> @llvm.fma.v4f32(<4 x float> {}, <4 x float> {}, <4 x float> {})\n  store <4 x float> {}, ptr {}, align 8\n",
                    res, va, vb, vc, res, dp
                ));
                obj
            }
            "simd_f32x4_reduce_sum" if args.len() == 1 => {
                let v = self.lower_simd_vec_reg(&args[0].value, "<4 x float>", 16, &mut temps)?;
                let sum = self.fresh_tmp();
                let b = self.fresh_tmp();
                let z = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = call float @llvm.vector.reduce.fadd.v4f32(float -0.0, <4 x float> {})\n  {} = bitcast float {} to i32\n  {} = zext i32 {} to i64\n",
                    sum, v, b, sum, z, b
                ));
                z
            }
            "simd_f32x4_dot" if args.len() == 2 => {
                let va = self.lower_simd_vec_reg(&args[0].value, "<4 x float>", 16, &mut temps)?;
                let vb = self.lower_simd_vec_reg(&args[1].value, "<4 x float>", 16, &mut temps)?;
                let prod = self.fresh_tmp();
                let lo = self.fresh_tmp();
                let hi = self.fresh_tmp();
                let p2 = self.fresh_tmp();
                let e0 = self.fresh_tmp();
                let e1 = self.fresh_tmp();
                let sum = self.fresh_tmp();
                let b = self.fresh_tmp();
                let z = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = fmul <4 x float> {}, {}\n  {} = shufflevector <4 x float> {}, <4 x float> poison, <2 x i32> <i32 0, i32 1>\n  {} = shufflevector <4 x float> {}, <4 x float> poison, <2 x i32> <i32 2, i32 3>\n  {} = fadd <2 x float> {}, {}\n  {} = extractelement <2 x float> {}, i32 0\n  {} = extractelement <2 x float> {}, i32 1\n  {} = fadd float {}, {}\n  {} = bitcast float {} to i32\n  {} = zext i32 {} to i64\n",
                    prod, va, vb, lo, prod, hi, prod, p2, lo, hi, e0, p2, e1, p2, sum, e0, e1, b, sum, z, b
                ));
                z
            }
            "simd_f64x4_new" if args.len() == 4 => {
                let mut ds = Vec::new();
                for a in args {
                    let raw = self.lower_expr_borrowed(&a.value, &mut temps)?;
                    let d = self.fresh_tmp();
                    self.code.push_str(&format!("  {} = bitcast i64 {} to double\n", d, raw));
                    ds.push(d);
                }
                let (obj, dp) = alloc_vec(self, 32);
                let v0 = self.fresh_tmp();
                let v1 = self.fresh_tmp();
                let v2 = self.fresh_tmp();
                let v3 = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = insertelement <4 x double> undef, double {}, i32 0\n  {} = insertelement <4 x double> {}, double {}, i32 1\n  {} = insertelement <4 x double> {}, double {}, i32 2\n  {} = insertelement <4 x double> {}, double {}, i32 3\n  store <4 x double> {}, ptr {}, align 8\n",
                    v0, ds[0], v1, v0, ds[1], v2, v1, ds[2], v3, v2, ds[3], v3, dp
                ));
                obj
            }
            "simd_f64x4_splat" if args.len() == 1 => {
                let raw = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                let d = self.fresh_tmp();
                let v0 = self.fresh_tmp();
                let vs = self.fresh_tmp();
                let (obj, dp) = alloc_vec(self, 32);
                self.code.push_str(&format!(
                    "  {} = bitcast i64 {} to double\n  {} = insertelement <4 x double> undef, double {}, i32 0\n  {} = shufflevector <4 x double> {}, <4 x double> undef, <4 x i32> zeroinitializer\n  store <4 x double> {}, ptr {}, align 8\n",
                    d, raw, v0, d, vs, v0, vs, dp
                ));
                obj
            }
            "simd_f64x4_lane" if args.len() == 2 => {
                let v = self.lower_simd_vec_reg(&args[0].value, "<4 x double>", 32, &mut temps)?;
                let idx = self.lower_expr_borrowed(&args[1].value, &mut temps)?;
                let i32x = self.fresh_tmp();
                let d = self.fresh_tmp();
                let b = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = trunc i64 {} to i32\n  {} = extractelement <4 x double> {}, i32 {}\n  {} = bitcast double {} to i64\n",
                    i32x, idx, d, v, i32x, b, d
                ));
                b
            }
            "simd_f64x4_binop" if args.len() == 3 => {
                let va = self.lower_simd_vec_reg(&args[0].value, "<4 x double>", 32, &mut temps)?;
                let vb = self.lower_simd_vec_reg(&args[1].value, "<4 x double>", 32, &mut temps)?;
                let (obj, dp) = alloc_vec(self, 32);
                let op_const = match &args[2].value.kind {
                    ExprKind::Int(n) => Some(*n),
                    _ => None,
                };
                let res = self.fresh_tmp();
                match op_const {
                    Some(0) => self.code.push_str(&format!("  {} = fadd <4 x double> {}, {}\n", res, va, vb)),
                    Some(1) => self.code.push_str(&format!("  {} = fsub <4 x double> {}, {}\n", res, va, vb)),
                    Some(2) => self.code.push_str(&format!("  {} = fmul <4 x double> {}, {}\n", res, va, vb)),
                    Some(3) => self.code.push_str(&format!("  {} = fdiv <4 x double> {}, {}\n", res, va, vb)),
                    Some(4) => self.code.push_str(&format!("  {} = call <4 x double> @llvm.minnum.v4f64(<4 x double> {}, <4 x double> {})\n", res, va, vb)),
                    Some(_) => self.code.push_str(&format!("  {} = call <4 x double> @llvm.maxnum.v4f64(<4 x double> {}, <4 x double> {})\n", res, va, vb)),
                    None => {
                        let opv = self.lower_expr_borrowed(&args[2].value, &mut temps)?;
                        let r0 = self.fresh_tmp();
                        let r1 = self.fresh_tmp();
                        let r2 = self.fresh_tmp();
                        let r3 = self.fresh_tmp();
                        let r4 = self.fresh_tmp();
                        let r5 = self.fresh_tmp();
                        let c0 = self.fresh_tmp();
                        let c1 = self.fresh_tmp();
                        let c2 = self.fresh_tmp();
                        let c3 = self.fresh_tmp();
                        let c4 = self.fresh_tmp();
                        let s1 = self.fresh_tmp();
                        let s2 = self.fresh_tmp();
                        let s3 = self.fresh_tmp();
                        let s4 = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = fadd <4 x double> {}, {}\n  {} = fsub <4 x double> {}, {}\n  {} = fmul <4 x double> {}, {}\n  {} = fdiv <4 x double> {}, {}\n  {} = call <4 x double> @llvm.minnum.v4f64(<4 x double> {}, <4 x double> {})\n  {} = call <4 x double> @llvm.maxnum.v4f64(<4 x double> {}, <4 x double> {})\n  {} = icmp eq i64 {}, 0\n  {} = icmp eq i64 {}, 1\n  {} = icmp eq i64 {}, 2\n  {} = icmp eq i64 {}, 3\n  {} = icmp eq i64 {}, 4\n  {} = select i1 {}, <4 x double> {}, <4 x double> {}\n  {} = select i1 {}, <4 x double> {}, <4 x double> {}\n  {} = select i1 {}, <4 x double> {}, <4 x double> {}\n  {} = select i1 {}, <4 x double> {}, <4 x double> {}\n  {} = select i1 {}, <4 x double> {}, <4 x double> {}\n",
                            r0, va, vb, r1, va, vb, r2, va, vb, r3, va, vb, r4, va, vb, r5, va, vb,
                            c0, opv, c1, opv, c2, opv, c3, opv, c4, opv,
                            s1, c4, r4, r5, s2, c3, r3, s1, s3, c2, r2, s2, s4, c1, r1, s3, res, c0, r0, s4
                        ));
                    }
                }
                self.code.push_str(&format!("  store <4 x double> {}, ptr {}, align 8\n", res, dp));
                obj
            }
            "simd_f64x4_fma" if args.len() == 3 => {
                let va = self.lower_simd_vec_reg(&args[0].value, "<4 x double>", 32, &mut temps)?;
                let vb = self.lower_simd_vec_reg(&args[1].value, "<4 x double>", 32, &mut temps)?;
                let vc = self.lower_simd_vec_reg(&args[2].value, "<4 x double>", 32, &mut temps)?;
                let (obj, dp) = alloc_vec(self, 32);
                let res = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = call <4 x double> @llvm.fma.v4f64(<4 x double> {}, <4 x double> {}, <4 x double> {})\n  store <4 x double> {}, ptr {}, align 8\n",
                    res, va, vb, vc, res, dp
                ));
                obj
            }
            "simd_f64x4_reduce_sum" if args.len() == 1 => {
                let v = self.lower_simd_vec_reg(&args[0].value, "<4 x double>", 32, &mut temps)?;
                let sum = self.fresh_tmp();
                let b = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = call double @llvm.vector.reduce.fadd.v4f64(double -0.0, <4 x double> {})\n  {} = bitcast double {} to i64\n",
                    sum, v, b, sum
                ));
                b
            }
            "simd_f64x4_dot" if args.len() == 2 => {
                let va = self.lower_simd_vec_reg(&args[0].value, "<4 x double>", 32, &mut temps)?;
                let vb = self.lower_simd_vec_reg(&args[1].value, "<4 x double>", 32, &mut temps)?;
                let a0 = self.fresh_tmp();
                let a1 = self.fresh_tmp();
                let b0 = self.fresh_tmp();
                let b1 = self.fresh_tmp();
                let p0 = self.fresh_tmp();
                let p2 = self.fresh_tmp();
                let e0 = self.fresh_tmp();
                let e1 = self.fresh_tmp();
                let sum = self.fresh_tmp();
                let b = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = shufflevector <4 x double> {}, <4 x double> poison, <2 x i32> <i32 0, i32 1>\n  {} = shufflevector <4 x double> {}, <4 x double> poison, <2 x i32> <i32 2, i32 3>\n  {} = shufflevector <4 x double> {}, <4 x double> poison, <2 x i32> <i32 0, i32 1>\n  {} = shufflevector <4 x double> {}, <4 x double> poison, <2 x i32> <i32 2, i32 3>\n  {} = fmul <2 x double> {}, {}\n  {} = call <2 x double> @llvm.fma.v2f64(<2 x double> {}, <2 x double> {}, <2 x double> {})\n  {} = extractelement <2 x double> {}, i32 0\n  {} = extractelement <2 x double> {}, i32 1\n  {} = fadd double {}, {}\n  {} = bitcast double {} to i64\n",
                    a0, va, a1, va, b0, vb, b1, vb, p0, a0, b0, p2, a1, b1, p0, e0, p2, e1, p2, sum, e0, e1, b, sum
                ));
                b
            }
            "simd_i32x4_new" if args.len() == 4 => {
                let mut vs = Vec::new();
                for a in args {
                    let raw = self.lower_expr_borrowed(&a.value, &mut temps)?;
                    let t = self.fresh_tmp();
                    self.code.push_str(&format!("  {} = trunc i64 {} to i32\n", t, raw));
                    vs.push(t);
                }
                let (obj, dp) = alloc_vec(self, 16);
                let v0 = self.fresh_tmp();
                let v1 = self.fresh_tmp();
                let v2 = self.fresh_tmp();
                let v3 = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = insertelement <4 x i32> undef, i32 {}, i32 0\n  {} = insertelement <4 x i32> {}, i32 {}, i32 1\n  {} = insertelement <4 x i32> {}, i32 {}, i32 2\n  {} = insertelement <4 x i32> {}, i32 {}, i32 3\n  store <4 x i32> {}, ptr {}, align 8\n",
                    v0, vs[0], v1, v0, vs[1], v2, v1, vs[2], v3, v2, vs[3], v3, dp
                ));
                obj
            }
            "simd_i32x4_splat" if args.len() == 1 => {
                let raw = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                let t = self.fresh_tmp();
                let v0 = self.fresh_tmp();
                let vs = self.fresh_tmp();
                let (obj, dp) = alloc_vec(self, 16);
                self.code.push_str(&format!(
                    "  {} = trunc i64 {} to i32\n  {} = insertelement <4 x i32> undef, i32 {}, i32 0\n  {} = shufflevector <4 x i32> {}, <4 x i32> undef, <4 x i32> zeroinitializer\n  store <4 x i32> {}, ptr {}, align 8\n",
                    t, raw, v0, t, vs, v0, vs, dp
                ));
                obj
            }
            "simd_i32x4_lane" if args.len() == 2 => {
                let v = self.lower_simd_vec_reg(&args[0].value, "<4 x i32>", 16, &mut temps)?;
                let idx = self.lower_expr_borrowed(&args[1].value, &mut temps)?;
                let i32x = self.fresh_tmp();
                let el = self.fresh_tmp();
                let ex = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = trunc i64 {} to i32\n  {} = extractelement <4 x i32> {}, i32 {}\n  {} = sext i32 {} to i64\n",
                    i32x, idx, el, v, i32x, ex, el
                ));
                ex
            }
            "simd_i32x4_binop" if args.len() == 3 => {
                let va = self.lower_simd_vec_reg(&args[0].value, "<4 x i32>", 16, &mut temps)?;
                let vb = self.lower_simd_vec_reg(&args[1].value, "<4 x i32>", 16, &mut temps)?;
                let (obj, dp) = alloc_vec(self, 16);
                let op_const = match &args[2].value.kind {
                    ExprKind::Int(n) => Some(*n),
                    _ => None,
                };
                let res = self.fresh_tmp();
                match op_const {
                    Some(0) => self.code.push_str(&format!("  {} = add <4 x i32> {}, {}\n", res, va, vb)),
                    Some(1) => self.code.push_str(&format!("  {} = sub <4 x i32> {}, {}\n", res, va, vb)),
                    Some(_) => self.code.push_str(&format!("  {} = mul <4 x i32> {}, {}\n", res, va, vb)),
                    None => {
                        let opv = self.lower_expr_borrowed(&args[2].value, &mut temps)?;
                        let r0 = self.fresh_tmp();
                        let r1 = self.fresh_tmp();
                        let r2 = self.fresh_tmp();
                        let c0 = self.fresh_tmp();
                        let c1 = self.fresh_tmp();
                        let s1 = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = add <4 x i32> {}, {}\n  {} = sub <4 x i32> {}, {}\n  {} = mul <4 x i32> {}, {}\n  {} = icmp eq i64 {}, 0\n  {} = icmp eq i64 {}, 1\n  {} = select i1 {}, <4 x i32> {}, <4 x i32> {}\n  {} = select i1 {}, <4 x i32> {}, <4 x i32> {}\n",
                            r0, va, vb, r1, va, vb, r2, va, vb, c0, opv, c1, opv, s1, c1, r1, r2, res, c0, r0, s1
                        ));
                    }
                }
                self.code.push_str(&format!("  store <4 x i32> {}, ptr {}, align 8\n", res, dp));
                obj
            }
            "simd_i32x4_reduce_sum" if args.len() == 1 => {
                let v = self.lower_simd_vec_reg(&args[0].value, "<4 x i32>", 16, &mut temps)?;
                let sum = self.fresh_tmp();
                let ex = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = call i32 @llvm.vector.reduce.add.v4i32(<4 x i32> {})\n  {} = sext i32 {} to i64\n",
                    sum, v, ex, sum
                ));
                ex
            }
            "simd_i64x4_new" if args.len() == 4 => {
                let mut vs = Vec::new();
                for a in args {
                    vs.push(self.lower_expr_borrowed(&a.value, &mut temps)?);
                }
                let (obj, dp) = alloc_vec(self, 32);
                let v0 = self.fresh_tmp();
                let v1 = self.fresh_tmp();
                let v2 = self.fresh_tmp();
                let v3 = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = insertelement <4 x i64> undef, i64 {}, i32 0\n  {} = insertelement <4 x i64> {}, i64 {}, i32 1\n  {} = insertelement <4 x i64> {}, i64 {}, i32 2\n  {} = insertelement <4 x i64> {}, i64 {}, i32 3\n  store <4 x i64> {}, ptr {}, align 8\n",
                    v0, vs[0], v1, v0, vs[1], v2, v1, vs[2], v3, v2, vs[3], v3, dp
                ));
                obj
            }
            "simd_i64x4_splat" if args.len() == 1 => {
                let raw = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                let v0 = self.fresh_tmp();
                let vs = self.fresh_tmp();
                let (obj, dp) = alloc_vec(self, 32);
                self.code.push_str(&format!(
                    "  {} = insertelement <4 x i64> undef, i64 {}, i32 0\n  {} = shufflevector <4 x i64> {}, <4 x i64> undef, <4 x i32> zeroinitializer\n  store <4 x i64> {}, ptr {}, align 8\n",
                    v0, raw, vs, v0, vs, dp
                ));
                obj
            }
            "simd_i64x4_lane" if args.len() == 2 => {
                let v = self.lower_simd_vec_reg(&args[0].value, "<4 x i64>", 32, &mut temps)?;
                let idx = self.lower_expr_borrowed(&args[1].value, &mut temps)?;
                let i32x = self.fresh_tmp();
                let el = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = trunc i64 {} to i32\n  {} = extractelement <4 x i64> {}, i32 {}\n",
                    i32x, idx, el, v, i32x
                ));
                el
            }
            "simd_i64x4_binop" if args.len() == 3 => {
                let va = self.lower_simd_vec_reg(&args[0].value, "<4 x i64>", 32, &mut temps)?;
                let vb = self.lower_simd_vec_reg(&args[1].value, "<4 x i64>", 32, &mut temps)?;
                let (obj, dp) = alloc_vec(self, 32);
                let op_const = match &args[2].value.kind {
                    ExprKind::Int(n) => Some(*n),
                    _ => None,
                };
                let res = self.fresh_tmp();
                match op_const {
                    Some(0) => self.code.push_str(&format!("  {} = add <4 x i64> {}, {}\n", res, va, vb)),
                    Some(1) => self.code.push_str(&format!("  {} = sub <4 x i64> {}, {}\n", res, va, vb)),
                    Some(_) => self.code.push_str(&format!("  {} = mul <4 x i64> {}, {}\n", res, va, vb)),
                    None => {
                        let opv = self.lower_expr_borrowed(&args[2].value, &mut temps)?;
                        let r0 = self.fresh_tmp();
                        let r1 = self.fresh_tmp();
                        let r2 = self.fresh_tmp();
                        let c0 = self.fresh_tmp();
                        let c1 = self.fresh_tmp();
                        let s1 = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = add <4 x i64> {}, {}\n  {} = sub <4 x i64> {}, {}\n  {} = mul <4 x i64> {}, {}\n  {} = icmp eq i64 {}, 0\n  {} = icmp eq i64 {}, 1\n  {} = select i1 {}, <4 x i64> {}, <4 x i64> {}\n  {} = select i1 {}, <4 x i64> {}, <4 x i64> {}\n",
                            r0, va, vb, r1, va, vb, r2, va, vb, c0, opv, c1, opv, s1, c1, r1, r2, res, c0, r0, s1
                        ));
                    }
                }
                self.code.push_str(&format!("  store <4 x i64> {}, ptr {}, align 8\n", res, dp));
                obj
            }
            "simd_i64x4_reduce_sum" if args.len() == 1 => {
                let v = self.lower_simd_vec_reg(&args[0].value, "<4 x i64>", 32, &mut temps)?;
                let sum = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = call i64 @llvm.vector.reduce.add.v4i64(<4 x i64> {})\n",
                    sum, v
                ));
                sum
            }
            "simd_u8x16_splat" if args.len() == 1 => {
                let raw = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                let t = self.fresh_tmp();
                let v0 = self.fresh_tmp();
                let vs = self.fresh_tmp();
                let (obj, dp) = alloc_vec(self, 16);
                self.code.push_str(&format!(
                    "  {} = trunc i64 {} to i8\n  {} = insertelement <16 x i8> undef, i8 {}, i32 0\n  {} = shufflevector <16 x i8> {}, <16 x i8> undef, <16 x i32> zeroinitializer\n  store <16 x i8> {}, ptr {}, align 8\n",
                    t, raw, v0, t, vs, v0, vs, dp
                ));
                obj
            }
            "simd_u8x16_lane" if args.len() == 2 => {
                let v = self.lower_simd_vec_reg(&args[0].value, "<16 x i8>", 16, &mut temps)?;
                let idx = self.lower_expr_borrowed(&args[1].value, &mut temps)?;
                let i32x = self.fresh_tmp();
                let el = self.fresh_tmp();
                let ex = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = trunc i64 {} to i32\n  {} = extractelement <16 x i8> {}, i32 {}\n  {} = zext i8 {} to i64\n",
                    i32x, idx, el, v, i32x, ex, el
                ));
                ex
            }
            "simd_u8x16_set_lane" if args.len() == 3 => {
                let vh = self.lower_expr_owned(&args[0].value, expected_ty)?;
                let idx = self.lower_expr_borrowed(&args[1].value, &mut temps)?;
                let val = self.lower_expr_borrowed(&args[2].value, &mut temps)?;
                let uniq = self.fresh_tmp();
                let di = self.fresh_tmp();
                let dp = self.fresh_tmp();
                let ep = self.fresh_tmp();
                let b8 = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = call i64 @__tn_rc_ensure_unique(i64 {})\n  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n  {} = trunc i64 {} to i8\n  store i8 {}, ptr {}, align 1\n",
                    uniq, vh, di, uniq, dp, di, ep, dp, idx, b8, val, b8, ep
                ));
                uniq
            }
            "simd_u8x16_binop" if args.len() == 3 => {
                let va = self.lower_simd_vec_reg(&args[0].value, "<16 x i8>", 16, &mut temps)?;
                let vb = self.lower_simd_vec_reg(&args[1].value, "<16 x i8>", 16, &mut temps)?;
                let (obj, dp) = alloc_vec(self, 16);
                let op_const = match &args[2].value.kind {
                    ExprKind::Int(n) => Some(*n),
                    _ => None,
                };
                let res = self.fresh_tmp();
                match op_const {
                    Some(0) => self.code.push_str(&format!("  {} = add <16 x i8> {}, {}\n", res, va, vb)),
                    Some(1) => self.code.push_str(&format!("  {} = sub <16 x i8> {}, {}\n", res, va, vb)),
                    Some(_) => self.code.push_str(&format!("  {} = xor <16 x i8> {}, {}\n", res, va, vb)),
                    None => {
                        let opv = self.lower_expr_borrowed(&args[2].value, &mut temps)?;
                        let r0 = self.fresh_tmp();
                        let r1 = self.fresh_tmp();
                        let r2 = self.fresh_tmp();
                        let c0 = self.fresh_tmp();
                        let c1 = self.fresh_tmp();
                        let s1 = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = add <16 x i8> {}, {}\n  {} = sub <16 x i8> {}, {}\n  {} = xor <16 x i8> {}, {}\n  {} = icmp eq i64 {}, 0\n  {} = icmp eq i64 {}, 1\n  {} = select i1 {}, <16 x i8> {}, <16 x i8> {}\n  {} = select i1 {}, <16 x i8> {}, <16 x i8> {}\n",
                            r0, va, vb, r1, va, vb, r2, va, vb, c0, opv, c1, opv, s1, c1, r1, r2, res, c0, r0, s1
                        ));
                    }
                }
                self.code.push_str(&format!("  store <16 x i8> {}, ptr {}, align 8\n", res, dp));
                obj
            }
            "simd_u8x16_reduce_sum" if args.len() == 1 => {
                let v = self.lower_simd_vec_reg(&args[0].value, "<16 x i8>", 16, &mut temps)?;
                let ext = self.fresh_tmp();
                // Zero-extend <16 x i8> -> <16 x i32> so sum doesn't wrap at 255!
                let sum32 = self.fresh_tmp();
                let sum64 = self.fresh_tmp();
                let mut acc = "0".to_string();
                self.code.push_str(&format!("  {} = zext <16 x i8> {} to <16 x i32>\n", ext, v));
                for lane in 0..16 {
                    let el = self.fresh_tmp();
                    let nxt = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = extractelement <16 x i32> {}, i32 {}\n  {} = add i32 {}, {}\n",
                        el, ext, lane, nxt, acc, el
                    ));
                    acc = nxt;
                }
                self.code.push_str(&format!(
                    "  {} = add i32 {}, 0\n  {} = zext i32 {} to i64\n",
                    sum32, acc, sum64, sum32
                ));
                sum64
            }
            "simd_bytes_cmpeq_mask16" if args.len() == 3 => {
                let buf = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                let off = self.lower_expr_borrowed(&args[1].value, &mut temps)?;
                let tgt = self.lower_expr_borrowed(&args[2].value, &mut temps)?;
                self.emit_simd_bytes_cmp_mask16(&buf, &off, &tgt, "eq")
            }
            "simd_bytes_cmplt_mask16" if args.len() == 3 => {
                let buf = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                let off = self.lower_expr_borrowed(&args[1].value, &mut temps)?;
                let bnd = self.lower_expr_borrowed(&args[2].value, &mut temps)?;
                self.emit_simd_bytes_cmp_mask16(&buf, &off, &bnd, "ult")
            }
            "simd_bytes_cmpgt_mask16" if args.len() == 3 => {
                let buf = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                let off = self.lower_expr_borrowed(&args[1].value, &mut temps)?;
                let bnd = self.lower_expr_borrowed(&args[2].value, &mut temps)?;
                self.emit_simd_bytes_cmp_mask16(&buf, &off, &bnd, "ugt")
            }
            "simd_u8x16_load_bytes" if args.len() == 2 => {
                let buf = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                let off = self.lower_expr_borrowed(&args[1].value, &mut temps)?;
                let vec = self.emit_simd_mem_load_reg(&buf, &off, "<16 x i8>", 16, 1, 1);
                let (obj, dp) = alloc_vec(self, 16);
                self.code.push_str(&format!("  store <16 x i8> {}, ptr {}, align 8\n", vec, dp));
                obj
            }
            "simd_u8x16_cmpeq_mask" if args.len() == 2 => {
                let v = self.lower_simd_vec_reg(&args[0].value, "<16 x i8>", 16, &mut temps)?;
                let tgt = self.lower_expr_borrowed(&args[1].value, &mut temps)?;
                let t8 = self.fresh_tmp();
                let s0 = self.fresh_tmp();
                let splat = self.fresh_tmp();
                let cmp = self.fresh_tmp();
                let m16 = self.fresh_tmp();
                let m64 = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = trunc i64 {} to i8\n  {} = insertelement <16 x i8> undef, i8 {}, i32 0\n  {} = shufflevector <16 x i8> {}, <16 x i8> undef, <16 x i32> zeroinitializer\n  {} = icmp eq <16 x i8> {}, {}\n  {} = bitcast <16 x i1> {} to i16\n  {} = zext i16 {} to i64\n",
                    t8, tgt, s0, t8, splat, s0, cmp, v, splat, m16, cmp, m64, m16
                ));
                m64
            }
            "simd_u8x16_cmpeq_vec_mask" if args.len() == 2 => {
                let va = self.lower_simd_vec_reg(&args[0].value, "<16 x i8>", 16, &mut temps)?;
                let vb = self.lower_simd_vec_reg(&args[1].value, "<16 x i8>", 16, &mut temps)?;
                let cmp = self.fresh_tmp();
                let m16 = self.fresh_tmp();
                let m64 = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = icmp eq <16 x i8> {}, {}\n  {} = bitcast <16 x i1> {} to i16\n  {} = zext i16 {} to i64\n",
                    cmp, va, vb, m16, cmp, m64, m16
                ));
                m64
            }
            "simd_u8x16_cmplt_mask" if args.len() == 2 => {
                let v = self.lower_simd_vec_reg(&args[0].value, "<16 x i8>", 16, &mut temps)?;
                let bnd = self.lower_expr_borrowed(&args[1].value, &mut temps)?;
                let t8 = self.fresh_tmp();
                let s0 = self.fresh_tmp();
                let splat = self.fresh_tmp();
                let cmp = self.fresh_tmp();
                let m16 = self.fresh_tmp();
                let m64 = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = trunc i64 {} to i8\n  {} = insertelement <16 x i8> undef, i8 {}, i32 0\n  {} = shufflevector <16 x i8> {}, <16 x i8> undef, <16 x i32> zeroinitializer\n  {} = icmp ult <16 x i8> {}, {}\n  {} = bitcast <16 x i1> {} to i16\n  {} = zext i16 {} to i64\n",
                    t8, bnd, s0, t8, splat, s0, cmp, v, splat, m16, cmp, m64, m16
                ));
                m64
            }
            "simd_u8x16_shuffle" if args.len() == 2 => {
                let vt = self.lower_simd_vec_reg(&args[0].value, "<16 x i8>", 16, &mut temps)?;
                let vi = self.lower_simd_vec_reg(&args[1].value, "<16 x i8>", 16, &mut temps)?;
                self.slot_id += 1;
                let tslot = format!("%stbl_{}", self.slot_id);
                self.entry_allocas
                    .push_str(&format!("  {} = alloca <16 x i8>, align 16\n", tslot));
                self.code.push_str(&format!("  store <16 x i8> {}, ptr {}, align 16\n", vt, tslot));
                let mut acc = "zeroinitializer".to_string();
                for lane in 0..16 {
                    let idx8 = self.fresh_tmp();
                    let inb = self.fresh_tmp();
                    let safe_idx = self.fresh_tmp();
                    let idx64 = self.fresh_tmp();
                    let ep = self.fresh_tmp();
                    let val = self.fresh_tmp();
                    let sel = self.fresh_tmp();
                    let nxt = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = extractelement <16 x i8> {}, i32 {}\n  {} = icmp ult i8 {}, 16\n  {} = select i1 {}, i8 {}, i8 0\n  {} = zext i8 {} to i64\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n  {} = load i8, ptr {}, align 1\n  {} = select i1 {}, i8 {}, i8 0\n  {} = insertelement <16 x i8> {}, i8 {}, i32 {}\n",
                        idx8, vi, lane, inb, idx8, safe_idx, inb, idx8, idx64, safe_idx, ep, tslot, idx64, val, ep, sel, inb, val, nxt, acc, sel, lane
                    ));
                    acc = nxt;
                }
                let (obj, dp) = alloc_vec(self, 16);
                self.code.push_str(&format!("  store <16 x i8> {}, ptr {}, align 8\n", acc, dp));
                obj
            }
            "simd_f32x4_load" if args.len() == 2 => {
                let xs = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                let off = self.lower_expr_borrowed(&args[1].value, &mut temps)?;
                let vec = self.emit_simd_mem_load_reg(&xs, &off, "<4 x float>", 4, 4, 4);
                let (obj, dp) = alloc_vec(self, 16);
                self.code.push_str(&format!("  store <4 x float> {}, ptr {}, align 8\n", vec, dp));
                obj
            }
            "simd_f64x4_load" if args.len() == 2 => {
                let xs = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                let off = self.lower_expr_borrowed(&args[1].value, &mut temps)?;
                let vec = self.emit_simd_mem_load_reg(&xs, &off, "<4 x double>", 4, 8, 8);
                let (obj, dp) = alloc_vec(self, 32);
                self.code.push_str(&format!("  store <4 x double> {}, ptr {}, align 8\n", vec, dp));
                obj
            }
            "simd_f32x4_select" if args.len() == 3 => {
                let m = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                let va = self.lower_simd_vec_reg(&args[1].value, "<4 x float>", 16, &mut temps)?;
                let vb = self.lower_simd_vec_reg(&args[2].value, "<4 x float>", 16, &mut temps)?;
                let res = self.emit_simd_select_reg(&m, &va, &vb, "<4 x float>", 4);
                let (obj, dp) = alloc_vec(self, 16);
                self.code.push_str(&format!("  store <4 x float> {}, ptr {}, align 8\n", res, dp));
                obj
            }
            "simd_f64x4_select" if args.len() == 3 => {
                let m = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                let va = self.lower_simd_vec_reg(&args[1].value, "<4 x double>", 32, &mut temps)?;
                let vb = self.lower_simd_vec_reg(&args[2].value, "<4 x double>", 32, &mut temps)?;
                let res = self.emit_simd_select_reg(&m, &va, &vb, "<4 x double>", 4);
                let (obj, dp) = alloc_vec(self, 32);
                self.code.push_str(&format!("  store <4 x double> {}, ptr {}, align 8\n", res, dp));
                obj
            }
            "simd_f32x8_splat" if args.len() == 1 => {
                let raw = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                let t = self.fresh_tmp();
                let f = self.fresh_tmp();
                let v0 = self.fresh_tmp();
                let vs = self.fresh_tmp();
                let (obj, dp) = alloc_vec(self, 32);
                self.code.push_str(&format!(
                    "  {} = trunc i64 {} to i32\n  {} = bitcast i32 {} to float\n  {} = insertelement <8 x float> undef, float {}, i32 0\n  {} = shufflevector <8 x float> {}, <8 x float> undef, <8 x i32> zeroinitializer\n  store <8 x float> {}, ptr {}, align 8\n",
                    t, raw, f, t, v0, f, vs, v0, vs, dp
                ));
                obj
            }
            "simd_f32x8_from_halves" if args.len() == 2 => {
                let vlo = self.lower_simd_vec_reg(&args[0].value, "<4 x float>", 16, &mut temps)?;
                let vhi = self.lower_simd_vec_reg(&args[1].value, "<4 x float>", 16, &mut temps)?;
                let v8 = self.fresh_tmp();
                let (obj, dp) = alloc_vec(self, 32);
                self.code.push_str(&format!(
                    "  {} = shufflevector <4 x float> {}, <4 x float> {}, <8 x i32> <i32 0, i32 1, i32 2, i32 3, i32 4, i32 5, i32 6, i32 7>\n  store <8 x float> {}, ptr {}, align 8\n",
                    v8, vlo, vhi, v8, dp
                ));
                obj
            }
            "simd_f32x8_load" if args.len() == 2 => {
                let xs = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                let off = self.lower_expr_borrowed(&args[1].value, &mut temps)?;
                let vec = self.emit_simd_mem_load_reg(&xs, &off, "<8 x float>", 8, 4, 4);
                let (obj, dp) = alloc_vec(self, 32);
                self.code.push_str(&format!("  store <8 x float> {}, ptr {}, align 8\n", vec, dp));
                obj
            }
            "simd_f32x8_lane" if args.len() == 2 => {
                let v = self.lower_simd_vec_reg(&args[0].value, "<8 x float>", 32, &mut temps)?;
                let idx = self.lower_expr_borrowed(&args[1].value, &mut temps)?;
                let i32x = self.fresh_tmp();
                let f = self.fresh_tmp();
                let b = self.fresh_tmp();
                let z = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = trunc i64 {} to i32\n  {} = extractelement <8 x float> {}, i32 {}\n  {} = bitcast float {} to i32\n  {} = zext i32 {} to i64\n",
                    i32x, idx, f, v, i32x, b, f, z, b
                ));
                z
            }
            "simd_f32x8_binop" if args.len() == 3 => {
                let va = self.lower_simd_vec_reg(&args[0].value, "<8 x float>", 32, &mut temps)?;
                let vb = self.lower_simd_vec_reg(&args[1].value, "<8 x float>", 32, &mut temps)?;
                let res = self.emit_simd_float_binop_reg(&va, &vb, &args[2].value, "<8 x float>", "v8f32", &mut temps)?;
                let (obj, dp) = alloc_vec(self, 32);
                self.code.push_str(&format!("  store <8 x float> {}, ptr {}, align 8\n", res, dp));
                obj
            }
            "simd_f32x8_fma" if args.len() == 3 => {
                let va = self.lower_simd_vec_reg(&args[0].value, "<8 x float>", 32, &mut temps)?;
                let vb = self.lower_simd_vec_reg(&args[1].value, "<8 x float>", 32, &mut temps)?;
                let vc = self.lower_simd_vec_reg(&args[2].value, "<8 x float>", 32, &mut temps)?;
                let (obj, dp) = alloc_vec(self, 32);
                let res = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = call <8 x float> @llvm.fma.v8f32(<8 x float> {}, <8 x float> {}, <8 x float> {})\n  store <8 x float> {}, ptr {}, align 8\n",
                    res, va, vb, vc, res, dp
                ));
                obj
            }
            "simd_f32x8_reduce_sum" if args.len() == 1 => {
                let v = self.lower_simd_vec_reg(&args[0].value, "<8 x float>", 32, &mut temps)?;
                let sum = self.fresh_tmp();
                let b = self.fresh_tmp();
                let z = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = call float @llvm.vector.reduce.fadd.v8f32(float -0.0, <8 x float> {})\n  {} = bitcast float {} to i32\n  {} = zext i32 {} to i64\n",
                    sum, v, b, sum, z, b
                ));
                z
            }
            "simd_f32x8_dot" if args.len() == 2 => {
                let va = self.lower_simd_vec_reg(&args[0].value, "<8 x float>", 32, &mut temps)?;
                let vb = self.lower_simd_vec_reg(&args[1].value, "<8 x float>", 32, &mut temps)?;
                let prod = self.fresh_tmp();
                let lo4 = self.fresh_tmp();
                let hi4 = self.fresh_tmp();
                let p4 = self.fresh_tmp();
                let lo2 = self.fresh_tmp();
                let hi2 = self.fresh_tmp();
                let p2 = self.fresh_tmp();
                let e0 = self.fresh_tmp();
                let e1 = self.fresh_tmp();
                let sum = self.fresh_tmp();
                let b = self.fresh_tmp();
                let z = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = fmul <8 x float> {}, {}\n  {} = shufflevector <8 x float> {}, <8 x float> poison, <4 x i32> <i32 0, i32 1, i32 2, i32 3>\n  {} = shufflevector <8 x float> {}, <8 x float> poison, <4 x i32> <i32 4, i32 5, i32 6, i32 7>\n  {} = fadd <4 x float> {}, {}\n  {} = shufflevector <4 x float> {}, <4 x float> poison, <2 x i32> <i32 0, i32 1>\n  {} = shufflevector <4 x float> {}, <4 x float> poison, <2 x i32> <i32 2, i32 3>\n  {} = fadd <2 x float> {}, {}\n  {} = extractelement <2 x float> {}, i32 0\n  {} = extractelement <2 x float> {}, i32 1\n  {} = fadd float {}, {}\n  {} = bitcast float {} to i32\n  {} = zext i32 {} to i64\n",
                    prod, va, vb, lo4, prod, hi4, prod, p4, lo4, hi4, lo2, p4, hi2, p4, p2, lo2, hi2, e0, p2, e1, p2, sum, e0, e1, b, sum, z, b
                ));
                z
            }
            "simd_f32x8_select" if args.len() == 3 => {
                let m = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                let va = self.lower_simd_vec_reg(&args[1].value, "<8 x float>", 32, &mut temps)?;
                let vb = self.lower_simd_vec_reg(&args[2].value, "<8 x float>", 32, &mut temps)?;
                let res = self.emit_simd_select_reg(&m, &va, &vb, "<8 x float>", 8);
                let (obj, dp) = alloc_vec(self, 32);
                self.code.push_str(&format!("  store <8 x float> {}, ptr {}, align 8\n", res, dp));
                obj
            }
            _ => return Ok(None),
        };
        self.flush_temps(&temps);
        Ok(Some(out))
    }

}
