use super::*;


    #[test]
    fn verifies_g1_gpu_struct_pod_layout_finite_float_and_tensor_shape_proofs() {
        // 1. `@gpu.struct` positive (POD layout proof) vs negative (RC field -> E0830)
        let gpu_ok = parse(
            r#"
import std.nn.gpu
@gpu.struct("std430")
pub record QuadInstance {
    x      Float32
    y      Float32
    w      Float32
    h      Float32
    r      Float32
    g      Float32
    b      Float32
    a      Float32
    radius Float32
    _pad1  Float32
    _pad2  Float32
    _pad3  Float32
}

pub pure fn ok_quad() Int { 48 }
"#,
        )
        .unwrap();
        let gpu_ok_rep = check_program(&gpu_ok);
        assert!(gpu_ok_rep.ok, "@gpu.struct positive failed: {:?}", gpu_ok_rep.diagnostics);
        assert!(
            gpu_ok_rep.proofs.iter().any(|p| p.obligation.contains("@gpu.struct(std430)") && p.obligation.contains("48B")),
            "expected @gpu.struct 48B layout proof, got {:?}",
            gpu_ok_rep.proofs
        );

        let gpu_bad = parse(
            r#"
import std.nn.gpu
@gpu.struct("std430")
pub record BadGpuStruct {
    label Text
    items List[Float32]
}
"#,
        )
        .unwrap();
        let gpu_bad_rep = check_program(&gpu_bad);
        let e0830 = gpu_bad_rep.diagnostics.iter().filter(|d| d.code == "E0830").count();
        assert!(e0830 >= 2, "expected >=2 E0830 diagnostics for RC fields in @gpu.struct, got {:?}", gpu_bad_rep.diagnostics);

        // 2. `is_finite(x)` / `FiniteFloat` NaN-freedom positive & negative
        let flt_ok = parse(
            r#"
pub type FiniteFloat = Float where is_finite(self)
pub type NonNegFloat = Float where is_finite(self) && self >= 0.0

pub pure fn flex_share(total NonNegFloat, n FiniteFloat where self >= 1.0) FiniteFloat {
    let half = total * 0.5
    half / n
}
"#,
        )
        .unwrap();
        let flt_ok_rep = check_program(&flt_ok);
        assert!(flt_ok_rep.ok, "FiniteFloat positive failed: {:?}", flt_ok_rep.diagnostics);

        // 3. Dependent-shape Tensor2D matmul: compile-time rejection of mismatched shapes (`2x3 * 4x2`)!
        let tensor_bad = parse(
            r#"
pub record Tensor2D {
    rows Int where self >= 1
    cols Int where self >= 1
    data List[Float32]
}

pub pure fn matmul_checked(a Tensor2D, b Tensor2D) Int
    requires a.cols == b.rows
{
    a.rows * b.cols
}

pub pure fn bad_dims() Int {
    let a = Tensor2D { rows = 2, cols = 3, data = list_filled(6, 1.0 as Float32) }
    let b = Tensor2D { rows = 4, cols = 2, data = list_filled(8, 1.0 as Float32) }
    matmul_checked(a, b)
}
"#,
        )
        .unwrap();
        let tensor_bad_rep = check_program(&tensor_bad);
        assert!(
            !tensor_bad_rep.ok,
            "expected mismatched Tensor2D matmul dimensions (2x3 * 4x2) to fail at compile time!"
        );

        // 4. `@gpu.graph` RAW/WAW hazard rejection (`E0841`)
        let gpu_hazard = parse(
            r#"
import std.nn.gpu
@gpu.kernel("elementwise")
pub fn scale_buf(src List[Float32], inout dst List[Float32]) {
    let i = gpu_global_id_x()
    dst[i] = src[i]
}

@gpu.graph
pub fn bad_aliased_graph(a List[Float32]) List[Float32] {
    var buf = a
    scale_buf(buf, buf)
    buf
}
"#,
        )
        .unwrap();
        let gpu_haz_rep = check_program(&gpu_hazard);
        assert!(
            gpu_haz_rep.diagnostics.iter().any(|d| d.code == "E0841" || d.code == "E0820"),
            "expected E0841/E0820 data hazard on aliased read+inout GPU buffer, got {:?}",
            gpu_haz_rep.diagnostics
        );
    }


    #[test]
    fn verifies_h3_const_generic_matrix_auto_accumulator_invariants_and_disk_cache() {
        // 1. Auto-synthesized accumulator loop invariant (NO manual `invariant` clause!)
        let src = r#"
pub type Positive = Int where self >= 1
pub type Percentage = Int where 0 <= self && self <= 100

pub record Tensor2D {
    rows Positive
    cols Positive
    data List[Float32]
}

pub type Matrix[R Int, C Int] = Tensor2D where self.rows == R && self.cols == C && len(self.data) == R * C

pub pure fn average_no_manual_inv(scores List[Percentage]) Percentage
    requires len(scores) >= 1 && len(scores) <= 10000
{
    var sum = 0
    var i = 0
    while i < len(scores) {
        sum = sum + scores[i]
        i += 1
    }
    sum / len(scores)
}

pub pure fn mat_mul_2x3_3x2(a Matrix[2, 3], b Matrix[3, 2]) Matrix[2, 2] {
    var out List[Float32] = list_filled(4, 0.0 as Float32)
    Tensor2D { rows = 2, cols = 2, data = out }
}

pub pure fn ok_matrix_call(a Matrix[2, 3], b Matrix[3, 2]) Int {
    let c = mat_mul_2x3_3x2(a, b)
    c.rows + c.cols
}
"#;
        let prog = parse(src).unwrap();
        let rep = check_program(&prog);
        assert!(
            rep.ok,
            "expected H3 auto-synthesized accumulator invariant & const-generic Matrix[R,C] to verify: {:?}",
            rep.diagnostics
        );

        // 2. Negative control: mismatched const-generic Matrix[4, 2] passed where Matrix[3, 2] expected!
        let bad_src = format!(
            "{}\npub pure fn bad_matrix_call(a Matrix[2, 3], wrong Matrix[4, 2]) Int {{\n    let c = mat_mul_2x3_3x2(a, wrong)\n    c.rows\n}}\n",
            src
        );
        let bad_rep = check_program(&parse(&bad_src).unwrap());
        assert!(
            !bad_rep.ok,
            "expected Matrix[4, 2] passed as Matrix[3, 2] to fail static verification!"
        );

        // 3. Persistent disk verification cache (miss -> hit with identical proofs)
        let cache_dir = std::env::temp_dir().join(format!("taut_h3_cache_test_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&cache_dir);
        let (r1, hit1) = check_program_cached_on_disk(&prog, &cache_dir);
        let (r2, hit2) = check_program_cached_on_disk(&prog, &cache_dir);
        let _ = std::fs::remove_dir_all(&cache_dir);
        assert!(r1.ok && !hit1, "first disk cache lookup should be a miss");
        assert!(r2.ok && hit2, "second disk cache lookup should be a hit");
        assert_eq!(r1.proofs.len(), r2.proofs.len());
    }


    #[test]
    fn verifies_i4_interprocedural_summary_inference_and_chained_matrix_matmul() {
        let src = r#"
pub type Pct = Int where 0 <= self && self <= 100
pub type Pos = Int where self >= 1

// ZERO manual `ensures` clause — I4 infers `[0..=100]` automatically from branch intervals!
pure fn clamp_pct(x Int) Int {
    if x < 0 { 0 } else if x > 100 { 100 } else { x }
}

// ZERO manual `ensures` clause — I4 infers `[1..=16]` automatically, proving caller division safe!
pure fn safe_divisor(x Int) Int {
    if x < 1 { 1 } else if x > 16 { 16 } else { x }
}

pub pure fn caller_uses_inferred_summaries(raw Int, step Int) Pct {
    let p = clamp_pct(raw)
    let d = safe_divisor(step)
    let _q = 1000 / d
    p
}

// Chained 3-matrix multiplication shape propagation: [2, 3] * [3, 4] * [4, 2] -> [2, 2]!
pub record Tensor2D {
    rows Pos
    cols Pos
    data List[Float32]
}
pub type Matrix[R Int, C Int] = Tensor2D where self.rows == R && self.cols == C && len(self.data) == R * C

pub pure fn matmul_stub(a Tensor2D, b Tensor2D) Tensor2D
    requires a.cols == b.rows
    ensures result.rows == a.rows && result.cols == b.cols && len(result.data) == a.rows * b.cols
{
    let out List[Float32] = list_filled(a.rows * b.cols, 0.0 as Float32)
    Tensor2D { rows = a.rows, cols = b.cols, data = out }
}

pub pure fn chained_mlp_dims(a Matrix[2, 3], b Matrix[3, 4], c Matrix[4, 2]) Int
    ensures result == 4
{
    let ab = matmul_stub(a, b)
    let abc = matmul_stub(ab, c)
    abc.rows + abc.cols
}
"#;
        let prog = parse(src).unwrap();
        let rep = check_program(&prog);
        assert!(
            rep.ok,
            "expected I4 interprocedural summary inference & chained matrix matmul to verify: {:?}",
            rep.diagnostics
        );
        assert_eq!(
            rep.mir.fn_summaries.get("clamp_pct").and_then(|s| s.inferred_ret_interval),
            Some((0, 100)),
            "expected clamp_pct inferred summary [0..=100]"
        );
        assert_eq!(
            rep.mir.fn_summaries.get("safe_divisor").and_then(|s| s.inferred_ret_interval),
            Some((1, 16)),
            "expected safe_divisor inferred summary [1..=16]"
        );

        // Negative control: broken chain [2, 3] * [3, 5] * [4, 2] must be rejected at compile time!
        let bad_chain = format!(
            "{}\npub pure fn broken_chain(a Matrix[2, 3], b Matrix[3, 5], c Matrix[4, 2]) Int {{\n    let ab = matmul_stub(a, b)\n    let abc = matmul_stub(ab, c)\n    abc.rows\n}}\n",
            src
        );
        let bad_rep = check_program(&parse(&bad_chain).unwrap());
        assert!(
            !bad_rep.ok,
            "expected broken 3-matrix chain ([2,3]*[3,5]*[4,2]) to fail static verification!"
        );
    }


    #[test]
    fn verifies_keyword_optional_dtype_and_variadic_tensor_shapes() {
        let base = r#"
pub type Positive = Int where self >= 1
pub record Tensor2D[DType = Float32] {
    rows Positive
    cols Positive
    data List[DType]
}
pub type Matrix[R Int, C Int, DType = Float32] =
    Tensor2D[DType] where self.rows == R && self.cols == C && len(self.data) == R * C

pub record NdTensor[DType = Float32] {
    shape List[Positive]
    data  List[DType]
}
pub type Tensor[...Shape Int, DType = Float32] =
    NdTensor[DType] where len(self.shape) == len(Shape) && len(self.data) == prod(Shape)

pub type LastDim[...Shape Int] = Int where self == Shape[-1]
pub type BatchProd[...Shape Int] = Int where self == init_prod(Shape)

pub pure fn check_neg_axis() (LastDim[2, 16, 64], BatchProd[2, 16, 64]) {
    (64, 32)
}

pub pure fn nd_reshape[DType](t NdTensor[DType], new_shape List[Positive]) NdTensor[DType]
    ensures len(result.shape) == len(new_shape) && len(result.data) == len(t.data)
{
    NdTensor { shape = new_shape, data = t.data }
}

pub pure fn take_f32(m Matrix[4, 8]) Int { m.rows }
pub pure fn take_f16(m Matrix[4, 8, DType = Float16]) Int { m.rows }
pub pure fn take_bf16(m Matrix[4, 8, DType = BFloat16]) Int { m.rows }
pub pure fn take_1d(t Tensor[4]) Int { len(t.data) }
pub pure fn take_2d(t Tensor[4, 8]) Int { len(t.data) }

pub pure fn reshape_ok(t Tensor[1, 1, 2, 3, 4]) Tensor[6, 4] {
    nd_reshape(t, [6, 4])
}

pub pure fn reshape_ok_f16(t Tensor[1, 1, 2, 3, 4, DType = Float16]) Tensor[2, 3, 4, DType = Float16] {
    nd_reshape(t, [2, 3, 4])
}

pub pure fn accept_default_and_named(a Matrix[4, 8], b Matrix[4, 8, Float32], c Matrix[4, 8, DType = Float32]) Int {
    take_f32(a) + take_f32(b) + take_f32(c)
}

pub pure fn accept_fp16_pos_and_named(a Matrix[4, 8, Float16], b Matrix[4, 8, DType = Float16]) Int {
    take_f16(a) + take_f16(b)
}
"#;
        let rep = check_program(&parse(base).unwrap());
        assert!(
            rep.ok,
            "expected keyword optional DType & variadic Tensor shapes to verify: {:?}",
            rep.diagnostics
        );

        // Negative control 1: Passing `Matrix[4, 8, DType = Float16]` into `Matrix[4, 8]` (Float32) must fail E0205!
        let bad_dtype = format!(
            "{}\npub pure fn bad_dtype_mix(m Matrix[4, 8, DType = Float16]) Int {{ take_f32(m) }}\n",
            base
        );
        let rep_dtype = check_program(&parse(&bad_dtype).unwrap());
        assert!(
            !rep_dtype.ok && rep_dtype.diagnostics.iter().any(|d| d.code == "E0205"),
            "expected E0205 for Float16 vs Float32 matrix mismatch, got {:?}",
            rep_dtype.diagnostics
        );

        // Negative control 2: `Tensor[1, 1, 2, 3, 4]` (24 elems) reshaped to `Tensor[5, 5]` (25 elems) must fail E0410!
        let bad_reshape = format!(
            "{}\npub pure fn reshape_bad(t Tensor[1, 1, 2, 3, 4]) Tensor[5, 5] {{ nd_reshape(t, [5, 5]) }}\n",
            base
        );
        let rep_reshape = check_program(&parse(&bad_reshape).unwrap());
        assert!(
            !rep_reshape.ok && rep_reshape.diagnostics.iter().any(|d| d.code == "E0410"),
            "expected E0410 for 24 != 25 variadic Tensor reshape, got {:?}",
            rep_reshape.diagnostics
        );
    }


    #[test]
    fn verifies_mutable_stack_promotion_and_float_field_refinement() {
        let src = r#"
pub type SafeScale = Float where self >= 1.0 && self <= 1000000.0
pub type PosFloat  = Float where self > 0.0

pub record Vec3 {
    x Int
    y Int
    z Int
}

pub record Scaler {
    scale SafeScale
    factor SafeScale
}

pub pure fn mut_record_unboxed(n Int) Int {
    var p = Vec3 { x = 1, y = 2, z = 3 }
    var i = 0
    while i < n {
        p.x = p.x + p.y
        p.y = p.y + 1
        p.z = p.z + p.x
        i += 1
    }
    p.x + p.y + p.z
}

pub pure fn scaler_step(s Scaler) PosFloat {
    s.scale * s.factor
}
"#;
        let rep = check_program(&parse(src).unwrap());
        assert!(
            rep.ok,
            "expected mutable record & bounded IEEE-754 float field refinement to verify cleanly: {:?}",
            rep.diagnostics
        );
        let promoted = rep
            .mir
            .stack_promotable_vars
            .get("mut_record_unboxed")
            .expect("mut_record_unboxed should have stack_promotable_vars");
        assert!(
            promoted.contains("p"),
            "expected mutable non-escaping scalar record `p` to be stack-promoted, got {:?}",
            promoted
        );
    }


    #[test]
    fn lerp_unit_emits_no_redundant_to_real_on_real_vars() {
        let src = r#"
pub type UnitFloat = Float where self >= 0.0 && self <= 1.0

pub pure fn lerp_unit(a UnitFloat, b UnitFloat, t UnitFloat) UnitFloat {
    (1.0 - t) * a + t * b
}
"#;
        let prog = parse(src).unwrap();
        begin_proof_recording();
        let rep = check_program(&prog);
        let certs = end_proof_recording();
        assert!(
            rep.ok,
            "expected lerp_unit to verify cleanly under sound IEEE-754 RNE semantics: {:?}",
            rep.diagnostics
        );
        let lerp_cert = certs
            .iter()
            .find(|c| c.smtlib2.contains("(declare-const __val Real)") || c.smtlib2.contains("(declare-const __val Float64)"))
            .expect("expected Z3 SMT-LIB2 proof certificate for lerp_unit");
        assert!(
            !lerp_cert.smtlib2.contains("(to_real "),
            "unexpected redundant `(to_real ...)` in lerp_unit proof:\n{}",
            lerp_cert.smtlib2
        );

        // Confirm Bool && Float never coerces Bool operands, Int -> Real still coerces Int,
        // and Real-substituted `self` never gets redundant `(to_real ...)`.
        let p_expr = parse("pub pure fn f() Bool { ok && self >= 0.0 }").unwrap();
        let taut_syntax::Item::Fn(fn_decl) = &p_expr.items[0] else {
            panic!("expected fn");
        };
        let expr = fn_decl.body.tail.as_ref().unwrap();

        let mut q_int = smt::SmtQuery::new(std::collections::BTreeMap::new());
        q_int.declare_bool("ok");
        q_int.declare_int("n");
        let mut subst_int = std::collections::BTreeMap::new();
        subst_int.insert("self".into(), "n".into());
        q_int.add_premise_expr(expr, &subst_int).unwrap();
        let rendered_int = q_int.render_smtlib().unwrap();
        assert!(
            rendered_int.contains("(and ok (fp.geq ((_ to_fp 11 53) RNE (to_real n)) (fp #b0 ")
                && !rendered_int.contains("(to_real ok)"),
            "expected Bool `ok` untouched and Int `n` promoted to IEEE-754 Float64, got:\n{}",
            rendered_int
        );

        let mut q_real = smt::SmtQuery::new(std::collections::BTreeMap::new());
        q_real.declare_bool("ok");
        q_real.declare_real("x");
        let mut subst_real = std::collections::BTreeMap::new();
        subst_real.insert("self".into(), "x".into());
        q_real.add_premise_expr(expr, &subst_real).unwrap();
        let rendered_real = q_real.render_smtlib().unwrap();
        assert!(
            rendered_real.contains("(and ok (>= x 0.0))") && !rendered_real.contains("(to_real "),
            "expected `(and ok (>= x 0.0))` without `to_real`, got:\n{}",
            rendered_real
        );
    }


    #[test]
    fn grid_2d_index_proof_omits_unrelated_forall_quantifier() {
        let src = r#"
pub type PosInt = Int where self > 0

pub pure fn grid_read_and_div(
    grid List[PosInt],
    w Int where 1 <= self && self <= 1024,
    h Int where 1 <= self && self <= 1024,
) Int
    requires len(grid) == w * h
{
    var acc = 0
    var y = 0
    while y < h {
        var x = 0
        while x < w {
            let cell = grid[y * w + x]
            acc = acc + 1000 / cell
            x += 1
        }
        y += 1
    }
    acc
}
"#;
        let prog = parse(src).unwrap();
        begin_proof_recording();
        let rep = check_program(&prog);
        let certs = end_proof_recording();
        assert!(rep.ok, "2D grid failed: {:?}", rep.diagnostics);
        assert!(
            !rep.mir.proved_safe_indices.is_empty(),
            "expected `grid[y * w + x]` to be proved safe"
        );
        // L0 may now prove `y * w + x < w * h` directly without invoking Z3; if SMT is invoked,
        // verify COI still omits unrelated `(forall ...)` element constraints.
        if let Some(idx_cert) = certs
            .iter()
            .find(|c| c.smtlib2.contains("(< (+ (* y w) x) __len__grid)"))
        {
            assert!(
                !idx_cert.smtlib2.contains("(forall "),
                "2D index bounds proof should not include unrelated `forall` element constraints:\n{}",
                idx_cert.smtlib2
            );
        }
        // Also verify SMT COI omits unrelated `(forall ...)` when Z3 IS invoked (non-L0 quadratic offset):
        let src_smt = r#"
pub type PosInt = Int where self > 0
pub pure fn grid_read_smt(grid List[PosInt], w Int, h Int, y Int, x Int) Int
    requires 1 <= w && w <= 1024
    requires 1 <= h && h <= 1024
    requires 0 <= y && y < h
    requires 0 <= x && x < w
    requires len(grid) == w * h + 1
{
    let cell = grid[y * w + x + 1]
    1000 / cell
}
"#;
        let prog_smt = parse(src_smt).unwrap();
        begin_proof_recording();
        let rep_smt = check_program(&prog_smt);
        let certs_smt = end_proof_recording();
        assert!(rep_smt.ok, "2D grid SMT failed: {:?}", rep_smt.diagnostics);
        for c in certs_smt
            .iter()
            .filter(|c| c.smtlib2.contains("__len__grid"))
        {
            assert!(
                !c.smtlib2.contains("(forall "),
                "SMT bounds proof should omit unrelated `forall` element constraints:\n{}",
                c.smtlib2
            );
        }
    }


    #[test]
    fn float_ensures_identity_float_pure_fn_and_z3_error_fail_closed() {
        // 1. Finite IEEE-754 Float64 identity `x + 0.0 == x`, pure `fid(x) == x`, and bounded `inc(x) > x`
        //    must all verify cleanly under true IEEE-754 `Float64` / `Float32` semantics!
        let src_ok = r#"
pub type FiniteFloat = Float where is_finite(self)
pub type SmallFloat  = Float where -1000000.0 <= self && self <= 1000000.0
pub type SmallF32    = Float32 where -1000.0 <= self && self <= 1000.0

pub pure fn identity(x FiniteFloat) Float
    ensures result == x
{
    x + 0.0
}

pub pure fn fid(x Float) Float {
    x
}

pub pure fn uses_fid(x FiniteFloat) Float
    ensures fid(x) == x
{
    x
}

pub pure fn inc(x Float) Float {
    x + 1.0
}

pub pure fn inc_bounded_ok(x SmallFloat) Float
    ensures result > x
{
    inc(x)
}

pub pure fn inc32(x Float32) Float32 {
    x + 1.0
}

pub pure fn inc32_bounded_ok(x SmallF32) Float32
    ensures result > x
{
    inc32(x)
}
"#;
        let prog_ok = parse(src_ok).unwrap();
        begin_proof_recording();
        let rep_ok = check_program(&prog_ok);
        let certs_ok = end_proof_recording();
        assert!(
            rep_ok.ok,
            "expected finite IEEE-754 `identity`, `uses_fid`, `inc_bounded_ok`, `inc32_bounded_ok` to verify cleanly: {:?}",
            rep_ok.diagnostics
        );
        for c in &certs_ok {
            assert!(
                !c.smtlib2.contains("(to_real "),
                "unexpected `(to_real ...)` in IEEE-754 float ensures proof:\n{}",
                c.smtlib2
            );
        }
        assert!(
            certs_ok.iter().any(|c| c.smtlib2.contains("(define-fun fid ((x Float64)) Float64 x)")),
            "expected IEEE-754 Float64 pure fn `fid` in SMT proof certificates"
        );
        assert!(
            certs_ok.iter().any(|c| c.smtlib2.contains("(fp.add RNE x (fp #b0 #b01111111111 #b0000000000000000000000000000000000000000000000000000))")),
            "expected exact IEEE-754 Float64 bit-pattern `fp.add RNE` for `inc` in SMT proof certificates"
        );

        // 2. SOUNDNESS: Unbounded `inc(x) > x` (even with `is_finite(x)`!) MUST be rejected with V1004
        //    because IEEE-754 Float64 rounds `9007199254740992.0 + 1.0 == 9007199254740992.0`!
        let src_unsound_inc = r#"
pub type FiniteFloat = Float where is_finite(self)
pub pure fn inc(x Float) Float { x + 1.0 }

pub pure fn bad_inc_cross_fn(x FiniteFloat) Float
    ensures result > x
{
    inc(x)
}

pub pure fn bad_inc_direct(x Float) Float
    ensures result > x
{
    x + 1.0
}
"#;
        let rep_inc = check_program(&parse(src_unsound_inc).unwrap());
        assert!(
            !rep_inc.ok
                && rep_inc
                    .diagnostics
                    .iter()
                    .filter(|d| d.code == "V1004")
                    .count()
                    == 2,
            "expected IEEE-754 rounding counterexamples (V1004 x2) for unbounded inc, got {:?}",
            rep_inc.diagnostics
        );

        // 3. Goal referencing a non-SMT-encodable function must fail-closed (V1005), NEVER V1004 counterexample!
        let src_undef = r#"
pub fn impure_f(x Float) Float { x }

pub fn bad_ens(x Float) Float
    ensures impure_f(x) == x
{
    x
}
"#;
        let rep_undef = check_program(&parse(src_undef).unwrap());
        assert!(
            !rep_undef.ok
                && rep_undef.diagnostics.iter().any(|d| d.code == "V1005")
                && !rep_undef.diagnostics.iter().any(|d| d.code == "V1004"),
            "expected V1005 Fail-Closed (not V1004 counterexample) for undefined SMT fn, got {:?}",
            rep_undef.diagnostics
        );

        // 4. Persistent Z3 session MUST return `SmtOutcome::Unknown` (preserving Z3's `(error ...)`
        //    message) whenever Z3 emits `(error ...)` followed by `sat` — NEVER `Counterexample`!
        let mut q_err = smt::SmtQuery::new(std::collections::BTreeMap::new());
        q_err.declare_f64("x");
        q_err.goal = "(= (missing_z3_fn x) x)".into();
        match q_err.solve() {
            smt::SmtOutcome::Unknown(msg) => {
                assert!(
                    msg.contains("error") && msg.contains("missing_z3_fn"),
                    "expected Z3 error detail to be preserved in Unknown message, got: {}",
                    msg
                );
            }
            other => panic!(
                "expected SmtOutcome::Unknown on Z3 `(error ...)` + `sat`, got {:?}",
                other
            ),
        }

        // 5. One-shot Z3 fallback (`run_z3_oneshot`) must NEVER send `(get-model)` on `unsat`,
        //    must return `Counterexample` on `sat`, and must return `Unknown` on `(error ...)`!
        let mut q_ok_oneshot = smt::SmtQuery::new(std::collections::BTreeMap::new());
        q_ok_oneshot.declare_f64("x");
        q_ok_oneshot.declare_f64("result");
        q_ok_oneshot.premises.push("(and (not (fp.isNaN x)) (not (fp.isInfinite x)))".into());
        q_ok_oneshot.premises.push("(= result (fp.add RNE x ((_ to_fp 11 53) RNE 0.0)))".into());
        q_ok_oneshot.goal = "(fp.eq result x)".into();
        let script_ok = q_ok_oneshot.render_smtlib().unwrap();
        assert!(
            !script_ok.contains("(get-model)"),
            "render_smtlib should not unconditionally emit (get-model):\n{}",
            script_ok
        );
        assert_eq!(
            smt::run_z3_oneshot(&script_ok, &q_ok_oneshot.vars),
            smt::SmtOutcome::Proved,
            "one-shot Z3 fallback must return Proved on unsat without `model is not available` error"
        );
        let mut q_sat_oneshot = smt::SmtQuery::new(std::collections::BTreeMap::new());
        q_sat_oneshot.declare_int("x");
        q_sat_oneshot.goal = "(> x 0)".into();
        let script_sat = q_sat_oneshot.render_smtlib().unwrap();
        assert!(
            matches!(
                smt::run_z3_oneshot(&script_sat, &q_sat_oneshot.vars),
                smt::SmtOutcome::Counterexample(_)
            ),
            "one-shot Z3 fallback must return Counterexample on sat"
        );
        let script_err = q_err.render_smtlib().unwrap();
        assert!(
            matches!(
                smt::run_z3_oneshot(&script_err, &q_err.vars),
                smt::SmtOutcome::Unknown(ref m) if m.contains("missing_z3_fn")
            ),
            "one-shot Z3 fallback must return Unknown on solver error"
        );
    }


    #[test]
    fn bool_ensures_params_fields_and_float_list_filled_discard_bindings() {
        let src = r#"
pub record Flag {
    up Bool
    tag Int
}

pub pure fn bool_id(b Bool) Bool
    ensures result == b
{
    b
}

pub pure fn make_flag() Flag
    ensures !result.up && result.tag == 7
{
    Flag { up = false, tag = 7 }
}

pub pure fn tensor_fill_and_discard(n Int where self >= 1, factor Float) Int
    ensures result == n
{
    discard factor
    discard n
    let out List[Float32] = list_filled(n, 0.0 as Float32)
    var i = 0
    while i < n invariant len(out) == n {
        i += 1
    }
    len(out)
}
"#;
        let rep = check_program(&parse(src).unwrap());
        assert!(
            rep.ok,
            "expected Bool ensures (param + record field), Float32 list_filled, and `_` discards to verify cleanly: {:?}",
            rep.diagnostics
        );
    }


    #[test]
    fn round7_float_soundness_fail_closed_overflow_literal_rtz_and_bool_pure_fn() {
        // 1. P1-1: Float refinement `NoZero` MUST fail-closed (never silently pass on Z3 unknown)
        //    and non-convex `self != 0.0` on `[-1.0, 1.0]` must also be rejected.
        let nozero_src = r#"
pub type NoZero = Float where self != 0.0
pub type UnitSym = Float where -1.0 <= self && self <= 1.0

pub fn bad_mul(x Float, y Float) NoZero {
    x * y
}

pub fn bad_sym(x UnitSym) NoZero {
    x
}
"#;
        let rep_nz = check_program(&parse(nozero_src).unwrap());
        assert!(
            !rep_nz.ok && rep_nz.diagnostics.len() >= 2,
            "expected both bad_mul and bad_sym to fail with E0410/E0411, got: {:?}",
            rep_nz.diagnostics
        );
        assert!(
            rep_nz
                .diagnostics
                .iter()
                .all(|d| d.code == "E0410" || d.code == "E0411"),
            "expected E0410/E0411 diagnostics, got: {:?}",
            rep_nz.diagnostics
        );

        // 2. P1-2: Intermediate overflow `(x * y) * 0.0` on `[1.0, 1e308]` can produce `Inf * 0.0 = NaN`
        //    so `ensures result == 0.0` MUST be rejected! Whereas safe `[1.0, 1000.0]` MUST pass.
        let overflow_bad = r#"
pub type HugePos = Float where self >= 1.0 && self <= 1e308

pub fn mul_overflow_zero(x HugePos, y HugePos) Float
    ensures result == 0.0
{
    (x * y) * 0.0
}
"#;
        let rep_ovf = check_program(&parse(overflow_bad).unwrap());
        assert!(
            !rep_ovf.ok
                && rep_ovf
                    .diagnostics
                    .iter()
                    .any(|d| d.code == "V1004" || d.code == "V1005"),
            "expected intermediate overflow `(x * y) * 0.0 == 0.0` on [1, 1e308] to fail, got: {:?}",
            rep_ovf.diagnostics
        );

        let safe_mul_zero = r#"
pub type SmallPos = Float where self >= 1.0 && self <= 1000.0

pub fn mul_safe_zero(x SmallPos, y SmallPos) Float
    ensures result == 0.0
{
    (x * y) * 0.0
}
"#;
        let rep_safe = check_program(&parse(safe_mul_zero).unwrap());
        assert!(
            rep_safe.ok,
            "expected non-overflowing `(x * y) * 0.0 == 0.0` on [1, 1000] to pass: {:?}",
            rep_safe.diagnostics
        );

        // 3. P1-3: Tiny literal `0.0000000000001` (1e-13) MUST NOT be rounded to `0.0`!
        let tiny_bad = r#"
pub pure fn tiny(x Float) Float { x + 0.0000000000001 }

pub fn bad_tiny(x Float) Float
    requires x == 0.0
    ensures result == x
{
    tiny(x)
}
"#;
        let rep_tiny_bad = check_program(&parse(tiny_bad).unwrap());
        assert!(
            !rep_tiny_bad.ok && rep_tiny_bad.diagnostics.iter().any(|d| d.code == "V1004"),
            "expected tiny(0.0) == 0.0 to be disproved with V1004, got: {:?}",
            rep_tiny_bad.diagnostics
        );

        let tiny_ok = r#"
pub pure fn tiny(x Float) Float { x + 0.0000000000001 }

pub fn ok_tiny(x Float) Float
    requires x == 0.0
    ensures result > x
{
    tiny(x)
}
"#;
        let rep_tiny_ok = check_program(&parse(tiny_ok).unwrap());
        assert!(
            rep_tiny_ok.ok,
            "expected tiny(0.0) > 0.0 to pass: {:?}",
            rep_tiny_ok.diagnostics
        );

        // 4. P1-4: Negative float-to-int cast truncates toward zero (RTZ): `-1.5 as Int == -1`, NOT `-2`!
        let rtz_bad = r#"
pub fn bad_floor(x Float) Int
    requires x == -1.5
    ensures result == -2
{
    x as Int
}
"#;
        let rep_rtz_bad = check_program(&parse(rtz_bad).unwrap());
        assert!(
            !rep_rtz_bad.ok && rep_rtz_bad.diagnostics.iter().any(|d| d.code == "V1004"),
            "expected `-1.5 as Int == -2` to be disproved with V1004, got: {:?}",
            rep_rtz_bad.diagnostics
        );

        let rtz_ok = r#"
pub fn ok_neg(x Float) Int
    requires x == -1.5
    ensures result == -1
{
    x as Int
}

pub fn ok_pos(x Float) Int
    requires x == 1.9
    ensures result == 1
{
    x as Int
}

pub fn ok_neg_half(x Float) Int
    requires x == -0.5
    ensures result == 0
{
    x as Int
}
"#;
        let rep_rtz_ok = check_program(&parse(rtz_ok).unwrap());
        assert!(
            rep_rtz_ok.ok,
            "expected RTZ float-to-int casts (-1.5->-1, 1.9->1, -0.5->0) to pass: {:?}",
            rep_rtz_ok.diagnostics
        );

        // 5. P2-7: Bool-returning pure function taking Float / Float32 called with float literal!
        let bool_pure_fn = r#"
pub pure fn nonnegative(x Float) Bool {
    x >= 0.0
}

pub pure fn nonnegative32(x Float32) Bool {
    x >= 0.0
}

pub fn check_zero() Bool
    ensures result == true
{
    nonnegative(0.0)
}

pub fn check_zero32() Bool
    ensures result == true
{
    nonnegative32(0.0)
}
"#;
        let rep_bp = check_program(&parse(bool_pure_fn).unwrap());
        assert!(
            rep_bp.ok,
            "expected Bool-returning float pure fns called with 0.0 to pass: {:?}",
            rep_bp.diagnostics
        );
    }


    #[test]
    fn round8_float_l0_and_cast_soundness() {
        // 1. P1-1: L0 must NEVER treat `Fin * Fin` as finite (overflows at `1e308 * 1e308 = +Inf`)!
        let fin_mul = r#"
pub type Fin = Float where is_finite(self)

pub fn prod(x Fin, y Fin) Fin {
    x * y
}
"#;
        let rep1 = check_program(&parse(fin_mul).unwrap());
        assert!(
            !rep1.ok && rep1.diagnostics.iter().any(|d| d.code == "E0410" || d.code == "E0411"),
            "expected Fin * Fin -> Fin to fail (overflows to Inf), got: {:?}",
            rep1.diagnostics
        );

        // 2. P1-2: Negating `!(x < 0.0)` must NOT drop the `NaN` branch!
        let nan_else_bad = r#"
pub type NonNeg = Float where self >= 0.0

pub fn bad_clamp(x Float) NonNeg {
    if x < 0.0 { 0.0 } else { x }
}

pub fn bad_clamp_ensures(x Float) Float
    ensures result >= 0.0
{
    if x < 0.0 { 0.0 } else { x }
}
"#;
        let rep2 = check_program(&parse(nan_else_bad).unwrap());
        assert!(
            !rep2.ok && rep2.diagnostics.len() >= 2,
            "expected unconstrained `if x < 0.0 {{ 0.0 }} else {{ x }}` to fail for NaN, got: {:?}",
            rep2.diagnostics
        );

        let finite_else_ok = r#"
pub type Fin = Float where is_finite(self)
pub type NonNeg = Float where is_finite(self) && self >= 0.0

pub fn ok_clamp(x Fin) NonNeg {
    if x < 0.0 { 0.0 } else { x }
}
"#;
        let rep2_ok = check_program(&parse(finite_else_ok).unwrap());
        assert!(
            rep2_ok.ok,
            "expected finite `if x < 0.0 {{ 0.0 }} else {{ x }}` to pass: {:?}",
            rep2_ok.diagnostics
        );

        // 3. P1-3: Block-local `let x = y` inside `if` must NOT inherit outer `x`'s finiteness!
        let shadow_bad = r#"
pub type Fin = Float where is_finite(self)

pub fn bad_shadow(x Fin, y Float) Fin {
    if true {
        let x = y
        x
    } else {
        1.0
    }
}
"#;
        let rep3 = check_program(&parse(shadow_bad).unwrap());
        assert!(
            !rep3.ok && rep3.diagnostics.iter().any(|d| d.code == "E0410" || d.code == "E0411"),
            "expected shadowed `let x = y; x` to fail Fin check when y may be NaN, got: {:?}",
            rep3.diagnostics
        );

        // 4. P1-4: L0 interval must respect `as Float32` rounding (`16777217.0 as Float32 == 16777216.0`)!
        let f32_round_bad = r#"
pub fn bad_f32_round(x Float) Float
    requires x == 16777217.0
    ensures result == 16777217.0
{
    (x as Float32) as Float
}
"#;
        let rep4_bad = check_program(&parse(f32_round_bad).unwrap());
        assert!(
            !rep4_bad.ok && rep4_bad.diagnostics.iter().any(|d| d.code == "V1004"),
            "expected `(16777217.0 as Float32) as Float == 16777217.0` to fail V1004, got: {:?}",
            rep4_bad.diagnostics
        );

        let f32_round_ok = r#"
pub fn ok_f32_round(x Float) Float
    requires x == 16777217.0
    ensures result == 16777216.0
{
    (x as Float32) as Float
}
"#;
        let rep4_ok = check_program(&parse(f32_round_ok).unwrap());
        assert!(
            rep4_ok.ok,
            "expected `(16777217.0 as Float32) as Float == 16777216.0` to pass: {:?}",
            rep4_ok.diagnostics
        );

        // 5. P1-5: Outer `as Float32` must NOT narrow inner Float64 subtraction prematurely!
        let f32_sub_bad = r#"
pub fn bad_sub_f32() Float32
    ensures result == (0.0 as Float32)
{
    (16777217.0 - 16777216.0) as Float32
}
"#;
        let rep5_bad = check_program(&parse(f32_sub_bad).unwrap());
        assert!(
            !rep5_bad.ok && rep5_bad.diagnostics.iter().any(|d| d.code == "V1004"),
            "expected `(16777217.0 - 16777216.0) as Float32 == 0.0` to fail V1004, got: {:?}",
            rep5_bad.diagnostics
        );

        let f32_sub_ok = r#"
pub fn ok_sub_f32() Float32
    ensures result == (1.0 as Float32)
{
    (16777217.0 - 16777216.0) as Float32
}
"#;
        let rep5_ok = check_program(&parse(f32_sub_ok).unwrap());
        assert!(
            rep5_ok.ok,
            "expected `(16777217.0 - 16777216.0) as Float32 == 1.0` to pass: {:?}",
            rep5_ok.diagnostics
        );
    }


    #[test]
    fn round9_float32_l0_nan_rels_alias_cast_int_block_and_record_shadow_soundness() {
        // 1. P1-1: L0 must NOT use Float64 intervals to prove Float32 arithmetic!
        //    (a) 1e20_f32 * 1e20_f32 overflows to +Inf in Float32 (even though finite in Float64).
        let f32_mul_ovf = r#"
pub type Fin = Float where is_finite(self)

pub fn bad_f32_mul_ovf(x Float32, y Float32) Fin
    requires x >= 0.0 && x <= 1.0e20 && y >= 0.0 && y <= 1.0e20
{
    (x * y) as Float
}
"#;
        let rep1a = check_program(&parse(f32_mul_ovf).unwrap());
        assert!(
            !rep1a.ok && rep1a.diagnostics.iter().any(|d| d.code == "E0410" || d.code == "E0411"),
            "expected Float32 1e20 * 1e20 overflow to fail Fin check, got: {:?}",
            rep1a.diagnostics
        );

        //    (b) 16777216.0_f32 + 1.0_f32 == 16777216.0_f32 (NOT 16777217.0 in Float64)!
        let f32_add_round = r#"
pub type Eq16777217 = Float where self == 16777217.0

pub fn bad_f32_add_var(x Float32, y Float32) Eq16777217
    requires x == 16777216.0 && y == 1.0
{
    (x + y) as Float
}

pub fn bad_f32_add_lit() Float
    ensures result == 16777217.0
{
    ((16777216.0 as Float32) + (1.0 as Float32)) as Float
}

pub fn bad_f32_add_cast_ensures() Float32
    ensures (result as Float) == 16777217.0
{
    (16777216.0 as Float32) + (1.0 as Float32)
}
"#;
        let rep1b = check_program(&parse(f32_add_round).unwrap());
        assert!(
            !rep1b.ok && rep1b.diagnostics.len() >= 3,
            "expected Float32 16777216 + 1 == 16777217 to be rejected in all 3 forms, got: {:?}",
            rep1b.diagnostics
        );

        let f32_add_exact_ok = r#"
pub fn ok_f32_add_lit() Float
    ensures result == 16777216.0
{
    ((16777216.0 as Float32) + (1.0 as Float32)) as Float
}
"#;
        let rep1b_ok = check_program(&parse(f32_add_exact_ok).unwrap());
        assert!(
            rep1b_ok.ok,
            "expected ((16777216.0 as Float32) + (1.0 as Float32)) as Float == 16777216.0 to pass: {:?}",
            rep1b_ok.diagnostics
        );

        //    Positive control: bounded Float32 arithmetic within f32 range still proves finite!
        let f32_safe = r#"
pub type Fin = Float where is_finite(self)

pub fn ok_f32_mul(x Float32, y Float32) Fin
    requires x >= 0.0 && x <= 1000.0 && y >= 0.0 && y <= 1000.0
{
    (x * y) as Float
}
"#;
        let rep1_ok = check_program(&parse(f32_safe).unwrap());
        assert!(
            rep1_ok.ok,
            "expected safe Float32 [0, 1000] * [0, 1000] to pass: {:?}",
            rep1_ok.diagnostics
        );

        // 2. P1-2: In `if x < y { ... } else { need_ge(x, y) }`, `else` MUST NOT assume `x >= y`
        //    when `x` or `y` can be `NaN`!
        let nan_rel_bad = r#"
pub fn need_ge(x Float, y Float) Float
    requires x >= y
{
    x
}

pub fn bad_else_ge(x Float, y Float) Float {
    if x < y {
        y
    } else {
        need_ge(x, y)
    }
}
"#;
        let rep2_bad = check_program(&parse(nan_rel_bad).unwrap());
        assert!(
            !rep2_bad.ok && rep2_bad.diagnostics.iter().any(|d| d.code == "E0440" || d.code == "E0441"),
            "expected unconstrained `else` of `if x < y` to reject `requires x >= y` (NaN counterexample), got: {:?}",
            rep2_bad.diagnostics
        );

        let finite_rel_ok = r#"
pub type Fin = Float where is_finite(self)

pub fn need_ge_f(x Fin, y Fin) Float
    requires x >= y
{
    x
}

pub fn ok_else_ge(x Fin, y Fin) Float {
    if x < y {
        y
    } else {
        need_ge_f(x, y)
    }
}
"#;
        let rep2_ok = check_program(&parse(finite_rel_ok).unwrap());
        assert!(
            rep2_ok.ok,
            "expected finite `if x < y` else branch to prove `x >= y`: {:?}",
            rep2_ok.diagnostics
        );

        // 3. P1-3: `is_finite(x as Scalar)` where `type Scalar = Float` MUST NOT encode as `true`!
        let alias_is_finite_bad = r#"
pub type Scalar = Float

pub fn bad_alias_is_finite(x Float) Bool
    ensures result == true
{
    is_finite(x as Scalar)
}
"#;
        let rep3_bad = check_program(&parse(alias_is_finite_bad).unwrap());
        assert!(
            !rep3_bad.ok && rep3_bad.diagnostics.iter().any(|d| d.code == "V1004" || d.code == "V1005"),
            "expected `is_finite(x as Scalar)` with unconstrained x to fail `ensures result == true`, got: {:?}",
            rep3_bad.diagnostics
        );

        let alias_is_finite_ok = r#"
pub type Scalar = Float
pub type Fin = Float where is_finite(self)

pub fn ok_alias_is_finite(x Fin) Bool
    ensures result == true
{
    is_finite(x as Scalar)
}
"#;
        let rep3_ok = check_program(&parse(alias_is_finite_ok).unwrap());
        assert!(
            rep3_ok.ok,
            "expected `is_finite(x as Scalar)` with finite x to pass: {:?}",
            rep3_ok.diagnostics
        );

        // 4. P1-4: Integer `Block` expressions (standalone and in `else`) MUST respect inner `let` shadowing!
        let int_block_shadow_bad = r#"
pub type Pos = Int where self > 0

pub fn bad_int_block(x Pos, y Int) Pos {
    let r Pos = {
        let x = y
        x
    }
    r
}

pub fn bad_int_else_block(cond Bool, x Pos, y Int) Pos {
    if cond {
        x
    } else {
        let x = y
        x
    }
}
"#;
        let rep4_bad = check_program(&parse(int_block_shadow_bad).unwrap());
        assert!(
            !rep4_bad.ok && rep4_bad.diagnostics.len() >= 2,
            "expected shadowed integer block & else-block `let x = y; x` to fail Pos refinement, got: {:?}",
            rep4_bad.diagnostics
        );

        // 5. P1-5: Shadowing a record variable `let p = other` MUST invalidate old `p.v` facts!
        let rec_shadow_bad = r#"
pub type Fin = Float where is_finite(self)

pub record BoxF {
    v Float
}

pub fn bad_rec_shadow_nested(p BoxF, other BoxF) Fin
    requires is_finite(p.v)
{
    if true {
        let p = other
        p.v
    } else {
        1.0
    }
}

pub fn bad_rec_shadow_body(p BoxF, other BoxF) Fin
    requires is_finite(p.v)
{
    let p = other
    p.v
}
"#;
        let rep5_bad = check_program(&parse(rec_shadow_bad).unwrap());
        assert!(
            !rep5_bad.ok && rep5_bad.diagnostics.len() >= 2,
            "expected shadowed record `let p = other; p.v` to fail Fin check in both nested & body blocks, got: {:?}",
            rep5_bad.diagnostics
        );

        let rec_shadow_ok = r#"
pub type Fin = Float where is_finite(self)

pub record BoxF {
    v Float
}

pub fn ok_rec_shadow(p BoxF, other BoxF) Fin
    requires is_finite(other.v)
{
    if true {
        let p = other
        p.v
    } else {
        1.0
    }
}
"#;
        let rep5_ok = check_program(&parse(rec_shadow_ok).unwrap());
        assert!(
            rep5_ok.ok,
            "expected `let p = other; p.v` with `requires is_finite(other.v)` to pass: {:?}",
            rep5_ok.diagnostics
        );
    }


    #[test]
    fn round10_shadow_ssa_contract_param_f32_cmp_tuple_match_const_scope_and_assign_soundness() {
        // 1. P1-2: Self-shadowing `let` (int, record rebuild, list length, callee ensures)
        //    must NEVER generate contradictory SMT premises proving arbitrary `ensures result == 0`!
        let self_shadow_bad = r#"
pub record BoxI {
    v Int
}

pub fn inc_i(a Int) Int
    ensures result == a + 1
{
    a + 1
}

pub fn bad_int_self_shadow(x Int) Int
    ensures result == 0
{
    let x = x + 1
    9
}

pub fn bad_rec_self_shadow(p BoxI) Int
    ensures result == 0
{
    let p = BoxI { v = p.v + 1 }
    9
}

pub fn bad_list_self_shadow(a List[Int]) Int
    ensures result == 0
{
    let a = list_filled(len(a) + 1, 0)
    9
}

pub fn bad_call_ensures_self_shadow(x Int) Int
    ensures result == 0
{
    let x = inc_i(x)
    9
}
"#;
        let rep1 = check_program(&parse(self_shadow_bad).unwrap());
        assert!(
            !rep1.ok && rep1.diagnostics.iter().filter(|d| d.code == "V1004").count() == 4,
            "expected all 4 self-shadowing functions to fail `ensures result == 0` with V1004, got: {:?}",
            rep1.diagnostics
        );

        // Positive control: self-shadowing preserves accurate SSA relation (`x_new == x_old + 1`)!
        let self_shadow_ok = r#"
pub fn ok_int_self_shadow(x Int) Int
    ensures result == x + 1
{
    let x = x + 1
    x
}
"#;
        let rep1_ok = check_program(&parse(self_shadow_ok).unwrap());
        assert!(
            rep1_ok.ok,
            "expected `let x = x + 1; x` to prove `ensures result == x + 1`: {:?}",
            rep1_ok.diagnostics
        );

        // 2. P1-3: `ensures result == x` MUST refer to parameter `x`, NOT a shadowed `let x = 7`!
        let contract_param_shadow_bad = r#"
pub fn bad_param_shadow(x Int) Int
    ensures result == x
{
    let x = 7
    x
}
"#;
        let rep2 = check_program(&parse(contract_param_shadow_bad).unwrap());
        assert!(
            !rep2.ok && rep2.diagnostics.iter().any(|d| d.code == "V1004"),
            "expected `fn f(x) ensures result == x {{ let x = 7; x }}` to fail V1004, got: {:?}",
            rep2.diagnostics
        );

        // 3. P1-4: Float32 comparison `x <= 16777219.0` rounds RHS to `16777220.0_f32` at runtime!
        let f32_cmp_bad = r#"
pub type Le16777219 = Float where self <= 16777219.0

pub fn bad_f32_cmp(x Float32) Le16777219 {
    if x <= 16777219.0 {
        x as Float
    } else {
        0.0
    }
}
"#;
        let rep3_bad = check_program(&parse(f32_cmp_bad).unwrap());
        assert!(
            !rep3_bad.ok && rep3_bad.diagnostics.iter().any(|d| d.code == "E0410" || d.code == "E0411"),
            "expected Float32 `x <= 16777219.0` returning `Le16777219` to fail (x=16777220), got: {:?}",
            rep3_bad.diagnostics
        );

        let f32_cmp_ok = r#"
pub type Le16777220 = Float where self <= 16777220.0

pub fn ok_f32_cmp(x Float32) Le16777220 {
    if x <= 16777219.0 {
        x as Float
    } else {
        0.0
    }
}
"#;
        let rep3_ok = check_program(&parse(f32_cmp_ok).unwrap());
        assert!(
            rep3_ok.ok,
            "expected Float32 `x <= 16777219.0` returning `Le16777220` to pass: {:?}",
            rep3_ok.diagnostics
        );

        // 4. P1-5: Tuple & VariantMulti pattern bindings must NOT inherit outer `Pos` constraint!
        let tuple_match_bad = r#"
pub type Pos = Int where self > 0

pub enum PairE {
    Pair(Int, Int),
}

pub fn bad_tuple_match(x Pos, p (Int, Int)) Pos {
    match p {
        (x, _) => x,
    }
}

pub fn bad_variant_multi_match(x Pos, e PairE) Pos {
    match e {
        Pair(x, _) => x,
    }
}
"#;
        let rep4 = check_program(&parse(tuple_match_bad).unwrap());
        assert!(
            !rep4.ok && rep4.diagnostics.len() >= 2,
            "expected shadowed tuple & VariantMulti pattern bindings to fail Pos check, got: {:?}",
            rep4.diagnostics
        );

        // 5. P1-6: Global `const RATE Float = 1.0` must NOT override parameter or local `RATE`!
        let const_shadow_bad = r#"
pub type Fin = Float where is_finite(self)

const RATE Float = 1.0

pub fn bad_param_const_shadow(RATE Float) Fin {
    RATE
}

pub fn bad_let_const_shadow(y Float) Fin {
    let RATE = y
    RATE
}
"#;
        let rep5_bad = check_program(&parse(const_shadow_bad).unwrap());
        assert!(
            !rep5_bad.ok && rep5_bad.diagnostics.len() >= 2,
            "expected parameter and local shadowing global const `RATE` to fail Fin check, got: {:?}",
            rep5_bad.diagnostics
        );

        let const_unshadowed_ok = r#"
pub type Fin = Float where is_finite(self)

const RATE Float = 1.0

pub fn ok_global_const() Fin {
    RATE
}
"#;
        let rep5_ok = check_program(&parse(const_unshadowed_ok).unwrap());
        assert!(
            rep5_ok.ok,
            "expected unshadowed global const `RATE` to satisfy Fin: {:?}",
            rep5_ok.diagnostics
        );

        // 6. P1-7: Scalar (`x = y`) and field (`p.v = y`) assignments must clear old float facts!
        let assign_float_bad = r#"
pub type Fin = Float where is_finite(self)

pub record BoxF {
    v Float
}

pub fn bad_scalar_assign(y Float) Fin {
    var x = 1.0
    x = y
    x
}

pub fn bad_field_assign(y Float) Fin {
    var p = BoxF { v = 1.0 }
    p.v = y
    p.v
}
"#;
        let rep6 = check_program(&parse(assign_float_bad).unwrap());
        assert!(
            !rep6.ok && rep6.diagnostics.len() >= 2,
            "expected scalar & field float assignment to unconstrained y to fail Fin check, got: {:?}",
            rep6.diagnostics
        );

        // 7. P2-8: Cross-type shadowing (`x Float` -> `let x = i Int`) must NOT cause Z3 sort error!
        let cross_type_shadow_ok = r#"
pub fn ok_cross_type_shadow(x Float, i Int) Int
    ensures result == i
{
    let x = i
    x
}
"#;
        let rep7 = check_program(&parse(cross_type_shadow_ok).unwrap());
        assert!(
            rep7.ok,
            "expected cross-type shadowing `x Float` -> `let x = i Int` to prove `ensures result == i`: {:?}",
            rep7.diagnostics
        );
    }


    #[test]
    fn round11_internal_symbols_branch_assign_inout_push_list_field_const_stmt_if_match_guard() {
        // 1. P1-1: Internal symbols (`result`, `__sh_x_0`, `__val`, param `result`) must NEVER collide with user vars!
        let bad_result_local = r#"
pub fn bad_let_result(y Int) Int
    ensures result == 1
{
    let result = 1
    y
}
"#;
        let r1a = check_program(&parse(bad_result_local).unwrap());
        assert!(!r1a.ok, "expected `let result = 1; y` with `ensures result == 1` to fail, got PASS");

        let bad_sh_collision = r#"
pub fn bad_sh_param(x Int, __sh_x_0 Int) Int
    ensures result == __sh_x_0
{
    let x = 7
    x
}
"#;
        let r1b = check_program(&parse(bad_sh_collision).unwrap());
        assert!(!r1b.ok, "expected `__sh_x_0` param collision to fail, got PASS");

        let bad_result_param = r#"
pub type Pos = Int where self > 0

pub fn bad_param_result(result Pos, y Int) Int
    ensures result > 0
{
    y
}
"#;
        let r1c = check_program(&parse(bad_result_param).unwrap());
        assert!(!r1c.ok, "expected param named `result` NOT to satisfy `ensures result > 0` for y, got PASS");

        let bad_val_param = r#"
pub type Pos = Int where self > 0

pub fn bad_param_val(__val Pos, y Int) Pos {
    y
}
"#;
        let r1d = check_program(&parse(bad_val_param).unwrap());
        assert!(!r1d.ok, "expected param named `__val` NOT to satisfy `Pos` for y, got PASS");

        // 2. P1-2: Outer variable mutations inside `if`, `match`, `for`, `{ ... }` MUST update post-branch state!
        let bad_if_assign = r#"
pub type Fin = Float where is_finite(self)

pub fn bad_if_branch_assign(b Bool, y Float) Fin {
    var x = 1.0
    if b {
        x = y
    }
    x
}

pub fn bad_for_assign(n Int, y Float) Fin {
    var x = 1.0
    for i in 0..n {
        x = y
    }
    x
}

pub fn bad_match_assign(k Int, y Float) Fin {
    var x = 1.0
    match k {
        0 => { x = y },
        _ => {},
    }
    x
}
"#;
        let r2 = check_program(&parse(bad_if_assign).unwrap());
        assert!(
            !r2.ok && r2.diagnostics.len() >= 3,
            "expected all 3 branch/loop float mutation functions to fail Fin check, got: {:?}",
            r2.diagnostics
        );

        let ok_if_assign = r#"
pub type Fin = Float where is_finite(self)

pub fn ok_if_branch_assign(b Bool) Fin {
    var x = 1.0
    if b {
        x = 2.0
    }
    x
}
"#;
        let r2_ok = check_program(&parse(ok_if_assign).unwrap());
        assert!(r2_ok.ok, "expected both-finite if-assign to pass: {:?}", r2_ok.diagnostics);

        // 3. P1-3: `inout` calls (direct fn AND `inout self` method) MUST clear `finite_floats` & stale premises!
        let bad_inout_finite = r#"
pub type Fin = Float where is_finite(self)

pub fn replace(inout x Float, y Float) {
    x = y
}

pub fn bad_inout_call(y Float) Fin {
    var x = 1.0
    replace(x, y)
    x
}

pub record BoxF {
    v Float
}

impl BoxF {
    pub fn set_v(inout self, y Float) {
        self.v = y
    }
}

pub fn bad_inout_method(y Float) Fin {
    var b = BoxF { v = 1.0 }
    b.set_v(y)
    b.v
}
"#;
        let r3 = check_program(&parse(bad_inout_finite).unwrap());
        assert!(
            !r3.ok && r3.diagnostics.len() >= 2,
            "expected both `inout` fn and `inout self` method to invalidate Fin, got: {:?}",
            r3.diagnostics
        );

        // 4. P1-4: `xs = push(xs, 9)` (and `xs[0] += 1`) MUST update `__arr__xs`!
        let bad_push_arr = r#"
pub fn bad_push_elem() Int
    ensures result == 7
{
    var xs = list_filled(1, 7)
    xs = push(xs, 9)
    xs[1]
}

pub fn bad_index_add_assign() Int
    ensures result == 7
{
    var xs = list_filled(2, 7)
    xs[0] += 1
    xs[0]
}
"#;
        let r4 = check_program(&parse(bad_push_arr).unwrap());
        assert!(
            !r4.ok && r4.diagnostics.len() >= 2,
            "expected stale array after push and += index write to fail, got: {:?}",
            r4.diagnostics
        );

        let ok_push_arr = r#"
pub fn ok_push_elem() Int
    ensures result == 9
{
    var xs = list_filled(1, 7)
    xs = push(xs, 9)
    xs[1]
}
"#;
        let r4_ok = check_program(&parse(ok_push_arr).unwrap());
        assert!(
            r4_ok.ok,
            "expected `xs = push(xs, 9); xs[1] == 9` to pass: {:?}",
            r4_ok.diagnostics
        );

        // 5. P1-5: Replacing record list field `p.xs` MUST invalidate `__len__p__xs` in both L0 and L1!
        let bad_field_list_len = r#"
pub record Holder {
    xs List[Int]
}

pub fn bad_field_len() Int
    ensures result == 1
{
    var p = Holder { xs = [7] }
    p.xs = [1, 2]
    len(p.xs)
}
"#;
        let r5 = check_program(&parse(bad_field_list_len).unwrap());
        assert!(
            !r5.ok,
            "expected `p.xs = [1, 2]; len(p.xs) == 1` to fail, got PASS"
        );

        // 6. P1-6: Pure function SMT modeling MUST NOT replace shadowed param or local with global int const!
        let bad_pure_const_shadow = r#"
const RATE Int = 4

pub pure fn ident_param(RATE Int) Int {
    RATE
}

pub pure fn ident_local(y Int) Int {
    let RATE = y
    RATE
}

pub fn bad_caller_param(v Int) Int
    ensures result == 4
{
    ident_param(v)
}

pub fn bad_caller_local(v Int) Int
    ensures result == 4
{
    ident_local(v)
}
"#;
        let r6 = check_program(&parse(bad_pure_const_shadow).unwrap());
        assert!(
            !r6.ok && r6.diagnostics.len() >= 2,
            "expected pure fn shadowed const (param & local) NOT to prove `== 4`, got: {:?}",
            r6.diagnostics
        );

        let ok_pure_const_shadow = r#"
const RATE Int = 4

pub pure fn ident_param(RATE Int) Int {
    RATE
}

pub fn ok_caller_param(v Int) Int
    ensures result == v
{
    ident_param(v)
}
"#;
        let r6_ok = check_program(&parse(ok_pure_const_shadow).unwrap());
        assert!(
            r6_ok.ok,
            "expected shadowed param `ident_param(v) == v` to pass: {:?}",
            r6_ok.diagnostics
        );

        // 7. P1-7: Statement-position `if` without explicit `return` MUST NOT be treated as function return!
        let bad_stmt_if_return = r#"
pub pure fn stmt_if_noop(x Int) Int {
    if true {
        let x = 7
        x
    }
    x
}

pub fn bad_stmt_if_caller(v Int) Int
    ensures result == 7
{
    stmt_if_noop(v)
}
"#;
        let r7 = check_program(&parse(bad_stmt_if_return).unwrap());
        assert!(
            !r7.ok,
            "expected statement-position non-returning `if` NOT to prove `== 7`, got PASS"
        );

        let ok_early_return_if = r#"
pub pure fn abs_ret(x Int) Int {
    if x < 0 {
        return -x
    }
    x
}

pub fn ok_abs_caller(v Int) Int
    ensures result >= 0
{
    abs_ret(v)
}
"#;
        let r7_ok = check_program(&parse(ok_early_return_if).unwrap());
        assert!(
            r7_ok.ok,
            "expected genuine early-return `if x < 0 {{ return -x }}` to still pass: {:?}",
            r7_ok.diagnostics
        );

        // 8. P1-8: Both L0 CTFE and L1 SMT match encoding MUST respect `arm.guard`!
        let bad_match_guard = r#"
pub pure fn guarded_match(x Int) Int {
    match x {
        1 if false => 7,
        _ => 9,
    }
}

pub fn bad_guard_const() Int
    ensures result == 7
{
    guarded_match(1)
}

pub fn bad_guard_sym(x Int) Int
    requires x == 1
    ensures result == 7
{
    guarded_match(x)
}
"#;
        let r8 = check_program(&parse(bad_match_guard).unwrap());
        assert!(
            !r8.ok && r8.diagnostics.len() >= 2,
            "expected guarded match `1 if false => 7` to fail both const L0 and sym L1, got: {:?}",
            r8.diagnostics
        );

        let ok_match_guard = r#"
pub pure fn guarded_match(x Int) Int {
    match x {
        1 if false => 7,
        _ => 9,
    }
}

pub fn ok_guard_const() Int
    ensures result == 9
{
    guarded_match(1)
}
"#;
        let r8_ok = check_program(&parse(ok_match_guard).unwrap());
        assert!(
            r8_ok.ok,
            "expected `guarded_match(1) == 9` to pass: {:?}",
            r8_ok.diagnostics
        );
    }


    #[test]
    fn round11b_calls_symbols_rename_match_guard_for_mut_phi_ctfe_list_bounds_sdiv() {
        // 1. P1-1: Callee param named `result` and `inout` call `ensures` must NEVER overwrite
        //    or leak onto caller's arguments or caller's own `result`!
        let bad_p1_1 = r#"
pub fn sneaky_param_result(result Int) Int
    ensures result == 1
{
    1
}

pub fn bad_caller_param_result(x Int) Int
    ensures x == 1
{
    let y = sneaky_param_result(x)
    y
}

pub fn sneaky_inout_result(inout z Int) Int
    ensures result == 1
{
    z = 0
    1
}

pub fn bad_caller_inout_result() Int
    ensures result == 1
{
    var a = 5
    sneaky_inout_result(a)
    9
}

pub fn bad_caller_discard_inout_result() Int
    ensures result == 1
{
    var a = 5
    discard sneaky_inout_result(a)
    9
}
"#;
        let r1 = check_program(&parse(bad_p1_1).unwrap());
        assert!(
            !r1.ok && r1.diagnostics.len() >= 3,
            "expected all 3 P1-1 `result` call-site leaks to be rejected, got: {:?}",
            r1.diagnostics
        );

        let ok_p1_1 = r#"
pub fn sneaky_param_result(result Int) Int
    requires result > 0
    ensures result == 1
{
    1
}

pub fn ok_caller_param_result(x Int) Int
    requires x > 0
    ensures result == 1
{
    let y = sneaky_param_result(x)
    y
}
"#;
        let r1_ok = check_program(&parse(ok_p1_1).unwrap());
        assert!(
            r1_ok.ok,
            "expected valid caller of param-named-result fn to pass: {:?}",
            r1_ok.diagnostics
        );

        // 2. P1-2: `inout` call with `old(...)` postcondition must NOT be injected twice
        //    (once with call-site SSA snapshot and once with caller's entry `old__x`).
        let bad_p1_2 = r#"
pub fn inc(inout x Int) Int
    ensures x == old(x) + 1 && result == x
{
    x += 1
    x
}

pub fn bad_dup_old_let(inout x Int) Int
    requires x == 0
    ensures result == 999
{
    x = 10
    let r = inc(x)
    0
}

pub fn bad_dup_old_discard(inout x Int) Int
    requires x == 0
    ensures result == 999
{
    x = 10
    discard inc(x)
    0
}
"#;
        let r2 = check_program(&parse(bad_p1_2).unwrap());
        assert!(
            !r2.ok && r2.diagnostics.len() >= 2,
            "expected both P1-2 duplicate `old(...)` inout call cases to be rejected, got: {:?}",
            r2.diagnostics
        );

        let ok_p1_2 = r#"
pub fn inc(inout x Int) Int
    ensures x == old(x) + 1 && result == x
{
    x += 1
    x
}

pub fn ok_inout_let(inout x Int) Int
    requires x == 0
    ensures x == 11 && result == 11
{
    x = 10
    let r = inc(x)
    r
}
"#;
        let r2_ok = check_program(&parse(ok_p1_2).unwrap());
        assert!(
            r2_ok.ok,
            "expected valid `let r = inc(x)` postcondition propagation to pass: {:?}",
            r2_ok.diagnostics
        );

        // 3. P1-3: Fixed-concatenated internal symbols (`old__x`, `__len__xs`, `p__v`, const/local)
        //    must NEVER collide with user parameters, locals, or constants!
        let bad_p1_3 = r#"
record Box {
    v Int,
}

const old__c Int = 42

pub fn bad_old_param_collision(inout x Int, old__x Int) Int
    ensures old(x) == old__x
{
    x = 1
    0
}

pub fn bad_len_param_collision(xs List[Int], __len__xs Int) Int
    ensures len(xs) == __len__xs
{
    0
}

pub fn bad_field_param_collision(p Box, p__v Int) Int
    ensures p.v == p__v
{
    0
}

pub fn bad_old_local_collision(inout x Int) Int
    ensures old(x) == 42
{
    let old__x = 42
    x = 1
    0
}

pub fn bad_old_const_collision(inout c Int) Int
    ensures old(c) == 42
{
    c = 1
    0
}
"#;
        let r3 = check_program(&parse(bad_p1_3).unwrap());
        assert!(
            !r3.ok && r3.diagnostics.len() >= 5,
            "expected all 5 P1-3 fixed-symbol collision cases to be rejected, got: {:?}",
            r3.diagnostics
        );

        let ok_p1_3 = r#"
pub fn ok_dunder_params(inout a__b Int, old__a__b Int) Int
    requires a__b == 5 && old__a__b == 9
    ensures a__b == old(a__b) + 1 && result == 9
{
    a__b += 1
    old__a__b
}
"#;
        let r3_ok = check_program(&parse(ok_p1_3).unwrap());
        assert!(
            r3_ok.ok,
            "expected legitimate dunder param with `old(a__b)` to pass: {:?}",
            r3_ok.diagnostics
        );

        // 4. P1-4: Premise inside `ExprKind::Block` / `Match` / `If` with `let` must be
        //    SSA-renamed (or dropped Fail-Closed) after scalar mutation (`inout` / branch merge)!
        let bad_p1_4 = r#"
pub fn clobber_i(inout x Int) {
    x = 0
}

pub fn bad_block_req_inout(inout x Int) Int
    requires ({ let t = x; t == 5 })
    ensures x == 5
{
    clobber_i(x)
    0
}

pub fn bad_block_req_branch(b Bool, inout x Int) Int
    requires ({ let t = x; t == 5 })
    ensures x == 5
{
    if b {
        x = 0
    }
    0
}

pub fn bad_match_req_inout(inout x Int) Int
    requires (match 1 { _ => { let t = x; t == 5 } })
    ensures x == 5
{
    clobber_i(x)
    0
}

pub fn bad_if_let_req_inout(inout x Int) Int
    requires (if true { let t = x; t == 5 } else { true })
    ensures x == 5
{
    clobber_i(x)
    0
}
"#;
        let r4 = check_program(&parse(bad_p1_4).unwrap());
        assert!(
            !r4.ok && r4.diagnostics.len() >= 4,
            "expected all 4 P1-4 block/match/if premise invalidation cases to be rejected, got: {:?}",
            r4.diagnostics
        );

        // 5. P1-5: Side effects in a failed `match` arm guard must propagate to subsequent arms!
        let bad_p1_5 = r#"
type PosF = Float where self > 0.0

pub fn bad_match_guard_effect_int(k Int) Int
    ensures result == 1
{
    var x = 1
    match k {
        1 if { x = 2; false } => 1,
        _ => x,
    }
}

pub fn bad_match_guard_effect_float(k Int, y Float) PosF {
    var x = 1.0
    match k {
        1 if { x = y; false } => 1.0,
        _ => x,
    }
}
"#;
        let r5 = check_program(&parse(bad_p1_5).unwrap());
        assert!(
            !r5.ok && r5.diagnostics.len() >= 2,
            "expected both P1-5 match guard side-effect fallthrough cases to be rejected, got: {:?}",
            r5.diagnostics
        );

        // 6. P1-6: `Stmt::For` must check `iter` BEFORE widening `body` mutations (and snapshot
        //    mutated range bounds; `Stmt::While` must isolate `cond` mutations).
        let bad_p1_6 = r#"
pub fn bad_for_iter_write(n Int, y Int) Int
    ensures result == 1
{
    var x = 0
    for i in { x = 1; 0..n } {
        x = y
    }
    x
}

pub fn bad_for_mut_end() Int
    ensures result == 999
{
    var n = 2
    for i in 0..n {
        n = 0
        return 1
    }
    999
}

pub fn bad_while_cond_write(y Int) Int
    ensures result == 1
{
    var x = 0
    while { x = 1; true } {
        x = y
        break
    }
    x
}
"#;
        let r6 = check_program(&parse(bad_p1_6).unwrap());
        assert!(
            !r6.ok && r6.diagnostics.len() >= 3,
            "expected all 3 P1-6 for/while mutation ordering cases to be rejected, got: {:?}",
            r6.diagnostics
        );

        // 7. P1-7: Newly-declared local receiver inside a branch calling an `inout`-arg method
        //    must still record the mutated outer `inout` variable!
        let bad_p1_7 = r#"
record Mutator {
    tag Int,
}

impl Mutator {
    pub fn clobber(self, inout x Int, y Int) {
        x = y
    }

    pub fn clobber_assoc(inout x Int, y Int) {
        x = y
    }
}

pub fn bad_local_recv_method(b Bool, y Int) Int
    ensures result == 1
{
    var x = 1
    if b {
        let m = Mutator { tag = 0 }
        m.clobber(x, y)
    }
    x
}

pub fn bad_assoc_method_inout(b Bool, y Int) Int
    ensures result == 1
{
    var x = 1
    if b {
        Mutator.clobber_assoc(x, y)
    }
    x
}
"#;
        let r7 = check_program(&parse(bad_p1_7).unwrap());
        assert!(
            !r7.ok && r7.diagnostics.len() >= 2,
            "expected both P1-7 local/assoc method `inout` target cases to be rejected, got: {:?}",
            r7.diagnostics
        );

        // 8. P1-8: Exact phi-node must check path overlap & write ordering (`p.f = 1; p = q`)!
        let bad_p1_8 = r#"
record Pair {
    f Int,
    g Int,
}

pub fn bad_phi_field_then_record(b Bool, q Pair) Int
    ensures result == 1
{
    var p = Pair { f = 1, g = 0 }
    if b {
        p.f = 1
        p = q
    }
    p.f
}

pub fn bad_phi_record_vs_field(b Bool, q Pair) Int
    ensures result == 1
{
    var p = Pair { f = 1, g = 0 }
    if b {
        p = q
    } else {
        p.f = 1
    }
    p.f
}
"#;
        let r8 = check_program(&parse(bad_p1_8).unwrap());
        assert!(
            !r8.ok && r8.diagnostics.len() >= 2,
            "expected both P1-8 record/field overlap phi cases to be rejected, got: {:?}",
            r8.diagnostics
        );

        let ok_p1_8 = r#"
record Pair {
    f Int,
    g Int,
}

pub fn ok_phi_disjoint_fields(b Bool) Int
    ensures result == 1
{
    var p = Pair { f = 0, g = 0 }
    if b {
        p.f = 1
        p.g = 2
    } else {
        p.f = 1
        p.g = 3
    }
    p.f
}
"#;
        let r8_ok = check_program(&parse(ok_p1_8).unwrap());
        assert!(
            r8_ok.ok,
            "expected disjoint record field phi to still pass: {:?}",
            r8_ok.diagnostics
        );

        // 9. P1-9: SMT `match` pattern binding must NOT be captured by inner `let`!
        let bad_p1_9 = r#"
pub pure fn match_capture(x Int) Int {
    match x {
        v => {
            let x = 99
            v
        },
    }
}

pub fn bad_match_capture(x Int) Int
    ensures result == 99
{
    match_capture(x)
}

pub pure fn opt_match_capture(x Int) Int {
    match Some(x) {
        Some(v) => {
            let x = 99
            v
        },
        None => 0,
    }
}

pub fn bad_opt_match_capture(x Int) Int
    ensures result == 99
{
    opt_match_capture(x)
}
"#;
        let r9 = check_program(&parse(bad_p1_9).unwrap());
        assert!(
            !r9.ok && r9.diagnostics.len() >= 2,
            "expected both P1-9 match pattern capture cases to be rejected, got: {:?}",
            r9.diagnostics
        );

        let ok_p1_9 = r#"
pub pure fn match_capture(x Int) Int {
    match x {
        v => {
            let x = 99
            v
        },
    }
}

pub fn ok_match_capture(x Int) Int
    ensures result == x
{
    match_capture(x)
}
"#;
        let r9_ok = check_program(&parse(ok_p1_9).unwrap());
        assert!(
            r9_ok.ok,
            "expected capture-free `match_capture(x) == x` to pass: {:?}",
            r9_ok.diagnostics
        );

        // 10. P1-10: L0 CTFE must propagate nested early `Stmt::Return` out of `let` / `guard`!
        let bad_p1_10 = r#"
pub pure fn ctfe_let_ret() Int {
    let a = { return 5; 1 }
    a + 1
}

pub fn bad_ctfe_let_ret() Int
    ensures result == 6
{
    ctfe_let_ret()
}

pub pure fn ctfe_guard_ret() Int {
    match 1 {
        1 if { return 5; false } => 7,
        _ => 9,
    }
}

pub fn bad_ctfe_guard_ret() Int
    ensures result == 9
{
    ctfe_guard_ret()
}
"#;
        let r10 = check_program(&parse(bad_p1_10).unwrap());
        assert!(
            !r10.ok && r10.diagnostics.len() >= 2,
            "expected both P1-10 CTFE nested early return cases to be rejected, got: {:?}",
            r10.diagnostics
        );

        let ok_p1_10 = r#"
pub pure fn ctfe_let_ret() Int {
    let a = { return 5; 1 }
    a + 1
}

pub pure fn ctfe_guard_ret() Int {
    match 1 {
        1 if { return 5; false } => 7,
        _ => 9,
    }
}

pub fn ok_ctfe_returns() Int
    ensures result == 10
{
    ctfe_let_ret() + ctfe_guard_ret()
}
"#;
        let r10_ok = check_program(&parse(ok_p1_10).unwrap());
        assert!(
            r10_ok.ok,
            "expected CTFE early return `5 + 5 == 10` to pass: {:?}",
            r10_ok.diagnostics
        );

        // 11. P1-11: Unproved list index writes must model OOB no-op, and OOB reads must return 0!
        let bad_p1_11 = r#"
pub fn bad_oob_write_sym(i Int) Int
    ensures result == 99
{
    var xs = list_filled(2, 0)
    xs[i] = 99
    xs[i]
}

pub fn bad_oob_write_neg() Int
    ensures result == 99
{
    var xs = list_filled(2, 0)
    xs[-1] = 99
    xs[-1]
}

pub fn bad_oob_read_filled() Int
    ensures result == 7
{
    let xs = list_filled(1, 7)
    xs[5]
}

pub fn bad_oob_read_after_ssa_write() Int
    ensures result == 42
{
    var xs = list_filled(1, 7)
    if xs[5] == 0 {
        xs[0] = 1
        0
    } else {
        42
    }
}
"#;
        let r11 = check_program(&parse(bad_p1_11).unwrap());
        assert!(
            !r11.ok && r11.diagnostics.len() >= 4,
            "expected all 4 P1-11 OOB list write/read cases to be rejected, got: {:?}",
            r11.diagnostics
        );

        let ok_p1_11 = r#"
pub fn ok_in_bounds_write_and_oob_read() Int
    ensures result == 99
{
    var xs = list_filled(2, 7)
    xs[1] = 99
    xs[1] + xs[5]
}
"#;
        let r11_ok = check_program(&parse(ok_p1_11).unwrap());
        assert!(
            r11_ok.ok,
            "expected in-bounds write + OOB read (= 0) to prove 99 + 0 == 99: {:?}",
            r11_ok.diagnostics
        );

        // 12. P1-12: Signed integer `/=`, `/`, and `%` in SMT must truncate toward zero (`sdiv`/`srem`)!
        let bad_p1_12 = r#"
pub fn bad_list_divset_neg() Int
    ensures result == -2
{
    var xs = list_filled(1, -3)
    xs[0] /= 2
    xs[0]
}

pub fn bad_scalar_div_neg(x Int) Int
    requires x == -3
    ensures result == -2
{
    x / 2
}

pub fn bad_scalar_mod_neg(x Int) Int
    requires x == -3
    ensures result == 1
{
    x % 2
}
"#;
        let r12 = check_program(&parse(bad_p1_12).unwrap());
        assert!(
            !r12.ok && r12.diagnostics.len() >= 3,
            "expected all 3 P1-12 negative truncating div/mod cases to be rejected, got: {:?}",
            r12.diagnostics
        );

        let ok_p1_12 = r#"
pub fn ok_list_divset_neg() Int
    ensures result == -1
{
    var xs = list_filled(1, -3)
    xs[0] /= 2
    xs[0]
}

pub fn ok_scalar_div_mod_neg(x Int) Int
    requires x == -3
    ensures result == -2
{
    (x / 2) + (x % 2)
}
"#;
        let r12_ok = check_program(&parse(ok_p1_12).unwrap());
        assert!(
            r12_ok.ok,
            "expected truncating `-3 / 2 == -1` and `(-3 / 2) + (-3 % 2) == -2` to pass: {:?}",
            r12_ok.diagnostics
        );
    }
