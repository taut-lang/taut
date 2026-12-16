use super::common::*;
use std::fs;
use std::path::Path;
use std::process::Command;
use taut_llvm::llvm_aot::*;
use taut_syntax::parse;


#[test]
fn pythonic_matmul_named_default_args_callable_ctor_and_oop_nn_jit_and_aot() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let src = r#"
import taut_gpu.tensor
import taut_nn as nn

pub pure fn sub_pair(a Int, b Int = 5) Int {
    a - b
}

pub record Affine {
    scale Int
    bias  Int
}

impl Affine {
    pub pure fn new(scale Int, bias Int = 10) Affine {
        Affine { scale = scale, bias = bias }
    }

    pub pure fn call(self, x Int, extra Int = 1) Int {
        self.scale * x + self.bias + extra
    }
}

pub record Holder {
    layer Affine
}

impl Holder {
    pub pure fn eval(self, x Int) Int {
        self.layer(x, extra=2)
    }
}

pub pure fn verified_matmul(x tensor.Matrix[2, 3], w tensor.Matrix[3, 2]) tensor.Matrix[2, 2] {
    x @ w
}

pub fn main() Int {
    // 1. Named arg reordering & default values
    assert sub_pair(b=3, a=10) == 7
    assert sub_pair(10) == 5

    // 2. Record constructor call `Affine(...)` & callable objects `aff(x)` / `h.eval(x)`
    let aff1 = Affine(3)
    let aff2 = Affine(bias=4, scale=2)
    assert aff1(5) == 26
    assert aff2(5, extra=0) == 14
    let holder = Holder { layer = aff2 }
    assert holder.eval(5) == 16

    // 3. Compile-time shape-verified `@` operator on `Matrix[2, 3] @ Matrix[3, 2] -> Matrix[2, 2]`
    let a tensor.Matrix[2, 3] = tensor.tensor2d_from_data(2, 3, [
        1.0.as(Float32), 2.0.as(Float32), 3.0.as(Float32),
        4.0.as(Float32), 5.0.as(Float32), 6.0.as(Float32),
    ])
    let b tensor.Matrix[3, 2] = tensor.tensor2d_from_data(3, 2, [
        7.0.as(Float32), 8.0.as(Float32),
        9.0.as(Float32), 10.0.as(Float32),
        11.0.as(Float32), 12.0.as(Float32),
    ])
    let c tensor.Matrix[2, 2] = verified_matmul(a, b)
    assert ((c.data[0].as(Float)).as!(Int)) == 58
    assert ((c.data[3].as(Float)).as!(Int)) == 154

    // 4. Pythonic OOP Transformer training (`nn.TransformerEncoderLayer`, `nn.Linear`, `nn.AdamW`, `loss.backward()`, `opt.step()`)
    let seq = nn.tensor(3, 4, [
        1.0,  0.2, -0.5,  0.3,
       -0.4,  1.1,  0.2, -0.8,
        0.5, -0.6,  1.2,  0.4,
    ])
    let targets List[Int] = [0, 1, 0]
    let encoder = nn.TransformerEncoderLayer(d_model=4, dim_feedforward=8, seed=17)
    let head    = nn.Linear(4, 2, seed=71)
    var opt     = nn.AdamW(encoder.parameters() + head.parameters(), lr=0.05, weight_decay=0.001)

    var first_loss = 0.0
    var last_loss = 0.0
    var ep = 0
    while ep < 25 {
        opt.zero_grad()
        let loss = nn.cross_entropy(head(encoder(seq)), targets)
        let lval = loss.item()
        if ep == 0 { first_loss = lval }
        last_loss = lval
        loss.backward()
        opt.step()
        ep += 1
    }
    assert last_loss < first_loss * 0.4
    42
}
"#;
    let tmp_taut = repo_root.join(format!(
        "examples/.tmp_pythonic_nn_test_{}.taut",
        std::process::id()
    ));
    fs::write(&tmp_taut, src).unwrap();
    let prog = taut_pkg::load_program_with_imports(&tmp_taut).expect("load pythonic nn prog");
    let _ = fs::remove_file(&tmp_taut);
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "pythonic nn verify failed: {:?}", rep.diagnostics);

    // Cranelift JIT + Perceus leak check (`live_objects == 0`)
    {
        let _guard = PERCEUS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        taut_rt::perceus::reset_stats();
        let jit = taut_codegen::JitProgram::compile(&prog).expect("JIT compile pythonic nn");
        let rv = jit.call_0("main").expect("JIT run pythonic nn");
        assert_eq!(rv, 42, "JIT pythonic nn result mismatch");
        let stats = taut_rt::perceus::snapshot_stats();
        assert_eq!(stats.live_objects, 0, "JIT pythonic nn leaked Perceus objects: {:?}", stats);
    }

    // LLVM AOT -O2 + Perceus leak check (`live_objects == 0`)
    let aot_bin = std::env::temp_dir().join(format!("taut_pythonic_nn_aot_{}", std::process::id()));
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    let (_, run) = compile_and_run_for_test(&prog, &aot_bin, &opts).expect("AOT pythonic nn");
    let _ = fs::remove_file(&aot_bin);
    let aot_out = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success() && aot_out.contains("main() => 42") && aot_out.contains("live_objects=0"),
        "AOT pythonic nn mismatch: status={:?} stdout={} stderr={}",
        run.status,
        aot_out,
        String::from_utf8_lossy(&run.stderr)
    );

    // Negative control: verify BOTH `x @ w` mismatch AND `head(blk(seq))` layer mismatch fail statically with E0440!
    let bad_path = repo_root.join("examples/showcase/bad_nn_shape.taut");
    let bad_prog = taut_pkg::load_program_with_imports(&bad_path).expect("load bad_nn_shape.taut");
    let bad_rep = taut_verify::check_program(&bad_prog);
    let e0440_count = bad_rep.diagnostics.iter().filter(|d| d.code == "E0440").count();
    assert!(
        !bad_rep.ok && e0440_count >= 2,
        "expected >= 2 E0440 diagnostics (x @ w AND head(blk(seq))), got: {:?}",
        bad_rep.diagnostics
    );
}


#[test]
fn static_overloading_and_polymorphic_print_jit_aot_parity() {
    let src = r#"
pub pure fn abs(n Int) Int
    ensures result >= 0
{
    if n < 0 { -n } else { n }
}

pub pure fn abs(x Float) Float {
    if x < 0.0 { -x } else { x }
}

pub pure fn min(a Int, b Int) Int {
    if a <= b { a } else { b }
}

pub pure fn min(a Float, b Float) Float {
    if a <= b { a } else { b }
}

pub pure fn max(a Int, b Int) Int {
    if a >= b { a } else { b }
}

pub pure fn max(a Float, b Float) Float {
    if a >= b { a } else { b }
}

pub pure fn clamp(x Int, lo Int, hi Int) Int
    requires lo <= hi
    ensures result >= lo && result <= hi
{
    if x < lo { lo } else if x > hi { hi } else { x }
}

pub pure fn clamp(x Float, lo Float, hi Float) Float
    requires lo <= hi
{
    if x < lo { lo } else if x > hi { hi } else { x }
}

pub pure fn sum(xs List[Int]) Int {
    var acc = 0
    var i = 0
    while i < len(xs) {
        acc += xs[i]
        i += 1
    }
    acc
}

pub pure fn sum(xs List[Float]) Float {
    var acc = 0.0
    var i = 0
    while i < len(xs) {
        acc += xs[i]
        i += 1
    }
    acc
}

pub record Box2D {
    rows Int
    cols Int
    vals List[Float]
}

pub pure fn tensor(data List[Float]) Box2D {
    Box2D { rows = 1, cols = len(data), vals = data }
}

pub pure fn tensor(rows Int, cols Int, data List[Float]) Box2D {
    Box2D { rows = rows, cols = cols, vals = data }
}

pub record Affine {
    scale Int
}

impl Affine {
    pub pure fn make(s Int) Affine { Affine { scale = s } }
    pub pure fn make(a Int, b Int) Affine { Affine { scale = a + b } }

    pub pure fn apply(self, x Int, bias Int = 1) Int {
        self.scale * x + bias
    }

    pub pure fn apply(self, x Float, bias Float = 0.5) Float {
        int_to_float(self.scale) * x + bias
    }
}

pub fn main() Int {
    assert abs(-12) == 12
    assert float_to_int(abs(-3.5) * 2.0) == 7
    assert min(9, 4) == 4
    assert max(9, 4) == 9
    assert float_to_int(min(1.5, 4.5) * 2.0) == 3
    assert float_to_int(max(1.5, 4.5) * 2.0) == 9
    assert clamp(50, 0, 10) == 10
    assert float_to_int(clamp(-2.5, 0.0, 5.0)) == 0
    assert sum([1, 2, 3, 4]) == 10
    assert float_to_int(sum([1.5, 2.5, 3.0])) == 7

    let t1 = tensor([1.0, 2.0, 3.0])
    let t2 = tensor(2, 2, [1.0, 2.0, 3.0, 4.0])
    assert t1.rows == 1 && t1.cols == 3
    assert t2.rows == 2 && t2.cols == 2

    let a1 = Affine.make(3)
    let a2 = Affine.make(2, 2)
    assert a1.apply(4) == 13
    assert a1.apply(4, bias=5) == 17
    assert float_to_int(a2.apply(2.0) * 2.0) == 17
    assert float_to_int(a2.apply(2.0, bias=1.5) * 2.0) == 19

    // Built-in polymorphic `print(...)` across Int, Float, Bool, and temporary concatenated Text
    print(123)
    print(3.5)
    print(true)
    print("hello " ++ "taut")
    77
}
"#;
    let prog = taut_syntax::parse(src).expect("parse overload + print test");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify overload + print failed: {:?}", rep.diagnostics);

    // Cranelift JIT + Perceus leak check (`live_objects == 0`)
    {
        let _guard = PERCEUS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        taut_rt::perceus::reset_stats();
        let jit = taut_codegen::JitProgram::compile(&prog).expect("JIT compile overload + print");
        let rv = jit.call_0("main").expect("JIT run overload + print");
        assert_eq!(rv, 77);
        let stats = taut_rt::perceus::snapshot_stats();
        assert_eq!(stats.live_objects, 0, "JIT overload + print leaked Perceus objects: {:?}", stats);
    }

    // LLVM AOT -O2 + stdout verification + Perceus leak check (`live_objects == 0`)
    let aot_bin = std::env::temp_dir().join(format!("taut_overload_print_aot_{}", std::process::id()));
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    let (_, run) = compile_and_run_for_test(&prog, &aot_bin, &opts).expect("AOT overload + print");
    let _ = fs::remove_file(&aot_bin);
    let aot_out = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success()
            && aot_out.contains("123\n")
            && aot_out.contains("3.5\n")
            && aot_out.contains("true\n")
            && aot_out.contains("hello taut\n")
            && aot_out.contains("main() => 77")
            && aot_out.contains("live_objects=0"),
        "AOT overload + print mismatch: status={:?} stdout={} stderr={}",
        run.status,
        aot_out,
        String::from_utf8_lossy(&run.stderr)
    );

    // Also verify zero conflict when user defines overloaded `print` (as in `std/os/io.taut`)
    let user_print_src = r#"
pub fn print(s Text) {
    discard sys_write_stdout("U:" ++ s ++ "\n")
}
pub fn print(n Int) {
    discard sys_write_stdout("I:" ++ byte_to_text(48 + n) ++ "\n")
}
pub fn main() Int {
    print("ok")
    print(9)
    0
}
"#;
    let up = taut_syntax::parse(user_print_src).expect("parse user print");
    let urep = taut_verify::check_program(&up);
    assert!(urep.ok, "user overloaded print failed verify: {:?}", urep.diagnostics);
    {
        let _guard = PERCEUS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        taut_rt::perceus::reset_stats();
        let ujit = taut_codegen::JitProgram::compile(&up).expect("JIT compile user print");
        assert_eq!(ujit.call_0("main").expect("JIT run user print"), 0);
        assert_eq!(taut_rt::perceus::snapshot_stats().live_objects, 0);
    }
    let ubin = std::env::temp_dir().join(format!("taut_user_print_aot_{}", std::process::id()));
    let mut uopts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    uopts.apply_verified_mir(&urep.mir);
    let (_, urun) = compile_and_run_for_test(&up, &ubin, &uopts).expect("AOT user print");
    let _ = fs::remove_file(&ubin);
    let uout = String::from_utf8_lossy(&urun.stdout);
    assert!(
        urun.status.success() && uout.contains("U:ok\n") && uout.contains("I:9\n"),
        "AOT user overloaded print mismatch: stdout={} stderr={}",
        uout,
        String::from_utf8_lossy(&urun.stderr)
    );
}


#[test]
fn variadic_functions_and_multiarg_print_jit_aot_parity() {
    let src = r#"
pub pure fn total(...xs Int) Int {
    var acc = 0
    for x in xs {
        acc = acc + x
    }
    acc
}

pub pure fn total_f(...xs Float) Float {
    var acc = 0.0
    for x in xs {
        acc = acc + x
    }
    acc
}

pub pure fn min_i(a Int, b Int) Int
    ensures result <= a && result <= b
{
    if a <= b { a } else { b }
}

pub pure fn min_i(first Int, ...rest Int) Int {
    var best = first
    for x in rest {
        if x < best { best = x }
    }
    best
}

pub pure fn join_words(sep Text, ...words Text) Text {
    var out = ""
    var i = 0
    while i < len(words) {
        if i > 0 { out = out ++ sep }
        out = out ++ words[i]
        i += 1
    }
    out
}

pub record Accum { base Int }
impl Accum {
    pub pure fn add_all(self, ...xs Int) Int {
        var acc = self.base
        for x in xs {
            acc = acc + x
        }
        acc
    }
}

pub fn main() Int / io {
    assert total() == 0
    assert total(10) == 10
    assert total(1, 2, 3, 4) == 10
    assert float_to_int(total_f(1.5, 2.5, 3.0)) == 7
    assert min_i(9, 3) == 3
    assert min_i(9, 3, 7, 1, 5) == 1
    assert join_words("-", "a", "b", "c") == "a-b-c"
    assert join_words("-") == ""
    let acc = Accum { base = 100 }
    assert acc.add_all() == 100
    assert acc.add_all(5, 6, 7) == 118

    print("sum =", total(1, 2, 3, 4), "ok =", true, "f =", 2.5)
    print("joined:", join_words("/", "std", "math"))
    88
}
"#;
    let prog = taut_syntax::parse(src).expect("parse variadic + multi-arg print test");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify variadic + multi-arg print failed: {:?}", rep.diagnostics);

    // 1. Cranelift JIT + Perceus leak check (`live_objects == 0` including packed Text/Int lists!)
    {
        let _guard = PERCEUS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        taut_rt::perceus::reset_stats();
        let jit = taut_codegen::JitProgram::compile(&prog).expect("JIT compile variadics");
        let rv = jit.call_0("main").expect("JIT run variadics");
        assert_eq!(rv, 88);
        let stats = taut_rt::perceus::snapshot_stats();
        assert_eq!(
            stats.live_objects, 0,
            "JIT variadics + multi-arg print leaked Perceus objects: {:?}",
            stats
        );
    }

    // 2. LLVM AOT -O2 + exact multi-arg stdout verification + Perceus leak check (`live_objects == 0`)
    let aot_bin = std::env::temp_dir().join(format!("taut_variadic_print_aot_{}", std::process::id()));
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    let (_, run) = compile_and_run_for_test(&prog, &aot_bin, &opts).expect("AOT variadics");
    let _ = fs::remove_file(&aot_bin);
    let aot_out = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success()
            && aot_out.contains("sum = 10 ok = true f = 2.5\n")
            && aot_out.contains("joined: std/math\n")
            && aot_out.contains("main() => 88")
            && aot_out.contains("live_objects=0"),
        "AOT variadic + multi-arg print mismatch: status={:?} stdout={} stderr={}",
        run.status,
        aot_out,
        String::from_utf8_lossy(&run.stderr)
    );
}


#[test]
fn implicit_discard_and_must_use_jit_aot_zero_leak_parity() {
    let src = r#"
@must_use("check error code")
pub alias Errno = Int

pub fn alloc_text(tag Text) Text {
    "heap-" ++ tag ++ "-value"
}

pub fn alloc_list(n Int) List[Int] {
    var xs List[Int] = []
    var i = 0
    while i < n {
        xs = push(xs, i * 10)
        i += 1
    }
    xs
}

pub fn fallible_heap(ok Bool) Result[Text, Text] {
    if ok {
        Ok("ok-" ++ "payload")
    } else {
        Err("err-" ++ "payload")
    }
}

pub fn get_errno(v Int) Errno { v }

pub fn unit_implicit_tail(tag Text) {
    alloc_text("mid-" ++ tag)
    alloc_list(4)
    discard fallible_heap(true)
    discard fallible_heap(false)
    discard get_errno(0)
    alloc_text("tail-" ++ tag)
}

pub fn unit_explicit_tail() Unit {
    alloc_list(3)
    alloc_text("explicit-unit-tail")
}

pub fn main() Int / io {
    unit_implicit_tail("a")
    unit_explicit_tail()
    alloc_text("stmt-drop")
    alloc_list(5)
    if true { alloc_text("one-armed-if") }
    if true { alloc_text("mixed-then") } else { 42 }
    if false { alloc_text("mixed-else") } else { 42 }
    let opt Option[Text] = Some("matched")
    match opt {
        Some(s) => alloc_text(s)
        None => 0
    }
    discard fallible_heap(true)
    discard fallible_heap(false)
    print("discard-ok")
    77
}
"#;
    let prog = taut_syntax::parse(src).expect("parse implicit discard parity test");
    let rep = taut_verify::check_program(&prog);
    assert!(
        rep.ok,
        "verify implicit discard parity test failed: {:?}",
        rep.diagnostics
    );

    // 1. Cranelift JIT + Perceus leak check (`live_objects == 0` when dropping heap Text/List/Result!)
    {
        let _guard = PERCEUS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        taut_rt::perceus::reset_stats();
        let jit = taut_codegen::JitProgram::compile(&prog).expect("JIT compile implicit discard");
        let rv = jit.call_0("main").expect("JIT run implicit discard");
        assert_eq!(rv, 77);
        let stats = taut_rt::perceus::snapshot_stats();
        assert_eq!(
            stats.live_objects, 0,
            "JIT implicit discard leaked Perceus objects: {:?}",
            stats
        );
    }

    // 2. LLVM AOT -O2 + exact stdout + Perceus leak check (`live_objects == 0`)
    let aot_bin = std::env::temp_dir().join(format!(
        "taut_implicit_discard_aot_{}",
        std::process::id()
    ));
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    let (_, run) = compile_and_run_for_test(&prog, &aot_bin, &opts).expect("AOT implicit discard");
    let _ = fs::remove_file(&aot_bin);
    let aot_out = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success()
            && aot_out.contains("discard-ok\n")
            && aot_out.contains("main() => 77")
            && aot_out.contains("live_objects=0"),
        "AOT implicit discard mismatch: status={:?} stdout={} stderr={}",
        run.status,
        aot_out,
        String::from_utf8_lossy(&run.stderr)
    );
}


#[test]
fn bounded_channel_backpressure_and_try_send_jit_aot_parity() {
    let src = r#"
pub fn main() Int {
    let ch = chan_bounded[Int](2)
    assert chan_try_send(ch, 10)
    assert chan_try_send(ch, 20)
    assert !chan_try_send(ch, 999)

    let prod = thread_spawn(|| {
        assert chan_send(ch, 30)
        assert chan_send(ch, 40)
        discard chan_close(ch)
        1
    })

    var sum = 0
    var active = true
    while active {
        match chan_recv(ch) {
            Some(v) => { sum = sum + v }
            None => { active = false }
        }
    }
    discard thread_join(prod)
    assert !chan_try_send(ch, 1)

    let tch = chan_bounded[Text](1)
    assert chan_try_send(tch, "one")
    assert !chan_try_send(tch, "overflow_rejected")
    match chan_try_recv(tch) {
        Some(s) => { assert s == "one" }
        None => { assert false }
    }
    assert chan_try_send(tch, "two")
    discard chan_close(tch)
    match chan_recv(tch) {
        Some(s) => { assert s == "two" }
        None => { assert false }
    }
    sum
}
"#;
    let prog = parse(src).expect("parse bounded channel test");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    // 1. Cranelift JIT
    let jit = taut_codegen::JitProgram::compile(&prog).expect("JIT compile bounded channel");
    assert_eq!(jit.call_0("main").expect("JIT main"), 100);

    // 2. LLVM AOT -O2 + zero leaks
    let aot_bin = std::env::temp_dir().join(format!(
        "taut_bounded_chan_aot_{}",
        std::process::id()
    ));
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    let (_, run) = compile_and_run_for_test(&prog, &aot_bin, &opts).expect("AOT bounded channel");
    let _ = fs::remove_file(&aot_bin);
    let aot_out = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success()
            && aot_out.contains("main() => 100")
            && aot_out.contains("live_objects=0"),
        "AOT bounded channel parity failed: status={:?} stdout={} stderr={}",
        run.status,
        aot_out,
        String::from_utf8_lossy(&run.stderr)
    );
}


#[test]
fn fast_whole_build_cache_skips_ir_codegen_and_invalidates_on_edit() {
    let pid = std::process::id();
    let cache_dir = std::env::temp_dir().join(format!("taut_fastbin_cache_{}", pid));
    let _ = fs::remove_dir_all(&cache_dir);
    let bin1 = std::env::temp_dir().join(format!("taut_fastbin_out1_{}", pid));
    let bin2 = std::env::temp_dir().join(format!("taut_fastbin_out2_{}", pid));
    let bin3 = std::env::temp_dir().join(format!("taut_fastbin_out3_{}", pid));

    let src1 = r#"
pub pure fn compute(n Int where self >= 0 && self <= 1000) Int {
    let xs = [n, n * 2, 7]
    xs[0] + xs[1] + xs[2]
}
pub fn main() Int {
    compute(11)
}
"#;
    let src2 = src1.replace("compute(11)", "compute(20)");
    let p1 = parse(src1).unwrap();
    let p2 = parse(&src2).unwrap();
    let rep1 = taut_verify::check_program(&p1);
    let rep2 = taut_verify::check_program(&p2);
    assert!(rep1.ok && rep2.ok);

    let mut opts1 = BuildOptions {
        opt_level: "O2".into(),
        build_cache_dir: Some(cache_dir.clone()),
        ..Default::default()
    };
    opts1.apply_verified_mir(&rep1.mir);

    // 1. Cold build populates fastbin_v1_*.out
    let a1 = compile_with_options(&p1, &bin1, &opts1).expect("cold build");
    let run1 = Command::new(&bin1).output().expect("run cold binary");
    let out1 = String::from_utf8_lossy(&run1.stdout);
    assert!(
        run1.status.success() && out1.contains("main() => 40") && out1.contains("live_objects=0"),
        "cold build run1 failed: status={:?} stdout={:?} stderr={:?} art={:?}",
        run1.status,
        out1,
        String::from_utf8_lossy(&run1.stderr),
        a1
    );

    let cache_disabled = std::env::var_os("TAUT_NO_CACHE").is_some()
        || std::env::var_os("TAUT_NO_DISK_CACHE").is_some();

    // 2. Unchanged rebuild hits fastbin_v1 directly (0 objects compiled, skips IR + clang + ld!)
    let a2 = compile_with_options(&p1, &bin2, &opts1).expect("fastbin hit build");
    let run2 = Command::new(&bin2).output().expect("run fastbin binary");
    let out2 = String::from_utf8_lossy(&run2.stdout);
    assert!(run2.status.success() && out2.contains("main() => 40") && out2.contains("live_objects=0"));
    if !cache_disabled {
        assert_eq!(a2.compiled_objects, 0, "fastbin hit must compile 0 objects: {:?}", a2);
        assert!(a2.cached_objects >= 1, "fastbin hit must report cached objects: {:?}", a2);
        assert_eq!(a2.llvm_ir_bytes, a1.llvm_ir_bytes);
        let has_fastbin = fs::read_dir(&cache_dir)
            .unwrap()
            .flatten()
            .any(|e| e.file_name().to_string_lossy().starts_with("fastbin_v1_"));
        assert!(has_fastbin, "expected fastbin_v1_* artifact in build cache dir");
    }

    // 3. Edited source MUST invalidate fastbin_v1 and produce new result (20*3+7 = 67)
    let mut opts2 = BuildOptions {
        opt_level: "O2".into(),
        build_cache_dir: Some(cache_dir.clone()),
        ..Default::default()
    };
    opts2.apply_verified_mir(&rep2.mir);
    let _a3 = compile_with_options(&p2, &bin3, &opts2).expect("edited build");
    let run3 = Command::new(&bin3).output().expect("run edited binary");
    let out3 = String::from_utf8_lossy(&run3.stdout);
    assert!(run3.status.success() && out3.contains("main() => 67") && out3.contains("live_objects=0"));

    let _ = fs::remove_file(&bin1);
    let _ = fs::remove_file(&bin2);
    let _ = fs::remove_file(&bin3);
    let _ = fs::remove_dir_all(&cache_dir);
}


#[test]
fn overflow_rc_bitmap_record_cow_and_drop_zero_leak_jit_aot_parity() {
    // 70-field record with RC fields at slots 0, 63, 64, and 69!
    // Exercises overflow RC bitmap allocation, COW clone (`let b = a; a.overflow_rc = ...`),
    // field overwrite (`taut_rc_set_field` on slot >= 64), and deterministic zero-leak drop (`live=0`).
    let mut fields_decl = String::new();
    let mut fields_init = String::new();
    fields_decl.push_str("    head_rc Text\n");
    fields_init.push_str("        head_rc = \"head_\" ++ \"0\",\n");
    for i in 1..63 {
        fields_decl.push_str(&format!("    f{} Int\n", i));
        fields_init.push_str(&format!("        f{} = {},\n", i, i));
    }
    fields_decl.push_str("    edge_rc Text\n");
    fields_init.push_str("        edge_rc = \"edge_\" ++ \"63\",\n");
    fields_decl.push_str("    overflow_rc Text\n");
    fields_init.push_str("        overflow_rc = \"orig_\" ++ \"64\",\n");
    for i in 65..69 {
        fields_decl.push_str(&format!("    s{} Int\n", i));
        fields_init.push_str(&format!("        s{} = {},\n", i, i));
    }
    fields_decl.push_str("    tail_rc List[Int]\n");
    fields_init.push_str("        tail_rc = [1, 2, 3]\n");

    let src = format!(
        r#"
pub record WideDoc {{
{decl}}}

pub fn main() Int {{
    var a = WideDoc {{
{init}    }}
    let b = a
    a.overflow_rc = "mutated_" ++ "64"
    a.tail_rc = [10, 20, 30, 40]
    let ok_orig = if b.overflow_rc == "orig_64" && len(b.tail_rc) == 3 {{ 1 }} else {{ 0 }}
    let ok_mut = if a.overflow_rc == "mutated_64" && len(a.tail_rc) == 4 && a.head_rc == "head_0" && a.edge_rc == "edge_63" {{ 1 }} else {{ 0 }}
    ok_orig * 100 + ok_mut * 10 + a.s68 - a.f62
}}
"#,
        decl = fields_decl,
        init = fields_init
    );

    let prog = parse(&src).expect("parse wide overflow record");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "wide overflow record verify failed: {:?}", rep.diagnostics);

    // 1. JIT execution + zero-leak + COW check
    {
        let _guard = PERCEUS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        taut_rt::perceus::reset_stats();
        let jit = taut_codegen::JitProgram::compile(&prog).expect("JIT wide overflow record");
        let jit_val = jit.call_0("main").expect("JIT main wide overflow record");
        let stats_after = taut_rt::perceus::snapshot_stats();
        assert_eq!(jit_val, 116, "JIT expected 100 + 10 + 68 - 62 = 116");
        assert!(
            stats_after.cow_clones > 0,
            "expected COW clone on shared 70-field overflow record (after={})",
            stats_after.cow_clones
        );
        assert_eq!(
            stats_after.live_objects, 0,
            "JIT overflow RC bitmap leaked {} objects!",
            stats_after.live_objects
        );
    }

    // 2. LLVM AOT execution + zero-leak check
    let aot_bin = std::env::temp_dir().join(format!(
        "taut_overflow_rc_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    let (_, run) = compile_and_run_for_test(&prog, &aot_bin, &opts).expect("AOT wide overflow record");
    let _ = fs::remove_file(&aot_bin);
    let aot_out = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success()
            && aot_out.contains("main() => 116")
            && aot_out.contains("live_objects=0"),
        "AOT overflow RC bitmap failed: status={:?} stdout={} stderr={}",
        run.status,
        aot_out,
        String::from_utf8_lossy(&run.stderr)
    );
}


#[test]
fn llvm_aot_stack_cstruct_sroa_and_flat_pod_64b_aligned_cow_realloc() {
    let src = r#"
import std.ffi

@ffi.packed
pub record PktHdr {
    ctrl UInt16
    seq  UInt32
    len  UInt16
}

pub record Order {
    id    Int
    price Int
    qty   Int
    side  Int
}

pub fn run_pkt(n Int) Int {
    var h = PktHdr { ctrl = 0, seq = 0, len = 0 }
    var acc = 0
    var i = 0
    while i < n {
        h.ctrl = ((i & 255).as!(UInt16))
        h.seq = ((i * 3).as!(UInt32))
        h.len = (((i + 7) & 65535).as!(UInt16))
        acc = acc + (h.ctrl.as!(Int)) + (h.seq.as!(Int)) + (h.len.as!(Int))
        i += 1
    }
    acc
}

pub fn run_pod_vec(n Int) Int {
    var xs List[Order] = []
    var i = 0
    while i < n {
        xs = push(xs, Order { id = i, price = i * 2 + 1, qty = (i & 7) + 1, side = i & 1 })
        i += 1
    }
    // Share `xs` to exercise tag-21 64B-padded COW clone + in-place mutation isolation
    let snap = xs
    xs[10] = Order { id = 999, price = 1000, qty = 2, side = 1 }
    var sum = 0
    var j = 0
    while j < len(xs) {
        sum += xs[j].price
        j += 1
    }
    sum - snap[10].price
}

pub fn main() Int {
    let a = run_pkt(100)
    let b = run_pod_vec(1024)
    a + b
}
"#;
    let prog = parse(src).expect("parse stack cstruct + flat pod 64B test");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    let mut opts = BuildOptions {
        opt_level: "O3".into(),
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    let ir = emit_llvm_ir_with_build_options(&prog, &opts).expect("emit LLVM IR");
    let pkt_start = ir.find("define ").and_then(|_| ir.find("@taut_fn_run_pkt("));
    assert!(pkt_start.is_some(), "expected @taut_fn_run_pkt in LLVM IR");
    let pkt_ir = &ir[pkt_start.unwrap()..];
    let pkt_end = pkt_ir.find("\n}\n").unwrap_or(pkt_ir.len());
    let pkt_body = &pkt_ir[..pkt_end];
    assert!(
        !pkt_body.contains("@taut_cstruct_alloc") && !pkt_body.contains("@__tn_rc_ensure_unique"),
        "expected non-escaping @ffi.packed PktHdr to be stack-promoted without heap alloc or COW checks:\n{}",
        pkt_body
    );

    let aot_bin = std::env::temp_dir().join(format!(
        "taut_pr101_cstruct_pod_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let (_, run) = compile_and_run_for_test(&prog, &aot_bin, &opts).expect("AOT compile+run");
    let _ = fs::remove_file(&aot_bin);
    let out = String::from_utf8_lossy(&run.stdout);
    // Expected:
    // run_pkt(100): sum_{i=0..99} (i + 3*i + i + 7) = 5*4950 + 700 = 25450
    // run_pod_vec(1024): sum_{i=0..1023} (2i+1) = 1024^2 = 1048576;
    //   xs[10].price changed from 21 -> 1000 (+979), then - snap[10].price (21) => 1048576 + 979 - 21 = 1049534
    // total = 25450 + 1049534 = 1074984
    assert!(
        run.status.success()
            && out.contains("main() => 1074984")
            && out.contains("live_objects=0"),
        "stack cstruct + 64B flat pod test failed: status={:?} stdout={} stderr={}",
        run.status,
        out,
        String::from_utf8_lossy(&run.stderr)
    );
}


#[test]
fn llvm_aot_flat_pod_push_loop_register_cache_and_simd_fma() {
    let src = r#"
pub record Pair {
    a Int
    b Int
}

pub fn push_zero_iters() Int {
    var xs List[Pair] = []
    var i = 0
    while i < 0 {
        xs = push(xs, Pair { a = i, b = i + 1 })
        i += 1
    }
    len(xs)
}

pub fn push_multi_grow(n Int) Int {
    var xs List[Pair] = [Pair { a = 10, b = 20 }]
    var i = 0
    while i < n {
        if (i & 1) == 0 {
            xs = push(xs, Pair { a = i, b = i * 3 + 1 })
        }
        i += 1
    }
    var sum = len(xs) * 1000
    var j = 0
    while j < len(xs) {
        let p = xs[j]
        sum += p.a + p.b
        j += 1
    }
    sum
}

pub fn push_with_cond_read(n Int) Int {
    var xs List[Pair] = []
    while len(xs) < n {
        let k = len(xs)
        xs = push(xs, Pair { a = k, b = k + 2 })
    }
    var sum = 0
    var j = 0
    while j < len(xs) {
        sum += xs[j].a + xs[j].b
        j += 1
    }
    sum
}

pub fn simd_dot_check() Int {
    let a = simd_f64x4_new(1.5, 2.5, 3.5, 4.5)
    let b = simd_f64x4_new(2.0, 4.0, 6.0, 8.0)
    let d = simd_f64x4_dot(a, b)
    (d * 10.0).as!(Int)
}

pub fn main() Int {
    push_zero_iters() + push_multi_grow(200) + push_with_cond_read(20) + simd_dot_check()
}
"#;
    let prog = parse(src).expect("parse flat pod register cache + simd fma test");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    let mut opts = BuildOptions {
        opt_level: "O3".into(),
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    let ir = emit_llvm_ir_with_build_options(&prog, &opts).expect("emit LLVM IR");

    let grow_start = ir.find("@taut_fn_push_multi_grow(").expect("push_multi_grow IR");
    let grow_body = &ir[grow_start..grow_start + ir[grow_start..].find("\n}\n").unwrap()];
    assert!(
        grow_body.contains("%fpod_len_") && grow_body.contains("%fpod_cap_"),
        "expected loop-level (len, cap) register cache in push_multi_grow:\n{}",
        grow_body
    );

    let read_start = ir.find("@taut_fn_push_with_cond_read(").expect("push_with_cond_read IR");
    let read_body = &ir[read_start..read_start + ir[read_start..].find("\n}\n").unwrap()];
    assert!(
        !read_body.contains("%fpod_len_"),
        "must NOT cache len across loop when cond/body reads len(xs):\n{}",
        read_body
    );

    let dot_start = ir.find("@taut_fn_simd_dot_check(").expect("simd_dot_check IR");
    let dot_body = &ir[dot_start..dot_start + ir[dot_start..].find("\n}\n").unwrap()];
    assert!(
        dot_body.contains("@llvm.fma.v2f64"),
        "expected FMA intrinsic @llvm.fma.v2f64 in simd_dot_check:\n{}",
        dot_body
    );

    let aot_bin = std::env::temp_dir().join(format!(
        "taut_a2_fpod_cache_fma_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let (_, run) = compile_and_run_for_test(&prog, &aot_bin, &opts).expect("AOT compile+run");
    let _ = fs::remove_file(&aot_bin);
    let out = String::from_utf8_lossy(&run.stdout);
    // Expected:
    // push_zero_iters() = 0
    // push_multi_grow(200): 1 initial (10+20=30) + 100 even i in {0,2,...,198}:
    //   len = 101 => len*1000 = 101000
    //   sum_{k=0..99} (2k + 6k + 1) = 8*(99*100/2) + 100 = 39600 + 100 = 39700
    //   total = 101000 + 30 + 39700 = 140730
    // push_with_cond_read(20): sum_{k=0..19} (2k + 2) = 2*190 + 40 = 420
    // simd_dot_check(): (1.5*2 + 2.5*4 + 3.5*6 + 4.5*8)*10 = (3+10+21+36)*10 = 700
    // grand total = 0 + 140730 + 420 + 700 = 141850
    assert!(
        run.status.success()
            && out.contains("main() => 141850")
            && out.contains("cow_clones=0")
            && out.contains("live_objects=0"),
        "flat pod register cache + simd fma test failed: status={:?} stdout={} stderr={}",
        run.status,
        out,
        String::from_utf8_lossy(&run.stderr)
    );
}


#[test]
fn perceus_match_binding_uaf_fix_structural_eq_if_let_and_bulk_bytes_jit_and_aot() {
    let src = r#"
record Boxed {
    key Option[Text]
}

impl Boxed {
    pub pure fn take_match(inout self) Text {
        match self.key {
            Some(k) if len(k) < 3 => "short"
            Some(k) => {
                self.key = None
                "got:" ++ k
            }
            None => "none"
        }
    }

    pub pure fn take_if_let(inout self) Text {
        if let Some(k) = self.key {
            self.key = None
            "iflet:" ++ k
        } else {
            "none"
        }
    }
}

comptime fn ct_eval() Int {
    var xs = list_filled(4, 10)
    xs = list_pop_shrink(xs)
    var b = bytes_push_text(bytes_new(0), "hi")
    b = bytes_append(b, text_to_bytes("!"))
    len(xs) * 10 + bytes_len(b)
}

const CT_CHECK Int = comptime { ct_eval() }

pub fn main() Int {
    // 1. Perceus match binding retention across scrutinee mutation + guard fail
    var b1 = Boxed { key = Some("hello_world_" ++ "12345") }
    let r1 = b1.take_match()
    var b2 = Boxed { key = Some("abc_" ++ "xyz") }
    let r2 = b2.take_if_let()
    var opt Option[Text] = Some("local_" ++ "payload")
    let r3 = match opt {
        Some(s) => { opt = None; "loc:" ++ s }
        None => "none"
    }

    // 2. while let desugaring
    var st = [10, 20, 30]
    var sum = 0
    while let Some(v) = (if len(st) > 0 { let top = st[len(st) - 1]; st = list_pop_shrink(st); Some(top) } else { None }) {
        sum += v
    }

    // 3. Structural == / != / .display() / .hash() on Tuple, Option, List, Result, Bytes
    let t1 = (1, "hi", Some([2, 3]))
    let t2 = (1, "hi", Some([2, 3]))
    let t3 = (1, "hi", Some([2, 4]))
    let ok1 Result[Int, Text] = Ok(42)
    let ok2 Result[Int, Text] = Ok(42)
    let err1 Result[Int, Text] = Err("bad")
    let d_tup = t1.display()
    let d_res = ok1.display()

    // 4. Bulk bytes_append & bytes_push_text with COW & self-append
    var buf = bytes_new(4)
    buf = bytes_push_text(buf, "hello")
    let snap = buf
    buf = bytes_push_text(buf, ", ")
    buf = bytes_append(buf, text_to_bytes("world!"))
    var dbl = text_to_bytes("ab")
    dbl = bytes_append(dbl, dbl)

    if r1 != "got:hello_world_12345" { return 1 }
    if r2 != "iflet:abc_xyz" { return 2 }
    if r3 != "loc:local_payload" { return 3 }
    if b1.key != None { return 4 }
    if opt != None { return 5 }
    if sum != 60 { return 6 }
    if !((1, 2) == (1, 2)) { return 7 }
    if !((1, 2) != (1, 3)) { return 8 }
    if !(t1 == t2) { return 9 }
    if !(t1 != t3) { return 10 }
    if t1.hash() != t2.hash() { return 11 }
    if !(ok1 == ok2) { return 12 }
    if !(ok1 != err1) { return 13 }
    if d_tup != "(1, hi, Some([2, 3]))" { return 14 }
    if d_res != "Ok(42)" { return 15 }
    if bytes_to_text(buf) != "hello, world!" { return 16 }
    if bytes_to_text(snap) != "hello" { return 17 }
    if bytes_to_text(dbl) != "abab" { return 18 }
    if !(text_to_bytes("xyz") == text_to_bytes("xyz")) { return 19 }
    if !(text_to_bytes("xyz") != text_to_bytes("xyw")) { return 20 }
    if CT_CHECK != 33 { return 21 }
    42
}
"#;
    let prog = taut_syntax::parse(src).expect("parse");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    // 1. Cranelift JIT execution + Perceus zero-leak verification
    {
        let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_codegen::perceus::reset_stats();
        let jit = taut_codegen::JitProgram::compile(&prog).expect("JIT compile");
        let ret = jit.call_0("main").expect("JIT main");
        let stats = taut_codegen::perceus::snapshot_stats();
        assert_eq!(ret, 42, "JIT returned wrong value");
        assert_eq!(stats.live_objects, 0, "JIT leaked objects: {:?}", stats);
    }

    // 2. LLVM AOT execution + Perceus zero-leak verification
    let opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    let aot_bin = std::env::temp_dir().join(format!(
        "taut_r3a_completeness_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let (_, run) = compile_and_run_for_test(&prog, &aot_bin, &opts).expect("AOT compile+run");
    let _ = fs::remove_file(&aot_bin);
    let out = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success() && out.contains("main() => 42") && out.contains("live_objects=0"),
        "AOT completeness test failed: status={:?} stdout={} stderr={}",
        run.status,
        out,
        String::from_utf8_lossy(&run.stderr)
    );
}


#[test]
fn round4_fstring_specs_record_spread_let_else_coalesce_builtin_ops_and_list_rt() {
    // 1. Negative parse checks: invalid format spec, trailing tokens in f-string, non-diverging let-else.
    assert!(
        taut_syntax::parse(r#"pub fn main() Int { let s = f"{3.14:.2z}"; 0 }"#).is_err(),
        "invalid f-string format spec must fail parse"
    );
    assert!(
        taut_syntax::parse(r#"pub fn main() Int { let s = f"{1 + 2 3}"; 0 }"#).is_err(),
        "trailing token in f-string interpolation must fail parse"
    );
    assert!(
        taut_syntax::parse(r#"pub fn main() Int { let s = f"{1:}"; 0 }"#).is_err(),
        "empty f-string format spec must fail parse"
    );
    assert!(
        taut_syntax::parse(r#"pub fn main() Int { let Some(x) = Some(1) else { 42 }; x }"#).is_err(),
        "non-diverging let-else block must fail parse"
    );

    // 2. Negative verify checks: wrong base type on record spread, refined record violation, immutable list push.
    {
        let bad_spread = taut_syntax::parse(
            r#"
record P { x Int, y Int }
pub fn main() Int {
    let p = P { ..42, x = 1, y = 2 }
    p.x
}
"#,
        )
        .expect("parse bad_spread");
        let rep = taut_verify::check_program(&bad_spread);
        assert!(
            !rep.ok && rep.diagnostics.iter().any(|d| d.code == "E0205"),
            "wrong base type in record spread must fail with E0205: {:?}",
            rep.diagnostics
        );
    }
    {
        let bad_inv = taut_syntax::parse(
            r#"
record Pos { x Int, y Int where x >= 0 && y >= 0 }
pub fn main() Int {
    let p = Pos { x = 3, y = 4 }
    let q = Pos { ..p, x = -1 }
    q.x
}
"#,
        )
        .expect("parse bad_inv");
        let rep = taut_verify::check_program(&bad_inv);
        assert!(
            !rep.ok,
            "record spread violating `where` invariant must fail closed"
        );
    }
    {
        let bad_mut = taut_syntax::parse(
            r#"
pub fn main() Int {
    let xs List[Int] = [1, 2]
    xs.push(3)
    xs.len()
}
"#,
        )
        .expect("parse bad_mut");
        let rep = taut_verify::check_program(&bad_mut);
        assert!(
            !rep.ok,
            "calling built-in `.push()` on immutable `let` List must fail verification"
        );
    }

    // 3. Full positive runtime test across Cranelift JIT & LLVM AOT (ZERO imports!)
    let src = r#"
record Point {
    x Int
    y Int
    z Int
}

record User {
    name Text
    tags List[Text]
    age Int
}

impl User {
    pub fn birthday(inout self) {
        self = User { ..self, age = self.age + 1 }
    }
}

record Pair[A, B] {
    first A
    second B
}

enum Entry {
    Val(Int, Text)
    Empty
}

fn next_point(inout calls Int) Point {
    calls += 1
    Point { x = 10, y = 20, z = 30 }
}

fn lazy_fallback(inout hits Int) Int {
    hits += 1
    777
}

fn extract_or_default(opt Option[Int]) Int {
    let Some(v) = opt else { return -1 }
    v * 2
}

fn extract_entry(e Entry) Text {
    let Val(id, label) = e else { return "empty" }
    f"{label}#{id:03d}"
}

fn sum_until_none(opts List[Option[Int]]) Int {
    var total = 0
    for o in opts {
        let Some(v) = o else { continue }
        total += v
    }
    total
}

fn mut_let_else(opt Option[Int]) Int {
    var Some(x) = opt else { return 0 }
    x += 5
    x
}

comptime {
    let _ct_f = f"{3.14159:.2f}"
    let _ct_h = f"{255:04x}"
}

pub fn main() Int {
    // A1: f-string format specs
    if f"{3.14159:.2f}" != "3.14" { return 1 }
    if f"{3.146:.2}" != "3.15" { return 2 }
    if f"{9.999:.2f}" != "10.00" { return 3 }
    if f"{-0.001:.2f}" != "0.00" { return 4 }
    if f"{-1.25:.1f}" != "-1.3" { return 5 }
    if f"{42:.1f}" != "42.0" { return 6 }
    let f32v Float32 = 1.5f32
    if f"{f32v:.2f}" != "1.50" { return 7 }
    if f"{255:04x}" != "00ff" { return 8 }
    if f"{255:X}" != "FF" { return 9 }
    if f"{5:04b}" != "0101" { return 10 }
    if f"{8:o}" != "10" { return 11 }
    if f"{7:04d}" != "0007" { return 12 }
    if f"{-5:04d}" != "-005" { return 13 }

    // A2: Record update spread (start & end, RC fields, inout self, single eval, generic)
    let p0 = Point { x = 1, y = 2, z = 3 }
    let p1 = Point { ..p0, y = 20 }
    let p2 = Point { z = 99, ..p1 }
    if p1.x != 1 || p1.y != 20 || p1.z != 3 { return 14 }
    if p2.x != 1 || p2.y != 20 || p2.z != 99 { return 15 }

    var calls = 0
    let p3 = Point { ..next_point(calls), y = 7 }
    if calls != 1 || p3.x != 10 || p3.y != 7 || p3.z != 30 { return 16 }

    var u1 = User { name = "ada", tags = ["math", "code"], age = 30 }
    let u2 = User { ..u1, age = 35 }
    u1.birthday()
    if u1.age != 31 || u2.age != 35 || u1.name != "ada" || u2.name != "ada" { return 17 }
    if len(u2.tags) != 2 || u2.tags[1] != "code" { return 18 }

    let gp1 = Pair { first = 7, second = "old" }
    let gp2 = Pair { ..gp1, second = "new" }
    if gp2.first != 7 || gp2.second != "new" { return 19 }

    // A3: `??` null-coalescing (right-assoc, lazy short-circuit, RC payload) & `let ... else`
    var hits = 0
    let c1 = Some(42) ?? lazy_fallback(hits)
    let c2 = None ?? Some(11) ?? lazy_fallback(hits)
    let c3 = None ?? None ?? lazy_fallback(hits)
    if c1 != 42 || c2 != 11 || c3 != 777 || hits != 1 { return 20 }

    let sopt Option[Text] = Some("hi")
    let nopt Option[Text] = None
    if (sopt ?? "def") != "hi" { return 21 }
    if (nopt ?? "def") != "def" { return 22 }

    if extract_or_default(Some(21)) != 42 { return 23 }
    if extract_or_default(None) != -1 { return 24 }
    if extract_entry(Val(7, "tok")) != "tok#007" { return 25 }
    if extract_entry(Empty) != "empty" { return 26 }
    if sum_until_none([Some(3), None, Some(4), None, Some(5)]) != 12 { return 27 }
    if mut_let_else(Some(10)) != 15 || mut_let_else(None) != 0 { return 28 }

    // A4: Built-in core container methods WITHOUT `import std.core as ops`!
    var nums List[Int] = []
    if !nums.is_empty() || nums.len() != 0 { return 29 }
    nums.push(10)
    nums.push(20)
    nums.extend([30, 40])
    if nums.len() != 4 || nums.is_empty() { return 30 }
    if nums.pop() != Some(40) || nums.len() != 3 { return 31 }
    nums.clear()
    if !nums.is_empty() || nums.len() != 0 { return 32 }

    // RC list push/extend/pop/clear + capacity reuse
    var words List[Text] = ["a"]
    words.push("b")
    let wsnap = words
    words.extend(["c", "d"])
    if words.len() != 4 || wsnap.len() != 2 { return 33 }
    if words.pop() != Some("d") { return 34 }
    words = list_extend(words, words)
    if words.len() != 6 || words[0] != "a" || words[5] != "c" { return 35 }
    words.clear()
    if !words.is_empty() { return 36 }
    // Capacity reuse after clear
    var reuse_buf List[Int] = []
    for i in 0..32 {
        reuse_buf.push(i)
    }
    reuse_buf.clear()
    for i in 0..32 {
        reuse_buf.push(i * 2)
    }
    if reuse_buf.len() != 32 || reuse_buf[31] != 62 { return 37 }

    // Flat List[Float32] extend + clear
    var fs List[Float32] = [1.0f32, 2.0f32]
    fs.extend([3.0f32, 4.0f32])
    if fs.len() != 4 || fs[3] != 4.0f32 { return 38 }
    fs.clear()
    fs.push(9.5f32)
    if fs.len() != 1 || fs[0] != 9.5f32 { return 39 }

    // Built-in Option & Result methods without std.core.ops
    let o1 Option[Int] = Some(9)
    let o2 Option[Int] = None
    if !o1.is_some() || o1.is_none() || o1.unwrap_or(0) != 9 { return 40 }
    if o2.is_some() || !o2.is_none() || o2.unwrap_or(5) != 5 { return 41 }
    let r1 Result[Text, Text] = Ok("ok")
    let r2 Result[Text, Text] = Err("no")
    if !r1.is_ok() || r1.is_err() || r1.unwrap_or("x") != "ok" { return 42 }
    if r2.is_ok() || !r2.is_err() || r2.unwrap_or("x") != "x" { return 43 }

    100
}
"#;
    let prog = taut_syntax::parse(src).expect("parse positive");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    // 1. Cranelift JIT + Perceus zero-leak verification
    {
        let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_codegen::perceus::reset_stats();
        let jit = taut_codegen::JitProgram::compile(&prog).expect("JIT compile");
        let ret = jit.call_0("main").expect("JIT main");
        let stats = taut_codegen::perceus::snapshot_stats();
        assert_eq!(ret, 100, "JIT returned wrong code {}", ret);
        assert_eq!(stats.live_objects, 0, "JIT leaked objects: {:?}", stats);
    }

    // 2. LLVM AOT + Perceus zero-leak verification
    let opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    let aot_bin = std::env::temp_dir().join(format!(
        "taut_r4a_completeness_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let (_, run) = compile_and_run_for_test(&prog, &aot_bin, &opts).expect("AOT compile+run");
    let _ = fs::remove_file(&aot_bin);
    let out = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success() && out.contains("main() => 100") && out.contains("live_objects=0"),
        "AOT round4 test failed: status={:?} stdout={} stderr={}",
        run.status,
        out,
        String::from_utf8_lossy(&run.stderr)
    );
}


#[test]
fn round5_byte_lits_record_shorthand_bytes_ops_and_slicing_parity_zero_leaks() {
    // 0. Negative parse controls for byte literals & record shorthand
    for bad in [
        "pub pure fn f() Int { b'' }",
        "pub pure fn f() Int { b'ab' }",
        "pub pure fn f() Int { b'\\z' }",
        "pub pure fn f() Int { b'\\xGG' }",
        "pub record P { x Int }\npub pure fn f(x Int) P { P { x: 1 } }",
    ] {
        assert!(
            taut_syntax::parse(bad).is_err(),
            "expected parse error for `{}`",
            bad
        );
    }

    let src = r#"
pub record Point {
    x Int where self >= 0
    y Int
    label Text
}

pub pure fn make_point(x Int where self >= 0, y Int, label Text) Point {
    Point { x, y, label }
}

pub pure fn bump_point(p Point, x Int where self >= 0) Point {
    Point { ..p, x }
}

pub pure fn classify_byte(c Int) Int {
    match c {
        b'0' => 0
        b'\r' => 1
        b'\n' => 2
        b'"' => 3
        b'\'' => 4
        b'\\' => 5
        b'\xFF' => 6
        _ => if c >= b'A' && c <= b'Z' { 10 } else { 99 }
    }
}

pub fn main() Int {
    // 1. Byte literals across Int, UInt8, match, and f-string interpolation
    assert b'A' == 65
    assert b'\r' == 13
    assert b'\n' == 10
    assert b'\t' == 9
    assert b'\0' == 0
    assert b'\\' == 92
    assert b'\'' == 39
    assert b'"' == 34
    assert b'\xFF' == 255
    assert classify_byte(b'0') == 0
    assert classify_byte(b'\r') == 1
    assert classify_byte(b'\n') == 2
    assert classify_byte(b'"') == 3
    assert classify_byte(b'\'') == 4
    assert classify_byte(b'\\') == 5
    assert classify_byte(b'\xFF') == 6
    assert classify_byte(b'M') == 10
    assert f"eq={b'A' == b'A'} quote={b'"' == 34}" == "eq=true quote=true"

    // 2. Record field shorthand (`Point { x, y, label }` & `Point { ..p, x }`)
    let p1 = make_point(3, 7, "ok")
    assert p1.x == 3
    assert p1.y == 7
    assert p1.label == "ok"
    let p2 = bump_point(p1, 11)
    assert p2.x == 11
    assert p2.y == 7
    assert p2.label == "ok"

    // 3. Bytes indexing (`b[i]`, `b[i] = v`, compound `b[i] ^= 32`), `len(b)`, and zero-import Bytes methods
    var buf = bytes_new(4)
    assert buf.is_empty()
    assert buf.len() == 0
    buf.push(b'h')
    buf.push(b'i')
    buf.push_text(" there")
    assert len(buf) == 8
    assert buf.len() == 8
    assert buf[0] == b'h'
    assert buf[1] == b'i'
    buf[0] = b'H'
    assert buf.to_text() == "Hi there"

    // Shared COW safety on b[i] = v & bytes_append_range & bytes_clear
    let snap = buf
    buf[0] = b'X'
    assert snap[0] == b'H'
    assert buf[0] == b'X'
    buf.clear()
    assert buf.is_empty()
    assert snap.len() == 8

    // Bulk `bytes_append_range` (normal, clamped, self-append)
    buf.append_range(snap, 3, 5)
    assert buf.to_text() == "there"
    buf = bytes_append_range(buf, buf, 0, 5)
    assert buf.to_text() == "therethere"
    buf.append_range(snap, -2, 4)
    assert buf.to_text() == "therethereHi"
    buf.append_range(snap, 6, 99)
    assert buf.to_text() == "therethereHire"

    // 4. Slicing syntax `s[a..b]`, `s[a..=b]`, `b[a..b]`, `xs[a..b]`, `xs[a..=b]` & zero-import Text methods
    let s = "hello world"
    assert s.len() == 11
    assert !s.is_empty()
    assert "".is_empty()
    assert s[0..5] == "hello"
    assert s[6..11] == "world"
    assert s[0..=4] == "hello"
    assert s[5..2] == ""

    let bsub = snap[3..8]
    assert bsub.to_text() == "there"
    let bsub_inc = snap[0..=1]
    assert bsub_inc.to_text() == "Hi"

    let ints = [10, 20, 30, 40, 50]
    assert ints[1..4] == [20, 30, 40]
    assert ints[1..=3] == [20, 30, 40]
    assert ints[4..2] == []

    // RC list slicing (`List[Text]`) + flat `List[Float32]` slicing (zero leaks!)
    let words = ["alpha", "beta", "gamma", "delta"]
    let wsub = words[1..3]
    assert wsub == ["beta", "gamma"]
    let f32s List[Float32] = [1.0f32, 2.0f32, 3.0f32, 4.0f32]
    let fsub = f32s[1..3]
    assert fsub.len() == 2
    assert fsub[0] == 2.0f32
    assert fsub[1] == 3.0f32

    100
}
"#;

    let prog = taut_syntax::parse(src).expect("parse round5 positive");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify round5 failed: {:?}", rep.diagnostics);

    // 1. Shared-MIR evaluator (Playground WASM parity!)
    {
        let mut expanded = prog.clone();
        taut_syntax::expand_comptime_and_macros(&mut expanded).expect("expand round5");
        let mir_prog = taut_mir::lower_program_to_mir(&expanded);
        let (rv, _out) = taut_mir::eval_mir_fn_with_output(&mir_prog, "main", &[])
            .expect("MIR eval round5");
        assert_eq!(rv, taut_mir::MirValue::Int(100), "MIR returned {:?}", rv);
    }

    // 2. Cranelift JIT + Perceus zero-leak verification
    {
        let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_codegen::perceus::reset_stats();
        let jit = taut_codegen::JitProgram::compile_with_hir(
            &prog,
            Some(&rep.mir.infallible_casts),
            Some(&rep.mir.hir),
        )
        .expect("JIT compile round5");
        let ret = jit.call_0("main").expect("JIT main round5");
        let stats = taut_codegen::perceus::snapshot_stats();
        assert_eq!(ret, 100, "JIT returned wrong code {}", ret);
        assert_eq!(stats.live_objects, 0, "JIT leaked objects: {:?}", stats);
    }

    // 3. LLVM AOT + Perceus zero-leak verification
    let opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    let aot_bin = std::env::temp_dir().join(format!(
        "taut_r5a_ergonomics_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let (_, run) = compile_and_run_for_test(&prog, &aot_bin, &opts).expect("AOT compile+run round5");
    let _ = fs::remove_file(&aot_bin);
    let out = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success() && out.contains("main() => 100") && out.contains("live_objects=0"),
        "AOT round5 test failed: status={:?} stdout={} stderr={}",
        run.status,
        out,
        String::from_utf8_lossy(&run.stderr)
    );
}


#[test]
fn round6_const_rodata_endian_push_open_slicing_and_destructure_parity_zero_leaks() {
    // Negative control: record destructuring type mismatch must be rejected statically
    let bad_src = r#"
pub record A { x Int }
pub record B { x Int }
pub fn main() Int {
    let a = A { x = 1 }
    let B { x } = a
    x
}
"#;
    let bad_prog = taut_syntax::parse(bad_src).expect("parse bad destructure");
    let bad_rep = taut_verify::check_program(&bad_prog);
    assert!(!bad_rep.ok, "expected mismatched record destructuring to fail verification");

    let src = r#"
pub const PRIME_LUT List[Int] = [2, 3, 5, 7, 11, 13, 17, 19]
pub const F32_LUT List[Float32] = [1.0f32, 2.5f32, -3.5f32, 4.0f32]
pub const FIXED_LUT [Int; 4] = [10, 20, 30, 40]

pub record Packet {
    tag   Int
    label Text
    size  Int
}

pub pure fn make_greeting() Text {
    "Hello, Taut!"
}

pub pure fn parse_opt(opt Option[Int]) Result[Int, Text] {
    let v = opt.ok_or("missing value")?
    Ok(v * 2)
}

pub fn main() Int {
    // 1. Static .rodata constant scalar Lists & fixed [Int; 4] + COW isolation on mutation
    assert PRIME_LUT.len() == 8
    assert PRIME_LUT[0] == 2 && PRIME_LUT[7] == 19
    assert F32_LUT[1] == 2.5f32 && F32_LUT[2] == -3.5f32
    assert len(FIXED_LUT) == 4 && FIXED_LUT[3] == 40

    var copy_lut = PRIME_LUT
    copy_lut[0] = 999
    copy_lut.push(23)
    assert copy_lut[0] == 999 && copy_lut.len() == 9
    assert PRIME_LUT[0] == 2 && PRIME_LUT.len() == 8
    copy_lut.clear()
    assert copy_lut.is_empty() && PRIME_LUT.len() == 8

    // 2. Binary append endian primitives & zero-import Bytes methods
    var pkt = bytes_new(32)
    pkt.push_u16_le(0x1234)
    pkt.push_u16_be(0x1234)
    pkt.push_u32_le(0x11223344)
    pkt.push_u32_be(0x55667788)
    pkt.push_u64_le(0x0102030405060708)
    pkt.push_u64_be(0x1112131415161718)
    assert pkt.len() == 28
    assert (pkt.read_u16_le(0).as!(Int)) == 0x1234
    assert (pkt.read_u16_be(2).as!(Int)) == 0x1234
    assert (pkt.read_u32_le(4).as!(Int)) == 0x11223344
    assert (pkt.read_u32_be(8).as!(Int)) == 0x55667788
    assert (pkt.read_u64_le(12).as!(Int)) == 0x0102030405060708
    assert (pkt.read_u64_be(20).as!(Int)) == 0x1112131415161718
    pkt.write_u32_be(8, 0xAABBCCDD)
    assert (pkt.read_u32_be(8).as!(Int)) == 0xAABBCCDD

    // 3. Open-ended range slicing on Text, Bytes, List & non-pure call targets
    let s = "Hello, Taut!"
    assert s[..5] == "Hello"
    assert s[..=4] == "Hello"
    assert s[7..] == "Taut!"
    assert s[..] == "Hello, Taut!"
    assert make_greeting()[7..] == "Taut!"
    assert s.byte_at(0) == b'H'
    let sb = s.to_bytes()
    assert sb[..5].to_text() == "Hello"
    assert sb[7..].to_text() == "Taut!"
    assert sb[..].to_text() == "Hello, Taut!"
    assert PRIME_LUT[..3] == [2, 3, 5]
    assert PRIME_LUT[5..] == [13, 17, 19]
    assert PRIME_LUT[..] == PRIME_LUT

    // 4. Zero-import Option.ok_or / Result.ok / Result.err
    let r1 = parse_opt(Some(21))
    let r2 = parse_opt(None)
    assert r1.ok() == Some(42)
    assert r1.err() == None
    assert r2.ok() == None
    assert r2.err() == Some("missing value")

    // 5. Record field destructuring (shorthand, rename, rest `..`, mutable `var`)
    let p = Packet { tag = 7, label = "ok", size = 64 }
    let Packet { tag, label, size } = p
    assert tag == 7 && label == "ok" && size == 64
    let Packet { tag = renamed_tag, .. } = p
    assert renamed_tag == 7
    var Packet { size = mut_sz, .. } = p
    mut_sz += 16
    assert mut_sz == 80

    200
}
"#;

    let prog = taut_syntax::parse(src).expect("parse round6 positive");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify round6 failed: {:?}", rep.diagnostics);

    // 1. Shared-MIR evaluator (Playground WASM parity)
    {
        let mut expanded = prog.clone();
        taut_syntax::expand_comptime_and_macros(&mut expanded).expect("expand round6");
        let mir_prog = taut_mir::lower_program_to_mir(&expanded);
        let (rv, _out) = taut_mir::eval_mir_fn_with_output(&mir_prog, "main", &[])
            .expect("MIR eval round6");
        assert_eq!(rv, taut_mir::MirValue::Int(200), "MIR returned {:?}", rv);
    }

    // 2. Cranelift JIT + Perceus zero-leak verification
    {
        let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_codegen::perceus::reset_stats();
        let jit = taut_codegen::JitProgram::compile_with_hir(
            &prog,
            Some(&rep.mir.infallible_casts),
            Some(&rep.mir.hir),
        )
        .expect("JIT compile round6");
        let ret = jit.call_0("main").expect("JIT main round6");
        let stats = taut_codegen::perceus::snapshot_stats();
        assert_eq!(ret, 200, "JIT returned wrong code {}", ret);
        assert_eq!(stats.live_objects, 0, "JIT leaked objects: {:?}", stats);
    }

    // 3. LLVM AOT + verify immortal `.rodata` global `@.cobj.` + Perceus zero-leak
    let opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    let aot_bin = std::env::temp_dir().join(format!(
        "taut_r6a_ergonomics_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let ir = emit_llvm_ir(&prog).expect("emit LLVM IR round6");
    let (_, run) = compile_and_run_for_test(&prog, &aot_bin, &opts).expect("AOT compile+run round6");
    let _ = fs::remove_file(&aot_bin);
    assert!(
        ir.contains("@.cobj.") && ir.contains("private unnamed_addr constant"),
        "expected constant scalar list/array to lower into immortal .rodata global in LLVM IR"
    );
    let out = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success() && out.contains("main() => 200") && out.contains("live_objects=0"),
        "AOT round6 test failed: status={:?} stdout={} stderr={}",
        run.status,
        out,
        String::from_utf8_lossy(&run.stderr)
    );
}


#[test]
fn round7_p0_combinators_record_pattern_for_enumerate_parity_zero_leaks() {
    let src = r#"
pub record Point {
    x Int
    y Int
}

pub record Packet {
    tag Int
    label Text
    size Int
}

pub pure fn move_x(p Point, nx Int) Point
    ensures result.x == nx && result.y == p.y
{
    Point { x = nx, ..p }
}

pub pure fn sum_with_contract(n Int) Int
    requires n >= 0 && n <= 100
    ensures result >= 0
{
    var acc = 0
    for i in 0..n
        invariant acc >= 0 && acc >= i
        decreases n - i
    {
        acc = acc + 1
    }
    acc
}

pub pure fn inspect_packet(p Packet) Int {
    match p {
        Packet { tag = 42, label = "vip", size } => size * 10
        Packet { tag = 42, size, .. } => size * 2
        Packet { label = "ping", .. } => 99
        Packet { tag, size, .. } => tag + size
    }
}

comptime {
    var tb = TextBuilder.new()
    tb.push("pub pure fn ct_offset() Int { ")
    tb.push_line("13 }")
    tb.finish()
}

pub fn main() Int {
    // 1. Zero-import List combinators (scalar & RC heap Text)
    let nums = [-3, 1, 2, 3, 4]
    let doubled_pos = nums.filter(|x| x > 0).map(|x| x * 2)
    let sum = doubled_pos.fold(0, |a, b| a + b)
    assert sum == 20
    assert doubled_pos.any(|x| x == 8)
    assert !doubled_pos.any(|x| x > 10)
    assert doubled_pos.all(|x| x > 0)
    assert !doubled_pos.all(|x| x > 4)

    let words = ["a", "bb", "ccc"]
    let long_lens = words.filter(|w| len(w) >= 2).map(|w| len(w))
    assert long_lens.fold(0, |a, b| a + b) == 5

    // 2. Zero-import Option combinators (Some + None + laziness)
    let o1 Option[Int] = Some(10)
    let o2 Option[Int] = None
    assert o1.filter(|x| x > 5).map(|x| x + 2).and_then(|x| Some(x * 3)).unwrap_or_else(|| 999) == 36
    assert o1.filter(|x| x > 20).or_else(|| Some(7)).unwrap_or_else(|| 0) == 7
    assert o2.map(|x| x + 1).unwrap_or_else(|| 55) == 55

    // 3. Zero-import Result combinators (Ok + Err)
    let r1 Result[Int, Text] = Ok(5)
    let r2 Result[Int, Text] = Err("bad")
    assert r1.map(|x| x * 4).and_then(|x| Ok(x + 1)).unwrap_or_else(|_| 0) == 21
    assert r2.map(|x| x * 4).map_err(|e| e ++ "!").unwrap_or_else(|e| len(e)) == 4
    let r3 Result[Int, Text] = r2.or_else(|_| Ok(88))
    assert r3.unwrap_or(0) == 88

    // 4. `for (i, x) in xs.enumerate()` on both Int and RC Text lists
    var weighted = 0
    for (i, x) in [10, 20, 30].enumerate() {
        weighted = weighted + i * x
    }
    assert weighted == 80
    var text_score = 0
    for (i, w) in words.enumerate() {
        text_score = text_score + (i + 1) * len(w)
    }
    assert text_score == 14

    // 5. `for` loop invariant/decreases
    assert sum_with_contract(10) == 10

    // 6. `match` Pattern::Record (literal, shorthand, rest `..`, RC Text fields)
    assert inspect_packet(Packet { tag = 42, label = "vip", size = 5 }) == 50
    assert inspect_packet(Packet { tag = 42, label = "reg", size = 5 }) == 10
    assert inspect_packet(Packet { tag = 9, label = "ping", size = 1 }) == 99
    assert inspect_packet(Packet { tag = 3, label = "other", size = 4 }) == 7

    // 7. RecordUpdate `..base` with verified `ensures` + comptime TextBuilder fn
    let p2 = move_x(Point { x = 1, y = 9 }, 5)
    assert p2.x == 5 && p2.y == 9
    assert ct_offset() == 13

    200
}
"#;

    let mut prog = taut_syntax::parse(src).expect("parse round7 P0 parity");
    taut_syntax::expand_comptime_and_macros(&mut prog).expect("expand round7 P0 comptime");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify round7 P0 parity failed: {:?}", rep.diagnostics);

    // 1. Shared-MIR evaluator (Playground WASM parity)
    {
        let mir_prog = taut_mir::lower_program_to_mir(&prog);
        let (rv, _out) = taut_mir::eval_mir_fn_with_output(&mir_prog, "main", &[])
            .expect("MIR eval round7 P0");
        assert_eq!(rv, taut_mir::MirValue::Int(200), "MIR returned {:?}", rv);
    }

    // 2. Cranelift JIT + Perceus zero-leak verification
    {
        let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_codegen::perceus::reset_stats();
        let jit = taut_codegen::JitProgram::compile(&prog).expect("JIT compile round7 P0");
        let ret = jit.call_0("main").expect("JIT main round7 P0");
        let stats = taut_codegen::perceus::snapshot_stats();
        assert_eq!(ret, 200, "JIT returned wrong code {}", ret);
        assert_eq!(stats.live_objects, 0, "JIT leaked objects: {:?}", stats);
    }

    // 3. LLVM AOT -O2 + Perceus zero-leak verification
    let opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    let aot_bin = std::env::temp_dir().join(format!(
        "taut_r7_p0_parity_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let (_, run) = compile_and_run_for_test(&prog, &aot_bin, &opts).expect("AOT compile+run round7 P0");
    let _ = fs::remove_file(&aot_bin);
    let out = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success() && out.contains("main() => 200") && out.contains("live_objects=0"),
        "AOT round7 P0 test failed: status={:?} stdout={} stderr={}",
        run.status,
        out,
        String::from_utf8_lossy(&run.stderr)
    );
}


#[test]
fn round7_p1_bidirectional_f32_literals_if_match_record_list_binary_parity_zero_leaks() {
    let src = r#"
pub record Vec3 {
    x Float32
    y Float32
    z Float32
}

pub pure fn add_f32(a Float32, b Float32) Float32 {
    a + b
}

pub pure fn ret_lit_f32(flag Bool) Float32 {
    if flag {
        return 2.75
    }
    1.25
}

pub pure fn choose_if(flag Bool, v Float32) Float32 {
    let a = if flag { v } else { 1.5 }
    let b = if !flag { 1.5 } else { v }
    a + b
}

pub pure fn choose_match(k Int, v Float32) Float32 {
    let m = match k {
        0 => v
        _ => 3.25
    }
    m + 0.75
}

pub fn main() Int {
    // 1. Typed var, assign, compound assign, left- & right-hand binary ops with unsuffixed literals
    var acc Float32 = 0.0
    acc = 1.5
    acc += 2.5
    assert acc == 4.0
    let inv = 1.0 / acc
    assert inv == 0.25
    let scaled = acc * 0.5 + 1.0
    assert scaled == 3.0

    // 2. Direct call & return literal inference
    assert add_f32(acc, 1.5) == 5.5
    assert ret_lit_f32(true) == 2.75
    assert ret_lit_f32(false) == 1.25

    // 3. Unannotated `if-else` & `match` sibling narrow-float propagation
    assert choose_if(true, 2.5) == 5.0
    assert choose_if(false, 2.5) == 3.0
    assert choose_match(0, 1.25) == 2.0
    assert choose_match(1, 1.25) == 4.0

    // 4. RecordLit with Float32 fields (including negative literal)
    let v = Vec3 { x = 1.0, y = -2.5, z = 4.0 }
    assert v.x + v.y + v.z == 2.5

    // 5. `list_filled`, mixed `List[Float32]`, `Array[Float32, N]`, and `ArrayRepeat`
    let filled List[Float32] = list_filled(4, 1.5)
    assert filled[0] == 1.5 && filled[3] == 1.5
    let mixed List[Float32] = [acc, 2.5, -0.5]
    assert mixed[0] + mixed[1] + mixed[2] == 6.0
    let arr Array[Float32, 3] = [1.0, acc, 3.0]
    assert arr[0] + arr[1] + arr[2] == 8.0
    let rep Array[Float32, 4] = [2.25; 4]
    assert rep[0] + rep[3] == 4.5

    200
}
"#;

    let prog = taut_syntax::parse(src).expect("parse round7 P1");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify round7 P1 failed: {:?}", rep.diagnostics);

    // 1. Shared-MIR evaluator
    {
        let mir_prog = taut_mir::lower_program_to_mir(&prog);
        let (rv, _out) = taut_mir::eval_mir_fn_with_output(&mir_prog, "main", &[])
            .expect("MIR eval round7 P1");
        assert_eq!(rv, taut_mir::MirValue::Int(200), "MIR returned {:?}", rv);
    }

    // 2. Cranelift JIT + Perceus zero-leak verification
    {
        let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_codegen::perceus::reset_stats();
        let jit = taut_codegen::JitProgram::compile(&prog).expect("JIT compile round7 P1");
        let ret = jit.call_0("main").expect("JIT main round7 P1");
        let stats = taut_codegen::perceus::snapshot_stats();
        assert_eq!(ret, 200, "JIT returned wrong code {}", ret);
        assert_eq!(stats.live_objects, 0, "JIT leaked objects: {:?}", stats);
    }

    // 3. LLVM AOT -O2 + Perceus zero-leak verification
    let opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    let aot_bin = std::env::temp_dir().join(format!(
        "taut_r7_p1_f32_parity_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let (_, run) = compile_and_run_for_test(&prog, &aot_bin, &opts).expect("AOT compile+run round7 P1");
    let _ = fs::remove_file(&aot_bin);
    let out = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success() && out.contains("main() => 200") && out.contains("live_objects=0"),
        "AOT round7 P1 test failed: status={:?} stdout={} stderr={}",
        run.status,
        out,
        String::from_utf8_lossy(&run.stderr)
    );
}

#[test]
fn def59_ffi_align_16_32_64_stack_heap_and_cow_alignment() {
    let src = r#"
import std.ffi
@ffi.repr(C) @ffi.align(16) pub record Align16 { a0 Float64, a1 Float64 }
@ffi.repr(C) @ffi.align(32) pub record Align32 { x Int64, y Float64 }
@ffi.repr(C) @ffi.align(64) pub record Align64 { tag Int64, val Float64 }
fn mk16(a Float64, b Float64) Align16 { Align16 { a0 = a, a1 = b } }
fn mk32(x Int64, y Float64) Align32 { Align32 { x = x, y = y } }
fn mk64(t Int64, v Float64) Align64 { Align64 { tag = t, val = v } }
pub fn main() Int {
    var s16 = Align16 { a0 = 1.5, a1 = 2.5 }
    var s32 = Align32 { x = 7i64, y = 3.5 }
    var s64 = Align64 { tag = 11i64, val = 4.5 }
    assert ((unsafe { MutPtr.of(s16).as!(Int) }) & 15) == 0
    assert ((unsafe { MutPtr.of(s32).as!(Int) }) & 31) == 0
    assert ((unsafe { MutPtr.of(s64).as!(Int) }) & 63) == 0
    var h16 = mk16(10.0, 20.0)
    var h32 = mk32(30i64, 40.0)
    var h64 = mk64(50i64, 60.0)
    assert ((unsafe { MutPtr.of(h16).as!(Int) }) & 15) == 0
    assert ((unsafe { MutPtr.of(h32).as!(Int) }) & 31) == 0
    assert ((unsafe { MutPtr.of(h64).as!(Int) }) & 63) == 0
    let keep16 = h16
    let keep32 = h32
    let keep64 = h64
    h16.a0 = 99.0
    h32.x = 77i64
    h64.val = 88.0
    assert ((unsafe { Ptr.of(keep16).as!(Int) }) & 15) == 0 && keep16.a0 == 10.0 && h16.a0 == 99.0
    assert ((unsafe { MutPtr.of(h16).as!(Int) }) & 15) == 0
    assert ((unsafe { Ptr.of(keep32).as!(Int) }) & 31) == 0 && keep32.x == 30i64 && h32.x == 77i64
    assert ((unsafe { MutPtr.of(h32).as!(Int) }) & 31) == 0
    assert ((unsafe { Ptr.of(keep64).as!(Int) }) & 63) == 0 && keep64.val == 60.0 && h64.val == 88.0
    assert ((unsafe { MutPtr.of(h64).as!(Int) }) & 63) == 0
    var arr [Align16; 2] = [Align16 { a0 = 1.0, a1 = 2.0 }, Align16 { a0 = 3.0, a1 = 4.0 }]
    assert ((unsafe { MutPtr.of(arr).as!(Int) }) & 15) == 0 && arr[1].a1 == 4.0
    (h16.a0 + h64.val).as!(Int) + (h32.x.as!(Int))
}
"#;
    let prog = parse(src).expect("parse def59");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify def59 failed: {:?}", rep.diagnostics);
    {
        let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_codegen::perceus::reset_stats();
        let jit = taut_codegen::JitProgram::compile(&prog).expect("JIT compile def59");
        assert_eq!(jit.call_0("main").expect("JIT main def59"), 264);
        assert_eq!(taut_codegen::perceus::snapshot_stats().live_objects, 0);
    }
    let mut opts = BuildOptions { opt_level: "O2".into(), ..Default::default() };
    opts.apply_verified_mir(&rep.mir);
    let bin = std::env::temp_dir().join(format!("taut_def59_{}", std::process::id()));
    let (_, run) = compile_and_run_for_test(&prog, &bin, &opts).expect("AOT def59");
    let _ = fs::remove_file(&bin);
    let out = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success() && out.contains("main() => 264") && out.contains("live_objects=0"),
        "AOT def59 failed: status={:?} stdout={} stderr={}",
        run.status, out, String::from_utf8_lossy(&run.stderr)
    );
}
