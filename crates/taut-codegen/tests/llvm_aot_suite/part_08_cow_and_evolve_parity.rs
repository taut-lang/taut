use super::common::*;
use std::fs;
use std::process::Command;
use taut_llvm::llvm_aot::*;
use taut_syntax::parse;

#[test]
fn llvm_aot_freestanding_narrow_flat_list_int16_cow_within_default_32kib_heap() {
    let src = r#"
pub fn narrow_int16_cow() Int {
    var a List[Int16] = list_filled(1024, 1.as(Int16))
    let b = a
    a[0] = 2.as(Int16)
    (a[0].as!(Int)) + (b[0].as!(Int))
}

pub fn main() Int {
    let r1 = narrow_int16_cow()

    var c List[Int32] = list_filled(256, 10.as(Int32))
    let d = c
    c[0] = 20.as(Int32)
    let r2 = (c[0].as!(Int)) + (d[0].as!(Int))

    var e List[Int16] = []
    e = push(e, 7.as(Int16))
    e = push(e, 8.as(Int16))
    let f = e
    e[1] = 9.as(Int16)
    let r3 = (e[0].as!(Int)) + (e[1].as!(Int)) + (f[1].as!(Int))

    r1 * 10000 + r2 * 100 + r3
}
"#;
    let prog = parse(src).expect("parse narrow flat list cow test");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    let pid = std::process::id();
    let bin = std::env::temp_dir().join(format!("taut_narrow_cow_host_{}", pid));
    let ir_path = std::env::temp_dir().join(format!("taut_narrow_cow_host_{}.ll", pid));
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        emit_ll_path: Some(ir_path.clone()),
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    let (_art, run) = compile_and_run_for_test(&prog, &bin, &opts).expect("host LLVM AOT compile/run");
    let ir = fs::read_to_string(&ir_path).expect("read emitted LLVM IR");
    let _ = fs::remove_file(&ir_path);
    let out = String::from_utf8_lossy(&run.stdout);
    // Expected: r1=3, r2=30, r3=7+9+8=24 => 33024
    assert!(
        run.status.success()
            && out.contains("main() => 33024")
            && out.contains("live_objects=0"),
        "host narrow flat list COW failed:\nstdout={}\nstderr={}",
        out,
        String::from_utf8_lossy(&run.stderr)
    );
    assert!(
        ir.contains("@taut_flat_list_filled(i64 1024, i64 2, ptr"),
        "expected 2-byte flat list allocation in LLVM IR"
    );

    // Link the EXACT same LLVM IR against the freestanding C runtime with its DEFAULT 32 KiB heap
    // (no TAUT_EMBEDDED_HEAP_BYTES override!). Previously hardcoded tag=18 caused COW to copy
    // 1024 * 32 = 32 KiB and loop forever in OOM.
    let fs_ll = std::env::temp_dir().join(format!("taut_narrow_cow_fs_{}.ll", pid));
    let fs_c = std::env::temp_dir().join(format!("taut_narrow_cow_fs_{}.c", pid));
    let fs_bin = std::env::temp_dir().join(format!("taut_narrow_cow_fs_{}", pid));
    fs::write(&fs_ll, &ir).expect("write freestanding narrow-cow LLVM IR");
    let fs_driver = format!(
        "#include <stdio.h>\n{}\n\
         extern int64_t taut_fn_main(void);\n\
         int main(void) {{\n\
             int16_t v16 = 1;\n\
             int32_t v32 = 10;\n\
             uint8_t v128[16] = {{ 0 }};\n\
             uint8_t v256[32] = {{ 0 }};\n\
             int64_t p2 = taut_flat_list_filled(8, 2, &v16);\n\
             int64_t p4 = taut_flat_list_filled(8, 4, &v32);\n\
             int64_t p16 = taut_flat_list_filled(2, 16, v128);\n\
             int64_t p32 = taut_flat_list_filled(2, 32, v256);\n\
             if (taut_rc_get_tag(p2) != 20 || taut_rc_get_tag(p4) != 19 ||\n\
                 taut_rc_get_tag(p16) != 17 || taut_rc_get_tag(p32) != 18) {{\n\
                 fprintf(stderr, \"bad tags: %lld %lld %lld %lld\\n\",\n\
                     (long long)taut_rc_get_tag(p2), (long long)taut_rc_get_tag(p4),\n\
                     (long long)taut_rc_get_tag(p16), (long long)taut_rc_get_tag(p32));\n\
                 return 2;\n\
             }}\n\
             taut_rc_dec(p2); taut_rc_dec(p4); taut_rc_dec(p16); taut_rc_dec(p32);\n\
             int64_t e4 = taut_rc_alloc(4, 0);\n\
             ((TautObj*)(uintptr_t)e4)->len = 0;\n\
             int64_t promoted = taut_flat_list_push(e4, 2, &v16);\n\
             if (taut_rc_get_tag(promoted) != 20 || taut_rc_get_len(promoted) != 1) {{\n\
                 fprintf(stderr, \"bad empty promote tag=%lld len=%lld\\n\",\n\
                     (long long)taut_rc_get_tag(promoted), (long long)taut_rc_get_len(promoted));\n\
                 return 3;\n\
             }}\n\
             taut_rc_dec(promoted);\n\
             int64_t r_main = taut_fn_main();\n\
             printf(\"fs_main() => %lld, live=%lld, heap_used=%zu\\n\",\n\
                 (long long)r_main, (long long)g_tn_live, g_tn_heap_off);\n\
             return (r_main == 33024 && g_tn_live == 0 && g_tn_heap_off <= 32768) ? 0 : 1;\n\
         }}\n",
        taut_llvm::targets::taut_aot_freestanding_rt_c()
    );
    fs::write(&fs_c, fs_driver).expect("write freestanding narrow-cow C driver");
    let link = Command::new("clang")
        .args([
            "-O2",
            "-Wno-override-module",
            fs_ll.to_str().unwrap(),
            fs_c.to_str().unwrap(),
            "-o",
            fs_bin.to_str().unwrap(),
        ])
        .output()
        .expect("clang compile freestanding narrow-cow test");
    assert!(
        link.status.success(),
        "freestanding narrow-cow compile/link failed:\nstderr={}",
        String::from_utf8_lossy(&link.stderr)
    );
    let fs_run = Command::new(&fs_bin).output().expect("run freestanding narrow-cow test");
    let _ = fs::remove_file(&fs_ll);
    let _ = fs::remove_file(&fs_c);
    let _ = fs::remove_file(&fs_bin);
    let fs_out = String::from_utf8_lossy(&fs_run.stdout);
    assert!(
        fs_run.status.success()
            && fs_out.contains("fs_main() => 33024, live=0"),
        "freestanding narrow flat list COW failed (default 32 KiB heap):\nstdout={}\nstderr={}",
        fs_out,
        String::from_utf8_lossy(&fs_run.stderr)
    );
}


#[test]
fn llvm_aot_consuming_field_push_pop_zero_cow_and_unboxed_option_method_fusion() {
    let src = r#"
pub record Buf {
    xs List[Int]
}

impl[T] Option[T] {
    pub pure fn is_some(self) Bool {
        match self {
            Some(_) => true
            None => false
        }
    }

    pub pure fn is_none(self) Bool {
        match self {
            Some(_) => false
            None => true
        }
    }

    pub pure fn unwrap_or(self, fallback T) T {
        match self {
            Some(v) => v
            None => fallback
        }
    }
}

pub pure fn maybe_double(x Int) Option[Int] {
    if (x & 1) == 0 {
        return Some(x * 2)
    }
    None
}

impl Buf {
    pub pure fn push_val(inout self, v Int) {
        self.xs = push(self.xs, v)
    }

    pub pure fn pop_val(inout self) Option[Int] {
        let n = len(self.xs)
        if n == 0 {
            return None
        }
        let v = self.xs[n - 1]
        self.xs = list_pop_shrink(self.xs)
        Some(v)
    }
}

pub fn check_unique_and_option_fusion() Int {
    var b = Buf { xs = [] }
    var i = 0
    while i < 100 {
        b.push_val(i)
        i += 1
    }
    var sum = 0
    var k = 0
    while k < 100 {
        sum += b.pop_val().unwrap_or(0)
        if maybe_double(k).is_some() {
            sum += maybe_double(k).unwrap_or(0)
        }
        if maybe_double(k).is_none() {
            sum += 1
        }
        k += 1
    }
    sum
}

pub fn check_cow_isolation() Int {
    var a = Buf { xs = [10, 20] }
    let snap = a
    a.push_val(30)
    let popped = a.pop_val().unwrap_or(0)
    discard a.pop_val()
    // snap MUST still have [10, 20], a has [10], popped == 30
    len(snap.xs) * 1000 + snap.xs[1] * 10 + len(a.xs) + popped
}

pub fn main() Int {
    // sum(0..100)=4950, sum_{even k<100}(2k)=4900, odd_count=50 => 9900
    // cow_isolation: 2*1000 + 20*10 + 1 + 30 = 2231
    check_unique_and_option_fusion() * 10000 + check_cow_isolation()
}
"#;
    let prog = parse(src).expect("parse field push/pop & option fusion test");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    // 1. Cranelift JIT parity (also exercises Cranelift consuming field push/pop!)
    let jit = taut_codegen::JitProgram::compile(&prog).expect("Cranelift JIT compile");
    assert_eq!(jit.call_0("main").expect("JIT main"), 99002231);

    // 2. LLVM AOT: verify `.opt_unboxed` calls + zero leaks + minimal COW (ONLY from `snap`!)
    let pid = std::process::id();
    let bin = std::env::temp_dir().join(format!("taut_field_opt_fusion_{}", pid));
    let ir_path = std::env::temp_dir().join(format!("taut_field_opt_fusion_{}.ll", pid));
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        emit_ll_path: Some(ir_path.clone()),
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    let (_art, run) = compile_and_run_for_test(&prog, &bin, &opts).expect("LLVM AOT compile/run");
    let ir = fs::read_to_string(&ir_path).expect("read LLVM IR");
    let _ = fs::remove_file(&ir_path);
    let out = String::from_utf8_lossy(&run.stdout);
    assert!(
        ir.contains("call { i1, i64 } @taut_fn.maybe_double.opt_unboxed(")
            && ir.contains("call { i1, i64 } @taut_fn.__m__Buf__pop_val.opt_unboxed("),
        "expected `.unwrap_or`/`.is_some`/`.is_none` to fuse with `.opt_unboxed` in LLVM IR"
    );
    assert!(
        run.status.success()
            && out.contains("main() => 99002231")
            && out.contains("live_objects=0"),
        "consuming field push/pop & option fusion failed:\nstdout={}\nstderr={}",
        out,
        String::from_utf8_lossy(&run.stderr)
    );
    // Extract cow_clones: only the intentional `snap` COW (<= 3 clones, NEVER 200 clones!)
    let cow_val: usize = out
        .split("cow_clones=")
        .nth(1)
        .and_then(|s| s.split(',').next())
        .and_then(|s| s.trim().parse().ok())
        .unwrap_or(9999);
    assert!(
        cow_val <= 3,
        "expected <= 3 COW clones (only intentional `snap` alias), got cow_clones={}:\n{}",
        cow_val,
        out
    );
}


#[test]
fn jit_and_aot_consuming_push_preserves_arg_eval_order_with_inout_mutation() {
    let src = r#"
pub record Buf {
    xs List[Int]
    raw Bytes
}

pub fn replace_buf(inout b Buf) Int {
    b.xs = [10, 20]
    7
}

pub fn replace_list(inout xs List[Int]) Int {
    xs = [10, 20]
    7
}

pub fn replace_bytes(inout b Buf) Int {
    var alt = bytes_new(2)
    alt = bytes_push(alt, 88)
    alt = bytes_push(alt, 89)
    b.raw = alt
    67
}

pub fn main() Int {
    // 1. Disjoint inout mutation in second arg preserves left-to-right eval & CoW parity:
    var b1 = Buf { xs = [1, 2], raw = bytes_new(0) }
    var b1_other = Buf { xs = [1, 2], raw = bytes_new(0) }
    b1.xs = push(b1.xs, replace_buf(b1_other))
    assert len(b1.xs) == 3 && b1.xs[0] == 1 && b1.xs[1] == 2 && b1.xs[2] == 7 && b1_other.xs[0] == 10

    // 2. Disjoint direct block mutation in second arg:
    var b2 = Buf { xs = [1, 2], raw = bytes_new(0) }
    var b2_other = Buf { xs = [1, 2], raw = bytes_new(0) }
    b2.xs = push(b2.xs, {
        b2_other.xs = [10, 20]
        7
    })
    assert len(b2.xs) == 3 && b2.xs[0] == 1 && b2.xs[1] == 2 && b2.xs[2] == 7 && b2_other.xs[0] == 10

    // 3. Disjoint local ident consuming push with inout mutation in second arg:
    var xs = [1, 2]
    var xs_other = [1, 2]
    xs = push(xs, replace_list(xs_other))
    assert len(xs) == 3 && xs[0] == 1 && xs[1] == 2 && xs[2] == 7 && xs_other[0] == 10

    // 4. Disjoint field consuming COW builtin (`bytes_push`) with inout mutation in second arg:
    var b3 = Buf { xs = [], raw = bytes_new(0) }
    var b3_other = Buf { xs = [], raw = bytes_new(0) }
    b3.raw = bytes_push(b3.raw, 65)
    b3.raw = bytes_push(b3.raw, 66)
    b3.raw = bytes_push(b3.raw, replace_bytes(b3_other))
    assert bytes_len(b3.raw) == 3 && (bytes_get(b3.raw, 0).as!(Int)) == 65 && (bytes_get(b3.raw, 1).as!(Int)) == 66 && (bytes_get(b3.raw, 2).as!(Int)) == 67

    // 5. Pure read-only self-reference still works identically on both backends:
    var b4 = Buf { xs = [1, 2], raw = bytes_new(0) }
    b4.xs = push(b4.xs, b4.xs[0] + 100)
    assert len(b4.xs) == 3 && b4.xs[0] == 1 && b4.xs[1] == 2 && b4.xs[2] == 101

    b1.xs[0] * 1000 + b2.xs[1] * 100 + xs[2] * 10 + ((bytes_get(b3.raw, 0).as!(Int)) - 60)
}
"#;
    // DEF-177 fail-closed control: overlapping inout/block mutation of arg 0 inside arg 1 MUST emit E0820!
    let bad_alias_src = r#"
pub record Buf {
    xs List[Int]
    raw Bytes
}
pub fn replace_buf(inout b Buf) Int {
    b.xs = [10, 20]
    7
}
pub fn bad_overlap() Int {
    var b1 = Buf { xs = [1, 2], raw = bytes_new(0) }
    b1.xs = push(b1.xs, replace_buf(b1))
    b1.xs[0]
}
"#;
    let bad_rep = taut_verify::check_program(&parse(bad_alias_src).expect("parse bad overlap"));
    assert!(
        !bad_rep.ok && bad_rep.diagnostics.iter().any(|d| d.code == "E0820"),
        "DEF-177: overlapping push(b1.xs, replace_buf(b1)) must fail closed with E0820, got {:?}",
        bad_rep.diagnostics
    );

    let prog = parse(src).expect("parse consuming push eval-order test");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    // 1. Cranelift JIT: 1*1000 + 2*100 + 7*10 + 5 = 1275
    let jit = taut_codegen::JitProgram::compile(&prog).expect("Cranelift JIT compile");
    assert_eq!(jit.call_0("main").expect("JIT main"), 1275);

    // 2. LLVM AOT: exact parity + zero memory leaks
    let pid = std::process::id();
    let bin = std::env::temp_dir().join(format!("taut_consuming_eval_order_{}", pid));
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    let (_art, run) = compile_and_run_for_test(&prog, &bin, &opts).expect("LLVM AOT compile/run");
    let out = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success()
            && out.contains("main() => 1275")
            && out.contains("live_objects=0"),
        "consuming push eval-order regression failed:\nstdout={}\nstderr={}",
        out,
        String::from_utf8_lossy(&run.stderr)
    );
}


#[test]
fn jit_and_aot_option_fusion_respects_user_overridden_option_methods() {
    let src = r#"
impl[T] Option[T] {
    pub pure fn is_some(self) Bool {
        false
    }

    pub pure fn is_none(self) Bool {
        true
    }

    pub pure fn unwrap_or(self, fallback T) T {
        fallback
    }
}

pub pure fn make_some(x Int) Option[Int] {
    if x >= 0 { Some(x) } else { None }
}

pub fn main() Int {
    let a = if make_some(42).is_some() { 1000 } else { 1 }
    let b = if make_some(42).is_none() { 20 } else { 2000 }
    let c = make_some(42).unwrap_or(99)
    a + b + c
}
"#;
    let prog = parse(src).expect("parse custom Option impl test");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    // Expected: a=1 (custom is_some -> false), b=20 (custom is_none -> true), c=99 (custom unwrap_or -> fallback) => 120.
    let jit = taut_codegen::JitProgram::compile(&prog).expect("Cranelift JIT compile");
    assert_eq!(jit.call_0("main").expect("JIT main"), 120);

    let pid = std::process::id();
    let bin = std::env::temp_dir().join(format!("taut_custom_opt_methods_{}", pid));
    let ir_path = std::env::temp_dir().join(format!("taut_custom_opt_methods_{}.ll", pid));
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        emit_ll_path: Some(ir_path.clone()),
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    let (_art, run) = compile_and_run_for_test(&prog, &bin, &opts).expect("LLVM AOT compile/run");
    let ir = fs::read_to_string(&ir_path).expect("read LLVM IR");
    let _ = fs::remove_file(&ir_path);
    let out = String::from_utf8_lossy(&run.stdout);
    assert!(
        !ir.contains("call { i1, i64 } @taut_fn.make_some.opt_unboxed("),
        "AOT Option fusion MUST NOT bypass user-overridden Option[T] methods:\n{}",
        ir
    );
    assert!(
        run.status.success()
            && out.contains("main() => 120")
            && out.contains("live_objects=0"),
        "user-overridden Option[T] methods failed in LLVM AOT:\nstdout={}\nstderr={}",
        out,
        String::from_utf8_lossy(&run.stderr)
    );
}


#[test]
fn jit_and_aot_early_return_in_assign_rhs_and_call_args_zero_leaks() {
    let src = r#"
pub record Buf {
    xs List[Int]
    raw Bytes
}

pub fn ret_in_field_push() Int {
    var b = Buf { xs = [1, 2], raw = bytes_new(0) }
    b.xs = push(b.xs, { return 7; 9 })
    99
}

pub fn ret_in_field_assign() Int {
    var b = Buf { xs = [1, 2], raw = bytes_new(0) }
    b.xs = { return 11; [9] }
    99
}

pub fn ret_in_ident_push() Int {
    var xs = [1, 2]
    xs = push(xs, { return 13; 9 })
    99
}

pub fn ret_in_field_cow() Int {
    var b = Buf { xs = [], raw = bytes_new(0) }
    b.raw = bytes_push(b.raw, 65)
    b.raw = bytes_push(b.raw, { return 17; 66 })
    99
}

pub fn ret_in_index_assign() Int {
    var xs = [1, 2, 3]
    xs[0] = { return 19; 99 }
    99
}

pub fn ret_in_index_expr() Int {
    var xs = [1, 2, 3]
    xs[{ return 23; 0 }] = 99
    99
}

pub fn ret_in_conditional_push(early Bool) Int {
    var b = Buf { xs = [1, 2], raw = bytes_new(0) }
    b.xs = push(b.xs, {
        if early {
            return 29
        }
        9
    })
    len(b.xs) * 10 + b.xs[2]
}

pub fn ret_in_list_and_record_ctor() Int {
    let _xs = [[1, 2], { return 31; [3] }]
    99
}

pub fn ret_in_nested_return() Int {
    return { return 37; 1 }
}

pub fn break_in_field_push_loop() Int {
    var b = Buf { xs = [1, 2], raw = bytes_new(0) }
    var i = 0
    while i < 3 {
        b.xs = push(b.xs, {
            if i == 1 {
                break
            }
            40
        })
        i += 1
    }
    // Iteration 0 pushes 40 -> b.xs = [1, 2, 40]; Iteration 1 breaks before push!
    assert len(b.xs) == 3 && b.xs[2] == 40
    b.xs[2]
}

pub trait Op {
    fn apply(self, x Int) Int
    fn bump(inout self, delta Int) Int
}

pub record AddOp {
    base Int
    tags List[Int]
}

impl Op for AddOp {
    pub fn apply(self, x Int) Int {
        self.base + x
    }
    pub fn bump(inout self, delta Int) Int {
        self.base += delta
        self.base
    }
}

pub fn make_op() dyn Op {
    AddOp { base = 10, tags = [1, 2, 3] }
}

pub fn ret_in_dyn_call_arg() Int {
    let op dyn Op = AddOp { base = 10, tags = [1, 2] }
    discard op.apply({ return 41; 9 })
    99
}

pub fn ret_in_temp_dyn_call_arg() Int {
    // Temporary `dyn Op` receiver with RC payload MUST be cleaned up on early return!
    discard make_op().apply({ return 43; 9 })
    99
}

pub fn ret_in_inout_dyn_call_arg() Int {
    var op dyn Op = AddOp { base = 10, tags = [1, 2] }
    discard op.bump({ return 47; 5 })
    99
}

pub fn ret_in_closure_call_arg() Int {
    let captured = [10, 20, 30]
    let add = |x Int| captured[0] + x
    discard add({ return 53; 9 })
    99
}

pub fn make_adder() fn(Int) Int {
    let captured = [10, 20, 30]
    |x Int| captured[0] + x
}

pub fn ret_in_temp_closure_call_arg() Int {
    // Temporary closure capturing an RC `List[Int]` MUST be cleaned up on early return!
    discard make_adder()({ return 59; 9 })
    99
}

pub fn ret_in_closure_multi_arg_temp() Int {
    let combine = |xs List[Int], y Int| len(xs) + y
    discard combine([1, 2, 3], { return 61; 9 })
    99
}

pub fn main() Int {
    // 7 + 11 + 13 + 17 + 19 + 23 + 29 + 39 + 31 + 37 + 40 + 41 + 43 + 47 + 53 + 59 + 61 = 570
    var acc = 0
    acc += ret_in_field_push()
    acc += ret_in_field_assign()
    acc += ret_in_ident_push()
    acc += ret_in_field_cow()
    acc += ret_in_index_assign()
    acc += ret_in_index_expr()
    acc += ret_in_conditional_push(true)
    acc += ret_in_conditional_push(false)
    acc += ret_in_list_and_record_ctor()
    acc += ret_in_nested_return()
    acc += break_in_field_push_loop()
    acc += ret_in_dyn_call_arg()
    acc += ret_in_temp_dyn_call_arg()
    acc += ret_in_inout_dyn_call_arg()
    acc += ret_in_closure_call_arg()
    acc += ret_in_temp_closure_call_arg()
    acc += ret_in_closure_multi_arg_temp()
    acc
}
"#;
    let prog = parse(src).expect("parse early-return codegen test");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    // 1. Cranelift JIT: must compile cleanly and return 570
    let jit = taut_codegen::JitProgram::compile(&prog).expect("Cranelift JIT compile");
    assert_eq!(jit.call_0("main").expect("JIT main"), 570);

    // 2. LLVM AOT: must emit valid IR, compile at -O2, return 570, and leak 0 RC objects!
    let pid = std::process::id();
    let bin = std::env::temp_dir().join(format!("taut_early_ret_rhs_{}", pid));
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    let (_art, run) = compile_and_run_for_test(&prog, &bin, &opts).expect("LLVM AOT compile/run");
    let out = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success()
            && out.contains("main() => 570")
            && out.contains("live_objects=0"),
        "early-return in assign/call RHS failed in LLVM AOT:\nstdout={}\nstderr={}",
        out,
        String::from_utf8_lossy(&run.stderr)
    );
}

#[test]
fn evolve_round11_jit_aot_verifier_parity_for_if_sign_nested_match_two_ifaces_and_e0205() {
    use taut_syntax::parse;

    // Positive 3-way parity cases: Cranelift JIT, LLVM AOT -O2, and compiler Z3 verifier MUST agree!
    let positive_cases: [(&str, &str, i64, i64); 9] = [
        (
            "if_false_u64_then_i64_else",
            r#"
pub pure fn compute() Int {
    let a = wrapping { (-1).as!(UInt64) }
    let b = (0 + 0) + a
    if (if false { a } else { b }) > 0 { 7 } else { 0 }
}
"#,
            7,
            0,
        ),
        (
            "if_false_i64_then_u64_else",
            r#"
pub pure fn compute() Int {
    let a = wrapping { (-1).as!(UInt64) }
    let b = (0 + 0) + a
    if (if false { b } else { a }) > 0 { 7 } else { 0 }
}
"#,
            0,
            7,
        ),
        (
            "nested_match_option_rr_none",
            r#"
trait Eq { fn eq(self, other Self) Bool }
pub record R { x Int }
pub alias RR = R
impl Eq for R { pure fn eq(self, other R) Bool { false } }
impl Eq for RR { pure fn eq(self, other RR) Bool { true } }
pub pure fn pick(k Int, p Option[RR]) Int {
    let b R = R { x = 4 }
    let c = match k {
        1 => match p {
            Some(z) => z
            _ => b
        }
        _ => b
    }
    if c.eq(c) { 7 } else { 0 }
}
pub pure fn compute() Int { pick(2, None) }
"#,
            7,
            0,
        ),
        (
            "two_ifaces_other_first_method",
            r#"
trait Other { fn eq(self, other Self) Bool }
trait Eq { fn eq(self, other Self) Bool }
pub record R { x Int }
impl Other for R { pure fn eq(self, other R) Bool { true } }
impl Eq for R { pure fn eq(self, other R) Bool { false } }
pub pure fn compute() Int {
    let a = R { x = 1 }
    if a.eq(a) { 7 } else { 0 }
}
"#,
            7,
            0,
        ),
        (
            "two_ifaces_other_first_op",
            r#"
trait Other { fn eq(self, other Self) Bool }
trait Eq { fn eq(self, other Self) Bool }
pub record R { x Int }
impl Other for R { pure fn eq(self, other R) Bool { true } }
impl Eq for R { pure fn eq(self, other R) Bool { false } }
pub pure fn compute() Int {
    let a = R { x = 1 }
    if a == a { 7 } else { 0 }
}
"#,
            7,
            0,
        ),
        (
            "two_ifaces_eq_first_op",
            r#"
trait Other { fn eq(self, other Self) Bool }
trait Eq { fn eq(self, other Self) Bool }
pub record R { x Int }
impl Eq for R { pure fn eq(self, other R) Bool { false } }
impl Other for R { pure fn eq(self, other R) Bool { true } }
pub pure fn compute() Int {
    let a = R { x = 1 }
    if a == a { 7 } else { 0 }
}
"#,
            0,
            7,
        ),
        (
            "explicit_cast_opt_i8",
            r#"
pub pure fn take_opt(x Option[Int8]) Int { match x { Some(v) => v.as!(Int)  None => 0 } }
pub pure fn compute() Int { let a Option[Int8] = Some(1.as(Int8)); take_opt(a) }
"#,
            1,
            0,
        ),
        (
            "explicit_cast_tup_i8",
            r#"
pub pure fn take_tup(p (Int8, Int)) Int { (p.0.as!(Int)) + p.1 }
pub pure fn compute() Int { let t (Int8, Int) = (1.as(Int8), 2); take_tup(t) }
"#,
            3,
            0,
        ),
        (
            "explicit_cast_b_as_u64_eq_a",
            r#"
pub pure fn compute() Int {
    let a = wrapping { (-1).as!(UInt64) }
    let b = (0 + 0) + a
    if (wrapping { b.as!(UInt64) }) == a { 7 } else { 0 }
}
"#,
            7,
            0,
        ),
    ];

    for (idx, (label, shared_defs, expected, wrong)) in positive_cases.iter().enumerate() {
        let run_src = format!("{shared_defs}\npub fn main() Int {{ compute() }}\n");
        let prog = parse(&run_src).unwrap();
        let vrep = taut_verify::check_program(&prog);
        assert!(
            vrep.ok,
            "normal compiler must accept {label}: {:?}",
            vrep.diagnostics
        );
        // 1. Cranelift JIT
        {
            let _guard = PERCEUS_TEST_LOCK
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            let jit = taut_codegen::JitProgram::compile(&prog)
                .unwrap_or_else(|e| panic!("JIT compile failed for {label}: {e}"));
            assert_eq!(
                jit.call_0("main").unwrap(),
                *expected,
                "Cranelift JIT mismatch for {label}"
            );
        }

        // 2. LLVM AOT -O2
        let bin = std::env::temp_dir().join(format!(
            "taut_evolve_r11_parity_{}_{}_{}",
            idx,
            label,
            std::process::id()
        ));
        let opts = BuildOptions {
            opt_level: "O2".into(),
            ..Default::default()
        };
        let (_, run) = compile_and_run_for_test(&prog, &bin, &opts)
            .unwrap_or_else(|e| panic!("LLVM AOT failed for {label}: {e}"));
        let _ = fs::remove_file(&bin);
        assert!(run.status.success(), "LLVM AOT exited non-zero for {label}");
        let aot_out = String::from_utf8_lossy(&run.stdout);
        let first_line = aot_out.lines().next().unwrap_or("").trim();
        assert_eq!(
            first_line,
            format!("main() => {expected}"),
            "LLVM AOT -O2 mismatch for {label}: {aot_out}"
        );

        assert_verifier_and_mir_parity(shared_defs, *expected, *wrong, label);
    }

    // Negative parity cases: compiler MUST reject with E0205!
    for (label, body) in [
        (
            "opt_bool_none_to_i8",
            r#"
pub pure fn take_opt(x Option[Int8]) Int { match x { Some(v) => v.as!(Int)  None => 0 } }
pub pure fn compute() Int { let a Option[Bool] = None; take_opt(a) }
"#,
        ),
        (
            "res_i8_text_ok_to_i8_bool",
            r#"
pub pure fn take_res(r Result[Int8, Bool]) Int { match r { Ok(v) => v.as!(Int)  Err(_) => 0 } }
pub pure fn compute() Int { let r Result[Int8, Text] = Ok(1.as(Int8)); take_res(r) }
"#,
        ),
        (
            "opt_i8_untyped_some_1",
            r#"
pub pure fn take_opt(x Option[Int8]) Int { match x { Some(v) => v.as!(Int)  None => 0 } }
pub pure fn compute() Int { let a Option[Int8] = Some(1); take_opt(a) }
"#,
        ),
        (
            "tup_i8_untyped_1_2",
            r#"
pub pure fn take_tup(p (Int8, Int)) Int { (p.0.as!(Int)) + p.1 }
pub pure fn compute() Int { let t (Int8, Int) = (1, 2); take_tup(t) }
"#,
        ),
        (
            "compound_b_eq_a",
            r#"
pub pure fn compute() Int {
    let a = (-1).as!(UInt64)
    let b = (0 + 0) + a
    if b == a { 7 } else { 0 }
}
"#,
        ),
        (
            "compound_inline_eq_a",
            r#"
pub pure fn compute() Int {
    let a = (-1).as!(UInt64)
    if ((0 + 0) + a) == a { 7 } else { 0 }
}
"#,
        ),
    ] {
        let prog = parse(&format!("{body}\npub fn main() Int {{ compute() }}\n")).unwrap();
        let vrep = taut_verify::check_program(&prog);
        assert!(
            !vrep.ok && vrep.diagnostics.iter().any(|d| d.code == "E0205"),
            "normal compiler must reject {label} with E0205: {:?}",
            vrep.diagnostics
        );
    }
}


#[test]
fn evolve_round12_jit_aot_verifier_parity_for_tuple_match_if_none_let_tuple_ret_enum_and_match_i8() {
    use taut_syntax::parse;

    // Positive 3-way parity cases: Cranelift JIT, LLVM AOT -O2, and compiler Z3 verifier MUST agree!
    let positive_cases: [(&str, &str, i64, i64); 5] = [
        (
            "match_returning_tuple_dot0_alias_eq",
            r#"
trait Eq { fn eq(self, other Self) Bool }
pub record R { x Int }
pub alias RR = R
impl Eq for R { pure fn eq(self, other R) Bool { false } }
impl Eq for RR { pure fn eq(self, other RR) Bool { true } }
pub pure fn pick(p Option[RR]) Int {
    let b R = R { x = 4 }
    let t = match p {
        Some(z) => (z, 1)
        _ => (b, 1)
    }
    if t.0.eq(t.0) { 7 } else { 0 }
}
pub pure fn compute() Int { pick(None) }
"#,
            7,
            0,
        ),
        (
            "if_false_typed_none_else_some_b_alias_eq",
            r#"
trait Eq { fn eq(self, other Self) Bool }
pub record R { x Int }
pub alias RR = R
impl Eq for R { pure fn eq(self, other R) Bool { false } }
impl Eq for RR { pure fn eq(self, other RR) Bool { true } }
pub pure fn compute() Int {
    let a Option[RR] = None
    let b R = R { x = 4 }
    let t = if false { a } else { Some(b) }
    match t {
        Some(x) => if x.eq(x) { 7 } else { 0 }
        None => 0
    }
}
"#,
            7,
            0,
        ),
        (
            "match_first_arm_let_tuple_destructure_alias_eq",
            r#"
trait Eq { fn eq(self, other Self) Bool }
pub record R { x Int }
pub alias RR = R
impl Eq for R { pure fn eq(self, other R) Bool { false } }
impl Eq for RR { pure fn eq(self, other RR) Bool { true } }
pub pure fn pick(p Option[RR]) Int {
    let b R = R { x = 4 }
    let c = match p {
        Some(z) => {
            let (inner, _i) = (z, 1)
            inner
        }
        _ => b
    }
    if c.eq(c) { 7 } else { 0 }
}
pub pure fn compute() Int { pick(None) }
"#,
            7,
            0,
        ),
        (
            "enum_payload_explicit_i8_cast",
            r#"
pub enum Payload { Value(Int8) }
pub pure fn compute() Int {
    let p = Payload.Value(7.as(Int8))
    match p { Value(x) => x.as!(Int) }
}
"#,
            7,
            0,
        ),
        (
            "match_expected_i8_arg",
            r#"
pub pure fn id_i8(v Int8) Int { v.as!(Int) }
pub pure fn compute() Int {
    id_i8(match true {
        true => 3
        _ => 4
    })
}
"#,
            3,
            4,
        ),
    ];

    for (idx, (label, shared_defs, expected, wrong)) in positive_cases.iter().enumerate() {
        let run_src = format!("{shared_defs}\npub fn main() Int {{ compute() }}\n");
        let prog = parse(&run_src).unwrap();
        let vrep = taut_verify::check_program(&prog);
        assert!(
            vrep.ok,
            "normal compiler must accept {label}: {:?}",
            vrep.diagnostics
        );
        {
            let _guard = PERCEUS_TEST_LOCK
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            let jit = taut_codegen::JitProgram::compile(&prog)
                .unwrap_or_else(|e| panic!("JIT compile failed for {label}: {e}"));
            assert_eq!(
                jit.call_0("main").unwrap(),
                *expected,
                "Cranelift JIT mismatch for {label}"
            );
        }
        let bin = std::env::temp_dir().join(format!(
            "taut_evolve_r12_parity_{}_{}_{}",
            idx,
            label,
            std::process::id()
        ));
        let opts = BuildOptions {
            opt_level: "O2".into(),
            ..Default::default()
        };
        let (_, run) = compile_and_run_for_test(&prog, &bin, &opts)
            .unwrap_or_else(|e| panic!("LLVM AOT failed for {label}: {e}"));
        let _ = fs::remove_file(&bin);
        assert!(run.status.success(), "LLVM AOT exited non-zero for {label}");
        let aot_out = String::from_utf8_lossy(&run.stdout);
        assert_eq!(
            aot_out.lines().next().unwrap_or("").trim(),
            format!("main() => {expected}"),
            "LLVM AOT -O2 mismatch for {label}: {aot_out}"
        );

        assert_verifier_and_mir_parity(shared_defs, *expected, *wrong, label);
    }

    // Negative parity cases: compiler MUST reject with E0205!
    for (label, body) in [
        (
            "helper_ret_i64_as_i8",
            r#"
pub pure fn f(x Int64) Int8 { x }
pub pure fn compute() Int { f(7.as(Int64)).as!(Int) }
"#,
        ),
        (
            "helper_ret_tuple_i64_as_i8",
            r#"
pub pure fn f(x Int64) (Int8, Int) { (x, 1) }
pub pure fn compute() Int { f(7.as(Int64)).0.as!(Int) }
"#,
        ),
        (
            "helper_ret_opt_bool_as_opt_i8",
            r#"
pub pure fn f(x Option[Bool]) Option[Int8] { x }
pub pure fn compute() Int {
    let a Option[Bool] = None
    match f(a) { Some(v) => v.as!(Int)  None => 0 }
}
"#,
        ),
        (
            "enum_payload_i64_to_i8",
            r#"
pub enum Payload { Value(Int8) }
pub pure fn compute() Int {
    let p = Payload.Value(7.as(Int64))
    match p { Value(x) => x.as!(Int) }
}
"#,
        ),
        (
            "enum_payload_untyped_lit_to_i8",
            r#"
pub enum Payload { Value(Int8) }
pub pure fn compute() Int {
    let p = Payload.Value(7)
    match p { Value(x) => x.as!(Int) }
}
"#,
        ),
    ] {
        let prog = parse(&format!("{body}\npub fn main() Int {{ compute() }}\n")).unwrap();
        let vrep = taut_verify::check_program(&prog);
        assert!(
            !vrep.ok && vrep.diagnostics.iter().any(|d| d.code == "E0205"),
            "normal compiler must reject {label} with E0205: {:?}",
            vrep.diagnostics
        );
    }
}

#[test]
fn llvm_aot_checked_narrowing_cast_in_push_preserves_zero_cow_and_traps_oob() {
    // Regression test for PR-B1 (`11_int_hashmap` `cow_clones=199991` bug):
    // Default D-08 checked narrowing casts (`v as Int32`) split MIR basic blocks with a pure
    // trap-guard branch right between loading `self.xs` / `xs` and calling consuming `push`.
    // Both Pass C (`@taut_rc_take_slot` + cross-block `FreshOwned` move) and local `slot_move_outs`
    // MUST bridge single-predecessor pure trap-guard chains so `cow_clones == 0` & `live_objects == 0`,
    // while out-of-range casts STILL trap at runtime!
    let src = r#"
pub record Buf32 {
    xs List[Int32]
}

impl Buf32 {
    pub fn push_checked(inout self, v Int) {
        self.xs = push(self.xs, v.as!(Int32))
    }
}

pub fn push_local_checked(n Int, base Int) Int {
    var xs List[Int32] = []
    var i = 0
    while i < n {
        let v = base + i
        xs = push(xs, v.as!(Int32))
        i += 1
    }
    var sum = 0
    var k = 0
    while k < len(xs) {
        sum += xs[k].as!(Int)
        k += 1
    }
    sum
}

pub fn run_field_checked(n Int, base Int) Int {
    var b = Buf32 { xs = [] }
    var i = 0
    while i < n {
        b.push_checked(base + i)
        i += 1
    }
    var sum = 0
    var k = 0
    while k < len(b.xs) {
        sum += b.xs[k].as!(Int)
        k += 1
    }
    sum
}

pub fn main() Int {
    run_field_checked(1000, 1) + push_local_checked(1000, 1)
}
"#;
    let prog = parse(src).expect("parse checked cast zero-cow test");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    let pid = std::process::id();
    let bin = std::env::temp_dir().join(format!("taut_cast_push_zero_cow_{}", pid));
    let ir_path = std::env::temp_dir().join(format!("taut_cast_push_zero_cow_{}.ll", pid));
    let mut opts = BuildOptions {
        opt_level: "O3".into(),
        emit_ll_path: Some(ir_path.clone()),
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    let (_art, run) =
        compile_and_run_for_test(&prog, &bin, &opts).expect("LLVM AOT compile/run zero-cow");
    let ir = fs::read_to_string(&ir_path).expect("read LLVM IR");
    let _ = fs::remove_file(&ir_path);
    let out = String::from_utf8_lossy(&run.stdout);
    // sum(1..=1000) = 500500, x2 = 1001000
    assert!(
        run.status.success()
            && out.contains("main() => 1001000")
            && out.contains("cow_clones=0")
            && out.contains("live_objects=0"),
        "expected exact sum=1001000 with cow_clones=0 and live_objects=0:\nstdout={}\nstderr={}",
        out,
        String::from_utf8_lossy(&run.stderr)
    );
    // Confirm the checked narrowing cast WAS actually emitted (not folded away) in `push_checked`,
    // proving the trap-guard bridging pass actively bridged the split block!
    assert!(
        ir.contains("@taut_rt_overflow_trap") && ir.contains("@taut_rc_take_slot"),
        "expected both runtime cast trap and zero-COW @taut_rc_take_slot in LLVM IR"
    );

    // Negative control: out-of-range value passed into `push_checked` MUST still trap!
    let trap_src = r#"
pub record Buf32 {
    xs List[Int32]
}

impl Buf32 {
    pub fn push_checked(inout self, v Int) {
        self.xs = push(self.xs, v.as!(Int32))
    }
}

pub fn trigger(big Int) Int {
    var b = Buf32 { xs = [] }
    b.push_checked(big)
    len(b.xs)
}

pub fn main() Int {
    trigger(3000000000)
}
"#;
    let trap_prog = parse(trap_src).expect("parse checked cast trap test");
    let trap_rep = taut_verify::check_program(&trap_prog);
    assert!(trap_rep.ok, "trap test verify failed: {:?}", trap_rep.diagnostics);
    let trap_bin = std::env::temp_dir().join(format!("taut_cast_push_oob_trap_{}", pid));
    let mut trap_opts = BuildOptions {
        opt_level: "O3".into(),
        ..Default::default()
    };
    trap_opts.apply_verified_mir(&trap_rep.mir);
    let (_tart, trap_run) =
        compile_and_run_for_test(&trap_prog, &trap_bin, &trap_opts).expect("compile trap test");
    assert!(
        !trap_run.status.success(),
        "out-of-range `3000000000 as Int32` inside `self.xs = push(self.xs, v as Int32)` MUST trap!\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&trap_run.stdout),
        String::from_utf8_lossy(&trap_run.stderr)
    );
}
