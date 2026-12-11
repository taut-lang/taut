//! End-to-End Integration & Fail-Closed Tests for All 8 Kova → Taut Requirements:
//!   - P2-1 & P2-2: `--lib static` archiver auto-detect + `--lib shared --soname/--install-name` (LLVM & Kova)
//!   - P0-1 & P0-2: Kova `preserve(most)` cold trampolines, `br.cold`, flat 1B/2B/4B scalar lists,
//!                  `unique_local_lists` push-loop `(ptr, len, cap)` scalar promotion, `.kbc` + CLI parity
//!   - P1-4: `comptime` structured tables with custom `record` & `enum` + `impl` methods + `quote items`/`match_arms`
//!   - P1-2: Built-in `Bytes` endian read/write algebraic axioms (positive round-trip/frame + fail-closed overlap)
//!   - P1-1: Multi-list SoA `forall i in 0..n` frame preservation + multi-file package `--export-lean4`
//!   - P1-3: Fixed-size stack arrays `[T; N]` (L0 bounds, static OOB reject, `.len()`/`.is_empty()`,
//!           value isolation, 0 heap allocs on LLVM & Kova) + zero-copy `Slice[T]` views (`std.core`).

use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn taut_bin() -> &'static str {
    env!("CARGO_BIN_EXE_taut")
}

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "taut_kova_reqs_e2e_{}_{}",
        tag,
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn p2_shared_soname_install_name_and_static_archive_llvm_and_kova() {
    let dir = temp_dir("p2_lib");
    let src_path = dir.join("mylib.taut");
    let src = r#"
import std.ffi

@ffi.export("demo_add")
pub pure fn demo_add(a Int, b Int) Int
    requires a >= -1000 && a <= 1000 && b >= -1000 && b <= 1000
    ensures result == a + b
{
    a + b
}
"#;
    fs::write(&src_path, src).expect("write mylib.taut");

    // 1. LLVM `--lib static` archive build
    let static_ext = if cfg!(target_os = "windows") { "lib" } else { "a" };
    let static_out = dir.join(format!("libdemo_llvm.{}", static_ext));
    let out = Command::new(taut_bin())
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--backend",
            "llvm",
            "--lib",
            "static",
            "-o",
            static_out.to_str().unwrap(),
        ])
        .output()
        .expect("run taut build --lib static");
    assert!(
        out.status.success() && static_out.exists() && fs::metadata(&static_out).unwrap().len() > 0,
        "LLVM --lib static failed:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    // 2. LLVM `--lib shared` with `--install-name` / `--soname`
    let (shared_ext, flag, custom_id) = if cfg!(target_os = "macos") {
        ("dylib", "--install-name", "@rpath/libdemo_taut.dylib")
    } else if cfg!(target_os = "windows") {
        ("dll", "--soname", "demo_taut.dll")
    } else {
        ("so", "--soname", "libdemo_taut.so.1")
    };
    let shared_llvm = dir.join(format!("libdemo_llvm.{}", shared_ext));
    let out = Command::new(taut_bin())
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--backend",
            "llvm",
            "--lib",
            "shared",
            flag,
            custom_id,
            "-o",
            shared_llvm.to_str().unwrap(),
        ])
        .output()
        .expect("run taut build --lib shared --install-name/--soname");
    assert!(
        out.status.success() && shared_llvm.exists(),
        "LLVM --lib shared failed:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    if cfg!(target_os = "macos") {
        let otool = Command::new("otool")
            .args(["-D", shared_llvm.to_str().unwrap()])
            .output()
            .expect("otool -D");
        let otool_txt = String::from_utf8_lossy(&otool.stdout);
        assert!(
            otool_txt.contains(custom_id),
            "expected macOS install_name `{}` in otool -D output:\n{}",
            custom_id,
            otool_txt
        );
    } else if cfg!(target_os = "linux") {
        if let Ok(re) = Command::new("readelf")
            .args(["-d", shared_llvm.to_str().unwrap()])
            .output()
        {
            let txt = String::from_utf8_lossy(&re.stdout);
            assert!(
                txt.contains(custom_id),
                "expected ELF SONAME `{}` in readelf -d:\n{}",
                custom_id,
                txt
            );
        }
    }

    // 3. Kova `--lib shared` with `--install-name` / `--soname` (if kova is installed)
    if taut_kova::find_kova_binary().is_ok() {
        let shared_kova = dir.join(format!("libdemo_kova.{}", shared_ext));
        let kout = Command::new(taut_bin())
            .args([
                "build",
                src_path.to_str().unwrap(),
                "--backend",
                "kova",
                "--lib",
                "shared",
                flag,
                custom_id,
                "-o",
                shared_kova.to_str().unwrap(),
            ])
            .output()
            .expect("run taut build --backend kova --lib shared");
        assert!(
            kout.status.success() && shared_kova.exists(),
            "Kova --lib shared failed:\n{}\n{}",
            String::from_utf8_lossy(&kout.stdout),
            String::from_utf8_lossy(&kout.stderr)
        );
        if cfg!(target_os = "macos") {
            let otool = Command::new("otool")
                .args(["-D", shared_kova.to_str().unwrap()])
                .output()
                .expect("otool -D kova");
            let otool_txt = String::from_utf8_lossy(&otool.stdout);
            assert!(
                otool_txt.contains(custom_id),
                "expected Kova macOS install_name `{}` in otool -D:\n{}",
                custom_id,
                otool_txt
            );
        }
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn p0_kova_preserve_most_br_cold_flat_1b_2b_and_promoted_push_loop() {
    let dir = temp_dir("p0_kova_opt");
    let src_path = dir.join("flat_push.taut");
    let kir_path = dir.join("flat_push.kir");
    let src = r#"
pure fn run_compact_lists() Int {
    var u8s List[UInt8] = []
    var i16s List[Int16] = []
    var i = 0
    while i < 128 {
        u8s.push((i & 255) as UInt8)
        i16s.push((i * 3 - 200) as Int16)
        i += 1
    }
    var sum = 0
    var j = 0
    while j < 128 {
        if j < len(u8s) && j < len(i16s) {
            sum += (u8s[j] as Int) + (i16s[j] as Int)
        }
        j += 1
    }
    sum
}

pub fn main() Int {
    let r = run_compact_lists()
    print(r)
    r
}
"#;
    fs::write(&src_path, src).expect("write flat_push.taut");

    let dummy_obj = dir.join("flat_push.o");
    let emit_out = Command::new(taut_bin())
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--lib",
            "obj",
            "--emit-kir",
            kir_path.to_str().unwrap(),
            "-o",
            dummy_obj.to_str().unwrap(),
        ])
        .output()
        .expect("emit kir");
    assert!(
        emit_out.status.success(),
        "--emit-kir failed:\n{}\n{}",
        String::from_utf8_lossy(&emit_out.stdout),
        String::from_utf8_lossy(&emit_out.stderr)
    );
    let kir = fs::read_to_string(&kir_path).expect("read kir");
    assert!(
        kir.contains("preserve(most)"),
        "expected preserve(most) cold trampolines in KIR:\n{}",
        kir
    );
    assert!(
        kir.contains("br.cold"),
        "expected br.cold annotations in KIR:\n{}",
        kir
    );
    assert!(
        kir.contains("kova_taut_flat_u8_push") && kir.contains("kova_taut_flat_i16_push"),
        "expected 1B UInt8 and 2B Int16 flat scalar list lowering in KIR:\n{}",
        kir
    );
    assert!(
        kir.contains("%pl_p_") && kir.contains("%pl_len_") && kir.contains("%pl_cap_"),
        "expected promoted push-loop (ptr, len, cap) header block params in KIR:\n{}",
        kir
    );

    // LLVM AOT execution oracle
    let llvm_run = Command::new(taut_bin())
        .args(["run", "--backend", "aot", src_path.to_str().unwrap()])
        .output()
        .expect("run aot");
    assert!(
        llvm_run.status.success(),
        "LLVM AOT run failed:\n{}\n{}",
        String::from_utf8_lossy(&llvm_run.stdout),
        String::from_utf8_lossy(&llvm_run.stderr)
    );
    let llvm_out = String::from_utf8_lossy(&llvm_run.stdout);
    // sum_{i=0..127} (i + 3*i - 200) = 4*(127*128/2) - 128*200 = 32512 - 25600 = 6912
    assert!(
        llvm_out.contains("6912") && llvm_out.contains("live_objects=0"),
        "unexpected LLVM output:\n{}",
        llvm_out
    );

    // Kova execution parity (both in-process `.kbc` FFI and `KOVA_NO_FFI=1` CLI path)
    if taut_kova::find_kova_binary().is_ok() {
        for no_ffi in ["0", "1"] {
            let kova_bin = dir.join(format!("flat_push_kova_{}", no_ffi));
            let mut build_cmd = Command::new(taut_bin());
            build_cmd.args([
                "build",
                src_path.to_str().unwrap(),
                "--backend",
                "kova",
                "-o",
                kova_bin.to_str().unwrap(),
            ]);
            if no_ffi == "1" {
                build_cmd.env("KOVA_NO_FFI", "1");
            }
            let bout = build_cmd.output().expect("build kova");
            assert!(
                bout.status.success(),
                "Kova build (KOVA_NO_FFI={}) failed:\n{}\n{}",
                no_ffi,
                String::from_utf8_lossy(&bout.stdout),
                String::from_utf8_lossy(&bout.stderr)
            );
            let run = Command::new(&kova_bin).output().expect("exec kova bin");
            assert!(
                run.status.success(),
                "Kova exec (KOVA_NO_FFI={}) failed: {:?}",
                no_ffi,
                run.status
            );
            let kout = String::from_utf8_lossy(&run.stdout);
            assert!(
                kout.contains("6912"),
                "Kova output mismatch (KOVA_NO_FFI={}):\n{}",
                no_ffi,
                kout
            );
        }
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn p1_4_comptime_structured_tables_custom_record_and_enum() {
    let dir = temp_dir("p1_4_comptime");
    let src_path = dir.join("isa_table.taut");
    let src = r#"
import std.ffi

@ffi.repr(UInt8)
pub enum IsaOp {
    Add = 1
    Sub = 2
    Mul = 3
}

pub record OpMeta {
    tag Int
}

pub record OpRow {
    op IsaOp
    fn_name Text
    cost Int = 10
    meta OpMeta
}

impl OpRow {
    pub pure fn weighted_cost(self) Int {
        self.cost + self.meta.tag
    }
}

const OPS List[OpRow] = [
    OpRow { op = IsaOp.Add, fn_name = "eval_add", meta = OpMeta { tag = 1 } },
    OpRow { op = IsaOp.Sub, fn_name = "eval_sub", cost = 20, meta = OpMeta { tag = 2 } },
    OpRow { op = IsaOp.Mul, fn_name = "eval_mul", cost = 30, meta = OpMeta { tag = 3 } },
]

comptime {
    var out = []
    for row in OPS {
        let __unquote_fn = row.fn_name
        let w = row.weighted_cost()
        let is_add = if row.op == IsaOp.Add { 1 } else { 0 }
        let code = row.op as Int
        out.push(quote items {
            pub pure fn __unquote_fn(x Int) Int
                requires x >= 0 && x <= 100
                ensures result == x + unquote(w) + unquote(code) + unquote(is_add)
            {
                x + unquote(w) + unquote(code) + unquote(is_add)
            }
        })
    }
    out
}

pure fn op_cost(op IsaOp) Int {
    match op {
        comptime for row in OPS {
            unquote(row.op) => unquote(row.cost) + unquote(row.meta.tag)
        }
    }
}

pub fn main() Int {
    let a = eval_add(5)
    let b = eval_sub(5)
    let c = eval_mul(5)
    let d = op_cost(IsaOp.Add) + op_cost(IsaOp.Sub) + op_cost(IsaOp.Mul)
    let total = a + b + c + d
    print(total)
    total
}
"#;
    fs::write(&src_path, src).expect("write isa_table.taut");

    let chk = Command::new(taut_bin())
        .args(["check", src_path.to_str().unwrap()])
        .output()
        .expect("taut check");
    assert!(
        chk.status.success(),
        "taut check failed on comptime structured table:\n{}\n{}",
        String::from_utf8_lossy(&chk.stdout),
        String::from_utf8_lossy(&chk.stderr)
    );

    // Expected:
    // eval_add(5) = 5 + (10+1) + 1 + 1 = 18
    // eval_sub(5) = 5 + (20+2) + 2 + 0 = 29
    // eval_mul(5) = 5 + (30+3) + 3 + 0 = 41
    // d = 11 + 22 + 33 = 66
    // total = 18 + 29 + 41 + 66 = 154
    let run = Command::new(taut_bin())
        .args(["run", "--backend", "aot", src_path.to_str().unwrap()])
        .output()
        .expect("run aot");
    assert!(
        run.status.success(),
        "AOT run failed:\n{}\n{}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    let out = String::from_utf8_lossy(&run.stdout);
    assert!(
        out.contains("154") && (!out.contains("live_objects=") || out.contains("live_objects=0")),
        "unexpected comptime table output:\n{}",
        out
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn p1_2_bytes_endian_read_write_axioms_positive_and_fail_closed() {
    let dir = temp_dir("p1_2_bytes");
    let ok_path = dir.join("bytes_ok.taut");
    let ok_src = r#"
pure fn roundtrip_u16_le(x Int) Int
    requires x >= 0 && x <= 65535
    ensures result == x
{
    var b = Bytes.filled(8, 0)
    b.write_u16_le(2, x)
    b.read_u16_le(2) as Int
}

pure fn roundtrip_u32_le_and_frame(x Int, y Int) Int
    requires x >= 0 && x <= 4294967295 && y >= 0 && y <= 4294967295
    ensures result == x
{
    var b = Bytes.filled(16, 0)
    b.write_u32_le(0, x)
    b.write_u32_le(8, y)
    b.read_u32_le(0) as Int
}

pure fn roundtrip_u32_be(x Int) Int
    requires x >= 0 && x <= 4294967295
    ensures result == x
{
    var b = Bytes.filled(8, 0)
    b.write_u32_be(4, x)
    b.read_u32_be(4) as Int
}

pure fn roundtrip_push_u32_le(x Int) Int
    requires x >= 0 && x <= 4294967295
    ensures result == x
{
    var b = Bytes.new()
    b.push_u32_le(x)
    b.read_u32_le(0) as Int
}

pub fn main() Int {
    let r = roundtrip_u16_le(0x1234) + roundtrip_u32_be(0xABCD) + roundtrip_push_u32_le(0x55AA)
    print(r)
    r
}
"#;
    fs::write(&ok_path, ok_src).expect("write bytes_ok.taut");
    let chk = Command::new(taut_bin())
        .args(["check", ok_path.to_str().unwrap()])
        .output()
        .expect("check bytes_ok");
    assert!(
        chk.status.success(),
        "Bytes endian axioms should prove cleanly:\n{}\n{}",
        String::from_utf8_lossy(&chk.stdout),
        String::from_utf8_lossy(&chk.stderr)
    );

    // Fail-Closed negative test: overlapping write at offset 2 clobbers bytes [2..4] of offset 0!
    let bad_path = dir.join("bytes_bad.taut");
    let bad_src = r#"
pure fn clobbered_u32_le(x Int, y Int) Int
    requires x >= 0 && x <= 4294967295 && y >= 0 && y <= 4294967295
    ensures result == x
{
    var b = Bytes.filled(16, 0)
    b.write_u32_le(0, x)
    b.write_u32_le(2, y)
    b.read_u32_le(0) as Int
}
"#;
    fs::write(&bad_path, bad_src).expect("write bytes_bad.taut");
    let bad_chk = Command::new(taut_bin())
        .args(["check", bad_path.to_str().unwrap()])
        .output()
        .expect("check bytes_bad");
    assert!(
        !bad_chk.status.success(),
        "Overlapping write_u32_le MUST be rejected Fail-Closed!\n{}",
        String::from_utf8_lossy(&bad_chk.stdout)
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn p1_1_soa_arena_forall_frame_invariants_and_multifile_lean4_export() {
    let dir = temp_dir("p1_1_soa_lean4");
    let ok_path = dir.join("soa_ok.taut");
    let ok_src = r#"
record Arena {
    ops List[Int]
    flags List[Int]
}

pure fn fill_ops_preserving_flags(n Int, flag0 Int) Int
    requires n >= 1 && n <= 32
    ensures result == flag0 + (n - 1) * 2
{
    var a = Arena { ops = [], flags = [flag0, 7] }
    var k = 0
    while k < n
        invariant k >= 0 && k <= n
        invariant len(a.ops) == k
        invariant len(a.flags) == 2
        invariant a.flags[0] == flag0
        invariant forall i in 0..k { a.ops[i] == i * 2 }
    {
        a.ops.push(k * 2)
        k += 1
    }
    a.flags[0] + a.ops[n - 1]
}
"#;
    fs::write(&ok_path, ok_src).expect("write soa_ok.taut");
    let chk = Command::new(taut_bin())
        .args(["check", ok_path.to_str().unwrap()])
        .output()
        .expect("check soa_ok");
    assert!(
        chk.status.success(),
        "SoA forall + sibling frame invariant should prove cleanly:\n{}\n{}",
        String::from_utf8_lossy(&chk.stdout),
        String::from_utf8_lossy(&chk.stderr)
    );

    // Fail-Closed negative test: mutating `a.flags[0]` breaks frame invariant `a.flags[0] == flag0`
    let bad_path = dir.join("soa_bad.taut");
    let bad_src = r#"
record Arena {
    ops List[Int]
    flags List[Int]
}

pure fn mutate_sibling_breaks_frame(flag0 Int) Int
    ensures result == flag0
{
    var a = Arena { ops = [1, 2], flags = [flag0, 7] }
    a.flags[0] = flag0 + 1
    a.flags[0]
}
"#;
    fs::write(&bad_path, bad_src).expect("write soa_bad.taut");
    let bad_chk = Command::new(taut_bin())
        .args(["check", bad_path.to_str().unwrap()])
        .output()
        .expect("check soa_bad");
    assert!(
        !bad_chk.status.success(),
        "Mutating sibling SoA field MUST reject false frame postcondition!\n{}",
        String::from_utf8_lossy(&bad_chk.stdout)
    );

    // Multi-file package `--export-lean4` with pure `impl` methods & cross-subpackage same-name functions
    let pkg_dir = dir.join("multipkg");
    fs::create_dir_all(pkg_dir.join("alpha")).expect("mkdir alpha");
    fs::create_dir_all(pkg_dir.join("beta")).expect("mkdir beta");
    fs::write(
        pkg_dir.join("taut.toml"),
        "[package]\nname = \"multipkg\"\nversion = \"0.1.0\"\n",
    )
    .expect("write taut.toml");
    fs::write(
        pkg_dir.join("alpha/alpha.taut"),
        r#"
pub record Counter {
    val Int
}

impl Counter {
    pub pure fn inc(self) Int
        requires self.val >= 0 && self.val <= 100
        ensures result == self.val + 1
    {
        self.val + 1
    }
}

pub pure fn helper(x Int) Int
    requires x >= 0 && x <= 100
    ensures result == x + 10
{
    x + 10
}
"#,
    )
    .expect("write alpha/alpha.taut");
    fs::write(
        pkg_dir.join("beta/beta.taut"),
        r#"
pub pure fn helper(x Int) Int
    requires x >= 0 && x <= 100
    ensures result == x + 20
{
    x + 20
}
"#,
    )
    .expect("write beta/beta.taut");
    fs::write(
        pkg_dir.join("main.taut"),
        r#"
import alpha
import beta

pub pure fn combine(x Int) Int
    requires x >= 0 && x <= 100
    ensures result == 2 * x + 30
{
    alpha.helper(x) + beta.helper(x)
}
"#,
    )
    .expect("write main.taut");

    let lean_out_dir = dir.join("lean4_out");
    let lexp = Command::new(taut_bin())
        .args([
            "check",
            pkg_dir.join("main.taut").to_str().unwrap(),
            "--export-lean4",
            lean_out_dir.to_str().unwrap(),
        ])
        .output()
        .expect("taut check --export-lean4 multipkg");
    let lean_spec = lean_out_dir.join("TautSpec.lean");
    assert!(
        lexp.status.success() && lean_spec.exists(),
        "multi-file --export-lean4 failed:\n{}\n{}",
        String::from_utf8_lossy(&lexp.stdout),
        String::from_utf8_lossy(&lexp.stderr)
    );
    let lean_src = fs::read_to_string(&lean_spec).expect("read TautSpec.lean");
    assert!(
        lean_src.contains("def Counter_inc") && lean_src.contains("def combine"),
        "expected exported impl method Counter_inc and combine in Lean 4 output:\n{}",
        lean_src
    );
    assert!(
        lean_src.contains("def helper ")
            && (lean_src.contains("def __p") || lean_src.contains("beta__helper"))
            && lean_src.contains("taut_obl_Counter_inc_ensures_0")
            && lean_src.contains("omega"),
        "expected multi-package disambiguated helpers and synthesized Lean 4 proofs:\n{}",
        lean_src
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn p1_3_fixed_stack_arrays_zero_heap_bounds_and_value_semantics() {
    let dir = temp_dir("p1_3_arrays");
    let ok_path = dir.join("stack_arr.taut");
    let kir_path = dir.join("stack_arr.kir");
    let ok_src = r#"
pure fn stack_array_work(k Int) Int
    requires k >= 0 && k < 16
    ensures result == 16 + 32 + 100 + 42 + 99 + 7
{
    var a [Int32; 16] = [0i32; 16]
    var bytes [UInt8; 32] = [7u8; 32]
    var i = 0
    while i < a.len() {
        a[i] = (i * 2) as Int32
        i += 1
    }
    a[k] = 42i32
    var b = a
    b[k] = 99i32
    let iso_bonus = if a[k] == 42i32 && b[k] == 99i32 && !a.is_empty() { 100 } else { 0 }
    a.len() + bytes.len() + iso_bonus + (a[k] as Int) + (b[k] as Int) + (bytes[15] as Int)
}

pub fn main() Int {
    let r = stack_array_work(3)
    print(r)
    r
}
"#;
    fs::write(&ok_path, ok_src).expect("write stack_arr.taut");

    // 1. Verifier proves bounds & postconditions cleanly
    let chk = Command::new(taut_bin())
        .args(["check", ok_path.to_str().unwrap()])
        .output()
        .expect("check stack_arr");
    assert!(
        chk.status.success(),
        "stack_arr verification failed:\n{}\n{}",
        String::from_utf8_lossy(&chk.stdout),
        String::from_utf8_lossy(&chk.stderr)
    );

    // 2. Emit KIR and verify `stack_array_work` uses `stack_slot.noescape` with ZERO heap list alloc calls!
    let dummy_obj = dir.join("stack_arr.o");
    let emit_out = Command::new(taut_bin())
        .args([
            "build",
            ok_path.to_str().unwrap(),
            "--lib",
            "obj",
            "--emit-kir",
            kir_path.to_str().unwrap(),
            "-o",
            dummy_obj.to_str().unwrap(),
        ])
        .output()
        .expect("emit kir stack_arr");
    assert!(
        emit_out.status.success(),
        "--emit-kir stack_arr failed:\n{}\n{}",
        String::from_utf8_lossy(&emit_out.stdout),
        String::from_utf8_lossy(&emit_out.stderr)
    );
    let kir = fs::read_to_string(&kir_path).expect("read stack_arr.kir");
    assert!(
        kir.contains("%sarr_") && kir.contains("stack_slot.noescape.ptr<as0>"),
        "expected zero-heap stack_slot.noescape for [T; N] in KIR:\n{}",
        kir
    );
    assert!(
        !kir.contains("kova_taut_flat_i32_list_new")
            && !kir.contains("kova_taut_flat_u8_list_new")
            && !kir.contains("kova_taut_list_new"),
        "stack_array_work must NOT heap-allocate lists in KIR:\n{}",
        kir
    );

    // 3. Execute on LLVM AOT and verify ZERO heap allocations (`allocs=0`) and exact result (296)
    let llvm_run = Command::new(taut_bin())
        .args(["run", "--backend", "aot", ok_path.to_str().unwrap()])
        .output()
        .expect("run aot stack_arr");
    assert!(
        llvm_run.status.success(),
        "LLVM AOT stack_arr failed:\n{}\n{}",
        String::from_utf8_lossy(&llvm_run.stdout),
        String::from_utf8_lossy(&llvm_run.stderr)
    );
    let llvm_out = String::from_utf8_lossy(&llvm_run.stdout);
    assert!(
        llvm_out.contains("296") && llvm_out.contains("live_objects=0"),
        "unexpected LLVM stack_arr output:\n{}",
        llvm_out
    );

    // 4. Execute on Kova native backend (if installed) and assert exact parity!
    if taut_kova::find_kova_binary().is_ok() {
        let kova_bin = dir.join("stack_arr_kova");
        let bout = Command::new(taut_bin())
            .args([
                "build",
                ok_path.to_str().unwrap(),
                "--backend",
                "kova",
                "-o",
                kova_bin.to_str().unwrap(),
            ])
            .output()
            .expect("build kova stack_arr");
        assert!(
            bout.status.success(),
            "Kova stack_arr build failed:\n{}\n{}",
            String::from_utf8_lossy(&bout.stdout),
            String::from_utf8_lossy(&bout.stderr)
        );
        let run = Command::new(&kova_bin).output().expect("exec kova stack_arr");
        assert!(run.status.success());
        let kout = String::from_utf8_lossy(&run.stdout);
        assert!(kout.contains("296"), "Kova stack_arr mismatch:\n{}", kout);
    }

    // 5. Fail-Closed negative test: static out-of-bounds write `a[16] = 1i32` MUST be rejected with E0410
    let bad_path = dir.join("stack_arr_oob.taut");
    let bad_src = r#"
pure fn oob_write() Int {
    var a [Int32; 16] = [0i32; 16]
    a[16] = 1i32
    a[0] as Int
}
"#;
    fs::write(&bad_path, bad_src).expect("write stack_arr_oob.taut");
    let bad_chk = Command::new(taut_bin())
        .args(["check", bad_path.to_str().unwrap()])
        .output()
        .expect("check stack_arr_oob");
    let bad_combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&bad_chk.stdout),
        String::from_utf8_lossy(&bad_chk.stderr)
    );
    assert!(
        !bad_chk.status.success() && bad_combined.contains("E0410"),
        "OOB fixed array write MUST fail with E0410:\n{}",
        bad_combined
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn p1_3_zero_copy_slice_views_mvs_isolation_and_bounds() {
    let dir = temp_dir("p1_3_slice");
    let ok_path = dir.join("slice_ok.taut");
    let ok_src = r#"
import std.core.{Slice}

pub fn main() Int {
    var xs List[Int] = [10, 20, 30, 40, 50, 60]
    let sl = Slice.from_range(xs, 1, 4)
    let sub = sl.subrange(1, 2)
    let dyn_sl = xs.as_slice(1, 5)
    let (left, right) = dyn_sl.split_at(2)
    let v_idx = sl[0] + sub.get(0) + sub.get(1) + left.len() + right.len()

    // Mutate original list: Perceus MVS CoW guarantees existing slices stay isolated!
    xs[2] = 999
    let after_mut = sub.get(0) + xs[2]
    let out = v_idx + after_mut
    print(out)
    out
}
"#;
    fs::write(&ok_path, ok_src).expect("write slice_ok.taut");

    // Expected:
    // sl = [20, 30, 40, 50], sub = [30, 40], left.len = 2, right.len = 2
    // v_idx = 20 + 30 + 40 + 2 + 2 = 94
    // xs[2] = 999 => sub.get(0) still 30 (MVS CoW!), after_mut = 30 + 999 = 1029
    // out = 94 + 1029 = 1123
    let chk = Command::new(taut_bin())
        .args(["check", ok_path.to_str().unwrap()])
        .output()
        .expect("check slice_ok");
    assert!(
        chk.status.success(),
        "Slice[T] verification failed:\n{}\n{}",
        String::from_utf8_lossy(&chk.stdout),
        String::from_utf8_lossy(&chk.stderr)
    );

    let llvm_run = Command::new(taut_bin())
        .args(["run", "--backend", "aot", ok_path.to_str().unwrap()])
        .output()
        .expect("run aot slice_ok");
    assert!(
        llvm_run.status.success(),
        "LLVM AOT slice_ok failed:\n{}\n{}",
        String::from_utf8_lossy(&llvm_run.stdout),
        String::from_utf8_lossy(&llvm_run.stderr)
    );
    let llvm_out = String::from_utf8_lossy(&llvm_run.stdout);
    assert!(
        llvm_out.contains("1123") && llvm_out.contains("live_objects=0"),
        "unexpected LLVM slice_ok output:\n{}",
        llvm_out
    );

    if taut_kova::find_kova_binary().is_ok() {
        let kova_bin = dir.join("slice_ok_kova");
        let bout = Command::new(taut_bin())
            .args([
                "build",
                ok_path.to_str().unwrap(),
                "--backend",
                "kova",
                "-o",
                kova_bin.to_str().unwrap(),
            ])
            .output()
            .expect("build kova slice_ok");
        assert!(
            bout.status.success(),
            "Kova slice_ok build failed:\n{}\n{}",
            String::from_utf8_lossy(&bout.stdout),
            String::from_utf8_lossy(&bout.stderr)
        );
        let run = Command::new(&kova_bin).output().expect("exec kova slice_ok");
        assert!(run.status.success());
        let kout = String::from_utf8_lossy(&run.stdout);
        assert!(kout.contains("1123"), "Kova slice_ok mismatch:\n{}", kout);
    }

    // Fail-Closed negative test: invalid Slice.from_range bounds MUST be rejected statically
    let bad_path = dir.join("slice_bad.taut");
    let bad_src = r#"
import std.core.{Slice}

pure fn bad_slice(xs List[Int]) Slice[Int] {
    Slice.from_range(xs, 0, len(xs) + 1)
}
"#;
    fs::write(&bad_path, bad_src).expect("write slice_bad.taut");
    let bad_chk = Command::new(taut_bin())
        .args(["check", bad_path.to_str().unwrap()])
        .output()
        .expect("check slice_bad");
    assert!(
        !bad_chk.status.success(),
        "Invalid Slice.from_range bounds MUST fail verification!\n{}",
        String::from_utf8_lossy(&bad_chk.stdout)
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn kova_pr220_lean4_export_std_arena_handle_and_transitive_types() {
    let dir = temp_dir("pr220_lean4_handle");

    // Case A: Imports `std.collections` (which has `@derive(Eq, Hash) pub record Handle`), without
    // referencing `Handle` in user code -> synthetic `Handle_eq` MUST NOT leak into TautSpec.lean!
    let case_a = dir.join("case_a.taut");
    fs::write(
        &case_a,
        r#"
import std.collections

pub pure fn inc_safe(x Int) Int
    requires x >= 0 && x <= 100
    ensures result == x + 1
{
    x + 1
}
"#,
    )
    .expect("write case_a.taut");
    let out_a = dir.join("lean_a");
    let cmd_a = Command::new(taut_bin())
        .args([
            "check",
            case_a.to_str().unwrap(),
            "--export-lean4",
            out_a.to_str().unwrap(),
        ])
        .output()
        .expect("export lean4 case_a");
    assert!(
        cmd_a.status.success(),
        "case_a --export-lean4 failed:\n{}\n{}",
        String::from_utf8_lossy(&cmd_a.stdout),
        String::from_utf8_lossy(&cmd_a.stderr)
    );
    let spec_a = fs::read_to_string(out_a.join("TautSpec.lean")).expect("read case_a TautSpec.lean");
    assert!(
        !spec_a.contains("def Handle_eq"),
        "stdlib @derive(Eq) for unused Handle must NOT leak into TautSpec.lean:\n{}",
        spec_a
    );

    // Case B: User pure function & record explicitly reference imported `std.collections.Handle`
    // -> `structure Handle` MUST be automatically emitted before any user decl referencing it!
    let case_b = dir.join("case_b.taut");
    fs::write(
        &case_b,
        r#"
import std.collections.{Handle}

pub record NodeRef {
    h Handle
    tag Int
}

pub pure fn node_idx(n NodeRef) Int
    requires n.h.index >= 0 && n.h.index <= 1000
    ensures result == n.h.index + 1
{
    n.h.index + 1
}
"#,
    )
    .expect("write case_b.taut");
    let out_b = dir.join("lean_b");
    let cmd_b = Command::new(taut_bin())
        .args([
            "check",
            case_b.to_str().unwrap(),
            "--export-lean4",
            out_b.to_str().unwrap(),
        ])
        .output()
        .expect("export lean4 case_b");
    assert!(
        cmd_b.status.success(),
        "case_b --export-lean4 failed:\n{}\n{}",
        String::from_utf8_lossy(&cmd_b.stdout),
        String::from_utf8_lossy(&cmd_b.stderr)
    );
    let spec_b = fs::read_to_string(out_b.join("TautSpec.lean")).expect("read case_b TautSpec.lean");
    let pos_handle = spec_b
        .find("structure Handle where")
        .unwrap_or_else(|| panic!("expected `structure Handle where` in TautSpec.lean:\n{}", spec_b));
    let pos_noderef = spec_b
        .find("structure NodeRef where")
        .unwrap_or_else(|| panic!("expected `structure NodeRef where` in TautSpec.lean:\n{}", spec_b));
    assert!(
        pos_handle < pos_noderef,
        "structure Handle must be emitted BEFORE structure NodeRef:\n{}",
        spec_b
    );

    // If Lean 4 is installed locally, machine-check BOTH exported TautSpec.lean files!
    if Command::new("lean").arg("--version").output().is_ok_and(|o| o.status.success()) {
        for (label, path) in [
            ("case_a", out_a.join("TautSpec.lean")),
            ("case_b", out_b.join("TautSpec.lean")),
        ] {
            let lchk = Command::new("lean").arg(&path).output().expect("run lean");
            assert!(
                lchk.status.success(),
                "lean4 machine-check failed for {}:\n{}\n{}",
                label,
                String::from_utf8_lossy(&lchk.stdout),
                String::from_utf8_lossy(&lchk.stderr)
            );
        }
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn kova_pr220_record_default_fields_verified_and_parity_across_all_backends() {
    let dir = temp_dir("pr220_rec_defaults");
    let ok_path = dir.join("rec_defaults.taut");
    let ok_src = r#"
pub record VRegInfo {
    id Int
    reg_num Int = -1
    inlined_sites List[Int] = []
    active Bool = true
    label Text = "unassigned"
    weight Float = -2.5
} where reg_num >= -1

pub pure fn make_default_vreg(id Int) VRegInfo
    ensures result.id == id && result.reg_num == -1 && len(result.inlined_sites) == 0
{
    VRegInfo { id = id }
}

pub fn main() Int {
    var v = make_default_vreg(7)
    let before_len = len(v.inlined_sites)
    v.inlined_sites.push(42)
    v.inlined_sites.push(58)
    let after_len = len(v.inlined_sites)
    let site_sum = v.inlined_sites[0] + v.inlined_sites[1]
    let lbl_ok = if v.label == "unassigned" && v.active && v.weight < -2.0 { 1000 } else { 0 }
    // Expected: id(7) + reg_num(-1) + before_len(0) + after_len(2) + site_sum(100) + lbl_ok(1000) = 1108
    let ans = v.id + v.reg_num + before_len + after_len + site_sum + lbl_ok
    print(ans)
    ans
}
"#;
    fs::write(&ok_path, ok_src).expect("write rec_defaults.taut");

    // 1. Verifier MUST prove `ensures result.reg_num == -1 && len(result.inlined_sites) == 0`
    //    AND `where reg_num >= -1`!
    let chk = Command::new(taut_bin())
        .args(["check", ok_path.to_str().unwrap()])
        .output()
        .expect("check rec_defaults");
    assert!(
        chk.status.success(),
        "rec_defaults verification failed:\n{}\n{}",
        String::from_utf8_lossy(&chk.stdout),
        String::from_utf8_lossy(&chk.stderr)
    );

    // 2. Exact parity across MIR, JIT, and LLVM AOT (with live_objects=0)!
    for backend in ["mir", "jit", "aot"] {
        let out = Command::new(taut_bin())
            .args(["run", "--backend", backend, ok_path.to_str().unwrap()])
            .output()
            .expect("run rec_defaults");
        assert!(
            out.status.success(),
            "backend `{}` failed on rec_defaults:\n{}\n{}",
            backend,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            stdout.contains("1108"),
            "backend `{}` wrong output (expected 1108):\n{}",
            backend,
            stdout
        );
        if backend == "aot" {
            assert!(
                stdout.contains("live_objects=0"),
                "LLVM AOT leaked objects:\n{}",
                stdout
            );
        }
    }

    // 3. Exact parity on Kova native backend!
    if taut_kova::find_kova_binary().is_ok() {
        let kova_bin = dir.join("rec_defaults_kova");
        let bout = Command::new(taut_bin())
            .args([
                "build",
                ok_path.to_str().unwrap(),
                "--backend",
                "kova",
                "-o",
                kova_bin.to_str().unwrap(),
            ])
            .output()
            .expect("build kova rec_defaults");
        assert!(
            bout.status.success(),
            "Kova build failed on rec_defaults:\n{}\n{}",
            String::from_utf8_lossy(&bout.stdout),
            String::from_utf8_lossy(&bout.stderr)
        );
        let run = Command::new(&kova_bin).output().expect("exec kova rec_defaults");
        assert!(run.status.success());
        let kout = String::from_utf8_lossy(&run.stdout);
        assert!(
            kout.contains("1108"),
            "Kova rec_defaults mismatch (expected 1108):\n{}",
            kout
        );
    }

    // 4. Fail-Closed negative test: bad default violating record `where` invariant MUST fail `taut check`!
    let bad_path = dir.join("rec_defaults_bad.taut");
    fs::write(
        &bad_path,
        r#"
record PositiveRec {
    x Int = -5
} where x >= 0

pub fn bad() PositiveRec {
    PositiveRec {}
}
"#,
    )
    .expect("write rec_defaults_bad.taut");
    let bad_chk = Command::new(taut_bin())
        .args(["check", bad_path.to_str().unwrap()])
        .output()
        .expect("check rec_defaults_bad");
    assert!(
        !bad_chk.status.success(),
        "Record literal using a default value violating `where` invariant MUST fail check!\n{}",
        String::from_utf8_lossy(&bad_chk.stdout)
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn kova_pr220_record_mvs_cow_nested_list_inout_and_unique_loop_zero_alloc() {
    let dir = temp_dir("pr220_rec_mvs");
    let src_path = dir.join("rec_mvs.taut");
    let kir_path = dir.join("rec_mvs.kir");
    let src = r#"
pub record Inner {
    x Int
}

impl Inner {
    pub fn bump(inout self, delta Int) {
        self.x += delta
    }
}

pub record FuncItem {
    name Text
    score Int
    tags List[Int]
    sub Inner
}

pub record ModItem {
    funcs List[FuncItem]
}

fn bump_func(inout f FuncItem) {
    f.score += 100
    f.tags.push(77)
}

fn sneaky_inout(inout f FuncItem) Int {
    let snap = f
    f.score = 777
    snap.score
}

pure fn hot_unique_loop(n Int) Int
    requires n >= 0 && n <= 1000
{
    var st = Inner { x = 0 }
    var i = 0
    while i < n {
        st.x += 1
        i += 1
    }
    st.x
}

pub fn main() Int {
    // 1. Exact Kova thinlto repro: extract record from nested List[ModItem] -> funcs[j], mutate fields + nested List
    let f0 = FuncItem { name = "orig", score = 10, tags = [1, 2], sub = Inner { x = 5 } }
    let m0 = ModItem { funcs = [f0] }
    var mods List[ModItem] = [m0]
    var copy_f = mods[0].funcs[0]
    copy_f.name = "renamed"
    copy_f.score = 99
    copy_f.tags.push(99)
    copy_f.sub.bump(20)
    let c1 = if mods[0].funcs[0].name == "orig"
        && mods[0].funcs[0].score == 10
        && len(mods[0].funcs[0].tags) == 2
        && mods[0].funcs[0].sub.x == 5
        && copy_f.name == "renamed"
        && copy_f.score == 99
        && len(copy_f.tags) == 3
        && copy_f.sub.x == 25
    { 1 } else { 0 }

    // 2. Local record copy + inout free function mutation
    var r1 = FuncItem { name = "a", score = 10, tags = [3], sub = Inner { x = 1 } }
    var r2 = r1
    bump_func(r2)
    let c2 = if r1.score == 10 && len(r1.tags) == 1 && r2.score == 110 && len(r2.tags) == 2 {
        10
    } else {
        0
    }

    // 3. Sneaky inout function that snapshots `self` internally before mutating
    var r3 = FuncItem { name = "b", score = 42, tags = [8], sub = Inner { x = 2 } }
    let old_s = sneaky_inout(r3)
    let c3 = if old_s == 42 && r3.score == 777 { 100 } else { 0 }

    // 4. Record mutated & pushed into a list on every loop iteration (must keep distinct snapshots!)
    var st = Inner { x = 0 }
    var hist List[Inner] = []
    var i = 0
    while i < 4 {
        st.x += 1
        hist.push(st)
        i += 1
    }
    let c4 = if hist[0].x == 1 && hist[1].x == 2 && hist[2].x == 3 && hist[3].x == 4 {
        1000
    } else {
        0
    }

    // 5. Aliased record extracted from nested List mutated 5,000 times in a loop:
    //    MUST clone ONCE on iteration 0 (`O(N)` total time, zero `O(N^2)` CoW blowup) while keeping `mods[0].funcs[0]` untouched!
    var loop_f = mods[0].funcs[0]
    var k = 0
    while k < 5000 {
        loop_f.tags.push(k)
        k += 1
    }
    let c_loop_alias = if len(mods[0].funcs[0].tags) == 2 && len(loop_f.tags) == 5002 && loop_f.tags[5001] == 4999 {
        100000
    } else {
        0
    }

    // 6. Local List copy MVS CoW (`var lb = la; la[0] = 99` must leave `lb[0]` untouched!)
    var la List[Int] = [11, 22]
    var lb = la
    la[0] = 99
    let c_list = if lb[0] == 11 && la[0] == 99 { 10000 } else { 0 }

    // 7. Uniquely-owned hot record loop stays fast & exact
    let c5 = hot_unique_loop(50)
    let ans = c1 + c2 + c3 + c4 + c5 + c_list + c_loop_alias
    print(ans)
    ans
}
"#;
    fs::write(&src_path, src).expect("write rec_mvs.taut");

    // 1. Emit KIR and verify `hot_unique_loop` stays ZERO-ALLOC in-place (no `kova_taut_alloc_words` inside)!
    let dummy_obj = dir.join("rec_mvs.o");
    let emit = Command::new(taut_bin())
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--lib",
            "obj",
            "--emit-kir",
            kir_path.to_str().unwrap(),
            "-o",
            dummy_obj.to_str().unwrap(),
        ])
        .output()
        .expect("emit kir rec_mvs");
    assert!(
        emit.status.success(),
        "--emit-kir rec_mvs failed:\n{}\n{}",
        String::from_utf8_lossy(&emit.stdout),
        String::from_utf8_lossy(&emit.stderr)
    );
    let kir = fs::read_to_string(&kir_path).expect("read rec_mvs.kir");
    if let Some(fn_start) = kir.find("fn @taut_fn_hot_unique_loop(") {
        let rest = &kir[fn_start..];
        let fn_end = rest.find("\n}\n").unwrap_or(rest.len());
        let fn_body = &rest[..fn_end];
        assert!(
            !fn_body.contains("@kova_taut_alloc_words"),
            "hot_unique_loop MUST mutate uniquely-owned record in-place with ZERO heap allocations:\n{}",
            fn_body
        );
    }

    // 2. Run on LLVM AOT (expected 1 + 10 + 100 + 1000 + 50 + 10000 + 100000 = 111161, live_objects=0)
    let aot = Command::new(taut_bin())
        .args(["run", "--backend", "aot", src_path.to_str().unwrap()])
        .output()
        .expect("run aot rec_mvs");
    assert!(
        aot.status.success(),
        "LLVM AOT rec_mvs failed:\n{}\n{}",
        String::from_utf8_lossy(&aot.stdout),
        String::from_utf8_lossy(&aot.stderr)
    );
    let aot_out = String::from_utf8_lossy(&aot.stdout);
    assert!(
        aot_out.contains("111161") && aot_out.contains("live_objects=0"),
        "LLVM AOT rec_mvs unexpected output:\n{}",
        aot_out
    );

    // 3. Build & run on Kova native backend (must match 111161 identically!)
    if taut_kova::find_kova_binary().is_ok() {
        let kova_bin = dir.join("rec_mvs_kova");
        let bout = Command::new(taut_bin())
            .args([
                "build",
                src_path.to_str().unwrap(),
                "--backend",
                "kova",
                "-o",
                kova_bin.to_str().unwrap(),
            ])
            .output()
            .expect("build kova rec_mvs");
        assert!(
            bout.status.success(),
            "Kova build rec_mvs failed:\n{}\n{}",
            String::from_utf8_lossy(&bout.stdout),
            String::from_utf8_lossy(&bout.stderr)
        );
        let run = Command::new(&kova_bin).output().expect("exec kova rec_mvs");
        assert!(run.status.success());
        let kout = String::from_utf8_lossy(&run.stdout);
        assert!(
            kout.contains("111161"),
            "Kova rec_mvs mismatch (expected 111161):\n{}",
            kout
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wasmvm_core3_bug1_mir_u64_list_and_nested_record_field_propagation() {
    let dir = temp_dir("core3_bug1_u64");
    let src_path = dir.join("u64_prop.taut");
    let src = r#"
record Limits {
    min UInt64
    max UInt64
}

record Mem {
    limits Limits
}

record State {
    stack_lo List[UInt64]
    memories List[Mem]
}

pure fn get_opt_u64(v UInt64) Result[UInt64, Text] {
    Ok(v)
}

pure fn run_checks() Result[Int, Text] {
    let hi = 0xFFFFFFFFFFFFFFFFu64
    let mid = 0x8000000000000000u64
    let st = State {
        stack_lo = [hi, 0u64, mid, 2u64],
        memories = [Mem { limits = Limits { min = hi, max = 10u64 } }],
    }
    var score = 0
    // 1. List[UInt64] indexing: 0xFFFF...FFFF < 0 MUST be false (unsigned!)
    if !(st.stack_lo[0] < st.stack_lo[1]) { score += 1 }
    if st.stack_lo[0] > st.stack_lo[1] { score += 10 }
    if (st.stack_lo[2] >> 63u64) == 1u64 { score += 100 }
    let d_u = st.stack_lo[3]
    if d_u != 0u64 && (st.stack_lo[2] / d_u) == 0x4000000000000000u64 { score += 1000 }
    // 2. Nested Record.UInt64 field via List[Mem]
    if st.memories[0].limits.min > st.memories[0].limits.max { score += 10000 }
    // 3. Tuple & Try (?) & Match propagation
    let tup = (hi, 1u64)
    if tup.0 > tup.1 { score += 100000 }
    let unwrapped = get_opt_u64(hi)?
    if unwrapped > 5u64 { score += 1000000 }
    var for_gt = 0
    for x in st.stack_lo {
        if x > 1u64 { for_gt += 1 }
    }
    if for_gt == 3 { score += 10000000 }
    Ok(score)
}

pub fn main() Int {
    let r = match run_checks() {
        Ok(v) => v
        Err(_) => -1
    }
    print(r)
    r
}
"#;
    fs::write(&src_path, src).expect("write u64_prop.taut");
    let expected = "11111111";

    for backend in ["mir", "aot"] {
        let out = Command::new(taut_bin())
            .args(["run", "--backend", backend, src_path.to_str().unwrap()])
            .output()
            .expect("run u64_prop");
        assert!(
            out.status.success(),
            "u64_prop failed on --backend {}:\n{}\n{}",
            backend,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            stdout.contains(expected),
            "u64_prop mismatch on --backend {} (expected {}):\n{}",
            backend,
            expected,
            stdout
        );
    }

    if taut_kova::find_kova_binary().is_ok() {
        let kova_bin = dir.join("u64_prop_kova");
        let bout = Command::new(taut_bin())
            .args([
                "build",
                src_path.to_str().unwrap(),
                "--backend",
                "kova",
                "-o",
                kova_bin.to_str().unwrap(),
            ])
            .output()
            .expect("build kova u64_prop");
        assert!(
            bout.status.success(),
            "Kova build u64_prop failed:\n{}\n{}",
            String::from_utf8_lossy(&bout.stdout),
            String::from_utf8_lossy(&bout.stderr)
        );
        let run = Command::new(&kova_bin).output().expect("exec kova u64_prop");
        assert!(run.status.success());
        let kout = String::from_utf8_lossy(&run.stdout);
        assert!(
            kout.contains(expected),
            "Kova u64_prop mismatch (expected {}):\n{}",
            expected,
            kout
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wasmvm_core3_bug2_f32_single_rounding_arith_and_u64_float_casts() {
    let dir = temp_dir("core3_bug2_f32");
    let src_path = dir.join("f32_prec.taut");
    let src = r#"
pub fn main() Int {
    // 1. i64 -> Float32 single rounding vs double-rounding boundary:
    //    0x1000001000000001 (1152922604178112513):
    //    exact f32 rounds UP to 0x5D800001 (1568669697), whereas i64->f64->f32 rounds to 0x5D800000!
    //    And 9007199515836417 (2^53 + 2^28 + 1) tests i64->f32 single rounding as well.
    let s1 = 0x0080000080000001i64
    let f1 = s1 as Float32
    let b1 = f1.to_bits() as Int

    // 2. u64 -> Float32 & u64 -> Float64 for values >= 2^63 (high bit set!)
    let u_hi = 0x8000000000000000u64
    let u_dr = 0x8000008000000001u64
    let b2 = (u_hi as Float32).to_bits() as Int
    let b3 = (u_dr as Float32).to_bits() as Int
    let b4 = (u_hi as Float64).to_bits() as Int

    // 3. List[UInt64] indexed u64 -> Float32 (MirType::Any with val_int_specs=(64,false))
    let us List[UInt64] = [u_dr]
    let b5 = (us[0] as Float32).to_bits() as Int

    // 4. Float64 -> UInt64 for value > 2^63 (1.2e19)
    let big_f = 12000000000000000000.0
    let big_u = big_f as UInt64
    let ok_u64 = if big_u > 10000000000000000000u64 && big_u < 13000000000000000000u64 { 1 } else { 0 }

    // 5. Native Float32 arithmetic (no f64 double-rounding in fa * fb + fc):
    //    fa = 1.0 + 2^-23 (0x3F800001), fb = 1.0 + 2^-23 (0x3F800001), fc = 2^-24 (0x33800000)
    //    In f32: fa*fb rounds to 1.0 + 2^-22 (0x3F800002), then + fc (tie-to-even) = 0x3F800002.
    //    In f64: fa*fb = 1 + 2^-22 + 2^-46, + 2^-24 = 1 + 2^-22 + 2^-24 + 2^-46 > midpoint -> rounds to 0x3F800003!
    let fa = Float32.from_bits(0x3F800001u32)
    let fb = Float32.from_bits(0x3F800001u32)
    let fc = Float32.from_bits(0x33800000u32)
    let fsum = fa * fb + fc
    let b6 = fsum.to_bits() as Int

    // Expected exact IEEE-754 bit patterns:
    // b1 = 0x5B000001 (1526726657), b2 = 0x5F000000 (1593835520), b3 = 0x5F000001 (1593835521)
    // b4 = 0x43E0000000000000 (4890909195324358656), b5 = 0x5F000001, ok_u64 = 1, b6 = 0x3F800002 (1065353218)
    let mut_ok = if b1 == 0x5B000001 && b2 == 0x5F000000 && b3 == 0x5F000001
        && b4 == 0x43E0000000000000 && b5 == 0x5F000001 && ok_u64 == 1 && b6 == 0x3F800002
    {
        777
    } else {
        0
    }
    print(f"ok={mut_ok} b1={b1} b2={b2} b3={b3} b5={b5} u={ok_u64} b6={b6}")
    mut_ok
}
"#;
    fs::write(&src_path, src).expect("write f32_prec.taut");

    let aot = Command::new(taut_bin())
        .args(["run", "--backend", "aot", src_path.to_str().unwrap()])
        .output()
        .expect("run aot f32_prec");
    assert!(
        aot.status.success(),
        "LLVM AOT f32_prec failed:\n{}\n{}",
        String::from_utf8_lossy(&aot.stdout),
        String::from_utf8_lossy(&aot.stderr)
    );
    let aot_out = String::from_utf8_lossy(&aot.stdout);
    assert!(
        aot_out.contains("ok=777"),
        "LLVM AOT f32_prec unexpected output:\n{}",
        aot_out
    );

    if taut_kova::find_kova_binary().is_ok() {
        let kova_bin = dir.join("f32_prec_kova");
        let bout = Command::new(taut_bin())
            .args([
                "build",
                src_path.to_str().unwrap(),
                "--backend",
                "kova",
                "-o",
                kova_bin.to_str().unwrap(),
            ])
            .output()
            .expect("build kova f32_prec");
        assert!(
            bout.status.success(),
            "Kova build f32_prec failed:\n{}\n{}",
            String::from_utf8_lossy(&bout.stdout),
            String::from_utf8_lossy(&bout.stderr)
        );
        let run = Command::new(&kova_bin).output().expect("exec kova f32_prec");
        assert!(run.status.success());
        let kout = String::from_utf8_lossy(&run.stdout);
        assert!(
            kout.contains("ok=777"),
            "Kova f32_prec precision mismatch:\n{}",
            kout
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wasmvm_core3_bug3_swap_out_cow_reclaim_fast_and_safe() {
    let dir = temp_dir("core3_bug3_swap");
    let src_path = dir.join("swap_cow.taut");
    let src = r#"
record LinearMem {
    pages Int
    data Bytes
}

record GcHeap {
    headers List[Int]
    words List[Int]
}

record Inst {
    locals_lo List[Int]
    memories List[LinearMem]
    heap GcHeap
}

pure fn make_inst() Result[Inst, Text] {
    var d = Bytes.filled(65536, 0)
    d.write_u32_le(0, 0x12345678)
    var d2 = Bytes.filled(64, 0)
    d2.write_u32_le(0, 0xAABBCCDD)
    Ok(Inst {
        locals_lo = [10, 20, 30, 40],
        memories = [LinearMem { pages = 1, data = d }, LinearMem { pages = 1, data = d2 }],
        heap = GcHeap { headers = [1, 2, 3], words = [4, 5, 6] },
    })
}

pure fn hot_loop(inst Inst, inout mem Bytes, inout regs List[Int], inout hdrs List[Int], n Int) Int {
    let base = inst.memories.len()
    var i = 0
    while i < n {
        mem.write_u32_le((i & 1023) * 4, i + base)
        regs[i & 3] = i
        hdrs[i % 3] = i
        i += 1
    }
    (mem.read_u32_le(0) as Int) + regs[0] + hdrs[0]
}

pure fn exec_swap(inout inst Inst, n Int) Int {
    var regs = inst.locals_lo
    inst.locals_lo = []
    let has_mem0 = inst.memories.len() > 0
    var mem0 = Bytes.new(0)
    if has_mem0 {
        mem0 = inst.memories[0].data
        inst.memories[0] = LinearMem { ..inst.memories[0], data = Bytes.new(0) }
    }
    var hdrs = inst.heap.headers
    inst.heap.headers = []
    // Passes `inst` by value (exactly like wasmvm's `run_reg_loop(inst, ...)`!)
    let r = hot_loop(inst, mem0, regs, hdrs, n)
    inst.locals_lo = regs
    if has_mem0 {
        inst.memories[0] = LinearMem { ..inst.memories[0], data = mem0 }
    }
    inst.heap.headers = hdrs
    r
}

// Adversarial MVS Safety Controls: retaining a snapshot of the record OR the list MUST NOT UAF!
pure fn safety_controls() Result[Int, Text] {
    var inst = make_inst()?
    // Control A: snapshot `inst.memories[0]` before overwriting it
    let snap_mem = inst.memories[0]
    inst.memories[0] = LinearMem { ..inst.memories[0], data = Bytes.new(0) }
    let a = snap_mem.data.read_u32_le(0) as Int

    // Control B: snapshot `inst.memories` list, clone via `[1] = ...`, then overwrite `[0]`
    var inst2 = make_inst()?
    let mems_copy = inst2.memories
    inst2.memories[1] = LinearMem { pages = 2, data = Bytes.new(0) }
    inst2.memories[0] = LinearMem { pages = 3, data = Bytes.new(0) }
    let b = mems_copy[0].data.read_u32_le(0) as Int

    // Control C: snapshot `inst2.locals_lo` before replacing with `[]`
    var inst3 = make_inst()?
    let lo_copy = inst3.locals_lo
    inst3.locals_lo = []
    let c = lo_copy[0] + lo_copy[3]

    if a == 0x12345678 && b == 0x12345678 && c == 50 { Ok(1) } else { Ok(0) }
}

pub fn main() Int {
    let ans = match make_inst() {
        Ok(raw_inst) => {
            var inst = raw_inst
            // 500,000 writes into 64 KiB buffer: RC==1 takes <20ms; RC==2 copies 32 GiB (>3s)!
            let r1 = exec_swap(inst, 500000)
            let r2 = exec_swap(inst, 500000)
            let ok = match safety_controls() {
                Ok(v) => v
                Err(_) => 0
            }
            if r1 > 0 && r2 > 0 && ok == 1 { 4242 } else { -1 }
        }
        Err(_) => -2
    }
    print(ans)
    ans
}
"#;
    fs::write(&src_path, src).expect("write swap_cow.taut");

    // 1. Emit KIR and verify both exclusive-record COW drop and rc_dec_if_rec_unique are emitted!
    let kir_path = dir.join("swap_cow.kir");
    let dummy_obj = dir.join("swap_cow.o");
    let emit = Command::new(taut_bin())
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--lib",
            "obj",
            "--emit-kir",
            kir_path.to_str().unwrap(),
            "-o",
            dummy_obj.to_str().unwrap(),
        ])
        .output()
        .expect("emit kir swap_cow");
    assert!(
        emit.status.success(),
        "emit-kir swap_cow failed:\n{}\n{}",
        String::from_utf8_lossy(&emit.stdout),
        String::from_utf8_lossy(&emit.stderr)
    );
    let kir = fs::read_to_string(&kir_path).expect("read swap_cow.kir");
    assert!(
        kir.contains("@kova_taut_drop_parent_rec_cows"),
        "expected @kova_taut_drop_parent_rec_cows in exec_swap KIR:\n{}",
        kir
    );
    assert!(
        kir.contains("@kova_taut_rc_dec_if_rec_unique"),
        "expected @kova_taut_rc_dec_if_rec_unique in exec_swap KIR:\n{}",
        kir
    );

    // 2. Run on LLVM AOT and verify exact result + live_objects=0
    let aot = Command::new(taut_bin())
        .args(["run", "--backend", "aot", src_path.to_str().unwrap()])
        .output()
        .expect("run aot swap_cow");
    assert!(
        aot.status.success(),
        "LLVM AOT swap_cow failed:\n{}\n{}",
        String::from_utf8_lossy(&aot.stdout),
        String::from_utf8_lossy(&aot.stderr)
    );
    let aot_out = String::from_utf8_lossy(&aot.stdout);
    assert!(
        aot_out.contains("4242") && aot_out.contains("live_objects=0"),
        "LLVM AOT swap_cow unexpected output:\n{}",
        aot_out
    );

    // 3. Build & run on Kova native backend and assert both exact result AND true RC==1 speed (<0.5s for 1M 64KiB writes)!
    if taut_kova::find_kova_binary().is_ok() {
        let kova_bin = dir.join("swap_cow_kova");
        let bout = Command::new(taut_bin())
            .args([
                "build",
                src_path.to_str().unwrap(),
                "--backend",
                "kova",
                "-o",
                kova_bin.to_str().unwrap(),
            ])
            .output()
            .expect("build kova swap_cow");
        assert!(
            bout.status.success(),
            "Kova build swap_cow failed:\n{}\n{}",
            String::from_utf8_lossy(&bout.stdout),
            String::from_utf8_lossy(&bout.stderr)
        );
        let t0 = std::time::Instant::now();
        let run = Command::new(&kova_bin).output().expect("exec kova swap_cow");
        let elapsed = t0.elapsed();
        assert!(
            run.status.success(),
            "Kova swap_cow crashed:\n{}\n{}",
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr)
        );
        let kout = String::from_utf8_lossy(&run.stdout);
        assert!(
            kout.contains("4242"),
            "Kova swap_cow mismatch:\n{}",
            kout
        );
        assert!(
            elapsed.as_secs_f64() < 0.5,
            "Kova swap_cow took {:.3}s (>0.5s for 1M 64KiB writes indicates RC>=2 CoW thrashing!)",
            elapsed.as_secs_f64()
        );
        eprintln!("[swap_cow 1,000,000 x 64KiB Kova runtime: {:.1} ms]", elapsed.as_secs_f64() * 1000.0);
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn kova_loop_mutable_closure_cell_parity() {
    let dir = temp_dir("kova_loop_cell_closure");
    let src_path = dir.join("loop_cell.taut");
    let src = r#"pub fn main() Int {
    // 1. Exact repro: loop-captured mutable `var i Int` (`__cell_new` 2-arg)
    var i = 0
    var acc = 0
    while i < 5 {
        let f = || i * 10
        acc += f()
        i += 1
    }

    // 2. Mutable Bool & Float captured across loop iterations
    var flag = true
    var fsum Float = 0.0
    var k = 0
    while k < 4 {
        let g = || if flag { 2.5 } else { 1.0 }
        fsum = fsum + g()
        flag = !flag
        k += 1
    }

    // 3. Mutable List captured by closure with MVS CoW snapshot isolation
    var xs List[Int] = [10, 20]
    let reader = || xs[0]
    var snap = xs
    snap[0] = 99
    let kept = reader()

    let total = acc * 1000 + (fsum as Int) * 100 + kept
    print(total)
    total
}
"#;
    fs::write(&src_path, src).expect("write loop_cell.taut");

    // 1. Verify KIR emits `@kova_taut_alloc_words` (not mismatched `@taut_cell_new`)
    let kir_path = dir.join("loop_cell.kir");
    let dummy_obj = dir.join("loop_cell.o");
    let emit = Command::new(taut_bin())
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--lib",
            "obj",
            "--emit-kir",
            kir_path.to_str().unwrap(),
            "-o",
            dummy_obj.to_str().unwrap(),
        ])
        .output()
        .expect("emit kir loop_cell");
    assert!(
        emit.status.success(),
        "emit-kir loop_cell failed:\n{}\n{}",
        String::from_utf8_lossy(&emit.stdout),
        String::from_utf8_lossy(&emit.stderr)
    );
    let kir = fs::read_to_string(&kir_path).expect("read loop_cell.kir");
    assert!(
        !kir.contains("@taut_cell_new"),
        "Kova KIR must NOT fall through to incompatible `@taut_cell_new`:\n{}",
        kir
    );
    assert!(
        kir.contains("@kova_taut_alloc_words"),
        "Kova KIR must allocate cell via `@kova_taut_alloc_words`:\n{}",
        kir
    );

    // Expected: acc = 0+10+20+30+40 = 100; fsum = 2.5+1.0+2.5+1.0 = 7.0; kept = 10
    // total = 100*1000 + 7*100 + 10 = 100710
    for backend in ["jit", "aot"] {
        let out = Command::new(taut_bin())
            .args(["run", "--backend", backend, src_path.to_str().unwrap()])
            .output()
            .expect("run loop_cell");
        assert!(
            out.status.success(),
            "{} loop_cell failed:\n{}\n{}",
            backend,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            stdout.contains("100710"),
            "{} loop_cell mismatch (expected 100710):\n{}",
            backend,
            stdout
        );
    }

    if taut_kova::find_kova_binary().is_ok() {
        let kova_bin = dir.join("loop_cell_kova");
        let bout = Command::new(taut_bin())
            .args([
                "build",
                src_path.to_str().unwrap(),
                "--backend",
                "kova",
                "-o",
                kova_bin.to_str().unwrap(),
            ])
            .output()
            .expect("build kova loop_cell");
        assert!(
            bout.status.success(),
            "Kova build loop_cell failed:\n{}\n{}",
            String::from_utf8_lossy(&bout.stdout),
            String::from_utf8_lossy(&bout.stderr)
        );
        let run = Command::new(&kova_bin).output().expect("exec kova loop_cell");
        assert!(
            run.status.success(),
            "Kova exec loop_cell failed:\n{}\n{}",
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr)
        );
        let kout = String::from_utf8_lossy(&run.stdout);
        assert!(
            kout.contains("100710"),
            "Kova loop_cell mismatch (expected 100710):\n{}",
            kout
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn lean4_export_escapes_reserved_keywords_and_machine_checks() {
    let dir = temp_dir("lean4_reserved_words");
    let src_path = dir.join("tag_type.taut");
    let lean_out = dir.join("lean_out");
    let src = r#"pub record TagType {
    attribute Int
    section Int
    class Int
    open Int
    axiom Int
}

pub pure fn tag_sum(t TagType, attribute Int) Int
    ensures result == t.attribute + t.section + t.class + t.open + t.axiom + attribute
{
    t.attribute + t.section + t.class + t.open + t.axiom + attribute
}

pub pure fn mk_tag(a Int) TagType
    ensures result.attribute == a
{
    TagType { attribute = a, section = 1, class = 2, open = 3, axiom = 4 }
}

pub pure fn section(attribute Int) Int
    requires attribute >= 0
    ensures result == attribute + 1
{
    attribute + 1
}
"#;
    fs::write(&src_path, src).expect("write tag_type.taut");

    let chk = Command::new(taut_bin())
        .args([
            "check",
            src_path.to_str().unwrap(),
            "--export-lean4",
            lean_out.to_str().unwrap(),
        ])
        .output()
        .expect("export lean4 reserved words");
    assert!(
        chk.status.success(),
        "taut check --export-lean4 failed:\n{}\n{}",
        String::from_utf8_lossy(&chk.stdout),
        String::from_utf8_lossy(&chk.stderr)
    );

    let spec_path = lean_out.join("TautSpec.lean");
    let spec = fs::read_to_string(&spec_path).expect("read TautSpec.lean");
    assert!(
        spec.contains("«attribute» : Int")
            && spec.contains("«section» : Int")
            && spec.contains("«class» : Int")
            && spec.contains("«open» : Int")
            && spec.contains("axiom_taut : Int"),
        "expected guillemet-escaped reserved fields and soundness-safe `axiom_taut` in TautSpec.lean:\n{}",
        spec
    );
    assert!(
        spec.contains("t.«attribute»")
            && spec.contains("«attribute» := a")
            && spec.contains("def «section»")
            && spec.contains("theorem taut_obl_section_ensures_0"),
        "expected valid escaped field/def/theorem identifiers in TautSpec.lean:\n{}",
        spec
    );
    assert!(
        !spec.contains("taut_obl_«"),
        "compound theorem names must never embed guillemets:\n{}",
        spec
    );

    // If `lean` is installed locally, machine-check the exported TautSpec.lean directly!
    let has_lean = Command::new("lean").arg("--version").output().is_ok_and(|o| o.status.success());
    if has_lean {
        let lean_out_res = Command::new("lean").arg(&spec_path).output().expect("run lean");
        assert!(
            lean_out_res.status.success(),
            "lean failed to check reserved-keyword TautSpec.lean:\n{}\n{}\n--- TautSpec.lean ---\n{}",
            String::from_utf8_lossy(&lean_out_res.stdout),
            String::from_utf8_lossy(&lean_out_res.stderr),
            spec
        );
    }

    // Also test a 0-sorry module using reserved names (`section`, `attribute`, `axiom`) through
    // BOTH `taut verify-proofs --solver lean4` (confirming `axiom_taut` never trips the soundness
    // token auditor) AND real `lean` (with zero `sorry` warnings).
    let src2_path = dir.join("zero_sorry_reserved.taut");
    let lean_out2 = dir.join("lean_out2");
    let src2 = r#"pub record TagType {
    attribute Int
    axiom Int
}

pub pure fn section(attribute Int, axiom Int) Int
    requires attribute >= 0
    ensures result == attribute + axiom + 1
{
    attribute + axiom + 1
}
"#;
    fs::write(&src2_path, src2).expect("write zero_sorry_reserved.taut");
    let chk2 = Command::new(taut_bin())
        .args([
            "check",
            src2_path.to_str().unwrap(),
            "--export-lean4",
            lean_out2.to_str().unwrap(),
        ])
        .output()
        .expect("export lean4 zero_sorry_reserved");
    assert!(
        chk2.status.success(),
        "taut check --export-lean4 zero_sorry_reserved failed:\n{}\n{}",
        String::from_utf8_lossy(&chk2.stdout),
        String::from_utf8_lossy(&chk2.stderr)
    );
    let vp = Command::new(taut_bin())
        .args(["verify-proofs", lean_out2.to_str().unwrap(), "--solver", "lean4"])
        .output()
        .expect("verify-proofs lean4");
    assert!(
        vp.status.success(),
        "verify-proofs --solver lean4 failed:\n{}\n{}",
        String::from_utf8_lossy(&vp.stdout),
        String::from_utf8_lossy(&vp.stderr)
    );
    if has_lean {
        let spec2_path = lean_out2.join("TautSpec.lean");
        let lean_res2 = Command::new("lean").arg(&spec2_path).output().expect("run lean 2");
        assert!(
            lean_res2.status.success(),
            "lean failed on zero_sorry_reserved TautSpec.lean:\n{}\n{}",
            String::from_utf8_lossy(&lean_res2.stdout),
            String::from_utf8_lossy(&lean_res2.stderr)
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn kova_wasmvm_3_bridge_fixes_nan_ne_multipkg_bytes_ro_and_swap_loop_reclaim() {
    let dir = temp_dir("kova_3_bridge_fixes");

    // 1. IEEE-754 float `!=` (f64 & f32 NaN != x must be true via !(fcmp.oeq), never bare fcmp.one)
    let p1 = dir.join("nan_ne.taut");
    fs::write(
        &p1,
        r#"pub fn main() Int {
    let nan = 0.0 / 0.0
    let zero = 0.0
    let nz = -0.0
    let f32_nan = (0.0 as Float32) / (0.0 as Float32)
    let f32_z = 0.0 as Float32
    var r = 0
    if nan != nan { r = r * 10 + 1 } else { r = r * 10 + 9 }
    if nan != zero { r = r * 10 + 1 } else { r = r * 10 + 9 }
    if zero != nan { r = r * 10 + 1 } else { r = r * 10 + 9 }
    if zero != nz { r = r * 10 + 9 } else { r = r * 10 + 1 }
    if f32_nan != f32_nan { r = r * 10 + 1 } else { r = r * 10 + 9 }
    if f32_nan != f32_z { r = r * 10 + 1 } else { r = r * 10 + 9 }
    if 1.0 != 2.0 { r = r * 10 + 1 } else { r = r * 10 + 9 }
    if 2.0 != 2.0 { r = r * 10 + 9 } else { r = r * 10 + 1 }
    print(r)
    r
}
"#,
    )
    .expect("write nan_ne.taut");

    // 2. Multi-package `Bytes.read_u32_le` + `write_u32_le` must emit ZERO `@kova_taut_rc_inc` in loop
    let pkg2 = dir.join("pkg2");
    fs::create_dir_all(&pkg2).expect("mkdir pkg2");
    fs::write(pkg2.join("taut.toml"), "[package]\nname = \"pkg2\"\nversion = \"0.1.0\"\n")
        .expect("write taut.toml");
    let p2 = pkg2.join("main.taut");
    fs::write(
        &p2,
        r#"import std.collections

fn rw_loop(inout mem Bytes, n Int) Int {
    var acc = 0
    var i = 0
    while i < n {
        let off = (i & 16383) * 4
        mem.write_u32_le(off, (i as UInt32))
        let v = mem.read_u32_le(off) as Int
        acc = acc + (v & 7)
        i += 1
    }
    acc
}

pub fn main() Int {
    var mem = Bytes.zeroed(65536)
    let ans = rw_loop(mem, 20000)
    print(ans)
    ans
}
"#,
    )
    .expect("write pkg2/main.taut");

    // 3. Swap-out loop (both direct `FieldStore` + `?`-fallible `inout` overwrite) with ZERO CoW/leak
    let p3 = dir.join("swap_loop.taut");
    fs::write(
        &p3,
        r#"record Inst { stack_lo List[UInt64] }
fn helper(inout inst Inst, i Int) { inst.stack_lo[i & 4095] = i as UInt64 }
fn helper_fallible(inout inst Inst, i Int) Result[Int, Int] {
    inst.stack_lo[i & 4095] = i as UInt64
    Ok(i)
}
fn run_loop(inout inst Inst, n Int) Int {
    var slo = inst.stack_lo
    inst.stack_lo = []
    var i = 0
    while i < n {
        inst.stack_lo = slo
        helper(inst, i)
        slo = inst.stack_lo
        inst.stack_lo = []
        i += 1
    }
    inst.stack_lo = slo
    inst.stack_lo[16] as Int
}
fn run_fallible(inout inst Inst, inout slo List[UInt64], n Int) Result[Int, Int] {
    var i = 0
    while i < n {
        inst.stack_lo = slo
        discard helper_fallible(inst, i)?
        slo = inst.stack_lo
        inst.stack_lo = []
        i += 1
    }
    Ok(slo[16] as Int)
}
pub fn main() Int {
    var inst = Inst { stack_lo = List.filled(4096, 0u64) }
    let a = run_loop(inst, 2000)
    var slo = inst.stack_lo
    inst.stack_lo = []
    let b = match run_fallible(inst, slo, 2000) { Ok(v) => v, Err(e) => e }
    inst.stack_lo = slo
    let total = a + b
    print(total)
    total
}
"#,
    )
    .expect("write swap_loop.taut");

    // Emit KIR for pkg2 & swap_loop and assert static properties
    let kir2 = dir.join("p2.kir");
    let o2 = dir.join("p2.o");
    let e2 = Command::new(taut_bin())
        .args(["build", p2.to_str().unwrap(), "--lib", "obj", "--emit-kir", kir2.to_str().unwrap(), "-o", o2.to_str().unwrap()])
        .output()
        .expect("emit kir pkg2");
    assert!(e2.status.success(), "emit kir pkg2 failed:\n{}", String::from_utf8_lossy(&e2.stderr));
    let k2 = fs::read_to_string(&kir2).expect("read p2.kir");
    let rw_start = k2.find("fn @taut_fn_rw_loop").expect("rw_loop in KIR");
    let rw_end = k2[rw_start..].find("\n}\n").map(|n| rw_start + n).unwrap_or(k2.len());
    let rw_body = &k2[rw_start..rw_end];
    assert!(!rw_body.contains("@kova_taut_rc_inc"), "spurious rc_inc in rw_loop:\n{}", rw_body);
    assert!(rw_body.contains("call.readonly"), "expected call.readonly for Bytes.read_u32_le:\n{}", rw_body);

    let kir3 = dir.join("p3.kir");
    let o3 = dir.join("p3.o");
    let e3 = Command::new(taut_bin())
        .args(["build", p3.to_str().unwrap(), "--lib", "obj", "--emit-kir", kir3.to_str().unwrap(), "-o", o3.to_str().unwrap()])
        .output()
        .expect("emit kir swap_loop");
    assert!(e3.status.success(), "emit kir swap_loop failed:\n{}", String::from_utf8_lossy(&e3.stderr));
    let k3 = fs::read_to_string(&kir3).expect("read p3.kir");
    assert!(k3.contains("@kova_taut_rc_dec_if_rec_unique"), "expected FieldStore reclaim in swap_loop KIR");
    assert!(k3.contains("@kova_taut_rc_dec("), "expected StoreLocal overwrite reclaim in swap_loop KIR");

    // Parity across LLVM AOT and Kova native binaries (if kova installed)
    for (tag, src_p, expected) in [("nan_ne", &p1, "11111111"), ("pkg2", &p2, "70000"), ("swap_loop", &p3, "32")] {
        let aot = Command::new(taut_bin())
            .args(["run", "--backend", "aot", src_p.to_str().unwrap()])
            .output()
            .expect("run aot");
        assert!(aot.status.success(), "aot {} failed:\n{}", tag, String::from_utf8_lossy(&aot.stderr));
        let aout = String::from_utf8_lossy(&aot.stdout);
        assert!(aout.contains(expected), "aot {} mismatch (expected {}):\n{}", tag, expected, aout);

        if taut_kova::find_kova_binary().is_ok() {
            let kbin = dir.join(format!("{}_kova", tag));
            let kb = Command::new(taut_bin())
                .args(["build", src_p.to_str().unwrap(), "--backend", "kova", "-o", kbin.to_str().unwrap()])
                .output()
                .expect("build kova");
            assert!(kb.status.success(), "kova build {} failed:\n{}", tag, String::from_utf8_lossy(&kb.stderr));
            let kr = Command::new(&kbin).output().expect("exec kova");
            assert!(kr.status.success(), "kova exec {} failed:\n{}", tag, String::from_utf8_lossy(&kr.stderr));
            let kout = String::from_utf8_lossy(&kr.stdout);
            assert!(kout.contains(expected), "kova {} mismatch (expected {}):\n{}", tag, expected, kout);
        }
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn kova_wide_arith_u64_wrapping_and_non_escaping_result_free() {
    let dir = temp_dir("kova_wide_arith_result_free");
    let src_path = dir.join("wide_and_mem.taut");
    fs::write(
        &src_path,
        r#"import std.collections

pub pure fn i64_mul_wide_u(a UInt64, b UInt64) (UInt64, UInt64) {
    let a0 = a & 0xFFFFFFFFu64
    let a1 = a >> 32
    let b0 = b & 0xFFFFFFFFu64
    let b1 = b >> 32
    let p00 = a0.wrapping_mul(b0)
    let p01 = a0.wrapping_mul(b1)
    let p10 = a1.wrapping_mul(b0)
    let p11 = a1.wrapping_mul(b1)
    let mid1 = (p00 >> 32).wrapping_add(p01 & 0xFFFFFFFFu64).wrapping_add(p10 & 0xFFFFFFFFu64)
    let lo = (p00 & 0xFFFFFFFFu64) | (mid1 << 32)
    let hi = p11.wrapping_add(p01 >> 32).wrapping_add(p10 >> 32).wrapping_add(mid1 >> 32)
    (lo, hi)
}

record Mem {
    data Bytes
    cap Int
}

impl Mem {
    fn byte_len(self) Int { self.data.len() }
    fn check_range(self, off Int) Result[Int, Text] {
        if off < 0 || off >= self.byte_len() { return Err("oob") }
        Ok(off)
    }
    fn store_u8(inout self, off Int, val UInt8) Result[Int, Text] {
        let idx = self.check_range(off)?
        self.data.set(idx, val)
        Ok(idx)
    }
}

pub fn main() Int {
    // 1. High-bit UInt64 wrapping_mul/wrapping_add followed by `>> 32` must use UShr!
    //    Pass operands through a list so runtime `mul.wrap` + `lshr` execute (not constant-folded).
    let xs List[UInt64] = [0xFFFFFFFFFFFFFFFFu64, 0x80000000FFFFFFFFu64, 0xFFFFFFFF80000001u64]
    let (lo1, hi1) = i64_mul_wide_u(xs[0], xs[0])
    let (lo2, hi2) = i64_mul_wide_u(xs[1], xs[2])
    let ok_w = if lo1 == 1u64 && hi1 == 0xFFFFFFFFFFFFFFFEu64 && lo2 == 0x000000017FFFFFFFu64 && hi2 == 0x80000000BFFFFFFFu64 { 1 } else { 0 }

    // 2. Non-escaping Result-returning `check_range` must NOT poison `Mem` CoW & frees `Ok(idx)`!
    var m = Mem { data = Bytes.zeroed(65536), cap = 65536 }
    var i = 0
    while i < 20000 {
        discard m.store_u8(i & 65535, (i & 255) as UInt8)
        i += 1
    }
    let ans = ok_w * 1000 + (m.data.get(123) as Int)
    print(ans)
    ans
}
"#,
    )
    .expect("write wide_and_mem.taut");

    let kir_path = dir.join("wide_and_mem.kir");
    let obj_path = dir.join("wide_and_mem.o");
    let emit = Command::new(taut_bin())
        .args(["build", src_path.to_str().unwrap(), "--lib", "obj", "--emit-kir", kir_path.to_str().unwrap(), "-o", obj_path.to_str().unwrap()])
        .output()
        .expect("emit kir");
    assert!(emit.status.success(), "emit kir failed:\n{}", String::from_utf8_lossy(&emit.stderr));
    let kir = fs::read_to_string(&kir_path).expect("read kir");
    let su8_start = kir.find("fn @taut_fn___m__Mem__store_u8(").expect("store_u8 in KIR");
    let su8_end = kir[su8_start..].find("\n}\n").map(|n| su8_start + n).unwrap_or(kir.len());
    let su8 = &kir[su8_start..su8_end];
    assert!(
        su8.contains("@kova_taut_free_words"),
        "expected @kova_taut_free_words on moving Result unwrap in Mem.store_u8:\n{}",
        su8
    );
    assert!(
        !su8.contains("const.i64 2\n    store %rhp"),
        "non-escaping check_range must NOT poison Mem[-8] = 2 (shared) in store_u8:\n{}",
        su8
    );

    let aot = Command::new(taut_bin())
        .args(["run", "--backend", "aot", src_path.to_str().unwrap()])
        .output()
        .expect("run aot");
    assert!(aot.status.success(), "aot failed:\n{}", String::from_utf8_lossy(&aot.stderr));
    assert!(String::from_utf8_lossy(&aot.stdout).contains("1123"), "aot mismatch:\n{}", String::from_utf8_lossy(&aot.stdout));

    if taut_kova::find_kova_binary().is_ok() {
        let kbin = dir.join("wide_and_mem_kova");
        let kb = Command::new(taut_bin())
            .args(["build", src_path.to_str().unwrap(), "--backend", "kova", "-o", kbin.to_str().unwrap()])
            .output()
            .expect("build kova");
        assert!(kb.status.success(), "kova build failed:\n{}", String::from_utf8_lossy(&kb.stderr));
        let kr = Command::new(&kbin).output().expect("exec kova");
        assert!(kr.status.success(), "kova exec failed:\n{}", String::from_utf8_lossy(&kr.stderr));
        assert!(String::from_utf8_lossy(&kr.stdout).contains("1123"), "kova mismatch:\n{}", String::from_utf8_lossy(&kr.stdout));
    }

    let _ = fs::remove_dir_all(&dir);
}
