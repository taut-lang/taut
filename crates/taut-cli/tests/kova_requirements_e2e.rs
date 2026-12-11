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
    if taut_llvm::kova::find_kova_binary().is_ok() {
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
    if taut_llvm::kova::find_kova_binary().is_ok() {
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
    if taut_llvm::kova::find_kova_binary().is_ok() {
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

    if taut_llvm::kova::find_kova_binary().is_ok() {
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
