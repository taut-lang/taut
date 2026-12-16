use super::*;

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

    let total = acc * 1000 + (fsum.as!(Int)) * 100 + kept
    print(total)
    total
}
"#;
    fs::write(&src_path, src).expect("write loop_cell.taut");

    // 1. Verify KIR emits Perceus RC-managed `@kova_taut_cell_alloc` (not mismatched `@taut_cell_new`)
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
        kir.contains("@kova_taut_cell_alloc"),
        "Kova KIR must allocate cell via `@kova_taut_cell_alloc`:\n{}",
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
    let f32_nan = (0.0.as(Float32)) / (0.0.as(Float32))
    let f32_z = 0.0.as(Float32)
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
        mem.write_u32_le(off, (i.as!(UInt32)))
        let v = mem.read_u32_le(off).as!(Int)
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
fn helper(inout inst Inst, i Int) { inst.stack_lo[i & 4095] = i.as!(UInt64) }
fn helper_fallible(inout inst Inst, i Int) Result[Int, Int] {
    inst.stack_lo[i & 4095] = i.as!(UInt64)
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
    inst.stack_lo[16].as!(Int)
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
    Ok(slo[16].as!(Int))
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
    assert!(
        k3.contains("call.void @kova_taut_rc_dec(%oldf_"),
        "expected Perceus FieldStore overwrite reclaim in swap_loop KIR"
    );
    assert!(
        k3.contains("call.void @kova_taut_rc_dec(%olds_"),
        "expected StoreLocal overwrite reclaim in swap_loop KIR"
    );
    assert!(
        !k3.contains("@kova_taut_rc_dec_if_rec_unique"),
        "swap_loop KIR must not emit retired pre-Perceus rc_dec_if_rec_unique helper"
    );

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
        discard m.store_u8(i & 65535, (i & 255).as!(UInt8))
        i += 1
    }
    let ans = ok_w * 1000 + (m.data.get(123).as!(Int))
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

#[test]
fn kova_readdir_fd_list_text_push_into_inout_record_zero_uaf_and_param_aggregate_soundness() {
    let dir = temp_dir("kova_text_rc_uaf");
    let sub = dir.join("entries_dir");
    fs::create_dir_all(&sub).expect("create entries_dir");
    for name in [
        "alpha_entry_01.txt",
        "beta_entry_02.txt",
        "gamma_entry_03.txt",
        "delta_entry_04.txt",
    ] {
        fs::write(sub.join(name), "payload").expect("write dir entry");
    }
    let src_path = dir.join("text_rc_uaf.taut");
    let sub_escaped = sub.to_string_lossy().replace('\\', "\\\\");
    fs::write(
        &src_path,
        format!(
            r#"
import std.os.fs

record DirState {{
    entries List[Text]
}}

record ListBox {{
    xs List[Int]
}}

// Soundness check: borrowed non-inout param embedded in local Record whose exit_drop runs
// must NOT free the caller's list!
fn read_box_len(xs List[Int]) Int {{
    let b = ListBox {{ xs = xs }}
    len(b.xs)
}}

// Exact UAF repro: helper copies Text elements from `fs.readdir_fd` (rc_mask=UINT64_MAX)
// into a fresh `List[Text]` and stores into `inout` Record; `raw` is dropped on return.
fn load_entries(inout st DirState, dir_path Text) Int {{
    let fd = match fs.openat(fs.AT_FDCWD, dir_path, fs.O_RDONLY | fs.O_DIRECTORY, 0) {{
        Ok(v) => v,
        Err(_) => {{ return -1 }}
    }}
    let raw = match fs.readdir_fd(fd) {{
        Ok(v) => v,
        Err(_) => {{
            discard fs.close_fd(fd)
            return -2
        }}
    }}
    discard fs.close_fd(fd)
    var out List[Text] = []
    var i = 0
    while i < len(raw) {{
        out.push(raw[i])
        i += 1
    }}
    st.entries = out
    len(st.entries)
}}

pub fn main() Int {{
    var st = DirState {{ entries = [] }}
    var nums List[Int] = [10, 20, 30, 40]
    var round = 0
    var total = 0
    while round < 40 {{
        let n = load_entries(st, "{sub_escaped}")
        if n != 4 {{ return 10 }}
        // Allocation churn to surface any premature free / UAF immediately
        var junk List[Text] = []
        var j = 0
        while j < 64 {{
            junk.push("ZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZ")
            j += 1
        }}
        var k = 0
        while k < len(st.entries) {{
            let s = st.entries[k]
            if !s.ends_with(".txt") {{
                return 20 + k
            }}
            total += len(s)
            k += 1
        }}
        total += read_box_len(nums)
        if nums[0] != 10 || nums[3] != 40 {{
            return 30
        }}
        round += 1
    }}
    print(total)
    0
}}
"#
        ),
    )
    .expect("write text_rc_uaf.taut");

    // 1. Verify LLVM AOT oracle
    let lbin = dir.join(if cfg!(windows) { "text_rc_llvm.exe" } else { "text_rc_llvm" });
    let lb = Command::new(taut_bin())
        .args(["build", src_path.to_str().unwrap(), "--backend", "llvm", "--opt", "O2", "-o", lbin.to_str().unwrap()])
        .output()
        .expect("build llvm");
    assert!(lb.status.success(), "llvm build failed:\n{}", String::from_utf8_lossy(&lb.stderr));
    let lr = Command::new(&lbin).output().expect("exec llvm");
    assert!(lr.status.success(), "llvm exec failed:\n{}", String::from_utf8_lossy(&lr.stderr));
    let expected = String::from_utf8_lossy(&lr.stdout).trim().to_string();
    // 40 * (18 + 17 + 18 + 18 + 4) = 40 * 75 = 3000
    assert_eq!(expected, "3000", "unexpected llvm output: {expected}");

    // 2. Verify Kova -O2 parity (and ASan+UBSan on Unix!)
    if taut_kova::find_kova_binary().is_ok() {
        let kbin = dir.join(if cfg!(windows) { "text_rc_kova.exe" } else { "text_rc_kova" });
        let kb = Command::new(taut_bin())
            .args(["build", src_path.to_str().unwrap(), "--backend", "kova", "--opt", "O2", "-o", kbin.to_str().unwrap()])
            .output()
            .expect("build kova");
        assert!(kb.status.success(), "kova build failed:\n{}", String::from_utf8_lossy(&kb.stderr));
        let kr = Command::new(&kbin).output().expect("exec kova");
        assert!(kr.status.success(), "kova exec failed:\n{}", String::from_utf8_lossy(&kr.stderr));
        assert_eq!(
            String::from_utf8_lossy(&kr.stdout).trim(),
            expected,
            "kova output mismatch vs llvm"
        );

        #[cfg(unix)]
        {
            let ksan = dir.join("text_rc_kova_asan");
            let sb = Command::new(taut_bin())
                .env("TAUT_SANITIZE", "address,undefined")
                .args(["build", src_path.to_str().unwrap(), "--backend", "kova", "--opt", "O2", "-o", ksan.to_str().unwrap()])
                .output()
                .expect("build kova asan");
            assert!(sb.status.success(), "kova asan build failed:\n{}", String::from_utf8_lossy(&sb.stderr));
            let sr = Command::new(&ksan).output().expect("exec kova asan");
            assert!(
                sr.status.success(),
                "kova ASan+UBSan detected UAF/UB:\nstdout:\n{}\nstderr:\n{}",
                String::from_utf8_lossy(&sr.stdout),
                String::from_utf8_lossy(&sr.stderr)
            );
            assert_eq!(String::from_utf8_lossy(&sr.stdout).trim(), expected);
        }
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn kova_tracked_borrow_nested_cow_discarded_try_result_and_flat_pod10_asan_parity() {
    let dir = temp_dir("kova_tracked_borrow_asan");
    let src_path = dir.join("tracked_borrow_asan.taut");
    fs::write(
        &src_path,
        r#"import std.collections

record Hdr10 {
    f0 Int
    f1 Int
    f2 Int
    f3 Int
    f4 Int
    f5 Int
    f6 Int
    f7 Int
    f8 Int
    f9 Int
}

record HeapState {
    headers List[Hdr10]
    next_id Int
}

record VmInst {
    heap HeapState
    mems List[LinearMem]
}

fn run_sync_ro(f fn() Int) Int {
    f()
}

record LinearMem {
    data Bytes
    pages Int
}

impl LinearMem {
    fn read_byte_sync(self, off Int) Int {
        run_sync_ro(|| self.data.get(off).as!(Int))
    }
    fn write_byte(inout self, off Int, v UInt8) {
        self.data.set(off, v)
    }
}

record HttpResp {
    body Bytes
    status Int
}

fn validate_req(x Int) Result[Int, Text] {
    if (x & 3) == 3 { return Err("bad_req") }
    Ok(x)
}

fn handle_echo(x Int) Result[HttpResp, Text] {
    let v = validate_req(x)?
    var b = Bytes.zeroed(4096)
    b.set(0, (v & 255).as!(UInt8))
    b.set(4095, ((v * 3) & 255).as!(UInt8))
    Ok(HttpResp { body = b, status = 200 })
}

fn exercise_nested_pod10(inout vm VmInst, rounds Int) Int {
    var checksum = 0
    var r = 0
    while r < rounds {
        vm.heap.headers = []
        var i = 0
        while i < 16 {
            vm.heap.headers.push(Hdr10 {
                f0 = r, f1 = i, f2 = 2, f3 = 3, f4 = 4,
                f5 = 5, f6 = 6, f7 = 7, f8 = 8, f9 = r + i
            })
            i += 1
        }
        vm.heap.next_id = len(vm.heap.headers)
        checksum += vm.heap.headers[15].f9
        r += 1
    }
    checksum
}

fn exercise_tracked_borrow(inout vm VmInst, rounds Int) Int {
    var sum = 0
    var r = 0
    while r < rounds {
        // 1. Tracked borrow + sync closure RO read + in-place mutation + write-back
        var m = vm.mems[0]
        sum += m.read_byte_sync(r & 63)
        m.write_byte(r & 63, ((r + 7) & 255).as!(UInt8))
        vm.mems[0] = m
        r += 1
    }
    // 2. Single live borrow promoted to LOCAL_UNIQUE(1) when slot overwritten
    let ro_borrow = vm.mems[0]
    vm.mems[0] = LinearMem { data = Bytes.zeroed(64), pages = 2 }
    sum += ro_borrow.read_byte_sync(10)
    // 3. Double live borrow fails closed to SHARED(2) when slot overwritten (zero UAF)
    let b1 = vm.mems[0]
    let b2 = vm.mems[0]
    vm.mems[0] = LinearMem { data = Bytes.zeroed(64), pages = 3 }
    sum += b1.pages + b2.pages + vm.mems[0].pages
    sum
}

pub fn main() Int {
    var vm = VmInst {
        heap = HeapState { headers = [], next_id = 0 },
        mems = [LinearMem { data = Bytes.zeroed(64), pages = 1 }]
    }
    let c1 = exercise_nested_pod10(vm, 64)
    // MVS snapshot isolation on nested record + flat POD list
    let vm_snap = vm
    let c2 = exercise_nested_pod10(vm, 8)
    let snap_ok = if len(vm_snap.heap.headers) == 16 && vm_snap.heap.headers[0].f0 == 63 { 1 } else { 0 }

    let c3 = exercise_tracked_borrow(vm, 128)

    // Discarded `?`-using Result[HttpResp, Text] in loop (both Ok & Err reclaimed)
    var i = 0
    while i < 256 {
        discard handle_echo(i)
        i += 1
    }

    let total = c1 + c2 + c3 + snap_ok * 100000
    print(total)
    0
}
"#,
    )
    .expect("write tracked_borrow_asan.taut");

    // 1. LLVM -O2 oracle
    let lbin = dir.join(if cfg!(windows) { "tb_llvm.exe" } else { "tb_llvm" });
    let lb = Command::new(taut_bin())
        .args(["build", src_path.to_str().unwrap(), "--backend", "llvm", "--opt", "O2", "-o", lbin.to_str().unwrap()])
        .output()
        .expect("build llvm");
    assert!(lb.status.success(), "llvm build failed:\n{}", String::from_utf8_lossy(&lb.stderr));
    let lr = Command::new(&lbin).output().expect("exec llvm");
    assert!(lr.status.success(), "llvm exec failed:\n{}", String::from_utf8_lossy(&lr.stderr));
    let first_line = |buf: &[u8]| {
        String::from_utf8_lossy(buf)
            .lines()
            .next()
            .unwrap_or("")
            .trim()
            .to_string()
    };
    let expected = first_line(&lr.stdout);
    assert!(!expected.is_empty(), "empty llvm output");

    // 2. Kova -O3 parity + ASan/UBSan memory safety check on Unix
    if taut_kova::find_kova_binary().is_ok() {
        let kbin = dir.join(if cfg!(windows) { "tb_kova.exe" } else { "tb_kova" });
        let kb = Command::new(taut_bin())
            .args(["build", src_path.to_str().unwrap(), "--backend", "kova", "--opt", "O3", "-o", kbin.to_str().unwrap()])
            .output()
            .expect("build kova -O3");
        assert!(kb.status.success(), "kova -O3 build failed:\n{}", String::from_utf8_lossy(&kb.stderr));
        let kr = Command::new(&kbin).output().expect("exec kova -O3");
        assert!(kr.status.success(), "kova -O3 exec failed:\n{}", String::from_utf8_lossy(&kr.stderr));
        assert_eq!(
            first_line(&kr.stdout),
            expected,
            "kova -O3 output mismatch vs llvm -O2"
        );

        #[cfg(unix)]
        {
            let ksan = dir.join("tb_kova_asan");
            let sb = Command::new(taut_bin())
                .env("TAUT_SANITIZE", "address,undefined")
                .args(["build", src_path.to_str().unwrap(), "--backend", "kova", "--opt", "O2", "-o", ksan.to_str().unwrap()])
                .output()
                .expect("build kova asan");
            assert!(sb.status.success(), "kova asan build failed:\n{}", String::from_utf8_lossy(&sb.stderr));
            let sr = Command::new(&ksan).output().expect("exec kova asan");
            assert!(
                sr.status.success(),
                "kova ASan+UBSan detected UAF/double-free/UB:\nstdout:\n{}\nstderr:\n{}",
                String::from_utf8_lossy(&sr.stdout),
                String::from_utf8_lossy(&sr.stderr)
            );
            assert_eq!(first_line(&sr.stdout), expected);
        }
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn static_no_runtime_zero_symbol_leak_and_shared_export_isolation_llvm_and_kova() {
    let dir = temp_dir("static_no_rt_zero_leak");
    let lib_a_src = dir.join("lib_a.taut");
    let lib_b_src = dir.join("lib_b.taut");
    fs::write(
        &lib_a_src,
        r#"
import std.ffi

fn internal_calc(bs Bytes) Int {
    var acc = 0
    var i = 0
    while i < len(bs) {
        acc += bs[i].as!(Int)
        i += 1
    }
    acc
}

@ffi.export("taut_lib_sum_a")
pub fn taut_lib_sum_a(a Int64, b Int64) Int64 {
    assert a >= 0 && a <= 200
    assert b >= 0 && b <= 200
    var bs = Bytes.new()
    bs.push(a.as!(UInt8))
    bs.push(b.as!(UInt8))
    bs.push(31u8)
    internal_calc(bs).as!(Int64)
}

pub fn main() Int { 0 }
"#,
    )
    .expect("write lib_a.taut");
    fs::write(
        &lib_b_src,
        r#"
import std.ffi

fn internal_helper_b(x Int) Int { x * 3 }

@ffi.export("taut_lib_sum_b")
pub fn taut_lib_sum_b(v Int64) Int64 {
    assert v >= -1000000 && v <= 1000000
    var ys List[Int] = [v.as!(Int), internal_helper_b(v.as!(Int))]
    ys.push(10)
    (ys[0] + ys[1] + ys[2]).as!(Int64)
}

pub fn main() Int { 0 }
"#,
    )
    .expect("write lib_b.taut");

    let static_ext = if cfg!(target_os = "windows") { "lib" } else { "a" };
    let assert_no_runtime_archive = |archive: &std::path::Path, backend: &str, export_sym: &str| {
        assert!(
            archive.exists() && fs::metadata(archive).unwrap().len() > 0,
            "{} --lib static --no-runtime produced missing/empty archive",
            backend
        );
        #[cfg(unix)]
        {
            let bytes = fs::read(archive).expect("read archive");
            assert_eq!(
                &bytes[..8],
                b"!<arch>\n",
                "{} archive missing Unix ar header",
                backend
            );
            let ar_t = Command::new("ar")
                .args(["t", archive.to_str().unwrap()])
                .output()
                .expect("run ar t");
            assert!(ar_t.status.success(), "ar t failed for {}", backend);
            let members = String::from_utf8_lossy(&ar_t.stdout);
            for bad_member in [
                "taut_rt_",
                "taut_rtpure_",
                "kova_taut_perceus_bridge",
                "kova_pure_taut_",
            ] {
                assert!(
                    !members.contains(bad_member),
                    "{} --lib static --no-runtime leaked runtime member `{}` in archive:\n{}",
                    backend,
                    bad_member,
                    members
                );
            }

            let nm_args: &[&str] = if cfg!(target_os = "macos") {
                &["-gU", archive.to_str().unwrap()]
            } else {
                &["-g", "--defined-only", archive.to_str().unwrap()]
            };
            let nm_out = Command::new("nm").args(nm_args).output().expect("run nm");
            assert!(
                nm_out.status.success(),
                "nm failed for {}: {}",
                backend,
                String::from_utf8_lossy(&nm_out.stderr)
            );
            let nm_txt = String::from_utf8_lossy(&nm_out.stdout);
            assert!(
                nm_txt.contains(export_sym),
                "{} --lib static --no-runtime missing exported symbol `{}`:\n{}",
                backend,
                export_sym,
                nm_txt
            );
            for line in nm_txt.lines() {
                let trimmed = line.trim();
                if trimmed.is_empty() || trimmed.ends_with(':') {
                    continue;
                }
                for forbidden in [
                    "_taut_rc_",
                    "taut_rc_",
                    "_taut_assert_fail",
                    "taut_assert_fail",
                    "_taut_rt_",
                    "taut_rt_",
                ] {
                    assert!(
                        !trimmed.contains(forbidden),
                        "{} --lib static --no-runtime leaked runtime symbol `{}` in defined nm line `{}`:\n{}",
                        backend,
                        forbidden,
                        trimmed,
                        nm_txt
                    );
                }
            }
        }
    };

    // 1. LLVM `--lib static --no-runtime` zero-symbol-leak check
    let llvm_no_rt = dir.join(format!("liba_llvm_nort.{}", static_ext));
    let out = Command::new(taut_bin())
        .args([
            "build",
            lib_a_src.to_str().unwrap(),
            "--backend",
            "llvm",
            "--opt",
            "O2",
            "--lib",
            "static",
            "--no-runtime",
            "-o",
            llvm_no_rt.to_str().unwrap(),
        ])
        .output()
        .expect("run llvm --lib static --no-runtime");
    assert!(
        out.status.success(),
        "LLVM --lib static --no-runtime failed:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert_no_runtime_archive(&llvm_no_rt, "llvm", "taut_lib_sum_a");

    // 2. Kova `--lib static --no-runtime` zero-symbol-leak + `--lib shared` export isolation + co-link
    if taut_kova::find_kova_binary().is_ok() {
        let kova_no_rt = dir.join(format!("libb_kova_nort.{}", static_ext));
        let kout = Command::new(taut_bin())
            .args([
                "build",
                lib_b_src.to_str().unwrap(),
                "--backend",
                "kova",
                "--opt",
                "O2",
                "--lib",
                "static",
                "--no-runtime",
                "-o",
                kova_no_rt.to_str().unwrap(),
            ])
            .output()
            .expect("run kova --lib static --no-runtime");
        assert!(
            kout.status.success(),
            "Kova --lib static --no-runtime failed:\n{}\n{}",
            String::from_utf8_lossy(&kout.stdout),
            String::from_utf8_lossy(&kout.stderr)
        );
        assert_no_runtime_archive(&kova_no_rt, "kova", "taut_lib_sum_b");

        // 2b. Kova `--lib static` (with runtime) co-linked with Kova `--lib static --no-runtime`!
        let kova_with_rt = dir.join(format!("liba_kova_rt.{}", static_ext));
        let kout_a = Command::new(taut_bin())
            .args([
                "build",
                lib_a_src.to_str().unwrap(),
                "--backend",
                "kova",
                "--opt",
                "O2",
                "--lib",
                "static",
                "-o",
                kova_with_rt.to_str().unwrap(),
            ])
            .output()
            .expect("run kova --lib static");
        assert!(
            kout_a.status.success(),
            "Kova --lib static failed:\n{}\n{}",
            String::from_utf8_lossy(&kout_a.stdout),
            String::from_utf8_lossy(&kout_a.stderr)
        );

        #[cfg(unix)]
        {
            let host_c = dir.join("host_colink.c");
            let host_bin = dir.join("host_colink");
            fs::write(
                &host_c,
                r#"
#include <stdint.h>
#include <stdio.h>
extern int64_t taut_lib_sum_a(int64_t a, int64_t b);
extern int64_t taut_lib_sum_b(int64_t v);
int main(void) {
    int64_t a = taut_lib_sum_a(10, 20); // 10 + 20 + 30 + 1 = 61
    int64_t b = taut_lib_sum_b(5);      // 5 + 15 + 10 = 30
    printf("kova_colink=%lld\n", (long long)(a + b));
    return (a == 61 && b == 30) ? 0 : 1;
}
"#,
            )
            .expect("write host_colink.c");
            let mut cc = Command::new("cc");
            cc.args([
                "-O2",
                host_c.to_str().unwrap(),
                kova_with_rt.to_str().unwrap(),
                kova_no_rt.to_str().unwrap(),
                "-lpthread",
                "-lm",
            ]);
            if cfg!(target_os = "linux") {
                cc.arg("-ldl");
            }
            let cc_out = cc
                .args(["-o", host_bin.to_str().unwrap()])
                .output()
                .expect("link kova static colink");
            assert!(
                cc_out.status.success(),
                "C host co-link of Kova static + static --no-runtime failed:\n{}",
                String::from_utf8_lossy(&cc_out.stderr)
            );
            let run = Command::new(&host_bin).output().expect("run host_colink");
            assert!(
                run.status.success(),
                "host_colink failed: stdout={} stderr={}",
                String::from_utf8_lossy(&run.stdout),
                String::from_utf8_lossy(&run.stderr)
            );
            assert!(
                String::from_utf8_lossy(&run.stdout).contains("kova_colink=91"),
                "unexpected colink stdout: {}",
                String::from_utf8_lossy(&run.stdout)
            );

            // 2c. Kova `--lib shared` exports ONLY `@ffi.export` symbols!
            let shared_ext = if cfg!(target_os = "macos") { "dylib" } else { "so" };
            let shared_out = dir.join(format!("liba_kova.{}", shared_ext));
            let sout = Command::new(taut_bin())
                .args([
                    "build",
                    lib_a_src.to_str().unwrap(),
                    "--backend",
                    "kova",
                    "--opt",
                    "O2",
                    "--lib",
                    "shared",
                    "-o",
                    shared_out.to_str().unwrap(),
                ])
                .output()
                .expect("run kova --lib shared");
            assert!(
                sout.status.success() && shared_out.exists(),
                "Kova --lib shared failed:\n{}\n{}",
                String::from_utf8_lossy(&sout.stdout),
                String::from_utf8_lossy(&sout.stderr)
            );
            let nm_args: &[&str] = if cfg!(target_os = "macos") {
                &["-gU", shared_out.to_str().unwrap()]
            } else {
                &["-D", "--defined-only", shared_out.to_str().unwrap()]
            };
            let nm_sh = Command::new("nm").args(nm_args).output().expect("nm shared");
            assert!(nm_sh.status.success(), "nm shared failed");
            let sh_txt = String::from_utf8_lossy(&nm_sh.stdout);
            assert!(
                sh_txt.contains("taut_lib_sum_a"),
                "Kova --lib shared missing `@ffi.export` symbol:\n{}",
                sh_txt
            );
            for forbidden in [
                "taut_rc_alloc",
                "taut_list_push",
                "taut_fn_internal_calc",
                "taut_fn_main",
                "kova_taut_list_new",
            ] {
                assert!(
                    !sh_txt.contains(forbidden),
                    "Kova --lib shared leaked internal symbol `{}`:\n{}",
                    forbidden,
                    sh_txt
                );
            }
        }
    }

    let _ = fs::remove_dir_all(&dir);
}
