use std::fs;
use std::path::Path;
use std::process::Command;

fn run_taut(args: &[&str]) -> std::process::Output {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    Command::new(taut_bin)
        .current_dir(repo_root)
        .env("TAUT_NO_DISK_CACHE", "1")
        .env("TAUT_NO_CACHE", "1")
        .args(args)
        .output()
        .expect("run taut")
}

fn normalize_run_stdout(raw: &str) -> String {
    raw.lines()
        .filter(|l| {
            let t = l.trim();
            !t.starts_with("Verified (")
                && !t.starts_with("main() =>")
                && !t.starts_with("Perceus/Async stats:")
        })
        .collect::<Vec<_>>()
        .join("\n")
        .trim()
        .to_string()
}

fn has_kova_cli() -> bool {
    taut_kova::is_kova_available()
}

fn has_lean_cli() -> bool {
    Command::new("lean")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

fn run_four_backends(file: &Path, extra_args: &[&str], expected_stdout: &str) {
    let f = file.to_str().unwrap();
    let mut backends = vec!["mir", "jit", "aot"];
    if has_kova_cli() {
        backends.push("kova");
    }
    for backend in backends {
        let mut args = vec!["run", "--backend", backend];
        args.extend_from_slice(extra_args);
        args.push(f);
        let out = run_taut(&args);
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "backend `{}` failed on `{}`:\nstdout:\n{}\nstderr:\n{}",
            backend,
            f,
            stdout,
            stderr
        );
        assert_eq!(
            normalize_run_stdout(&stdout),
            expected_stdout.trim(),
            "backend `{}` stdout mismatch on `{}`:\nraw stdout:\n{}\nstderr:\n{}",
            backend,
            f,
            stdout,
            stderr
        );
    }
}

#[test]
fn wave2_qfbv_bitvector_proof_and_mutant_refutation() {
    let tmp = std::env::temp_dir().join(format!("taut_wave2_qfbv_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    // Positive: Kova AArch64 ADD imm12 encoder + Spindle ObMeta 64-bit bitfield packing
    // both verified automatically by 64-bit QF_BV without any manual annotations.
    let ok_file = tmp.join("ok_qfbv.taut");
    fs::write(
        &ok_file,
        r#"import std.ffi
import std.verify

@ffi.repr(UInt64)
record ObMeta {
    kind UInt64 : 16,
    gc UInt64 : 8,
    is_marked Bool : 1,
}

pub pure fn enc_add_imm(rd Int, rn Int, imm12 Int) Int
requires 0 <= rd && rd <= 31
requires 0 <= rn && rn <= 31
requires 0 <= imm12 && imm12 <= 4095
ensures (result & 31) == rd
ensures ((result >> 5) & 31) == rn
ensures ((result >> 10) & 4095) == imm12
ensures ((result >> 22) & 1023) == 580
{
    (580 << 22) | (imm12 << 10) | (rn << 5) | rd
}

pub pure fn pack_ob_meta_raw(kind UInt64, gc UInt64) UInt64
requires kind <= 65535
requires gc <= 255
ensures (result & 65535) == kind
ensures ((result >> 16) & 255) == gc
{
    (kind & 65535) | (gc << 16)
}

pub pure fn ob_meta_roundtrip(kind UInt64, gc UInt64, marked Bool) Bool
requires kind <= 65535
requires gc <= 255
ensures result == true
{
    let hdr = ObMeta { kind = kind, gc = gc, is_marked = marked }
    hdr.kind == kind && hdr.gc == gc && hdr.is_marked == marked
}

pub fn main() Unit {
    let w = enc_add_imm(3, 7, 42)
    let raw = pack_ob_meta_raw(1234, 77)
    let ok = ob_meta_roundtrip(500, 9, true)
    print(w & 31)
    print((raw >> 16) & 255)
    print(ok)
}
"#,
    )
    .unwrap();

    let chk_ok = run_taut(&["check", ok_file.to_str().unwrap()]);
    let chk_ok_out = format!(
        "{}\n{}",
        String::from_utf8_lossy(&chk_ok.stdout),
        String::from_utf8_lossy(&chk_ok.stderr)
    );
    assert!(
        chk_ok.status.success(),
        "QF_BV bit-packing + ObMeta roundtrip must pass `taut check`:\n{}",
        chk_ok_out
    );

    // Negative control: mutant swaps `rd` and `rn` -> MUST fail closed with counterexample!
    let bad_file = tmp.join("bad_qfbv_mutant.taut");
    fs::write(
        &bad_file,
        r#"pub pure fn enc_add_imm_mutant(rd Int, rn Int, imm12 Int) Int
requires 0 <= rd && rd <= 31
requires 0 <= rn && rn <= 31
requires 0 <= imm12 && imm12 <= 4095
ensures (result & 31) == rd
ensures ((result >> 5) & 31) == rn
{
    (580 << 22) | (imm12 << 10) | (rd << 5) | rn
}

pub fn main() Unit {
    print(enc_add_imm_mutant(1, 2, 3))
}
"#,
    )
    .unwrap();

    let chk_bad = run_taut(&["check", bad_file.to_str().unwrap()]);
    let chk_bad_out = format!(
        "{}\n{}",
        String::from_utf8_lossy(&chk_bad.stdout),
        String::from_utf8_lossy(&chk_bad.stderr)
    );
    assert!(
        !chk_bad.status.success(),
        "Mutated AArch64 encoder MUST fail closed:\n{}",
        chk_bad_out
    );
    assert!(
        chk_bad_out.contains("V1004") || chk_bad_out.contains("counterexample"),
        "Mutated encoder must emit postcondition refutation / counterexample:\n{}",
        chk_bad_out
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn wave2_verify_pin_and_verify_proofs_pins_cli() {
    let tmp = std::env::temp_dir().join(format!("taut_wave2_pins_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(tmp.join("proofs/lean4")).unwrap();
    fs::create_dir_all(tmp.join("verify")).unwrap();

    let lean_proof = tmp.join("proofs/lean4/Spec.lean");
    fs::write(
        &lean_proof,
        "theorem add_one_gt (x : Int) : x + 1 > x := by omega\n",
    )
    .unwrap();

    let src_file = tmp.join("kernel.taut");
    let valid_src = r#"import std.verify

@verify.pin("proofs/lean4/Spec.lean#add_one_gt")
pub pure fn add_one(x Int) Int
requires x < 1000
ensures result > x
{
    x + 1
}

pub fn main() Unit {
    print(add_one(41))
}
"#;
    fs::write(&src_file, valid_src).unwrap();

    // First verify `taut check` accepts `@verify.pin(...)`.
    let chk = run_taut(&["check", src_file.to_str().unwrap()]);
    assert!(
        chk.status.success(),
        "`taut check` must accept `@verify.pin`: {}",
        String::from_utf8_lossy(&chk.stderr)
    );

    let pins_file = tmp.join("verify/pins.txt");
    let report_json = tmp.join("verify/receipt.json");
    let lean_available = has_lean_cli();
    let solver_arg = if lean_available { "auto" } else { "kernel" };

    // 1. `--update-pins` generates manifest + audits Lean 4 proof (when `lean` is installed) + emits D-53 JSON report.
    let upd_out = run_taut(&[
        "verify-proofs",
        "--solver",
        solver_arg,
        "--pins",
        pins_file.to_str().unwrap(),
        "--scan",
        tmp.to_str().unwrap(),
        "--update-pins",
        "--report-json",
        report_json.to_str().unwrap(),
    ]);
    let gen_out = format!(
        "{}\n{}",
        String::from_utf8_lossy(&upd_out.stdout),
        String::from_utf8_lossy(&upd_out.stderr)
    );
    assert!(
        upd_out.status.success(),
        "`taut verify-proofs --pins --update-pins` failed:\n{}",
        gen_out
    );
    let manifest_text = fs::read_to_string(&pins_file).expect("pins manifest created");
    let has_pin_entry = manifest_text.lines().any(|l| {
        let parts: Vec<&str> = l.split_whitespace().collect();
        parts.len() >= 3
            && parts[0].ends_with("::add_one")
            && parts[1].len() == 64
            && parts[1].chars().all(|c| c.is_ascii_hexdigit())
    });
    assert!(
        has_pin_entry,
        "expected canonical 64-hex sha256 pin entry:\n{}",
        manifest_text
    );
    let receipt_text = fs::read_to_string(&report_json).expect("D-53 JSON receipt created");
    assert!(
        receipt_text.contains("\"d53_non_conflating\": true")
            && receipt_text.contains("\"source_token_pins\"")
            && receipt_text.contains("\"lean4_proof_audit\"")
            && receipt_text.contains("\"ok\": true"),
        "expected D-53 non-conflating JSON report:\n{}",
        receipt_text
    );

    // 2. Comment & whitespace edits inside the pinned function MUST keep the exact same hash!
    let reformatted_src = r#"import std.verify

@verify.pin("proofs/lean4/Spec.lean#add_one_gt")
pub pure fn add_one(x Int) Int
requires x < 1000
ensures result > x
{
    // comment explaining the increment
    x    +    1
}

pub fn main() Unit {
    print(add_one(41))
}
"#;
    fs::write(&src_file, reformatted_src).unwrap();
    let v_ok = run_taut(&[
        "verify-proofs",
        "--solver",
        solver_arg,
        "--pins",
        pins_file.to_str().unwrap(),
        "--scan",
        tmp.to_str().unwrap(),
    ]);
    assert!(
        v_ok.status.success(),
        "Comment/whitespace edit must preserve token-hash pin:\n{}\n{}",
        String::from_utf8_lossy(&v_ok.stdout),
        String::from_utf8_lossy(&v_ok.stderr)
    );

    // 3. 1-token body mutation MUST FAIL CLOSED!
    let mutated_src = valid_src.replace("x + 1", "x + 2");
    fs::write(&src_file, &mutated_src).unwrap();
    let v_drift = run_taut(&[
        "verify-proofs",
        "--solver",
        solver_arg,
        "--pins",
        pins_file.to_str().unwrap(),
        "--scan",
        tmp.to_str().unwrap(),
    ]);
    assert!(
        !v_drift.status.success(),
        "1-token change in pinned fn MUST fail closed:\n{}\n{}",
        String::from_utf8_lossy(&v_drift.stdout),
        String::from_utf8_lossy(&v_drift.stderr)
    );

    // 4. Restore valid source, inject `sorry` in Lean proof -> MUST FAIL CLOSED (when `lean` is installed)!
    if lean_available {
        fs::write(&src_file, valid_src).unwrap();
        fs::write(
            &lean_proof,
            "theorem add_one_gt (x : Int) : x + 1 > x := by sorry\n",
        )
        .unwrap();
        let v_sorry = run_taut(&[
            "verify-proofs",
            "--pins",
            pins_file.to_str().unwrap(),
            "--scan",
            tmp.to_str().unwrap(),
        ]);
        assert!(
            !v_sorry.status.success(),
            "Lean 4 proof containing `sorry` MUST fail closed:\n{}\n{}",
            String::from_utf8_lossy(&v_sorry.stdout),
            String::from_utf8_lossy(&v_sorry.stderr)
        );
    }

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn wave2_for_auto_bounds_elision_and_indexed_iter_four_backends() {
    let tmp = std::env::temp_dir().join(format!("taut_wave2_for_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    let src_file = tmp.join("for_bounds.taut");
    fs::write(
        &src_file,
        r#"import std.verify

@verify.checkfree
pub fn sum_list_zero_checks(xs List[Int]) Int {
    var acc = 0
    for i in 0..len(xs) {
        acc = acc.wrapping_add(xs[i])
    }
    acc
}

@verify.checkfree
pub fn bump_in_place_zero_checks(inout xs List[Int]) Unit {
    for i in 0..len(xs) {
        xs[i] = xs[i].wrapping_add(1)
    }
}

pub fn weighted_sum_list(xs List[Int]) Int {
    var acc = 0
    for i, x in xs {
        acc = acc + (i + 1) * x
    }
    acc
}

pub fn weighted_sum_fixed() Int {
    let arr [UInt8; 4] = [10u8, 20u8, 30u8, 40u8]
    var acc = 0
    for i, x in arr {
        acc = acc + i * (x as Int)
    }
    acc
}

pub fn main() Unit {
    var xs = [10, 20, 30]
    let s0 = sum_list_zero_checks(xs)
    bump_in_place_zero_checks(xs)
    let s1 = sum_list_zero_checks(xs)
    let ws = weighted_sum_list(xs)
    let wf = weighted_sum_fixed()
    print(s0)
    print(s1)
    print(ws)
    print(wf)
}
"#,
    )
    .unwrap();

    let chk = run_taut(&["check", src_file.to_str().unwrap()]);
    assert!(
        chk.status.success(),
        "`@verify.checkfree` for-loop auto-bounds elision must pass:\n{}\n{}",
        String::from_utf8_lossy(&chk.stdout),
        String::from_utf8_lossy(&chk.stderr)
    );

    // s0 = 10+20+30 = 60; after bump xs = [11, 21, 31]; s1 = 63;
    // ws = 1*11 + 2*21 + 3*31 = 11 + 42 + 93 = 146;
    // wf = 0*10 + 1*20 + 2*30 + 3*40 = 200
    run_four_backends(&src_file, &[], "60\n63\n146\n200");

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn wave2_wrapping_block_strict_overflow_ir_and_soundness() {
    let tmp = std::env::temp_dir().join(format!("taut_wave2_wrap_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    let src_file = tmp.join("wrap_ok.taut");
    fs::write(
        &src_file,
        r#"import std.verify

@verify.checkfree
pub fn mix_hash(seed Int, x Int) Int {
    wrapping {
        let h1 = seed * 16777619
        let h2 = h1 ^ x
        h2 + 1
    }
}

@verify.checkfree
pub fn wrap_u8_add(a UInt8, b UInt8) UInt8 {
    wrapping { a + b }
}

@verify.checkfree
pub fn wrap_i64_max_plus_one() Int {
    let m = 9223372036854775807
    wrapping { m + 1 }
}

pub fn main() Unit {
    let h = mix_hash(2166136261, 42)
    let u = wrap_u8_add(250u8, 10u8)
    let w = wrap_i64_max_plus_one()
    print(h)
    print(u as Int)
    print(w < 0)
}
"#,
    )
    .unwrap();

    // 1. Must pass `--strict-overflow` AND `@verify.checkfree`.
    let chk = run_taut(&["check", "--strict-overflow", src_file.to_str().unwrap()]);
    assert!(
        chk.status.success(),
        "`wrapping {{ ... }}` under `--strict-overflow` + `@verify.checkfree` failed:\n{}\n{}",
        String::from_utf8_lossy(&chk.stdout),
        String::from_utf8_lossy(&chk.stderr)
    );

    // 2. Emit Kova KIR under `--checked-overflow` (when `kova` is installed) and assert `mix_hash` has 0 `.ovf` ops!
    if has_kova_cli() {
        let kir_path = tmp.join("wrap.kir");
        let kova_bin = tmp.join("wrap_kova_bin");
        let b_kova = run_taut(&[
            "build",
            "--backend",
            "kova",
            "--checked-overflow",
            "--emit-kir",
            kir_path.to_str().unwrap(),
            "-o",
            kova_bin.to_str().unwrap(),
            src_file.to_str().unwrap(),
        ]);
        assert!(
            b_kova.status.success(),
            "kova build --emit-kir failed:\n{}",
            String::from_utf8_lossy(&b_kova.stderr)
        );
        let kir = fs::read_to_string(&kir_path).unwrap();
        let mix_section = kir
            .split("fn @taut_fn_mix_hash")
            .nth(1)
            .and_then(|s| s.split("\nfn @").next())
            .expect("mix_hash in KIR");
        assert!(
            !mix_section.contains(".ovf."),
            "wrapping block in `mix_hash` must emit 0 `.ovf` ops in Kova KIR:\n{}",
            mix_section
        );
    }

    // 3. Emit LLVM IR under `--checked-overflow` and assert `mix_hash` has 0 `with.overflow`!
    let ll_path = tmp.join("wrap.ll");
    let aot_bin = tmp.join("wrap_aot_bin");
    let b_ll = run_taut(&[
        "build",
        "--backend",
        "llvm",
        "--checked-overflow",
        "--emit-llvm",
        ll_path.to_str().unwrap(),
        "-o",
        aot_bin.to_str().unwrap(),
        src_file.to_str().unwrap(),
    ]);
    assert!(
        b_ll.status.success(),
        "aot build --emit-llvm failed:\n{}",
        String::from_utf8_lossy(&b_ll.stderr)
    );
    let ll = fs::read_to_string(&ll_path).unwrap();
    let ll_mix = ll
        .split("@taut_fn_mix_hash")
        .nth(1)
        .and_then(|s| s.split("\ndefine ").next())
        .expect("mix_hash in LLVM IR");
    assert!(
        !ll_mix.contains("with.overflow"),
        "wrapping block in `mix_hash` must emit 0 `with.overflow` in LLVM IR:\n{}",
        ll_mix
    );

    // 4. 4-backend exact wraparound parity!
    let expected_h: i64 = (2166136261_i64.wrapping_mul(16777619) ^ 42).wrapping_add(1);
    run_four_backends(
        &src_file,
        &[],
        &format!("{}\n4\ntrue", expected_h),
    );

    // 5. Soundness negative control: `wrapping { x + 1 }` MUST NOT falsely prove `result > 0`!
    let unsound_file = tmp.join("wrap_unsound.taut");
    fs::write(
        &unsound_file,
        r#"pub pure fn bad_wrap(x Int) Int
requires x > 0
ensures result > 0
{
    wrapping { x + 1 }
}

pub fn main() Unit {
    print(bad_wrap(1))
}
"#,
    )
    .unwrap();
    let chk_bad = run_taut(&["check", unsound_file.to_str().unwrap()]);
    assert!(
        !chk_bad.status.success(),
        "SOUNDNESS VIOLATION: `wrapping {{ x + 1 }}` must NOT prove `result > 0` for arbitrary `x > 0`!"
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn wave2_ffi_repr_unit_enum_methods_count_name_and_switch_lowering() {
    let tmp = std::env::temp_dir().join(format!("taut_wave2_enum_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    let src_file = tmp.join("repr_enum.taut");
    fs::write(
        &src_file,
        r#"import std.ffi
import std.verify

@ffi.repr(UInt8)
@derive(EnumName)
pub enum Op {
    Add = 0
    Sub = 1
    Mul = 2
    Div = 3
}

pub const OP_COSTS [UInt8; 4] = comptime {
    [1u8, 1u8, 3u8, 8u8]
}

pub const OP_COUNT_CHECK Int = comptime {
    Op.COUNT
}

@verify.checkfree
pub fn op_cost_from_tag(op Op) Int {
    let idx = op.tag() as Int
    OP_COSTS[idx] as Int
}

pub fn dispatch_op(op Op, a Int, b Int) Int {
    match op {
        Op.Add => a + b
        Op.Sub => a - b
        Op.Mul => a * b
        Op.Div => a + b + 100
    }
}

pub fn main() Unit {
    let c = op_cost_from_tag(Op.Div)
    let r = dispatch_op(Op.Mul, 6, 7)
    let round = match Op.from_tag(2u8) {
        Some(op) => op.name()
        None => "none"
    }
    let miss = match Op.from_tag(99u8) {
        Some(op) => op.name()
        None => "none"
    }
    print(Op.COUNT)
    print(c)
    print(r)
    print(round)
    print(miss)
}
"#,
    )
    .unwrap();

    // 1. `@verify.checkfree` passes using L0 range fact from `.tag()` + `Op.COUNT`!
    let chk = run_taut(&["check", src_file.to_str().unwrap()]);
    assert!(
        chk.status.success(),
        "@ffi.repr(UInt8) enum + .tag() L0 range + Op.COUNT + EnumName check failed:\n{}\n{}",
        String::from_utf8_lossy(&chk.stdout),
        String::from_utf8_lossy(&chk.stderr)
    );

    // 2. Verify Kova KIR emits `switch` (when `kova` is installed) and LLVM IR emits `switch`!
    if has_kova_cli() {
        let kir_path = tmp.join("enum.kir");
        let kova_bin = tmp.join("enum_kova_bin");
        let b_kova = run_taut(&[
            "build",
            "--backend",
            "kova",
            "--emit-kir",
            kir_path.to_str().unwrap(),
            "-o",
            kova_bin.to_str().unwrap(),
            src_file.to_str().unwrap(),
        ]);
        assert!(
            b_kova.status.success(),
            "kova build enum failed:\n{}",
            String::from_utf8_lossy(&b_kova.stderr)
        );
        let kir = fs::read_to_string(&kir_path).unwrap();
        assert!(
            kir.contains("switch %") && kir.contains("data @__kova_rodata_arr_OP_COSTS"),
            "Kova KIR must lower `@ffi.repr(UInt8)` enum match to `switch` AND emit `.rodata` for OP_COSTS:\n{}",
            kir
        );
    }

    let ll_path = tmp.join("enum.ll");
    let aot_bin = tmp.join("enum_aot_bin");
    let b_ll = run_taut(&[
        "build",
        "--backend",
        "llvm",
        "--emit-llvm",
        ll_path.to_str().unwrap(),
        "-o",
        aot_bin.to_str().unwrap(),
        src_file.to_str().unwrap(),
    ]);
    assert!(
        b_ll.status.success(),
        "aot build enum failed:\n{}",
        String::from_utf8_lossy(&b_ll.stderr)
    );
    let ll = fs::read_to_string(&ll_path).unwrap();
    assert!(
        ll.contains("switch i64") || ll.contains("switch i8"),
        "LLVM IR must lower `@ffi.repr(UInt8)` enum match to `switch`:\n{}",
        ll
    );

    // 3. 4-backend runtime parity!
    run_four_backends(&src_file, &[], "4\n8\n42\nMul\nnone");

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn wave2_comptime_rodata_table_and_bitfield_four_backends_and_lean4() {
    let tmp = std::env::temp_dir().join(format!("taut_wave2_rodata_bf_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    let src_file = tmp.join("rodata_bf.taut");
    fs::write(
        &src_file,
        r#"import std.ffi
import std.mem
import std.verify

pub const SQUARES [UInt8; 8] = comptime {
    [0u8, 1u8, 4u8, 9u8, 16u8, 25u8, 36u8, 49u8]
}

pub const REPEAT_LUT [UInt16; 4] = comptime {
    [7u16; 4]
}

@ffi.repr(UInt64)
pub record ObMeta {
    kind UInt64 : 16,
    gc UInt64 : 8,
    is_marked Bool : 1,
}

@mem.no_heap
@verify.checkfree
pub fn sum_squares_no_heap() Int {
    var total = 0
    for i in 0..len(SQUARES) {
        total = total.wrapping_add(SQUARES[i] as Int)
    }
    total.wrapping_add(REPEAT_LUT[2] as Int)
}

@mem.no_heap
pub pure fn pack_meta(k UInt64, g UInt64, m Bool) UInt64
    requires k <= 65535 && g <= 255
{
    let h = ObMeta { kind = k, gc = g, is_marked = m }
    h.raw()
}

pub pure fn unpack_kind_plus_gc(raw UInt64) UInt64 {
    let h = ObMeta.from_raw(raw)
    h.kind + h.gc
}

pub fn main() Unit {
    let s = sum_squares_no_heap()
    let raw = pack_meta(513, 19, true)
    let h = ObMeta.from_raw(raw)
    let inline_raw = ObMeta { kind = 7, gc = 2, is_marked = false }.raw()
    let sum_kg = unpack_kind_plus_gc(raw)
    print(s)
    print(h.kind as Int)
    print(h.gc as Int)
    print(h.is_marked)
    print(sum_kg as Int)
    print(inline_raw as Int)
}
"#,
    )
    .unwrap();

    // 1. Check `@mem.no_heap` + `@verify.checkfree` + `--export-lean4`.
    let lean_dir = tmp.join("lean_out");
    let chk = run_taut(&[
        "check",
        "--export-lean4",
        lean_dir.to_str().unwrap(),
        src_file.to_str().unwrap(),
    ]);
    assert!(
        chk.status.success(),
        "`rodata_bf.taut` check + --export-lean4 failed:\n{}\n{}",
        String::from_utf8_lossy(&chk.stdout),
        String::from_utf8_lossy(&chk.stderr)
    );
    let lean_spec = fs::read_to_string(lean_dir.join("TautSpec.lean")).unwrap();
    assert!(
        lean_spec.contains("structure ObMeta where")
            && lean_spec.contains("def ObMeta.raw")
            && lean_spec.contains("def ObMeta.from_raw"),
        "Lean 4 export must emit `ObMeta` bitfield structure + raw/from_raw:\n{}",
        lean_spec
    );

    // 2. Verify `.rodata` symbol emission in Kova KIR (when `kova` is installed) and LLVM IR!
    if has_kova_cli() {
        let kir_path = tmp.join("rodata.kir");
        let kova_bin = tmp.join("rodata_kova_bin");
        let b_kova = run_taut(&[
            "build",
            "--backend",
            "kova",
            "--emit-kir",
            kir_path.to_str().unwrap(),
            "-o",
            kova_bin.to_str().unwrap(),
            src_file.to_str().unwrap(),
        ]);
        assert!(
            b_kova.status.success(),
            "kova build rodata+bitfield failed:\n{}",
            String::from_utf8_lossy(&b_kova.stderr)
        );
        let kir = fs::read_to_string(&kir_path).unwrap();
        assert!(
            kir.contains("data @__kova_rodata_arr_SQUARES")
                && kir.contains("data @__kova_rodata_arr_REPEAT_LUT"),
            "Kova KIR must emit static `.rodata` data directives for `comptime const` tables:\n{}",
            kir
        );
    }

    let ll_path = tmp.join("rodata.ll");
    let aot_bin = tmp.join("rodata_aot_bin");
    let b_ll = run_taut(&[
        "build",
        "--backend",
        "llvm",
        "--emit-llvm",
        ll_path.to_str().unwrap(),
        "-o",
        aot_bin.to_str().unwrap(),
        src_file.to_str().unwrap(),
    ]);
    assert!(
        b_ll.status.success(),
        "aot build rodata+bitfield failed:\n{}",
        String::from_utf8_lossy(&b_ll.stderr)
    );
    let ll = fs::read_to_string(&ll_path).unwrap();
    assert!(
        ll.contains("@__taut_rodata_arr_SQUARES = private unnamed_addr constant [8 x i8]")
            && ll.contains("@__taut_rodata_arr_REPEAT_LUT = private unnamed_addr constant [4 x i16]"),
        "LLVM IR must emit static `.rodata` constant globals for `comptime const` tables:\n{}",
        ll
    );

    // 3. 4-backend runtime parity!
    // s = (0+1+4+9+16+25+36+49) + 7 = 140 + 7 = 147
    // inline_raw = 7 | (2 << 16) = 131079
    run_four_backends(&src_file, &[], "147\n513\n19\ntrue\n532\n131079");

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn def74_and_def75_macho_link_section_and_kova_split_repr_enum_with_extern_free() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let tmp = std::env::temp_dir().join(format!(
        "taut_def74_def75_keel_m1_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let kpkg = tmp.join("kpkg");
    let tdir = tmp.join("tests");
    fs::create_dir_all(&kpkg).unwrap();
    fs::create_dir_all(&tdir).unwrap();

    fs::write(
        tmp.join("taut.toml"),
        "[package]\nname = \"keel_repro\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();

    // Package A: `@ffi.repr(UInt8)` enum + ELF-style `@codegen.link_section(".text.boot")`
    // + `@codegen.link_section(".data.boot")` static global (exact Keel M1 pattern).
    let kpkg_src = r#"import std.ffi
import std.codegen

@ffi.repr(UInt8)
pub enum KernelErr {
    Ok = 0,
    OutOfMemory = 1,
    InvalidCap = 2,
    PermDenied = 3,
}

@codegen.link_section(".text.boot")
pub fn boot_magic() Int {
    42
}

@codegen.link_section(".data.boot")
@static_global
pub var g_boot_rev Int = 7
"#;
    fs::write(kpkg.join("kpkg.taut"), kpkg_src).unwrap();

    // Package B (test package): imports `kpkg`, declares user `extern "C" fn calloc/free(UInt64)`
    // (colliding with internal libc `@free` before DEF-75 fix!), and calls cross-module D-60
    // `.tag()`, `.from_tag()`, `.name()`, AND `@codegen.link_section(".text.boot")` functions!
    let test_src = r#"import keel_repro.kpkg

extern "C" fn calloc(nmemb UInt64, size UInt64) UInt64
extern "C" fn free(ptr UInt64)

fn alloc_and_free_u64() Int {
    unsafe {
        let p = calloc(4 as UInt64, 8 as UInt64)
        assert p != (0 as UInt64)
        free(p)
        1
    }
}

@test
fn test_def74_link_section_and_def75_cross_mod_repr_enum() {
    assert alloc_and_free_u64() == 1
    assert kpkg.boot_magic() == 42
    assert kpkg.KernelErr.PermDenied.tag() == (3 as UInt8)
    assert kpkg.KernelErr.COUNT == 4
    match kpkg.KernelErr.from_tag(3 as UInt8) {
        Some(v) => {
            assert v.tag() == (3 as UInt8)
            assert v.name() == "PermDenied"
        }
        None => { assert false }
    }
    match kpkg.KernelErr.from_tag(99 as UInt8) {
        Some(_) => { assert false }
        None => {}
    }
}
"#;
    fs::write(tdir.join("kpkg_test.taut"), test_src).unwrap();

    // 1. Hosted `--backend aot` (LLVM): tests DEF-74 Mach-O normalization of `.text.boot`/`.data.boot`
    //    on macOS Darwin as well as ELF/COFF on Linux/Windows!
    let aot_out = Command::new(taut_bin)
        .args(["test", "--backend", "aot", tdir.to_str().unwrap()])
        .env("TAUT_NO_CACHE", "1")
        .env("TAUT_NO_DISK_CACHE", "1")
        .output()
        .expect("run taut test --backend aot");
    assert!(
        aot_out.status.success(),
        "DEF-74/DEF-75 `taut test --backend aot` failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&aot_out.stdout),
        String::from_utf8_lossy(&aot_out.stderr)
    );
    assert!(
        String::from_utf8_lossy(&aot_out.stdout).contains("1 passed; 0 failed"),
        "expected 1 passed on aot:\n{}",
        String::from_utf8_lossy(&aot_out.stdout)
    );

    // 2. Hosted `--backend kova` (multi-unit split compilation!): tests DEF-75 (`@kova_taut_libc_free`
    //    no-collision with user `extern "C" fn free(ptr UInt64)` + cross-module D-60 `.from_tag`/`.name`
    //    + `@codegen.link_section(".text.boot")` on Mach-O/ELF)!
    if has_kova_cli() {
        for no_split in ["0", "1"] {
            let kova_out = Command::new(taut_bin)
                .args(["test", "--backend", "kova", tdir.to_str().unwrap()])
                .env("TAUT_KOVA_NO_SPLIT", no_split)
                .env("TAUT_NO_CACHE", "1")
                .env("TAUT_NO_DISK_CACHE", "1")
                .output()
                .expect("run taut test --backend kova");
            assert!(
                kova_out.status.success(),
                "DEF-74/DEF-75 `taut test --backend kova` (TAUT_KOVA_NO_SPLIT={}) failed:\nstdout:\n{}\nstderr:\n{}",
                no_split,
                String::from_utf8_lossy(&kova_out.stdout),
                String::from_utf8_lossy(&kova_out.stderr)
            );
            assert!(
                String::from_utf8_lossy(&kova_out.stdout).contains("1 passed; 0 failed"),
                "expected 1 passed on kova (no_split={}):\n{}",
                no_split,
                String::from_utf8_lossy(&kova_out.stdout)
            );
        }
    }

    let _ = fs::remove_dir_all(&tmp);
}
