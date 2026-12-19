//! End-to-end cross-backend execution + Lean 4 export tests for `D-80`:
//! - `ISize`/`USize` + fixed-width integer + float trait execution (`Bounded`, `Bitwise`, `Zero`,
//!   `One`, `Numeric`, `SignedInt`, `UnsignedInt`, `Floating`, `Display`, `Hash`, `Ord`, `PartialOrd`)
//! - `Float.total_cmp` and `Float32.total_cmp` IEEE-754 totalOrder semantics across Kova, LLVM AOT,
//!   Cranelift JIT, and MIR
//! - Unified generic refinements (`NonNegative[USize]`, `NonNegative[Float]`, `UnitInterval[Float]`)
//!   and runtime fallible `.as?(NonNegative[Float])` casts
//! - Lean 4 export (`taut check --export-lean4 <dir>`) for D-80 generic refinements & `UnsignedInt`

use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn taut_bin() -> &'static str {
    env!("CARGO_BIN_EXE_taut")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("resolve repo root")
}

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "taut_d80_e2e_{}_{}",
        tag,
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn d80_cross_backend_runtime_usize_isize_total_cmp_and_generic_refinements() {
    let dir = temp_dir("runtime");
    let src_path = dir.join("d80_runtime.taut");
    let src = r#"
pure fn id_nonneg[T UnsignedInt](x T) NonNegative[T] {
    x
}

pure fn check_bounded[T Bounded](x T) Bool
    ensures result == true
{
    x >= T.min_value() && x <= T.max_value()
}

pure fn try_nonneg_f(v Float) Option[NonNegative[Float]] {
    v.as?(NonNegative[Float])
}

pure fn try_unit_f(v Float) Option[UnitInterval[Float]] {
    v.as?(UnitInterval[Float])
}

pub fn main() {
    // 1. ISize & USize complete trait impls
    let u USize = 42usize
    let i ISize = -7isize
    let u_nn NonNegative[USize] = id_nonneg(u)
    assert u_nn == 42usize
    assert USize.min_value() == 0usize
    assert USize.max_value().as(UInt64) == 18446744073709551615u64
    assert ISize.min_value().as(Int64) == -9223372036854775808i64
    assert ISize.max_value().as(Int64) == 9223372036854775807i64
    assert ISize.shift_mask() == 63
    assert ISize.min_value() < 0isize
    assert u.bit_and(15usize) == 10usize
    assert u.bit_or(1usize) == 43usize
    assert u.shl(1) == 84usize
    assert u.shr(1) == 21usize
    assert u.is_even()
    assert !u.is_odd()
    assert i.is_negative()
    assert i.abs() == 7isize
    assert check_bounded(u)
    assert check_bounded(i)
    assert u.display() == "42"
    assert i.display() == "-7"
    assert u.hash() >= 0

    // 2. Float.total_cmp IEEE-754 totalOrder: -qNaN < -Inf < -1.0 < -0.0 < +0.0 < +1.0 < +Inf < +qNaN
    let neg_inf = -1.0 / 0.0
    let pos_inf = 1.0 / 0.0
    // Use explicit bit patterns for +qNaN and -qNaN so totalOrder is architecture-independent
    // (x86_64 `0.0 / 0.0` yields -qNaN 0xFFF8_0000_0000_0000, ARM64 yields +qNaN 0x7FF8_0000_0000_0000).
    let pos_nan = Float.from_bits(9221120237041090560)
    let neg_nan = Float.from_bits(-2251799813685248)
    let neg_zero = -0.0
    let pos_zero = 0.0
    assert neg_inf.is_infinite()
    assert !neg_inf.is_finite()
    assert pos_nan.is_nan()
    assert neg_nan.is_nan()
    assert !pos_nan.is_finite()
    assert (1.5).is_finite()
    assert neg_nan.total_cmp(neg_inf) == -1
    assert neg_inf.total_cmp(-1.0) == -1
    assert (-1.0).total_cmp(neg_zero) == -1
    assert neg_zero.total_cmp(pos_zero) == -1
    assert pos_zero.total_cmp(1.0) == -1
    assert (1.0).total_cmp(pos_inf) == -1
    assert pos_inf.total_cmp(pos_nan) == -1
    assert pos_nan.total_cmp(pos_nan) == 0
    assert neg_nan.total_cmp(neg_nan) == 0

    // 3. Float32.total_cmp
    let f32_a Float32 = -0.0f32
    let f32_b Float32 = 0.0f32
    assert f32_a.total_cmp(f32_b) == -1
    assert (1.5f32).is_finite()

    // 4. Unified generic refinement fallible casts at runtime
    let ok_f = try_nonneg_f(3.25)
    let bad_f = try_nonneg_f(-0.25)
    assert ok_f.is_some()
    assert bad_f.is_none()

    let ok_u = try_unit_f(0.5)
    let bad_u = try_unit_f(1.25)
    assert ok_u.is_some()
    assert bad_u.is_none()

    // 5. Bytes PartialEq / Eq (both `==` and `.eq(...)`, zero self-recursion!)
    let b1 = "abc".to_bytes()
    let b2 = "abc".to_bytes()
    let b3 = "abd".to_bytes()
    assert b1 == b2
    assert b1 != b3
    assert b1.eq(b2)
    assert !b1.eq(b3)

    print("D80_OK\n")
}
"#;
    fs::write(&src_path, src).expect("write d80_runtime.taut");

    let mut backends = vec!["aot", "jit", "mir"];
    if taut_kova::is_kova_available() {
        backends.insert(0, "kova");
    }
    for backend in backends {
        let out = Command::new(taut_bin())
            .current_dir(repo_root())
            .env("TAUT_KOVA_JOBS", "1")
            .env("TAUT_CACHE_DIR", dir.join(".taut-cache"))
            .args(["run", "--backend", backend, src_path.to_str().unwrap()])
            .output()
            .unwrap_or_else(|e| panic!("spawn taut run --backend {backend}: {e}"));
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success() && stdout.contains("D80_OK"),
            "backend `{backend}` failed!\nstatus={:?}\nstdout:\n{stdout}\nstderr:\n{stderr}",
            out.status
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn d80_lean4_export_generic_refinements_and_unsigned_int() {
    let dir = temp_dir("lean4");
    let src_path = dir.join("d80_lean.taut");
    let lean_dir = dir.join("lean_out");
    let src = r#"
pub pure fn id_nonneg[T UnsignedInt](x T) NonNegative[T] {
    x
}

pub pure fn clamp_nonneg(x Int) NonNegative[Int] {
    if x < 0 { 0 } else { x }
}

pub pure fn safe_fin_refl(x Finite[Float]) Bool
    ensures x == x
{
    x == x
}
"#;
    fs::write(&src_path, src).expect("write d80_lean.taut");

    let out = Command::new(taut_bin())
        .current_dir(repo_root())
        .args([
            "check",
            "--export-lean4",
            lean_dir.to_str().unwrap(),
            src_path.to_str().unwrap(),
        ])
        .output()
        .expect("run taut check --export-lean4");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "Lean 4 export failed!\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    let manifest_path = lean_dir.join("lean4_manifest.json");
    let spec_path = lean_dir.join("TautSpec.lean");
    assert!(
        manifest_path.is_file() && spec_path.is_file(),
        "Lean 4 export directory must contain lean4_manifest.json and TautSpec.lean"
    );
    let manifest_txt = fs::read_to_string(&manifest_path).expect("read lean4_manifest.json");
    for expected_obl in [
        "id_nonneg::ret_refinement",
        "clamp_nonneg::ret_refinement",
        "safe_fin_refl::ensures_0",
    ] {
        assert!(
            manifest_txt.contains(expected_obl),
            "Expected obligation `{expected_obl}` in lean4_manifest.json:\n{manifest_txt}"
        );
    }
    let spec_txt = fs::read_to_string(&spec_path).expect("read TautSpec.lean");
    for expected_sym in [
        "class TautUnsignedInt",
        "def tautFloatIsFinite",
        "def tautFloatEq",
        "theorem tautFloatEq_refl_of_finite",
    ] {
        assert!(
            spec_txt.contains(expected_sym),
            "Expected `{expected_sym}` in TautSpec.lean:\n{spec_txt}"
        );
    }
    assert!(
        !spec_txt.contains("sorry"),
        "Exported D-80 Lean 4 spec must be 100% sorry-free!\n{spec_txt}"
    );
    assert!(
        !spec_txt.contains("(NonNegative ") && !spec_txt.contains("(Finite "),
        "Generic refinement aliases must be unfolded in TautSpec.lean!\n{spec_txt}"
    );

    // Replay with official Lean 4 binary when installed (PATH or standard elan v4.36.0 toolchain).
    let lean_bin = std::env::var_os("HOME")
        .map(|h| PathBuf::from(h).join(".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"))
        .filter(|p| p.is_file())
        .or_else(|| {
            Command::new("lean")
                .arg("--version")
                .output()
                .ok()
                .filter(|o| o.status.success())
                .map(|_| PathBuf::from("lean"))
        });
    if let Some(lean_exe) = lean_bin {
        let lean_out = Command::new(&lean_exe)
            .arg(&spec_path)
            .output()
            .unwrap_or_else(|e| panic!("run {} on TautSpec.lean: {e}", lean_exe.display()));
        let l_out = String::from_utf8_lossy(&lean_out.stdout);
        let l_err = String::from_utf8_lossy(&lean_out.stderr);
        assert!(
            lean_out.status.success(),
            "Official Lean 4 ({}) rejected exported TautSpec.lean!\nstdout:\n{l_out}\nstderr:\n{l_err}\n--- TautSpec.lean ---\n{spec_txt}",
            lean_exe.display()
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn d80_32bit_target_isize_usize_bounds_wasm32_and_cortex_m4() {
    let dir = temp_dir("ptr32");
    let src_path = dir.join("ptr32_bounds.taut");
    let src = r#"
import std.ffi

@ffi.export
pub pure fn get_isize_max() Int64 {
    ISize.max_value().as(Int64)
}

@ffi.export
pub pure fn get_isize_min() Int64 {
    ISize.min_value().as(Int64)
}

@ffi.export
pub pure fn get_usize_max() UInt64 {
    USize.max_value().as(UInt64)
}

@ffi.export
pub pure fn get_isize_shift_mask() Int {
    ISize.shift_mask()
}
"#;
    fs::write(&src_path, src).expect("write ptr32_bounds.taut");

    // 1. 32-bit Cortex-M4 (`thumbv7em-none-eabihf`) LLVM IR check (always runs on every platform)
    let m4_ll = dir.join("ptr32_m4.ll");
    let m4_obj = dir.join("ptr32_m4.o");
    let m4_out = Command::new(taut_bin())
        .current_dir(repo_root())
        .env("TAUT_CACHE_DIR", dir.join(".taut-cache-m4"))
        .args([
            "build",
            "--backend",
            "llvm",
            "--target",
            "thumbv7em-none-eabihf",
            "--lib",
            "obj",
            "--emit-llvm",
            m4_ll.to_str().unwrap(),
            "-o",
            m4_obj.to_str().unwrap(),
            src_path.to_str().unwrap(),
        ])
        .output()
        .expect("run taut build --target thumbv7em-none-eabihf");
    let m4_stdout = String::from_utf8_lossy(&m4_out.stdout);
    let m4_stderr = String::from_utf8_lossy(&m4_out.stderr);
    assert!(
        m4_out.status.success() && m4_ll.is_file(),
        "32-bit Cortex-M4 build failed!\nstdout:\n{m4_stdout}\nstderr:\n{m4_stderr}"
    );
    let ll_txt = fs::read_to_string(&m4_ll).expect("read ptr32_m4.ll");
    for expected_ir in [
        "ret i64 2147483647",
        "ret i64 -2147483648",
        "ret i64 4294967295",
        "ret i64 31",
    ] {
        assert!(
            ll_txt.contains(expected_ir),
            "Expected 32-bit constant `{expected_ir}` in thumbv7em-none-eabihf LLVM IR"
        );
    }

    // 2. 32-bit Wasm32 build + live execution via `wasmtime` (when `kova` & `wasmtime` are available)
    if taut_kova::is_kova_available() {
        let wasm_out_path = dir.join("ptr32.wasm");
        let w_build = Command::new(taut_bin())
            .current_dir(repo_root())
            .env("TAUT_KOVA_JOBS", "1")
            .env("TAUT_CACHE_DIR", dir.join(".taut-cache-wasm"))
            .args([
                "build",
                "--target",
                "wasm32",
                "-o",
                wasm_out_path.to_str().unwrap(),
                src_path.to_str().unwrap(),
            ])
            .output()
            .expect("run taut build --target wasm32");
        assert!(
            w_build.status.success() && wasm_out_path.is_file(),
            "wasm32 build failed!\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&w_build.stdout),
            String::from_utf8_lossy(&w_build.stderr)
        );
        if Command::new("wasmtime")
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
        {
            for (fn_name, expected) in [
                ("get_isize_max", "2147483647"),
                ("get_isize_min", "-2147483648"),
                ("get_usize_max", "4294967295"),
                ("get_isize_shift_mask", "31"),
            ] {
                let run = Command::new("wasmtime")
                    .args(["--invoke", fn_name, wasm_out_path.to_str().unwrap()])
                    .output()
                    .unwrap_or_else(|e| panic!("wasmtime --invoke {fn_name}: {e}"));
                let out_s = String::from_utf8_lossy(&run.stdout);
                assert!(
                    run.status.success() && out_s.trim() == expected,
                    "wasmtime --invoke {fn_name} expected `{expected}`, got stdout=`{}` stderr=`{}`",
                    out_s.trim(),
                    String::from_utf8_lossy(&run.stderr)
                );
            }
        }
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn d80_finite_float_lean4_replay_clean_axioms_and_nan_rejection_cli() {
    let dir = temp_dir("finite_float_lean4");
    let ref_path = dir.join("ref.taut");
    let lean_dir = dir.join("lean_ref");
    let ref_src = r#"
pub pure fn convert[T UnsignedInt](a T) NonNegative[T] { a }
pub pure fn clamp(a Int) NonNegative[Int] { if a > 0 { a } else { 0 } }
pub pure fn finiteOK(f Finite[Float]) Bool
    ensures f == f
    ensures result == true
{ f == f }
"#;
    fs::write(&ref_path, ref_src).expect("write ref.taut");

    let exp = Command::new(taut_bin())
        .args([
            "check",
            "--export-lean4",
            lean_dir.to_str().unwrap(),
            ref_path.to_str().unwrap(),
        ])
        .output()
        .expect("run taut check --export-lean4 ref.taut");
    assert!(
        exp.status.success(),
        "ref.taut check+export failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&exp.stdout),
        String::from_utf8_lossy(&exp.stderr)
    );
    let lean_file = lean_dir.join("TautSpec.lean");
    let lean_txt = fs::read_to_string(&lean_file).expect("read ref TautSpec.lean");
    assert!(
        lean_txt.contains("def tautFloatEqb") && !lean_txt.contains("sorry"),
        "expected zero-sorry tautFloatEqb export for ref.taut:\n{lean_txt}"
    );

    let lean_bin = std::env::var_os("HOME")
        .map(|h| {
            PathBuf::from(h).join(".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean")
        })
        .filter(|p| p.is_file());
    if let Some(lean) = lean_bin {
        let lean_parent = lean.parent().expect("lean parent");
        let cur_path = std::env::var("PATH").unwrap_or_default();
        let new_path = format!("{}:{}", lean_parent.display(), cur_path);
        let audit = Command::new(taut_bin())
            .env("PATH", &new_path)
            .args(["verify-proofs", lean_dir.to_str().unwrap(), "--solver", "lean4"])
            .output()
            .expect("verify-proofs ref.taut");
        assert!(
            audit.status.success(),
            "Lean 4.36.0 audit of ref.taut failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&audit.stdout),
            String::from_utf8_lossy(&audit.stderr)
        );
        let ax_file = dir.join("ref_axioms.lean");
        fs::write(
            &ax_file,
            format!(
                "{lean_txt}\n#print axioms ref.taut_obl_convert_ret_refinement\n#print axioms ref.taut_obl_clamp_ret_refinement\n#print axioms ref.taut_obl_finiteOK_ensures_0\n#print axioms ref.taut_obl_finiteOK_ensures_1\n"
            ),
        )
        .expect("write ref_axioms.lean");
        let ax_out = Command::new(&lean)
            .arg(&ax_file)
            .output()
            .expect("lean #print axioms ref");
        let ax_stdout = String::from_utf8_lossy(&ax_out.stdout);
        let ax_list_ok = ax_stdout.lines().all(|line| {
            let Some((_, rhs)) = line.split_once("depends on axioms:") else {
                return true;
            };
            rhs.trim()
                .trim_matches(|c| c == '[' || c == ']')
                .split(',')
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .all(|ax| matches!(ax, "propext" | "Classical.choice" | "Quot.sound"))
        });
        assert!(
            ax_out.status.success() && !ax_stdout.contains("sorryAx") && ax_list_ok,
            "ref.taut Lean 4 axioms must be sorry-free & strictly standard, got:\nstdout:\n{ax_stdout}\nstderr:\n{}",
            String::from_utf8_lossy(&ax_out.stderr)
        );
    }

    // Negative CLI controls: NaN-unsafe float self-equality MUST be rejected with V1004.
    for (name, src) in [
        ("nanspec.taut", "pub pure fn fail(x Float) Float ensures x == x { x }\n"),
        (
            "fp32.taut",
            "pub pure fn claim(x Float32) Float32 requires x.is_nan() ensures x == x { x }\n",
        ),
    ] {
        let p = dir.join(name);
        fs::write(&p, src).expect("write nan negative");
        let out = Command::new(taut_bin())
            .args(["check", p.to_str().unwrap()])
            .output()
            .expect("run taut check nan negative");
        let combined = format!(
            "{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(
            !out.status.success() && combined.contains("V1004"),
            "{name} MUST fail with V1004, got:\n{combined}"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}
