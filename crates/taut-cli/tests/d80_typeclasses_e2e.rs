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

    // 2. Float.total_cmp IEEE-754 totalOrder: -Inf < -1.0 < -0.0 < +0.0 < +1.0 < +Inf < NaN
    let neg_inf = -1.0 / 0.0
    let pos_inf = 1.0 / 0.0
    let nan = 0.0 / 0.0
    let neg_zero = -0.0
    let pos_zero = 0.0
    assert neg_inf.is_infinite()
    assert !neg_inf.is_finite()
    assert nan.is_nan()
    assert !nan.is_finite()
    assert (1.5).is_finite()
    assert neg_inf.total_cmp(-1.0) == -1
    assert (-1.0).total_cmp(neg_zero) == -1
    assert neg_zero.total_cmp(pos_zero) == -1
    assert pos_zero.total_cmp(1.0) == -1
    assert (1.0).total_cmp(pos_inf) == -1
    assert pos_inf.total_cmp(nan) == -1
    assert nan.total_cmp(nan) == 0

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

    for backend in ["kova", "aot", "jit", "mir"] {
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
    assert!(
        lean_dir.exists()
            && fs::read_dir(&lean_dir)
                .expect("read lean_dir")
                .next()
                .is_some(),
        "Lean 4 export directory should contain generated Lean files"
    );

    let _ = fs::remove_dir_all(&dir);
}
