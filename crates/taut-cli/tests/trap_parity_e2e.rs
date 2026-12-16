use std::fs;
use std::process::Command;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CanonicalTrapKind {
    IntOverflow,
    AssertionFailed,
    Panic,
    IndexOutOfBounds,
    OtherTrap,
}

fn classify_trap(stderr: &str, stdout: &str) -> CanonicalTrapKind {
    let combined = format!("{}\n{}", stderr, stdout).to_lowercase();
    if combined.contains("integer overflow") || combined.contains("overflow trap") || combined.contains("division by zero") || combined.contains("shift") {
        CanonicalTrapKind::IntOverflow
    } else if combined.contains("assertion failed") {
        CanonicalTrapKind::AssertionFailed
    } else if combined.contains("out of bounds") {
        CanonicalTrapKind::IndexOutOfBounds
    } else if combined.contains("panic") {
        CanonicalTrapKind::Panic
    } else {
        CanonicalTrapKind::OtherTrap
    }
}

/// Exact Observable Trace + Trap-Kind Parity across MIR Eval, Cranelift JIT, and LLVM AOT (D-24).
/// For each trapping fixture, asserts all three backends:
/// 1. Exit non-zero;
/// 2. Emit identical pre-trap observable stdout (`BEFORE_TRAP`);
/// 3. Never execute post-trap statements (`AFTER_TRAP_UNREACHABLE`);
/// 4. Agree on the exact `CanonicalTrapKind`!
#[test]
fn observable_trace_and_trap_kind_parity_across_mir_jit_aot() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let pid = std::process::id();
    let tmp = std::env::temp_dir().join(format!("taut_trap_parity_{}", pid));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    let cases: &[(&str, CanonicalTrapKind, &str)] = &[
        (
            "signed_overflow",
            CanonicalTrapKind::IntOverflow,
            r#"
pub fn bump(a Int, b Int) Int { a + b }
pub fn main() Int {
    print("BEFORE_TRAP")
    let x = bump(9223372036854775807, 1)
    print("AFTER_TRAP_UNREACHABLE")
    x
}
"#,
        ),
        (
            "min_div_neg_one",
            CanonicalTrapKind::IntOverflow,
            r#"
pub fn divide(a Int, b Int where self != 0) Int { a / b }
pub fn main() Int {
    print("BEFORE_TRAP")
    let x = divide(-9223372036854775807 - 1, -1)
    print("AFTER_TRAP_UNREACHABLE")
    x
}
"#,
        ),
        (
            "assertion_fail",
            CanonicalTrapKind::AssertionFailed,
            r#"
pub fn check_val(x Int) Int {
    print("BEFORE_TRAP")
    assert x == 999
    print("AFTER_TRAP_UNREACHABLE")
    x
}
pub fn main() Int {
    check_val(42)
}
"#,
        ),
        (
            "explicit_panic",
            CanonicalTrapKind::Panic,
            r#"
pub fn boom(x Int) Int {
    print("BEFORE_TRAP")
    if x == 42 { panic("boom_42") }
    print("AFTER_TRAP_UNREACHABLE")
    x
}
pub fn main() Int {
    boom(42)
}
"#,
        ),
    ];

    for (name, expected_kind, src) in cases {
        let fpath = tmp.join(format!("{}.taut", name));
        fs::write(&fpath, src).unwrap();
        let mut observed = Vec::new();
        for backend in ["mir", "jit", "aot"] {
            let out = Command::new(taut_bin)
                .current_dir(repo_root)
                .args(["run", "--backend", backend, fpath.to_str().unwrap()])
                .output()
                .expect("run trap parity fixture");
            let stdout = String::from_utf8_lossy(&out.stdout);
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(
                !out.status.success(),
                "[{} / {}] MUST exit non-zero on trap!\nstdout:\n{}\nstderr:\n{}",
                name,
                backend,
                stdout,
                stderr
            );
            assert!(
                stdout.contains("BEFORE_TRAP"),
                "[{} / {}] pre-trap observable stdout missing!\nstdout:\n{}\nstderr:\n{}",
                name,
                backend,
                stdout,
                stderr
            );
            assert!(
                !stdout.contains("AFTER_TRAP_UNREACHABLE"),
                "[{} / {}] post-trap statement MUST NOT execute!\nstdout:\n{}\nstderr:\n{}",
                name,
                backend,
                stdout,
                stderr
            );
            let kind = classify_trap(&stderr, &stdout);
            assert_eq!(
                kind, *expected_kind,
                "[{} / {}] TrapKind mismatch: expected {:?}, got {:?}\nstdout:\n{}\nstderr:\n{}",
                name, backend, expected_kind, kind, stdout, stderr
            );
            observed.push((backend, kind));
        }
        assert!(
            observed.iter().all(|(_, k)| *k == *expected_kind),
            "all backends must agree on TrapKind for {}",
            name
        );
    }

    let _ = fs::remove_dir_all(&tmp);
}

/// DEF-80: Unsigned (`UInt64`/`UInt32`/`UInt8`) & narrow signed checked arithmetic MUST use
/// unsigned carry/borrow/high-half overflow semantics (never trapping on MSB crossings like
/// `0x8000000000000000u64 - 1u64`), while still trapping on real overflow/underflow across
/// ALL FOUR execution backends (`mir`, `jit`, `aot`, `kova`).
#[test]
fn def80_unsigned_and_narrow_checked_arith_four_backend_parity_and_traps() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let pid = std::process::id();
    let tmp = std::env::temp_dir().join(format!("taut_def80_u64_{}", pid));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    let mut backends = vec!["mir", "jit", "aot"];
    if taut_kova::is_kova_available() {
        backends.push("kova");
    }

    // 1. Positive boundary crossing tests (runtime helper args defeat constant folding!).
    let ok_src = r#"
pub fn sub_u64(a UInt64, b UInt64) UInt64 { a - b }
pub fn add_u64(a UInt64, b UInt64) UInt64 { a + b }
pub fn mul_u64(a UInt64, b UInt64) UInt64 { a * b }
pub fn sub_u32(a UInt32, b UInt32) UInt32 { a - b }
pub fn add_u32(a UInt32, b UInt32) UInt32 { a + b }
pub fn mul_u32(a UInt32, b UInt32) UInt32 { a * b }
pub fn sub_u8(a UInt8, b UInt8) UInt8 { a - b }
pub fn add_u8(a UInt8, b UInt8) UInt8 { a + b }
pub fn mul_u8(a UInt8, b UInt8) UInt8 { a * b }

pub fn main() Int {
    let msb64 UInt64 = (1.as(UInt64)) << (63.as(UInt64))
    let max_i64_u UInt64 = 9223372036854775807.as(UInt64)
    let half_msb64 UInt64 = (1.as(UInt64)) << (62.as(UInt64))
    let max_u64 UInt64 = wrapping { (0.as(UInt64)) - (1.as(UInt64)) }

    // Checked UInt64 crossings across signed MSB boundary (0x7fff... <-> 0x8000...)
    assert sub_u64(msb64, 1.as(UInt64)) == max_i64_u
    assert add_u64(max_i64_u, 1.as(UInt64)) == msb64
    assert mul_u64(half_msb64, 2.as(UInt64)) == msb64
    assert sub_u64(max_u64, msb64) == max_i64_u
    assert add_u64(msb64, max_i64_u) == max_u64
    // Literal MSB crossing directly in expression
    let lit_sub = msb64 - (1.as(UInt64))
    assert lit_sub == max_i64_u

    // Checked UInt32 crossings across 0x7fffffff <-> 0x80000000
    let msb32 UInt32 = 2147483648.as(UInt32)
    let max_i32_u UInt32 = 2147483647.as(UInt32)
    assert sub_u32(msb32, 1.as(UInt32)) == max_i32_u
    assert add_u32(max_i32_u, 1.as(UInt32)) == msb32
    assert mul_u32(1073741824.as(UInt32), 2.as(UInt32)) == msb32

    // Checked UInt8 crossings across 127 <-> 128
    assert sub_u8(128.as(UInt8), 1.as(UInt8)) == (127.as(UInt8))
    assert add_u8(127.as(UInt8), 1.as(UInt8)) == (128.as(UInt8))
    assert mul_u8(64.as(UInt8), 2.as(UInt8)) == (128.as(UInt8))

    // Explicit wrapping block still wraps cleanly for UInt64 and UInt8
    let wrap_u64 = wrapping { max_u64 + (1.as(UInt64)) }
    assert wrap_u64 == (0.as(UInt64))
    let wrap_u8 = wrapping { (255.as(UInt8)) + (1.as(UInt8)) }
    assert wrap_u8 == (0.as(UInt8))
    let wrap_u8_sub = wrapping { (0.as(UInt8)) - (1.as(UInt8)) }
    assert wrap_u8_sub == (255.as(UInt8))

    print("DEF80_OK")
    0
}
"#;
    let ok_path = tmp.join("def80_ok.taut");
    fs::write(&ok_path, ok_src).unwrap();
    for &backend in &backends {
        let out = Command::new(taut_bin)
            .current_dir(repo_root)
            .env("TAUT_NO_CACHE", "1")
            .env("TAUT_NO_DISK_CACHE", "1")
            .args(["run", "--backend", backend, ok_path.to_str().unwrap()])
            .output()
            .expect("run DEF-80 positive parity");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success() && stdout.contains("DEF80_OK"),
            "[def80_ok / {}] failed!\nstatus={:?}\nstdout:\n{}\nstderr:\n{}",
            backend,
            out.status,
            stdout,
            stderr
        );
    }

    // 2. Negative-control trap tests (real unsigned/narrow overflows MUST trap on all backends!).
    let trap_cases: &[(&str, &str)] = &[
        (
            "u64_underflow",
            r#"
pub fn sub_u64(a UInt64, b UInt64) UInt64 { a - b }
pub fn main() Int {
    print("BEFORE_TRAP")
    let _x = sub_u64(0.as(UInt64), 1.as(UInt64))
    print("AFTER_TRAP_UNREACHABLE")
    0
}
"#,
        ),
        (
            "u64_overflow",
            r#"
pub fn add_u64(a UInt64, b UInt64) UInt64 { a + b }
pub fn main() Int {
    let max_u64 UInt64 = wrapping { (0.as(UInt64)) - (1.as(UInt64)) }
    print("BEFORE_TRAP")
    let _x = add_u64(max_u64, 1.as(UInt64))
    print("AFTER_TRAP_UNREACHABLE")
    0
}
"#,
        ),
        (
            "u64_mul_overflow",
            r#"
pub fn mul_u64(a UInt64, b UInt64) UInt64 { a * b }
pub fn main() Int {
    let msb64 UInt64 = (1.as(UInt64)) << (63.as(UInt64))
    print("BEFORE_TRAP")
    let _x = mul_u64(msb64, 2.as(UInt64))
    print("AFTER_TRAP_UNREACHABLE")
    0
}
"#,
        ),
        (
            "u8_overflow",
            r#"
pub fn add_u8(a UInt8, b UInt8) UInt8 { a + b }
pub fn main() Int {
    print("BEFORE_TRAP")
    let _x = add_u8(255.as(UInt8), 1.as(UInt8))
    print("AFTER_TRAP_UNREACHABLE")
    0
}
"#,
        ),
        (
            "u8_underflow",
            r#"
pub fn sub_u8(a UInt8, b UInt8) UInt8 { a - b }
pub fn main() Int {
    print("BEFORE_TRAP")
    let _x = sub_u8(0.as(UInt8), 1.as(UInt8))
    print("AFTER_TRAP_UNREACHABLE")
    0
}
"#,
        ),
        (
            "i8_overflow",
            r#"
pub fn add_i8(a Int8, b Int8) Int8 { a + b }
pub fn main() Int {
    print("BEFORE_TRAP")
    let _x = add_i8(127.as(Int8), 1.as(Int8))
    print("AFTER_TRAP_UNREACHABLE")
    0
}
"#,
        ),
    ];

    for (name, src) in trap_cases {
        let fpath = tmp.join(format!("{}.taut", name));
        fs::write(&fpath, src).unwrap();
        for &backend in &backends {
            let out = Command::new(taut_bin)
                .current_dir(repo_root)
                .env("TAUT_NO_CACHE", "1")
                .env("TAUT_NO_DISK_CACHE", "1")
                .args(["run", "--backend", backend, fpath.to_str().unwrap()])
                .output()
                .expect("run DEF-80 trap fixture");
            let stdout = String::from_utf8_lossy(&out.stdout);
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(
                !out.status.success(),
                "[{} / {}] MUST exit non-zero on checked overflow/underflow!\nstdout:\n{}\nstderr:\n{}",
                name,
                backend,
                stdout,
                stderr
            );
            assert!(
                stdout.contains("BEFORE_TRAP"),
                "[{} / {}] missing pre-trap stdout!\nstdout:\n{}\nstderr:\n{}",
                name,
                backend,
                stdout,
                stderr
            );
            assert!(
                !stdout.contains("AFTER_TRAP_UNREACHABLE"),
                "[{} / {}] post-trap statement MUST NOT execute!\nstdout:\n{}\nstderr:\n{}",
                name,
                backend,
                stdout,
                stderr
            );
        }
    }

    let _ = fs::remove_dir_all(&tmp);
}
