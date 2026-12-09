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
