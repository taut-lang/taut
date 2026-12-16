//! End-to-end parity & CLI verification for default-nominal `type`, contextual `alias`,
//! transitional `W0452`, `@distinct alias` rejection (`E0216`), and 0-byte Pass 4.4 erasure
//! across MIR, Cranelift JIT, LLVM AOT, and Kova (when installed) with `live_objects == 0`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn taut_bin() -> &'static str {
    env!("CARGO_BIN_EXE_taut")
}

fn unique_tmp(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "taut_type_alias_e2e_{}_{}",
        tag,
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn run_taut(cwd: &Path, cache_dir: &Path, args: &[&str]) -> std::process::Output {
    Command::new(taut_bin())
        .current_dir(cwd)
        .env("TAUT_CACHE_DIR", cache_dir)
        .env("TAUT_KOVA_JOBS", "1")
        .env("RAYON_NUM_THREADS", "2")
        .args(args)
        .output()
        .expect("spawn taut")
}

#[test]
fn default_distinct_type_and_contextual_alias_zero_byte_erasure_and_backend_parity() {
    let dir = unique_tmp("parity");
    let cache = dir.join("cache");

    // 1. Multi-backend runtime parity (MIR + JIT + LLVM AOT + Kova if present) with `live_objects == 0`
    let parity_file = dir.join("type_alias_parity.taut");
    fs::write(
        &parity_file,
        r#"@derive(Eq, Ord, Hash, Add)
pub type Offset = Int where self >= 0

pub alias Percent = Int where 0 <= self && self <= 100

pub record Item {
    pub alias Text
    pub off Offset
    pub pct Percent
}

pub pure fn alias(alias Int) Int {
    alias * 2
}

pub fn main() Int {
    let o1 = Offset.from(10)
    let o2 = match Offset.try_from(5) {
        Some(v) => v
        None => Offset.from(0)
    }
    let bad = match Offset.try_from(-3) {
        Some(v) => v.raw()
        None => 7
    }
    let sum = o1 + o2
    let it = Item { alias = "ok", off = sum, pct = 20 }
    // Folded W0451 dead branch (silent by default, zero runtime cost)
    let folded = if it.off.raw() < 0 { -999 } else { it.off.raw() }
    let res = folded + it.pct + bad + alias(3)
    print(res)
    res
}
"#,
    )
    .unwrap();

    // Expected: 15 + 20 + 7 + 6 = 48
    // Default `taut check`: PASS with 0 warnings
    let chk = run_taut(&dir, &cache, &["check", parity_file.to_str().unwrap()]);
    assert!(
        chk.status.success(),
        "check failed:\n{}\n{}",
        String::from_utf8_lossy(&chk.stdout),
        String::from_utf8_lossy(&chk.stderr)
    );
    assert!(
        !String::from_utf8_lossy(&chk.stderr).contains("warning["),
        "default check should emit 0 warnings, got:\n{}",
        String::from_utf8_lossy(&chk.stderr)
    );

    // 3-way core parity: MIR, JIT, LLVM AOT (plus Kova when available)
    let mut backends = vec!["mir", "jit", "aot"];
    if taut_kova::find_kova_binary().is_ok() {
        backends.push("kova");
    }
    for backend in backends {
        let out = run_taut(
            &dir,
            &cache,
            &[
                "run",
                "--backend",
                backend,
                parity_file.to_str().unwrap(),
            ],
        );
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "backend `{}` expected exit 0, got {:?}\nstdout:\n{}\nstderr:\n{}",
            backend,
            out.status.code(),
            stdout,
            stderr
        );
        assert!(
            stdout.contains("48") && stdout.contains("main() => 48"),
            "backend `{}` expected stdout containing 48 and `main() => 48`, got:\n{}",
            backend,
            stdout
        );
        assert!(
            !stderr.contains("LEAK") && !stderr.contains("live_objects"),
            "backend `{}` leaked RC objects:\n{}",
            backend,
            stderr
        );
    }

    // Verify Pass 4.4 0-byte erasure: emitted LLVM IR has no nominal `Offset`/`Percent` heap boxing!
    let ir_file = dir.join("erased.ll");
    let ir_out = run_taut(
        &dir,
        &cache,
        &[
            "build",
            "--emit-ir",
            ir_file.to_str().unwrap(),
            parity_file.to_str().unwrap(),
        ],
    );
    assert!(
        ir_out.status.success(),
        "LLVM --emit-ir failed:\n{}",
        String::from_utf8_lossy(&ir_out.stderr)
    );
    let ir_text = fs::read_to_string(&ir_file).expect("read erased.ll");
    assert!(
        !ir_text.contains("%struct.Offset") && !ir_text.contains("%struct.Percent"),
        "Pass 4.4 must erase Offset & Percent to 0-byte bare i64 in LLVM IR"
    );

    // 2. CLI transitional `@distinct type` -> warning[W0452] + exit 0; `@distinct alias` -> E0216 + fail closed
    let legacy_file = dir.join("legacy_distinct.taut");
    fs::write(
        &legacy_file,
        "@distinct\npub type LegacyPort = Int where self >= 0 && self <= 65535\npub fn main() Int { LegacyPort.from(80).raw() }\n",
    )
    .unwrap();
    let leg = run_taut(&dir, &cache, &["check", legacy_file.to_str().unwrap()]);
    let leg_err = String::from_utf8_lossy(&leg.stderr);
    assert!(
        leg.status.success() && leg_err.contains("warning[W0452]"),
        "@distinct type must exit 0 with warning[W0452], got status={:?} stderr:\n{}",
        leg.status.code(),
        leg_err
    );

    let bad_file = dir.join("bad_distinct_alias.taut");
    fs::write(
        &bad_file,
        "@distinct pub alias Bad = Int where self >= 0\npub fn main() Int { 0 }\n",
    )
    .unwrap();
    let bad = run_taut(&dir, &cache, &["check", bad_file.to_str().unwrap()]);
    let bad_err = String::from_utf8_lossy(&bad.stderr);
    assert!(
        !bad.status.success() && bad_err.contains("E0216"),
        "@distinct alias must fail closed with E0216, got status={:?} stderr:\n{}",
        bad.status.code(),
        bad_err
    );

    let _ = fs::remove_dir_all(&dir);
}
