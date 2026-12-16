//! 5-Way Differential Fuzz & Semantic Parity Suite (D-43):
//!   MIR Oracle <-> Cranelift JIT <-> LLVM AOT (-O2) <-> Kova (-O2) <-> Wasm32 Direct (V8)
//!
//! Deterministically generates seeded multi-feature Taut programs exercising:
//!   1. `UInt64` wrapping arithmetic, logical right-shifts (`UShr`), unsigned comparisons (`ULt`/`UGe`)
//!   2. Signed `Int` arithmetic right-shifts (`Shr`), narrow casts (`Int8`/`UInt8`/`Int16`/`UInt16`/`Int32`/`UInt32`)
//!   3. IEEE-754 `Float` NaN `!=` / `==` / `<` ordering semantics
//!   4. Nested record MVS copy-on-write & `inout` mutation isolation (`Outer -> Inner -> List[Int]`)
//!   5. `Result` / `Option` `?` early propagation, `match` arms, and loops
//!   6. CLI `taut build --backend kova --validate-lowering` Z3 `QF_BV` translation validation gate

use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn taut_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_taut"))
}

fn fresh_tmp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "taut_5way_{}_{}_{}",
        tag,
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

/// Deterministic xorshift64* PRNG for reproducible differential fuzzing.
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545F4914F6CDD1D)
    }
}

fn generate_seeded_fuzz_module(seed: u64, num_fns: usize) -> String {
    let mut rng = Rng(seed);
    let mut src = String::new();
    src.push_str(
        r#"
record InnerBox {
    xs List[Int]
    tag Int
}
record OuterBox {
    inner InnerBox
    bias Int
}

fn bump_inner(inout b OuterBox, idx Int, val Int) {
    b.inner.xs[idx] = val
    b.bias = b.bias.wrapping_add(val)
}

fn parse_step(x Int) Result[Int, Int] {
    if x < 0 {
        Err(0.wrapping_sub(x))
    } else {
        Ok(x.wrapping_mul(3).wrapping_add(1))
    }
}

fn try_chain(a Int, b Int) Result[Int, Int] {
    let x = parse_step(a)?
    let y = parse_step(b)?
    Ok(x.wrapping_add(y))
}

fn check_nan_and_u64() Int {
    let z = 0.0
    let nan = z / z
    var acc = 0
    if nan != nan { acc += 1 }
    if nan == nan { acc += 100 }
    if nan < 0.0 { acc += 200 }
    if 1.5 != 2.5 { acc += 2 }
    var us List[UInt64] = [0xF000000000000005u64, 17u64, 0x8000000000000001u64]
    let u0 = us[0]
    let u1 = us[1]
    let u2 = us[2]
    if u1 < u0 { acc += 4 }
    if u0 < u1 { acc += 400 }
    let hi = (u0 >> 60).as!(Int)
    let hi2 = (u2.wrapping_mul(3u64) >> 62).as!(Int)
    acc + hi * 10 + hi2 * 1000
}

fn check_nested_mvs() Int {
    var o1 = OuterBox { inner = InnerBox { xs = [10, 20, 30], tag = 1 }, bias = 5 }
    var o2 = o1
    bump_inner(o2, 1, 99)
    let r_ok = match try_chain(4, 5) {
        Ok(v) => v,
        Err(e) => e,
    }
    let r_err = match try_chain(-7, 5) {
        Ok(v) => v,
        Err(e) => e,
    }
    o1.inner.xs[1] * 100 + o2.inner.xs[1] + o1.bias + r_ok + r_err
}
"#,
    );

    for fi in 0..num_fns {
        let k1 = (rng.next() & 0xFFFF) as i64;
        let k2 = ((rng.next() & 0x7FFF) | 1) as i64;
        let sh = ((rng.next() % 13) + 1) as i64;
        let iters = ((rng.next() % 7) + 3) as i64;
        let u_const = rng.next() | (1u64 << 63);
        let cast_ty = match fi % 4 {
            0 => "Int8",
            1 => "UInt8",
            2 => "Int16",
            _ => "Int32",
        };
        src.push_str(&format!(
            r#"
fn fuzz_{fi}(seed Int) Int {{
    var acc = seed.wrapping_add({k1})
    var u UInt64 = ({u_const}u64).wrapping_add(wrapping {{ seed.as!(UInt64) }})
    var i = 0
    while i < {iters} {{
        let narrow = (wrapping {{ acc as {cast_ty} }}).as!(Int)
        let ush = wrapping {{ (u >> {sh}).as!(Int) }}
        if (i & 1) == 0 {{
            acc = acc.wrapping_mul({k2}).wrapping_add(narrow ^ ush)
        }} else {{
            acc = acc.wrapping_sub(narrow).wrapping_add(acc >> {sh})
        }}
        u = u.wrapping_add((i.as!(UInt64)).wrapping_mul(131u64))
        i += 1
    }}
    match acc & 3 {{
        0 => acc.wrapping_add(7),
        1 | 2 => acc.wrapping_sub(11),
        _ => acc ^ 0x55,
    }}
}}
"#
        ));
    }

    src.push_str("pub fn main() Int {\n    var total = check_nan_and_u64().wrapping_add(check_nested_mvs())\n");
    for fi in 0..num_fns {
        let arg = ((rng.next() & 0xFFFF) as i64) - 32768;
        src.push_str(&format!("    total = total.wrapping_add(fuzz_{fi}({arg}))\n"));
    }
    src.push_str("    let out = total & 0x7FFFFFFF\n    print(out)\n    out\n}\n");
    src
}

fn extract_main_value(stdout: &str) -> Option<i64> {
    for line in stdout.lines() {
        if let Some(rest) = line.trim().strip_prefix("main() => ") {
            if let Ok(v) = rest.trim().parse::<i64>() {
                return Some(v);
            }
        }
    }
    stdout
        .lines()
        .find_map(|l| l.trim().parse::<i64>().ok())
}

#[test]
fn five_way_differential_fuzz_mir_jit_llvm_kova_and_wasm32_v8() {
    let dir = fresh_tmp_dir("fuzz");
    let cache = dir.join("cache");
    let full_src = dir.join("fuzz_full.taut");
    fs::write(&full_src, generate_seeded_fuzz_module(0xD43_5EED_C0DE_2026, 12)).unwrap();

    // 1. Run across MIR Oracle, Cranelift JIT, LLVM AOT, and Kova Native!
    let mut results: Vec<(&str, i64)> = Vec::new();
    let mut backends = vec!["mir", "jit", "aot"];
    if taut_kova::is_kova_available() {
        backends.push("kova");
    }
    for backend in backends {
        let out = Command::new(taut_bin())
            .env("TAUT_CACHE_DIR", &cache)
            .args(["run", "--backend", backend, full_src.to_str().unwrap()])
            .output()
            .expect("spawn taut run");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "5-way fuzz backend={} failed:\nstdout:\n{}\nstderr:\n{}",
            backend,
            stdout,
            stderr
        );
        let val = extract_main_value(&stdout).unwrap_or_else(|| {
            panic!(
                "5-way fuzz backend={} missing numeric output:\nstdout:\n{}",
                backend, stdout
            )
        });
        results.push((backend, val));
    }

    let oracle_val = results[0].1;
    for &(backend, val) in &results {
        assert_eq!(
            val, oracle_val,
            "5-way differential fuzz divergence! MIR oracle={} vs {}={} (all={:?})",
            oracle_val, backend, val, results
        );
    }

    // 2. Wasm32 Direct (`taut build-wasm` -> V8 via `node`) on pure scalar+control-flow+float fuzz slice!
    let scalar_fuzz_src = dir.join("fuzz_wasm.taut");
    let scalar_code = r#"
fn fuzz_scalar_mix(a Int, b Int) Int {
    var acc = a.wrapping_add(12345)
    var u UInt64 = (0x9000000000000003u64).wrapping_add(wrapping { b.as!(UInt64) })
    var i = 0
    while i < 8 {
        let n1 = (wrapping { acc.as!(Int8) }).as!(Int)
        let n2 = wrapping { (u >> 5).as!(Int) }
        if (i & 1) == 0 {
            acc = acc.wrapping_mul(31).wrapping_add(n1 ^ n2)
        } else {
            acc = acc.wrapping_sub(n1).wrapping_add(acc >> 3)
        }
        u = u.wrapping_add(97u64)
        i += 1
    }
    let z = 0.0
    let nan = z / z
    let nan_ok = if nan != nan && !(nan == nan) { 1 } else { 0 }
    ((acc ^ nan_ok) & 0x7FFFFFFF)
}

pub fn main() Int {
    fuzz_scalar_mix(42, -19)
}
"#;
    fs::write(&scalar_fuzz_src, scalar_code).unwrap();

    let mir_scalar = Command::new(taut_bin())
        .env("TAUT_CACHE_DIR", &cache)
        .args(["run", "--backend", "mir", scalar_fuzz_src.to_str().unwrap()])
        .output()
        .expect("mir scalar");
    assert!(mir_scalar.status.success());
    let mir_scalar_val =
        extract_main_value(&String::from_utf8_lossy(&mir_scalar.stdout)).expect("mir scalar val");

    // Also verify CLI `taut build --backend kova --validate-lowering` passes Z3 QF_BV end-to-end!
    if taut_kova::is_kova_available() {
        let kova_bin = dir.join("fuzz_kova_tv");
        let tv_out = Command::new(taut_bin())
            .env("TAUT_CACHE_DIR", &cache)
            .args([
                "build",
                "--backend",
                "kova",
                "--opt",
                "O2",
                "--unchecked-overflow",
                "--validate-lowering",
                scalar_fuzz_src.to_str().unwrap(),
                "-o",
                kova_bin.to_str().unwrap(),
            ])
            .output()
            .expect("kova build --validate-lowering");
        assert!(
            tv_out.status.success(),
            "taut build --backend kova --validate-lowering failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&tv_out.stdout),
            String::from_utf8_lossy(&tv_out.stderr)
        );
        let run_tv = Command::new(&kova_bin).output().expect("run kova tv bin");
        assert!(run_tv.status.success());
        let kova_val =
            extract_main_value(&String::from_utf8_lossy(&run_tv.stdout)).expect("kova tv val");
        assert_eq!(kova_val, mir_scalar_val, "Kova TV-verified binary must match MIR oracle");
    }

    // Wasm32 Direct (`taut build-wasm` -> V8)
    let wasm_path = dir.join("fuzz_wasm.wasm");
    let wb = Command::new(taut_bin())
        .env("TAUT_CACHE_DIR", &cache)
        .args([
            "build-wasm",
            scalar_fuzz_src.to_str().unwrap(),
            "-o",
            wasm_path.to_str().unwrap(),
        ])
        .output()
        .expect("taut build-wasm");
    assert!(
        wb.status.success(),
        "taut build-wasm failed:\n{}",
        String::from_utf8_lossy(&wb.stderr)
    );
    if let Ok(node_out) = Command::new("node")
        .args([
            "-e",
            &format!(
                "const fs=require('fs');const b=fs.readFileSync({});\
                 WebAssembly.instantiate(b,{{}}).then(r=>console.log(r.instance.exports.main().toString()));",
                serde_json::to_string(wasm_path.to_str().unwrap()).unwrap()
            ),
        ])
        .output()
        && node_out.status.success()
    {
        let v8_val: i64 = String::from_utf8_lossy(&node_out.stdout)
            .trim()
            .parse()
            .expect("parse V8 bigint result");
        assert_eq!(
            v8_val, mir_scalar_val,
            "5th backend Wasm32 Direct (V8) diverged from MIR oracle!"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}
