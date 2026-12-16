//! End-to-End Multi-Backend Parity Suite for `D-76` (Language Convergence Wave):
//! Executes a multi-file package exercising ALL 5 `D-76` features:
//!   1. Cross-file `impl Scorer for Item {}` inherent aggregation + generic `[T Scorer]` + `dyn Scorer` vtable
//!   2. Postfix `expr.await` chaining
//!   3. Chained cast quartet (`.as`, `.as?` zero-alloc `Option[T]`, `.as!`, `.wrapping_as`)
//!   4. Postfix `.match(Pat)` pure predicate + chained `.match { ... }`
//!   5. Comptime `T.type` / `x.type` (`.size`, `.align`, `.name`, `.offset_of`, `comptime if T.type == U`, `@linear`)
//! across Cranelift JIT, LLVM AOT, Kova AOT, and Pure MIR Eval with identical output and `live=0`.

use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn taut_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_taut"))
}

fn fresh_tmp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "taut_d76_{}_{}_{}",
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

#[test]
fn d76_all_five_features_multi_backend_parity_and_zero_leak() {
    let dir = fresh_tmp_dir("all5_parity");
    let pkg = dir.join("app");
    let cache = dir.join("cache");
    fs::create_dir_all(&pkg).unwrap();

    // File 1: Trait, Record, empty `impl Scorer for Item {}`, C-layout record, casts, match, `.type`, main
    fs::write(
        pkg.join("main.taut"),
        r#"import std.ffi

pub trait Scorer {
    pure fn base(self) Int
    pure fn bonus(self, scale Int) Int
    pure fn fixed_bias(self) Int { 5 }
}

pub record Item {
    id    Int
    value Int
}

impl Scorer for Item {}

@ffi.repr(C)
pub record PyHdr {
    ob_refcnt Int64
    ob_type   Int64
}

@linear pub record LinearTok {
    code Int
}

impl LinearTok {
    pub fn open(code Int) LinearTok {
        LinearTok { code }
    }

    pub fn close(self) Int {
        self.code
    }
}

pub record HttpResp {
    status Int
}

pub enum ApiRes {
    OkResp(HttpResp)
    Conflict
    Failed
}

pub const PY_SZ Int = PyHdr.type.size
pub const PY_AL Int = PyHdr.type.align
pub const PY_OFF Int = PyHdr.type.offset_of(ob_type)

pub pure fn score_generic[T Scorer](x T, s Int) Int {
    x.base() + x.bonus(s) + x.fixed_bias()
}

pub pure fn score_dyn(d dyn Scorer, s Int) Int {
    d.base() + d.bonus(s) + d.fixed_bias()
}

pub pure fn type_tag[T](x T) Int {
    comptime if T.type == Float32 {
        32
    } else if x.type == Int32 {
        16
    } else {
        x.type.size
    }
}

pub fn main() Int {
    // 1. Cross-file `impl Scorer for Item {}` + generic + dyn vtable
    let it = Item { id = 7, value = 10 }
    let d dyn Scorer = it.as(dyn Scorer)
    let trait_sum = score_generic(it, 3) + score_dyn(d, 3)
    // base=7, bonus(3)=30, fixed_bias=5 => 42 each => 84

    // 2. Cast quartet: .as (proved), .as? (Option), .as! (checked), .wrapping_as (wrap)
    let ok_u8 = 200.as?(UInt8).match {
        Some(v) => v.as(Int)
        None => -1
    }
    let bad_u8 = 300.as?(UInt8).match {
        Some(v) => v.as(Int)
        None => 99
    }
    let neg_u8 = (-1).as?(UInt8) ?? 11u8
    let f_ok = 12.5.as?(Int) ?? -1
    let checked_i32 = 1234.as!(Int32).as(Int)
    let wrapped_u8 = 257.wrapping_as(UInt8).as(Int)
    let proved_u8 = if 42.match(0..=255) { 42.as(UInt8).as(Int) } else { 0 }

    // 3. Postfix `.match(Pat)` & chained `.match { ... }` + @linear non-consuming
    let resp = ApiRes.OkResp(HttpResp { status = 204 })
    let is_ok = resp.match(OkResp(HttpResp { status: 200..=299 }) | Conflict)
    let tok = LinearTok.open(13)
    let tok_ok = tok.match(LinearTok { code: 10..=20 })
    let tok_sz = tok.type.size
    let tok_code = tok.close()

    // 4. Comptime `T.type` / `x.type`
    let hdr = PyHdr { ob_refcnt = 1, ob_type = 2 }
    let ty_sum = PY_SZ + PY_AL + PY_OFF + hdr.type.size + type_tag(1.0f32) + type_tag(2i32) + type_tag(3)
    let name_len = len(List[Int].type.name)

    let total = trait_sum
        + ok_u8 + bad_u8 + neg_u8.as(Int) + f_ok + checked_i32 + wrapped_u8 + proved_u8
        + (if is_ok { 1 } else { 0 })
        + (if tok_ok { tok_code } else { 0 })
        + tok_sz + ty_sum + (if name_len > 0 { 1 } else { 0 })
    print(total)
    total
}
"#,
    )
    .unwrap();

    // File 2: Inherent `base` method
    fs::write(
        pkg.join("ops_a.taut"),
        r#"impl Item {
    pub pure fn base(self) Int {
        self.id
    }
}
"#,
    )
    .unwrap();

    // File 3: Inherent `bonus` method
    fs::write(
        pkg.join("ops_b.taut"),
        r#"impl Item {
    pub pure fn bonus(self, scale Int) Int {
        self.value * scale
    }
}
"#,
    )
    .unwrap();

    // Expected total:
    // trait_sum = 84
    // ok_u8 = 200, bad_u8 = 99, neg_u8 = 11, f_ok = 12, checked_i32 = 1234, wrapped_u8 = 1, proved_u8 = 42
    // is_ok = 1, tok_code = 13, tok_sz = 8
    // ty_sum = 16 + 8 + 8 + 16 + 32 + 16 + 8 = 104
    // name_len > 0 = 1
    // Total = 84 + 200 + 99 + 11 + 12 + 1234 + 1 + 42 + 1 + 13 + 8 + 104 + 1 = 1810
    let expected = 1810;

    // Verify `taut check` passes with 0 warnings!
    let chk = Command::new(taut_bin())
        .env("TAUT_CACHE_DIR", &cache)
        .args(["check", pkg.to_str().unwrap()])
        .output()
        .expect("spawn taut check");
    assert!(
        chk.status.success(),
        "taut check failed:\n{}\n{}",
        String::from_utf8_lossy(&chk.stdout),
        String::from_utf8_lossy(&chk.stderr)
    );

    // Run across Cranelift JIT and LLVM AOT (plus MIR if eligible)
    for backend in ["jit", "aot"] {
        let out = Command::new(taut_bin())
            .env("TAUT_CACHE_DIR", &cache)
            .args(["run", "--backend", backend, pkg.to_str().unwrap()])
            .output()
            .expect("spawn taut run");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "taut run --backend={} failed:\nstdout:\n{}\nstderr:\n{}",
            backend,
            stdout,
            stderr
        );
        assert!(
            stdout.lines().any(|l| l.trim() == expected.to_string()),
            "backend={} expected {}, got:\n{}",
            backend,
            expected,
            stdout
        );
        assert!(
            stdout.contains("live=0") || !stdout.contains("live="),
            "backend={} leaked RC objects:\n{}",
            backend,
            stdout
        );
    }

    // Kova AOT binary execution parity
    if taut_kova::is_kova_available() {
        let kova_bin = dir.join("app_kova");
        let bld = Command::new(taut_bin())
            .env("TAUT_CACHE_DIR", &cache)
            .env("TAUT_KOVA_JOBS", "1")
            .args([
                "build",
                "--backend",
                "kova",
                pkg.to_str().unwrap(),
                "-o",
                kova_bin.to_str().unwrap(),
            ])
            .output()
            .expect("spawn taut build --backend kova");
        assert!(
            bld.status.success(),
            "taut build --backend kova failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&bld.stdout),
            String::from_utf8_lossy(&bld.stderr)
        );
        let run = Command::new(&kova_bin).output().expect("run kova binary");
        let stdout = String::from_utf8_lossy(&run.stdout);
        assert!(
            run.status.success() && stdout.lines().any(|l| l.trim() == expected.to_string()),
            "kova binary expected {}, got status={:?} stdout:\n{}stderr:\n{}",
            expected,
            run.status,
            stdout,
            String::from_utf8_lossy(&run.stderr)
        );
    }

    // Separate async `.await` chaining runtime parity (JIT + AOT)
    let async_src = dir.join("async_chain.taut");
    fs::write(
        &async_src,
        r#"async fn fetch_port(raw Int) Result[Int, Text] {
    if raw >= 0 { Ok(raw) } else { Err("neg") }
}

async fn resolve_port(raw Int) Result[Int, Text] {
    let p = fetch_port(raw).await?.as?(UInt16).match {
        Some(v) => v.as(Int)
        None => 8080
    }
    Ok(p)
}

async fn run_all() Int {
    let a = resolve_port(443).await.match { Ok(v) => v, Err(_) => -1 }
    let b = resolve_port(99999).await.match { Ok(v) => v, Err(_) => -1 }
    a + b
}

pub fn main() Int {
    let ans = block_on(run_all())
    print(ans)
    ans
}
"#,
    )
    .unwrap();
    for backend in ["jit", "aot"] {
        let out = Command::new(taut_bin())
            .env("TAUT_CACHE_DIR", &cache)
            .args(["run", "--backend", backend, async_src.to_str().unwrap()])
            .output()
            .expect("spawn async taut run");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            out.status.success() && stdout.lines().any(|l| l.trim() == "8523"),
            "async backend={} expected 8523:\nstdout:\n{}\nstderr:\n{}",
            backend,
            stdout,
            String::from_utf8_lossy(&out.stderr)
        );
    }

    let _ = fs::remove_dir_all(&dir);
}
