//! Wave 3 End-to-End Tests for `taut-kova`:
//! 1. Pre-MIR whole-program `fastbin_cache` (hit, edit invalidation, `--emit-kir`/`--no-cache`
//!    bypass, and `TAUT_SANITIZE` cache isolation).
//! 2. Non-POD nested Record (`ValType -> RefType -> HeapType`) + `List[Record]` parse-loop
//!    reclamation + `flat_pod_enabled` for `Result[List[Pod], E]` / `List[List[Pod]]` + ASan/UBSan.
//! 3. Bulk `Bytes` (`with_capacity`, `append_range`, `append`, `clear`, `slice`, MVS CoW) parity
//!    + direct KIR lowering + ASan/UBSan.
//! 4. `kova_abi_version()` runtime mismatch diagnostic and graceful fallback to CLI `kova`.

use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn taut_bin() -> &'static str {
    env!("CARGO_BIN_EXE_taut")
}

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("taut_kova_w3_{}_{}", tag, std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn kova_wave3_pre_mir_fastbin_hit_edit_invalidation_bypass_and_sanitize_isolation() {
    if !taut_kova::is_kova_available() {
        return;
    }
    let dir = temp_dir("fastbin");
    let cache_dir = dir.join("cache");
    let src_path = dir.join("app.taut");
    let bin_path = dir.join("app_bin");
    let kir_path = dir.join("app.kir");

    let src_v1 = r#"
pure fn fib(n Int) Int {
    var a = 0
    var b = 1
    var i = 0
    while i < n {
        let nxt = a + b
        a = b
        b = nxt
        i = i + 1
    }
    a
}

pub fn main() Int {
    let v = fib(12)
    print(v)
    0
}
"#;
    fs::write(&src_path, src_v1).expect("write v1");

    // 1. Cold build -> fastbin_cache=MISS
    let cold = Command::new(taut_bin())
        .env("TAUT_CACHE_DIR", &cache_dir)
        .env_remove("TAUT_NO_CACHE")
        .env_remove("TAUT_SANITIZE")
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--backend",
            "kova",
            "--opt",
            "O2",
            "--profile-compile",
            "-o",
            bin_path.to_str().unwrap(),
        ])
        .output()
        .expect("run cold build");
    let cold_out = String::from_utf8_lossy(&cold.stdout);
    let cold_err = String::from_utf8_lossy(&cold.stderr);
    assert!(cold.status.success(), "cold build failed:\n{cold_out}\n{cold_err}");
    assert!(cold_out.contains("fastbin_cache=MISS"), "expected cold MISS:\n{cold_out}");

    let run1 = Command::new(&bin_path).output().expect("run v1");
    assert!(run1.status.success());
    assert!(String::from_utf8_lossy(&run1.stdout).contains("144"));

    // 2. Warm rebuild -> pre-MIR fastbin_cache=HIT with 0.00 ms SSA MIR / KIR / kova compile
    let _ = fs::remove_file(&bin_path);
    let warm = Command::new(taut_bin())
        .env("TAUT_CACHE_DIR", &cache_dir)
        .env_remove("TAUT_NO_CACHE")
        .env_remove("TAUT_SANITIZE")
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--backend",
            "kova",
            "--opt",
            "O2",
            "--profile-compile",
            "-o",
            bin_path.to_str().unwrap(),
        ])
        .output()
        .expect("run warm build");
    let warm_out = String::from_utf8_lossy(&warm.stdout);
    let warm_err = String::from_utf8_lossy(&warm.stderr);
    assert!(warm.status.success(), "warm build failed:\n{warm_out}\n{warm_err}");
    assert!(warm_out.contains("fastbin_cache=HIT"), "expected warm HIT:\n{warm_out}");
    assert!(
        warm_out.contains("SSA MIR lower         :     0.00 ms  (fastbin_cache=HIT)"),
        "expected 0.00 ms SSA MIR lower on pre-MIR fastbin HIT:\n{warm_out}"
    );
    assert!(
        warm_out.contains("KIR emit              :     0.00 ms"),
        "expected 0.00 ms KIR emit on pre-MIR fastbin HIT:\n{warm_out}"
    );
    let run2 = Command::new(&bin_path).output().expect("run warm bin");
    assert!(run2.status.success());
    assert!(String::from_utf8_lossy(&run2.stdout).contains("144"));

    // 3. Bypass on `--emit-kir` and `--no-cache`
    let dump = Command::new(taut_bin())
        .env("TAUT_CACHE_DIR", &cache_dir)
        .env_remove("TAUT_SANITIZE")
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--backend",
            "kova",
            "--opt",
            "O2",
            "--emit-kir",
            kir_path.to_str().unwrap(),
            "--profile-compile",
            "-o",
            bin_path.to_str().unwrap(),
        ])
        .output()
        .expect("run --emit-kir build");
    let dump_out = String::from_utf8_lossy(&dump.stdout);
    assert!(dump.status.success(), "--emit-kir failed:\n{dump_out}");
    assert!(dump_out.contains("fastbin_cache=MISS"), "--emit-kir must bypass pre-MIR fastbin:\n{dump_out}");
    assert!(kir_path.is_file() && fs::metadata(&kir_path).unwrap().len() > 100);

    let nocache = Command::new(taut_bin())
        .env("TAUT_CACHE_DIR", &cache_dir)
        .env_remove("TAUT_SANITIZE")
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--backend",
            "kova",
            "--opt",
            "O2",
            "--no-cache",
            "--profile-compile",
            "-o",
            bin_path.to_str().unwrap(),
        ])
        .output()
        .expect("run --no-cache build");
    let nocache_out = String::from_utf8_lossy(&nocache.stdout);
    assert!(nocache.status.success(), "--no-cache failed:\n{nocache_out}");
    assert!(nocache_out.contains("fastbin_cache=MISS"), "--no-cache must bypass fastbin:\n{nocache_out}");

    // 4. `TAUT_SANITIZE=address,undefined` MUST NOT share cache with normal build
    let san_bin = dir.join("app_san");
    let san_cold = Command::new(taut_bin())
        .env("TAUT_CACHE_DIR", &cache_dir)
        .env("TAUT_SANITIZE", "address,undefined")
        .env_remove("TAUT_NO_CACHE")
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--backend",
            "kova",
            "--opt",
            "O2",
            "--profile-compile",
            "-o",
            san_bin.to_str().unwrap(),
        ])
        .output()
        .expect("run sanitized build");
    let san_out = String::from_utf8_lossy(&san_cold.stdout);
    let san_err = String::from_utf8_lossy(&san_cold.stderr);
    assert!(san_cold.status.success(), "sanitized build failed:\n{san_out}\n{san_err}");
    assert!(
        san_out.contains("fastbin_cache=MISS"),
        "TAUT_SANITIZE build must NOT reuse non-sanitized fastbin cache:\n{san_out}"
    );
    let run_san = Command::new(&san_bin)
        .env("ASAN_OPTIONS", "detect_leaks=0")
        .output()
        .expect("run sanitized bin");
    assert!(run_san.status.success(), "sanitized bin failed: {}", String::from_utf8_lossy(&run_san.stderr));
    assert!(String::from_utf8_lossy(&run_san.stdout).contains("144"));

    // 5. Edit 1 line of source -> invalidates cache cleanly
    fs::write(&src_path, src_v1.replace("fib(12)", "fib(13)")).expect("write v2");
    let edited = Command::new(taut_bin())
        .env("TAUT_CACHE_DIR", &cache_dir)
        .env_remove("TAUT_SANITIZE")
        .env_remove("TAUT_NO_CACHE")
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--backend",
            "kova",
            "--opt",
            "O2",
            "--profile-compile",
            "-o",
            bin_path.to_str().unwrap(),
        ])
        .output()
        .expect("run edited build");
    let ed_out = String::from_utf8_lossy(&edited.stdout);
    assert!(edited.status.success(), "edited build failed:\n{ed_out}");
    assert!(ed_out.contains("fastbin_cache=MISS"), "source edit must invalidate fastbin:\n{ed_out}");
    let run3 = Command::new(&bin_path).output().expect("run v2");
    assert!(run3.status.success());
    assert!(String::from_utf8_lossy(&run3.stdout).contains("233"));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn kova_wave3_nested_non_pod_record_and_list_rec_parse_loop_reclamation_and_asan() {
    if !taut_kova::is_kova_available() {
        return;
    }
    let dir = temp_dir("rss_reclaim");
    let src_path = dir.join("parse_loop.taut");
    let kir_path = dir.join("parse_loop.kir");
    let bin_path = dir.join("parse_loop_bin");
    let san_bin = dir.join("parse_loop_san");

    let src = r#"
record HeapType {
    kind Int
    idx Int
}

record RefType {
    nullable Bool
    heap HeapType
}

record ValType {
    tag Int
    ref_ty RefType
}

record ControlFrame {
    op Int
    params List[ValType]
    results List[ValType]
}

record Instr {
    op Int
    a Int
    b Int
    c Int
    d Int
}

impl ValType {
    pub pure fn i32() ValType {
        ValType {
            tag = 1,
            ref_ty = RefType { nullable = true, heap = HeapType { kind = 0, idx = 0 } }
        }
    }
    pub pure fn i64() ValType {
        ValType {
            tag = 2,
            ref_ty = RefType { nullable = false, heap = HeapType { kind = 1, idx = 7 } }
        }
    }
}

pure fn decode_const(n Int) Result[List[Instr], Text] {
    var out List[Instr] = []
    var i = 0
    while i < n {
        out.push(Instr { op = i & 7, a = i, b = i + 1, c = i + 2, d = i + 3 })
        i = i + 1
    }
    Ok(out)
}

pure fn pop_expect(inout vals List[ValType], expect ValType) Result[ValType, Text] {
    match vals.pop() {
        Some(v) => {
            if v.tag != expect.tag { return Err("mismatch") }
            Ok(v)
        }
        None => Err("underflow")
    }
}

pure fn run_parse_validate(iters Int) Result[Int, Text] {
    var acc = 0
    var i = 0
    while i < iters {
        var vals List[ValType] = []
        var ctrls List[ControlFrame] = [
            ControlFrame { op = 1, params = [ValType.i32()], results = [ValType.i64()] }
        ]
        vals.push(ValType.i32())
        vals.push(ValType.i64())
        discard pop_expect(vals, ValType.i64())?
        let got = pop_expect(vals, ValType.i32())?
        acc = acc + got.tag + got.ref_ty.heap.idx

        // Verify MVS CoW isolation on aliased List[ValType]
        let snap = ctrls[0].params
        vals.push(ValType.i32())
        let alias = vals
        vals.push(ValType.i64())
        acc = acc + alias.len() + snap.len()

        // Exercise Result[List[Instr], Text] + List[List[Instr]] flat-POD packing
        var nested List[List[Instr]] = []
        nested.push(decode_const(4)?)
        let blk = nested[0]
        acc = acc + blk[3].b

        discard ctrls.pop()
        i = i + 1
    }
    Ok(acc)
}

pub fn main() Int {
    match run_parse_validate(20000) {
        Ok(v) => { print(v); 0 }
        Err(e) => { print(e); 1 }
    }
}
"#;
    fs::write(&src_path, src).expect("write parse_loop.taut");

    // 1. Emit KIR and verify flat-POD `Instr`, recursive `@__kova_drop_rec_ValType` -> `RefType`,
    //    `@__kova_drop_list_ValType`, `@__kova_drop_list_ControlFrame`, and `@kova_taut_list_pop_rec`!
    let build = Command::new(taut_bin())
        .env("TAUT_NO_CACHE", "1")
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--backend",
            "kova",
            "--opt",
            "O2",
            "--emit-kir",
            kir_path.to_str().unwrap(),
            "-o",
            bin_path.to_str().unwrap(),
        ])
        .output()
        .expect("build parse_loop");
    assert!(
        build.status.success(),
        "build parse_loop failed:\n{}\n{}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );
    let kir = fs::read_to_string(&kir_path).expect("read kir");
    assert!(
        kir.contains("@__kova_mk_flat_pod_push_vals_5") || kir.contains("@__kova_mk_flat_pod_push_5"),
        "expected flat-POD 5-word push for Instr inside Result[List[Instr], Text] + List[List[Instr]]"
    );
    assert!(kir.contains("fn @__kova_drop_rec_ValType("), "expected recursive drop helper for ValType");
    assert!(kir.contains("fn @__kova_drop_rec_RefType("), "expected recursive drop helper for RefType");
    assert!(kir.contains("fn @__kova_drop_list_ValType("), "expected list drop helper for List[ValType]");
    assert!(kir.contains("@kova_taut_list_pop_rec("), "expected ownership-preserving list_pop_rec");

    // 2. Run native binary and verify exact deterministic checksum + bounded RSS:
    //    per iter: got.tag(1) + heap.idx(0) + alias.len(1) + snap.len(1) + blk[3].b(4) = 7; 20000 * 7 = 140000
    let run = Command::new(&bin_path).output().expect("run parse_loop");
    assert!(run.status.success());
    assert!(String::from_utf8_lossy(&run.stdout).contains("140000"));
    #[cfg(target_os = "macos")]
    {
        let timed = Command::new("/usr/bin/time")
            .args(["-l", bin_path.to_str().unwrap()])
            .output()
            .expect("run /usr/bin/time -l");
        assert!(timed.status.success());
        let stderr_s = String::from_utf8_lossy(&timed.stderr);
        if let Some(rss_bytes) = stderr_s.lines().find_map(|l| {
            if l.contains("maximum resident set size") {
                l.split_whitespace().next().and_then(|n| n.parse::<u64>().ok())
            } else {
                None
            }
        }) {
            assert!(
                rss_bytes < 32 * 1024 * 1024,
                "expected bounded RSS (< 32 MB) across 20,000 nested record/List[Rec] parse-loop iterations, got {} bytes",
                rss_bytes
            );
        }
    }

    // 3. Build & execute under ASan+UBSan proving zero UAF, zero double-free, zero UB!
    let san_build = Command::new(taut_bin())
        .env("TAUT_NO_CACHE", "1")
        .env("TAUT_SANITIZE", "address,undefined")
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--backend",
            "kova",
            "--opt",
            "O2",
            "-o",
            san_bin.to_str().unwrap(),
        ])
        .output()
        .expect("build parse_loop ASan");
    assert!(
        san_build.status.success(),
        "ASan build failed:\n{}",
        String::from_utf8_lossy(&san_build.stderr)
    );
    let san_run = Command::new(&san_bin)
        .env("ASAN_OPTIONS", "detect_leaks=0")
        .output()
        .expect("run parse_loop ASan");
    assert!(
        san_run.status.success(),
        "ASan run failed:\n{}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    assert!(String::from_utf8_lossy(&san_run.stdout).contains("140000"));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn kova_wave3_bulk_bytes_with_capacity_append_range_clear_and_cow_parity() {
    if !taut_kova::is_kova_available() {
        return;
    }
    let dir = temp_dir("bulk_bytes");
    let src_path = dir.join("bulk_bytes.taut");
    let kir_path = dir.join("bulk_bytes.kir");
    let bin_path = dir.join("bulk_bytes_bin");
    let san_bin = dir.join("bulk_bytes_san");

    let src = r#"
import std.collections

record StreamBuf {
    buf Bytes
    pos Int
}

impl StreamBuf {
    pub pure fn new(cap Int) StreamBuf
        requires cap >= 0
    {
        StreamBuf { buf = Bytes.with_capacity(cap), pos = 0 }
    }
    pub pure fn write_all(inout self, src Bytes) {
        self.buf.append_range(src, 0, len(src))
    }
    pub pure fn drain_chunk(inout self, max_n Int) Bytes
        requires max_n >= 0
    {
        if self.pos < 0 || self.pos >= len(self.buf) {
            return Bytes.with_capacity(0)
        }
        let rem = len(self.buf) - self.pos
        let n = if max_n < rem { max_n } else { rem }
        var out = Bytes.with_capacity(n)
        out.append_range(self.buf, self.pos, n)
        self.pos = self.pos + n
        if self.pos == len(self.buf) {
            self.buf.clear()
            self.pos = 0
        }
        out
    }
}

pub fn main() Int {
    var payload = Bytes.zeroed(4096)
    var i = 0
    while i < 4096 {
        payload[i] = ((i * 13 + 5) & 255).as!(UInt8)
        i = i + 1
    }

    var s = StreamBuf.new(4096)
    s.write_all(payload)
    // Shared snapshot must remain untouched when `s` drains and clears `s.buf`!
    let snap = s.buf
    let c1 = s.drain_chunk(1024)
    let c2 = s.drain_chunk(3072)

    // Verify shared-CoW append_range + unique-ownership append_range + clear + from_text/to_text
    var b = Bytes.with_capacity(64)
    let hello = Bytes.from_text("hello-kova")
    b.append(hello)
    let b_alias = b
    b.append_range(b_alias, 0, 5)
    let snap_b = b
    b.clear()
    b.append_range(hello, 6, 4)

    let ok_sizes = len(snap) == 4096 && len(c1) == 1024 && len(c2) == 3072 && len(s.buf) == 0 && len(b_alias) == 10
    let ok_bytes = (c1[0].as!(Int)) == 5 && (c2[0].as!(Int)) == ((1024 * 13 + 5) & 255) && (snap[4095].as!(Int)) == ((4095 * 13 + 5) & 255)
    let ok_text = snap_b.to_text() == "hello-kovahello" && b.to_text() == "kova" && b_alias.to_text() == "hello-kova"
    if ok_sizes && ok_bytes && ok_text {
        print("BULK_BYTES_OK")
        0
    } else {
        print("BULK_BYTES_FAIL")
        1
    }
}
"#;
    fs::write(&src_path, src).expect("write bulk_bytes.taut");

    let build = Command::new(taut_bin())
        .env("TAUT_NO_CACHE", "1")
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--backend",
            "kova",
            "--opt",
            "O3",
            "--emit-kir",
            kir_path.to_str().unwrap(),
            "-o",
            bin_path.to_str().unwrap(),
        ])
        .output()
        .expect("build bulk_bytes");
    assert!(
        build.status.success(),
        "build bulk_bytes failed:\n{}\n{}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );
    let kir = fs::read_to_string(&kir_path).expect("read kir");
    assert!(kir.contains("@kova_taut_bytes_new_cap("), "expected direct kova_taut_bytes_new_cap in KIR");
    assert!(kir.contains("@kova_taut_bytes_append_range("), "expected direct kova_taut_bytes_append_range in KIR");
    assert!(kir.contains("@__kova_mk_bytes_clear("), "expected inline __kova_mk_bytes_clear microkernel in KIR");

    let run = Command::new(&bin_path).output().expect("run bulk_bytes");
    assert!(run.status.success());
    assert!(String::from_utf8_lossy(&run.stdout).contains("BULK_BYTES_OK"));

    let san_build = Command::new(taut_bin())
        .env("TAUT_NO_CACHE", "1")
        .env("TAUT_SANITIZE", "address,undefined")
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--backend",
            "kova",
            "--opt",
            "O2",
            "-o",
            san_bin.to_str().unwrap(),
        ])
        .output()
        .expect("build bulk_bytes ASan");
    assert!(san_build.status.success(), "ASan build failed: {}", String::from_utf8_lossy(&san_build.stderr));
    let san_run = Command::new(&san_bin)
        .env("ASAN_OPTIONS", "detect_leaks=0")
        .output()
        .expect("run bulk_bytes ASan");
    assert!(san_run.status.success(), "ASan run failed: {}", String::from_utf8_lossy(&san_run.stderr));
    assert!(String::from_utf8_lossy(&san_run.stdout).contains("BULK_BYTES_OK"));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn kova_wave3_abi_version_mismatch_warns_and_falls_back_to_cli_kova() {
    // Only run when CLI `kova` binary is installed so fallback succeeds cleanly.
    if taut_kova::find_kova_binary().is_err() {
        return;
    }
    let has_inproc_libkova =
        taut_kova::is_static_libkova_linked() || taut_kova::find_libkova_path(None).is_some();
    if !has_inproc_libkova {
        return;
    }
    let dir = temp_dir("abi_fallback");
    let src_path = dir.join("abi.taut");
    let bin_path = dir.join("abi_bin");
    fs::write(&src_path, "pub fn main() Int { print(42); 0 }\n").expect("write abi.taut");

    let build = Command::new(taut_bin())
        .env("TAUT_NO_CACHE", "1")
        .env("TAUT_KOVA_MIN_ABI_VERSION", "999999")
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--backend",
            "kova",
            "--opt",
            "O2",
            "-o",
            bin_path.to_str().unwrap(),
        ])
        .output()
        .expect("build with simulated ABI mismatch");
    let out = String::from_utf8_lossy(&build.stdout);
    let err = String::from_utf8_lossy(&build.stderr);
    assert!(build.status.success(), "CLI fallback should succeed:\n{out}\n{err}");
    assert!(
        err.contains("ABI version") && err.contains("falling back to CLI"),
        "expected clear ABI mismatch warning on stderr:\n{err}"
    );
    let run = Command::new(&bin_path).output().expect("run fallback bin");
    assert!(run.status.success());
    assert!(String::from_utf8_lossy(&run.stdout).contains("42"));

    let _ = fs::remove_dir_all(&dir);
}
