//! Wave 4 Kova Backend End-to-End & ASan/UBSan Tests:
//! 1. Flat `List[UnitEnum]` (`TAG_LIST_FLAT_I32` + `@__kova_enum_unit_pool`, MVS CoW, `pop`, nested record, ASan)
//! 2. Flat `List[ScalarPayloadEnum]` (`TAG_LIST_FLAT_POD` + `tag_words`, mixed unit+payload variants, MVS CoW, loop RSS, ASan)
//! 3. Packed `List[FlatPodRec]` (`40B -> 24B` narrow field pack/unpack, sign/zero ext, borrowed `FieldLoad`, MVS CoW, ASan)
//! 4. Streaming multi-package Kova split build (`for_each_split_kir_unit`) bit-exact parity with flat enum/pod tables

use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn taut_bin() -> &'static str {
    env!("CARGO_BIN_EXE_taut")
}

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "taut_kova_w4_{}_{}",
        tag,
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[cfg(unix)]
fn measure_rss_bytes(bin: &std::path::Path) -> (bool, String, u64) {
    let out = Command::new("/usr/bin/time")
        .args(["-l", bin.to_str().unwrap()])
        .output()
        .expect("run /usr/bin/time -l");
    let stdout = String::from_utf8_lossy(&out.stdout).to_string();
    let stderr = String::from_utf8_lossy(&out.stderr).to_string();
    let rss = stderr
        .lines()
        .find(|l| l.contains("maximum resident set size"))
        .and_then(|l| l.split_whitespace().next())
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(0);
    (out.status.success(), stdout, rss)
}

#[test]
fn kova_wave4_flat_unit_enum_list_cow_pop_nested_record_and_asan() {
    if !taut_kova::is_kova_available() {
        return;
    }
    let dir = temp_dir("flat_unit_enum");
    let src_path = dir.join("unit_enum.taut");
    let kir_path = dir.join("unit_enum.kir");
    let bin_path = dir.join("unit_enum_bin");
    let san_bin = dir.join("unit_enum_san");

    let src = r#"
enum Kind {
    Alpha
    Beta
    Gamma
    Delta
}

record Stream {
    items List[Kind]
    tag Int
}

pure fn kind_code(k Kind) Int {
    match k {
        Kind.Alpha => 1
        Kind.Beta => 2
        Kind.Gamma => 3
        Kind.Delta => 4
    }
}

pure fn sum_kinds(xs List[Kind]) Int {
    var s = 0
    var i = 0
    while i < xs.len() {
        s = s + kind_code(xs[i])
        i = i + 1
    }
    s
}

pub fn main() Int {
    var xs List[Kind] = [Kind.Alpha, Kind.Beta, Kind.Gamma]
    let snap = xs
    xs[1] = Kind.Delta
    xs.push(Kind.Alpha)
    let popped = match xs.pop() {
        Some(v) => kind_code(v)
        None => -1
    }

    var st = Stream { items = [Kind.Delta, Kind.Gamma], tag = 9 }
    let st_snap = st
    st.items.push(Kind.Beta)
    st.items[0] = Kind.Alpha

    // 20,000-iteration loop creating and consuming flat List[Kind] — must keep RSS tiny!
    var loop_acc = 0
    var iter = 0
    while iter < 20000 {
        var tmp List[Kind] = [Kind.Alpha, Kind.Beta, Kind.Gamma, Kind.Delta]
        tmp.push(Kind.Gamma)
        tmp[0] = Kind.Delta
        loop_acc = loop_acc + sum_kinds(tmp)
        iter = iter + 1
    }

    let ok = sum_kinds(snap) == 6
        && sum_kinds(xs) == 8
        && popped == 1
        && sum_kinds(st_snap.items) == 7
        && sum_kinds(st.items) == 6
        && loop_acc == 20000 * 16
    if ok {
        print("FLAT_UNIT_ENUM_OK")
        0
    } else {
        print("FLAT_UNIT_ENUM_FAIL")
        1
    }
}
"#;
    fs::write(&src_path, src).expect("write unit_enum.taut");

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
        .expect("build unit_enum");
    assert!(
        build.status.success(),
        "build failed:\n{}\n{}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );
    let kir = fs::read_to_string(&kir_path).expect("read kir");
    assert!(
        kir.contains("__kova_enum_unit_pool"),
        "expected zero-alloc @__kova_enum_unit_pool for List[UnitEnum]"
    );
    assert!(
        kir.contains("kova_taut_flat_i32_list_new"),
        "expected packed 4-byte TAG_LIST_FLAT_I32 for List[UnitEnum]"
    );

    #[cfg(unix)]
    {
        let (ok, stdout, rss) = measure_rss_bytes(&bin_path);
        assert!(ok, "unit_enum bin failed");
        assert!(stdout.contains("FLAT_UNIT_ENUM_OK"), "unexpected output: {stdout}");
        assert!(
            rss < 32 * 1024 * 1024,
            "expected bounded RSS < 32 MiB on 20k flat List[UnitEnum] loop, got {} bytes",
            rss
        );
    }

    // ASan + UBSan verification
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
        .expect("build unit_enum san");
    assert!(
        san_build.status.success(),
        "san build failed:\n{}",
        String::from_utf8_lossy(&san_build.stderr)
    );
    let san_run = Command::new(&san_bin)
        .env("ASAN_OPTIONS", "detect_leaks=0")
        .output()
        .expect("run unit_enum san");
    assert!(
        san_run.status.success(),
        "unit_enum ASan failed:\n{}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    assert!(String::from_utf8_lossy(&san_run.stdout).contains("FLAT_UNIT_ENUM_OK"));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn kova_wave4_flat_scalar_payload_enum_list_cow_match_loop_rss_and_asan() {
    if !taut_kova::is_kova_available() {
        return;
    }
    let dir = temp_dir("flat_scalar_enum");
    let src_path = dir.join("scalar_enum.taut");
    let kir_path = dir.join("scalar_enum.kir");
    let bin_path = dir.join("scalar_enum_bin");
    let san_bin = dir.join("scalar_enum_san");

    let src = r#"
enum Token {
    Eof
    Num(Int)
    Pair(Int, Int)
    Flag(Bool, Int32)
}

record TokenBuf {
    toks List[Token]
}

pure fn eval_tok(t Token) Int {
    match t {
        Token.Eof => 0
        Token.Num(v) => v
        Token.Pair(a, b) => a * 10 + b
        Token.Flag(ok, code) => if ok { code.as!(Int) } else { -(code.as!(Int)) }
    }
}

pure fn sum_toks(xs List[Token]) Int {
    var s = 0
    var i = 0
    while i < xs.len() {
        s = s + eval_tok(xs[i])
        i = i + 1
    }
    s
}

pub fn main() Int {
    var xs List[Token] = [Token.Eof, Token.Num(7), Token.Pair(3, 4), Token.Flag(true, 11i32)]
    let snap = xs
    xs[0] = Token.Pair(2, 5)
    xs[2] = Token.Eof
    xs.push(Token.Flag(false, 6i32))
    let popped = match xs.pop() {
        Some(t) => eval_tok(t)
        None => 999
    }

    var tb = TokenBuf { toks = [Token.Num(5), Token.Eof] }
    let tb_snap = tb
    tb.toks.push(Token.Pair(1, 2))

    // 20,000-iteration parse loop — zero retained enum shells!
    var acc = 0
    var iter = 0
    while iter < 20000 {
        var buf List[Token] = []
        buf.push(Token.Eof)
        buf.push(Token.Num(iter & 7))
        buf.push(Token.Pair(1, 3))
        buf.push(Token.Flag(true, 2i32))
        buf[0] = Token.Num(1)
        acc = acc + sum_toks(buf)
        iter = iter + 1
    }

    // snap: 0 + 7 + 34 + 11 = 52
    // xs (after pop): 25 + 7 + 0 + 11 = 43; popped = -6
    // tb_snap: 5 + 0 = 5; tb: 5 + 0 + 12 = 17
    // loop: 20000 * (1 + 13 + 2) + 2500 * (0+1+2+3+4+5+6+7) = 320000 + 70000 = 390000
    let ok = sum_toks(snap) == 52
        && sum_toks(xs) == 43
        && popped == -6
        && sum_toks(tb_snap.toks) == 5
        && sum_toks(tb.toks) == 17
        && acc == 390000
    if ok {
        print("FLAT_SCALAR_ENUM_OK")
        0
    } else {
        print("FLAT_SCALAR_ENUM_FAIL")
        1
    }
}
"#;
    fs::write(&src_path, src).expect("write scalar_enum.taut");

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
        .expect("build scalar_enum");
    assert!(
        build.status.success(),
        "build failed:\n{}\n{}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );
    let kir = fs::read_to_string(&kir_path).expect("read kir");
    assert!(
        kir.contains("kova_taut_flat_enum_push")
            && kir.contains("kova_taut_flat_enum_load")
            && kir.contains("kova_taut_flat_enum_set"),
        "expected flat scalar-payload enum bridge ops in KIR"
    );

    #[cfg(unix)]
    {
        let (ok, stdout, rss) = measure_rss_bytes(&bin_path);
        assert!(ok, "scalar_enum bin failed");
        assert!(stdout.contains("FLAT_SCALAR_ENUM_OK"), "unexpected output: {stdout}");
        assert!(
            rss < 32 * 1024 * 1024,
            "expected bounded RSS < 32 MiB on 20k flat List[ScalarEnum] loop, got {} bytes",
            rss
        );
    }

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
        .expect("build scalar_enum san");
    assert!(
        san_build.status.success(),
        "san build failed:\n{}",
        String::from_utf8_lossy(&san_build.stderr)
    );
    let san_run = Command::new(&san_bin)
        .env("ASAN_OPTIONS", "detect_leaks=0")
        .output()
        .expect("run scalar_enum san");
    assert!(
        san_run.status.success(),
        "scalar_enum ASan failed:\n{}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    assert!(String::from_utf8_lossy(&san_run.stdout).contains("FLAT_SCALAR_ENUM_OK"));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn kova_wave4_packed_flat_pod_record_list_narrow_fields_cow_and_asan() {
    if !taut_kova::is_kova_available() {
        return;
    }
    let dir = temp_dir("packed_pod");
    let src_path = dir.join("packed_pod.taut");
    let kir_path = dir.join("packed_pod.kir");
    let bin_path = dir.join("packed_pod_bin");
    let san_bin = dir.join("packed_pod_san");

    let src = r#"
record CompactInstr {
    op UInt16
    aux UInt16
    off Int32
    imm_a Int64
    imm_b Int64
}

pure fn check_borrowed_and_boxed(code List[CompactInstr]) Int64 {
    var acc = 0i64
    var i = 0
    while i < code.len() {
        // Borrowed zero-copy narrow FieldLoad
        let ins = code[i]
        acc = acc + (ins.op.as!(Int64)) + (ins.aux.as!(Int64)) + (ins.off.as!(Int64)) + ins.imm_a + ins.imm_b
        i = i + 1
    }
    acc
}

pure fn fetch_boxed(code List[CompactInstr], idx Int) CompactInstr
    requires idx >= 0 && idx < code.len()
{
    code[idx]
}

pub fn main() Int {
    // Test high-bit UInt16 (50000 -> zero-extended!) and negative Int32 (-42 -> sign-extended!)
    var code List[CompactInstr] = [
        CompactInstr { op = 50000u16, aux = 65535u16, off = -42i32, imm_a = 100i64, imm_b = -50i64 }
    ]
    code.push(CompactInstr { op = 10u16, aux = 20u16, off = -100i32, imm_a = 1000i64, imm_b = 2000i64 })
    let snap = code
    code[1] = CompactInstr { op = 1u16, aux = 2u16, off = 3i32, imm_a = 4i64, imm_b = 5i64 }

    let b0 = fetch_boxed(snap, 0)
    let b1 = fetch_boxed(code, 1)
    let s_snap = check_borrowed_and_boxed(snap)
    let s_cur = check_borrowed_and_boxed(code)
    let exp0 = 50000i64 + 65535i64 - 42i64 + 100i64 - 50i64
    let exp_snap = exp0 + (10i64 + 20i64 - 100i64 + 1000i64 + 2000i64)
    let exp_cur = exp0 + 15i64

    let ok = (b0.op.as!(Int)) == 50000
        && (b0.aux.as!(Int)) == 65535
        && (b0.off.as!(Int)) == -42
        && b0.imm_a == 100i64
        && b0.imm_b == -50i64
        && (b1.op.as!(Int)) == 1
        && b1.imm_b == 5i64
        && s_snap == exp_snap
        && s_cur == exp_cur
    if ok {
        print("PACKED_POD_OK")
        0
    } else {
        print("PACKED_POD_FAIL")
        1
    }
}
"#;
    fs::write(&src_path, src).expect("write packed_pod.taut");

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
        .expect("build packed_pod");
    assert!(
        build.status.success(),
        "build failed:\n{}\n{}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );
    let kir = fs::read_to_string(&kir_path).expect("read kir");
    assert!(
        kir.contains("__kova_mk_flat_pod_push_3") || kir.contains("__kova_mk_flat_pod_push_uniq_3"),
        "expected CompactInstr (5 fields) packed to 3 words (24B) flat-POD push microkernel"
    );
    let run = Command::new(&bin_path).output().expect("run packed_pod");
    assert!(run.status.success(), "packed_pod failed: {}", String::from_utf8_lossy(&run.stderr));
    assert!(String::from_utf8_lossy(&run.stdout).contains("PACKED_POD_OK"));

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
        .expect("build packed_pod san");
    assert!(san_build.status.success());
    let san_run = Command::new(&san_bin)
        .env("ASAN_OPTIONS", "detect_leaks=0")
        .output()
        .expect("run packed_pod san");
    assert!(
        san_run.status.success(),
        "packed_pod ASan failed:\n{}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    assert!(String::from_utf8_lossy(&san_run.stdout).contains("PACKED_POD_OK"));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn kova_wave4_streaming_multi_package_split_bit_exact_parity() {
    if !taut_kova::is_kova_available() {
        return;
    }
    let dir = temp_dir("stream_split");
    let cache_dir = dir.join("cache");
    fs::create_dir_all(dir.join("model")).unwrap();
    fs::create_dir_all(dir.join("eval")).unwrap();

    fs::write(
        dir.join("taut.toml"),
        "[package]\nname = \"w4split\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        dir.join("model/types.taut"),
        r#"
pub enum OpKind {
    Add
    Mul
    Sub
}

pub enum ValItem {
    Zero
    One(Int)
    Two(Int, Int)
}

pub record ByteOp {
    op UInt16
    flags UInt16
    delta Int32
    arg Int64
}
"#,
    )
    .unwrap();
    fs::write(
        dir.join("eval/engine.taut"),
        r#"
import w4split.model.{OpKind, ValItem, ByteOp}

pub pure fn run_eval(ops List[OpKind], vals List[ValItem], code List[ByteOp]) Int64 {
    var acc = 0i64
    var i = 0
    while i < ops.len() {
        acc = acc + match ops[i] {
            OpKind.Add => 10i64
            OpKind.Mul => 20i64
            OpKind.Sub => 30i64
        }
        i = i + 1
    }
    var j = 0
    while j < vals.len() {
        acc = acc + match vals[j] {
            ValItem.Zero => 1i64
            ValItem.One(v) => v.as!(Int64)
            ValItem.Two(a, b) => (a + b).as!(Int64)
        }
        j = j + 1
    }
    var k = 0
    while k < code.len() {
        let c = code[k]
        acc = acc + (c.op.as!(Int64)) + (c.flags.as!(Int64)) + (c.delta.as!(Int64)) + c.arg
        k = k + 1
    }
    acc
}
"#,
    )
    .unwrap();
    let main_path = dir.join("main.taut");
    fs::write(
        &main_path,
        r#"
import w4split.model.{OpKind, ValItem, ByteOp}
import w4split.eval.{run_eval}

pub fn main() Int {
    var ops List[OpKind] = [OpKind.Add, OpKind.Mul, OpKind.Sub]
    var vals List[ValItem] = [ValItem.Zero, ValItem.One(7), ValItem.Two(4, 5)]
    var code List[ByteOp] = [ByteOp { op = 3u16, flags = 4u16, delta = -2i32, arg = 100i64 }]
    let r = run_eval(ops, vals, code)
    print(r)
    0
}
"#,
    )
    .unwrap();

    let bin_split = dir.join("app_split");
    let bin_mono = dir.join("app_mono");

    // 1. Streaming multi-package split cold build
    let b1 = Command::new(taut_bin())
        .env("TAUT_CACHE_DIR", &cache_dir)
        .env_remove("TAUT_KOVA_NO_SPLIT")
        .args([
            "build",
            main_path.to_str().unwrap(),
            "--backend",
            "kova",
            "--opt",
            "O3",
            "-o",
            bin_split.to_str().unwrap(),
        ])
        .output()
        .expect("build split");
    let b1_out = String::from_utf8_lossy(&b1.stdout);
    let b1_err = String::from_utf8_lossy(&b1.stderr);
    assert!(b1.status.success(), "split build failed:\n{b1_out}\n{b1_err}");
    assert!(
        !b1_out.contains("cache=0/1 obj"),
        "expected multi-package split units (>1), got:\n{b1_out}"
    );

    // 2. Monolithic single-unit build (`TAUT_KOVA_NO_SPLIT=1`)
    let b2 = Command::new(taut_bin())
        .env("TAUT_NO_CACHE", "1")
        .env("TAUT_KOVA_NO_SPLIT", "1")
        .args([
            "build",
            main_path.to_str().unwrap(),
            "--backend",
            "kova",
            "--opt",
            "O3",
            "-o",
            bin_mono.to_str().unwrap(),
        ])
        .output()
        .expect("build mono");
    assert!(
        b2.status.success(),
        "mono build failed:\n{}",
        String::from_utf8_lossy(&b2.stderr)
    );

    let r_split = Command::new(&bin_split).output().expect("run split");
    let r_mono = Command::new(&bin_mono).output().expect("run mono");
    assert!(r_split.status.success() && r_mono.status.success());
    let out_split = String::from_utf8_lossy(&r_split.stdout);
    let out_mono = String::from_utf8_lossy(&r_mono.stdout);
    assert_eq!(out_split, out_mono, "split vs mono output mismatch");
    // Expected: (10+20+30) + (1+7+9) + (3+4-2+100) = 60 + 17 + 105 = 182
    assert!(out_split.contains("182"), "unexpected result: {out_split}");

    let _ = fs::remove_dir_all(&dir);
}
