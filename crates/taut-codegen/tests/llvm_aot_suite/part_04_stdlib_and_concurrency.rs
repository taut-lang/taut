use super::common::*;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use taut_llvm::llvm_aot::*;


#[test]
fn step2_os_fs_net_compress_timezone_e2e() {
    let root_dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let pid = std::process::id();
    let tmp_base = std::env::temp_dir().join(format!("taut_step2_{}", pid));
    let _ = fs::remove_dir_all(&tmp_base);
    let tmp_base_str = tmp_base.to_string_lossy().replace('\\', "/");

    let src = format!(
        r#"
import std.core as types
import std.os.fs
import std.os.io
import std.os.env
import std.os.process
import std.os.net
import std.time
import std.encoding.compress
import std.text

pub fn main() Int {{
    let base = "{tmp_base_str}"
    let sub = base ++ "/nested/dir"
    let mk_ok = fs.mkdir_all(sub)

    // 1. Streaming binary File open/write/seek/read/flush/close + stat + rename + read_dir
    let fpath = sub ++ "/bin.dat"
    var f_ok = false
    match fs.open(fpath, "c") {{
        Ok(f) => {{
            let payload = "ABCDEFGH".to_bytes()
            let w1 = match f.write(payload) {{ Ok(n) => n, Err(_) => -1 }}
            let fl = f.flush()
            let s1 = match f.seek(2, fs.SEEK_START) {{ Ok(p) => p, Err(_) => -1 }}
            let chunk = f.read(4)
            let s2 = match f.seek(-2, fs.SEEK_END) {{ Ok(p) => p, Err(_) => -1 }}
            let tail = f.read(2)
            let cl = f.close()
            f_ok = w1 == 8 && fl && s1 == 2 && chunk.to_text() == "CDEF" && s2 == 6 && tail.to_text() == "GH" && cl
        }}
        Err(_) => {{ f_ok = false }}
    }}
    let st = fs.stat(fpath)
    let rpath = sub ++ "/bin_renamed.dat"
    let ren_ok = fs.rename(fpath, rpath)
    let entries = fs.read_dir(sub)
    let fs_ok = mk_ok && f_ok && st.exists && st.is_file && !st.is_dir && st.size == 8 && st.mtime_ms > 0 && ren_ok && len(entries) == 1 && entries[0] == "bin_renamed.dat"

    // 2. Env.set + Direct non-shell Process.spawn_capture (stdout & stderr separate!)
    let env_ok = env.Env.set("TAUT_STEP2_KEY", "hello_env") && match env.Env.get("TAUT_STEP2_KEY") {{
        Some(v) => v == "hello_env"
        None => false
    }}
    let cmd = process.Process.spawn_capture("/bin/echo", ["alpha;not_shell", "beta"])
    let proc_ok = env_ok && cmd.is_ok() && cmd.stdout == "alpha;not_shell beta\n" && cmd.stderr == ""

    // 3. UDP loopback + DNS lookup + Unix Domain Socket loopback
    var udp_ok = false
    match net.udp_bind("127.0.0.1:0") {{
        Ok(srv) => {{
            let port = srv.local_port()
            match net.udp_bind("127.0.0.1:0") {{
                Ok(cli) => {{
                    let sent = cli.send_to("ping-udp".to_bytes(), "127.0.0.1:" ++ text.from_int(port))
                    let (recv_b, peer) = srv.recv_from(64)
                    udp_ok = sent == 8 && recv_b.to_text() == "ping-udp" && len(peer) > 0
                    cli.close()
                }}
                Err(_) => {{}}
            }}
            srv.close()
        }}
        Err(_) => {{}}
    }}
    let dns = net.dns_lookup("localhost")
    let dns_ok = len(dns) >= 1

    var unix_ok = false
    let sock_path = base ++ "/ipc.sock"
    match net.unix_listen(sock_path) {{
        Ok(ul) => {{
            match net.unix_connect(sock_path) {{
                Ok(uc) => {{
                    match ul.accept() {{
                        Ok(us) => {{
                            let wn = uc.write("unix-hi".to_bytes())
                            let rb = us.read(32)
                            unix_ok = wn == 7 && rb.to_text() == "unix-hi"
                            us.close()
                        }}
                        Err(_) => {{}}
                    }}
                    uc.close()
                }}
                Err(_) => {{}}
            }}
            ul.close()
        }}
        Err(_) => {{}}
    }}
    let net_ok = udp_ok && dns_ok && unix_ok

    // 4. TimeZone (IANA + US DST winter vs summer) & ZonedDateTime RFC3339
    let wall_ok = time.now_unix_secs() > 1700000000
    let tz_ny = match time.TimeZone.from_iana("America/New_York") {{
        Ok(tz) => tz
        Err(_) => time.TimeZone.utc()
    }}
    let tz_sh = match time.TimeZone.from_iana("Asia/Shanghai") {{
        Ok(tz) => tz
        Err(_) => time.TimeZone.utc()
    }}
    // 2025-01-15T12:00:00Z (winter -> EST -05:00) vs 2025-07-15T12:00:00Z (summer -> EDT -04:00)
    let winter_ts = time.datetime_to_unix_secs(time.DateTime {{ year = 2025, month = 1, day = 15, hour = 12, minute = 0, second = 0 }})
    let summer_ts = time.datetime_to_unix_secs(time.DateTime {{ year = 2025, month = 7, day = 15, hour = 12, minute = 0, second = 0 }})
    let z_win = time.ZonedDateTime.from_unix_secs(winter_ts, tz_ny)
    let z_sum = time.ZonedDateTime.from_unix_secs(summer_ts, tz_ny)
    let z_sh = z_sum.in_zone(tz_sh)
    let parsed_ok = match time.ZonedDateTime.parse_rfc3339_zoned("2025-07-15T20:00:00+08:00") {{
        Ok(zp) => zp.to_unix_secs() == summer_ts
        Err(_) => false
    }}
    let tz_ok = wall_ok && z_win.to_rfc3339() == "2025-01-15T07:00:00-05:00" &&
        z_sum.to_rfc3339() == "2025-07-15T08:00:00-04:00" &&
        z_sh.to_rfc3339() == "2025-07-15T20:00:00+08:00" &&
        parsed_ok

    // 5. Pure Taut GZIP & Zlib compression + real OS `/usr/bin/gzip` roundtrip interop!
    let msg = "Taut verified compression: repeat repeat repeat repeat repeat 0123456789 0123456789!"
    let raw = msg.to_bytes()
    let gz = compress.gzip_compress(raw)
    let gz_smaller = gz.len() < raw.len()
    let gz_rt = match compress.gzip_decompress(gz) {{
        Ok(b) => b.to_text() == msg
        Err(_) => false
    }}
    let zl = compress.zlib_compress(raw)
    let zl_rt = match compress.zlib_decompress(zl) {{
        Ok(b) => b.to_text() == msg
        Err(_) => false
    }}
    // Write Taut `.gz` -> decompress with real system `gzip -dc`
    let gz_path = sub ++ "/taut_out.gz"
    discard fs.write_bytes(gz_path, gz)
    let sys_gunzip = process.Process.spawn_capture("/usr/bin/gzip", ["-dc", gz_path])
    let interop_out_ok = sys_gunzip.is_ok() && sys_gunzip.stdout == msg
    // Compress a text file with real system `gzip -k -f` -> decompress with Taut `gzip_decompress`!
    let sys_plain = sub ++ "/sys_in.txt"
    discard fs.write(sys_plain, msg ++ msg ++ msg)
    let sys_gzip = process.Process.spawn_capture("/usr/bin/gzip", ["-k", "-f", sys_plain])
    let interop_in_ok = sys_gzip.is_ok() && match fs.read_bytes(sys_plain ++ ".gz") {{
        Ok(sys_gz_bytes) => match compress.gzip_decompress(sys_gz_bytes) {{
            Ok(dec) => dec.to_text() == (msg ++ msg ++ msg)
            Err(_) => false
        }}
        Err(_) => false
    }}
    let comp_ok = gz_smaller && gz_rt && zl_rt && interop_out_ok && interop_in_ok

    let clean_ok = fs.remove_dir_all(base) && !fs.exists(base)

    var score = 0
    if fs_ok && clean_ok {{ score += 10000 }}
    if proc_ok {{ score += 2000 }}
    if net_ok {{ score += 300 }}
    if tz_ok {{ score += 40 }}
    if comp_ok {{ score += 5 }}
    io.println("SCORE=" ++ text.from_int(score))
    if score == 12345 {{ 0 }} else {{ score }}
}}
"#,
        tmp_base_str = tmp_base_str
    );

    let entry = root_dir
        .join("target")
        .join(format!("test_step2_os_{}.taut", pid));
    fs::write(&entry, &src).expect("write step2 test");
    let prog = taut_pkg::load_program_with_imports(&entry).expect("load step2 test");
    let _ = fs::remove_file(&entry);
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "step2 verify failed: {:?}", rep.diagnostics);

    {
        let _guard = PERCEUS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        taut_rt::perceus::reset_stats();
        let jit = taut_codegen::JitProgram::compile_with_hir(
            &prog,
            Some(&rep.mir.infallible_casts),
            Some(&rep.mir.hir),
        )
        .unwrap_or_else(|e| panic!("JIT compile failed for step2: {e}"));
        assert_eq!(jit.call_0("main").unwrap(), 0);
        let stats = taut_rt::perceus::snapshot_stats();
        assert_eq!(stats.live_objects, 0, "step2 JIT leaked Perceus objects: {:?}", stats);
    }

    let bin = std::env::temp_dir().join(format!("taut_step2_os_{}", pid));
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    let (_, run) = compile_and_run_for_test(&prog, &bin, &opts).expect("LLVM AOT step2");
    let _ = fs::remove_file(&bin);
    let _ = fs::remove_dir_all(&tmp_base);
    let aot_out = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success() && aot_out.contains("SCORE=12345"),
        "AOT step2 mismatch: status={:?} stdout={} stderr={}",
        run.status,
        aot_out,
        String::from_utf8_lossy(&run.stderr)
    );
}


#[test]
fn step3_runtime_panic_and_assert_stack_backtrace() {
    let src = r#"
pub fn leaf(tag Text) Int {
    let msg = "boom:" ++ tag
    panic(msg)
    0
}

pub fn middle(n Int) Int {
    let tmp List[Int] = [1, 2, n]
    leaf(if len(tmp) == 3 { "depth3" } else { "other" })
}

pub fn main() Int {
    middle(42)
}
"#;
    let prog = taut_syntax::parse(src).expect("parse step3 panic");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "step3 verify failed: {:?}", rep.diagnostics);

    // 1. Cranelift JIT unwinds cleanly with full stack backtrace & ZERO leaked Perceus objects!
    {
        let _guard = PERCEUS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        taut_rt::perceus::reset_stats();
        let jit = taut_codegen::JitProgram::compile(&prog).expect("JIT compile step3");
        let err = jit.call_0("main").expect_err("panic must return Err in JIT");
        assert!(
            err.contains("TAUT PANIC: boom:depth3")
                && err.contains("stack backtrace:")
                && err.contains("leaf")
                && err.contains("middle")
                && err.contains("main"),
            "JIT panic backtrace missing expected frames: {err}"
        );
        let stats = taut_rt::perceus::snapshot_stats();
        assert_eq!(stats.live_objects, 0, "JIT panic leaked Perceus objects: {:?}", stats);
    }

    // 2. LLVM AOT -O2 prints full Taut stack backtrace to stderr and exits 101!
    let pid = std::process::id();
    let bin = std::env::temp_dir().join(format!("taut_step3_panic_{}", pid));
    let opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    let (_, run) = compile_and_run_for_test(&prog, &bin, &opts).expect("AOT step3 panic");
    let _ = fs::remove_file(&bin);
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert_eq!(run.status.code(), Some(101), "expected exit 101, stderr={stderr}");
    assert!(
        stderr.contains("TAUT PANIC: boom:depth3")
            && stderr.contains("stack backtrace:")
            && stderr.contains("leaf")
            && stderr.contains("middle")
            && stderr.contains("main"),
        "AOT panic backtrace missing expected frames: {stderr}"
    );
}


#[test]
fn step4_cfg_async_await_in_control_flow() {
    let src = r#"
pub async fn async_double(x Int) Int {
    let y = yield_val(x).await
    y * 2
}

pub async fn async_while_and_rc(n Int, prefix Text) Text {
    var acc Text = prefix
    var i = 0
    while i < n {
        i += 1
        if i == 2 {
            continue
        }
        let v = async_double(i).await
        if v >= 8 {
            break
        }
        acc = acc ++ "!"
    }
    acc
}

pub async fn async_if_match_and_expr(opt Option[Int], flag Bool) Int {
    // 1. `await` inside `if`/`else` expression
    let branch_v = if flag {
        async_double(10).await
    } else {
        async_double(3).await
    }
    // 2. `await` inside `match` arm + early return
    let match_v = match opt {
        Some(k) => {
            let dk = async_double(k).await
            if dk < 0 {
                return -99
            }
            dk + 1
        }
        None => yield_val(5).await
    }
    // 3. Multiple `await`s inside one expression
    let expr_v = (async_double(2).await) + (async_double(3).await)
    // 4. `await` inside `for` loop
    var fsum = 0
    let xs List[Int] = [1, 2, 3]
    for item in xs {
        fsum += async_double(item).await
    }
    branch_v + match_v + expr_v + fsum
}

pub fn main() Int {
    // n=5: i=1 (v=2, "!"), i=2 (continue), i=3 (v=6, "!"), i=4 (v=8, break) => "go!!" (len 4)
    let s = block_on(async_while_and_rc(5, "go"))
    // branch_v = 20, match_v = 15 (k=7 -> 14+1), expr_v = 4+6=10, fsum = 2+4+6=12 => 57
    let v1 = block_on(async_if_match_and_expr(Some(7), true))
    // early return path: k=-1 -> dk=-2 < 0 => -99
    let v2 = block_on(async_if_match_and_expr(Some(-1), false))
    // None path: branch_v=6, match_v=5, expr_v=10, fsum=12 => 33
    let v3 = block_on(async_if_match_and_expr(None, false))
    if s == "go!!" && v1 == 57 && v2 == -99 && v3 == 33 {
        420
    } else {
        -1
    }
}
"#;
    let prog = taut_syntax::parse(src).expect("parse step4 async cfg");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "step4 verify failed: {:?}", rep.diagnostics);

    {
        let _guard = PERCEUS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        taut_rt::perceus::reset_stats();
        let jit = taut_codegen::JitProgram::compile(&prog).expect("JIT compile step4");
        assert_eq!(jit.call_0("main").unwrap(), 420);
        let stats = taut_rt::perceus::snapshot_stats();
        assert_eq!(stats.live_objects, 0, "step4 JIT leaked Perceus objects: {:?}", stats);
        assert!(stats.async_suspends > 0, "expected async suspensions: {:?}", stats);
    }

    let pid = std::process::id();
    let bin = std::env::temp_dir().join(format!("taut_step4_async_{}", pid));
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    let (_, run) = compile_and_run_for_test(&prog, &bin, &opts).expect("AOT step4");
    let _ = fs::remove_file(&bin);
    let aot_out = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success() && aot_out.contains("main() => 420") && aot_out.contains("live_objects=0"),
        "AOT step4 mismatch: status={:?} stdout={} stderr={}",
        run.status,
        aot_out,
        String::from_utf8_lossy(&run.stderr)
    );
}


#[test]
fn step5_drop_raii_and_weak_cycle_breaking() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let root = manifest_dir.parent().unwrap().parent().unwrap();
    let src = r#"
import std.core as ops

record Resource {
    id Int,
    log AtomicInt,
}

impl ops.Drop for Resource {
    pub fn drop(inout self) {
        discard self.log.fetch_add(self.id, 0)
    }
}

record Guard[T] {
    val T,
    log AtomicInt,
}

impl[T] ops.Drop for Guard[T] {
    pub fn drop(inout self) {
        discard self.log.fetch_add(1000, 0)
    }
}

enum Handle {
    Open(Int, AtomicInt),
    Closed(AtomicInt),
}

impl ops.Drop for Handle {
    pub fn drop(inout self) {
        match self {
            Open(code, log) => {
                discard log.fetch_add(code, 0)
            }
            Closed(log) => {
                discard log.fetch_add(1, 0)
            }
        }
    }
}

record Node {
    id Int,
    dropped AtomicInt,
    children Mutex[List[Node]],
    parent Mutex[Option[Weak[Node]]],
}

impl ops.Drop for Node {
    pub fn drop(inout self) {
        discard self.dropped.fetch_add(self.id, 0)
    }
}

fn early_return_resource(log AtomicInt, trigger Bool) Int {
    let r = Resource { id = 7, log = log }
    if trigger {
        return r.id
    }
    0
}

fn run_cycle_test(dropped AtomicInt) Int {
    let root = Node {
        id = 100,
        dropped = dropped,
        children = Mutex.new([]),
        parent = Mutex.new(None),
    }
    let child = Node {
        id = 200,
        dropped = dropped,
        children = Mutex.new([]),
        parent = Mutex.new(Some(Weak.new(root))),
    }
    root.children.lock()
    root.children.set([child])
    root.children.unlock()

    // Verify child can upgrade Weak[Node] -> Some(root) while root is alive
    root.children.lock()
    let kids = root.children.get()
    root.children.unlock()
    var seen_parent = 0
    if len(kids) == 1 {
        let c0 = kids[0]
        c0.parent.lock()
        let opt_w = c0.parent.get()
        c0.parent.unlock()
        match opt_w {
            Some(w) => {
                if w.is_alive() {
                    match w.upgrade() {
                        Some(p) => { seen_parent = p.id }
                        None => {}
                    }
                }
            }
            None => {}
        }
    }
    seen_parent
}

pub fn main() Int {
    let log = AtomicInt.new(0)
    // 1. Scope exit + variable reassignment: 10 + 20 = 30
    {
        var r = Resource { id = 10, log = log }
        r = Resource { id = 20, log = log }
    }
    let after_basic = log.load(0)
    if after_basic != 30 { return -1 }

    // 2. Early return drops local Resource: +7 => 37
    let rv = early_return_resource(log, true)
    if rv != 7 || log.load(0) != 37 { return -2 }

    // 3. Nested containers List[Resource] + Option[Resource]: +3 + 4 + 5 = 49
    {
        let xs List[Resource] = [
            Resource { id = 3, log = log },
            Resource { id = 4, log = log },
        ]
        let opt Option[Resource] = Some(Resource { id = 5, log = log })
        if len(xs) != 2 || opt.is_none() { return -3 }
    }
    if log.load(0) != 49 { return -4 }

    // 4. Generic `impl[T] Drop for Guard[T]` (Int and Text instantiations): +2000 => 2049
    {
        let g1 Guard[Int] = Guard { val = 42, log = log }
        let g2 Guard[Text] = Guard { val = "hi", log = log }
        if g1.val != 42 || len(g2.val) != 2 { return -5 }
    }
    if log.load(0) != 2049 { return -6 }

    // 5. Enum `impl Drop for Handle`: +50 + 1 = 2100
    {
        let h1 = Handle.Open(50, log)
        let h2 = Handle.Closed(log)
        match h1 { Open(_, _) => {} Closed(_) => { return -7 } }
        match h2 { Closed(_) => {} Open(_, _) => { return -8 } }
    }
    if log.load(0) != 2100 { return -9 }

    // 6. Weak[Resource] liveness & upgrade before/after strong drop
    var saved Option[Weak[Resource]] = None
    {
        let target = Resource { id = 9, log = log }
        let w = Weak.new(target)
        if !w.is_alive() { return -10 }
        match w.upgrade() {
            Some(u) => { if u.id != 9 { return -11 } }
            None => { return -12 }
        }
        saved = Some(w)
    }
    // `target` dropped (+9 => 2109), weak reference must now be dead
    if log.load(0) != 2109 { return -13 }
    match saved {
        Some(w) => {
            if w.is_alive() { return -14 }
            match w.upgrade() {
                Some(_) => { return -15 }
                None => {}
            }
        }
        None => { return -16 }
    }

    // 7. Parent <-> Child graph with Weak[Node] breaks reference cycle & invokes Drop on both
    let node_drops = AtomicInt.new(0)
    let seen = run_cycle_test(node_drops)
    if seen != 100 { return -17 }
    if node_drops.load(0) != 300 { return -18 }

    555
}
"#;
    let tmp_file = root.join(format!("test_step5_drop_weak_{}.taut", std::process::id()));
    fs::write(&tmp_file, src).expect("write step5 source");
    let prog = taut_pkg::load_program_with_imports(&tmp_file)
        .expect("parse+load step5 drop/weak");
    let _ = fs::remove_file(&tmp_file);
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "step5 verify failed: {:?}", rep.diagnostics);

    {
        let _guard = PERCEUS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        taut_rt::perceus::reset_stats();
        let jit = taut_codegen::JitProgram::compile(&prog).expect("JIT compile step5");
        let jit_res = jit.call_0("main").expect("JIT call main step5");
        assert_eq!(jit_res, 555, "step5 JIT result mismatch");
        let stats = taut_rt::perceus::snapshot_stats();
        assert_eq!(stats.live_objects, 0, "step5 JIT leaked Perceus objects: {:?}", stats);
    }

    let pid = std::process::id();
    let bin = std::env::temp_dir().join(format!("taut_step5_drop_weak_{}", pid));
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    let (_, run) = compile_and_run_for_test(&prog, &bin, &opts).expect("AOT step5");
    let _ = fs::remove_file(&bin);
    let aot_out = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success() && aot_out.contains("main() => 555") && aot_out.contains("live_objects=0"),
        "AOT step5 mismatch: status={:?} stdout={} stderr={}",
        run.status,
        aot_out,
        String::from_utf8_lossy(&run.stderr)
    );
}


#[test]
fn step6_c_abi_byval_structs_and_callbacks() {
    // Part A: Real libc `qsort` with Taut callback `c_fn_ptr(cmp_i32)` on BOTH Cranelift JIT AND LLVM AOT -O2!
    let qsort_src = r#"
extern "C" fn qsort(base MutPtr[CVoid], nmemb UInt64, size UInt64, compar Ptr[CVoid])

fn cmp_i32(a Ptr[Int32], b Ptr[Int32]) Int32 {
    let va = unsafe { ptr_read(a) }
    let vb = unsafe { ptr_read(b) }
    if va < vb { return (-1).as!(Int32) }
    if va > vb { return 1.as(Int32) }
    0.as(Int32)
}

pub fn main() Int {
    var arr [Int32; 5] = [42.as(Int32), (-7).as!(Int32), 19.as(Int32), 3.as(Int32), 100.as(Int32)]
    unsafe {
        qsort(mut_ptr_of(arr), 5.as(UInt64), 4.as(UInt64), c_fn_ptr(cmp_i32))
    }
    if arr[0] == ((-7).as!(Int32)) && arr[1] == (3.as(Int32)) && arr[2] == (19.as(Int32)) && arr[3] == (42.as(Int32)) && arr[4] == (100.as(Int32)) {
        777
    } else {
        -1
    }
}
"#;
    let qprog = taut_syntax::parse(qsort_src).expect("parse step6 qsort");
    let qrep = taut_verify::check_program(&qprog);
    assert!(qrep.ok, "step6 qsort verify failed: {:?}", qrep.diagnostics);

    {
        let _guard = PERCEUS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        taut_rt::perceus::reset_stats();
        let jit = taut_codegen::JitProgram::compile(&qprog).expect("JIT compile step6 qsort");
        assert_eq!(jit.call_0("main").unwrap(), 777);
        let stats = taut_rt::perceus::snapshot_stats();
        assert_eq!(stats.live_objects, 0, "step6 JIT qsort leaked objects: {:?}", stats);
    }

    let pid = std::process::id();
    let qbin = std::env::temp_dir().join(format!("taut_step6_qsort_{}", pid));
    let mut qopts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    qopts.apply_verified_mir(&qrep.mir);
    let (_, qrun) = compile_and_run_for_test(&qprog, &qbin, &qopts).expect("AOT step6 qsort");
    let _ = fs::remove_file(&qbin);
    let qout = String::from_utf8_lossy(&qrun.stdout);
    assert!(
        qrun.status.success()
            && qout.contains("main() => 777")
            && (qout.contains("live_objects=0") || !qout.contains("Perceus/Async stats")),
        "AOT step6 qsort mismatch: status={:?} stdout={} stderr={}",
        qrun.status,
        qout,
        String::from_utf8_lossy(&qrun.stderr)
    );

    // Part B: Full C ABI by-value @ffi.repr(C) structs (8B int, 16B HFA, 16B int, 16B mixed, 32B sret/byval),
    // C->Taut callbacks taking/returning by-value structs, and @ffi.export by-value structs!
    let c_helper = r#"
#include <stdint.h>

typedef struct { int32_t x; int32_t y; } Vec2;
typedef struct { double x; double y; } Point2D;
typedef struct { int64_t a; int64_t b; } Pair64;
typedef struct { int32_t tag; double val; } Mixed;
typedef struct { int64_t a; int64_t b; int64_t c; int64_t d; } Big4;

extern Vec2 taut_export_vec2(Vec2 v);
extern Big4 taut_export_big4(Big4 b);

Vec2 c_add_vec2(Vec2 a, Vec2 b) {
    Vec2 r = { a.x + b.x, a.y + b.y };
    return r;
}

Point2D c_scale_point(Point2D p, double s) {
    Point2D r = { p.x * s, p.y * s };
    return r;
}

Pair64 c_swap_pair(Pair64 p) {
    Pair64 r = { p.b, p.a };
    return r;
}

Mixed c_bump_mixed(Mixed m, int32_t d) {
    Mixed r = { m.tag + d, m.val + (double)d };
    return r;
}

Big4 c_add_big4(Big4 a, Big4 b) {
    Big4 r = { a.a + b.a, a.b + b.b, a.c + b.c, a.d + b.d };
    return r;
}

int32_t c_apply_i32(int32_t x, int32_t (*cb)(int32_t)) {
    return cb(x) + cb(x + 1);
}

Vec2 c_map_vec2(Vec2 v, Vec2 (*cb)(Vec2)) {
    return cb(v);
}

Big4 c_map_big4(Big4 b, Big4 (*cb)(Big4)) {
    return cb(b);
}

int64_t c_call_taut_exports(void) {
    Vec2 v = { 10, 20 };
    Vec2 vr = taut_export_vec2(v);
    Big4 b = { 1, 2, 3, 4 };
    Big4 br = taut_export_big4(b);
    return (int64_t)vr.x + (int64_t)vr.y + br.a + br.b + br.c + br.d;
}
"#;
    let c_path = std::env::temp_dir().join(format!("taut_step6_cabi_{}.c", pid));
    fs::write(&c_path, c_helper).expect("write step6 C helper");

    let abi_src = r#"
import std.ffi
@ffi.repr(C)
record Vec2 { x Int32, y Int32 }

@ffi.repr(C)
record Point2D { x Float64, y Float64 }

@ffi.repr(C)
record Pair64 { a Int64, b Int64 }

@ffi.repr(C)
record Mixed { tag Int32, val Float64 }

@ffi.repr(C)
record Big4 { a Int64, b Int64, c Int64, d Int64 }

extern "C" fn c_add_vec2(a Vec2, b Vec2) Vec2
extern "C" fn c_scale_point(p Point2D, s Float64) Point2D
extern "C" fn c_swap_pair(p Pair64) Pair64
extern "C" fn c_bump_mixed(m Mixed, d Int32) Mixed
extern "C" fn c_add_big4(a Big4, b Big4) Big4
extern "C" fn c_apply_i32(x Int32, cb Ptr[CVoid]) Int32
extern "C" fn c_map_vec2(v Vec2, cb Ptr[CVoid]) Vec2
extern "C" fn c_map_big4(b Big4, cb Ptr[CVoid]) Big4
extern "C" fn c_call_taut_exports() Int64

fn cb_triple(x Int32) Int32 {
    x * (3.as(Int32))
}

fn cb_flip_vec2(v Vec2) Vec2 {
    Vec2 { x = v.y * (2.as(Int32)), y = v.x + (5.as(Int32)) }
}

fn cb_inc_big4(b Big4) Big4 {
    Big4 { a = b.a + 10, b = b.b + 20, c = b.c + 30, d = b.d + 40 }
}

@ffi.export("taut_export_vec2")
pub fn exp_vec2(v Vec2) Vec2 {
    Vec2 { x = v.x + (1.as(Int32)), y = v.y + (2.as(Int32)) }
}

@ffi.export("taut_export_big4")
pub fn exp_big4(b Big4) Big4 {
    Big4 { a = b.a * 10, b = b.b * 10, c = b.c * 10, d = b.d * 10 }
}

pub fn main() Int {
    let v = unsafe { c_add_vec2(Vec2 { x = 3.as(Int32), y = 4.as(Int32) }, Vec2 { x = 10.as(Int32), y = 20.as(Int32) }) }
    if v.x != (13.as(Int32)) || v.y != (24.as(Int32)) { return -1 }

    let pt = unsafe { c_scale_point(Point2D { x = 1.5, y = -2.25 }, 4.0) }
    if pt.x != 6.0 || pt.y != -9.0 { return -2 }

    let pr = unsafe { c_swap_pair(Pair64 { a = 111, b = 222 }) }
    if pr.a != 222 || pr.b != 111 { return -3 }

    let mx = unsafe { c_bump_mixed(Mixed { tag = 7.as(Int32), val = 2.5 }, 3.as(Int32)) }
    if mx.tag != (10.as(Int32)) || mx.val != 5.5 { return -4 }

    let bg = unsafe {
        c_add_big4(
            Big4 { a = 1, b = 2, c = 3, d = 4 },
            Big4 { a = 10, b = 20, c = 30, d = 40 },
        )
    }
    if bg.a != 11 || bg.b != 22 || bg.c != 33 || bg.d != 44 { return -5 }

    // Callbacks: scalar, 8B by-value struct, 32B sret/byval struct
    let r_cb = unsafe { c_apply_i32(4.as(Int32), c_fn_ptr(cb_triple)) }
    // 4*3 + 5*3 = 27
    if r_cb != (27.as(Int32)) { return -6 }

    let v_cb = unsafe { c_map_vec2(Vec2 { x = 7.as(Int32), y = 9.as(Int32) }, c_fn_ptr(cb_flip_vec2)) }
    if v_cb.x != (18.as(Int32)) || v_cb.y != (12.as(Int32)) { return -7 }

    let b_cb = unsafe { c_map_big4(Big4 { a = 1, b = 2, c = 3, d = 4 }, c_fn_ptr(cb_inc_big4)) }
    if b_cb.a != 11 || b_cb.b != 22 || b_cb.c != 33 || b_cb.d != 44 { return -8 }

    // C calling @ffi.export Taut functions with by-value Vec2 & Big4:
    // (11 + 22) + (10 + 20 + 30 + 40) = 133
    let exp_sum = unsafe { c_call_taut_exports() }
    if exp_sum != 133 { return -9 }

    666
}
"#;
    let aprog = taut_syntax::parse(abi_src).expect("parse step6 c abi");
    let arep = taut_verify::check_program(&aprog);
    assert!(arep.ok, "step6 c abi verify failed: {:?}", arep.diagnostics);

    let abin = std::env::temp_dir().join(format!("taut_step6_cabi_{}", pid));
    let mut aopts = BuildOptions {
        opt_level: "O2".into(),
        extra_c_sources: vec![c_path.clone()],
        ..Default::default()
    };
    aopts.apply_verified_mir(&arep.mir);
    let (_, arun) = compile_and_run_for_test(&aprog, &abin, &aopts).expect("AOT step6 c abi");
    let _ = fs::remove_file(&abin);
    let _ = fs::remove_file(&c_path);
    let aout = String::from_utf8_lossy(&arun.stdout);
    assert!(
        arun.status.success() && aout.contains("main() => 666") && aout.contains("live_objects=0"),
        "AOT step6 c abi mismatch: status={:?} stdout={} stderr={}",
        arun.status,
        aout,
        String::from_utf8_lossy(&arun.stderr)
    );
}

#[test]
fn c_call_ptr_native_indirect_jit_and_aot_parity() {
    let src = r#"
fn k0() Int { 11 }
fn k1(a Int) Int { a * 3 }
fn k2(a Int, b Int) Int { a + b }
fn k3(a Int, b Int, c Int) Int { a * 100 + b * 10 + c }
fn k4_ptr(p Ptr[Int32], mul Int, add Int, bias Int) Int {
    let v = unsafe { ptr_read(p).as!(Int) }
    v * mul + add + bias
}

pub fn main() Int {
    var x Int32 = 7.as(Int32)
    let p0 = c_fn_ptr(k0)
    let p1 = c_fn_ptr(k1).as!(Int)
    let p2 = c_fn_ptr(k2)
    let p3 = c_fn_ptr(k3).as!(Int)
    let p4 = c_fn_ptr(k4_ptr)
    let r0 = unsafe { c_call_ptr(p0) }
    let r1 = unsafe { c_call_ptr(p1, 14) }
    let r2 = unsafe { c_call_ptr(p2, 19, 23) }
    let r3 = unsafe { c_call_ptr(p3, 1, 2, 3) }
    let r4 = unsafe { c_call_ptr(p4, ptr_of(x), 5, 4, 1) }
    r0 + r1 + r2 + r3 + r4
}
"#;
    let expected = 11 + 42 + 42 + 123 + 40;
    let prog = taut_syntax::parse(src).expect("parse c_call_ptr");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "c_call_ptr verify failed: {:?}", rep.diagnostics);

    {
        let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_rt::perceus::reset_stats();
        let jit = taut_codegen::JitProgram::compile(&prog).expect("JIT compile c_call_ptr");
        assert_eq!(jit.call_0("main").unwrap(), expected);
        let stats = taut_rt::perceus::snapshot_stats();
        assert_eq!(stats.live_objects, 0, "JIT c_call_ptr leaked: {:?}", stats);
    }

    let pid = std::process::id();
    let bin = std::env::temp_dir().join(format!("taut_c_call_ptr_{}", pid));
    let mut opts = BuildOptions { opt_level: "O2".into(), ..Default::default() };
    opts.apply_verified_mir(&rep.mir);
    let (_, run) = compile_and_run_for_test(&prog, &bin, &opts).expect("AOT c_call_ptr");
    let _ = fs::remove_file(&bin);
    let out = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success()
            && out.contains(&format!("main() => {}", expected))
            && (!out.contains("live_objects=") || out.contains("live_objects=0")),
        "AOT c_call_ptr mismatch: status={:?} stdout={} stderr={}",
        run.status, out, String::from_utf8_lossy(&run.stderr)
    );

    #[cfg(not(windows))]
    {
        #[repr(C)]
        struct TestPair { r0: i64, r1: i64 }
        extern "C" fn rust_add_sub_pair(a: i64, b: i64) -> TestPair {
            TestPair { r0: a + b, r1: a - b }
        }
        let fp_addr = rust_add_sub_pair as *const () as usize as i64;
        let jit_psrc = format!(
            "pub fn main() Int {{\n    let (s, d) = unsafe {{ c_call_ptr_pair({}, 50, 8) }}\n    s * 100 + d\n}}\n",
            fp_addr
        );
        let jit_pprog = taut_syntax::parse(&jit_psrc).expect("parse jit pair");
        let jit_prep = taut_verify::check_program(&jit_pprog);
        assert!(jit_prep.ok, "jit pair verify failed: {:?}", jit_prep.diagnostics);
        {
            let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
            taut_rt::perceus::reset_stats();
            let jit = taut_codegen::JitProgram::compile(&jit_pprog).expect("JIT compile pair");
            assert_eq!(jit.call_0("main").unwrap(), 5842);
            let stats = taut_rt::perceus::snapshot_stats();
            assert_eq!(stats.live_objects, 0, "JIT c_call_ptr_pair leaked: {:?}", stats);
        }

        let c_pair = r#"
#include <stdint.h>
typedef struct { int64_t r0; int64_t r1; } kova_pair_t;
static kova_pair_t add_sub_pair(int64_t a, int64_t b) {
    kova_pair_t p; p.r0 = a + b; p.r1 = a - b; return p;
}
int64_t get_pair_fn_ptr(void) { return (int64_t)(uintptr_t)&add_sub_pair; }
"#;
        let c_path = std::env::temp_dir().join(format!("taut_c_call_ptr_pair_{}.c", pid));
        fs::write(&c_path, c_pair).unwrap();
        let psrc = r#"
extern "C" fn get_pair_fn_ptr() Int
pub fn main() Int {
    let fp = unsafe { get_pair_fn_ptr() }
    let (s, d) = unsafe { c_call_ptr_pair(fp, 50, 8) }
    s * 100 + d
}
"#;
        let pprog = taut_syntax::parse(psrc).expect("parse c_call_ptr_pair");
        let prep = taut_verify::check_program(&pprog);
        assert!(prep.ok, "c_call_ptr_pair verify failed: {:?}", prep.diagnostics);
        let pbin = std::env::temp_dir().join(format!("taut_c_call_ptr_pair_{}", pid));
        let mut popts = BuildOptions {
            opt_level: "O2".into(),
            extra_c_sources: vec![c_path.clone()],
            ..Default::default()
        };
        popts.apply_verified_mir(&prep.mir);
        let (_, prun) = compile_and_run_for_test(&pprog, &pbin, &popts).expect("AOT pair");
        let _ = fs::remove_file(&pbin);
        let _ = fs::remove_file(&c_path);
        let pout = String::from_utf8_lossy(&prun.stdout);
        assert!(
            prun.status.success() && pout.contains("main() => 5842") && pout.contains("live_objects=0"),
            "AOT c_call_ptr_pair mismatch: status={:?} stdout={} stderr={}",
            prun.status, pout, String::from_utf8_lossy(&prun.stderr)
        );
    }
}


#[test]
fn step7_incremental_package_build_cache() {
    let pid = std::process::id();
    let ws = std::env::temp_dir().join(format!("taut_step7_inc_ws_{}", pid));
    let _ = fs::remove_dir_all(&ws);
    let math_dir = ws.join("pkg_math");
    let app_dir = ws.join("app_main");
    let cache_dir = ws.join("cache");
    fs::create_dir_all(&math_dir).unwrap();
    fs::create_dir_all(&app_dir).unwrap();

    fs::write(
        math_dir.join("taut.toml"),
        "[package]\nname = \"pkg_math\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        math_dir.join("math.taut"),
        "pub pure fn triple_plus(x Int) Int {\n    x * 3 + 12\n}\n",
    )
    .unwrap();

    fs::write(
        app_dir.join("taut.toml"),
        "[package]\nname = \"app_main\"\nversion = \"0.1.0\"\n\n[dependencies.pkg_math]\npath = \"../pkg_math\"\n",
    )
    .unwrap();
    fs::write(
        app_dir.join("main.taut"),
        "import pkg_math\n\npub fn main() Int {\n    pkg_math.triple_plus(10)\n}\n",
    )
    .unwrap();

    let bin = ws.join("app_bin");
    let cache_disabled = std::env::var("TAUT_NO_CACHE").is_ok_and(|v| v == "1")
        || std::env::var("TAUT_NO_DISK_CACHE").is_ok_and(|v| v == "1");

    // Helper to load, verify, build, and run
    let build_and_run = |expected_val: i64| -> BuildArtifact {
        let prog = taut_pkg::load_package(&app_dir.join("main.taut"), taut_pkg::LoadMode::Production)
            .expect("load multi-pkg workspace");
        let rep = taut_verify::check_program(&prog);
        assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);
        let mut opts = BuildOptions {
            opt_level: "O2".into(),
            build_cache_dir: Some(cache_dir.clone()),
            ..Default::default()
        };
        opts.apply_verified_mir(&rep.mir);
        let art = compile_with_options(&prog, &bin, &opts).expect("AOT incremental compile");
        let run = Command::new(&bin).output().expect("run incremental binary");
        let stdout = String::from_utf8_lossy(&run.stdout);
        assert!(
            run.status.success()
                && stdout.contains(&format!("main() => {}", expected_val)),
            "unexpected run output (expected {}): status={:?} stdout={} stderr={}",
            expected_val,
            run.status,
            stdout,
            String::from_utf8_lossy(&run.stderr)
        );
        art
    };

    // 1. Cold build: compiles pkg_math unit + app_main unit + runtime (>= 3 compiled, 0 cached)
    let a1 = build_and_run(42);
    if !cache_disabled {
        assert_eq!(a1.cached_objects, 0, "cold build should have 0 cache hits: {:?}", a1);
        assert!(a1.compiled_objects >= 3, "expected >= 3 units compiled (2 pkgs + rt): {:?}", a1);
    }

    // 2. Unchanged rebuild: 100% cache hit (0 compiled!)
    let a2 = build_and_run(42);
    if !cache_disabled {
        assert_eq!(a2.compiled_objects, 0, "unchanged rebuild should compile 0 objects: {:?}", a2);
        assert!(a2.cached_objects >= 3, "unchanged rebuild should hit >= 3 objects: {:?}", a2);
    }

    // 3. Edit ONLY app_main/main.taut (do NOT touch pkg_math): pkg_math + rt HIT cache, ONLY app_main recompiles!
    fs::write(
        app_dir.join("main.taut"),
        "import pkg_math\n\npub fn main() Int {\n    pkg_math.triple_plus(29)\n}\n",
    )
    .unwrap();
    let a3 = build_and_run(99);
    if !cache_disabled {
        assert_eq!(a3.compiled_objects, 1, "editing only app_main should recompile exactly 1 unit: {:?}", a3);
        assert!(a3.cached_objects >= 2, "pkg_math + rt should remain cached: {:?}", a3);
    }

    // 4. Edit pkg_math/math.taut: pkg_math invalidates cleanly and produces updated result!
    fs::write(
        math_dir.join("math.taut"),
        "pub pure fn triple_plus(x Int) Int {\n    x * 4 + 1\n}\n",
    )
    .unwrap();
    let a4 = build_and_run(117);
    if !cache_disabled {
        assert!(a4.compiled_objects >= 1, "editing pkg_math must invalidate and recompile: {:?}", a4);
    }

    let _ = fs::remove_dir_all(&ws);
}


#[test]
fn stdlib_raii_drop_handles_auto_close_and_byte_io_zero_leaks() {
    let tmp_dir = std::env::temp_dir().join(format!(
        "taut_raii_stdlib_test_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    std::fs::create_dir_all(&tmp_dir).unwrap();
    let test_file = tmp_dir.join("raii_drop.bin");
    let test_file_str = test_file.to_string_lossy().replace('\\', "/");

    let src = format!(
        r#"import std.core as ops
import std.os.fs
import std.os.net
import std.net.reactor

fn generic_write[W ops.ByteWriter](w W, data Bytes) Int {{
    w.write_bytes(data)
}}

fn generic_read[R ops.ByteReader](r R, max_bytes Int) Bytes {{
    r.read_bytes(max_bytes)
}}

record DropWitness {{
    flag AtomicInt
}}

impl ops.Drop for DropWitness {{
    fn drop(inout self) {{
        self.flag.store(0, 3)
    }}
}}

fn trigger_local_drop() AtomicInt {{
    let st = AtomicInt.new(1)
    let w = DropWitness {{ flag = st }}
    // Scope exit MUST run DropWitness.drop and flip `st` to 0
    if w.flag.load(2) != 1 {{
        return AtomicInt.new(-1)
    }}
    st
}}

fn open_and_auto_drop_file(path Text) Bool {{
    match fs.File.open(path, "wb") {{
        Ok(f) => {{
            let was_open = f.is_open()
            let written = generic_write(f, "RAII_OK".to_bytes())
            // Deliberately do NOT call f.close(): Drop must flush & close automatically!
            was_open && written == 7
        }}
        Err(_) => false
    }}
}}

fn open_and_auto_drop_sockets() (Int, Int, Bool) {{
    let tcp_fd = match net.tcp_listen("127.0.0.1:0") {{
        Ok(l) => match l.socket_fd() {{
            Some(s) => if l.is_open() && l.local_port() > 0 {{ s.raw() }} else {{ -1 }}
            None => -1
        }}
        Err(_) => -1
    }}
    let udp_fd = match net.udp_bind("127.0.0.1:0") {{
        Ok(u) => match u.socket_fd() {{
            Some(s) => if u.is_open() && u.local_port() > 0 {{ s.raw() }} else {{ -1 }}
            None => -1
        }}
        Err(_) => -1
    }}
    let rx_ok = match reactor.reactor_open() {{
        Ok(r) => r.is_open() && r.handle().is_valid()
        Err(_) => false
    }}
    (tcp_fd, udp_fd, rx_ok)
}}

pub fn main() Int {{
    let witness_state = trigger_local_drop()
    if witness_state.load(2) != 0 {{
        return -1
    }}

    let path = "{path}"
    if !open_and_auto_drop_file(path) {{
        return -1
    }}

    // Read back via ByteReader + explicit idempotent close (followed by Drop at scope exit)
    let read_ok = match fs.File.open(path, "rb") {{
        Ok(rf) => {{
            if !rf.is_open() {{ return -2 }}
            let got = generic_read(rf, 32)
            let c1 = rf.close()
            let c2 = rf.close() // idempotent double-close must return false and not crash!
            if !c1 || c2 || rf.is_open() {{ return -3 }}
            if got.to_text() == "RAII_OK" {{ 1 }} else {{ 0 }}
        }}
        Err(_) => 0
    }}
    if read_ok != 1 {{
        return -4
    }}

    let (tcp_fd, udp_fd, rx_ok) = open_and_auto_drop_sockets()
    if tcp_fd < 0 || net.raw_tcp_local_port(tcp_fd) >= 0 {{ return -5 }}
    if udp_fd < 0 || net.raw_tcp_local_port(udp_fd) >= 0 {{ return -6 }}
    if !rx_ok {{ return -7 }}
    match reactor.reactor_open() {{
        Ok(r2) => {{
            if !r2.is_open() {{ return -8 }}
            r2.close()
            if r2.is_open() {{ return -9 }}
        }}
        Err(_) => {{ return -10 }}
    }}

    if !fs.remove_file(path) {{ return -11 }}
    0
}}
"#,
        path = test_file_str
    );

    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().parent().unwrap();
    let main_path = root.join(format!("test_raii_stdlib_{}.taut", std::process::id()));
    std::fs::write(&main_path, &src).unwrap();
    let prog = taut_pkg::load_program_with_imports(&main_path)
        .expect("load_program_with_imports failed");
    let _ = std::fs::remove_file(&main_path);
    let report = taut_verify::check_program(&prog);
    assert!(
        report.ok,
        "verifier failed: {:?}",
        report.diagnostics
    );

    // 1. Cranelift JIT verification (zero leaks)
    {
        let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_rt::perceus::reset_stats();
        let jit = taut_codegen::JitProgram::compile(&prog).expect("JIT failed");
        let jit_res = jit.call_0("main").expect("JIT call main failed");
        assert_eq!(jit_res, 0, "JIT unexpected result");
        let stats = taut_rt::perceus::snapshot_stats();
        assert_eq!(stats.live_objects, 0, "JIT leaked objects: {:?}", stats);
    }

    // 2. LLVM AOT -O2 verification (zero leaks)
    let bin = tmp_dir.join("raii_stdlib_bin");
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    opts.apply_verified_mir(&report.mir);
    let _art = compile_with_options(&prog, &bin, &opts).expect("AOT build failed");
    let run = Command::new(&bin)
        .env("TAUT_PRINT_STATS", "1")
        .output()
        .expect("AOT run failed");
    let aot_out = String::from_utf8_lossy(&run.stdout);
    let aot_err = String::from_utf8_lossy(&run.stderr);
    assert!(
        run.status.success() && (aot_out.contains("live_objects=0") || aot_err.contains("live_objects=0")),
        "AOT failed: status={:?} stdout={} stderr={}",
        run.status,
        aot_out,
        aot_err
    );

    let _ = std::fs::remove_dir_all(&tmp_dir);
}


