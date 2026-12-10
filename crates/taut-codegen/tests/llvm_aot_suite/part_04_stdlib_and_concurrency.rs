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
    let y = await yield_val(x)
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
        let v = await async_double(i)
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
        await async_double(10)
    } else {
        await async_double(3)
    }
    // 2. `await` inside `match` arm + early return
    let match_v = match opt {
        Some(k) => {
            let dk = await async_double(k)
            if dk < 0 {
                return -99
            }
            dk + 1
        }
        None => await yield_val(5)
    }
    // 3. Multiple `await`s inside one expression
    let expr_v = (await async_double(2)) + (await async_double(3))
    // 4. `await` inside `for` loop
    var fsum = 0
    let xs List[Int] = [1, 2, 3]
    for item in xs {
        fsum += await async_double(item)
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
    if va < vb { return -1 as Int32 }
    if va > vb { return 1 as Int32 }
    0 as Int32
}

pub fn main() Int {
    var arr [Int32; 5] = [42 as Int32, -7 as Int32, 19 as Int32, 3 as Int32, 100 as Int32]
    unsafe {
        qsort(mut_ptr_of(arr), 5 as UInt64, 4 as UInt64, c_fn_ptr(cmp_i32))
    }
    if arr[0] == (-7 as Int32) && arr[1] == (3 as Int32) && arr[2] == (19 as Int32) && arr[3] == (42 as Int32) && arr[4] == (100 as Int32) {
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
        qrun.status.success() && qout.contains("main() => 777") && qout.contains("live_objects=0"),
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
    x * (3 as Int32)
}

fn cb_flip_vec2(v Vec2) Vec2 {
    Vec2 { x = v.y * (2 as Int32), y = v.x + (5 as Int32) }
}

fn cb_inc_big4(b Big4) Big4 {
    Big4 { a = b.a + 10, b = b.b + 20, c = b.c + 30, d = b.d + 40 }
}

@ffi.export("taut_export_vec2")
pub fn exp_vec2(v Vec2) Vec2 {
    Vec2 { x = v.x + (1 as Int32), y = v.y + (2 as Int32) }
}

@ffi.export("taut_export_big4")
pub fn exp_big4(b Big4) Big4 {
    Big4 { a = b.a * 10, b = b.b * 10, c = b.c * 10, d = b.d * 10 }
}

pub fn main() Int {
    let v = unsafe { c_add_vec2(Vec2 { x = 3 as Int32, y = 4 as Int32 }, Vec2 { x = 10 as Int32, y = 20 as Int32 }) }
    if v.x != (13 as Int32) || v.y != (24 as Int32) { return -1 }

    let pt = unsafe { c_scale_point(Point2D { x = 1.5, y = -2.25 }, 4.0) }
    if pt.x != 6.0 || pt.y != -9.0 { return -2 }

    let pr = unsafe { c_swap_pair(Pair64 { a = 111, b = 222 }) }
    if pr.a != 222 || pr.b != 111 { return -3 }

    let mx = unsafe { c_bump_mixed(Mixed { tag = 7 as Int32, val = 2.5 }, 3 as Int32) }
    if mx.tag != (10 as Int32) || mx.val != 5.5 { return -4 }

    let bg = unsafe {
        c_add_big4(
            Big4 { a = 1, b = 2, c = 3, d = 4 },
            Big4 { a = 10, b = 20, c = 30, d = 40 },
        )
    }
    if bg.a != 11 || bg.b != 22 || bg.c != 33 || bg.d != 44 { return -5 }

    // Callbacks: scalar, 8B by-value struct, 32B sret/byval struct
    let r_cb = unsafe { c_apply_i32(4 as Int32, c_fn_ptr(cb_triple)) }
    // 4*3 + 5*3 = 27
    if r_cb != (27 as Int32) { return -6 }

    let v_cb = unsafe { c_map_vec2(Vec2 { x = 7 as Int32, y = 9 as Int32 }, c_fn_ptr(cb_flip_vec2)) }
    if v_cb.x != (18 as Int32) || v_cb.y != (12 as Int32) { return -7 }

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
    let v = unsafe { ptr_read(p) as Int }
    v * mul + add + bias
}

pub fn main() Int {
    var x Int32 = 7 as Int32
    let p0 = c_fn_ptr(k0)
    let p1 = c_fn_ptr(k1) as Int
    let p2 = c_fn_ptr(k2)
    let p3 = c_fn_ptr(k3) as Int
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

fn open_and_auto_drop_file(path Text) AtomicInt {{
    match fs.File.open(path, "wb") {{
        Ok(f) => {{
            let st = f.open_state
            discard generic_write(f, "RAII_OK".to_bytes())
            // Deliberately do NOT call f.close(): Drop must flush & close automatically!
            st
        }}
        Err(_) => AtomicInt.new(-1)
    }}
}}

fn open_and_auto_drop_sockets() (AtomicInt, AtomicInt, AtomicInt) {{
    let st_tcp = match net.tcp_listen("127.0.0.1:0") {{
        Ok(l) => l.open_state
        Err(_) => AtomicInt.new(-1)
    }}
    let st_udp = match net.udp_bind("127.0.0.1:0") {{
        Ok(u) => u.open_state
        Err(_) => AtomicInt.new(-1)
    }}
    let st_rx = match reactor.reactor_open() {{
        Ok(r) => r.open_state
        Err(_) => AtomicInt.new(-1)
    }}
    (st_tcp, st_udp, st_rx)
}}

pub fn main() Int {{
    let path = "{path}"
    let file_state = open_and_auto_drop_file(path)
    // Auto-drop MUST have flipped open_state to 0
    if file_state.load(2) != 0 {{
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

    let (st_tcp, st_udp, st_rx) = open_and_auto_drop_sockets()
    if st_tcp.load(2) != 0 {{ return -5 }}
    if st_udp.load(2) != 0 {{ return -6 }}
    if st_rx.load(2) != 0 {{ return -7 }}

    discard fs.remove_file(path)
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


#[test]
fn multi_task_reactor_async_executor_join_select_timeout_tcp_zero_leaks() {
    let src = r#"import std.text
import std.os.net
import std.net.async_net
import std.time

async fn slow_worker_with_rc(label Text, ms Int) Text {
    let tag = "slow:" ++ label
    discard await async_net.async_sleep_ms(ms)
    tag
}

async fn fast_label(name Text) Text {
    discard await async_net.async_sleep_ms(10)
    "fast:" ++ name
}

async fn cancellable_counter(tok async_net.CancelToken) Int {
    var ticks = 0
    while !tok.is_cancelled() && ticks < 100 {
        discard await yield_val(0)
        ticks += 1
        if ticks == 5 {
            tok.cancel()
        }
    }
    ticks
}

async fn async_echo_server_task(listen_fd Int) Int {
    let cfd = await async_net.async_accept_nb(listen_fd, 2000)
    if cfd < 0 { return -1 }
    let req = await async_net.async_tcp_read(cfd, 64, 2000)
    let n = await async_net.async_tcp_write(cfd, req, 2000)
    net.raw_close(cfd)
    n
}

async fn async_echo_client_task(port Int) Int {
    discard await async_net.async_sleep_ms(10)
    let fd = net.raw_tcp_connect(f"127.0.0.1:{text.from_int(port)}")
    if fd < 0 { return -2 }
    discard await async_net.async_tcp_write(fd, "ASYNC_REACTOR_OK".to_bytes(), 2000)
    let resp = await async_net.async_tcp_read(fd, 64, 2000)
    net.raw_close(fd)
    if resp.to_text() == "ASYNC_REACTOR_OK" { resp.len() } else { -3 }
}

pub fn main() Int {
    let exec = match async_net.AsyncExecutor.new() {
        Ok(e) => e
        Err(_) => { return -10 }
    }

    // 1. Concurrent TCP echo server + client + non-blocking timers on ONE AsyncExecutor!
    let listener = match net.tcp_listen("127.0.0.1:0") {
        Ok(l) => l
        Err(_) => { return -11 }
    }
    let port = listener.local_port()
    let tok = async_net.CancelToken.new()
    let results = exec.run_all([
        async_task(async_echo_server_task(listener.fd)),
        async_task(async_echo_client_task(port)),
        async_task(async_net.async_sleep_ms(15)),
        async_task(cancellable_counter(tok)),
    ])
    if len(results) != 4 { return -12 }
    if results[0] != 16 || results[1] != 16 || results[2] != 15 || results[3] != 5 {
        return -13
    }

    // 2. Heterogeneous join2[Text, Int] (RC + scalar!)
    let (lbl, ms) = exec.join2(
        async_task(fast_label("taut")),
        async_task(async_net.async_sleep_ms(12)),
    )
    if lbl != "fast:taut" || ms != 12 {
        return -14
    }

    // 3. with_timeout cancels & deterministically drops slow future + RC locals + child timer!
    let t0 = time.monotonic_ms()
    let timed = exec.with_timeout(async_task(slow_worker_with_rc("never", 5000)), 20)
    let elapsed = time.monotonic_ms() - t0
    match timed {
        Some(_) => { return -15 }
        None => {}
    }
    if elapsed >= 2500 {
        return -16
    }

    // 4. select2 where fast Text future wins over slow Int timer
    match exec.select2(async_task(fast_label("win")), async_task(async_net.async_sleep_ms(5000))) {
        Ok(s) => {
            if s != "fast:win" { return -17 }
        }
        Err(_) => { return -18 }
    }

    0
}
"#;
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().parent().unwrap();
    let main_path = root.join(format!("test_async_exec_{}.taut", std::process::id()));
    std::fs::write(&main_path, src).unwrap();
    let prog = taut_pkg::load_program_with_imports(&main_path)
        .expect("load async executor test");
    let _ = std::fs::remove_file(&main_path);
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "async executor verify failed: {:?}", rep.diagnostics);

    // 1. Cranelift JIT verification (zero leaks including cancelled slow futures!)
    {
        let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_rt::perceus::reset_stats();
        let jit = taut_codegen::JitProgram::compile(&prog).expect("JIT async executor");
        let r = jit.call_0("main").expect("JIT call main async executor");
        assert_eq!(r, 0, "JIT async executor returned error code {}", r);
        let stats = taut_rt::perceus::snapshot_stats();
        assert_eq!(stats.live_objects, 0, "JIT async executor leaked objects: {:?}", stats);
    }

    // 2. LLVM AOT -O2 verification (zero leaks!)
    let bin = std::env::temp_dir().join(format!("taut_async_exec_{}", std::process::id()));
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    let _art = compile_with_options(&prog, &bin, &opts).expect("AOT async executor compile");
    let run = Command::new(&bin)
        .env("TAUT_PRINT_STATS", "1")
        .output()
        .expect("AOT async executor run");
    let _ = fs::remove_file(&bin);
    let aot_out = String::from_utf8_lossy(&run.stdout);
    let aot_err = String::from_utf8_lossy(&run.stderr);
    assert!(
        run.status.success() && (aot_out.contains("live_objects=0") || aot_err.contains("live_objects=0")),
        "AOT async executor failed: status={:?} stdout={} stderr={}",
        run.status,
        aot_out,
        aot_err
    );
}


#[test]
fn step4_jit_repr_c_byval_structs_and_debug_multi_unit_cache() {
    // Part A: Real `clang -shared` C library with by-value HFA (`Vec2`), 16B (`Pair16`), and >16B (`Big32` sret/indirect)
    // invoked directly from Cranelift JIT via `@ffi.link("<dylib>") extern "C"` (`live_objects == 0`)!
    let ws = std::env::temp_dir().join(format!(
        "taut_step4_jit_ffi_dbg_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&ws);
    fs::create_dir_all(&ws).unwrap();

    let c_src = r#"
#include <stdint.h>

typedef struct { float x; float y; } Vec2;
typedef struct { int64_t a; int32_t b; int32_t c; } Pair16;
typedef struct { int64_t a; int64_t b; int64_t c; int64_t d; } Big32;

Vec2 c_jit_add_vec2(Vec2 u, Vec2 v) {
    Vec2 r = { u.x + v.x, u.y + v.y };
    return r;
}

Pair16 c_jit_mix_pair16(Pair16 p, int32_t k) {
    Pair16 r = { p.a + k, p.b * 2, p.c + p.b };
    return r;
}

Big32 c_jit_shift_big32(Big32 x, int64_t delta) {
    Big32 r = { x.a + delta, x.b + delta * 2, x.c + delta * 3, x.d + delta * 4 };
    return r;
}
"#;
    let c_file = ws.join("ffi_jit_test.c");
    let dylib_ext = if cfg!(target_os = "macos") { "dylib" } else { "so" };
    let dylib_path = ws.join(format!("libffi_jit_test.{}", dylib_ext));
    fs::write(&c_file, c_src).unwrap();
    let cc = Command::new("clang")
        .args(["-shared", "-fPIC", "-O2", c_file.to_str().unwrap(), "-o", dylib_path.to_str().unwrap()])
        .output()
        .expect("clang -shared");
    assert!(
        cc.status.success(),
        "clang -shared failed: {}",
        String::from_utf8_lossy(&cc.stderr)
    );

    let tn_src = format!(
        r#"import std.ffi
@ffi.repr(C)
pub record Vec2 {{
    x Float32
    y Float32
}}

@ffi.repr(C)
pub record Pair16 {{
    a Int64
    b Int32
    c Int32
}}

@ffi.repr(C)
pub record Big32 {{
    a Int64
    b Int64
    c Int64
    d Int64
}}

@ffi.link("{dylib}")
extern "C" {{
    fn c_jit_add_vec2(u Vec2, v Vec2) Vec2
    fn c_jit_mix_pair16(p Pair16, k Int32) Pair16
    fn c_jit_shift_big32(x Big32, delta Int64) Big32
}}

pub fn main() Int {{
    let v = unsafe {{
        c_jit_add_vec2(Vec2 {{ x = 1.5 as Float32, y = 2.25 as Float32 }}, Vec2 {{ x = 2.5 as Float32, y = 3.75 as Float32 }})
    }}
    let vx = (v.x as Float64) as Int
    let vy = (v.y as Float64) as Int
    if vx != 4 || vy != 6 {{ return -1 }}

    let p = unsafe {{
        c_jit_mix_pair16(Pair16 {{ a = 100 as Int64, b = 7 as Int32, c = 3 as Int32 }}, 5 as Int32)
    }}
    if (p.a as Int) != 105 || (p.b as Int) != 14 || (p.c as Int) != 10 {{ return -2 }}

    let b = unsafe {{
        c_jit_shift_big32(Big32 {{ a = 1 as Int64, b = 2 as Int64, c = 3 as Int64, d = 4 as Int64 }}, 10 as Int64)
    }}
    let sum = (b.a as Int) + (b.b as Int) + (b.c as Int) + (b.d as Int)
    if sum != 110 {{ return -3 }}
    vx * 100 + vy * 10 + (p.b as Int) + sum
}}
"#,
        dylib = dylib_path.to_string_lossy().replace('\\', "/")
    );

    let prog = taut_syntax::parse(&tn_src).expect("parse JIT repr(C) test");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "JIT repr(C) verify failed: {:?}", rep.diagnostics);
    {
        let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_rt::perceus::reset_stats();
        let jit = taut_codegen::JitProgram::compile(&prog).expect("JIT compile repr(C) FFI");
        let r = jit.call_0("main").expect("JIT call main repr(C) FFI");
        // 4*100 + 6*10 + 14 + 110 = 584
        assert_eq!(r, 584, "JIT by-value @ffi.repr(C) struct FFI mismatch");
        let stats = taut_rt::perceus::snapshot_stats();
        assert_eq!(stats.live_objects, 0, "JIT repr(C) FFI leaked objects: {:?}", stats);
    }

    // Part B: `-g` debug info builds MUST split by package & hit incremental `.o` cache on unchanged packages!
    let cache_disabled = std::env::var("TAUT_NO_CACHE").is_ok_and(|v| v == "1")
        || std::env::var("TAUT_NO_DISK_CACHE").is_ok_and(|v| v == "1");
    let dbg_ws = ws.join("dbg_multi");
    let lib_dir = dbg_ws.join("pkg_lib");
    let app_dir = dbg_ws.join("pkg_app");
    let cache_dir = dbg_ws.join("obj_cache");
    fs::create_dir_all(&lib_dir).unwrap();
    fs::create_dir_all(&app_dir).unwrap();
    fs::write(lib_dir.join("taut.toml"), "[package]\nname = \"pkg_lib\"\nversion = \"0.1.0\"\n").unwrap();
    fs::write(lib_dir.join("lib.taut"), "pub pure fn sq(x Int) Int { x * x }\n").unwrap();
    fs::write(app_dir.join("taut.toml"), "[package]\nname = \"pkg_app\"\nversion = \"0.1.0\"\n\n[dependencies.pkg_lib]\npath = \"../pkg_lib\"\n").unwrap();
    fs::write(app_dir.join("main.taut"), "import pkg_lib\n\npub fn main() Int { pkg_lib.sq(7) }\n").unwrap();

    let bin = dbg_ws.join("dbg_app");
    let run_dbg = |expected: i64| -> BuildArtifact {
        let p = taut_pkg::load_package(&app_dir.join("main.taut"), taut_pkg::LoadMode::Production).unwrap();
        let r = taut_verify::check_program(&p);
        assert!(r.ok, "dbg verify failed: {:?}", r.diagnostics);
        let mut opts = BuildOptions {
            opt_level: "O0".into(),
            debug_info: true,
            build_cache_dir: Some(cache_dir.clone()),
            ..Default::default()
        };
        opts.apply_verified_mir(&r.mir);
        let art = compile_with_options(&p, &bin, &opts).expect("AOT -g multi-unit compile");
        let run = Command::new(&bin).output().expect("run -g binary");
        let out = String::from_utf8_lossy(&run.stdout);
        assert!(
            run.status.success() && out.contains(&format!("main() => {}", expected)),
            "-g binary output mismatch: status={:?} stdout={} stderr={}",
            run.status,
            out,
            String::from_utf8_lossy(&run.stderr)
        );
        art
    };

    let d1 = run_dbg(49);
    if !cache_disabled {
        assert_eq!(d1.cached_objects, 0);
        assert!(d1.compiled_objects >= 3, "expected >=3 units with -g: {:?}", d1);
    }
    // Edit ONLY pkg_app/main.taut: pkg_lib + runtime MUST hit `-g` `.o` cache!
    fs::write(app_dir.join("main.taut"), "import pkg_lib\n\npub fn main() Int { pkg_lib.sq(9) }\n").unwrap();
    let d2 = run_dbg(81);
    if !cache_disabled {
        assert_eq!(d2.compiled_objects, 1, "-g edit of pkg_app must recompile ONLY 1 unit: {:?}", d2);
        assert!(d2.cached_objects >= 2, "-g pkg_lib + rt must remain cached: {:?}", d2);
    }

    let _ = fs::remove_dir_all(&ws);
}


#[test]
fn step5_parallel_build_size_optimization_and_cache_gc() {
    let ws = std::env::temp_dir().join(format!(
        "taut_step5_size_gc_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&ws);
    let pa = ws.join("pkg_a");
    let pb = ws.join("pkg_b");
    let app = ws.join("pkg_app");
    let cache_dir = ws.join("obj_cache");
    for d in [&pa, &pb, &app] {
        fs::create_dir_all(d).unwrap();
    }
    fs::write(pa.join("taut.toml"), "[package]\nname = \"pkg_a\"\nversion = \"0.1.0\"\n").unwrap();
    fs::write(pa.join("a.taut"), "pub pure fn f_a(x Int) Int { x * 3 + 1 }\npub pure fn dead_a(x Int) Int { x * 999 }\n").unwrap();
    fs::write(pb.join("taut.toml"), "[package]\nname = \"pkg_b\"\nversion = \"0.1.0\"\n").unwrap();
    fs::write(pb.join("b.taut"), "pub pure fn f_b(x Int) Int { x + 20 }\npub pure fn dead_b(x Int) Int { x * 888 }\n").unwrap();
    fs::write(
        app.join("taut.toml"),
        "[package]\nname = \"pkg_app\"\nversion = \"0.1.0\"\n\n[dependencies.pkg_a]\npath = \"../pkg_a\"\n\n[dependencies.pkg_b]\npath = \"../pkg_b\"\n",
    )
    .unwrap();
    fs::write(
        app.join("main.taut"),
        "import pkg_a\nimport pkg_b\n\npub fn main() Int { pkg_a.f_a(pkg_b.f_b(5)) }\n",
    )
    .unwrap();

    let prog = taut_pkg::load_package(&app.join("main.taut"), taut_pkg::LoadMode::Production).unwrap();
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    // 1. Build with `-O0 -g` (debug)
    let bin_dbg = ws.join("bin_dbg");
    let mut opts_dbg = BuildOptions {
        opt_level: "O0".into(),
        debug_info: true,
        build_cache_dir: Some(cache_dir.clone()),
        ..Default::default()
    };
    opts_dbg.apply_verified_mir(&rep.mir);
    let art_dbg = compile_with_options(&prog, &bin_dbg, &opts_dbg).expect("debug build");

    // 2. Build with `--size` (`-Oz` + section GC + dead_strip + strip)
    let bin_sz = ws.join("bin_size");
    let mut opts_sz = BuildOptions {
        optimize_size: true,
        strip_symbols: true,
        build_cache_dir: Some(cache_dir.clone()),
        ..Default::default()
    };
    opts_sz.apply_verified_mir(&rep.mir);
    let art_sz = compile_with_options(&prog, &bin_sz, &opts_sz).expect("size build");
    assert_eq!(art_sz.opt_level, "-Oz");
    assert!(
        art_sz.binary_bytes <= art_dbg.binary_bytes,
        "expected --size binary ({} B) <= debug binary ({} B)",
        art_sz.binary_bytes,
        art_dbg.binary_bytes
    );

    let run = Command::new(&bin_sz).output().expect("run size binary");
    let out = String::from_utf8_lossy(&run.stdout);
    // f_a(f_b(5)) = f_a(25) = 76
    assert!(
        run.status.success() && out.contains("main() => 76"),
        "size binary output mismatch: status={:?} stdout={}",
        run.status,
        out
    );

    // 3. Cache GC removes orphan tmp/ll files and enforces byte budget via LRU eviction!
    fs::create_dir_all(&cache_dir).unwrap();
    fs::write(cache_dir.join("unit_tmp_999.ll"), "orphan ll").unwrap();
    fs::write(cache_dir.join("stale_a.o"), vec![0u8; 4096]).unwrap();
    fs::write(cache_dir.join("stale_b.o"), vec![0u8; 4096]).unwrap();
    let (before_files, before_bytes) = cache_dir_stats(&cache_dir);
    assert!(before_files >= 3 && before_bytes >= 8192);
    let (removed, freed) = prune_build_cache(&cache_dir, 4096).expect("prune cache");
    assert!(removed >= 2 && freed > 0, "expected >=2 files pruned: removed={} freed={}", removed, freed);
    let (_, after_bytes) = cache_dir_stats(&cache_dir);
    assert!(after_bytes <= 4096, "expected cache <= 4096 bytes after GC, got {}", after_bytes);
    assert!(!cache_dir.join("unit_tmp_999.ll").exists(), "orphan .ll must be removed");

    let _ = fs::remove_dir_all(&ws);
}


#[test]
fn standalone_object_build_omits_runtime_trace_hooks() {
    let src = "pub pure fn add1(x Int) Int { x + 1 }\npub fn main() Int { add1(41) }\n";
    let prog = taut_syntax::parse(src).unwrap();
    let opts = BuildOptions {
        output_kind: OutputKind::Object,
        opt_level: "O0".into(),
        ..Default::default()
    };
    let combined = emit_llvm_ir_with_build_options(&prog, &opts).expect("emit object IR");
    assert!(
        !combined.contains("call void @taut_trace_push")
            && !combined.contains("call void @taut_trace_pop"),
        "standalone OutputKind::Object IR must not call taut_trace_push/pop without taut_rt"
    );
}


#[test]
fn lease_fence_mir_modelcheck_and_compiled_counterexample_replay() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let lease_path = repo_root.join("examples/protocols/lease_fence.taut");
    let prog = taut_pkg::load_package(&lease_path, taut_pkg::LoadMode::Production)
        .expect("load lease_fence.taut");

    // 1. Full static verification + embedded `@verify.model_check` must pass!
    let rep = taut_verify::check_program(&prog);
    assert!(
        rep.ok,
        "lease_fence.taut verification failed: {:?}",
        rep.diagnostics
    );

    // 2. Inspect modelcheck results directly:
    //    - Safe LeaseFence: ExhaustiveInModel, 12 states (matching TLC 2.19 on LeaseFence.tla!)
    //    - No-epoch-fence negative control: CounterexampleFound violating `no_stale_commit`
    //    - No-run-fence negative control: CounterexampleFound violating `no_terminal_resurrection`
    let mrep = taut_verify::check_program_protocols(&prog);
    assert!(mrep.ok, "modelcheck failed: {:?}", mrep.cases);
    let safe_case = mrep
        .cases
        .iter()
        .find(|c| c.case_name == "verify_lease_fence_safe")
        .expect("safe case");
    assert_eq!(safe_case.verdict, taut_verify::ModelCheckVerdict::ExhaustiveInModel);
    assert_eq!(safe_case.states_explored, 12, "must match TLC distinct state count (12)");

    let no_epoch_case = mrep
        .cases
        .iter()
        .find(|c| c.case_name == "verify_lease_fence_no_epoch_fence")
        .expect("no_epoch case");
    assert_eq!(
        no_epoch_case.verdict,
        taut_verify::ModelCheckVerdict::CounterexampleFound
    );
    assert_eq!(
        no_epoch_case.violated_invariant.as_deref(),
        Some("no_stale_commit")
    );
    assert_eq!(
        no_epoch_case.fault_traversed,
        Some(true),
        "paired baseline + mutation replay must confirm fault_traversed=Some(true)"
    );
    assert!(
        !no_epoch_case.counterexample_events.is_empty(),
        "must emit concrete replayable counterexample events"
    );

    let no_run_case = mrep
        .cases
        .iter()
        .find(|c| c.case_name == "verify_lease_fence_no_run_fence")
        .expect("no_run case");
    assert_eq!(
        no_run_case.verdict,
        taut_verify::ModelCheckVerdict::CounterexampleFound
    );
    assert_eq!(
        no_run_case.violated_invariant.as_deref(),
        Some("no_terminal_resurrection")
    );
    assert_eq!(
        no_run_case.fault_traversed,
        Some(true),
        "paired baseline + mutation replay must confirm fault_traversed=Some(true)"
    );
    let unfair_case = mrep
        .cases
        .iter()
        .find(|c| c.case_name == "verify_lease_fence_unfair_liveness_fails")
        .expect("unfair liveness case");
    assert_eq!(
        unfair_case.fault_traversed, None,
        "standalone expect_violation without paired baseline must report fault_traversed=None"
    );
    assert!(
        !no_run_case.counterexample_events.is_empty(),
        "must emit concrete replayable counterexample events"
    );

    // 3. Splice the ACTUAL counterexample event traces emitted by the shared-MIR model checker
    //    into a replay harness calling production `replay(init_*(), [...])`, and execute through
    //    BOTH Cranelift JIT and LLVM AOT (`-O2`, zero Perceus leaks)!
    let ce_no_epoch_lit = format!("[{}]", no_epoch_case.counterexample_events.join(", "));
    let ce_no_run_lit = format!("[{}]", no_run_case.counterexample_events.join(", "));
    let base_src = fs::read_to_string(&lease_path).unwrap();
    let base_without_main = base_src
        .split("pub fn main() Int {")
        .next()
        .expect("strip main");
    let replay_src = format!(
        "{base_without_main}
pub fn main() Int {{
    let r_epoch = ops.replay(init_no_epoch(), {ce_no_epoch_lit})
    let hit_stale = match r_epoch {{
        Ok(st) => if !no_stale_commit(st) && st.stale_write {{ 100 }} else {{ 1 }}
        Err(_) => 2
    }}
    let r_run = ops.replay(init_no_run(), {ce_no_run_lit})
    let hit_term = match r_run {{
        Ok(st) => if !no_terminal_resurrection(st) && st.terminal_write {{ 10 }} else {{ 3 }}
        Err(_) => 4
    }}
    let r_safe_1 = ops.replay(init_safe(), {ce_no_epoch_lit})
    let safe_blocked_1 = match r_safe_1 {{
        Err(StaleEpochFence) => 1
        _ => 0
    }}
    let r_safe_2 = ops.replay(init_safe(), {ce_no_run_lit})
    let safe_blocked_2 = match r_safe_2 {{
        Err(TerminalRunFence) => 1000
        _ => 0
    }}
    safe_blocked_2 + hit_stale + hit_term + safe_blocked_1
}}
"
    );
    let replay_file = repo_root.join(format!(
        "examples/protocols/.tmp_lease_replay_{}.taut",
        std::process::id()
    ));
    fs::write(&replay_file, &replay_src).unwrap();
    let replay_prog = taut_pkg::load_package(&replay_file, taut_pkg::LoadMode::Production)
        .expect("load replay harness");
    let _ = fs::remove_file(&replay_file);

    let replay_vrep = taut_verify::check_program(&replay_prog);
    assert!(
        replay_vrep.ok,
        "replay harness verification failed: {:?}",
        replay_vrep.diagnostics
    );

    // 3a. Cranelift JIT replay
    {
        let _guard = PERCEUS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let jit = taut_codegen::JitProgram::compile(&replay_prog)
            .unwrap_or_else(|e| panic!("JIT compile failed for LeaseFence replay: {e}"));
        assert_eq!(
            jit.call_0("main").unwrap(),
            1111,
            "Cranelift JIT must replay BOTH counterexamples to exact violating states and block both in safe mode"
        );
    }

    // 3b. LLVM AOT (-O2) replay + Perceus live_objects=0 check
    let bin = std::env::temp_dir().join(format!("taut_lease_replay_{}", std::process::id()));
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    opts.apply_verified_mir(&replay_vrep.mir);
    let (_, run) = compile_and_run_for_test(&replay_prog, &bin, &opts)
        .unwrap_or_else(|e| panic!("LLVM AOT failed for LeaseFence replay: {e}"));
    let _ = fs::remove_file(&bin);
    assert!(run.status.success());
    let aot_out = String::from_utf8_lossy(&run.stdout);
    assert!(
        aot_out.contains("main() => 1111") && aot_out.contains("live_objects=0"),
        "LLVM AOT replay mismatch or leak: {aot_out}"
    );
}


#[test]
fn mir_modelcheck_narrow_int_wrapping_and_rejection_parity_with_jit_and_aot() {
    let src = r#"
import std.verify
interface StateMachine {
    type Event
    type Rejection
    pure fn step(self, event Self.Event) Result[Self, Self.Rejection]
}

pure fn replay[M StateMachine](initial M, events List[M.Event]) Result[M, M.Rejection] {
    var state = initial
    for event in events {
        state = state.step(event)?
    }
    Ok(state)
}

record WrapCounter {
    u UInt8
    s Int8
}

enum WrapEv {
    IncU
    IncS
    RejectMe
}

enum WrapErr {
    Rejected
}

impl StateMachine for WrapCounter {
    type Event = WrapEv
    type Rejection = WrapErr

    @verify.strict_match
    pure fn step(self, event WrapEv) Result[WrapCounter, WrapErr] {
        match event {
            IncU => Ok(WrapCounter { u = wrapping_add(self.u as Int, 1) as UInt8, s = self.s })
            IncS => Ok(WrapCounter { u = self.u, s = wrapping_add(self.s as Int, 1) as Int8 })
            RejectMe => Err(Rejected)
        }
    }
}

pure fn init_wrap() WrapCounter {
    WrapCounter { u = 254 as UInt8, s = 126 as Int8 }
}

pure fn wrap_events() List[WrapEv] {
    [IncU, IncS, RejectMe]
}

pure fn never_wraps_both(c WrapCounter) Bool {
    !((c.u as Int) == 0 && (c.s as Int) == -128)
}

@verify.model_check(
    init = init_wrap,
    events = wrap_events,
    invariants = [never_wraps_both],
    expect_violation = "never_wraps_both",
    max_states = 200
)
pure fn check_wrap() Bool { true }

pub fn main() Int {
    let r = replay(init_wrap(), [IncU, IncU, IncS, IncS])
    match r {
        Ok(c) => if (c.u as Int) == 0 && (c.s as Int) == -128 { 42 } else { 1 }
        Err(_) => 2
    }
}
"#;
    let prog = taut_syntax::parse(src).unwrap();
    let vrep = taut_verify::check_program(&prog);
    assert!(vrep.ok, "wrap parity verify failed: {:?}", vrep.diagnostics);

    let mrep = taut_verify::check_program_protocols(&prog);
    assert!(mrep.ok, "wrap modelcheck failed: {:?}", mrep.cases);
    let case = &mrep.cases[0];
    assert_eq!(case.verdict, taut_verify::ModelCheckVerdict::CounterexampleFound);
    assert_eq!(case.violated_invariant.as_deref(), Some("never_wraps_both"));
    assert_eq!(case.counterexample_events.len(), 4, "shortest wrap trace is 4 steps");

    // Splice exact counterexample trace into replay and verify BOTH JIT and LLVM AOT agree!
    let ce_lit = format!("[{}]", case.counterexample_events.join(", "));
    let replay_src = src.replace("[IncU, IncU, IncS, IncS]", &ce_lit);
    let rprog = taut_syntax::parse(&replay_src).unwrap();
    {
        let _guard = PERCEUS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let jit = taut_codegen::JitProgram::compile(&rprog).expect("JIT wrap replay");
        assert_eq!(jit.call_0("main").unwrap(), 42);
    }
    let bin = std::env::temp_dir().join(format!("taut_wrap_parity_{}", std::process::id()));
    let opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    let (_, run) = compile_and_run_for_test(&rprog, &bin, &opts).expect("AOT wrap replay");
    let _ = fs::remove_file(&bin);
    assert!(run.status.success());
    let out = String::from_utf8_lossy(&run.stdout);
    assert!(out.contains("main() => 42"), "AOT wrap mismatch: {out}");
}


#[test]
fn barrier_and_effect_budget_mir_modelcheck_and_compiled_replay() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();

    // --- Part A: BarrierProtocol (245 distinct states, exact TLC match) ---
    let bar_path = repo_root.join("examples/protocols/barrier_protocol.taut");
    let bar_prog = taut_pkg::load_package(&bar_path, taut_pkg::LoadMode::Production)
        .expect("load barrier_protocol.taut");
    let bar_vrep = taut_verify::check_program(&bar_prog);
    assert!(
        bar_vrep.ok,
        "barrier_protocol.taut verification failed: {:?}",
        bar_vrep.diagnostics
    );
    let bar_mc = taut_verify::check_program_protocols(&bar_prog);
    assert!(bar_mc.ok, "barrier modelcheck failed: {:?}", bar_mc.cases);

    let bar_safe = bar_mc
        .cases
        .iter()
        .find(|c| c.case_name == "verify_barrier_safe")
        .unwrap();
    assert_eq!(bar_safe.verdict, taut_verify::ModelCheckVerdict::ExhaustiveInModel);
    assert_eq!(bar_safe.states_explored, 245, "must match TLC distinct state count (245)");

    let bar_bug = bar_mc
        .cases
        .iter()
        .find(|c| c.case_name == "verify_barrier_partial_emit_bug_caught")
        .unwrap();
    assert_eq!(bar_bug.verdict, taut_verify::ModelCheckVerdict::CounterexampleFound);
    assert_eq!(
        bar_bug.violated_invariant.as_deref(),
        Some("no_partial_tool_results_to_llm")
    );
    assert_eq!(bar_bug.fault_traversed, Some(true));
    assert!(!bar_bug.counterexample_events.is_empty());

    let bar_unfair = bar_mc
        .cases
        .iter()
        .find(|c| c.case_name == "verify_barrier_missing_handler_fairness_fails_liveness")
        .unwrap();
    assert_eq!(bar_unfair.verdict, taut_verify::ModelCheckVerdict::CounterexampleFound);
    assert_eq!(
        bar_unfair.violated_invariant.as_deref(),
        Some("eventually::eventually_resolved")
    );
    assert_eq!(bar_unfair.fault_traversed, None);

    // Replay actual BarrierProtocol counterexample through Cranelift JIT and LLVM AOT!
    let bar_ce_lit = format!("[{}]", bar_bug.counterexample_events.join(", "));
    let bar_src = fs::read_to_string(&bar_path).unwrap();
    let bar_base = bar_src.split("pub fn main() Int {").next().unwrap();
    let bar_replay_src = format!(
        "{bar_base}
pub fn main() Int {{
    let bad = replay(init_barrier_buggy_partial(), {bar_ce_lit})
    let reproduced = match bad {{
        Ok(st) => if !no_partial_tool_results_to_llm(st) && is_llm_emitted(st.agent_state) && st.llm_result_count < 3 {{ 10 }} else {{ 1 }}
        Err(_) => 2
    }}
    let safe = replay(init_barrier_safe(), {bar_ce_lit})
    let protected = match safe {{
        Ok(st) => if is_waiting(st.agent_state) && no_partial_tool_results_to_llm(st) && barrier_tracks_unrecorded(st) {{ 100 }} else {{ 3 }}
        Err(_) => 4
    }}
    protected + reproduced
}}
"
    );
    let bar_tmp = repo_root.join(format!(
        "examples/protocols/.tmp_barrier_replay_{}.taut",
        std::process::id()
    ));
    fs::write(&bar_tmp, &bar_replay_src).unwrap();
    let bar_rprog = taut_pkg::load_package(&bar_tmp, taut_pkg::LoadMode::Production)
        .expect("load barrier replay");
    let _ = fs::remove_file(&bar_tmp);
    {
        let _guard = PERCEUS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let jit = taut_codegen::JitProgram::compile(&bar_rprog).expect("JIT barrier replay");
        assert_eq!(jit.call_0("main").unwrap(), 110);
    }
    let bar_bin = std::env::temp_dir().join(format!("taut_barrier_replay_{}", std::process::id()));
    let opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    let (_, run) = compile_and_run_for_test(&bar_rprog, &bar_bin, &opts).expect("AOT barrier replay");
    let _ = fs::remove_file(&bar_bin);
    assert!(run.status.success());
    let bar_out = String::from_utf8_lossy(&run.stdout);
    assert!(
        bar_out.contains("main() => 110") && bar_out.contains("live_objects=0"),
        "AOT barrier replay mismatch or leak: {bar_out}"
    );

    // --- Part B: EffectBudgetProtocol (1,846 distinct states, exact TLC match, mixed WF + SF!) ---
    let eb_path = repo_root.join("examples/protocols/effect_budget_protocol.taut");
    let eb_prog = taut_pkg::load_package(&eb_path, taut_pkg::LoadMode::Production)
        .expect("load effect_budget_protocol.taut");
    let eb_vrep = taut_verify::check_program(&eb_prog);
    assert!(
        eb_vrep.ok,
        "effect_budget_protocol.taut verification failed: {:?}",
        eb_vrep.diagnostics
    );
    let eb_mc = taut_verify::check_program_protocols(&eb_prog);
    assert!(eb_mc.ok, "effect_budget modelcheck failed: {:?}", eb_mc.cases);

    let eb_safe = eb_mc
        .cases
        .iter()
        .find(|c| c.case_name == "verify_effect_budget_safe")
        .unwrap();
    assert_eq!(eb_safe.verdict, taut_verify::ModelCheckVerdict::ExhaustiveInModel);
    assert_eq!(eb_safe.states_explored, 1846, "must match TLC distinct state count (1846)");

    let eb_reopen = eb_mc
        .cases
        .iter()
        .find(|c| c.case_name == "verify_effect_budget_reopen_settled_bug_caught")
        .unwrap();
    assert_eq!(eb_reopen.verdict, taut_verify::ModelCheckVerdict::CounterexampleFound);
    assert_eq!(
        eb_reopen.violated_invariant.as_deref(),
        Some("settled_reservation_never_reopens")
    );
    assert_eq!(eb_reopen.fault_traversed, Some(true));
    assert!(!eb_reopen.counterexample_events.is_empty());

    let eb_dup = eb_mc
        .cases
        .iter()
        .find(|c| c.case_name == "verify_effect_budget_duplicate_settle_bug_caught")
        .unwrap();
    assert_eq!(eb_dup.verdict, taut_verify::ModelCheckVerdict::CounterexampleFound);
    assert_eq!(eb_dup.violated_invariant.as_deref(), Some("ledger_sum_exact"));
    assert_eq!(eb_dup.fault_traversed, Some(true));
    assert!(
        eb_dup
            .counterexample_events
            .iter()
            .any(|e| e.starts_with("CrashAfterSettleBeforeMark(")),
        "duplicate settle counterexample must traverse SIGKILL cutpoint: {:?}",
        eb_dup.counterexample_events
    );

    let eb_wf_fail = eb_mc
        .cases
        .iter()
        .find(|c| c.case_name == "verify_effect_budget_wf_insufficient_without_sf")
        .unwrap();
    assert_eq!(eb_wf_fail.verdict, taut_verify::ModelCheckVerdict::CounterexampleFound);
    assert_eq!(
        eb_wf_fail.violated_invariant.as_deref(),
        Some("leads_to::effect_started~>terminal_and_settled")
    );
    assert_eq!(eb_wf_fail.fault_traversed, None);
    assert!(
        eb_wf_fail
            .counterexample_cycle_events
            .iter()
            .any(|e| e.starts_with("CrashAfterSettleBeforeMark("))
            && eb_wf_fail
                .counterexample_cycle_events
                .iter()
                .any(|e| e.starts_with("FlushSettle(")),
        "WF-without-SF lasso cycle must exhibit CrashAfterSettleBeforeMark <-> FlushSettle loop: {:?}",
        eb_wf_fail.counterexample_cycle_events
    );

    // Splice ALL THREE EffectBudget counterexamples (reopen bug, double-charge crash redelivery,
    // AND WF-without-SF lasso stem+2*cycle) into production `replay(...)` and run on JIT + LLVM AOT!
    let ce_reopen_lit = format!("[{}]", eb_reopen.counterexample_events.join(", "));
    let ce_dup_lit = format!("[{}]", eb_dup.counterexample_events.join(", "));
    let mut lasso_2x = eb_wf_fail.counterexample_events.clone();
    lasso_2x.extend(eb_wf_fail.counterexample_cycle_events.iter().cloned());
    lasso_2x.extend(eb_wf_fail.counterexample_cycle_events.iter().cloned());
    let ce_lasso_lit = format!("[{}]", lasso_2x.join(", "));

    let eb_src = fs::read_to_string(&eb_path).unwrap();
    let eb_base = eb_src.split("pub fn main() Int {").next().unwrap();
    // Production replay verifies all runtime business fields (with `ghost ever_settled` erased!):
    // - `r1` (`init_eb_reopen_bug` on `ce_reopen_lit`): cancelled effect has its settled reservation
    //   reopened (`!st.rsv_settled && st.rsv_hold == 20 && st.available == 80 && is_rsv_active(st.rsv_status)`).
    // - `r2` (`init_eb_dup_settle_bug` on `ce_dup_lit`): double-charge yields `st.ledger_sum == 14`.
    // - `r3` (`init_eb_safe` on `ce_dup_lit`): idempotent settle preserves `st.ledger_sum == 7`.
    // - `r4` (`init_eb_safe` on `ce_lasso_lit`): WF-without-SF crash-loop leaves effect non-terminal.
    let eb_replay_src = format!(
        "{eb_base}
pub fn main() Int {{
    let r1 = ops.replay(init_eb_reopen_bug(), {ce_reopen_lit})
    let hit_reopen = match r1 {{
        Ok(st) => if !st.rsv_settled && st.rsv_hold == 20 && st.available == 80 && is_eff_cancelled(st.effect_state) && is_rsv_active(st.rsv_status) {{ 1 }} else {{ 0 }}
        Err(_) => 0
    }}
    let r2 = ops.replay(init_eb_dup_settle_bug(), {ce_dup_lit})
    let hit_dup = match r2 {{
        Ok(st) => if !ledger_sum_exact(st) && st.ledger_sum == 14 {{ 10 }} else {{ 0 }}
        Err(_) => 0
    }}
    let r3 = ops.replay(init_eb_safe(), {ce_dup_lit})
    let safe_idemp = match r3 {{
        Ok(st) => if ledger_sum_exact(st) && balance_conservation(st) && st.ledger_sum == 7 {{ 100 }} else {{ 0 }}
        Err(_) => 0
    }}
    let r4 = ops.replay(init_eb_safe(), {ce_lasso_lit})
    let hit_lasso_non_terminal = match r4 {{
        Ok(st) => if effect_started(st) && !terminal_and_settled(st) && balance_conservation(st) {{ 1000 }} else {{ 0 }}
        Err(_) => 0
    }}
    hit_lasso_non_terminal + safe_idemp + hit_dup + hit_reopen
}}
"
    );
    let eb_tmp = repo_root.join(format!(
        "examples/protocols/.tmp_eb_replay_{}.taut",
        std::process::id()
    ));
    fs::write(&eb_tmp, &eb_replay_src).unwrap();
    let eb_rprog = taut_pkg::load_package(&eb_tmp, taut_pkg::LoadMode::Production)
        .expect("load eb replay");
    let _ = fs::remove_file(&eb_tmp);
    let eb_rep = taut_verify::check_program(&eb_rprog);
    assert!(eb_rep.ok, "verify eb replay failed: {:?}", eb_rep.diagnostics);
    {
        let _guard = PERCEUS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let jit = taut_codegen::JitProgram::compile_with_hir(
            &eb_rprog,
            Some(&eb_rep.mir.infallible_casts),
            Some(&eb_rep.mir.hir),
        )
        .expect("JIT eb replay");
        assert_eq!(jit.call_0("main").unwrap(), 1111);
    }
    let eb_bin = std::env::temp_dir().join(format!("taut_eb_replay_{}", std::process::id()));
    let (_, run) = compile_and_run_for_test(&eb_rprog, &eb_bin, &opts).expect("AOT eb replay");
    let _ = fs::remove_file(&eb_bin);
    assert!(run.status.success());
    let eb_out = String::from_utf8_lossy(&run.stdout);
    assert!(
        eb_out.contains("main() => 1111") && eb_out.contains("live_objects=0"),
        "AOT effect_budget replay mismatch or leak: {eb_out}"
    );
}


#[test]
fn ghost_field_ever_settled_cranelift_and_llvm_erasure_and_business_state_replay() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let eb_path = repo_root.join("examples/protocols/effect_budget_protocol.taut");
    let eb_src = fs::read_to_string(&eb_path).unwrap();
    let eb_base = eb_src.split("pub fn main() Int {").next().unwrap();

    // 1. Add a helper exposing `size_of[EffectBudget]()` plus full business-state checksum across
    //    BOTH the safe SIGKILL-cutpoint trace AND the reopen-bug trace.
    let probe_src = format!(
        "{eb_base}
pub pure fn pack_business_state(st EffectBudget) Int {{
    let eff_code = match st.effect_state {{
        EffNone => 0
        EffPending => 1
        EffDispatched => 2
        EffSucceeded => 3
        EffFailed => 4
        EffCancelled => 5
        EffUnknown => 6
    }}
    let rsv_code = match st.rsv_status {{
        RsvNone => 0
        RsvReserved => 1
        RsvCommitted => 2
        RsvReleased => 3
        RsvExpired => 4
    }}
    let set_bit = if st.rsv_settled {{ 1 }} else {{ 0 }}
    let w1 = st.worker_pc.get_or(1, 0)
    let w2 = st.worker_pc.get_or(2, 0)
    let p1 = st.available + st.rsv_hold * 1000 + st.ledger_sum * 100000
    let p2 = set_bit * 10000000 + eff_code * 20000000 + rsv_code * 200000000
    let p3 = (st.outbox.len() + st.settled_unmarked.len() * 10 + st.ledger.len() * 100 + st.business_winners.len() * 1000) * 1000000000
    let p4 = (w1 + w2 * 10 + st.active_attempt * 100 + st.attempt_seq * 1000) * 10000000000000
    p1 + p2 + p3 + p4
}}

pub pure fn eb_runtime_size() Int {{
    size_of[EffectBudget]() as Int
}}

pub pure fn replay_eb(init EffectBudget, evs List[EffectEvent]) Result[EffectBudget, EffectReject] {{
    var cur = init
    for ev in evs {{
        match cur.step(ev) {{
            Ok(nxt) => {{ cur = nxt }}
            Err(e) => {{ return Err(e) }}
        }}
    }}
    Ok(cur)
}}

pub pure fn replay_safe_checksum() Int {{
    let primary_item = pack_outbox(KIND_PRIMARY, 1, false, false)
    let r = replay_eb(
        init_eb_safe(),
        [
            CommitEffect,
            ClaimPending(1),
            WorkerConfirm(1),
            WorkerLookupAndDispatch(1),
            WorkerUpstreamComplete(1),
            FlushSettle(primary_item),
            CrashAfterSettleBeforeMark(primary_item),
            FlushSettle(primary_item),
            FlushMarkSettled(primary_item)
        ]
    )
    match r {{
        Ok(st) => pack_business_state(st)
        Err(_) => -1
    }}
}}

pub pure fn replay_reopen_bug_checksum() Int {{
    let cancel_item = pack_outbox(KIND_CANCEL, 0, false, true)
    let r = replay_eb(
        init_eb_reopen_bug(),
        [
            CommitEffect,
            ClaimPending(1),
            CancelEffect,
            FlushSettle(cancel_item),
            WorkerConfirm(1)
        ]
    )
    match r {{
        Ok(st) => pack_business_state(st)
        Err(_) => -2
    }}
}}

pub pure fn replay_generic_matches() Int {{
    let cancel_item = pack_outbox(KIND_CANCEL, 0, false, true)
    let r = ops.replay(
        init_eb_reopen_bug(),
        [
            CommitEffect,
            ClaimPending(1),
            CancelEffect,
            FlushSettle(cancel_item),
            WorkerConfirm(1)
        ]
    )
    match r {{
        Ok(st) => pack_business_state(st)
        Err(_) => -3
    }}
}}

pub fn main() Int {{
    discard print(eb_runtime_size())
    discard print(replay_safe_checksum())
    discard print(replay_reopen_bug_checksum())
    discard print(replay_generic_matches())
    eb_runtime_size()
}}
"
    );

    let tmp_path = repo_root.join(format!(
        "examples/protocols/.tmp_eb_ghost_erasure_{}.taut",
        std::process::id()
    ));
    fs::write(&tmp_path, &probe_src).unwrap();
    let prog = taut_pkg::load_package(&tmp_path, taut_pkg::LoadMode::Production)
        .expect("load ghost erasure probe");
    let _ = fs::remove_file(&tmp_path);

    let vrep = taut_verify::check_program(&prog);
    assert!(vrep.ok, "probe failed verification: {:?}", vrep.diagnostics);

    // 2. Shared-MIR ground-truth business state (where `ever_settled` IS live in MIR!).
    let mir = taut_mir::lower_program_to_mir(&prog);
    let mir_safe = taut_mir::eval_mir_fn(&mir, "replay_safe_checksum", &[])
        .expect("MIR eval replay_safe_checksum")
        .as_i64()
        .unwrap();
    let mir_reopen = taut_mir::eval_mir_fn(&mir, "replay_reopen_bug_checksum", &[])
        .expect("MIR eval replay_reopen_bug_checksum")
        .as_i64()
        .unwrap();
    assert!(mir_safe > 0 && mir_reopen > 0);

    // 3. Control program with `ever_settled` completely absent (16 fields) to compare exact layout.
    let mut control_prog = prog.clone();
    for item in &mut control_prog.items {
        if let taut_syntax::Item::Record(r) = item {
            if r.name == "EffectBudget" {
                r.fields.retain(|f| f.name != "ever_settled");
            }
        }
    }
    let control_field_names: Vec<String> = control_prog
        .items
        .iter()
        .find_map(|it| match it {
            taut_syntax::Item::Record(r) if r.name == "EffectBudget" => {
                Some(r.fields.iter().map(|f| f.name.clone()).collect())
            }
            _ => None,
        })
        .unwrap();
    assert_eq!(control_field_names.len(), 16);
    assert!(!control_field_names.contains(&"ever_settled".to_string()));

    // 4. Cranelift JIT verification:
    //    - Runtime `RecordLayout` has 16 fields (exact match with control, no `ever_settled`)!
    //    - Spec-only `settled_reservation_never_reopens` is NOT compiled!
    //    - `size_of[EffectBudget]() == 128` (16 * 8 bytes, not 17 * 8 = 136)!
    //    - Replayed business state matches Shared-MIR bit-for-bit!
    {
        let _guard = PERCEUS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let jit = taut_codegen::JitProgram::compile_with_hir(
            &prog,
            Some(&vrep.mir.infallible_casts),
            vrep.verified_hir(),
        )
        .expect("Cranelift JIT compile with ghost field");
        let jit_fields = jit
            .runtime_record_fields("EffectBudget")
            .expect("EffectBudget runtime layout");
        assert_eq!(
            jit_fields,
            control_field_names.as_slice(),
            "Cranelift JIT runtime layout must strip `ghost ever_settled` completely"
        );
        assert!(
            !jit.compiled_fns
                .iter()
                .any(|f| f == "settled_reservation_never_reopens"),
            "spec-only ghost-observing predicate must be erased from Cranelift JIT"
        );
        assert_eq!(jit.call_0("eb_runtime_size").unwrap(), 128);
        assert_eq!(jit.call_0("replay_safe_checksum").unwrap(), mir_safe);
        assert_eq!(jit.call_0("replay_reopen_bug_checksum").unwrap(), mir_reopen);
        assert_eq!(jit.call_0("replay_generic_matches").unwrap(), mir_reopen);
    }

    // 5. LLVM AOT verification:
    //    - Emitted LLVM IR allocates 16 slots (`taut_rc_alloc(..., i64 16)`), NOT 17!
    //    - Zero occurrences of `ever_settled` or `settled_reservation_never_reopens` in LLVM IR!
    //    - Native binary prints `128`, exact `mir_safe`, exact `mir_reopen`, and `live_objects=0`!
    let ir = emit_llvm_ir(&prog).expect("emit LLVM IR with ghost field");
    assert!(
        !ir.contains("ever_settled"),
        "ghost field `ever_settled` leaked into LLVM IR!"
    );
    assert!(
        !ir.contains("settled_reservation_never_reopens"),
        "spec-only ghost-observing predicate leaked into LLVM IR!"
    );
    let make_eb_idx = ir
        .find("define internal i64 @taut_fn_make_effect_budget(")
        .expect("find make_effect_budget in LLVM IR");
    let make_eb_slice = &ir[make_eb_idx..(make_eb_idx + 4096).min(ir.len())];
    assert!(
        make_eb_slice.contains("@taut_rc_alloc(") && make_eb_slice.contains(", i64 16)"),
        "expected EffectBudget LLVM allocation to use 16 runtime slots (erasing ever_settled), got:\n{}",
        make_eb_slice
    );
    assert!(
        !make_eb_slice.contains(", i64 17)"),
        "EffectBudget LLVM allocation must NOT allocate 17 slots!"
    );

    let opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    let aot_bin = std::env::temp_dir().join(format!("taut_eb_ghost_aot_{}", std::process::id()));
    let (_, run) = compile_and_run_for_test(&prog, &aot_bin, &opts).expect("LLVM AOT run");
    let _ = fs::remove_file(&aot_bin);
    assert!(run.status.success(), "LLVM AOT binary failed");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let expected_lines = [
        "128".to_string(),
        mir_safe.to_string(),
        mir_reopen.to_string(),
    ];
    for expected in &expected_lines {
        assert!(
            stdout.lines().any(|l| l.trim() == expected),
            "LLVM AOT output missing `{expected}`:\n{stdout}"
        );
    }
    assert!(
        stdout.contains("main() => 128") && stdout.contains("live_objects=0"),
        "LLVM AOT return value or Perceus leak check failed:\n{stdout}"
    );

    // 6. Defense-in-depth: direct codegen on an unverified program that tries to read `st.ever_settled`
    //    in production `main()` MUST be rejected fail-closed by BOTH Cranelift JIT AND LLVM AOT!
    let illegal_src = format!(
        "{eb_base}
pub fn main() Int {{
    let st = init_eb_safe()
    if st.ever_settled {{ 1 }} else {{ 0 }}
}}
"
    );
    let bad_tmp = repo_root.join(format!(
        "examples/protocols/.tmp_eb_ghost_illegal_{}.taut",
        std::process::id()
    ));
    fs::write(&bad_tmp, &illegal_src).unwrap();
    let bad_prog = taut_pkg::load_package(&bad_tmp, taut_pkg::LoadMode::Production)
        .expect("load illegal ghost read");
    let _ = fs::remove_file(&bad_tmp);
    assert!(
        taut_codegen::JitProgram::compile(&bad_prog).is_err(),
        "Cranelift JIT must fail-closed on illegal production read of ghost field"
    );
    assert!(
        emit_llvm_ir(&bad_prog).is_err(),
        "LLVM AOT must fail-closed on illegal production read of ghost field"
    );
}
