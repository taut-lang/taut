use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn taut_bin() -> &'static str {
    env!("CARGO_BIN_EXE_taut")
}

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "taut_wasmvm_e2e_{}_{}",
        tag,
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn item1_o3_lto_item2_int_min_literals_and_item4_hw_sqrt() {
    let dir = temp_dir("o3_intmin_sqrt");
    let src_path = dir.join("prog.taut");
    let ll_path = dir.join("prog.ll");
    let bin_path = dir.join(if cfg!(windows) { "prog.exe" } else { "prog" });

    let src = r#"
import std.math

pub pure fn check_int_mins() Int {
    let a Int8 = -128i8
    let b Int16 = -32768i16
    let c Int32 = -2147483648i32
    let d Int64 = -9223372036854775808i64
    let e ISize = -1isize
    assert (a.as!(Int)) == -128
    assert (b.as!(Int)) == -32768
    assert (c.as!(Int)) == -2147483648
    assert (d.as!(Int)) == (-9223372036854775807 - 1)
    assert (e.as!(Int)) == -1
    0
}

pub pure fn check_hw_sqrt() Int {
    let s2 = math.sqrt(2.0)
    let s3 = math.sqrt(3.0)
    let sub_in = Float.from_bits(1)
    assert sub_in >= 0.0 && sub_in <= 1.0
    let sub = math.sqrt(sub_in)
    assert s2.to_bits() == 0x3ff6a09e667f3bcd
    assert s3.to_bits() == 0x3ffbb67ae8584caa
    assert sub.to_bits() == 0x1e60000000000000
    assert math.sqrt(0.0).to_bits() == 0
    0
}

@test fn test_int_min_and_sqrt() {
    assert check_int_mins() == 0
    assert check_hw_sqrt() == 0
}

pub fn main() Int {
    assert check_int_mins() == 0
    assert check_hw_sqrt() == 0
    print("OK_O3_INTMIN_SQRT")
    0
}
"#;
    fs::write(&src_path, src).expect("write prog.taut");

    // 1. Verify `--opt O3` builds cleanly (including macOS ThinLTO + clang version cache isolation)
    //    and lowers `std.math.sqrt` directly to `@llvm.sqrt.f64`.
    let build = Command::new(taut_bin())
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--backend",
            "llvm",
            "--opt",
            "O3",
            "--emit-llvm",
            ll_path.to_str().unwrap(),
            "-o",
            bin_path.to_str().unwrap(),
        ])
        .output()
        .expect("run taut build --opt O3");
    assert!(
        build.status.success(),
        "taut build --opt O3 failed:\n{}\n{}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );
    let ir = fs::read_to_string(&ll_path).expect("read emitted LLVM IR");
    assert!(
        ir.contains("@llvm.sqrt.f64"),
        "expected hardware `@llvm.sqrt.f64` intrinsic in LLVM IR"
    );

    let run_bin = Command::new(&bin_path).output().expect("exec O3 binary");
    assert!(
        run_bin.status.success(),
        "O3 binary failed:\n{}\n{}",
        String::from_utf8_lossy(&run_bin.stdout),
        String::from_utf8_lossy(&run_bin.stderr)
    );
    assert!(String::from_utf8_lossy(&run_bin.stdout).contains("OK_O3_INTMIN_SQRT"));

    // 2. Verify JIT + AOT tests both pass with live=0
    for backend in ["jit", "aot"] {
        let out = Command::new(taut_bin())
            .args(["test", "--backend", backend, src_path.to_str().unwrap()])
            .output()
            .expect("run taut test");
        assert!(
            out.status.success(),
            "taut test --backend {} failed:\n{}\n{}",
            backend,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn item3_z3_bool_field_record_where_invariants_soundness() {
    let dir = temp_dir("z3_bool_where");
    let ok_path = dir.join("ok.taut");
    let bad_path = dir.join("bad.taut");

    let ok_src = r#"
pub record Limits {
    has_max Bool
    min     Int
    max     Int
} where !has_max || max >= min

pub pure fn bump_min(x Limits, delta Int) Limits
    requires delta >= 0 && (!x.has_max || x.min + delta <= x.max)
{
    Limits { ..x, min = x.min + delta }
}

pub pure fn make_limits(a Int, b Int) Limits
    ensures result.min == a && result.max == b && result.has_max == (a <= b)
{
    Limits { has_max = a <= b, min = a, max = b }
}

pub fn main() Int {
    let l1 = make_limits(2, 10)
    let l2 = bump_min(l1, 3)
    assert l2.has_max && l2.min == 5 && l2.max == 10
    let l3 = make_limits(10, 2)
    assert !l3.has_max
    0
}
"#;
    fs::write(&ok_path, ok_src).expect("write ok.taut");
    let ok_out = Command::new(taut_bin())
        .args(["check", ok_path.to_str().unwrap()])
        .output()
        .expect("check ok.taut");
    assert!(
        ok_out.status.success(),
        "valid Bool-field `where` invariant failed `taut check`:\n{}\n{}",
        String::from_utf8_lossy(&ok_out.stdout),
        String::from_utf8_lossy(&ok_out.stderr)
    );

    // Soundness check: violating `where !has_max || max >= min` MUST fail closed!
    let bad_src = r#"
pub record Limits {
    has_max Bool
    min     Int
    max     Int
} where !has_max || max >= min

pub pure fn invalid_update(x Limits) Limits
    requires x.has_max && x.min == 5 && x.max == 10
{
    Limits { ..x, max = 1 }
}

pub fn main() Int { 0 }
"#;
    fs::write(&bad_path, bad_src).expect("write bad.taut");
    let bad_out = Command::new(taut_bin())
        .args(["check", bad_path.to_str().unwrap()])
        .output()
        .expect("check bad.taut");
    assert!(
        !bad_out.status.success(),
        "invalid Bool-field record update MUST fail `taut check`!"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn item5_std_os_fs_posix_at_metadata_and_errno() {
    let dir = temp_dir("posix_at");
    let work_dir = dir.join("sandbox");
    fs::create_dir_all(&work_dir).expect("create sandbox dir");
    let src_path = dir.join("fs_at_test.taut");

    let work_dir_escaped = work_dir.to_string_lossy().replace('\\', "\\\\");
    let src = if cfg!(unix) {
        format!(
            r#"
import std.os.fs

@test fn test_posix_at_full_lifecycle() {{
    let root = "{work_dir}"
    let dfd = match fs.openat(fs.AT_FDCWD, root, fs.O_RDONLY | fs.O_DIRECTORY) {{
        Ok(fd) => fd
        Err(e) => {{ assert false; -1 }}
    }}

    // 1. openat + write_fd + lseek_fd + read_fd + ftruncate + fstat
    let ffd = match fs.openat(dfd, "alpha.txt", fs.O_RDWR | fs.O_CREAT | fs.O_TRUNC, 420) {{
        Ok(fd) => fd
        Err(e) => {{ assert false; -1 }}
    }}
    let nw = match fs.write_fd(ffd, Bytes.from_text("hello world")) {{
        Ok(n) => n
        Err(e) => {{ assert false; -1 }}
    }}
    assert nw == 11
    match fs.ftruncate(ffd, 5) {{
        Ok(_) => {{}}
        Err(_) => {{ assert false }}
    }}
    let pos = match fs.lseek_fd(ffd, 0, fs.SEEK_START) {{
        Ok(p) => p
        Err(_) => {{ assert false; -1 }}
    }}
    assert pos == 0
    let got = match fs.read_fd(ffd, 32) {{
        Ok(b) => b.to_text()
        Err(_) => {{ assert false; "" }}
    }}
    assert got == "hello"

    let st_fd = match fs.fstat(ffd) {{
        Ok(s) => s
        Err(_) => {{ assert false; fs.PosixStat {{ dev = 0, ino = 0, nlink = 0, mode = 0, size = 0, atime_ns = 0, mtime_ns = 0, ctime_ns = 0, is_file = false, is_dir = false, is_symlink = false }} }}
    }}
    assert st_fd.is_file && !st_fd.is_dir && !st_fd.is_symlink
    assert st_fd.size == 5
    assert st_fd.ino > 0 && st_fd.nlink == 1 && st_fd.mtime_ns > 0
    match fs.close_fd(ffd) {{
        Ok(_) => {{}}
        Err(_) => {{ assert false }}
    }}

    // 2. symlinkat + readlinkat + fstatat(AT_SYMLINK_NOFOLLOW) + O_NOFOLLOW ELOOP
    match fs.symlinkat("alpha.txt", dfd, "sym.txt") {{
        Ok(_) => {{}}
        Err(_) => {{ assert false }}
    }}
    let target = match fs.readlinkat(dfd, "sym.txt") {{
        Ok(t) => t
        Err(_) => {{ assert false; "" }}
    }}
    assert target == "alpha.txt"

    let lst = match fs.fstatat(dfd, "sym.txt", fs.AT_SYMLINK_NOFOLLOW) {{
        Ok(s) => s
        Err(_) => {{ assert false; st_fd }}
    }}
    assert lst.is_symlink && !lst.is_file

    let fst = match fs.fstatat(dfd, "sym.txt", 0) {{
        Ok(s) => s
        Err(_) => {{ assert false; st_fd }}
    }}
    assert fst.is_file && fst.ino == st_fd.ino

    match fs.openat(dfd, "sym.txt", fs.O_RDONLY | fs.O_NOFOLLOW) {{
        Ok(fd) => {{
            discard fs.close_fd(fd)
            assert false
        }}
        Err(e) => {{
            assert e.errno != 0
            assert e.kind == fs.ERR_ELOOP
            assert fs.last_errno() == e.errno
        }}
    }}

    // 3. linkat (hard link) + nlink == 2
    match fs.linkat(dfd, "alpha.txt", dfd, "hard.txt", 0) {{
        Ok(_) => {{}}
        Err(_) => {{ assert false }}
    }}
    let hst = match fs.fstatat(dfd, "hard.txt", 0) {{
        Ok(s) => s
        Err(_) => {{ assert false; st_fd }}
    }}
    assert hst.ino == st_fd.ino && hst.nlink == 2

    // 4. utimensat nanosecond timestamp update
    let ts_ns = 1700000000123456000
    match fs.utimensat(dfd, "alpha.txt", ts_ns, ts_ns, 0) {{
        Ok(_) => {{}}
        Err(_) => {{ assert false }}
    }}
    let tst = match fs.fstatat(dfd, "alpha.txt", 0) {{
        Ok(s) => s
        Err(_) => {{ assert false; st_fd }}
    }}
    assert tst.mtime_ns / 1000000000 == 1700000000

    // 5. mkdirat + renameat + readdir_fd + unlinkat + ENOENT errno preservation
    match fs.mkdirat(dfd, "sub", 493) {{
        Ok(_) => {{}}
        Err(_) => {{ assert false }}
    }}
    match fs.renameat(dfd, "hard.txt", dfd, "moved.txt") {{
        Ok(_) => {{}}
        Err(_) => {{ assert false }}
    }}
    let names = match fs.readdir_fd(dfd) {{
        Ok(xs) => xs
        Err(_) => {{ assert false; [] }}
    }}
    assert len(names) == 4
    assert names[0] == "alpha.txt" && names[1] == "moved.txt" && names[2] == "sub" && names[3] == "sym.txt"

    match fs.unlinkat(dfd, "sub", fs.AT_REMOVEDIR) {{
        Ok(_) => {{}}
        Err(_) => {{ assert false }}
    }}
    match fs.fstatat(dfd, "does_not_exist", 0) {{
        Ok(_) => {{ assert false }}
        Err(e) => {{
            assert e.errno != 0
            assert e.kind == fs.ERR_ENOENT
            assert fs.last_errno() == e.errno
        }}
    }}

    // lstat convenience wrapper
    let lconvenience = match fs.lstat(root ++ "/sym.txt") {{
        Ok(s) => s
        Err(_) => {{ assert false; st_fd }}
    }}
    assert lconvenience.is_symlink

    match fs.close_fd(dfd) {{
        Ok(_) => {{}}
        Err(_) => {{ assert false }}
    }}
}}
"#,
            work_dir = work_dir_escaped
        )
    } else {
        format!(
            r#"
import std.os.fs

@test fn test_posix_at_windows_subset() {{
    let p = "{work_dir}\\win_alpha.txt"
    let fd = match fs.openat(fs.AT_FDCWD, p, fs.O_RDWR | fs.O_CREAT | fs.O_TRUNC, 420) {{
        Ok(f) => f
        Err(_) => {{ assert false; -1 }}
    }}
    let nw = match fs.write_fd(fd, Bytes.from_text("hello world")) {{
        Ok(n) => n
        Err(_) => {{ assert false; -1 }}
    }}
    assert nw == 11
    match fs.ftruncate(fd, 5) {{
        Ok(_) => {{}}
        Err(_) => {{ assert false }}
    }}
    let st = match fs.fstat(fd) {{
        Ok(s) => s
        Err(_) => {{ assert false; fs.PosixStat {{ dev = 0, ino = 0, nlink = 0, mode = 0, size = 0, atime_ns = 0, mtime_ns = 0, ctime_ns = 0, is_file = false, is_dir = false, is_symlink = false }} }}
    }}
    assert st.is_file && st.size == 5
    discard fs.close_fd(fd)
    match fs.stat_posix("{work_dir}\\missing_xyz") {{
        Ok(_) => {{ assert false }}
        Err(e) => {{ assert e.errno != 0 && e.kind == fs.ERR_ENOENT }}
    }}
}}
"#,
            work_dir = work_dir_escaped
        )
    };
    fs::write(&src_path, src).expect("write fs_at_test.taut");

    for backend in ["jit", "aot"] {
        // Recreate clean sandbox dir before each backend run
        let _ = fs::remove_dir_all(&work_dir);
        fs::create_dir_all(&work_dir).expect("recreate sandbox dir");
        let out = Command::new(taut_bin())
            .args(["test", "--backend", backend, src_path.to_str().unwrap()])
            .output()
            .expect("run fs_at_test");
        assert!(
            out.status.success(),
            "fs_at_test --backend {} failed:\n{}\n{}",
            backend,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn item6_std_sync_condvar_timeout_futex_and_atomic_mem() {
    let dir = temp_dir("sync_cv_futex");
    let src_path = dir.join("sync_extra_test.taut");
    let src = r#"
import std.sync
import std.mem

@test fn test_condvar_timeout_and_cross_thread_wake() {
    let m = Mutex.new(0)
    let cv = sync.Condvar.new()

    // 1. Timed wait expires with `false` when nobody notifies
    m.lock()
    let woke0 = cv.wait_timeout_ns(m, 5000000)
    m.unlock()
    assert !woke0

    // 2. Cross-thread notify wakes waiter with `true` and updated state
    let t = sync.thread_start(|| {
        sync.sleep_ms(10)
        m.lock()
        m.set(42)
        cv.notify_one()
        m.unlock()
        1
    })

    m.lock()
    var woke_ok = false
    while m.get() == 0 {
        let w = cv.wait_timeout_ns(m, 2000000000)
        if w {
            woke_ok = true
        }
    }
    let final_v = m.get()
    m.unlock()
    assert t.join() == 1
    assert final_v == 42
    assert woke_ok
}

@test fn test_futex_wait32_wait64_notify_and_atomic_mem() {
    unsafe {
        let buf = mem.alloc(64)
        discard mem.memset(buf, 0, 64)
        let p32 = buf
        let p64 = buf.add(16)

        // 1. Atomic store/load/rmw/cas across widths 1, 2, 4, 8
        sync.atomic_mem_store(p32, 4, 10)
        assert sync.atomic_mem_load(p32, 4) == 10
        assert sync.atomic_mem_rmw(p32, 4, sync.RMW_ADD, 5) == 10
        assert sync.atomic_mem_load(p32, 4) == 15
        assert sync.atomic_mem_cas(p32, 4, 15, 99) == 15
        assert sync.atomic_mem_load(p32, 4) == 99

        sync.atomic_mem_store(p64, 8, 1000)
        assert sync.atomic_mem_rmw(p64, 8, sync.RMW_OR, 7) == 1000
        assert sync.atomic_mem_load(p64, 8) == 1007
        sync.atomic_mem_fence(sync.ORDER_SEQ_CST)

        // 2. atomic_wait32: WAIT_NOT_EQUAL and WAIT_TIMED_OUT
        assert sync.atomic_wait32(p32, 123, 5000000) == sync.WAIT_NOT_EQUAL
        assert sync.atomic_wait32(p32, 99, 3000000) == sync.WAIT_TIMED_OUT

        // 3. Cross-thread atomic_wait64 + atomic_notify wake
        sync.atomic_mem_store(p64, 8, 77)
        let addr_int = p64.as!(Int)
        let t = sync.thread_start(|| {
            sync.sleep_ms(15)
            unsafe {
                let tp = addr_int.as(MutPtr[UInt8])
                sync.atomic_mem_store(tp, 8, 88)
                sync.atomic_notify(tp, 1)
            }
        })
        let wr = sync.atomic_wait64(p64, 77, 2000000000)
        let woken_cnt = t.join()
        assert wr == sync.WAIT_OK || sync.atomic_mem_load(p64, 8) == 88
        assert woken_cnt == 0 || woken_cnt == 1
        assert sync.atomic_mem_load(p64, 8) == 88

        mem.free(buf, 64)
    }
}
"#;
    fs::write(&src_path, src).expect("write sync_extra_test.taut");

    for backend in ["jit", "aot"] {
        let out = Command::new(taut_bin())
            .args(["test", "--backend", backend, src_path.to_str().unwrap()])
            .output()
            .expect("run sync_extra_test");
        assert!(
            out.status.success(),
            "sync_extra_test --backend {} failed:\n{}\n{}",
            backend,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn item7_json_utf16_surrogate_pairs() {
    let dir = temp_dir("json_surrogates");
    let src_path = dir.join("json_surrogates_test.taut");
    let src = r#"
import std.encoding.json

@test fn test_json_utf16_surrogates_and_lone_replacement() {
    // U+1F600 (GRINNING FACE): UTF-8 F0 9F 98 80
    let s1 = match json.JsonValue.parse("\"\\uD83D\\uDE00\"") {
        Ok(v) => match v.as_str() {
            Some(t) => t
            None => { assert false; "" }
        }
        Err(_) => { assert false; "" }
    }
    let b1 = s1.to_bytes()
    assert len(b1) == 4 && b1[0] == 240u8 && b1[1] == 159u8 && b1[2] == 152u8 && b1[3] == 128u8

    // U+1D11E (MUSICAL SYMBOL G CLEF): UTF-8 F0 9D 84 9E
    let s2 = match json.JsonValue.parse("\"A\\uD834\\uDD1EB\"") {
        Ok(v) => match v.as_str() {
            Some(t) => t
            None => { assert false; "" }
        }
        Err(_) => { assert false; "" }
    }
    let b2 = s2.to_bytes()
    assert len(b2) == 6 && b2[0] == 65u8 && b2[1] == 240u8 && b2[2] == 157u8 && b2[3] == 132u8 && b2[4] == 158u8 && b2[5] == 66u8

    // Lone high & lone low surrogates -> U+FFFD (EF BF BD)
    let s3 = match json.JsonValue.parse("\"\\uD800\"") {
        Ok(v) => match v.as_str() {
            Some(t) => t
            None => { assert false; "" }
        }
        Err(_) => { assert false; "" }
    }
    let b3 = s3.to_bytes()
    assert len(b3) == 3 && b3[0] == 239u8 && b3[1] == 191u8 && b3[2] == 189u8
}
"#;
    fs::write(&src_path, src).expect("write json_surrogates_test.taut");

    for backend in ["jit", "aot"] {
        let out = Command::new(taut_bin())
            .args(["test", "--backend", backend, src_path.to_str().unwrap()])
            .output()
            .expect("run json_surrogates_test");
        assert!(
            out.status.success(),
            "json_surrogates_test --backend {} failed:\n{}\n{}",
            backend,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn item8a_codegen_musttail_dispatch_and_static_checks() {
    let dir = temp_dir("musttail");
    let ok_path = dir.join("dispatch.taut");
    let ll_path = dir.join("dispatch.ll");
    let bin_path = dir.join(if cfg!(windows) { "dispatch.exe" } else { "dispatch" });
    let bad_defer_path = dir.join("bad_defer.taut");

    let ok_src = r#"
import std.codegen

@codegen.musttail
pure fn dispatch_a(n Int, acc Int) Int
    requires n >= 0 && n <= 1000000 && acc >= 0 && acc + 2 * n <= 10000000
{
    match n {
        0 => acc
        _ if n > 0 => dispatch_b(n - 1, acc + 1)
        _ => acc
    }
}

@codegen.musttail
pure fn dispatch_b(n Int, acc Int) Int
    requires n >= 0 && n <= 1000000 && acc >= 0 && acc + 2 * n <= 10000000
{
    if n == 0 {
        acc
    } else {
        dispatch_a(n - 1, acc + 2)
    }
}

pub fn main() Int {
    let r = dispatch_a(500000, 0)
    assert r == 750000
    print(r)
    0
}
"#;
    fs::write(&ok_path, ok_src).expect("write dispatch.taut");

    // Compile at `-O0` so stack survival proves genuine LLVM `musttail` rather than O2 tail-elim!
    let build = Command::new(taut_bin())
        .args([
            "build",
            ok_path.to_str().unwrap(),
            "--backend",
            "llvm",
            "--opt",
            "O0",
            "--emit-llvm",
            ll_path.to_str().unwrap(),
            "-o",
            bin_path.to_str().unwrap(),
        ])
        .output()
        .expect("build musttail at O0");
    assert!(
        build.status.success(),
        "musttail build failed:\n{}\n{}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );
    let ir = fs::read_to_string(&ll_path).expect("read dispatch.ll");
    assert!(
        ir.contains("musttail call i64 @taut_fn_dispatch_b")
            && ir.contains("musttail call i64 @taut_fn_dispatch_a"),
        "expected genuine `musttail call` for match & if tail dispatches in IR"
    );

    let run = Command::new(&bin_path).output().expect("exec dispatch binary");
    assert!(
        run.status.success(),
        "musttail O0 500k mutual recursion failed:\n{}\n{}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    assert!(String::from_utf8_lossy(&run.stdout).contains("750000"));

    // Negative check: `@codegen.musttail` with `defer` MUST be rejected with `E0218`!
    let bad_src = r#"
import std.codegen

@codegen.musttail
fn bad_fn(n Int) Int {
    defer { print("cleanup") }
    n
}

pub fn main() Int { bad_fn(1) }
"#;
    fs::write(&bad_defer_path, bad_src).expect("write bad_defer.taut");
    let chk = Command::new(taut_bin())
        .args(["check", bad_defer_path.to_str().unwrap()])
        .output()
        .expect("check bad_defer.taut");
    assert!(!chk.status.success(), "musttail + defer must fail taut check");
    let combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&chk.stdout),
        String::from_utf8_lossy(&chk.stderr)
    );
    assert!(
        combined.contains("E0218"),
        "expected E0218 diagnostic, got:\n{}",
        combined
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn item8b_taut_test_multi_target_and_workspace() {
    let dir = temp_dir("multi_test");
    fs::write(
        dir.join("taut.toml"),
        "[package]\nname = \"demo_multi\"\nversion = \"0.1.0\"\n",
    )
    .expect("write root taut.toml");
    let pkg_a = dir.join("pkg_a");
    let pkg_b = dir.join("pkg_b");
    let pkg_c = dir.join("pkg_c");
    fs::create_dir_all(&pkg_a).unwrap();
    fs::create_dir_all(&pkg_b).unwrap();
    fs::create_dir_all(&pkg_c).unwrap();

    fs::write(pkg_a.join("a_test.taut"), "@test fn test_alpha_pkg() { assert 1 + 1 == 2 }\n").unwrap();
    fs::write(pkg_b.join("b_test.taut"), "@test fn test_beta_pkg() { assert 2 + 2 == 4 }\n").unwrap();
    fs::write(pkg_c.join("c_test.taut"), "@test fn test_gamma_pkg() { assert 3 + 3 == 6 }\n").unwrap();

    // 1. Multiple positional package targets: `taut test pkg_a pkg_b pkg_c`
    let multi = Command::new(taut_bin())
        .args([
            "test",
            pkg_a.to_str().unwrap(),
            pkg_b.to_str().unwrap(),
            pkg_c.to_str().unwrap(),
        ])
        .output()
        .expect("run taut test multi");
    let multi_out = String::from_utf8_lossy(&multi.stdout);
    assert!(
        multi.status.success(),
        "taut test multi failed:\n{}\n{}",
        multi_out,
        String::from_utf8_lossy(&multi.stderr)
    );
    assert!(multi_out.contains("test_alpha_pkg"), "missing pkg_a:\n{}", multi_out);
    assert!(multi_out.contains("test_beta_pkg"), "missing pkg_b:\n{}", multi_out);
    assert!(multi_out.contains("test_gamma_pkg"), "missing pkg_c:\n{}", multi_out);
    assert!(multi_out.contains("3 passed; 0 failed"), "expected 3 passed:\n{}", multi_out);

    // 2. `taut test --workspace` on single-manifest multi-package repo discovers all 3 packages!
    let ws = Command::new(taut_bin())
        .args(["test", "--workspace", dir.to_str().unwrap()])
        .output()
        .expect("run taut test --workspace");
    let ws_out = String::from_utf8_lossy(&ws.stdout);
    assert!(
        ws.status.success(),
        "taut test --workspace failed:\n{}\n{}",
        ws_out,
        String::from_utf8_lossy(&ws.stderr)
    );
    assert!(ws_out.contains("test_alpha_pkg"), "ws missing pkg_a:\n{}", ws_out);
    assert!(ws_out.contains("test_beta_pkg"), "ws missing pkg_b:\n{}", ws_out);
    assert!(ws_out.contains("test_gamma_pkg"), "ws missing pkg_c:\n{}", ws_out);

    // 3. Failing middle package fails the whole multi-target command while still running pkg_a & pkg_c
    fs::write(pkg_b.join("b_test.taut"), "@test fn test_beta_pkg() { assert 2 + 2 == 5 }\n").unwrap();
    let multi_fail = Command::new(taut_bin())
        .args([
            "test",
            pkg_a.to_str().unwrap(),
            pkg_b.to_str().unwrap(),
            pkg_c.to_str().unwrap(),
        ])
        .output()
        .expect("run taut test multi with failure");
    assert!(!multi_fail.status.success(), "expected non-zero exit when pkg_b fails");
    let mf_out = String::from_utf8_lossy(&multi_fail.stdout);
    assert!(mf_out.contains("test_alpha_pkg") && mf_out.contains("test_gamma_pkg"));
    assert!(mf_out.contains("2 passed; 1 failed"), "got:\n{}", mf_out);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn item9_kova_option_match_binding_no_name_collision() {
    let dir = temp_dir("kova_ev_shadow");
    let src_path = dir.join("ev_shadow.taut");
    let kir_path = dir.join("ev_shadow.kir");
    let obj_path = dir.join("ev_shadow.o");

    // Exact regression shape from `wasmvm/wasi/preview23/runner.taut`:
    // `Some(ev)` binds `CmEvent` while a later tuple binding `let (ek, ev)` in the same
    // function binds `Text`, and unrelated records also declare a `.code` field.
    let src = r#"
record CmEvent {
    code Int
    p1   Int
}
record FuncBody {
    x    Int
    y    Int
    code Int
}
record NativeInstance {
    a    Int
    b    Int
    code Int
}

pure fn pop_event(flag Int) Option[CmEvent] {
    if flag > 0 {
        Some(CmEvent { code = 77, p1 = flag })
    } else {
        None
    }
}

pure fn dispatch(flag Int) Int {
    let dummy1 = FuncBody { x = 1, y = 2, code = 3 }
    let dummy2 = NativeInstance { a = 4, b = 5, code = 6 }
    var res = dummy1.code - dummy1.code + dummy2.code - dummy2.code
    match pop_event(flag) {
        Some(ev) => {
            res = ev.code + ev.p1
        }
        None => {
            res = 0
        }
    }
    let pair = ("key", "val")
    let (ek, ev) = pair
    if len(ek) + len(ev) > 0 {
        res
    } else {
        -1
    }
}

pub fn main() Int {
    let v = dispatch(5)
    assert v == 82
    print(v)
    0
}
"#;
    fs::write(&src_path, src).expect("write ev_shadow.taut");

    let emit = Command::new(taut_bin())
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--lib",
            "obj",
            "--emit-kir",
            kir_path.to_str().unwrap(),
            "-o",
            obj_path.to_str().unwrap(),
        ])
        .output()
        .expect("emit KIR for shadowed Option[CmEvent]");
    assert!(
        emit.status.success(),
        "Kova KIR lowering failed on shadowed Option[CmEvent] binding:\n{}\n{}",
        String::from_utf8_lossy(&emit.stdout),
        String::from_utf8_lossy(&emit.stderr)
    );

    if taut_kova::is_kova_available() {
        let run = Command::new(taut_bin())
            .args(["run", "--backend", "kova", src_path.to_str().unwrap()])
            .output()
            .expect("run via Kova");
        assert!(
            run.status.success(),
            "taut run --backend kova failed:\n{}\n{}",
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr)
        );
        assert!(String::from_utf8_lossy(&run.stdout).contains("82"));
    }

    let _ = fs::remove_dir_all(&dir);
}
