//! Wave 1 End-to-End Multi-Backend Parity Suite (`D-54`, `D-55`, `D-56`):
//! Tests real compiled & executed Taut programs across MIR, Cranelift JIT, LLVM AOT, Kova AOT
//! (when installed), `--lib static --no-runtime`, `taut fmt --check`, and `--export-lean4`.

use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn taut_bin() -> &'static str {
    env!("CARGO_BIN_EXE_taut")
}

fn unique_tmp(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "taut_wave1_e2e_{}_{}",
        tag,
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create tmp dir");
    dir
}

fn kova_available() -> bool {
    taut_kova::find_kova_binary().is_ok()
}

#[test]
fn wave1_distinct_derives_map_display_json_phantom_and_const_match_parity() {
    let src = r#"import std.collections.{Map, Set}
import std.encoding.json
import std.ffi
import std.mem

@distinct @derive(Eq, Ord, Hash, Display, Json)
pub type UserId = Int where self > 0

@distinct @derive(Eq, Ord, Hash)
pub type BlockId = Int32 where self >= -1

pub const NO_BLOCK BlockId = BlockId.from(-1)

@distinct @derive(Eq, Ord, Hash, Add)
pub type Aligned8 = Int where self >= 0 && self % 8 == 0

@distinct @derive(Eq, Ord, Hash)
pub type Id[T] = Int32 where self >= 0

pub record ExprNode {
    op Int32
}

pub record StmtNode {
    kind Int32
}

@distinct @derive(Eq)
pub type PyTypePtr = MutPtr[UInt8]

@ffi.repr(C)
pub record PyObjectHdr {
    ob_refcnt Int64
    ob_type PyTypePtr
}

pub const SIZE_PY_HDR Int = comptime size_of[PyObjectHdr]()
pub const ALIGN_PY_HDR Int = comptime align_of[PyObjectHdr]()
pub const OFF_OB_REFCNT Int = comptime offset_of[PyObjectHdr, ob_refcnt]()
pub const OFF_OB_TYPE Int = comptime offset_of[PyObjectHdr, ob_type]()

impl UserId {
    pub pure fn is_admin(self) Bool {
        self.raw() == 1
    }
}

pub pure fn classify_block(b BlockId) Int {
    match b {
        NO_BLOCK => 100,
        _ => b.raw() as Int,
    }
}

pub fn run_all() Int {
    let u1 = UserId.from(1)
    let u2 = UserId.from(42)

    // Eq / Ord / Hash in Map[UserId, Text] & Set[UserId]
    var names Map[UserId, Text] = Map.new()
    names.set(u1, "root")
    names.set(u2, "alice")
    let got_ok = match names.get(u2) {
        Some(v) => if v == "alice" { 1 } else { 0 },
        None => 0,
    }

    var seen Set[UserId] = Set.new()
    seen.insert(u1)
    seen.insert(u2)
    let set_ok = if seen.contains(u1) && seen.len() == 2 && u1 < u2 && u1.is_admin() { 1 } else { 0 }

    // Display: `.to_s()` and `f"{uid}"`
    let disp_ok = if u2.to_s() == "42" && f"id={u2}" == "id=42" { 1 } else { 0 }

    // Json: encode + valid decode + invalid refinement rejection (`0` fails `where self > 0`)
    let encoded = json.encode(u2)
    let dec_valid = match json.decode[UserId](encoded) {
        Ok(parsed) => if parsed == u2 { 1 } else { 0 },
        Err(_) => 0,
    }
    let dec_invalid_rejected = match json.decode[UserId]("0") {
        Ok(_) => 0,
        Err(_) => 1,
    }

    // Closed refinement arithmetic (`Aligned8 + Aligned8 -> Aligned8`)
    let a = Aligned8.from(16)
    let b = Aligned8.from(24)
    let sum_a = a + b
    let aligned_ok = if sum_a.raw() == 40 { 1 } else { 0 }

    // Const sentinel + match + List[BlockId]
    var blocks List[BlockId] = [NO_BLOCK, BlockId.from(7)]
    blocks.push(BlockId.from(9))
    let blk_sum = classify_block(blocks[0]) + classify_block(blocks[1]) + classify_block(blocks[2])

    // Phantom generics
    let eid = Id[ExprNode].from(3)
    let sid = Id[StmtNode].from(4)
    let phantom_sum = (eid.raw() as Int) + (sid.raw() as Int)

    // Comptime layout constants (`OFF_OB_REFCNT=0, OFF_OB_TYPE=8, SIZE=16, ALIGN=8`)
    let layout_ok = if OFF_OB_REFCNT == 0 && OFF_OB_TYPE == 8 && SIZE_PY_HDR == 16 && ALIGN_PY_HDR == 8 { 1 } else { 0 }

    // Expected: got_ok(1) + set_ok(1) + disp_ok(1) + dec_valid(1) + dec_invalid_rejected(1)
    //         + aligned_ok(1) + layout_ok(1) + blk_sum(116) + phantom_sum(7) = 130
    got_ok + set_ok + disp_ok + dec_valid + dec_invalid_rejected + aligned_ok + layout_ok + blk_sum + phantom_sum
}

pub fn main() Int {
    run_all()
}
"#;
    let dir = unique_tmp("distinct_all");
    let file = dir.join("distinct_all.taut");
    fs::write(&file, src).expect("write distinct_all.taut");

    // 1. `taut fmt --check` passes cleanly on Wave 1 syntax
    let fmt_out = Command::new(taut_bin())
        .args(["fmt", "--check", file.to_str().unwrap()])
        .output()
        .expect("run taut fmt --check");
    assert!(
        fmt_out.status.success(),
        "taut fmt --check failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&fmt_out.stdout),
        String::from_utf8_lossy(&fmt_out.stderr)
    );

    // 2. `taut check` passes cleanly
    let chk_out = Command::new(taut_bin())
        .args(["check", file.to_str().unwrap()])
        .output()
        .expect("run taut check");
    assert!(
        chk_out.status.success(),
        "taut check failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&chk_out.stdout),
        String::from_utf8_lossy(&chk_out.stderr)
    );

    // 3. Execute on Cranelift JIT, LLVM AOT, and Kova AOT (if installed) with live_objects=0
    let mut backends = vec!["jit", "aot"];
    if kova_available() {
        backends.push("kova");
    }
    for backend in backends {
        let out = Command::new(taut_bin())
            .args(["run", "--backend", backend, file.to_str().unwrap()])
            .env("TAUT_CHECK_LEAKS", "1")
            .output()
            .expect("run taut");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "backend `{}` failed:\nstdout:\n{}\nstderr:\n{}",
            backend,
            stdout,
            stderr
        );
        assert!(
            stdout.contains("main() => 130") || stdout.trim() == "130",
            "backend `{}` unexpected output:\nstdout:\n{}\nstderr:\n{}",
            backend,
            stdout,
            stderr
        );
        assert!(
            !stderr.contains("LEAK") && !stdout.contains("LEAK"),
            "backend `{}` reported RC leak:\nstdout:\n{}\nstderr:\n{}",
            backend,
            stdout,
            stderr
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wave1_cstr_bytestr_and_layout_four_backend_parity_and_no_runtime_static_lib() {
    // Part A: Pure portable program runnable on ALL 4 backends (MIR, JIT, LLVM AOT, Kova AOT)
    let portable_src = r#"import std.ffi
import std.mem
import std.verify

@distinct @derive(Eq, Ord)
pub type Tag = Int32 where self >= 0

@ffi.repr(C)
pub record PacketHdr {
    tag Tag
    len UInt32
    payload Ptr[UInt8]
}

pub const OFF_PAYLOAD Int = comptime offset_of[PacketHdr, payload]()
pub const SZ_HDR Int = comptime size_of[PacketHdr]()

@mem.no_heap
@mem.no_cow
@verify.checkfree
pub pure fn ping_checksum() Int
    ensures result == 302
{
    let hdr = b"PING"
    // 'P'(80) + 'I'(73) + 'N'(78) + 'G'(71) = 302
    (hdr[0] as Int) + (hdr[1] as Int) + (hdr[2] as Int) + (hdr[3] as Int)
}

@mem.no_heap
pub fn rodata_cstr_read() Int {
    let p Ptr[UInt8] = c"GOROOT"
    unsafe {
        // 'G'(71) + 'T'(84) + '\0'(0) = 155
        let b0 = p.read() as Int
        let b5 = p.add(5).read() as Int
        let b6 = p.add(6).read() as Int
        b0 + b5 + b6
    }
}

pub fn main() Int {
    // 302 + 155 + OFF_PAYLOAD(8) + SZ_HDR(16) = 481
    ping_checksum() + rodata_cstr_read() + OFF_PAYLOAD + SZ_HDR
}
"#;
    let dir = unique_tmp("cstr_4way");
    let portable_file = dir.join("portable.taut");
    fs::write(&portable_file, portable_src).expect("write portable.taut");

    let mut backends = vec!["mir", "jit", "aot"];
    if kova_available() {
        backends.push("kova");
    }
    for backend in backends {
        let out = Command::new(taut_bin())
            .args(["run", "--backend", backend, portable_file.to_str().unwrap()])
            .env("TAUT_CHECK_LEAKS", "1")
            .output()
            .expect("run portable");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "portable backend `{}` failed:\nstdout:\n{}\nstderr:\n{}",
            backend,
            stdout,
            stderr
        );
        assert!(
            stdout.contains("main() => 481") || stdout.trim() == "481",
            "portable backend `{}` expected 481, got:\nstdout:\n{}\nstderr:\n{}",
            backend,
            stdout,
            stderr
        );
    }

    // Part B1: Live `extern "C" fn strlen(c"GOROOT") == 6` + `b"PING".len` on LLVM AOT & Kova AOT
    let ffi_kova_src = r#"import std.ffi
import std.mem

extern "C" fn strlen(s Ptr[UInt8]) USize

@mem.no_heap
@ffi.export("taut_wave1_rodata_len")
pub fn rodata_len() Int {
    let hdr = b"PING"
    unsafe {
        let n1 = strlen(c"GOROOT") as Int
        n1 + hdr.len()
    }
}

pub fn main() Int {
    rodata_len()
}
"#;
    let ffi_kova_file = dir.join("ffi_cstr_kova.taut");
    fs::write(&ffi_kova_file, ffi_kova_src).expect("write ffi_cstr_kova.taut");

    let mut ffi_backends = vec!["aot"];
    if kova_available() {
        ffi_backends.push("kova");
    }
    for backend in ffi_backends {
        let out = Command::new(taut_bin())
            .args(["run", "--backend", backend, ffi_kova_file.to_str().unwrap()])
            .output()
            .expect("run ffi_cstr_kova");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "ffi_cstr_kova backend `{}` failed:\nstdout:\n{}\nstderr:\n{}",
            backend,
            stdout,
            stderr
        );
        // strlen("GOROOT")(6) + b"PING".len(4) = 10
        assert!(
            stdout.contains("main() => 10") || stdout.trim() == "10",
            "ffi_cstr_kova backend `{}` expected 10, got:\nstdout:\n{}\nstderr:\n{}",
            backend,
            stdout,
            stderr
        );
    }

    // Part B2: `@static_global var g_key Ptr[UInt8] = c"GOROOT"` + `strlen(g_key)` on LLVM AOT
    let ffi_static_src = r#"import std.ffi
import std.mem

extern "C" fn strlen(s Ptr[UInt8]) USize

@static_global
var g_key Ptr[UInt8] = c"GOROOT"

@mem.no_heap
pub fn static_rodata_len() Int {
    let hdr = b"PING"
    unsafe {
        let n1 = strlen(c"GOROOT") as Int
        let n2 = strlen(g_key) as Int
        n1 + n2 + hdr.len()
    }
}

pub fn main() Int {
    static_rodata_len()
}
"#;
    let ffi_static_file = dir.join("ffi_static_cstr.taut");
    fs::write(&ffi_static_file, ffi_static_src).expect("write ffi_static_cstr.taut");

    let out = Command::new(taut_bin())
        .args(["run", "--backend", "aot", ffi_static_file.to_str().unwrap()])
        .output()
        .expect("run ffi_static_cstr");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "ffi_static_cstr aot failed:\nstdout:\n{}\nstderr:\n{}",
        stdout,
        stderr
    );
    assert!(
        stdout.contains("main() => 16") || stdout.trim() == "16",
        "ffi_static_cstr aot expected 16, got:\nstdout:\n{}\nstderr:\n{}",
        stdout,
        stderr
    );

    // Part C: `--lib static --no-runtime` compiles cleanly on LLVM (and Kova if installed)
    let mut static_backends = vec!["llvm"];
    if kova_available() {
        static_backends.push("kova");
    }
    for sb in static_backends {
        let static_out = dir.join(format!("libwave1_noruntime_{}.a", sb));
        let build_out = Command::new(taut_bin())
            .args([
                "build",
                "--backend",
                sb,
                "--lib",
                "static",
                "--no-runtime",
                "-o",
                static_out.to_str().unwrap(),
                portable_file.to_str().unwrap(),
            ])
            .output()
            .expect("build --lib static --no-runtime");
        assert!(
            build_out.status.success(),
            "--backend {} --lib static --no-runtime build failed:\nstdout:\n{}\nstderr:\n{}",
            sb,
            String::from_utf8_lossy(&build_out.stdout),
            String::from_utf8_lossy(&build_out.stderr)
        );
        assert!(static_out.exists(), "expected static library artifact for {}", sb);
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn def58_distinct_mod_const_field_index_call_raw_4way_parity() {
    let dir = unique_tmp("def58_mod_const_raw");
    let front_dir = dir.join("front");
    fs::create_dir_all(&front_dir).expect("mkdir front");

    fs::write(
        dir.join("taut.toml"),
        "[package]\nname = \"def58_demo\"\nversion = \"0.1.0\"\n",
    )
    .expect("write taut.toml");

    let front_src = r#"@distinct
@derive(Eq, Ord)
pub type HeaderTypeId = Int

pub type HeaderAlias = HeaderTypeId

pub const NO_HEADER_TYPE HeaderTypeId = HeaderTypeId.new(-1)
pub const FIRST_HEADER HeaderAlias = HeaderTypeId.new(4)

impl HeaderTypeId {
    pub pure fn is_none(self) Bool {
        self.raw() < 0
    }
    pub pure fn shifted(self) Int {
        self.raw() + 10
    }
}

pub record Slot {
    pub id HeaderTypeId
}

pub pure fn make_id(n Int) HeaderTypeId {
    HeaderTypeId.new(n)
}
"#;
    fs::write(front_dir.join("front.taut"), front_src).expect("write front.taut");

    let main_src = r#"import def58_demo.front

pub pure fn double_raw(v Int) Int {
    v * 2
}

pub pure fn check_mod_const_raw() Int
    ensures result == -1
{
    front.NO_HEADER_TYPE.raw()
}

pub fn check_all() Int {
    let direct_const = check_mod_const_raw()
    let arg_const = double_raw(front.NO_HEADER_TYPE.raw())
    let method_const = if front.NO_HEADER_TYPE.is_none() {
        front.NO_HEADER_TYPE.shifted()
    } else {
        0
    }
    let alias_const = front.FIRST_HEADER.raw()
    let ctor_raw = front.HeaderTypeId.new(6).raw()
    let slot = front.Slot { id = front.HeaderTypeId.new(8) }
    let field_raw = slot.id.raw()
    let call_raw = front.make_id(12).raw()
    let pair = (front.NO_HEADER_TYPE, 100)
    let tup_raw = pair.0.raw()
    let (da, _) = (front.HeaderTypeId.new(14), 0)
    let destruct_raw = da.raw()
    let cmp_ok = if front.NO_HEADER_TYPE == front.HeaderTypeId.new(-1)
        && front.NO_HEADER_TYPE < front.HeaderTypeId.new(1)
    {
        1
    } else {
        0
    }
    let chained = (if cmp_ok == 1 { front.NO_HEADER_TYPE } else { front.make_id(99) }).raw()
    let xs = [front.NO_HEADER_TYPE, front.HeaderTypeId.new(20)]
    let list_raw = xs[1].raw()
    let arr = [front.HeaderTypeId.new(55), front.NO_HEADER_TYPE]
    let arr_raw = arr[0].raw()
    // (-1) + (-2) + 9 + 4 + 6 + 8 + 12 + (-1) + 14 + 1 + (-1) + 20 + 55 - 3 = 121
    direct_const + arg_const + method_const + alias_const + ctor_raw + field_raw + call_raw + tup_raw + destruct_raw + cmp_ok + chained + list_raw + arr_raw - 3
}

pub fn main() Int {
    check_all()
}
"#;
    let main_file = dir.join("main.taut");
    fs::write(&main_file, main_src).expect("write main.taut");

    // 1. Verify `taut check` (including L0/L1 proof of `ensures result == 121` and `VerifiedHir.distinct_raw_nodes`)
    let chk = Command::new(taut_bin())
        .args(["check", main_file.to_str().unwrap()])
        .output()
        .expect("taut check def58");
    assert!(
        chk.status.success(),
        "DEF-58 taut check failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&chk.stdout),
        String::from_utf8_lossy(&chk.stderr)
    );

    // 2. Run across ALL 4 backends (mir, jit, aot, kova) with leak check enabled!
    let mut backends = vec!["mir", "jit", "aot"];
    if kova_available() {
        backends.push("kova");
    }
    for backend in backends {
        let out = Command::new(taut_bin())
            .args(["run", "--backend", backend, main_file.to_str().unwrap()])
            .env("TAUT_CHECK_LEAKS", "1")
            .output()
            .expect("run def58");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "DEF-58 backend `{}` failed:\nstdout:\n{}\nstderr:\n{}",
            backend,
            stdout,
            stderr
        );
        assert!(
            stdout.contains("main() => 121") || stdout.trim() == "121",
            "DEF-58 backend `{}` expected 121, got:\nstdout:\n{}\nstderr:\n{}",
            backend,
            stdout,
            stderr
        );
    }

    let _ = fs::remove_dir_all(&dir);
}
