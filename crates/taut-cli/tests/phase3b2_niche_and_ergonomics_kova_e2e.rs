//! Phase 3B.2 4th-Backend (Kova KIR + Native) & CLI (`--warn-redundant-checks`, `taut fmt`, `taut api`) E2E Tests.

use std::fs;
use std::process::Command;
use taut_syntax::{expand_program, parse};

fn taut_bin() -> &'static str {
    env!("CARGO_BIN_EXE_taut")
}

const PHASE3B2_KOVA_SRC: &str = r#"
import std.ffi
import std.mem
import std.verify

@ffi.repr(Int32)
pub enum Errno {
    EBADF = 9
    EINVAL = 22
}

@derive(Eq)
@layout.niche(-1i32)
pub type ValidFd = Int32 where self >= 0i32

pub alias MaybeFd = Option[ValidFd]

pub record MyOption[T] {
    pub val T
}

@layout.niche(0u64)
pub type NonNullPtr = UInt64 where self != 0u64

@layout.niche(1u64)
pub type PhysPage = UInt64 where (self & 4095u64) == 0u64

@layout.niche(18446744073709551615u64)
pub type BoundedU64 = UInt64 where self < 1000u64

pub type Positive = Int32 where self >= 0i32

@layout.niche(-1i32)
pub type SmallPos = Positive where self.raw() < 100i32

@ffi.repr(UInt8)
@layout.niche(255u8)
pub enum Mode {
    Read = 0
    Write = 1
    Exec = 2
}

@ffi.repr(C)
pub record Slot {
    pub fd Option[ValidFd]
    pub flags UInt32
}

@linear pub record LinearGuard {
    pub tag Int
}

impl LinearGuard {
    pub fn acquire(tag Int) LinearGuard {
        LinearGuard { tag = tag }
    }

    pub fn release(self) Int {
        self.tag
    }
}

pub record Vault {
    pub balance Int
} where balance >= 0

impl Vault {
    pub fn apply_fd(inout self, raw Int32) Result[Int, Errno] {
        let label = "vault-" ++ "ok"
        let fd = raw.as?(ValidFd) ?? return Err(Errno.EBADF)
        self.balance = self.balance + fd.raw().as(Int) + len(label)
        Ok(self.balance)
    }

    pub fn bump_opt(inout self, opt Option[ValidFd]) {
        let fd = opt ?? return
        self.balance = self.balance + fd.raw().as(Int)
    }
}

pub fn linear_early_return(raw Int32, g LinearGuard) Result[Int, Int] {
    let items = [1, 2, 3]
    let fd = raw.as?(ValidFd) ?? return Err(g.release() + len(items))
    let r = g.release()
    Ok(fd.raw().as(Int) + r + len(items))
}

@mem.no_heap
@verify.checkfree
pub fn propagate_niche_q(a Int32, b Int32) Option[ValidFd] {
    let fa = a.as?(ValidFd)?
    let fb = b.as?(ValidFd)?
    if fa.raw() >= fb.raw() { Some(fa) } else { Some(fb) }
}

@mem.no_heap
pub fn verify_raw_niche_bits() Int {
    assert Option[ValidFd].type.size == 4
    assert Option[NonNullPtr].type.size == 8
    assert Option[PhysPage].type.size == 8
    assert Option[Mode].type.size == 1
    assert Option[Option[ValidFd]].type.size > 4
    assert Slot.type.size == 8
    assert Slot.type.offset_of(flags) == 4

    var fd_none Option[ValidFd] = None
    var fd_zero Option[ValidFd] = Some(ValidFd.from(0i32))
    let bits_fd_none = unsafe { Ptr.of(fd_none).as(Ptr[Int32]).read() }
    let bits_fd_zero = unsafe { Ptr.of(fd_zero).as(Ptr[Int32]).read() }
    assert bits_fd_none == -1i32
    assert bits_fd_zero == 0i32

    var ptr_none Option[NonNullPtr] = None
    let bits_ptr_none = unsafe { Ptr.of(ptr_none).as(Ptr[UInt64]).read() }
    assert bits_ptr_none == 0u64

    var pg_none Option[PhysPage] = 123u64.as?(PhysPage)
    var pg_zero Option[PhysPage] = 0u64.as?(PhysPage)
    let bits_pg_none = unsafe { Ptr.of(pg_none).as(Ptr[UInt64]).read() }
    let bits_pg_zero = unsafe { Ptr.of(pg_zero).as(Ptr[UInt64]).read() }
    assert bits_pg_none == 1u64
    assert bits_pg_zero == 0u64

    var m_none Option[Mode] = Mode.from_tag(99u8)
    var m_exec Option[Mode] = Mode.from_tag(2u8)
    let bits_m_none = unsafe { Ptr.of(m_none).as(Ptr[UInt8]).read() }
    let bits_m_exec = unsafe { Ptr.of(m_exec).as(Ptr[UInt8]).read() }
    assert bits_m_none == 255u8
    assert bits_m_exec == 2u8

    var slot_none = Slot { fd = None, flags = 0xCAFEu32 }
    var slot = Slot { fd = Some(ValidFd.from(15i32)), flags = 3u32 }
    assert unsafe { Ptr.of(slot_none).as(Ptr[Int32]).read() } == -1i32
    assert unsafe { Ptr.of(slot).as(Ptr[Int32]).read() } == 15i32
    assert slot_none.flags == 0xCAFEu32
    assert slot.flags == 3u32
    let sv = match slot.fd { Some(f) => f.raw().as(Int), None => -1 }
    unsafe { MutPtr.of(slot_none).as(MutPtr[Int32]).write(8i32) }
    assert match slot_none.fd { Some(f) => f.raw(), None => -1i32 } == 8i32
    let qv = propagate_niche_q(5i32, 9i32).unwrap_or(ValidFd.from(0i32)).raw().as(Int)
    sv + qv + bits_m_exec.as(Int)
}

pub fn verify_nested_option() Int {
    let n0 Option[Option[ValidFd]] = None
    let n1 Option[Option[ValidFd]] = Some(None)
    let n2 Option[Option[ValidFd]] = Some(Some(ValidFd.from(0i32)))
    let c0 = match n0 { None => 1, Some(None) => 2, Some(Some(_)) => 3 }
    let c1 = match n1 { None => 1, Some(None) => 2, Some(Some(_)) => 3 }
    let c2 = match n2 { None => 10, Some(None) => 20, Some(Some(f)) => 30 + f.raw().as(Int) }
    assert c0 == 1 && c1 == 2 && c2 == 30
    c0 + c1 + c2
}

pub fn make_slot_named(fd Option[ValidFd], flags UInt32) Slot {
    Slot { fd = fd, flags = flags }
}

pub fn unwrap_maybe_fd(m MaybeFd) Int {
    match m {
        Some(f) => f.raw().as(Int)
        None => -1
    }
}

@mem.no_heap
pub fn no_heap_loop_and_qualified_some(a ValidFd, b ValidFd) Int {
    let fds [ValidFd; 2] = [a, b]
    let q = Option.Some(ValidFd.from(5i32))
    var acc Int = match q { Some(f) => f.raw().as(Int), None => 0 }
    for fd in fds {
        let o = Some(fd)
        acc = acc + match o { Some(f) => f.raw().as(Int), None => 0 }
    }
    acc
}

pub fn classify_opt_mode(opt Option[Mode]) Int {
    match opt {
        Some(Mode.Read) => 10
        Some(Mode.Exec) => 30
        Some(m) => 20 + m.tag().as(Int)
        None => 40
    }
}

pub fn classify_mode_fd_pair(a Option[Mode], b Option[ValidFd]) Int {
    match (a, b) {
        (Some(Mode.Exec), None) => 100
        (Some(Mode.Read), None) => 7
        (Some(Mode.Exec), Some(f)) => 50 + f.raw().as(Int)
        _ => 999
    }
}

pub fn verify_mir_niche_edge_cases() Int {
    let m_sum = classify_opt_mode(Some(Mode.Read))
        + classify_opt_mode(Some(Mode.Write))
        + classify_opt_mode(Some(Mode.Exec))
        + classify_opt_mode(None)
    assert m_sum == 101

    let t1 = classify_mode_fd_pair(Some(Mode.Read), None)
    let t2 = classify_mode_fd_pair(Some(Mode.Exec), None)
    let t3 = classify_mode_fd_pair(Some(Mode.Exec), Some(ValidFd.from(1i32)))
    assert t1 == 7 && t2 == 100 && t3 == 51
    let t_sum = t1 + t2 + t3

    let nn0 Option[Option[ValidFd]] = None
    let nn1 Option[Option[ValidFd]] = Some(None)
    let nn2 Option[Option[ValidFd]] = Some(Some(ValidFd.from(3i32)))
    let o0 = match nn0 { Some(None) | None => 1, Some(Some(_)) => 9 }
    let o1 = match nn1 { Some(None) | None => 2, Some(Some(_)) => 9 }
    let o2 = match nn2 { Some(None) | None => 0, Some(Some(f)) => f.raw().as(Int) + 10 }
    assert o0 == 1 && o1 == 2 && o2 == 13
    assert nn1 == Some(None)
    assert nn0 != Some(None)
    assert nn2 != Some(None)
    let f0 Option[ValidFd] = None
    let f1 Option[ValidFd] = Some(ValidFd.from(4i32))
    assert f0 == None && f1 != None && f1 == Some(ValidFd.from(4i32))
    let or_sum = o0 + o1 + o2

    let b_some = match Some(ValidFd.from(6i32)) {
        x @ Some(_) => x.unwrap_or(ValidFd.from(0i32)).raw().as(Int)
        other => if other.is_none() { 99 } else { 0 }
    }
    let b_none = match f0 {
        x @ Some(_) => x.unwrap_or(ValidFd.from(0i32)).raw().as(Int)
        other => if other.is_none() { 5 } else { 0 }
    }
    assert b_some == 6 && b_none == 5
    let bind_sum = b_some + b_none

    let fd_list List[Option[ValidFd]] = [Some(ValidFd.from(2i32)), None, Some(ValidFd.from(8i32))]
    var list_sum = 0
    for opt_fd in fd_list {
        list_sum = list_sum + match opt_fd {
            Some(f) => f.raw().as(Int)
            None => 100
        }
    }
    assert list_sum == 110

    let sn = make_slot_named(flags = 9u32, fd = None)
    let ss = make_slot_named(flags = 4u32, fd = Some(ValidFd.from(3i32)))
    assert sn.fd.is_none() && sn.flags == 9u32
    let sn_v = sn.flags.as(Int)
    let ss_v = ss.flags.as(Int) + match ss.fd { Some(f) => f.raw().as(Int), None => 0 }
    let bias = 1
    let cb = |o Option[ValidFd]| {
        match o {
            Some(f) => f.raw().as(Int) + 10 + bias
            None => 42 + bias
        }
    }
    let c_none = cb(None)
    let c_some = cb(Some(ValidFd.from(5i32)))
    assert c_none == 43 && c_some == 16
    let call_sum = sn_v + ss_v + c_none + c_some

    let nh_sum = no_heap_loop_and_qualified_some(ValidFd.from(3i32), ValidFd.from(4i32))
    assert nh_sum == 12

    assert Option[BoundedU64].type.size == 8
    var bu_none Option[BoundedU64] = None
    var bu_ok Option[BoundedU64] = 42u64.as?(BoundedU64)
    assert unsafe { Ptr.of(bu_none).as(Ptr[UInt64]).read() } == 18446744073709551615u64
    assert unsafe { Ptr.of(bu_ok).as(Ptr[UInt64]).read() } == 42u64
    let u64_sum = match bu_ok { Some(v) => v.raw().as(Int), None => -1 }
    assert u64_sum == 42

    assert Option[SmallPos].type.size == 4
    var sp_none Option[SmallPos] = None
    var sp_ok Option[SmallPos] = Some(SmallPos.from(Positive.from(17i32)))
    assert unsafe { Ptr.of(sp_none).as(Ptr[Int32]).read() } == -1i32
    assert unsafe { Ptr.of(sp_ok).as(Ptr[Int32]).read() } == 17i32
    let chain_sum = match sp_ok { Some(x) => x.raw().raw().as(Int), None => -1 }
    assert chain_sum == 17

    assert MaybeFd.type.size == 4
    var mf_none MaybeFd = None
    var mf_ok MaybeFd = Some(ValidFd.from(9i32))
    assert unsafe { Ptr.of(mf_none).as(Ptr[Int32]).read() } == -1i32
    assert unsafe { Ptr.of(mf_ok).as(Ptr[Int32]).read() } == 9i32
    assert unwrap_maybe_fd(mf_none) == -1
    let mf_val = unwrap_maybe_fd(mf_ok)
    assert mf_val == 9
    let mo MyOption[ValidFd] = MyOption { val = ValidFd.from(13i32) }
    let mo_val = mo.val.raw().as(Int)
    assert mo_val == 13
    let alias_sum = mf_val + mo_val

    m_sum + t_sum + or_sum + bind_sum + list_sum + call_sum + nh_sum + u64_sum + chain_sum + alias_sum
}

pub fn main() Int {
    let a = verify_raw_niche_bits() // 15 + 9 + 2 = 26
    let b = verify_nested_option()  // 1 + 2 + 30 = 33
    let edge = verify_mir_niche_edge_cases() // 564
    var v = Vault { balance = 10 }
    let e_bad = match v.apply_fd(-1i32) { Ok(x) => x, Err(e) => e.tag().as(Int) }
    let e_ok = match v.apply_fd(5i32) { Ok(x) => x, Err(_) => -1 }
    v.bump_opt(None)
    v.bump_opt(Some(ValidFd.from(4i32)))
    let l1 = match linear_early_return(-1i32, LinearGuard.acquire(7)) { Ok(x) => x, Err(e) => e }
    let l2 = match linear_early_return(6i32, LinearGuard.acquire(7)) { Ok(x) => x, Err(e) => e }
    // 26 + 33 + 564 + 9 + 23 + 27 + 10 + 16 = 708
    let total = a + b + edge + e_bad + e_ok + v.balance + l1 + l2
    print(total)
    total
}

@test
fn test_phase3b2_kova_zero_leak() {
    let total = main()
    assert total == 708
}
"#;

#[test]
fn phase3b2_kova_four_backend_parity_and_cli_w0451_and_c_abi_layout() {
    let mut prog = parse(PHASE3B2_KOVA_SRC).expect("parse kova parity src");
    let _ = expand_program(&mut prog);
    let rep = taut_verify::check_program(&prog);
    assert!(
        rep.ok && rep.diagnostics.is_empty(),
        "kova parity program must verify cleanly: {:?}",
        rep.diagnostics
    );

    let prepared = taut_lower::lower_interfaces::prepare_program_for_codegen_with_hir(
        &prog,
        Some(&rep.mir.infallible_casts),
        rep.verified_hir(),
        |_| Ok(()),
    )
    .expect("prepare for Kova");
    let mut kova_prog = prepared.program;
    taut_lower::kova_prep::preprocess_program_for_kova(
        &mut kova_prog,
        &prepared.vtables,
        &prepared.dyn_interfaces,
    );
    let hints = rep.mir.to_mir_hints();
    let mir_prog = taut_mir::lower_program_to_ssa_mir(&kova_prog, &hints);
    let kir = taut_kova::emit_kir_from_mir(
        &mir_prog,
        &taut_kova::KirEmitOptions {
            module_name: "phase3b2_niche_kova".into(),
            root_fns: Some(vec!["main".into()]),
            ..Default::default()
        },
    )
    .expect("emit Kova KIR for phase3b2");
    assert!(
        kir.kir_text.contains("fn @main(") || kir.kir_text.contains("fn @taut_main("),
        "Kova KIR must emit main cleanly"
    );
    if taut_kova::find_kova_binary().is_ok() {
        let kova_run = taut_kova::run_mir_with_kova(&mir_prog, "phase3b2_niche_kova", true)
            .expect("Kova native execution of phase3b2");
        assert_eq!(
            kova_run.exit_code, 0,
            "Kova exit code != 0: stdout={}",
            kova_run.stdout
        );
        assert!(
            kova_run.stdout.lines().any(|l| l.trim() == "708"),
            "Kova parity mismatch (expected 708): stdout={:?}",
            kova_run.stdout
        );
    }

    // CLI check `--warn-redundant-checks` for redundant `.as?(T)` + `taut run --backend kova` zero-leak check
    let tmp = std::env::temp_dir().join(format!("taut_phase3b2_cli_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();
    let w_file = tmp.join("w0451_try_cast.taut");
    fs::write(
        &w_file,
        r#"
@derive(Eq)
@layout.niche(-1i32)
pub type ValidFd = Int32 where self >= 0i32

pub fn redundant(fd ValidFd) Option[ValidFd] {
    fd.as?(ValidFd)
}

pub fn genuine(raw Int32) Option[ValidFd] {
    raw.as?(ValidFd)
}

pub fn main() Int { 0 }
"#,
    )
    .unwrap();

    let out_warn = Command::new(taut_bin())
        .env("TAUT_CACHE_DIR", tmp.join("cache"))
        .args(["check", "--warn-redundant-checks", w_file.to_str().unwrap()])
        .output()
        .expect("run taut check --warn-redundant-checks");
    let stderr_warn = String::from_utf8_lossy(&out_warn.stderr);
    assert!(
        out_warn.status.success(),
        "taut check --warn-redundant-checks must exit 0: stderr={}",
        stderr_warn
    );
    assert_eq!(
        stderr_warn.matches("warning[W0451]").count(),
        1,
        "expected exactly 1 warning[W0451] for redundant `fd.as?(ValidFd)`, got:\n{}",
        stderr_warn
    );

    // Also verify `taut test --backend kova` executes with Perceus `live_objects == 0`!
    if taut_kova::find_kova_binary().is_ok() {
        let kova_file = tmp.join("phase3b2_kova.taut");
        fs::write(&kova_file, PHASE3B2_KOVA_SRC).unwrap();
        let out_kova = Command::new(taut_bin())
            .env("TAUT_CACHE_DIR", tmp.join("cache"))
            .args(["test", "--backend", "kova", kova_file.to_str().unwrap()])
            .output()
            .expect("run taut test --backend kova");
        let stdout_kova = String::from_utf8_lossy(&out_kova.stdout);
        let stderr_kova = String::from_utf8_lossy(&out_kova.stderr);
        assert!(
            out_kova.status.success()
                && stdout_kova.contains("test_phase3b2_kova_zero_leak ... ok")
                && !stdout_kova.contains("Perceus memory leak"),
            "taut test --backend kova failed:\nstatus={:?}\nstdout={}\nstderr={}",
            out_kova.status,
            stdout_kova,
            stderr_kova
        );
    }

    let _ = fs::remove_dir_all(&tmp);
}
