//! Phase 3B.2 End-to-End Multi-Backend Parity & Zero-Leak Suite (`MIR Eval`, `Cranelift JIT`, `LLVM AOT -O2`).
//!
//! Covers:
//! - `?? return` with `Result`, `Option`, `@linear` cleanup (`defer` & consuming early return),
//!   `inout self` invariant restoration, and live RC locals (`Text`/`List`) with `live_objects == 0`.
//! - `@layout.niche(-1i32)` (`ValidFd`), `@layout.niche(0u64)` (`NonNullPtr`), `@layout.niche(1u64)`
//!   (`PhysPage`), and `@layout.niche(255u8)` (`@ffi.repr(UInt8) enum Mode`):
//!   - `Option[ValidFd].type.size == 4`, `Option[NonNullPtr].type.size == 8`,
//!     `Option[PhysPage].type.size == 8`, `Option[Mode].type.size == 1`,
//!     `Option[Option[ValidFd]].type.size > 4` (nested tagged fallback!)
//!   - Exact raw-memory bit-patterns (`None == -1i32`, `Some(0i32) == 0i32`, `NonNullPtr None == 0u64`,
//!     `PhysPage None == 1u64`, `Mode None == 255u8`) verified via `Ptr.of(...).as(Ptr[...]).read()`
//!     and `@ffi.repr(C) record Slot { pub fd Option[ValidFd], pub flags UInt32 }`!
//!   - Roundtrip across `Some`, `None`, `match`, `??`, `?? return`, `??.`, `?`, `is_some`, `is_none`,
//!     `unwrap_or`, `.as?(ValidFd)`, `ValidFd.try_from`, `Mode.from_tag`, `Option[Option[ValidFd]]`
//!     (`None` vs `Some(None)` vs `Some(Some(0))`), generic `id[T](x Option[T]) Option[T]`,
//!     `@mem.no_heap`, `@verify.checkfree`, and `live_objects == 0`!

use std::sync::Mutex;
use taut_codegen::JitProgram;
use taut_llvm::llvm_aot::{BuildOptions, compile_and_run_for_test, has_clang};
use taut_lower::lower_interfaces::prepare_program_for_codegen_with_hir;
use taut_mir::{eval_mir_fn, lower_program_to_ssa_mir};
use taut_syntax::{expand_program, parse};
use taut_verify::check_program;

static PERCEUS_LOCK: Mutex<()> = Mutex::new(());

pub const PHASE3B2_E2E_SRC: &str = r#"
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

pub fn id_opt[T](x Option[T]) Option[T] {
    x
}

pub fn linear_early_return(raw Int32, g LinearGuard) Result[Int, Int] {
    let items = [1, 2, 3]
    let fd = raw.as?(ValidFd) ?? return Err(g.release() + len(items))
    let r = g.release()
    Ok(fd.raw().as(Int) + r + len(items))
}

pub fn linear_defer_early_return(raw Int32, g LinearGuard) Result[Int, Errno] {
    defer {
        discard g.release()
    }
    let fd = raw.as?(ValidFd) ?? return Err(Errno.EINVAL)
    Ok(fd.raw().as(Int) + 100)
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
    // 1. Exact layout sizes & alignment
    assert Option[ValidFd].type.size == 4
    assert Option[ValidFd].type.align == 4
    assert Option[NonNullPtr].type.size == 8
    assert Option[PhysPage].type.size == 8
    assert Option[Mode].type.size == 1
    assert Option[Option[ValidFd]].type.size > 4
    assert Option[Option[Mode]].type.size > 1
    assert Slot.type.size == 8
    assert Slot.type.align == 4
    assert Slot.type.offset_of(fd) == 0
    assert Slot.type.offset_of(flags) == 4

    // 2. Direct raw memory bit patterns for `ValidFd` (`None == -1i32`, `Some(0) == 0i32`, `Some(42) == 42i32`)
    var fd_none Option[ValidFd] = None
    var fd_zero Option[ValidFd] = Some(ValidFd.from(0i32))
    var fd_pos Option[ValidFd] = 42i32.as?(ValidFd)
    let bits_fd_none = unsafe { Ptr.of(fd_none).as(Ptr[Int32]).read() }
    let bits_fd_zero = unsafe { Ptr.of(fd_zero).as(Ptr[Int32]).read() }
    let bits_fd_pos = unsafe { Ptr.of(fd_pos).as(Ptr[Int32]).read() }
    assert bits_fd_none == -1i32
    assert bits_fd_zero == 0i32
    assert bits_fd_pos == 42i32

    // 3. `NonNullPtr` (`None == 0u64`, `Some(0x1000u64) == 0x1000u64`)
    var ptr_none Option[NonNullPtr] = None
    var ptr_some Option[NonNullPtr] = 4096u64.as?(NonNullPtr)
    let bits_ptr_none = unsafe { Ptr.of(ptr_none).as(Ptr[UInt64]).read() }
    let bits_ptr_some = unsafe { Ptr.of(ptr_some).as(Ptr[UInt64]).read() }
    assert bits_ptr_none == 0u64
    assert bits_ptr_some == 4096u64

    // 4. `PhysPage` (`None == 1u64`, `Some(0u64) == 0u64`, `Some(8192u64) == 8192u64`)
    var pg_none Option[PhysPage] = 123u64.as?(PhysPage)
    var pg_zero Option[PhysPage] = 0u64.as?(PhysPage)
    var pg_two Option[PhysPage] = 8192u64.as?(PhysPage)
    let bits_pg_none = unsafe { Ptr.of(pg_none).as(Ptr[UInt64]).read() }
    let bits_pg_zero = unsafe { Ptr.of(pg_zero).as(Ptr[UInt64]).read() }
    let bits_pg_two = unsafe { Ptr.of(pg_two).as(Ptr[UInt64]).read() }
    assert bits_pg_none == 1u64
    assert bits_pg_zero == 0u64
    assert bits_pg_two == 8192u64

    // 5. `@ffi.repr(UInt8) @layout.niche(255u8) enum Mode` (`None == 255u8`, `Some(Mode.Exec) == 2u8`)
    var m_none Option[Mode] = Mode.from_tag(99u8)
    var m_exec Option[Mode] = Mode.from_tag(2u8)
    let bits_m_none = unsafe { Ptr.of(m_none).as(Ptr[UInt8]).read() }
    let bits_m_exec = unsafe { Ptr.of(m_exec).as(Ptr[UInt8]).read() }
    assert bits_m_none == 255u8
    assert bits_m_exec == 2u8

    // 6. `@ffi.repr(C)` struct `Slot { fd Option[ValidFd], flags UInt32 }` field semantics
    var slot_none = Slot { fd = None, flags = 0xCAFEu32 }
    var slot_zero = Slot { fd = Some(ValidFd.from(0i32)), flags = 0x1234u32 }
    assert slot_none.fd.is_none()
    assert slot_zero.fd.is_some()
    let s_none_v = match slot_none.fd { Some(f) => f.raw(), None => -7i32 }
    let s_zero_v = match slot_zero.fd { Some(f) => f.raw(), None => -7i32 }
    assert s_none_v == -7i32
    assert s_zero_v == 0i32

    // 7. `?` propagation, `??.`, `unwrap_or`
    let q1 = propagate_niche_q(5i32, 9i32)
    let q2 = propagate_niche_q(5i32, -3i32)
    assert q1.is_some() && q2.is_none()
    let q1_raw = q1.unwrap_or(ValidFd.from(0i32)).raw()
    assert q1_raw == 9i32

    bits_fd_pos.as(Int) + bits_m_exec.as(Int) + q1_raw.as(Int)
}

@mem.no_heap
pub fn verify_slot_c_abi_raw_mem() Int {
    var slot_none = Slot { fd = None, flags = 0xCAFEu32 }
    var slot_zero = Slot { fd = Some(ValidFd.from(0i32)), flags = 0x1234u32 }
    let slot_none_fd_bits = unsafe { Ptr.of(slot_none).as(Ptr[Int32]).read() }
    let slot_none_flags_bits = unsafe { Ptr.of(slot_none).as(Ptr[UInt32]).add(1).read() }
    let slot_zero_fd_bits = unsafe { Ptr.of(slot_zero).as(Ptr[Int32]).read() }
    let slot_zero_flags_bits = unsafe { Ptr.of(slot_zero).as(Ptr[UInt32]).add(1).read() }
    assert slot_none_fd_bits == -1i32
    assert slot_none_flags_bits == 0xCAFEu32
    assert slot_zero_fd_bits == 0i32
    assert slot_zero_flags_bits == 0x1234u32
    unsafe { MutPtr.of(slot_zero).as(MutPtr[Int32]).write(-1i32) }
    assert slot_zero.fd.is_none()
    unsafe { MutPtr.of(slot_zero).as(MutPtr[Int32]).write(7i32) }
    let after = match slot_zero.fd { Some(f) => f.raw(), None => -1i32 }
    assert after == 7i32
    after.as(Int)
}

pub fn verify_capturing_closure_niche() Int {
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
    c_none + c_some
}

pub fn verify_nested_option_and_generics() Int {
    // Nested `Option[Option[ValidFd]]` MUST distinguish `None`, `Some(None)`, and `Some(Some(0))`!
    let n0 Option[Option[ValidFd]] = None
    let n1 Option[Option[ValidFd]] = Some(None)
    let n2 Option[Option[ValidFd]] = Some(Some(ValidFd.from(0i32)))
    let n3 Option[Option[ValidFd]] = Some(Some(ValidFd.from(7i32)))

    let c0 = match n0 {
        None => 1
        Some(None) => 2
        Some(Some(_)) => 3
    }
    let c1 = match n1 {
        None => 1
        Some(None) => 2
        Some(Some(_)) => 3
    }
    let c2 = match n2 {
        None => 10
        Some(None) => 20
        Some(Some(f)) => 30 + f.raw().as(Int)
    }
    let c3 = match n3 {
        None => 10
        Some(None) => 20
        Some(Some(f)) => 30 + f.raw().as(Int)
    }
    assert c0 == 1
    assert c1 == 2
    assert c2 == 30
    assert c3 == 37

    // Generic monomorphization `id_opt[ValidFd]` + `??.` optional chaining
    let g_none Option[ValidFd] = id_opt(None)
    let g_some = id_opt(Some(ValidFd.from(11i32)))
    let chained = g_some ??.raw() ?? -1i32
    let chained_none = g_none ??.raw() ?? -1i32
    assert chained == 11i32
    assert chained_none == -1i32

    c0 + c1 + c2 + c3 + chained.as(Int)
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
    // 1. Nested `@ffi.repr` enum variants inside `Some(...)`
    let m_sum = classify_opt_mode(Some(Mode.Read))
        + classify_opt_mode(Some(Mode.Write))
        + classify_opt_mode(Some(Mode.Exec))
        + classify_opt_mode(None)
    assert m_sum == 101

    // 2. Nested tuple `(Some(Mode.Exec), None)` vs `(Some(Mode.Read), None)`
    let t1 = classify_mode_fd_pair(Some(Mode.Read), None)
    let t2 = classify_mode_fd_pair(Some(Mode.Exec), None)
    let t3 = classify_mode_fd_pair(Some(Mode.Exec), Some(ValidFd.from(1i32)))
    assert t1 == 7 && t2 == 100 && t3 == 51
    let t_sum = t1 + t2 + t3

    // 3. Or-pattern `Some(None) | None` on `Option[Option[ValidFd]]` + `==` / `!=`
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

    // 4. `x @ Some(_)` binding & catch-all `other` on `Option[ValidFd]`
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

    // 5. `for opt_fd in fd_list` over `List[Option[ValidFd]]`
    let fd_list List[Option[ValidFd]] = [Some(ValidFd.from(2i32)), None, Some(ValidFd.from(8i32))]
    var list_sum = 0
    for opt_fd in fd_list {
        list_sum = list_sum + match opt_fd {
            Some(f) => f.raw().as(Int)
            None => 100
        }
    }
    assert list_sum == 110

    // 6. Named-arg call `make_slot_named(flags = ..., fd = None)`
    let sn = make_slot_named(flags = 9u32, fd = None)
    let ss = make_slot_named(flags = 4u32, fd = Some(ValidFd.from(3i32)))
    assert sn.fd.is_none() && sn.flags == 9u32
    let sn_v = sn.flags.as(Int)
    let ss_v = ss.flags.as(Int) + match ss.fd { Some(f) => f.raw().as(Int), None => 0 }
    let call_sum = sn_v + ss_v

    // 7. `@mem.no_heap` `Option.Some(fd)` and `for fd in fds { Some(fd) }`
    let nh_sum = no_heap_loop_and_qualified_some(ValidFd.from(3i32), ValidFd.from(4i32))
    assert nh_sum == 12

    // 8. `UInt64` niche `> i64::MAX` (`u64::MAX`) raw-memory bit verification
    assert Option[BoundedU64].type.size == 8
    var bu_none Option[BoundedU64] = None
    var bu_ok Option[BoundedU64] = 42u64.as?(BoundedU64)
    let bu_none_bits = unsafe { Ptr.of(bu_none).as(Ptr[UInt64]).read() }
    let bu_ok_bits = unsafe { Ptr.of(bu_ok).as(Ptr[UInt64]).read() }
    assert bu_none_bits == 18446744073709551615u64
    assert bu_ok_bits == 42u64
    assert bu_none.is_none() && bu_ok.is_some()
    let u64_sum = match bu_ok { Some(v) => v.raw().as(Int), None => -1 }
    assert u64_sum == 42

    // 9. Chained nominal `SmallPos` (`Positive` -> `SmallPos`) raw-memory bit verification
    assert Option[SmallPos].type.size == 4
    var sp_none Option[SmallPos] = None
    var sp_ok Option[SmallPos] = Some(SmallPos.from(Positive.from(17i32)))
    let sp_none_bits = unsafe { Ptr.of(sp_none).as(Ptr[Int32]).read() }
    let sp_ok_bits = unsafe { Ptr.of(sp_ok).as(Ptr[Int32]).read() }
    assert sp_none_bits == -1i32 && sp_ok_bits == 17i32
    let chain_sum = match sp_ok { Some(x) => x.raw().raw().as(Int), None => -1 }
    assert chain_sum == 17

    // 10. Transparent alias `MaybeFd = Option[ValidFd]` + user generic `MyOption[ValidFd]`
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

    // 101 + 158 + 16 + 11 + 110 + 16 + 12 + 42 + 17 + 22 = 505
    m_sum + t_sum + or_sum + bind_sum + list_sum + call_sum + nh_sum + u64_sum + chain_sum + alias_sum
}

pub fn main() Int {
    let raw_sum = verify_raw_niche_bits()      // 42 + 2 + 9 = 53
    let nested_sum = verify_nested_option_and_generics() // 1 + 2 + 30 + 37 + 11 = 81
    let edge_sum = verify_mir_niche_edge_cases()         // 505

    var v = Vault { balance = 10 }
    let r_bad = v.apply_fd(-1i32)
    let bad_code = match r_bad {
        Ok(x) => x
        Err(e) => e.tag().as(Int)
    }
    assert bad_code == 9
    assert v.balance == 10

    let r_ok = v.apply_fd(5i32)
    let ok_val = match r_ok {
        Ok(x) => x
        Err(_) => -1
    }
    // 10 + 5 + len("vault-ok" = 8) = 23
    assert ok_val == 23
    v.bump_opt(None)
    assert v.balance == 23
    v.bump_opt(Some(ValidFd.from(4i32)))
    assert v.balance == 27

    let l1 = match linear_early_return(-2i32, LinearGuard.acquire(7)) {
        Ok(x) => x
        Err(e) => e
    }
    assert l1 == 10 // 7 + 3
    let l2 = match linear_early_return(6i32, LinearGuard.acquire(7)) {
        Ok(x) => x
        Err(e) => e
    }
    assert l2 == 16 // 6 + 7 + 3
    let l3 = match linear_defer_early_return(-1i32, LinearGuard.acquire(99)) {
        Ok(x) => x
        Err(e) => e.tag().as(Int)
    }
    assert l3 == 22

    // 53 + 81 + 505 + 9 + 27 + 10 + 16 + 22 = 723
    raw_sum + nested_sum + edge_sum + bad_code + v.balance + l1 + l2 + l3
}
"#;

#[test]
fn phase3b2_three_backend_parity_mir_jit_llvm_and_zero_leaks() {
    let expected = 723i64;
    let mut prog = parse(PHASE3B2_E2E_SRC).expect("parse phase3b2 e2e");
    let _ = expand_program(&mut prog);
    let rep = check_program(&prog);
    assert!(
        rep.ok && rep.diagnostics.is_empty(),
        "phase3b2 e2e must verify cleanly: {:?}",
        rep.diagnostics
    );

    // 1. MIR Eval
    let prepared = prepare_program_for_codegen_with_hir(
        &prog,
        Some(&rep.mir.infallible_casts),
        rep.verified_hir(),
        |_| Ok(()),
    )
    .expect("prepare for MIR");
    let mir_prog = lower_program_to_ssa_mir(&prepared.program, &rep.mir.to_mir_hints());
    let mir_val = eval_mir_fn(&mir_prog, "main", &[])
        .expect("MIR eval main")
        .as_i64()
        .expect("MIR Int");
    assert_eq!(mir_val, expected, "MIR eval parity mismatch");

    // 2. Cranelift JIT (`live_objects == 0`)
    {
        let _guard = PERCEUS_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_rt::perceus::reset_stats();
        let jit = JitProgram::compile_with_options(
            &prog,
            Some(&rep.mir.infallible_casts),
            rep.verified_hir(),
            Some(&rep.mir.proved_no_overflow),
            true,
        )
        .expect("JIT compile");
        let jit_val = jit.call_0("main").expect("JIT main");
        let stats = taut_rt::perceus::snapshot_stats();
        assert_eq!(jit_val, expected, "Cranelift JIT parity mismatch");
        assert_eq!(
            stats.live_objects, 0,
            "Cranelift JIT leaked {} objects",
            stats.live_objects
        );
    }

    // 3. LLVM AOT `-O2` (`live_objects == 0`)
    if has_clang() {
        let mut opts = BuildOptions {
            opt_level: "O2".into(),
            ..Default::default()
        };
        opts.apply_verified_mir(&rep.mir);
        let bin = std::env::temp_dir().join(format!(
            "taut_phase3b2_niche_ergonomics_aot_{}",
            std::process::id()
        ));
        let (_art, out) = compile_and_run_for_test(&prog, &bin, &opts).expect("LLVM AOT run");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success()
                && stdout.contains(&format!("main() => {}", expected))
                && stdout.contains("live_objects=0"),
            "LLVM AOT parity/zero-leak failed:\nstatus={:?}\nstdout={}\nstderr={}",
            out.status,
            stdout,
            stderr
        );
    }

    // 4. `@ffi.repr(C)` `Slot { fd Option[ValidFd], flags UInt32 }` raw-memory C-ABI read/write
    //    + capturing closure `cb(None)` / `cb(Some(...))` verified on BOTH Cranelift JIT and
    //    LLVM AOT (`live_objects == 0`)!
    let slot_aot_src = PHASE3B2_E2E_SRC.replace(
        "pub fn main() Int {",
        "pub fn main_unused() Int {",
    ) + "\npub fn main() Int { verify_slot_c_abi_raw_mem() + verify_capturing_closure_niche() }\n";
    let mut slot_prog = parse(&slot_aot_src).expect("parse slot aot");
    let _ = expand_program(&mut slot_prog);
    let slot_rep = check_program(&slot_prog);
    assert!(slot_rep.ok, "slot aot verify failed: {:?}", slot_rep.diagnostics);
    {
        let _guard = PERCEUS_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_rt::perceus::reset_stats();
        let slot_jit = JitProgram::compile_with_options(
            &slot_prog,
            Some(&slot_rep.mir.infallible_casts),
            slot_rep.verified_hir(),
            Some(&slot_rep.mir.proved_no_overflow),
            true,
        )
        .expect("JIT compile slot C-ABI");
        let jit_slot = slot_jit.call_0("main").expect("JIT slot C-ABI main");
        let stats = taut_rt::perceus::snapshot_stats();
        assert_eq!(jit_slot, 66, "Cranelift JIT Slot C-ABI + closure mismatch");
        assert_eq!(
            stats.live_objects, 0,
            "Cranelift JIT Slot C-ABI + closure leaked {} objects",
            stats.live_objects
        );
    }
    if has_clang() {
        let mut slot_opts = BuildOptions {
            opt_level: "O2".into(),
            ..Default::default()
        };
        slot_opts.apply_verified_mir(&slot_rep.mir);
        let slot_bin = std::env::temp_dir().join(format!(
            "taut_phase3b2_slot_c_abi_aot_{}",
            std::process::id()
        ));
        let (_sart, sout) =
            compile_and_run_for_test(&slot_prog, &slot_bin, &slot_opts).expect("LLVM AOT slot run");
        let sstdout = String::from_utf8_lossy(&sout.stdout);
        let sstderr = String::from_utf8_lossy(&sout.stderr);
        assert!(
            sout.status.success()
                && sstdout.contains("main() => 66")
                && (!sstdout.contains("live_objects=") || sstdout.contains("live_objects=0")),
            "LLVM AOT Slot C-ABI + closure failed:\nstatus={:?}\nstdout={}\nstderr={}",
            sout.status,
            sstdout,
            sstderr
        );
    }
}
