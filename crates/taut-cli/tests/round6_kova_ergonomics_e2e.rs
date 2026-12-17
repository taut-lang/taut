use std::fs;
use std::process::Command;

fn run_taut(args: &[&str]) -> std::process::Output {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    Command::new(taut_bin)
        .current_dir(repo_root)
        .env("TAUT_NO_DISK_CACHE", "1")
        .env("TAUT_NO_CACHE", "1")
        .args(args)
        .output()
        .expect("run taut")
}

#[test]
fn round6_kova_ergonomics_all_four_features_and_negative_controls() {
    let pid = std::process::id();
    let tmp = std::env::temp_dir().join(format!("taut_round6_ergo_{}", pid));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(tmp.join("ir")).unwrap();
    fs::write(
        tmp.join("taut.toml"),
        "[package]\nname = \"kova_ergo_sim\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();

    // =========================================================================
    // 1 + 2: @derive(FromRepr, Name) + quote match_arms + comptime for in match
    // =========================================================================
    fs::write(
        tmp.join("ir/op.taut"),
        r#"import std.ffi

@ffi.repr(UInt8)
@derive(FromRepr, Name)
pub enum KirOp {
    Add = 1
    Sub
    Mul = 10
    Div
    Ret = 250
}

@ffi.repr(UInt8)
@derive(FromRepr, Name)
pub enum RvOpcode {
    Load = 3
    OpImm = 19
    Op = 51
}

@derive(Name)
pub enum InstrKind {
    Const(Int)
    Nop
}

@ffi.repr(UInt8)
@derive(FromRepr, Name)
pub enum CustomNameOp {
    Load = 1
    Store = 2
}

impl CustomNameOp {
    pub pure fn name(self) Text {
        match self {
            CustomNameOp.Load => "custom_load"
            CustomNameOp.Store => "custom_store"
        }
    }
}
"#,
    )
    .unwrap();

    let main_file = tmp.join("main.taut");
    fs::write(
        &main_file,
        r#"import ir
import std.verify

const OP_SPECS List[(Text, Text, Int)] = [
    ("Add", "add", 1),
    ("Sub", "sub", 1),
    ("Mul", "mul", 3),
    ("Div", "div", 8),
    ("Ret", "ret", 2),
]

comptime fn typed_op_table() List[(ir.KirOp, Text)] {
    [
        (ir.KirOp.Add, "alu.add"),
        (ir.KirOp.Sub, "alu.sub"),
        (ir.KirOp.Mul, "alu.mul"),
        (ir.KirOp.Div, "alu.div"),
        (ir.KirOp.Ret, "ctrl.ret"),
    ]
}

comptime fn gen_cost_arms() Any {
    var out = []
    for row in OP_SPECS {
        out.push(quote match_arms {
            ir.KirOp.unquote_ident(row.0) => unquote(row.2)
        })
    }
    out
}

macro ret_arm(v, code) {
    quote match_arms {
        unquote(v) => unquote(code)
    }
}

pub pure fn op_mnemonic(op ir.KirOp) Text {
    match op {
        comptime for (vname, mnem, _cost) in OP_SPECS {
            ir.KirOp.unquote_ident(vname) => unquote(mnem)
        }
    }
}

pub pure fn op_qualified_label(op ir.KirOp) Text {
    match op {
        comptime for row in typed_op_table() {
            unquote(row.0) => unquote(row.1)
        }
    }
}

@deny(wildcard_match)
pub pure fn op_latency(op ir.KirOp) Int
    ensures result >= 1 && result <= 8
{
    match op {
        comptime { gen_cost_arms() }
    }
}

pub pure fn op_is_ret(op ir.KirOp) Int {
    match op {
        ret_arm!(ir.KirOp.Ret, 1)
        _ => 0
    }
}

// =========================================================================
// 3: Declarative `pack_bits[UInt32](...)` with 100% L0Fast (0 Z3) proofs!
// =========================================================================
pub alias RvReg = Int where 0 <= self && self <= 31
pub alias RvFunct3 = Int where 0 <= self && self <= 7
pub alias RvFunct7 = Int where 0 <= self && self <= 127
pub alias ArmImm19 = Int where -262144 <= self && self <= 262143

pub pure fn enc_rv32_r(funct7 RvFunct7, rs2 RvReg, rs1 RvReg, funct3 RvFunct3, rd RvReg) UInt32
    ensures ((result.as!(Int)) & 127) == 51
    ensures (((result.as!(Int)) >> 7) & 31) == rd
    ensures (((result.as!(Int)) >> 12) & 7) == funct3
    ensures (((result.as!(Int)) >> 15) & 31) == rs1
    ensures (((result.as!(Int)) >> 20) & 31) == rs2
    ensures (((result.as!(Int)) >> 25) & 127) == funct7
{
    pack_bits[UInt32](
        31..25: funct7,
        24..20: rs2,
        19..15: rs1,
        14..12: funct3,
        11..7: rd,
        6..0: 0x33,
    )
}

pub pure fn enc_rv32_enum(op ir.RvOpcode, rd RvReg) UInt32
    ensures ((result.as!(Int)) & 127) == (op.as!(Int))
    ensures (((result.as!(Int)) >> 7) & 31) == rd
{
    pack_bits[UInt32](
        11..7: rd,
        6..0: op,
    )
}

pub pure fn enc_a64_cbz(is_64 Bool, rel_insts ArmImm19, rt RvReg) UInt32
    ensures (((result.as!(Int)) >> 31) & 1) == (is_64.as!(Int))
    ensures (((result.as!(Int)) >> 24) & 127) == 52
    ensures (((result.as!(Int)) >> 5) & 524287) == (rel_insts & 524287)
    ensures ((result.as!(Int)) & 31) == rt
{
    pack_bits[UInt32](
        31: is_64,
        30..24: 0x34,
        23..5: rel_insts,
        4..0: rt,
    )
}

// =========================================================================
// 4: `if let`, `let ... else` (multiline + record pattern), and `?`
// =========================================================================
pub record Pair {
    tag Int
    val Int
}

pub pure fn narrow_pair(p Pair) Int
    requires p.val >= 10 && p.val <= 100
    ensures result == 0 || result >= 17
{
    let Pair { tag = 7, val } = p else {
        return 0
    }
    assert p.tag == 7
    p.tag + val
}

pub pure fn parse_and_double(raw Int) Result[Int, Text] {
    let op = match ir.KirOp.from_int(raw) {
        Some(v) => Ok(v)
        None => Err("bad_op")
    }
    let decoded = op?
    Ok(op_latency(decoded) * 2)
}

pub pure fn control_flow_demo(raw Int, p Pair) Int {
    let Ok(doubled) = parse_and_double(raw)
    else {
        return -1
    }
    let Pair { tag = 7, val } = p else {
        return -2
    }
    var bonus = 0
    if let Some(op) = ir.KirOp.from_int(raw) {
        if op.name() == "Mul" {
            bonus = 10
        }
    }
    doubled + val + bonus
}

pub fn main() Int {
    // 1. @derive(FromRepr, Name)
    let Some(op_mul) = ir.KirOp.from_int(10) else {
        return -10
    }
    let Some(op_sub) = ir.KirOp.from_int(2) else {
        return -11
    }
    let Some(op_ret) = ir.KirOp.from_int(250) else {
        return -12
    }
    assert ir.KirOp.from_int(99).is_none()
    assert op_mul.name() == "Mul"
    assert op_sub.name() == "Sub"
    assert op_ret.name() == "Ret"
    assert ir.InstrKind.Const(42).name() == "Const"
    assert ir.InstrKind.Nop.name() == "Nop"
    assert ir.CustomNameOp.Load.name() == "custom_load"
    assert ir.CustomNameOp.Store.name() == "custom_store"

    // 2. quote match_arms + comptime for + macro! inside match
    assert op_mnemonic(op_mul) == "mul"
    assert op_mnemonic(op_ret) == "ret"
    assert op_qualified_label(op_sub) == "alu.sub"
    assert op_latency(op_mul) == 3
    assert op_latency(ir.KirOp.Div) == 8
    assert op_is_ret(op_ret) == 1
    assert op_is_ret(op_mul) == 0

    // 3. pack_bits exact bit-level output
    // RV32 SUB x3, x1, x2: funct7=0x20, rs2=2, rs1=1, funct3=0, rd=3, op=0x33
    // = (0x20 << 25) | (2 << 20) | (1 << 15) | (3 << 7) | 0x33 = 0x402081b3 = 1075872179
    let rv_sub = enc_rv32_r(0x20, 2, 1, 0, 3)
    assert (rv_sub.as!(Int)) == 1075872179
    let rv_en = enc_rv32_enum(ir.RvOpcode.Op, 3)
    assert ((rv_en.as!(Int)) & 127) == 51
    assert (((rv_en.as!(Int)) >> 7) & 31) == 3
    let cbz = enc_a64_cbz(true, -4, 5)
    assert (((cbz.as!(Int)) >> 31) & 1) == 1
    assert (((cbz.as!(Int)) >> 24) & 127) == 52
    assert (((cbz.as!(Int)) >> 5) & 524287) == ((-4) & 524287)
    assert ((cbz.as!(Int)) & 31) == 5

    // 4. if let / let ... else / ? + formal branch narrowing
    let p_ok = Pair { tag = 7, val = 26 }
    let p_bad = Pair { tag = 9, val = 26 }
    assert narrow_pair(p_ok) == 33
    assert narrow_pair(p_bad) == 0
    assert control_flow_demo(10, p_ok) == 42
    assert control_flow_demo(99, p_ok) == -1
    assert control_flow_demo(10, p_bad) == -2
    42
}
"#,
    )
    .unwrap();

    // A. `taut check --emit-proofs` passes with ZERO L1-Z3 calls (100% L0Fast) and exports
    //    independently auditable `KernelRule::BvBoundsUnsat` proof bundles!
    let proof_dir = tmp.join("proofs_out");
    let chk = run_taut(&[
        "check",
        main_file.to_str().unwrap(),
        "--emit-proofs",
        proof_dir.to_str().unwrap(),
    ]);
    let chk_out = String::from_utf8_lossy(&chk.stdout);
    let chk_err = String::from_utf8_lossy(&chk.stderr);
    assert!(
        chk.status.success(),
        "taut check --emit-proofs failed:\nstdout:\n{}\nstderr:\n{}",
        chk_out,
        chk_err
    );
    assert!(
        chk_out.contains("0 L1-Z3"),
        "expected 100% L0Fast (0 L1-Z3) on pack_bits & exhaustive comptime match, got:\n{}",
        chk_out
    );
    // Replay exported proof bundle through BOTH Rust `taut verify-proofs` AND zero-dep Python kernel!
    let vp = run_taut(&["verify-proofs", proof_dir.to_str().unwrap()]);
    assert!(
        vp.status.success(),
        "taut verify-proofs failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&vp.stdout),
        String::from_utf8_lossy(&vp.stderr)
    );
    let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let py_audit = Command::new("python3")
        .current_dir(repo_root)
        .arg("scripts/audit_proof_kernel_independent.py")
        .arg(&proof_dir)
        .output()
        .expect("run python independent kernel auditor");
    let py_out = String::from_utf8_lossy(&py_audit.stdout);
    assert!(
        py_audit.status.success() && py_out.contains("bv_bounds_unsat="),
        "Python independent kernel auditor failed:\nstdout:\n{}\nstderr:\n{}",
        py_out,
        String::from_utf8_lossy(&py_audit.stderr)
    );

    // B. Execute on MIR, Cranelift JIT, and LLVM AOT — all return 42 with live_objects=0!
    for backend in ["mir", "jit", "aot"] {
        let out = run_taut(&["run", "--backend", backend, main_file.to_str().unwrap()]);
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success() && stdout.contains("main() => 42"),
            "backend `{}` failed:\nstdout:\n{}\nstderr:\n{}",
            backend,
            stdout,
            stderr
        );
        if backend != "mir" {
            assert!(
                stdout.contains("live_objects=0"),
                "backend `{}` leaked objects:\n{}",
                backend,
                stdout
            );
        }
    }

    // C. Verify LLVM IR emits `switch` jump tables for derived `from_int`/`name` & comptime match!
    let ll_path = tmp.join("main.ll");
    let build_ll = run_taut(&[
        "build",
        main_file.to_str().unwrap(),
        "--emit-llvm",
        ll_path.to_str().unwrap(),
        "-o",
        tmp.join("main_bin").to_str().unwrap(),
    ]);
    assert!(
        build_ll.status.success(),
        "emit-llvm failed:\n{}",
        String::from_utf8_lossy(&build_ll.stderr)
    );
    let ll = fs::read_to_string(&ll_path).unwrap();
    let switch_count = ll.matches("switch i").count();
    assert!(
        switch_count >= 4,
        "expected >= 4 LLVM switch jump tables (from_int/name/comptime match), found {}",
        switch_count
    );

    // D. Verify `taut fmt` formats cleanly, is strictly idempotent (`fmt --check`),
    //    and preserves 100% L0Fast (0 L1-Z3) semantics!
    let fmt_run = run_taut(&["fmt", main_file.to_str().unwrap()]);
    assert!(
        fmt_run.status.success(),
        "taut fmt failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&fmt_run.stdout),
        String::from_utf8_lossy(&fmt_run.stderr)
    );
    let fmt_out = run_taut(&["fmt", "--check", main_file.to_str().unwrap()]);
    assert!(
        fmt_out.status.success(),
        "taut fmt --check (idempotence) failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&fmt_out.stdout),
        String::from_utf8_lossy(&fmt_out.stderr)
    );
    let chk_after_fmt = run_taut(&["check", main_file.to_str().unwrap()]);
    assert!(
        chk_after_fmt.status.success()
            && String::from_utf8_lossy(&chk_after_fmt.stdout).contains("0 L1-Z3"),
        "taut check after taut fmt regressed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&chk_after_fmt.stdout),
        String::from_utf8_lossy(&chk_after_fmt.stderr)
    );

    // D2. Verify `@derive(FromRepr, Name)` via `import std.core` (`std/core/ops.taut` `@derive_impl`)!
    let core_dir = tmp.join("std_core_pkg");
    fs::create_dir_all(&core_dir).unwrap();
    let core_file = core_dir.join("with_std_core.taut");
    fs::write(
        &core_file,
        r#"import std.core
import std.ffi

@ffi.repr(UInt8)
@derive(FromRepr, Name)
pub enum CoreOp {
    Nop = 0
    Add = 7
    Halt = 255
}

pub fn main() Int {
    let Some(a) = CoreOp.from_int(7) else {
        return -1
    }
    assert CoreOp.from_int(42).is_none()
    assert a.name() == "Add"
    assert CoreOp.Halt.name() == "Halt"
    42
}
"#,
    )
    .unwrap();
    let core_run = run_taut(&["run", "--backend", "jit", core_file.to_str().unwrap()]);
    assert!(
        core_run.status.success()
            && String::from_utf8_lossy(&core_run.stdout).contains("main() => 42")
            && String::from_utf8_lossy(&core_run.stdout).contains("live_objects=0"),
        "with_std_core @derive(FromRepr, Name) failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&core_run.stdout),
        String::from_utf8_lossy(&core_run.stderr)
    );

    // E. Negative controls (all MUST fail closed!)
    let neg_cases: &[(&str, &str, &str)] = &[
        (
            "neg_missing_arm.taut",
            r#"
pub enum SmallOp { A B C }
const PARTIAL List[(Text, Int)] = [("A", 1), ("B", 2)]
pub pure fn f(op SmallOp) Int {
    match op {
        comptime for (n, v) in PARTIAL {
            SmallOp.unquote_ident(n) => unquote(v)
        }
    }
}
"#,
            "E0301",
        ),
        (
            "neg_comptime_arm_ensures.taut",
            r#"
pub enum SmallOp { A B }
const BAD_COST List[(Text, Int)] = [("A", 1), ("B", 9)]
pub pure fn f(op SmallOp) Int
    ensures result >= 1 && result <= 4
{
    match op {
        comptime for (n, v) in BAD_COST {
            SmallOp.unquote_ident(n) => unquote(v)
        }
    }
}
"#,
            "V100",
        ),
        (
            "neg_unquote_ident_inject.taut",
            r#"
pub enum SmallOp { A }
const BAD List[(Text, Int)] = [("A => 0\n_ ", 1)]
pub pure fn f(op SmallOp) Int {
    match op {
        comptime for (n, v) in BAD {
            SmallOp.unquote_ident(n) => unquote(v)
        }
    }
}
"#,
            "invalid identifier",
        ),
        (
            "neg_from_repr_payload.taut",
            r#"
@derive(FromRepr)
pub enum BadPayload {
    Wrap(Int)
    Empty
}
pub fn main() Int { 0 }
"#,
            "E0216",
        ),
        (
            "neg_from_repr_record.taut",
            r#"
import std.core
@derive(FromRepr)
pub record BadRec { x Int }
pub fn main() Int { 0 }
"#,
            "E0216",
        ),
        (
            "neg_pack_overlap.taut",
            r#"
pub pure fn bad(a Int, b Int) UInt32 {
    pack_bits[UInt32](31..24: a, 24..20: b)
}
"#,
            "overlaps",
        ),
        (
            "neg_pack_reversed.taut",
            r#"
pub pure fn bad(a Int) UInt32 {
    pack_bits[UInt32](20..24: a)
}
"#,
            "hi >= lo",
        ),
        (
            "neg_pack_oob.taut",
            r#"
pub pure fn bad(a Int) UInt32 {
    pack_bits[UInt32](32..28: a)
}
"#,
            "out of bounds",
        ),
        (
            "neg_pack_const_overflow.taut",
            r#"
pub pure fn bad() UInt32 {
    pack_bits[UInt32](14..12: 8)
}
"#,
            "does not fit",
        ),
        (
            "neg_pack_unrefined_ensures.taut",
            r#"
pub pure fn bad(rd Int) UInt32
    ensures (((result.as!(Int)) >> 7) & 31) == rd
{
    pack_bits[UInt32](11..7: rd, 6..0: 0x33)
}
"#,
            "V100",
        ),
        (
            "neg_pack_enum_truncation.taut",
            r#"
import std.ffi
@ffi.repr(UInt8)
pub enum BigOp {
    Low = 1
    High = 250
}
pub pure fn bad(op BigOp) UInt32
    ensures ((result.as!(Int)) & 127) == (op.as!(Int))
{
    pack_bits[UInt32](6..0: op)
}
"#,
            "unproved `ensures`",
        ),
        (
            "neg_let_else_off_by_one.taut",
            r#"
pub record Pair2 { tag Int
 val Int }
pub pure fn bad_narrow(p Pair2) Int
    requires p.val >= 10 && p.val <= 100
    ensures result == 0 || result >= 18
{
    let Pair2 { tag = 7, val } = p else {
        return 0
    }
    p.tag + val
}
"#,
            "V100",
        ),
        (
            "neg_let_else_non_diverging.taut",
            r#"
pub pure fn bad_else(o Option[Int]) Int {
    let Some(x) = o else {
        let _y = 1
    }
    x
}
"#,
            "must diverge",
        ),
    ];

    for (idx, (fname, src, expect_substr)) in neg_cases.iter().enumerate() {
        let ndir = tmp.join(format!("neg_{}", idx));
        fs::create_dir_all(&ndir).unwrap();
        let p = ndir.join(fname);
        fs::write(&p, src).unwrap();
        let out = run_taut(&["check", p.to_str().unwrap()]);
        let combined = format!(
            "{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(
            !out.status.success() && combined.contains(expect_substr),
            "negative control `{}` expected failure containing `{}`, got status={:?}\n{}",
            fname,
            expect_substr,
            out.status.code(),
            combined
        );
    }

    let _ = fs::remove_dir_all(&tmp);
}
