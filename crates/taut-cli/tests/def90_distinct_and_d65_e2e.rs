//! PR-C1 Regression Suite:
//! - DEF-90: Flat-POD `List[PodRecord]` width-aware copy (`xs[i] = xs[j]`, `ys.push(xs[j])`) across 4 backends
//! - DEF-96: `@distinct` inherent `add`/`sub`/`mul`/`neg`/`eq` never hijacking primitive `Int` ops across 4 backends
//! - DEF-87, DEF-88, DEF-91, DEF-92, DEF-94, DEF-95, DEF-97, DEF-98, DEF-99: `@distinct` verifier closure (+ & -)
//! - D-65: Automatic `where` invariant restoration & retired `mutate` hard keyword (`36 -> 35`) (+ & -)

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn taut_bin() -> &'static str {
    env!("CARGO_BIN_EXE_taut")
}

fn unique_tmp(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "taut_def90_d65_e2e_{}_{}",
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

fn run_four_backends(path: &Path, expected_stdout: &str) {
    let mut backends = vec!["mir", "jit", "aot"];
    if kova_available() {
        backends.push("kova");
    }
    for backend in backends {
        let out = Command::new(taut_bin())
            .args(["run", "--backend", backend])
            .arg(path)
            .env("TAUT_NO_CACHE", "1")
            .env("TAUT_NO_DISK_CACHE", "1")
            .output()
            .unwrap_or_else(|e| panic!("failed to run --backend {}: {}", backend, e));
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "backend `{}` failed (status={:?}):\nstdout:\n{}\nstderr:\n{}",
            backend,
            out.status,
            stdout,
            stderr
        );
        assert!(
            stdout.lines().any(|l| l.trim() == expected_stdout),
            "backend `{}` output mismatch (expected line `{}`):\nstdout:\n{}\nstderr:\n{}",
            backend,
            expected_stdout,
            stdout,
            stderr
        );
    }
}

fn check_src(dir: &Path, name: &str, src: &str) -> (bool, String) {
    let p = dir.join(name);
    fs::write(&p, src).expect("write taut file");
    let out = Command::new(taut_bin())
        .args(["check"])
        .arg(&p)
        .env("TAUT_NO_CACHE", "1")
        .env("TAUT_NO_DISK_CACHE", "1")
        .output()
        .expect("run taut check");
    let combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    (out.status.success(), combined)
}

#[test]
fn def90_flat_pod_list_copy_width_aware_four_backend_parity() {
    let dir = unique_tmp("def90");
    let src = r#"import std.os.io

@distinct @derive(Eq, Ord)
pub type RegId = Int32 where self >= -1

// Packed 24-byte flat-POD record (6 x Int32, mixing raw Int32 + @distinct Int32)
pub record MirInst {
    op Int32
    dst RegId
    src1 RegId
    src2 RegId
    imm Int32
    flags Int32
}

// Mixed narrow-scalar POD record (Int8, UInt16, Int32, Float32, Bool)
pub record NarrowRec {
    tag Int8
    port UInt16
    code Int32
    weight Float32
    active Bool
}

pub fn make_inst(k Int32) MirInst
    requires k >= 0i32 && k < 100i32
{
    MirInst {
        op = k * 10i32 + 1i32,
        dst = RegId.from(k * 10i32 + 2i32),
        src1 = RegId.from(k * 10i32 + 3i32),
        src2 = RegId.from(k * 10i32 + 4i32),
        imm = k * 10i32 + 5i32,
        flags = k * 10i32 + 6i32,
    }
}

pub fn inst_hash(m MirInst) Int {
    (m.op as Int) * 1 + (m.dst.raw() as Int) * 7 + (m.src1.raw() as Int) * 13
        + (m.src2.raw() as Int) * 19 + (m.imm as Int) * 29 + (m.flags as Int) * 37
}

pub fn main() Int {
    var xs List[MirInst] = []
    var i Int32 = 0i32
    while i < 8i32 invariant i >= 0i32 && i <= 8i32 && len(xs) == (i as Int) {
        xs.push(make_inst(i))
        i += 1i32
    }

    // Direct flat-POD element-to-element copy (`xs[i] = xs[j]`): DEF-90 reproducer!
    xs[2] = xs[5]
    // Indirect temp copy (`let tmp = xs[j]; xs[i] = tmp`)
    let tmp = xs[6]
    xs[4] = tmp
    // Push copied element into another flat-POD list (`ys.push(xs[j])`)
    var ys List[MirInst] = []
    ys.push(xs[1])
    ys.push(xs[2])
    ys.push(xs[4])

    // Verify zero corruption of neighbors xs[1], xs[3], xs[5], xs[7] AND exact copied slots xs[2], xs[4]
    let ok_neighbors = inst_hash(xs[1]) == inst_hash(make_inst(1i32))
        && inst_hash(xs[3]) == inst_hash(make_inst(3i32))
        && inst_hash(xs[5]) == inst_hash(make_inst(5i32))
        && inst_hash(xs[7]) == inst_hash(make_inst(7i32))
    let ok_copies = inst_hash(xs[2]) == inst_hash(make_inst(5i32))
        && inst_hash(xs[4]) == inst_hash(make_inst(6i32))
        && inst_hash(ys[0]) == inst_hash(make_inst(1i32))
        && inst_hash(ys[1]) == inst_hash(make_inst(5i32))
        && inst_hash(ys[2]) == inst_hash(make_inst(6i32))

    // Also test mixed narrow scalar POD record copy (`Int8`, `UInt16`, `Int32`, `Float32`, `Bool`)
    var ns List[NarrowRec] = [
        NarrowRec { tag = 1i8, port = 80u16, code = 100i32, weight = 1.5, active = true },
        NarrowRec { tag = 2i8, port = 443u16, code = 200i32, weight = 2.5, active = false },
        NarrowRec { tag = 3i8, port = 8080u16, code = 300i32, weight = 3.5, active = true },
        NarrowRec { tag = 4i8, port = 9000u16, code = 400i32, weight = 4.5, active = false },
    ]
    ns[1] = ns[3]
    let ok_narrow = ns[0].port == 80u16 && ns[0].code == 100i32 && ns[0].active
        && ns[1].tag == 4i8 && ns[1].port == 9000u16 && ns[1].code == 400i32 && !ns[1].active
        && ns[2].tag == 3i8 && ns[2].port == 8080u16 && ns[2].code == 300i32 && ns[2].active

    io.println(f"ok={ok_neighbors && ok_copies && ok_narrow}")
    0
}
"#;
    let p = dir.join("def90.taut");
    fs::write(&p, src).expect("write def90.taut");
    run_four_backends(&p, "ok=true");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn def96_distinct_inherent_arith_methods_never_hijack_primitives_four_backend_parity() {
    let dir = unique_tmp("def96");
    let src = r#"import std.os.io

@distinct @derive(Eq, Ord, Hash)
pub type Off = Int

impl Off {
    pub pure fn add(self, d Int) Off {
        Off.from(self.raw() + d)
    }
    pub pure fn sub(self, d Int) Off {
        Off.from(self.raw() - d)
    }
    pub pure fn mul(self, k Int) Off {
        Off.from(self.raw() * k)
    }
    pub pure fn neg(self) Off {
        Off.from(-self.raw())
    }
    pub pure fn eq(self, other Int) Bool {
        self.raw() == other
    }
}

@distinct @derive(Eq, Ord, Add)
pub type Delta = Int

impl Delta {
    pub pure fn add(self, step Int) Delta {
        Delta.from(self.raw() + step)
    }
}

pub pure fn unrelated_int_math(a Int, b Int, c Int) Int {
    a + b * c - 1
}

pub fn main() Int {
    let a = Off.from(10).add(5).sub(3).mul(2)
    let neg_a = a.neg()
    let eq_ok = a.eq(24) && (a == Off.from(24))
    let d_sum = Delta.from(10) + Delta.from(20)
    let d_step = d_sum.add(7)
    let plain = unrelated_int_math(3, 4, 5)
    io.println(f"a={a.raw()} neg={neg_a.raw()} eq={eq_ok} d={d_step.raw()} plain={plain}")
    0
}
"#;
    let p = dir.join("def96.taut");
    fs::write(&p, src).expect("write def96.taut");
    run_four_backends(&p, "a=24 neg=-24 eq=true d=37 plain=22");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn def87_through_def99_distinct_verifier_positive_and_negative_controls() {
    let dir = unique_tmp("def87_99");

    // 1. Positive suite covering ALL 9 verifier defects (DEF-87, 88, 91, 92, 94, 95, 97, 98, 99)
    let pos_src = r#"
@distinct @derive(Eq, Ord, Hash)
pub type BlockId = Int32 where self >= -1

@distinct @derive(Eq, Ord, Hash)
pub type Port = Int where self >= 1 && self <= 65535

@distinct @derive(Eq, Ord, Hash)
pub type DwarfVer = Int where self >= 2 && self <= 5

@distinct @derive(Eq, Ord, Hash)
pub type Amd64GprId = Int where self >= -1 && self <= 15

// DEF-87: method/fn `requires` calling `self.raw()` and param `bb.raw()`
impl BlockId {
    pub pure fn checked_next(self) Int32
        requires self.raw() >= 0i32 && self.raw() < 1000i32
    {
        self.raw() + 1i32
    }
}

pub pure fn require_nonneg_block(bb BlockId) Int32
    requires bb.raw() >= 0i32
{
    bb.raw()
}

pub pure fn test_def87(x Int32) Int32
    requires x >= 0i32 && x < 500i32
{
    let b = BlockId.from(x)
    b.checked_next() + require_nonneg_block(b)
}

// DEF-88: closure capturing refined `@distinct` variable preserves `where` invariant
pub pure fn take_port(p Port) Int { p.raw() }

pub fn test_def88() Int {
    let p = Port.from(80)
    let f = || { take_port(p) }
    f()
}

// DEF-91: plain record with `@distinct ... where` field does NOT escalate sibling writes
pub record DwarfState {
    ver DwarfVer
    offset Int
}

pub fn test_def91(inout st DwarfState) {
    st.offset = st.offset + 4
}

// DEF-92: Law of Exclusivity treats `@distinct` over Copy scalar as Copy
pub record EmitCtx {
    ret_width BlockId
    bytes_emitted Int
}

pub fn emit_with_width(inout ec EmitCtx, w BlockId) {
    ec.bytes_emitted = ec.bytes_emitted + (w.raw() as Int)
}

pub fn test_def92(inout ec EmitCtx) {
    emit_with_width(ec, ec.ret_width)
}

// DEF-94: record `where` calling `.raw()` on a `@distinct` field
pub record SealedBlockToken {
    block_id BlockId
} where block_id.raw() >= 0i32

pub pure fn test_def94(x Int32) SealedBlockToken
    requires x >= 0i32
{
    SealedBlockToken { block_id = BlockId.from(x) }
}

// DEF-95: passing indexed record field of refined `@distinct` type directly as call arg
pub record LoopInfo {
    header BlockId
}

pub pure fn use_block(b BlockId) Int32 { b.raw() }

pub pure fn test_def95(loops List[LoopInfo], cur_in Int) Int32
    requires cur_in >= 0 && cur_in < len(loops)
{
    use_block(loops[cur_in].header)
}

// DEF-97: inline `T.from(callee(...))` propagates callee `ensures`
pub pure fn compute_valid_gpr(k Int) Int
    ensures result >= -1 && result <= 15
{
    if k >= 0 && k <= 15 { k } else { -1 }
}

pub pure fn test_def97(k Int) Amd64GprId {
    Amd64GprId.from(compute_valid_gpr(k))
}

// DEF-98: `ensures result.idx.raw() >= -1 && result.idx.raw() <= 15` on Record with `@distinct` field
pub record GprInfo {
    idx Amd64GprId
    is_ext Bool
}

pub pure fn amd64_gpr_info(name Text) GprInfo
    ensures result.idx.raw() >= -1 && result.idx.raw() <= 15
{
    if name == "rax" {
        GprInfo { idx = Amd64GprId.from(0), is_ext = false }
    } else if name == "r8" {
        GprInfo { idx = Amd64GprId.from(8), is_ext = true }
    } else {
        GprInfo { idx = Amd64GprId.from(-1), is_ext = false }
    }
}

// DEF-99: passing `amd64_gpr_info(name).idx` AND returning `match` of refined `@distinct` arms
pub pure fn use_gpr(g Amd64GprId) Int { g.raw() }

pub pure fn test_def99_call_field(name Text) Int {
    use_gpr(amd64_gpr_info(name).idx)
}

pub pure fn test_def99_match_return(name Text) Amd64GprId {
    match name {
        "rax" => Amd64GprId.from(0)
        "rbx" => Amd64GprId.from(3)
        _ => Amd64GprId.from(-1)
    }
}
"#;
    let (ok, out) = check_src(&dir, "pos_def87_99.taut", pos_src);
    assert!(ok, "DEF-87..99 positive suite MUST verify cleanly:\n{}", out);

    // 2. Negative controls proving zero soundness regression:
    let neg_cases: &[(&str, &str, &str)] = &[
        (
            "neg_def87.taut",
            r#"
@distinct @derive(Eq)
pub type BlockId = Int32 where self >= -1
pub pure fn need_nonneg(bb BlockId) Int32 requires bb.raw() >= 0i32 { bb.raw() }
pub pure fn bad() Int32 { need_nonneg(BlockId.from(-1i32)) }
"#,
            "E0440",
        ),
        (
            "neg_def94.taut",
            r#"
@distinct @derive(Eq)
pub type BlockId = Int32 where self >= -1
pub record SealedBlockToken { block_id BlockId } where block_id.raw() >= 0i32
pub pure fn bad() SealedBlockToken { SealedBlockToken { block_id = BlockId.from(-1i32) } }
"#,
            "E0414",
        ),
        (
            "neg_def97.taut",
            r#"
@distinct @derive(Eq)
pub type Amd64GprId = Int where self >= -1 && self <= 15
pub pure fn unbounded(k Int) Int { k }
pub pure fn bad(k Int) Amd64GprId { Amd64GprId.from(unbounded(k)) }
"#,
            "E0412",
        ),
        (
            "neg_def98.taut",
            r#"
@distinct @derive(Eq)
pub type Amd64GprId = Int where self >= -1 && self <= 15
pub record GprInfo { idx Amd64GprId }
pub pure fn bad(flag Bool) GprInfo
    ensures result.idx.raw() >= 0
{
    if flag { GprInfo { idx = Amd64GprId.from(0) } } else { GprInfo { idx = Amd64GprId.from(-1) } }
}
"#,
            "V1004",
        ),
        (
            "neg_def95_nominal_isolation.taut",
            r#"
@distinct @derive(Eq)
pub type BlockId = Int32 where self >= -1
pub pure fn use_block(b BlockId) Int32 { b.raw() }
pub pure fn bad() Int32 { use_block(-5i32) }
"#,
            "E0205",
        ),
    ];
    for (fname, src, expected_code) in neg_cases {
        let (ok, out) = check_src(&dir, fname, src);
        assert!(
            !ok && out.contains(expected_code),
            "negative control `{}` MUST fail with {}, got ok={}:\n{}",
            fname,
            expected_code,
            ok,
            out
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn d65_auto_where_restoration_and_retired_mutate_positive_and_negative() {
    let dir = unique_tmp("d65");

    // 1. Positive E2E across all 4 backends:
    //    - multi-field `record ... where` updates on `var`, `inout`, `inout self`, `if`/`else`,
    //      and paired `inout` field calls (`self.keys.push(k); self.vals.push(v)`) with ZERO `mutate`
    //    - `mutate` used freely as an ordinary function, parameter, and variable identifier!
    let pos_src = r#"import std.os.io

pub record Account {
    avail Int
    reserved Int
    total Int
} where avail >= 0 && reserved >= 0 && avail + reserved == total

impl Account {
    pub pure fn reserve(inout self, amt Int) Bool
        requires amt >= 0
        ensures !result || (self.avail == old(self.avail) - amt && self.reserved == old(self.reserved) + amt)
        ensures result || (self.avail == old(self.avail) && self.reserved == old(self.reserved))
    {
        if self.avail >= amt {
            self.avail -= amt
            self.reserved += amt
            true
        } else {
            false
        }
    }
}

pub record PairVec {
    keys List[Int]
    vals List[Int]
} where len(keys) == len(vals)

impl PairVec {
    pub pure fn push_pair(inout self, k Int, v Int) {
        self.keys.push(k)
        self.vals.push(v)
    }
}

pub pure fn transfer_local(inout a Account, amt Int)
    requires amt >= 0 && a.avail >= amt
    ensures a.avail == old(a.avail) - amt && a.reserved == old(a.reserved) + amt
{
    a.avail -= amt
    a.reserved += amt
}

// `mutate` is now an ordinary identifier (`35` core hard keywords)!
pub pure fn mutate(mutate Int) Int {
    let res = mutate + 10
    res
}

pub fn main() Int {
    var acc = Account { avail = 100, reserved = 0, total = 100 }
    let ok = acc.reserve(30)
    if acc.avail >= 20 {
        transfer_local(acc, 20)
    }
    // Direct local multi-field mutation with zero `mutate` block:
    if acc.reserved >= 10 {
        acc.avail += 10
        acc.reserved -= 10
    }
    var pv = PairVec { keys = [], vals = [] }
    pv.push_pair(1, 10)
    pv.push_pair(2, 20)
    let m = mutate(32)
    io.println(f"ok={ok} avail={acc.avail} res={acc.reserved} pv={len(pv.keys)} m={m}")
    0
}
"#;
    let p = dir.join("d65_pos.taut");
    fs::write(&p, pos_src).expect("write d65_pos.taut");
    run_four_backends(&p, "ok=true avail=60 res=40 pv=2 m=42");

    // 2. Negative controls: retired syntax, broken exit, broken early return, broken block scope,
    //    broken escape before restore, broken closure capture!
    let neg_cases: &[(&str, &str, &str)] = &[
        (
            "d65_retired_mutate_syntax.taut",
            r#"
pub record R { a Int, b Int } where a <= b
pub fn f(inout r R) {
    mutate r { r.a = 1; r.b = 2 }
}
"#,
            "D-65",
        ),
        (
            "d65_broken_exit.taut",
            r#"
pub record Account { avail Int, reserved Int, total Int } where avail >= 0 && reserved >= 0 && avail + reserved == total
pub fn bad(inout a Account) {
    a.avail += 5
}
"#,
            "E0421",
        ),
        (
            "d65_broken_early_return.taut",
            r#"
pub record Account { avail Int, reserved Int, total Int } where avail >= 0 && reserved >= 0 && avail + reserved == total
pub fn bad(inout a Account, flag Bool) Int {
    a.avail += 5
    if flag { return 1 }
    a.total += 5
    0
}
"#,
            "E0421",
        ),
        (
            "d65_broken_block_local.taut",
            r#"
pub record Ordered { lo Int, hi Int } where lo <= hi
pub fn bad() Int {
    if true {
        var o = Ordered { lo = 1, hi = 5 }
        o.lo = 10
    }
    0
}
"#,
            "E0421",
        ),
        (
            "d65_broken_escape.taut",
            r#"
pub record Ordered { lo Int, hi Int } where lo <= hi
pub pure fn read_lo(o Ordered) Int { o.lo }
pub fn bad(inout o Ordered) Int {
    o.lo = 20
    let x = read_lo(o)
    o.hi = 30
    x
}
"#,
            "E0502",
        ),
        (
            "d65_broken_closure_capture.taut",
            r#"
pub record Ordered { lo Int, hi Int } where lo <= hi
pub pure fn read_lo(o Ordered) Int { o.lo }
pub fn bad(inout o Ordered) Int {
    o.lo = 20
    let f = || { read_lo(o) }
    o.hi = 30
    f()
}
"#,
            "E0502",
        ),
    ];
    for (fname, src, expected) in neg_cases {
        let (ok, out) = check_src(&dir, fname, src);
        assert!(
            !ok && out.contains(expected),
            "D-65 negative control `{}` MUST fail with `{}`, got ok={}:\n{}",
            fname,
            expected,
            ok,
            out
        );
    }

    let _ = fs::remove_dir_all(&dir);
}
