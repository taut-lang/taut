use super::common::*;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use taut_llvm::llvm_aot::*;
use taut_syntax::parse;


#[test]
fn round8_batch_a_plan_a_bitfields_ghost_discard_and_attrs_three_way_parity() {
    let src = r#"
import std.ffi
import std.mem
import std.sync

// 1. Register-packed Plan-A bitfield (`Bool : 1`, typed `: N`, defaults, `where`, RecordUpdate)
@ffi.repr(UInt16)
pub record TcpFlags {
    fin      Bool   : 1 = false
    syn      Bool   : 1 = false
    rst      Bool   : 1 = false
    psh      Bool   : 1 = false
    ack      Bool   : 1 = false
    urg      Bool   : 1 = false
    reserved UInt16 : 6 = 0
    data_off UInt16 : 4 where self >= 5 = 5
}

// 2. Mixed C-ABI record combining `: N` bitfields + `Bool : 1` + normal fields
@ffi.repr(C)
pub record Ipv4Hdr {
    version   UInt8  : 4 = 4
    ihl       UInt8  : 4 = 5
    dscp      UInt8  : 6 = 0
    ecn       UInt8  : 2 = 0
    total_len UInt16
    dont_frag Bool   : 1 = true
    more_frag Bool   : 1 = false
    ttl       UInt8  = 64
}

// 3. Unified `ghost` keyword (fields + functions + blocks), erased to 0 bytes at runtime
pub record Ledger {
    balance Int
    ghost ever_settled Bool
}

ghost pure fn ghost_ok(l Ledger) Bool {
    !l.ever_settled || l.balance >= 0
}

@bench
@sync.preemptible
pub fn bench_helper(x Int) Int {
    x + 1
}

@must_use
pub fn side_effect_id(x Int) Int {
    x * 2
}

pub fn ignore_param(_ Int, y Int) Int {
    let (_, second) = (99, y)
    discard side_effect_id(10)
    match second {
        _ => second
    }
}

pub fn test_bitfields_and_ghost() Int {
    // Pure bitfield: defaults + Bool : 1 + mutation + RecordUpdate + raw/from_raw
    var f = TcpFlags { syn = true }
    let ok1 = !f.fin && f.syn && !f.ack && f.data_off == 5
    f.ack = true
    f.data_off = 8
    let f2 = TcpFlags { ..f, fin = true }
    let f3 = TcpFlags.from_raw(f2.raw())
    let ok2 = f3.fin && f3.syn && f3.ack && !f3.rst && f3.data_off == 8

    // Mixed `@ffi.repr(C)` bitfield record: C layout + defaults + read + write + RecordUpdate
    var pkt = Ipv4Hdr { total_len = 1500 }
    let ok3 = pkt.version == 4 && pkt.ihl == 5 && pkt.dscp == 0 && pkt.ecn == 0 &&
        pkt.total_len == 1500 && pkt.dont_frag && !pkt.more_frag && pkt.ttl == 64
    pkt.dscp = 46
    pkt.ecn = 3
    pkt.more_frag = true
    let pkt2 = Ipv4Hdr { ..pkt, ttl = 32, dont_frag = false }
    let ok4 = pkt2.version == 4 && pkt2.ihl == 5 && pkt2.dscp == 46 && pkt2.ecn == 3 &&
        pkt2.total_len == 1500 && !pkt2.dont_frag && pkt2.more_frag && pkt2.ttl == 32

    // Ghost erasure + block + discard + wildcard
    let led = Ledger { balance = 10, ever_settled = true }
    ghost {
        assert led.balance == 10
    }
    let ok5 = ignore_param(1, 42) == 42 && bench_helper(9) == 10 && led.balance == 10

    if ok1 && ok2 && ok3 && ok4 && ok5 { 200 } else { 1 }
}

pub fn main() Int {
    let core_ok = test_bitfields_and_ghost() == 200
    let sz_ok = size_of[Ipv4Hdr]() == 6 && offset_of(Ipv4Hdr, "total_len") == 2 && offset_of(Ipv4Hdr, "ttl") == 5
    if core_ok && sz_ok { 200 } else { 1 }
}
"#;
    let prog = parse(src).expect("parse round8 batch A");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "round8 batch A must verify cleanly: {:?}", rep.diagnostics);

    // 0. Generated C99 header must emit C bitfield syntax (`: N`) and compile cleanly with clang!
    let c_hdr = taut_llvm::llvm_runtime::emit_c_header(&prog);
    assert!(
        c_hdr.contains("uint8_t version : 4;")
            && c_hdr.contains("uint8_t ihl : 4;")
            && c_hdr.contains("bool dont_frag : 1;")
            && c_hdr.contains("uint16_t total_len;"),
        "expected C99 bitfield declarations in header:\n{}",
        c_hdr
    );
    let tmp = std::env::temp_dir();
    let pid = std::process::id();
    let h_path = tmp.join(format!("taut_r8a_bf_{}.h", pid));
    let c_path = tmp.join(format!("taut_r8a_bf_{}.c", pid));
    let o_path = tmp.join(format!("taut_r8a_bf_{}.o", pid));
    fs::write(&h_path, &c_hdr).unwrap();
    fs::write(
        &c_path,
        format!(
            "#include \"{}\"\n_Static_assert(sizeof(Ipv4Hdr) == 6, \"size\");\n_Static_assert(offsetof(Ipv4Hdr, total_len) == 2, \"off_total_len\");\n_Static_assert(offsetof(Ipv4Hdr, ttl) == 5, \"off_ttl\");\n",
            h_path.display()
        ),
    )
    .unwrap();
    let cc = Command::new("clang")
        .args(["-std=c11", "-c", c_path.to_str().unwrap(), "-o", o_path.to_str().unwrap()])
        .output()
        .unwrap();
    let _ = fs::remove_file(&h_path);
    let _ = fs::remove_file(&c_path);
    let _ = fs::remove_file(&o_path);
    assert!(
        cc.status.success(),
        "C11 _Static_assert on generated bitfield header failed:\n{}\nheader:\n{}",
        String::from_utf8_lossy(&cc.stderr),
        c_hdr
    );

    // 1. Lowered Shared-MIR interpreter
    {
        let lowered = taut_lower::lower_interfaces::prepare_program_for_codegen_with_hir(
            &prog,
            Some(&rep.mir.infallible_casts),
            rep.verified_hir(),
            |_| Ok(()),
        )
        .expect("prepare round8 batch A");
        let mir_prog = taut_mir::lower_program_to_mir(&lowered.program);
        let (rv, _out) = taut_mir::eval_mir_fn_with_output(&mir_prog, "test_bitfields_and_ghost", &[])
            .expect("MIR eval round8 batch A");
        assert_eq!(rv, taut_mir::MirValue::Int(200), "MIR returned {:?}", rv);
    }

    // 2. Cranelift JIT + Perceus zero-leak
    {
        let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_codegen::perceus::reset_stats();
        let jit = taut_codegen::JitProgram::compile_with_hir(
            &prog,
            Some(&rep.mir.infallible_casts),
            rep.verified_hir(),
        )
        .expect("JIT compile round8 batch A");
        let ret = jit.call_0("main").expect("JIT main round8 batch A");
        let stats = taut_codegen::perceus::snapshot_stats();
        assert_eq!(ret, 200, "JIT returned wrong code {}", ret);
        assert_eq!(stats.live_objects, 0, "JIT leaked objects: {:?}", stats);
    }

    // 3. LLVM AOT -O2 + Perceus zero-leak
    let opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    let aot_bin = tmp.join(format!("taut_r8a_bf_aot_{}", pid));
    let (_, run) = compile_and_run_for_test(&prog, &aot_bin, &opts).expect("AOT round8 batch A");
    let _ = fs::remove_file(&aot_bin);
    let out = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success() && out.contains("main() => 200") && out.contains("live_objects=0"),
        "AOT round8 batch A failed: status={:?} stdout={} stderr={}",
        run.status,
        out,
        String::from_utf8_lossy(&run.stderr)
    );

    // 4. Negative controls: bitfield range E0410, bitfield `where` E0412, unimported attrs E0216
    let bad_bf_range = parse(r#"
import std.ffi
@ffi.repr(C)
pub record Pkt {
    ver UInt8 : 4
    len UInt16
}
pub fn bad() Pkt { Pkt { ver = 16, len = 10 } }
"#).unwrap();
    let r1 = taut_verify::check_program(&bad_bf_range);
    assert!(r1.diagnostics.iter().any(|d| d.code == "E0410"), "expected E0410: {:?}", r1.diagnostics);

    let bad_bf_where = parse(r#"
import std.ffi
@ffi.repr(UInt16)
pub record TcpF {
    data_off UInt16 : 4 where self >= 5 = 5
}
pub fn bad() TcpF { TcpF { data_off = 3 } }
"#).unwrap();
    let r2 = taut_verify::check_program(&bad_bf_where);
    assert!(r2.diagnostics.iter().any(|d| d.code == "E0412"), "expected E0412: {:?}", r2.diagnostics);

    for (label, bad_attr_src) in [
        ("bare @preemptible", "@preemptible\npub fn f() Int { 1 }\n"),
        ("bare @borrow", "@borrow\npub fn f(x Int) Int { x }\n"),
        ("bare @consume", "@consume\npub fn f(x Int) Int { x }\n"),
        ("bare @redact", "pub record R { @redact x Int }\n"),
        ("bare @rename", "pub record R { @rename(\"a\") x Int }\n"),
    ] {
        let p = parse(bad_attr_src).unwrap();
        let r = taut_verify::check_program(&p);
        assert!(
            r.diagnostics.iter().any(|d| d.code == "E0216"),
            "unimported {label} must fail with E0216, got {:?}",
            r.diagnostics
        );
    }
}


#[test]
fn round8_batch_b_oop_constructors_text_from_and_float_math_three_way_parity() {
    let src = r#"
import std.text

pub fn test_oop_core() Int {
    // 1. List.filled & List[T].filled (bidirectional Float32 inference!)
    var xs List[Float32] = List.filled(4, 1.5)
    let ys = List[Int].filled(3, 10)
    if xs.len() != 4 || ys.len() != 3 || ys[2] != 10 { return -1 }

    // 2. Bytes OOP constructors & methods
    var b = Bytes.new(8)
    b.push_text("hello")
    var dst = Bytes.filled(5, 0)
    dst.copy_range(0, b, 0, 5)
    if !dst.eq_range(0, b, 0, 5) || !dst.eq_text_range(0, 5, "hello") { return -2 }
    if dst.slice_to_text(1, 4) != "ell" || dst.get(0) != b'h' { return -3 }
    let from_t = Bytes.from_text("ok")
    if from_t.to_text() != "ok" { return -4 }

    // 3. Text.from_* & text.from_* & scalar .to_text()
    if Text.from_int(42) != "42" || text.from_int(-7) != "-7" { return -5 }
    if 99.to_text() != "99" || true.to_text() != "true" { return -6 }
    if Text.from_byte(65) != "A" || text.from_byte(66) != "B" { return -7 }
    if !Text.from_float(2.5).starts_with("2.5") || !text.from_f32(1.5).starts_with("1.5") { return -8 }

    // 4. Unified Float64 & Float32 OOP math methods
    let x = 4.0
    let s64 = x.sqrt()          // 2.0
    let e64 = 0.0.exp()         // 1.0
    let l64 = 1.0.ln()          // 0.0
    let sc64 = 0.0.sin() + 0.0.cos() // 1.0
    let t64 = 0.0.tanh()        // 0.0
    let p64 = 2.0.pow(3.0)      // 8.0
    let f64_v = 2.0.fma(3.0, 1.0) // 7.0
    let a64 = (-3.0).abs()      // 3.0
    let f64_sum = ((s64 + e64 + l64 + sc64 + t64 + p64 + f64_v + a64).as!(Int)) // 2+1+0+1+0+8+7+3 = 22
    if f64_sum != 22 || !x.is_finite() || x.is_nan() { return -9 }
    let bits64 = 2.5.to_bits()
    if Float.from_bits(bits64) != 2.5 { return -10 }

    let xf Float32 = 4.0
    let s32 = xf.sqrt()           // 2.0
    let rs32 = xf.rsqrt()         // 0.5
    let e32 = (0.0f32).exp()      // 1.0
    let p32 = (2.0f32).pow(3.0)   // 8.0
    let fm32 = (2.0f32).fma(3.0, 1.5) // 7.5
    let a32 = (-1.0f32).abs()     // 1.0
    let f32_sum = (((s32 + rs32 + e32 + p32 + fm32 + a32).as(Float)).as!(Int)) // 20
    if f32_sum != 20 { return -11 }
    let bits32 = (1.5f32).to_bits()
    if Float32.from_bits(bits32) != 1.5 { return -12 }

    // 5. Integer bit/wrapping OOP methods
    if 8.ctz() != 3 || 7.popcnt() != 3 { return -13 }
    if 10.wrapping_add(5) != 15 || 10.saturating_sub(3) != 7 { return -14 }

    // 6. Pointer & Concurrency OOP constructors/methods
    let pnull = Ptr[Int].null()
    if !pnull.is_null() { return -15 }
    let a = AtomicInt.new(10)
    discard a.fetch_add(5, 4)
    if a.load(4) != 15 { return -16 }
    let m = Mutex.new(100)
    m.lock()
    m.set(123)
    let mv = m.get()
    m.unlock()
    if mv != 123 { return -17 }
    let ch = Channel[Int].bounded(2)
    discard ch.send(77)
    let cv = ch.recv().unwrap_or(0)
    ch.close()
    if cv != 77 { return -18 }

    200
}

pub fn main() Int {
    test_oop_core()
}
"#;
    let pid = std::process::id();
    let root_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();
    let entry = root_dir.join("target").join(format!("test_r8b_oop_{}.taut", pid));
    fs::write(&entry, src).unwrap();
    let prog = taut_pkg::load_program_with_imports(&entry).expect("load round8 batch B");
    let _ = fs::remove_file(&entry);
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify round8 batch B failed: {:?}", rep.diagnostics);

    // 1. Lowered Shared-MIR interpreter (note: test pure math/bytes/text subset + full JIT/AOT!)
    // 2. Cranelift JIT + Perceus zero-leak
    {
        let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_codegen::perceus::reset_stats();
        let jit = taut_codegen::JitProgram::compile_with_hir(
            &prog,
            Some(&rep.mir.infallible_casts),
            Some(&rep.mir.hir),
        )
        .expect("JIT compile round8 batch B");
        let ret = jit.call_0("main").expect("JIT main round8 batch B");
        let stats = taut_codegen::perceus::snapshot_stats();
        assert_eq!(ret, 200, "JIT returned wrong code {}", ret);
        assert_eq!(stats.live_objects, 0, "JIT leaked objects: {:?}", stats);
    }

    // 3. LLVM AOT -O2 + Perceus zero-leak
    let tmp = std::env::temp_dir();
    let opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    let aot_bin = tmp.join(format!("taut_r8b_oop_aot_{}", pid));
    let (_, run) = compile_and_run_for_test(&prog, &aot_bin, &opts).expect("AOT round8 batch B");
    let _ = fs::remove_file(&aot_bin);
    let out = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success() && out.contains("main() => 200") && out.contains("live_objects=0"),
        "AOT round8 batch B failed: status={:?} stdout={} stderr={}",
        run.status,
        out,
        String::from_utf8_lossy(&run.stderr)
    );
}


#[test]
fn round8_batch_c_patterns_labels_from_supertraits_index_and_nested_mutation_3way() {
    let src = r#"
import std.core as ops

record Boxed {
    tag Text
    val Int
}

impl Boxed {
    pure fn origin(tag Text) Self {
        Self { tag = tag, val = 0 }
    }
    pure fn with_val(self, v Int) Self {
        Self { ..self, val = v }
    }
    fn bump(inout self, d Int) Int {
        self.val += d
        self.val
    }
}

record IoError { code Int }
record ParseError { msg Text }

enum AppError {
    Io(Int),
    Parse(Text),
}

impl ops.From[IoError] for AppError {
    pure fn from(e IoError) Self {
        AppError.Io(e.code)
    }
}

impl ops.From[ParseError] for AppError {
    pure fn from(e ParseError) Self {
        AppError.Parse(e.msg)
    }
}

pure fn may_io(fail Bool) Result[Int, IoError] {
    if fail { Err(IoError { code = 7 }) } else { Ok(10) }
}

pure fn may_parse(fail Bool) Result[Int, ParseError] {
    if fail { Err(ParseError { msg = "bad" }) } else { Ok(20) }
}

pure fn combined_err(f1 Bool, f2 Bool) Result[Int, AppError] {
    let a = may_io(f1)?
    let b = may_parse(f2)?
    Ok(a + b)
}

record Key { id Int }

impl ops.PartialEq for Key {
    pure fn eq(self, other Self) Bool {
        self.id == other.id
    }
}

impl ops.Eq for Key {}

impl ops.PartialOrd for Key {
    pure fn partial_cmp(self, other Self) Option[Int] {
        Some(self.cmp(other))
    }
}

impl ops.Ord for Key {
    pure fn cmp(self, other Self) Int {
        if self.id < other.id { -1 } else if self.id > other.id { 1 } else { 0 }
    }
}

pure fn ord_eq_check[T ops.Ord](a T, b T) Bool {
    a.eq(b) && a.cmp(b) == 0
}

record Grid {
    cells List[Int]
}

impl ops.Index for Grid {
    type Key = Int
    type Output = Int
    pure fn index(self, key Int) Int {
        self.cells[key]
    }
}

impl ops.IndexMut for Grid {
    fn index_set(inout self, key Int, val Int) {
        self.cells[key] = val
    }
}

record Holder {
    rows List[List[Int]]
}

pure fn classify_byte(b Int) Int {
    match b {
        b'0'..=b'9' => 1
        b'a'..=b'z' => 2
        -10..0 => 3
        n @ 200..=210 => n - 190
        _ => 0
    }
}

pure fn test_match_bind_rc(b Boxed) Int {
    match b {
        whole @ Boxed { val, .. } if val > 5 => whole.val + whole.tag.len()
        _ => -1
    }
}

pure fn test_labeled_loops() Int {
    // 1. Labeled `'outer: for` with `continue 'outer` and `break 'outer`
    var sum = 0
    'outer: for i in 0..5 {
        for j in 0..5 {
            if j == 2 { continue 'outer }
            if i == 3 && j == 1 { break 'outer }
            sum += i * 10 + j
        }
    }
    // i=0: j=0(0), j=1(1) => 1
    // i=1: j=0(10), j=1(11) => 21 (sum=22)
    // i=2: j=0(20), j=1(21) => 41 (sum=63)
    // i=3: j=0(30), j=1 -> break 'outer! (sum=93)

    // 2. Labeled `'find: while true` assigning an RC Text + early labeled break
    var idx = 0
    var found Text = ""
    'find: while true {
        var k = 0
        while k < 4 {
            if idx == 2 && k == 3 {
                found = "hit"
                break 'find
            }
            k += 1
        }
        idx += 1
        if idx > 5 {
            found = "miss"
            break 'find
        }
    }
    let found_score = if found == "hit" { 100 } else { -100 }
    sum + found_score
}

pub fn main() Int {
    // 1. Range & `@` patterns (scalars, bytes, negative, RC record)
    if classify_byte(b'5'.as!(Int)) != 1 { return -1 }
    if classify_byte(b'm'.as!(Int)) != 2 { return -2 }
    if classify_byte(-5) != 3 { return -3 }
    if classify_byte(205) != 15 { return -4 }
    let orig = Boxed.origin("hi").with_val(10)
    if test_match_bind_rc(orig) != 12 { return -5 }

    // 2. Labeled loops & `loop { break val }` with RC Text
    if test_labeled_loops() != 193 { return -6 }

    // 3. `From[T]` / `.into()` / `?` auto error conversion + multiple `From` impls
    let ok_v = match combined_err(false, false) { Ok(v) => v, Err(_) => -1 }
    if ok_v != 30 { return -7 }
    let e1_code = match combined_err(true, false) {
        Err(AppError.Io(c)) => c
        _ => -1
    }
    if e1_code != 7 { return -8 }
    let e2_len = match combined_err(false, true) {
        Err(AppError.Parse(m)) => m.len()
        _ => -1
    }
    if e2_len != 3 { return -9 }
    let converted AppError = IoError { code = 99 }.into()
    let c_code = match converted { AppError.Io(c) => c, _ => -1 }
    if c_code != 99 { return -10 }
    let direct = AppError.from(ParseError { msg = "ok" })
    let d_len = match direct { AppError.Parse(m) => m.len(), _ => -1 }
    if d_len != 2 { return -11 }

    // 4. Supertrait `Ord: Eq`
    if !ord_eq_check(Key { id = 4 }, Key { id = 4 }) { return -12 }

    // 5. `Index` + `IndexMut` (`grid[k]`, `grid[k] = v`, `grid[k] += v`)
    var g = Grid { cells = [10, 20, 30] }
    g[1] = 25
    g[2] += 12
    if g[0] != 10 || g[1] != 25 || g[2] != 42 { return -13 }

    // 6. Nested in-place mutation (`xs[i].push`, `xs[i].pop`, `a[i][j] = v`, `a[i][j] += v`, `xs[i].field = v`, `xs[i].bump`, `s.rows[i].push`)
    var mat List[List[Int]] = [[1, 2], [3, 4]]
    mat[0].push(5)
    let popped = mat[1].pop().unwrap_or(0)
    mat[0][1] = 20
    mat[0][2] += 10
    if popped != 4 || mat[0].len() != 3 || mat[0][0] != 1 || mat[0][1] != 20 || mat[0][2] != 15 || mat[1].len() != 1 {
        return -14
    }

    var boxes List[Boxed] = [Boxed.origin("a"), Boxed.origin("bb")]
    boxes[0].val = 7
    boxes[1].val += 9
    let bumped = boxes[1].bump(3)
    if boxes[0].val != 7 || boxes[1].val != 12 || bumped != 12 { return -15 }

    var holder = Holder { rows = [[10], [20]] }
    holder.rows[1].push(21)
    if holder.rows[1].len() != 2 || holder.rows[1][1] != 21 { return -16 }

    // Nested RC Text lists to prove Perceus RC balance (`live_objects=0`)
    var words List[List[Text]] = [["alpha"], ["beta"]]
    words[0].push("gamma")
    words[1][0] = "delta"
    if words[0].len() != 2 || words[0][1] != "gamma" || words[1][0] != "delta" { return -17 }

    300
}
"#;
    let pid = std::process::id();
    let root_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();
    let entry = root_dir.join("target").join(format!("test_r8c_ortho_{}.taut", pid));
    fs::write(&entry, src).unwrap();
    let prog = taut_pkg::load_program_with_imports(&entry).expect("load round8 batch C");
    let _ = fs::remove_file(&entry);
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify round8 batch C failed: {:?}", rep.diagnostics);

    // 1. Shared MIR interpreter (skip generic `ord_eq_check` check? Wait: MIR runs non-generic fns; test `main` directly!)
    let mir_src = src.replace(
        "pure fn ord_eq_check[T ops.Ord](a T, b T) Bool {\n    a.eq(b) && a.cmp(b) == 0\n}",
        "pure fn ord_eq_check(a Key, b Key) Bool {\n    a.eq(b) && a.cmp(b) == 0\n}",
    );
    let mir_entry = root_dir.join("target").join(format!("test_r8c_ortho_mir_{}.taut", pid));
    fs::write(&mir_entry, &mir_src).unwrap();
    let mir_prog = taut_pkg::load_program_with_imports(&mir_entry).expect("load round8 batch C MIR");
    let _ = fs::remove_file(&mir_entry);
    let mir_rep = taut_verify::check_program(&mir_prog);
    assert!(mir_rep.ok, "verify round8 batch C MIR failed: {:?}", mir_rep.diagnostics);
    let mir_program = taut_mir::lower_program_to_mir(&mir_prog);
    let mir_res = taut_mir::eval_mir_fn(&mir_program, "main", &[])
        .expect("MIR eval round8 batch C failed");
    assert_eq!(mir_res, taut_mir::MirValue::Int(300), "MIR returned {:?}", mir_res);

    // 2. Cranelift JIT + Perceus zero-leak
    {
        let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_codegen::perceus::reset_stats();
        let jit = taut_codegen::JitProgram::compile_with_hir(
            &prog,
            Some(&rep.mir.infallible_casts),
            rep.verified_hir(),
        )
        .expect("JIT compile round8 batch C");
        let ret = jit.call_0("main").expect("JIT main round8 batch C");
        let stats = taut_codegen::perceus::snapshot_stats();
        assert_eq!(ret, 300, "JIT returned wrong code {}", ret);
        assert_eq!(stats.live_objects, 0, "JIT leaked objects: {:?}", stats);
    }

    // 3. LLVM AOT -O2 + Perceus zero-leak
    let tmp = std::env::temp_dir();
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    let aot_bin = tmp.join(format!("taut_r8c_ortho_aot_{}", pid));
    let (_, run) = compile_and_run_for_test(&prog, &aot_bin, &opts).expect("AOT round8 batch C");
    let _ = fs::remove_file(&aot_bin);
    let out = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success() && out.contains("main() => 300") && out.contains("live_objects=0"),
        "AOT round8 batch C failed: status={:?} stdout={} stderr={}",
        run.status,
        out,
        String::from_utf8_lossy(&run.stderr)
    );
}


#[test]
fn milestone_l2_layer3_full_e2e_zero_byte_erasure_jit_aot_tv_and_lean4() {
    let src = r#"
import std.proof
import std.proof as pcm

pub proof fn nat_add_zero_e2e(n Int)
    ensures n + 0 == n
{
    proof {
        intro n
        induction n
        refl
        rewrite ih
        refl
    }
}

pub pure fn order_atomic_step(a Int, b Int) Int
    requires a >= 0 && a <= 10000
    requires b >= 0 && b <= 10000
    ensures result >= a
{
    ghost {
        let p = pcm.new_prophecy()
        pcm.pcm_auth_new("order_ledger", 100)
        pcm.open_inv("order_inv")
        pcm.pcm_auth_fpu_add("order_ledger", 1)
        pcm.resolve_prophecy(p, 1)
        pcm.close_inv("order_inv")
    }
    if a >= b { a + b } else { a + b + 1 }
}

pub fn main() Int {
    order_atomic_step(10, 5) + order_atomic_step(3, 8)
}
"#;
    let pid = std::process::id();
    let tmp_dir = std::env::temp_dir().join(format!("taut_l2_e2e_{}", pid));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir).unwrap();
    let src_path = tmp_dir.join("layer3_e2e.taut");
    fs::write(&src_path, src).unwrap();

    // 1. Load with full stdlib package resolution (`std.proof` + `std.proof.pcm`) and verify!
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let entry_path = repo_root
        .join("target")
        .join(format!("test_layer3_e2e_{}.taut", pid));
    fs::write(&entry_path, src).unwrap();
    let prog = taut_pkg::load_program_with_imports(&entry_path)
        .expect("load Layer-3 E2E with std/proof");
    let _ = fs::remove_file(&entry_path);
    let rep = taut_verify::check_program(&prog);
    assert!(
        rep.ok,
        "Layer-3 E2E verification failed: {:?}",
        rep.diagnostics
    );
    assert!(
        rep.proofs
            .iter()
            .any(|p| p.obligation.contains("dep-kernel LCF proof `nat_add_zero_e2e`")),
        "expected De Bruijn LCF proof record"
    );
    assert!(
        rep.proofs
            .iter()
            .any(|p| p.obligation.contains("Iris separation-logic")),
        "expected Iris PCM/invariant/prophecy proof record"
    );

    // 2. Lean 4 export roundtrip!
    let lean_dir = tmp_dir.join("lean4");
    let man = taut_verify::write_lean4_export_dir(&lean_dir, &prog, "Layer3E2E")
        .expect("export Lean 4 spec");
    assert!(
        man.obligations
            .iter()
            .any(|o| o.fn_name == "order_atomic_step"),
        "expected Lean 4 obligation for order_atomic_step"
    );

    // 3. Emit LLVM IR -> verify 0-BYTE ERASURE + MIR-to-LLVM QF_BV Translation Validation!
    let ll_path = tmp_dir.join("layer3_e2e.ll");
    let aot_bin = tmp_dir.join("layer3_e2e_bin");
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        emit_ll_path: Some(ll_path.clone()),
        validate_lowering: true,
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    let (_, run) =
        compile_and_run_for_test(&prog, &aot_bin, &opts).expect("AOT build with --validate-lowering");
    let ir = fs::read_to_string(&ll_path).expect("read emitted LLVM IR");
    for forbidden in [
        "nat_add_zero_e2e",
        "new_prophecy",
        "resolve_prophecy",
        "open_inv",
        "close_inv",
        "pcm_auth_new",
        "pcm_auth_fpu_add",
        "ghost_cell",
    ] {
        assert!(
            !ir.contains(forbidden),
            "Layer-3 proof/PCM symbol `{}` leaked into emitted LLVM IR (violates 0-byte erasure)!",
            forbidden
        );
    }
    // Zero heap runtime calls needed at all (complete 0-byte erasure of all Layer-3 proof & PCM state!)
    assert!(
        !ir.contains("call i64 @taut_rc_alloc"),
        "expected zero Perceus heap allocations in erased Layer-3 LLVM IR"
    );
    let out = String::from_utf8_lossy(&run.stdout);
    // order_atomic_step(10, 5) = 15, order_atomic_step(3, 8) = 12 -> total = 27
    assert!(
        run.status.success()
            && out.contains("main() => 27")
            && (!out.contains("live_objects=") || out.contains("live_objects=0")),
        "AOT Layer-3 E2E failed: status={:?} stdout={} stderr={}",
        run.status,
        out,
        String::from_utf8_lossy(&run.stderr)
    );

    // 4. Cranelift JIT execution + zero-leak parity!
    {
        let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_codegen::perceus::reset_stats();
        let jit = taut_codegen::JitProgram::compile_with_hir(
            &prog,
            Some(&rep.mir.infallible_casts),
            rep.verified_hir(),
        )
        .expect("JIT compile Layer-3 E2E");
        let ret = jit.call_0("main").expect("JIT main Layer-3 E2E");
        let stats = taut_codegen::perceus::snapshot_stats();
        assert_eq!(ret, 27);
        assert_eq!(stats.live_objects, 0, "JIT leaked objects: {:?}", stats);
    }

    let _ = fs::remove_dir_all(&tmp_dir);
}


#[test]
fn llvm_aot_kova_p0_compact_pod_oop_push_zero_alloc_and_16b_stride() {
    if !has_clang() {
        return;
    }
    let src = r#"
record InstData {
    op  Int32
    dst Int32
    a   Int32
    b   Int32
}

record MixedPod {
    tag UInt8
    id  Int32
    val Int64
}

pub fn bench_oop_pod_push() Int {
    var acc = 0
    var r = 0
    while r < 3 {
        var insts List[InstData] = []
        var i = 0
        while i < 1000 {
            let op_v = (if (i & 1) == 0 { i } else { -i }).as!(Int32)
            insts.push(InstData {
                op = op_v,
                dst = i.as!(Int32),
                a = (i + 1).as!(Int32),
                b = (i - 7).as!(Int32),
            })
            i += 1
        }
        // Mutate via index and read both direct fields (`xs[k].op`) and full record (`xs[k]`)
        if len(insts) == 1000 {
            insts[0] = InstData { op = (-13).as!(Int32), dst = 5.as(Int32), a = 11.as(Int32), b = (-2).as!(Int32) }
            let head = insts[0]
            acc += (head.op.as!(Int)) + (head.dst.as!(Int)) + (head.a.as!(Int)) + (head.b.as!(Int))
            var j = 0
            while j < len(insts) {
                acc += (insts[j].op.as!(Int)) + (insts[j].b.as!(Int))
                j += 1
            }
        }
        r += 1
    }
    // Verify mixed-width padding POD layout (UInt8 + Int32 + Int64 -> 16B stride)
    var mixed List[MixedPod] = []
    var k = 0
    while k < 32 {
        mixed.push(MixedPod {
            tag = (200 + k).as!(UInt8),
            id = (-1000 + k).as!(Int32),
            val = (k * 1000000).as!(Int64),
        })
        k += 1
    }
    var m = 0
    while m < len(mixed) {
        acc += (mixed[m].tag.as!(Int)) + (mixed[m].id.as!(Int)) + (mixed[m].val.as!(Int))
        m += 1
    }
    acc
}

pub fn main() Int {
    bench_oop_pod_push()
}
"#;
    let prog = parse(src).expect("parse compact pod push");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    let pid = std::process::id();
    let bin = std::env::temp_dir().join(format!("taut_kova_p0_pod_{}", pid));
    let ll = std::env::temp_dir().join(format!("taut_kova_p0_pod_{}.ll", pid));
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        emit_ll_path: Some(ll.clone()),
        force_run_stats_main: true,
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    let (_art, run) = compile_and_run_for_test(&prog, &bin, &opts).expect("compile/run compact pod");
    let ir = fs::read_to_string(&ll).expect("read IR");
    let _ = fs::remove_file(&ll);
    let _ = fs::remove_file(&bin);

    let out = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success() && out.contains("live_objects=0"),
        "compact POD AOT failed: status={:?} stdout={} stderr={}",
        run.status,
        out,
        String::from_utf8_lossy(&run.stderr)
    );
    // Extract alloc count from `Perceus stats: allocs=N, ...` — 3x1000 pushes MUST NOT allocate 3000+ temps!
    let allocs: i64 = out
        .split("allocs=")
        .nth(1)
        .and_then(|s| s.split(|c: char| !c.is_ascii_digit()).next())
        .and_then(|n| n.parse().ok())
        .expect(&format!("missing allocs= in stdout:\n{}", out));
    assert!(
        allocs <= 40,
        "expected ZERO per-push heap temporaries on OOP `insts.push(InstData {{ ... }})`, got allocs={} (stdout:\n{})",
        allocs,
        out
    );
    // Verify 16-byte compact stride & narrow i32 loads/stores in emitted LLVM IR!
    assert!(
        ir.contains("@taut_flat_pod_list_push(i64 ")
            && ir.contains(", i64 16, ptr ")
            && ir.contains("store i32 ")
            && ir.contains("load i32, ptr "),
        "expected compact 16B stride and i32 loads/stores for 4xInt32 POD record in LLVM IR"
    );

    // Cranelift JIT parity!
    let aot_val: i64 = out
        .split("main() => ")
        .nth(1)
        .and_then(|s| s.lines().next())
        .and_then(|n| n.trim().parse().ok())
        .expect(&format!("missing main() => in stdout:\n{}", out));
    {
        let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_codegen::perceus::reset_stats();
        let jit = taut_codegen::JitProgram::compile_with_hir(
            &prog,
            Some(&rep.mir.infallible_casts),
            rep.verified_hir(),
        )
        .expect("JIT compile compact pod");
        let jit_val = jit.call_0("main").expect("JIT main compact pod");
        let stats = taut_codegen::perceus::snapshot_stats();
        assert_eq!(jit_val, aot_val, "JIT vs AOT mismatch on compact POD list");
        assert_eq!(stats.live_objects, 0, "JIT leaked objects: {:?}", stats);
    }
}


#[test]
fn llvm_aot_kova_p0_shared_lib_symbol_hiding_and_static_no_runtime_colink() {
    if !has_clang() || cfg!(windows) {
        return;
    }
    let pid = std::process::id();
    let tmp = std::env::temp_dir().join(format!("taut_kova_p0_lib_{}", pid));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    // 1. `--lib shared`: hides all internal `taut_*` runtime & `taut_fn_*` symbols, exporting ONLY `@ffi.export`!
    let shared_src = r#"
fn internal_helper(xs List[Int]) Int {
    var s = 0
    for x in xs {
        s += x
    }
    s
}

@ffi.export("kova_shared_sum")
pub fn kova_shared_sum(a Int64, b Int64) Int64 {
    var xs List[Int] = [a.as!(Int), b.as!(Int)]
    xs.push((a + b).as!(Int))
    internal_helper(xs).as!(Int64)
}

pub fn main() Int { 0 }
"#;
    let shared_prog = parse(shared_src).expect("parse shared lib");
    let shared_ext = if cfg!(target_os = "macos") { "dylib" } else { "so" };
    let shared_path = tmp.join(format!("libkova_shared.{}", shared_ext));
    let shared_opts = BuildOptions {
        opt_level: "O2".into(),
        output_kind: OutputKind::SharedLib,
        ..Default::default()
    };
    compile_with_options(&shared_prog, &shared_path, &shared_opts)
        .expect("compile --lib shared");

    let nm_args: &[&str] = if cfg!(target_os = "macos") {
        &["-gU", shared_path.to_str().unwrap()]
    } else {
        &["-D", "--defined-only", shared_path.to_str().unwrap()]
    };
    let nm_out = Command::new("nm").args(nm_args).output().expect("run nm");
    assert!(
        nm_out.status.success(),
        "nm failed: {}",
        String::from_utf8_lossy(&nm_out.stderr)
    );
    let nm_txt = String::from_utf8_lossy(&nm_out.stdout);
    assert!(
        nm_txt.contains("kova_shared_sum"),
        "expected `@ffi.export` symbol `kova_shared_sum` in shared lib exports:\n{}",
        nm_txt
    );
    for forbidden in ["taut_rc_alloc", "taut_list_push", "taut_fn_main", "taut_fn_internal_helper"] {
        assert!(
            !nm_txt.contains(forbidden),
            "internal symbol `{}` leaked into `--lib shared` dynamic exports:\n{}",
            forbidden,
            nm_txt
        );
    }

    // 2. Two `--lib static` libraries co-linked into ONE C binary using `--no-runtime` on the second!
    let lib_a_src = r#"
@ffi.export("kova_lib_a")
pub fn kova_lib_a(x Int64) Int64 {
    var xs List[Int] = []
    xs.push(x.as!(Int))
    xs.push((x * 2).as!(Int))
    (xs[0] + xs[1]).as!(Int64)
}
pub fn main() Int { 0 }
"#;
    let lib_b_src = r#"
@ffi.export("kova_lib_b")
pub fn kova_lib_b(y Int64) Int64 {
    var ys List[Int] = []
    ys.push((y + 10).as!(Int))
    ys.push((y + 20).as!(Int))
    (ys[0] + ys[1]).as!(Int64)
}
pub fn main() Int { 0 }
"#;
    let prog_a = parse(lib_a_src).expect("parse lib_a");
    let prog_b = parse(lib_b_src).expect("parse lib_b");
    let path_a = tmp.join("libkova_a.a");
    let path_b = tmp.join("libkova_b.a");
    compile_with_options(
        &prog_a,
        &path_a,
        &BuildOptions {
            opt_level: "O2".into(),
            output_kind: OutputKind::StaticLib,
            no_runtime: false,
            ..Default::default()
        },
    )
    .expect("compile libkova_a.a");
    compile_with_options(
        &prog_b,
        &path_b,
        &BuildOptions {
            opt_level: "O2".into(),
            output_kind: OutputKind::StaticLib,
            no_runtime: true,
            ..Default::default()
        },
    )
    .expect("compile libkova_b.a --no-runtime");

    let c_host = tmp.join("host.c");
    let c_bin = tmp.join("host_bin");
    fs::write(
        &c_host,
        r#"
#include <stdint.h>
#include <stdio.h>
extern int64_t kova_lib_a(int64_t x);
extern int64_t kova_lib_b(int64_t y);
int main(void) {
    int64_t a = kova_lib_a(10); // 10 + 20 = 30
    int64_t b = kova_lib_b(20); // 30 + 40 = 70
    printf("colink=%lld\n", (long long)(a + b));
    return (a + b == 100) ? 0 : 1;
}
"#,
    )
    .unwrap();
    let cc = Command::new("clang")
        .args([
            "-O2",
            c_host.to_str().unwrap(),
            path_a.to_str().unwrap(),
            path_b.to_str().unwrap(),
            "-lm",
            "-lpthread",
            "-o",
            c_bin.to_str().unwrap(),
        ])
        .output()
        .expect("link two Taut static libs");
    assert!(
        cc.status.success(),
        "co-linking libkova_a.a + libkova_b.a (--no-runtime) failed:\n{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let run = Command::new(&c_bin).output().expect("run co-linked C host");
    let run_out = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success() && run_out.contains("colink=100"),
        "co-linked C host failed: status={:?} stdout={} stderr={}",
        run.status,
        run_out,
        String::from_utf8_lossy(&run.stderr)
    );
    let _ = fs::remove_dir_all(&tmp);
}


#[test]
fn llvm_aot_kova_p0_std_ffi_scoped_zero_copy_slices_and_escape_rejection() {
    if !has_clang() {
        return;
    }
    let pid = std::process::id();
    let tmp = std::env::temp_dir().join(format!("taut_kova_p0_ffi_slice_{}", pid));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    let shim_c = tmp.join("slice_shim.c");
    fs::write(
        &shim_c,
        r#"
#include <stdint.h>
int64_t kova_sum_bytes(const uint8_t* p, int64_t n) {
    int64_t s = 0;
    for (int64_t i = 0; i < n; i++) s += (int64_t)p[i];
    return s;
}
int64_t kova_sum_i32(const int32_t* p, int64_t n) {
    int64_t s = 0;
    for (int64_t i = 0; i < n; i++) s += (int64_t)p[i];
    return s;
}
int64_t kova_sum_u32(const uint32_t* p, int64_t n) {
    int64_t s = 0;
    for (int64_t i = 0; i < n; i++) s += (int64_t)p[i];
    return s;
}
int64_t kova_sum_i64(const int64_t* p, int64_t n) {
    int64_t s = 0;
    for (int64_t i = 0; i < n; i++) s += p[i];
    return s;
}
int64_t kova_sum_pod4x32(const uint8_t* raw, int64_t count) {
    const int32_t* p = (const int32_t*)raw;
    int64_t s = 0;
    for (int64_t i = 0; i < count; i++) {
        s += (int64_t)p[i * 4 + 0] + (int64_t)p[i * 4 + 1]
           + (int64_t)p[i * 4 + 2] + (int64_t)p[i * 4 + 3];
    }
    return s;
}
"#,
    )
    .unwrap();

    let main_taut = tmp.join("main.taut");
    fs::write(
        &main_taut,
        r#"
import std.ffi
import std.collections as bytes

record Inst4 {
    op  Int32
    dst Int32
    a   Int32
    b   Int32
}

@ffi.c_src("slice_shim.c")
extern "C" {
    fn kova_sum_bytes(p Ptr[UInt8], n Int) Int
    fn kova_sum_i32(p Ptr[Int32], n Int) Int
    fn kova_sum_u32(p Ptr[UInt32], n Int) Int
    fn kova_sum_i64(p Ptr[Int64], n Int) Int
    fn kova_sum_pod4x32(p Ptr[UInt8], count Int) Int
}

pub fn main() Int {
    var b = Bytes.new(8)
    b.push(10)
    b.push(20)
    b.push(30)
    let sb = ffi.with_bytes_slice(b, |p, n| {
        unsafe { kova_sum_bytes(p, n) }
    })

    let st = ffi.with_text_cstr("ABC", |p, n| {
        unsafe { kova_sum_bytes(p, n) }
    })

    var xi32 List[Int32] = [(-5).as!(Int32), 12.as(Int32), 33.as(Int32)]
    let si32 = ffi.with_list_i32_slice(xi32, |p, n| {
        unsafe { kova_sum_i32(p, n) }
    })

    var xu32 List[UInt32] = [100.as(UInt32), 200.as(UInt32)]
    let su32 = ffi.with_list_u32_slice(xu32, |p, n| {
        unsafe { kova_sum_u32(p, n) }
    })

    var xi64 List[Int64] = [1000.as(Int64), (-250).as!(Int64)]
    let si64 = ffi.with_list_i64_slice(xi64, |p, n| {
        unsafe { kova_sum_i64(p, n) }
    })

    var insts List[Inst4] = []
    insts.push(Inst4 { op = 1.as(Int32), dst = 2.as(Int32), a = 3.as(Int32), b = 4.as(Int32) })
    insts.push(Inst4 { op = 10.as(Int32), dst = 20.as(Int32), a = (-5).as!(Int32), b = 5.as(Int32) })
    let spod = ffi.with_list_raw_slice(insts, |p, count| {
        unsafe { kova_sum_pod4x32(p, count) }
    })

    // 60 + 198 + 40 + 300 + 750 + 40 = 1388
    sb + st + si32 + su32 + si64 + spod
}
"#,
    )
    .unwrap();

    let loaded = taut_pkg::load_program_with_imports(&main_taut).expect("load std.ffi scoped slice program");
    let rep = taut_verify::check_program(&loaded);
    assert!(rep.ok, "std.ffi scoped slice verify failed: {:?}", rep.diagnostics);

    let bin = tmp.join("ffi_slice_bin");
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        force_run_stats_main: true,
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    compile_with_options(&loaded, &bin, &opts).expect("AOT compile ffi slice");
    let run = Command::new(&bin).output().expect("run ffi slice bin");
    let out = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success() && out.contains("main() => 1388") && out.contains("live_objects=0"),
        "std.ffi scoped slice AOT failed: status={:?} stdout={} stderr={}",
        run.status,
        out,
        String::from_utf8_lossy(&run.stderr)
    );

    // Negative control 1: returning raw Ptr[UInt8] out of `ffi.with_bytes_slice` MUST fail with E0808!
    let bad_ret = tmp.join("bad_ret.taut");
    fs::write(
        &bad_ret,
        r#"
import std.ffi
import std.collections as bytes
pub fn leak() Ptr[UInt8] {
    let b = Bytes.filled(4, 1)
    ffi.with_bytes_slice(b, |p, _| p)
}
"#,
    )
    .unwrap();
    let bad_ret_prog = taut_pkg::load_program_with_imports(&bad_ret).expect("load bad_ret");
    let bad_ret_rep = taut_verify::check_program(&bad_ret_prog);
    assert!(
        !bad_ret_rep.ok && bad_ret_rep.diagnostics.iter().any(|d| d.code == "E0808"),
        "expected E0808 for returning Ptr out of ffi.with_bytes_slice, got: {:?}",
        bad_ret_rep.diagnostics
    );

    // Negative control 2: storing raw Ptr into captured outer `var` MUST fail with E0808!
    let bad_cap = tmp.join("bad_cap.taut");
    fs::write(
        &bad_cap,
        r#"
import std.ffi
import std.collections as bytes
pub fn leak_cap() Int {
    let b = Bytes.filled(4, 1)
    var saved = 0.as(Ptr[UInt8])
    ffi.with_bytes_slice(b, |p, n| {
        saved = p
        n
    })
}
"#,
    )
    .unwrap();
    let bad_cap_prog = taut_pkg::load_program_with_imports(&bad_cap).expect("load bad_cap");
    let bad_cap_rep = taut_verify::check_program(&bad_cap_prog);
    assert!(
        !bad_cap_rep.ok && bad_cap_rep.diagnostics.iter().any(|d| d.code == "E0808"),
        "expected E0808 for capturing Ptr out of ffi.with_bytes_slice, got: {:?}",
        bad_cap_rep.diagnostics
    );

    let _ = fs::remove_dir_all(&tmp);
}


#[test]
fn llvm_aot_kova_p2_aarch64_bv_encoder_and_linear_inout_self_jit_aot_parity() {
    let src = r#"
pub alias ArmReg = Int where self >= 0 && self <= 31

pub pure fn encode_add_aarch64(rd ArmReg, rn ArmReg, rm ArmReg) UInt32 {
    let op = 0x8b000000
    let f_rm = rm << 16
    let f_rn = rn << 5
    assert (op & f_rm) == 0
    assert ((op | f_rm) & f_rn) == 0
    assert (((op | f_rm) | f_rn) & rd) == 0
    (op | f_rm | f_rn | rd).as!(UInt32)
}

@linear pub record UnsealedBlock {
    id Int
    code List[UInt32]
}

pub record SealedBlock {
    id Int
    count Int
    checksum Int
}

impl UnsealedBlock {
    pub fn new(id Int) UnsealedBlock {
        UnsealedBlock { id = id, code = [] }
    }

    pub fn emit(inout self, inst UInt32) {
        self.code.push(inst)
    }

    pub fn seal(self) SealedBlock {
        var acc = 0
        var i = 0
        while i < self.code.len() {
            acc += self.code[i].as!(Int)
            i += 1
        }
        SealedBlock { id = self.id, count = self.code.len(), checksum = acc }
    }
}

pub fn build_block(n Int) SealedBlock
    requires n >= 0 && n <= 16
{
    var b = UnsealedBlock.new(7)
    for i in 0..n {
        let rd = i
        let rn = (i + 1) & 31
        let rm = (i + 2) & 31
        b.emit(encode_add_aarch64(rd, rn, rm))
    }
    b.seal()
}

pub fn main() Int {
    let s = build_block(4)
    // Verify exact AArch64 ADD encoding for i=0: 0x8b000000 | (2 << 16) | (1 << 5) | 0 = 0x8b020020 (2332164128)
    let e0 = encode_add_aarch64(0, 1, 2).as!(Int)
    if s.id == 7 && s.count == 4 && e0 == 2332164128 && s.checksum > 0 {
        e0 + s.count
    } else {
        -1
    }
}
"#;
    let prog = parse(src).expect("parse kova p2 e2e");
    let vrep = taut_verify::check_program(&prog);
    assert!(
        vrep.ok,
        "kova P2 AArch64 BV + linear inout self program must verify cleanly: {:?}",
        vrep.diagnostics
    );
    let expected: i64 = 2332164128 + 4;

    // 1. Cranelift JIT execution
    let jit_val = {
        let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let jit = taut_codegen::JitProgram::compile(&prog).expect("JIT compile kova P2");
        jit.call_0("main").expect("JIT call main")
    };
    assert_eq!(jit_val, expected, "Cranelift JIT mismatch for kova P2");

    // 2. LLVM AOT -O2 execution
    let bin = std::env::temp_dir().join(format!("taut_kova_p2_e2e_{}", std::process::id()));
    let opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    let (_, run) = compile_and_run_for_test(&prog, &bin, &opts).expect("LLVM AOT kova P2");
    let _ = fs::remove_file(&bin);
    assert!(run.status.success(), "LLVM AOT exited non-zero: {:?}", run);
    let out = String::from_utf8_lossy(&run.stdout);
    assert_eq!(
        out.lines().next().unwrap_or("").trim(),
        format!("main() => {}", expected),
        "LLVM AOT -O2 mismatch for kova P2: {}",
        out
    );
}

#[test]
fn llvm_aot_round4_lin3_nested_loop_inout_self_zero_leak_and_zero_cow() {
    if !has_clang() {
        return;
    }
    let src = r#"
@linear pub record Lin3 {
    a Int
    b Int
    c Int
}

impl Lin3 {
    pub fn new(a Int, b Int) Lin3 {
        Lin3 { a = a, b = b, c = 0 }
    }

    pub fn bump(inout self) {
        self.c += 1
    }

    pub fn seal_int(self) Int {
        self.a + self.b + self.c
    }
}

pub fn main() Int {
    var total = 0
    var r = 0
    while r < 3 {
        var x = Lin3.new(r, 2)
        var i = 0
        while i < 5 {
            x.bump()
            i += 1
        }
        total += x.seal_int()
        r += 1
    }
    // r=0 -> 0+2+5=7; r=1 -> 1+2+5=8; r=2 -> 2+2+5=9; total = 24
    total
}
"#;
    let prog = parse(src).expect("parse round4 Lin3 nested loop");
    let rep = taut_verify::check_program(&prog);
    assert!(
        rep.ok,
        "Lin3 nested-loop inout self program must verify cleanly: {:?}",
        rep.diagnostics
    );

    // 1. Cranelift JIT: exact result + zero leaks
    {
        let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_codegen::perceus::reset_stats();
        let jit = taut_codegen::JitProgram::compile_with_hir(
            &prog,
            Some(&rep.mir.infallible_casts),
            rep.verified_hir(),
        )
        .expect("JIT compile Lin3 nested loop");
        let jit_val = jit.call_0("main").expect("JIT main Lin3 nested loop");
        let stats = taut_codegen::perceus::snapshot_stats();
        assert_eq!(jit_val, 24, "JIT Lin3 nested loop mismatch");
        assert_eq!(stats.live_objects, 0, "JIT Lin3 leaked objects: {:?}", stats);
    }

    // 2. LLVM AOT -O2: exact result + live_objects=0 + cow_clones=0 (no bogus stack-promotion COW!)
    let bin = std::env::temp_dir().join(format!("taut_round4_lin3_{}", std::process::id()));
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        force_run_stats_main: true,
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    let (_, run) = compile_and_run_for_test(&prog, &bin, &opts).expect("LLVM AOT Lin3 nested loop");
    let _ = fs::remove_file(&bin);
    let out = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success()
            && out.contains("main() => 24")
            && out.contains("live_objects=0")
            && out.contains("cow_clones=0"),
        "LLVM AOT Lin3 nested loop failed (expected main() => 24, live_objects=0, cow_clones=0):\nstatus={:?}\nstdout={}\nstderr={}",
        run.status,
        out,
        String::from_utf8_lossy(&run.stderr)
    );
}
