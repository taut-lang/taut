use super::*;
use std::process::Command;

#[test]
fn general_wasm32_compiles_and_executes_fib_while_and_refinements_in_v8() {
    let prog = taut_syntax::parse(r#"
pub type Range[LO Int, HI Int] = Int where self >= LO && self <= HI

pub pure fn fib(n Int) Int {
    if n <= 1 { n } else { fib(n - 1) + fib(n - 2) }
}

pub pure fn sum_to(n Int) Int {
    var i = 1
    var acc = 0
    while i <= n {
        acc += i
        i += 1
    }
    acc
}

pub pure fn widen_val(x Range[3, 5]) Range[2, 6] {
    refine_cast[Range[2, 6]](x)
}
"#)
    .unwrap();
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    let bytes = compile_program_to_wasm(&prog).expect("general wasm32 compile");
    assert!(bytes.starts_with(b"\0asm"));

    let tmp = std::env::temp_dir().join(format!("taut_gen_wasm_{}.wasm", std::process::id()));
    std::fs::write(&tmp, &bytes).unwrap();
    let js = format!(
        "const fs=require('fs');const buf=fs.readFileSync({:?});WebAssembly.instantiate(buf).then(({{instance}})=>{{const e=instance.exports;const r=[Number(e.fib(10n)),Number(e.sum_to(100n)),Number(e.widen_val(4n))];console.log(JSON.stringify(r));if(r[0]!==55||r[1]!==5050||r[2]!==4)process.exit(1);}});",
        tmp.to_str().unwrap()
    );
    let out = Command::new("node").args(["-e", &js]).output().unwrap();
    let _ = std::fs::remove_file(&tmp);
    assert!(
        out.status.success(),
        "Node V8 execution of general wasm32 failed: stdout={} stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn general_wasm32_short_circuit_block_scoping_and_float_if_in_v8() {
    let prog = taut_syntax::parse(r#"
pub fn test_short_circuit_and() Int {
    var x = 0
    discard false && { x = 1; true }
    x
}

pub fn test_short_circuit_or() Int {
    var x = 0
    discard true || { x = 1; false }
    x
}

pub fn test_short_circuit_rhs_runs_when_needed() Int {
    var x = 0
    discard true && { x = 7; true }
    discard false || { x += 3; true }
    x
}

pub fn test_block_shadowing() Int {
    let x = 1
    var y = 10
    if true {
        let x = 2
        y = x + 20
    }
    x * 100 + y
}

pub fn choose_float(b Bool) Float {
    if b { 1.5 } else { 2.5 }
}

pub fn choose_nested_float(k Int) Float {
    if k < 0 { -1.25 } else if k == 0 { 0.5 } else { 3.75 }
}

pub fn choose_both_return_float(b Bool) Float {
    if b { return 1.5 } else { return 2.5 }
}

pub fn choose_nested_return_float(k Int) Float {
    if k < 0 { return -4.5 } else if k == 0 { return 0.25 } else { return 9.75 }
}
"#)
    .unwrap();
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    let bytes = compile_program_to_wasm(&prog).expect("general wasm32 compile");
    let tmp = std::env::temp_dir().join(format!(
        "taut_gen_wasm_fixes_{}.wasm",
        std::process::id()
    ));
    std::fs::write(&tmp, &bytes).unwrap();
    let js = format!(
        "const fs=require('fs');const buf=fs.readFileSync({:?});WebAssembly.instantiate(buf).then(({{instance}})=>{{const e=instance.exports;const r=[Number(e.test_short_circuit_and()),Number(e.test_short_circuit_or()),Number(e.test_short_circuit_rhs_runs_when_needed()),Number(e.test_block_shadowing()),e.choose_float(1n),e.choose_float(0n),e.choose_nested_float(-1n),e.choose_nested_float(0n),e.choose_nested_float(5n),e.choose_both_return_float(1n),e.choose_both_return_float(0n),e.choose_nested_return_float(-1n),e.choose_nested_return_float(0n),e.choose_nested_return_float(7n)];console.log(JSON.stringify(r));if(r[0]!==0||r[1]!==0||r[2]!==10||r[3]!==122||r[4]!==1.5||r[5]!==2.5||r[6]!==-1.25||r[7]!==0.5||r[8]!==3.75||r[9]!==1.5||r[10]!==2.5||r[11]!==-4.5||r[12]!==0.25||r[13]!==9.75)process.exit(1);}});",
        tmp.to_str().unwrap()
    );
    let out = Command::new("node").args(["-e", &js]).output().unwrap();
    let _ = std::fs::remove_file(&tmp);
    assert!(
        out.status.success(),
        "Node V8 execution of wasm32 fixes failed: stdout={} stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn wave4_wasm_direct_adts_match_for_defer_strings_f16_bf16_bitfield_and_try_in_v8() {
    let prog = taut_syntax::parse(r#"
pub record Point {
    x Int
    y Int
}

impl Point {
    pub pure fn manhattan(self) Int {
        (if self.x < 0 { -self.x } else { self.x }) + (if self.y < 0 { -self.y } else { self.y })
    }

    pub fn shift(inout self, dx Int, dy Int) {
        self.x += dx
        self.y += dy
    }
}

pub enum Shape {
    Unit
    Circle(Int)
    Rect(Int, Int)
}

pub record Flags {
    mode UInt32 : 4
    active UInt32 : 1
    tag UInt32 : 8
}

pub pure fn identity_gen[T](v T) T { v }

pub fn test_records_mutate_impl() Int {
    var p = Point { x = 3, y = 4 }
    let p2 = Point { ..p, x = 10 }
    mutate p {
        p.x += 2
    }
    p.shift(1, 5)
    // p = (6, 9) -> manhattan = 15; p2 = (10, 4) -> manhattan = 14
    p.manhattan() * 100 + p2.manhattan()
}

pub fn test_enums_match_all_patterns(k Int) Int {
    let s = if k == 0 { Shape.Unit } else if k == 1 { Shape.Circle(5) } else { Shape.Rect(4, 6) }
    let area = match s {
        Shape.Unit => 1
        Shape.Circle(r) => r * r
        Shape.Rect(w, h) if w == 4 => w * h
        Shape.Rect(w, h) => w + h
    }
    let pt = Point { x = k, y = 7 }
    let rec_v = match pt {
        Point { x = n @ 1..=3, y = 7 } => n * 10
        Point { x = 0, .. } => 5
        _ => 99
    }
    let tup_v = match (k, true) {
        (0, false) => 1
        (0, true) => 2
        (x, true) => x + 3
        _ => 0
    }
    area * 1000 + rec_v * 10 + tup_v
}

pub fn test_tuples_lists_arrays_for_and_concat() Int {
    let pair = (10, 20)
    let (a, b) = pair
    let t0 = pair.0 + pair.1
    var xs = [1, 2, 3]
    xs.push(4)
    xs.push(5)
    xs.push(6)
    let arr = [7; 4]
    var sum = 0
    for i in 0..=10 step 2 {
        if i == 4 { continue }
        if i == 10 { break }
        sum += i
    }
    // sum = 0 + 2 + 6 + 8 = 16
    var lsum = 0
    for v in xs {
        lsum += v
    }
    // lsum = 1+2+3+4+5+6 = 21, len(xs) = 6, arr[2] = 7, a+b = 30, t0 = 30
    sum + lsum + len(xs) + arr[2] + a + b + t0
}

pub fn test_strings_and_match() Int {
    let s = "hello" ++ "_" ++ "wasm"
    let eq = if s == "hello_wasm" { 1 } else { 0 }
    let m = match s {
        "other" => 10
        "hello_wasm" => 42
        _ => 0
    }
    len(s) * 100 + eq * 10 + m
}

fn try_result_helper(x Int) Result[Int, Text] {
    let narrow = (x as? UInt8)?
    Ok((narrow as Int) + 1)
}

fn try_opt_helper(x Int) Option[Int] {
    let opt = if x >= 0 { Some(x * 2) } else { None }
    let v = opt?
    Some(v + 3)
}

pub fn test_option_try_and_try_cast(x Int) Int {
    let r = match try_result_helper(x) {
        Ok(v) => v
        Err(_) => -1
    }
    let o = match try_opt_helper(x) {
        Some(v) => v
        None => -10
    }
    if x < 0 { o } else { r }
}

pub fn test_defer_lifo(early Bool) Int {
    var log = 0
    defer { log = log * 10 + 1 }
    defer { log = log * 10 + 2 }
    if early {
        // LIFO defer runs on early return (doesn't mutate already-captured return expr 77)
        return 77
    }
    // Block with inner defer mutating outer `log` before normal exit
    {
        defer { log = log * 10 + 3 }
        defer { log = log * 10 + 4 }
        log = 9
    }
    // log is now 943; outer defers run after `log` is captured as tail value
    log
}

pub fn test_f16_bf16_bitfield_and_generics() Int {
    let a = 1.5 as Float16
    let b = 2.25 as Float16
    let c = a + b
    let d = c - b
    let m = (a * b) / a
    let f16_ok = if c == (3.75 as Float16) && d == a && m == b && (-a) < (0.0 as Float16) && a != b && a <= b && b > a && b >= a { 1 } else { 0 }

    let x = 1.5 as BFloat16
    let y = 0.5 as BFloat16
    let z = ((x * y) + (0.25 as BFloat16)) - (0.0 as BFloat16)
    let q = z / (2.0 as BFloat16)
    let bf16_ok = if z == (1.0 as BFloat16) && q == y && (-y) < (0.0 as BFloat16) && x != y && y <= x && x > y && x >= y { 1 } else { 0 }

    let f = Flags { mode = 5u32, active = 1u32, tag = 42u32 }
    let bf_sum = (f.mode as Int) + (f.active as Int) + (f.tag as Int) // 5 + 1 + 42 = 48
    let g = identity_gen[Int](100)
    f16_ok * 10000 + bf16_ok * 1000 + bf_sum + g
}
"#)
    .unwrap();
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "Wave 4 Wasm verify failed: {:?}", rep.diagnostics);

    let bytes = compile_program_to_wasm(&prog).expect("Wave 4 wasm32 compile");
    let tmp = std::env::temp_dir().join(format!("taut_wave4_wasm_{}.wasm", std::process::id()));
    std::fs::write(&tmp, &bytes).unwrap();
    let js = format!(
        r#"
const fs = require('fs');
const buf = fs.readFileSync({:?});
WebAssembly.instantiate(buf).then(({{ instance }}) => {{
  const e = instance.exports;
  const r = {{
    rec: Number(e.test_records_mutate_impl()),
    m0: Number(e.test_enums_match_all_patterns(0n)),
    m1: Number(e.test_enums_match_all_patterns(1n)),
    m2: Number(e.test_enums_match_all_patterns(2n)),
    col: Number(e.test_tuples_lists_arrays_for_and_concat()),
    str: Number(e.test_strings_and_match()),
    try_ok: Number(e.test_option_try_and_try_cast(200n)),
    try_none: Number(e.test_option_try_and_try_cast(300n)),
    try_opt_none: Number(e.test_option_try_and_try_cast(-5n)),
    def_early: Number(e.test_defer_lifo(1n)),
    def_norm: Number(e.test_defer_lifo(0n)),
    f16_bf: Number(e.test_f16_bf16_bitfield_and_generics()),
  }};
  console.log(JSON.stringify(r));
  if (r.rec !== 1514) process.exit(11);
  if (r.m0 !== 1052) process.exit(12);
  if (r.m1 !== 25104) process.exit(13);
  if (r.m2 !== 24205) process.exit(14);
  if (r.col !== 110) process.exit(15);
  if (r.str !== 1052) process.exit(16);
  if (r.try_ok !== 201) process.exit(17);
  if (r.try_none !== -1) process.exit(18);
  if (r.try_opt_none !== -10) process.exit(22);
  if (r.def_early !== 77) process.exit(19);
  if (r.def_norm !== 943) process.exit(20);
  if (r.f16_bf !== 11148) process.exit(21);
}});
"#,
        tmp.to_str().unwrap()
    );
    let out = Command::new("node").args(["-e", &js]).output().unwrap();
    let _ = std::fs::remove_file(&tmp);
    assert!(
        out.status.success(),
        "Wave 4 Node V8 execution failed (code={:?}): stdout={} stderr={}",
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn single_source_mir_to_wasm32_primary_path_and_v8_parity() {
    let prog = taut_syntax::parse(r#"
pub record Vec2 {
    x Int
    y Int
}

pub enum Shape {
    Circle(Int)
    Rect(Int, Int)
    Empty
}

pub fn add_inout(inout acc Int, delta Int) Int {
    acc = acc + delta
    acc
}

pub fn shape_area(kind Int, a Int, b Int) Int {
    let s = if kind == 0 {
        Shape.Circle(a)
    } else if kind == 1 {
        Shape.Rect(a, b)
    } else {
        Shape.Empty
    }
    match s {
        Shape.Circle(r) => r * r * 3
        Shape.Rect(w, h) => w * h
        Shape.Empty => 0
    }
}

pub fn fib_iter(n Int) Int {
    var a = 0
    var b = 1
    var i = 0
    while i < n {
        let nxt = a + b
        a = b
        b = nxt
        i = i + 1
    }
    a
}

pub fn list_record_text_defer(n Int) Int {
    var acc = 0
    defer {
        acc = acc + 1000
    }
    var p = Vec2 { x = 3, y = 4 }
    p.x = p.x + n
    var xs List[Int] = [10, 20]
    for i in 0..n {
        xs.push(i * 2)
    }
    let msg = "hi" ++ "-" ++ "wasm"
    let t_bonus = if msg == "hi-wasm" && len(msg) == 7 { 50 } else { 0 }
    discard add_inout(acc, p.x + p.y + xs[0] + xs[2] + len(xs) + t_bonus)
    acc
}

pub fn checked_overflow_trap(x Int) Int {
    x + 1
}
"#)
    .unwrap();
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    let (bytes, stats) =
        compile_program_to_wasm_with_mir_stats(&prog).expect("MIR -> wasm32 compile");
    for fn_name in [
        "add_inout",
        "shape_area",
        "fib_iter",
        "list_record_text_defer",
        "checked_overflow_trap",
    ] {
        assert!(
            stats.lowered_from_mir.iter().any(|s| s == fn_name),
            "expected `{}` to compile via single-source taut-mir -> Wasm32, stats={:?}",
            fn_name,
            stats
        );
    }

    // Differential check against `taut_mir::eval_mir_fn` on the exact same MIR!
    let mir = taut_mir::lower_program_to_ssa_mir(&prog, &rep.mir.to_mir_hints());
    let mir_area_0 = taut_mir::eval_mir_fn(&mir, "shape_area", &[taut_mir::MirValue::Int(0), taut_mir::MirValue::Int(4), taut_mir::MirValue::Int(0)]).unwrap().as_i64().unwrap();
    let mir_area_1 = taut_mir::eval_mir_fn(&mir, "shape_area", &[taut_mir::MirValue::Int(1), taut_mir::MirValue::Int(6), taut_mir::MirValue::Int(7)]).unwrap().as_i64().unwrap();
    let mir_fib = taut_mir::eval_mir_fn(&mir, "fib_iter", &[taut_mir::MirValue::Int(12)]).unwrap().as_i64().unwrap();
    assert_eq!(mir_area_0, 48);
    assert_eq!(mir_area_1, 42);
    assert_eq!(mir_fib, 144);
    assert!(
        taut_mir::eval_mir_fn(&mir, "checked_overflow_trap", &[taut_mir::MirValue::Int(i64::MAX)]).is_err(),
        "MIR eval must trap on i64::MAX + 1"
    );

    let tmp = std::env::temp_dir().join(format!("taut_mir_wasm_{}.wasm", std::process::id()));
    std::fs::write(&tmp, &bytes).unwrap();
    let js = format!(
        r#"
const fs = require('fs');
const buf = fs.readFileSync({:?});
WebAssembly.instantiate(buf).then(({{ instance }}) => {{
  const e = instance.exports;
  const r = {{
    a0: Number(e.shape_area(0n, 4n, 0n)),
    a1: Number(e.shape_area(1n, 6n, 7n)),
    a2: Number(e.shape_area(2n, 0n, 0n)),
    fib: Number(e.fib_iter(12n)),
    combo: Number(e.list_record_text_defer(3n)),
  }};
  let trapped = false;
  try {{ e.checked_overflow_trap(9223372036854775807n); }} catch (_) {{ trapped = true; }}
  console.log(JSON.stringify({{ ...r, trapped }}));
  if (r.a0 !== 48) process.exit(11);
  if (r.a1 !== 42) process.exit(12);
  if (r.a2 !== 0) process.exit(13);
  if (r.fib !== 144) process.exit(14);
  // p.x=6, p.y=4, xs=[10,20,0,2,4], len=5, t_bonus=50 => acc before defer = 75 (returned before defer!)
  if (r.combo !== 75) process.exit(15);
  if (!trapped) process.exit(16);
}});
"#,
        tmp.to_str().unwrap()
    );
    let out = Command::new("node").args(["-e", &js]).output().unwrap();
    let _ = std::fs::remove_file(&tmp);
    assert!(
        out.status.success(),
        "MIR -> Wasm32 V8 execution failed (code={:?}): stdout={} stderr={}",
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}
