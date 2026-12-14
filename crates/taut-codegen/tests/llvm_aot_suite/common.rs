use std::sync::Mutex;
use taut_llvm::llvm_aot::*;
use taut_syntax::parse;


pub(super) static PERCEUS_TEST_LOCK: Mutex<()> = Mutex::new(());


pub(super) fn mir_cranelift_llvm_control_flow_consistency_impl() {
    let src = r#"
pub fn basic_if(flag Int, x Int) Int {
    if flag != 0 { x + 10 } else { x - 20 }
}

pub fn nested_if(a Int, b Int) Int {
    if a > 0 {
        if b > 0 { a + b + 100 } else { a - b + 200 }
    } else {
        if b > 0 { b - a + 300 } else { -a - b + 400 }
    }
}

pub fn early_ret_then(flag Int, x Int) Int {
    let v = if flag != 0 { return 100 } else { x + 1 }
    v + 5
}

pub fn early_ret_else(flag Int, x Int) Int {
    let v = if flag != 0 { x + 2 } else { return -100 }
    v * 3
}

pub fn early_ret_both(flag Int, x Int) Int {
    discard if flag != 0 { return x + 10 } else { return x - 10 }
    999
}

pub fn early_ret_in_cond(a Int, b Int) Int {
    if {
        if a > 0 { return 77 }
        b > 0
    } { 10 } else { 20 }
}

pub fn and_short_circuit_side_effect(a Int, b Int) Int {
    var side = 0
    let ok = (a > 0) && {
        side = 1
        b > 0
    }
    if ok { 10 + side } else { side }
}

pub fn or_short_circuit_side_effect(a Int, b Int) Int {
    var side = 0
    let ok = (a > 0) || {
        side = 1
        b > 0
    }
    if ok { 10 + side } else { side }
}

pub fn and_rhs_early_return(a Int, b Int) Int {
    let ok = (a > 0) && {
        if b < 0 { return -55 }
        b > 5
    }
    if ok { 1 } else { 0 }
}

pub fn or_rhs_early_return(a Int, b Int) Int {
    let ok = (a > 0) || {
        if b < 0 { return -66 }
        b > 5
    }
    if ok { 1 } else { 0 }
}

pub fn let_early_return_and_shadow(a Int, b Int) Int {
    let x = if a > 0 { return a * 2 } else { b + 1 }
    let x = x + 10
    x
}

pub fn if_var_mutation_and_merge(a Int, b Int) Int {
    var acc = 5
    let v = if a > 0 {
        acc += 10
        if b > 0 { return acc + 1 }
        acc
    } else {
        acc -= 2
        acc * 2
    }
    v + acc
}

pub fn compound_assign_rhs_side_effect(a Int, b Int) Int {
    var x = a
    x += {
        x = b
        2
    }
    x
}

pub fn implies_short_circuit_side_effect(a Int, b Int) Int {
    var side = 0
    let ok = (a > 0) => {
        side = 1
        b > 0
    }
    if ok { 10 + side } else { side }
}

pub fn implies_rhs_early_return(a Int, b Int) Int {
    let ok = (a > 0) => {
        if b < 0 { return -77 }
        b > 5
    }
    if ok { 1 } else { 0 }
}

pub fn match_lit_or_guard_fallthrough(a Int, b Int) Int {
    var trace = 0
    let v = match a {
        -2 | 0 => 10 + b
        n if { trace += 1; n > b } => n * 3 + trace
        n if { trace += 10; n == 1 } => 50 + trace
        _ => b - trace
    }
    v + trace
}

pub fn match_scrutinee_once_and_guard_ret(a Int, b Int) Int {
    var ticks = 0
    let r = match { ticks += 1; a } {
        n if { if b < 0 { return -100 - n }; n == 7 } => 70 + ticks
        1 => 11 + ticks
        _ => ticks * 5 + b
    }
    r + ticks
}

pub fn match_bool_exhaustive(a Int, b Int) Int {
    match a > b {
        true => a - b
        false => b - a + 1
    }
}

pub fn while_sum_continue(a Int, b Int) Int {
    var n = if a < 0 { -a } else { a }
    var i = 0
    var acc = 0
    while i < n {
        i += 1
        if i == 2 { continue }
        acc += i + b
    }
    acc
}

pub fn while_break_early_ret(a Int, b Int) Int {
    var i = 0
    var acc = 0
    while i < 10 {
        if i == a { break }
        if i == b { return acc + 1000 }
        acc += i
        i += 1
    }
    acc + i
}

pub fn while_match_combined(a Int, b Int) Int {
    var i = 0
    var acc = 0
    while i < 8 {
        i += 1
        let delta = match i {
            1 | 2 => a
            n if n == b => { break }
            n if n == 5 => { continue }
            _ => i
        }
        acc += delta
    }
    acc
}

pub fn main() Int {
    let xs = [-2, 0, 1, 7]
    let ys = [-3, 0, 2, 8]
    var i = 0
    var checksum = 0
    while i < 4 {
        var j = 0
        while j < 4 {
            let a = xs[i]
            let b = ys[j]
            let r0 = basic_if(a, b)
            let r1 = nested_if(a, b)
            let r2 = early_ret_then(a, b)
            let r3 = early_ret_else(a, b)
            let r4 = early_ret_both(a, b)
            let r5 = early_ret_in_cond(a, b)
            let r6 = and_short_circuit_side_effect(a, b)
            let r7 = or_short_circuit_side_effect(a, b)
            let r8 = and_rhs_early_return(a, b)
            let r9 = or_rhs_early_return(a, b)
            let r10 = let_early_return_and_shadow(a, b)
            let r11 = if_var_mutation_and_merge(a, b)
            let r12 = compound_assign_rhs_side_effect(a, b)
            let r13 = implies_short_circuit_side_effect(a, b)
            let r14 = implies_rhs_early_return(a, b)
            let r15 = match_lit_or_guard_fallthrough(a, b)
            let r16 = match_scrutinee_once_and_guard_ret(a, b)
            let r17 = match_bool_exhaustive(a, b)
            let r18 = while_sum_continue(a, b)
            let r19 = while_break_early_ret(a, b)
            let r20 = while_match_combined(a, b)
            discard print(a)
            discard print(b)
            discard print(r0)
            discard print(r1)
            discard print(r2)
            discard print(r3)
            discard print(r4)
            discard print(r5)
            discard print(r6)
            discard print(r7)
            discard print(r8)
            discard print(r9)
            discard print(r10)
            discard print(r11)
            discard print(r12)
            discard print(r13)
            discard print(r14)
            discard print(r15)
            discard print(r16)
            discard print(r17)
            discard print(r18)
            discard print(r19)
            discard print(r20)
            checksum += r0 + r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8 + r9 + r10 + r11 + r12 + r13 + r14 + r15 + r16 + r17 + r18 + r19 + r20
            j += 1
        }
        i += 1
    }
    checksum
}
"#;
    let prog = parse(src).expect("parse control-flow differential suite");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    // 1. Lower to base MIR (unoptimized + optimized) and verify IR invariants statically
    let base_mir = taut_mir::lower_program_to_mir(&prog);
    taut_mir::verify_mir_program(&base_mir).expect("base MIR must pass static IR verifier");
    let opt_mir = taut_mir::lower_program_to_ssa_mir(&prog, &rep.mir.to_mir_hints());
    taut_mir::verify_mir_program(&opt_mir).expect("optimized MIR must pass static IR verifier");

    // 2. Compile with Cranelift JIT
    let jit = taut_codegen::JitProgram::compile(&prog).expect("Cranelift JIT compile");

    // 3. Compile & run with LLVM AOT (-O2)
    let pid = std::process::id();
    let bin = std::env::temp_dir().join(format!("taut_cf_diff_{}", pid));
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    opts.apply_ssa_mir(&opt_mir);
    let (_art, run) = compile_and_run_for_test(&prog, &bin, &opts).expect("LLVM AOT compile/run");
    let stdout = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success() && (!stdout.contains("live_objects=") || stdout.contains("live_objects=0")),
        "LLVM AOT run failed:\nstdout={}\nstderr={}",
        stdout,
        String::from_utf8_lossy(&run.stderr)
    );

    let fns = [
        "basic_if",
        "nested_if",
        "early_ret_then",
        "early_ret_else",
        "early_ret_both",
        "early_ret_in_cond",
        "and_short_circuit_side_effect",
        "or_short_circuit_side_effect",
        "and_rhs_early_return",
        "or_rhs_early_return",
        "let_early_return_and_shadow",
        "if_var_mutation_and_merge",
        "compound_assign_rhs_side_effect",
        "implies_short_circuit_side_effect",
        "implies_rhs_early_return",
        "match_lit_or_guard_fallthrough",
        "match_scrutinee_once_and_guard_ret",
        "match_bool_exhaustive",
        "while_sum_continue",
        "while_break_early_ret",
        "while_match_combined",
    ];

    let mut llvm_rows: std::collections::BTreeMap<(i64, i64), Vec<i64>> = std::collections::BTreeMap::new();
    let parsed_ints: Vec<i64> = stdout
        .lines()
        .filter_map(|line| line.trim().parse::<i64>().ok())
        .collect();
    let stride = 2 + fns.len();
    assert_eq!(
        parsed_ints.len(),
        16 * stride,
        "expected {} printed ints from LLVM AOT, got {}:\n{}",
        16 * stride,
        parsed_ints.len(),
        stdout
    );
    for chunk in parsed_ints.chunks_exact(stride) {
        llvm_rows.insert((chunk[0], chunk[1]), chunk[2..].to_vec());
    }
    assert_eq!(llvm_rows.len(), 16, "expected 16 (a,b) rows from LLVM AOT");

    let mut checked_cases = 0usize;
    for &a in &[-2i64, 0, 1, 7] {
        for &b in &[-3i64, 0, 2, 8] {
            let llvm_vals = llvm_rows.get(&(a, b)).expect("missing LLVM row");
            for (idx, &fname) in fns.iter().enumerate() {
                let mir_base = taut_mir::eval_mir_fn(
                    &base_mir,
                    fname,
                    &[taut_mir::MirValue::Int(a), taut_mir::MirValue::Int(b)],
                )
                .unwrap_or_else(|e| panic!("base MIR eval failed for {}({}, {}): {}", fname, a, b, e))
                .as_i64()
                .unwrap();
                let mir_opt = taut_mir::eval_mir_fn(
                    &opt_mir,
                    fname,
                    &[taut_mir::MirValue::Int(a), taut_mir::MirValue::Int(b)],
                )
                .unwrap_or_else(|e| panic!("opt MIR eval failed for {}({}, {}): {}", fname, a, b, e))
                .as_i64()
                .unwrap();
                let jit_val = jit
                    .call_2(fname, a, b)
                    .unwrap_or_else(|e| panic!("JIT failed for {}({}, {}): {}", fname, a, b, e));
                let llvm_val = llvm_vals[idx];
                assert_eq!(
                    mir_base, mir_opt,
                    "base MIR vs opt MIR mismatch for {}({}, {})",
                    fname, a, b
                );
                assert_eq!(
                    mir_base, jit_val,
                    "MIR vs Cranelift JIT mismatch for {}({}, {})",
                    fname, a, b
                );
                assert_eq!(
                    jit_val, llvm_val,
                    "Cranelift JIT vs LLVM AOT mismatch for {}({}, {})",
                    fname, a, b
                );
                checked_cases += 1;
            }
        }
    }
    assert_eq!(checked_cases, 336);
    // Explicitly check P1-1 case: x = 1; x += { x = 10; 2 } == 12 across MIR & JIT!
    let p1_mir = taut_mir::eval_mir_fn(
        &base_mir,
        "compound_assign_rhs_side_effect",
        &[taut_mir::MirValue::Int(1), taut_mir::MirValue::Int(10)],
    )
    .unwrap()
    .as_i64()
    .unwrap();
    let p1_jit = jit.call_2("compound_assign_rhs_side_effect", 1, 10).unwrap();
    assert_eq!(p1_mir, 12);
    assert_eq!(p1_jit, 12);
}

/// 4-way frontend + SSA MIR interpreter parity check used by `evolve_round7..16`
/// alongside Cranelift JIT and LLVM AOT `-O2` (replaces legacy `crates/taut-evolve`
/// symbolic evaluator per `D-75` Stage 1).
pub(super) fn assert_verifier_and_mir_parity(
    shared_defs: &str,
    expected: i64,
    wrong: i64,
    label: &str,
) {
    let prefix = if shared_defs.contains("impl Eq for ") && !shared_defs.contains("trait Eq") {
        "trait Eq { fn eq(self, other Self) Bool }\n"
    } else {
        ""
    };
    let prog = parse(&format!(
        "{prefix}{shared_defs}\npub fn main() Int {{ compute() }}\n"
    ))
    .unwrap_or_else(|e| panic!("parse failed for {label}: {e}"));
    let vrep = taut_verify::check_program(&prog);
    assert!(
        vrep.ok,
        "compiler verifier must accept {label}: {:?}",
        vrep.diagnostics
    );
    let prepared = taut_lower::lower_interfaces::prepare_program_for_codegen_with_hir(
        &prog,
        Some(&vrep.mir.infallible_casts),
        vrep.verified_hir(),
        |_| Ok(()),
    )
    .unwrap_or_else(|e| panic!("MIR prep failed for {label}: {e}"));
    let mir = taut_mir::lower_program_to_ssa_mir(&prepared.program, &vrep.mir.to_mir_hints());
    let mir_val = taut_mir::eval_mir_fn(&mir, "main", &[])
        .unwrap_or_else(|e| panic!("MIR eval failed for {label}: {e}"))
        .as_i64()
        .unwrap_or_else(|e| panic!("MIR eval non-int for {label}: {e}"));
    assert_eq!(
        mir_val, expected,
        "MIR interpreter mismatch for {label}: got {mir_val}, want {expected}"
    );
    assert_ne!(
        mir_val, wrong,
        "MIR interpreter matched wrong sentinel `{wrong}` for {label}"
    );
}

