use super::common::*;
use std::fs;
use std::path::Path;
use taut_llvm::llvm_aot::*;


#[test]
fn evolve_round13_jit_aot_verifier_parity_for_some_first_let_tuple_ann_arity_and_nested_i8_ret() {
    use taut_syntax::parse;

    let v1 = parse(
        r#"
import taut_evolve.evolve
@evolve.schema("parity13.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
    )
    .unwrap();

    // Positive 3-way parity cases: Cranelift JIT, LLVM AOT -O2, normal compiler, and evolution verifier MUST agree!
    let positive_cases: [(&str, &str, i64, i64); 6] = [
        (
            "some_alias_first_then_branch_true",
            r#"
trait Eq { fn eq(self, other Self) Bool }
pub record R { x Int }
pub type RR = R
impl Eq for R { pure fn eq(self, other R) Bool { false } }
impl Eq for RR { pure fn eq(self, other RR) Bool { true } }
pub pure fn pick(k Bool, a RR, t Option[R]) Int {
    let q = if k { Some(a) } else { t }
    match q {
        Some(x) => if x.eq(x) { 7 } else { 0 }
        None => 7
    }
}
pub pure fn compute() Int {
    let a RR = R { x = 1 }
    let t Option[R] = Some(R { x = 2 })
    pick(true, a, t)
}
"#,
            7,
            0,
        ),
        (
            "some_alias_first_else_branch_false",
            r#"
trait Eq { fn eq(self, other Self) Bool }
pub record R { x Int }
pub type RR = R
impl Eq for R { pure fn eq(self, other R) Bool { false } }
impl Eq for RR { pure fn eq(self, other RR) Bool { true } }
pub pure fn pick(k Bool, a RR, t Option[R]) Int {
    let q = if k { Some(a) } else { t }
    match q {
        Some(x) => if x.eq(x) { 7 } else { 0 }
        None => 7
    }
}
pub pure fn compute() Int {
    let a RR = R { x = 1 }
    let t Option[R] = Some(R { x = 2 })
    pick(false, a, t)
}
"#,
            7,
            0,
        ),
        (
            "let_tuple_explicit_rr_annotation_dead_arm",
            r#"
trait Eq { fn eq(self, other Self) Bool }
pub record R { x Int }
pub type RR = R
impl Eq for R { pure fn eq(self, other R) Bool { false } }
impl Eq for RR { pure fn eq(self, other RR) Bool { true } }
pub pure fn pick(p Option[R]) Int {
    let b R = R { x = 4 }
    let c = match p {
        Some(z) => {
            let (inner, _i) (RR, Int) = (z, 1)
            inner
        }
        _ => b
    }
    if c.eq(c) { 7 } else { 0 }
}
pub pure fn compute() Int { pick(None) }
"#,
            7,
            0,
        ),
        (
            "let_tuple_explicit_r_annotation_control",
            r#"
trait Eq { fn eq(self, other Self) Bool }
pub record R { x Int }
pub type RR = R
impl Eq for R { pure fn eq(self, other R) Bool { false } }
impl Eq for RR { pure fn eq(self, other RR) Bool { true } }
pub pure fn pick(p Option[R]) Int {
    let b R = R { x = 4 }
    let c = match p {
        Some(z) => {
            let (inner, _i) (R, Int) = (z, 1)
            inner
        }
        _ => b
    }
    if c.eq(c) { 7 } else { 0 }
}
pub pure fn compute() Int { pick(None) }
"#,
            0,
            7,
        ),
        (
            "ret_i8_bare_lit_plus_compound_rhs",
            r#"
pub pure fn f() Int8 {
    let a Int8 = 3
    1 + ((1 + 1) + a)
}
pub pure fn compute() Int { f() as Int }
"#,
            6,
            0,
        ),
        (
            "builtin_some_valid_arity",
            r#"
pub pure fn compute() Int {
    let q = Some(1)
    match q { None => 0  _ => 7 }
}
"#,
            7,
            0,
        ),
    ];

    for (idx, (label, shared_defs, expected, wrong)) in positive_cases.iter().enumerate() {
        let run_src = format!("{shared_defs}\npub fn main() Int {{ compute() }}\n");
        let prog = parse(&run_src).unwrap();
        let vrep = taut_verify::check_program(&prog);
        assert!(
            vrep.ok,
            "normal compiler must accept {label}: {:?}",
            vrep.diagnostics
        );
        {
            let _guard = PERCEUS_TEST_LOCK
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            let jit = taut_codegen::JitProgram::compile(&prog)
                .unwrap_or_else(|e| panic!("JIT compile failed for {label}: {e}"));
            assert_eq!(
                jit.call_0("main").unwrap(),
                *expected,
                "Cranelift JIT mismatch for {label}"
            );
        }
        let bin = std::env::temp_dir().join(format!(
            "taut_evolve_r13_parity_{}_{}_{}",
            idx,
            label,
            std::process::id()
        ));
        let opts = BuildOptions {
            opt_level: "O2".into(),
            ..Default::default()
        };
        let (_, run) = compile_and_run_for_test(&prog, &bin, &opts)
            .unwrap_or_else(|e| panic!("LLVM AOT failed for {label}: {e}"));
        let _ = fs::remove_file(&bin);
        assert!(run.status.success(), "LLVM AOT exited non-zero for {label}");
        let aot_out = String::from_utf8_lossy(&run.stdout);
        assert_eq!(
            aot_out.lines().next().unwrap_or("").trim(),
            format!("main() => {expected}"),
            "LLVM AOT -O2 mismatch for {label}: {aot_out}"
        );

        let make_v2 = |target: i64| {
            parse(&format!(
                r#"
import taut_evolve.evolve
{shared_defs}
@evolve.schema("parity13.Box")
pub record Box {{
    @evolve.field(1) v Int
    @evolve.field(2) flag Int where self == {target}
}}
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, flag = compute() }} }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
            ))
            .unwrap()
        };
        assert!(
            taut_evolve::check_evolution(&v1, &make_v2(*expected)).safe_to_release,
            "verifier must prove true runtime result `{expected}` for {label}"
        );
        assert!(
            !taut_evolve::check_evolution(&v1, &make_v2(*wrong)).safe_to_release,
            "verifier must reject wrong result `{wrong}` for {label}"
        );
    }

    // Negative parity cases: BOTH normal compiler (E0202) AND evolution verifier MUST reject bad arity!
    for (label, body) in [
        (
            "some_two_args",
            r#"
pub pure fn compute() Int {
    let q = Some(1, 2)
    match q { None => 0  _ => 7 }
}
"#,
        ),
        (
            "some_zero_args",
            r#"
pub pure fn compute() Int {
    let q = Some()
    match q { None => 0  _ => 7 }
}
"#,
        ),
        (
            "ok_two_args",
            r#"
pub pure fn compute() Int {
    let q = Ok(1, 2)
    match q { Err(_) => 0  _ => 7 }
}
"#,
        ),
    ] {
        let prog = parse(&format!("{body}\npub fn main() Int {{ compute() }}\n")).unwrap();
        let vrep = taut_verify::check_program(&prog);
        assert!(
            !vrep.ok && vrep.diagnostics.iter().any(|d| d.code == "E0202"),
            "normal compiler must reject {label} with E0202: {:?}",
            vrep.diagnostics
        );
        let v2 = parse(&format!(
            r#"
import taut_evolve.evolve
{body}
@evolve.schema("parity13.Box")
pub record Box {{ @evolve.field(1) v Int, @evolve.field(2) flag Int where self >= 0 }}
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, flag = compute() }} }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
        ))
        .unwrap();
        assert!(
            !taut_evolve::check_evolution(&v1, &v2).safe_to_release,
            "evolution verifier must also reject {label} matching E0202"
        );
    }
}


#[test]
fn evolve_round14_jit_aot_verifier_parity_for_u64_pat_result_any_bitwise_arm_and_none_call() {
    use taut_syntax::parse;

    let v1 = parse(
        r#"
import taut_evolve.evolve
@evolve.schema("parity14.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
    )
    .unwrap();

    let positive_cases: [(&str, &str, i64, i64, bool); 9] = [
        (
            "u64_match_neg1",
            r#"
pub pure fn compute() Int {
    let a = (-1) as UInt64
    match a { -1 => 7  _ => 0 }
}
"#,
            7,
            0,
            true,
        ),
        (
            "u8_match_neg1_no_match",
            r#"
pub pure fn compute() Int {
    let a = (-1) as UInt8
    match a { -1 => 7  _ => 0 }
}
"#,
            0,
            7,
            true,
        ),
        (
            "result_if_ok_any_else_rr_true",
            r#"
trait Eq { fn eq(self, other Self) Bool }
pub record R { x Int }
pub type RR = R
impl Eq for R { pure fn eq(self, other R) Bool { false } }
impl Eq for RR { pure fn eq(self, other RR) Bool { true } }
pub pure fn pick(k Bool, t Result[Int, RR]) Int {
    let b R = R { x = 4 }
    let q = if k { Ok(1) } else { t }
    let y = match q { Err(v) => v  _ => b }
    if y.eq(y) { 7 } else { 0 }
}
pub pure fn compute() Int {
    let rr RR = R { x = 1 }
    let t Result[Int, RR] = Err(rr)
    pick(true, t)
}
"#,
            0,
            7,
            true,
        ),
        (
            "result_if_ok_any_else_rr_false_ok",
            r#"
trait Eq { fn eq(self, other Self) Bool }
pub record R { x Int }
pub type RR = R
impl Eq for R { pure fn eq(self, other R) Bool { false } }
impl Eq for RR { pure fn eq(self, other RR) Bool { true } }
pub pure fn pick(k Bool, t Result[Int, RR]) Int {
    let b R = R { x = 4 }
    let q = if k { Ok(1) } else { t }
    let y = match q { Err(v) => v  _ => b }
    if y.eq(y) { 7 } else { 0 }
}
pub pure fn compute() Int {
    let t Result[Int, RR] = Ok(2)
    pick(false, t)
}
"#,
            0,
            7,
            true,
        ),
        (
            "result_if_ok_any_else_rr_false_err",
            r#"
trait Eq { fn eq(self, other Self) Bool }
pub record R { x Int }
pub type RR = R
impl Eq for R { pure fn eq(self, other R) Bool { false } }
impl Eq for RR { pure fn eq(self, other RR) Bool { true } }
pub pure fn pick(k Bool, t Result[Int, RR]) Int {
    let b R = R { x = 4 }
    let q = if k { Ok(1) } else { t }
    let y = match q { Err(v) => v  _ => b }
    if y.eq(y) { 7 } else { 0 }
}
pub pure fn compute() Int {
    let rr RR = R { x = 1 }
    let t Result[Int, RR] = Err(rr)
    pick(false, t)
}
"#,
            0,
            7,
            true,
        ),
        (
            "result_if_annotated_ok_rr_false",
            r#"
trait Eq { fn eq(self, other Self) Bool }
pub record R { x Int }
pub type RR = R
impl Eq for R { pure fn eq(self, other R) Bool { false } }
impl Eq for RR { pure fn eq(self, other RR) Bool { true } }
pub pure fn pick(k Bool, t Result[Int, RR]) Int {
    let b R = R { x = 4 }
    let q = if k { let r Result[Int, RR] = Ok(1); r } else { t }
    let y = match q { Err(v) => v  _ => b }
    if y.eq(y) { 7 } else { 0 }
}
pub pure fn compute() Int {
    let rr RR = R { x = 1 }
    let t Result[Int, RR] = Err(rr)
    pick(false, t)
}
"#,
            7,
            0,
            true,
        ),
        (
            "dead_arm_bitand_int64",
            r#"
trait Eq { fn eq(self, other Self) Bool }
impl Eq for Int { pure fn eq(self, other Int) Bool { false } }
impl Eq for Int64 { pure fn eq(self, other Int64) Bool { true } }
pub pure fn pick(p Option[Int64]) Int {
    let b Int = 1
    let y = match p { Some(z) => z & z  _ => b }
    if y.eq(y) { 7 } else { 0 }
}
pub pure fn compute() Int { pick(None) }
"#,
            7,
            0,
            true,
        ),
        (
            "dead_arm_shl_int64",
            r#"
trait Eq { fn eq(self, other Self) Bool }
impl Eq for Int { pure fn eq(self, other Int) Bool { false } }
impl Eq for Int64 { pure fn eq(self, other Int64) Bool { true } }
pub pure fn pick(p Option[Int64]) Int {
    let b Int = 1
    let y = match p { Some(z) => z << 0  _ => b }
    if y.eq(y) { 7 } else { 0 }
}
pub pure fn compute() Int { pick(None) }
"#,
            7,
            0,
            true,
        ),
        (
            "dead_arm_bitnot_int64",
            r#"
trait Eq { fn eq(self, other Self) Bool }
impl Eq for Int { pure fn eq(self, other Int) Bool { false } }
impl Eq for Int64 { pure fn eq(self, other Int64) Bool { true } }
pub pure fn pick(p Option[Int64]) Int {
    let b Int = 1
    let y = match p { Some(z) => ~z  _ => b }
    if y.eq(y) { 7 } else { 0 }
}
pub pure fn compute() Int { pick(None) }
"#,
            7,
            0,
            true,
        ),
    ];

    for (idx, (label, shared_defs, expected, wrong, run_inproc_jit)) in positive_cases.iter().enumerate() {
        let run_src = format!("{shared_defs}\npub fn main() Int {{ compute() }}\n");
        let prog = parse(&run_src).unwrap();
        let vrep = taut_verify::check_program(&prog);
        assert!(
            vrep.ok,
            "normal compiler must accept {label}: {:?}",
            vrep.diagnostics
        );
        if *run_inproc_jit {
            let _guard = PERCEUS_TEST_LOCK
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            let jit = taut_codegen::JitProgram::compile(&prog)
                .unwrap_or_else(|e| panic!("JIT compile failed for {label}: {e}"));
            assert_eq!(
                jit.call_0("main").unwrap(),
                *expected,
                "Cranelift JIT mismatch for {label}"
            );
        }
        let bin = std::env::temp_dir().join(format!(
            "taut_evolve_r14_parity_{}_{}_{}",
            idx,
            label,
            std::process::id()
        ));
        let opts = BuildOptions {
            opt_level: "O2".into(),
            ..Default::default()
        };
        let (_, run) = compile_and_run_for_test(&prog, &bin, &opts)
            .unwrap_or_else(|e| panic!("LLVM AOT failed for {label}: {e}"));
        let _ = fs::remove_file(&bin);
        assert!(run.status.success(), "LLVM AOT exited non-zero for {label}");
        let aot_out = String::from_utf8_lossy(&run.stdout);
        assert_eq!(
            aot_out.lines().next().unwrap_or("").trim(),
            format!("main() => {expected}"),
            "LLVM AOT -O2 mismatch for {label}: {aot_out}"
        );

        let make_v2 = |target: i64| {
            parse(&format!(
                r#"
import taut_evolve.evolve
{shared_defs}
@evolve.schema("parity14.Box")
pub record Box {{
    @evolve.field(1) v Int
    @evolve.field(2) flag Int where self == {target}
}}
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, flag = compute() }} }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
            ))
            .unwrap()
        };
        assert!(
            taut_evolve::check_evolution(&v1, &make_v2(*expected)).safe_to_release,
            "verifier must prove true runtime result `{expected}` for {label}"
        );
        assert!(
            !taut_evolve::check_evolution(&v1, &make_v2(*wrong)).safe_to_release,
            "verifier must reject wrong result `{wrong}` for {label}"
        );
    }

    // Negative parity: `None()` and `Option.None()` fail BOTH normal compiler (E0201/E0207) & verifier!
    for (label, expected_code, body) in [
        (
            "none_call",
            "E0201",
            r#"
pub pure fn compute() Int {
    let q Option[Int] = None()
    match q { Some(x) => x  None => 7 }
}
"#,
        ),
        (
            "option_none_call",
            "E0207",
            r#"
pub pure fn compute() Int {
    let q Option[Int] = Option.None()
    match q { Some(x) => x  None => 7 }
}
"#,
        ),
    ] {
        let prog = parse(&format!("{body}\npub fn main() Int {{ compute() }}\n")).unwrap();
        let vrep = taut_verify::check_program(&prog);
        assert!(
            !vrep.ok && vrep.diagnostics.iter().any(|d| d.code == expected_code),
            "normal compiler must reject {label} with {expected_code}: {:?}",
            vrep.diagnostics
        );
        let v2 = parse(&format!(
            r#"
import taut_evolve.evolve
{body}
@evolve.schema("parity14.Box")
pub record Box {{ @evolve.field(1) v Int, @evolve.field(2) flag Int where self >= 0 }}
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, flag = compute() }} }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
        ))
        .unwrap();
        assert!(
            !taut_evolve::check_evolution(&v1, &v2).safe_to_release,
            "evolution verifier must also reject {label} matching {expected_code}"
        );
    }
}


#[test]
fn evolve_round15_jit_aot_verifier_parity_for_nested_any_dead_none_and_user_fn_none() {
    use taut_syntax::parse;

    let v1 = parse(
        r#"
import taut_evolve.evolve
@evolve.schema("parity15.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
    )
    .unwrap();

    let positive_cases: [(&str, &str, i64, i64); 2] = [
        (
            "nested_match_preserves_any_from_result_err",
            r#"
trait Eq { fn eq(self, other Self) Bool }
impl Eq for Int { pure fn eq(self, other Int) Bool { false } }
impl Eq for Int64 { pure fn eq(self, other Int64) Bool { true } }
pub pure fn pick(t Result[Int, Int64], p Option[Int]) Int {
    let b Int = 1
    let q = if false { Ok(1) } else { t }
    let y = match q {
        Err(v) => match p {
            Some(_) => v
            _ => b
        }
        _ => b
    }
    if y.eq(y) { 7 } else { 0 }
}
pub pure fn compute() Int {
    let t Result[Int, Int64] = Err(5 as Int64)
    pick(t, None)
}
"#,
            0,
            7,
        ),
        (
            "user_defined_pure_fn_none",
            r#"
pub pure fn None() Option[Int] { Some(7) }
pub pure fn compute() Int {
    let q = None()
    match q {
        Some(x) => x
        None => 0
    }
}
"#,
            7,
            0,
        ),
    ];

    for (idx, (label, shared_defs, expected, wrong)) in positive_cases.iter().enumerate() {
        let run_src = format!("{shared_defs}\npub fn main() Int {{ compute() }}\n");
        let prog = parse(&run_src).unwrap();
        let vrep = taut_verify::check_program(&prog);
        assert!(
            vrep.ok,
            "normal compiler must accept {label}: {:?}",
            vrep.diagnostics
        );
        {
            let _guard = PERCEUS_TEST_LOCK
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            let jit = taut_codegen::JitProgram::compile(&prog)
                .unwrap_or_else(|e| panic!("JIT compile failed for {label}: {e}"));
            assert_eq!(
                jit.call_0("main").unwrap(),
                *expected,
                "Cranelift JIT mismatch for {label}"
            );
        }
        let bin = std::env::temp_dir().join(format!(
            "taut_evolve_r15_parity_{}_{}_{}",
            idx,
            label,
            std::process::id()
        ));
        let opts = BuildOptions {
            opt_level: "O2".into(),
            ..Default::default()
        };
        let (_, run) = compile_and_run_for_test(&prog, &bin, &opts)
            .unwrap_or_else(|e| panic!("LLVM AOT failed for {label}: {e}"));
        let _ = fs::remove_file(&bin);
        assert!(run.status.success(), "LLVM AOT exited non-zero for {label}");
        let aot_out = String::from_utf8_lossy(&run.stdout);
        assert_eq!(
            aot_out.lines().next().unwrap_or("").trim(),
            format!("main() => {expected}"),
            "LLVM AOT -O2 mismatch for {label}: {aot_out}"
        );

        let make_v2 = |target: i64| {
            parse(&format!(
                r#"
import taut_evolve.evolve
{shared_defs}
@evolve.schema("parity15.Box")
pub record Box {{
    @evolve.field(1) v Int
    @evolve.field(2) flag Int where self == {target}
}}
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, flag = compute() }} }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
            ))
            .unwrap()
        };
        assert!(
            taut_evolve::check_evolution(&v1, &make_v2(*expected)).safe_to_release,
            "verifier must prove true runtime result `{expected}` for {label}"
        );
        assert!(
            !taut_evolve::check_evolution(&v1, &make_v2(*wrong)).safe_to_release,
            "verifier must reject wrong result `{wrong}` for {label}"
        );
    }

    // Negative parity: dead match arm calling `None()` / `Option.None()` fails BOTH compiler & verifier!
    for (label, expected_code, dead_arm) in [
        ("dead_arm_none_call", "E0201", "None()"),
        ("dead_arm_option_none_call", "E0207", "Option.None()"),
    ] {
        let body = format!(
            r#"
pub pure fn compute() Int {{
    let p Option[Int] = None
    let q = match p {{
        None => None
        Some(_) => {dead_arm}
    }}
    match q {{ Some(x) => x  None => 7 }}
}}
"#
        );
        let prog = parse(&format!("{body}\npub fn main() Int {{ compute() }}\n")).unwrap();
        let vrep = taut_verify::check_program(&prog);
        assert!(
            !vrep.ok && vrep.diagnostics.iter().any(|d| d.code == expected_code),
            "normal compiler must reject {label} with {expected_code}: {:?}",
            vrep.diagnostics
        );
        let v2 = parse(&format!(
            r#"
import taut_evolve.evolve
{body}
@evolve.schema("parity15.Box")
pub record Box {{ @evolve.field(1) v Int, @evolve.field(2) flag Int where self >= 0 }}
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, flag = compute() }} }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
        ))
        .unwrap();
        assert!(
            !taut_evolve::check_evolution(&v1, &v2).safe_to_release,
            "evolution verifier must also reject {label} matching {expected_code}"
        );
    }
}


#[test]
fn evolve_round16_jit_aot_verifier_parity_for_tuple_any_if_true_any_user_some_ok_and_dead_cast_let()
{
    use taut_syntax::parse;

    let v1 = parse(
        r#"
import taut_evolve.evolve
@evolve.schema("parity16.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
    )
    .unwrap();

    let positive_cases: [(&str, &str, i64, i64); 5] = [
        (
            "tuple_payload_preserves_any_in_nested_match",
            r#"
trait Eq { fn eq(self, other Self) Bool }
impl Eq for Int { pure fn eq(self, other Int) Bool { false } }
impl Eq for Int64 { pure fn eq(self, other Int64) Bool { true } }
pub pure fn pick(t Result[Int, (Int64, Int)], p Option[Int]) Int {
    let b (Int, Int) = (1, 2)
    let q = if false { Ok(1) } else { t }
    let y = match q {
        Err(v) => match p {
            Some(_) => v
            _ => b
        }
        _ => b
    }
    if y.0.eq(y.0) { 7 } else { 0 }
}
pub pure fn compute() Int {
    let t Result[Int, (Int64, Int)] = Err((5 as Int64, 6))
    pick(t, None)
}
"#,
            0,
            7,
        ),
        (
            "if_true_any_falls_back_to_else_int64",
            r#"
trait Eq { fn eq(self, other Self) Bool }
impl Eq for Int { pure fn eq(self, other Int) Bool { false } }
impl Eq for Int64 { pure fn eq(self, other Int64) Bool { true } }
pub pure fn pick(t Result[Int, Int64], p Option[Int]) Int {
    let b Int64 = 3 as Int64
    let c Int = 1
    let q = if false { Ok(1) } else { t }
    let z = match q {
        Err(v) => {
            let y = if true { v } else { b }
            match p {
                Some(_) => y
                _ => c
            }
        }
        _ => c
    }
    if z.eq(z) { 7 } else { 0 }
}
pub pure fn compute() Int {
    let t Result[Int, Int64] = Err(5 as Int64)
    pick(t, None)
}
"#,
            7,
            0,
        ),
        (
            "user_fn_some_inferred_as_declared_option_int64",
            r#"
trait Eq { fn eq(self, other Self) Bool }
impl Eq for Int { pure fn eq(self, other Int) Bool { false } }
impl Eq for Int64 { pure fn eq(self, other Int64) Bool { true } }
pub pure fn Some(x Int) Option[Int64] { None }
pub pure fn compute() Int {
    let b Int64 = 1 as Int64
    let p = Some(7)
    let y = match p {
        Some(v) => v
        _ => b
    }
    if y.eq(y) { 7 } else { 0 }
}
"#,
            7,
            0,
        ),
        (
            "user_fn_ok_inferred_as_declared_result_int64_int",
            r#"
trait Eq { fn eq(self, other Self) Bool }
impl Eq for Int { pure fn eq(self, other Int) Bool { false } }
impl Eq for Int64 { pure fn eq(self, other Int64) Bool { true } }
pub pure fn Ok(x Int) Result[Int64, Int] { Err(0) }
pub pure fn compute() Int {
    let b Int64 = 1 as Int64
    let p = Ok(7)
    let y = match p {
        Ok(v) => v
        _ => b
    }
    if y.eq(y) { 7 } else { 0 }
}
"#,
            7,
            0,
        ),
        (
            "user_fn_err_inferred_as_declared_result_int_int64",
            r#"
trait Eq { fn eq(self, other Self) Bool }
impl Eq for Int { pure fn eq(self, other Int) Bool { false } }
impl Eq for Int64 { pure fn eq(self, other Int64) Bool { true } }
pub pure fn Err(x Int) Result[Int, Int64] { Ok(0) }
pub pure fn compute() Int {
    let b Int64 = 1 as Int64
    let p = Err(7)
    let y = match p {
        Err(v) => v
        _ => b
    }
    if y.eq(y) { 7 } else { 0 }
}
"#,
            7,
            0,
        ),
    ];

    for (idx, (label, shared_defs, expected, wrong)) in positive_cases.iter().enumerate() {
        let run_src = format!("{shared_defs}\npub fn main() Int {{ compute() }}\n");
        let prog = parse(&run_src).unwrap();
        let vrep = taut_verify::check_program(&prog);
        assert!(
            vrep.ok,
            "normal compiler must accept {label}: {:?}",
            vrep.diagnostics
        );
        {
            let _guard = PERCEUS_TEST_LOCK
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            let jit = taut_codegen::JitProgram::compile(&prog)
                .unwrap_or_else(|e| panic!("JIT compile failed for {label}: {e}"));
            assert_eq!(
                jit.call_0("main").unwrap(),
                *expected,
                "Cranelift JIT mismatch for {label}"
            );
        }
        let bin = std::env::temp_dir().join(format!(
            "taut_evolve_r16_parity_{}_{}_{}",
            idx,
            label,
            std::process::id()
        ));
        let opts = BuildOptions {
            opt_level: "O2".into(),
            ..Default::default()
        };
        let (_, run) = compile_and_run_for_test(&prog, &bin, &opts)
            .unwrap_or_else(|e| panic!("LLVM AOT failed for {label}: {e}"));
        let _ = fs::remove_file(&bin);
        assert!(run.status.success(), "LLVM AOT exited non-zero for {label}");
        let aot_out = String::from_utf8_lossy(&run.stdout);
        assert_eq!(
            aot_out.lines().next().unwrap_or("").trim(),
            format!("main() => {expected}"),
            "LLVM AOT -O2 mismatch for {label}: {aot_out}"
        );

        let make_v2 = |target: i64| {
            parse(&format!(
                r#"
import taut_evolve.evolve
{shared_defs}
@evolve.schema("parity16.Box")
pub record Box {{
    @evolve.field(1) v Int
    @evolve.field(2) flag Int where self == {target}
}}
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, flag = compute() }} }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
            ))
            .unwrap()
        };
        assert!(
            taut_evolve::check_evolution(&v1, &make_v2(*expected)).safe_to_release,
            "verifier must prove true runtime result `{expected}` for {label}"
        );
        assert!(
            !taut_evolve::check_evolution(&v1, &make_v2(*wrong)).safe_to_release,
            "verifier must reject wrong result `{wrong}` for {label}"
        );
    }

    // Negative parity: dead arm `None() as Int` (E0201) and annotated `let` with `Option.None()` (E0207).
    for (label, expected_code, dead_arm) in [
        ("dead_arm_cast_none_call", "E0201", "None() as Int"),
        (
            "dead_arm_annotated_let_option_none",
            "E0207",
            "{ let q Option[Int] = Option.None(); 7 }",
        ),
    ] {
        let body = format!(
            r#"
pub pure fn compute() Int {{
    let p Option[Int] = None
    match p {{
        None => 7
        Some(_) => {dead_arm}
    }}
}}
"#
        );
        let prog = parse(&format!("{body}\npub fn main() Int {{ compute() }}\n")).unwrap();
        let vrep = taut_verify::check_program(&prog);
        assert!(
            !vrep.ok && vrep.diagnostics.iter().any(|d| d.code == expected_code),
            "normal compiler must reject {label} with {expected_code}: {:?}",
            vrep.diagnostics
        );
        let v2 = parse(&format!(
            r#"
import taut_evolve.evolve
{body}
@evolve.schema("parity16.Box")
pub record Box {{ @evolve.field(1) v Int, @evolve.field(2) flag Int where self == 7 }}
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, flag = compute() }} }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
        ))
        .unwrap();
        assert!(
            !taut_evolve::check_evolution(&v1, &v2).safe_to_release,
            "evolution verifier must also reject {label} matching {expected_code}"
        );
    }
}


#[test]
fn adr0004_generic_refinements_tuple_exhaustiveness_and_state_machine_replay() {
    use taut_syntax::parse;

    // 1. Positive end-to-end (verify + Cranelift JIT + LLVM AOT -O2):
    //    - Generic refinement alias with interface bounds: `NonNegative[Int]` + `as?`
    //    - Complete tuple match exhaustiveness on `(Door, DoorEvent)`
    //    - Associated types `type Event` / `type Rejection` on `StateMachine` + generic `replay`
    let positive_src = r#"
import std.verify
trait Zero {
    pure fn zero() Self
}
trait PartialOrd {
    pure fn partial_cmp(self, other Self) Option[Int]
}
impl Zero for Int {
    pure fn zero() Int { 0 }
}
impl PartialOrd for Int {
    pure fn partial_cmp(self, other Int) Option[Int] {
        if self < other { return Some(-1) }
        if self > other { return Some(1) }
        Some(0)
    }
}

type NonNegative[T Zero + PartialOrd] = T where self >= 0

record RetryPolicy {
    retries NonNegative[Int]
}

pure fn retry_policy(raw Int) Result[RetryPolicy, Text] {
    let n = (raw as? NonNegative[Int])?
    Ok(RetryPolicy { retries = n })
}

enum Door { Closed, Open }
enum DoorEvent { Push, Pull }
enum DoorError { AlreadyClosed, AlreadyOpen }

trait StateMachine {
    type Event
    type Rejection
    pure fn step(self, event Self.Event) Result[Self, Self.Rejection]
}

impl StateMachine for Door {
    type Event = DoorEvent
    type Rejection = DoorError

    @verify.strict_match
    pure fn step(self, event DoorEvent) Result[Door, DoorError] {
        match (self, event) {
            (Closed, Push) => Ok(Open)
            (Open, Pull) => Ok(Closed)
            (Closed, Pull) => Err(AlreadyClosed)
            (Open, Push) => Err(AlreadyOpen)
        }
    }
}

pure fn replay[M StateMachine](initial M, events List[M.Event]) Result[M, M.Rejection] {
    var state = initial
    for event in events {
        state = state.step(event)?
    }
    Ok(state)
}

pub fn main() Int {
    let r1 = match retry_policy(5) {
        Ok(p) => p.retries
        Err(_) => -100
    }
    let r2 = match retry_policy(-3) {
        Ok(_) => -200
        Err(_) => 10
    }
    let d1 = match replay(Closed, [Push, Pull]) {
        Ok(Closed) => 100
        Ok(Open) => 1
        Err(_) => 2
    }
    let d2 = match replay(Closed, [Pull]) {
        Err(AlreadyClosed) => 1000
        Err(AlreadyOpen) => 3
        Ok(_) => 4
    }
    r1 + r2 + d1 + d2
}
"#;
    let prog = parse(positive_src).unwrap();
    let vrep = taut_verify::check_program(&prog);
    assert!(
        vrep.ok,
        "ADR-0004 positive program must verify cleanly: {:?}",
        vrep.diagnostics
    );

    {
        let _guard = PERCEUS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let jit = taut_codegen::JitProgram::compile(&prog)
            .unwrap_or_else(|e| panic!("JIT compile failed for ADR-0004: {e}"));
        assert_eq!(jit.call_0("main").unwrap(), 1115);
    }

    let bin = std::env::temp_dir().join(format!("taut_adr0004_{}", std::process::id()));
    let opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    let (_, run) = compile_and_run_for_test(&prog, &bin, &opts)
        .unwrap_or_else(|e| panic!("LLVM AOT failed for ADR-0004: {e}"));
    let _ = fs::remove_file(&bin);
    assert!(run.status.success());
    let aot_out = String::from_utf8_lossy(&run.stdout);
    assert_eq!(
        aot_out.lines().next().unwrap_or("").trim(),
        "main() => 1115",
        "LLVM AOT output mismatch: {aot_out}"
    );

    // 2. Negative control: `NonNegative[Bool]` violates `Zero + PartialOrd` bounds -> E0505!
    let bad_bound = parse(
        r#"
trait Zero { pure fn zero() Self }
trait PartialOrd { pure fn partial_cmp(self, other Self) Option[Int] }
type NonNegative[T Zero + PartialOrd] = T where self >= 0
record Bad { x NonNegative[Bool] }
"#,
    )
    .unwrap();
    let rep_bound = taut_verify::check_program(&bad_bound);
    assert!(
        !rep_bound.ok && rep_bound.diagnostics.iter().any(|d| d.code == "E0505"),
        "NonNegative[Bool] must fail with E0505: {:?}",
        rep_bound.diagnostics
    );

    // 3. Negative control: Tuple match missing `(Closed, Timeout)` and `(Open, Timeout)` -> E0301!
    let bad_tuple_match = parse(
        r#"
enum Door { Closed, Open }
enum DoorEvent { Push, Pull, Timeout }
pure fn step(s Door, e DoorEvent) Int {
    match (s, e) {
        (Closed, Push) => 1
        (Open, Pull) => 2
        (Closed, Pull) => 3
        (Open, Push) => 4
    }
}
"#,
    )
    .unwrap();
    let rep_tup = taut_verify::check_program(&bad_tuple_match);
    assert!(
        !rep_tup.ok
            && rep_tup.diagnostics.iter().any(|d| d.code == "E0301"
                && d.message.contains("(Closed, Timeout)")
                && d.message.contains("(Open, Timeout)")),
        "tuple match must report missing (Closed, Timeout) and (Open, Timeout): {:?}",
        rep_tup.diagnostics
    );

    // 4. Negative control: Guarded payload arm `Pay(amount) if amount > 0` without fallback -> E0301!
    let bad_guard = parse(
        r#"
enum Cmd { Pay(Int), Cancel }
pure fn handle(c Cmd) Int {
    match c {
        Pay(amount) if amount > 0 => amount
        Cancel => 0
    }
}
"#,
    )
    .unwrap();
    let rep_guard = taut_verify::check_program(&bad_guard);
    assert!(
        !rep_guard.ok
            && rep_guard
                .diagnostics
                .iter()
                .any(|d| d.code == "E0301" && d.message.contains("Pay(_)")),
        "guarded Pay arm must report missing Pay(_): {:?}",
        rep_guard.diagnostics
    );

    // 5. Negative control: `@verify.strict_match` rejects catch-all `_` -> E0302!
    let bad_strict = parse(
        r#"
import std.verify
enum Door { Closed, Open }
@verify.strict_match
pure fn f(d Door) Int {
    match d {
        Closed => 1
        _ => 2
    }
}
"#,
    )
    .unwrap();
    let rep_strict = taut_verify::check_program(&bad_strict);
    assert!(
        !rep_strict.ok && rep_strict.diagnostics.iter().any(|d| d.code == "E0302"),
        "@verify.strict_match must reject catch-all wildcard with E0302: {:?}",
        rep_strict.diagnostics
    );

    // 6. Negative control: missing associated type binding in `impl StateMachine` -> E0501!
    let bad_assoc = parse(
        r#"
enum Door { Closed, Open }
enum DoorEvent { Push, Pull }
enum DoorError { AlreadyClosed }
trait StateMachine {
    type Event
    type Rejection
    pure fn step(self, event Self.Event) Result[Self, Self.Rejection]
}
impl StateMachine for Door {
    type Rejection = DoorError
    pure fn step(self, event DoorEvent) Result[Door, DoorError] { Ok(self) }
}
"#,
    )
    .unwrap();
    let rep_assoc = taut_verify::check_program(&bad_assoc);
    assert!(
        !rep_assoc.ok
            && rep_assoc
                .diagnostics
                .iter()
                .any(|d| d.code == "E0501" && d.message.contains("Event")),
        "missing associated type `Event` must fail with E0501: {:?}",
        rep_assoc.diagnostics
    );
}


#[test]
fn adr0004_hygienic_quote_macros_and_adr0005_user_extensible_derive() {
    use taut_syntax::parse;

    // 1. Hygienic macros (`add_one`, `quote expr` / `unquote`, nested hygiene,
    //    single evaluation of side-effecting args, top-level `quote items`)
    //    + user-defined `@derive_impl(RedactedDebug)` with `@redact` attribute reflection!
    let src = r#"
pub macro add_one(x) { { let tmp = 1; x + tmp } }

pub macro add_one_quoted(x) {
    quote expr {
        let tmp = 1
        unquote(x) + tmp
    }
}

pub macro double_once(x) {
    quote expr {
        let val = unquote(x)
        val + val
    }
}

pub macro retry(attempts, body) {
    quote expr {
        var i = 0
        var last = Err("no attempts")
        while i < unquote(attempts) {
            let res = unquote(body)
            match res {
                Ok(v) => {
                    last = Ok(v)
                    break
                }
                Err(e) => {
                    last = Err(e)
                }
            }
            i += 1
        }
        last
    }
}

pub macro gen_answer() {
    quote items {
        pub pure fn generated_answer() Int {
            let tmp = 6
            tmp * 7
        }
    }
}

gen_answer!()

pub record Counter {
    n Int
}

pub fn bump(inout c Counter) Int {
    c.n = c.n + 1
    c.n
}

pub fn read_once(inout reads Counter) Result[Int, Text] {
    reads.n = reads.n + 1
    if reads.n < 3 {
        Err("transient")
    } else {
        Ok(77)
    }
}

pub fn load_with_retry(inout loads Counter, inout reads Counter) Result[Int, Text] {
    loads.n = loads.n + 1
    retry!(3, read_once(reads))
}

pub trait RedactedDebug {
    pure fn redacted_debug(self) Text
}

@derive_impl(RedactedDebug)
pub comptime fn derive_redacted_debug(info TypeInfo) Text {
    var body = "\"" ++ info.name ++ "(\""
    var i = 0
    while i < info.field_count {
        let f = info.fields[i]
        let sep = if i > 0 { ", " } else { "" }
        if has_attr(f, "redact") {
            body = body ++ " ++ \"" ++ sep ++ f.name ++ "=***\""
        } else {
            body = body ++ " ++ \"" ++ sep ++ f.name ++ "=\" ++ self." ++ f.name
        }
        i += 1
    }
    body = body ++ " ++ \")\""
    "impl RedactedDebug for " ++ info.name ++ " { pure fn redacted_debug(self) Text { " ++ body ++ " } }"
}

pub attr redact()

@derive(RedactedDebug)
pub record Account {
    name Text
    @redact token Text
}

pub fn main() Int {
    let tmp = 40
    let val = 999
    let a = add_one!(tmp)
    let b = add_one_quoted!(add_one_quoted!(tmp))
    var ctr = Counter { n = 10 }
    let doubled = double_once!(bump(ctr))
    let c = generated_answer()
    let acc = Account { name = "Ada", token = "secret" }
    let dbg = acc.redacted_debug()
    let raw_ok = acc.token == "secret"
    var loads = Counter { n = 0 }
    var reads = Counter { n = 0 }
    let load_res = load_with_retry(loads, reads)
    let retry_ok = match load_res {
        Ok(v) => v == 77 && loads.n == 1 && reads.n == 3
        Err(_) => false
    }
    let d = if dbg == "Account(name=Ada, token=***)" && raw_ok && retry_ok && ctr.n == 11 && val == 999 { 1000 } else { 0 }
    a + b + doubled + c + d
}
"#;
    let prog = parse(src).unwrap();
    let vrep = taut_verify::check_program(&prog);
    assert!(
        vrep.ok,
        "hygienic quote + user @derive_impl program must verify cleanly: {:?}",
        vrep.diagnostics
    );

    // Expected: a=41 + b=42 + doubled=22 (bump called once -> 11, 11+11=22) + c=42 + d=1000 = 1147
    {
        let _guard = PERCEUS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let jit = taut_codegen::JitProgram::compile(&prog)
            .unwrap_or_else(|e| panic!("JIT compile failed for ADR-0004/0005: {e}"));
        assert_eq!(jit.call_0("main").unwrap(), 1147);
    }

    let bin = std::env::temp_dir().join(format!("taut_adr0004_0005_{}", std::process::id()));
    let opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    let (_, run) = compile_and_run_for_test(&prog, &bin, &opts)
        .unwrap_or_else(|e| panic!("LLVM AOT failed for ADR-0004/0005: {e}"));
    let _ = fs::remove_file(&bin);
    assert!(run.status.success());
    let aot_out = String::from_utf8_lossy(&run.stdout);
    assert_eq!(
        aot_out.lines().next().unwrap_or("").trim(),
        "main() => 1147",
        "LLVM AOT output mismatch: {aot_out}"
    );

    // 2. Negative controls: fragment kind mismatch in BOTH directions!
    let err1 = parse(
        r#"
pub macro items_m() { quote items { pub pure fn f() Int { 1 } } }
pub fn main() Int { items_m!() }
"#,
    )
    .unwrap_err()
    .to_string();
    assert!(
        err1.contains("fragment kind mismatch"),
        "expected fragment kind mismatch error, got: {err1}"
    );

    let err2 = parse(
        r#"
pub macro expr_m() { quote expr { 1 + 2 } }
expr_m!()
"#,
    )
    .unwrap_err()
    .to_string();
    assert!(
        err2.contains("fragment kind mismatch"),
        "expected fragment kind mismatch error, got: {err2}"
    );
}


#[test]
fn stdlib_iterators_unicode_and_freestanding_profile() {
    let manifest_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let root_dir = manifest_dir.parent().unwrap().parent().unwrap();
    let src = r#"
import std.mem
import std.core as iter
import std.freestanding
import std.collections as deque
import std.collections as map
import std.collections as set
import std.collections as ordered_map
import std.collections as ordered_set
import std.text as unicode
import std.core as types

@mem.no_heap
pure fn embedded_crc_test() Int {
    // IEEE 802.3 CRC-32 of ASCII "123456789" MUST equal 0xCBF43926 (3421780262)
    var c = 4294967295
    c = freestanding.crc32_ieee_byte(c, 49)
    c = freestanding.crc32_ieee_byte(c, 50)
    c = freestanding.crc32_ieee_byte(c, 51)
    c = freestanding.crc32_ieee_byte(c, 52)
    c = freestanding.crc32_ieee_byte(c, 53)
    c = freestanding.crc32_ieee_byte(c, 54)
    c = freestanding.crc32_ieee_byte(c, 55)
    c = freestanding.crc32_ieee_byte(c, 56)
    c = freestanding.crc32_ieee_byte(c, 57)
    (c ^ 4294967295) & 4294967295
}

@mem.no_heap
pure fn embedded_arena_and_q16_test() Int {
    var cursor types.NonNegative = 0
    let o1 = freestanding.arena_alloc_offset(cursor, 64, 5, 4)
    let o2 = freestanding.arena_alloc_offset(cursor, 64, 16, 8)
    let o3 = freestanding.arena_alloc_offset(cursor, 64, 100, 8)
    let q = freestanding.q16_to_int_trunc(freestanding.q16_mul(freestanding.q16_from_int(6), freestanding.q16_from_int(7)))
    if o1 == 0 && o2 == 8 && o3 == -1 && freestanding.arena_remaining(cursor, 64) == 40 && q == 42 {
        100
    } else {
        0
    }
}

pub fn main() Int {
    // 1. Lazy zero-allocation iterator pipeline over RangeIter + Filter + Map + Skip + Take + Zip + Deque.iter()
    // range 1..20 -> even: [2,4,6,8,10,12,14,16,18] -> *3: [6,12,18,24,30,...] -> skip 1: [12,18,24,...] -> take 3: [12,18,24]
    let r = iter.range_iter(1, 20)
    let evens = iter.filter_iter(r, |x| (x % 2) == 0)
    let tripled = iter.map_iter(evens, |x| x * 3)
    let skipped = iter.skip_iter(tripled, 1)
    let taken = iter.take_iter(skipped, 3)

    var dq = deque.Deque[Int].new()
    dq.push_back(100)
    dq.push_back(200)
    dq.push_back(300)
    dq.push_back(400)
    let dq_it = dq.iter()

    var zipped = iter.zip_iter(taken, dq_it)
    // Pairs: (12, 100), (18, 200), (24, 300) => sum(a + b) = 12+100 + 18+200 + 24+300 = 654
    let pipe_sum = iter.iter_fold(zipped, 0, |acc, pair| acc + pair.0 + pair.1)

    // 1b. Unified `.iter()` across List, Map, Set, OrderedMap (O(log n)-space sorted!), and OrderedSet
    let xs List[Int] = [1, 2, 3, 4]
    var xs_it = xs.iter()
    let list_it_sum = iter.iter_fold(xs_it, 0, |a, x| a + x)

    var m = map.Map[Int, Int].new()
    m.set(1, 10)
    m.set(2, 20)
    var m_it = m.iter()
    let map_it_sum = iter.iter_fold(m_it, 0, |a, kv| a + kv.0 + kv.1)

    var s = set.Set[Int].new()
    discard s.insert(5)
    discard s.insert(7)
    var s_it = s.iter()
    let set_it_sum = iter.iter_fold(s_it, 0, |a, v| a + v)

    var om = ordered_map.OrderedMap[Int, Int].new()
    om.set(30, 3)
    om.set(10, 1)
    om.set(20, 2)
    var om_it = om.iter()
    // Ascending key order: (10,1), (20,2), (30,3) -> base-100 positional check: 1*1 + 2*10 + 3*100 = 321!
    let om_collected = iter.iter_collect(om_it)
    let om_sorted_ok = len(om_collected) == 3 && om_collected[0].0 == 10 && om_collected[1].0 == 20 && om_collected[2].0 == 30

    var os = ordered_set.OrderedSet[Int].new()
    discard os.insert(9)
    discard os.insert(2)
    discard os.insert(5)
    var os_it = os.iter()
    let os_list = iter.iter_collect(os_it)
    let os_sorted_ok = len(os_list) == 3 && os_list[0] == 2 && os_list[1] == 5 && os_list[2] == 9

    let coll_iter_ok = list_it_sum == 10 && map_it_sum == 33 && set_it_sum == 12 && om_sorted_ok && os_sorted_ok

    // 2. Unicode SpecialCasing full case folding & uppercase
    let fold_ok = unicode.utf8_eq_ignore_case("Straße", "STRASSE") &&
        unicode.utf8_eq_ignore_case("ΌΣΟΣ", "όσος") &&
        unicode.utf8_eq_ignore_case("ﬁle", "FILE")
    let up_ok = match unicode.utf8_to_upper("straße") {
        Ok(u) => u == "STRASSE"
        Err(_) => false
    }

    // 3. UAX #29 Extended Grapheme Cluster segmentation:
    //    - 'e' + U+0301 (combining acute) => 1 grapheme
    //    - "a\r\nb" (CRLF stays single grapheme) => 3 graphemes
    //    - 👨‍👩‍👧‍👦 (ZWJ family emoji: 7 codepoints) => 1 grapheme
    //    - 🇺🇸🇨🇳 (4 regional indicators) => 2 graphemes
    let e_acute = match unicode.utf8_from_chars([101, 769]) {
        Ok(s) => s
        Err(_) => ""
    }
    let g_comb = unicode.utf8_grapheme_count(e_acute).unwrap_or(0)
    let g_crlf = unicode.utf8_grapheme_count("a\r\nb").unwrap_or(0)
    let g_zwj  = unicode.utf8_grapheme_count("👨‍👩‍👧‍👦").unwrap_or(0)
    let g_flag = unicode.utf8_grapheme_count("🇺🇸🇨🇳").unwrap_or(0)
    let uax_ok = g_comb == 1 && g_crlf == 3 && g_zwj == 1 && g_flag == 2

    // 4. Freestanding @mem.no_heap CRC-32 + bump arena + Q16.16 + raw-pointer ring buffer
    let crc_ok = embedded_crc_test() == 3421780262
    let arena_score = embedded_arena_and_q16_test()
    var raw = Bytes.filled(8, 0)
    let p = raw.as_ptr()
    let mp = p as MutPtr[UInt8]
    var rhead types.NonNegative = 0
    var rtail types.NonNegative = 0
    let p1 = freestanding.ring_push_u8(mp, 8, rhead, rtail, 65)
    let p2 = freestanding.ring_push_u8(mp, 8, rhead, rtail, 66)
    let b1 = freestanding.ring_pop_u8(p, 8, rhead, rtail)
    let b2 = freestanding.ring_pop_u8(p, 8, rhead, rtail)
    let b3 = freestanding.ring_pop_u8(p, 8, rhead, rtail)
    let ring_ok = p1 && p2 && b1 == 65 && b2 == 66 && b3 == -1

    let bonus = if coll_iter_ok && fold_ok && up_ok && uax_ok && crc_ok && ring_ok { 1000 } else { 0 }
    // Expected: 654 + 100 + 1000 = 1754
    pipe_sum + arena_score + bonus
}
"#;
    let pid = std::process::id();
    let entry = root_dir
        .join("target")
        .join(format!("test_stdlib_step8_{}.taut", pid));
    fs::write(&entry, src).expect("write step8 test");
    let prog = taut_pkg::load_program_with_imports(&entry).expect("load step8 test");
    let _ = fs::remove_file(&entry);
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "step8 verify failed: {:?}", rep.diagnostics);

    {
        let _guard = PERCEUS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let jit = taut_codegen::JitProgram::compile(&prog)
            .unwrap_or_else(|e| panic!("JIT compile failed for step8: {e}"));
        assert_eq!(jit.call_0("main").unwrap(), 1754);
    }

    let bin = std::env::temp_dir().join(format!("taut_stdlib_step8_{}", pid));
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    let (_, run) = compile_and_run_for_test(&prog, &bin, &opts).expect("LLVM AOT step8");
    let _ = fs::remove_file(&bin);
    assert!(run.status.success(), "AOT step8 exited non-zero");
    let aot_out = String::from_utf8_lossy(&run.stdout);
    assert_eq!(
        aot_out.lines().next().unwrap_or("").trim(),
        "main() => 1754",
        "LLVM AOT step8 output mismatch: {aot_out}"
    );

    // Negative control: violating `@mem.no_heap` inside a freestanding embedded function must fail with E0701!
    let bad_embed = taut_syntax::parse(
        r#"
import std.mem
@mem.no_heap
pure fn bad_embedded(x Int) Int {
    let heap_list = [x, x + 1]
    heap_list[0]
}
"#,
    )
    .unwrap();
    let bad_rep = taut_verify::check_program(&bad_embed);
    assert!(
        !bad_rep.ok && bad_rep.diagnostics.iter().any(|d| d.code == "E0701"),
        "expected E0701 @mem.no_heap violation, got {:?}",
        bad_rep.diagnostics
    );
}


#[test]
fn phase3_numerics_linalg_fft_training_vjp_interop_and_dp_allreduce() {
    let manifest_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let root_dir = manifest_dir.parent().unwrap().parent().unwrap();
    let src = r#"
import std.math.numerics
import std.math.linalg
import std.math.fft
import taut_nn as train
import taut_nn as interop
import std.core as types
import taut_nn as safetensors
import taut_nn as tensor

pure fn rmsnorm_scalar_loss(x List[Float], w List[Float], dy List[Float], rows types.Positive, k types.Positive, eps tensor.PosFloat) Float {
    let y = match train.rmsnorm_forward(x, w, rows, k, eps) {
        Ok(v) => v
        Err(_) => []
    }
    var s = 0.0
    var i = 0
    while i < len(y) {
        s = s + y[i] * dy[i]
        i += 1
    }
    s
}

pub fn main() Int {
    // =========================================================================
    // Stage 1: Dtype Promotion, Checked Shape & Precision-Explicit MatMul
    // =========================================================================
    let promo_ok = match numerics.promote_dtype(Float16D, BFloat16D) {
        Ok(d) => numerics.dtype_eq(d, Float32D)
        Err(_) => false
    }
    let promo_reject_ok = match numerics.promote_dtype(Int64D, UInt64D) {
        Ok(_) => false
        Err(_) => true
    }
    let numel_ok = match numerics.checked_numel([]) { Ok(v) => v == 1, Err(_) => false } &&
        match numerics.checked_numel([3, 0, 5]) { Ok(v) => v == 0, Err(_) => false } &&
        match numerics.checked_numel([-1, 4]) { Ok(_) => false, Err(_) => true }

    // 2^24 cancellation test: [2^24, 1, -2^24] · [1, 1, 1]
    // StrictFloat32 => 0.0, WideFloat64 => 1.0!
    let va List[Float32] = [16777216.0 as Float32, 1.0 as Float32, -16777216.0 as Float32]
    let vb List[Float32] = [1.0 as Float32, 1.0 as Float32, 1.0 as Float32]
    let m32 = match numerics.matmul_f32_contract(va, vb, 1, 3, 1, StrictFloat32) {
        Ok(v) => v[0] as Float
        Err(_) => -99.0
    }
    let m64 = match numerics.matmul_f32_contract(va, vb, 1, 3, 1, WideFloat64) {
        Ok(v) => v[0] as Float
        Err(_) => -99.0
    }
    let empty_mean_err = match numerics.reduce_mean_f64([]) {
        Ok(_) => false
        Err(_) => true
    }
    let s1_ok = promo_ok && promo_reject_ok && numel_ok &&
        numerics.approx_eq_tol(m32, 0.0, 0.000001, 0.0) &&
        numerics.approx_eq_tol(m64, 1.0, 0.000001, 0.0) &&
        numerics.reduce_sum_f64_kahan([]) == 0.0 && empty_mean_err

    // =========================================================================
    // Stage 2: ExecutionPlan/StageReceipt, LU & Cholesky Solve, FFT/DFT
    // =========================================================================
    let caps List[numerics.DeviceCap] = [
        numerics.DeviceCap { name = "metal0", supports_f64 = false, supports_f16 = true, supports_bf16 = true, max_mem_bytes = 1048576, is_gpu = true },
        numerics.DeviceCap { name = "cpu0", supports_f64 = true, supports_f16 = true, supports_bf16 = true, max_mem_bytes = 16777216, is_gpu = false },
    ]
    let graph List[numerics.OpRequirement] = [
        numerics.OpRequirement { node_id = 0, op_name = "proj_f32", required_dtype = Float32D, required_accum = StrictFloat32, workspace_bytes = 1024, tensor_bytes = 4096 },
        numerics.OpRequirement { node_id = 1, op_name = "totals_f64", required_dtype = Float32D, required_accum = WideFloat64, workspace_bytes = 2048, tensor_bytes = 8192 },
    ]
    let allow_pol = numerics.PlacementPolicy { keep_on_device = false, forbid_host_copy = false, pinned_device = "" }
    let forbid_pol = numerics.PlacementPolicy { keep_on_device = false, forbid_host_copy = true, pinned_device = "" }
    let plan_ok = match numerics.plan_graph(graph, caps, "metal0", allow_pol) {
        Ok(p) => len(p.stages) == 2 && p.stages[0].backend_name == "metal0" && p.stages[1].backend_name == "cpu0" && p.total_copied_bytes == 8192
        Err(_) => false
    }
    let forbid_ok = match numerics.plan_graph(graph, caps, "metal0", forbid_pol) {
        Ok(_) => false
        Err(_) => true
    }

    // LU solve: [2,1,-1; -3,-1,2; -2,1,2] x = [8,-11,-3] => x = [2, 3, -1]
    let lu_a List[Float] = [2.0, 1.0, -1.0, -3.0, -1.0, 2.0, -2.0, 1.0, 2.0]
    let lu_b List[Float] = [8.0, -11.0, -3.0]
    let lu_ok = match linalg.lu_solve(lu_a, lu_b, 3) {
        Ok(r) => numerics.approx_eq_tol(r.x[0], 2.0, 0.0000000001, 0.0000000001) &&
            numerics.approx_eq_tol(r.x[1], 3.0, 0.0000000001, 0.0000000001) &&
            numerics.approx_eq_tol(r.x[2], -1.0, 0.0000000001, 0.0000000001) &&
            r.scaled_residual < 0.000000000001
        Err(_) => false
    }
    let lu_sing_ok = match linalg.lu_solve([1.0, 2.0, 2.0, 4.0], [1.0, 2.0], 2) {
        Ok(_) => false
        Err(_) => true
    }
    // Cholesky solve on SPD matrix
    let spd_a List[Float] = [4.0, 12.0, -16.0, 12.0, 37.0, -43.0, -16.0, -43.0, 98.0]
    let spd_b List[Float] = [20.0, 62.0, -59.0]
    let chol_ok = match linalg.cholesky_solve(spd_a, spd_b, 3) {
        Ok(r) => r.scaled_residual < 0.000000000001
        Err(_) => false
    }
    let chol_neg_ok = match linalg.cholesky_solve([1.0, 2.0, 2.0, 1.0], [1.0, 1.0], 2) {
        Ok(_) => false
        Err(_) => true
    }

    // FFT radix-2 vs direct DFT reference + IFFT roundtrip + Parseval + odd-length DFT
    let sig List[fft.Complex] = [
        fft.c_new(1.0, 0.0), fft.c_new(2.0, -1.0), fft.c_new(-0.5, 0.5), fft.c_new(0.25, 1.0),
        fft.c_new(-1.5, 0.0), fft.c_new(0.75, -0.25), fft.c_new(0.0, 2.0), fft.c_new(1.25, -0.5),
    ]
    let dft8 = fft.dft_reference(sig, false)
    let fft8 = match fft.fft_radix2(sig, false) {
        Ok(v) => v
        Err(_) => []
    }
    let ifft8 = match fft.fft_radix2(fft8, true) {
        Ok(v) => v
        Err(_) => []
    }
    var fft_match = len(fft8) == 8 && len(ifft8) == 8
    var fi = 0
    while fi < 8 && fft_match {
        if !numerics.approx_eq_tol(fft8[fi].re, dft8[fi].re, 0.0000000001, 0.0000000001) ||
            !numerics.approx_eq_tol(fft8[fi].im, dft8[fi].im, 0.0000000001, 0.0000000001) ||
            !numerics.approx_eq_tol(ifft8[fi].re, sig[fi].re, 0.0000000001, 0.0000000001) ||
            !numerics.approx_eq_tol(ifft8[fi].im, sig[fi].im, 0.0000000001, 0.0000000001)
        {
            fft_match = false
        }
        fi += 1
    }
    let parseval_ok = numerics.approx_eq_tol(fft.fft_energy(sig), fft.fft_energy(fft8) / 8.0, 0.0000000001, 0.0000000001)
    let odd_sig List[fft.Complex] = [fft.c_new(1.0, 0.0), fft.c_new(-2.0, 1.0), fft.c_new(0.5, -0.5), fft.c_new(3.0, 0.0), fft.c_new(-1.0, 2.0)]
    let odd_rt = fft.dft_reference(fft.dft_reference(odd_sig, false), true)
    let odd_ok = numerics.approx_eq_tol(odd_rt[2].re, 0.5, 0.0000000001, 0.0000000001) &&
        numerics.approx_eq_tol(odd_rt[2].im, -0.5, 0.0000000001, 0.0000000001)
    let fft_nonpow2_err = match fft.fft_radix2(odd_sig, false) {
        Ok(_) => false
        Err(_) => true
    }
    let s2_ok = plan_ok && forbid_ok && lu_ok && lu_sing_ok && chol_ok && chol_neg_ok &&
        fft_match && parseval_ok && odd_ok && fft_nonpow2_err

    // =========================================================================
    // Stage 3: Custom RMSNorm VJP Finite-Diff Check (odd K=5), Mixed-Precision
    //          Overflow-Skip + Recomputation + Checkpoint, DLPack, SafeTensors, ONNX
    // =========================================================================
    let rx List[Float] = [0.002, -0.003, 0.005, -0.001, 0.004, -0.004, 0.002, -0.001, 0.003, -0.002]
    let rw List[Float] = [1.1, 0.9, 1.3, 0.8, 1.2]
    let rdy List[Float] = [0.5, -0.3, 0.7, -0.2, 0.4, -0.6, 0.1, 0.8, -0.5, 0.2]
    let reps tensor.PosFloat = 0.00001
    let rg = match train.rmsnorm_vjp(rx, rw, rdy, 2, 5, reps) {
        Ok(g) => g
        Err(_) => train.RmsNormGrad { dx = [], dw = [] }
    }
    var vjp_fd_ok = len(rg.dx) == 10 && len(rg.dw) == 5
    let fd_h = 0.000001
    var xi = 0
    while xi < 10 && vjp_fd_ok {
        var xp = rx
        var xm = rx
        xp[xi] = rx[xi] + fd_h
        xm[xi] = rx[xi] - fd_h
        let num_dx = (rmsnorm_scalar_loss(xp, rw, rdy, 2, 5, reps) - rmsnorm_scalar_loss(xm, rw, rdy, 2, 5, reps)) / (2.0 * fd_h)
        if !numerics.approx_eq_tol(rg.dx[xi], num_dx, 0.00001, 0.0001) {
            vjp_fd_ok = false
        }
        xi += 1
    }
    var wi = 0
    while wi < 5 && vjp_fd_ok {
        var wp = rw
        var wm = rw
        wp[wi] = rw[wi] + fd_h
        wm[wi] = rw[wi] - fd_h
        let num_dw = (rmsnorm_scalar_loss(rx, wp, rdy, 2, 5, reps) - rmsnorm_scalar_loss(rx, wm, rdy, 2, 5, reps)) / (2.0 * fd_h)
        if !numerics.approx_eq_tol(rg.dw[wi], num_dw, 0.00001, 0.0001) {
            vjp_fd_ok = false
        }
        wi += 1
    }
    let bad_ops List[train.OpRegistration] = [train.OpRegistration { name = "custom_no_grad", version = 1, has_vjp = false, supports_f32 = true, supports_f64 = false }]
    let vjp_reg_ok = match train.validate_training_ops([train.rmsnorm_op_spec()]) { Ok(c) => c == 1, Err(_) => false } &&
        match train.validate_training_ops(bad_ops) { Ok(_) => false, Err(_) => true }

    // Mixed-precision step + overflow skip + checkpoint save/restore
    let tgt List[Float] = [0.5, -0.5, 0.5, -0.5, 0.5, -0.5, 0.5, -0.5, 0.5, -0.5]
    var w_train = rw
    var adam_st = tensor.adamw_state_new(5)
    var scale = 1024.0
    var consumed types.NonNegative = 0
    var committed types.NonNegative = 0
    let rkey = train.rng_key_new(2026)
    let st1 = match train.rmsnorm_amp_train_step(rx, tgt, 2, 5, reps, w_train, adam_st, scale, consumed, committed, rkey, 0.8, 0.01, false) {
        Ok(rec) => !rec.skipped_overflow && rec.consumed_batches == 1 && rec.committed_steps == 1
        Err(_) => false
    }
    let w_before_ovf = w_train[0]
    let st2 = match train.rmsnorm_amp_train_step(rx, tgt, 2, 5, reps, w_train, adam_st, scale, consumed, committed, rkey, 0.8, 0.01, true) {
        Ok(rec) => rec.skipped_overflow && rec.consumed_batches == 2 && rec.committed_steps == 1 &&
            numerics.approx_eq_tol(rec.scale, 512.0, 0.001, 0.0) && numerics.approx_eq_tol(w_train[0], w_before_ovf, 0.0000000001, 0.0)
        Err(_) => false
    }
    let ckpt = train.checkpoint_save(committed, consumed, scale, 2026, w_train, adam_st)
    let ckpt_ok = match train.checkpoint_validate_restore(ckpt, 5) {
        Ok(c) => c.committed_steps == 1 && c.consumed_batches == 2
        Err(_) => false
    }

    // DLPack + SafeTensors + ONNX interop validation
    let valid_dl = interop.DLViewDesc {
        dtype = Float16D, device_type = 1, shape = [2, 4], strides = [4, 1],
        byte_offset = 0, buffer_bytes = 16, writable = true,
        producer_stream_id = 0, consumer_stream_id = 0, stream_synced = true, active_consumers = 2,
    }
    let bcast_dl = interop.DLViewDesc {
        dtype = Float16D, device_type = 1, shape = [2, 4], strides = [0, 1],
        byte_offset = 0, buffer_bytes = 16, writable = true,
        producer_stream_id = 0, consumer_stream_id = 0, stream_synced = true, active_consumers = 1,
    }
    let unsync_dl = interop.DLViewDesc {
        dtype = Float16D, device_type = 1, shape = [2, 4], strides = [4, 1],
        byte_offset = 0, buffer_bytes = 16, writable = false,
        producer_stream_id = 1, consumer_stream_id = 2, stream_synced = false, active_consumers = 1,
    }
    let (c_rem1, free1) = interop.dlpack_release_consumer(2)
    let (c_rem2, free2) = interop.dlpack_release_consumer(1)
    let dl_ok = match interop.dlpack_validate_zero_copy(valid_dl, true, false) { Ok(b) => b == 16, Err(_) => false } &&
        match interop.dlpack_validate_zero_copy(bcast_dl, true, false) { Ok(_) => false, Err(_) => true } &&
        match interop.dlpack_validate_zero_copy(unsync_dl, false, false) { Ok(_) => false, Err(_) => true } &&
        c_rem1 == 1 && !free1 && c_rem2 == 0 && free2

    let st_raw = safetensors.safetensors_encode_f16(["w"], [[2]], [[1.5 as Float16, -2.5 as Float16]])
    let st_ok = match safetensors.safetensors_parse(st_raw) {
        Ok(sf) => len(sf.entries) == 1 && sf.entries[0].dtype == "F16" && len(sf.entries[0].shape) == 1 && sf.entries[0].shape[0] == 2 &&
            match safetensors.safetensors_get_f16(sf, "w") {
                Ok(xs) => len(xs) == 2 && numerics.approx_eq_tol(xs[0] as Float, 1.5, 0.001, 0.0) && numerics.approx_eq_tol(xs[1] as Float, -2.5, 0.001, 0.0)
                Err(_) => false
            }
        Err(_) => false
    }
    let onnx_good List[interop.OnnxNodeDesc] = [
        interop.OnnxNodeDesc { node_id = 0, op_type = "MatMul", opset = 19, is_quantized = false, has_scale = false, has_zero_point = false },
        interop.OnnxNodeDesc { node_id = 1, op_type = "QuantizeLinear", opset = 19, is_quantized = true, has_scale = true, has_zero_point = true },
    ]
    let onnx_bad List[interop.OnnxNodeDesc] = [
        interop.OnnxNodeDesc { node_id = 0, op_type = "QuantizeLinear", opset = 19, is_quantized = true, has_scale = true, has_zero_point = false },
    ]
    let onnx_ok = match interop.onnx_validate_graph(onnx_good, 13, 21) { Ok(c) => c == 2, Err(_) => false } &&
        match interop.onnx_validate_graph(onnx_bad, 13, 21) { Ok(_) => false, Err(_) => true }
    let s3_ok = vjp_fd_ok && vjp_reg_ok && st1 && st2 && ckpt_ok && dl_ok && st_ok && onnx_ok

    // =========================================================================
    // Stage 4: Two-Rank Weighted AllReduce + Overflow Consensus + Failure Recovery
    // =========================================================================
    // Rank 0 processed 3 samples (avg grad [2.0, 4.0]), Rank 1 processed 1 sample (avg grad [6.0, 0.0])
    // Weighted global grad MUST equal [(3*2 + 1*6)/4, (3*4 + 1*0)/4] = [3.0, 3.0]!
    let dp_ok_ranks List[train.RankGrad] = [
        train.RankGrad { rank = 0, valid_samples = 3, grads = [2.0, 4.0], has_overflow = false, device_lost = false },
        train.RankGrad { rank = 1, valid_samples = 1, grads = [6.0, 0.0], has_overflow = false, device_lost = false },
    ]
    let dp_ovf_ranks List[train.RankGrad] = [
        train.RankGrad { rank = 0, valid_samples = 3, grads = [2.0, 4.0], has_overflow = false, device_lost = false },
        train.RankGrad { rank = 1, valid_samples = 1, grads = [6.0, 0.0], has_overflow = true, device_lost = false },
    ]
    let dp_fail_ranks List[train.RankGrad] = [
        train.RankGrad { rank = 0, valid_samples = 3, grads = [2.0, 4.0], has_overflow = false, device_lost = false },
        train.RankGrad { rank = 1, valid_samples = 1, grads = [6.0, 0.0], has_overflow = false, device_lost = true },
    ]
    let dp_sync_ok = match train.dp_allreduce_weighted(dp_ok_ranks) {
        Synced(g, total) => total == 4 && numerics.approx_eq_tol(g[0], 3.0, 0.0000000001, 0.0) && numerics.approx_eq_tol(g[1], 3.0, 0.0000000001, 0.0)
        _ => false
    }
    let dp_ovf_ok = match train.dp_allreduce_weighted(dp_ovf_ranks) {
        AllRanksSkipOverflow => true
        _ => false
    }
    let dp_fail_ok = match train.dp_allreduce_weighted(dp_fail_ranks) {
        GroupAbortRecover(r, _) => r == 1
        _ => false
    }
    let s4_ok = dp_sync_ok && dp_ovf_ok && dp_fail_ok

    var score = 0
    if s1_ok { score += 1000 }
    if s2_ok { score += 200 }
    if s3_ok { score += 30 }
    if s4_ok { score += 4 }
    score
}
"#;
    let pid = std::process::id();
    let entry = root_dir
        .join("target")
        .join(format!("test_phase3_{}.taut", pid));
    fs::write(&entry, src).expect("write phase3 test");
    let prog = taut_pkg::load_program_with_imports(&entry).expect("load phase3 test");
    let _ = fs::remove_file(&entry);
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "phase3 verify failed: {:?}", rep.diagnostics);

    // Expected: 1000 (Stage 1) + 200 (Stage 2) + 30 (Stage 3) + 4 (Stage 4) = 1234
    {
        let _guard = PERCEUS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let jit = taut_codegen::JitProgram::compile_with_hir(
            &prog,
            Some(&rep.mir.infallible_casts),
            Some(&rep.mir.hir),
        )
        .unwrap_or_else(|e| panic!("JIT compile failed for phase3: {e}"));
        assert_eq!(jit.call_0("main").unwrap(), 1234);
    }

    let bin = std::env::temp_dir().join(format!("taut_phase3_{}", pid));
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    let (_, run) = compile_and_run_for_test(&prog, &bin, &opts).expect("LLVM AOT phase3");
    let _ = fs::remove_file(&bin);
    assert!(run.status.success(), "AOT phase3 exited non-zero");
    let aot_out = String::from_utf8_lossy(&run.stdout);
    assert_eq!(
        aot_out.lines().next().unwrap_or("").trim(),
        "main() => 1234",
        "LLVM AOT phase3 output mismatch: {aot_out}"
    );
}


#[test]
fn step1_for_iterator_op_overload_and_mutable_closures() {
    let root_dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let src = r#"
import std.core as types
import std.core as ops
import std.core as iter
import std.collections as map
import std.collections as set
import std.collections as deque
import std.collections as ordered_map

pub record Vec2 {
    x Int
    y Int
}

impl ops.Add for Vec2 {
    pub pure fn add(self, other Vec2) Vec2 {
        Vec2 { x = self.x + other.x, y = self.y + other.y }
    }
}

impl ops.Sub for Vec2 {
    pub pure fn sub(self, other Vec2) Vec2 {
        Vec2 { x = self.x - other.x, y = self.y - other.y }
    }
}

impl ops.Mul for Vec2 {
    pub pure fn mul(self, other Vec2) Vec2 {
        Vec2 { x = self.x * other.x, y = self.y * other.y }
    }
}

impl ops.Div for Vec2 {
    pub pure fn div(self, other Vec2) Vec2 {
        let dx = if other.x == 0 { 1 } else { other.x }
        let dy = if other.y == 0 { 1 } else { other.y }
        Vec2 { x = self.x / dx, y = self.y / dy }
    }
}

impl ops.Neg for Vec2 {
    pub pure fn neg(self) Vec2 {
        Vec2 { x = -self.x, y = -self.y }
    }
}

pub record Grid {
    cells List[Int]
}

impl ops.Index for Grid {
    type Key = Int
    type Output = Int
    pub pure fn index(self, key Int) Int {
        if key >= 0 && key < len(self.cells) {
            self.cells[key]
        } else {
            -1
        }
    }
}

pub record StepIter {
    cur Int
    limit Int
    step Int
}

impl iter.Iterator for StepIter {
    type Item = Int
    pub pure fn next(inout self) Option[Int] {
        if self.cur >= self.limit {
            None
        } else {
            let v = self.cur
            self.cur += self.step
            Some(v)
        }
    }
}

pub fn main() Int {
    // 1. `for ... in` over Iterator protocol (List.iter, Map.iter tuple destructure,
    //    OrderedMap.iter, Set.iter, Deque.iter, and custom StepIter with break/continue)
    var s1 = 0
    let nums List[Int] = [10, 20, 30, 40]
    for x in nums.iter() {
        if x == 20 { continue }
        if x == 40 { break }
        s1 += x
    }
    // s1 == 10 + 30 == 40
    var m map.Map[Text, Int] = map.Map.new()
    m.set("a", 5)
    m.set("b", 7)
    var map_sum = 0
    for (k, v) in m.iter() {
        if len(k) == 1 {
            map_sum += v
        }
    }
    // map_sum == 12
    var om ordered_map.OrderedMap[Int, Int] = ordered_map.OrderedMap.new()
    om.set(3, 30)
    om.set(1, 10)
    om.set(2, 20)
    var om_weighted = 0
    var pos = 1
    for (k, v) in om.iter() {
        om_weighted += k * pos + v
        pos += 1
    }
    // sorted order: (1,10)*pos1=11, (2,20)*pos2=24, (3,30)*pos3=39 => 74
    var st set.Set[Int] = set.Set.new()
    st.insert(2)
    st.insert(4)
    st.insert(6)
    var set_sum = 0
    for v in st.iter() {
        set_sum += v
    }
    var dq deque.Deque[Int] = deque.Deque.new()
    dq.push_back(3)
    dq.push_back(5)
    var dq_sum = 0
    for v in dq.iter() {
        dq_sum += v
    }
    var custom_sum = 0
    for v in StepIter { cur = 1, limit = 10, step = 3 } {
        custom_sum += v
    }
    // 1 + 4 + 7 = 12
    let p1_ok = s1 == 40 && map_sum == 12 && om_weighted == 74 && set_sum == 12 && dq_sum == 8 && custom_sum == 12

    // 2. Operator overloading: +, -, *, /, unary -, and []
    let a = Vec2 { x = 10, y = 20 }
    let b = Vec2 { x = 2, y = 5 }
    let c = (a + b) - Vec2 { x = 4, y = 5 }
    // c = (8, 20)
    let d = (c * b) / Vec2 { x = 4, y = 10 }
    // d = (16/4, 100/10) = (4, 10)
    let e = -d
    // e = (-4, -10)
    let g = Grid { cells = [11, 22, 33] }
    let g_ok = g[0] == 11 && g[2] == 33 && g[9] == -1
    let p2_ok = e.x == -4 && e.y == -10 && g_ok

    // 3. Mutable closure capture (primitive `var`, RC `Text`, RC `List` with `inout` method, shared across closures)
    var count = 0
    var tag Text = "go"
    var acc List[Int] = []
    let inc = |delta Int| {
        count += delta
        tag = tag ++ "!"
        acc.push(count)
        count
    }
    let peek = || {
        count * 10 + len(tag) + len(acc)
    }
    let r1 = inc(3)
    let r2 = inc(4)
    count += 1
    let r3 = peek()
    // r1 == 3, r2 == 7, count == 8, tag == "go!!" (len 4), acc == [3, 7] (len 2)
    // r3 == 8*10 + 4 + 2 == 86
    let p3_ok = r1 == 3 && r2 == 7 && count == 8 && tag == "go!!" && len(acc) == 2 && acc[0] == 3 && acc[1] == 7 && r3 == 86

    var score = 0
    if p1_ok { score += 100 }
    if p2_ok { score += 20 }
    if p3_ok { score += 3 }
    score
}
"#;
    let pid = std::process::id();
    let entry = root_dir
        .join("target")
        .join(format!("test_step1_gp_{}.taut", pid));
    fs::write(&entry, src).expect("write step1 test");
    let prog = taut_pkg::load_program_with_imports(&entry).expect("load step1 test");
    let _ = fs::remove_file(&entry);
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "step1 verify failed: {:?}", rep.diagnostics);

    {
        let _guard = PERCEUS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        taut_rt::perceus::reset_stats();
        let jit = taut_codegen::JitProgram::compile_with_hir(
            &prog,
            Some(&rep.mir.infallible_casts),
            rep.verified_hir(),
        )
        .unwrap_or_else(|e| panic!("JIT compile failed for step1: {e}"));
        assert_eq!(jit.call_0("main").unwrap(), 123);
        let stats = taut_rt::perceus::snapshot_stats();
        assert_eq!(stats.live_objects, 0, "step1 JIT leaked Perceus objects: {:?}", stats);
    }

    let bin = std::env::temp_dir().join(format!("taut_step1_gp_{}", pid));
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    let (_, run) = compile_and_run_for_test(&prog, &bin, &opts).expect("LLVM AOT step1");
    let _ = fs::remove_file(&bin);
    assert!(run.status.success(), "AOT step1 exited non-zero: {}", String::from_utf8_lossy(&run.stderr));
    let aot_out = String::from_utf8_lossy(&run.stdout);
    assert!(
        aot_out.contains("main() => 123") && aot_out.contains("live_objects=0"),
        "LLVM AOT step1 output mismatch: {aot_out}"
    );
}
