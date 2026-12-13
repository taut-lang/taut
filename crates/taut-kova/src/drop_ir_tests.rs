use super::*;

#[test]
fn kova_flat_pod_stack_unpack_loop_zero_flat_shell_drops_and_noescape_sroa() {
    let src = r#"
record RegOp5 {
    op UInt16
    dst UInt16
    a UInt16
    b UInt16
    imm Int64
}

fn make_heap_op(i Int) RegOp5 {
    RegOp5 { op = 1u16, dst = 0u16, a = 1u16, b = 2u16, imm = (i as Int64) }
}

// Hot register-interpreter-style loop: mutates `inout regs` while reading multi-block
// flat-POD `ins = ops[pc]` (5 scalar fields, 0 RC fields) and a non-escaping stack `RegOp5`.
// Must emit ZERO `@__kova_drop_flat_shell` calls and ZERO escaping uses of `%flraw_`/`%aggraw_`!
fn run_pod_loop(inout regs List[Int], ops List[RegOp5], iters Int) Int {
    var pc = 0
    var step = 0
    while step < iters {
        let ins = ops[pc]
        let op = ins.op
        let tmp = RegOp5 { op = op, dst = ins.dst, a = ins.a, b = ins.b, imm = ins.imm }
        pc += 1
        if pc >= len(ops) {
            pc = 0
        }
        if op == 0u16 {
            return regs[tmp.a as Int]
        } else if op == 1u16 {
            regs[ins.dst as Int] = regs[ins.a as Int] + (ins.imm as Int)
        } else if op == 2u16 {
            regs[ins.dst as Int] = regs[ins.a as Int] + regs[ins.b as Int]
        } else {
            regs[ins.dst as Int] = regs[ins.a as Int] ^ (tmp.imm as Int)
        }
        step += 1
    }
    regs[0]
}

// Soundness guard: a loop receiving heap-allocated `RegOp5` shells from a callee MUST STILL
// emit `@__kova_drop_flat_shell` so heap shells are reclaimed every iteration (`live_objects=0`).
fn run_heap_shell_loop(n Int) Int {
    var acc = 0
    var i = 0
    while i < n {
        let h = make_heap_op(i)
        acc += (h.imm as Int) + (h.op as Int)
        i += 1
    }
    acc
}

pub fn main() Int {
    var regs = [1, 2, 3, 4]
    let ops = [
        RegOp5 { op = 1u16, dst = 0u16, a = 0u16, b = 0u16, imm = 5i64 },
        RegOp5 { op = 2u16, dst = 0u16, a = 0u16, b = 1u16, imm = 0i64 },
        RegOp5 { op = 3u16, dst = 0u16, a = 0u16, b = 0u16, imm = 3i64 },
    ]
    let r1 = run_pod_loop(regs, ops, 30)
    let r2 = run_heap_shell_loop(200)
    r1 + r2
}
"#;
    let prog = taut_syntax::parse(src).expect("parse pod_loop");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "pod_loop verify: {:?}", rep.diagnostics);
    let (mir, meta) = prepare_ssa_mir_and_meta_for_kova(&prog, &rep, None).expect("prep");
    let kir = emit_kir_from_mir(
        &mir,
        &KirEmitOptions {
            module_name: "flat_pod_stack_sroa_test".into(),
            meta: Some(meta.clone()),
            ..KirEmitOptions::default()
        },
    )
    .expect("emit pod_loop KIR");

    let slice_fn = |fname: &str| -> &str {
        let start = kir
            .kir_text
            .find(&format!("fn @{}(", fname))
            .unwrap_or_else(|| panic!("missing `{fname}` in KIR"));
        let end = kir.kir_text[start..]
            .find("\n}\n")
            .map(|n| start + n)
            .unwrap_or(kir.kir_text.len());
        &kir.kir_text[start..end]
    };

    // 1. Hot flat-POD stack-unpack loop: ZERO `@__kova_drop_flat_shell` calls & ZERO calls escaping stack slots!
    let pod_body = slice_fn("taut_fn_run_pod_loop");
    assert_eq!(
        pod_body.matches("@__kova_drop_flat_shell").count(),
        0,
        "stack-only flat-POD loop must emit 0 @__kova_drop_flat_shell calls:\n{pod_body}"
    );
    for line in pod_body.lines() {
        let trimmed = line.trim();
        let is_stack_ptr = trimmed.contains("ptr_add.ptr<as0> %flraw_")
            || trimmed.contains("ptr_add.ptr<as0> %aggraw_");
        if is_stack_ptr {
            let lhs = trimmed.split_whitespace().next().unwrap_or("");
            if lhs.starts_with('%') {
                for call_line in pod_body.lines() {
                    let ct = call_line.trim();
                    if ct.contains("call.") {
                        let escaped = ct
                            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '%')
                            .any(|tok| tok == lhs);
                        assert!(
                            !escaped,
                            "stack slot ptr `{lhs}` must not escape into call `{ct}`:\n{pod_body}"
                        );
                    }
                }
            }
        }
    }

    // 2. Heap-allocated flat-shell loop: MUST retain `@__kova_drop_flat_shell` reclamation!
    let heap_body = slice_fn("taut_fn_run_heap_shell_loop");
    assert!(
        heap_body.contains("@__kova_drop_flat_shell("),
        "heap-allocated flat-shell loop must still reclaim shells via @__kova_drop_flat_shell:\n{heap_body}"
    );

    if is_kova_available() {
        let run = run_mir_with_kova_with_meta(&mir, "flat_pod_stack_sroa_test", false, Some(meta))
            .expect("run pod_loop on Kova");
        assert_eq!(run.exit_code, 0, "stdout: {}", run.stdout);
        if run.stdout.contains("live_objects=") {
            assert!(
                run.stdout.contains("live_objects=0"),
                "expected live_objects=0, got:\n{}",
                run.stdout
            );
        }
        // Expected r1 (10 cycles of 3 ops starting at regs[0]=1, regs[1]=2):
        // r2 = sum_{i=0..200} (i + 1) = 200*201/2 = 20100.
        let mut r = 1i64;
        for _ in 0..10 {
            r += 5;
            r += 2;
            r ^= 3;
        }
        let expected = r + 20100;
        assert!(
            run.stdout.contains(&format!("main() => {expected}")),
            "expected main() => {expected}, got:\n{}",
            run.stdout
        );
    }
}
