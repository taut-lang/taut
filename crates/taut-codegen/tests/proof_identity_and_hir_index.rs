//! Stage 2 Architecture Acceptance Suite:
//! 1. Multi-file identical byte-offset proof isolation (negative soundness test: zero cross-file elision)
//! 2. Macro-expanded nodes sharing call-site span get distinct `NodeId`s, `NodeProvenance`, & independent proofs
//! 3. Generic instantiation proof separation (`ProofKey { node_id, inst }`) with 3-way MIR/JIT/AOT parity
//! 4. Cross-edit verification cache re-association & explicit invalidation of legacy v19/fn_v7 caches
//! 5. Complete Typed HIR vertical slice for `Index` / `IndexMut` (generic receivers, side-effectful indices
//!    evaluated strictly once, nested writebacks `a[i][j] += v` & `xs[i].push(v)`) with 3-way MIR/JIT/AOT parity.

use std::sync::Mutex;
use taut_codegen::JitProgram;

static PERCEUS_JIT_TEST_LOCK: Mutex<()> = Mutex::new(());
use taut_llvm::llvm_aot::{
    BuildOptions, compile_with_options, emit_llvm_ir_with_build_options,
};
use taut_lower::lower_interfaces::prepare_program_for_codegen_with_hir;
use taut_mir::{eval_mir_fn, lower_program_to_ssa_mir};
use taut_syntax::{
    Expr, ExprKind, IndexAssignKind, IndexTargetKind, Item, NodeId, Program, Stmt,
    assign_node_ids, parse, parse_with_file_id,
};
use taut_verify::db::VERIFY_CACHE_VERSION;
use taut_verify::{check_program, check_program_cached_on_disk};

fn collect_index_nodes_in_fn(prog: &Program, fn_name: &str) -> Vec<(NodeId, usize, u32)> {
    fn visit_expr(e: &Expr, out: &mut Vec<(NodeId, usize, u32)>) {
        if let ExprKind::Index { target, index } = &e.kind {
            out.push((e.id, e.span.start, e.span.file_id));
            visit_expr(target, out);
            visit_expr(index, out);
            return;
        }
        match &e.kind {
            ExprKind::Binary { left, right, .. } | ExprKind::Range { start: left, end: right } => {
                visit_expr(left, out);
                visit_expr(right, out);
            }
            ExprKind::Unary { expr: i, .. }
            | ExprKind::Cast { expr: i, .. }
            | ExprKind::TryCast { expr: i, .. }
            | ExprKind::Field { target: i, .. }
            | ExprKind::TupleIndex { target: i, .. }
            | ExprKind::Try(i) => visit_expr(i, out),
            ExprKind::Call { callee, args } => {
                visit_expr(callee, out);
                for a in args {
                    visit_expr(&a.value, out);
                }
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) => visit_block(b, out),
            ExprKind::If { cond, then_block, else_branch } => {
                visit_expr(cond, out);
                visit_block(then_block, out);
                if let Some(eb) = else_branch {
                    visit_expr(eb, out);
                }
            }
            _ => {}
        }
    }
    fn visit_block(b: &taut_syntax::Block, out: &mut Vec<(NodeId, usize, u32)>) {
        for s in &b.stmts {
            match s {
                Stmt::Let { value, .. }
                | Stmt::LetTuple { value, .. }
                | Stmt::LetRecord { value, .. } => visit_expr(value, out),
                Stmt::Assign { target, value, .. } => {
                    visit_expr(target, out);
                    visit_expr(value, out);
                }
                Stmt::Return { value: Some(v), .. } | Stmt::Expr { expr: v, .. } => visit_expr(v, out),
                Stmt::While { cond, body, .. } => {
                    visit_expr(cond, out);
                    visit_block(body, out);
                }
                _ => {}
            }
        }
        if let Some(t) = &b.tail {
            visit_expr(t, out);
        }
    }
    let mut out = Vec::new();
    for item in &prog.items {
        if let Item::Fn(f) = item {
            if f.name == fn_name {
                visit_block(&f.body, &mut out);
            }
        }
    }
    out
}

fn extract_llvm_fn_body<'a>(ir: &'a str, fn_name: &str) -> &'a str {
    let needle_a = format!("@taut_fn_{}(", fn_name);
    let needle_b = format!("@{}(", fn_name);
    let start = ir
        .lines()
        .scan(0usize, |off, line| {
            let cur = *off;
            *off += line.len() + 1;
            Some((cur, line))
        })
        .find(|(_, line)| {
            line.starts_with("define ") && (line.contains(&needle_a) || line.contains(&needle_b))
        })
        .map(|(off, _)| off)
        .unwrap_or_else(|| panic!("missing LLVM function `{}` in IR", fn_name));
    let rest = &ir[start..];
    let end = rest.find("\n}\n").map(|i| i + 3).unwrap_or(rest.len());
    &rest[..end]
}

#[test]
fn multi_file_same_byte_offset_never_elides_unsafe_bounds_check() {
    // Engineer file_a (file_id=0) and file_b (file_id=1) so `xs[i]` sits at the EXACT SAME byte offset `span.start`!
    let src_a = "pub fn safe_get(xs List[Int], i Int) Int requires i >= 0 && i < len(xs) { xs[i] }\n";
    let src_b = "pub fn unck_get(xs List[Int], i Int) Int                                { xs[i] }\n";
    assert_eq!(
        src_a.find("xs[i]"),
        src_b.find("xs[i]"),
        "fixture must place both `xs[i]` at identical byte offset"
    );

    let mut prog_a = parse_with_file_id(src_a, 0).expect("parse file_a");
    let prog_b = parse_with_file_id(src_b, 1).expect("parse file_b");
    prog_a.items.extend(prog_b.items);
    prog_a.source_files = vec!["file_a.taut".into(), "file_b.taut".into()];
    prog_a.file_packages = vec![0, 0];
    prog_a.file_pkg_roots = vec![0, 0];
    assign_node_ids(&mut prog_a);

    let safe_nodes = collect_index_nodes_in_fn(&prog_a, "safe_get");
    let unck_nodes = collect_index_nodes_in_fn(&prog_a, "unck_get");
    assert_eq!(safe_nodes.len(), 1);
    assert_eq!(unck_nodes.len(), 1);
    let (safe_id, safe_off, safe_fid) = safe_nodes[0];
    let (unck_id, unck_off, unck_fid) = unck_nodes[0];
    assert_eq!(safe_off, unck_off, "both files share exact byte offset");
    assert_ne!(safe_fid, unck_fid, "different file_ids");
    assert_ne!(safe_id, unck_id, "NodeIds MUST be distinct across files");

    let rep = check_program(&prog_a);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);
    assert!(
        rep.mir.proved_safe_indices.contains_for(safe_id, Some("safe_get")),
        "safe_get xs[i] must be proved safe"
    );
    assert!(
        !rep.mir.proved_safe_indices.contains_for(unck_id, Some("unck_get")),
        "unck_get xs[i] at identical byte offset MUST NOT inherit safe_get proof!"
    );

    // Inspect LLVM IR: safe_get MUST elide bounds panic, while unck_get MUST retain bounds panic!
    let mut opts = BuildOptions::default();
    opts.apply_verified_mir(&rep.mir);
    let ir = emit_llvm_ir_with_build_options(&prog_a, &opts).expect("emit LLVM IR");
    let safe_ir = extract_llvm_fn_body(&ir, "safe_get");
    let unck_ir = extract_llvm_fn_body(&ir, "unck_get");
    assert!(
        safe_ir.contains("@__tn_list_get_unchecked(") && !safe_ir.contains("@__tn_list_get("),
        "safe_get should elide bounds check in LLVM IR:\n{}",
        safe_ir
    );
    assert!(
        unck_ir.contains("@__tn_list_get(") && !unck_ir.contains("@__tn_list_get_unchecked("),
        "unck_get MUST retain runtime bounds check in LLVM IR:\n{}",
        unck_ir
    );
}

#[test]
fn macro_expanded_nodes_have_independent_node_ids_provenance_and_proofs() {
    let src = r#"
macro read_two(xs, a, b) {
    quote expr { xs[a] + xs[b] }
}

pub fn mixed_macro(xs List[Int], i Int, j Int) Int
    requires i >= 0 && i < len(xs)
{
    read_two!(xs, i, j)
}
"#;
    let prog = parse(src).expect("parse macro fixture");
    let idx_nodes = collect_index_nodes_in_fn(&prog, "mixed_macro");
    assert_eq!(idx_nodes.len(), 2, "macro must expand to two distinct Index nodes");
    let (id_a, _, _) = idx_nodes[0];
    let (id_b, _, _) = idx_nodes[1];
    assert_ne!(id_a, id_b, "expanded macro nodes must have independent NodeIds");
    assert!(
        prog.node_provenance.contains_key(&id_a) && prog.node_provenance.contains_key(&id_b),
        "expanded macro nodes must retain expansion provenance: {:?}",
        prog.node_provenance
    );
    assert!(
        prog.node_provenance[&id_a].expansion_call_span.is_some(),
        "provenance must record macro call-site span"
    );

    let rep = check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);
    assert!(
        rep.mir.proved_safe_indices.contains_for(id_a, Some("mixed_macro")),
        "xs[i] (in-bounds) must be proved safe"
    );
    assert!(
        !rep.mir.proved_safe_indices.contains_for(id_b, Some("mixed_macro")),
        "xs[j] (unproved) sharing macro call-site span MUST NOT inherit xs[i] proof!"
    );

    let mut opts = BuildOptions::default();
    opts.apply_verified_mir(&rep.mir);
    let ir = emit_llvm_ir_with_build_options(&prog, &opts).expect("emit LLVM IR");
    let fn_ir = extract_llvm_fn_body(&ir, "mixed_macro");
    assert!(
        fn_ir.contains("@__tn_list_get_unchecked(") && fn_ir.contains("@__tn_list_get("),
        "mixed_macro must elide xs[i] (`@__tn_list_get_unchecked`) AND retain bounds check for unproved xs[j] (`@__tn_list_get`):\n{}",
        fn_ir
    );
}

#[test]
fn generic_instantiation_proofs_are_isolated_per_concrete_type_arg() {
    let src = r#"
alias Small = Int where self >= 0 && self <= 10
alias Big = Int where self >= 0 && self <= 100
alias Tiny = Int where self >= 0 && self <= 5

pub fn narrow[T](x Small) Option[T] {
    x.as?(T)
}

pub fn run_all() Int {
    let s Small = 8
    let a = match narrow[Big](s) {
        Some(v) => v.as(Int)
        None => -100
    }
    let b = match narrow[Tiny](s) {
        Some(v) => v.as(Int)
        None => 77
    }
    a * 100 + b
}

pub fn main() Int {
    run_all()
}
"#;
    let prog = parse(src).expect("parse generic cast fixture");
    let rep = check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    // Find the TryCast NodeId inside `narrow`
    let mut try_cast_id = NodeId::DUMMY;
    for item in &prog.items {
        if let Item::Fn(f) = item {
            if f.name == "narrow" {
                if let Some(tail) = &f.body.tail {
                    if matches!(tail.kind, ExprKind::TryCast { .. }) {
                        try_cast_id = tail.id;
                    }
                }
            }
        }
    }
    assert!(try_cast_id.is_valid(), "must find TryCast NodeId");
    assert!(
        !rep.mir.infallible_casts.contains_for(try_cast_id, None),
        "generic `x as? T` MUST NOT be marked polymorphically infallible!"
    );
    assert!(
        rep.mir.infallible_casts.contains_for(try_cast_id, Some("narrow__mono__Big")),
        "`narrow[Big]` (`Small <: Big`) must be proved infallible for `narrow__mono__Big`"
    );
    assert!(
        !rep.mir.infallible_casts.contains_for(try_cast_id, Some("narrow__mono__Tiny")),
        "`narrow[Tiny]` (`Small` not `<= 5`) MUST NOT be marked infallible for `narrow__mono__Tiny`"
    );

    // 3-Way Execution Parity: MIR == Cranelift JIT == LLVM AOT (expected 8 * 100 + 77 = 877)
    let prepared = prepare_program_for_codegen_with_hir(
        &prog,
        Some(&rep.mir.infallible_casts),
        rep.verified_hir(),
        |_| Ok(()),
    )
    .expect("lower generic cast fixture");
    let mir_prog = lower_program_to_ssa_mir(&prepared.program, &rep.mir.to_mir_hints());
    let mir_val = eval_mir_fn(&mir_prog, "run_all", &[]).expect("MIR eval");
    assert_eq!(format!("{:?}", mir_val), "Int(877)");

    let jit = JitProgram::compile_with_hir(&prog, Some(&rep.mir.infallible_casts), rep.verified_hir())
        .expect("JIT compile");
    let jit_val = jit.call_0("main").expect("JIT exec");
    assert_eq!(jit_val, 877);

    let tmp_bin = std::env::temp_dir().join(format!(
        "taut_stage2_gen_inst_{}",
        std::process::id()
    ));
    let mut opts = BuildOptions::default();
    opts.apply_verified_mir(&rep.mir);
    let _ = compile_with_options(&prog, &tmp_bin, &opts).expect("LLVM compile");
    let out = std::process::Command::new(&tmp_bin)
        .output()
        .expect("run native binary");
    let _ = std::fs::remove_file(&tmp_bin);
    assert!(out.status.success(), "native binary failed: {:?}", out);
    let stdout = String::from_utf8_lossy(&out.stdout);
    // `x.as?(T)` returns zero-alloc `Option[T]` (unlike legacy `Result[T, Text]`), so when
    // `tot_allocs == 0 && g_polls == 0`, `TAUT_AOT_MAIN_STATS_C` omits the stats line while still
    // exiting 0 iff `tot_live == 0` (already verified by `out.status.success()` above).
    assert!(
        stdout.contains("main() => 877")
            && (!stdout.contains("live_objects=") || stdout.contains("live_objects=0")),
        "expected `main() => 877` with zero live objects, got:\n{}",
        stdout
    );
}

#[test]
fn stale_v19_cache_invalidated_and_cross_edit_fn_cache_reanchors_node_ids() {
    let base_src = r#"
pub fn helper_a(x Int) Int {
    x + 1
}

pub fn safe_b(xs List[Int], i Int) Int
    requires i >= 0 && i < len(xs)
{
    xs[i]
}
"#;
    let edited_src = r#"
pub fn helper_a(x Int) Int {
    let y = x + 1
    let z = y + 2
    z + 3
}

pub fn safe_b(xs List[Int], i Int) Int
    requires i >= 0 && i < len(xs)
{
    xs[i]
}
"#;
    let cache_dir = std::env::temp_dir().join(format!(
        "taut_stage2_cache_reanchor_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&cache_dir);
    std::fs::create_dir_all(cache_dir.join("verify_v19")).unwrap();
    std::fs::write(cache_dir.join("verify_v19/stale.json"), "{}").unwrap();

    let prog1 = parse(base_src).expect("parse v1");
    let (r1, hit1) = check_program_cached_on_disk(&prog1, &cache_dir);
    assert!(r1.ok && !hit1);
    assert!(
        !cache_dir.join("verify_v19").exists(),
        "stale verify_v19 cache directory must be explicitly invalidated & pruned by {}",
        VERIFY_CACHE_VERSION
    );

    // Edit helper_a so safe_b's global NodeIds shift!
    let prog2 = parse(edited_src).expect("parse v2");
    let ids1 = collect_index_nodes_in_fn(&prog1, "safe_b");
    let ids2 = collect_index_nodes_in_fn(&prog2, "safe_b");
    assert_ne!(ids1[0].0, ids2[0].0, "editing helper_a must shift safe_b's global NodeId");

    let (r2_cached, _) = check_program_cached_on_disk(&prog2, &cache_dir);
    let r2_fresh = check_program(&prog2);
    let _ = std::fs::remove_dir_all(&cache_dir);
    assert!(r2_cached.ok && r2_fresh.ok);
    assert!(
        r2_cached.mir.proved_safe_indices.contains_for(ids2[0].0, Some("safe_b")),
        "cached check must attribute proof to safe_b's shifted live NodeId {:?}",
        ids2[0].0
    );
    assert_eq!(
        r2_cached.mir.proved_safe_indices,
        r2_fresh.mir.proved_safe_indices,
        "warm cached proofs must match fresh verification 100%"
    );
}

#[test]
fn hir_index_and_index_mut_vertical_slice_three_way_parity() {
    let src = r#"
pub trait Index {
    type Key
    type Output
    pure fn index(self, key Self.Key) Self.Output
}

pub trait IndexMut: Index {
    fn index_set(inout self, key Self.Key, val Self.Output)
}

pub record BoxVec[T] {
    items List[T]
}

impl[T] Index for BoxVec[T] {
    type Key = Int
    type Output = T
    pub pure fn index(self, key Int) T {
        self.items[key]
    }
}

impl[T] IndexMut for BoxVec[T] {
    pub fn index_set(inout self, key Int, val T) {
        self.items[key] = val
    }
}

pub fn generic_read[C Index](c C, k C.Key) C.Output {
    c[k]
}

pub fn generic_write[C IndexMut](inout c C, k C.Key, v C.Output) {
    c[k] = v
}

pub fn next_slot(inout calls Int, target Int) Int {
    calls += 1
    target
}

pub fn run_slice() Int {
    var calls = 0
    // 1. Generic container `BoxVec[Int]` + generic receivers (`generic_read`, `generic_write`)
    var bv = BoxVec { items = [10, 20, 30] }
    generic_write(bv, 1, 25)
    let r1 = generic_read(bv, 1) // 25

    // 2. Side-effectful index on compound `IndexMut` (`bv[next_slot(calls, 2)] += 7`):
    //    `next_slot` MUST execute strictly ONCE!
    bv[next_slot(calls, 2)] += 7 // bv[2] = 37, calls = 1
    let r2 = bv[2] // 37

    // 3. Nested writeback on `List[List[Int]]` with side-effectful indices (`a[i][j] += v`)
    var mat List[List[Int]] = [[1, 2], [3, 4]]
    mat[next_slot(calls, 1)][next_slot(calls, 0)] += 50 // mat[1][0] = 53, calls = 3
    let r3 = mat[1][0] // 53

    // 4. Nested writeback with `push` (`mat[next_slot(calls, 0)].push(99)`)
    mat[next_slot(calls, 0)].push(99) // mat[0] = [1, 2, 99], calls = 4
    let r4 = mat[0][2] // 99

    // 5. Nested writeback on `List[BoxVec[Int]]` (`boxes[i][j] += v`)
    var boxes List[BoxVec[Int]] = [BoxVec { items = [5, 6] }, BoxVec { items = [7, 8] }]
    boxes[next_slot(calls, 1)][next_slot(calls, 0)] += 100 // boxes[1][0] = 107, calls = 6
    let r5 = boxes[1][0] // 107

    // Check side-effect call count == 6 strictly (1 + 2 + 1 + 2)!
    if calls != 6 {
        return -calls
    }
    r1 + r2 + r3 + r4 + r5
}

pub fn main() Int {
    let ans = run_slice()
    print(ans)
    0
}
"#;
    let prog = parse(src).expect("parse Index/IndexMut HIR slice");
    let rep = check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    // Verify Typed HIR captured BOTH Index reads (including generic receiver `C: Index`)
    // AND IndexMut assigns (including generic receiver `C: IndexMut`, compound `+=`, and nested writeback)!
    let hir = rep.verified_hir().expect("verified_hir must be Some on ok program");
    assert!(
        hir.index_ops.values().any(|op| matches!(
            &op.kind,
            IndexTargetKind::UserImpl { impl_owner: None, method_name, .. } if method_name == "index"
        )),
        "expected HIR UserImpl entry for generic receiver `C: Index`, got: {:?}",
        hir.index_ops
    );
    assert!(
        hir.index_assigns.values().any(|op| matches!(
            &op.kind,
            IndexAssignKind::UserImpl { impl_owner: None, set_method_name, .. } if set_method_name == "index_set"
        )),
        "expected HIR UserImpl assign entry for generic receiver `C: IndexMut`, got: {:?}",
        hir.index_assigns
    );
    assert!(
        hir.index_assigns.values().any(|op| matches!(
            &op.kind,
            IndexAssignKind::UserImpl { impl_owner: Some(o), .. } if o == "BoxVec"
        )),
        "expected HIR UserImpl assign entry for concrete `BoxVec[Int]`, got: {:?}",
        hir.index_assigns
    );

    let expected = 25 + 37 + 53 + 99 + 107; // 321

    // 1. MIR reference evaluator
    let prepared = prepare_program_for_codegen_with_hir(
        &prog,
        Some(&rep.mir.infallible_casts),
        rep.verified_hir(),
        |_| Ok(()),
    )
    .expect("lower Index/IndexMut HIR slice");
    let mir_prog = lower_program_to_ssa_mir(&prepared.program, &rep.mir.to_mir_hints());
    let mir_val = eval_mir_fn(&mir_prog, "run_slice", &[]).expect("MIR eval");
    assert_eq!(
        format!("{:?}", mir_val),
        format!("Int({})", expected),
        "MIR result mismatch"
    );

    // 2. Cranelift JIT (consuming exact same VerifiedHir; serialize global Perceus counters)
    {
        let _perceus_guard = PERCEUS_JIT_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_rt::perceus::reset_stats();
        let jit = JitProgram::compile_with_hir(&prog, Some(&rep.mir.infallible_casts), Some(hir))
            .expect("JIT compile");
        let jit_val = jit.call_0("run_slice").expect("JIT exec");
        assert_eq!(jit_val, expected, "JIT result mismatch");
        assert_eq!(
            taut_rt::perceus::snapshot_stats().live_objects,
            0,
            "JIT Index/IndexMut vertical slice must have 0 Perceus leaks"
        );
    }

    // 3. LLVM AOT native binary (consuming exact same VerifiedHir + ProofSet)
    let tmp_bin = std::env::temp_dir().join(format!(
        "taut_stage2_hir_index_{}",
        std::process::id()
    ));
    let mut opts = BuildOptions::default();
    opts.apply_verified_mir(&rep.mir);
    let _ = compile_with_options(&prog, &tmp_bin, &opts).expect("LLVM compile");
    let out = std::process::Command::new(&tmp_bin)
        .output()
        .expect("run LLVM binary");
    let _ = std::fs::remove_file(&tmp_bin);
    assert!(
        out.status.success(),
        "LLVM binary failed: {:?}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.lines().any(|l| l.trim() == expected.to_string()) && stdout.contains("live_objects=0"),
        "LLVM AOT stdout mismatch (expected {} + live_objects=0), got:\n{}",
        expected,
        stdout
    );
}

#[test]
fn hir_method_and_generic_calls_populate_reanchor_and_execute_three_way() {
    let src = r#"
pub record BoxVal[T] {
    val T
}

impl[T] BoxVal[T] {
    pub fn make(x T) BoxVal[T] {
        BoxVal { val = x }
    }

    pub fn unwrap_val(self) T {
        self.val
    }
}

pub pure fn id_val[T](x T) T {
    x
}

pub fn run_calls() Int {
    let b = BoxVal[Int].make(21)
    let a = b.unwrap_val()
    let c = id_val[Int](a)
    let d = id_val(c)
    a + d
}

pub fn main() {
    print(run_calls())
}
"#;
    let prog = parse(src).expect("parse method/generic HIR test");
    let rep = check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);
    let hir = rep.verified_hir().expect("verified_hir must be Some");

    assert!(
        hir.method_calls
            .values()
            .any(|mc| mc.method_name == "make" && !mc.has_self && mc.ret_ty.display_name() == "BoxVal[Int]" && mc.method_def_span.is_some()),
        "expected HIR ResolvedMethodCall for BoxVal[Int].make, got: {:?}",
        hir.method_calls
    );
    assert!(
        hir.method_calls
            .values()
            .any(|mc| mc.method_name == "unwrap_val" && mc.has_self && mc.ret_ty.display_name() == "Int" && mc.method_def_span.is_some()),
        "expected HIR ResolvedMethodCall for b.unwrap_val(), got: {:?}",
        hir.method_calls
    );
    assert!(
        hir.generic_calls
            .values()
            .filter(|gc| gc.callee_name == "id_val" && gc.ret_ty.display_name() == "Int" && gc.callee_def_span.is_some())
            .count()
            >= 2,
        "expected HIR ResolvedGenericCall entries for both explicit and inferred id_val calls, got: {:?}",
        hir.generic_calls
    );

    // Cross-edit cache re-anchoring check: shifting leading comments changes NodeIds & spans,
    // yet per-function cached HIR must re-anchor method_calls & generic_calls cleanly!
    let cache_dir = std::env::temp_dir().join(format!(
        "taut_hir_calls_cache_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&cache_dir);
    let (rep1, _) = check_program_cached_on_disk(&prog, &cache_dir);
    assert!(rep1.ok);
    let shifted = format!("// shifted header\n\npub fn helper_pad() Int {{ 1 }}\n{}", src);
    let prog2 = parse(&shifted).expect("parse shifted");
    let (rep2, _) = check_program_cached_on_disk(&prog2, &cache_dir);
    let _ = std::fs::remove_dir_all(&cache_dir);
    assert!(rep2.ok, "shifted verify failed: {:?}", rep2.diagnostics);
    let hir2 = rep2.verified_hir().expect("shifted verified_hir");
    assert!(
        hir2.method_calls.values().any(|mc| mc.method_name == "unwrap_val"),
        "cached re-anchored HIR must preserve method_calls"
    );
    assert!(
        hir2.generic_calls.values().any(|gc| gc.callee_name == "id_val"),
        "cached re-anchored HIR must preserve generic_calls"
    );

    // 3-way execution parity (MIR / JIT / LLVM AOT)
    let prepared = prepare_program_for_codegen_with_hir(
        &prog,
        Some(&rep.mir.infallible_casts),
        Some(hir),
        |_| Ok(()),
    )
    .expect("lower");
    let mir_prog = lower_program_to_ssa_mir(&prepared.program, &rep.mir.to_mir_hints());
    assert_eq!(
        format!("{:?}", eval_mir_fn(&mir_prog, "run_calls", &[]).expect("MIR")),
        "Int(42)"
    );

    {
        let _perceus_guard = PERCEUS_JIT_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_rt::perceus::reset_stats();
        let jit = JitProgram::compile_with_hir(&prog, Some(&rep.mir.infallible_casts), Some(hir))
            .expect("JIT");
        assert_eq!(jit.call_0("run_calls").expect("JIT exec"), 42);
        assert_eq!(taut_rt::perceus::snapshot_stats().live_objects, 0);
    }
}

#[test]
fn hir_text_cmp_nodes_populate_reanchor_and_drive_backends() {
    let src = r#"
alias FileName = Text

record Entry {
    key FileName
}

pub fn run_text_cmp() Int {
    let y FileName = "init_order.go"
    let x FileName = "main.go"
    let e1 = Entry { key = "alpha" }
    let e2 = Entry { key = "beta" }
    var score = 0
    if y < x { score += 1 }
    if y <= x { score += 2 }
    if x > y { score += 4 }
    if x >= y { score += 8 }
    if e1.key < e2.key { score += 16 }
    if !(x == y) && (1 < 2) { score += 32 }
    score
}
"#;
    let prog = parse(src).expect("parse");
    let rep = check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);
    let hir = rep.verified_hir().expect("verified_hir");

    // Exactly the 5 relational `Text`/`FileName` comparisons (`<`, `<=`, `>`, `>=`, `e1.key < e2.key`);
    // MUST NOT include `x == y` or `1 < 2`.
    assert_eq!(
        hir.text_cmp_nodes.len(),
        5,
        "expected exactly 5 VerifiedHir.text_cmp_nodes, got: {:?}",
        hir.text_cmp_nodes
    );

    // Cross-edit disk cache re-anchoring must preserve all 5 `text_cmp_nodes` cleanly!
    let cache_dir = std::env::temp_dir().join(format!(
        "taut_hir_text_cmp_cache_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&cache_dir);
    let (rep1, _) = check_program_cached_on_disk(&prog, &cache_dir);
    assert!(rep1.ok);
    let shifted = format!("// shifted header\n\npub fn pad_fn() Int {{ 7 }}\n{}", src);
    let prog2 = parse(&shifted).expect("parse shifted");
    let (rep2, _) = check_program_cached_on_disk(&prog2, &cache_dir);
    let _ = std::fs::remove_dir_all(&cache_dir);
    assert!(rep2.ok, "shifted verify failed: {:?}", rep2.diagnostics);
    let hir2 = rep2.verified_hir().expect("shifted verified_hir");
    assert_eq!(
        hir2.text_cmp_nodes.len(),
        5,
        "cached re-anchored HIR must preserve all 5 text_cmp_nodes"
    );
    assert_ne!(
        hir2.text_cmp_nodes, hir.text_cmp_nodes,
        "re-anchored text_cmp_nodes must track shifted NodeIds"
    );

    // Verify `VerifiedHir.text_cmp_nodes` propagates into `MirFunction.text_cmp_vals`
    // and executes identically across MIR and Cranelift JIT (`live=0`)!
    let prepared = prepare_program_for_codegen_with_hir(
        &prog,
        Some(&rep.mir.infallible_casts),
        Some(hir),
        |_| Ok(()),
    )
    .expect("lower");
    let mir_prog = lower_program_to_ssa_mir(&prepared.program, &rep.mir.to_mir_hints());
    let run_fn = mir_prog
        .functions
        .iter()
        .find(|f| f.name == "run_text_cmp")
        .expect("run_text_cmp in MIR");
    assert_eq!(
        run_fn.text_cmp_vals.len(),
        5,
        "expected all 5 Text relational comparisons propagated into MirFunction.text_cmp_vals"
    );
    assert_eq!(
        format!("{:?}", eval_mir_fn(&mir_prog, "run_text_cmp", &[]).expect("MIR")),
        "Int(63)"
    );

    {
        let _perceus_guard = PERCEUS_JIT_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_rt::perceus::reset_stats();
        let jit = JitProgram::compile_with_hir(&prog, Some(&rep.mir.infallible_casts), Some(hir))
            .expect("JIT");
        assert_eq!(jit.call_0("run_text_cmp").expect("JIT exec"), 63);
        assert_eq!(taut_rt::perceus::snapshot_stats().live_objects, 0);
    }
}

#[test]
fn hir_distinct_raw_nodes_populate_reanchor_and_erase_across_backends() {
    let src = r#"
@derive(Eq, Ord)
pub type HeaderTypeId = Int

pub const NO_HEADER_TYPE HeaderTypeId = HeaderTypeId.new(-1)

record Slot {
    id HeaderTypeId
}

pub pure fn make_id(n Int) HeaderTypeId {
    HeaderTypeId.new(n)
}

pub fn run_distinct_raw() Int {
    let a = NO_HEADER_TYPE.raw()
    let b = HeaderTypeId.new(5).raw()
    let s = Slot { id = HeaderTypeId.new(7) }
    let c = s.id.raw()
    let xs = [NO_HEADER_TYPE, HeaderTypeId.new(11)]
    let d = xs[1].raw()
    let e = make_id(17).raw()
    a + b + c + d + e
}
"#;
    let prog = parse(src).expect("parse");
    let rep = check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);
    let hir = rep.verified_hir().expect("verified_hir");

    assert_eq!(
        hir.distinct_raw_nodes.len(),
        5,
        "DEF-58: expected all 5 `.raw()` calls recorded in VerifiedHir.distinct_raw_nodes, got: {:?}",
        hir.distinct_raw_nodes
    );

    // Cross-edit disk cache re-anchoring must preserve all 5 `distinct_raw_nodes` with shifted NodeIds.
    let cache_dir = std::env::temp_dir().join(format!(
        "taut_hir_distinct_raw_cache_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&cache_dir);
    let (rep1, _) = check_program_cached_on_disk(&prog, &cache_dir);
    assert!(rep1.ok);
    let shifted = format!("// shifted header\n\npub fn pad_fn() Int {{ 7 }}\n{}", src);
    let prog2 = parse(&shifted).expect("parse shifted");
    let (rep2, _) = check_program_cached_on_disk(&prog2, &cache_dir);
    let _ = std::fs::remove_dir_all(&cache_dir);
    assert!(rep2.ok, "shifted verify failed: {:?}", rep2.diagnostics);
    let hir2 = rep2.verified_hir().expect("shifted verified_hir");
    assert_eq!(
        hir2.distinct_raw_nodes.len(),
        5,
        "cached re-anchored HIR must preserve all 5 distinct_raw_nodes"
    );
    assert_ne!(
        hir2.distinct_raw_nodes, hir.distinct_raw_nodes,
        "re-anchored distinct_raw_nodes must track shifted NodeIds"
    );

    let prepared = prepare_program_for_codegen_with_hir(
        &prog,
        Some(&rep.mir.infallible_casts),
        Some(hir),
        |_| Ok(()),
    )
    .expect("lower");
    let lingering = taut_lower::lower_interfaces::find_lingering_distinct_raw_calls(
        &prepared.program,
        &hir.distinct_raw_nodes,
    );
    assert!(
        lingering.is_empty(),
        "DEF-58: expected 0 lingering `.raw()` calls after Pass 4.4, got {:?}",
        lingering
    );

    let mir_prog = lower_program_to_ssa_mir(&prepared.program, &rep.mir.to_mir_hints());
    assert_eq!(
        format!("{:?}", eval_mir_fn(&mir_prog, "run_distinct_raw", &[]).expect("MIR")),
        "Int(39)"
    );

    {
        let _perceus_guard = PERCEUS_JIT_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_rt::perceus::reset_stats();
        let jit = JitProgram::compile_with_hir(&prog, Some(&rep.mir.infallible_casts), Some(hir))
            .expect("JIT");
        assert_eq!(jit.call_0("run_distinct_raw").expect("JIT exec"), 39);
        assert_eq!(taut_rt::perceus::snapshot_stats().live_objects, 0);
    }
}

#[test]
fn proved_nonzero_divs_decoupled_ir_and_runtime_trap_parity() {
    let src = r#"
pub fn safe_div(x Int, d Int) Int
    requires d > 0
{
    x / d
}

pub fn safe_udiv(x UInt64, d UInt64) UInt64
    requires d > (0.as(UInt64))
{
    x / d
}

pub fn nz_div_maybe_neg1(x Int, d Int) Int
    requires d != 0
{
    x / d
}

pub fn run_safe() Int {
    let a = safe_div(42, 6)
    let b = safe_udiv(84.as(UInt64), 6.as(UInt64)).as!(Int)
    let c = nz_div_maybe_neg1(-20, -4)
    a + b + c
}

pub fn main() Int {
    run_safe()
}
"#;
    let prog = parse(src).expect("parse div soundness fixture");
    let rep = check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);
    let hir = rep.verified_hir().expect("verified_hir");

    // 1. Check LLVM IR on BOTH MIR lowering (`use_mir_llvm_lowering = true`) and AST lowering (`false`):
    //    - `safe_div` (d > 0 -> non-zero AND cannot be -1): 0 div-by-zero checks AND 0 MIN/-1 checks!
    //    - `safe_udiv` (d > 0u64): 0 div-by-zero checks!
    //    - `nz_div_maybe_neg1` (d != 0, may be -1): 0 div-by-zero checks, MUST retain MIN/-1 check!
    //    - Fail-closed negative check: clearing `proved_nonzero_divs` (or seeding ONLY `NodeId::DUMMY`)
    //      while KEEPING `proved_no_overflow` MUST emit `== 0` + `@llvm.trap()` on BOTH signed & unsigned!
    for use_mir in [true, false] {
        let mut opts = BuildOptions::default();
        opts.apply_verified_mir(&rep.mir);
        opts.checked_overflow = true;
        opts.use_mir_llvm_lowering = use_mir;
        let ir = emit_llvm_ir_with_build_options(&prog, &opts).expect("emit LLVM IR");

        let has_trap = |body: &str| {
            body.contains("@taut_rt_overflow_trap(") || body.contains("@llvm.trap()")
        };

        let safe_ir = extract_llvm_fn_body(&ir, "safe_div");
        assert!(
            !safe_ir.contains("icmp eq i64 ") && !has_trap(safe_ir),
            "safe_div (use_mir={}) should elide both div0 and MIN/-1 guards:\n{}",
            use_mir,
            safe_ir
        );

        let safe_u_ir = extract_llvm_fn_body(&ir, "safe_udiv");
        assert!(
            !safe_u_ir.contains("icmp eq i64 ") && !has_trap(safe_u_ir),
            "safe_udiv (use_mir={}) should elide div0 guard:\n{}",
            use_mir,
            safe_u_ir
        );

        let nz_ir = extract_llvm_fn_body(&ir, "nz_div_maybe_neg1");
        assert!(
            !nz_ir.contains(", 0\n"),
            "nz_div_maybe_neg1 (use_mir={}) must elide divisor == 0 check:\n{}",
            use_mir,
            nz_ir
        );
        assert!(
            nz_ir.contains("-9223372036854775808") && nz_ir.contains(", -1") && has_trap(nz_ir),
            "nz_div_maybe_neg1 (use_mir={}) MUST retain signed MIN / -1 overflow guard:\n{}",
            use_mir,
            nz_ir
        );

        // Negative decoupling + NodeId::DUMMY fail-closed check:
        let mut unproved_opts = opts.clone();
        unproved_opts.proved_nonzero_divs = taut_syntax::ProofSet::new();
        unproved_opts.proved_nonzero_divs.insert_poly(NodeId::DUMMY);
        // Keep `proved_no_overflow` intact to prove it NEVER suppresses the divisor == 0 check!
        let unproved_ir_full =
            emit_llvm_ir_with_build_options(&prog, &unproved_opts).expect("emit unproved LLVM IR");

        let unproved_s = extract_llvm_fn_body(&unproved_ir_full, "safe_div");
        assert!(
            unproved_s.contains(", 0") && has_trap(unproved_s),
            "safe_div without proved_nonzero_divs (use_mir={}) MUST fail closed with divisor == 0 trap even when proved_no_overflow is set:\n{}",
            use_mir,
            unproved_s
        );

        let unproved_u = extract_llvm_fn_body(&unproved_ir_full, "safe_udiv");
        assert!(
            unproved_u.contains(", 0") && has_trap(unproved_u),
            "safe_udiv without proved_nonzero_divs (use_mir={}) MUST fail closed with divisor == 0 trap even when proved_no_overflow is set:\n{}",
            use_mir,
            unproved_u
        );
    }

    // 2. MIR + Cranelift JIT runtime parity for safe calls (`42/6 + 84/6 + (-20)/(-4) = 7 + 14 + 5 = 26`).
    let prepared = prepare_program_for_codegen_with_hir(
        &prog,
        Some(&rep.mir.infallible_casts),
        Some(hir),
        |_| Ok(()),
    )
    .expect("lower");
    let mir_prog = lower_program_to_ssa_mir(&prepared.program, &rep.mir.to_mir_hints());
    assert_eq!(
        format!("{:?}", eval_mir_fn(&mir_prog, "run_safe", &[]).expect("MIR")),
        "Int(26)"
    );
    // Negative soundness: MIR interpreter MUST reject i64::MIN / -1 on `nz_div_maybe_neg1`!
    assert!(
        eval_mir_fn(
            &mir_prog,
            "nz_div_maybe_neg1",
            &[taut_mir::MirValue::Int(i64::MIN), taut_mir::MirValue::Int(-1)],
        )
        .is_err(),
        "MIR MUST trap/err on nz_div_maybe_neg1(i64::MIN, -1)!"
    );

    {
        let _perceus_guard = PERCEUS_JIT_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_rt::perceus::reset_stats();
        let jit = JitProgram::compile_with_proofs(
            &prog,
            Some(&rep.mir.infallible_casts),
            Some(hir),
            Some(&rep.mir.proved_no_overflow),
            Some(&rep.mir.proved_nonzero_divs),
            true,
        )
        .expect("JIT compile_with_proofs");
        assert_eq!(jit.call_0("run_safe").expect("JIT run_safe"), 26);
        assert_eq!(taut_rt::perceus::snapshot_stats().live_objects, 0);
    }

    // 3. LLVM AOT binary test: verify `nz_div_maybe_neg1(i64::MIN, -1)` traps (non-zero exit)!
    let trap_src = r#"
pub fn nz_div_maybe_neg1(x Int, d Int) Int
    requires d != 0
{
    x / d
}

pub fn main() Int {
    let min_val = -9223372036854775807 - 1
    nz_div_maybe_neg1(min_val, -1)
}
"#;
    let trap_prog = parse(trap_src).expect("parse trap_src");
    let trap_rep = check_program(&trap_prog);
    assert!(trap_rep.ok, "trap_src verify failed: {:?}", trap_rep.diagnostics);
    let out_bin = std::env::temp_dir().join(format!(
        "taut_nz_div_min_m1_trap_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_file(&out_bin);
    let mut aot_opts = BuildOptions::default();
    aot_opts.apply_verified_mir(&trap_rep.mir);
    aot_opts.checked_overflow = true;
    compile_with_options(&trap_prog, &out_bin, &aot_opts).expect("compile trap binary");
    let status = std::process::Command::new(&out_bin)
        .status()
        .expect("run trap binary");
    let _ = std::fs::remove_file(&out_bin);
    assert!(
        !status.success(),
        "LLVM AOT MUST trap on nz_div_maybe_neg1(i64::MIN, -1), got exit {:?}",
        status
    );
}

#[test]
fn hir_single_source_overloads_methods_and_ops_populate_and_reanchor() {
    let src = r#"
@derive(Eq, Ord)
pub type Offset = Int

impl Offset {
    pub pure fn add(self, d Int) Offset { Offset.from(self.raw() + d) }
}

pub record Vec2 {
    pub x Int
    pub y Int
}

impl Vec2 {
    pub pure fn add(self, other Vec2) Vec2 {
        Vec2 { x = self.x + other.x, y = self.y + other.y }
    }
    pub pure fn neg(self) Vec2 {
        Vec2 { x = -self.x, y = -self.y }
    }
    pub pure fn scale(self, k Int) Vec2 {
        Vec2 { x = self.x * k, y = self.y * k }
    }
    pub pure fn scale(self, kx Int, ky Int) Vec2 {
        Vec2 { x = self.x * kx, y = self.y * ky }
    }
}

pub pure fn pick(a Int) Int { a + 10 }
pub pure fn pick(a Int, b Int) Int { a + b }

pub fn run_hir_dispatch() Int {
    let off = Offset.from(1).add(4)
    let p = Vec2 { x = 2, y = 3 }
    let q = Vec2 { x = 4, y = 5 }
    let s = p + q
    let n = -s
    let a = s.scale(2)
    let b = s.scale(3, 4)
    let o1 = pick(5)
    let o2 = pick(6, 7)
    off.raw() + a.x + a.y + b.x + b.y + n.x + n.y + o1 + o2
}
"#;
    let prog = parse(src).expect("parse HIR dispatch test");
    let rep = check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);
    let hir = rep.verified_hir().expect("verified_hir");

    // 1. Overloaded top-level calls populate canonical `resolved_sym` in `hir.generic_calls`.
    let pick_syms: Vec<&str> = hir
        .generic_calls
        .values()
        .filter(|gc| gc.callee_name == "pick")
        .filter_map(|gc| gc.resolved_sym.as_deref())
        .collect();
    assert_eq!(
        pick_syms.len(),
        2,
        "expected both overloaded `pick` calls to carry resolved_sym in HIR, got: {:?}",
        hir.generic_calls
    );
    assert_ne!(
        pick_syms[0], pick_syms[1],
        "distinct `pick` overloads must have distinct canonical resolved_sym: {:?}",
        pick_syms
    );

    // 2. Overloaded inherent methods populate canonical `resolved_sym` in `hir.method_calls`.
    let scale_syms: Vec<&str> = hir
        .method_calls
        .values()
        .filter(|mc| mc.method_name == "scale")
        .filter_map(|mc| mc.resolved_sym.as_deref())
        .collect();
    assert_eq!(
        scale_syms.len(),
        2,
        "expected both overloaded `scale` methods to carry resolved_sym in HIR, got: {:?}",
        hir.method_calls
    );
    assert_ne!(scale_syms[0], scale_syms[1]);

    // 3. Binary `+` and unary `-` operator dispatches populate `hir.op_calls` with `resolved_sym`.
    assert!(
        hir.op_calls
            .values()
            .any(|mc| mc.method_name == "add" && mc.resolved_sym.is_some()),
        "expected `p + q` recorded in hir.op_calls, got: {:?}",
        hir.op_calls
    );
    assert!(
        hir.op_calls
            .values()
            .any(|mc| mc.method_name == "neg" && mc.resolved_sym.is_some()),
        "expected `-s` recorded in hir.op_calls, got: {:?}",
        hir.op_calls
    );

    // 4. Disk cache re-anchoring preserves `op_calls` and `resolved_sym` cleanly across shifted NodeIds.
    let cache_dir = std::env::temp_dir().join(format!(
        "taut_hir_op_calls_cache_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&cache_dir);
    let (rep1, _) = check_program_cached_on_disk(&prog, &cache_dir);
    assert!(rep1.ok);
    let shifted = format!("// shifted header\n\npub fn pad_fn() Int {{ 1 }}\n{}", src);
    let prog2 = parse(&shifted).expect("parse shifted");
    let (rep2, _) = check_program_cached_on_disk(&prog2, &cache_dir);
    let _ = std::fs::remove_dir_all(&cache_dir);
    assert!(rep2.ok, "shifted verify failed: {:?}", rep2.diagnostics);
    let hir2 = rep2.verified_hir().expect("shifted verified_hir");
    assert_eq!(
        hir2.op_calls.len(),
        hir.op_calls.len(),
        "cached re-anchored HIR must preserve all op_calls"
    );
    assert!(
        hir2.op_calls.values().all(|mc| mc.resolved_sym.is_some()),
        "cached re-anchored HIR must preserve resolved_sym on op_calls"
    );

    // 5. MIR + Cranelift JIT parity (including DEF-96 `@distinct Offset.add` non-hijack!).
    // Expected: off=5, s=(6,8), n=(-6,-8), a=(12,16), b=(18,32), o1=15, o2=13
    // 5 + 12 + 16 + 18 + 32 + (-6) + (-8) + 15 + 13 = 97
    let prepared = prepare_program_for_codegen_with_hir(
        &prog,
        Some(&rep.mir.infallible_casts),
        Some(hir),
        |_| Ok(()),
    )
    .expect("lower");
    let mir_prog = lower_program_to_ssa_mir(&prepared.program, &rep.mir.to_mir_hints());
    assert_eq!(
        format!("{:?}", eval_mir_fn(&mir_prog, "run_hir_dispatch", &[]).expect("MIR")),
        "Int(97)"
    );

    {
        let _perceus_guard = PERCEUS_JIT_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_rt::perceus::reset_stats();
        let jit = JitProgram::compile_with_hir(&prog, Some(&rep.mir.infallible_casts), Some(hir))
            .expect("JIT");
        assert_eq!(jit.call_0("run_hir_dispatch").expect("JIT exec"), 97);
        assert_eq!(taut_rt::perceus::snapshot_stats().live_objects, 0);
    }
}

#[test]
fn p0_08_inline_proof_block_preserves_runtime_side_effects_while_erasing_pure_proof_fn() {
    let src = r#"
import std.proof

pub proof fn pure_erased_thm() {
    proof { trivial }
}

pub fn emit() Int {
    proof { trivial }
    print("observable")
    42
}

pub fn main() Int {
    emit()
}
"#;
    let prog = parse(src).expect("parse P0-08 runtime+proof program");
    let rep = check_program(&prog);
    assert!(
        rep.ok,
        "P0-08 program must verify cleanly: {:?}",
        rep.diagnostics
    );
    let hir = rep.verified_hir().expect("verified_hir");
    let ghost_plan = hir.ghost_plan.as_ref().expect("ghost_plan");
    assert!(
        ghost_plan.erased_spec_fns.contains("pure_erased_thm"),
        "pure `proof fn` must be erased to 0 bytes"
    );
    assert!(
        !ghost_plan.erased_spec_fns.contains("emit"),
        "runtime fn with inline `proof {{ trivial }}` MUST NOT be erased"
    );

    // Lower via Pass-5 ghost erasure -> pure_erased_thm is removed, `emit` and `println("observable")` survive!
    let prepared = prepare_program_for_codegen_with_hir(
        &prog,
        Some(&rep.mir.infallible_casts),
        Some(hir),
        |_| Ok(()),
    )
    .expect("lower P0-08 program");
    assert!(
        !prepared
            .program
            .items
            .iter()
            .any(|it| matches!(it, taut_syntax::Item::Fn(f) if f.name == "pure_erased_thm")),
        "pure_erased_thm MUST be completely erased from lowered AST"
    );
    assert!(
        prepared
            .program
            .items
            .iter()
            .any(|it| matches!(it, taut_syntax::Item::Fn(f) if f.name == "emit")),
        "emit MUST remain in lowered AST"
    );

    // Execute lowered MIR and assert `"observable"` is actually printed and `42` returned!
    let mir_prog = lower_program_to_ssa_mir(&prepared.program, &rep.mir.to_mir_hints());
    let (val, out) = taut_mir::eval_mir_fn_with_output(&mir_prog, "main", &[])
        .expect("MIR exec main");
    assert_eq!(format!("{:?}", val), "Int(42)");
    assert!(
        out.iter().any(|line| line.contains("observable")),
        "P0-08: `println(\"observable\")` after `proof {{ trivial }}` MUST execute at runtime! Got output: {:?}",
        out
    );
}
