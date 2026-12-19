//! Phase 4.2b Independent Always-On Emitted-KIR RC/Drop Verifier Fault-Injection Suite.
//!
//! Runs identically in BOTH debug and `--release` builds (no `debug_assert!` / `cfg!(debug_assertions)`),
//! verifying that `taut_kova::verify_emitted_kir_rc_balance`:
//! 1. Accepts real lowered Kova KIR for custom `ops.Drop` records & enums, moving matches,
//!    COW containers, loops, and critical-edge branches.
//! 2. Fails closed on injected faulty transformations over real lowered Kova KIR:
//!    - Same-block double-drop / double-`rc_dec`
//!    - Cross-block CFG diamond double-drop
//!    - Use-after-drop / use-after-`rc_dec` (call, load, retain, ret)
//!    - Post-return / post-terminator drop & invalid CFG branch target
//!    - Drop or use after move-taking consuming COW callee (`push`)
//!    - Critical-edge fresh-allocation leak (dropped on `then`, omitted on `else`)
//!    - Unrefreshed stack-slot reload-and-drop
//!    - Custom-`Drop` enum emitted KIR structure (invokes user `Drop::drop`, never slot-zeroes).

use taut_kova::{
    KirEmitOptions, emit_kir_from_mir, prepare_ssa_mir_and_meta_for_kova,
    verify_emitted_kir_rc_balance,
};
use taut_syntax::parse;
use taut_verify::check_program;

fn lower_taut_to_kir(src: &str, module_name: &str) -> String {
    let prog = parse(src).expect("parse Taut fixture");
    let rep = check_program(&prog);
    assert!(
        rep.ok,
        "[{module_name}] verification failed: {:?}",
        rep.diagnostics
    );
    let (mir, meta) = prepare_ssa_mir_and_meta_for_kova(&prog, &rep, None)
        .expect("prepare_ssa_mir_and_meta_for_kova");
    emit_kir_from_mir(
        &mir,
        &KirEmitOptions {
            module_name: module_name.to_string(),
            checked_overflow: true,
            meta: Some(meta),
            ..KirEmitOptions::default()
        },
    )
    .expect("emit_kir_from_mir")
    .kir_text
}

fn extract_fn_kir(kir: &str, fn_prefix: &str) -> String {
    let start = kir
        .find(fn_prefix)
        .unwrap_or_else(|| panic!("missing `{fn_prefix}` in KIR:\n{kir}"));
    let rest = &kir[start..];
    let end = rest
        .find("\n}\n")
        .map(|o| start + o + 3)
        .unwrap_or(kir.len());
    kir[start..end].to_string()
}

fn find_first_call_line<'a>(fn_kir: &'a str, needle: &str) -> (usize, &'a str, &'a str) {
    for (idx, line) in fn_kir.lines().enumerate() {
        let trimmed = line.trim();
        if let Some(pos) = trimmed.find(needle) {
            let after = &trimmed[pos + needle.len()..];
            if let Some(rp) = after.find(')') {
                let first_arg = after[..rp].split(',').next().unwrap_or("").trim();
                if first_arg.starts_with('%') {
                    return (idx, line, first_arg);
                }
            }
        }
    }
    panic!("could not find `{needle}` in KIR:\n{fn_kir}");
}

fn insert_line_after(fn_kir: &str, line_idx: usize, extra: &str) -> String {
    let mut lines: Vec<String> = fn_kir.lines().map(String::from).collect();
    lines.insert(line_idx + 1, extra.to_string());
    lines.join("\n") + "\n"
}

#[test]
fn kir_rc_verifier_rejects_injected_double_drop_use_after_drop_and_post_return_on_real_kir() {
    let src = r#"
pub trait Drop {
    fn drop(inout self)
}

record Guard {
    id Int
    xs List[Int]
}

impl Drop for Guard {
    fn drop(inout self) {
        self.id = -1
    }
}

enum Res {
    Live(Int, List[Int]),
    Empty,
}

impl Drop for Res {
    fn drop(inout self) {
        match self {
            Live(k, xs) => {
                discard k + len(xs)
            }
            Empty => {}
        }
    }
}

pub fn exercise_drops(flag Bool) Int {
    var xs = [1, 2, 3]
    xs.push(4)
    let g = Guard { id = 7, xs = xs }
    let r = if flag { Res.Live(10, [5, 6]) } else { Res.Empty }
    let bonus = match r {
        Live(k, ys) => k + len(ys)
        Empty => 0
    }
    g.id + bonus
}

pub fn main() Int {
    exercise_drops(true) + exercise_drops(false)
}
"#;

    let kir = lower_taut_to_kir(src, "phase42b_kir_fi_real");
    // 0. Clean real lowered KIR MUST pass unconditionally (debug AND release).
    verify_emitted_kir_rc_balance(&kir).expect("clean lowered KIR must pass RC balance verifier");

    // Verify custom-Drop record & enum drop helpers actually invoke user `Drop::drop`!
    assert!(
        kir.contains("fn @__kova_drop_rec_Guard(")
            && kir.contains("@taut_fn___i__Guard__Drop__drop("),
        "Kova KIR must invoke custom Guard::drop inside @__kova_drop_rec_Guard:\n{kir}"
    );
    assert!(
        kir.contains("fn @__kova_drop_enum_Res(")
            && kir.contains("@taut_fn___i__Res__Drop__drop("),
        "Kova KIR must invoke custom Res::drop inside @__kova_drop_enum_Res:\n{kir}"
    );

    let ex_fn = extract_fn_kir(&kir, "fn @taut_fn_exercise_drops(");
    assert!(
        !ex_fn.contains("emo_uniq_") && !ex_fn.contains("emo_sh_"),
        "custom-Drop enum must never emit moving-match slot-zeroing:\n{ex_fn}"
    );

    // 1. Fault injection: duplicate `@__kova_drop_rec_Guard` (same-block double-drop)
    let (drop_idx, drop_line, drop_arg) = find_first_call_line(&ex_fn, "@__kova_drop_rec_Guard(");
    let double_drop_kir = insert_line_after(&ex_fn, drop_idx, drop_line);
    let err = verify_emitted_kir_rc_balance(&double_drop_kir)
        .expect_err("injected duplicate @__kova_drop_rec_Guard MUST fail closed");
    assert!(
        err.contains("double-drop"),
        "expected double-drop error, got: {err}"
    );

    // 2. Fault injection: use-after-drop (load from dropped record pointer)
    let uaf_load_kir = insert_line_after(
        &ex_fn,
        drop_idx,
        &format!("    %_uaf_load = load.i64 {drop_arg}, align 8"),
    );
    let err = verify_emitted_kir_rc_balance(&uaf_load_kir)
        .expect_err("injected load after drop MUST fail closed");
    assert!(
        err.contains("use-after-release"),
        "expected use-after-release error, got: {err}"
    );

    // 3. Fault injection: retain (`@kova_taut_rec_rc_inc`) after drop
    let uaf_inc_kir = insert_line_after(
        &ex_fn,
        drop_idx,
        &format!("    call.void @kova_taut_rec_rc_inc({drop_arg})"),
    );
    let err = verify_emitted_kir_rc_balance(&uaf_inc_kir)
        .expect_err("injected rc_inc after drop MUST fail closed");
    assert!(
        err.contains("use-after-release"),
        "expected use-after-release error, got: {err}"
    );

    // 4. Fault injection: duplicate `@__kova_drop_enum_Res`
    let (edrop_idx, edrop_line, edrop_arg) =
        find_first_call_line(&ex_fn, "@__kova_drop_enum_Res(");
    let double_edrop_kir = insert_line_after(&ex_fn, edrop_idx, edrop_line);
    let err = verify_emitted_kir_rc_balance(&double_edrop_kir)
        .expect_err("injected duplicate @__kova_drop_enum_Res MUST fail closed");
    assert!(
        err.contains("double-drop"),
        "expected double-drop error, got: {err}"
    );

    // 5. Fault injection: use-after-drop on custom-Drop enum (call after enum drop)
    let uaf_ecall_kir = insert_line_after(
        &ex_fn,
        edrop_idx,
        &format!("    %_bad_ecall = call.i64 @kova_taut_len({edrop_arg})"),
    );
    let err = verify_emitted_kir_rc_balance(&uaf_ecall_kir)
        .expect_err("injected call after @__kova_drop_enum_Res MUST fail closed");
    assert!(
        err.contains("use-after-release"),
        "expected use-after-release error, got: {err}"
    );

    // 6. Fault injection: post-return drop (instruction after `ret`)
    let ret_idx = ex_fn
        .lines()
        .position(|l| l.trim().starts_with("ret "))
        .expect("ret instruction in exercise_drops");
    let post_ret_kir = insert_line_after(
        &ex_fn,
        ret_idx,
        &format!("    call.void @kova_taut_rc_dec({drop_arg})"),
    );
    let err = verify_emitted_kir_rc_balance(&post_ret_kir)
        .expect_err("injected post-return drop MUST fail closed");
    assert!(
        err.contains("post-terminator"),
        "expected post-terminator error, got: {err}"
    );

    // 7. Fault injection: drop & use after consuming COW `push`
    let push_needle = if ex_fn.contains("@__kova_mk_list_push_i64") {
        "@__kova_mk_list_push_i64"
    } else {
        "@kova_taut_push_i64("
    };
    let (push_idx, push_line, _) = {
        let mut found = None;
        for (idx, line) in ex_fn.lines().enumerate() {
            let t = line.trim();
            if t.contains(push_needle)
                && let Some(lp) = t.find('(')
                && let Some(rp) = t[lp + 1..].find(')')
            {
                let a0 = t[lp + 1..lp + 1 + rp].split(',').next().unwrap_or("").trim();
                if a0.starts_with('%') {
                    found = Some((idx, line, a0));
                    break;
                }
            }
        }
        found.unwrap_or_else(|| panic!("expected consuming push in:\n{ex_fn}"))
    };
    let push_a0 = {
        let lp = push_line.find('(').unwrap();
        let rp = push_line[lp + 1..].find(')').unwrap();
        push_line[lp + 1..lp + 1 + rp]
            .split(',')
            .next()
            .unwrap()
            .trim()
    };
    let drop_after_consume_kir = insert_line_after(
        &ex_fn,
        push_idx,
        &format!("    call.void @kova_taut_rc_dec({push_a0})"),
    );
    let err = verify_emitted_kir_rc_balance(&drop_after_consume_kir)
        .expect_err("injected rc_dec after consuming COW push MUST fail closed");
    assert!(
        err.contains("double-drop"),
        "expected double-drop after consume error, got: {err}"
    );

    let use_after_consume_kir = insert_line_after(
        &ex_fn,
        push_idx,
        &format!("    %_bad_len = call.i64 @kova_taut_len({push_a0})"),
    );
    let err = verify_emitted_kir_rc_balance(&use_after_consume_kir)
        .expect_err("injected use after consuming COW push MUST fail closed");
    assert!(
        err.contains("use-after-release"),
        "expected use-after-release after consume error, got: {err}"
    );
}

#[test]
fn kir_rc_verifier_rejects_cfg_diamond_double_drop_critical_edge_leak_and_slot_uaf() {
    // 1. Cross-block diamond double-drop (released on `then`, then released again after join)
    let diamond_double_drop = r#"
fn @taut_fn_bad_diamond(i1, ptr<as0>) -> (i64) cc(c) {
entry(i1 %cond, ptr<as0> %p):
    br %cond, then_bb(), else_bb()
then_bb():
    call.void @kova_taut_rc_dec(%p)
    jmp join_bb()
else_bb():
    jmp join_bb()
join_bb():
    call.void @kova_taut_rc_dec(%p)
    %z = const.i64 0
    ret %z
}
"#;
    let err = verify_emitted_kir_rc_balance(diamond_double_drop)
        .expect_err("cross-block diamond double-drop MUST fail closed");
    assert!(
        err.contains("double-drop"),
        "expected double-drop on CFG diamond, got: {err}"
    );

    // 2. Critical-edge fresh-allocation leak (allocated in entry, dropped on `then`, leaked on `else`)
    let crit_edge_leak = r#"
fn @taut_fn_bad_crit_leak(i1) -> (i64) cc(c) {
entry(i1 %cond):
    %c1 = const.i64 1
    %p = call.ptr<as0> @kova_taut_alloc_words(%c1)
    br %cond, then_bb(), else_bb()
then_bb():
    call.void @__kova_drop_flat_shell(%p)
    jmp exit_bb()
else_bb():
    jmp exit_bb()
exit_bb():
    %z = const.i64 0
    ret %z
}
"#;
    let err = verify_emitted_kir_rc_balance(crit_edge_leak)
        .expect_err("critical-edge fresh-allocation leak MUST fail closed");
    assert!(
        err.contains("unreleased fresh allocation"),
        "expected unreleased fresh allocation error, got: {err}"
    );

    // 3. Balanced diamond (dropped on BOTH `then` and `else`) MUST pass!
    let balanced_diamond = r#"
fn @taut_fn_good_crit_balance(i1) -> (i64) cc(c) {
entry(i1 %cond):
    %c1 = const.i64 1
    %p = call.ptr<as0> @kova_taut_alloc_words(%c1)
    br %cond, then_bb(), else_bb()
then_bb():
    call.void @__kova_drop_flat_shell(%p)
    jmp exit_bb()
else_bb():
    call.void @__kova_drop_flat_shell(%p)
    jmp exit_bb()
exit_bb():
    %z = const.i64 0
    ret %z
}
"#;
    verify_emitted_kir_rc_balance(balanced_diamond)
        .expect("balanced diamond dropping fresh alloc on both arms must pass");

    // 4. Unrefreshed stack-slot reload-and-drop MUST fail closed, while zero-stored slot passes!
    let slot_double_drop = r#"
fn @taut_fn_bad_slot_reload(ptr<as0>) -> (i64) cc(c) {
entry(ptr<as0> %p):
    %slot = stack_slot.noescape.ptr<as0> 8, align 8
    store %slot, %p, align 8
    %v1 = load.ptr<as0> %slot, align 8
    call.void @kova_taut_rc_dec(%v1)
    %v2 = load.ptr<as0> %slot, align 8
    call.void @kova_taut_rc_dec(%v2)
    %z = const.i64 0
    ret %z
}
"#;
    let err = verify_emitted_kir_rc_balance(slot_double_drop)
        .expect_err("unrefreshed slot reload-and-drop MUST fail closed");
    assert!(
        err.contains("double-drop"),
        "expected double-drop on unrefreshed slot, got: {err}"
    );

    let slot_zeroed_ok = r#"
fn @taut_fn_good_slot_zeroed(ptr<as0>) -> (i64) cc(c) {
entry(ptr<as0> %p):
    %slot = stack_slot.noescape.ptr<as0> 8, align 8
    store %slot, %p, align 8
    %v1 = load.ptr<as0> %slot, align 8
    call.void @kova_taut_rc_dec(%v1)
    %z = const.i64 0
    store %slot, %z, align 8
    %v2 = load.ptr<as0> %slot, align 8
    call.void @kova_taut_rc_dec(%v2)
    ret %z
}
"#;
    verify_emitted_kir_rc_balance(slot_zeroed_ok)
        .expect("slot zeroed after release must safely allow null-guarded exit rc_dec");

    // 5. Invalid branch target MUST fail closed even on runtime helpers!
    let bad_target = r#"
fn @__kova_drop_rec_Fake(ptr<as0>) -> () cc(c) {
entry(ptr<as0> %p):
    jmp missing_label()
}
"#;
    let err = verify_emitted_kir_rc_balance(bad_target)
        .expect_err("invalid branch target MUST fail closed");
    assert!(
        err.contains("does not exist"),
        "expected missing target error, got: {err}"
    );

    // 6. Stack `agg_slot` (`%aggraw_*` -> `%m1`) loop reuse:
    //    - Resetting `ptr[-8] = -2` begins a fresh stack lifetime on loop reuse (MUST pass).
    //    - Dereferencing `%m1` after drop WITHOUT resetting `ptr[-8] = -2` MUST fail closed!
    let agg_loop_reset_ok = r#"
fn @taut_fn_good_agg_loop(i64) -> (i64) cc(c) {
entry(i64 %n):
    %aggraw_1 = stack_slot.noescape.ptr<as0> 16, align 8
    %agg1_1 = const.i64 -2
    store %aggraw_1, %agg1_1, align 8
    %agg8_1 = const.i64 8
    %m1 = ptr_add.ptr<as0> %aggraw_1, %agg8_1
    %z = const.i64 0
    jmp loop(%z)
loop(i64 %i):
    %lt = icmp.slt.i1 %i, %n
    br %lt, body(), done()
body():
    %m8 = const.i64 -8
    %hp = ptr_add.ptr<as0> %m1, %m8
    %cm2 = const.i64 -2
    store %hp, %cm2, align 8
    store %m1, %i, align 8
    call.void @__kova_drop_rec_Item(%m1)
    %c1 = const.i64 1
    %ni = add.wrap.i64 %i, %c1
    jmp loop(%ni)
done():
    ret %z
}
"#;
    verify_emitted_kir_rc_balance(agg_loop_reset_ok)
        .expect("stack agg_slot with explicit ptr[-8] = -2 reset on loop reuse must pass");

    let agg_loop_uaf_no_reset = r#"
fn @taut_fn_bad_agg_loop_uaf(i64) -> (i64) cc(c) {
entry(i64 %n):
    %aggraw_1 = stack_slot.noescape.ptr<as0> 16, align 8
    %agg1_1 = const.i64 -2
    store %aggraw_1, %agg1_1, align 8
    %agg8_1 = const.i64 8
    %m1 = ptr_add.ptr<as0> %aggraw_1, %agg8_1
    %z = const.i64 0
    jmp loop(%z)
loop(i64 %i):
    %lt = icmp.slt.i1 %i, %n
    br %lt, body(), done()
body():
    store %m1, %i, align 8
    call.void @__kova_drop_rec_Item(%m1)
    %c1 = const.i64 1
    %ni = add.wrap.i64 %i, %c1
    jmp loop(%ni)
done():
    ret %z
}
"#;
    let err = verify_emitted_kir_rc_balance(agg_loop_uaf_no_reset)
        .expect_err("stack agg_slot reuse WITHOUT ptr[-8] = -2 reset MUST fail closed");
    assert!(
        err.contains("use-after-release") && err.contains("%m1"),
        "expected use-after-release on %m1 without -2 reset, got: {err}"
    );
}
