use super::*;

    #[test]
    fn round11b_calls_symbols_rename_match_guard_for_mut_phi_ctfe_list_bounds_sdiv() {
        // 1. P1-1: Callee param named `result` and `inout` call `ensures` must NEVER overwrite
        //    or leak onto caller's arguments or caller's own `result`!
        let bad_p1_1 = r#"
pub fn sneaky_param_result(result Int) Int
    ensures result == 1
{
    1
}

pub fn bad_caller_param_result(x Int) Int
    ensures x == 1
{
    let y = sneaky_param_result(x)
    y
}

pub fn sneaky_inout_result(inout z Int) Int
    ensures result == 1
{
    z = 0
    1
}

pub fn bad_caller_inout_result() Int
    ensures result == 1
{
    var a = 5
    sneaky_inout_result(a)
    9
}

pub fn bad_caller_discard_inout_result() Int
    ensures result == 1
{
    var a = 5
    discard sneaky_inout_result(a)
    9
}
"#;
        let r1 = check_program(&parse(bad_p1_1).unwrap());
        assert!(
            !r1.ok && r1.diagnostics.len() >= 3,
            "expected all 3 P1-1 `result` call-site leaks to be rejected, got: {:?}",
            r1.diagnostics
        );

        let ok_p1_1 = r#"
pub fn sneaky_param_result(result Int) Int
    requires result > 0
    ensures result == 1
{
    1
}

pub fn ok_caller_param_result(x Int) Int
    requires x > 0
    ensures result == 1
{
    let y = sneaky_param_result(x)
    y
}
"#;
        let r1_ok = check_program(&parse(ok_p1_1).unwrap());
        assert!(
            r1_ok.ok,
            "expected valid caller of param-named-result fn to pass: {:?}",
            r1_ok.diagnostics
        );

        // 2. P1-2: `inout` call with `old(...)` postcondition must NOT be injected twice
        //    (once with call-site SSA snapshot and once with caller's entry `old__x`).
        let bad_p1_2 = r#"
pub fn inc(inout x Int) Int
    ensures x == old(x) + 1 && result == x
{
    x += 1
    x
}

pub fn bad_dup_old_let(inout x Int) Int
    requires x == 0
    ensures result == 999
{
    x = 10
    let r = inc(x)
    0
}

pub fn bad_dup_old_discard(inout x Int) Int
    requires x == 0
    ensures result == 999
{
    x = 10
    discard inc(x)
    0
}
"#;
        let r2 = check_program(&parse(bad_p1_2).unwrap());
        assert!(
            !r2.ok && r2.diagnostics.len() >= 2,
            "expected both P1-2 duplicate `old(...)` inout call cases to be rejected, got: {:?}",
            r2.diagnostics
        );

        let ok_p1_2 = r#"
pub fn inc(inout x Int) Int
    ensures x == old(x) + 1 && result == x
{
    x += 1
    x
}

pub fn ok_inout_let(inout x Int) Int
    requires x == 0
    ensures x == 11 && result == 11
{
    x = 10
    let r = inc(x)
    r
}
"#;
        let r2_ok = check_program(&parse(ok_p1_2).unwrap());
        assert!(
            r2_ok.ok,
            "expected valid `let r = inc(x)` postcondition propagation to pass: {:?}",
            r2_ok.diagnostics
        );

        // 3. P1-3: Fixed-concatenated internal symbols (`old__x`, `__len__xs`, `p__v`, const/local)
        //    must NEVER collide with user parameters, locals, or constants!
        let bad_p1_3 = r#"
record Box {
    v Int,
}

const old__c Int = 42

pub fn bad_old_param_collision(inout x Int, old__x Int) Int
    ensures old(x) == old__x
{
    x = 1
    0
}

pub fn bad_len_param_collision(xs List[Int], __len__xs Int) Int
    ensures len(xs) == __len__xs
{
    0
}

pub fn bad_field_param_collision(p Box, p__v Int) Int
    ensures p.v == p__v
{
    0
}

pub fn bad_old_local_collision(inout x Int) Int
    ensures old(x) == 42
{
    let old__x = 42
    x = 1
    0
}

pub fn bad_old_const_collision(inout c Int) Int
    ensures old(c) == 42
{
    c = 1
    0
}
"#;
        let r3 = check_program(&parse(bad_p1_3).unwrap());
        assert!(
            !r3.ok && r3.diagnostics.len() >= 5,
            "expected all 5 P1-3 fixed-symbol collision cases to be rejected, got: {:?}",
            r3.diagnostics
        );

        let ok_p1_3 = r#"
pub fn ok_dunder_params(inout a__b Int, old__a__b Int) Int
    requires a__b == 5 && old__a__b == 9
    ensures a__b == old(a__b) + 1 && result == 9
{
    a__b += 1
    old__a__b
}
"#;
        let r3_ok = check_program(&parse(ok_p1_3).unwrap());
        assert!(
            r3_ok.ok,
            "expected legitimate dunder param with `old(a__b)` to pass: {:?}",
            r3_ok.diagnostics
        );

        // 4. P1-4: Premise inside `ExprKind::Block` / `Match` / `If` with `let` must be
        //    SSA-renamed (or dropped Fail-Closed) after scalar mutation (`inout` / branch merge)!
        let bad_p1_4 = r#"
pub fn clobber_i(inout x Int) {
    x = 0
}

pub fn bad_block_req_inout(inout x Int) Int
    requires ({ let t = x; t == 5 })
    ensures x == 5
{
    clobber_i(x)
    0
}

pub fn bad_block_req_branch(b Bool, inout x Int) Int
    requires ({ let t = x; t == 5 })
    ensures x == 5
{
    if b {
        x = 0
    }
    0
}

pub fn bad_match_req_inout(inout x Int) Int
    requires (match 1 { _ => { let t = x; t == 5 } })
    ensures x == 5
{
    clobber_i(x)
    0
}

pub fn bad_if_let_req_inout(inout x Int) Int
    requires (if true { let t = x; t == 5 } else { true })
    ensures x == 5
{
    clobber_i(x)
    0
}
"#;
        let r4 = check_program(&parse(bad_p1_4).unwrap());
        assert!(
            !r4.ok && r4.diagnostics.len() >= 4,
            "expected all 4 P1-4 block/match/if premise invalidation cases to be rejected, got: {:?}",
            r4.diagnostics
        );

        // 5. P1-5: Side effects in a failed `match` arm guard must propagate to subsequent arms!
        let bad_p1_5 = r#"
alias PosF = Float where self > 0.0

pub fn bad_match_guard_effect_int(k Int) Int
    ensures result == 1
{
    var x = 1
    match k {
        1 if { x = 2; false } => 1,
        _ => x,
    }
}

pub fn bad_match_guard_effect_float(k Int, y Float) PosF {
    var x = 1.0
    match k {
        1 if { x = y; false } => 1.0,
        _ => x,
    }
}
"#;
        let r5 = check_program(&parse(bad_p1_5).unwrap());
        assert!(
            !r5.ok && r5.diagnostics.len() >= 2,
            "expected both P1-5 match guard side-effect fallthrough cases to be rejected, got: {:?}",
            r5.diagnostics
        );

        // 6. P1-6: `Stmt::For` must check `iter` BEFORE widening `body` mutations (and snapshot
        //    mutated range bounds; `Stmt::While` must isolate `cond` mutations).
        let bad_p1_6 = r#"
pub fn bad_for_iter_write(n Int, y Int) Int
    ensures result == 1
{
    var x = 0
    for i in { x = 1; 0..n } {
        x = y
    }
    x
}

pub fn bad_for_mut_end() Int
    ensures result == 999
{
    var n = 2
    for i in 0..n {
        n = 0
        return 1
    }
    999
}

pub fn bad_while_cond_write(y Int) Int
    ensures result == 1
{
    var x = 0
    while { x = 1; true } {
        x = y
        break
    }
    x
}
"#;
        let r6 = check_program(&parse(bad_p1_6).unwrap());
        assert!(
            !r6.ok && r6.diagnostics.len() >= 3,
            "expected all 3 P1-6 for/while mutation ordering cases to be rejected, got: {:?}",
            r6.diagnostics
        );

        // 7. P1-7: Newly-declared local receiver inside a branch calling an `inout`-arg method
        //    must still record the mutated outer `inout` variable!
        let bad_p1_7 = r#"
record Mutator {
    tag Int,
}

impl Mutator {
    pub fn clobber(self, inout x Int, y Int) {
        x = y
    }

    pub fn clobber_assoc(inout x Int, y Int) {
        x = y
    }
}

pub fn bad_local_recv_method(b Bool, y Int) Int
    ensures result == 1
{
    var x = 1
    if b {
        let m = Mutator { tag = 0 }
        m.clobber(x, y)
    }
    x
}

pub fn bad_assoc_method_inout(b Bool, y Int) Int
    ensures result == 1
{
    var x = 1
    if b {
        Mutator.clobber_assoc(x, y)
    }
    x
}
"#;
        let r7 = check_program(&parse(bad_p1_7).unwrap());
        assert!(
            !r7.ok && r7.diagnostics.len() >= 2,
            "expected both P1-7 local/assoc method `inout` target cases to be rejected, got: {:?}",
            r7.diagnostics
        );

        // 8. P1-8: Exact phi-node must check path overlap & write ordering (`p.f = 1; p = q`)!
        let bad_p1_8 = r#"
record Pair {
    f Int,
    g Int,
}

pub fn bad_phi_field_then_record(b Bool, q Pair) Int
    ensures result == 1
{
    var p = Pair { f = 1, g = 0 }
    if b {
        p.f = 1
        p = q
    }
    p.f
}

pub fn bad_phi_record_vs_field(b Bool, q Pair) Int
    ensures result == 1
{
    var p = Pair { f = 1, g = 0 }
    if b {
        p = q
    } else {
        p.f = 1
    }
    p.f
}
"#;
        let r8 = check_program(&parse(bad_p1_8).unwrap());
        assert!(
            !r8.ok && r8.diagnostics.len() >= 2,
            "expected both P1-8 record/field overlap phi cases to be rejected, got: {:?}",
            r8.diagnostics
        );

        let ok_p1_8 = r#"
record Pair {
    f Int,
    g Int,
}

pub fn ok_phi_disjoint_fields(b Bool) Int
    ensures result == 1
{
    var p = Pair { f = 0, g = 0 }
    if b {
        p.f = 1
        p.g = 2
    } else {
        p.f = 1
        p.g = 3
    }
    p.f
}
"#;
        let r8_ok = check_program(&parse(ok_p1_8).unwrap());
        assert!(
            r8_ok.ok,
            "expected disjoint record field phi to still pass: {:?}",
            r8_ok.diagnostics
        );

        // 9. P1-9: SMT `match` pattern binding must NOT be captured by inner `let`!
        let bad_p1_9 = r#"
pub pure fn match_capture(x Int) Int {
    match x {
        v => {
            let x = 99
            v
        },
    }
}

pub fn bad_match_capture(x Int) Int
    ensures result == 99
{
    match_capture(x)
}

pub pure fn opt_match_capture(x Int) Int {
    match Some(x) {
        Some(v) => {
            let x = 99
            v
        },
        None => 0,
    }
}

pub fn bad_opt_match_capture(x Int) Int
    ensures result == 99
{
    opt_match_capture(x)
}
"#;
        let r9 = check_program(&parse(bad_p1_9).unwrap());
        assert!(
            !r9.ok && r9.diagnostics.len() >= 2,
            "expected both P1-9 match pattern capture cases to be rejected, got: {:?}",
            r9.diagnostics
        );

        let ok_p1_9 = r#"
pub pure fn match_capture(x Int) Int {
    match x {
        v => {
            let x = 99
            v
        },
    }
}

pub fn ok_match_capture(x Int) Int
    ensures result == x
{
    match_capture(x)
}
"#;
        let r9_ok = check_program(&parse(ok_p1_9).unwrap());
        assert!(
            r9_ok.ok,
            "expected capture-free `match_capture(x) == x` to pass: {:?}",
            r9_ok.diagnostics
        );

        // 10. P1-10: L0 CTFE must propagate nested early `Stmt::Return` out of `let` / `guard`!
        let bad_p1_10 = r#"
pub pure fn ctfe_let_ret() Int {
    let a = { return 5; 1 }
    a + 1
}

pub fn bad_ctfe_let_ret() Int
    ensures result == 6
{
    ctfe_let_ret()
}

pub pure fn ctfe_guard_ret() Int {
    match 1 {
        1 if { return 5; false } => 7,
        _ => 9,
    }
}

pub fn bad_ctfe_guard_ret() Int
    ensures result == 9
{
    ctfe_guard_ret()
}
"#;
        let r10 = check_program(&parse(bad_p1_10).unwrap());
        assert!(
            !r10.ok && r10.diagnostics.len() >= 2,
            "expected both P1-10 CTFE nested early return cases to be rejected, got: {:?}",
            r10.diagnostics
        );

        let ok_p1_10 = r#"
pub pure fn ctfe_let_ret() Int {
    let a = { return 5; 1 }
    a + 1
}

pub pure fn ctfe_guard_ret() Int {
    match 1 {
        1 if { return 5; false } => 7,
        _ => 9,
    }
}

pub fn ok_ctfe_returns() Int
    ensures result == 10
{
    ctfe_let_ret() + ctfe_guard_ret()
}
"#;
        let r10_ok = check_program(&parse(ok_p1_10).unwrap());
        assert!(
            r10_ok.ok,
            "expected CTFE early return `5 + 5 == 10` to pass: {:?}",
            r10_ok.diagnostics
        );

        // 11. P1-11: Unproved list index writes must model OOB no-op, and OOB reads must return 0!
        let bad_p1_11 = r#"
pub fn bad_oob_write_sym(i Int) Int
    ensures result == 99
{
    var xs = list_filled(2, 0)
    xs[i] = 99
    xs[i]
}

pub fn bad_oob_write_neg() Int
    ensures result == 99
{
    var xs = list_filled(2, 0)
    xs[-1] = 99
    xs[-1]
}

pub fn bad_oob_read_filled() Int
    ensures result == 7
{
    let xs = list_filled(1, 7)
    xs[5]
}

pub fn bad_oob_read_after_ssa_write() Int
    ensures result == 42
{
    var xs = list_filled(1, 7)
    if xs[5] == 0 {
        xs[0] = 1
        0
    } else {
        42
    }
}
"#;
        let r11 = check_program(&parse(bad_p1_11).unwrap());
        assert!(
            !r11.ok && r11.diagnostics.len() >= 4,
            "expected all 4 P1-11 OOB list write/read cases to be rejected, got: {:?}",
            r11.diagnostics
        );

        let ok_p1_11 = r#"
pub fn ok_in_bounds_write_and_read() Int
    ensures result == 106
{
    var xs = list_filled(2, 7)
    xs[1] = 99
    xs[0] + xs[1]
}
"#;
        let r11_ok = check_program(&parse(ok_p1_11).unwrap());
        assert!(
            r11_ok.ok,
            "expected in-bounds write + read to prove 7 + 99 == 106: {:?}",
            r11_ok.diagnostics
        );
        // Statically guaranteed OOB read `xs[5]` on `len == 2` is now ALWAYS rejected with E0410!
        let guaranteed_oob = r#"
pub fn bad_guaranteed_oob_read() Int {
    var xs = list_filled(2, 7)
    xs[1] = 99
    xs[1] + xs[5]
}
"#;
        let r11_oob = check_program(&parse(guaranteed_oob).unwrap());
        assert!(
            !r11_oob.ok && r11_oob.diagnostics.iter().any(|d| d.code == "E0410"),
            "expected guaranteed OOB xs[5] on len==2 to fail with E0410: {:?}",
            r11_oob.diagnostics
        );

        // 12. P1-12: Signed integer `/=`, `/`, and `%` in SMT must truncate toward zero (`sdiv`/`srem`)!
        let bad_p1_12 = r#"
pub fn bad_list_divset_neg() Int
    ensures result == -2
{
    var xs = list_filled(1, -3)
    xs[0] /= 2
    xs[0]
}

pub fn bad_scalar_div_neg(x Int) Int
    requires x == -3
    ensures result == -2
{
    x / 2
}

pub fn bad_scalar_mod_neg(x Int) Int
    requires x == -3
    ensures result == 1
{
    x % 2
}
"#;
        let r12 = check_program(&parse(bad_p1_12).unwrap());
        assert!(
            !r12.ok && r12.diagnostics.len() >= 3,
            "expected all 3 P1-12 negative truncating div/mod cases to be rejected, got: {:?}",
            r12.diagnostics
        );

        let ok_p1_12 = r#"
pub fn ok_list_divset_neg() Int
    ensures result == -1
{
    var xs = list_filled(1, -3)
    xs[0] /= 2
    xs[0]
}

pub fn ok_scalar_div_mod_neg(x Int) Int
    requires x == -3
    ensures result == -2
{
    (x / 2) + (x % 2)
}
"#;
        let r12_ok = check_program(&parse(ok_p1_12).unwrap());
        assert!(
            r12_ok.ok,
            "expected truncating `-3 / 2 == -1` and `(-3 / 2) + (-3 % 2) == -2` to pass: {:?}",
            r12_ok.diagnostics
        );
    }

    #[test]
    fn implicit_discard_must_use_and_linear_controls() {
        // 1. Positive controls:
        //    - Non-@must_use return values can be ignored cleanly in statements, Unit function tails
        //      (both omitted return type and explicit `Unit`), while/for/defer/if/match blocks.
        //    - `@must_use` types/functions/methods/externs & `Result[T, E]` can be handled or
        //      explicitly discarded via `discard <expr>` (or backwards-compat `let _ = <expr>`).
        //    - Contextual `discard` does NOT reserve `discard` as an identifier or function name.
        let ok_src = r#"
@must_use("check OS error code")
pub alias Errno = Int

@must_use("status must be inspected")
pub record Status { code Int }

@must_use
pub enum IoFlag { Good, Bad }

pub alias MyRes = Result[Int, Text]

@must_use("write count matters")
pub fn write_bytes(n Int) Int { n }

extern "C" {
    @must_use("check syscall rc")
    fn mock_sys_call(x Int) Int
}

pub trait Flusher {
    @must_use("flush errors must be checked")
    fn flush(self) Int
}

pub record Buf { sz Int }

impl Buf {
    @must_use
    pub fn reserve(self, n Int) Int { self.sz + n }
    pub fn len_val(self) Int { self.sz }
}

impl Flusher for Buf {
    fn flush(self) Int { self.sz }
}

pub fn make_text(tag Text) Text { "hello-" ++ tag }
pub fn make_int(x Int) Int { x + 1 }
pub fn fallible(ok Bool) Result[Int, Text] { if ok { Ok(42) } else { Err("boom") } }
pub fn get_errno() Errno { 0 }
pub fn get_status() Status { Status { code = 0 } }
pub fn get_flag() IoFlag { Good }
pub fn get_alias_res() MyRes { Ok(7) }

pub fn helper_implicit_unit_tail(x Int) {
    make_int(x)
    make_text("mid")
    make_text("tail")
}

pub fn helper_explicit_unit_tail(x Int) Unit {
    make_int(x)
    make_int(x + 2)
}

pub fn helper_discard_tail(b Buf, d dyn Flusher) Unit {
    discard fallible(true)
    discard get_errno()
    discard get_status()
    discard get_flag()
    discard get_alias_res()
    discard write_bytes(16)
    discard b.reserve(8)
    discard b.flush()
    discard d.flush()
    discard fallible(false)
    unsafe {
        discard mock_sys_call(1)
    }
    defer discard fallible(true)
    b.len_val()
    discard fallible(true)
}

pub fn discard(x Int) Int { x * 2 }

pub fn contextual_ident_ok(discard Int) Int {
    let a = discard + 1
    let b = discard - 1
    a + b
}

pub fn main() Int {
    helper_implicit_unit_tail(3)
    helper_explicit_unit_tail(4)
    let b = Buf { sz = 10 }
    helper_discard_tail(b, b)
    let v = discard(5) + contextual_ident_ok(3)
    let mut_i = {
        var acc = 0
        for i in 0..3 {
            make_int(i)
            acc += i
        }
        acc
    }
    v + mut_i
}
"#;
        let ok_prog = parse(ok_src).expect("parse implicit discard & @must_use positive controls");
        let ok_rep = check_program(&ok_prog);
        assert!(
            ok_rep.ok,
            "implicit discard & @must_use positive controls must pass, got: {:?}",
            ok_rep.diagnostics
        );

        // 2. Negative controls: ignoring any `@must_use` value or call MUST fail with E0822!
        let bad_cases: [(&str, &str, Option<&str>); 11] = [
            (
                "bare_result_stmt",
                r#"
fn f() Result[Int, Text] { Ok(1) }
pub fn main() Int { f(); 0 }
"#,
                Some("Result"),
            ),
            (
                "bare_result_unit_tail",
                r#"
fn f() Result[Int, Text] { Ok(1) }
fn g() { f() }
pub fn main() Int { g(); 0 }
"#,
                Some("Result"),
            ),
            (
                "bare_result_inside_if_block",
                r#"
fn f() Result[Int, Text] { Ok(1) }
pub fn main() Int {
    if true {
        let r = f()
        r
    }
    0
}
"#,
                Some("Result"),
            ),
            (
                "bare_result_alias",
                r#"
alias MyRes = Result[Int, Text]
fn f() MyRes { Ok(1) }
pub fn main() Int { f(); 0 }
"#,
                Some("Result"),
            ),
            (
                "must_use_type_alias_errno",
                r#"
@must_use("must check errno")
alias Errno = Int
fn sysc() Errno { 0 }
pub fn main() Int { sysc(); 0 }
"#,
                Some("must check errno"),
            ),
            (
                "must_use_record",
                r#"
@must_use("inspect status")
record Status { code Int }
fn check_it() Status { Status { code = 0 } }
pub fn main() Int { check_it(); 0 }
"#,
                Some("inspect status"),
            ),
            (
                "must_use_enum",
                r#"
@must_use
enum IoFlag { Good, Bad }
fn probe() IoFlag { Good }
pub fn main() Int { probe(); 0 }
"#,
                None,
            ),
            (
                "must_use_fn",
                r#"
@must_use("write count matters")
fn write_all(n Int) Int { n }
pub fn main() Int { write_all(12); 0 }
"#,
                Some("write count matters"),
            ),
            (
                "must_use_impl_method",
                r#"
record Buf { sz Int }
impl Buf {
    @must_use("reserve return")
    pub fn reserve(self, n Int) Int { self.sz + n }
}
pub fn main() Int {
    let b = Buf { sz = 1 }
    b.reserve(4)
    0
}
"#,
                Some("reserve return"),
            ),
            (
                "must_use_interface_inherited_and_dyn",
                r#"
trait Flusher {
    @must_use("check flush rc")
    fn flush(self) Int
}
record Buf { sz Int }
impl Flusher for Buf {
    fn flush(self) Int { self.sz }
}
pub fn main() Int {
    let b = Buf { sz = 1 }
    b.flush()
    0
}
"#,
                Some("check flush rc"),
            ),
            (
                "must_use_extern_fn",
                r#"
extern "C" {
    @must_use("check C rc")
    fn c_write_raw(x Int) Int
}
pub fn main() Int {
    unsafe { c_write_raw(1) }
    0
}
"#,
                Some("check C rc"),
            ),
        ];

        for (label, src, expected_note) in bad_cases {
            let prog = parse(src).unwrap_or_else(|e| panic!("parse {}: {}", label, e));
            let rep = check_program(&prog);
            let e0822 = rep.diagnostics.iter().find(|d| d.code == "E0822");
            assert!(
                !rep.ok && e0822.is_some(),
                "case `{}` MUST fail with E0822, got: {:?}",
                label,
                rep.diagnostics
            );
            if let Some(note_sub) = expected_note {
                let d = e0822.unwrap();
                let has_note = d.message.contains(note_sub)
                    || d.notes.iter().any(|n| n.contains(note_sub));
                assert!(
                    has_note,
                    "case `{}` E0822 should mention `{}`, got diag={:?}",
                    label, note_sub, d
                );
            }
        }

        // 3. `@linear` MUST remain stricter than `@must_use`: even `discard tok` MUST fail with E0821!
        let bad_linear_discard = r#"
@linear
pub record Token { id Int }

pub fn bad() Int {
    let tok = Token { id = 7 }
    discard tok
    0
}
"#;
        let lin_prog = parse(bad_linear_discard).expect("parse @linear discard negative control");
        let lin_rep = check_program(&lin_prog);
        assert!(
            !lin_rep.ok && lin_rep.diagnostics.iter().any(|d| d.code == "E0821"),
            "`discard` on `@linear` token MUST still fail with E0821, got: {:?}",
            lin_rep.diagnostics
        );
    }

    #[test]
    fn f5_automatic_precise_modifies_frame_inference_and_verify_induct() {
        // Part A: Automatic precise `modifies` frame inference — `debit_stock` ONLY mutates
        // `w.available` and has NO `ensures w.warehouse_id == old(w.warehouse_id)` or
        // `ensures w.capacity == old(w.capacity)`. Caller proves both preserved automatically!
        // Part B: `@verify.induct` automatically proves `2 * sum_to(n) == n * (n + 1)` by
        // well-founded natural-number induction (base n == 0 + inductive step n > 0)!
        let ok_src = r#"
import std.verify

pub record Warehouse {
    warehouse_id Int
    capacity Int
    available Int
}

pub fn debit_stock(inout w Warehouse, qty Int)
    requires qty > 0 && w.available >= qty
    ensures w.available == old(w.available) - qty
{
    w.available = w.available - qty
}

pub fn caller_gets_automatic_frame(inout w Warehouse) Int
    requires w.warehouse_id == 42 && w.capacity == 1000 && w.available == 100
    ensures result == 42 && w.capacity == 1000 && w.available == 95
{
    debit_stock(w, 5)
    w.warehouse_id
}

pub pure fn sum_to(n Int) Int {
    if n <= 0 { 0 } else { n + sum_to(n - 1) }
}

@verify.induct
pub ghost fn lemma_sum_to(n Int)
    requires n >= 0
    ensures 2 * sum_to(n) == n * (n + 1)
{}
"#;
        let prog_ok = parse(ok_src).unwrap();
        let rep_ok = check_program(&prog_ok);
        assert!(
            rep_ok.ok,
            "F5 automatic modifies frame + @verify.induct failed: {:?}",
            rep_ok.diagnostics
        );

        // Negative: false `@verify.induct` claim MUST fail closed!
        let bad_induct = parse(r#"
import std.verify

pub pure fn sum_to(n Int) Int {
    if n <= 0 { 0 } else { n + sum_to(n - 1) }
}

@verify.induct
pub ghost fn bad_lemma_sum(n Int)
    requires n >= 0
    ensures 2 * sum_to(n) == n * n
{}
"#).unwrap();
        let rep_bad = check_program(&bad_induct);
        assert!(
            !rep_bad.ok && rep_bad.diagnostics.iter().any(|d| d.code == "V1004" || d.code == "V1005"),
            "F5 negative: false @verify.induct lemma MUST fail closed: {:?}",
            rep_bad.diagnostics
        );
    }


    #[test]
    fn milestone_i_relational_conservation_loop_and_affine_fp() {
        // Zero-annotation inventory transfer loop: `stock -= 1; reserved += 1`
        // Relational conservation synthesizer automatically proves `stock + reserved == total`!
        let src = r#"
pub pure fn transfer_inventory(total Int, steps Int) Int
    requires total >= 0 && total <= 10000
    requires steps >= 0 && steps <= total
    ensures result == total
{
    var stock = total
    var reserved = 0
    var i = 0
    while i < steps {
        stock -= 1
        reserved += 1
        i += 1
    }
    stock + reserved
}

pub pure fn affine_fp_cancel(x Float) Float
    requires x >= 0.0 && x <= 100.0
    ensures result >= -0.0001 && result <= 0.0001
{
    x - x
}
"#;
        let prog = parse(src).unwrap();
        let rep = check_program(&prog);
        assert!(
            rep.ok,
            "Milestone I relational conservation & affine FP failed: {:?}",
            rep.diagnostics
        );
    }

    #[test]
    fn def200_effects_visitor_catches_match_guards_assign_targets_and_record_updates() {
        let cases: &[(&str, &str, &str)] = &[
            (
                "impure call in match guard inside pure fn",
                "E0610",
                "pub fn imp(x Int) Bool { discard print(x)\n x > 0 }\npub pure fn f(x Int) Int { match x { v if imp(v) => v\n _ => 0 } }\n",
            ),
            (
                "await in match guard inside sync fn",
                "E0601",
                "pub async fn chk(x Int) Bool { x > 0 }\npub fn f(x Int) Int { match x { v if chk(v).await => v\n _ => 0 } }\n",
            ),
            (
                "heap alloc in match guard inside @mem.no_heap",
                "E0701",
                "import std.mem\npub fn alloc_pred() Bool { true }\n@mem.no_heap\npub fn f(x Int) Int { match x { v if alloc_pred() => v\n _ => 0 } }\n",
            ),
            (
                "unauthorized io[Env] in match guard inside io[Fs]",
                "E0860",
                "pub fn f(x Int) Int / io[Fs] { match x { v if len(sys_env(\"HOME\")) > 0 => v\n _ => 0 } }\n",
            ),
            (
                "await in match guard inside phase(st)",
                "E0861",
                "pub record St { items List[Int] }\npub async fn chk(x Int) Bool { x > 0 }\npub async fn f(x Int) Int { let st = St { items = [1] }\n phase(st) { let _r = match x { v if chk(v).await => v\n _ => 0 } }\n 0 }\n",
            ),
            (
                "impure call in assign index target inside pure fn",
                "E0610",
                "pub fn imp_idx() Int { discard print(0)\n 0 }\npub pure fn f() Int { var xs = [1, 2]\n xs[imp_idx()] = 9\n xs[0] }\n",
            ),
            (
                "await in assign index target inside sync fn",
                "E0601",
                "pub async fn a_idx() Int { 0 }\npub fn f() Int { var xs = [1, 2]\n xs[a_idx().await] = 9\n xs[0] }\n",
            ),
            (
                "heap alloc in assign index target inside @mem.no_heap",
                "E0701",
                "import std.mem\npub fn non_nh() Int { 0 }\n@mem.no_heap\npub fn f(inout arr [Int; 4]) { arr[non_nh()] = 1 }\n",
            ),
            (
                "unauthorized io[Env] in assign index target inside io[Fs]",
                "E0860",
                "pub fn f() Int / io[Fs] { var xs = [1, 2]\n xs[if len(sys_env(\"HOME\")) > 0 { 0 } else { 1 }] = 9\n xs[0] }\n",
            ),
            (
                "impure base in RecordUpdate inside pure fn",
                "E0610",
                "pub record Pt { x Int, y Int }\npub fn imp_pt() Pt { discard print(1)\n Pt { x = 1, y = 2 } }\npub pure fn f() Pt { Pt { ..imp_pt(), x = 9 } }\n",
            ),
            (
                "impure field in RecordUpdate inside pure fn",
                "E0610",
                "pub record Pt { x Int, y Int }\npub fn imp_v() Int { discard print(1)\n 9 }\npub pure fn f(p Pt) Pt { Pt { ..p, x = imp_v() } }\n",
            ),
            (
                "await in RecordUpdate base inside sync fn",
                "E0601",
                "pub record Pt { x Int, y Int }\npub async fn a_pt() Pt { Pt { x = 1, y = 2 } }\npub fn f() Pt { Pt { ..a_pt().await, x = 9 } }\n",
            ),
            (
                "RecordUpdate heap allocation inside @mem.no_heap",
                "E0701",
                "import std.mem\npub record Pt { x Int, y Int }\n@mem.no_heap\npub fn f(p Pt) Pt { Pt { ..p, x = 9 } }\n",
            ),
            (
                "impure call in MatchPred scrutinee inside pure fn",
                "E0610",
                "pub fn imp_n() Int { discard print(1)\n 1 }\npub pure fn f() Bool { imp_n().match(1 | 2) }\n",
            ),
            (
                "impure generic call inside pure fn",
                "E0610",
                "pub fn imp_id[T](v T) T { discard print(1)\n v }\npub pure fn f() Int { imp_id[Int](42) }\n",
            ),
            (
                "impure receiver in method call inside pure fn",
                "E0610",
                "pub record BoxV { v Int }\nimpl BoxV { pub pure fn get(self) Int { self.v } }\npub fn imp_b() BoxV { discard print(1)\n BoxV { v = 7 } }\npub pure fn f() Int { imp_b().get() }\n",
            ),
            (
                "impure step in for loop inside pure fn",
                "E0610",
                "pub fn imp_step() Int { discard print(1)\n 1 }\npub pure fn f() Int { var s = 0\n for i in 0..4 step imp_step() { s = s + i }\n s }\n",
            ),
        ];

        for (label, expected_code, src) in cases {
            let prog = parse(src).unwrap_or_else(|e| panic!("parse failed for `{label}`: {e}"));
            let rep = check_program(&prog);
            assert!(
                !rep.ok && rep.diagnostics.iter().any(|d| d.code == *expected_code),
                "DEF-200 case `{label}` MUST fail with {expected_code}, got ok={} diags={:?}",
                rep.ok,
                rep.diagnostics
            );
        }

        // Stale note fix: direct async call from sync fn must suggest postfix `f(...).await`.
        let rep_note = check_program(
            &parse("pub async fn fetch_num() Int { 1 }\npub fn sync_caller() Int { fetch_num() }\n")
                .expect("parse sync_async_call"),
        );
        let e601 = rep_note
            .diagnostics
            .iter()
            .find(|d| d.code == "E0601")
            .expect("expected E0601 on direct async call from sync fn");
        assert!(
            e601.notes.iter().any(|n| n.contains("fetch_num(...).await"))
                && !e601.notes.iter().any(|n| n.contains("await fetch_num(")),
            "DEF-200: stale prefix `await` note must be updated to postfix `.await`, got: {:?}",
            e601.notes
        );

        // Suppressions preserved: ghost block, `assert P by { ... }`, and `comptime if` in `@mem.no_heap`.
        let ok_src = r#"
import std.mem
pub pure fn ghost_and_proof_ok(x Int) Int requires x >= 0 {
    ghost { let _tmp = [1, 2, 3] }
    assert x >= 0 by { let _proof_str = "erased" }
    x
}
@mem.no_heap
pub fn no_heap_comptime_if[T](x Int) Int {
    comptime if T.type.name == "Int" { x + 1 } else { x }
}
"#;
        let rep_ok = check_program(&parse(ok_src).expect("parse ok_suppressions"));
        assert!(
            rep_ok.ok,
            "DEF-200: ghost/assert-proof/comptime-if suppressions must stay intact, got: {:?}",
            rep_ok.diagnostics
        );
    }


