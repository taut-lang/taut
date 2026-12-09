use super::*;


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
    fn milestone_k1_layer3_proof_tactics_and_import_isolation() {
        // 1. Positive: `import std.proof` + `proof fn` with induction + rewrite + refl
        let ok_src = r#"
import std.proof

pub proof fn nat_add_zero(n Int)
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
"#;
        let prog_ok = parse(ok_src).expect("parse layer-3 proof fn");
        let rep_ok = check_program(&prog_ok);
        assert!(
            rep_ok.ok,
            "Layer-3 proof fn should pass dep-kernel LCF check: {:?}",
            rep_ok.diagnostics
        );
        assert!(
            rep_ok
                .proofs
                .iter()
                .any(|p| p.obligation.contains("dep-kernel LCF proof `nat_add_zero`")),
            "expected dep-kernel proof record"
        );

        // 2. Negative: using `proof fn` / `proof { ... }` WITHOUT `import std.proof` MUST fail with E0750!
        let no_imp = r#"
pub proof fn bad_unimported(n Int)
    ensures n + 0 == n
{
    proof {
        intro n
        omega
    }
}
"#;
        let prog_no_imp = parse(no_imp).expect("parse");
        let rep_no_imp = check_program(&prog_no_imp);
        assert!(
            !rep_no_imp.ok && rep_no_imp.diagnostics.iter().any(|d| d.code == "E0750"),
            "Layer-3 syntax without `import std.proof` MUST fail closed with E0750: {:?}",
            rep_no_imp.diagnostics
        );

        // 3. Negative: incomplete `proof { intro n }` MUST fail with E0751 and open goal!
        let incomplete = r#"
import std.proof

pub proof fn unfinished(n Int)
    ensures n + 0 == n
{
    proof {
        intro n
    }
}
"#;
        let prog_inc = parse(incomplete).expect("parse");
        let rep_inc = check_program(&prog_inc);
        assert!(
            !rep_inc.ok && rep_inc.diagnostics.iter().any(|d| d.code == "E0751"),
            "incomplete proof script MUST fail with E0751: {:?}",
            rep_inc.diagnostics
        );
    }


    #[test]
    fn milestone_k2_iris_sep_logic_pcm_invariants_and_prophecy() {
        let prelude = r#"
ghost fn new_prophecy() Int { 0 }
ghost fn resolve_prophecy(p Int, v Int) {}
ghost fn open_inv(name Text) {}
ghost fn close_inv(name Text) {}
ghost fn pcm_auth_new(name Text, init Int) {}
ghost fn pcm_auth_fpu_add(name Text, delta Int) {}
"#;
        let ok_src = format!(
            r#"{}
pub fn atomic_inc(x Int) Int {{
    ghost {{
        let p = new_prophecy()
        pcm_auth_new("ctr", 0)
        open_inv("ctr_inv")
        pcm_auth_fpu_add("ctr", 1)
        resolve_prophecy(p, 1)
        close_inv("ctr_inv")
    }}
    x + 1
}}
"#,
            prelude
        );
        let rep_ok = check_program(&parse(&ok_src).expect("parse"));
        assert!(rep_ok.ok, "valid Iris PCM+Invariant+Prophecy failed: {:?}", rep_ok.diagnostics);
        assert!(
            rep_ok
                .proofs
                .iter()
                .any(|p| p.obligation.contains("Iris separation-logic")),
            "expected Iris separation-logic proof record"
        );

        let bad_reent = format!(
            r#"{}
pub fn bad_reentrant(x Int) Int {{
    ghost {{
        open_inv("ctr_inv")
        open_inv("ctr_inv")
        close_inv("ctr_inv")
    }}
    x
}}
"#,
            prelude
        );
        let rep_bad = check_program(&parse(&bad_reent).expect("parse"));
        assert!(
            !rep_bad.ok && rep_bad.diagnostics.iter().any(|d| d.code == "E0755"),
            "re-entrant open_inv MUST fail with E0755: {:?}",
            rep_bad.diagnostics
        );
    }


    #[test]
    fn milestone_m1_automatic_ergonomics_purity_mutate_induction_and_assert_block() {
        // 1. Auto private purity + auto-mutate on `inout self` + auto-induction (zero @verify.induct)
        //    + scoped `assert { ...; P }` forward proof + auto-ghost `by { ... }` shorthand!
        let ok_src = r#"
import std.proof

// Private helper: NO `pure` keyword needed — automatically inferred pure!
fn clamp_non_neg(x Int) Int {
    if x < 0 { 0 } else { x }
}

pub pure fn doubled_non_neg(x Int) Int
    ensures result >= 0
{
    clamp_non_neg(x) + clamp_non_neg(x)
}

pub record Inventory {
    avail Int
    reserved Int
    shipped Int
    total Int
} where avail >= 0 && reserved >= 0 && shipped >= 0 &&
    avail + reserved + shipped == total

impl Inventory {
    // NO `mutate self { ... }` boilerplate needed on `inout self` method!
    pub fn reserve(inout self, qty Int)
        requires qty > 0 && qty <= self.avail
        ensures self.reserved == old(self.reserved) + qty
    {
        self.avail -= qty
        self.reserved += qty
    }
}

// Well-founded recursive pure fn + automatic induction fallback (NO `@verify.induct` needed!)
pub pure fn tri_sum(n Int) Int {
    if n <= 0 { 0 } else { n + tri_sum(n - 1) }
}

pub fn tri_sum_non_neg(n Int) Int
    requires n >= 0
    ensures tri_sum(n) >= 0
{
    0
}

// Scoped forward proof block `assert { ...; P }` (zero `by` needed!)
pub fn discount_checkout(price Int, rate Int) Int
    requires price >= 0 && price <= 10000
    requires rate >= 0 && rate <= 100
    ensures result >= 0 && result <= price
{
    let final_price = price * (100 - rate) / 100
    assert {
        let keep = 100 - rate
        assert keep >= 0 && keep <= 100
        assert price * keep <= price * 100
        final_price <= price
    }
    final_price
}

// Auto-ghost theorem with `by { ... }` shorthand (NO `proof fn` or `ghost fn` needed!)
pub fn add_zero_shorthand(n Int)
    ensures n + 0 == n
{
    by {
        intro n
        induction n
        refl
        rewrite ih
        refl
    }
}
"#;
        let prog_ok = parse(ok_src).expect("parse M1 ergonomics program");
        let rep_ok = check_program(&prog_ok);
        assert!(
            rep_ok.ok,
            "M1 ergonomics positive program should verify cleanly: {:?}",
            rep_ok.diagnostics
        );
        assert!(
            rep_ok
                .mir
                .hir
                .ghost_plan
                .as_ref()
                .is_some_and(|gp| gp.erased_spec_fns.contains("add_zero_shorthand")),
            "auto-ghost `by {{ ... }}` fn must be in erased_spec_fns"
        );

        // 2. Negative: private impure helper is NOT inferred pure -> E0610
        let bad_pure = r#"
fn impure_helper() Text {
    sys_cwd()
}
pub pure fn caller() Text {
    impure_helper()
}
"#;
        let rep_bp = check_program(&parse(bad_pure).expect("parse"));
        assert!(
            !rep_bp.ok && rep_bp.diagnostics.iter().any(|d| d.code == "E0610"),
            "impure private helper must NOT be inferred pure: {:?}",
            rep_bp.diagnostics
        );

        // 3. Negative: buggy `inout self` auto-mutate method violating `where` conservation -> E0421!
        let bad_inv = r#"
pub record Inventory {
    avail Int
    reserved Int
    total Int
} where avail >= 0 && reserved >= 0 && avail + reserved == total

impl Inventory {
    pub fn leak_stock(inout self, qty Int)
        requires qty > 0 && qty <= self.avail
    {
        self.avail -= qty
    }
}
"#;
        let rep_bi = check_program(&parse(bad_inv).expect("parse"));
        assert!(
            !rep_bi.ok && rep_bi.diagnostics.iter().any(|d| d.code == "E0421"),
            "buggy inout self auto-mutate MUST fail closed with E0421: {:?}",
            rep_bi.diagnostics
        );

        // 4. Negative: buggy early-return inside `inout self` auto-mutate -> E0421!
        let bad_early = r#"
pub record Inventory {
    avail Int
    reserved Int
    total Int
} where avail >= 0 && reserved >= 0 && avail + reserved == total

impl Inventory {
    pub fn early_leak(inout self, qty Int, bail Bool)
        requires qty > 0 && qty <= self.avail
    {
        self.avail -= qty
        if bail {
            return
        }
        self.reserved += qty
    }
}
"#;
        let rep_be = check_program(&parse(bad_early).expect("parse"));
        assert!(
            !rep_be.ok && rep_be.diagnostics.iter().any(|d| d.code == "E0421"),
            "early return breaking auto-mutate invariant MUST fail closed with E0421: {:?}",
            rep_be.diagnostics
        );

        // 5. Negative: mutating outer runtime var inside `assert { ... }` -> E0702, false tail -> E0434
        let bad_assert = r#"
pub fn bad_scoped_assert(x Int) Int {
    var r = x
    assert {
        r = 0
        x > x
    }
    r
}
"#;
        let rep_ba = check_program(&parse(bad_assert).expect("parse"));
        assert!(
            !rep_ba.ok
                && rep_ba.diagnostics.iter().any(|d| d.code == "E0702")
                && rep_ba.diagnostics.iter().any(|d| d.code == "E0434"),
            "mutating outer runtime var & false tail in `assert {{ ... }}` MUST fail with E0702+E0434: {:?}",
            rep_ba.diagnostics
        );
    }


    #[test]
    fn milestone_m2_linear_tx_failed_tx_enum_tuple_and_try_safety() {
        let base_types = r#"
pub enum DbErr {
    ConnectFailed
    SqlError(Int)
}

pub record Db {
    id Int
}

pub linear record Tx {
    conn_id Int
}

pub linear record FailedTx {
    conn_id Int
}

pub enum TxStep {
    Continue(Tx)
    Failed(FailedTx, DbErr)
}

impl Db {
    pub fn begin(inout self) Result[Tx, DbErr] {
        Ok(Tx { conn_id = self.id })
    }
}

impl Tx {
    pub fn exec(self, code Int) TxStep {
        if code == 0 {
            TxStep.Failed(FailedTx { conn_id = self.conn_id }, DbErr.SqlError(code))
        } else {
            TxStep.Continue(self)
        }
    }

    pub fn commit(self) Result[Int, DbErr] {
        Ok(self.conn_id)
    }

    pub fn rollback(self) {}
}

impl FailedTx {
    pub fn rollback(self) {}
}

pub fn fallible_check(x Int) Result[Int, DbErr] {
    if x < 0 { Err(DbErr.ConnectFailed) } else { Ok(x) }
}
"#;

        // 1. Positive: valid begin -> exec -> match Continue/Failed(ft.rollback()) -> commit
        let ok_src = format!(
            r#"{}
pub fn transfer_ok(inout db Db, code Int) Result[Int, DbErr] {{
    let tx = db.begin()?
    let tx2 = match tx.exec(code) {{
        TxStep.Continue(next_tx) => next_tx
        TxStep.Failed(ft, err) => {{
            ft.rollback()
            return Err(err)
        }}
    }}
    tx2.commit()
}}
"#,
            base_types
        );
        let rep_ok = check_program(&parse(&ok_src).expect("parse tx ok"));
        assert!(
            rep_ok.ok,
            "Valid Tx/FailedTx typestate workflow should pass cleanly: {:?}",
            rep_ok.diagnostics
        );

        // 2. Negative A: swallow error WITHOUT returning AND WITHOUT calling ft.rollback() -> E0821
        let bad_swallow = format!(
            r#"{}
pub fn transfer_swallow(inout db Db, code Int) Result[Int, DbErr] {{
    let tx = db.begin()?
    match tx.exec(code) {{
        TxStep.Continue(next_tx) => {{
            return next_tx.commit()
        }}
        TxStep.Failed(ft, _err) => {{
            // Forgot ft.rollback() AND did not return!
        }}
    }}
    Ok(0)
}}
"#,
            base_types
        );
        let rep_swallow = check_program(&parse(&bad_swallow).expect("parse swallow"));
        assert!(
            !rep_swallow.ok && rep_swallow.diagnostics.iter().any(|d| d.code == "E0821"),
            "Swallowing TxStep.Failed without ft.rollback() MUST emit E0821: {:?}",
            rep_swallow.diagnostics
        );

        // 3. Negative B: trying to call `ft.commit()` on FailedTx -> rejected (FailedTx has no commit)
        let bad_commit_failed = format!(
            r#"{}
pub fn transfer_bad_commit(inout db Db, code Int) Result[Int, DbErr] {{
    let tx = db.begin()?
    match tx.exec(code) {{
        TxStep.Continue(next_tx) => next_tx.commit()
        TxStep.Failed(ft, _err) => ft.commit()
    }}
}}
"#,
            base_types
        );
        let rep_cf = check_program(&parse(&bad_commit_failed).expect("parse bad commit"));
        assert!(
            !rep_cf.ok,
            "Calling commit() on FailedTx MUST fail typecheck: {:?}",
            rep_cf.diagnostics
        );

        // 4. Negative C: rollback AFTER commit -> E0821 use-after-consume
        let bad_double = format!(
            r#"{}
pub fn transfer_double(inout db Db) Result[Int, DbErr] {{
    let tx = db.begin()?
    let r = tx.commit()
    tx.rollback()
    r
}}
"#,
            base_types
        );
        let rep_dbl = check_program(&parse(&bad_double).expect("parse double"));
        assert!(
            !rep_dbl.ok && rep_dbl.diagnostics.iter().any(|d| d.code == "E0821"),
            "Calling rollback() after commit() MUST emit E0821: {:?}",
            rep_dbl.diagnostics
        );

        // 5. Negative D: `?` early return while `tx` is ALREADY live -> E0821!
        let bad_try = format!(
            r#"{}
pub fn transfer_try_leak(inout db Db, x Int) Result[Int, DbErr] {{
    let tx = db.begin()?
    let _v = fallible_check(x)?
    tx.commit()
}}
"#,
            base_types
        );
        let rep_try = check_program(&parse(&bad_try).expect("parse try leak"));
        assert!(
            !rep_try.ok && rep_try.diagnostics.iter().any(|d| d.code == "E0821"),
            "`?` early return while `tx` is live MUST emit E0821: {:?}",
            rep_try.diagnostics
        );

        // 6. Negative E: ignoring `tx.exec(code)` return value (unused transitive linear enum) -> E0821
        let bad_ignore = format!(
            r#"{}
pub fn transfer_ignore_step(inout db Db, code Int) Result[Int, DbErr] {{
    let tx = db.begin()?
    tx.exec(code)
    Ok(0)
}}
"#,
            base_types
        );
        let rep_ign = check_program(&parse(&bad_ignore).expect("parse ignore"));
        assert!(
            !rep_ign.ok && rep_ign.diagnostics.iter().any(|d| d.code == "E0821"),
            "Ignoring linear enum `TxStep` return value MUST emit E0821: {:?}",
            rep_ign.diagnostics
        );

        // 7. Negative F: discarding linear payload inside `TxStep.Failed(_, err)` -> E0821
        let bad_wild = format!(
            r#"{}
pub fn transfer_wild_payload(inout db Db, code Int) Result[Int, DbErr] {{
    let tx = db.begin()?
    match tx.exec(code) {{
        TxStep.Continue(next_tx) => next_tx.commit()
        TxStep.Failed(_, err) => Err(err)
    }}
}}
"#,
            base_types
        );
        let rep_wild = check_program(&parse(&bad_wild).expect("parse wild"));
        assert!(
            !rep_wild.ok && rep_wild.diagnostics.iter().any(|d| d.code == "E0821"),
            "Wildcard-discarding FailedTx payload in `TxStep.Failed(_, err)` MUST emit E0821: {:?}",
            rep_wild.diagnostics
        );
    }


    #[test]
    fn milestone_f1_f4_soundness_adt_compiler_sorting_sqrt2_and_lean4_zero_sorry() {
        // 1. Adversarial Layer-3 soundness rejections (F1):
        //    - `<` must NOT collapse to `True`
        //    - literals > 64 or negative must NOT silently clamp to 64 / 0
        for (label, bad_l3) in [
            (
                "lt_not_true",
                "import std.proof\npub proof fn bad_lt(n Int)\nensures n < 0\n{\n    proof {\n        intro n\n        trivial\n    }\n}\n",
            ),
            (
                "lit_gt_64_no_clamp",
                "import std.proof\npub proof fn bad_big()\nensures 100 == 64\n{\n    proof { refl }\n}\n",
            ),
            (
                "neg_lit_no_clamp",
                "import std.proof\npub proof fn bad_neg()\nensures -1 == 0\n{\n    proof { refl }\n}\n",
            ),
        ] {
            let mut prog = parse(bad_l3).expect("parse bad L3");
            prog.source_files = vec!["std/proof/adversarial_test.taut".into()];
            let rep = check_program(&prog);
            assert!(
                !rep.ok && rep.diagnostics.iter().any(|d| d.code == "E0751"),
                "Adversarial Layer-3 `{}` MUST fail closed with E0751: {:?}",
                label,
                rep.diagnostics
            );
        }

        // 2. Adversarial recursive / mutually-recursive / ADT non-decreasing soundness rejections (F2):
        for (label, bad_rec) in [
            (
                "direct_non_decreasing_z3",
                "pub pure fn unsound_z3(n Int) Int\nensures n * n == 2 * n + 7\n{\n    unsound_z3(n)\n}\n",
            ),
            (
                "mutual_non_decreasing_l0",
                "pub pure fn mut_a(n Int) Int\nensures result == 999\n{\n    mut_b(n)\n}\npub pure fn mut_b(n Int) Int\nensures result == 999\n{\n    mut_a(n)\n}\n",
            ),
            (
                "adt_non_decreasing",
                "enum IList { Nil, Cons(Int, IList) }\npub pure fn bad_adt(xs IList)\nensures 1 == 2\n{\n    match xs {\n        IList.Nil => bad_adt(xs),\n        IList.Cons(_, _) => bad_adt(xs),\n    }\n}\n",
            ),
        ] {
            let rep = check_program(&parse(bad_rec).expect("parse bad rec"));
            assert!(
                !rep.ok,
                "Adversarial recursion `{}` MUST fail closed: {:?}",
                label,
                rep.diagnostics
            );
        }

        // 3. L0 integer/float pollution fix regression (`requires b >= 0` + `if b > 0 { a / b }`):
        let l0_div_ok = r#"
pub pure fn safe_div_after_nonneg(a Int, b Int) Int
requires b >= 0
{
    if b > 0 { a / b } else { 0 }
}
"#;
        let rep_div = check_program(&parse(l0_div_ok).expect("parse l0 div"));
        assert!(
            rep_div.ok,
            "L0 integer refinement after `requires b >= 0` must not be polluted by float env: {:?}",
            rep_div.diagnostics
        );

        // 4. Positive Lean-strength theorems: rev(rev xs)=xs, Hutton's Razor compiler correctness,
        //    and Insertion Sort (sortedness + multiset count preservation) (F3)!
        let adt_proofs = r#"
enum IList { Nil, Cons(Int, IList) }
enum AExpr { Val(Int), Add(AExpr, AExpr) }
enum Inst { Push(Int), IAdd }
enum Prog { PNil, PCons(Inst, Prog) }

pub pure fn iappend(xs IList, ys IList) IList {
    match xs {
        IList.Nil => ys,
        IList.Cons(h, t) => IList.Cons(h, iappend(t, ys)),
    }
}
pub pure fn irev(xs IList) IList {
    match xs {
        IList.Nil => IList.Nil,
        IList.Cons(h, t) => iappend(irev(t), IList.Cons(h, IList.Nil)),
    }
}
pub pure fn lemma_iappend_nil(xs IList)
ensures iappend(xs, IList.Nil) == xs
{
    match xs { IList.Nil => {}, IList.Cons(_, t) => lemma_iappend_nil(t) }
}
pub pure fn lemma_iappend_assoc(xs IList, ys IList, zs IList)
ensures iappend(iappend(xs, ys), zs) == iappend(xs, iappend(ys, zs))
{
    match xs { IList.Nil => {}, IList.Cons(_, t) => lemma_iappend_assoc(t, ys, zs) }
}
pub pure fn lemma_irev_append(xs IList, ys IList)
ensures irev(iappend(xs, ys)) == iappend(irev(ys), irev(xs))
{
    match xs {
        IList.Nil => lemma_iappend_nil(irev(ys)),
        IList.Cons(h, t) => {
            lemma_irev_append(t, ys)
            lemma_iappend_assoc(irev(ys), irev(t), IList.Cons(h, IList.Nil))
        },
    }
}
pub pure fn lemma_irev_rev(xs IList)
ensures irev(irev(xs)) == xs
{
    match xs {
        IList.Nil => {},
        IList.Cons(h, t) => {
            lemma_irev_append(irev(t), IList.Cons(h, IList.Nil))
            lemma_irev_rev(t)
        },
    }
}

pub pure fn aeval(e AExpr) Int {
    match e {
        AExpr.Val(n) => n,
        AExpr.Add(l, r) => aeval(l) + aeval(r),
    }
}
pub pure fn pappend(p1 Prog, p2 Prog) Prog {
    match p1 {
        Prog.PNil => p2,
        Prog.PCons(i, rest) => Prog.PCons(i, pappend(rest, p2)),
    }
}
pub pure fn exec(p Prog, s IList) IList {
    match p {
        Prog.PNil => s,
        Prog.PCons(inst, rest) => match inst {
            Inst.Push(n) => exec(rest, IList.Cons(n, s)),
            Inst.IAdd => match s {
                IList.Cons(b, s1) => match s1 {
                    IList.Cons(a, s2) => exec(rest, IList.Cons(a + b, s2)),
                    IList.Nil => exec(rest, s),
                },
                IList.Nil => exec(rest, s),
            },
        },
    }
}
pub pure fn compile(e AExpr) Prog {
    match e {
        AExpr.Val(n) => Prog.PCons(Inst.Push(n), Prog.PNil),
        AExpr.Add(l, r) => pappend(compile(l), pappend(compile(r), Prog.PCons(Inst.IAdd, Prog.PNil))),
    }
}
pub pure fn lemma_exec_append(p1 Prog, p2 Prog, s IList)
ensures exec(pappend(p1, p2), s) == exec(p2, exec(p1, s))
{
    match p1 {
        Prog.PNil => {},
        Prog.PCons(inst, rest) => match inst {
            Inst.Push(n) => lemma_exec_append(rest, p2, IList.Cons(n, s)),
            Inst.IAdd => match s {
                IList.Cons(b, s1) => match s1 {
                    IList.Cons(a, s2) => lemma_exec_append(rest, p2, IList.Cons(a + b, s2)),
                    IList.Nil => lemma_exec_append(rest, p2, s),
                },
                IList.Nil => lemma_exec_append(rest, p2, s),
            },
        },
    }
}
pub pure fn lemma_compile_correct(e AExpr, s IList)
ensures exec(compile(e), s) == IList.Cons(aeval(e), s)
{
    match e {
        AExpr.Val(_) => {},
        AExpr.Add(l, r) => {
            lemma_exec_append(compile(l), pappend(compile(r), Prog.PCons(Inst.IAdd, Prog.PNil)), s)
            lemma_compile_correct(l, s)
            lemma_exec_append(compile(r), Prog.PCons(Inst.IAdd, Prog.PNil), IList.Cons(aeval(l), s))
            lemma_compile_correct(r, IList.Cons(aeval(l), s))
        },
    }
}

pub pure fn is_sorted(xs IList) Bool {
    match xs {
        IList.Nil => true,
        IList.Cons(h, t) => match t {
            IList.Nil => true,
            IList.Cons(h2, _) => h <= h2 && is_sorted(t),
        },
    }
}
pub pure fn icount(xs IList, k Int) Int {
    match xs {
        IList.Nil => 0,
        IList.Cons(h, t) => if h == k { 1 + icount(t, k) } else { icount(t, k) },
    }
}
pub pure fn iinsert(x Int, xs IList) IList {
    match xs {
        IList.Nil => IList.Cons(x, IList.Nil),
        IList.Cons(h, t) => if x <= h { IList.Cons(x, IList.Cons(h, t)) } else { IList.Cons(h, iinsert(x, t)) },
    }
}
pub pure fn isort(xs IList) IList {
    match xs {
        IList.Nil => IList.Nil,
        IList.Cons(h, t) => iinsert(h, isort(t)),
    }
}
pub pure fn lemma_iinsert_sorted(x Int, xs IList)
requires is_sorted(xs)
ensures is_sorted(iinsert(x, xs))
{
    match xs {
        IList.Nil => {},
        IList.Cons(h, t) => if x <= h {} else { lemma_iinsert_sorted(x, t) },
    }
}
pub pure fn lemma_isort_sorted(xs IList)
ensures is_sorted(isort(xs))
{
    match xs {
        IList.Nil => {},
        IList.Cons(h, t) => { lemma_isort_sorted(t); lemma_iinsert_sorted(h, isort(t)) },
    }
}
pub pure fn lemma_iinsert_count(x Int, xs IList, k Int)
ensures icount(iinsert(x, xs), k) == icount(xs, k) + (if x == k { 1 } else { 0 })
{
    match xs {
        IList.Nil => {},
        IList.Cons(h, t) => if x <= h {} else { lemma_iinsert_count(x, t, k) },
    }
}
pub pure fn lemma_isort_perm(xs IList, k Int)
ensures icount(isort(xs), k) == icount(xs, k)
{
    match xs {
        IList.Nil => {},
        IList.Cons(h, t) => { lemma_isort_perm(t, k); lemma_iinsert_count(h, isort(t), k) },
    }
}
"#;
        let rep_adt = check_program(&parse(adt_proofs).expect("parse ADT proofs"));
        assert!(
            rep_adt.ok,
            "ADT structural induction (rev_rev + Hutton's Razor + Insertion Sort) must verify cleanly: {:?}",
            rep_adt.diagnostics
        );

        // 5. Layer-3 De Bruijn Peano theorems with automatic `rewrite` + ZERO-`sorry` Lean 4 export (F1+F4):
        let l3_peano = r#"
pub proof fn add_zero_l3(n Int)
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
pub proof fn add_succ_l3(a Int, b Int)
ensures a + succ(b) == succ(a + b)
{
    proof {
        intros a b
        induction a
        refl
        rewrite ih
        refl
    }
}
pub proof fn add_comm_l3(a Int, b Int)
ensures a + b == b + a
{
    proof {
        intros a b
        induction a
        rewrite add_zero_l3
        refl
        rewrite ih
        rewrite add_succ_l3
        refl
    }
}
"#;
        let mut prog_l3 = parse(l3_peano).expect("parse L3 peano");
        prog_l3.source_files = vec!["std/proof/peano_test.taut".into()];
        let rep_l3 = check_program(&prog_l3);
        assert!(
            rep_l3.ok,
            "Layer-3 Peano commutativity with auto-rewrite must pass: {:?}",
            rep_l3.diagnostics
        );
        let exported = taut_verify::export_program_to_lean4(&prog_l3, "PeanoL3Test");
        assert_eq!(exported.manifest.obligations.len(), 3);
        assert!(
            !exported
                .lean_source
                .lines()
                .any(|l| !l.trim_start().starts_with("--") && l.contains("sorry")),
            "Layer-3 certified proofs must export with ZERO `sorry`:\n{}",
            exported.lean_source
        );
        let tmp_dir = std::env::temp_dir().join(format!(
            "taut_f4_lean4_zero_sorry_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&tmp_dir);
        taut_verify::write_lean4_export_dir(&tmp_dir, &prog_l3, "PeanoL3Test").expect("write lean4");
        let audit = taut_verify::verify_lean4_certificates_dir(&tmp_dir).expect("verify lean4");
        let _ = std::fs::remove_dir_all(&tmp_dir);
        assert!(
            audit.ok && audit.verified == 3,
            "Zero-sorry Layer-3 Lean 4 export must pass auditor/lean4-kernel: {:?}",
            audit.failed
        );
    }


    #[test]
    fn gpu_shared_memory_intra_workgroup_race_freedom_proves_valid_and_rejects_races() {
        // Positive: barrier-separated stencil, tree reduction (`if tid < s`), and `if tid == 0` scalar write
        let ok_src = r#"
import std.nn.gpu

@gpu.kernel
pub fn ok_shared_stencil(x List[Float32], inout out List[Float32]) {
    var tile = gpu_shared_f32(16)
    let tid = gpu_local_id_x()
    let gid = gpu_global_id_x()
    tile[tid] = x[gid]
    gpu_barrier()
    let neighbor = tile[(tid + 1) & 15]
    out[gid] = tile[tid] + neighbor
}

@gpu.kernel
pub fn ok_tree_reduction(x List[Float32], inout out List[Float32]) {
    var sh = gpu_shared_f32(64)
    let tid = gpu_local_id_x()
    let gid = gpu_global_id_x()
    sh[tid] = x[gid]
    gpu_barrier()
    var s = 32
    while s > 0 {
        if tid < s {
            sh[tid] = sh[tid] + sh[tid + s]
        }
        gpu_barrier()
        s = s / 2
    }
    if tid == 0 {
        sh[0] = sh[0] * 2.0f32
    }
    gpu_barrier()
    out[gid] = sh[0]
}
"#;
        let ok_rep = check_program(&parse(ok_src).expect("parse ok shared kernels"));
        assert!(
            ok_rep.ok,
            "valid barrier-separated shared kernels must pass, got {:?}",
            ok_rep.diagnostics
        );
        assert!(
            ok_rep.proofs.iter().any(|p| p.obligation.contains("E0845") && p.obligation.contains("ok_shared_stencil")),
            "expected E0845 proof for ok_shared_stencil: {:?}",
            ok_rep.proofs
        );
        assert!(
            ok_rep.proofs.iter().any(|p| p.obligation.contains("E0845") && p.obligation.contains("ok_tree_reduction")),
            "expected E0845 proof for ok_tree_reduction: {:?}",
            ok_rep.proofs
        );

        // Negative 1: unguarded constant shared write (`tile[0] = ...`)
        let bad_const = r#"
import std.nn.gpu
@gpu.kernel
pub fn bad_const_shared(x List[Float32], inout out List[Float32]) {
    var tile = gpu_shared_f32(16)
    let gid = gpu_global_id_x()
    tile[0] = x[gid]
    gpu_barrier()
    out[gid] = tile[0]
}
"#;
        let r1 = check_program(&parse(bad_const).unwrap());
        assert!(
            !r1.ok && r1.diagnostics.iter().any(|d| d.code == "E0845"),
            "unguarded tile[0] write MUST be rejected with E0845: {:?}",
            r1.diagnostics
        );

        // Negative 2: missing barrier between shared write `tile[tid]` and cross-thread read `tile[tid + 1]`
        let bad_raw = r#"
import std.nn.gpu
@gpu.kernel
pub fn bad_unbarriered_raw(x List[Float32], inout out List[Float32]) {
    var tile = gpu_shared_f32(16)
    let tid = gpu_local_id_x()
    let gid = gpu_global_id_x()
    tile[tid] = x[gid]
    let neighbor = tile[(tid + 1) & 15]
    out[gid] = neighbor
}
"#;
        let r2 = check_program(&parse(bad_raw).unwrap());
        assert!(
            !r2.ok && r2.diagnostics.iter().any(|d| d.code == "E0845"),
            "same-epoch cross-thread RAW without gpu_barrier() MUST fail with E0845: {:?}",
            r2.diagnostics
        );

        // Negative 3: loop missing trailing `gpu_barrier()` before next iteration overwrites shared tile
        let bad_loop_war = r#"
import std.nn.gpu
@gpu.kernel
pub fn bad_loop_missing_trailing_barrier(x List[Float32], inout out List[Float32]) {
    var tile = gpu_shared_f32(16)
    let tid = gpu_local_id_x()
    let gid = gpu_global_id_x()
    var acc Float32 = 0.0f32
    var t = 0
    while t < 4 {
        tile[tid] = x[gid]
        gpu_barrier()
        acc = acc + tile[(tid + 1) & 15]
        t += 1
    }
    out[gid] = acc
}
"#;
        let r3 = check_program(&parse(bad_loop_war).unwrap());
        assert!(
            !r3.ok && r3.diagnostics.iter().any(|d| d.code == "E0845"),
            "loop missing trailing barrier MUST fail with E0845: {:?}",
            r3.diagnostics
        );
    }


    #[test]
    fn layer3_user_defined_proof_inductive_and_universe_polymorphism() {
        let ok_src = r#"
import std.proof

@proof.inductive
pub enum BinTree {
    Leaf,
    Node(BinTree, BinTree),
}

@proof.inductive("u")
pub enum MyBox[A] {
    Wrap(A),
}

pub proof fn bintree_eq_refl_by_ind(t BinTree)
ensures t == t
{
    proof {
        intro t
        induction t
        refl
        refl
    }
}

pub proof fn poly_id(A Type[u], x A) A {
    proof {
        intros A x
        exact x
    }
}

pub proof fn poly_eq_refl(A Type[u], x A)
ensures x == x
{
    proof {
        intros A x
        refl
    }
}

pub proof fn mybox_unwrap(A Type[u], b MyBox[A]) A {
    proof {
        intros A b
        induction b
        exact f0
    }
}
"#;
        let rep = check_program(&parse(ok_src).expect("parse @proof.inductive + Type[u]"));
        assert!(
            rep.ok,
            "valid @proof.inductive + Type[u] proofs must pass zero-Z3 De Bruijn kernel: {:?}",
            rep.diagnostics
        );
        for name in [
            "BinTree",
            "MyBox",
            "bintree_eq_refl_by_ind",
            "poly_id",
            "poly_eq_refl",
            "mybox_unwrap",
        ] {
            assert!(
                rep.proofs.iter().any(|p| p.obligation.contains(name)),
                "expected L0Fast dep-kernel proof record for `{}`: {:?}",
                name,
                rep.proofs
            );
        }

        // Negative control 1: non-strictly-positive inductive `Bad` MUST fail closed (`E0751`)!
        let bad_pos = r#"
import std.proof

@proof.inductive
pub enum Bad {
    Mk(fn(Bad) Bad),
}
"#;
        let r_bad = check_program(&parse(bad_pos).expect("parse non-positive enum"));
        assert!(
            !r_bad.ok
                && r_bad
                    .diagnostics
                    .iter()
                    .any(|d| d.code == "E0751" && d.message.contains("strict positivity")),
            "non-strictly-positive @proof.inductive MUST be rejected fail-closed with E0751: {:?}",
            r_bad.diagnostics
        );

        // Negative control 2: `@proof.inductive` without `import std.proof` MUST fail closed!
        let no_import = r#"
@proof.inductive
pub enum Unimported {
    One,
}
"#;
        let r_unimp = check_program(&parse(no_import).expect("parse unimported"));
        assert!(
            !r_unimp.ok
                && r_unimp
                    .diagnostics
                    .iter()
                    .any(|d| d.code == "E0750" || d.code == "E0215"),
            "@proof.inductive without `import std.proof` MUST fail closed: {:?}",
            r_unimp.diagnostics
        );
    }


    #[test]
    fn kova_p1_oop_push_post_loop_len_eq_n_and_negative_controls() {
        // 1. Positive control: `var xs = []; var i = 0; while i < n { xs.push(...); i += 1 }`
        //    proves `len(xs) == n` directly in L0Fast (zero redundant `if len(xs) == n` guard, 0 L1-Z3!)
        let ok_src = r#"
pub pure fn verify_arena(xs List[Int32], n Int) Int
    requires n >= 0 && len(xs) == n
{
    var sum = 0
    var j = 0
    while j < n {
        sum += xs[j] as Int
        j += 1
    }
    sum
}

pub fn build_while_oop(n Int) Int
    requires n >= 0
{
    var xs List[Int32] = []
    var i = 0
    while i < n {
        xs.push(i as Int32)
        i += 1
    }
    verify_arena(xs, n)
}

pub fn build_for_oop(n Int) Int
    requires n >= 0
{
    var ys List[Int32] = []
    for i in 0..n {
        ys.push(i as Int32)
    }
    verify_arena(ys, n)
}

pub fn straight_line_oop_push() Int {
    var zs List[Int] = []
    zs.push(42)
    zs[0]
}
"#;
        let ok_rep = check_program(&parse(ok_src).expect("parse oop push len==n"));
        assert!(ok_rep.ok, "expected L0Fast proof of post-loop len(xs) == n: {:?}", ok_rep.diagnostics);
        let l1_count = ok_rep.proofs.iter().filter(|p| p.tier == ProofTier::L1Smt).count();
        assert_eq!(
            l1_count, 0,
            "expected 100% L0Fast discharge (0 L1-Z3) for counting OOP push loops, got proofs: {:?}",
            ok_rep.proofs
        );
        assert!(
            ok_rep.proofs.iter().any(|p| p.obligation.contains("zs[...]") && p.obligation.contains("bounds-check elided")),
            "expected straight-line `zs.push(42); zs[0]` bounds-check elision, got: {:?}",
            ok_rep.proofs
        );

        // 2. Negative control: conditional `if ... { xs.push(...) }` MUST NOT falsely prove `len(xs) == n`!
        let bad_cond = r#"
pub pure fn need_exact(xs List[Int], n Int) Int
    requires n >= 0 && len(xs) == n
{
    n
}

pub fn bad_conditional_push(n Int) Int
    requires n >= 0
{
    var xs List[Int] = []
    var i = 0
    while i < n {
        if i % 2 == 0 {
            xs.push(i)
        }
        i += 1
    }
    need_exact(xs, n)
}
"#;
        let bad_rep = check_program(&parse(bad_cond).expect("parse conditional push"));
        assert!(
            !bad_rep.ok && bad_rep.diagnostics.iter().any(|d| d.code == "E0440" || d.code == "E0441"),
            "conditional push inside loop MUST fail closed with E0440/E0441, got: {:?}",
            bad_rep.diagnostics
        );
    }


    #[test]
    fn kova_p2_bv_disjoint_bitor_aarch64_encoding_and_auto_u32_narrowing() {
        // 1. Positive control: AArch64 `ADD Xd, Xn, Xm` encoding with refined `ArmReg` (`0..=31`):
        //    proves bitfield non-overlap `(lhs & rhs) == 0` AND exact `UInt32` fit (`<= 0xFFFF_FFFF`)
        //    100% in L0Fast (0 L1-Z3!) with genuine `BvBoundsUnsat` kernel witnesses!
        let ok_src = r#"
pub type ArmReg = Int where self >= 0 && self <= 31

pub pure fn bitor_disjoint(a Int, b Int) Int
    requires (a & b) == 0
{
    a | b
}

pub pure fn encode_add_aarch64(rd ArmReg, rn ArmReg, rm ArmReg) UInt32
    ensures ((0x8b000000 | (rm << 16)) & (rn << 5)) == 0
    ensures (((0x8b000000 | (rm << 16)) | (rn << 5)) & rd) == 0
{
    let op = 0x8b000000
    let f_rm = rm << 16
    let f_rn = rn << 5
    let s1 = bitor_disjoint(op, f_rm)
    let s2 = bitor_disjoint(s1, f_rn)
    let inst = bitor_disjoint(s2, rd)
    inst as UInt32
}

pub pure fn encode_add_inline(rd ArmReg, rn ArmReg, rm ArmReg) UInt32
    ensures ((0x8b000000 | (rm << 16)) & (rn << 5)) == 0
{
    (0x8b000000 | (rm << 16) | (rn << 5) | rd) as UInt32
}

pub pure fn encode_add_int(rd ArmReg, rn ArmReg, rm ArmReg) Int
    ensures result >= 0 && result <= 4294967295
{
    0x8b000000 | (rm << 16) | (rn << 5) | rd
}
"#;
        let prog = parse(ok_src).expect("parse aarch64 bv encoder");
        let _ = taut_prove::smt::begin_proof_recording();
        let rep = taut_verify::checker::check_program_with_options(&prog, true, true);
        let _ = taut_prove::smt::end_proof_recording();
        assert!(rep.ok, "expected AArch64 bitfield encoder to verify cleanly: {:?}", rep.diagnostics);
        let l1_count = rep.proofs.iter().filter(|p| p.tier == ProofTier::L1Smt).count();
        assert_eq!(
            l1_count, 0,
            "expected 100% L0Fast discharge (0 L1-Z3) for disjoint bitfield OR + UInt32 narrowing, got proofs: {:?}",
            rep.proofs
        );
        assert!(
            !rep.infallible_casts.is_empty(),
            "expected `(op | f_rm | f_rn | rd) as UInt32` to be recorded as infallible zero-truncation cast"
        );
        let has_bv_disjoint_kernel = rep.kernel_witnesses.iter().any(|(_, rule)| {
            matches!(
                rule,
                taut_prove::proof_kernel::KernelRule::BvBoundsUnsat {
                    op: taut_prove::proof_kernel::KernelBvOp::BitAnd,
                    out_lo: 0,
                    out_hi: 0,
                    a_mask: Some(_),
                    b_mask: Some(_),
                    ..
                }
            )
        });
        assert!(
            has_bv_disjoint_kernel,
            "expected genuine `BvBoundsUnsat(BitAnd, a_mask, b_mask, out=[0,0])` kernel audit witness, got: {:?}",
            rep.kernel_witnesses
        );

        // 2. Negative control: overlapping bitfields `bitor_disjoint(rm << 4, rd)` (bit 4 collides!) MUST FAIL CLOSED!
        let bad_overlap = r#"
pub type ArmReg = Int where self >= 0 && self <= 31

pub pure fn bitor_disjoint(a Int, b Int) Int
    requires (a & b) == 0
{
    a | b
}

pub pure fn encode_bad_overlap(rd ArmReg, rm ArmReg) Int {
    bitor_disjoint(rm << 4, rd)
}
"#;
        let bad_rep = check_program(&parse(bad_overlap).expect("parse overlapping bitfield"));
        assert!(
            !bad_rep.ok && bad_rep.diagnostics.iter().any(|d| d.code == "E0440" || d.code == "E0441"),
            "overlapping bitfields `bitor_disjoint(rm << 4, rd)` MUST fail closed with E0440/E0441, got: {:?}",
            bad_rep.diagnostics
        );

        // 3. Negative control: shift overflowing UInt32 (`rm << 28` can reach `31 << 28 > u32::MAX`) MUST FAIL CLOSED!
        let bad_width = r#"
pub type ArmReg = Int where self >= 0 && self <= 31

pub pure fn encode_bad_width(rd ArmReg, rm ArmReg) Int
    ensures result <= 4294967295
{
    (rm << 28) | rd
}
"#;
        let bad_w_rep = check_program(&parse(bad_width).expect("parse overflowing shift"));
        assert!(
            !bad_w_rep.ok,
            "out-of-UInt32-range bitfield `(rm << 28) | rd` MUST fail `<= u32::MAX` contract!"
        );
    }


    #[test]
    fn kova_p2_linear_record_inout_self_ergonomics_and_negative_controls() {
        let base_decls = r#"
pub linear record UnsealedBlock {
    id Int
    insts List[Int32]
}

pub record SealedBlock {
    id Int
    count Int
}

impl UnsealedBlock {
    pub fn emit_inst(inout self, op Int32) {
        self.insts.push(op)
    }

    pub fn seal(self) SealedBlock {
        SealedBlock { id = self.id, count = self.insts.len() }
    }
}

pub fn helper_emit(inout b UnsealedBlock, op Int32) {
    b.emit_inst(op)
}
"#;

        // 1. Positive control: chained `inout self` appends + `inout` helper + loop + branch + final `seal(self)`!
        let ok_src = format!(
            "{}\n{}",
            base_decls,
            r#"
pub fn build_pipeline(n Int) SealedBlock
    requires n >= 0 && n <= 100
{
    var b = UnsealedBlock { id = 1, insts = [] }
    b.emit_inst(10 as Int32)
    helper_emit(b, 20 as Int32)
    for i in 0..n {
        b.emit_inst(i as Int32)
    }
    if n > 5 {
        b.emit_inst(99 as Int32)
    }
    b.seal()
}
"#
        );
        let ok_rep = check_program(&parse(&ok_src).expect("parse linear inout self positive"));
        assert!(
            ok_rep.ok,
            "expected `linear record` + `inout self` append + `seal(self)` to verify cleanly, got: {:?}",
            ok_rep.diagnostics
        );

        // 2. Negative control A: unconsumed `UnsealedBlock` (forgot `b.seal()`) -> E0821!
        let leak_src = format!(
            "{}\n{}",
            base_decls,
            r#"
pub fn bad_unsealed() Int {
    var b = UnsealedBlock { id = 1, insts = [] }
    b.emit_inst(10 as Int32)
    1
}
"#
        );
        let leak_rep = check_program(&parse(&leak_src).expect("parse unsealed leak"));
        assert!(
            !leak_rep.ok && leak_rep.diagnostics.iter().any(|d| d.code == "E0821"),
            "forgetting `b.seal()` MUST fail with E0821, got: {:?}",
            leak_rep.diagnostics
        );

        // 3. Negative control B: `b.emit_inst(...)` AFTER `b.seal()` (use-after-consume) -> E0821!
        let uac_src = format!(
            "{}\n{}",
            base_decls,
            r#"
pub fn bad_emit_after_seal() SealedBlock {
    var b = UnsealedBlock { id = 1, insts = [] }
    let s = b.seal()
    b.emit_inst(30 as Int32)
    s
}
"#
        );
        let uac_rep = check_program(&parse(&uac_src).expect("parse emit after seal"));
        assert!(
            !uac_rep.ok && uac_rep.diagnostics.iter().any(|d| d.code == "E0821"),
            "calling `b.emit_inst(...)` after `b.seal()` MUST fail with E0821, got: {:?}",
            uac_rep.diagnostics
        );

        // 4. Negative control C: double `b.seal()` -> E0821!
        let dbl_src = format!(
            "{}\n{}",
            base_decls,
            r#"
pub fn bad_double_seal() SealedBlock {
    var b = UnsealedBlock { id = 1, insts = [] }
    let _s1 = b.seal()
    b.seal()
}
"#
        );
        let dbl_rep = check_program(&parse(&dbl_src).expect("parse double seal"));
        assert!(
            !dbl_rep.ok && dbl_rep.diagnostics.iter().any(|d| d.code == "E0821"),
            "calling `b.seal()` twice MUST fail with E0821, got: {:?}",
            dbl_rep.diagnostics
        );

        // 5. Negative control D: consuming `b.seal()` inside a loop -> E0821!
        let loop_consume_src = format!(
            "{}\n{}",
            base_decls,
            r#"
pub fn bad_seal_in_loop(n Int) Int
    requires n >= 0 && n <= 10
{
    var b = UnsealedBlock { id = 1, insts = [] }
    for i in 0..n {
        let s = b.seal()
        if s.count < 0 { return 0 }
    }
    0
}
"#
        );
        let loop_rep = check_program(&parse(&loop_consume_src).expect("parse seal in loop"));
        assert!(
            !loop_rep.ok && loop_rep.diagnostics.iter().any(|d| d.code == "E0821"),
            "consuming `b.seal()` inside a loop MUST fail with E0821, got: {:?}",
            loop_rep.diagnostics
        );

        // 6. Negative control E: field write `b.id = 9` after `b.seal()` -> E0821!
        let field_uac_src = format!(
            "{}\n{}",
            base_decls,
            r#"
pub fn bad_field_after_seal() SealedBlock {
    var b = UnsealedBlock { id = 1, insts = [] }
    let s = b.seal()
    b.id = 9
    s
}
"#
        );
        let field_rep = check_program(&parse(&field_uac_src).expect("parse field write after seal"));
        assert!(
            !field_rep.ok && field_rep.diagnostics.iter().any(|d| d.code == "E0821"),
            "mutating `b.id` after `b.seal()` MUST fail with E0821, got: {:?}",
            field_rep.diagnostics
        );
    }

    #[test]
    fn round4_l0fast_bitfield_tail_let_multisegment_and_negative_controls() {
        let pos_src = r#"
pub type Nibble = Int where self >= 0 && self < 16
pub type Reg5 = Int where self >= 0 && self < 32
pub type U16 = Int where self >= 0 && self < 65536

// Item 2a: Direct anonymous tail expression (no `let w = ...; w` boilerplate)
pub pure fn pack2_tail(hi U16, lo U16) Int
    ensures (result >> 16) == hi
    ensures (result & 65535) == lo
{
    (hi << 16) | lo
}

// Item 2b: Intermediate shifted `let` alias with anonymous tail and early `return`
pub pure fn pack2_let_tail(hi U16, lo U16) Int
    ensures (result >> 16) == hi
    ensures (result & 65535) == lo
{
    let s = hi << 16
    s | lo
}

pub pure fn pack2_early_return(hi U16, lo U16, flag Bool) Int
    ensures (result >> 16) == hi
    ensures (result & 65535) == lo
{
    let s = hi << 16
    if flag {
        return s | lo
    }
    (hi << 16) | lo
}

// Item 3a: Direct 5-field instruction word (Xtensa / RV32 style) with all middle-field extractions
pub pure fn pack5_direct(op2 Nibble, op1 Nibble, r Nibble, s Nibble, t Nibble) Int
    ensures (result >> 20) == op2
    ensures ((result >> 20) & 15) == op2
    ensures ((result >> 16) & 15) == op1
    ensures ((result >> 12) & 15) == r
    ensures ((result & 61440) >> 12) == r
    ensures ((result >> 8) & 15) == s
    ensures ((result >> 4) & 15) == t
    ensures (result & 15) == 0
{
    (op2 << 20) | (op1 << 16) | (r << 12) | (s << 8) | (t << 4)
}

// Item 3b: Incremental `var w = 0; w = w | ...` imperative 5-field accumulation
pub fn pack5_incremental(op2 Nibble, op1 Nibble, r Nibble, s Nibble, t Nibble) Int
    ensures (result >> 20) == op2
    ensures ((result >> 16) & 15) == op1
    ensures ((result >> 12) & 15) == r
    ensures ((result >> 8) & 15) == s
    ensures ((result >> 4) & 15) == t
{
    var w = 0
    w = w | (op2 << 20)
    w = w | (op1 << 16)
    w = w | (r << 12)
    w = w | (s << 8)
    w = w | (t << 4)
    w
}

// Item 3c: AArch64 constant-opcode mix (`0x8b000000 | (rm << 16) | (rn << 5) | rd`) returning UInt32
pub pure fn encode_aarch64_add_roundtrip(rd Reg5, rn Reg5, rm Reg5) UInt32
    ensures ((result >> 16) & 31) == rm
    ensures ((result >> 5) & 31) == rn
    ensures (result & 31) == rd
    ensures (result >> 24) == 0x8b
{
    (0x8b000000 | (rm << 16) | (rn << 5) | rd) as UInt32
}

// Item 3d: Nested pack preserves BOTH outer sub-pack equality and inner sub-field extraction
pub pure fn pack_nested(a Nibble, b Nibble, c Int) Int
    requires c >= 0 && c < 256
    ensures (result >> 8) == ((a << 4) | b) || ((result >> 12) & 15) == a
    ensures ((result >> 12) & 15) == a
    ensures ((result >> 8) & 15) == b
    ensures (result & 255) == c
{
    let p = (a << 4) | b
    (p << 8) | c
}
"#;
        let prog = parse(pos_src).expect("parse round4 positive bitfield suite");
        let _ = taut_prove::smt::begin_proof_recording();
        let rep = taut_verify::checker::check_program_with_options(&prog, true, true);
        let _ = taut_prove::smt::end_proof_recording();
        assert!(
            rep.ok,
            "all round4 bitfield pack/unpack functions must verify cleanly: {:?}",
            rep.diagnostics
        );
        let non_l0: Vec<_> = rep
            .proofs
            .iter()
            .filter(|p| p.tier != ProofTier::L0Fast)
            .collect();
        assert!(
            non_l0.is_empty(),
            "expected 100% L0Fast (0 Z3 fallback) for all multi-segment bitfield proofs, got: {:?}",
            non_l0
        );
        let bv_audits = rep
            .kernel_witnesses
            .iter()
            .filter(|(_, rule)| matches!(rule, taut_prove::proof_kernel::KernelRule::BvBoundsUnsat { .. }))
            .count();
        assert!(
            bv_audits >= 20,
            "expected >= 20 KernelRule::BvBoundsUnsat audits for bitfield extractions, got {}",
            bv_audits
        );

        // Negative control 1: Overlapping bitfields (`op` in 0..32 shifted by 4 overlaps `lo` in 0..32)
        let neg_overlap = r#"
pub pure fn bad_overlap(op Int, lo Int) Int
    requires op >= 0 && op < 32
    requires lo >= 0 && lo < 32
    ensures (result >> 4) == op
{
    (op << 4) | lo
}
"#;
        let rep_overlap = check_program(&parse(neg_overlap).expect("parse neg_overlap"));
        assert!(
            !rep_overlap.ok,
            "overlapping bitfields MUST fail closed, got ok!"
        );

        // Negative control 2: Extraction mask too narrow (`& 7` truncates 4-bit `r` in 0..16)
        let neg_narrow = r#"
pub type Nibble = Int where self >= 0 && self < 16
pub pure fn bad_narrow_mask(op1 Nibble, r Nibble, s Nibble) Int
    ensures ((result >> 12) & 7) == r
{
    (op1 << 16) | (r << 12) | (s << 8)
}
"#;
        let rep_narrow = check_program(&parse(neg_narrow).expect("parse neg_narrow"));
        assert!(
            !rep_narrow.ok,
            "narrow truncating mask `& 7` on 4-bit field MUST fail closed!"
        );

        // Negative control 3: Extraction mask bleeds into upper neighbor (`& 31` reads bit 16 = `op1` LSB)
        let neg_bleed = r#"
pub type Nibble = Int where self >= 0 && self < 16
pub pure fn bad_wide_mask(op1 Nibble, r Nibble, s Nibble) Int
    ensures ((result >> 12) & 31) == r
{
    (op1 << 16) | (r << 12) | (s << 8)
}
"#;
        let rep_bleed = check_program(&parse(neg_bleed).expect("parse neg_bleed"));
        assert!(
            !rep_bleed.ok,
            "mask bleeding into upper neighbor bit 16 MUST fail closed!"
        );

        // Negative control 4: Mutating a source field after packing MUST invalidate `bit_pack_bindings`
        let neg_mut = r#"
pub type Nibble = Int where self >= 0 && self < 16
pub fn bad_after_mutation(op1 Nibble, r0 Nibble, s Nibble) Int {
    var r = r0
    let w = (op1 << 16) | (r << 12) | (s << 8)
    r = (r + 1) & 15
    ghost {
        assert ((w >> 12) & 15) == r
    }
    w
}
"#;
        let rep_mut = check_program(&parse(neg_mut).expect("parse neg_mut"));
        assert!(
            !rep_mut.ok,
            "mutating component variable after packing MUST invalidate unpack equality!"
        );

        // Negative control 5 (soundness): Arithmetic/bitwise ops on refined aliases MUST NOT
        // silently propagate the alias predicate onto the result (`a: Nibble` -> `a + 100` is `Int`, NOT `Nibble`).
        let neg_alias_prop = r#"
pub type Nibble = Int where self >= 0 && self < 16
pub fn bad_alias_arith(a Nibble) Int
    ensures result < 16
{
    let x = a + 100
    x
}
"#;
        let rep_alias = check_program(&parse(neg_alias_prop).expect("parse neg_alias_prop"));
        assert!(
            !rep_alias.ok,
            "arithmetic on refined type alias MUST NOT assume alias predicate on result!"
        );
    }

    #[test]
    fn complete_match_const_patterns_suffixes_control_flow_and_negative_controls() {
        let pos = r#"
pub const OP_ADD Int32 = 1i32
pub const OP_SUB Int32 = 2i32
pub const OP_AND Int32 = 10i32
pub const OP_XOR Int32 = 12i32
pub const TAG_OK Text = "ok"

pub pure fn classify_op(op Int32) Int {
    match op {
        0i32 => 0
        OP_ADD | OP_SUB => 1
        OP_AND..=OP_XOR => 2
        -1i32 => -1
        _ => 99
    }
}

pub pure fn classify_byte(b Int) Int {
    match b {
        b'0'..=b'9' => 1
        b'a'..=b'z' | b'A'..=b'Z' => 2
        _ => 0
    }
}

pub fn unwrap_or_early_return(r Result[Int, Int]) Int {
    let v = match r {
        Ok(x) => x
        Err(e) => return e
    }
    v + 10
}

pub fn loop_break_continue_match(limit Int) Int
    requires limit >= 0 && limit <= 20
{
    var i = 0
    var acc = 0
    while i < limit {
        i = i + 1
        match i {
            3 => continue
            7 => break
            _ => { acc = acc + i }
        }
    }
    acc
}

pub pure fn match_str_const(tag Text) Int {
    match tag {
        TAG_OK => 1
        _ => 0
    }
}
"#;
        let prog = parse(pos).expect("parse complete match positive suite");
        let rep = check_program(&prog);
        assert!(rep.ok, "complete match positive suite failed: {:?}", rep.diagnostics);

        let mir = taut_mir::lower_program_to_mir(&prog);
        assert_eq!(
            taut_mir::eval_mir_fn(&mir, "classify_op", &[taut_mir::MirValue::Int(0)]).unwrap(),
            taut_mir::MirValue::Int(0)
        );
        assert_eq!(
            taut_mir::eval_mir_fn(&mir, "classify_op", &[taut_mir::MirValue::Int(2)]).unwrap(),
            taut_mir::MirValue::Int(1)
        );
        assert_eq!(
            taut_mir::eval_mir_fn(&mir, "classify_op", &[taut_mir::MirValue::Int(11)]).unwrap(),
            taut_mir::MirValue::Int(2)
        );
        assert_eq!(
            taut_mir::eval_mir_fn(&mir, "classify_op", &[taut_mir::MirValue::Int(-1)]).unwrap(),
            taut_mir::MirValue::Int(-1)
        );
        assert_eq!(
            taut_mir::eval_mir_fn(&mir, "classify_byte", &[taut_mir::MirValue::Int(b'5' as i64)])
                .unwrap(),
            taut_mir::MirValue::Int(1)
        );
        assert_eq!(
            taut_mir::eval_mir_fn(&mir, "classify_byte", &[taut_mir::MirValue::Int(b'Z' as i64)])
                .unwrap(),
            taut_mir::MirValue::Int(2)
        );
        assert_eq!(
            taut_mir::eval_mir_fn(&mir, "loop_break_continue_match", &[taut_mir::MirValue::Int(10)])
                .unwrap(),
            taut_mir::MirValue::Int(1 + 2 + 4 + 5 + 6)
        );
        assert_eq!(
            taut_mir::eval_mir_fn(
                &mir,
                "match_str_const",
                &[taut_mir::MirValue::Text("ok".into())]
            )
            .unwrap(),
            taut_mir::MirValue::Int(1)
        );

        // Negative control 1: typo in uppercase constant name MUST emit E0303 (not silently catch-all)!
        let neg_typo = r#"
pub const OP_ADD Int32 = 1i32
pub fn bad_const_typo(op Int32) Int {
    match op {
        OP_ADDD => 1
        _ => 0
    }
}
"#;
        let rep_typo = check_program(&parse(neg_typo).expect("parse neg_typo"));
        assert!(
            !rep_typo.ok && rep_typo.diagnostics.iter().any(|d| d.code == "E0303"),
            "typo `OP_ADDD` in match pattern MUST emit E0303, got: {:?}",
            rep_typo.diagnostics
        );

        // Negative control 2: unresolved constant in range pattern MUST fail closed during expansion!
        let neg_range = r#"
pub fn bad_const_range(op Int32) Int {
    match op {
        0..=NO_SUCH_CONST => 1
        _ => 0
    }
}
"#;
        let err_range = parse(neg_range).expect_err("unresolved const range must fail closed");
        assert!(
            err_range.message.contains("unresolved constant"),
            "unexpected error: {}",
            err_range.message
        );
    }

    #[test]
    fn z3_list_bool_indexing_well_sorted_in_not_and_if_and_bindings() {
        let src = r#"
pub fn check_bool_list_z3(visited List[Bool], flags List[Bool], idx Int, ok Bool) Int
    requires idx >= 0 && idx < len(visited) && idx < len(flags)
    ensures result >= 0
{
    var acc = 0
    if !visited[idx] {
        acc = acc + 1
    }
    if visited[idx] && ok {
        acc = acc + 2
    }
    let b = flags[idx]
    if !b || flags[idx] == true {
        acc = acc + 3
    }
    if flags[idx] == ok {
        acc = acc + 4
    }
    acc
}
"#;
        let prog = parse(src).expect("parse bool list z3 test");
        let rep = taut_verify::checker::check_program_with_options(&prog, true, true);
        assert!(
            rep.ok,
            "List[Bool] indexing in !, &&, ||, if, let, == must never trigger Z3 sort mismatch: {:?}",
            rep.diagnostics
        );
        // Also force an L1-Z3 query directly on a non-L0 property involving `!visited[idx]` and `visited[idx]`:
        let src_l1 = r#"
pub pure fn bool_list_l1_tautology(visited List[Bool], i Int) Int
    requires i >= 0 && i < len(visited)
    ensures result == 1
{
    if visited[i] {
        1
    } else if !visited[i] {
        1
    } else {
        0
    }
}
"#;
        let prog_l1 = parse(src_l1).expect("parse bool_list_l1_tautology");
        let rep_l1 = taut_verify::checker::check_program_with_options(&prog_l1, true, true);
        assert!(
            rep_l1.ok,
            "L1 Z3 query on visited[i] / !visited[i] must prove cleanly without Sort mismatch: {:?}",
            rep_l1.diagnostics
        );
    }

    #[test]
    fn l0_bitpack_if_match_branch_join_and_masked_rhs_ensures() {
        let pos_src = r#"
type Reg5 = Int where self >= 0 && self <= 31
type Cond4 = Int where self >= 0 && self <= 15

// Item 6a-1: Expression-level `let base = if is_f64 { C1 } else { C2 }` branch join (`m1 & m2`, `p1 | p2`)
pub pure fn enc_fp_add(is_f64 Bool, rd Reg5, rn Reg5, rm Reg5) UInt32
    ensures (((result as Int) >> 16) & 31) == rm
    ensures (((result as Int) >> 5) & 31) == rn
    ensures ((result as Int) & 31) == rd
{
    let base = if is_f64 { 0x1e602800 } else { 0x1e202800 }
    (base | (rm << 16) | (rn << 5) | rd) as UInt32
}

// Item 6a-2: Statement-level `var base = 0; if is_f64 { base = C1 } else { base = C2 }`
pub fn enc_fp_sub_stmt(is_f64 Bool, rd Reg5, rn Reg5, rm Reg5) UInt32
    ensures (((result as Int) >> 16) & 31) == rm
    ensures (((result as Int) >> 5) & 31) == rn
    ensures ((result as Int) & 31) == rd
{
    var base = 0
    if is_f64 {
        base = 0x1e603800
    } else {
        base = 0x1e203800
    }
    (base | (rm << 16) | (rn << 5) | rd) as UInt32
}

// Item 6b-1: Direct masked compound expression on ensures RHS (including negative signed `rel_insts`)
pub pure fn enc_b_cond_direct(cond Cond4, rel_insts Int) UInt32
    requires rel_insts >= -262144 && rel_insts <= 262143
    ensures (((result as Int) >> 5) & 524287) == (rel_insts & 524287)
    ensures ((result as Int) & 15) == cond
{
    (0x54000000 | ((rel_insts & 524287) << 5) | cond) as UInt32
}

// Item 6b-2: Intermediate `let imm19 = rel_insts & 524287` alias unpacked against `(rel_insts & 524287)`
pub pure fn enc_b_cond_let(cond Cond4, rel_insts Int) UInt32
    requires rel_insts >= -262144 && rel_insts <= 262143
    ensures (((result as Int) >> 5) & 524287) == (rel_insts & 524287)
    ensures ((result as Int) & 15) == cond
{
    let imm19 = rel_insts & 524287
    (0x54000000 | (imm19 << 5) | cond) as UInt32
}
"#;
        let prog = parse(pos_src).expect("parse item 6 positive bitpack suite");
        let rep = taut_verify::checker::check_program_with_options(&prog, true, true);
        assert!(
            rep.ok,
            "all item 6 bitpack functions must verify cleanly: {:?}",
            rep.diagnostics
        );
        let non_l0: Vec<_> = rep
            .proofs
            .iter()
            .filter(|p| p.tier != ProofTier::L0Fast)
            .collect();
        assert!(
            non_l0.is_empty(),
            "expected 100% L0Fast for branch-joined opcode masks and masked RHS ensures, got: {:?}",
            non_l0
        );

        // Soundness negative control 1: overlapping opcode in else branch clobbers bit 0 of `rd`!
        let neg_overlap = r#"
type Reg5 = Int where self >= 0 && self <= 31
pub pure fn bad_overlap(is_f64 Bool, rd Reg5, rn Reg5) UInt32
    ensures ((result as Int) & 31) == rd
{
    let base = if is_f64 { 0x1e602800 } else { 0x1e202801 }
    (base | (rn << 5) | rd) as UInt32
}
"#;
        let rep_neg1 = taut_verify::checker::check_program_with_options(
            &parse(neg_overlap).expect("parse neg_overlap"),
            true,
            true,
        );
        assert!(
            !rep_neg1.ok,
            "overlapping opcode bit 0 in else branch MUST NOT falsely verify!"
        );

        // Soundness negative control 2: wrong shift in masked RHS ensures MUST fail closed!
        let neg_shift = r#"
type Cond4 = Int where self >= 0 && self <= 15
pub pure fn bad_b_cond_shift(cond Cond4, rel_insts Int) UInt32
    requires rel_insts >= -262144 && rel_insts <= 262143
    ensures (((result as Int) >> 6) & 524287) == (rel_insts & 524287)
{
    let imm19 = rel_insts & 524287
    (0x54000000 | (imm19 << 5) | cond) as UInt32
}
"#;
        let rep_neg2 = taut_verify::checker::check_program_with_options(
            &parse(neg_shift).expect("parse neg_shift"),
            true,
            true,
        );
        assert!(
            !rep_neg2.ok,
            "wrong shift `>> 6` vs `<< 5` in masked RHS ensures MUST fail closed!"
        );
    }

    #[test]
    fn round5_a5_multistmt_hygienic_quote_expr_macro_penetrates_l0fast_bitpack() {
        let pos_src = r#"
type Reg5 = Int where self >= 0 && self <= 31
type Cond4 = Int where self >= 0 && self <= 15

macro a64_fp3_multi(is_f64, c64, c32, rd, rn, rm) {
    quote expr {
        let base = if is_f64 { c64 } else { c32 }
        let hi = rm << 16
        let mid = rn << 5
        (base | hi | mid | rd) as UInt32
    }
}

macro a64_bcond_multi(cond, rel) {
    quote expr {
        let imm19 = rel & 524287
        let shifted = imm19 << 5
        (0x54000000 | shifted | cond) as UInt32
    }
}

pub pure fn enc_fp_add_macro(is_f64 Bool, rd Reg5, rn Reg5, rm Reg5) UInt32
    ensures (((result as Int) >> 16) & 31) == rm
    ensures (((result as Int) >> 5) & 31) == rn
    ensures ((result as Int) & 31) == rd
{
    a64_fp3_multi!(is_f64, 0x1e602800, 0x1e202800, rd, rn, rm)
}

pub pure fn enc_b_cond_macro(cond Cond4, rel_insts Int) UInt32
    requires rel_insts >= -262144 && rel_insts <= 262143
    ensures (((result as Int) >> 5) & 524287) == (rel_insts & 524287)
    ensures ((result as Int) & 15) == cond
{
    a64_bcond_multi!(cond, rel_insts)
}
"#;
        let prog = parse(pos_src).expect("parse multistmt quote expr macro");
        let rep = taut_verify::checker::check_program_with_options(&prog, true, true);
        assert!(
            rep.ok,
            "multi-statement hygienic quote expr macro must verify cleanly: {:?}",
            rep.diagnostics
        );
        let non_l0: Vec<_> = rep
            .proofs
            .iter()
            .filter(|p| p.tier != ProofTier::L0Fast)
            .collect();
        assert!(
            non_l0.is_empty(),
            "multi-statement quote expr macro MUST discharge 100% in L0Fast (0 Z3), got: {:?}",
            non_l0
        );

        // Soundness negative control: overlapping opcode bit inside macro block MUST fail closed!
        let neg_src = r#"
type Reg5 = Int where self >= 0 && self <= 31
macro bad_macro(is_f64, rd, rn) {
    quote expr {
        let base = if is_f64 { 0x1e602800 } else { 0x1e202801 }
        (base | (rn << 5) | rd) as UInt32
    }
}
pub pure fn enc_bad(is_f64 Bool, rd Reg5, rn Reg5) UInt32
    ensures ((result as Int) & 31) == rd
{
    bad_macro!(is_f64, rd, rn)
}
"#;
        let rep_neg = taut_verify::checker::check_program_with_options(
            &parse(neg_src).expect("parse neg macro"),
            true,
            true,
        );
        assert!(
            !rep_neg.ok,
            "overlapping opcode inside multi-statement macro MUST NOT falsely verify!"
        );
    }

    #[test]
    fn scope_leak_undefined_ident_and_field_compound_assign_soundness_matrix() {
        // 1. Positive control: valid sibling loops, valid record field `=`/`+=`/`/=`, `size_of`/`offset_of`,
        //    quantifiers, `result` in `ensures`, and nested record field mutation all verify cleanly.
        let pos_src = r#"
pub enum Color { Red, Blue }
pub record Inner { count Int }
pub record Stats { folded_consts Int, inner Inner, ratio Float }

pub fn valid_sibling_loops_and_fields(inout stats Stats, n Int, d Int) Int
    requires n >= 0 && n <= 10
    requires d != 0
    ensures result >= 0
{
    var i = 0
    while i < n {
        let extra = i + 1
        stats.folded_consts += extra
        i += 1
    }
    var j = 0
    while j < n {
        let extra = j + 2
        stats.inner.count += extra
        j += 1
    }
    stats.folded_consts /= d
    stats.ratio += 1.5
    let _sz = size_of[Stats]()
    let _al = align_of[Stats]()
    let _off = offset_of(Stats, "folded_consts")
    let _c = Color.Red
    var acc = 0
    for k in 0..n invariant acc >= 0 {
        let local_k = k
        acc += local_k
    }
    acc
}
"#;
        let pos_rep = check_program(&parse(pos_src).expect("parse positive matrix"));
        assert!(
            pos_rep.ok,
            "valid sibling loops and field assignments must pass: {:?}",
            pos_rep.diagnostics
        );

        // 2. Negative controls: lexical scope leaks across EVERY block boundary MUST emit E0201!
        let scope_leaks: &[(&str, &str)] = &[
            (
                "sibling_while_loop",
                r#"
pub fn f(n Int) Int {
    var i = 0
    while i < n {
        let extra = i + 1
        i += 1
    }
    var ai = 0
    while ai < extra {
        ai += 1
    }
    ai
}
"#,
            ),
            (
                "sibling_for_loop",
                r#"
pub fn f(n Int) Int {
    for k in 0..n {
        let local_k = k + 1
    }
    local_k
}
"#,
            ),
            (
                "if_branch_leak",
                r#"
pub fn f(flag Bool) Int {
    if flag {
        let inner = 42
    }
    inner
}
"#,
            ),
            (
                "match_arm_leak",
                r#"
pub fn f(x Option[Int]) Int {
    match x {
        Some(v) => { let y = v + 1 }
        None => {}
    }
    y
}
"#,
            ),
            (
                "block_expr_leak",
                r#"
pub fn f() Int {
    { let secret = 7 }
    secret
}
"#,
            ),
            (
                "mutate_block_leak",
                r#"
pub record Box1 { v Int }
pub fn f(inout b Box1) Int {
    mutate b {
        let tmp = 1
        b.v += tmp
    }
    tmp
}
"#,
            ),
            (
                "defer_block_leak",
                r#"
pub fn f() Int {
    defer { let d = 1 }
    d
}
"#,
            ),
            (
                "ghost_block_leak",
                r#"
pub fn f() Int {
    ghost { let g = 1 }
    g
}
"#,
            ),
            (
                "totally_undefined_ident_expr",
                r#"
pub fn f() Int { no_such_var + 1 }
"#,
            ),
            (
                "undefined_ident_assign_and_compound",
                r#"
pub fn f() { no_such_var += 1 }
"#,
            ),
            (
                "undefined_ident_field_assign",
                r#"
pub fn f() { no_such_rec.x += 1 }
"#,
            ),
            (
                "undefined_ident_index_assign",
                r#"
pub fn f() { no_such_list[0] = 1 }
"#,
            ),
            (
                "undefined_ident_in_requires",
                r#"
pub fn f(x Int) Int
    requires phantom > 0
{ x }
"#,
            ),
            (
                "undefined_ident_in_ensures",
                r#"
pub fn f(x Int) Int
    ensures result == phantom
{ x }
"#,
            ),
            (
                "undefined_ident_in_while_invariant",
                r#"
pub fn f(n Int) Int {
    var i = 0
    while i < n invariant phantom >= 0 {
        i += 1
    }
    i
}
"#,
            ),
        ];
        for (label, src) in scope_leaks {
            let rep = check_program(&parse(src).unwrap_or_else(|e| panic!("parse {}: {:?}", label, e)));
            assert!(
                !rep.ok && rep.diagnostics.iter().any(|d| d.code == "E0201"),
                "scope/ident negative control `{}` MUST fail with E0201, got: {:?}",
                label,
                rep.diagnostics
            );
        }

        // 3. Negative controls: unknown fields on direct `=`, compound `op=`, nested `a.b.c += 1`,
        //    non-record field assign, and unknown enum variant MUST emit E0206!
        let bad_fields: &[(&str, &str)] = &[
            (
                "compound_add_unknown_field",
                r#"
pub record Stats { folded_consts Int }
pub fn f(inout stats Stats) { stats.const_folded += 1 }
"#,
            ),
            (
                "compound_sub_unknown_field",
                r#"
pub record Stats { folded_consts Int }
pub fn f(inout stats Stats) { stats.const_folded -= 1 }
"#,
            ),
            (
                "compound_bitor_unknown_field",
                r#"
pub record Stats { folded_consts Int }
pub fn f(inout stats Stats) { stats.const_folded |= 1 }
"#,
            ),
            (
                "plain_set_unknown_field",
                r#"
pub record Stats { folded_consts Int }
pub fn f(inout stats Stats) { stats.const_folded = 1 }
"#,
            ),
            (
                "nested_compound_unknown_field",
                r#"
pub record Inner { ok Int }
pub record Outer { inner Inner }
pub fn f(inout o Outer) { o.inner.missing += 1 }
"#,
            ),
            (
                "non_record_field_assign",
                r#"
pub fn f(inout x Int) { x.foo += 1 }
"#,
            ),
            (
                "unknown_enum_variant",
                r#"
pub enum Color { Red, Blue }
pub fn f() Color { Color.Purple }
"#,
            ),
        ];
        for (label, src) in bad_fields {
            let rep = check_program(&parse(src).unwrap_or_else(|e| panic!("parse {}: {:?}", label, e)));
            assert!(
                !rep.ok && rep.diagnostics.iter().any(|d| d.code == "E0206"),
                "field negative control `{}` MUST fail with E0206, got: {:?}",
                label,
                rep.diagnostics
            );
        }

        // 4. Negative controls: record field type mismatch (`E0205`) & field `/=` div-by-zero (`E0430`)!
        let field_type_err = r#"
pub record Stats { folded_consts Int }
pub fn f(inout stats Stats) { stats.folded_consts += "bad" }
"#;
        let rep_ty = check_program(&parse(field_type_err).unwrap());
        assert!(
            !rep_ty.ok && rep_ty.diagnostics.iter().any(|d| d.code == "E0205"),
            "field compound type mismatch MUST fail with E0205, got: {:?}",
            rep_ty.diagnostics
        );

        let field_div_zero = r#"
pub record Stats { folded_consts Int }
pub fn f(inout stats Stats, d Int) { stats.folded_consts /= d }
"#;
        let rep_div = check_program(&parse(field_div_zero).unwrap());
        assert!(
            !rep_div.ok && rep_div.diagnostics.iter().any(|d| d.code == "E0430"),
            "unguarded field `/=` MUST fail with E0430, got: {:?}",
            rep_div.diagnostics
        );
    }

    #[test]
    fn standalone_resolve_pass_rejects_unknown_types_record_lits_and_unit_as_int() {
        // 1. Unknown type names across EVERY AST position MUST fail closed with E0201!
        let unknown_types: &[(&str, &str)] = &[
            ("unknown_param_ty", "pub fn f(x NoSuchType) Int { 0 }\n"),
            ("unknown_ret_ty", "pub fn f() NoSuchType { 0 }\n"),
            ("unknown_record_field_ty", "pub record R { x NoSuchType }\n"),
            ("unknown_enum_payload_ty", "pub enum E { A(NoSuchType) }\n"),
            ("unknown_type_alias_base", "pub type Alias = NoSuchType\n"),
            ("unknown_let_ty", "pub fn f() Int { let x NoSuchType = 1; 0 }\n"),
            ("unknown_cast_ty", "pub fn f(x Int) Int { x as NoSuchType; 0 }\n"),
            ("unknown_record_lit", "pub fn f() Int { let _r = NoSuchRec { a = 1 }; 0 }\n"),
        ];
        for (label, src) in unknown_types {
            let prog = parse(src).unwrap_or_else(|e| panic!("parse {}: {:?}", label, e));
            let rrep = taut_verify::resolve::resolve_program(&prog);
            assert!(
                rrep.diagnostics.iter().any(|d| d.code == "E0201"),
                "standalone resolve_program `{}` MUST emit E0201, got: {:?}",
                label,
                rrep.diagnostics
            );
            let rep = check_program(&prog);
            assert!(
                !rep.ok && rep.diagnostics.iter().any(|d| d.code == "E0201"),
                "check_program `{}` MUST fail with E0201, got: {:?}",
                label,
                rep.diagnostics
            );
        }

        // 2. Unit-returning fn / tail-less block MUST NOT silently unify with `Int` via `"Any"`!
        let unit_as_int = r#"
pub fn noop() {}
pub fn bad_unit_bind() Int {
    let x Int = noop()
    x
}
"#;
        let rep_u = check_program(&parse(unit_as_int).unwrap());
        assert!(
            !rep_u.ok && rep_u.diagnostics.iter().any(|d| d.code == "E0205"),
            "assigning Unit-returning fn to `Int` MUST fail with E0205 (no silent Any), got: {:?}",
            rep_u.diagnostics
        );

        let block_unit_as_int = r#"
pub fn bad_block_unit() Int {
    let x Int = { let _a = 1 }
    x
}
"#;
        let rep_bu = check_program(&parse(block_unit_as_int).unwrap());
        assert!(
            !rep_bu.ok && rep_bu.diagnostics.iter().any(|d| d.code == "E0205"),
            "assigning tail-less Unit block to `Int` MUST fail with E0205, got: {:?}",
            rep_bu.diagnostics
        );

        // 3. Positive control: diverging `if` branch + valid `Unit` / `()` return + generic params pass cleanly!
        let pos_src = r#"
pub fn noop() {}
pub fn diverging_if(flag Bool) Int {
    let x Int = if flag { return 1 } else { 2 }
    noop()
    x
}
pub fn generic_id[T](v T) T { v }
"#;
        let rep_pos = check_program(&parse(pos_src).unwrap());
        assert!(
            rep_pos.ok,
            "valid Unit/diverging-if/generic code must pass cleanly: {:?}",
            rep_pos.diagnostics
        );
    }
