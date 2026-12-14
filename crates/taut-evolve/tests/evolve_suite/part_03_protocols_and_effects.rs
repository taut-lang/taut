use taut_evolve::*;
use taut_syntax::*;


    #[test]
    fn round6_6_nested_existing_field_allow_loss_honored_in_law2_and_protects_siblings() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
pub record Line {
    @evolve.field(1) qty Int
    @evolve.field(2) token Int
}

@evolve.schema("shop.Order")
pub record Order {
    @evolve.field(1) line Line
}
"#,
        )
        .unwrap();

        // Positive: `allow_loss(n.line.token)` exempts ONLY `token` in Law 2 while preserving `qty` -> MUST pass!
        let v2_ok = parse(
            r#"
import taut_evolve.evolve
pub record Line {
    @evolve.field(1) qty Int
    @evolve.field(2) token Int
}

@evolve.schema("shop.Order")
pub record Order {
    @evolve.field(1) line Line
}

@evolve.migration(entity = "Order", from = "v1", to = "v2", down = down)
pub pure fn up(o Order@v1) Order@v2 {
        Order@v2 { line = Line { qty = o.line.qty, token = o.line.token } }
    }
@evolve.allow_loss(n.line.token)
pub pure fn down(n Order@v2) Order@v1 {
        Order@v1 { line = Line { qty = n.line.qty, token = 0 } }
    }
"#,
        )
        .unwrap();
        let rep_ok = check_evolution(&v1, &v2_ok);
        assert!(
            rep_ok.safe_to_release,
            "allow_loss(n.line.token) must allow zeroing token in Law 2 while keeping qty: {:?}",
            rep_ok
        );

        // Negative: with `allow_loss(n.line.token)`, zeroing sibling `qty` too MUST fail Law 2!
        let v2_drops_qty = parse(
            r#"
import taut_evolve.evolve
pub record Line {
    @evolve.field(1) qty Int
    @evolve.field(2) token Int
}

@evolve.schema("shop.Order")
pub record Order {
    @evolve.field(1) line Line
}

@evolve.migration(entity = "Order", from = "v1", to = "v2", down = down)
pub pure fn up(o Order@v1) Order@v2 {
        Order@v2 { line = Line { qty = o.line.qty, token = o.line.token } }
    }
@evolve.allow_loss(n.line.token)
pub pure fn down(n Order@v2) Order@v1 {
        Order@v1 { line = Line { qty = 0, token = 0 } }
    }
"#,
        )
        .unwrap();
        let rep_drops = check_evolution(&v1, &v2_drops_qty);
        assert!(
            !rep_drops.safe_to_release,
            "allow_loss(n.line.token) must NOT exempt sibling field line.qty in Law 2: {:?}",
            rep_drops
        );
        let lens_drops = rep_drops.entities[0].lens_verified.as_ref().unwrap();
        assert!(!lens_drops.roundtrip_proved, "{:?}", lens_drops);
    }


    #[test]
    fn round7_1_lhs_int_literal_arithmetic_preserves_rhs_int64_eq_dispatch() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("calc.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        let make_v2 = |expr: &str, expected: i64| {
            parse(&format!(
                r#"
import taut_evolve.evolve
impl Eq for Int {{
    pure fn eq(self, other Int) Bool {{ false }}
}}

impl Eq for Int64 {{
    pure fn eq(self, other Int64) Bool {{ true }}
}}

pub pure fn compute() Int {{
    let a Int64 = 3
    let b = {expr}
    if b.eq(b) {{ 7 }} else {{ 0 }}
}}

@evolve.schema("calc.Box")
pub record Box {{
    @evolve.field(1) v Int
    @evolve.field(2) flag Int where self == {expected}
}}

@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{
        Box@v2 {{ v = o.v, flag = compute() }}
    }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{
        Box@v1 {{ v = n.v }}
    }}
"#
            ))
            .unwrap()
        };

        // `1 + a` (with `a: Int64`) has runtime type `Int64`, so `b.eq(b)` calls `Int64.eq` -> `7`!
        let rep_wrong = check_evolution(&v1, &make_v2("1 + a", 0));
        assert!(
            !rep_wrong.safe_to_release,
            "1 + (a: Int64) must NOT prove flag == 0 (runtime calls Int64.eq -> 7): {:?}",
            rep_wrong
        );
        let rep_right = check_evolution(&v1, &make_v2("1 + a", 7));
        assert!(
            rep_right.safe_to_release,
            "1 + (a: Int64) must prove flag == 7 matching JIT & LLVM AOT: {:?}",
            rep_right
        );

        // Control: `a + 1` also has runtime type `Int64` -> `7` (rejects `0`).
        assert!(check_evolution(&v1, &make_v2("a + 1", 7)).safe_to_release);
        assert!(!check_evolution(&v1, &make_v2("a + 1", 0)).safe_to_release);
    }


    #[test]
    fn round7_2_record_and_enum_alias_eq_dispatch_matches_runtime() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("alias.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        let make_v2 = |ann: &str, expected: i64| {
            parse(&format!(
                r#"
import taut_evolve.evolve
pub record R {{
    x Int
}}

pub type RR = R

impl Eq for R {{
    pure fn eq(self, other R) Bool {{ false }}
}}

impl Eq for RR {{
    pure fn eq(self, other RR) Bool {{ true }}
}}

pub pure fn compute() Int {{
    let a {ann} = R {{ x = 3 }}
    if a.eq(a) {{ 7 }} else {{ 0 }}
}}

@evolve.schema("alias.Box")
pub record Box {{
    @evolve.field(1) v Int
    @evolve.field(2) flag Int where self == {expected}
}}

@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{
        Box@v2 {{ v = o.v, flag = compute() }}
    }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{
        Box@v1 {{ v = n.v }}
    }}
"#
            ))
            .unwrap()
        };

        // `let a RR = R { x = 3 }; a.eq(a)` dispatches to `RR.eq` -> `7` (rejects `0`)!
        let rep_rr_wrong = check_evolution(&v1, &make_v2("RR", 0));
        assert!(
            !rep_rr_wrong.safe_to_release,
            "alias RR receiver must NOT dispatch to R.eq (0): {:?}",
            rep_rr_wrong
        );
        let rep_rr_right = check_evolution(&v1, &make_v2("RR", 7));
        assert!(
            rep_rr_right.safe_to_release,
            "alias RR receiver must dispatch to RR.eq (7): {:?}",
            rep_rr_right
        );

        // Control: `let a R = R { x = 3 }; a.eq(a)` dispatches to `R.eq` -> `0` (rejects `7`)!
        assert!(check_evolution(&v1, &make_v2("R", 0)).safe_to_release);
        assert!(!check_evolution(&v1, &make_v2("R", 7)).safe_to_release);
    }


    #[test]
    fn round7_3_scalar_to_record_slot_upgrade_blocks_silent_v2_loss_and_allows_lossless_or_policy()
    {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("shop.Order")
pub record Order {
    @evolve.field(1) line Int
}
"#,
        )
        .unwrap();

        // Negative 1: scalar `line: Int` -> record `line: Line { value Int, note Text }` with
        // `reup` resetting `note = ""` and NO `retain` or `allow_loss` -> MUST FAIL!
        let v2_lossy_reup = parse(
            r#"
import taut_evolve.evolve
pub record Line {
    @evolve.field(1) value Int
    @evolve.field(2) note Text
}

@evolve.schema("shop.Order")
pub record Order {
    @evolve.field(1) line Line
}

@evolve.migration(entity = "Order", from = "v1", to = "v2", down = down, reup = reup)
pub pure fn up(o Order@v1) Order@v2 {
        Order@v2 { line = Line { value = o.line, note = "" } }
    }
pub pure fn down(n Order@v2) Order@v1 {
        Order@v1 { line = n.line.value }
    }
pub pure fn reup(cur Order@v1) Order@v2 {
        Order@v2 { line = Line { value = cur.line, note = "" } }
    }
"#,
        )
        .unwrap();
        let rep_lossy_reup = check_evolution(&v1, &v2_lossy_reup);
        assert!(
            !rep_lossy_reup.safe_to_release,
            "scalar->record slot upgrade silently dropping Line.note in reup must fail: {:?}",
            rep_lossy_reup
        );
        let lens_lossy_reup = rep_lossy_reup.entities[0].lens_verified.as_ref().unwrap();
        assert_eq!(lens_lossy_reup.reup_proved, Some(false), "{:?}", lens_lossy_reup);

        // Negative 2: SAME without `reup` (`up` + `down` only) -> MUST ALSO FAIL!
        let v2_lossy_no_reup = parse(
            r#"
import taut_evolve.evolve
pub record Line {
    @evolve.field(1) value Int
    @evolve.field(2) note Text
}

@evolve.schema("shop.Order")
pub record Order {
    @evolve.field(1) line Line
}

@evolve.migration(entity = "Order", from = "v1", to = "v2", down = down)
pub pure fn up(o Order@v1) Order@v2 {
        Order@v2 { line = Line { value = o.line, note = "" } }
    }
pub pure fn down(n Order@v2) Order@v1 {
        Order@v1 { line = n.line.value }
    }
"#,
        )
        .unwrap();
        let rep_lossy_no_reup = check_evolution(&v1, &v2_lossy_no_reup);
        assert!(
            !rep_lossy_no_reup.safe_to_release,
            "scalar->record slot upgrade silently dropping Line.note without reup must fail: {:?}",
            rep_lossy_no_reup
        );

        // Negative 3: SAME with a non-Option `archive Dummy { tag Int }` -> MUST ALSO FAIL!
        let v2_lossy_non_opt_arch = parse(
            r#"
import taut_evolve.evolve
pub record Line {
    @evolve.field(1) value Int
    @evolve.field(2) note Text
}

@evolve.schema("shop.Order")
pub record Order {
    @evolve.field(1) line Line
}

@evolve.archive
pub record Dummy {
        tag Int
    }
@evolve.migration(entity = "Order", from = "v1", to = "v2", down = down, reup = reup)
pub pure fn up(o Order@v1) (Order@v2, Dummy) {
        (Order@v2 { line = Line { value = o.line, note = "" } }, Dummy { tag = 0 })
    }
pub pure fn down(n Order@v2, a Dummy) Order@v1 {
        Order@v1 { line = n.line.value }
    }
pub pure fn reup(cur Order@v1, prev Dummy) (Order@v2, Dummy) {
        (Order@v2 { line = Line { value = cur.line, note = "" } }, prev)
    }
"#,
        )
        .unwrap();
        let rep_lossy_arch = check_evolution(&v1, &v2_lossy_non_opt_arch);
        assert!(
            !rep_lossy_arch.safe_to_release,
            "scalar->record slot upgrade with non-Option archive silently dropping Line.note must fail: {:?}",
            rep_lossy_arch
        );

        // Positive 1: explicit `retain(n.line.note)` + `reup` restoring `note` -> MUST PASS!
        let v2_retained = parse(
            r#"
import taut_evolve.evolve
pub record Line {
    @evolve.field(1) value Int
    @evolve.field(2) note Text
}

@evolve.schema("shop.Order")
pub record Order {
    @evolve.field(1) line Line
}

@evolve.migration(entity = "Order", from = "v1", to = "v2", down = down, reup = reup)
pub pure fn up(o Order@v1) Order@v2 {
        Order@v2 { line = Line { value = o.line, note = "" } }
    }
@evolve.retain(n.line.note)
pub pure fn down(n Order@v2) Order@v1 {
        Order@v1 { line = n.line.value }
    }
pub pure fn reup(cur Order@v1, retained_line_note Text) Order@v2 {
        Order@v2 { line = Line { value = cur.line, note = retained_line_note } }
    }
"#,
        )
        .unwrap();
        let rep_retained = check_evolution(&v1, &v2_retained);
        assert!(
            rep_retained.safe_to_release,
            "scalar->record with retain(n.line.note) restored by reup must pass: {:?}",
            rep_retained
        );

        // Positive 2: explicit `allow_loss(n.line.note)` -> MUST PASS (and still protect `value`)!
        let v2_allow_loss = parse(
            r#"
import taut_evolve.evolve
pub record Line {
    @evolve.field(1) value Int
    @evolve.field(2) note Text
}

@evolve.schema("shop.Order")
pub record Order {
    @evolve.field(1) line Line
}

@evolve.migration(entity = "Order", from = "v1", to = "v2", down = down, reup = reup)
pub pure fn up(o Order@v1) Order@v2 {
        Order@v2 { line = Line { value = o.line, note = "" } }
    }
@evolve.allow_loss(n.line.note)
pub pure fn down(n Order@v2) Order@v1 {
        Order@v1 { line = n.line.value }
    }
pub pure fn reup(cur Order@v1) Order@v2 {
        Order@v2 { line = Line { value = cur.line, note = "" } }
    }
"#,
        )
        .unwrap();
        let rep_allow_loss = check_evolution(&v1, &v2_allow_loss);
        assert!(
            rep_allow_loss.safe_to_release,
            "scalar->record with allow_loss(n.line.note) must pass: {:?}",
            rep_allow_loss
        );

        // Positive 3: genuinely lossless single-field wrapper `Wrap { value Int }` -> MUST PASS
        // without requiring artificial `retain` or `allow_loss`!
        let v2_lossless_wrap = parse(
            r#"
import taut_evolve.evolve
pub record Wrap {
    @evolve.field(1) value Int
}

@evolve.schema("shop.Order")
pub record Order {
    @evolve.field(1) line Wrap
}

@evolve.migration(entity = "Order", from = "v1", to = "v2", down = down, reup = reup)
pub pure fn up(o Order@v1) Order@v2 {
        Order@v2 { line = Wrap { value = o.line } }
    }
pub pure fn down(n Order@v2) Order@v1 {
        Order@v1 { line = n.line.value }
    }
pub pure fn reup(cur Order@v1) Order@v2 {
        Order@v2 { line = Wrap { value = cur.line } }
    }
"#,
        )
        .unwrap();
        let rep_wrap = check_evolution(&v1, &v2_lossless_wrap);
        assert!(
            rep_wrap.safe_to_release,
            "lossless scalar->Wrap{{value}} upgrade must pass: {:?}",
            rep_wrap
        );
    }


    #[test]
    fn round7_4_duplicate_nested_field_slot_rejected_with_and_without_lens() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
pub record LineV1 {
    @evolve.field(1) qty Int
}

@evolve.schema("shop.Order")
pub record Order {
    @evolve.field(1) line LineV1
}
"#,
        )
        .unwrap();

        // Negative 1 (with lens): duplicate `@evolve.field(1)` on nested `LineV2` MUST fail schema check
        // before Z3 even when no policy mentions `LineV2`!
        let v2_dup_lens = parse(
            r#"
import taut_evolve.evolve
pub record LineV2 {
    @evolve.field(1) qty Int
    @evolve.field(1) note Int
}

@evolve.schema("shop.Order")
pub record Order {
    @evolve.field(1) line LineV2
}

@evolve.archive
pub record Saved {
        orig_qty Int
    }
@evolve.migration(entity = "Order", from = "v1", to = "v2", down = down, reup = reup)
pub pure fn up(o Order@v1) (Order@v2, Saved) {
        (Order@v2 { line = LineV2 { qty = o.line.qty, note = o.line.qty } }, Saved { orig_qty = o.line.qty })
    }
pub pure fn down(n Order@v2, a Saved) Order@v1 {
        Order@v1 { line = LineV1 { qty = a.orig_qty } }
    }
pub pure fn reup(cur Order@v1, prev Saved) (Order@v2, Saved) {
        (Order@v2 { line = LineV2 { qty = 0, note = cur.line.qty } }, Saved { orig_qty = cur.line.qty })
    }
"#,
        )
        .unwrap();
        let rep_dup_lens = check_evolution(&v1, &v2_dup_lens);
        assert!(
            !rep_dup_lens.safe_to_release,
            "duplicate @evolve.field(1) on nested LineV2 must be rejected: {:?}",
            rep_dup_lens
        );

        // Negative 2 (without lens): duplicate `@evolve.field(1)` on nested `Line` MUST fail HotfixCompatible!
        let v1_same = parse(
            r#"
import taut_evolve.evolve
pub record Line {
    @evolve.field(1) qty Int
}

@evolve.schema("shop.Order")
pub record Order {
    @evolve.field(1) line Line
}
"#,
        )
        .unwrap();
        let v2_dup_nolens = parse(
            r#"
import taut_evolve.evolve
pub record Line {
    @evolve.field(1) qty Int
    @evolve.field(1) note Int = 0
}

@evolve.schema("shop.Order")
pub record Order {
    @evolve.field(1) line Line
}
"#,
        )
        .unwrap();
        let rep_dup_nolens = check_evolution(&v1_same, &v2_dup_nolens);
        assert!(
            !rep_dup_nolens.safe_to_release,
            "duplicate @evolve.field(1) on nested record without lens must NOT be HotfixCompatible: {:?}",
            rep_dup_nolens
        );

        // Positive control: distinct `@evolve.field(2) note` + preserving `cur.line.qty` + `allow_loss(n.line.note)` passes!
        let v2_ok = parse(
            r#"
import taut_evolve.evolve
pub record LineV2 {
    @evolve.field(1) qty Int
    @evolve.field(2) note Int
}

@evolve.schema("shop.Order")
pub record Order {
    @evolve.field(1) line LineV2
}

@evolve.archive
pub record Saved {
        orig_qty Int
    }
@evolve.migration(entity = "Order", from = "v1", to = "v2", down = down, reup = reup)
pub pure fn up(o Order@v1) (Order@v2, Saved) {
        (Order@v2 { line = LineV2 { qty = o.line.qty, note = 0 } }, Saved { orig_qty = o.line.qty })
    }
@evolve.allow_loss(n.line.note)
pub pure fn down(n Order@v2, a Saved) Order@v1 {
        Order@v1 { line = LineV1 { qty = n.line.qty } }
    }
pub pure fn reup(cur Order@v1, prev Saved) (Order@v2, Saved) {
        (Order@v2 { line = LineV2 { qty = cur.line.qty, note = 0 } }, Saved { orig_qty = cur.line.qty })
    }
"#,
        )
        .unwrap();
        assert!(check_evolution(&v1, &v2_ok).safe_to_release);
    }


    #[test]
    fn round7_5_variant_allow_loss_consistent_between_law2_and_law3b_for_option_and_result() {
        // 1. Option[Int] with `allow_loss(n.x.Some)`: both `down` and `reup` collapsing `Some` -> `None`
        //    must pass BOTH Law 2 AND Law 3b!
        let v1_opt = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("opt.Box")
pub record Box {
    @evolve.field(1) x Option[Int]
}
"#,
        )
        .unwrap();
        let v2_opt_ok = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("opt.Box")
pub record Box {
    @evolve.field(1) x Option[Int]
}

@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down, reup = reup)
pub pure fn up(o Box@v1) Box@v2 {
        Box@v2 { x = o.x }
    }
@evolve.allow_loss(n.x.Some)
pub pure fn down(n Box@v2) Box@v1 {
        Box@v1 { x = None }
    }
pub pure fn reup(cur Box@v1) Box@v2 {
        Box@v2 { x = None }
    }
"#,
        )
        .unwrap();
        let rep_opt_ok = check_evolution(&v1_opt, &v2_opt_ok);
        assert!(
            rep_opt_ok.safe_to_release,
            "allow_loss(n.x.Some) must allow reup to collapse Some->None just like Law 2: {:?}",
            rep_opt_ok
        );
        let lens_opt_ok = rep_opt_ok.entities[0].lens_verified.as_ref().unwrap();
        assert!(lens_opt_ok.roundtrip_proved && lens_opt_ok.reup_proved == Some(true));

        // Sibling protection: with `allow_loss(n.x.Some)`, turning `None` into `Some(0)` in `reup` MUST fail!
        let v2_opt_bad_none = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("opt.Box")
pub record Box {
    @evolve.field(1) x Option[Int]
}

@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down, reup = reup)
pub pure fn up(o Box@v1) Box@v2 {
        Box@v2 { x = o.x }
    }
@evolve.allow_loss(n.x.Some)
pub pure fn down(n Box@v2) Box@v1 {
        Box@v1 { x = None }
    }
pub pure fn reup(cur Box@v1) Box@v2 {
        Box@v2 { x = Some(0) }
    }
"#,
        )
        .unwrap();
        let rep_opt_bad = check_evolution(&v1_opt, &v2_opt_bad_none);
        assert!(
            !rep_opt_bad.safe_to_release,
            "allow_loss(n.x.Some) must still protect None -> Some corruption in reup: {:?}",
            rep_opt_bad
        );

        // 2. Result[Int, Int] with `allow_loss(n.x.Err)`: both `down` and `reup` collapsing `Err` -> `Ok(0)`
        //    while preserving `Ok(v)` must pass BOTH Law 2 AND Law 3b!
        let v1_res = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("res.Box")
pub record Box {
    @evolve.field(1) x Result[Int, Int]
}
"#,
        )
        .unwrap();
        let v2_res_ok = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("res.Box")
pub record Box {
    @evolve.field(1) x Result[Int, Int]
}

@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down, reup = reup)
pub pure fn up(o Box@v1) Box@v2 {
        Box@v2 { x = o.x }
    }
@evolve.allow_loss(n.x.Err)
pub pure fn down(n Box@v2) Box@v1 {
        let mapped = match n.x {
            Ok(v) => Ok(v)
            Err(_) => Ok(0)
        }
        Box@v1 { x = mapped }
    }
pub pure fn reup(cur Box@v1) Box@v2 {
        let mapped = match cur.x {
            Ok(v) => Ok(v)
            Err(_) => Ok(0)
        }
        Box@v2 { x = mapped }
    }
"#,
        )
        .unwrap();
        let rep_res_ok = check_evolution(&v1_res, &v2_res_ok);
        assert!(
            rep_res_ok.safe_to_release,
            "allow_loss(n.x.Err) must allow reup to collapse Err->Ok(0) while preserving Ok: {:?}",
            rep_res_ok
        );

        // Sibling protection: corrupting `Ok(v)` to `Ok(0)` in `reup` MUST still fail!
        let v2_res_bad_ok = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("res.Box")
pub record Box {
    @evolve.field(1) x Result[Int, Int]
}

@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down, reup = reup)
pub pure fn up(o Box@v1) Box@v2 {
        Box@v2 { x = o.x }
    }
@evolve.allow_loss(n.x.Err)
pub pure fn down(n Box@v2) Box@v1 {
        let mapped = match n.x {
            Ok(v) => Ok(v)
            Err(_) => Ok(0)
        }
        Box@v1 { x = mapped }
    }
pub pure fn reup(cur Box@v1) Box@v2 {
        Box@v2 { x = Ok(0) }
    }
"#,
        )
        .unwrap();
        let rep_res_bad = check_evolution(&v1_res, &v2_res_bad_ok);
        assert!(
            !rep_res_bad.safe_to_release,
            "allow_loss(n.x.Err) must still protect Ok(v) in reup: {:?}",
            rep_res_bad
        );
    }


    #[test]
    fn round8_1_optional_archive_checks_reachable_some_and_catches_missing_order_guard() {
        let v1_src = include_str!("../../../../examples/evolution/order_v1.taut");
        let v2_src = include_str!("../../../../examples/evolution/order_v2.taut");
        let v1 = parse(v1_src).unwrap();
        let v2_guarded = parse(v2_src).unwrap();

        // Original repo example with `Some(a) if new.amount == 1` MUST pass!
        let rep_ok = check_evolution(&v1, &v2_guarded);
        assert!(
            rep_ok.safe_to_release,
            "original examples/evolution/order_v2.taut with `if new.amount == 1` guard must pass: {:?}",
            rep_ok
        );

        // Removing the `if new.amount == 1` guard loses V2 writes (e.g. amount=9) on rows
        // carrying `Some(LegacyZero { original_amount = 0 })` -> MUST fail!
        let v2_unguarded_src = v2_src.replace(
            "Some(a) if new.amount == 1 =>",
            "Some(a) =>",
        );
        assert_ne!(v2_unguarded_src, v2_src, "expected guard pattern in order_v2.taut");
        let v2_unguarded = parse(&v2_unguarded_src).unwrap();
        let rep_bad = check_evolution(&v1, &v2_unguarded);
        assert!(
            !rep_bad.safe_to_release,
            "deleting `if new.amount == 1` guard in order_v2.taut must fail V2 GetPut on reachable Some(a): {:?}",
            rep_bad
        );
        let lens_bad = rep_bad.entities[0].lens_verified.as_ref().unwrap();
        assert_eq!(lens_bad.reup_proved, Some(false), "{:?}", lens_bad);
    }


    #[test]
    fn round8_2_required_archive_verifies_all_v2_fields_even_with_wrapper_sibling() {
        // Case A: required `Stamp` archive alone must NOT skip V2 GetPut on `qty` (`0..=1` -> `0..=2`, down maps `2 -> 0`)!
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("inv.Item")
pub record Item {
    @evolve.field(1) qty Int where 0 <= self && self <= 1
}
"#,
        )
        .unwrap();
        let v2_stamp_only = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("inv.Item")
pub record Item {
    @evolve.field(1) qty Int where 0 <= self && self <= 2
}

@evolve.archive
pub record Stamp {
        v Int where self == 0
    }
@evolve.migration(entity = "Item", from = "v1", to = "v2", down = down)
pub pure fn up(o Item@v1) (Item@v2, Stamp) {
        (Item@v2 { qty = o.qty }, Stamp { v = 0 })
    }
pub pure fn down(n Item@v2, a Stamp) Item@v1 {
        let q = if n.qty == 2 { 0 } else { n.qty }
        Item@v1 { qty = q }
    }
"#,
        )
        .unwrap();
        let rep_stamp = check_evolution(&v1, &v2_stamp_only);
        assert!(
            !rep_stamp.safe_to_release,
            "required Stamp archive must NOT bypass V2 GetPut on qty=2->0: {:?}",
            rep_stamp
        );
        let lens_stamp = rep_stamp.entities[0].lens_verified.as_ref().unwrap();
        assert!(!lens_stamp.roundtrip_proved, "{:?}", lens_stamp);
        assert_eq!(lens_stamp.counterexample.get("qty").map(String::as_str), Some("2"));

        // Case B: adding a lossless wrapper on a sibling field `tag` alongside required `Stamp`
        // must STILL check `qty` and reject `qty=2`!
        let v1_two = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("inv.Item")
pub record Item {
    @evolve.field(1) qty Int where 0 <= self && self <= 1
    @evolve.field(2) tag Int
}
"#,
        )
        .unwrap();
        let v2_stamp_wrap = parse(
            r#"
import taut_evolve.evolve
pub record Wrap {
    @evolve.field(1) value Int
}

@evolve.schema("inv.Item")
pub record Item {
    @evolve.field(1) qty Int where 0 <= self && self <= 2
    @evolve.field(2) tag Wrap
}

@evolve.archive
pub record Stamp {
        v Int where self == 0
    }
@evolve.migration(entity = "Item", from = "v1", to = "v2", down = down)
pub pure fn up(o Item@v1) (Item@v2, Stamp) {
        (Item@v2 { qty = o.qty, tag = Wrap { value = o.tag } }, Stamp { v = 0 })
    }
pub pure fn down(n Item@v2, a Stamp) Item@v1 {
        let q = if n.qty == 2 { 0 } else { n.qty }
        Item@v1 { qty = q, tag = n.tag.value }
    }
"#,
        )
        .unwrap();
        let rep_wrap = check_evolution(&v1_two, &v2_stamp_wrap);
        assert!(
            !rep_wrap.safe_to_release,
            "required Stamp archive + lossless sibling wrapper must STILL reject qty=2->0: {:?}",
            rep_wrap
        );
        let lens_wrap = rep_wrap.entities[0].lens_verified.as_ref().unwrap();
        assert!(!lens_wrap.roundtrip_proved, "{:?}", lens_wrap);
        assert_eq!(lens_wrap.counterexample.get("qty").map(String::as_str), Some("2"));
    }


    #[test]
    fn round8_3_alias_eq_preserved_across_if_and_match_branches() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("branch.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        let make_v2 = |body: &str, expected: i64| {
            parse(&format!(
                r#"
import taut_evolve.evolve
pub record R {{
    x Int
}}

pub type RR = R

impl Eq for R {{
    pure fn eq(self, other R) Bool {{ false }}
}}

impl Eq for RR {{
    pure fn eq(self, other RR) Bool {{ true }}
}}

pub pure fn compute() Int {{
    let a RR = R {{ x = 3 }}
    let b R = R {{ x = 4 }}
    {body}
    if c.eq(c) {{ 7 }} else {{ 0 }}
}}

@evolve.schema("branch.Box")
pub record Box {{
    @evolve.field(1) v Int
    @evolve.field(2) flag Int where self == {expected}
}}

@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{
        Box@v2 {{ v = o.v, flag = compute() }}
    }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{
        Box@v1 {{ v = n.v }}
    }}
"#
            ))
            .unwrap()
        };

        // 1. `if false { a } else { b }` inherits `then` type `RR` -> `RR.eq` -> `7` (rejects `0`)!
        assert!(check_evolution(&v1, &make_v2("let c = if false { a } else { b }", 7)).safe_to_release);
        assert!(!check_evolution(&v1, &make_v2("let c = if false { a } else { b }", 0)).safe_to_release);

        // 2. `match false { true => a, false => b }` inherits first arm type `RR` -> `RR.eq` -> `7` (rejects `0`)!
        let match_expr = "let c = match false { true => a\n false => b }";
        assert!(check_evolution(&v1, &make_v2(match_expr, 7)).safe_to_release);
        assert!(!check_evolution(&v1, &make_v2(match_expr, 0)).safe_to_release);

        // 3. Reversed control: `if false { b } else { a }` inherits `then` type `R` -> `R.eq` -> `0` (rejects `7`)!
        assert!(check_evolution(&v1, &make_v2("let c = if false { b } else { a }", 0)).safe_to_release);
        assert!(!check_evolution(&v1, &make_v2("let c = if false { b } else { a }", 7)).safe_to_release);
    }


    #[test]
    fn round8_4_lensless_compat_uses_v2_declared_type_for_predicates() {
        // 1. Scalar `Int` -> `Int64 where self.eq(self)` with `Int.eq = true`, `Int64.eq = self > 0`
        let v1_int = parse(
            r#"
import taut_evolve.evolve
impl Eq for Int {
    pure fn eq(self, other Int) Bool { true }
}

impl Eq for Int64 {
    pure fn eq(self, other Int64) Bool { self > 0 }
}

@evolve.schema("pred.Num")
pub record Num {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();
        let v2_i64 = parse(
            r#"
import taut_evolve.evolve
impl Eq for Int {
    pure fn eq(self, other Int) Bool { true }
}

impl Eq for Int64 {
    pure fn eq(self, other Int64) Bool { self > 0 }
}

@evolve.schema("pred.Num")
pub record Num {
    @evolve.field(1) v Int64 where self.eq(self)
}
"#,
        )
        .unwrap();
        let rep_i64 = check_evolution(&v1_int, &v2_i64);
        assert!(
            !rep_i64.safe_to_release,
            "Int -> Int64 where self.eq(self) must NOT be HotfixCompatible when Int64.eq checks self > 0: {:?}",
            rep_i64
        );
        assert_eq!(rep_i64.entities[0].verdict, CompatVerdict::NarrowingBreaking);

        // 2. Record alias `R` -> `RR where self.eq(self)` with `R.eq = true`, `RR.eq = self.x > 0`
        let v1_rec = parse(
            r#"
import taut_evolve.evolve
pub record R {
    x Int
}

pub type RR = R

impl Eq for R {
    pure fn eq(self, other R) Bool { true }
}

impl Eq for RR {
    pure fn eq(self, other RR) Bool { self.x > 0 }
}

@evolve.schema("pred.Holder")
pub record Holder {
    @evolve.field(1) r R
}
"#,
        )
        .unwrap();
        let v2_rec = parse(
            r#"
import taut_evolve.evolve
pub record R {
    x Int
}

pub type RR = R

impl Eq for R {
    pure fn eq(self, other R) Bool { true }
}

impl Eq for RR {
    pure fn eq(self, other RR) Bool { self.x > 0 }
}

@evolve.schema("pred.Holder")
pub record Holder {
    @evolve.field(1) r RR where self.eq(self)
}
"#,
        )
        .unwrap();
        let rep_rec = check_evolution(&v1_rec, &v2_rec);
        assert!(
            !rep_rec.safe_to_release,
            "R -> RR where self.eq(self) must NOT be HotfixCompatible when RR.eq checks self.x > 0: {:?}",
            rep_rec
        );
        assert_eq!(rep_rec.entities[0].verdict, CompatVerdict::NarrowingBreaking);
    }


    #[test]
    fn round8_5_mixed_int_width_arithmetic_and_cmp_rejected_matching_e0205() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("mix.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        let make_v2 = |expr: &str| {
            parse(&format!(
                r#"
import taut_evolve.evolve
pub pure fn compute() Int {{
    let a Int64 = 4
    let b Int8 = 3
    ({expr}) as Int
}}

@evolve.schema("mix.Box")
pub record Box {{
    @evolve.field(1) v Int
    @evolve.field(2) out Int where self == 7
}}

@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{
        Box@v2 {{ v = o.v, out = compute() }}
    }}
@evolve.allow_loss(n.out)
pub pure fn down(n Box@v2) Box@v1 {{
        Box@v1 {{ v = n.v }}
    }}
"#
            ))
            .unwrap()
        };

        // Mixed explicit widths `Int64 + Int8` MUST be rejected (matching compiler E0205)!
        let rep_mixed = check_evolution(&v1, &make_v2("a + b"));
        assert!(
            !rep_mixed.safe_to_release,
            "mixed Int64 + Int8 must be rejected matching E0205: {:?}",
            rep_mixed
        );

        // Explicit cast `a + (b as Int64)` MUST pass!
        let rep_cast = check_evolution(&v1, &make_v2("a + (b as Int64)"));
        assert!(
            rep_cast.safe_to_release,
            "explicitly cast `a + (b as Int64)` must pass: {:?}",
            rep_cast
        );
    }


    #[test]
    fn round9_1_inductive_archive_invariant_blocks_multi_round_reup_data_loss() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("stage.Order")
pub record Order {
    @evolve.field(1) qty Int where self >= 1
}
"#,
        )
        .unwrap();

        // Negative 1: `up` sets stage = 0, each `reup` advances stage 0 -> 1 -> 2, and `down`
        // reverts `qty` to archived `orig` at `stage == 2` -> 2nd reup loses V2 write `qty = 9`!
        let v2_stage2_bug = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("stage.Order")
pub record Order {
    @evolve.field(1) qty Int where self >= 1
}

@evolve.archive
pub record Staged {
        stage Int where self >= 0
        orig Int where self >= 1
    }
@evolve.migration(entity = "Order", from = "v1", to = "v2", down = down, reup = reup)
pub pure fn up(o Order@v1) (Order@v2, Staged) {
        (Order@v2 { qty = o.qty }, Staged { stage = 0, orig = o.qty })
    }
pub pure fn down(n Order@v2, a Staged) Order@v1 {
        if a.stage == 2 {
            Order@v1 { qty = a.orig }
        } else {
            Order@v1 { qty = n.qty }
        }
    }
pub pure fn reup(cur Order@v1, prev Staged) (Order@v2, Staged) {
        let next_stage = if prev.stage < 2 { prev.stage + 1 } else { 2 }
        (Order@v2 { qty = cur.qty }, Staged { stage = next_stage, orig = prev.orig })
    }
"#,
        )
        .unwrap();
        let rep_bug = check_evolution(&v1, &v2_stage2_bug);
        assert!(
            !rep_bug.safe_to_release,
            "multi-round reup advancing stage 0->1->2 where stage==2 loses V2 writes must be rejected: {:?}",
            rep_bug
        );
        let lens_bug = rep_bug.entities[0].lens_verified.as_ref().unwrap();
        assert_eq!(lens_bug.reup_proved, Some(false), "{:?}", lens_bug);

        // Negative 2: trying to hide `stage == 2` by tightening archive predicate to `stage < 2`
        // MUST fail Law 3b archive induction (`prev.stage = 1 -> next_stage = 2` violates `stage < 2`)!
        let v2_fake_inv = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("stage.Order")
pub record Order {
    @evolve.field(1) qty Int where self >= 1
}

@evolve.archive
pub record Staged {
        stage Int where 0 <= self && self < 2
        orig Int where self >= 1
    }
@evolve.migration(entity = "Order", from = "v1", to = "v2", down = down, reup = reup)
pub pure fn up(o Order@v1) (Order@v2, Staged) {
        (Order@v2 { qty = o.qty }, Staged { stage = 0, orig = o.qty })
    }
pub pure fn down(n Order@v2, a Staged) Order@v1 {
        if a.stage == 2 {
            Order@v1 { qty = a.orig }
        } else {
            Order@v1 { qty = n.qty }
        }
    }
pub pure fn reup(cur Order@v1, prev Staged) (Order@v2, Staged) {
        let next_stage = if prev.stage < 2 { prev.stage + 1 } else { 2 }
        (Order@v2 { qty = cur.qty }, Staged { stage = next_stage, orig = prev.orig })
    }
"#,
        )
        .unwrap();
        assert!(
            !check_evolution(&v1, &v2_fake_inv).safe_to_release,
            "non-inductive archive invariant `stage < 2` must fail Law 3b archive validity"
        );

        // Positive control: `down` always preserves `n.qty` (inductively valid for all stages) -> passes!
        let v2_ok = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("stage.Order")
pub record Order {
    @evolve.field(1) qty Int where self >= 1
}

@evolve.archive
pub record Staged {
        stage Int where self >= 0
        orig Int where self >= 1
    }
@evolve.migration(entity = "Order", from = "v1", to = "v2", down = down, reup = reup)
pub pure fn up(o Order@v1) (Order@v2, Staged) {
        (Order@v2 { qty = o.qty }, Staged { stage = 0, orig = o.qty })
    }
pub pure fn down(n Order@v2, a Staged) Order@v1 {
        Order@v1 { qty = n.qty }
    }
pub pure fn reup(cur Order@v1, prev Staged) (Order@v2, Staged) {
        let next_stage = if prev.stage < 2 { prev.stage + 1 } else { 2 }
        (Order@v2 { qty = cur.qty }, Staged { stage = next_stage, orig = prev.orig })
    }
"#,
        )
        .unwrap();
        assert!(check_evolution(&v1, &v2_ok).safe_to_release);
    }


    #[test]
    fn round9_2_match_first_arm_pattern_binding_preserves_alias_eq() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("pat.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        let make_v2 = |expected: i64| {
            parse(&format!(
                r#"
import taut_evolve.evolve
pub record R {{
    x Int
}}

pub type RR = R

pub enum Payload {{
    Empty
    Value(RR)
}}

impl Eq for R {{
    pure fn eq(self, other R) Bool {{ false }}
}}

impl Eq for RR {{
    pure fn eq(self, other RR) Bool {{ true }}
}}

pub pure fn compute() Int {{
    let p = Payload.Empty
    let b R = R {{ x = 4 }}
    let c = match p {{
        Value(z) => z
        _ => b
    }}
    if c.eq(c) {{ 7 }} else {{ 0 }}
}}

@evolve.schema("pat.Box")
pub record Box {{
    @evolve.field(1) v Int
    @evolve.field(2) flag Int where self == {expected}
}}

@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{
        Box@v2 {{ v = o.v, flag = compute() }}
    }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{
        Box@v1 {{ v = n.v }}
    }}
"#
            ))
            .unwrap()
        };

        // First arm `Value(z) => z` binds `z: RR` -> static type of `c` is `RR` -> `RR.eq` -> `7`!
        assert!(
            check_evolution(&v1, &make_v2(7)).safe_to_release,
            "match first arm returning pattern-bound `z: RR` must prove flag == 7 matching JIT & AOT"
        );
        assert!(
            !check_evolution(&v1, &make_v2(0)).safe_to_release,
            "match first arm returning pattern-bound `z: RR` must reject flag == 0"
        );
    }


    #[test]
    fn round9_3_compound_lhs_int_literal_keeps_int_source_ty_for_eq_dispatch() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("cmp.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        let make_v2 = |expr: &str, expected: i64| {
            parse(&format!(
                r#"
import taut_evolve.evolve
impl Eq for Int {{
    pure fn eq(self, other Int) Bool {{ false }}
}}

impl Eq for Int8 {{
    pure fn eq(self, other Int8) Bool {{ true }}
}}

pub pure fn compute() Int {{
    let a Int8 = 3
    let b = {expr}
    if b.eq(b) {{ 7 }} else {{ 0 }}
}}

@evolve.schema("cmp.Box")
pub record Box {{
    @evolve.field(1) v Int
    @evolve.field(2) flag Int where self == {expected}
}}

@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{
        Box@v2 {{ v = o.v, flag = compute() }}
    }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{
        Box@v1 {{ v = n.v }}
    }}
"#
            ))
            .unwrap()
        };

        // `(1 + 2) + a` (with `a: Int8`) keeps static type `Int` in `lower_interfaces.rs` -> `Int.eq` -> `0`!
        assert!(
            check_evolution(&v1, &make_v2("(1 + 2) + a", 0)).safe_to_release,
            "`(1 + 2) + (a: Int8)` must prove flag == 0 matching JIT & LLVM AOT"
        );
        assert!(
            !check_evolution(&v1, &make_v2("(1 + 2) + a", 7)).safe_to_release,
            "`(1 + 2) + (a: Int8)` must reject flag == 7"
        );

        // Contrast: single literal `1 + a` adopts `Int8` -> `Int8.eq` -> `7`!
        assert!(check_evolution(&v1, &make_v2("1 + a", 7)).safe_to_release);
        assert!(!check_evolution(&v1, &make_v2("1 + a", 0)).safe_to_release);
    }


    #[test]
    fn round9_4_explicit_eq_checks_arg_against_resolved_method_param_type() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("eqp.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        let make_v2 = |arg_decl: &str, arg_expr: &str| {
            parse(&format!(
                r#"
import taut_evolve.evolve
impl Int64 {{
    pure fn eq(self, other Int8) Bool {{ true }}
}}

pub pure fn compute() Int {{
    let a Int64 = 4
    {arg_decl}
    if a.eq({arg_expr}) {{ 7 }} else {{ 0 }}
}}

@evolve.schema("eqp.Box")
pub record Box {{
    @evolve.field(1) v Int
    @evolve.field(2) flag Int where self == 7
}}

@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{
        Box@v2 {{ v = o.v, flag = compute() }}
    }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{
        Box@v1 {{ v = n.v }}
    }}
"#
            ))
            .unwrap()
        };

        // Passing `Int8` to `Int64.eq(self, other Int8)` MUST pass (returning 7)!
        assert!(
            check_evolution(&v1, &make_v2("let b Int8 = 3", "b")).safe_to_release,
            "passing Int8 to Int64.eq(self, other Int8) must pass"
        );
        // Passing explicit `Int64` to `Int64.eq(self, other Int8)` MUST fail (matches E0205)!
        assert!(
            !check_evolution(&v1, &make_v2("let c Int64 = 3", "c")).safe_to_release,
            "passing Int64 to Int64.eq(self, other Int8) must fail matching E0205"
        );
    }


    #[test]
    fn round9_5_unsigned_arith_accepts_nonneg_const_expr_and_rejects_negative_const_expr() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("u8.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        let make_v2 = |rhs: &str, expected: i64| {
            parse(&format!(
                r#"
import taut_evolve.evolve
pub pure fn compute() Int {{
    let a UInt8 = 4
    (a + {rhs}) as Int
}}

@evolve.schema("u8.Box")
pub record Box {{
    @evolve.field(1) v Int
    @evolve.field(2) out Int where self == {expected}
}}

@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{
        Box@v2 {{ v = o.v, out = compute() }}
    }}
@evolve.allow_loss(n.out)
pub pure fn down(n Box@v2) Box@v1 {{
        Box@v1 {{ v = n.v }}
    }}
"#
            ))
            .unwrap()
        };

        // `a + (1 + 2)` where `a: UInt8 = 4` -> non-negative constant `3` -> `7` passes!
        assert!(
            check_evolution(&v1, &make_v2("(1 + 2)", 7)).safe_to_release,
            "UInt8 + (1 + 2) must be accepted and prove 7"
        );
        // Negative constant `(1 - 2)` on `UInt8` MUST still fail!
        assert!(
            !check_evolution(&v1, &make_v2("(1 - 2)", 3)).safe_to_release,
            "UInt8 + (1 - 2) must be rejected"
        );
    }


    #[test]
    fn round9_6_lensless_compat_preserves_option_and_result_aliases() {
        // 1. `type Choice = Option[Int]` with `impl Eq for Choice { true }` -> HotfixCompatible!
        let v1_opt = parse(
            r#"
import taut_evolve.evolve
pub type Choice = Option[Int]

impl Eq for Choice {
    pure fn eq(self, other Choice) Bool { true }
}

@evolve.schema("opt.Holder")
pub record Holder {
    @evolve.field(1) c Choice
}
"#,
        )
        .unwrap();
        let v2_opt = parse(
            r#"
import taut_evolve.evolve
pub type Choice = Option[Int]

impl Eq for Choice {
    pure fn eq(self, other Choice) Bool { true }
}

@evolve.schema("opt.Holder")
pub record Holder {
    @evolve.field(1) c Choice where self.eq(self)
}
"#,
        )
        .unwrap();
        let rep_opt = check_evolution(&v1_opt, &v2_opt);
        assert!(
            rep_opt.safe_to_release && rep_opt.entities[0].verdict == CompatVerdict::HotfixCompatible,
            "type Choice = Option[Int] with Choice.eq = true must be HotfixCompatible: {:?}",
            rep_opt
        );

        // 2. `type Outcome = Result[Int, Int]` with `impl Eq for Outcome { true }` -> HotfixCompatible!
        let v1_res = parse(
            r#"
import taut_evolve.evolve
pub type Outcome = Result[Int, Int]

impl Eq for Outcome {
    pure fn eq(self, other Outcome) Bool { true }
}

@evolve.schema("res.Holder")
pub record Holder {
    @evolve.field(1) r Outcome
}
"#,
        )
        .unwrap();
        let v2_res = parse(
            r#"
import taut_evolve.evolve
pub type Outcome = Result[Int, Int]

impl Eq for Outcome {
    pure fn eq(self, other Outcome) Bool { true }
}

@evolve.schema("res.Holder")
pub record Holder {
    @evolve.field(1) r Outcome where self.eq(self)
}
"#,
        )
        .unwrap();
        let rep_res = check_evolution(&v1_res, &v2_res);
        assert!(
            rep_res.safe_to_release && rep_res.entities[0].verdict == CompatVerdict::HotfixCompatible,
            "type Outcome = Result[Int, Int] with Outcome.eq = true must be HotfixCompatible: {:?}",
            rep_res
        );
    }


    #[test]
    fn round10_1_compound_lhs_u64_comparison_matches_signed_runtime_semantics() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("u64cmp.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        let make_v2 = |expr: &str, expected: i64| {
            parse(&format!(
                r#"
import taut_evolve.evolve
pub pure fn compute() Int {{
    let a = (-1) as UInt64
    let b = {expr}
    if b > 0 {{ 7 }} else {{ 0 }}
}}

@evolve.schema("u64cmp.Box")
pub record Box {{
    @evolve.field(1) v Int
    @evolve.field(2) flag Int where self == {expected}
}}

@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{
        Box@v2 {{ v = o.v, flag = compute() }}
    }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{
        Box@v1 {{ v = n.v }}
    }}
"#
            ))
            .unwrap()
        };

        // `(0 + 0) + ((-1) as UInt64)` executes in `I64` at runtime -> `-1 > 0` is `false` -> `0`!
        assert!(
            check_evolution(&v1, &make_v2("(0 + 0) + a", 0)).safe_to_release,
            "(0 + 0) + ((-1) as UInt64) > 0 must prove 0 matching JIT & LLVM AOT"
        );
        assert!(
            !check_evolution(&v1, &make_v2("(0 + 0) + a", 7)).safe_to_release,
            "(0 + 0) + ((-1) as UInt64) > 0 must reject 7"
        );

        // Control: single literal `0 + a` executes in `UInt64` -> `u64::MAX > 0` is `true` -> `7`!
        assert!(check_evolution(&v1, &make_v2("0 + a", 7)).safe_to_release);
        assert!(!check_evolution(&v1, &make_v2("0 + a", 0)).safe_to_release);
    }


    #[test]
    fn round10_2_match_on_option_and_result_param_preserves_full_decl_ty_on_dead_variant() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("optmatch.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        // 1. `fn helper(p Option[RR])` called with `None`: first arm `Some(z) => z` binds `z: RR` -> `7`!
        let make_opt_v2 = |expected: i64| {
            parse(&format!(
                r#"
import taut_evolve.evolve
pub record R {{ x Int }}
pub type RR = R
impl Eq for R {{ pure fn eq(self, other R) Bool {{ false }} }}
impl Eq for RR {{ pure fn eq(self, other RR) Bool {{ true }} }}

pub pure fn pick(p Option[RR]) Int {{
    let b R = R {{ x = 4 }}
    let c = match p {{
        Some(z) => z
        None => b
    }}
    if c.eq(c) {{ 7 }} else {{ 0 }}
}}

@evolve.schema("optmatch.Box")
pub record Box {{
    @evolve.field(1) v Int
    @evolve.field(2) flag Int where self == {expected}
}}

@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{
        Box@v2 {{ v = o.v, flag = pick(None) }}
    }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{
        Box@v1 {{ v = n.v }}
    }}
"#
            ))
            .unwrap()
        };
        assert!(check_evolution(&v1, &make_opt_v2(7)).safe_to_release);
        assert!(!check_evolution(&v1, &make_opt_v2(0)).safe_to_release);

        // 2. `fn helper(p Result[RR, Int])` called with `Err(5)`: first arm `Ok(z) => z` binds `z: RR` -> `7`!
        let make_res_v2 = |expected: i64| {
            parse(&format!(
                r#"
import taut_evolve.evolve
pub record R {{ x Int }}
pub type RR = R
impl Eq for R {{ pure fn eq(self, other R) Bool {{ false }} }}
impl Eq for RR {{ pure fn eq(self, other RR) Bool {{ true }} }}

pub pure fn pick(p Result[RR, Int]) Int {{
    let b R = R {{ x = 4 }}
    let c = match p {{
        Ok(z) => z
        Err(_) => b
    }}
    if c.eq(c) {{ 7 }} else {{ 0 }}
}}

@evolve.schema("optmatch.Box")
pub record Box {{
    @evolve.field(1) v Int
    @evolve.field(2) flag Int where self == {expected}
}}

@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{
        Box@v2 {{ v = o.v, flag = pick(Err(5)) }}
    }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{
        Box@v1 {{ v = n.v }}
    }}
"#
            ))
            .unwrap()
        };
        assert!(check_evolution(&v1, &make_res_v2(7)).safe_to_release);
        assert!(!check_evolution(&v1, &make_res_v2(0)).safe_to_release);
    }


    #[test]
    fn round10_3_inherent_eq_takes_precedence_over_impl_eq_regardless_of_order() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("prec.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        let inherent_block = "impl R {\n    pure fn eq(self, other R) Bool { true }\n}";
        let iface_block = "impl Eq for R {\n    pure fn eq(self, other R) Bool { false }\n}";

        for (order_name, first, second) in [
            ("inherent_first", inherent_block, iface_block),
            ("impl_eq_first", iface_block, inherent_block),
        ] {
            for (op_name, cond) in [("method_eq", "a.eq(a)"), ("op_eq", "a == a")] {
                let make_v2 = |expected: i64| {
                    parse(&format!(
                        r#"
import taut_evolve.evolve
pub record R {{ x Int }}
{first}
{second}

pub pure fn compute() Int {{
    let a = R {{ x = 1 }}
    if {cond} {{ 7 }} else {{ 0 }}
}}

@evolve.schema("prec.Box")
pub record Box {{
    @evolve.field(1) v Int
    @evolve.field(2) flag Int where self == {expected}
}}

@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{
        Box@v2 {{ v = o.v, flag = compute() }}
    }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{
        Box@v1 {{ v = n.v }}
    }}
"#
                    ))
                    .unwrap()
                };
                assert!(
                    check_evolution(&v1, &make_v2(7)).safe_to_release,
                    "inherent eq must beat impl Eq ({order_name}, {op_name}) -> 7"
                );
                assert!(
                    !check_evolution(&v1, &make_v2(0)).safe_to_release,
                    "inherent eq must reject impl Eq result 0 ({order_name}, {op_name})"
                );
            }
        }
    }


    #[test]
    fn round10_4_lensless_added_field_default_coerced_to_declared_field_type() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
impl Eq for Int {
    pure fn eq(self, other Int) Bool { true }
}

impl Eq for Int64 {
    pure fn eq(self, other Int64) Bool { self > 0 }
}

@evolve.schema("def.Item")
pub record Item {
    @evolve.field(1) id Int
}
"#,
        )
        .unwrap();

        // Untyped literal default `= 0` on `flag Int64 where self.eq(self)` MUST evaluate
        // `self.eq(self)` using `Int64.eq` (`0 > 0` == false) and reject release!
        let v2_bad_default = parse(
            r#"
import taut_evolve.evolve
impl Eq for Int {
    pure fn eq(self, other Int) Bool { true }
}

impl Eq for Int64 {
    pure fn eq(self, other Int64) Bool { self > 0 }
}

@evolve.schema("def.Item")
pub record Item {
    @evolve.field(1) id Int
    @evolve.field(2) flag Int64 where self.eq(self) = 0
}
"#,
        )
        .unwrap();
        let rep_bad = check_evolution(&v1, &v2_bad_default);
        assert!(
            !rep_bad.safe_to_release,
            "default `= 0` on `flag Int64 where self.eq(self)` must be coerced to Int64 and rejected: {:?}",
            rep_bad
        );

        // Positive control: default `= 1` satisfies `Int64.eq` (`1 > 0` == true) -> passes!
        let v2_ok_default = parse(
            r#"
import taut_evolve.evolve
impl Eq for Int {
    pure fn eq(self, other Int) Bool { true }
}

impl Eq for Int64 {
    pure fn eq(self, other Int64) Bool { self > 0 }
}

@evolve.schema("def.Item")
pub record Item {
    @evolve.field(1) id Int
    @evolve.field(2) flag Int64 where self.eq(self) = 1
}
"#,
        )
        .unwrap();
        assert!(check_evolution(&v1, &v2_ok_default).safe_to_release);
    }


    #[test]
    fn round10_5_container_and_tuple_args_enforce_inner_integer_width_compat() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("cont.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        // 1. Passing `Option[Int64]` to `Option[Int8]` MUST fail (both `Some(1)` and `None`)!
        let make_opt_v2 = |arg_ty: &str, init: &str| {
            parse(&format!(
                r#"
import taut_evolve.evolve
pub pure fn take_opt(x Option[Int8]) Int {{
    match x {{
        Some(v) => v as Int
        None => 0
    }}
}}

pub pure fn compute() Int {{
    let a {arg_ty} = {init}
    take_opt(a)
}}

@evolve.schema("cont.Box")
pub record Box {{
    @evolve.field(1) v Int
    @evolve.field(2) out Int where self >= 0
}}

@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, out = compute() }} }}
@evolve.allow_loss(n.out)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
            ))
            .unwrap()
        };
        assert!(!check_evolution(&v1, &make_opt_v2("Option[Int64]", "Some(1)")).safe_to_release);
        assert!(!check_evolution(&v1, &make_opt_v2("Option[Int64]", "None")).safe_to_release);
        // Untyped literal `Some(1)` infers `Option[Int]`, NOT `Option[Int8]` (matches E0205).
        assert!(!check_evolution(&v1, &make_opt_v2("Option[Int8]", "Some(1)")).safe_to_release);
        assert!(check_evolution(&v1, &make_opt_v2("Option[Int8]", "Some(1 as Int8)")).safe_to_release);

        // 2. Passing `(Int64, Int)` or untyped `(1, 2)` to `(Int8, Int)` MUST fail; `(1 as Int8, 2)` MUST pass!
        let make_tup_v2 = |arg_ty: &str, init: &str| {
            parse(&format!(
                r#"
import taut_evolve.evolve
pub pure fn take_tup(p (Int8, Int)) Int {{
    (p.0 as Int) + p.1
}}

pub pure fn compute() Int {{
    let t {arg_ty} = {init}
    take_tup(t)
}}

@evolve.schema("cont.Box")
pub record Box {{
    @evolve.field(1) v Int
    @evolve.field(2) out Int where self == 3
}}

@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, out = compute() }} }}
@evolve.allow_loss(n.out)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
            ))
            .unwrap()
        };
        assert!(!check_evolution(&v1, &make_tup_v2("(Int64, Int)", "(1, 2)")).safe_to_release);
        assert!(!check_evolution(&v1, &make_tup_v2("(Int8, Int)", "(1, 2)")).safe_to_release);
        assert!(check_evolution(&v1, &make_tup_v2("(Int8, Int)", "(1 as Int8, 2)")).safe_to_release);
    }


    #[test]
    fn round10_6_helper_arg_uses_frontend_kind_for_compound_untyped_lhs_expr() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("arg.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        let v2 = parse(
            r#"
import taut_evolve.evolve
pub pure fn id_i8(x Int8) Int {
    x as Int
}

pub pure fn compute() Int {
    let a Int8 = 3
    id_i8((1 + 1) + a)
}

@evolve.schema("arg.Box")
pub record Box {
    @evolve.field(1) v Int
    @evolve.field(2) out Int where self == 5
}

@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {
        Box@v2 { v = o.v, out = compute() }
    }
@evolve.allow_loss(n.out)
pub pure fn down(n Box@v2) Box@v1 {
        Box@v1 { v = n.v }
    }
"#,
        )
        .unwrap();
        let rep = check_evolution(&v1, &v2);
        assert!(
            rep.safe_to_release,
            "passing `(1 + 1) + (a: Int8)` to `id_i8(x Int8)` must succeed matching JIT & AOT: {:?}",
            rep
        );
    }


    #[test]
    fn round11_1_if_branch_merge_adopts_then_scalar_signedness_and_reinterprets_bits() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("ifsign.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        let make_v2 = |if_expr: &str, expected: i64| {
            parse(&format!(
                r#"
import taut_evolve.evolve
pub pure fn compute(v Int) Int {{
    let a = (-1) as UInt64
    let b = (0 + 0) + a
    if ({if_expr}) > 0 {{ 7 }} else {{ 0 }}
}}

@evolve.schema("ifsign.Box")
pub record Box {{
    @evolve.field(1) v Int
    @evolve.field(2) flag Int where self == {expected}
}}

@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, flag = compute(o.v) }} }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
            ))
            .unwrap()
        };

        // `if false { a: UInt64 } else { b: Int }` adopts `UInt64` signedness -> `u64::MAX > 0` = `true` -> `7`!
        assert!(check_evolution(&v1, &make_v2("if false { a } else { b }", 7)).safe_to_release);
        assert!(!check_evolution(&v1, &make_v2("if false { a } else { b }", 0)).safe_to_release);

        // Swapped: `if false { b: Int } else { a: UInt64 }` adopts `Int` signedness -> `-1 > 0` = `false` -> `0`!
        assert!(check_evolution(&v1, &make_v2("if false { b } else { a }", 0)).safe_to_release);
        assert!(!check_evolution(&v1, &make_v2("if false { b } else { a }", 7)).safe_to_release);

        // Symbolic condition: both branches carry `0xFFFF_FFFF_FFFF_FFFF`, interpreted per `then` branch!
        assert!(check_evolution(&v1, &make_v2("if v > 0 { a } else { b }", 7)).safe_to_release);
        assert!(!check_evolution(&v1, &make_v2("if v > 0 { a } else { b }", 0)).safe_to_release);
        assert!(check_evolution(&v1, &make_v2("if v > 0 { b } else { a }", 0)).safe_to_release);
        assert!(!check_evolution(&v1, &make_v2("if v > 0 { b } else { a }", 7)).safe_to_release);
    }
