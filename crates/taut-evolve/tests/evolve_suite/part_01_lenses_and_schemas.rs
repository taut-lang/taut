use super::common::*;
use taut_evolve::*;
use taut_syntax::*;


    #[test]
    fn migration_keeps_machine_integer_width() {
        let schema =
            |ty: &str| parse(&format!("import taut_evolve.evolve\n@evolve.schema(\"E\") pub record E {{ value {ty} }}")).unwrap();
        assert!(!check_evolution(&schema("Int64"), &schema("Int8")).safe_to_release);
        assert!(check_evolution(&schema("Int"), &schema("Int64")).safe_to_release);
        for (domain, valid) in [("self == 256", false), ("self >= 0 && self <= 255", true)] {
            let lens = check_both(
                &format!("value Int64 where {domain}"),
                &format!("value Int64 where {domain}"),
                "",
                "NEW { value = (o.value as UInt8) as Int64 }",
                "OLD { value = n.value }",
                None,
                &[],
                &[],
            );
            assert_eq!(lens.roundtrip_proved, valid, "{lens:?}");
            if !valid {
                assert_eq!(lens.counterexample["value"], "256");
            }
        }
        let lens = check_both(
            "value Int64 where self == 128",
            "value Int64",
            "",
            "NEW { value = (o.value as Int8) as Int64 }",
            "OLD { value = n.value }",
            None,
            &[],
            &[],
        );
        assert!(!lens.roundtrip_proved);
    }


    #[test]
    fn migration_checks_helper_contracts_and_reachable_faults() {
        for (helper, ok) in [
            ("pure fn f(x Int) Int requires x != 3 { x }", false),
            (
                "pure fn f(x Int) Int { let unused = 1 / (x - 3); x }",
                false,
            ),
            (
                "pure fn f(x Int) Int { if x == 3 { x } else { let t = 1 / (x - 3); x } }",
                true,
            ),
            ("pure fn f(x Int where self != 3) Int { x }", false),
            ("pure fn f(x Int) Int { f(x) }", false),
        ] {
            let lens = check_both(
                "value Int where self == 3",
                "value Int",
                helper,
                "NEW { value = f(o.value) }",
                "OLD { value = n.value }",
                None,
                &[],
                &[],
            );
            assert_eq!(lens.totality_proved, ok, "{lens:?}");
        }
        let helper = "pure fn f(x Int) Bool requires x != 3 { true }";
        let v1 = parse("@evolve.schema(\"E\") pub record E { value Int }").unwrap();
        let v2 = parse(&format!(
            "{helper} @evolve.schema(\"E\") pub record E {{ value Int where f(self) }}"
        ))
        .unwrap();
        assert!(!check_evolution(&v1, &v2).safe_to_release);
    }


    #[test]
    fn migration_fresh_symbols_separate_payloads_and_retained_inputs() {
        let fields = "mark Option[Int] mark__some Int";
        let lens = check_both(
            fields,
            fields,
            "",
            "let m = match o.mark { Some(x) => Some(o.mark__some) _ => None }; NEW { mark = m, mark__some = o.mark__some }",
            "OLD { mark = n.mark, mark__some = n.mark__some }",
            None,
            &[],
            &[],
        );
        assert!(!lens.roundtrip_proved);
        let field = "reup_param__retained_note";
        for (expr, ok) in [
            ("retained_note".to_owned(), true),
            (format!("o.{field}"), false),
        ] {
            let lens = check_both(
                &format!("{field} Int"),
                &format!("{field} Int note Int"),
                "",
                &format!("NEW {{ {field} = o.{field}, note = 0 }}"),
                &format!("OLD {{ {field} = n.{field} }}"),
                Some((
                    ", retained_note Int",
                    &format!("NEW {{ {field} = o.{field}, note = {expr} }}"),
                )),
                &["note".into()],
                &[],
            );
            assert_eq!(lens.reup_proved, Some(ok), "{lens:?}");
        }
    }


    #[test]
    fn migration_loss_preserves_domain_and_required_fields_need_a_policy() {
        for (val, valid) in [("-1", false), ("0", true)] {
            let lens = check_both(
                "value Int where self >= 0",
                "value Int",
                "",
                "NEW { value = o.value }",
                &format!("OLD {{ value = {val} }}"),
                Some(("", "NEW { value = o.value }")),
                &[],
                &["value".into()],
            );
            assert_eq!(
                (lens.roundtrip_proved, lens.reup_proved),
                (valid, Some(valid)),
                "{lens:?}"
            );
        }
        // New writers can produce valid V2 rows which were never in the image of up.
        let outside_image = check_both(
            "value Int where self >= 0",
            "value Int",
            "",
            "NEW { value = o.value }",
            "OLD { value = n.value }",
            None,
            &[],
            &[],
        );
        assert!(outside_image.totality_proved && !outside_image.roundtrip_proved);
        for (retain, valid) in [(vec![], false), (vec!["note".into()], true)] {
            let lens = check_both(
                "value Int",
                "value Int note Int",
                "",
                "NEW { value = o.value, note = 0 }",
                "OLD { value = n.value }",
                None,
                &retain,
                &[],
            );
            assert_eq!(lens.roundtrip_proved, valid);
        }
    }


    #[test]
    fn rejects_missing_archive_lossy_rollback_with_zero_counterexample() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("billing.Order")
pub record Order {
    @evolve.field(1) amount Int64 where self >= 0
}
"#,
        )
        .unwrap();

        // Exact ADR-0002 counterexample: `up` maps 0 -> 1 but omits the archive (`None` in both branches).
        let v2_lossy = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("billing.Order")
pub record Order {
    @evolve.field(1) amount Int64 where self > 0
    @evolve.field(2) note   Option[Text] = None
}

@evolve.archive
pub record LegacyZero {
        original_amount Int64 where self == 0
    }
@evolve.migration(entity = "Order", from = "v1", to = "v2", down = down)
pub pure fn up(old Order@v1) (Order@v2, Option[LegacyZero]) {
        if old.amount == 0 {
            (Order@v2 { amount = 1, note = None }, None)
        } else {
            (Order@v2 { amount = old.amount, note = None }, None)
        }
    }
@evolve.retain(new.note)
pub pure fn down(new Order@v2, arch Option[LegacyZero]) Order@v1 {
        match arch {
            Some(a) if new.amount == 1 => Order@v1 { amount = a.original_amount }
            _ => Order@v1 { amount = new.amount }
        }
    }
"#,
        )
        .unwrap();

        let rep = check_evolution(&v1, &v2_lossy);
        assert!(
            !rep.safe_to_release,
            "omitting archive for 0 -> 1 upgrade MUST block release, got {:?}",
            rep
        );
        let lens = rep.entities[0]
            .lens_verified
            .as_ref()
            .expect("expected lens verification");
        assert!(lens.totality_proved, "up() still produces valid v2");
        assert!(
            !lens.roundtrip_proved,
            "lossy rollback MUST fail roundtrip_proved: {:?}",
            lens
        );
        assert_eq!(
            lens.counterexample.get("amount").map(|s| s.as_str()),
            Some("0"),
            "expected counterexample pointing to old amount = 0, got {:?}",
            lens.counterexample
        );
    }


    #[test]
    fn rejects_wrong_archive_payload_and_checks_archive_invariants() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("billing.Order")
pub record Order {
    @evolve.field(1) amount Int64 where self >= 0
}
"#,
        )
        .unwrap();

        // Case A: archive has `where self == 0` and `up` writes `original_amount = 99` -> fails BOTH Law 1 and Law 2!
        let v2_bad_arch_inv = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("billing.Order")
pub record Order {
    @evolve.field(1) amount Int64 where self > 0
}

@evolve.archive
pub record LegacyZero {
        original_amount Int64 where self == 0
    }
@evolve.migration(entity = "Order", from = "v1", to = "v2", down = down)
pub pure fn up(old Order@v1) (Order@v2, Option[LegacyZero]) {
        if old.amount == 0 {
            (Order@v2 { amount = 1 }, Some(LegacyZero { original_amount = 99 }))
        } else {
            (Order@v2 { amount = old.amount }, None)
        }
    }
pub pure fn down(new Order@v2, arch Option[LegacyZero]) Order@v1 {
        match arch {
            Some(a) if new.amount == 1 => Order@v1 { amount = a.original_amount }
            _ => Order@v1 { amount = new.amount }
        }
    }
"#,
        )
        .unwrap();
        let rep_a = check_evolution(&v1, &v2_bad_arch_inv);
        assert!(!rep_a.safe_to_release);
        let lens_a = rep_a.entities[0].lens_verified.as_ref().unwrap();
        assert!(!lens_a.totality_proved, "archive invariant violation must fail Law 1");
        assert!(!lens_a.roundtrip_proved, "wrong archive value must fail Law 2");
        assert_eq!(lens_a.counterexample.get("amount").map(|s| s.as_str()), Some("0"));

        // Case B: unconstrained archive field, `up` still stores wrong value `99` -> Law 1 passes, Law 2 catches `amount = 0`!
        let v2_bad_arch_rt = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("billing.Order")
pub record Order {
    @evolve.field(1) amount Int64 where self > 0
}

@evolve.archive
pub record LegacyZero {
        original_amount Int64
    }
@evolve.migration(entity = "Order", from = "v1", to = "v2", down = down)
pub pure fn up(old Order@v1) (Order@v2, Option[LegacyZero]) {
        if old.amount == 0 {
            (Order@v2 { amount = 1 }, Some(LegacyZero { original_amount = 99 }))
        } else {
            (Order@v2 { amount = old.amount }, None)
        }
    }
pub pure fn down(new Order@v2, arch Option[LegacyZero]) Order@v1 {
        match arch {
            Some(a) if new.amount == 1 => Order@v1 { amount = a.original_amount }
            _ => Order@v1 { amount = new.amount }
        }
    }
"#,
        )
        .unwrap();
        let rep_b = check_evolution(&v1, &v2_bad_arch_rt);
        assert!(!rep_b.safe_to_release);
        let lens_b = rep_b.entities[0].lens_verified.as_ref().unwrap();
        assert!(lens_b.totality_proved);
        assert!(!lens_b.roundtrip_proved);
        assert_eq!(lens_b.counterexample.get("amount").map(|s| s.as_str()), Some("0"));
    }


    #[test]
    fn checks_all_fields_renamed_fields_and_arbitrary_param_names() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("billing.Invoice")
pub record Invoice {
    id    Int64
    total Int64 where self >= 0
}
"#,
        )
        .unwrap();

        // Positive control: non-"amount" renamed field + extra `id` field + custom param names `src`/`dst`/`saved`.
        let v2_ok = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("billing.Invoice")
pub record Invoice {
    id Int64
    @evolve.from("total") total_cents Int64 where self > 0
}

@evolve.archive
pub record ZeroTotal {
        orig Int64 where self == 0
    }
@evolve.migration(entity = "Invoice", from = "v1", to = "v2", down = down)
pub pure fn up(src Invoice@v1) (Invoice@v2, Option[ZeroTotal]) {
        if src.total == 0 {
            (Invoice@v2 { id = src.id, total_cents = 1 }, Some(ZeroTotal { orig = src.total }))
        } else {
            (Invoice@v2 { id = src.id, total_cents = src.total }, None)
        }
    }
pub pure fn down(dst Invoice@v2, saved Option[ZeroTotal]) Invoice@v1 {
        match saved {
            Some(z) if dst.total_cents == 1 => Invoice@v1 { id = dst.id, total = z.orig }
            _ => Invoice@v1 { id = dst.id, total = dst.total_cents }
        }
    }
"#,
        )
        .unwrap();
        let rep_ok = check_evolution(&v1, &v2_ok);
        assert!(rep_ok.safe_to_release, "valid multi-field renamed lens must pass: {:?}", rep_ok);
        let lens_ok = rep_ok.entities[0].lens_verified.as_ref().unwrap();
        assert!(lens_ok.totality_proved && lens_ok.roundtrip_proved);

        // Negative control: `up()` corrupts `id = 0` while `total_cents` round-trips cleanly!
        let v2_corrupt_id = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("billing.Invoice")
pub record Invoice {
    id Int64
    @evolve.from("total") total_cents Int64 where self > 0
}

@evolve.archive
pub record ZeroTotal {
        orig Int64 where self == 0
    }
@evolve.migration(entity = "Invoice", from = "v1", to = "v2", down = down)
pub pure fn up(src Invoice@v1) (Invoice@v2, Option[ZeroTotal]) {
        if src.total == 0 {
            (Invoice@v2 { id = 0, total_cents = 1 }, Some(ZeroTotal { orig = src.total }))
        } else {
            (Invoice@v2 { id = 0, total_cents = src.total }, None)
        }
    }
pub pure fn down(dst Invoice@v2, saved Option[ZeroTotal]) Invoice@v1 {
        match saved {
            Some(z) if dst.total_cents == 1 => Invoice@v1 { id = dst.id, total = z.orig }
            _ => Invoice@v1 { id = dst.id, total = dst.total_cents }
        }
    }
"#,
        )
        .unwrap();
        let rep_bad = check_evolution(&v1, &v2_corrupt_id);
        assert!(!rep_bad.safe_to_release, "corrupting `id` must block release");
        let lens_bad = rep_bad.entities[0].lens_verified.as_ref().unwrap();
        assert!(!lens_bad.roundtrip_proved, "corrupting `id` must fail Law 2");
        assert!(
            lens_bad.counterexample.contains_key("id"),
            "expected counterexample with non-zero `id`, got {:?}",
            lens_bad.counterexample
        );
    }


    #[test]
    fn respects_match_arm_order_exhaustiveness_and_widening_broken_lens() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("billing.Order")
pub record Order {
    @evolve.field(1) amount Int64 where self >= 0
}
"#,
        )
        .unwrap();

        // Swapped match arms: wildcard `_` comes BEFORE `Some(a)` -> `Some(a)` is dead -> loses 0!
        let v2_swapped = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("billing.Order")
pub record Order {
    @evolve.field(1) amount Int64 where self > 0
}

@evolve.archive
pub record LegacyZero {
        original_amount Int64 where self == 0
    }
@evolve.migration(entity = "Order", from = "v1", to = "v2", down = down)
pub pure fn up(old Order@v1) (Order@v2, Option[LegacyZero]) {
        if old.amount == 0 {
            (Order@v2 { amount = 1 }, Some(LegacyZero { original_amount = old.amount }))
        } else {
            (Order@v2 { amount = old.amount }, None)
        }
    }
pub pure fn down(new Order@v2, arch Option[LegacyZero]) Order@v1 {
        match arch {
            _ => Order@v1 { amount = new.amount }
            Some(a) if new.amount == 1 => Order@v1 { amount = a.original_amount }
        }
    }
"#,
        )
        .unwrap();
        let rep_sw = check_evolution(&v1, &v2_swapped);
        assert!(!rep_sw.safe_to_release);
        let lens_sw = rep_sw.entities[0].lens_verified.as_ref().unwrap();
        assert!(!lens_sw.roundtrip_proved);
        assert_eq!(lens_sw.counterexample.get("amount").map(|s| s.as_str()), Some("0"));

        // Widening schema with a BROKEN declared lens (missing `retain(new.note)`) MUST NOT pass!
        let v1_strict = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("billing.Order")
pub record Order {
    @evolve.field(1) amount Int64 where self > 0
}
"#,
        )
        .unwrap();
        let v2_wide_broken_lens = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("billing.Order")
pub record Order {
    @evolve.field(1) amount Int64 where self >= 0
    @evolve.field(2) note   Option[Text] = None
}

@evolve.migration(entity = "Order", from = "v1", to = "v2", down = down)
pub pure fn up(old Order@v1) Order@v2 {
        Order@v2 { amount = old.amount, note = None }
    }
pub pure fn down(new Order@v2) Order@v1 {
        Order@v1 { amount = new.amount }
    }
"#,
        )
        .unwrap();
        let rep_wb = check_evolution(&v1_strict, &v2_wide_broken_lens);
        assert!(
            !rep_wb.safe_to_release,
            "WideningBackwardSafe must NOT bypass a declared lens missing retain(note): {:?}",
            rep_wb
        );
    }


    #[test]
    fn verifies_option_a_reup_retains_new_fields_and_preserves_v1_writes() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("billing.Order")
pub record Order {
    @evolve.field(1) amount Int64 where self >= 0
}
"#,
        )
        .unwrap();

        // Positive control: `reup` preserves BOTH `retained_note` (Option[Text]) AND v1's updated `current.amount`!
        let v2_good_reup = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("billing.Order")
pub record Order {
    @evolve.field(1) amount Int64 where self > 0
    @evolve.field(2) note   Option[Text] = None
}

@evolve.archive
pub record LegacyZero {
        original_amount Int64 where self == 0
    }
@evolve.migration(entity = "Order", from = "v1", to = "v2", down = down, reup = reup)
pub pure fn up(old Order@v1) (Order@v2, Option[LegacyZero]) {
        if old.amount == 0 {
            (Order@v2 { amount = 1, note = None }, Some(LegacyZero { original_amount = old.amount }))
        } else {
            (Order@v2 { amount = old.amount, note = None }, None)
        }
    }
@evolve.retain(new.note)
pub pure fn down(new Order@v2, arch Option[LegacyZero]) Order@v1 {
        match arch {
            Some(a) if new.amount == 1 => Order@v1 { amount = a.original_amount }
            _ => Order@v1 { amount = new.amount }
        }
    }
pub pure fn reup(current Order@v1, retained_note Option[Text], prev_arch Option[LegacyZero]) (Order@v2, Option[LegacyZero]) {
        if current.amount == 0 {
            (Order@v2 { amount = 1, note = retained_note }, Some(LegacyZero { original_amount = current.amount }))
        } else {
            (Order@v2 { amount = current.amount, note = retained_note }, None)
        }
    }
"#,
        )
        .unwrap();
        let rep_ok = check_evolution(&v1, &v2_good_reup);
        assert!(rep_ok.safe_to_release, "valid Option A reup must pass: {:?}", rep_ok);
        let lens_ok = rep_ok.entities[0].lens_verified.as_ref().unwrap();
        assert_eq!(lens_ok.reup_proved, Some(true), "{:?}", lens_ok.details);

        // Negative control 1: `reup` silently drops `retained_note` (sets `note = None`)!
        let v2_drops_note = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("billing.Order")
pub record Order {
    @evolve.field(1) amount Int64 where self > 0
    @evolve.field(2) note   Option[Text] = None
}

@evolve.archive
pub record LegacyZero {
        original_amount Int64 where self == 0
    }
@evolve.migration(entity = "Order", from = "v1", to = "v2", down = down, reup = reup)
pub pure fn up(old Order@v1) (Order@v2, Option[LegacyZero]) {
        if old.amount == 0 {
            (Order@v2 { amount = 1, note = None }, Some(LegacyZero { original_amount = old.amount }))
        } else {
            (Order@v2 { amount = old.amount, note = None }, None)
        }
    }
@evolve.retain(new.note)
pub pure fn down(new Order@v2, arch Option[LegacyZero]) Order@v1 {
        match arch {
            Some(a) if new.amount == 1 => Order@v1 { amount = a.original_amount }
            _ => Order@v1 { amount = new.amount }
        }
    }
pub pure fn reup(current Order@v1, retained_note Option[Text], prev_arch Option[LegacyZero]) (Order@v2, Option[LegacyZero]) {
        if current.amount == 0 {
            (Order@v2 { amount = 1, note = None }, Some(LegacyZero { original_amount = current.amount }))
        } else {
            (Order@v2 { amount = current.amount, note = None }, None)
        }
    }
"#,
        )
        .unwrap();
        let rep_drop = check_evolution(&v1, &v2_drops_note);
        assert!(!rep_drop.safe_to_release, "reup dropping retained_note must block release");
        assert_eq!(
            rep_drop.entities[0].lens_verified.as_ref().unwrap().reup_proved,
            Some(false)
        );

        // Negative control 2: `reup` clobbers v1's updated `amount = 5` back to `1`!
        let v2_clobbers_v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("billing.Order")
pub record Order {
    @evolve.field(1) amount Int64 where self > 0
    @evolve.field(2) note   Option[Text] = None
}

@evolve.archive
pub record LegacyZero {
        original_amount Int64 where self == 0
    }
@evolve.migration(entity = "Order", from = "v1", to = "v2", down = down, reup = reup)
pub pure fn up(old Order@v1) (Order@v2, Option[LegacyZero]) {
        if old.amount == 0 {
            (Order@v2 { amount = 1, note = None }, Some(LegacyZero { original_amount = old.amount }))
        } else {
            (Order@v2 { amount = old.amount, note = None }, None)
        }
    }
@evolve.retain(new.note)
pub pure fn down(new Order@v2, arch Option[LegacyZero]) Order@v1 {
        match arch {
            Some(a) if new.amount == 1 => Order@v1 { amount = a.original_amount }
            _ => Order@v1 { amount = new.amount }
        }
    }
pub pure fn reup(current Order@v1, retained_note Option[Text], prev_arch Option[LegacyZero]) (Order@v2, Option[LegacyZero]) {
        (Order@v2 { amount = 1, note = retained_note }, Some(LegacyZero { original_amount = 0 }))
    }
"#,
        )
        .unwrap();
        let rep_clobber = check_evolution(&v1, &v2_clobbers_v1);
        assert!(!rep_clobber.safe_to_release, "reup clobbering v1 write must block release");
        assert_eq!(
            rep_clobber.entities[0].lens_verified.as_ref().unwrap().reup_proved,
            Some(false)
        );
    }


    #[test]
    fn verifies_adr0002_pure_fn_migration_with_enum_archive() {
        let prog_ok = parse(
            r#"
pub record OrderV1 {
    amount Int64 where self >= 0
}

pub record OrderV2 {
    amount Int64 where self > 0
}

pub enum Archive {
    WasZero
    Unchanged
}

pub pure fn upgrade(old OrderV1) (OrderV2, Archive) {
    if old.amount == 0 {
        (OrderV2 { amount = 1 }, WasZero)
    } else {
        (OrderV2 { amount = old.amount }, Unchanged)
    }
}

pub pure fn downgrade(cur OrderV2, mark Archive) OrderV1 {
    match mark {
        WasZero if cur.amount == 1 => OrderV1 { amount = 0 }
        _ => OrderV1 { amount = cur.amount }
    }
}
"#,
        )
        .unwrap();

        let ok = verify_pure_migration_fns(
            &prog_ok,
            "OrderV1",
            "OrderV2",
            "upgrade",
            "downgrade",
            None,
            &[],
            &[],
        )
        .unwrap();
        assert!(ok.totality_proved && ok.roundtrip_proved, "{:?}", ok);

        // Negative control: `upgrade` omits `WasZero` (returns `Unchanged` for `amount == 0`) -> MUST fail with `amount = 0`!
        let prog_lossy = parse(
            r#"
pub record OrderV1 {
    amount Int64 where self >= 0
}

pub record OrderV2 {
    amount Int64 where self > 0
}

pub enum Archive {
    WasZero
    Unchanged
}

pub pure fn upgrade(old OrderV1) (OrderV2, Archive) {
    if old.amount == 0 {
        (OrderV2 { amount = 1 }, Unchanged)
    } else {
        (OrderV2 { amount = old.amount }, Unchanged)
    }
}

pub pure fn downgrade(cur OrderV2, mark Archive) OrderV1 {
    match mark {
        WasZero if cur.amount == 1 => OrderV1 { amount = 0 }
        _ => OrderV1 { amount = cur.amount }
    }
}
"#,
        )
        .unwrap();

        let bad = verify_pure_migration_fns(
            &prog_lossy,
            "OrderV1",
            "OrderV2",
            "upgrade",
            "downgrade",
            None,
            &[],
            &[],
        )
        .unwrap();
        assert!(bad.totality_proved);
        assert!(!bad.roundtrip_proved, "lossy enum archive must fail roundtrip: {:?}", bad);
        assert_eq!(bad.counterexample.get("amount").map(|s| s.as_str()), Some("0"));
    }


    #[test]
    fn fails_closed_on_unencodable_predicate_and_div_by_zero_in_lens() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("billing.Order")
pub record Order {
    @evolve.field(1) amount Int64 where self >= 0
}
"#,
        )
        .unwrap();

        // Division by `old.amount` in `up` when `old.amount == 0` -> MUST fail Law 1!
        let v2_div0 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("billing.Order")
pub record Order {
    @evolve.field(1) amount Int64 where self > 0
}

@evolve.migration(entity = "Order", from = "v1", to = "v2", down = down)
pub pure fn up(old Order@v1) Order@v2 {
        Order@v2 { amount = 10 / old.amount }
    }
pub pure fn down(new Order@v2) Order@v1 {
        Order@v1 { amount = new.amount }
    }
"#,
        )
        .unwrap();
        let rep = check_evolution(&v1, &v2_div0);
        assert!(!rep.safe_to_release);
        let lens = rep.entities[0].lens_verified.as_ref().unwrap();
        assert!(!lens.totality_proved, "division by zero in up() must fail Law 1");
        assert_eq!(lens.counterexample.get("amount").map(|s| s.as_str()), Some("0"));

        // Undefined predicate function in v2 -> MUST fail closed (NOT silently drop predicate)!
        let v2_undef_pred = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("billing.Order")
pub record Order {
    @evolve.field(1) amount Int64 where unknown_validator(self)
}
"#,
        )
        .unwrap();
        let rep_u = check_evolution(&v1, &v2_undef_pred);
        assert!(
            !rep_u.safe_to_release && !rep_u.entities[0].upgrade_safe,
            "undefined predicate must fail closed, got {:?}",
            rep_u
        );

        // `None` arm BEFORE `Some(a)` arm in `down()` is valid and MUST pass!
        let v2_none_first = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("billing.Order")
pub record Order {
    @evolve.field(1) amount Int64 where self > 0
}

@evolve.archive
pub record LegacyZero {
        original_amount Int64 where self == 0
    }
@evolve.migration(entity = "Order", from = "v1", to = "v2", down = down)
pub pure fn up(old Order@v1) (Order@v2, Option[LegacyZero]) {
        if old.amount == 0 {
            (Order@v2 { amount = 1 }, Some(LegacyZero { original_amount = old.amount }))
        } else {
            (Order@v2 { amount = old.amount }, None)
        }
    }
pub pure fn down(new Order@v2, arch Option[LegacyZero]) Order@v1 {
        match arch {
            None => Order@v1 { amount = new.amount }
            Some(a) if new.amount == 1 => Order@v1 { amount = a.original_amount }
            _ => Order@v1 { amount = new.amount }
        }
    }
"#,
        )
        .unwrap();
        let rep_nf = check_evolution(&v1, &v2_none_first);
        assert!(rep_nf.safe_to_release, "valid None-first match in down() must pass: {:?}", rep_nf);
    }


    #[test]
    fn p0_1_deleted_enum_variant_rejected_with_and_without_lens() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
pub enum Mode {
    Legacy,
    Current,
}

@evolve.schema("cfg.Item")
pub record Item {
    @evolve.field(1) mode Mode
}
"#,
        )
        .unwrap();

        // 1. Without a lens, deleting `Legacy` MUST be `NarrowingBreaking` (NOT `HotfixCompatible`)
        //    and report `mode = Legacy` as the counterexample.
        let v2_no_lens = parse(
            r#"
import taut_evolve.evolve
pub enum Mode {
    Current,
}

@evolve.schema("cfg.Item")
pub record Item {
    @evolve.field(1) mode Mode
}
"#,
        )
        .unwrap();
        let rep_no_lens = check_evolution(&v1, &v2_no_lens);
        assert!(
            !rep_no_lens.safe_to_release,
            "deleting enum variant without lens must block release: {:?}",
            rep_no_lens
        );
        let ent = &rep_no_lens.entities[0];
        assert_eq!(ent.verdict, CompatVerdict::NarrowingBreaking, "{:?}", ent);
        assert!(!ent.upgrade_safe);
        assert_eq!(
            ent.counterexample.get("mode").map(String::as_str),
            Some("Legacy"),
            "counterexample must identify removed V1 variant `Legacy`: {:?}",
            ent.counterexample
        );

        // 2. With a lossy lens where both `up` and `down` always return `Current`:
        //    MUST reject release and report `mode = Legacy` cannot round-trip.
        let v2_lossy_lens = parse(
            r#"
import taut_evolve.evolve
pub enum Mode {
    Current,
}

@evolve.schema("cfg.Item")
pub record Item {
    @evolve.field(1) mode Mode
}

@evolve.migration(entity = "Item", from = "v1", to = "v2", down = down)
pub pure fn up(old Item@v1) Item@v2 {
        Item@v2 { mode = Mode.Current }
    }
pub pure fn down(new Item@v2) Item@v1 {
        Item@v1 { mode = Mode.Current }
    }
"#,
        )
        .unwrap();
        let rep_lossy = check_evolution(&v1, &v2_lossy_lens);
        assert!(
            !rep_lossy.safe_to_release,
            "lossy enum lens must block release: {:?}",
            rep_lossy
        );
        let lens_lossy = rep_lossy.entities[0].lens_verified.as_ref().unwrap();
        assert!(lens_lossy.totality_proved, "{:?}", lens_lossy);
        assert!(
            !lens_lossy.roundtrip_proved,
            "roundtrip must fail when `Legacy` collapses to `Current`: {:?}",
            lens_lossy
        );
        assert_eq!(
            lens_lossy.counterexample.get("mode").map(String::as_str),
            Some("Legacy"),
            "counterexample must point to unrecoverable `Legacy`: {:?}",
            lens_lossy
        );

        // 3. `up` returning the deleted variant `Legacy` in V2 MUST fail Law 1 (totality).
        let v2_illegal_up = parse(
            r#"
import taut_evolve.evolve
pub enum Mode {
    Current,
}

@evolve.schema("cfg.Item")
pub record Item {
    @evolve.field(1) mode Mode
}

@evolve.migration(entity = "Item", from = "v1", to = "v2", down = down)
pub pure fn up(old Item@v1) Item@v2 {
        Item@v2 { mode = old.mode }
    }
pub pure fn down(new Item@v2) Item@v1 {
        Item@v1 { mode = new.mode }
    }
"#,
        )
        .unwrap();
        let rep_illegal = check_evolution(&v1, &v2_illegal_up);
        assert!(!rep_illegal.safe_to_release);
        let lens_illegal = rep_illegal.entities[0].lens_verified.as_ref().unwrap();
        assert!(
            !lens_illegal.totality_proved,
            "passing deleted variant `Legacy` into V2 must fail Law 1: {:?}",
            lens_illegal
        );
        assert_eq!(
            lens_illegal.counterexample.get("mode").map(String::as_str),
            Some("Legacy")
        );

        // 4. Positive control: archiving `Legacy` and restoring `Mode.Legacy` on `down` MUST pass!
        let v2_archived = parse(
            r#"
import taut_evolve.evolve
pub enum Mode {
    Current,
}

@evolve.schema("cfg.Item")
pub record Item {
    @evolve.field(1) mode Mode
}

@evolve.archive
pub record WasLegacy {
        preserved Bool where self == true
    }
@evolve.migration(entity = "Item", from = "v1", to = "v2", down = down)
pub pure fn up(old Item@v1) (Item@v2, Option[WasLegacy]) {
        match old.mode {
            Legacy => (Item@v2 { mode = Mode.Current }, Some(WasLegacy { preserved = true }))
            Current => (Item@v2 { mode = Mode.Current }, None)
        }
    }
pub pure fn down(new Item@v2, arch Option[WasLegacy]) Item@v1 {
        match arch {
            Some(_) => Item@v1 { mode = Mode.Legacy }
            None => Item@v1 { mode = new.mode }
        }
    }
"#,
        )
        .unwrap();
        let rep_ok = check_evolution(&v1, &v2_archived);
        assert!(
            rep_ok.safe_to_release,
            "archive-preserving enum migration must pass: {:?}",
            rep_ok
        );
        let lens_ok = rep_ok.entities[0].lens_verified.as_ref().unwrap();
        assert!(lens_ok.totality_proved && lens_ok.roundtrip_proved, "{:?}", lens_ok);
    }


    #[test]
    fn p0_2_nested_refinements_in_option_and_unmodeled_payloads() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("cfg.Box")
pub record Box {
    @evolve.field(1) id Int64 where self >= 0
}
"#,
        )
        .unwrap();

        let make_v2 = |x_expr: &str| {
            parse(&format!(
                r#"
import taut_evolve.evolve
pub type Positive = Int64 where self > 0

@evolve.schema("cfg.Box")
pub record Box {{
    @evolve.field(1) id Int64 where self >= 0
    @evolve.field(2) x  Option[Positive] = None
}}

@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(old Box@v1) Box@v2 {{
        Box@v2 {{ id = old.id, x = {x_expr} }}
    }}
@evolve.retain(new.x)
pub pure fn down(new Box@v2) Box@v1 {{
        Box@v1 {{ id = new.id }}
    }}
"#
            ))
            .unwrap()
        };

        // `Some(0)` violates `Positive = Int64 where self > 0` -> MUST reject!
        let rep_zero = check_evolution(&v1, &make_v2("Some(0)"));
        assert!(
            !rep_zero.safe_to_release,
            "Some(0) for Option[Positive] must be rejected: {:?}",
            rep_zero
        );
        let lens_zero = rep_zero.entities[0].lens_verified.as_ref().unwrap();
        assert!(
            !lens_zero.totality_proved,
            "Some(0) must fail totality: {:?}",
            lens_zero
        );

        // `Some(1)` satisfies `Positive` -> MUST pass!
        let rep_one = check_evolution(&v1, &make_v2("Some(1)"));
        assert!(
            rep_one.safe_to_release,
            "Some(1) for Option[Positive] must pass: {:?}",
            rep_one
        );
        let lens_one = rep_one.entities[0].lens_verified.as_ref().unwrap();
        assert!(lens_one.totality_proved && lens_one.roundtrip_proved);

        // `None` satisfies `Option[Positive]` -> MUST pass!
        let rep_none = check_evolution(&v1, &make_v2("None"));
        assert!(
            rep_none.safe_to_release,
            "None for Option[Positive] must pass: {:?}",
            rep_none
        );
        let lens_none = rep_none.entities[0].lens_verified.as_ref().unwrap();
        assert!(lens_none.totality_proved && lens_none.roundtrip_proved);

        // Unmodeled payload (`Option[Float64]` and `Option[List[Int64]]`) MUST fail closed!
        for unmodeled_ty in ["Option[Float64]", "Option[List[Int64]]"] {
            let v2_unmodeled = parse(&format!(
                r#"
import taut_evolve.evolve
@evolve.schema("cfg.Box")
pub record Box {{
    @evolve.field(1) id Int64 where self >= 0
    @evolve.field(2) x  {unmodeled_ty} = None
}}

@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(old Box@v1) Box@v2 {{
        Box@v2 {{ id = old.id, x = None }}
    }}
@evolve.retain(new.x)
pub pure fn down(new Box@v2) Box@v1 {{
        Box@v1 {{ id = new.id }}
    }}
"#
            ))
            .unwrap();
            let rep_unm = check_evolution(&v1, &v2_unmodeled);
            assert!(
                !rep_unm.safe_to_release,
                "unmodeled payload `{unmodeled_ty}` must fail closed: {:?}",
                rep_unm
            );
            let lens_unm = rep_unm.entities[0].lens_verified.as_ref().unwrap();
            assert!(
                !lens_unm.totality_proved,
                "unmodeled payload `{unmodeled_ty}` must return unproved: {:?}",
                lens_unm
            );
        }

        // Without lens: narrowing `Option[Int64]` -> `Option[Positive]` MUST be `NarrowingBreaking`!
        let v1_opt = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("cfg.Opt")
pub record Opt {
    @evolve.field(1) x Option[Int64]
}
"#,
        )
        .unwrap();
        let v2_opt = parse(
            r#"
import taut_evolve.evolve
pub type Positive = Int64 where self > 0
@evolve.schema("cfg.Opt")
pub record Opt {
    @evolve.field(1) x Option[Positive]
}
"#,
        )
        .unwrap();
        let rep_opt = check_evolution(&v1_opt, &v2_opt);
        assert!(!rep_opt.safe_to_release, "{:?}", rep_opt);
        assert_eq!(rep_opt.entities[0].verdict, CompatVerdict::NarrowingBreaking);
    }


    #[test]
    fn p1_3_signature_mismatch_rejected_before_solving() {
        // Exact reviewer reproducer: `up(o Other)` where `Other.value >= 5` registered as `V1 -> V2`
        // where `V1.value >= 0` MUST return Err before invoking Z3!
        let prog_wrong_up_param = parse(
            r#"
pub record V1 {
    value Int64 where self >= 0
}
pub record Other {
    value Int64 where self >= 5
}
pub record V2 {
    value Int64 where self >= 5
}

pub pure fn up(o Other) V2 {
    V2 { value = o.value }
}

pub pure fn down(n V2) V1 {
    V1 { value = n.value }
}
"#,
        )
        .unwrap();
        let err = verify_pure_migration_fns(
            &prog_wrong_up_param,
            "V1",
            "V2",
            "up",
            "down",
            None,
            &[],
            &[],
        )
        .expect_err("registering up(o Other) as V1 -> V2 must fail signature validation");
        assert!(
            err.contains("V1") && err.contains("Other"),
            "unexpected error: {err}"
        );

        // Mismatched `down` return type and mismatched archive type MUST also return Err!
        let prog_wrong_archive = parse(
            r#"
pub record V1 { value Int64 where self >= 0 }
pub record V2 { value Int64 where self > 0 }
pub record ArchA { orig Int64 }
pub record ArchB { orig Int64 }

pub pure fn up(o V1) (V2, Option[ArchA]) {
    if o.value == 0 {
        (V2 { value = 1 }, Some(ArchA { orig = 0 }))
    } else {
        (V2 { value = o.value }, None)
    }
}

pub pure fn down(n V2, a Option[ArchB]) V1 {
    V1 { value = n.value }
}
"#,
        )
        .unwrap();
        let err_arch = verify_pure_migration_fns(
            &prog_wrong_archive,
            "V1",
            "V2",
            "up",
            "down",
            None,
            &[],
            &[],
        )
        .expect_err("mismatched archive type between up and down must fail before solving");
        assert!(
            err_arch.contains("ArchA") && err_arch.contains("ArchB"),
            "unexpected error: {err_arch}"
        );

        // Wrong `reup` parameter type MUST also return Err!
        let prog_wrong_reup = parse(
            r#"
pub record V1 { value Int64 }
pub record Other { value Int64 where self >= 5 }
pub record V2 { value Int64 note Option[Text] }

pub pure fn up(o V1) V2 {
    V2 { value = o.value, note = None }
}
pub pure fn down(n V2) V1 {
    V1 { value = n.value }
}
pub pure fn reup(cur Other, retained_note Option[Text]) V2 {
    V2 { value = cur.value, note = retained_note }
}
"#,
        )
        .unwrap();
        let err_reup = verify_pure_migration_fns(
            &prog_wrong_reup,
            "V1",
            "V2",
            "up",
            "down",
            Some("reup"),
            &["note".into()],
            &[],
        )
        .expect_err("wrong reup first parameter type must fail before solving");
        assert!(
            err_reup.contains("V1") && err_reup.contains("Other"),
            "unexpected error: {err_reup}"
        );

        // Evolution block with wrong parameter type (`up(old Other)`) MUST also fail cleanly!
        let v1_evo = parse("@evolve.schema(\"E\") pub record E { value Int64 where self >= 0 }").unwrap();
        let v2_evo_bad_sig = parse(
            r#"
import taut_evolve.evolve
pub record Other { value Int64 where self >= 5 }
@evolve.schema("E") pub record E { value Int64 where self >= 5 }
@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(old Other) E@v2 { E@v2 { value = old.value } }
pub pure fn down(new E@v2) E@v1 { E@v1 { value = new.value } }
"#,
        )
        .unwrap();
        let rep_bad_sig = check_evolution(&v1_evo, &v2_evo_bad_sig);
        assert!(!rep_bad_sig.safe_to_release);
        let lens_bad = rep_bad_sig.entities[0].lens_verified.as_ref().unwrap();
        assert!(!lens_bad.totality_proved && !lens_bad.roundtrip_proved);
        assert!(
            lens_bad
                .details
                .iter()
                .any(|d| d.contains("Signature check FAILED")),
            "{:?}",
            lens_bad.details
        );
    }


    #[test]
    fn round2_1_enum_variant_where_predicate_enforced() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
pub enum Sensor {
    Reading { value Int },
}

@evolve.schema("iot.Sample")
pub record Sample {
    @evolve.field(1) s Sensor
}
"#,
        )
        .unwrap();

        // 1. Without lens: adding variant-level `where value > 0` MUST be NarrowingBreaking!
        let v2_no_lens = parse(
            r#"
import taut_evolve.evolve
pub enum Sensor {
    Reading { value Int } where value > 0,
}

@evolve.schema("iot.Sample")
pub record Sample {
    @evolve.field(1) s Sensor
}
"#,
        )
        .unwrap();
        let rep_no_lens = check_evolution(&v1, &v2_no_lens);
        assert!(
            !rep_no_lens.safe_to_release,
            "tightening enum variant where predicate must block release: {:?}",
            rep_no_lens
        );
        assert_eq!(
            rep_no_lens.entities[0].verdict,
            CompatVerdict::NarrowingBreaking,
            "{:?}",
            rep_no_lens.entities[0]
        );

        // 2. With copy-through up/down lens: MUST fail Law 1 (totality)!
        let v2_copy_lens = parse(
            r#"
import taut_evolve.evolve
pub enum Sensor {
    Reading { value Int } where value > 0,
}

@evolve.schema("iot.Sample")
pub record Sample {
    @evolve.field(1) s Sensor
}

@evolve.migration(entity = "Sample", from = "v1", to = "v2", down = down)
pub pure fn up(old Sample@v1) Sample@v2 {
        Sample@v2 { s = old.s }
    }
pub pure fn down(new Sample@v2) Sample@v1 {
        Sample@v1 { s = new.s }
    }
"#,
        )
        .unwrap();
        let rep_copy = check_evolution(&v1, &v2_copy_lens);
        assert!(!rep_copy.safe_to_release, "{:?}", rep_copy);
        let lens_copy = rep_copy.entities[0].lens_verified.as_ref().unwrap();
        assert!(
            !lens_copy.totality_proved,
            "copying Reading(0) into variant with `where value > 0` must fail Law 1: {:?}",
            lens_copy
        );

        // 3. Positive control: archiving non-positive values and restoring them in `down` MUST pass!
        let v2_archived = parse(
            r#"
import taut_evolve.evolve
pub enum Sensor {
    Reading { value Int } where value > 0,
}

@evolve.schema("iot.Sample")
pub record Sample {
    @evolve.field(1) s Sensor
}

@evolve.archive
pub record NonPosReading {
        orig Int where self <= 0
    }
@evolve.migration(entity = "Sample", from = "v1", to = "v2", down = down)
pub pure fn up(old Sample@v1) (Sample@v2, Option[NonPosReading]) {
        match old.s {
            Reading(v) => {
                if v <= 0 {
                    (Sample@v2 { s = Reading(1) }, Some(NonPosReading { orig = v }))
                } else {
                    (Sample@v2 { s = Reading(v) }, None)
                }
            }
        }
    }
pub pure fn down(new Sample@v2, arch Option[NonPosReading]) Sample@v1 {
        match new.s {
            Reading(v) => match arch {
                Some(a) if v == 1 => Sample@v1 { s = Reading(a.orig) }
                _ => Sample@v1 { s = Reading(v) }
            }
        }
    }
"#,
        )
        .unwrap();
        let rep_ok = check_evolution(&v1, &v2_archived);
        assert!(
            rep_ok.safe_to_release,
            "archive-preserving variant where migration must pass: {:?}",
            rep_ok
        );
    }


    #[test]
    fn round2_2_option_empty_enum_does_not_vacuously_prove_other_fields() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
pub enum Void {}

@evolve.schema("cfg.Rec")
pub record Rec {
    @evolve.field(1) val    Int
    @evolve.field(2) marker Option[Void]
}
"#,
        )
        .unwrap();

        // 1. Without lens: narrowing `val` to `val > 0` MUST be NarrowingBreaking (NOT HotfixCompatible)!
        let v2_no_lens = parse(
            r#"
import taut_evolve.evolve
pub enum Void {}

@evolve.schema("cfg.Rec")
pub record Rec {
    @evolve.field(1) val    Int where self > 0
    @evolve.field(2) marker Option[Void]
}
"#,
        )
        .unwrap();
        let rep_no_lens = check_evolution(&v1, &v2_no_lens);
        assert!(
            !rep_no_lens.safe_to_release,
            "Option[Void] must not make val > 0 vacuously true: {:?}",
            rep_no_lens
        );
        assert_eq!(
            rep_no_lens.entities[0].verdict,
            CompatVerdict::NarrowingBreaking,
            "{:?}",
            rep_no_lens.entities[0]
        );
        assert_eq!(
            rep_no_lens.entities[0]
                .counterexample
                .get("marker")
                .map(String::as_str),
            Some("None"),
            "{:?}",
            rep_no_lens.entities[0].counterexample
        );

        // 2. With lossy lens hardcoding `val = 1` in both `up` and `down`: MUST fail Law 2!
        let v2_lossy = parse(
            r#"
import taut_evolve.evolve
pub enum Void {}

@evolve.schema("cfg.Rec")
pub record Rec {
    @evolve.field(1) val    Int where self > 0
    @evolve.field(2) marker Option[Void]
}

@evolve.migration(entity = "Rec", from = "v1", to = "v2", down = down)
pub pure fn up(old Rec@v1) Rec@v2 {
        Rec@v2 { val = 1, marker = None }
    }
pub pure fn down(new Rec@v2) Rec@v1 {
        Rec@v1 { val = 1, marker = None }
    }
"#,
        )
        .unwrap();
        let rep_lossy = check_evolution(&v1, &v2_lossy);
        assert!(!rep_lossy.safe_to_release, "{:?}", rep_lossy);
        let lens = rep_lossy.entities[0].lens_verified.as_ref().unwrap();
        assert!(lens.totality_proved, "{:?}", lens);
        assert!(
            !lens.roundtrip_proved,
            "lossy val=1 lens with Option[Void] must fail Law 2: {:?}",
            lens
        );
        assert_eq!(
            lens.counterexample.get("marker").map(String::as_str),
            Some("None")
        );

        // 3. Result[Void, Int] must also keep `Err(v)` satisfiable and NOT vacate `val > 0`.
        let v1_res = parse(
            r#"
import taut_evolve.evolve
pub enum Void {}

@evolve.schema("cfg.Res")
pub record Res {
    @evolve.field(1) val Int
    @evolve.field(2) r   Result[Void, Int]
}
"#,
        )
        .unwrap();
        let v2_res = parse(
            r#"
import taut_evolve.evolve
pub enum Void {}

@evolve.schema("cfg.Res")
pub record Res {
    @evolve.field(1) val Int where self > 0
    @evolve.field(2) r   Result[Void, Int]
}
"#,
        )
        .unwrap();
        let rep_res = check_evolution(&v1_res, &v2_res);
        assert!(!rep_res.safe_to_release, "{:?}", rep_res);
        assert_eq!(
            rep_res.entities[0].verdict,
            CompatVerdict::NarrowingBreaking
        );
    }


    #[test]
    fn round2_3_v2_archive_cannot_shadow_v1_record_of_same_name() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
pub record Payload {
    v Int
}

@evolve.schema("msg.Envelope")
pub record Envelope {
    @evolve.field(1) p Payload
}
"#,
        )
        .unwrap();

        let make_v2 = |arch_name: &str| {
            parse(&format!(
                r#"
import taut_evolve.evolve
@evolve.schema("msg.Envelope")
pub record Envelope {{
    @evolve.field(1) v Int where self >= 0
}}

@evolve.migration(entity = "Envelope", from = "v1", to = "v2", down = down)
pub pure fn up(old Envelope@v1) (Envelope@v2, Option[{arch_name}]) {{
        (Envelope@v2 {{ v = old.p.v }}, None)
    }}
pub pure fn down(new Envelope@v2, arch Option[{arch_name}]) Envelope@v1 {{
        Envelope@v1 {{ p = Payload {{ v = new.v }} }}
    }}
"#
            ))
            .unwrap()
        };

        // Both colliding name `Payload` AND non-colliding `Snapshot` MUST reject negative `old.p.v`!
        for arch_name in ["Payload", "Snapshot"] {
            let rep = check_evolution(&v1, &make_v2(arch_name));
            assert!(
                !rep.safe_to_release,
                "archive `{arch_name}` must not shadow V1 record `Payload`: {:?}",
                rep
            );
            let lens = rep.entities[0].lens_verified.as_ref().unwrap();
            assert!(
                !lens.totality_proved,
                "copying unconstrained V1 Payload.v into v >= 0 must fail Law 1 (archive={arch_name}): {:?}",
                lens
            );
        }
    }


    #[test]
    fn round2_4_nested_record_stable_slot_renaming_and_swap() {
        // 1. Swapping field names across stable slots `@evolve.field(1)` and `@evolve.field(2)` MUST reject!
        let v1_swap = parse(
            r#"
import taut_evolve.evolve
pub record Inner {
    @evolve.field(1) a Int where self > 0
    @evolve.field(2) b Int
}

@evolve.schema("nest.Outer")
pub record Outer {
    @evolve.field(1) inner Inner
}
"#,
        )
        .unwrap();
        let v2_swap = parse(
            r#"
import taut_evolve.evolve
pub record Inner {
    @evolve.field(1) b Int
    @evolve.field(2) a Int where self > 0
}

@evolve.schema("nest.Outer")
pub record Outer {
    @evolve.field(1) inner Inner
}
"#,
        )
        .unwrap();
        let rep_swap = check_evolution(&v1_swap, &v2_swap);
        assert!(
            !rep_swap.safe_to_release,
            "swapping nested record slots 1 and 2 must block release: {:?}",
            rep_swap
        );
        assert_eq!(
            rep_swap.entities[0].verdict,
            CompatVerdict::DivergentBreaking,
            "{:?}",
            rep_swap.entities[0]
        );

        // 2. Renaming a single nested field while preserving `@evolve.field(1)` and constraint MUST pass!
        let v1_rename = parse(
            r#"
import taut_evolve.evolve
pub record Inner {
    @evolve.field(1) old_a Int where self > 0
}

@evolve.schema("nest.Outer")
pub record Outer {
    @evolve.field(1) inner Inner
}
"#,
        )
        .unwrap();
        let v2_rename = parse(
            r#"
import taut_evolve.evolve
pub record Inner {
    @evolve.field(1) new_a Int where self > 0
}

@evolve.schema("nest.Outer")
pub record Outer {
    @evolve.field(1) inner Inner
}
"#,
        )
        .unwrap();
        let rep_rename = check_evolution(&v1_rename, &v2_rename);
        assert!(
            rep_rename.safe_to_release,
            "renaming nested field with stable @evolve.field(1) must succeed: {:?}",
            rep_rename
        );
        assert_eq!(
            rep_rename.entities[0].verdict,
            CompatVerdict::HotfixCompatible,
            "{:?}",
            rep_rename.entities[0]
        );
    }


    #[test]
    fn round2_5_reup_param_plan_shared_between_signature_and_law3b() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("cfg.Item")
pub record Item {
    @evolve.field(1) amount Int where self >= 0
}
"#,
        )
        .unwrap();

        let make_v2 = |flag_expr: &str| {
            parse(&format!(
                r#"
import taut_evolve.evolve
@evolve.schema("cfg.Item")
pub record Item {{
    @evolve.field(1) amount Int where self > 0
    @evolve.field(2) flag   Int = 0
}}

@evolve.migration(entity = "Item", from = "v1", to = "v2", down = down, reup = reup)
pub pure fn up(old Item@v1) (Item@v2, Int) {{
        if old.amount == 0 {{
            (Item@v2 {{ amount = 1, flag = 0 }}, 0)
        }} else {{
            (Item@v2 {{ amount = old.amount, flag = 0 }}, 1)
        }}
    }}
@evolve.retain(new.flag)
pub pure fn down(new Item@v2, arch Int) Item@v1 {{
        if arch == 0 && new.amount == 1 {{
            Item@v1 {{ amount = 0 }}
        }} else {{
            Item@v1 {{ amount = new.amount }}
        }}
    }}
pub pure fn reup(current Item@v1, prev_arch Int, retained_flag Int) (Item@v2, Int) {{
        if current.amount == 0 {{
            (Item@v2 {{ amount = 1, flag = {flag_expr} }}, 0)
        }} else {{
            (Item@v2 {{ amount = current.amount, flag = {flag_expr} }}, 1)
        }}
    }}
"#
            ))
            .unwrap()
        };

        // Buggy `flag = prev_arch` MUST FAIL Law 3b (previously falsely proved true)!
        let rep_buggy = check_evolution(&v1, &make_v2("prev_arch"));
        assert!(
            !rep_buggy.safe_to_release,
            "clobbering retained_flag with prev_arch must be rejected: {:?}",
            rep_buggy
        );
        let lens_buggy = rep_buggy.entities[0].lens_verified.as_ref().unwrap();
        assert_eq!(
            lens_buggy.reup_proved,
            Some(false),
            "flag = prev_arch must fail reup: {:?}",
            lens_buggy
        );

        // Correct `flag = retained_flag` MUST PASS Law 3b (previously falsely rejected)!
        let rep_good = check_evolution(&v1, &make_v2("retained_flag"));
        assert!(
            rep_good.safe_to_release,
            "preserving retained_flag must pass: {:?}",
            rep_good
        );
        let lens_good = rep_good.entities[0].lens_verified.as_ref().unwrap();
        assert_eq!(
            lens_good.reup_proved,
            Some(true),
            "flag = retained_flag must pass reup: {:?}",
            lens_good
        );

        // Ambiguous unnamed params `(current, a Int, b Int)` where both archive and retained
        // field have type `Int` MUST fail signature validation before Z3!
        let v2_ambig = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("cfg.Item")
pub record Item {
    @evolve.field(1) amount Int where self > 0
    @evolve.field(2) flag   Int = 0
}

@evolve.migration(entity = "Item", from = "v1", to = "v2", down = down, reup = reup)
pub pure fn up(old Item@v1) (Item@v2, Int) {
        if old.amount == 0 {
            (Item@v2 { amount = 1, flag = 0 }, 0)
        } else {
            (Item@v2 { amount = old.amount, flag = 0 }, 1)
        }
    }
@evolve.retain(new.flag)
pub pure fn down(new Item@v2, arch Int) Item@v1 {
        if arch == 0 && new.amount == 1 {
            Item@v1 { amount = 0 }
        } else {
            Item@v1 { amount = new.amount }
        }
    }
pub pure fn reup(current Item@v1, a Int, b Int) (Item@v2, Int) {
        if current.amount == 0 {
            (Item@v2 { amount = 1, flag = b }, 0)
        } else {
            (Item@v2 { amount = current.amount, flag = b }, 1)
        }
    }
"#,
        )
        .unwrap();
        let rep_ambig = check_evolution(&v1, &v2_ambig);
        assert!(!rep_ambig.safe_to_release);
        let lens_ambig = rep_ambig.entities[0].lens_verified.as_ref().unwrap();
        assert!(
            lens_ambig
                .details
                .iter()
                .any(|d| d.contains("Signature check FAILED") && d.contains("ambiguous")),
            "{:?}",
            lens_ambig.details
        );

        // Verify the exact same behavior via `verify_pure_migration_fns`.
        for (flag_expr, expect_ok) in [("prev_arch", false), ("retained_flag", true)] {
            let prog = parse(&format!(
                r#"
pub record V1 {{ amount Int where self >= 0 }}
pub record V2 {{ amount Int where self > 0  flag Int = 0 }}

pub pure fn up(old V1) (V2, Int) {{
    if old.amount == 0 {{
        (V2 {{ amount = 1, flag = 0 }}, 0)
    }} else {{
        (V2 {{ amount = old.amount, flag = 0 }}, 1)
    }}
}}

pub pure fn down(new V2, arch Int) V1 {{
    if arch == 0 && new.amount == 1 {{
        V1 {{ amount = 0 }}
    }} else {{
        V1 {{ amount = new.amount }}
    }}
}}

pub pure fn reup(current V1, prev_arch Int, retained_flag Int) (V2, Int) {{
    if current.amount == 0 {{
        (V2 {{ amount = 1, flag = {flag_expr} }}, 0)
    }} else {{
        (V2 {{ amount = current.amount, flag = {flag_expr} }}, 1)
    }}
}}
"#
            ))
            .unwrap();
            let res = verify_pure_migration_fns(
                &prog,
                "V1",
                "V2",
                "up",
                "down",
                Some("reup"),
                &["flag".into()],
                &[],
            )
            .unwrap();
            assert_eq!(res.reup_proved, Some(expect_ok), "flag_expr={flag_expr}: {res:?}");
        }
    }


    #[test]
    fn round3_1_named_args_rejected_fail_closed_to_match_jit_aot() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) x Int
}
"#,
        )
        .unwrap();

        // Named argument reordering (`first(b = 0, a = 7)`) contradicts JIT & LLVM AOT
        // (which bind positionally and return 0), so verifier MUST fail closed!
        let v2_named = parse(
            r#"
import taut_evolve.evolve
pub pure fn first(a Int, b Int) Int { a }

@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) x Int
    @evolve.field(2) y Int where self == 7
}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(old E@v1) E@v2 {
        E@v2 { x = old.x, y = first(b = 0, a = 7) }
    }
@evolve.allow_loss(new.y)
pub pure fn down(new E@v2) E@v1 {
        E@v1 { x = new.x }
    }
"#,
        )
        .unwrap();
        let rep_named = check_evolution(&v1, &v2_named);
        assert!(
            !rep_named.safe_to_release,
            "named call arguments must fail closed: {:?}",
            rep_named
        );
        let lens_named = rep_named.entities[0].lens_verified.as_ref().unwrap();
        assert!(!lens_named.totality_proved, "{:?}", lens_named);

        // Positive control: positional `first(7, 0)` returns 7 in verifier, JIT, and AOT!
        let v2_pos = parse(
            r#"
import taut_evolve.evolve
pub pure fn first(a Int, b Int) Int { a }

@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) x Int
    @evolve.field(2) y Int where self == 7
}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(old E@v1) E@v2 {
        E@v2 { x = old.x, y = first(7, 0) }
    }
@evolve.allow_loss(new.y)
pub pure fn down(new E@v2) E@v1 {
        E@v1 { x = new.x }
    }
"#,
        )
        .unwrap();
        let rep_pos = check_evolution(&v1, &v2_pos);
        assert!(
            rep_pos.safe_to_release,
            "positional helper call must pass: {:?}",
            rep_pos
        );
    }


    #[test]
    fn round3_2_narrow_int_helper_param_preserves_bit_width() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) x Int
}
"#,
        )
        .unwrap();

        // `twice(100)` overflows Int8 (JIT/AOT return -56, not 200) -> MUST be rejected!
        let v2_overflow = parse(
            r#"
import taut_evolve.evolve
pub pure fn twice(x Int8) Int {
    (x + x) as Int
}

@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) x Int
    @evolve.field(2) y Int where self == 200
}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(old E@v1) E@v2 {
        E@v2 { x = old.x, y = twice(100) }
    }
@evolve.allow_loss(new.y)
pub pure fn down(new E@v2) E@v1 {
        E@v1 { x = new.x }
    }
"#,
        )
        .unwrap();
        let rep_ovf = check_evolution(&v1, &v2_overflow);
        assert!(
            !rep_ovf.safe_to_release,
            "Int8 overflow in twice(100) must be rejected: {:?}",
            rep_ovf
        );
        let lens_ovf = rep_ovf.entities[0].lens_verified.as_ref().unwrap();
        assert!(!lens_ovf.totality_proved, "{:?}", lens_ovf);

        // Positive control: `twice(50)` fits in Int8 (`50 + 50 == 100`) -> MUST pass!
        let v2_ok = parse(
            r#"
import taut_evolve.evolve
pub pure fn twice(x Int8) Int {
    (x + x) as Int
}

@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) x Int
    @evolve.field(2) y Int where self == 100
}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(old E@v1) E@v2 {
        E@v2 { x = old.x, y = twice(50) }
    }
@evolve.allow_loss(new.y)
pub pure fn down(new E@v2) E@v1 {
        E@v1 { x = new.x }
    }
"#,
        )
        .unwrap();
        let rep_ok = check_evolution(&v1, &v2_ok);
        assert!(
            rep_ok.safe_to_release,
            "non-overflowing twice(50) must pass: {:?}",
            rep_ok
        );
    }


    #[test]
    fn round3_3_local_archive_cannot_shadow_top_level_record_internal_field_type() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("cfg.Item")
pub record Item {
    @evolve.field(1) id Int
}
"#,
        )
        .unwrap();

        let make_v2 = |local_arch_name: &str| {
            parse(&format!(
                r#"
import taut_evolve.evolve
pub record Payload {{
    v Int where self > 0
}}

pub record Envelope {{
    p Payload
}}

@evolve.schema("cfg.Item")
pub record Item {{
    @evolve.field(1) id Int
}}

@evolve.archive
pub record {local_arch_name} {{
    v Int
}}

@evolve.migration(entity = "Item", from = "v1", to = "v2", down = down)
pub pure fn up(old Item@v1) (Item@v2, Envelope) {{
        (Item@v2 {{ id = old.id }}, Envelope {{ p = Payload {{ v = 0 }} }})
    }}
pub pure fn down(new Item@v2, arch Envelope) Item@v1 {{
        Item@v1 {{ id = new.id }}
    }}
"#
            ))
            .unwrap()
        };

        // Both colliding `archive Payload` AND non-colliding `archive LocalSnap` MUST reject v = 0!
        for local_name in ["Payload", "LocalSnap"] {
            let rep = check_evolution(&v1, &make_v2(local_name));
            assert!(
                !rep.safe_to_release,
                "local archive `{local_name}` must not shadow top-level Payload inside Envelope: {:?}",
                rep
            );
            let lens = rep.entities[0].lens_verified.as_ref().unwrap();
            assert!(
                !lens.totality_proved,
                "Envelope {{ p = Payload {{ v = 0 }} }} must fail Law 1 (local archive={local_name}): {:?}",
                lens
            );
        }
    }
