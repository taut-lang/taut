use taut_evolve::*;
use taut_syntax::*;


    #[test]
    fn round3_4_integer_widening_enforces_reup_v1_write_preservation() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("inv.Line")
pub record Line {
    @evolve.field(1) qty Int32
}
"#,
        )
        .unwrap();

        // Buggy `reup` overwrites V2-visible `qty` with 0 and hides `current.qty` in archive:
        // Law 3b MUST reject even when `qty` widens from `Int32` to `Int64`!
        let v2_buggy = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("inv.Line")
pub record Line {
    @evolve.field(1) qty  Int64
    @evolve.field(2) note Option[Text] = None
}

@evolve.archive
pub record SavedQty {
        orig Int32
    }
@evolve.migration(entity = "Line", from = "v1", to = "v2", down = down, reup = reup)
pub pure fn up(old Line@v1) (Line@v2, SavedQty) {
        (Line@v2 { qty = old.qty as Int64, note = None }, SavedQty { orig = old.qty })
    }
@evolve.retain(new.note)
pub pure fn down(new Line@v2, arch SavedQty) Line@v1 {
        Line@v1 { qty = arch.orig }
    }
pub pure fn reup(current Line@v1, retained_note Option[Text], prev_arch SavedQty) (Line@v2, SavedQty) {
        (Line@v2 { qty = 0, note = retained_note }, SavedQty { orig = current.qty })
    }
"#,
        )
        .unwrap();
        let rep_buggy = check_evolution(&v1, &v2_buggy);
        assert!(
            !rep_buggy.safe_to_release,
            "widening Int32 -> Int64 must not skip reup V1 write preservation: {:?}",
            rep_buggy
        );
        let lens_buggy = rep_buggy.entities[0].lens_verified.as_ref().unwrap();
        assert_eq!(
            lens_buggy.reup_proved,
            Some(false),
            "clobbering qty with 0 in reup must fail Law 3b: {:?}",
            lens_buggy
        );

        // Positive control: preserving `qty = current.qty as Int64` with lossless V2->V1 downgrade MUST pass!
        let v2_ok = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("inv.Line")
pub record Line {
    @evolve.field(1) qty  Int64 where -2147483648 <= self && self <= 2147483647
    @evolve.field(2) note Option[Text] = None
}

@evolve.archive
pub record SavedQty {
        orig Int32
    }
@evolve.migration(entity = "Line", from = "v1", to = "v2", down = down, reup = reup)
pub pure fn up(old Line@v1) (Line@v2, SavedQty) {
        (Line@v2 { qty = old.qty as Int64, note = None }, SavedQty { orig = old.qty })
    }
@evolve.retain(new.note)
pub pure fn down(new Line@v2, arch SavedQty) Line@v1 {
        Line@v1 { qty = new.qty as Int32 }
    }
pub pure fn reup(current Line@v1, retained_note Option[Text], prev_arch SavedQty) (Line@v2, SavedQty) {
        (Line@v2 { qty = current.qty as Int64, note = retained_note }, SavedQty { orig = current.qty })
    }
"#,
        )
        .unwrap();
        let rep_ok = check_evolution(&v1, &v2_ok);
        assert!(
            rep_ok.safe_to_release,
            "preserving widened qty in reup must pass: {:?}",
            rep_ok
        );
        let lens_ok = rep_ok.entities[0].lens_verified.as_ref().unwrap();
        assert_eq!(lens_ok.reup_proved, Some(true), "{:?}", lens_ok);
    }


    #[test]
    fn round3_5_distinct_enums_sharing_variant_name_rejected() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
pub enum Mode { Present, Absent }

@evolve.schema("cfg.Item")
pub record Item {
    @evolve.field(1) id Int
}
"#,
        )
        .unwrap();

        // Returning `Other.Present` where `Mode` is expected MUST be rejected!
        let v2_wrong_enum = parse(
            r#"
import taut_evolve.evolve
pub enum Mode { Present, Absent }
pub enum Other { Present }

@evolve.schema("cfg.Item")
pub record Item {
    @evolve.field(1) id   Int
    @evolve.field(2) mode Mode = Mode.Present
}

@evolve.migration(entity = "Item", from = "v1", to = "v2", down = down)
pub pure fn up(old Item@v1) Item@v2 {
        Item@v2 { id = old.id, mode = Other.Present }
    }
@evolve.allow_loss(new.mode)
pub pure fn down(new Item@v2) Item@v1 {
        Item@v1 { id = new.id }
    }
"#,
        )
        .unwrap();
        let rep_wrong = check_evolution(&v1, &v2_wrong_enum);
        assert!(
            !rep_wrong.safe_to_release,
            "Other.Present must not satisfy Mode field: {:?}",
            rep_wrong
        );
        let lens_wrong = rep_wrong.entities[0].lens_verified.as_ref().unwrap();
        assert!(!lens_wrong.totality_proved, "{:?}", lens_wrong);

        // Positive control: `Mode.Present` MUST pass!
        let v2_right_enum = parse(
            r#"
import taut_evolve.evolve
pub enum Mode { Present, Absent }
pub enum Other { Present }

@evolve.schema("cfg.Item")
pub record Item {
    @evolve.field(1) id   Int
    @evolve.field(2) mode Mode = Mode.Present
}

@evolve.migration(entity = "Item", from = "v1", to = "v2", down = down)
pub pure fn up(old Item@v1) Item@v2 {
        Item@v2 { id = old.id, mode = Mode.Present }
    }
@evolve.allow_loss(new.mode)
pub pure fn down(new Item@v2) Item@v1 {
        Item@v1 { id = new.id }
    }
"#,
        )
        .unwrap();
        let rep_right = check_evolution(&v1, &v2_right_enum);
        assert!(
            rep_right.safe_to_release,
            "Mode.Present must pass: {:?}",
            rep_right
        );
    }


    #[test]
    fn round3_6_if_branch_merge_rejects_mismatched_record_types_in_either_order() {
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

        for (cond, then_rec, else_rec) in [
            ("old.x >= 0", "E@v2 { x = old.x }", "Wrong { x = old.x }"),
            ("old.x < 0", "Wrong { x = old.x }", "E@v2 { x = old.x }"),
        ] {
            let v2 = parse(&format!(
                r#"
import taut_evolve.evolve
pub record Wrong {{
    x Int
}}

@evolve.schema("cfg.E")
pub record E {{
    @evolve.field(1) x Int
}}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(old E@v1) E@v2 {{
        if {cond} {{ {then_rec} }} else {{ {else_rec} }}
    }}
pub pure fn down(new E@v2) E@v1 {{
        E@v1 {{ x = new.x }}
    }}
"#
            ))
            .unwrap();
            let rep = check_evolution(&v1, &v2);
            assert!(
                !rep.safe_to_release,
                "mixing E@v2 and Wrong across if branches must fail in both orders (cond={cond}): {:?}",
                rep
            );
            let lens = rep.entities[0].lens_verified.as_ref().unwrap();
            assert!(!lens.totality_proved, "{:?}", lens);
        }
    }


    #[test]
    fn round4_1_allow_loss_bound_to_version_and_stable_slot() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) note Int
}
"#,
        )
        .unwrap();

        // V2 renames slot 1 (`note` -> `memo`) and adds slot 2 named `note`.
        // Declaring ONLY `allow_loss(n.note)` (V2 slot 2) must NEVER exempt V1 slot 1 (`note`)!
        let v2_buggy = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) memo Int
    @evolve.field(2) note Int
}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(o E@v1) E@v2 {
        E@v2 { memo = o.note, note = 0 }
    }
@evolve.allow_loss(n.note)
pub pure fn down(n E@v2) E@v1 {
        E@v1 { note = 0 }
    }
"#,
        )
        .unwrap();
        let rep_buggy = check_evolution(&v1, &v2_buggy);
        assert!(
            !rep_buggy.safe_to_release,
            "allow_loss(n.note) on V2 slot 2 must NOT exempt V1 slot 1: {:?}",
            rep_buggy
        );
        let lens_buggy = rep_buggy.entities[0].lens_verified.as_ref().unwrap();
        assert!(!lens_buggy.roundtrip_proved, "{:?}", lens_buggy);

        // Positive control 1: restoring V1 slot 1 from `n.memo` while dropping V2 slot 2 (`n.note`) MUST pass!
        let v2_ok = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) memo Int
    @evolve.field(2) note Int
}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(o E@v1) E@v2 {
        E@v2 { memo = o.note, note = 0 }
    }
@evolve.allow_loss(n.note)
pub pure fn down(n E@v2) E@v1 {
        E@v1 { note = n.memo }
    }
"#,
        )
        .unwrap();
        let rep_ok = check_evolution(&v1, &v2_ok);
        assert!(
            rep_ok.safe_to_release,
            "preserving slot 1 via n.memo while allow_loss(n.note) on slot 2 must pass: {:?}",
            rep_ok
        );

        // Positive control 2: explicitly allowing loss on BOTH slot 2 (`n.note`) and slot 1 (`n.memo`) passes!
        let v2_both_loss = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) memo Int
    @evolve.field(2) note Int
}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(o E@v1) E@v2 {
        E@v2 { memo = o.note, note = 0 }
    }
@evolve.allow_loss(n.note)
@evolve.allow_loss(n.memo)
pub pure fn down(n E@v2) E@v1 {
        E@v1 { note = 0 }
    }
"#,
        )
        .unwrap();
        let rep_both = check_evolution(&v1, &v2_both_loss);
        assert!(
            rep_both.safe_to_release,
            "explicitly allowing loss on both slots must pass: {:?}",
            rep_both
        );

        // Negative control: `allow_loss(o.note)` on `up` exempts V1 slot 1 ONLY, not V2 added slot 2!
        let v2_up_only = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) memo Int
    @evolve.field(2) note Int
}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
@evolve.allow_loss(o.note)
pub pure fn up(o E@v1) E@v2 {
        E@v2 { memo = 0, note = 0 }
    }
pub pure fn down(n E@v2) E@v1 {
        E@v1 { note = 0 }
    }
"#,
        )
        .unwrap();
        let rep_up_only = check_evolution(&v1, &v2_up_only);
        assert!(
            !rep_up_only.safe_to_release,
            "allow_loss(o.note) on V1 slot 1 must NOT satisfy Law 3a for V2 slot 2: {:?}",
            rep_up_only
        );
    }


    #[test]
    fn round4_2_reup_preserves_nested_record_writes_after_adding_field() {
        let v1 = parse(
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

        // Buggy `reup`: writes visible `qty = 0` into V2 while stashing real `cur.line.qty` in
        // archive so `down(reup)` passes — V2 added `Line.note`, which previously skipped Law 3b step 3!
        let v2_buggy = parse(
            r#"
import taut_evolve.evolve
pub record Line {
    @evolve.field(1) qty Int
    @evolve.field(2) note Int
}

@evolve.schema("shop.Order")
pub record Order {
    @evolve.field(1) line Line
}

@evolve.archive
pub record Saved {
        orig_qty Int
    }
@evolve.migration(entity = "Order", from = "v1", to = "v2", down = down, reup = reup)
pub pure fn up(o Order@v1) (Order@v2, Saved) {
        (Order@v2 { line = Line { qty = o.line.qty, note = 0 } }, Saved { orig_qty = o.line.qty })
    }
@evolve.allow_loss(n.line.note)
pub pure fn down(n Order@v2, a Saved) Order@v1 {
        Order@v1 { line = Line { qty = a.orig_qty } }
    }
pub pure fn reup(cur Order@v1, prev Saved) (Order@v2, Saved) {
        (Order@v2 { line = Line { qty = 0, note = 0 } }, Saved { orig_qty = cur.line.qty })
    }
"#,
        )
        .unwrap();
        let rep_buggy = check_evolution(&v1, &v2_buggy);
        assert!(
            !rep_buggy.safe_to_release,
            "reup dropping V1 write to nested line.qty must fail Law 3b even after adding Line.note: {:?}",
            rep_buggy
        );
        let lens_buggy = rep_buggy.entities[0].lens_verified.as_ref().unwrap();
        assert_eq!(lens_buggy.reup_proved, Some(false), "{:?}", lens_buggy);

        // Positive control: `reup` preserves `cur.line.qty` in V2's visible `line.qty` while
        // explicitly declaring `allow_loss(n.line.note)` for V2-only `Line.note` -> MUST pass!
        let v2_ok = parse(
            r#"
import taut_evolve.evolve
pub record Line {
    @evolve.field(1) qty Int
    @evolve.field(2) note Int
}

@evolve.schema("shop.Order")
pub record Order {
    @evolve.field(1) line Line
}

@evolve.archive
pub record Saved {
        orig_qty Int
    }
@evolve.migration(entity = "Order", from = "v1", to = "v2", down = down, reup = reup)
pub pure fn up(o Order@v1) (Order@v2, Saved) {
        (Order@v2 { line = Line { qty = o.line.qty, note = 0 } }, Saved { orig_qty = o.line.qty })
    }
@evolve.allow_loss(n.line.note)
pub pure fn down(n Order@v2, a Saved) Order@v1 {
        Order@v1 { line = Line { qty = n.line.qty } }
    }
pub pure fn reup(cur Order@v1, prev Saved) (Order@v2, Saved) {
        (Order@v2 { line = Line { qty = cur.line.qty, note = 0 } }, Saved { orig_qty = cur.line.qty })
    }
"#,
        )
        .unwrap();
        let rep_ok = check_evolution(&v1, &v2_ok);
        assert!(
            rep_ok.safe_to_release,
            "reup preserving nested cur.line.qty must pass: {:?}",
            rep_ok
        );
    }


    #[test]
    fn round4_3_record_lit_narrow_int_preserves_bit_width() {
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

        // `let r = R { x = 100 }; (r.x + r.x) as Int`: Int8 overflows (-56 in JIT/AOT, NOT 200)!
        let v2_overflow = parse(
            r#"
import taut_evolve.evolve
pub record R {
    x Int8
}

@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) x Int
    @evolve.field(2) y Int where self == 200
}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(o E@v1) E@v2 {
        let r = R { x = 100 }
        E@v2 { x = o.x, y = (r.x + r.x) as Int }
    }
@evolve.allow_loss(n.y)
pub pure fn down(n E@v2) E@v1 {
        E@v1 { x = n.x }
    }
"#,
        )
        .unwrap();
        let rep_ovf = check_evolution(&v1, &v2_overflow);
        assert!(
            !rep_ovf.safe_to_release,
            "Int8 overflow via RecordLit field read must be rejected: {:?}",
            rep_ovf
        );
        let lens_ovf = rep_ovf.entities[0].lens_verified.as_ref().unwrap();
        assert!(!lens_ovf.totality_proved, "{:?}", lens_ovf);

        // Positive control: `R { x = 50 }` fits and `50 + 50 == 100` does NOT overflow Int8 -> MUST pass!
        let v2_ok = parse(
            r#"
import taut_evolve.evolve
pub record R {
    x Int8
}

@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) x Int
    @evolve.field(2) y Int where self == 100
}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(o E@v1) E@v2 {
        let r = R { x = 50 }
        E@v2 { x = o.x, y = (r.x + r.x) as Int }
    }
@evolve.allow_loss(n.y)
pub pure fn down(n E@v2) E@v1 {
        E@v1 { x = n.x }
    }
"#,
        )
        .unwrap();
        let rep_ok = check_evolution(&v1, &v2_ok);
        assert!(
            rep_ok.safe_to_release,
            "non-overflowing RecordLit Int8 arithmetic must pass: {:?}",
            rep_ok
        );
    }


    #[test]
    fn round4_4_signed_unsigned_comparison_fails_closed_matching_runtime() {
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

        // `(1 as UInt64) > -1` returns 0 in JIT & LLVM AOT (unsigned icmp ugt), MUST NOT prove 7!
        let v2_mixed = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) x Int
    @evolve.field(2) y Int where self == 7
}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(o E@v1) E@v2 {
        let v = if (1 as UInt64) > -1 { 7 } else { 0 }
        E@v2 { x = o.x, y = v }
    }
@evolve.allow_loss(n.y)
pub pure fn down(n E@v2) E@v1 {
        E@v1 { x = n.x }
    }
"#,
        )
        .unwrap();
        let rep_mixed = check_evolution(&v1, &v2_mixed);
        assert!(
            !rep_mixed.safe_to_release,
            "mixed signed/unsigned comparison `(1 as UInt64) > -1` must fail closed: {:?}",
            rep_mixed
        );
        let lens_mixed = rep_mixed.entities[0].lens_verified.as_ref().unwrap();
        assert!(!lens_mixed.totality_proved, "{:?}", lens_mixed);

        // Positive control: comparing UInt64 against non-negative literal `0` or another UInt64 MUST pass!
        let v2_ok = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) x Int
    @evolve.field(2) y Int where self == 7
}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(o E@v1) E@v2 {
        let v = if (1 as UInt64) > 0 { 7 } else { 0 }
        E@v2 { x = o.x, y = v }
    }
@evolve.allow_loss(n.y)
pub pure fn down(n E@v2) E@v1 {
        E@v1 { x = n.x }
    }
"#,
        )
        .unwrap();
        let rep_ok = check_evolution(&v1, &v2_ok);
        assert!(
            rep_ok.safe_to_release,
            "unsigned comparison `(1 as UInt64) > 0` must pass: {:?}",
            rep_ok
        );
    }


    #[test]
    fn round4_5_source_eq_dispatches_user_impl_eq_never_bypasses() {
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

        // Custom `impl Eq for R` compares parity: `R { x = 1 } == R { x = 3 }` is TRUE in JIT/AOT!
        // Claiming the `else` branch (7) is taken MUST be rejected!
        let v2_wrong_branch = parse(
            r#"
import taut_evolve.evolve
pub record R {
    x Int
}

impl Eq for R {
    pub pure fn eq(self, other R) Bool {
        self.x % 2 == other.x % 2
    }
}

@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) x Int
    @evolve.field(2) y Int where self == 7
}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(o E@v1) E@v2 {
        let a = R { x = 1 }
        let b = R { x = 3 }
        let v = if a == b { 0 } else { 7 }
        E@v2 { x = o.x, y = v }
    }
@evolve.allow_loss(n.y)
pub pure fn down(n E@v2) E@v1 {
        E@v1 { x = n.x }
    }
"#,
        )
        .unwrap();
        let rep_wrong = check_evolution(&v1, &v2_wrong_branch);
        assert!(
            !rep_wrong.safe_to_release,
            "source `==` must dispatch to user `impl Eq for R`, not structural equality: {:?}",
            rep_wrong
        );
        let lens_wrong = rep_wrong.entities[0].lens_verified.as_ref().unwrap();
        assert!(!lens_wrong.totality_proved, "{:?}", lens_wrong);

        // Positive control: matching JIT/AOT (`a == b` is true, `a != b` is false -> 7) MUST pass!
        let v2_right_branch = parse(
            r#"
import taut_evolve.evolve
pub record R {
    x Int
}

impl Eq for R {
    pub pure fn eq(self, other R) Bool {
        self.x % 2 == other.x % 2
    }
}

@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) x Int
    @evolve.field(2) y Int where self == 7
}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(o E@v1) E@v2 {
        let a = R { x = 1 }
        let b = R { x = 3 }
        let v = if a == b && !(a != b) { 7 } else { 0 }
        E@v2 { x = o.x, y = v }
    }
@evolve.allow_loss(n.y)
pub pure fn down(n E@v2) E@v1 {
        E@v1 { x = n.x }
    }
"#,
        )
        .unwrap();
        let rep_right = check_evolution(&v1, &v2_right_branch);
        assert!(
            rep_right.safe_to_release,
            "source `==`/`!=` matching custom `impl Eq for R` must pass: {:?}",
            rep_right
        );

        // Positive control 2: `@derive(Eq)` works both before and after `expand_derives`
        // when `impl Eq for Int` is in scope (matching `taut check` E0207)!
        let mut v2_derived = parse(
            r#"
import taut_evolve.evolve
impl Eq for Int {
    pub pure fn eq(self, other Int) Bool {
        self == other
    }
}

@derive(Eq)
pub record R {
    x Int
}

@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) x Int
    @evolve.field(2) y Int where self == 7
}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(o E@v1) E@v2 {
        let a = R { x = 1 }
        let b = R { x = 3 }
        let v = if a == b { 0 } else { 7 }
        E@v2 { x = o.x, y = v }
    }
@evolve.allow_loss(n.y)
pub pure fn down(n E@v2) E@v1 {
        E@v1 { x = n.x }
    }
"#,
        )
        .unwrap();
        assert!(
            check_evolution(&v1, &v2_derived).safe_to_release,
            "unexpanded @derive(Eq) must pass"
        );
        expand_derives(&mut v2_derived);
        assert!(
            check_evolution(&v1, &v2_derived).safe_to_release,
            "expanded @derive(Eq) must pass"
        );

        // Negative control: `==` on a record WITHOUT `impl Eq` or `@derive(Eq)` must fail closed!
        let v2_no_eq = parse(
            r#"
import taut_evolve.evolve
pub record R {
    x Int
}

@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) x Int
    @evolve.field(2) y Int where self == 7
}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(o E@v1) E@v2 {
        let a = R { x = 1 }
        let b = R { x = 1 }
        let v = if a == b { 7 } else { 0 }
        E@v2 { x = o.x, y = v }
    }
@evolve.allow_loss(n.y)
pub pure fn down(n E@v2) E@v1 {
        E@v1 { x = n.x }
    }
"#,
        )
        .unwrap();
        let rep_no_eq = check_evolution(&v1, &v2_no_eq);
        assert!(
            !rep_no_eq.safe_to_release,
            "comparing record without `Eq` impl must fail closed: {:?}",
            rep_no_eq
        );
    }


    #[test]
    fn round4_6_record_lit_version_tag_enforced() {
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

        // Case 1: V2 adds `note`; `up` returns `E@v1 { ... }` and `down` returns `E@v2 { ... }` -> MUST fail!
        let v2_swapped_added = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) x Int
    @evolve.field(2) note Int
}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(o E@v1) E@v2 {
        E@v1 { x = o.x, note = 0 }
    }
@evolve.allow_loss(n.note)
pub pure fn down(n E@v2) E@v1 {
        E@v2 { x = n.x }
    }
"#,
        )
        .unwrap();
        let rep_swapped = check_evolution(&v1, &v2_swapped_added);
        assert!(
            !rep_swapped.safe_to_release,
            "contradictory @v1/@v2 tags on RecordLit must fail: {:?}",
            rep_swapped
        );
        let lens_swapped = rep_swapped.entities[0].lens_verified.as_ref().unwrap();
        assert!(!lens_swapped.totality_proved, "{:?}", lens_swapped);

        // Case 2: Same fields in V1 & V2, only `down` uses wrong `@v2` tag -> Law 2 MUST fail!
        let v2_wrong_down_tag = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) x Int
}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(o E@v1) E@v2 {
        E@v2 { x = o.x }
    }
pub pure fn down(n E@v2) E@v1 {
        E@v2 { x = n.x }
    }
"#,
        )
        .unwrap();
        let rep_down_tag = check_evolution(&v1, &v2_wrong_down_tag);
        assert!(
            !rep_down_tag.safe_to_release,
            "down returning E@v2 when E@v1 is expected must fail: {:?}",
            rep_down_tag
        );
        let lens_down_tag = rep_down_tag.entities[0].lens_verified.as_ref().unwrap();
        assert!(!lens_down_tag.roundtrip_proved, "{:?}", lens_down_tag);

        // Positive control: matching `@v2` in `up` and `@v1` in `down` MUST pass!
        let v2_ok = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) x Int
    @evolve.field(2) note Int
}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(o E@v1) E@v2 {
        E@v2 { x = o.x, note = 0 }
    }
@evolve.allow_loss(n.note)
pub pure fn down(n E@v2) E@v1 {
        E@v1 { x = n.x }
    }
"#,
        )
        .unwrap();
        let rep_ok = check_evolution(&v1, &v2_ok);
        assert!(
            rep_ok.safe_to_release,
            "consistent @v2/@v1 RecordLit tags must pass: {:?}",
            rep_ok
        );
    }


    #[test]
    fn round5_1_v2_helper_record_lit_resolves_v2_defaults_never_v1() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
pub record R {
    x Int
}

@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) a Int
}
"#,
        )
        .unwrap();

        // V2 changes R to `{ x Int8, pad Int = 0 }`. Omitting defaulted `pad` in `R { x = 100 }`
        // MUST resolve to V2's R (Int8), NOT fall back to V1's R (Int64)!
        // JIT & LLVM AOT return -56, so claiming `y == 200` MUST fail!
        let v2_overflow = parse(
            r#"
import taut_evolve.evolve
pub record R {
    x Int8
    pad Int = 0
}

pub pure fn calc() Int {
    let r = R { x = 100 }
    (r.x + r.x) as Int
}

@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) a Int
    @evolve.field(2) y Int where self == 200
}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(o E@v1) E@v2 {
        E@v2 { a = o.a, y = calc() }
    }
@evolve.allow_loss(n.y)
pub pure fn down(n E@v2) E@v1 {
        E@v1 { a = n.a }
    }
"#,
        )
        .unwrap();
        let rep_ovf = check_evolution(&v1, &v2_overflow);
        assert!(
            !rep_ovf.safe_to_release,
            "V2 helper RecordLit with omitted defaulted field must resolve to V2 R (Int8), not V1 R: {:?}",
            rep_ovf
        );
        let lens_ovf = rep_ovf.entities[0].lens_verified.as_ref().unwrap();
        assert!(!lens_ovf.totality_proved, "{:?}", lens_ovf);

        // Positive control: explicitly specifying `pad = 0` in `R { x = 50, pad = 0 }` fits in Int8 (`100`) -> MUST pass!
        let v2_ok = parse(
            r#"
import taut_evolve.evolve
pub record R {
    x Int8
    pad Int = 0
}

pub pure fn calc() Int {
    let r = R { x = 50, pad = 0 }
    (r.x + r.x) as Int + r.pad
}

@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) a Int
    @evolve.field(2) y Int where self == 100
}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(o E@v1) E@v2 {
        E@v2 { a = o.a, y = calc() }
    }
@evolve.allow_loss(n.y)
pub pure fn down(n E@v2) E@v1 {
        E@v1 { a = n.a }
    }
"#,
        )
        .unwrap();
        let rep_ok = check_evolution(&v1, &v2_ok);
        assert!(
            rep_ok.safe_to_release,
            "V2 helper RecordLit with explicit pad = 0 (non-overflowing) must pass: {:?}",
            rep_ok
        );
    }


    #[test]
    fn round5_2_scalar_explicit_eq_method_dispatches_user_impl_eq() {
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

        // User defines parity `impl Eq for Int`: `1.eq(3)` returns `true` (7) in JIT & LLVM AOT!
        // Claiming `y == 0` MUST be rejected!
        let v2_wrong = parse(
            r#"
import taut_evolve.evolve
impl Eq for Int {
    pub pure fn eq(self, other Int) Bool {
        self % 2 == other % 2
    }
}

@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) x Int
    @evolve.field(2) y Int where self == 0
}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(o E@v1) E@v2 {
        let a = 1
        let v = if a.eq(3) { 7 } else { 0 }
        E@v2 { x = o.x, y = v }
    }
@evolve.allow_loss(n.y)
pub pure fn down(n E@v2) E@v1 {
        E@v1 { x = n.x }
    }
"#,
        )
        .unwrap();
        let rep_wrong = check_evolution(&v1, &v2_wrong);
        assert!(
            !rep_wrong.safe_to_release,
            "explicit Int::eq call must dispatch to user `impl Eq for Int`: {:?}",
            rep_wrong
        );
        let lens_wrong = rep_wrong.entities[0].lens_verified.as_ref().unwrap();
        assert!(!lens_wrong.totality_proved, "{:?}", lens_wrong);

        // Positive control: `a.eq(3)` is true (7), while primitive `a == 3` is false -> MUST pass!
        let v2_right = parse(
            r#"
import taut_evolve.evolve
impl Eq for Int {
    pub pure fn eq(self, other Int) Bool {
        self % 2 == other % 2
    }
}

@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) x Int
    @evolve.field(2) y Int where self == 7
}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(o E@v1) E@v2 {
        let a = 1
        let v = if a.eq(3) && !(a == 3) { 7 } else { 0 }
        E@v2 { x = o.x, y = v }
    }
@evolve.allow_loss(n.y)
pub pure fn down(n E@v2) E@v1 {
        E@v1 { x = n.x }
    }
"#,
        )
        .unwrap();
        let rep_right = check_evolution(&v1, &v2_right);
        assert!(
            rep_right.safe_to_release,
            "explicit Int::eq returning 7 matching JIT/AOT must pass: {:?}",
            rep_right
        );
    }


    #[test]
    fn round5_3_tuple_and_enum_source_eq_without_impl_eq_fail_closed() {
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

        // 1. Tuple `a == b`: JIT & LLVM AOT compare heap pointers (`false`), MUST fail closed!
        let v2_tuple_eq = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) x Int
    @evolve.field(2) y Int where self == 7
}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(o E@v1) E@v2 {
        let a = (1, 2)
        let b = (1, 2)
        let v = if a == b { 7 } else { 0 }
        E@v2 { x = o.x, y = v }
    }
@evolve.allow_loss(n.y)
pub pure fn down(n E@v2) E@v1 {
        E@v1 { x = n.x }
    }
"#,
        )
        .unwrap();
        let rep_tup = check_evolution(&v1, &v2_tuple_eq);
        assert!(
            !rep_tup.safe_to_release,
            "tuple `==` must fail closed (runtime compares heap pointers): {:?}",
            rep_tup
        );

        // 2. Enum `a == b` without `impl Eq`: JIT returns `false`, AOT returns `true`, MUST fail closed!
        let v2_enum_eq = parse(
            r#"
import taut_evolve.evolve
pub enum Mode {
    A
    B
}

@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) x Int
    @evolve.field(2) y Int where self == 7
}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(o E@v1) E@v2 {
        let a = Mode.A
        let b = Mode.A
        let v = if a == b { 7 } else { 0 }
        E@v2 { x = o.x, y = v }
    }
@evolve.allow_loss(n.y)
pub pure fn down(n E@v2) E@v1 {
        E@v1 { x = n.x }
    }
"#,
        )
        .unwrap();
        let rep_en = check_evolution(&v1, &v2_enum_eq);
        assert!(
            !rep_en.safe_to_release,
            "enum `==` without explicit `impl Eq` must fail closed: {:?}",
            rep_en
        );

        // 3. Positive control: element-wise tuple comparison & `match` on enum (or explicit `impl Eq`) pass!
        let v2_ok = parse(
            r#"
import taut_evolve.evolve
pub enum Mode {
    A
    B
}

impl Eq for Mode {
    pub pure fn eq(self, other Mode) Bool {
        match self {
            Mode.A => match other { Mode.A => true _ => false }
            Mode.B => match other { Mode.B => true _ => false }
        }
    }
}

@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) x Int
    @evolve.field(2) y Int where self == 7
}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(o E@v1) E@v2 {
        let a = (1, 2)
        let b = (1, 2)
        let m1 = Mode.A
        let m2 = Mode.A
        let v = if a.0 == b.0 && a.1 == b.1 && m1 == m2 { 7 } else { 0 }
        E@v2 { x = o.x, y = v }
    }
@evolve.allow_loss(n.y)
pub pure fn down(n E@v2) E@v1 {
        E@v1 { x = n.x }
    }
"#,
        )
        .unwrap();
        let rep_ok = check_evolution(&v1, &v2_ok);
        assert!(
            rep_ok.safe_to_release,
            "explicit elementwise tuple compare + explicit impl Eq for enum must pass: {:?}",
            rep_ok
        );
    }


    #[test]
    fn round5_4_nested_added_v2_field_requires_retain_or_allow_loss() {
        let v1 = parse(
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

        // Negative reproducer: V2 adds `line.note Option[Int]`, `down` copies only `qty`,
        // `reup` hardcodes `note = None` with NO `retain`/`allow_loss` -> MUST fail Law 3a!
        let v2_silent_drop = parse(
            r#"
import taut_evolve.evolve
pub record Line {
    @evolve.field(1) qty Int
    @evolve.field(2) note Option[Int]
}

@evolve.schema("shop.Order")
pub record Order {
    @evolve.field(1) line Line
}

@evolve.migration(entity = "Order", from = "v1", to = "v2", down = down, reup = reup)
pub pure fn up(o Order@v1) Order@v2 {
        Order@v2 { line = Line { qty = o.line.qty, note = None } }
    }
pub pure fn down(n Order@v2) Order@v1 {
        Order@v1 { line = Line { qty = n.line.qty } }
    }
pub pure fn reup(cur Order@v1) Order@v2 {
        Order@v2 { line = Line { qty = cur.line.qty, note = None } }
    }
"#,
        )
        .unwrap();
        let rep_drop = check_evolution(&v1, &v2_silent_drop);
        assert!(
            !rep_drop.safe_to_release,
            "silently dropping V2-added nested field line.note without retain/allow_loss must fail: {:?}",
            rep_drop
        );
        let lens_drop = rep_drop.entities[0].lens_verified.as_ref().unwrap();
        assert!(!lens_drop.roundtrip_proved, "{:?}", lens_drop);

        // Negative control 2: `retain(n.line.note)` declared, but `reup` ignores retained_note and writes `None` -> MUST fail Law 3b!
        let v2_bad_reup = parse(
            r#"
import taut_evolve.evolve
pub record Line {
    @evolve.field(1) qty Int
    @evolve.field(2) note Option[Int]
}

@evolve.schema("shop.Order")
pub record Order {
    @evolve.field(1) line Line
}

@evolve.migration(entity = "Order", from = "v1", to = "v2", down = down, reup = reup)
pub pure fn up(o Order@v1) Order@v2 {
        Order@v2 { line = Line { qty = o.line.qty, note = None } }
    }
@evolve.retain(n.line.note)
pub pure fn down(n Order@v2) Order@v1 {
        Order@v1 { line = Line { qty = n.line.qty } }
    }
pub pure fn reup(cur Order@v1, retained_note Option[Int]) Order@v2 {
        Order@v2 { line = Line { qty = cur.line.qty, note = None } }
    }
"#,
        )
        .unwrap();
        let rep_bad_reup = check_evolution(&v1, &v2_bad_reup);
        assert!(
            !rep_bad_reup.safe_to_release,
            "reup dropping retained nested field line.note must fail Law 3b: {:?}",
            rep_bad_reup
        );
        let lens_bad = rep_bad_reup.entities[0].lens_verified.as_ref().unwrap();
        assert_eq!(lens_bad.reup_proved, Some(false), "{:?}", lens_bad);

        // Positive control: `retain(n.line.note)` + `reup` preserving BOTH `cur.line.qty` AND `retained_note` -> MUST pass!
        let v2_good_retain = parse(
            r#"
import taut_evolve.evolve
pub record Line {
    @evolve.field(1) qty Int
    @evolve.field(2) note Option[Int]
}

@evolve.schema("shop.Order")
pub record Order {
    @evolve.field(1) line Line
}

@evolve.migration(entity = "Order", from = "v1", to = "v2", down = down, reup = reup)
pub pure fn up(o Order@v1) Order@v2 {
        Order@v2 { line = Line { qty = o.line.qty, note = None } }
    }
@evolve.retain(n.line.note)
pub pure fn down(n Order@v2) Order@v1 {
        Order@v1 { line = Line { qty = n.line.qty } }
    }
pub pure fn reup(cur Order@v1, retained_note Option[Int]) Order@v2 {
        Order@v2 { line = Line { qty = cur.line.qty, note = retained_note } }
    }
"#,
        )
        .unwrap();
        let rep_good = check_evolution(&v1, &v2_good_retain);
        assert!(
            rep_good.safe_to_release,
            "retaining nested line.note and preserving cur.line.qty must pass: {:?}",
            rep_good
        );
    }


    #[test]
    fn round5_5_expanded_tuple_enforces_reup_v1_write_preservation() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) pair (Int, Int)
}
"#,
        )
        .unwrap();

        // Negative reproducer: shared field expands `(Int, Int)` -> `(Int, Int, Bool)`.
        // `reup` overwrites slot 0 with `0` while stashing real `cur.pair.0` in archive -> MUST fail Law 3b!
        let v2_buggy = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) pair (Int, Int, Bool)
}

@evolve.archive
pub record Saved {
        orig0 Int
    }
@evolve.migration(entity = "E", from = "v1", to = "v2", down = down, reup = reup)
pub pure fn up(o E@v1) (E@v2, Saved) {
        (E@v2 { pair = (o.pair.0, o.pair.1, false) }, Saved { orig0 = o.pair.0 })
    }
@evolve.allow_loss(n.pair.2)
pub pure fn down(n E@v2, a Saved) E@v1 {
        E@v1 { pair = (a.orig0, n.pair.1) }
    }
pub pure fn reup(cur E@v1, prev Saved) (E@v2, Saved) {
        (E@v2 { pair = (0, cur.pair.1, false) }, Saved { orig0 = cur.pair.0 })
    }
"#,
        )
        .unwrap();
        let rep_buggy = check_evolution(&v1, &v2_buggy);
        assert!(
            !rep_buggy.safe_to_release,
            "reup overwriting original tuple position 0 after appending Bool must fail Law 3b: {:?}",
            rep_buggy
        );
        let lens_buggy = rep_buggy.entities[0].lens_verified.as_ref().unwrap();
        assert_eq!(lens_buggy.reup_proved, Some(false), "{:?}", lens_buggy);

        // Positive control: `reup` preserves `cur.pair.0` and `cur.pair.1` (and retains `pair.2`) -> MUST pass!
        let v2_ok = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) pair (Int, Int, Bool)
}

@evolve.archive
pub record Saved {
        orig0 Int
    }
@evolve.migration(entity = "E", from = "v1", to = "v2", down = down, reup = reup)
pub pure fn up(o E@v1) (E@v2, Saved) {
        (E@v2 { pair = (o.pair.0, o.pair.1, false) }, Saved { orig0 = o.pair.0 })
    }
@evolve.retain(n.pair.2)
pub pure fn down(n E@v2, a Saved) E@v1 {
        E@v1 { pair = (n.pair.0, n.pair.1) }
    }
pub pure fn reup(cur E@v1, retained_pair_2 Bool, prev Saved) (E@v2, Saved) {
        (E@v2 { pair = (cur.pair.0, cur.pair.1, retained_pair_2) }, Saved { orig0 = cur.pair.0 })
    }
"#,
        )
        .unwrap();
        let rep_ok = check_evolution(&v1, &v2_ok);
        assert!(
            rep_ok.safe_to_release,
            "reup preserving expanded tuple positions 0, 1 and retaining position 2 must pass: {:?}",
            rep_ok
        );
    }


    #[test]
    fn round6_1_omitted_nonzero_default_field_fails_closed() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) a Int
}
"#,
        )
        .unwrap();

        // Negative reproducer: `R { x = 3 }.step` omits `step Int = 7`.
        // JIT & LLVM AOT zero-initialize omitted fields (return 0), NOT 7 -> MUST fail closed!
        let v2_omitted = parse(
            r#"
import taut_evolve.evolve
pub record R {
    x Int
    step Int = 7
}

@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) a Int
    @evolve.field(2) y Int where self == 7
}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(o E@v1) E@v2 {
        let r = R { x = 3 }
        E@v2 { a = o.a, y = r.step }
    }
@evolve.allow_loss(n.y)
pub pure fn down(n E@v2) E@v1 {
        E@v1 { a = n.a }
    }
"#,
        )
        .unwrap();
        let rep_omit = check_evolution(&v1, &v2_omitted);
        assert!(
            !rep_omit.safe_to_release,
            "omitted defaulted field `step Int = 7` must fail closed: {:?}",
            rep_omit
        );
        let lens_omit = rep_omit.entities[0].lens_verified.as_ref().unwrap();
        assert!(!lens_omit.totality_proved, "{:?}", lens_omit);

        // Positive control: explicitly writing `step = 7` matches JIT, LLVM AOT, and verifier!
        let v2_explicit = parse(
            r#"
import taut_evolve.evolve
pub record R {
    x Int
    step Int = 7
}

@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) a Int
    @evolve.field(2) y Int where self == 7
}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(o E@v1) E@v2 {
        let r = R { x = 3, step = 7 }
        E@v2 { a = o.a, y = r.step }
    }
@evolve.allow_loss(n.y)
pub pure fn down(n E@v2) E@v1 {
        E@v1 { a = n.a }
    }
"#,
        )
        .unwrap();
        let rep_exp = check_evolution(&v1, &v2_explicit);
        assert!(
            rep_exp.safe_to_release,
            "explicitly initialized `R {{ x = 3, step = 7 }}` must pass: {:?}",
            rep_exp
        );
    }


    #[test]
    fn round6_2_scalar_eq_distinguishes_int_vs_int64_and_rejects_missing_method() {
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

        // 1. Both `Int.eq` (false) and `Int64.eq` (true) defined:
        //    `let a Int64 = 1; a.eq(a)` MUST pick `Int64.eq` (true), NOT `Int.eq` (false)!
        let v2_wrong_branch = parse(
            r#"
import taut_evolve.evolve
impl Eq for Int {
    pub pure fn eq(self, other Int) Bool { false }
}

impl Eq for Int64 {
    pub pure fn eq(self, other Int64) Bool { true }
}

@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) x Int
    @evolve.field(2) y Int where self == 0
}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(o E@v1) E@v2 {
        let a Int64 = 1
        let v = if a.eq(a) { 7 } else { 0 }
        E@v2 { x = o.x, y = v }
    }
@evolve.allow_loss(n.y)
pub pure fn down(n E@v2) E@v1 {
        E@v1 { x = n.x }
    }
"#,
        )
        .unwrap();
        let rep_wrong = check_evolution(&v1, &v2_wrong_branch);
        assert!(
            !rep_wrong.safe_to_release,
            "let a Int64 = 1; a.eq(a) must dispatch to Int64.eq (true -> 7), not Int.eq (0): {:?}",
            rep_wrong
        );

        // Positive control: `a.eq(a)` (Int64) -> true, `b.eq(b)` (Int) -> false!
        let v2_right_branch = parse(
            r#"
import taut_evolve.evolve
impl Eq for Int {
    pub pure fn eq(self, other Int) Bool { false }
}

impl Eq for Int64 {
    pub pure fn eq(self, other Int64) Bool { true }
}

@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) x Int
    @evolve.field(2) y Int where self == 7
}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(o E@v1) E@v2 {
        let a Int64 = 1
        let b Int = 1
        let v = if a.eq(a) && !b.eq(b) { 7 } else { 0 }
        E@v2 { x = o.x, y = v }
    }
@evolve.allow_loss(n.y)
pub pure fn down(n E@v2) E@v1 {
        E@v1 { x = n.x }
    }
"#,
        )
        .unwrap();
        let rep_right = check_evolution(&v1, &v2_right_branch);
        assert!(
            rep_right.safe_to_release,
            "Int64.eq and Int.eq exact dispatch must pass: {:?}",
            rep_right
        );

        // 2. No `eq` method defined on `Int` at all -> MUST fail closed (matching E0207)!
        let v2_no_eq = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) x Int
    @evolve.field(2) y Int where self == 7
}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(o E@v1) E@v2 {
        let a = 1
        let v = if a.eq(a) { 7 } else { 0 }
        E@v2 { x = o.x, y = v }
    }
@evolve.allow_loss(n.y)
pub pure fn down(n E@v2) E@v1 {
        E@v1 { x = n.x }
    }
"#,
        )
        .unwrap();
        let rep_no_eq = check_evolution(&v1, &v2_no_eq);
        assert!(
            !rep_no_eq.safe_to_release,
            "calling .eq() on scalar with no impl Eq must fail closed (matching E0207): {:?}",
            rep_no_eq
        );
    }


    #[test]
    fn round6_3_added_v2_enum_variant_requires_explicit_allow_loss() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
pub enum Mode {
    On
    Off
}

@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) mode Mode
}
"#,
        )
        .unwrap();

        // Negative reproducer: V2 adds `Config(Int)`; `down`/`reup` collapse it to `On` with NO policy!
        let v2_silent = parse(
            r#"
import taut_evolve.evolve
pub enum Mode {
    On
    Off
    Config { val Int }
}

@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) mode Mode
}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down, reup = reup)
pub pure fn up(o E@v1) E@v2 {
        let m = match o.mode {
            Mode.On => Mode.On
            Mode.Off => Mode.Off
        }
        E@v2 { mode = m }
    }
pub pure fn down(n E@v2) E@v1 {
        let m = match n.mode {
            Mode.On => Mode.On
            Mode.Off => Mode.Off
            Mode.Config(_) => Mode.On
        }
        E@v1 { mode = m }
    }
pub pure fn reup(cur E@v1) E@v2 {
        let m = match cur.mode {
            Mode.On => Mode.On
            Mode.Off => Mode.Off
        }
        E@v2 { mode = m }
    }
"#,
        )
        .unwrap();
        let rep_silent = check_evolution(&v1, &v2_silent);
        assert!(
            !rep_silent.safe_to_release,
            "silently dropping V2-added enum variant Mode.Config without allow_loss must fail: {:?}",
            rep_silent
        );
        let lens_silent = rep_silent.entities[0].lens_verified.as_ref().unwrap();
        assert!(!lens_silent.roundtrip_proved, "{:?}", lens_silent);

        // Positive control: `allow_loss(n.mode.Config)` allows dropping ONLY `Config` while protecting `On`/`Off`!
        let v2_allowed = parse(
            r#"
import taut_evolve.evolve
pub enum Mode {
    On
    Off
    Config { val Int }
}

@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) mode Mode
}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down, reup = reup)
pub pure fn up(o E@v1) E@v2 {
        let m = match o.mode {
            Mode.On => Mode.On
            Mode.Off => Mode.Off
        }
        E@v2 { mode = m }
    }
@evolve.allow_loss(n.mode.Config)
pub pure fn down(n E@v2) E@v1 {
        let m = match n.mode {
            Mode.On => Mode.On
            Mode.Off => Mode.Off
            Mode.Config(_) => Mode.On
        }
        E@v1 { mode = m }
    }
pub pure fn reup(cur E@v1) E@v2 {
        let m = match cur.mode {
            Mode.On => Mode.On
            Mode.Off => Mode.Off
        }
        E@v2 { mode = m }
    }
"#,
        )
        .unwrap();
        let rep_allowed = check_evolution(&v1, &v2_allowed);
        assert!(
            rep_allowed.safe_to_release,
            "allow_loss(n.mode.Config) must allow dropping Config while keeping On/Off protected: {:?}",
            rep_allowed
        );

        // Sibling protection check: with `allow_loss(n.mode.Config)`, corrupting `Off -> On` MUST still fail!
        let v2_corrupt_off = parse(
            r#"
import taut_evolve.evolve
pub enum Mode {
    On
    Off
    Config { val Int }
}

@evolve.schema("cfg.E")
pub record E {
    @evolve.field(1) mode Mode
}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(o E@v1) E@v2 {
        let m = match o.mode {
            Mode.On => Mode.On
            Mode.Off => Mode.Off
        }
        E@v2 { mode = m }
    }
@evolve.allow_loss(n.mode.Config)
pub pure fn down(n E@v2) E@v1 {
        E@v1 { mode = Mode.On }
    }
"#,
        )
        .unwrap();
        let rep_corrupt = check_evolution(&v1, &v2_corrupt_off);
        assert!(
            !rep_corrupt.safe_to_release,
            "allow_loss(n.mode.Config) must NOT exempt existing variant Mode.Off: {:?}",
            rep_corrupt
        );
    }


    #[test]
    fn round6_4_renamed_nested_record_enforces_reup_write_preservation() {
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

        // Negative reproducer: nested record renamed `LineV1` -> `LineV2`, both have `@evolve.field(1) qty`.
        // `reup` overwrites visible `qty` with 0 while stashing real qty in archive -> MUST fail Law 3b!
        let v2_buggy = parse(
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
        Order@v1 { line = LineV1 { qty = a.orig_qty } }
    }
pub pure fn reup(cur Order@v1, prev Saved) (Order@v2, Saved) {
        (Order@v2 { line = LineV2 { qty = 0, note = 0 } }, Saved { orig_qty = cur.line.qty })
    }
"#,
        )
        .unwrap();
        let rep_buggy = check_evolution(&v1, &v2_buggy);
        assert!(
            !rep_buggy.safe_to_release,
            "renamed nested record LineV1->LineV2 must still enforce reup write preservation on slot 1 (qty): {:?}",
            rep_buggy
        );
        let lens_buggy = rep_buggy.entities[0].lens_verified.as_ref().unwrap();
        assert_eq!(lens_buggy.reup_proved, Some(false), "{:?}", lens_buggy);

        // Positive control: `reup` preserves `cur.line.qty` -> MUST pass!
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
        let rep_ok = check_evolution(&v1, &v2_ok);
        assert!(
            rep_ok.safe_to_release,
            "renamed nested record LineV1->LineV2 preserving cur.line.qty must pass: {:?}",
            rep_ok
        );
    }


    #[test]
    fn round6_5_option_nested_path_allow_loss_works_and_protects_siblings() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
pub record Line {
    @evolve.field(1) qty Int
}

@evolve.schema("shop.Order")
pub record Order {
    @evolve.field(1) line Option[Line]
}
"#,
        )
        .unwrap();

        // 1. Without policy -> Law 3a rejects and suggests `allow_loss(line.Some.note)`.
        let v2_no_pol = parse(
            r#"
import taut_evolve.evolve
pub record Line {
    @evolve.field(1) qty Int
    @evolve.field(2) note Int
}

@evolve.schema("shop.Order")
pub record Order {
    @evolve.field(1) line Option[Line]
}

@evolve.migration(entity = "Order", from = "v1", to = "v2", down = down)
pub pure fn up(o Order@v1) Order@v2 {
        let l = match o.line {
            Some(x) => Some(Line { qty = x.qty, note = 0 })
            None => None
        }
        Order@v2 { line = l }
    }
pub pure fn down(n Order@v2) Order@v1 {
        let l = match n.line {
            Some(x) => Some(Line { qty = x.qty })
            None => None
        }
        Order@v1 { line = l }
    }
"#,
        )
        .unwrap();
        let rep_no_pol = check_evolution(&v1, &v2_no_pol);
        assert!(!rep_no_pol.safe_to_release, "{:?}", rep_no_pol);
        let lens_no_pol = rep_no_pol.entities[0].lens_verified.as_ref().unwrap();
        assert!(
            lens_no_pol
                .details
                .iter()
                .any(|d| d.contains("allow_loss(line.Some.note)")),
            "diagnostic should suggest actionable `allow_loss(line.Some.note)`: {:?}",
            lens_no_pol.details
        );

        // 2. Writing the EXACT suggested `allow_loss(n.line.Some.note)` MUST pass!
        let v2_exact_pol = parse(
            r#"
import taut_evolve.evolve
pub record Line {
    @evolve.field(1) qty Int
    @evolve.field(2) note Int
}

@evolve.schema("shop.Order")
pub record Order {
    @evolve.field(1) line Option[Line]
}

@evolve.migration(entity = "Order", from = "v1", to = "v2", down = down)
pub pure fn up(o Order@v1) Order@v2 {
        let l = match o.line {
            Some(x) => Some(Line { qty = x.qty, note = 0 })
            None => None
        }
        Order@v2 { line = l }
    }
@evolve.allow_loss(n.line.Some.note)
pub pure fn down(n Order@v2) Order@v1 {
        let l = match n.line {
            Some(x) => Some(Line { qty = x.qty })
            None => None
        }
        Order@v1 { line = l }
    }
"#,
        )
        .unwrap();
        let rep_exact = check_evolution(&v1, &v2_exact_pol);
        assert!(
            rep_exact.safe_to_release,
            "allow_loss(n.line.Some.note) must be accepted: {:?}",
            rep_exact
        );

        // 3. Sibling protection: with `allow_loss(n.line.Some.note)`, zeroing `qty` MUST still fail!
        let v2_drops_qty = parse(
            r#"
import taut_evolve.evolve
pub record Line {
    @evolve.field(1) qty Int
    @evolve.field(2) note Int
}

@evolve.schema("shop.Order")
pub record Order {
    @evolve.field(1) line Option[Line]
}

@evolve.migration(entity = "Order", from = "v1", to = "v2", down = down)
pub pure fn up(o Order@v1) Order@v2 {
        let l = match o.line {
            Some(x) => Some(Line { qty = x.qty, note = 0 })
            None => None
        }
        Order@v2 { line = l }
    }
@evolve.allow_loss(n.line.Some.note)
pub pure fn down(n Order@v2) Order@v1 {
        let l = match n.line {
            Some(x) => Some(Line { qty = 0 })
            None => None
        }
        Order@v1 { line = l }
    }
"#,
        )
        .unwrap();
        let rep_drops = check_evolution(&v1, &v2_drops_qty);
        assert!(
            !rep_drops.safe_to_release,
            "allow_loss(n.line.Some.note) must keep sibling line.Some.qty protected: {:?}",
            rep_drops
        );
    }
