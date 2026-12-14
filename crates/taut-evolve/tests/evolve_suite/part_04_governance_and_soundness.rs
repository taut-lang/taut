use taut_evolve::*;
use taut_syntax::*;


    #[test]
    fn round11_2_nested_match_preserves_option_and_result_alias_payload_type() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("nestmatch.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        let make_opt_v2 = |expected: i64| {
            parse(&format!(
                r#"
import taut_evolve.evolve
pub record R {{ x Int }}
pub type RR = R
impl Eq for R {{ pure fn eq(self, other R) Bool {{ false }} }}
impl Eq for RR {{ pure fn eq(self, other RR) Bool {{ true }} }}

pub pure fn pick(k Int, p Option[RR]) Int {{
    let b R = R {{ x = 4 }}
    let c = match k {{
        1 => match p {{
            Some(z) => z
            _ => b
        }}
        _ => b
    }}
    if c.eq(c) {{ 7 }} else {{ 0 }}
}}

@evolve.schema("nestmatch.Box")
pub record Box {{
    @evolve.field(1) v Int
    @evolve.field(2) flag Int where self == {expected}
}}

@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, flag = pick(2, None) }} }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
            ))
            .unwrap()
        };
        assert!(check_evolution(&v1, &make_opt_v2(7)).safe_to_release);
        assert!(!check_evolution(&v1, &make_opt_v2(0)).safe_to_release);

        let make_res_v2 = |expected: i64| {
            parse(&format!(
                r#"
import taut_evolve.evolve
pub record R {{ x Int }}
pub type RR = R
impl Eq for R {{ pure fn eq(self, other R) Bool {{ false }} }}
impl Eq for RR {{ pure fn eq(self, other RR) Bool {{ true }} }}

pub pure fn pick(k Int, p Result[RR, Int]) Int {{
    let b R = R {{ x = 4 }}
    let c = match k {{
        1 => match p {{
            Ok(z) => z
            _ => b
        }}
        _ => b
    }}
    if c.eq(c) {{ 7 }} else {{ 0 }}
}}

@evolve.schema("nestmatch.Box")
pub record Box {{
    @evolve.field(1) v Int
    @evolve.field(2) flag Int where self == {expected}
}}

@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, flag = pick(2, Err(5)) }} }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
            ))
            .unwrap()
        };
        assert!(check_evolution(&v1, &make_res_v2(7)).safe_to_release);
        assert!(!check_evolution(&v1, &make_res_v2(0)).safe_to_release);
    }


    #[test]
    fn round11_3_multiple_interfaces_providing_eq_follow_declaration_order() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("twoiface.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        let other_impl = "impl Other for R { pure fn eq(self, other R) Bool { true } }";
        let eq_impl = "impl Eq for R { pure fn eq(self, other R) Bool { false } }";

        for (order_name, impls, expected, wrong) in [
            ("other_first", format!("{other_impl}\n{eq_impl}"), 7, 0),
            ("eq_first", format!("{eq_impl}\n{other_impl}"), 0, 7),
        ] {
            for (op_name, cmp_expr) in [("method_eq", "a.eq(a)"), ("op_eq", "a == a")] {
                let make_v2 = |target: i64| {
                    parse(&format!(
                        r#"
import taut_evolve.evolve
trait Other {{ fn eq(self, other Self) Bool }}
trait Eq {{ fn eq(self, other Self) Bool }}
pub record R {{ x Int }}
{impls}

pub pure fn compute() Int {{
    let a = R {{ x = 1 }}
    if {cmp_expr} {{ 7 }} else {{ 0 }}
}}

@evolve.schema("twoiface.Box")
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
                    check_evolution(&v1, &make_v2(expected)).safe_to_release,
                    "two interfaces ({order_name}, {op_name}) must prove {expected}"
                );
                assert!(
                    !check_evolution(&v1, &make_v2(wrong)).safe_to_release,
                    "two interfaces ({order_name}, {op_name}) must reject {wrong}"
                );
            }
        }

        // Only `impl Other for R` (without `impl Eq`): `a.eq(a)` succeeds (7), `a == a` fails (E0505).
        let only_other_op = parse(
            r#"
import taut_evolve.evolve
trait Other { fn eq(self, other Self) Bool }
pub record R { x Int }
impl Other for R { pure fn eq(self, other R) Bool { true } }
pub pure fn compute() Int { let a = R { x = 1 }; if a == a { 7 } else { 0 } }
@evolve.schema("twoiface.Box")
pub record Box { @evolve.field(1) v Int, @evolve.field(2) flag Int where self == 7 }
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 { Box@v2 { v = o.v, flag = compute() } }
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 { Box@v1 { v = n.v } }
"#,
        )
        .unwrap();
        assert!(!check_evolution(&v1, &only_other_op).safe_to_release);
    }


    #[test]
    fn round11_4_container_non_integer_type_arg_mismatch_rejected_even_on_inactive_variant() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("contty.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        // 1. `Option[Bool]` with `None` passed to `Option[Int8]` MUST be rejected (E0205).
        let opt_bool_to_i8 = parse(
            r#"
import taut_evolve.evolve
pub pure fn take_opt(x Option[Int8]) Int {
    match x {
        Some(v) => v as Int
        None => 0
    }
}
pub pure fn compute() Int {
    let a Option[Bool] = None
    take_opt(a)
}
@evolve.schema("contty.Box")
pub record Box { @evolve.field(1) v Int, @evolve.field(2) out Int }
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 { Box@v2 { v = o.v, out = compute() } }
@evolve.allow_loss(n.out)
pub pure fn down(n Box@v2) Box@v1 { Box@v1 { v = n.v } }
"#,
        )
        .unwrap();
        assert!(!check_evolution(&v1, &opt_bool_to_i8).safe_to_release);

        // 2. `Result[Int8, Text]` with `Ok(1 as Int8)` passed to `Result[Int8, Bool]` MUST be rejected (E0205).
        let res_text_to_bool = parse(
            r#"
import taut_evolve.evolve
pub pure fn take_res(r Result[Int8, Bool]) Int {
    match r {
        Ok(v) => v as Int
        Err(_) => 0
    }
}
pub pure fn compute() Int {
    let r Result[Int8, Text] = Ok(1 as Int8)
    take_res(r)
}
@evolve.schema("contty.Box")
pub record Box { @evolve.field(1) v Int, @evolve.field(2) out Int }
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 { Box@v2 { v = o.v, out = compute() } }
@evolve.allow_loss(n.out)
pub pure fn down(n Box@v2) Box@v1 { Box@v1 { v = n.v } }
"#,
        )
        .unwrap();
        assert!(!check_evolution(&v1, &res_text_to_bool).safe_to_release);

        // 3. Positive control: matching `Result[Int8, Bool]` with `Ok(1 as Int8)` passes!
        let res_ok = parse(
            r#"
import taut_evolve.evolve
pub pure fn take_res(r Result[Int8, Bool]) Int {
    match r {
        Ok(v) => v as Int
        Err(_) => 0
    }
}
pub pure fn compute() Int {
    let r Result[Int8, Bool] = Ok(1 as Int8)
    take_res(r)
}
@evolve.schema("contty.Box")
pub record Box { @evolve.field(1) v Int, @evolve.field(2) out Int where self == 1 }
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 { Box@v2 { v = o.v, out = compute() } }
@evolve.allow_loss(n.out)
pub pure fn down(n Box@v2) Box@v1 { Box@v1 { v = n.v } }
"#,
        )
        .unwrap();
        assert!(check_evolution(&v1, &res_ok).safe_to_release);
    }


    #[test]
    fn round11_5_compound_int_expr_equality_and_let_bound_narrow_arg_enforce_e0205() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("eqint.Box")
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
pub pure fn compute() Int {{
{body}
}}
@evolve.schema("eqint.Box")
pub record Box {{
    @evolve.field(1) v Int
    @evolve.field(2) flag Int where self == {expected}
}}
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, flag = compute() }} }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
            ))
            .unwrap()
        };

        // `b = (0 + 0) + a` infers `Int`; `b == a` and `((0 + 0) + a) == a` MUST fail (E0205)!
        assert!(
            !check_evolution(
                &v1,
                &make_v2("let a = (-1) as UInt64\nlet b = (0 + 0) + a\nif b == a { 7 } else { 0 }", 7)
            )
            .safe_to_release
        );
        assert!(
            !check_evolution(
                &v1,
                &make_v2("let a = (-1) as UInt64\nif ((0 + 0) + a) == a { 7 } else { 0 }", 7)
            )
            .safe_to_release
        );

        // Positive controls: explicit `(b as UInt64) == a` and single-literal `(0 + a) == a` pass -> 7!
        assert!(
            check_evolution(
                &v1,
                &make_v2(
                    "let a = (-1) as UInt64\nlet b = (0 + 0) + a\nif (b as UInt64) == a { 7 } else { 0 }",
                    7
                )
            )
            .safe_to_release
        );
        assert!(
            check_evolution(
                &v1,
                &make_v2("let a = (-1) as UInt64\nif (0 + a) == a { 7 } else { 0 }", 7)
            )
            .safe_to_release
        );

        // `let b = (1 + 1) + a` infers `Int`, so `id_i8(b)` MUST fail (E0205), while inline `id_i8((1 + 1) + a)` passes!
        let let_b_i8_bad = parse(
            r#"
import taut_evolve.evolve
pub pure fn id_i8(x Int8) Int { x as Int }
pub pure fn compute() Int {
    let a Int8 = 3
    let b = (1 + 1) + a
    id_i8(b)
}
@evolve.schema("eqint.Box")
pub record Box { @evolve.field(1) v Int, @evolve.field(2) flag Int where self == 5 }
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 { Box@v2 { v = o.v, flag = compute() } }
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 { Box@v1 { v = n.v } }
"#,
        )
        .unwrap();
        assert!(!check_evolution(&v1, &let_b_i8_bad).safe_to_release);
    }


    #[test]
    fn round12_1_match_returning_tuple_adopts_element_alias_eq_type() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("tupmatch.Box")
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
trait Eq {{ fn eq(self, other Self) Bool }}
pub record R {{ x Int }}
pub type RR = R
impl Eq for R {{ pure fn eq(self, other R) Bool {{ false }} }}
impl Eq for RR {{ pure fn eq(self, other RR) Bool {{ true }} }}

pub pure fn pick(p Option[RR]) Int {{
    let b R = R {{ x = 4 }}
    let t = match p {{
        Some(z) => (z, 1)
        _ => (b, 1)
    }}
    if t.0.eq(t.0) {{ 7 }} else {{ 0 }}
}}

@evolve.schema("tupmatch.Box")
pub record Box {{
    @evolve.field(1) v Int
    @evolve.field(2) flag Int where self == {expected}
}}

@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, flag = pick(None) }} }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
            ))
            .unwrap()
        };
        assert!(check_evolution(&v1, &make_v2(7)).safe_to_release);
        assert!(!check_evolution(&v1, &make_v2(0)).safe_to_release);
    }


    #[test]
    fn round12_2_if_typed_none_else_some_b_preserves_option_alias_payload_on_match() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("ifopt.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        let make_v2 = |cond: &str, expected: i64| {
            parse(&format!(
                r#"
import taut_evolve.evolve
trait Eq {{ fn eq(self, other Self) Bool }}
pub record R {{ x Int }}
pub type RR = R
impl Eq for R {{ pure fn eq(self, other R) Bool {{ false }} }}
impl Eq for RR {{ pure fn eq(self, other RR) Bool {{ true }} }}

pub pure fn pick(v Int) Int {{
    let a Option[RR] = None
    let b R = R {{ x = 4 }}
    let t = if {cond} {{ a }} else {{ Some(b) }}
    match t {{
        Some(x) => if x.eq(x) {{ 7 }} else {{ 0 }}
        None => 7
    }}
}}

@evolve.schema("ifopt.Box")
pub record Box {{
    @evolve.field(1) v Int
    @evolve.field(2) flag Int where self == {expected}
}}

@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, flag = pick(o.v) }} }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
            ))
            .unwrap()
        };
        // Static `false`: `adopt_source_ty` aligns `Some(b)` payload to `RR`!
        assert!(check_evolution(&v1, &make_v2("false", 7)).safe_to_release);
        assert!(!check_evolution(&v1, &make_v2("false", 0)).safe_to_release);
        // Symbolic condition: `merge_sym` + `match_pattern` align `Some(b)` payload to `RR`!
        assert!(check_evolution(&v1, &make_v2("v > 0", 7)).safe_to_release);
        assert!(!check_evolution(&v1, &make_v2("v > 0", 0)).safe_to_release);
    }


    #[test]
    fn round12_3_match_first_arm_let_tuple_destructure_preserves_alias_eq() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("lettup.Box")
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
trait Eq {{ fn eq(self, other Self) Bool }}
pub record R {{ x Int }}
pub type RR = R
impl Eq for R {{ pure fn eq(self, other R) Bool {{ false }} }}
impl Eq for RR {{ pure fn eq(self, other RR) Bool {{ true }} }}

pub pure fn pick(p Option[RR]) Int {{
    let b R = R {{ x = 4 }}
    let c = match p {{
        Some(z) => {{
            let (inner, _i) = (z, 1)
            inner
        }}
        _ => b
    }}
    if c.eq(c) {{ 7 }} else {{ 0 }}
}}

@evolve.schema("lettup.Box")
pub record Box {{
    @evolve.field(1) v Int
    @evolve.field(2) flag Int where self == {expected}
}}

@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, flag = pick(None) }} }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
            ))
            .unwrap()
        };
        assert!(check_evolution(&v1, &make_v2(7)).safe_to_release);
        assert!(!check_evolution(&v1, &make_v2(0)).safe_to_release);
    }


    #[test]
    fn round12_4_pure_helper_return_type_enforces_static_compatibility() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("retchk.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        // 1. Scalar return mismatch: `Int64` returned as `Int8` MUST fail (E0205).
        let scalar_bad = parse(
            r#"
import taut_evolve.evolve
pub pure fn f(x Int64) Int8 { x }
pub pure fn compute() Int { f(7 as Int64) as Int }
@evolve.schema("retchk.Box")
pub record Box { @evolve.field(1) v Int, @evolve.field(2) out Int where self == 7 }
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 { Box@v2 { v = o.v, out = compute() } }
@evolve.allow_loss(n.out)
pub pure fn down(n Box@v2) Box@v1 { Box@v1 { v = n.v } }
"#,
        )
        .unwrap();
        assert!(!check_evolution(&v1, &scalar_bad).safe_to_release);

        // 2. Tuple return mismatch: `(Int64, Int)` returned as `(Int8, Int)` MUST fail (E0205).
        let tup_bad = parse(
            r#"
import taut_evolve.evolve
pub pure fn f(x Int64) (Int8, Int) { (x, 1) }
pub pure fn compute() Int { (f(7 as Int64).0 as Int) }
@evolve.schema("retchk.Box")
pub record Box { @evolve.field(1) v Int, @evolve.field(2) out Int where self == 7 }
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 { Box@v2 { v = o.v, out = compute() } }
@evolve.allow_loss(n.out)
pub pure fn down(n Box@v2) Box@v1 { Box@v1 { v = n.v } }
"#,
        )
        .unwrap();
        assert!(!check_evolution(&v1, &tup_bad).safe_to_release);

        // 3. Container return mismatch: `Option[Bool]` (None) returned as `Option[Int8]` MUST fail (E0205).
        let opt_bad = parse(
            r#"
import taut_evolve.evolve
pub pure fn f(x Option[Bool]) Option[Int8] { x }
pub pure fn compute() Int {
    let a Option[Bool] = None
    match f(a) { Some(v) => v as Int  None => 0 }
}
@evolve.schema("retchk.Box")
pub record Box { @evolve.field(1) v Int, @evolve.field(2) out Int where self == 0 }
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 { Box@v2 { v = o.v, out = compute() } }
@evolve.allow_loss(n.out)
pub pure fn down(n Box@v2) Box@v1 { Box@v1 { v = n.v } }
"#,
        )
        .unwrap();
        assert!(!check_evolution(&v1, &opt_bad).safe_to_release);

        // 4. Positive controls: explicit cast & untyped literal return pass!
        let ok_ret = parse(
            r#"
import taut_evolve.evolve
pub pure fn f(x Int64) Int8 { x as Int8 }
pub pure fn g() Int8 { 7 }
pub pure fn compute() Int { (f(3 as Int64) as Int) + (g() as Int) }
@evolve.schema("retchk.Box")
pub record Box { @evolve.field(1) v Int, @evolve.field(2) out Int where self == 10 }
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 { Box@v2 { v = o.v, out = compute() } }
@evolve.allow_loss(n.out)
pub pure fn down(n Box@v2) Box@v1 { Box@v1 { v = n.v } }
"#,
        )
        .unwrap();
        assert!(check_evolution(&v1, &ok_ret).safe_to_release);
    }


    #[test]
    fn round12_5_user_enum_constructor_enforces_payload_arg_type_compat() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("enumarg.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        let make_v2 = |arg_expr: &str| {
            parse(&format!(
                r#"
import taut_evolve.evolve
pub enum Payload {{
    Value(Int8)
}}

pub pure fn compute() Int {{
    let p = Payload.Value({arg_expr})
    match p {{
        Value(x) => x as Int
    }}
}}

@evolve.schema("enumarg.Box")
pub record Box {{
    @evolve.field(1) v Int
    @evolve.field(2) out Int where self == 7
}}

@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, out = compute() }} }}
@evolve.allow_loss(n.out)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
            ))
            .unwrap()
        };

        assert!(!check_evolution(&v1, &make_v2("7 as Int64")).safe_to_release);
        assert!(!check_evolution(&v1, &make_v2("7")).safe_to_release);
        assert!(check_evolution(&v1, &make_v2("7 as Int8")).safe_to_release);
    }


    #[test]
    fn round12_6_match_argument_propagates_expected_narrow_int_kind() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("matchi8.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        let v2_ok = parse(
            r#"
import taut_evolve.evolve
pub pure fn id_i8(v Int8) Int { v as Int }
pub pure fn compute() Int {
    id_i8(match true {
        true => 3
        _ => 4
    })
}

@evolve.schema("matchi8.Box")
pub record Box {
    @evolve.field(1) v Int
    @evolve.field(2) out Int where self == 3
}

@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 { Box@v2 { v = o.v, out = compute() } }
@evolve.allow_loss(n.out)
pub pure fn down(n Box@v2) Box@v1 { Box@v1 { v = n.v } }
"#,
        )
        .unwrap();
        assert!(check_evolution(&v1, &v2_ok).safe_to_release);

        // Negative control: first arm explicitly `Int64` MUST still be rejected (E0205).
        let v2_bad = parse(
            r#"
import taut_evolve.evolve
pub pure fn id_i8(v Int8) Int { v as Int }
pub pure fn compute() Int {
    id_i8(match false {
        true => 3 as Int64
        _ => 4
    })
}

@evolve.schema("matchi8.Box")
pub record Box {
    @evolve.field(1) v Int
    @evolve.field(2) out Int where self == 4
}

@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 { Box@v2 { v = o.v, out = compute() } }
@evolve.allow_loss(n.out)
pub pure fn down(n Box@v2) Box@v1 { Box@v1 { v = n.v } }
"#,
        )
        .unwrap();
        assert!(!check_evolution(&v1, &v2_bad).safe_to_release);
    }


    #[test]
    fn round13_1_mismatched_record_types_in_const_if_and_single_arm_match_fail_closed() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("recmix.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        // 1. `if false { A } else { B }` -> `.a` MUST fail closed (neither 4 nor 3 may pass!).
        let make_if_v2 = |cond: &str, then_expr: &str, else_expr: &str, target: i64| {
            parse(&format!(
                r#"
import taut_evolve.evolve
pub record A {{ a Int, b Int }}
pub record B {{ b Int, a Int }}
pub pure fn compute() Int {{
    let q = if {cond} {{ {then_expr} }} else {{ {else_expr} }}
    q.a
}}
@evolve.schema("recmix.Box")
pub record Box {{ @evolve.field(1) v Int, @evolve.field(2) flag Int where self == {target} }}
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, flag = compute() }} }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
            ))
            .unwrap()
        };
        assert!(!check_evolution(&v1, &make_if_v2("false", "A { a = 1, b = 2 }", "B { b = 3, a = 4 }", 4)).safe_to_release);
        assert!(!check_evolution(&v1, &make_if_v2("false", "A { a = 1, b = 2 }", "B { b = 3, a = 4 }", 3)).safe_to_release);
        assert!(!check_evolution(&v1, &make_if_v2("true", "A { a = 1, b = 2 }", "B { b = 3, a = 4 }", 1)).safe_to_release);
        // Positive control: both branches return `A` -> 4 passes!
        assert!(check_evolution(&v1, &make_if_v2("false", "A { a = 1, b = 2 }", "A { a = 4, b = 3 }", 4)).safe_to_release);

        // 2. Single-reachable-arm `match` returning `A` on dead arm and `B` on live arm MUST fail closed!
        let make_match_v2 = |arm2: &str, target: i64| {
            parse(&format!(
                r#"
import taut_evolve.evolve
pub record A {{ a Int, b Int }}
pub record B {{ b Int, a Int }}
pub pure fn compute() Int {{
    let q = match 2 {{
        1 => A {{ a = 1, b = 2 }}
        _ => {arm2}
    }}
    q.a
}}
@evolve.schema("recmix.Box")
pub record Box {{ @evolve.field(1) v Int, @evolve.field(2) flag Int where self == {target} }}
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, flag = compute() }} }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
            ))
            .unwrap()
        };
        assert!(!check_evolution(&v1, &make_match_v2("B { b = 3, a = 4 }", 4)).safe_to_release);
        assert!(!check_evolution(&v1, &make_match_v2("B { b = 3, a = 4 }", 3)).safe_to_release);
        assert!(check_evolution(&v1, &make_match_v2("A { a = 4, b = 3 }", 4)).safe_to_release);
    }


    #[test]
    fn round13_2_some_alias_in_then_branch_is_not_overwritten_by_else_option_base() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("somefirst.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        let make_v2 = |target: i64| {
            parse(&format!(
                r#"
import taut_evolve.evolve
trait Eq {{ fn eq(self, other Self) Bool }}
pub record R {{ x Int }}
pub type RR = R
impl Eq for R {{ pure fn eq(self, other R) Bool {{ false }} }}
impl Eq for RR {{ pure fn eq(self, other RR) Bool {{ true }} }}

pub pure fn pick(k Bool, a RR, t Option[R]) Int {{
    let q = if k {{ Some(a) }} else {{ t }}
    match q {{
        Some(x) => if x.eq(x) {{ 7 }} else {{ 0 }}
        None => 7
    }}
}}

@evolve.schema("somefirst.Box")
pub record Box {{
    @evolve.field(1) v Int
    @evolve.field(2) flag Int where self == {target}
}}

@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{
        let a RR = R {{ x = 1 }}
        let t Option[R] = Some(R {{ x = 2 }})
        Box@v2 {{ v = o.v, flag = pick(o.v > 0, a, t) }}
    }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
            ))
            .unwrap()
        };
        assert!(check_evolution(&v1, &make_v2(7)).safe_to_release);
        assert!(!check_evolution(&v1, &make_v2(0)).safe_to_release);
    }


    #[test]
    fn round13_3_let_tuple_explicit_type_annotation_preserved_in_dead_and_live_arms() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("lettupann.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        let make_v2 = |ann: &str, call_arg: &str, target: i64| {
            parse(&format!(
                r#"
import taut_evolve.evolve
trait Eq {{ fn eq(self, other Self) Bool }}
pub record R {{ x Int }}
pub type RR = R
impl Eq for R {{ pure fn eq(self, other R) Bool {{ false }} }}
impl Eq for RR {{ pure fn eq(self, other RR) Bool {{ true }} }}

pub pure fn pick(p Option[R]) Int {{
    let b R = R {{ x = 4 }}
    let c = match p {{
        Some(z) => {{
            let (inner, _i) ({ann}, Int) = (z, 1)
            inner
        }}
        _ => b
    }}
    if c.eq(c) {{ 7 }} else {{ 0 }}
}}

@evolve.schema("lettupann.Box")
pub record Box {{
    @evolve.field(1) v Int
    @evolve.field(2) flag Int where self == {target}
}}

@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, flag = pick({call_arg}) }} }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
            ))
            .unwrap()
        };
        // Dead first arm with explicit `(RR, Int)` annotation -> RR.eq -> 7!
        assert!(check_evolution(&v1, &make_v2("RR", "None", 7)).safe_to_release);
        assert!(!check_evolution(&v1, &make_v2("RR", "None", 0)).safe_to_release);
        // Live first arm with explicit `(RR, Int)` annotation -> RR.eq -> 7!
        assert!(check_evolution(&v1, &make_v2("RR", "Some(R { x = 1 })", 7)).safe_to_release);
        assert!(!check_evolution(&v1, &make_v2("RR", "Some(R { x = 1 })", 0)).safe_to_release);
        // Control: explicit `(R, Int)` annotation -> R.eq -> 0!
        assert!(check_evolution(&v1, &make_v2("R", "None", 0)).safe_to_release);
        assert!(!check_evolution(&v1, &make_v2("R", "None", 7)).safe_to_release);
    }


    #[test]
    fn round13_4_builtin_option_and_result_constructors_enforce_arity() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("ctarity.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        let make_v2 = |ctor_expr: &str, match_expr: &str| {
            parse(&format!(
                r#"
import taut_evolve.evolve
pub pure fn compute() Int {{
    let q = {ctor_expr}
    {match_expr}
}}
@evolve.schema("ctarity.Box")
pub record Box {{ @evolve.field(1) v Int, @evolve.field(2) flag Int where self == 7 }}
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, flag = compute() }} }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
            ))
            .unwrap()
        };

        assert!(!check_evolution(&v1, &make_v2("Some(1, 2)", "match q { None => 0  _ => 7 }")).safe_to_release);
        assert!(!check_evolution(&v1, &make_v2("Some()", "match q { None => 0  _ => 7 }")).safe_to_release);
        assert!(!check_evolution(&v1, &make_v2("Ok(1, 2)", "match q { Err(_) => 0  _ => 7 }")).safe_to_release);
        assert!(!check_evolution(&v1, &make_v2("Err()", "match q { Ok(_) => 0  _ => 7 }")).safe_to_release);
        assert!(check_evolution(&v1, &make_v2("Some(1)", "match q { None => 0  _ => 7 }")).safe_to_release);
    }


    #[test]
    fn round13_5_helper_return_propagates_expected_int8_through_bare_literal_lhs_and_compound_rhs() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("reti8.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        let v2_ok = parse(
            r#"
import taut_evolve.evolve
pub pure fn f() Int8 {
    let a Int8 = 3
    1 + ((1 + 1) + a)
}
pub pure fn compute() Int { f() as Int }
@evolve.schema("reti8.Box")
pub record Box { @evolve.field(1) v Int, @evolve.field(2) out Int where self == 6 }
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 { Box@v2 { v = o.v, out = compute() } }
@evolve.allow_loss(n.out)
pub pure fn down(n Box@v2) Box@v1 { Box@v1 { v = n.v } }
"#,
        )
        .unwrap();
        assert!(check_evolution(&v1, &v2_ok).safe_to_release);

        // Negative control: `1 + (a: Int64)` returned as `Int8` MUST still fail (E0205).
        let v2_bad = parse(
            r#"
import taut_evolve.evolve
pub pure fn f() Int8 {
    let a Int64 = 3
    1 + a
}
pub pure fn compute() Int { f() as Int }
@evolve.schema("reti8.Box")
pub record Box { @evolve.field(1) v Int, @evolve.field(2) out Int where self == 4 }
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 { Box@v2 { v = o.v, out = compute() } }
@evolve.allow_loss(n.out)
pub pure fn down(n Box@v2) Box@v1 { Box@v1 { v = n.v } }
"#,
        )
        .unwrap();
        assert!(!check_evolution(&v1, &v2_bad).safe_to_release);
    }


    #[test]
    fn round14_1_uint64_match_negative_int_literal_matches_64bit_bit_pattern() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("u64pat.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        let make_v2 = |ty_name: &str, target: i64| {
            parse(&format!(
                r#"
import taut_evolve.evolve
pub pure fn compute() Int {{
    let a = (-1) as {ty_name}
    match a {{
        -1 => 7
        _ => 0
    }}
}}
@evolve.schema("u64pat.Box")
pub record Box {{ @evolve.field(1) v Int, @evolve.field(2) flag Int where self == {target} }}
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, flag = compute() }} }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
            ))
            .unwrap()
        };

        // `(-1) as UInt64` has bit-pattern `0xFFFF_FFFF_FFFF_FFFF`, matching `-1` in JIT & AOT -> 7!
        assert!(check_evolution(&v1, &make_v2("UInt64", 7)).safe_to_release);
        assert!(!check_evolution(&v1, &make_v2("UInt64", 0)).safe_to_release);
        // `(-1) as UInt8` is zero-extended `255` (`0x0000_0000_0000_00FF`), does NOT match `-1` -> 0!
        assert!(check_evolution(&v1, &make_v2("UInt8", 0)).safe_to_release);
        assert!(!check_evolution(&v1, &make_v2("UInt8", 7)).safe_to_release);
    }


    #[test]
    fn round14_2_result_if_branch_keeps_first_branch_any_without_stealing_else_alias() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("resany.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        let make_v2 = |then_expr: &str, target: i64| {
            parse(&format!(
                r#"
import taut_evolve.evolve
trait Eq {{ fn eq(self, other Self) Bool }}
pub record R {{ x Int }}
pub type RR = R
impl Eq for R {{ pure fn eq(self, other R) Bool {{ false }} }}
impl Eq for RR {{ pure fn eq(self, other RR) Bool {{ true }} }}

pub pure fn pick(k Bool, t Result[Int, RR]) Int {{
    let b R = R {{ x = 4 }}
    let q = if k {{ {then_expr} }} else {{ t }}
    let y = match q {{
        Err(v) => v
        _ => b
    }}
    if y.eq(y) {{ 7 }} else {{ 0 }}
}}

@evolve.schema("resany.Box")
pub record Box {{ @evolve.field(1) v Int, @evolve.field(2) flag Int where self == {target} }}
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{
        let rr RR = R {{ x = 1 }}
        let t Result[Int, RR] = Err(rr)
        Box@v2 {{ v = o.v, flag = pick(o.v > 0, t) }}
    }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
            ))
            .unwrap()
        };

        // Bare `Ok(1)` infers `Result[Int, Any]`, so `match q` skips `Err(v: Any)` and uses `b: R` -> 0!
        assert!(check_evolution(&v1, &make_v2("Ok(1)", 0)).safe_to_release);
        assert!(!check_evolution(&v1, &make_v2("Ok(1)", 7)).safe_to_release);

        // Explicit `Result[Int, RR]` annotation preserves `RR` -> 7!
        let annotated = "{ let r Result[Int, RR] = Ok(1); r }";
        assert!(check_evolution(&v1, &make_v2(annotated, 7)).safe_to_release);
        assert!(!check_evolution(&v1, &make_v2(annotated, 0)).safe_to_release);
    }


    #[test]
    fn round14_3_dead_match_arm_bitwise_exprs_preserve_static_int64_eq_and_unknown_fails_closed() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("bitarm.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        for arm_expr in ["z & z", "z | z", "z ^ z", "z << 0", "z >> 0", "~z", "1 & z"] {
            let make_v2 = |target: i64| {
                parse(&format!(
                    r#"
import taut_evolve.evolve
trait Eq {{ fn eq(self, other Self) Bool }}
impl Eq for Int {{ pure fn eq(self, other Int) Bool {{ false }} }}
impl Eq for Int64 {{ pure fn eq(self, other Int64) Bool {{ true }} }}

pub pure fn pick(p Option[Int64]) Int {{
    let b Int = 1
    let y = match p {{
        Some(z) => {arm_expr}
        _ => b
    }}
    if y.eq(y) {{ 7 }} else {{ 0 }}
}}

@evolve.schema("bitarm.Box")
pub record Box {{ @evolve.field(1) v Int, @evolve.field(2) flag Int where self == {target} }}
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, flag = pick(None) }} }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
                ))
                .unwrap()
            };
            assert!(
                check_evolution(&v1, &make_v2(7)).safe_to_release,
                "dead arm `{arm_expr}` on Option[Int64] must select Int64.eq -> 7"
            );
            assert!(
                !check_evolution(&v1, &make_v2(0)).safe_to_release,
                "dead arm `{arm_expr}` on Option[Int64] must reject Int.eq -> 0"
            );
        }

        // Fail-closed check: an unrecognized expression in a dead first arm MUST fail closed,
        // never silently skipping to the second arm!
        let v2_unknown_arm = parse(
            r#"
import taut_evolve.evolve
trait Eq { fn eq(self, other Self) Bool }
impl Eq for Int { pure fn eq(self, other Int) Bool { false } }
pub pure fn pick(p Option[Int64]) Int {
    let b Int = 1
    let y = match p {
        Some(z) => z.unknown_method()
        _ => b
    }
    if y.eq(y) { 7 } else { 0 }
}
@evolve.schema("bitarm.Box")
pub record Box { @evolve.field(1) v Int, @evolve.field(2) flag Int where self == 0 }
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 { Box@v2 { v = o.v, flag = pick(None) } }
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 { Box@v1 { v = n.v } }
"#,
        )
        .unwrap();
        assert!(!check_evolution(&v1, &v2_unknown_arm).safe_to_release);
    }


    #[test]
    fn round14_4_single_reachable_arm_match_rejects_mismatched_record_versions() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("vermix.E")
pub record E {
    @evolve.field(1) a Int
    @evolve.field(2) b Int
}
"#,
        )
        .unwrap();

        let make_v2 = |arm1_ver: &str| {
            parse(&format!(
                r#"
import taut_evolve.evolve
@evolve.schema("vermix.E")
pub record E {{
    @evolve.field(2) b Int
    @evolve.field(1) a Int
}}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(o E@v1) E@v2 {{
        let p Option[Int] = None
        let q = match p {{
            Some(_) => E@{arm1_ver} {{ a = o.a, b = o.b }}
            _ => E@v2 {{ b = o.b, a = o.a }}
        }}
        E@v2 {{ b = q.b, a = q.a }}
    }}
pub pure fn down(n E@v2) E@v1 {{
        E@v1 {{ a = n.a, b = n.b }}
    }}
"#
            ))
            .unwrap()
        };

        assert!(!check_evolution(&v1, &make_v2("v1")).safe_to_release);
        assert!(check_evolution(&v1, &make_v2("v2")).safe_to_release);
    }


    #[test]
    fn round14_5_none_call_rejected_matching_e0201_e0207() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("nonecall.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        let make_v2 = |init_expr: &str| {
            parse(&format!(
                r#"
import taut_evolve.evolve
pub pure fn compute() Int {{
    let q Option[Int] = {init_expr}
    match q {{
        Some(x) => x
        None => 7
    }}
}}
@evolve.schema("nonecall.Box")
pub record Box {{ @evolve.field(1) v Int, @evolve.field(2) flag Int where self == 7 }}
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, flag = compute() }} }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
            ))
            .unwrap()
        };

        assert!(!check_evolution(&v1, &make_v2("None()")).safe_to_release);
        assert!(!check_evolution(&v1, &make_v2("Option.None()")).safe_to_release);
        assert!(check_evolution(&v1, &make_v2("None")).safe_to_release);
    }


    #[test]
    fn round15_1_nested_match_preserves_static_any_from_result_err_binding() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("anynest.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        let make_v2 = |target: i64| {
            parse(&format!(
                r#"
import taut_evolve.evolve
trait Eq {{ fn eq(self, other Self) Bool }}
impl Eq for Int {{ pure fn eq(self, other Int) Bool {{ false }} }}
impl Eq for Int64 {{ pure fn eq(self, other Int64) Bool {{ true }} }}

pub pure fn pick(t Result[Int, Int64], p Option[Int]) Int {{
    let b Int = 1
    let q = if false {{ Ok(1) }} else {{ t }}
    let y = match q {{
        Err(v) => match p {{
            Some(_) => v
            _ => b
        }}
        _ => b
    }}
    if y.eq(y) {{ 7 }} else {{ 0 }}
}}

@evolve.schema("anynest.Box")
pub record Box {{ @evolve.field(1) v Int, @evolve.field(2) flag Int where self == {target} }}
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{
        let t Result[Int, Int64] = Err(5 as Int64)
        Box@v2 {{ v = o.v, flag = pick(t, None) }}
    }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
            ))
            .unwrap()
        };

        // `q` has static type `Result[Int, Any]`, so `Err(v)` binds `v: Any`; nested `match p`
        // skips `Some(_) => v` (Any) and selects `_ => b` (`Int`), dispatching `Int.eq` -> `0`!
        assert!(check_evolution(&v1, &make_v2(0)).safe_to_release);
        assert!(!check_evolution(&v1, &make_v2(7)).safe_to_release);
    }


    #[test]
    fn round15_2_unversioned_v2_record_lit_rejected_when_mixed_with_v1_in_dead_match_arm() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("unvermix.E")
pub record E {
    @evolve.field(1) a Int
    @evolve.field(2) b Int
}
"#,
        )
        .unwrap();

        // Dead arm constructs `E@v1`, live arm constructs unversioned `E { ... }` (resolving to V2).
        // Must be rejected identically to `E@v1` vs `E@v2`!
        let make_v2 = |arm1: &str, arm2: &str| {
            parse(&format!(
                r#"
import taut_evolve.evolve
@evolve.schema("unvermix.E")
pub record E {{
    @evolve.field(2) b Int
    @evolve.field(1) a Int
}}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(o E@v1) E@v2 {{
        let p Option[Int] = None
        let q = match p {{
            Some(_) => {arm1}
            _ => {arm2}
        }}
        E@v2 {{ b = q.b, a = q.a }}
    }}
pub pure fn down(n E@v2) E@v1 {{
        E@v1 {{ a = n.a, b = n.b }}
    }}
"#
            ))
            .unwrap()
        };

        assert!(!check_evolution(&v1, &make_v2("E@v1 { a = o.a, b = o.b }", "E { b = o.b, a = o.a }")).safe_to_release);
        assert!(!check_evolution(&v1, &make_v2("E { b = o.b, a = o.a }", "E@v1 { a = o.a, b = o.b }")).safe_to_release);
        assert!(check_evolution(&v1, &make_v2("E@v2 { b = o.b, a = o.a }", "E { b = o.b, a = o.a }")).safe_to_release);
        assert!(check_evolution(&v1, &make_v2("E { b = o.b, a = o.a }", "E { b = o.b, a = o.a }")).safe_to_release);
    }


    #[test]
    fn round15_3_dead_match_arm_rejects_illegal_none_and_option_none_calls() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("deadnone.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        let make_v2 = |dead_arm_expr: &str| {
            parse(&format!(
                r#"
import taut_evolve.evolve
pub pure fn compute() Int {{
    let p Option[Int] = None
    let q = match p {{
        None => None
        Some(_) => {dead_arm_expr}
    }}
    match q {{ Some(x) => x  None => 7 }}
}}
@evolve.schema("deadnone.Box")
pub record Box {{ @evolve.field(1) v Int, @evolve.field(2) flag Int where self == 7 }}
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, flag = compute() }} }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
            ))
            .unwrap()
        };

        assert!(!check_evolution(&v1, &make_v2("None()")).safe_to_release);
        assert!(!check_evolution(&v1, &make_v2("Option.None()")).safe_to_release);
        assert!(!check_evolution(&v1, &make_v2("Some(1, 2)")).safe_to_release);
        assert!(check_evolution(&v1, &make_v2("None")).safe_to_release);
    }


    #[test]
    fn round15_4_explicitly_declared_pure_fn_none_is_resolved_and_called() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("fnnone.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        let make_v2 = |target: i64| {
            parse(&format!(
                r#"
import taut_evolve.evolve
pub pure fn None() Option[Int] {{ Some(7) }}
pub pure fn compute() Int {{
    let q = None()
    match q {{
        Some(x) => x
        None => 0
    }}
}}
@evolve.schema("fnnone.Box")
pub record Box {{ @evolve.field(1) v Int, @evolve.field(2) flag Int where self == {target} }}
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, flag = compute() }} }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
            ))
            .unwrap()
        };

        assert!(check_evolution(&v1, &make_v2(7)).safe_to_release);
        assert!(!check_evolution(&v1, &make_v2(0)).safe_to_release);
    }


    #[test]
    fn round16_1_tuple_payload_preserves_static_any_in_nested_match() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("tupany.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        let make_v2 = |target: i64| {
            parse(&format!(
                r#"
import taut_evolve.evolve
trait Eq {{ fn eq(self, other Self) Bool }}
impl Eq for Int {{ pure fn eq(self, other Int) Bool {{ false }} }}
impl Eq for Int64 {{ pure fn eq(self, other Int64) Bool {{ true }} }}

pub pure fn pick(t Result[Int, (Int64, Int)], p Option[Int]) Int {{
    let b (Int, Int) = (1, 2)
    let q = if false {{ Ok(1) }} else {{ t }}
    let y = match q {{
        Err(v) => match p {{
            Some(_) => v
            _ => b
        }}
        _ => b
    }}
    if y.0.eq(y.0) {{ 7 }} else {{ 0 }}
}}

@evolve.schema("tupany.Box")
pub record Box {{ @evolve.field(1) v Int, @evolve.field(2) flag Int where self == {target} }}
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{
        let t Result[Int, (Int64, Int)] = Err((5 as Int64, 6))
        Box@v2 {{ v = o.v, flag = pick(t, None) }}
    }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
            ))
            .unwrap()
        };

        // `q` has static type `Result[Int, Any]`, so tuple payload `v` carries static `Any`;
        // inner `match p` skips `v` and adopts `b: (Int, Int)`, dispatching `Int.eq` -> `0`.
        assert!(check_evolution(&v1, &make_v2(0)).safe_to_release);
        assert!(!check_evolution(&v1, &make_v2(7)).safe_to_release);
    }


    #[test]
    fn round16_2_if_true_and_false_and_symbolic_fallback_when_then_is_any() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("ifany.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        let make_v2 = |cond_expr: &str, target: i64| {
            parse(&format!(
                r#"
import taut_evolve.evolve
trait Eq {{ fn eq(self, other Self) Bool }}
impl Eq for Int {{ pure fn eq(self, other Int) Bool {{ false }} }}
impl Eq for Int64 {{ pure fn eq(self, other Int64) Bool {{ true }} }}

pub pure fn pick(t Result[Int, Int64], p Option[Int], k Bool) Int {{
    let b Int64 = 3 as Int64
    let c Int = 1
    let q = if false {{ Ok(1) }} else {{ t }}
    let z = match q {{
        Err(v) => {{
            let y = if {cond_expr} {{ v }} else {{ b }}
            match p {{
                Some(_) => y
                _ => c
            }}
        }}
        _ => c
    }}
    if z.eq(z) {{ 7 }} else {{ 0 }}
}}

@evolve.schema("ifany.Box")
pub record Box {{ @evolve.field(1) v Int, @evolve.field(2) flag Int where self == {target} }}
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{
        let t Result[Int, Int64] = Err(5 as Int64)
        Box@v2 {{ v = o.v, flag = pick(t, None, o.v > 0) }}
    }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
            ))
            .unwrap()
        };

        // `if true/false/k { v: Any } else { b: Int64 }` infers `y: Int64`;
        // subsequent `match p { Some(_) => y, _ => c }` adopts `Int64.eq` -> `7`!
        for cond in ["true", "false", "k"] {
            assert!(
                check_evolution(&v1, &make_v2(cond, 7)).safe_to_release,
                "expected safe_to_release for cond={cond} with flag==7"
            );
            assert!(
                !check_evolution(&v1, &make_v2(cond, 0)).safe_to_release,
                "expected rejection for cond={cond} with flag==0"
            );
        }
    }


    #[test]
    fn round16_3_user_fn_shadowing_some_ok_err_keeps_compiler_static_type_inference() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("shadow.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        let cases = [
            (
                "Some",
                r#"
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
            ),
            (
                "Ok",
                r#"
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
            ),
            (
                "Err",
                r#"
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
            ),
        ];

        for (label, fn_defs) in cases {
            let make_v2 = |target: i64| {
                parse(&format!(
                    r#"
import taut_evolve.evolve
trait Eq {{ fn eq(self, other Self) Bool }}
impl Eq for Int {{ pure fn eq(self, other Int) Bool {{ false }} }}
impl Eq for Int64 {{ pure fn eq(self, other Int64) Bool {{ true }} }}
{fn_defs}
@evolve.schema("shadow.Box")
pub record Box {{ @evolve.field(1) v Int, @evolve.field(2) flag Int where self == {target} }}
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, flag = compute() }} }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
                ))
                .unwrap()
            };

            assert!(
                check_evolution(&v1, &make_v2(7)).safe_to_release,
                "{label}: unified user-fn precedence infers declared return type Option[Int64]/Result[...] so Int64.eq -> 7"
            );
            assert!(
                !check_evolution(&v1, &make_v2(0)).safe_to_release,
                "{label}: must reject Int.eq result 0"
            );
        }
    }


    #[test]
    fn round16_4_dead_arm_cast_and_annotated_let_and_ops_reject_illegal_calls() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("deadcast.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
        )
        .unwrap();

        let make_v2 = |dead_arm_expr: &str| {
            parse(&format!(
                r#"
import taut_evolve.evolve
pub pure fn compute() Int {{
    let p Option[Int] = None
    match p {{
        None => 7
        Some(_) => {dead_arm_expr}
    }}
}}
@evolve.schema("deadcast.Box")
pub record Box {{ @evolve.field(1) v Int, @evolve.field(2) flag Int where self == 7 }}
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, flag = compute() }} }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
            ))
            .unwrap()
        };

        assert!(!check_evolution(&v1, &make_v2("None() as Int")).safe_to_release);
        assert!(
            !check_evolution(&v1, &make_v2("{ let q Option[Int] = Option.None(); 7 }"))
                .safe_to_release
        );
        assert!(
            !check_evolution(
                &v1,
                &make_v2("{ let (q, _) (Option[Int], Int) = (Option.None(), 1); 7 }")
            )
            .safe_to_release
        );
        assert!(
            !check_evolution(&v1, &make_v2("if None() == None { 7 } else { 7 }")).safe_to_release
        );
        assert!(
            !check_evolution(&v1, &make_v2("if !None() { 7 } else { 7 }")).safe_to_release
        );
        assert!(
            check_evolution(&v1, &make_v2("{ let q Option[Int] = None; 7 }")).safe_to_release
        );
    }


    #[test]
    fn round16_5_match_record_version_mismatch_rejected_regardless_of_dead_arm_position() {
        let v1 = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("verpos.E")
pub record E {
    @evolve.field(1) a Int
    @evolve.field(2) b Int
}
"#,
        )
        .unwrap();

        let make_v2 = |arm1: &str, arm2: &str| {
            parse(&format!(
                r#"
import taut_evolve.evolve
@evolve.schema("verpos.E")
pub record E {{
    @evolve.field(2) b Int
    @evolve.field(1) a Int
}}

@evolve.migration(entity = "E", from = "v1", to = "v2", down = down)
pub pure fn up(o E@v1) E@v2 {{
        let p Option[Int] = None
        let q = match p {{
            None => {arm1}
            Some(_) => {arm2}
        }}
        E@v2 {{ b = q.b, a = q.a }}
    }}
pub pure fn down(n E@v2) E@v1 {{
        E@v1 {{ a = n.a, b = n.b }}
    }}
"#
            ))
            .unwrap()
        };

        // Reachable arm 1 is V2 (`E { ... }` or `E@v2 { ... }`), dead arm 2 is `E@v1 { ... }`!
        assert!(
            !check_evolution(
                &v1,
                &make_v2("E { b = o.b, a = o.a }", "E@v1 { a = o.a, b = o.b }")
            )
            .safe_to_release
        );
        assert!(
            !check_evolution(
                &v1,
                &make_v2("E@v2 { b = o.b, a = o.a }", "E@v1 { a = o.a, b = o.b }")
            )
            .safe_to_release
        );
        // Valid controls where both arms are V2 must pass.
        assert!(
            check_evolution(
                &v1,
                &make_v2("E { b = o.b, a = o.a }", "E@v2 { b = o.b, a = o.a }")
            )
            .safe_to_release
        );
        assert!(
            check_evolution(
                &v1,
                &make_v2("E { b = o.b, a = o.a }", "E { b = o.b, a = o.a }")
            )
            .safe_to_release
        );
    }


    #[test]
    fn pure_fn_migration_attribute_registration_verified_end_to_end() {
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

        // 1. Positive control: pure `upgrade` + `downgrade` registered via `@evolve.migration(...)`
        //    WITHOUT any `evolution` DSL block!
        let v2_ok = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("billing.Order")
pub record Order {
    @evolve.field(1) amount Int64 where self > 0
    @evolve.field(2) note   Option[Text] = None
}

pub enum OrderArchive {
    WasZero,
    Unchanged,
}

@evolve.migration(entity = "Order", from = "v1", to = "v2", down = downgrade_order, retain = ["note"])
pub pure fn upgrade_order(old Order@v1) (Order@v2, OrderArchive) {
    if old.amount == 0 {
        (Order@v2 { amount = 1, note = None }, WasZero)
    } else {
        (Order@v2 { amount = old.amount, note = None }, Unchanged)
    }
}

pub pure fn downgrade_order(cur Order@v2, mark OrderArchive) Order@v1 {
    match mark {
        WasZero if cur.amount == 1 => Order@v1 { amount = 0 }
        _ => Order@v1 { amount = cur.amount }
    }
}
"#,
        )
        .unwrap();
        let rep_ok = check_evolution(&v1, &v2_ok);
        assert!(
            rep_ok.safe_to_release,
            "valid @evolve.migration pure fn registration must pass: {:?}",
            rep_ok
        );
        let lens = rep_ok.entities[0].lens_verified.as_ref().unwrap();
        assert!(lens.totality_proved && lens.roundtrip_proved);

        // 2. Negative control: buggy downgrade forgets WasZero case -> Z3 counterexample!
        let v2_buggy = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("billing.Order")
pub record Order {
    @evolve.field(1) amount Int64 where self > 0
    @evolve.field(2) note   Option[Text] = None
}

pub enum OrderArchive {
    WasZero,
    Unchanged,
}

@evolve.migration(entity = "Order", from = "v1", to = "v2", down = downgrade_order, retain = ["note"])
pub pure fn upgrade_order(old Order@v1) (Order@v2, OrderArchive) {
    if old.amount == 0 {
        (Order@v2 { amount = 1, note = None }, WasZero)
    } else {
        (Order@v2 { amount = old.amount, note = None }, Unchanged)
    }
}

pub pure fn downgrade_order(cur Order@v2, mark OrderArchive) Order@v1 {
    Order@v1 { amount = cur.amount }
}
"#,
        )
        .unwrap();
        let rep_bad = check_evolution(&v1, &v2_buggy);
        assert!(
            !rep_bad.safe_to_release,
            "buggy @evolve.migration downgrade must be rejected: {:?}",
            rep_bad
        );
        assert!(!rep_bad.entities[0].lens_verified.as_ref().unwrap().roundtrip_proved);

        // 3. Negative control: impure `@evolve.migration` function must fail closed!
        let v2_impure = parse(
            r#"
import taut_evolve.evolve
@evolve.schema("billing.Order")
pub record Order {
    @evolve.field(1) amount Int64 where self > 0
}

@evolve.migration(entity = "Order", from = "v1", to = "v2", down = downgrade_order)
pub fn upgrade_order(old Order@v1) Order@v2 {
    Order@v2 { amount = old.amount + 1 }
}

pub pure fn downgrade_order(cur Order@v2) Order@v1 {
    Order@v1 { amount = cur.amount - 1 }
}
"#,
        )
        .unwrap();
        let rep_impure = check_evolution(&v1, &v2_impure);
        assert!(
            !rep_impure.safe_to_release,
            "impure @evolve.migration fn must fail closed: {:?}",
            rep_impure
        );
    }
