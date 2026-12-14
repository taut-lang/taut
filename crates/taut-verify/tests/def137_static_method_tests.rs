//! Regression tests for `DEF-137`: rejecting instance-receiver calls (`val.static_fn(...)` /
//! `self.static_fn(...)`) to static associated methods lacking a `self` parameter while preserving
//! valid type-qualified calls (`T.static_fn(...)`), enum constructors, and callable record fields.

use taut_syntax::parse;
use taut_verify::check_program;

fn has_static_method_err(rep: &taut_verify::CheckReport) -> bool {
    rep.diagnostics
        .iter()
        .any(|d| d.code == "E0205" && d.message.contains("has no `self` parameter"))
}

#[test]
fn def137_rejects_instance_and_self_calls_to_static_associated_methods_fail_closed() {
    // 1. `val.static_fn(x)` on a local/parameter instance
    let val_call = r#"
pub record Parser {
    pub pos Int
}

impl Parser {
    pub pure fn is_ident_char(ch Int) Bool {
        ch >= 97 && ch <= 122
    }
}

pub pure fn bad_instance_call(p Parser, ch Int) Bool {
    p.is_ident_char(ch)
}
"#;
    let rep = check_program(&parse(val_call).expect("parse"));
    assert!(
        !rep.ok && has_static_method_err(&rep),
        "p.is_ident_char(ch) must fail closed with E0205 static-method error, got: {:?}",
        rep.diagnostics
    );

    // 2. `self.static_fn(x)` inside another `impl Parser` method (exact `taut-compiler/syntax` bug!)
    let self_call = r#"
pub record Parser {
    pub pos Int
}

impl Parser {
    pub pure fn is_digit(ch Int) Bool {
        ch >= 48 && ch <= 57
    }

    pub pure fn check_here(self, ch Int) Bool {
        self.is_digit(ch)
    }
}
"#;
    let rep = check_program(&parse(self_call).expect("parse"));
    assert!(
        !rep.ok && has_static_method_err(&rep),
        "self.is_digit(ch) must fail closed with E0205 static-method error, got: {:?}",
        rep.diagnostics
    );

    // 3. Arbitrary expression receiver `make_parser().is_digit(ch)`
    let expr_call = r#"
pub record Parser {
    pub pos Int
}

impl Parser {
    pub pure fn new() Parser {
        Parser { pos = 0 }
    }

    pub pure fn is_digit(ch Int) Bool {
        ch >= 48 && ch <= 57
    }
}

pub pure fn bad_expr_call(ch Int) Bool {
    Parser.new().is_digit(ch)
}
"#;
    let rep = check_program(&parse(expr_call).expect("parse"));
    assert!(
        !rep.ok && has_static_method_err(&rep),
        "Parser.new().is_digit(ch) must fail closed with E0205, got: {:?}",
        rep.diagnostics
    );

    // 4. Calling 0-arg constructor `p.new()` on an instance
    let ctor_on_instance = r#"
pub record Counter {
    pub n Int
}

impl Counter {
    pub pure fn new() Counter {
        Counter { n = 0 }
    }
}

pub pure fn bad_ctor(c Counter) Counter {
    c.new()
}
"#;
    let rep = check_program(&parse(ctor_on_instance).expect("parse"));
    assert!(
        !rep.ok && has_static_method_err(&rep),
        "c.new() must fail closed with E0205, got: {:?}",
        rep.diagnostics
    );

    // 5. Generic static method called on an instance `val.id[Int](42)`
    let generic_static_on_instance = r#"
pub record Helper {
    pub tag Int
}

impl Helper {
    pub pure fn id[T](x T) T {
        x
    }
}

pub pure fn bad_generic(h Helper) Int {
    h.id[Int](42)
}
"#;
    let rep = check_program(&parse(generic_static_on_instance).expect("parse"));
    assert!(
        !rep.ok && has_static_method_err(&rep),
        "h.id[Int](42) must fail closed with E0205, got: {:?}",
        rep.diagnostics
    );
}

#[test]
fn def137_allows_type_qualified_static_calls_instance_methods_and_callable_fields() {
    let ok_prog = r#"
pub enum Color {
    Rgb(Int, Int, Int)
    Black
}

pub record Parser {
    pub pos Int
}

impl Parser {
    pub pure fn new() Parser {
        Parser { pos = 0 }
    }

    pub pure fn is_digit(ch Int) Bool {
        ch >= 48 && ch <= 57
    }

    pub pure fn id[T](x T) T {
        x
    }

    pub pure fn check_here(self, ch Int) Bool {
        Parser.is_digit(ch) && self.pos >= 0
    }
}

pub record Boxed[T] {
    pub val T
}

impl[T] Boxed[T] {
    pub pure fn make(v T) Boxed[T] {
        Boxed { val = v }
    }

    pub pure fn get(self) T {
        self.val
    }
}

pub record CallbackHolder {
    pub run fn(Int) Int
}

impl CallbackHolder {
    pub pure fn run(x Int) Int {
        x + 1
    }
}

pub pure fn exercise(p Parser, h CallbackHolder) Int {
    let p2 = Parser.new()
    let ok = p.check_here(50) && p2.check_here(49)
    let b = Boxed[Int].make(7)
    let c = Color.Rgb(1, 2, 3)
    let _c_ok = match c {
        Color.Rgb(r, g, b2) => r + g + b2
        Color.Black => 0
    }
    let from_field = h.run(10)
    let from_static = CallbackHolder.run(10)
    let g = Parser.id[Int](b.get())
    if ok { from_field + from_static + g } else { 0 }
}
"#;
    let rep = check_program(&parse(ok_prog).expect("parse"));
    assert!(
        rep.ok,
        "valid static/instance/generic/enum/callable-field calls must pass, got: {:?}",
        rep.diagnostics
    );
}
