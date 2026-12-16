//! Zero-import built-in container & scalar method signatures (`List`, `Bytes`, `Text`, `Option`, `Result`).

use super::{CheckerCtx, generic_ty, named_ty};
use std::collections::BTreeMap;
use taut_syntax::*;

impl CheckerCtx {
    #[inline(never)]
    pub(super) fn builtin_core_container_method(
        &self,
        type_name: &str,
        type_args: &[TypeExpr],
        method_name: &str,
    ) -> Option<FnDecl> {
        let mk_param = |name: &str, ty: TypeExpr, is_inout: bool| ParamDecl {
            is_inout,
            is_comptime: false,
            is_variadic: false,
            name: name.into(),
            ty,
            predicate: None,
            default: None,
            span: Span::default(),
        };
        let no_heap_attr = || Attr {
            name: "mem.no_heap".into(),
            source_name: None,
            args: Vec::new(),
            span: Span::default(),
        };
        let mk_fn = |name: &str, params: Vec<ParamDecl>, ret_ty: Option<TypeExpr>| FnDecl {
            attrs: Vec::new(),
            is_pub: true,
            is_pub_pkg: false,
            is_pure: true,
            is_async: false,
            is_test: false,
            is_unsafe: false,
            is_comptime: false,
            is_ghost: false,
            name: name.into(),
            type_params: Vec::new(),
            type_param_bounds: BTreeMap::new(),
            type_param_where: BTreeMap::new(),
            params,
            ret_ty,
            effects: Vec::new(),
            requires: Vec::new(),
            ensures: Vec::new(),
            decreases: Vec::new(),
            body: Block {
                stmts: Vec::new(),
                tail: None,
                span: Span::default(),
            },
            span: Span::default(),
        };
        let mk_nh_fn = |name: &str, params: Vec<ParamDecl>, ret_ty: Option<TypeExpr>| {
            let mut f = mk_fn(name, params, ret_ty);
            f.attrs.push(no_heap_attr());
            f
        };
        let mk_impure_fn = |name: &str, params: Vec<ParamDecl>, ret_ty: Option<TypeExpr>| {
            let mut f = mk_fn(name, params, ret_ty);
            f.is_pure = false;
            f
        };
        let mk_unsafe_nh_fn = |name: &str, params: Vec<ParamDecl>, ret_ty: Option<TypeExpr>| {
            let mut f = mk_nh_fn(name, params, ret_ty);
            f.is_pure = false;
            f.is_unsafe = true;
            f
        };
        let mk_fn_ty = |ps: Vec<TypeExpr>, r: TypeExpr| TypeExpr::Fn {
            params: ps,
            ret: Some(Box::new(r)),
            effects: Vec::new(),
            contract: None,
            span: Span::default(),
        };
        match type_name {
            "Array" => {
                let self_ty = type_args.first().cloned().unwrap_or_else(|| named_ty("Any"));
                match method_name {
                    "len" => Some(mk_nh_fn("len", vec![mk_param("self", self_ty, false)], Some(named_ty("Int")))),
                    "is_empty" => Some(mk_nh_fn("is_empty", vec![mk_param("self", self_ty, false)], Some(named_ty("Bool")))),
                    _ => None,
                }
            }
            "List" => {
                let elem = type_args.first().cloned().unwrap_or_else(|| named_ty("Any"));
                let self_ty = generic_ty("List", vec![elem.clone()]);
                match method_name {
                    "len" => Some(mk_nh_fn("len", vec![mk_param("self", self_ty, false)], Some(named_ty("Int")))),
                    "is_empty" => Some(mk_nh_fn("is_empty", vec![mk_param("self", self_ty, false)], Some(named_ty("Bool")))),
                    "as_ptr" => Some(mk_nh_fn(
                        "as_ptr",
                        vec![mk_param("self", self_ty, false)],
                        Some(generic_ty("Ptr", vec![named_ty("UInt8")])),
                    )),
                    "push" => Some(mk_fn(
                        "push",
                        vec![mk_param("self", self_ty, true), mk_param("item", elem, false)],
                        None,
                    )),
                    "pop" => Some(mk_fn(
                        "pop",
                        vec![mk_param("self", self_ty, true)],
                        Some(generic_ty("Option", vec![elem])),
                    )),
                    "clear" => Some(mk_fn("clear", vec![mk_param("self", self_ty, true)], None)),
                    "extend" => Some(mk_fn(
                        "extend",
                        vec![mk_param("self", self_ty.clone(), true), mk_param("other", self_ty, false)],
                        None,
                    )),
                    "map" => {
                        let mut f = mk_fn(
                            "map",
                            vec![
                                mk_param("self", self_ty, false),
                                mk_param("f", mk_fn_ty(vec![elem], named_ty("U")), false),
                            ],
                            Some(generic_ty("List", vec![named_ty("U")])),
                        );
                        f.type_params = vec!["U".into()];
                        Some(f)
                    }
                    "filter" => Some(mk_fn(
                        "filter",
                        vec![
                            mk_param("self", self_ty.clone(), false),
                            mk_param("pred", mk_fn_ty(vec![elem], named_ty("Bool")), false),
                        ],
                        Some(self_ty),
                    )),
                    "fold" => {
                        let mut f = mk_fn(
                            "fold",
                            vec![
                                mk_param("self", self_ty, false),
                                mk_param("init", named_ty("U"), false),
                                mk_param("f", mk_fn_ty(vec![named_ty("U"), elem], named_ty("U")), false),
                            ],
                            Some(named_ty("U")),
                        );
                        f.type_params = vec!["U".into()];
                        Some(f)
                    }
                    "any" => Some(mk_fn(
                        "any",
                        vec![
                            mk_param("self", self_ty, false),
                            mk_param("pred", mk_fn_ty(vec![elem], named_ty("Bool")), false),
                        ],
                        Some(named_ty("Bool")),
                    )),
                    "all" => Some(mk_fn(
                        "all",
                        vec![
                            mk_param("self", self_ty, false),
                            mk_param("pred", mk_fn_ty(vec![elem], named_ty("Bool")), false),
                        ],
                        Some(named_ty("Bool")),
                    )),
                    _ => None,
                }
            }
            "Option" => {
                let inner = type_args.first().cloned().unwrap_or_else(|| named_ty("Any"));
                let self_ty = generic_ty("Option", vec![inner.clone()]);
                match method_name {
                    "is_some" => Some(mk_nh_fn("is_some", vec![mk_param("self", self_ty, false)], Some(named_ty("Bool")))),
                    "is_none" => Some(mk_nh_fn("is_none", vec![mk_param("self", self_ty, false)], Some(named_ty("Bool")))),
                    "unwrap_or" => Some(mk_nh_fn(
                        "unwrap_or",
                        vec![mk_param("self", self_ty, false), mk_param("fallback", inner.clone(), false)],
                        Some(inner),
                    )),
                    "unwrap_or_else" => Some(mk_fn(
                        "unwrap_or_else",
                        vec![
                            mk_param("self", self_ty, false),
                            mk_param("f", mk_fn_ty(vec![], inner.clone()), false),
                        ],
                        Some(inner),
                    )),
                    "map" => {
                        let mut f = mk_fn(
                            "map",
                            vec![
                                mk_param("self", self_ty, false),
                                mk_param("f", mk_fn_ty(vec![inner], named_ty("U")), false),
                            ],
                            Some(generic_ty("Option", vec![named_ty("U")])),
                        );
                        f.type_params = vec!["U".into()];
                        Some(f)
                    }
                    "and_then" => {
                        let mut f = mk_fn(
                            "and_then",
                            vec![
                                mk_param("self", self_ty, false),
                                mk_param("f", mk_fn_ty(vec![inner], generic_ty("Option", vec![named_ty("U")])), false),
                            ],
                            Some(generic_ty("Option", vec![named_ty("U")])),
                        );
                        f.type_params = vec!["U".into()];
                        Some(f)
                    }
                    "filter" => Some(mk_fn(
                        "filter",
                        vec![
                            mk_param("self", self_ty.clone(), false),
                            mk_param("pred", mk_fn_ty(vec![inner], named_ty("Bool")), false),
                        ],
                        Some(self_ty),
                    )),
                    "or_else" => Some(mk_fn(
                        "or_else",
                        vec![
                            mk_param("self", self_ty.clone(), false),
                            mk_param("f", mk_fn_ty(vec![], self_ty.clone()), false),
                        ],
                        Some(self_ty),
                    )),
                    "ok_or" => {
                        let mut f = mk_fn(
                            "ok_or",
                            vec![mk_param("self", self_ty, false), mk_param("err", named_ty("E"), false)],
                            Some(generic_ty("Result", vec![inner, named_ty("E")])),
                        );
                        f.type_params = vec!["E".into()];
                        Some(f)
                    }
                    _ => None,
                }
            }
            "Result" => {
                let ok_ty = type_args.first().cloned().unwrap_or_else(|| named_ty("Any"));
                let err_ty = type_args.get(1).cloned().unwrap_or_else(|| named_ty("Any"));
                let self_ty = generic_ty("Result", vec![ok_ty.clone(), err_ty.clone()]);
                match method_name {
                    "is_ok" => Some(mk_nh_fn("is_ok", vec![mk_param("self", self_ty, false)], Some(named_ty("Bool")))),
                    "is_err" => Some(mk_nh_fn("is_err", vec![mk_param("self", self_ty, false)], Some(named_ty("Bool")))),
                    "unwrap_or" => Some(mk_nh_fn(
                        "unwrap_or",
                        vec![mk_param("self", self_ty, false), mk_param("fallback", ok_ty.clone(), false)],
                        Some(ok_ty),
                    )),
                    "unwrap_or_else" => Some(mk_fn(
                        "unwrap_or_else",
                        vec![
                            mk_param("self", self_ty, false),
                            mk_param("f", mk_fn_ty(vec![err_ty], ok_ty.clone()), false),
                        ],
                        Some(ok_ty),
                    )),
                    "map" => {
                        let mut f = mk_fn(
                            "map",
                            vec![
                                mk_param("self", self_ty, false),
                                mk_param("f", mk_fn_ty(vec![ok_ty], named_ty("U")), false),
                            ],
                            Some(generic_ty("Result", vec![named_ty("U"), err_ty])),
                        );
                        f.type_params = vec!["U".into()];
                        Some(f)
                    }
                    "map_err" => {
                        let mut f = mk_fn(
                            "map_err",
                            vec![
                                mk_param("self", self_ty, false),
                                mk_param("f", mk_fn_ty(vec![err_ty], named_ty("E2")), false),
                            ],
                            Some(generic_ty("Result", vec![ok_ty, named_ty("E2")])),
                        );
                        f.type_params = vec!["E2".into()];
                        Some(f)
                    }
                    "and_then" => {
                        let mut f = mk_fn(
                            "and_then",
                            vec![
                                mk_param("self", self_ty, false),
                                mk_param("f", mk_fn_ty(vec![ok_ty], generic_ty("Result", vec![named_ty("U"), err_ty.clone()])), false),
                            ],
                            Some(generic_ty("Result", vec![named_ty("U"), err_ty])),
                        );
                        f.type_params = vec!["U".into()];
                        Some(f)
                    }
                    "or_else" => {
                        let mut f = mk_fn(
                            "or_else",
                            vec![
                                mk_param("self", self_ty, false),
                                mk_param("f", mk_fn_ty(vec![err_ty], generic_ty("Result", vec![ok_ty.clone(), named_ty("E2")])), false),
                            ],
                            Some(generic_ty("Result", vec![ok_ty, named_ty("E2")])),
                        );
                        f.type_params = vec!["E2".into()];
                        Some(f)
                    }
                    "ok" => Some(mk_fn("ok", vec![mk_param("self", self_ty, false)], Some(generic_ty("Option", vec![ok_ty])))),
                    "err" => Some(mk_fn("err", vec![mk_param("self", self_ty, false)], Some(generic_ty("Option", vec![err_ty])))),
                    _ => None,
                }
            }
            "Bytes" => {
                let self_ty = named_ty("Bytes");
                match method_name {
                    "len" => Some(mk_nh_fn("len", vec![mk_param("self", self_ty, false)], Some(named_ty("Int")))),
                    "is_empty" => Some(mk_nh_fn("is_empty", vec![mk_param("self", self_ty, false)], Some(named_ty("Bool")))),
                    "as_ptr" => Some(mk_nh_fn(
                        "as_ptr",
                        vec![mk_param("self", self_ty, false)],
                        Some(generic_ty("Ptr", vec![named_ty("UInt8")])),
                    )),
                    "get" => Some(mk_nh_fn(
                        "get",
                        vec![mk_param("self", self_ty, false), mk_param("idx", named_ty("AnyInt"), false)],
                        Some(named_ty("UInt8")),
                    )),
                    "push"
                    | "push_u16_le"
                    | "push_u16_be"
                    | "push_u32_le"
                    | "push_u32_be"
                    | "push_u64_le"
                    | "push_u64_be" => Some(mk_fn(
                        method_name,
                        vec![mk_param("self", self_ty, true), mk_param("val", named_ty("AnyInt"), false)],
                        None,
                    )),
                    "read_u16_le" | "read_u16_be" => Some(mk_nh_fn(
                        method_name,
                        vec![mk_param("self", self_ty, false), mk_param("off", named_ty("AnyInt"), false)],
                        Some(named_ty("UInt16")),
                    )),
                    "read_u32_le" | "read_u32_be" => Some(mk_nh_fn(
                        method_name,
                        vec![mk_param("self", self_ty, false), mk_param("off", named_ty("AnyInt"), false)],
                        Some(named_ty("UInt32")),
                    )),
                    "read_u64_le" | "read_u64_be" => Some(mk_nh_fn(
                        method_name,
                        vec![mk_param("self", self_ty, false), mk_param("off", named_ty("AnyInt"), false)],
                        Some(named_ty("UInt64")),
                    )),
                    "write_u16_le"
                    | "write_u16_be"
                    | "write_u32_le"
                    | "write_u32_be"
                    | "write_u64_le"
                    | "write_u64_be" => Some(mk_fn(
                        method_name,
                        vec![
                            mk_param("self", self_ty, true),
                            mk_param("off", named_ty("AnyInt"), false),
                            mk_param("val", named_ty("AnyInt"), false),
                        ],
                        None,
                    )),
                    "append" => Some(mk_fn(
                        "append",
                        vec![mk_param("self", self_ty.clone(), true), mk_param("other", self_ty, false)],
                        None,
                    )),
                    "append_range" => Some(mk_fn(
                        "append_range",
                        vec![
                            mk_param("self", self_ty.clone(), true),
                            mk_param("src", self_ty, false),
                            mk_param("start", named_ty("AnyInt"), false),
                            mk_param("count", named_ty("AnyInt"), false),
                        ],
                        None,
                    )),
                    "copy_range" => Some(mk_fn(
                        "copy_range",
                        vec![
                            mk_param("self", self_ty.clone(), true),
                            mk_param("dst_off", named_ty("AnyInt"), false),
                            mk_param("src", self_ty, false),
                            mk_param("src_off", named_ty("AnyInt"), false),
                            mk_param("count", named_ty("AnyInt"), false),
                        ],
                        None,
                    )),
                    "push_text" | "append_text" => Some(mk_fn(
                        method_name,
                        vec![mk_param("self", self_ty, true), mk_param("s", named_ty("Text"), false)],
                        None,
                    )),
                    "clear" => Some(mk_fn("clear", vec![mk_param("self", self_ty, true)], None)),
                    "to_text" => Some(mk_fn("to_text", vec![mk_param("self", self_ty, false)], Some(named_ty("Text")))),
                    "slice_to_text" => Some(mk_fn(
                        "slice_to_text",
                        vec![
                            mk_param("self", self_ty, false),
                            mk_param("start", named_ty("AnyInt"), false),
                            mk_param("end", named_ty("AnyInt"), false),
                        ],
                        Some(named_ty("Text")),
                    )),
                    "eq_range" => Some(mk_nh_fn(
                        "eq_range",
                        vec![
                            mk_param("self", self_ty.clone(), false),
                            mk_param("off", named_ty("AnyInt"), false),
                            mk_param("other", self_ty, false),
                            mk_param("other_off", named_ty("AnyInt"), false),
                            mk_param("count", named_ty("AnyInt"), false),
                        ],
                        Some(named_ty("Bool")),
                    )),
                    "eq_text_range" => Some(mk_nh_fn(
                        "eq_text_range",
                        vec![
                            mk_param("self", self_ty, false),
                            mk_param("off", named_ty("AnyInt"), false),
                            mk_param("count", named_ty("AnyInt"), false),
                            mk_param("s", named_ty("Text"), false),
                        ],
                        Some(named_ty("Bool")),
                    )),
                    _ => None,
                }
            }
            "Text" => {
                let self_ty = named_ty("Text");
                match method_name {
                    "len" => Some(mk_nh_fn("len", vec![mk_param("self", self_ty, false)], Some(named_ty("Int")))),
                    "is_empty" => Some(mk_nh_fn("is_empty", vec![mk_param("self", self_ty, false)], Some(named_ty("Bool")))),
                    "byte_at" => Some(mk_nh_fn(
                        "byte_at",
                        vec![mk_param("self", self_ty, false), mk_param("idx", named_ty("AnyInt"), false)],
                        Some(named_ty("Int")),
                    )),
                    "to_bytes" => Some(mk_fn("to_bytes", vec![mk_param("self", self_ty, false)], Some(named_ty("Bytes")))),
                    "as_cstr_ptr" => Some(mk_nh_fn(
                        "as_cstr_ptr",
                        vec![mk_param("self", self_ty, false)],
                        Some(generic_ty("Ptr", vec![named_ty("UInt8")])),
                    )),
                    _ => None,
                }
            }
            "Bool" => {
                let self_ty = named_ty("Bool");
                match method_name {
                    "to_text" => Some(mk_fn("to_text", vec![mk_param("self", self_ty, false)], Some(named_ty("Text")))),
                    _ => None,
                }
            }
            "Int" | "Int64" | "Int32" | "Int16" | "Int8" | "ISize"
            | "UInt64" | "UInt32" | "UInt16" | "UInt8" | "USize" | "Byte" => {
                let self_ty = named_ty(type_name);
                match method_name {
                    "to_text" => Some(mk_fn("to_text", vec![mk_param("self", self_ty, false)], Some(named_ty("Text")))),
                    "clz" | "ctz" | "popcnt" => Some(mk_nh_fn(
                        method_name,
                        vec![mk_param("self", self_ty, false)],
                        Some(named_ty("Int")),
                    )),
                    "bswap" => {
                        let bswap_ret = match type_name {
                            "UInt16" | "Int16" => named_ty("UInt16"),
                            "UInt32" | "Int32" => named_ty("UInt32"),
                            _ => named_ty("UInt64"),
                        };
                        Some(mk_nh_fn("bswap", vec![mk_param("self", self_ty, false)], Some(bswap_ret)))
                    }
                    "rotl" | "rotr" => Some(mk_nh_fn(
                        method_name,
                        vec![mk_param("self", self_ty, false), mk_param("k", named_ty("AnyInt"), false)],
                        Some(named_ty("UInt64")),
                    )),
                    "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "saturating_add"
                    | "saturating_sub" | "saturating_mul" => {
                        Some(mk_nh_fn(
                            method_name,
                            vec![mk_param("self", self_ty.clone(), false), mk_param("rhs", named_ty("AnyInt"), false)],
                            Some(self_ty),
                        ))
                    }
                    _ => None,
                }
            }
            "Float" | "Float64" => {
                let self_ty = named_ty("Float");
                match method_name {
                    "to_text" => Some(mk_fn("to_text", vec![mk_param("self", self_ty, false)], Some(named_ty("Text")))),
                    "to_bits" => Some(mk_nh_fn("to_bits", vec![mk_param("self", self_ty, false)], Some(named_ty("Int")))),
                    "is_nan" | "is_finite" => Some(mk_nh_fn(
                        method_name,
                        vec![mk_param("self", self_ty, false)],
                        Some(named_ty("Bool")),
                    )),
                    "trunc_as_int" | "round_as_int" | "floor_as_int" | "ceil_as_int" => Some(mk_nh_fn(
                        method_name,
                        vec![mk_param("self", self_ty, false)],
                        Some(generic_ty("Option", vec![named_ty("Int")])),
                    )),
                    "abs" | "sqrt" | "exp" | "ln" | "sin" | "cos" | "tanh" => Some(mk_nh_fn(
                        method_name,
                        vec![mk_param("self", self_ty.clone(), false)],
                        Some(self_ty),
                    )),
                    "pow" => Some(mk_nh_fn(
                        "pow",
                        vec![mk_param("self", self_ty.clone(), false), mk_param("y", self_ty.clone(), false)],
                        Some(self_ty),
                    )),
                    "fma" => Some(mk_nh_fn(
                        "fma",
                        vec![
                            mk_param("self", self_ty.clone(), false),
                            mk_param("b", self_ty.clone(), false),
                            mk_param("c", self_ty.clone(), false),
                        ],
                        Some(self_ty),
                    )),
                    _ => None,
                }
            }
            "Float32" => {
                let self_ty = named_ty("Float32");
                match method_name {
                    "to_text" => Some(mk_fn("to_text", vec![mk_param("self", self_ty, false)], Some(named_ty("Text")))),
                    "to_bits" => Some(mk_nh_fn("to_bits", vec![mk_param("self", self_ty, false)], Some(named_ty("Int")))),
                    "is_nan" | "is_finite" => Some(mk_nh_fn(
                        method_name,
                        vec![mk_param("self", self_ty, false)],
                        Some(named_ty("Bool")),
                    )),
                    "trunc_as_int" | "round_as_int" | "floor_as_int" | "ceil_as_int" => Some(mk_nh_fn(
                        method_name,
                        vec![mk_param("self", self_ty, false)],
                        Some(generic_ty("Option", vec![named_ty("Int")])),
                    )),
                    "abs" | "sqrt" | "rsqrt" | "exp" | "ln" | "sin" | "cos" | "tanh" => Some(mk_nh_fn(
                        method_name,
                        vec![mk_param("self", self_ty.clone(), false)],
                        Some(self_ty),
                    )),
                    "pow" => Some(mk_nh_fn(
                        "pow",
                        vec![mk_param("self", self_ty.clone(), false), mk_param("y", self_ty.clone(), false)],
                        Some(self_ty),
                    )),
                    "fma" => Some(mk_nh_fn(
                        "fma",
                        vec![
                            mk_param("self", self_ty.clone(), false),
                            mk_param("b", self_ty.clone(), false),
                            mk_param("c", self_ty.clone(), false),
                        ],
                        Some(self_ty),
                    )),
                    _ => None,
                }
            }
            "Ptr" | "MutPtr" => {
                let inner = type_args.first().cloned().unwrap_or_else(|| named_ty("Any"));
                let self_ty = generic_ty(type_name, vec![inner.clone()]);
                match method_name {
                    "is_null" => Some(mk_nh_fn("is_null", vec![mk_param("self", self_ty, false)], Some(named_ty("Bool")))),
                    "add" => Some(mk_unsafe_nh_fn(
                        "add",
                        vec![mk_param("self", self_ty.clone(), false), mk_param("n", named_ty("AnyInt"), false)],
                        Some(self_ty),
                    )),
                    "read" | "read_volatile" => Some(mk_unsafe_nh_fn(
                        method_name,
                        vec![mk_param("self", self_ty, false)],
                        Some(inner),
                    )),
                    "write" | "write_volatile" if type_name == "MutPtr" => Some(mk_unsafe_nh_fn(
                        method_name,
                        vec![mk_param("self", self_ty, false), mk_param("val", inner, false)],
                        None,
                    )),
                    _ => None,
                }
            }
            "AtomicInt" => {
                let self_ty = named_ty("AtomicInt");
                match method_name {
                    "load" => Some(mk_impure_fn(
                        "load",
                        vec![mk_param("self", self_ty, false), mk_param("ord", named_ty("AnyInt"), false)],
                        Some(named_ty("Int")),
                    )),
                    "store" => Some(mk_impure_fn(
                        "store",
                        vec![
                            mk_param("self", self_ty, false),
                            mk_param("val", named_ty("AnyInt"), false),
                            mk_param("ord", named_ty("AnyInt"), false),
                        ],
                        None,
                    )),
                    "fetch_add" | "fetch_sub" | "swap" => Some(mk_impure_fn(
                        method_name,
                        vec![
                            mk_param("self", self_ty, false),
                            mk_param("val", named_ty("AnyInt"), false),
                            mk_param("ord", named_ty("AnyInt"), false),
                        ],
                        Some(named_ty("Int")),
                    )),
                    "cas" => Some(mk_impure_fn(
                        "cas",
                        vec![
                            mk_param("self", self_ty, false),
                            mk_param("expected", named_ty("AnyInt"), false),
                            mk_param("desired", named_ty("AnyInt"), false),
                            mk_param("ord", named_ty("AnyInt"), false),
                        ],
                        Some(named_ty("Bool")),
                    )),
                    _ => None,
                }
            }
            "Mutex" => {
                let inner = type_args.first().cloned().unwrap_or_else(|| named_ty("Any"));
                let self_ty = generic_ty("Mutex", vec![inner.clone()]);
                match method_name {
                    "lock" | "unlock" => Some(mk_impure_fn(method_name, vec![mk_param("self", self_ty, false)], None)),
                    "get" => Some(mk_impure_fn("get", vec![mk_param("self", self_ty, false)], Some(inner))),
                    "set" => Some(mk_impure_fn(
                        "set",
                        vec![mk_param("self", self_ty, false), mk_param("val", inner, false)],
                        None,
                    )),
                    _ => None,
                }
            }
            "Channel" => {
                let inner = type_args.first().cloned().unwrap_or_else(|| named_ty("Any"));
                let self_ty = generic_ty("Channel", vec![inner.clone()]);
                match method_name {
                    "send" | "try_send" => Some(mk_impure_fn(
                        method_name,
                        vec![mk_param("self", self_ty, false), mk_param("val", inner, false)],
                        Some(named_ty("Bool")),
                    )),
                    "recv" | "try_recv" => Some(mk_impure_fn(
                        method_name,
                        vec![mk_param("self", self_ty, false)],
                        Some(generic_ty("Option", vec![inner])),
                    )),
                    "close" => Some(mk_impure_fn("close", vec![mk_param("self", self_ty, false)], None)),
                    _ => None,
                }
            }
            "Weak" => {
                let inner = type_args.first().cloned().unwrap_or_else(|| named_ty("Any"));
                let self_ty = generic_ty("Weak", vec![inner.clone()]);
                match method_name {
                    "upgrade" => Some(mk_impure_fn(
                        "upgrade",
                        vec![mk_param("self", self_ty, false)],
                        Some(generic_ty("Option", vec![inner])),
                    )),
                    "is_alive" => Some(mk_impure_fn(
                        "is_alive",
                        vec![mk_param("self", self_ty, false)],
                        Some(named_ty("Bool")),
                    )),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    #[inline(never)]
    pub(super) fn builtin_core_assoc_method(&self, type_name: &str, method_name: &str) -> Vec<FnDecl> {
        let mk_param = |name: &str, ty: TypeExpr| ParamDecl {
            is_inout: false,
            is_comptime: false,
            is_variadic: false,
            name: name.into(),
            ty,
            predicate: None,
            default: None,
            span: Span::default(),
        };
        let no_heap_attr = || Attr {
            name: "mem.no_heap".into(),
            source_name: None,
            args: Vec::new(),
            span: Span::default(),
        };
        let mk_fn = |name: &str,
                     tps: Vec<&str>,
                     params: Vec<ParamDecl>,
                     ret_ty: TypeExpr,
                     is_pure: bool,
                     is_unsafe: bool,
                     no_heap: bool| FnDecl {
            attrs: if no_heap { vec![no_heap_attr()] } else { Vec::new() },
            is_pub: true,
            is_pub_pkg: false,
            is_pure,
            is_async: false,
            is_test: false,
            is_unsafe,
            is_comptime: false,
            is_ghost: false,
            name: name.into(),
            type_params: tps.into_iter().map(String::from).collect(),
            type_param_bounds: BTreeMap::new(),
            type_param_where: BTreeMap::new(),
            params,
            ret_ty: Some(ret_ty),
            effects: Vec::new(),
            requires: Vec::new(),
            ensures: Vec::new(),
            decreases: Vec::new(),
            body: Block {
                stmts: Vec::new(),
                tail: None,
                span: Span::default(),
            },
            span: Span::default(),
        };
        match (type_name, method_name) {
            ("List", "filled") => vec![mk_fn(
                "filled",
                vec!["T"],
                vec![mk_param("n", named_ty("AnyInt")), mk_param("val", named_ty("T"))],
                generic_ty("List", vec![named_ty("T")]),
                true,
                false,
                false,
            )],
            ("Bytes", "new") => vec![
                mk_fn("new", vec![], vec![], named_ty("Bytes"), true, false, false),
                mk_fn(
                    "new",
                    vec![],
                    vec![mk_param("cap", named_ty("AnyInt"))],
                    named_ty("Bytes"),
                    true,
                    false,
                    false,
                ),
            ],
            ("Bytes", "filled") => vec![mk_fn(
                "filled",
                vec![],
                vec![mk_param("n", named_ty("AnyInt")), mk_param("byte", named_ty("AnyInt"))],
                named_ty("Bytes"),
                true,
                false,
                false,
            )],
            ("Bytes", "from_text") => vec![mk_fn(
                "from_text",
                vec![],
                vec![mk_param("s", named_ty("Text"))],
                named_ty("Bytes"),
                true,
                false,
                false,
            )],
            ("Text", "from_int") => vec![mk_fn(
                "from_int",
                vec![],
                vec![mk_param("n", named_ty("AnyInt"))],
                named_ty("Text"),
                true,
                false,
                false,
            )],
            ("Text", "from_float") => vec![mk_fn(
                "from_float",
                vec![],
                vec![mk_param("x", named_ty("Float"))],
                named_ty("Text"),
                true,
                false,
                false,
            )],
            ("Text", "from_f32") => vec![mk_fn(
                "from_f32",
                vec![],
                vec![mk_param("x", named_ty("Float32"))],
                named_ty("Text"),
                true,
                false,
                false,
            )],
            ("Text", "from_byte") => vec![mk_fn(
                "from_byte",
                vec![],
                vec![mk_param("b", named_ty("AnyInt"))],
                named_ty("Text"),
                true,
                false,
                false,
            )],
            ("Text", "from_cstr") => vec![mk_fn(
                "from_cstr",
                vec![],
                vec![mk_param("ptr", named_ty("Any"))],
                named_ty("Text"),
                false,
                true,
                false,
            )],
            ("Float" | "Float64", "from_bits") => vec![mk_fn(
                "from_bits",
                vec![],
                vec![mk_param("bits", named_ty("AnyInt"))],
                named_ty("Float"),
                true,
                false,
                true,
            )],
            ("Float" | "Float64", "parse_lossy") => vec![mk_fn(
                "parse_lossy",
                vec![],
                vec![mk_param("s", named_ty("Text"))],
                named_ty("Float"),
                true,
                false,
                true,
            )],
            ("Float32", "from_bits") => vec![mk_fn(
                "from_bits",
                vec![],
                vec![mk_param("bits", named_ty("AnyInt"))],
                named_ty("Float32"),
                true,
                false,
                true,
            )],
            ("Float32", "parse_lossy") => vec![mk_fn(
                "parse_lossy",
                vec![],
                vec![mk_param("s", named_ty("Text"))],
                named_ty("Float32"),
                true,
                false,
                true,
            )],
            ("Ptr", "null") => vec![mk_fn(
                "null",
                vec!["T"],
                vec![],
                generic_ty("Ptr", vec![named_ty("T")]),
                true,
                false,
                true,
            )],
            ("Ptr", "of") => vec![mk_fn(
                "of",
                vec!["T"],
                vec![mk_param("val", named_ty("T"))],
                generic_ty("Ptr", vec![named_ty("T")]),
                true,
                false,
                true,
            )],
            ("MutPtr", "null") => vec![mk_fn(
                "null",
                vec!["T"],
                vec![],
                generic_ty("MutPtr", vec![named_ty("T")]),
                true,
                false,
                true,
            )],
            ("MutPtr", "of") => vec![mk_fn(
                "of",
                vec!["T"],
                vec![mk_param("val", named_ty("T"))],
                generic_ty("MutPtr", vec![named_ty("T")]),
                true,
                false,
                true,
            )],
            ("AtomicInt", "new") => vec![mk_fn(
                "new",
                vec![],
                vec![mk_param("val", named_ty("AnyInt"))],
                named_ty("AtomicInt"),
                false,
                false,
                false,
            )],
            ("Mutex", "new") => vec![mk_fn(
                "new",
                vec!["T"],
                vec![mk_param("val", named_ty("T"))],
                generic_ty("Mutex", vec![named_ty("T")]),
                false,
                false,
                false,
            )],
            ("Channel", "new") => vec![mk_fn(
                "new",
                vec!["T"],
                vec![],
                generic_ty("Channel", vec![named_ty("T")]),
                false,
                false,
                false,
            )],
            ("Channel", "bounded") => vec![mk_fn(
                "bounded",
                vec!["T"],
                vec![mk_param("cap", named_ty("AnyInt"))],
                generic_ty("Channel", vec![named_ty("T")]),
                false,
                false,
                false,
            )],
            ("Weak", "new") => vec![mk_fn(
                "new",
                vec!["T"],
                vec![mk_param("val", named_ty("T"))],
                generic_ty("Weak", vec![named_ty("T")]),
                false,
                false,
                false,
            )],
            _ => Vec::new(),
        }
    }
}
