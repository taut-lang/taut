use super::*;
pub(super) use taut_lower::layout::{
    CAbiArch, CAbiStructClass, c_struct_layout_of_ty, classify_c_struct_abi,
};

pub(super) fn is_unsigned_c_int_ty(ty: &TypeExpr, aliases: &BTreeMap<String, TypeExpr>) -> bool {
    if scalar_kind_of_ty(ty, aliases).is_some_and(|k| k.is_unsigned()) {
        return true;
    }
    matches!(resolve_alias_ty(ty, aliases), TypeExpr::Named { name, .. } if name == "USize")
}

pub(super) fn llvm_c_abi_type_for_arch(
    ty: &TypeExpr,
    aliases: &BTreeMap<String, TypeExpr>,
    arch: CAbiArch,
) -> &'static str {
    match resolve_alias_ty(ty, aliases) {
        TypeExpr::Named { name, .. } => {
            if matches!(name.as_str(), "USize" | "ISize") {
                return arch.size_t_ty();
            }
            match ScalarKind::from_name(&name) {
                Some(ScalarKind::I8 | ScalarKind::U8) => "i8",
                Some(ScalarKind::I16 | ScalarKind::U16 | ScalarKind::F16 | ScalarKind::BF16) => "i16",
                Some(ScalarKind::I32 | ScalarKind::U32) => "i32",
                Some(ScalarKind::I64 | ScalarKind::U64) => "i64",
                Some(ScalarKind::F32) => "float",
                Some(ScalarKind::F64) => "double",
                None => match name.as_str() {
                    "Bool" => "i1",
                    "CVoid" => "void",
                    "Ptr" | "MutPtr" | "CStr" => "ptr",
                    _ => "i64",
                },
            }
        }
        _ => "i64",
    }
}

pub(super) fn llvm_c_decl_sig(
    params: &[ParamDecl],
    ret_ty: Option<&TypeExpr>,
    is_variadic: bool,
    arch: CAbiArch,
    aliases: &BTreeMap<String, TypeExpr>,
    records: &BTreeMap<String, LlvmRecordLayout>,
) -> (String, Vec<String>) {
    let mut ptypes: Vec<String> = Vec::new();
    let ret_llvm = if let Some(rt) = ret_ty {
        if let Some(lay) = c_struct_layout_of_ty(rt, aliases, records) {
            match classify_c_struct_abi(arch, &lay, aliases, records) {
                CAbiStructClass::Direct { elem, count, .. } => {
                    CAbiStructClass::direct_llvm_ty(elem, count)
                }
                CAbiStructClass::Pair { eb0, eb1 } => {
                    format!("{{ {}, {} }}", eb0.llvm_ty(), eb1.llvm_ty())
                }
                CAbiStructClass::Indirect { size, align, .. } => {
                    ptypes.push(format!("ptr sret([{} x i8]) align {}", size, align));
                    "void".to_string()
                }
            }
        } else {
            llvm_c_abi_type_for_arch(rt, aliases, arch).to_string()
        }
    } else {
        "void".to_string()
    };
    for p in params {
        if let Some(lay) = c_struct_layout_of_ty(&p.ty, aliases, records) {
            match classify_c_struct_abi(arch, &lay, aliases, records) {
                CAbiStructClass::Direct { elem, count, .. } => {
                    ptypes.push(CAbiStructClass::direct_llvm_ty(elem, count));
                }
                CAbiStructClass::Pair { eb0, eb1 } => {
                    ptypes.push(eb0.llvm_ty().to_string());
                    ptypes.push(eb1.llvm_ty().to_string());
                }
                CAbiStructClass::Indirect { size, align, use_byval } => {
                    if use_byval {
                        ptypes.push(format!("ptr byval([{} x i8]) align {}", size, align));
                    } else {
                        ptypes.push("ptr".to_string());
                    }
                }
            }
        } else {
            ptypes.push(llvm_c_abi_type_for_arch(&p.ty, aliases, arch).to_string());
        }
    }
    if is_variadic {
        ptypes.push("...".to_string());
    }
    (ret_llvm, ptypes)
}

pub(super) fn emit_c_abi_wrapper(
    f: &FnDecl,
    cname: &str,
    linkage: &str,
    arch: CAbiArch,
    aliases: &BTreeMap<String, TypeExpr>,
    records: &BTreeMap<String, LlvmRecordLayout>,
    has_drops: bool,
    has_fn_attr_group: bool,
) -> String {
    let mut sig_params = Vec::new();
    let mut conv_lines = String::new();
    let mut call_args = Vec::new();
    let mut temp_objs: Vec<String> = Vec::new();

    if has_drops {
        conv_lines.push_str("  call void @__taut_init_drops()\n");
    }

    let ret_struct = f
        .ret_ty
        .as_ref()
        .and_then(|rt| c_struct_layout_of_ty(rt, aliases, records))
        .map(|lay| {
            let mode = classify_c_struct_abi(arch, &lay, aliases, records);
            (lay, mode)
        });

    let (ret_llvm, has_sret) = match &ret_struct {
        Some((_, CAbiStructClass::Direct { elem, count, .. })) => {
            (CAbiStructClass::direct_llvm_ty(*elem, *count), false)
        }
        Some((_, CAbiStructClass::Pair { eb0, eb1 })) => {
            (format!("{{ {}, {} }}", eb0.llvm_ty(), eb1.llvm_ty()), false)
        }
        Some((_, CAbiStructClass::Indirect { size, align, .. })) => {
            sig_params.push(format!("ptr sret([{} x i8]) align {} %c_sret", size, align));
            ("void".to_string(), true)
        }
        None => (
            match &f.ret_ty {
                Some(rt) => llvm_c_abi_type_for_arch(rt, aliases, arch).to_string(),
                None => "void".to_string(),
            },
            false,
        ),
    };

    let mc = arch.memcpy_intrinsic();
    let sz_ty = arch.size_t_ty();
    for (i, p) in f.params.iter().enumerate() {
        if let Some(lay) = c_struct_layout_of_ty(&p.ty, aliases, records) {
            let mode = classify_c_struct_abi(arch, &lay, aliases, records);
            let obj = format!("%tn_obj_{}", i);
            let dp_i = format!("%tn_dpi_{}", i);
            let dp = format!("%tn_dp_{}", i);
            let alloc_ir = if lay.align > 8 {
                format!(
                    "  {} = call i64 @taut_cstruct_alloc_aligned(i64 {}, i64 {})\n",
                    obj, lay.size, lay.align
                )
            } else {
                format!("  {} = call i64 @taut_cstruct_alloc(i64 {})\n", obj, lay.size)
            };
            conv_lines.push_str(&format!(
                "{}  {} = call i64 @taut_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n",
                alloc_ir, dp_i, obj, dp, dp_i
            ));
            match mode {
                CAbiStructClass::Direct { elem, count, slot_bytes } => {
                    let llvm_ty = CAbiStructClass::direct_llvm_ty(elem, count);
                    let arg = format!("%c_arg_{}", i);
                    sig_params.push(format!("{} {}", llvm_ty, arg));
                    let tmp = format!("%c_tmp_{}", i);
                    let alloc_sz = slot_bytes.max(lay.size).max(8);
                    conv_lines.push_str(&format!(
                        "  {} = alloca [{} x i8], align {}\n  store {} {}, ptr {}\n  call void @{}(ptr {}, ptr {}, {} {}, i1 false)\n",
                        tmp, alloc_sz, lay.align.max(8), llvm_ty, arg, tmp, mc, dp, tmp, sz_ty, lay.size
                    ));
                }
                CAbiStructClass::Pair { eb0, eb1 } => {
                    let eb0 = eb0.llvm_ty();
                    let eb1 = eb1.llvm_ty();
                    let a0 = format!("%c_arg_{}_0", i);
                    let a1 = format!("%c_arg_{}_1", i);
                    sig_params.push(format!("{} {}", eb0, a0));
                    sig_params.push(format!("{} {}", eb1, a1));
                    let tmp = format!("%c_tmp_{}", i);
                    let p1 = format!("%c_tmp1_{}", i);
                    conv_lines.push_str(&format!(
                        "  {} = alloca [16 x i8], align {}\n  store {} {}, ptr {}\n  {} = getelementptr i8, ptr {}, i64 8\n  store {} {}, ptr {}\n  call void @{}(ptr {}, ptr {}, {} {}, i1 false)\n",
                        tmp, lay.align.max(8), eb0, a0, tmp, p1, tmp, eb1, a1, p1, mc, dp, tmp, sz_ty, lay.size
                    ));
                }
                CAbiStructClass::Indirect { size, align, use_byval } => {
                    let arg = format!("%c_arg_{}", i);
                    if use_byval {
                        sig_params.push(format!("ptr byval([{} x i8]) align {} {}", size, align, arg));
                    } else {
                        sig_params.push(format!("ptr {}", arg));
                    }
                    conv_lines.push_str(&format!(
                        "  call void @{}(ptr {}, ptr {}, {} {}, i1 false)\n",
                        mc, dp, arg, sz_ty, lay.size
                    ));
                }
            }
            call_args.push(format!("i64 {}", obj));
            temp_objs.push(obj);
            continue;
        }
        let cty = llvm_c_abi_type_for_arch(&p.ty, aliases, arch);
        let arg = format!("%c_arg_{}", i);
        sig_params.push(format!("{} {}", cty, arg));
        let tn_val = format!("%tn_arg_{}", i);
        match cty {
            "i8" | "i16" | "i32" => {
                let ext = if is_unsigned_c_int_ty(&p.ty, aliases) { "zext" } else { "sext" };
                conv_lines.push_str(&format!("  {} = {} {} {} to i64\n", tn_val, ext, cty, arg));
            }
            "i1" => {
                conv_lines.push_str(&format!("  {} = zext i1 {} to i64\n", tn_val, arg));
            }
            "float" => {
                let b32 = format!("%fb32_{}", i);
                conv_lines.push_str(&format!(
                    "  {} = bitcast float {} to i32\n  {} = zext i32 {} to i64\n",
                    b32, arg, tn_val, b32
                ));
            }
            "double" => {
                conv_lines.push_str(&format!("  {} = bitcast double {} to i64\n", tn_val, arg));
            }
            "ptr" => {
                conv_lines.push_str(&format!("  {} = ptrtoint ptr {} to i64\n", tn_val, arg));
            }
            _ => {
                call_args.push(format!("i64 {}", arg));
                continue;
            }
        }
        call_args.push(format!("i64 {}", tn_val));
    }

    let mut body = conv_lines;
    body.push_str(&format!(
        "  %raw_ret = call i64 @taut_fn_{}({})\n",
        sanitize(&f.name),
        call_args.join(", ")
    ));
    for t in &temp_objs {
        body.push_str(&format!("  call void @__tn_rc_dec(i64 {})\n", t));
    }

    if let Some((lay, mode)) = ret_struct {
        body.push_str(
            "  %ret_dpi = call i64 @taut_cstruct_data_ptr(i64 %raw_ret)\n  %ret_dp = inttoptr i64 %ret_dpi to ptr\n",
        );
        match mode {
            CAbiStructClass::Direct { elem, count, slot_bytes } => {
                let llvm_ty = CAbiStructClass::direct_llvm_ty(elem, count);
                let alloc_sz = slot_bytes.max(lay.size).max(8);
                body.push_str(&format!(
                    "  %ret_tmp = alloca [{} x i8], align {}\n  store [{} x i8] zeroinitializer, ptr %ret_tmp\n  call void @{}(ptr %ret_tmp, ptr %ret_dp, {} {}, i1 false)\n  %out = load {}, ptr %ret_tmp\n  call void @__tn_rc_dec(i64 %raw_ret)\n  ret {} %out\n",
                    alloc_sz, lay.align.max(8), alloc_sz, mc, sz_ty, lay.size, llvm_ty, llvm_ty
                ));
            }
            CAbiStructClass::Pair { eb0, eb1 } => {
                let eb0 = eb0.llvm_ty();
                let eb1 = eb1.llvm_ty();
                body.push_str(&format!(
                    "  %ret_tmp = alloca [16 x i8], align {}\n  store [16 x i8] zeroinitializer, ptr %ret_tmp\n  call void @{}(ptr %ret_tmp, ptr %ret_dp, {} {}, i1 false)\n  %r0 = load {}, ptr %ret_tmp\n  %ret_p1 = getelementptr i8, ptr %ret_tmp, i64 8\n  %r1 = load {}, ptr %ret_p1\n  %agg0 = insertvalue {{ {}, {} }} undef, {} %r0, 0\n  %agg1 = insertvalue {{ {}, {} }} %agg0, {} %r1, 1\n  call void @__tn_rc_dec(i64 %raw_ret)\n  ret {{ {}, {} }} %agg1\n",
                    lay.align.max(8), mc, sz_ty, lay.size, eb0, eb1, eb0, eb1, eb0, eb0, eb1, eb1, eb0, eb1
                ));
            }
            CAbiStructClass::Indirect { .. } => {
                let _ = has_sret;
                body.push_str(&format!(
                    "  call void @{}(ptr %c_sret, ptr %ret_dp, {} {}, i1 false)\n  call void @__tn_rc_dec(i64 %raw_ret)\n  ret void\n",
                    mc, sz_ty, lay.size
                ));
            }
        }
    } else {
        match ret_llvm.as_str() {
            "void" => body.push_str("  ret void\n"),
            "i8" | "i16" | "i32" => {
                body.push_str(&format!(
                    "  %out = trunc i64 %raw_ret to {}\n  ret {} %out\n",
                    ret_llvm, ret_llvm
                ));
            }
            "i1" => {
                body.push_str("  %out = icmp ne i64 %raw_ret, 0\n  ret i1 %out\n");
            }
            "float" => {
                body.push_str(
                    "  %r32 = trunc i64 %raw_ret to i32\n  %out = bitcast i32 %r32 to float\n  ret float %out\n",
                );
            }
            "double" => {
                body.push_str("  %out = bitcast i64 %raw_ret to double\n  ret double %out\n");
            }
            "ptr" => {
                body.push_str("  %out = inttoptr i64 %raw_ret to ptr\n  ret ptr %out\n");
            }
            _ => {
                body.push_str("  ret i64 %raw_ret\n");
            }
        }
    }
    let attr_suffix = if has_fn_attr_group { " #0" } else { "" };
    format!(
        "define {}{} @{}({}){} {{\nentry:\n{}}}\n",
        linkage,
        ret_llvm,
        cname,
        sig_params.join(", "),
        attr_suffix,
        body
    )
}

