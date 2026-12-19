use super::*;

impl CheckerCtx {
    pub(super) fn find_non_send_in_type(&self, ty: &TypeExpr, depth: usize) -> Option<(&'static str, String)> {
        if depth > 8 {
            return None;
        }
        let base = self.resolve_base_type(ty);
        match base {
            TypeExpr::Named { name, args, .. } => {
                if name == "Cell" {
                    return Some(("Cell", ty.display_name()));
                }
                if matches!(name.as_str(), "Ptr" | "MutPtr" | "CStr") {
                    return Some(("RawPtr", ty.display_name()));
                }
                for a in &args {
                    if let Some(found) = self.find_non_send_in_type(a, depth + 1) {
                        return Some(found);
                    }
                }
                if let Some(rec) = self.defs.records.get(&name) {
                    if taut_syntax::has_thread_local_type_attr(&rec.attrs) {
                        return Some(("ThreadLocal", ty.display_name()));
                    }
                    for f in &rec.fields {
                        if let Some(found) = self.find_non_send_in_type(&f.ty, depth + 1) {
                            return Some(found);
                        }
                    }
                }
                if let Some(en) = self.defs.enums.get(&name) {
                    if taut_syntax::has_thread_local_type_attr(&en.attrs) {
                        return Some(("ThreadLocal", ty.display_name()));
                    }
                    for v in &en.variants {
                        for f in &v.fields {
                            if let Some(found) = self.find_non_send_in_type(&f.ty, depth + 1) {
                                return Some(found);
                            }
                        }
                    }
                }
                None
            }
            TypeExpr::Tuple(elems, _) => {
                for e in &elems {
                    if let Some(found) = self.find_non_send_in_type(e, depth + 1) {
                        return Some(found);
                    }
                }
                None
            }
            TypeExpr::Array { elem, .. } => self.find_non_send_in_type(&elem, depth + 1),
            _ => None,
        }
    }

    pub(super) fn check_spawn_closure_send(
        &mut self,
        arg_expr: &Expr,
        spawn_api: &str,
        var_types: &BTreeMap<String, TypeExpr>,
    ) {
        let ExprKind::Lambda { params: lps, body: lbody, .. } = &arg_expr.kind else {
            return;
        };
        let mut bound: BTreeSet<String> = lps.iter().map(|p| p.name.clone()).collect();
        let mut captured = BTreeSet::new();
        collect_captured_idents_expr(lbody, &mut bound, &mut captured);

        let mut mut_bound: BTreeSet<String> = lps.iter().map(|p| p.name.clone()).collect();
        let mut mutated_outer = BTreeSet::new();
        collect_mutated_captured_idents_expr(lbody, &mut mut_bound, &mut mutated_outer);

        for cap in &mutated_outer {
            if var_types.contains_key(cap) {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0611".into(),
                    message: format!(
                        "cannot mutate outer variable `{}` across concurrent boundary `{}` (implicitly boxed into non-Send `Cell`)",
                        cap, spawn_api
                    ),
                    span: arg_expr.span,
                    notes: vec![
                        "`Cell[T]` uses non-atomic interior mutability and is `!Send`; use `AtomicInt`, `Mutex[T]`, or `Channel[T]` for cross-thread shared state".into(),
                    ],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
        }

        for cap in captured {
            if mutated_outer.contains(&cap) {
                continue;
            }
            if let Some(cty) = var_types.get(&cap) {
                if let Some((kind, desc)) = self.find_non_send_in_type(cty, 0) {
                    if kind == "Cell" {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0611".into(),
                            message: format!(
                                "cannot capture non-Send `{}` (`{}`) across concurrent boundary `{}`",
                                cap, desc, spawn_api
                            ),
                            span: arg_expr.span,
                            notes: vec![
                                "`Cell[T]` has non-atomic interior mutability and is `!Send`; replace with `AtomicInt`, `Mutex[T]`, or `Channel[T]`".into(),
                            ],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    } else if kind == "ThreadLocal" && !self.fn_state.in_unsafe {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0810".into(),
                            message: format!(
                                "cannot capture `@mem.thread_local` value `{}` (`{}`) across concurrent boundary `{}`",
                                cap, desc, spawn_api
                            ),
                            span: arg_expr.span,
                            notes: vec![
                                "types annotated `@mem.thread_local` are pinned to their originating OS thread and cannot cross thread/async spawn boundaries".into(),
                            ],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    } else if kind == "RawPtr" && !self.fn_state.in_unsafe {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0810".into(),
                            message: format!(
                                "cannot capture non-Send raw pointer `{}` (`{}`) across OS thread boundary outside `unsafe`",
                                cap, desc
                            ),
                            span: arg_expr.span,
                            notes: vec![
                                "MVS value types (`Int`/`Float`/`Text`/`Bytes`/`Record`/`List`/`Map`) and `AtomicInt`/`Mutex`/`Channel` are `Send`; raw pointers require `unsafe`".into(),
                            ],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    }
                }
            }
        }
    }

    pub(super) fn check_channel_send_type(
        &mut self,
        elem_ty: &TypeExpr,
        context: &str,
        span: Span,
    ) {
        if let Some((kind, desc)) = self.find_non_send_in_type(elem_ty, 0) {
            if kind == "Cell" {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0611".into(),
                    message: format!(
                        "cannot send non-Send `{}` through `Channel` ({})",
                        desc, context
                    ),
                    span,
                    notes: vec![
                        "`Cell[T]` uses non-atomic interior mutability and is `!Send`; send MVS value types, `AtomicInt`, `Mutex[T]`, or `Frozen[T]` instead".into(),
                    ],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            } else if kind == "ThreadLocal" && !self.fn_state.in_unsafe {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0810".into(),
                    message: format!(
                        "cannot send `@mem.thread_local` type `{}` through `Channel` ({})",
                        desc, context
                    ),
                    span,
                    notes: vec![
                        "types annotated `@mem.thread_local` cannot cross OS thread boundaries via `Channel[T]`".into(),
                    ],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            } else if kind == "RawPtr" && !self.fn_state.in_unsafe {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0810".into(),
                    message: format!(
                        "cannot send non-Send raw pointer `{}` through `Channel` outside `unsafe` ({})",
                        desc, context
                    ),
                    span,
                    notes: vec![
                        "MVS value types (`Int`/`Float`/`Text`/`Bytes`/`Record`/`List`/`Map`) and `AtomicInt`/`Mutex`/`Frozen` are `Send`; raw pointers require `unsafe`".into(),
                    ],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
        }
    }

    /// Verifies `D-80` `Pod` zero-RC / no-`Drop` safety on `impl Pod for Target`:
    /// fails closed with `E0505` if `Target` implements `Drop` or transitively contains
    /// any managed RC heap field, `Drop` field, closure, `dyn Trait`, or non-`Pod` type parameter.
    fn check_pod_impl_safety(&mut self, imp: &ImplDecl, tname: &str) {
        let mut visited = BTreeSet::new();
        if let Err(reason) = self.validate_pod_type(&imp.target_ty, &mut visited, 0) {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0505".into(),
                message: format!(
                    "type `{}` cannot implement `Pod`: {}",
                    tname, reason
                ),
                span: imp.span,
                notes: vec![
                    "`Pod` requires a fixed-layout, zero-RC, no-`Drop` value type (scalars, `Bool`, `Ptr`/`MutPtr`/`CVoid`, fixed arrays, and records/enums composed exclusively of `Pod` types)".into(),
                ],
                counterexample: BTreeMap::new(),
                counterexample_kind: None,
            });
        }
    }

    fn validate_pod_type(
        &self,
        ty: &TypeExpr,
        visited: &mut BTreeSet<String>,
        depth: usize,
    ) -> Result<(), String> {
        if depth > 12 {
            return Err("recursive type nesting exceeds POD verification depth".into());
        }
        let base = self.resolve_repr_type(ty);
        match &base {
            TypeExpr::Named { name, args, .. } => {
                if matches!(
                    name.as_str(),
                    "Unit"
                        | "Bool"
                        | "Int"
                        | "Int8"
                        | "Int16"
                        | "Int32"
                        | "Int64"
                        | "ISize"
                        | "UInt8"
                        | "UInt16"
                        | "UInt32"
                        | "UInt64"
                        | "USize"
                        | "Byte"
                        | "Char"
                        | "CChar"
                        | "CSChar"
                        | "CUChar"
                        | "CShort"
                        | "CUShort"
                        | "CInt"
                        | "CUInt"
                        | "CLong"
                        | "CULong"
                        | "CLongLong"
                        | "CULongLong"
                        | "CSize"
                        | "CSSize"
                        | "CVoid"
                        | "CStr"
                        | "CPtr"
                        | "CCharPtr"
                        | "RawPtr"
                        | "Float"
                        | "Float16"
                        | "BFloat16"
                        | "Float32"
                        | "Float64"
                        | "Ptr"
                        | "MutPtr"
                        | "Float16x8"
                        | "Float32x4"
                        | "Float32x8"
                        | "Float64x4"
                        | "Int32x4"
                        | "Int64x4"
                        | "UInt8x16"
                ) {
                    return Ok(());
                }
                if matches!(
                    name.as_str(),
                    "Text"
                        | "Bytes"
                        | "List"
                        | "Map"
                        | "Set"
                        | "OrderedMap"
                        | "OrderedSet"
                        | "Deque"
                        | "Channel"
                        | "Mutex"
                        | "Weak"
                        | "AtomicInt"
                        | "GhostSeq"
                        | "GhostMap"
                        | "GhostSet"
                        | "GhostMultiset"
                ) {
                    return Err(format!("contains non-POD managed/RC type `{}`", name));
                }
                if self.fn_state.cur_type_params.contains(name) {
                    if self.type_implements(&base, "Pod") {
                        return Ok(());
                    }
                    return Err(format!(
                        "generic type parameter `{}` does not carry a `Pod` bound",
                        name
                    ));
                }
                if self.type_implements(&base, "Drop") {
                    return Err(format!("type `{}` implements `Drop`", name));
                }
                if self.defs.bitfields.contains_key(name) {
                    return Ok(());
                }
                if !visited.insert(name.clone()) {
                    return Err(format!("recursive type `{}` has non-fixed layout", name));
                }
                if let Some(rec) = self.defs.records.get(name).cloned() {
                    let mut subst = BTreeMap::new();
                    for (tp, ta) in rec.type_params.iter().zip(args.iter()) {
                        subst.insert(tp.clone(), ta.clone());
                    }
                    for fl in &rec.fields {
                        let fty = if subst.is_empty() {
                            fl.ty.clone()
                        } else {
                            subst_type_expr(&fl.ty, &subst)
                        };
                        if let Err(reason) = self.validate_pod_type(&fty, visited, depth + 1) {
                            visited.remove(name);
                            return Err(format!("field `{}.{}` {}", name, fl.name, reason));
                        }
                    }
                    visited.remove(name);
                    return Ok(());
                }
                if let Some(en) = self.defs.enums.get(name).cloned() {
                    let mut subst = BTreeMap::new();
                    for (tp, ta) in en.type_params.iter().zip(args.iter()) {
                        subst.insert(tp.clone(), ta.clone());
                    }
                    for v in &en.variants {
                        for pt in &v.fields {
                            let fty = if subst.is_empty() {
                                pt.ty.clone()
                            } else {
                                subst_type_expr(&pt.ty, &subst)
                            };
                            if let Err(reason) = self.validate_pod_type(&fty, visited, depth + 1) {
                                visited.remove(name);
                                return Err(format!("variant `{}.{}` {}", name, v.name, reason));
                            }
                        }
                    }
                    visited.remove(name);
                    return Ok(());
                }
                if let Some(un) = self.defs.unions.get(name).cloned() {
                    for fl in &un.fields {
                        if let Err(reason) = self.validate_pod_type(&fl.ty, visited, depth + 1) {
                            visited.remove(name);
                            return Err(format!("union field `{}.{}` {}", name, fl.name, reason));
                        }
                    }
                    visited.remove(name);
                    return Ok(());
                }
                visited.remove(name);
                Err(format!("unsupported non-POD type `{}`", name))
            }
            TypeExpr::Array { elem, .. } => self.validate_pod_type(elem, visited, depth + 1),
            TypeExpr::Tuple(elems, _) => {
                for e in elems {
                    self.validate_pod_type(e, visited, depth + 1)?;
                }
                Ok(())
            }
            TypeExpr::Fn { .. } => Err("contains function/closure type".into()),
            TypeExpr::Dyn { interface, .. } => {
                Err(format!("contains dynamic trait object `dyn {}`", interface))
            }
        }
    }

    pub(super) fn is_pod_stack_type(&self, ty: &TypeExpr, depth: usize) -> bool {
        if depth > 12 {
            return false;
        }
        if self.defs.layout.niche_option_spec(ty).is_some() {
            return true;
        }
        match self.resolve_repr_type(ty) {
            TypeExpr::Named { name, args, .. } => {
                if matches!(
                    name.as_str(),
                    "Unit"
                        | "Bool"
                        | "Int"
                        | "Int8"
                        | "Int16"
                        | "Int32"
                        | "Int64"
                        | "UInt8"
                        | "UInt16"
                        | "UInt32"
                        | "UInt64"
                        | "Byte"
                        | "ISize"
                        | "USize"
                        | "CInt"
                        | "CUInt"
                        | "CChar"
                        | "CSize"
                        | "Float"
                        | "Float16"
                        | "BFloat16"
                        | "Float32"
                        | "Float64"
                        | "Ptr"
                        | "MutPtr"
                        | "CStr"
                        | "Float16x8"
                        | "Float32x4"
                        | "Float32x8"
                        | "Float64x4"
                        | "Int32x4"
                        | "Int64x4"
                        | "UInt8x16"
                ) {
                    return true;
                }
                if args.is_empty()
                    && let Some(en) = self.defs.enums.get(&name)
                    && taut_syntax::layout::enum_repr_int_scalar(en).is_some()
                {
                    return true;
                }
                if args.is_empty()
                    && let Some(rec) = self.defs.records.get(&name)
                    && taut_syntax::is_c_layout_attrs(&rec.attrs)
                {
                    return rec
                        .fields
                        .iter()
                        .all(|f| self.is_pod_stack_type(&f.ty, depth + 1));
                }
                false
            }
            TypeExpr::Array { elem, .. } => self.is_pod_stack_type(&elem, depth + 1),
            _ => false,
        }
    }

    /// Returns `true` if `ty` may hold Perceus reference-counted heap storage that can trigger
    /// copy-on-write cloning under `@mem.no_cow` (fail-closed: unbound generic parameters and
    /// unknown types conservatively return `true`). Raw pointers (`Ptr`/`MutPtr`), scalars,
    /// bitfields, and value records whose fields are all non-RC (such as `Span[T]`/`MutSpan[T]`)
    /// return `false`.
    pub(super) fn type_is_rc_for_no_cow(&self, ty: &TypeExpr, depth: usize) -> bool {
        if depth > 12 {
            return true;
        }
        if self.defs.layout.niche_option_spec(ty).is_some() {
            return false;
        }
        match self.resolve_repr_type(ty) {
            TypeExpr::Named { name, args, .. } => {
                if matches!(
                    name.as_str(),
                    "Unit"
                        | "Bool"
                        | "Int"
                        | "Int8"
                        | "Int16"
                        | "Int32"
                        | "Int64"
                        | "ISize"
                        | "UInt8"
                        | "UInt16"
                        | "UInt32"
                        | "UInt64"
                        | "USize"
                        | "Byte"
                        | "Char"
                        | "CChar"
                        | "CShort"
                        | "CUShort"
                        | "CInt"
                        | "CUInt"
                        | "CLong"
                        | "CULong"
                        | "CSize"
                        | "Float"
                        | "Float16"
                        | "BFloat16"
                        | "Float32"
                        | "Float64"
                        | "Ptr"
                        | "MutPtr"
                        | "CStr"
                        | "AtomicInt"
                        | "Float16x8"
                        | "Float32x4"
                        | "Float32x8"
                        | "Float64x4"
                        | "Int32x4"
                        | "Int64x4"
                        | "UInt8x16"
                        | "GhostSeq"
                        | "GhostMap"
                        | "GhostSet"
                        | "GhostMultiset"
                ) {
                    return false;
                }
                if matches!(
                    name.as_str(),
                    "List"
                        | "Bytes"
                        | "Text"
                        | "Map"
                        | "Set"
                        | "OrderedMap"
                        | "OrderedSet"
                        | "Deque"
                        | "Channel"
                        | "Mutex"
                ) {
                    return true;
                }
                if self.defs.bitfields.contains_key(&name) {
                    return false;
                }
                if let Some(rec) = self.defs.records.get(&name) {
                    let mut subst: BTreeMap<String, TypeExpr> = BTreeMap::new();
                    for (tp, ta) in rec.type_params.iter().zip(args.iter()) {
                        subst.insert(tp.clone(), ta.clone());
                    }
                    return rec.fields.iter().any(|fl| {
                        let fty = if subst.is_empty() {
                            fl.ty.clone()
                        } else {
                            subst_type_expr(&fl.ty, &subst)
                        };
                        self.type_is_rc_for_no_cow(&fty, depth + 1)
                    });
                }
                if let Some(en) = self.defs.enums.get(&name) {
                    let mut subst: BTreeMap<String, TypeExpr> = BTreeMap::new();
                    for (tp, ta) in en.type_params.iter().zip(args.iter()) {
                        subst.insert(tp.clone(), ta.clone());
                    }
                    return en.variants.iter().any(|v| {
                        v.fields.iter().any(|pt| {
                            let fty = if subst.is_empty() {
                                pt.ty.clone()
                            } else {
                                subst_type_expr(&pt.ty, &subst)
                            };
                            self.type_is_rc_for_no_cow(&fty, depth + 1)
                        })
                    });
                }
                true
            }
            TypeExpr::Array { elem, .. } => self.type_is_rc_for_no_cow(&elem, depth + 1),
            TypeExpr::Tuple(elems, _) => elems
                .iter()
                .any(|e| self.type_is_rc_for_no_cow(e, depth + 1)),
            _ => true,
        }
    }

    pub(super) fn type_contains_raw_ptr(&self, ty: &TypeExpr, depth: usize) -> bool {
        if depth > 12 {
            return false;
        }
        match self.resolve_base_type(ty) {
            TypeExpr::Named { name, args, .. } => {
                if name == "Ptr" || name == "MutPtr" {
                    return true;
                }
                if args.iter().any(|a| self.type_contains_raw_ptr(a, depth + 1)) {
                    return true;
                }
                if let Some(rec) = self.defs.records.get(&name) {
                    if rec
                        .fields
                        .iter()
                        .any(|f| self.type_contains_raw_ptr(&f.ty, depth + 1))
                    {
                        return true;
                    }
                }
                if let Some(en) = self.defs.enums.get(&name) {
                    if en.variants.iter().any(|v| {
                        v.fields
                            .iter()
                            .any(|pt| self.type_contains_raw_ptr(&pt.ty, depth + 1))
                    }) {
                        return true;
                    }
                }
                false
            }
            TypeExpr::Tuple(es, _) => es.iter().any(|e| self.type_contains_raw_ptr(e, depth + 1)),
            TypeExpr::Array { elem, .. } => self.type_contains_raw_ptr(&elem, depth + 1),
            TypeExpr::Fn { params, ret, .. } => {
                params.iter().any(|p| self.type_contains_raw_ptr(p, depth + 1))
                    || ret
                        .as_deref()
                        .is_some_and(|r| self.type_contains_raw_ptr(r, depth + 1))
            }
            _ => false,
        }
    }

    pub(super) fn check_ffi_slice_no_ptr_escape(
        &mut self,
        api_name: &str,
        cb_arg: &Expr,
        call_ret_ty: &TypeExpr,
        var_types: &BTreeMap<String, TypeExpr>,
        call_span: Span,
    ) {
        if self.type_contains_raw_ptr(call_ret_ty, 0) {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0808".into(),
                message: format!(
                    "raw FFI slice pointer cannot escape lexical scope of `std.ffi.{}` via return type `{}`",
                    api_name,
                    call_ret_ty.display_name()
                ),
                span: call_span,
                notes: vec![
                    "consume the slice pointer inside the callback and return a safe MVS value (`Int`, `Bool`, `Bytes`, `Text`, `Result`, ...)".into(),
                ],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
        }
        if let ExprKind::Lambda {
            params: lps,
            body: lbody,
            ..
        } = &cb_arg.kind
        {
            let mut mut_bound: BTreeSet<String> = lps.iter().map(|p| p.name.clone()).collect();
            let mut mutated_outer = BTreeSet::new();
            collect_mutated_captured_idents_expr(lbody, &mut mut_bound, &mut mutated_outer);
            for cap in mutated_outer {
                if let Some(cty) = var_types.get(&cap)
                    && self.type_contains_raw_ptr(cty, 0)
                {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0808".into(),
                        message: format!(
                            "raw FFI slice pointer cannot escape lexical scope of `std.ffi.{}` via captured variable `{}` (`{}`)",
                            api_name,
                            cap,
                            cty.display_name()
                        ),
                        span: cb_arg.span,
                        notes: vec![
                            "do not store a scoped slice pointer into an outer `Ptr`/`MutPtr` variable; complete FFI operations inside the callback".into(),
                        ],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }
            }
        }
    }

    pub(super) fn is_gpu_pod_type(&self, ty: &TypeExpr, depth: usize) -> bool {
        if depth > 16 {
            return false;
        }
        let base = self.resolve_repr_type(ty);
        match base {
            TypeExpr::Named { name, args, .. } => {
                if let Some(sk) = ScalarKind::from_name(&name) {
                    return sk.is_int() || sk.is_float();
                }
                if name == "SimdVec" {
                    return true;
                }
                if name == "Array" && args.len() == 2 {
                    return self.is_gpu_pod_type(&args[0], depth + 1);
                }
                if let Some(sub) = self.defs.records.get(&name) {
                    return taut_syntax::has_gpu_struct(&sub.attrs)
                        || taut_syntax::has_repr_c(&sub.attrs);
                }
                false
            }
            TypeExpr::Array { elem, .. } => self.is_gpu_pod_type(&elem, depth + 1),
            _ => false,
        }
    }

    pub(super) fn check_gpu_struct_decl(&mut self, rec: &RecordDecl) {
        let Some(mode) = taut_syntax::gpu_struct_mode(&rec.attrs) else {
            return;
        };
        if !matches!(mode.as_str(), "std140" | "std430" | "metal") {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0830".into(),
                message: format!(
                    "`@gpu.struct` on `{}` has unsupported layout mode `{}` (expected `std140`, `std430`, or `metal`)",
                    rec.name, mode
                ),
                span: rec.span,
                notes: vec![],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
            return;
        }
        let mut bad = false;
        for f in &rec.fields {
            if !self.is_gpu_pod_type(&f.ty, 0) {
                bad = true;
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0830".into(),
                    message: format!(
                        "`@gpu.struct` record `{}` field `{}` has non-POD / heap-managed type `{}`",
                        rec.name,
                        f.name,
                        f.ty.display_name()
                    ),
                    span: f.span,
                    notes: vec![
                        "GPU structs must contain only POD scalar, fixed array, SimdVec, or nested `@gpu.struct` fields (zero RC pointers)".into(),
                    ],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
        }
        if !bad {
            let mut eng = LayoutEngine::default();
            for (k, r) in self.defs.records.iter() {
                eng.records.insert(k.clone(), r.clone());
            }
            for (k, ta) in self.defs.type_aliases.iter() {
                eng.aliases.insert(k.clone(), ta.base.clone());
            }
            if let Some(lay) = eng.struct_layout(&rec.name) {
                if mode == "std140" && lay.size % 16 != 0 {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0830".into(),
                        message: format!(
                            "`@gpu.struct(\"std140\")` record `{}` size {}B is not 16-byte aligned",
                            rec.name, lay.size
                        ),
                        span: rec.span,
                        notes: vec!["add padding fields or switch to `@gpu.struct(\"std430\")`".into()],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                } else {
                    self.push_proof_for_fn(
                        rec.name.clone(),
                        ObligationKind::Safety,
                        ObligationCategory::OtherSafety,
                        ProofTier::L0Fast,
                        rec.span,
                        format!(
                            "@gpu.struct({}) POD & layout proof for `{}` ({}B, align {}B)",
                            mode, rec.name, lay.size, lay.align
                        ),
                    );
                }
            }
        }
    }

    pub(super) fn check_record_bitfields(&mut self, rec: &RecordDecl) {
        let mut bf_count = 0usize;
        for f in &rec.fields {
            let Some(bw) = f.bit_width else {
                continue;
            };
            bf_count += 1;
            let base = self.resolve_base_type(&f.ty);
            if matches!(&base, TypeExpr::Named { name, .. } if name == "Bool") {
                if bw != 1 {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0610".into(),
                        message: format!(
                            "bitfield `{}.{}` of type `Bool` must have width `: 1` (got `: {}`)",
                            rec.name, f.name, bw
                        ),
                        span: f.span,
                        notes: vec![],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }
                continue;
            }
            let max_bits = match &base {
                TypeExpr::Named { name, .. } => {
                    if name == "Int" {
                        Some(64u32)
                    } else {
                        ScalarKind::from_name(name)
                            .filter(|k| k.is_int())
                            .map(|k| k.bit_width())
                    }
                }
                _ => None,
            };
            let Some(type_bits) = max_bits else {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0610".into(),
                    message: format!(
                        "bitfield `{}.{}` type `{}` must be `Bool` or an integer type",
                        rec.name,
                        f.name,
                        f.ty.display_name()
                    ),
                    span: f.span,
                    notes: vec![],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
                continue;
            };
            if bw == 0 || bw > type_bits {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0610".into(),
                    message: format!(
                        "bitfield `{}.{}` width `: {}` must be in 1..={} for type `{}`",
                        rec.name,
                        f.name,
                        bw,
                        type_bits,
                        f.ty.display_name()
                    ),
                    span: f.span,
                    notes: vec![],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
        }
        if bf_count > 0 {
            if let Some(plan) = self.defs.layout.mixed_bitfield_plan(&rec.name) {
                self.push_proof_for_fn(
                    rec.name.clone(),
                    ObligationKind::Safety,
                    ObligationCategory::OtherSafety,
                    ProofTier::L0Fast,
                    rec.span,
                    format!(
                        "mixed bitfield layout for `{}` ({} bitfields packed into {} storage unit(s))",
                        rec.name,
                        plan.slots.len(),
                        plan.words.len()
                    ),
                );
            }
        }
    }

    pub(super) fn check_bitfield_decl(&mut self, bf: &BitfieldDecl) {
        let backing = self.resolve_base_type(&bf.backing_ty);
        let sk = match &backing {
            TypeExpr::Named { name, .. } => ScalarKind::from_name(name),
            _ => None,
        };
        let Some(sk) = sk.filter(|k| k.is_unsigned()) else {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0610".into(),
                message: format!(
                    "bitfield `{}` backing type `{}` must be an unsigned integer (UInt8/UInt16/UInt32/UInt64)",
                    bf.name,
                    bf.backing_ty.display_name()
                ),
                span: bf.span,
                notes: vec![],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
            return;
        };
        for f in &bf.fields {
            if let Some(fty) = &f.ty {
                let base = self.resolve_base_type(fty);
                if matches!(&base, TypeExpr::Named { name, .. } if name == "Bool") {
                    if f.bits != 1 {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0610".into(),
                            message: format!(
                                "bitfield `{}.{}` of type `Bool` must have width `: 1` (got `: {}`)",
                                bf.name, f.name, f.bits
                            ),
                            span: f.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    }
                } else {
                    let type_bits = match &base {
                        TypeExpr::Named { name, .. } => {
                            if name == "Int" {
                                Some(64u32)
                            } else {
                                ScalarKind::from_name(name)
                                    .filter(|k| k.is_int())
                                    .map(|k| k.bit_width())
                            }
                        }
                        _ => None,
                    };
                    match type_bits {
                        None => {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0610".into(),
                                message: format!(
                                    "bitfield `{}.{}` type `{}` must be `Bool` or an integer type",
                                    bf.name,
                                    f.name,
                                    fty.display_name()
                                ),
                                span: f.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                        Some(tb) if f.bits == 0 || f.bits > tb => {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0610".into(),
                                message: format!(
                                    "bitfield `{}.{}` width `: {}` must be in 1..={} for type `{}`",
                                    bf.name,
                                    f.name,
                                    f.bits,
                                    tb,
                                    fty.display_name()
                                ),
                                span: f.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                        _ => {}
                    }
                }
            }
        }
        let total_bits: u32 = bf.fields.iter().map(|f| f.bits).sum();
        if total_bits > sk.bit_width() {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0610".into(),
                message: format!(
                    "bitfield `{}` uses {} bits, exceeding backing `{}` ({} bits)",
                    bf.name,
                    total_bits,
                    bf.backing_ty.display_name(),
                    sk.bit_width()
                ),
                span: bf.span,
                notes: vec![],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
        } else {
            self.push_proof_for_fn(
                bf.name.clone(),
                ObligationKind::Safety,
                ObligationCategory::OtherSafety,
                ProofTier::L0Fast,
                bf.span,
                format!(
                    "bitfield `{}` ({} / {} bits) fits in `{}`",
                    bf.name,
                    total_bits,
                    sk.bit_width(),
                    bf.backing_ty.display_name()
                ),
            );
        }
    }

    pub(super) fn check_const_decl(&mut self, c: &ConstDecl) {
        let prev_fid = self.fn_state.cur_file_id;
        if c.span.file_id != 0 {
            self.fn_state.cur_file_id = c.span.file_id;
        }
        if c.is_mutable_static() {
            self.check_mutable_static_decl(c);
        }
        if let Some(embed_attr) = c.attrs.iter().find(|a| a.name == "embed")
            && matches!(&c.value.kind, ExprKind::Ident(s) if s == "__taut_unresolved_embed")
        {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0872".into(),
                message: format!(
                    "`@embed` on const `{}` requires package-loader resolution from a file-backed `.taut` source",
                    c.name
                ),
                span: embed_attr.span,
                notes: vec![
                    "load the program through `taut_pkg::load_program_with_imports` (or `taut check` / `taut run` / `taut build`) so sandboxed `@embed` assets are resolved".into(),
                ],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
            self.fn_state.cur_file_id = prev_fid;
            return;
        }
        self.check_distinct_const_value(&c.value);
        self.check_const_field_visibility(&c.value);
        // DEF-180: Record `wrapping_arith_nodes` for any `wrapping { ... }` subexpressions in
        // `const` RHS so callers inlining the constant preserve wrapping cast/arithmetic proofs.
        Self::collect_wrapping_nodes_in_expr(&c.value, false, &mut self.acc.hir.wrapping_arith_nodes);
        let vt = BTreeMap::new();
        let empty_env = L0Env::default();
        let empty_vars = BTreeSet::new();
        self.apply_expected_type_to_dot_variants(&c.value, Some(&c.ty), &empty_env, &empty_vars, &[], &vt);
        let actual = self.infer_expr_type_expected(&c.value, Some(&c.ty), &vt);
        self.record_hir_expr_type(&c.value, &actual);
        if !self.is_reported_dot_variant_expr(&c.value) && !self.types_compatible(&c.ty, &actual) {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0205".into(),
                message: format!(
                    "const `{}` expects `{}`, found `{}`",
                    c.name,
                    c.ty.display_name(),
                    actual.display_name()
                ),
                span: c.span,
                notes: vec![],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
        }
        self.flush_unresolved_dot_variants();
        self.fn_state.cur_file_id = prev_fid;
    }

    /// Recursively records `NodeId`s of casts/arithmetic ops inside `wrapping { ... }` blocks
    /// within a `const` RHS into `wrapping_arith_nodes` (`DEF-180`).
    fn collect_wrapping_nodes_in_expr(
        expr: &Expr,
        in_wrapping: bool,
        out: &mut BTreeSet<NodeId>,
    ) {
        struct WrappingCollector<'a> {
            in_wrapping: bool,
            out: &'a mut BTreeSet<NodeId>,
        }
        impl<'ast> AstVisitor<'ast> for WrappingCollector<'_> {
            fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
            fn visit_pattern(&mut self, _: &'ast Pattern) {}
            fn visit_stmt(&mut self, stmt: &'ast Stmt) {
                match stmt {
                    Stmt::Assign { id, target, value, .. } => {
                        if self.in_wrapping && id.is_valid() {
                            self.out.insert(*id);
                        }
                        self.visit_expr(target);
                        self.visit_expr(value);
                    }
                    Stmt::Assert { cond, .. } => self.visit_expr(cond),
                    Stmt::While { cond, body, .. } => {
                        self.visit_expr(cond);
                        self.visit_block(body);
                    }
                    Stmt::For { iter, step, body, .. } => {
                        self.visit_expr(iter);
                        if let Some(st) = step {
                            self.visit_expr(st);
                        }
                        self.visit_block(body);
                    }
                    Stmt::Ghost { .. } => {}
                    _ => walk_stmt(self, stmt),
                }
            }
            fn visit_expr(&mut self, expr: &'ast Expr) {
                if self.in_wrapping
                    && expr.id.is_valid()
                    && matches!(
                        expr.kind,
                        ExprKind::Cast { .. } | ExprKind::Binary { .. } | ExprKind::Unary { .. }
                    )
                {
                    self.out.insert(expr.id);
                }
                match &expr.kind {
                    ExprKind::Wrapping(blk) => {
                        let prev = self.in_wrapping;
                        self.in_wrapping = true;
                        self.visit_block(blk);
                        self.in_wrapping = prev;
                    }
                    ExprKind::Lambda { .. }
                    | ExprKind::QuoteExpr(_)
                    | ExprKind::QuoteItems(_)
                    | ExprKind::QuoteMatchArms(_) => {}
                    _ => walk_expr(self, expr),
                }
            }
        }
        WrappingCollector { in_wrapping, out }.visit_expr(expr);
    }


    pub(super) fn check_type_bounds(&mut self, ty: &TypeExpr, span: Span) {
        match ty {
            TypeExpr::Named { name, args, span: ty_span, .. } => {
                if !self.fn_state.cur_type_params.contains(name) {
                    if let Some(def_fid) = self.lookup_type_def_file_id(name) {
                        let eff_span = if ty_span.file_id != 0 || ty_span.start != 0 || ty_span.end != 0 {
                            *ty_span
                        } else {
                            span
                        };
                        self.check_symbol_visible(name, def_fid, eff_span);
                    }
                }
                if let Some(rec) = self.defs.records.get(name).cloned() {
                    let mut rec_subst = BTreeMap::new();
                    for (tp, ta) in rec.type_params.iter().zip(args.iter()) {
                        rec_subst.insert(tp.clone(), ta.clone());
                        let ta_name = ta.display_name();
                        if ta_name != "Any"
                            && !self.fn_state.cur_type_params.contains(&ta_name)
                            && !ta_name
                                .chars()
                                .next()
                                .is_some_and(|c| c.is_ascii_digit() || c == '-')
                        {
                            if let Some(bounds) = rec.type_param_bounds.get(tp) {
                                for b in bounds {
                                    if Self::is_const_param_kind_name(b) {
                                        continue;
                                    }
                                    if !self.type_implements(ta, b) {
                                        self.acc.diagnostics.push(Diagnostic {
                                            code: "E0505".into(),
                                            message: format!(
                                                "type `{}` does not satisfy trait bound `{}` for type parameter `{}` of `{}`",
                                                ta_name,
                                                b,
                                                tp,
                                                name
                                            ),
                                            span,
                                            notes: vec![format!("add `impl {} for {} {{ ... }}`", b, ta_name)],
                                            counterexample: BTreeMap::new(), counterexample_kind: None,
                                        });
                                    } else {
                                        self.acc.generic_bound_uses.push((
                                            b.clone(),
                                            type_head_name(ta),
                                            span,
                                        ));
                                    }
                                }
                            }
                        }
                    }
                    if !rec.type_param_where.is_empty() {
                        self.check_type_param_where_clauses(
                            name,
                            &rec.type_params,
                            &rec.type_param_where,
                            &rec_subst,
                            span,
                        );
                    }
                }
                if let Some(en) = self.defs.enums.get(name).cloned() {
                    let mut en_subst = BTreeMap::new();
                    for (tp, ta) in en.type_params.iter().zip(args.iter()) {
                        en_subst.insert(tp.clone(), ta.clone());
                        let ta_name = ta.display_name();
                        if ta_name != "Any"
                            && !self.fn_state.cur_type_params.contains(&ta_name)
                            && !ta_name
                                .chars()
                                .next()
                                .is_some_and(|c| c.is_ascii_digit() || c == '-')
                        {
                            if let Some(bounds) = en.type_param_bounds.get(tp) {
                                for b in bounds {
                                    if Self::is_const_param_kind_name(b) {
                                        continue;
                                    }
                                    if !self.type_implements(ta, b) {
                                        self.acc.diagnostics.push(Diagnostic {
                                            code: "E0505".into(),
                                            message: format!(
                                                "type `{}` does not satisfy trait bound `{}` for type parameter `{}` of `{}`",
                                                ta_name,
                                                b,
                                                tp,
                                                name
                                            ),
                                            span,
                                            notes: vec![format!("add `impl {} for {} {{ ... }}`", b, ta_name)],
                                            counterexample: BTreeMap::new(), counterexample_kind: None,
                                        });
                                    } else {
                                        self.acc.generic_bound_uses.push((
                                            b.clone(),
                                            type_head_name(ta),
                                            span,
                                        ));
                                    }
                                }
                            }
                        }
                    }
                    if !en.type_param_where.is_empty() {
                        self.check_type_param_where_clauses(
                            name,
                            &en.type_params,
                            &en.type_param_where,
                            &en_subst,
                            span,
                        );
                    }
                }
                if let Some(alias) = self.defs.type_aliases.get(name).cloned() {
                    if !alias.type_params.is_empty()
                        && (!alias.type_param_bounds.is_empty() || !alias.type_param_where.is_empty())
                    {
                        let (bindings, _) = resolve_type_args(
                            &alias.type_params,
                            &alias.type_param_defaults,
                            alias.variadic_param.as_deref(),
                            args,
                        );
                        for tp in &alias.type_params {
                            if let Some(ta) = bindings.get(tp) {
                                let ta_name = ta.display_name();
                                if ta_name != "Any"
                                    && !self.fn_state.cur_type_params.contains(&ta_name)
                                    && !ta_name
                                        .chars()
                                        .next()
                                        .is_some_and(|c| c.is_ascii_digit() || c == '-')
                                {
                                    if let Some(bounds) = alias.type_param_bounds.get(tp) {
                                        for b in bounds {
                                            if Self::is_const_param_kind_name(b) {
                                                continue;
                                            }
                                            if !self.type_implements(ta, b) {
                                                self.acc.diagnostics.push(Diagnostic {
                                                    code: "E0505".into(),
                                                    message: format!(
                                                        "type `{}` does not satisfy trait bound `{}` for type parameter `{}` of `{}`",
                                                        ta_name,
                                                        b,
                                                        tp,
                                                        name
                                                    ),
                                                    span,
                                                    notes: vec![format!(
                                                        "add `impl {} for {} {{ ... }}`",
                                                        b,
                                                        ta_name
                                                    )],
                                                    counterexample: BTreeMap::new(), counterexample_kind: None,
                                                });
                                            } else {
                                                self.acc.generic_bound_uses.push((
                                                    b.clone(),
                                                    type_head_name(ta),
                                                    span,
                                                ));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        if !alias.type_param_where.is_empty() {
                            self.check_type_param_where_clauses(
                                name,
                                &alias.type_params,
                                &alias.type_param_where,
                                &bindings,
                                span,
                            );
                        }
                    }
                }
                for a in args {
                    self.check_type_bounds(a, span);
                }
            }
            TypeExpr::Tuple(es, _) => {
                for e in es {
                    self.check_type_bounds(e, span);
                }
            }
            TypeExpr::Fn { params, ret, .. } => {
                for p in params {
                    self.check_type_bounds(p, span);
                }
                if let Some(r) = ret {
                    self.check_type_bounds(r, span);
                }
            }
            TypeExpr::Dyn { interface, args, span: ty_span } => {
                if let Some(def_fid) = self.lookup_type_def_file_id(interface) {
                    let eff_span = if ty_span.file_id != 0 || ty_span.start != 0 || ty_span.end != 0 {
                        *ty_span
                    } else {
                        span
                    };
                    self.check_symbol_visible(interface, def_fid, eff_span);
                }
                for a in args {
                    self.check_type_bounds(a, span);
                }
            }
            TypeExpr::Array { elem, .. } => {
                self.check_type_bounds(elem, span);
            }
        }
    }

    pub(super) fn is_known_type_name(&self, name: &str) -> bool {
        self.defs.records.contains_key(name)
            || self.defs.enums.contains_key(name)
            || self.defs.bitfields.contains_key(name)
            || self.defs.unions.contains_key(name)
            || self.defs.type_aliases.contains_key(name)
            || self.fn_state.cur_type_params.contains(name)
            || crate::resolve::is_builtin_type_name(name)
    }

    pub(super) fn check_impl(&mut self, imp: &ImplDecl) {
        let prev_file_id = self.fn_state.cur_file_id;
        let prev_ssa_counter = self.fn_state.ssa_counter;
        self.fn_state.ssa_counter = 0;
        if imp.span.file_id != 0 {
            self.fn_state.cur_file_id = imp.span.file_id;
        }
        let tname = type_head_name(&imp.target_ty);
        let prev_tp = self.fn_state.cur_type_params.clone();
        let prev_bounds = self.fn_state.cur_type_param_bounds.clone();
        let prev_allow = self.fn_state.cur_allow_redundant_check;
        let prev_deny_wildcard = self.fn_state.cur_deny_wildcard_match;
        if super::redundant_check::has_allow_redundant_check(&imp.attrs) {
            self.fn_state.cur_allow_redundant_check = true;
        }
        if Self::has_deny_wildcard_match(&imp.attrs) {
            self.fn_state.cur_deny_wildcard_match = true;
        }
        for tp in &imp.type_params {
            self.fn_state.cur_type_params.insert(tp.clone());
        }
        for (k, v) in &imp.type_param_bounds {
            self.fn_state.cur_type_param_bounds.insert(k.clone(), v.clone());
        }
        self.check_type_bounds(&imp.target_ty, imp.span);
        if let Some(iface_ty) = &imp.interface {
            self.check_type_bounds(iface_ty, imp.span);
        }

        if let Some(iface_ty) = &imp.interface {
            let iname = type_head_name(iface_ty);
            let Some(idecl) = self.defs.interfaces.get(&iname).cloned() else {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0500".into(),
                    message: format!("unknown trait `{}` in `impl {} for {}`", iname, iname, tname),
                    span: imp.span,
                    notes: vec![],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
                self.fn_state.cur_type_params = prev_tp;
                self.fn_state.cur_type_param_bounds = prev_bounds;
                self.fn_state.cur_allow_redundant_check = prev_allow;
                self.fn_state.cur_deny_wildcard_match = prev_deny_wildcard;
                self.fn_state.cur_file_id = prev_file_id;
        self.fn_state.ssa_counter = prev_ssa_counter;
                return;
            };

            let provided_map: BTreeMap<String, FnDecl> = imp
                .methods
                .iter()
                .map(|m| (m.name.clone(), m.clone()))
                .collect();
            let bound_assocs: BTreeSet<&str> = imp
                .assoc_bindings
                .iter()
                .map(|(k, _)| k.as_str())
                .collect();
            for req_assoc in &idecl.assoc_types {
                if !bound_assocs.contains(req_assoc.as_str()) {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0501".into(),
                        message: format!(
                            "missing associated type `{}` in `impl {} for {}`",
                            req_assoc, iname, tname
                        ),
                        span: imp.span,
                        notes: vec![format!("add `type {} = ...` in `impl {} for {}`", req_assoc, iname, tname)],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }
            }

            // 0. Verify all supertraits declared by `interface Iface: Super1 + Super2` are implemented by Target!
            for sup in &idecl.supertraits {
                let sup_name = type_head_name(sup);
                if !self.type_implements(&imp.target_ty, &sup_name) {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0501".into(),
                        message: format!(
                            "type `{}` implements `{}` without required supertrait `{}`",
                            tname, iname, sup_name
                        ),
                        span: imp.span,
                        notes: vec![format!("implement `impl {} for {}` before `impl {} for {}`", sup_name, tname, iname, tname)],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }
            }

            // 0b. `Pod` Zero-RC / No-`Drop` static verification (`D-80`):
            // Reject any `impl Pod for T` when `T` implements `Drop` or transitively holds
            // managed RC heap storage (`Text`, `Bytes`, `List`, `Map`, closures, `dyn Trait`, etc.).
            if iname == "Pod"
                || self
                    .expand_supertraits(&[iname.clone()])
                    .iter()
                    .any(|b| b == "Pod")
            {
                self.check_pod_impl_safety(imp, &tname);
            }

            // Merge target's existing associated types (e.g. from supertrait `Index`) with this impl's bindings
            let mut eff_assoc_bindings = imp.assoc_bindings.clone();
            for ((at_ty, at_name), (_, at_val)) in self.defs.type_assoc_types.iter() {
                if at_ty == &tname && !eff_assoc_bindings.iter().any(|(k, _)| k == at_name) {
                    eff_assoc_bindings.push((at_name.clone(), at_val.clone()));
                }
            }
            let mut iface_tp_subst: BTreeMap<String, TypeExpr> = BTreeMap::new();
            if let TypeExpr::Named { args: iface_args, .. } = iface_ty {
                for (tp, ta) in idecl.type_params.iter().zip(iface_args.iter()) {
                    iface_tp_subst.insert(tp.clone(), ta.clone());
                }
            }

            // 1. Verify all required interface methods are implemented & conform to signature, effects, and Liskov contracts!
            let imp_pkg = self.defs.file_packages.get(imp.span.file_id as usize).copied().unwrap_or(0);
            let type_def_pkg = self
                .defs
                .records
                .get(&tname)
                .map(|r| self.defs.file_packages.get(r.span.file_id as usize).copied().unwrap_or(0))
                .or_else(|| {
                    self.defs.enums.get(&tname).map(|e| {
                        self.defs.file_packages.get(e.span.file_id as usize).copied().unwrap_or(0)
                    })
                })
                .or_else(|| {
                    self.defs.bitfields.get(&tname).map(|b| {
                        self.defs.file_packages.get(b.span.file_id as usize).copied().unwrap_or(0)
                    })
                })
                .or_else(|| {
                    self.defs.unions.get(&tname).map(|u| {
                        self.defs.file_packages.get(u.span.file_id as usize).copied().unwrap_or(0)
                    })
                })
                .or_else(|| {
                    self.defs.type_aliases.get(&tname).map(|a| {
                        self.defs.file_packages.get(a.span.file_id as usize).copied().unwrap_or(0)
                    })
                });
            let same_defining_pkg = type_def_pkg.is_none_or(|dp| dp == imp_pkg);
            for im in &idecl.methods {
                if im.is_verify_law() {
                    continue;
                }
                let mut expected =
                    iface_method_to_fn_decl_with_assoc(im, &imp.target_ty, &eff_assoc_bindings);
                if !iface_tp_subst.is_empty() {
                    for p in &mut expected.params {
                        p.ty = subst_type_expr(&p.ty, &iface_tp_subst);
                    }
                    if let Some(rt) = &mut expected.ret_ty {
                        *rt = subst_type_expr(rt, &iface_tp_subst);
                    }
                }
                let (impl_m_owned, is_aggregated): (FnDecl, bool) =
                    if let Some(explicit_m) = provided_map.get(&im.name) {
                        (explicit_m.clone(), false)
                    } else if same_defining_pkg
                        && let Some(cands) = self
                            .defs
                            .aggregated_inherent_bodies
                            .get(&(tname.clone(), im.name.clone()))
                    {
                        let pkg_cands: Vec<&FnDecl> = cands
                            .iter()
                            .filter(|c| {
                                self.defs
                                    .file_packages
                                    .get(c.span.file_id as usize)
                                    .copied()
                                    .unwrap_or(0)
                                    == imp_pkg
                            })
                            .collect();
                        if !pkg_cands.is_empty() {
                            let exp_sig = overload_sig_key(
                                &expected.params,
                                &expected.type_params,
                                &self.defs.type_aliases,
                            );
                            let picked = pkg_cands
                                .iter()
                                .copied()
                                .find(|c| {
                                    overload_sig_key(
                                        &c.params,
                                        &c.type_params,
                                        &self.defs.type_aliases,
                                    ) == exp_sig
                                })
                                .or_else(|| {
                                    pkg_cands
                                        .iter()
                                        .copied()
                                        .find(|c| c.params.len() == expected.params.len())
                                })
                                .unwrap_or(pkg_cands[0]);
                            (picked.clone(), true)
                        } else {
                            if im.default_body.is_none() {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0501".into(),
                                    message: format!(
                                        "missing method `{}` in `impl {} for {}`",
                                        im.name, iname, tname
                                    ),
                                    span: imp.span,
                                    notes: vec![format!("trait `{}` requires method `{}`", iname, im.name)],
                                    counterexample: BTreeMap::new(), counterexample_kind: None,
                                });
                            }
                            continue;
                        }
                    } else {
                        if im.default_body.is_none() {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0501".into(),
                                message: format!(
                                    "missing method `{}` in `impl {} for {}`",
                                    im.name, iname, tname
                                ),
                                span: imp.span,
                                notes: vec![format!("trait `{}` requires method `{}`", iname, im.name)],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                        continue;
                    };
                let impl_m = &impl_m_owned;
                let mut concrete_m =
                    subst_fn_with_assoc(impl_m, &imp.target_ty, &eff_assoc_bindings);

                // Signature compatibility: arity, `inout`, parameter types, return type
                if concrete_m.params.len() != expected.params.len() {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0502".into(),
                        message: format!(
                            "method `{}` in `impl {} for {}` expects {} parameter(s), found {}",
                            im.name,
                            iname,
                            tname,
                            expected.params.len(),
                            concrete_m.params.len()
                        ),
                        span: impl_m.span,
                        notes: vec![],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                } else {
                    for (ep, ap) in expected.params.iter().zip(concrete_m.params.iter()) {
                        if ep.is_inout != ap.is_inout {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0502".into(),
                                message: format!(
                                    "method `{}` in `impl {} for {}`: parameter `{}` `inout` mismatch with trait `{}`",
                                    im.name, iname, tname, ap.name, iname
                                ),
                                span: ap.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                        if !self.types_compatible(&ep.ty, &ap.ty) {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0502".into(),
                                message: format!(
                                    "method `{}` in `impl {} for {}`: parameter `{}` expects `{}`, found `{}`",
                                    im.name,
                                    iname,
                                    tname,
                                    ap.name,
                                    ep.ty.display_name(),
                                    ap.ty.display_name()
                                ),
                                span: ap.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                    }
                }
                match (&expected.ret_ty, &concrete_m.ret_ty) {
                    (Some(ert), Some(art)) if !self.types_compatible(ert, art) => {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0502".into(),
                            message: format!(
                                "method `{}` in `impl {} for {}`: return type expects `{}`, found `{}`",
                                im.name,
                                iname,
                                tname,
                                ert.display_name(),
                                art.display_name()
                            ),
                            span: impl_m.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    }
                    (Some(ert), None) => {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0502".into(),
                            message: format!(
                                "method `{}` in `impl {} for {}` must return `{}`",
                                im.name,
                                iname,
                                tname,
                                ert.display_name()
                            ),
                            span: impl_m.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    }
                    _ => {}
                }

                // Effect discipline: interface `pure` / `@mem.no_heap` / `async` MUST be honored!
                if expected.is_pure && !concrete_m.is_pure {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0503".into(),
                        message: format!(
                            "effect mismatch in `impl {} for {}`: trait method `{}` requires `pure`",
                            iname, tname, im.name
                        ),
                        span: impl_m.span,
                        notes: vec!["mark the implementation `pure fn`".into()],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }
                let iface_no_heap = expected.attrs.iter().any(|a| a.name == "mem.no_heap");
                let impl_no_heap = concrete_m.attrs.iter().any(|a| a.name == "mem.no_heap");
                if iface_no_heap && !impl_no_heap {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0503".into(),
                        message: format!(
                            "effect mismatch in `impl {} for {}`: trait method `{}` requires `@mem.no_heap`",
                            iname, tname, im.name
                        ),
                        span: impl_m.span,
                        notes: vec!["annotate the implementation with `@mem.no_heap`".into()],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }
                if expected.is_async != concrete_m.is_async {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0503".into(),
                        message: format!(
                            "effect mismatch in `impl {} for {}`: `async` modifier of `{}` does not match trait `{}`",
                            iname, tname, im.name, iname
                        ),
                        span: impl_m.span,
                        notes: vec![],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }

                // Liskov behavioural subtyping:
                //   1. Alpha-rename interface `requires`/`ensures` to `concrete_m`'s parameter names.
                //   2. Contravariant parameter refinements: `iface.param_ty <: impl.param_ty` (E0504).
                //   3. Covariant return refinements: `impl.ret_ty <: iface.ret_ty` (E0504).
                //   4. Contravariant preconditions: `iface.requires ==> impl.requires` (E0504).
                //   5. Covariant postconditions: impl body must prove `iface.ensures` (and own `ensures`)
                //      under ONLY `iface.requires` (never hiding behind an illegal strengthened `impl` precondition).
                self.check_liskov_method_contract(
                    &iname,
                    &tname,
                    im,
                    &expected,
                    &mut concrete_m,
                );
                concrete_m.name = format!("{}::{}::{}", tname, iname, im.name);
                let diag_before = self.acc.diagnostics.len();
                let mut resolved_drop_sym: Option<String> = None;
                if is_aggregated {
                    let span_key = (impl_m.span.file_id, impl_m.span.start, impl_m.span.end);
                    let lowered_sym = self
                        .defs
                        .method_lowered_syms
                        .get(&(tname.clone(), im.name.clone(), span_key))
                        .cloned()
                        .unwrap_or_else(|| {
                            taut_syntax::mangle_inherent_method_sym(
                                &tname,
                                &im.name,
                                false,
                                &concrete_m.params,
                                &concrete_m.type_params,
                                &self.defs.type_aliases,
                            )
                        });
                    resolved_drop_sym = Some(lowered_sym.clone());
                    self.acc.hir.trait_impl_method_targets.insert(
                        (tname.clone(), iface_ty.display_name(), im.name.clone()),
                        taut_syntax::ResolvedTraitImplMethod {
                            lowered_sym,
                            def_span: impl_m.span,
                            is_inherent: true,
                        },
                    );
                    let trait_adds_post = !expected.ensures.is_empty()
                        || expected
                            .ret_ty
                            .as_ref()
                            .is_some_and(|rt| self.resolve_alias_predicate(rt).is_some());
                    if trait_adds_post {
                        let saved_fid = self.fn_state.cur_file_id;
                        let warn_before = self.acc.warnings.len();
                        self.fn_state.cur_file_id = impl_m.span.file_id;
                        self.check_fn(&concrete_m);
                        self.acc.warnings.truncate(warn_before);
                        self.fn_state.cur_file_id = saved_fid;
                    }
                } else {
                    self.check_fn(&concrete_m);
                }
                if taut_syntax::is_drop_trait_name(&iname) && im.name == "drop" {
                    let mut combined_tps = Vec::new();
                    for tp in &imp.type_params {
                        if !combined_tps.contains(tp) {
                            combined_tps.push(tp.clone());
                        }
                    }
                    for tp in &impl_m.type_params {
                        if !combined_tps.contains(tp) {
                            combined_tps.push(tp.clone());
                        }
                    }
                    let drop_fn_name = resolved_drop_sym.unwrap_or_else(|| {
                        taut_syntax::mangle_interface_method_sym(&tname, iface_ty, &im.name)
                    });
                    let is_inout_self = concrete_m.params.first().is_some_and(|p| p.is_inout);
                    let is_enum = self.defs.enums.contains_key(&tname);
                    self.acc.hir.drop_impls.insert(
                        tname.clone(),
                        taut_syntax::ResolvedDropImpl {
                            target_type: tname.clone(),
                            type_params: combined_tps,
                            fn_name: drop_fn_name,
                            is_inout_self,
                            is_enum,
                            def_span: impl_m.span,
                        },
                    );
                }
                if self.acc.diagnostics.len() == diag_before {
                    let ob = format!(
                        "impl `{}` for `{}` satisfies `{}` contract (Liskov)",
                        iname, tname, im.name
                    );
                    let rule = taut_prove::proof_kernel::KernelRule::EqualSubst {
                        lhs: "Self".into(),
                        rhs: tname.clone(),
                        template: format!("Self::{}::{}", iname, im.name),
                        substituted: format!("{}::{}::{}", tname, iname, im.name),
                    };
                    if taut_prove::proof_kernel::verify_kernel_rule(&rule, None).is_ok() {
                        self.record_farkas_audit(ob.clone(), rule);
                    }
                    self.push_proof_for_fn(
                        format!("{}::{}", tname, im.name),
                        ObligationKind::FunctionalContract,
                        ObligationCategory::Precondition,
                        ProofTier::L0Fast,
                        impl_m.span,
                        ob,
                    );
                }
            }

            // 2. Instantiate and verify all `@verify.law` obligations declared on `idecl`
            //    against `imp.target_ty`'s actual implementation.
            self.verify_impl_laws(
                imp,
                &iname,
                &tname,
                &idecl,
                &eff_assoc_bindings,
                &iface_tp_subst,
                &provided_map,
            );
        } else {
            // Inherent `impl Target { ... }`
            for m in &imp.methods {
                let mut concrete_m = subst_fn_self(m, &imp.target_ty);
                if self
                    .defs
                    .inferred_pure_methods
                    .contains(&(tname.clone(), m.name.clone()))
                {
                    concrete_m.is_pure = true;
                }
                concrete_m.name = format!("{}::{}", tname, m.name);
                self.check_fn(&concrete_m);
            }
        }

        self.fn_state.cur_type_params = prev_tp;
        self.fn_state.cur_type_param_bounds = prev_bounds;
        self.fn_state.cur_allow_redundant_check = prev_allow;
        self.fn_state.cur_deny_wildcard_match = prev_deny_wildcard;
        self.fn_state.cur_file_id = prev_file_id;
        self.fn_state.ssa_counter = prev_ssa_counter;
    }

    /// Enforces Liskov Behavioral Subtyping (`E0504`) between an interface method contract
    /// (`expected`) and its concrete `impl` method (`concrete_m`):
    ///   - Parameter refinement contravariance: `expected.param_ty <: impl.param_ty`
    ///   - Return refinement covariance: `impl.ret_ty <: expected.ret_ty`
    ///   - Precondition contravariance: `expected.requires ==> impl.requires`
    ///   - Postcondition inheritance: merges alpha-renamed `expected.ensures` into `concrete_m.ensures`
    ///     while checking `concrete_m`'s body under `expected.requires` (never an unproved stronger precondition).
    #[inline(never)]
    pub(super) fn check_liskov_method_contract(
        &mut self,
        iname: &str,
        tname: &str,
        im: &InterfaceMethodDecl,
        expected: &FnDecl,
        concrete_m: &mut FnDecl,
    ) {
        // 1. Alpha-rename interface `requires` and `ensures` to match `concrete_m.params` names
        // using a collision-free two-pass substitution (`ep.name -> __liskov_p{i} -> ap.name`).
        let mut renamed_reqs = expected.requires.clone();
        let mut renamed_enss = expected.ensures.clone();
        if expected.params.len() == concrete_m.params.len() {
            let renames: Vec<(String, String)> = expected
                .params
                .iter()
                .zip(concrete_m.params.iter())
                .filter(|(ep, ap)| ep.name != ap.name)
                .map(|(ep, ap)| (ep.name.clone(), ap.name.clone()))
                .collect();
            if !renames.is_empty() {
                for (idx, (old_n, _)) in renames.iter().enumerate() {
                    let tmp = format!("__liskov_p{}", idx);
                    for e in &mut renamed_reqs {
                        rename_ident_in_expr(e, old_n, &tmp);
                    }
                    for e in &mut renamed_enss {
                        rename_ident_in_expr(e, old_n, &tmp);
                    }
                }
                for (idx, (_, new_n)) in renames.iter().enumerate() {
                    let tmp = format!("__liskov_p{}", idx);
                    for e in &mut renamed_reqs {
                        rename_ident_in_expr(e, &tmp, new_n);
                    }
                    for e in &mut renamed_enss {
                        rename_ident_in_expr(e, &tmp, new_n);
                    }
                }
            }
        }

        // 2. Contravariant parameter refinements (`ep.ty <: ap.ty`)
        if expected.params.len() == concrete_m.params.len() {
            for (ep, ap) in expected.params.iter().zip(concrete_m.params.iter()) {
                if self.types_compatible(&ep.ty, &ap.ty)
                    && self.resolve_alias_predicate(&ap.ty).is_some()
                    && !matches!(self.eval_type_subsumption(&ep.ty, &ap.ty), CastVerdict::Infallible)
                {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0504".into(),
                        message: format!(
                            "Liskov parameter refinement violation in `impl {} for {}`: method `{}` narrows parameter `{}` from `{}` to `{}`",
                            iname,
                            tname,
                            im.name,
                            ap.name,
                            ep.ty.display_name(),
                            ap.ty.display_name()
                        ),
                        span: ap.span,
                        notes: vec![
                            "a trait implementation must accept every value permitted by the trait parameter type (contravariance)".into(),
                        ],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }
            }
        }

        // 3. Semantic covariant return refinements (`impl body ==> iface.ret_ty predicate`):
        //    If the interface return type has a refinement predicate and the impl return type
        //    does not syntactically subsume it, inject the interface return refinement (with
        //    `self` -> `result`) into `concrete_m.ensures` so the body MUST prove it!
        if let (Some(ert), Some(art)) = (&expected.ret_ty, &concrete_m.ret_ty) {
            if self.types_compatible(ert, art) {
                if let Some(mut ret_pred) = self.resolve_alias_predicate(ert) {
                    if !matches!(self.eval_type_subsumption(art, ert), CastVerdict::Infallible) {
                        rename_ident_in_expr(&mut ret_pred, "self", "result");
                        concrete_m.ensures.push(ret_pred);
                    }
                }
            }
        }

        // 4. Contravariant preconditions: `expected.param_types && expected.requires ==> impl.requires`
        if !concrete_m.requires.is_empty() && expected.params.len() == concrete_m.params.len() {
            let mut env = L0Env {
                pure_fns: self.defs.pure_fns.clone(),
                pure_fn_overloads: self.defs.pure_fn_overloads.clone(),
                type_aliases: self.defs.type_aliases.clone(),
                overridden_distinct_ctors: self.defs.overridden_distinct_ctors.clone(),
                ..Default::default()
            };
            let mut smt_int_vars = BTreeSet::new();
            let mut smt_premises = Vec::new();
            for (ep, ap) in expected.params.iter().zip(concrete_m.params.iter()) {
                self.assume_type_facts(
                    &ap.name,
                    &ep.ty,
                    &mut env,
                    &mut smt_int_vars,
                    &mut smt_premises,
                );
            }
            for req in &renamed_reqs {
                env.assume_expr(req, None);
                env.assume_float_expr(req, None);
                if self.expr_smt_encodable(req) {
                    smt_premises.push((req.clone(), BTreeMap::new()));
                }
            }
            let impl_reqs = concrete_m.requires.clone();
            for impl_req in &impl_reqs {
                self.check_predicate_obligation(
                    impl_req,
                    None,
                    &mut env,
                    &mut smt_int_vars,
                    &mut smt_premises,
                    &format!(
                        "Liskov precondition contravariance in `impl {} for {}` method `{}`",
                        iname, tname, im.name
                    ),
                    "E0504",
                    "E0504",
                    impl_req.span,
                );
            }
        }

        // 5. Verify `concrete_m`'s body under the interface's weaker preconditions (`renamed_reqs`),
        //    proving BOTH `concrete_m`'s own `ensures` AND the interface's `renamed_enss`!
        concrete_m.requires = renamed_reqs;
        for ens in renamed_enss {
            concrete_m.ensures.push(ens);
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    pub(super) fn check_impl_inherent_header(&mut self, imp: &ImplDecl) {
        let prev_file_id = self.fn_state.cur_file_id;
        let prev_ssa_counter = self.fn_state.ssa_counter;
        self.fn_state.ssa_counter = 0;
        if imp.span.file_id != 0 {
            self.fn_state.cur_file_id = imp.span.file_id;
        }
        let prev_tp = self.fn_state.cur_type_params.clone();
        let prev_bounds = self.fn_state.cur_type_param_bounds.clone();
        let prev_allow = self.fn_state.cur_allow_redundant_check;
        let prev_deny_wildcard = self.fn_state.cur_deny_wildcard_match;
        if super::redundant_check::has_allow_redundant_check(&imp.attrs) {
            self.fn_state.cur_allow_redundant_check = true;
        }
        if Self::has_deny_wildcard_match(&imp.attrs) {
            self.fn_state.cur_deny_wildcard_match = true;
        }
        for tp in &imp.type_params {
            self.fn_state.cur_type_params.insert(tp.clone());
        }
        for (k, v) in &imp.type_param_bounds {
            self.fn_state.cur_type_param_bounds.insert(k.clone(), v.clone());
        }
        self.check_type_bounds(&imp.target_ty, imp.span);
        self.fn_state.cur_type_params = prev_tp;
        self.fn_state.cur_type_param_bounds = prev_bounds;
        self.fn_state.cur_allow_redundant_check = prev_allow;
        self.fn_state.cur_deny_wildcard_match = prev_deny_wildcard;
        self.fn_state.cur_file_id = prev_file_id;
        self.fn_state.ssa_counter = prev_ssa_counter;
    }

    #[cfg(not(target_arch = "wasm32"))]
    pub(super) fn check_impl_inherent_method(&mut self, imp: &ImplDecl, method_idx: usize) {
        let prev_file_id = self.fn_state.cur_file_id;
        let prev_ssa_counter = self.fn_state.ssa_counter;
        self.fn_state.ssa_counter = 0;
        if imp.span.file_id != 0 {
            self.fn_state.cur_file_id = imp.span.file_id;
        }
        let tname = type_head_name(&imp.target_ty);
        let prev_tp = self.fn_state.cur_type_params.clone();
        let prev_bounds = self.fn_state.cur_type_param_bounds.clone();
        let prev_allow = self.fn_state.cur_allow_redundant_check;
        let prev_deny_wildcard = self.fn_state.cur_deny_wildcard_match;
        if super::redundant_check::has_allow_redundant_check(&imp.attrs) {
            self.fn_state.cur_allow_redundant_check = true;
        }
        if Self::has_deny_wildcard_match(&imp.attrs) {
            self.fn_state.cur_deny_wildcard_match = true;
        }
        for tp in &imp.type_params {
            self.fn_state.cur_type_params.insert(tp.clone());
        }
        for (k, v) in &imp.type_param_bounds {
            self.fn_state.cur_type_param_bounds.insert(k.clone(), v.clone());
        }
        let m = &imp.methods[method_idx];
        let mut concrete_m = subst_fn_self(m, &imp.target_ty);
        if self
            .defs
            .inferred_pure_methods
            .contains(&(tname.clone(), m.name.clone()))
        {
            concrete_m.is_pure = true;
        }
        concrete_m.name = format!("{}::{}", tname, m.name);
        self.check_fn(&concrete_m);
        self.fn_state.cur_allow_redundant_check = prev_allow;
        self.fn_state.cur_deny_wildcard_match = prev_deny_wildcard;
        self.fn_state.cur_type_params = prev_tp;
        self.fn_state.cur_type_param_bounds = prev_bounds;
        self.fn_state.cur_file_id = prev_file_id;
        self.fn_state.ssa_counter = prev_ssa_counter;
    }

}
