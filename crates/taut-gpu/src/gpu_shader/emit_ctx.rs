use super::*;

/// Snapshots of scalar leaves, taken in source order before any match guard runs.
pub(super) enum MatchValue {
    Scalar { name: String, ty: String },
    Tuple(Vec<MatchValue>),
}

impl MatchValue {
    pub(super) fn pattern(&self, pat: &Pattern, conditions: &mut Vec<String>, bindings: &mut Vec<(String, String, String)>) {
        match (self, pat) {
            (_, Pattern::Wildcard(_)) => {}
            (Self::Scalar { name, ty }, Pattern::Ident(binding, _)) => {
                bindings.push((binding.clone(), ty.clone(), name.clone()));
            }
            (Self::Scalar { name, .. }, Pattern::Int(n, _)) => conditions.push(format!("({name} == {n})")),
            (Self::Scalar { name, .. }, Pattern::Range { start, end, inclusive, .. }) => {
                let op = if *inclusive { "<=" } else { "<" };
                conditions.push(format!("(({name} >= {start}) && ({name} {op} {end}))"));
            }
            (Self::Scalar { name, ty }, Pattern::Bind { name: binding, pat: inner, .. }) => {
                self.pattern(inner, conditions, bindings);
                if binding != "_" {
                    bindings.push((binding.clone(), ty.clone(), name.clone()));
                }
            }
            (Self::Scalar { name, .. }, Pattern::Bool(b, _)) => conditions.push(format!("({name} == {b})")),
            (Self::Tuple(values), Pattern::Tuple(patterns, _)) if values.len() == patterns.len() => {
                for (value, pattern) in values.iter().zip(patterns) {
                    value.pattern(pattern, conditions, bindings);
                }
            }
            _ => unreachable!("unsupported shader patterns are rejected by E0844"),
        }
    }
}

/// Stateful shader statement/expression lowering context shared across MSL, WGSL, CUDA, GLSL,
/// and AST-fused kernels. Preserves full lexical scoping, block/if/match statements, shadowing,
/// short-circuit `&&`/`||`, and left-to-right evaluation order.
pub(super) struct ShaderEmitCtx<'a> {
    pub(super) target: ShaderTarget,
    pub(super) subst_idents: &'a BTreeMap<String, String>,
    pub(super) subst_buf_reads: &'a BTreeMap<String, String>,
    pub(super) struct_fields: &'a BTreeMap<(String, String), String>,
    pub(super) type_aliases: BTreeMap<String, TypeExpr>,
    pub(super) bf16_packed_fields: BTreeMap<(String, String), PackedStructField>,
    pub(super) subword_bufs: BTreeMap<String, (u8, bool)>,
    pub(super) bf16_bufs: BTreeMap<String, bool>,
    pub(super) var_types: BTreeMap<String, String>,
    pub(super) rename_env: BTreeMap<String, String>,
    pub(super) visible_names: BTreeSet<String>,
    pub(super) next_tmp: usize,
    pub(super) next_shadow: usize,
}

impl<'a> ShaderEmitCtx<'a> {
    pub(super) fn new(
        target: ShaderTarget,
        subst_idents: &'a BTreeMap<String, String>,
        subst_buf_reads: &'a BTreeMap<String, String>,
        struct_fields: &'a BTreeMap<(String, String), String>,
        params: &[ParamDecl],
    ) -> Self {
        let empty_aliases = BTreeMap::new();
        let empty_bf16 = BTreeMap::new();
        Self::new_with_bf16(
            target,
            subst_idents,
            subst_buf_reads,
            struct_fields,
            params,
            &empty_aliases,
            &empty_bf16,
        )
    }

    pub(super) fn new_with_bf16(
        target: ShaderTarget,
        subst_idents: &'a BTreeMap<String, String>,
        subst_buf_reads: &'a BTreeMap<String, String>,
        struct_fields: &'a BTreeMap<(String, String), String>,
        params: &[ParamDecl],
        type_aliases: &BTreeMap<String, TypeExpr>,
        bf16_packed_fields: &BTreeMap<(String, String), PackedStructField>,
    ) -> Self {
        let mut var_types = BTreeMap::new();
        let mut subword_bufs = BTreeMap::new();
        let mut bf16_bufs = BTreeMap::new();
        let mut visible_names = BTreeSet::new();
        for p in params {
            var_types.insert(
                p.name.clone(),
                map_type_name_with_aliases(&p.ty, target, type_aliases),
            );
            if let Some(sw) = subword_buf_info_with_aliases(&p.ty, type_aliases) {
                subword_bufs.insert(p.name.clone(), sw);
            }
            if is_bf16_buf(&p.ty, type_aliases) {
                bf16_bufs.insert(p.name.clone(), p.is_inout);
            }
            visible_names.insert(p.name.clone());
        }
        visible_names.extend(subst_idents.keys().cloned());
        visible_names.extend(subst_idents.values().cloned());
        Self {
            target,
            subst_idents,
            subst_buf_reads,
            struct_fields,
            type_aliases: type_aliases.clone(),
            bf16_packed_fields: bf16_packed_fields.clone(),
            subword_bufs,
            bf16_bufs,
            var_types,
            rename_env: BTreeMap::new(),
            visible_names,
            next_tmp: 0,
            next_shadow: 0,
        }
    }

    pub(super) fn fresh_tmp(&mut self, prefix: &str) -> String {
        loop {
            let candidate = format!("tn_{}_{}", prefix, self.next_tmp);
            self.next_tmp += 1;
            if self.visible_names.insert(candidate.clone()) {
                return candidate;
            }
        }
    }

    pub(super) fn is_wgsl_reserved(name: &str) -> bool {
    matches!(
        name,
        "NULL" | "Self" | "abstract" | "active" | "alignas" | "alignof" | "as" | "asm"
            | "asm_fragment" | "async" | "attribute" | "auto" | "await" | "become"
            | "binding_array" | "cast" | "catch" | "class" | "co_await" | "co_return"
            | "co_yield" | "coherent" | "column_major" | "common" | "compile"
            | "compile_fragment" | "concept" | "const_cast" | "consteval" | "constexpr"
            | "constinit" | "crate" | "debugger" | "decltype" | "delete" | "demote"
            | "demote_to_helper" | "do" | "dynamic_cast" | "enum" | "explicit" | "export"
            | "extends" | "extern" | "external" | "fallthrough" | "filter" | "final"
            | "finally" | "friend" | "from" | "fxgroup" | "get" | "goto" | "groupshared"
            | "highp" | "impl" | "implements" | "import" | "inline" | "instanceof"
            | "interface" | "layout" | "lowp" | "macro" | "macro_rules" | "match"
            | "mediump" | "meta" | "mod" | "module" | "move" | "mut" | "mutable"
            | "namespace" | "new" | "nil" | "noexcept" | "noinline" | "nointerpolation"
            | "noperspective" | "null" | "nullptr" | "of" | "operator" | "package"
            | "packoffset" | "partition" | "pass" | "patch" | "pixelfragment" | "precise"
            | "precision" | "premerge" | "priv" | "protected" | "pub" | "public"
            | "readonly" | "ref" | "regardless" | "register" | "reinterpret_cast"
            | "require" | "resource" | "restrict" | "self" | "set" | "shared" | "sizeof"
            | "smooth" | "snorm" | "static" | "static_assert" | "static_cast" | "std"
            | "subroutine" | "super" | "target" | "template" | "this" | "thread_local"
            | "throw" | "trait" | "try" | "type" | "typedef" | "typeid" | "typename"
            | "typeof" | "union" | "unless" | "unorm" | "unsafe" | "unsized" | "use"
            | "using" | "varying" | "virtual" | "volatile" | "wgsl" | "where" | "with"
            | "writeonly" | "yield"
    )
}

    pub(super) fn is_msl_reserved(name: &str) -> bool {
        matches!(
            name,
            "half" | "device" | "thread" | "threadgroup" | "constant" | "kernel"
                | "uchar" | "ushort" | "uint" | "ulong" | "bfloat" | "sampler"
        )
    }

    pub(super) fn bind_local(&mut self, name: &str, cty: String) -> String {
        let must_mangle = self.visible_names.contains(name)
            || (self.target == ShaderTarget::Wgsl && Self::is_wgsl_reserved(name))
            || (self.target == ShaderTarget::Msl && Self::is_msl_reserved(name));
        let emit_name = if must_mangle {
            self.next_shadow += 1;
            let mut candidate = format!("{}__s{}", name, self.next_shadow);
            while self.visible_names.contains(&candidate) {
                self.next_shadow += 1;
                candidate = format!("{}__s{}", name, self.next_shadow);
            }
            candidate
        } else {
            name.to_string()
        };
        self.visible_names.insert(name.to_string());
        self.visible_names.insert(emit_name.clone());
        self.rename_env.insert(name.to_string(), emit_name.clone());
        self.var_types.insert(name.to_string(), cty);
        emit_name
    }

    pub(super) fn resolve_ident(&self, name: &str) -> String {
        if let Some(renamed) = self.rename_env.get(name) {
            renamed.clone()
        } else if let Some(sub) = self.subst_idents.get(name) {
            sub.clone()
        } else {
            name.to_string()
        }
    }

    pub(super) fn emit_temp_decl(&self, indent: usize, cty: &str, tmp: &str, out: &mut String) {
        let pad = " ".repeat(indent);
        match self.target {
            ShaderTarget::Msl => {
                if let Some(z) = zero_init_for_msl_type(cty) {
                    out.push_str(&format!("{}{} {} = {};\n", pad, cty, tmp, z));
                } else {
                    out.push_str(&format!("{}{} {};\n", pad, cty, tmp));
                }
            }
            ShaderTarget::Wgsl => {
                out.push_str(&format!("{}var {}: {};\n", pad, tmp, cty));
            }
        }
    }

    pub(super) fn emit_snapshot_const(&mut self, indent: usize, prefix: &str, cty: &str, val: &str, out: &mut String) -> String {
        let pad = " ".repeat(indent);
        let tmp = self.fresh_tmp(prefix);
        match self.target {
            ShaderTarget::Msl => out.push_str(&format!("{}const {} {} = {};\n", pad, cty, tmp, val)),
            ShaderTarget::Wgsl => out.push_str(&format!("{}let {} = {};\n", pad, tmp, val)),
        }
        tmp
    }

    pub(super) fn emit_discard(&self, indent: usize, expr_s: &str, out: &mut String) {
        let pad = " ".repeat(indent);
        match self.target {
            ShaderTarget::Msl => out.push_str(&format!("{}(void)({});\n", pad, expr_s)),
            ShaderTarget::Wgsl => out.push_str(&format!("{}_ = {};\n", pad, expr_s)),
        }
    }

    pub(super) fn infer_expr_type_with_env(&self, expr: &Expr, env: &BTreeMap<String, String>) -> String {
        match &expr.kind {
            ExprKind::Float(_) => map_gpu_scalar("Float32", self.target).into(),
            ExprKind::Int(_) => map_gpu_scalar("Int32", self.target).into(),
            ExprKind::Cast { ty, .. } => map_type_name_with_aliases(ty, self.target, &self.type_aliases),
            ExprKind::Bool(_) => "bool".into(),
            ExprKind::Ident(s) => env
                .get(s)
                .cloned()
                .unwrap_or_else(|| map_gpu_scalar("Int32", self.target).into()),
            ExprKind::Unary { op, expr: inner } => {
                if *op == UnOp::Not {
                    "bool".into()
                } else {
                    self.infer_expr_type_with_env(inner, env)
                }
            }
            ExprKind::Binary { op, left, right } => {
                if matches!(
                    op,
                    BinOp::Eq
                        | BinOp::Ne
                        | BinOp::Lt
                        | BinOp::Le
                        | BinOp::Gt
                        | BinOp::Ge
                        | BinOp::And
                        | BinOp::Or
                ) {
                    "bool".into()
                } else {
                    let lt = self.infer_expr_type_with_env(left, env);
                    let rt = self.infer_expr_type_with_env(right, env);
                    if lt == "float" || lt == "f32" || rt == "float" || rt == "f32" {
                        map_gpu_scalar("Float32", self.target).into()
                    } else if lt == "half" || lt == "f16" || rt == "half" || rt == "f16" {
                        map_gpu_scalar("Float16", self.target).into()
                    } else if lt == "uint" || lt == "u32" || rt == "uint" || rt == "u32" {
                        map_gpu_scalar("UInt32", self.target).into()
                    } else {
                        lt
                    }
                }
            }
            ExprKind::Call { callee, args } => {
                if let ExprKind::Ident(f) = &callee.kind {
                    if matches!(f.as_str(), "max" | "min" | "abs" | "clamp") {
                        if let Some(first) = args.first() {
                            return self.infer_expr_type_with_env(&first.value, env);
                        }
                    }
                    if matches!(
                        f.as_str(),
                        "gpu_exp"
                            | "gpu_sqrt"
                            | "gpu_rsqrt"
                            | "gpu_cos"
                            | "gpu_sin"
                            | "gpu_pow"
                            | "gpu_tanh"
                            | "gpu_simd_sum"
                            | "gpu_simd_max"
                            | "gpu_u16_bits_to_f32"
                            | "gpu_u8_to_i8_f32"
                            | "f32_from_bits"
                            | "gpu_fma"
                            | "sqrt"
                    ) {
                        return map_gpu_scalar("Float32", self.target).into();
                    }
                    if f.as_str() == "gpu_u16_bits_to_f16" {
                        return map_gpu_scalar("Float16", self.target).into();
                    }
                } else if let ExprKind::Field { target, field } = &callee.kind {
                    if field.as_str() == "abs" {
                        return self.infer_expr_type_with_env(target, env);
                    }
                    if matches!(
                        field.as_str(),
                        "exp" | "sqrt" | "rsqrt" | "cos" | "sin" | "pow" | "tanh" | "fma" | "ln"
                            | "from_bits"
                    ) {
                        return map_gpu_scalar("Float32", self.target).into();
                    }
                    if matches!(field.as_str(), "to_bits" | "clz" | "ctz" | "popcnt") {
                        return map_gpu_scalar("Int32", self.target).into();
                    }
                }
                map_gpu_scalar("Int32", self.target).into()
            }
            ExprKind::Index { target, .. } => {
                if let ExprKind::Ident(bname) = &target.kind {
                    if let Some(elem_ty) = env.get(bname) {
                        return elem_ty.clone();
                    }
                }
                map_gpu_scalar("Float32", self.target).into()
            }
            ExprKind::Field { target, field } => {
                let rec_ty = self.infer_expr_type_with_env(target, env);
                if let Some(fty) = self.struct_fields.get(&(rec_ty, field.clone())) {
                    return fty.clone();
                }
                map_gpu_scalar("UInt32", self.target).into()
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
                let mut child = env.clone();
                for s in &b.stmts {
                    if let Stmt::Let { name, ty, value, .. } = s {
                        let cty = ty
                            .as_ref()
                            .map(|t| map_type_name(t, self.target))
                            .unwrap_or_else(|| self.infer_expr_type_with_env(value, &child));
                        child.insert(name.clone(), cty);
                    }
                }
                if let Some(tail) = &b.tail {
                    self.infer_expr_type_with_env(tail, &child)
                } else {
                    map_gpu_scalar("Int32", self.target).into()
                }
            }
            ExprKind::If { then_block, else_branch, .. } => {
                if let Some(tail) = &then_block.tail {
                    let mut child = env.clone();
                    for s in &then_block.stmts {
                        if let Stmt::Let { name, ty, value, .. } = s {
                            let cty = ty
                                .as_ref()
                                .map(|t| map_type_name(t, self.target))
                                .unwrap_or_else(|| self.infer_expr_type_with_env(value, &child));
                            child.insert(name.clone(), cty);
                        }
                    }
                    self.infer_expr_type_with_env(tail, &child)
                } else if let Some(eb) = else_branch {
                    self.infer_expr_type_with_env(eb, env)
                } else {
                    map_gpu_scalar("Int32", self.target).into()
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                if let Some(arm) = arms.first() {
                    let mut arm_env = env.clone();
                    for p in &arm.patterns {
                        self.infer_pattern_bindings(p, scrutinee, env, &mut arm_env);
                    }
                    self.infer_expr_type_with_env(&arm.body, &arm_env)
                } else {
                    map_gpu_scalar("Int32", self.target).into()
                }
            }
            _ => map_gpu_scalar("Int32", self.target).into(),
        }
    }

    pub(super) fn infer_expr_type(&self, expr: &Expr) -> String {
        self.infer_expr_type_with_env(expr, &self.var_types)
    }

    pub(super) fn snapshot_match_value(&mut self, expr: &Expr, indent: usize, out: &mut String) -> MatchValue {
        if let ExprKind::Tuple(elements) = &expr.kind {
            return MatchValue::Tuple(elements.iter().map(|e| self.snapshot_match_value(e, indent, out)).collect());
        }
        let ty = self.infer_expr_type(expr);
        let value = self.emit_expr(expr, indent, Some(&ty), out);
        let name = self.emit_snapshot_const(indent, "match", &ty, &value, out);
        MatchValue::Scalar { name, ty }
    }

    pub(super) fn infer_pattern_bindings(&self, pat: &Pattern, value: &Expr, outer: &BTreeMap<String, String>, arm: &mut BTreeMap<String, String>) {
        match (pat, &value.kind) {
            (Pattern::Ident(name, _), _) => {
                arm.insert(name.clone(), self.infer_expr_type_with_env(value, outer));
            }
            (Pattern::Tuple(ps, _), ExprKind::Tuple(xs)) => {
                for (p, x) in ps.iter().zip(xs) {
                    self.infer_pattern_bindings(p, x, outer, arm);
                }
            }
            _ => {}
        }
    }

    pub(super) fn emit_expr(
        &mut self,
        expr: &Expr,
        indent: usize,
        expected_cty: Option<&str>,
        out: &mut String,
    ) -> String {
        let pad = " ".repeat(indent);
        match &expr.kind {
            ExprKind::Int(n) => format!("{}", n),
            ExprKind::Float(f) => {
                let s = format!("{}", f);
                let with_dot = if s.contains('.') || s.contains('e') {
                    s
                } else {
                    format!("{}.0", s)
                };
                match self.target {
                    ShaderTarget::Msl => format!("{}f", with_dot),
                    ShaderTarget::Wgsl => with_dot,
                }
            }
            ExprKind::Bool(b) => {
                if *b {
                    "true".into()
                } else {
                    "false".into()
                }
            }
            ExprKind::Ident(s) => self.resolve_ident(s),
            ExprKind::Field { target: t, field } => {
                let ts = self.emit_expr(t, indent, None, out);
                if self.target == ShaderTarget::Wgsl {
                    let rec_ty = self.infer_expr_type(t);
                    if let Some(pf) = self.bf16_packed_fields.get(&(rec_ty, field.clone())) {
                        let word = pf.byte_offset / 4;
                        let shift = (pf.byte_offset % 4) * 8;
                        return match pf.kind {
                            "bf16" => format!(
                                "taut_bf16_to_f32(({ts}._bf16_words[{word}u] >> {shift}u) & 0xffffu)"
                            ),
                            "f16" => format!(
                                "f16(unpack2x16float(({ts}._bf16_words[{word}u] >> {shift}u) & 0xffffu).x)"
                            ),
                            "f32" => format!("bitcast<f32>({ts}._bf16_words[{word}u])"),
                            "i32" => format!("bitcast<i32>({ts}._bf16_words[{word}u])"),
                            _ => format!("{ts}._bf16_words[{word}u]"),
                        };
                    }
                }
                format!("{}.{}", ts, field)
            }
            ExprKind::Index { target: t, index } => {
                if let ExprKind::Ident(bname) = &t.kind {
                    if !self.rename_env.contains_key(bname) {
                        if let Some(rep) = self.subst_buf_reads.get(bname) {
                            // Still evaluate index side effects if index has statements!
                            if expr_has_stmts(index) {
                                let is = self.emit_expr(index, indent, None, out);
                                self.emit_discard(indent, &is, out);
                            }
                            return rep.clone();
                        }
                    }
                }
                let ts = self.emit_expr(t, indent, None, out);
                let is = self.emit_expr(index, indent, None, out);
                if self.target == ShaderTarget::Wgsl {
                    if let ExprKind::Ident(name) = &t.kind {
                        if let Some(&is_inout) = self.bf16_bufs.get(name) {
                            let word_expr = if is_inout {
                                format!("atomicLoad(&{ts}[u32({is}) >> 1u])")
                            } else {
                                format!("{ts}[u32({is}) >> 1u]")
                            };
                            return format!(
                                "taut_bf16_to_f32(({word_expr} >> ((u32({is}) & 1u) * 16u)) & 0xffffu)"
                            );
                        }
                        if let Some(&(bytes, signed)) = self.subword_bufs.get(name) {
                            return match (bytes, signed) {
                                (1, false) => format!(
                                    "(({ts}[u32({is}) >> 2u] >> ((u32({is}) & 3u) * 8u)) & 0xffu)"
                                ),
                                (1, true) => format!(
                                    "((i32({ts}[u32({is}) >> 2u] >> ((u32({is}) & 3u) * 8u)) << 24) >> 24)"
                                ),
                                (2, false) => format!(
                                    "(({ts}[u32({is}) >> 1u] >> ((u32({is}) & 1u) * 16u)) & 0xffffu)"
                                ),
                                (2, true) => format!(
                                    "((i32({ts}[u32({is}) >> 1u] >> ((u32({is}) & 1u) * 16u)) << 16) >> 16)"
                                ),
                                _ => format!("{}[{}]", ts, is),
                            };
                        }
                    }
                }
                format!("{}[{}]", ts, is)
            }
            ExprKind::Cast { expr: inner, ty } => {
                let ct = map_type_name_with_aliases(ty, self.target, &self.type_aliases);
                // Fold `(gpu_u8_to_i8_f32(x) as Float16)` -> direct `((half)(char)(x))` on MSL (single instruction).
                if self.target == ShaderTarget::Msl && ct == "half" {
                    if let ExprKind::Call { callee, args } = &inner.kind {
                        if matches!(&callee.kind, ExprKind::Ident(s) if s == "gpu_u8_to_i8_f32")
                            && args.len() == 1
                        {
                            let a0 = self.emit_expr(&args[0].value, indent, None, out);
                            return format!("((half)(char)({}))", a0);
                        }
                    }
                }
                let ins = self.emit_expr(inner, indent, None, out);
                if self.target == ShaderTarget::Wgsl && is_bf16_type(ty, &self.type_aliases) {
                    return format!("taut_bf16_round_f32(f32({}))", ins);
                }
                match self.target {
                    ShaderTarget::Msl => format!("(({})({}))", ct, ins),
                    ShaderTarget::Wgsl => format!("{}({})", ct, ins),
                }
            }
            ExprKind::Unary { op, expr: inner } => {
                let sym = match op {
                    UnOp::Neg => "-",
                    UnOp::Not => "!",
                    UnOp::BitNot => "~",
                };
                let ins = self.emit_expr(inner, indent, expected_cty, out);
                format!("({}{})", sym, ins)
            }
            ExprKind::Binary { op, left, right } => {
                if matches!(op, BinOp::And | BinOp::Or) && expr_has_stmts(right) {
                    let ls = self.emit_expr(left, indent, Some("bool"), out);
                    let tmp = self.fresh_tmp("sc");
                    let init_val = if *op == BinOp::And { "false" } else { "true" };
                    match self.target {
                        ShaderTarget::Msl => {
                            out.push_str(&format!("{}bool {} = {};\n", pad, tmp, init_val));
                        }
                        ShaderTarget::Wgsl => {
                            out.push_str(&format!("{}var {}: bool = {};\n", pad, tmp, init_val));
                        }
                    }
                    let cond_s = if *op == BinOp::And {
                        ls
                    } else {
                        format!("!({})", ls)
                    };
                    out.push_str(&format!("{}if ({}) {{\n", pad, cond_s));
                    let rs = self.emit_expr(right, indent + 4, Some("bool"), out);
                    out.push_str(&format!("{}    {} = {};\n", pad, tmp, rs));
                    out.push_str(&format!("{}}}\n", pad));
                    return tmp;
                }
                let mut ls = self.emit_expr(left, indent, None, out);
                if expr_has_stmts(right) && !is_pure_literal_expr(left) {
                    let lty = self.infer_expr_type(left);
                    ls = self.emit_snapshot_const(indent, "lhs", &lty, &ls, out);
                }
                let rs = self.emit_expr(right, indent, None, out);
                let sym = match op {
                    BinOp::Add => "+",
                    BinOp::Sub => "-",
                    BinOp::Mul => "*",
                    BinOp::Div => "/",
                    BinOp::Mod => "%",
                    BinOp::Eq => "==",
                    BinOp::Ne => "!=",
                    BinOp::Lt => "<",
                    BinOp::Le => "<=",
                    BinOp::Gt => ">",
                    BinOp::Ge => ">=",
                    BinOp::And => "&&",
                    BinOp::Or => "||",
                    BinOp::BitAnd => "&",
                    BinOp::BitOr => "|",
                    BinOp::BitXor => "^",
                    BinOp::Shl => "<<",
                    BinOp::Shr => ">>",
                    _ => "+",
                };
                format!("({} {} {})", ls, sym, rs)
            }
            ExprKind::If { cond, then_block, else_branch } => {
                if !expr_has_stmts(expr) {
                    let c = self.emit_expr(cond, indent, Some("bool"), out);
                    let t = then_block
                        .tail
                        .as_deref()
                        .map(|e| self.emit_expr(e, indent, expected_cty, out))
                        .unwrap_or_else(|| "0".into());
                    let e = else_branch
                        .as_deref()
                        .map(|eb| match &eb.kind {
                            ExprKind::Block(b) => b
                                .tail
                                .as_deref()
                                .map(|x| self.emit_expr(x, indent, expected_cty, out))
                                .unwrap_or_else(|| "0".into()),
                            _ => self.emit_expr(eb, indent, expected_cty, out),
                        })
                        .unwrap_or_else(|| "0".into());
                    return match self.target {
                        ShaderTarget::Msl => format!("(({}) ? ({}) : ({}))", c, t, e),
                        ShaderTarget::Wgsl => format!("select({}, {}, {})", e, t, c),
                    };
                }
                let c = self.emit_expr(cond, indent, Some("bool"), out);
                let cty = expected_cty
                    .map(|s| s.to_string())
                    .unwrap_or_else(|| self.infer_expr_type(expr));
                let tmp = self.fresh_tmp("if");
                self.emit_temp_decl(indent, &cty, &tmp, out);
                out.push_str(&format!("{}if ({}) {{\n", pad, c));
                self.emit_block_value_into(then_block, indent + 4, &cty, &tmp, out);
                if let Some(eb) = else_branch {
                    out.push_str(&format!("{}}} else {{\n", pad));
                    self.emit_expr_value_into(eb, indent + 4, &cty, &tmp, out);
                }
                out.push_str(&format!("{}}}\n", pad));
                tmp
            }
            ExprKind::Match { scrutinee, arms } => {
                let cty = expected_cty
                    .map(|s| s.to_string())
                    .unwrap_or_else(|| self.infer_expr_type(expr));
                let tmp = self.fresh_tmp("mres");
                self.emit_temp_decl(indent, &cty, &tmp, out);
                self.emit_match_body(scrutinee, arms, indent, Some((&cty, &tmp)), out);
                tmp
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
                if b.stmts.is_empty() {
                    if let Some(tail) = &b.tail {
                        return self.emit_expr(tail, indent, expected_cty, out);
                    }
                    return "0".into();
                }
                if b.tail.is_none() {
                    out.push_str(&format!("{}{{\n", pad));
                    self.emit_block_scoped(b, indent + 4, out);
                    out.push_str(&format!("{}}}\n", pad));
                    return "0".into();
                }
                let cty = expected_cty
                    .map(|s| s.to_string())
                    .unwrap_or_else(|| self.infer_expr_type(expr));
                let tmp = self.fresh_tmp("blk");
                self.emit_temp_decl(indent, &cty, &tmp, out);
                out.push_str(&format!("{}{{\n", pad));
                self.emit_block_value_into(b, indent + 4, &cty, &tmp, out);
                out.push_str(&format!("{}}}\n", pad));
                tmp
            }
            ExprKind::Call { callee, args } => {
                let mut has_later_stmts = vec![false; args.len()];
                let mut seen_stmt = false;
                for i in (0..args.len()).rev() {
                    has_later_stmts[i] = seen_stmt;
                    if expr_has_stmts(&args[i].value) {
                        seen_stmt = true;
                    }
                }
                let eval_args = |ctx: &mut Self, out: &mut String| -> Vec<String> {
                    let mut av = Vec::with_capacity(args.len());
                    for (i, a) in args.iter().enumerate() {
                        let mut s = ctx.emit_expr(&a.value, indent, None, out);
                        if has_later_stmts[i] && !is_pure_literal_expr(&a.value) {
                            let aty = ctx.infer_expr_type(&a.value);
                            s = ctx.emit_snapshot_const(indent, "arg", &aty, &s, out);
                        }
                        av.push(s);
                    }
                    av
                };
                if let ExprKind::Ident(fname) = &callee.kind {
                    let cast_i = if self.target == ShaderTarget::Msl {
                        "(int)("
                    } else {
                        "i32("
                    };
                    match fname.as_str() {
                        "gpu_global_id_x" => return format!("{}gid.x)", cast_i),
                        "gpu_global_id_y" => return format!("{}gid.y)", cast_i),
                        "gpu_global_id_z" => return format!("{}gid.z)", cast_i),
                        "gpu_local_id_x" => return format!("{}lid.x)", cast_i),
                        "gpu_local_id_y" => return format!("{}lid.y)", cast_i),
                        "gpu_local_id_z" => return format!("{}lid.z)", cast_i),
                        "gpu_group_id_x" => {
                            return format!(
                                "{}{}.x)",
                                cast_i,
                                if self.target == ShaderTarget::Msl { "tgid" } else { "wgid" }
                            );
                        }
                        "gpu_group_id_y" => {
                            return format!(
                                "{}{}.y)",
                                cast_i,
                                if self.target == ShaderTarget::Msl { "tgid" } else { "wgid" }
                            );
                        }
                        "gpu_group_id_z" => {
                            return format!(
                                "{}{}.z)",
                                cast_i,
                                if self.target == ShaderTarget::Msl { "tgid" } else { "wgid" }
                            );
                        }
                        "gpu_lane_id" => {
                            return if self.target == ShaderTarget::Msl {
                                "(int)(lane_id)".into()
                            } else {
                                "i32(sg_lane_id)".into()
                            };
                        }
                        "gpu_simdgroup_id" => {
                            return if self.target == ShaderTarget::Msl {
                                "(int)(sg_id)".into()
                            } else {
                                "i32(sg_id)".into()
                            };
                        }
                        "gpu_simd_sum" => {
                            let av = eval_args(self, out);
                            return if self.target == ShaderTarget::Msl {
                                format!("simd_sum({})", av.join(", "))
                            } else {
                                format!("subgroupAdd({})", av.join(", "))
                            };
                        }
                        "gpu_simd_max" => {
                            let av = eval_args(self, out);
                            return if self.target == ShaderTarget::Msl {
                                format!("simd_max({})", av.join(", "))
                            } else {
                                format!("subgroupMax({})", av.join(", "))
                            };
                        }
                        "gpu_u16_bits_to_f32" => {
                            let av = eval_args(self, out);
                            let a0 = av.first().cloned().unwrap_or_else(|| "0".into());
                            return if self.target == ShaderTarget::Msl {
                                format!("((float)as_type<half>((ushort)({})))", a0)
                            } else {
                                format!("unpack2x16float(u32({})).x", a0)
                            };
                        }
                        "f32_from_bits" => {
                            let av = eval_args(self, out);
                            let a0 = av.first().cloned().unwrap_or_else(|| "0".into());
                            return if self.target == ShaderTarget::Msl {
                                format!("as_type<float>((uint)({}))", a0)
                            } else {
                                format!("bitcast<f32>(u32({}))", a0)
                            };
                        }
                        "f32_to_bits" => {
                            let av = eval_args(self, out);
                            let a0 = av.first().cloned().unwrap_or_else(|| "0.0".into());
                            return if self.target == ShaderTarget::Msl {
                                format!("((int)as_type<uint>((float)({})))", a0)
                            } else {
                                format!("i32(bitcast<u32>(f32({})))", a0)
                            };
                        }
                        "gpu_u16_bits_to_f16" => {
                            let av = eval_args(self, out);
                            let a0 = av.first().cloned().unwrap_or_else(|| "0".into());
                            return if self.target == ShaderTarget::Msl {
                                format!("as_type<half>((ushort)({}))", a0)
                            } else {
                                format!("f16(unpack2x16float(u32({})).x)", a0)
                            };
                        }
                        "gpu_u8_to_i8_f32" => {
                            let av = eval_args(self, out);
                            let a0 = av.first().cloned().unwrap_or_else(|| "0".into());
                            return if self.target == ShaderTarget::Msl {
                                format!("((float)(char)({}))", a0)
                            } else {
                                format!("f32((i32({}) << 24) >> 24)", a0)
                            };
                        }
                        "gpu_fma" => {
                            let av = eval_args(self, out);
                            return format!("fma({})", av.join(", "));
                        }
                        "gpu_mma_zero" => {
                            let av = eval_args(self, out);
                            let slot = av.first().cloned().unwrap_or_else(|| "0".into());
                            return if self.target == ShaderTarget::Msl {
                                format!("_tn_mma_c[{}] = make_filled_simdgroup_matrix<float, 8, 8>(0.0f)", slot)
                            } else {
                                "0".into()
                            };
                        }
                        "gpu_mma_load_a" => {
                            let av = eval_args(self, out);
                            if av.len() == 5 && self.target == ShaderTarget::Msl {
                                return format!(
                                    "simdgroup_load(_tn_mma_a[{}], &({}[{}]), (ulong)({}), ulong2(0, 0), ({} != 0))",
                                    av[0], av[1], av[2], av[3], av[4]
                                );
                            }
                            return "0".into();
                        }
                        "gpu_mma_load_b" => {
                            let av = eval_args(self, out);
                            if av.len() == 5 && self.target == ShaderTarget::Msl {
                                return format!(
                                    "simdgroup_load(_tn_mma_b[{}], &({}[{}]), (ulong)({}), ulong2(0, 0), ({} != 0))",
                                    av[0], av[1], av[2], av[3], av[4]
                                );
                            }
                            return "0".into();
                        }
                        "gpu_mma_load_c" => {
                            let av = eval_args(self, out);
                            if av.len() == 4 && self.target == ShaderTarget::Msl {
                                return format!(
                                    "simdgroup_load(_tn_mma_c[{}], &({}[{}]), (ulong)({}))",
                                    av[0], av[1], av[2], av[3]
                                );
                            }
                            return "0".into();
                        }
                        "gpu_mma_mad" => {
                            let av = eval_args(self, out);
                            if av.len() == 3 && self.target == ShaderTarget::Msl {
                                return format!(
                                    "simdgroup_multiply_accumulate(_tn_mma_c[{}], _tn_mma_a[{}], _tn_mma_b[{}], _tn_mma_c[{}])",
                                    av[0], av[1], av[2], av[0]
                                );
                            }
                            return "0".into();
                        }
                        "gpu_mma_store_sh" => {
                            let av = eval_args(self, out);
                            if av.len() == 4 && self.target == ShaderTarget::Msl {
                                return format!(
                                    "simdgroup_store(_tn_mma_c[{}], &({}[{}]), (ulong)({}))",
                                    av[0], av[1], av[2], av[3]
                                );
                            }
                            return "0".into();
                        }
                        "gpu_barrier" => {
                            return match self.target {
                                ShaderTarget::Msl => {
                                    "threadgroup_barrier(mem_flags::mem_threadgroup)".into()
                                }
                                ShaderTarget::Wgsl => "workgroupBarrier()".into(),
                            };
                        }
                        "gpu_simd_barrier" => {
                            return match self.target {
                                ShaderTarget::Msl => {
                                    "simdgroup_barrier(mem_flags::mem_threadgroup)".into()
                                }
                                ShaderTarget::Wgsl => "workgroupBarrier()".into(),
                            };
                        }
                        "max" | "min" | "abs" | "sqrt" | "clamp" => {
                            let av = eval_args(self, out);
                            return format!("{}({})", fname, av.join(", "));
                        }
                        "gpu_exp" | "gpu_sqrt" | "gpu_rsqrt" | "gpu_cos" | "gpu_sin"
                        | "gpu_pow" | "gpu_tanh" => {
                            let av = eval_args(self, out);
                            let fn_out = match (fname.as_str(), self.target) {
                                ("gpu_exp", _) => "exp",
                                ("gpu_sqrt", _) => "sqrt",
                                ("gpu_rsqrt", ShaderTarget::Msl) => "rsqrt",
                                ("gpu_rsqrt", ShaderTarget::Wgsl) => "inverseSqrt",
                                ("gpu_cos", _) => "cos",
                                ("gpu_sin", _) => "sin",
                                ("gpu_pow", _) => "pow",
                                ("gpu_tanh", _) => "tanh",
                                _ => "exp",
                            };
                            return format!("{}({})", fn_out, av.join(", "));
                        }
                        _ => {}
                    }
                } else if let ExprKind::Field { target, field } = &callee.kind {
                    match field.as_str() {
                        "from_bits"
                            if matches!(&target.kind, ExprKind::Ident(tn) if tn == "Float32") =>
                        {
                            let av = eval_args(self, out);
                            let a0 = av.first().cloned().unwrap_or_else(|| "0".into());
                            return if self.target == ShaderTarget::Msl {
                                format!("as_type<float>((uint)({}))", a0)
                            } else {
                                format!("bitcast<f32>(u32({}))", a0)
                            };
                        }
                        "to_bits" if args.is_empty() => {
                            let recv = self.emit_expr(target, indent, None, out);
                            return if self.target == ShaderTarget::Msl {
                                format!("((int)as_type<uint>((float)({})))", recv)
                            } else {
                                format!("i32(bitcast<u32>(f32({})))", recv)
                            };
                        }
                        "exp" | "sqrt" | "rsqrt" | "cos" | "sin" | "tanh" | "abs" | "ln"
                            if args.is_empty() =>
                        {
                            let recv = self.emit_expr(target, indent, None, out);
                            let fn_out = match (field.as_str(), self.target) {
                                ("exp", _) => "exp",
                                ("sqrt", _) => "sqrt",
                                ("rsqrt", ShaderTarget::Msl) => "rsqrt",
                                ("rsqrt", ShaderTarget::Wgsl) => "inverseSqrt",
                                ("cos", _) => "cos",
                                ("sin", _) => "sin",
                                ("tanh", _) => "tanh",
                                ("ln", _) => "log",
                                _ => "abs",
                            };
                            return format!("{}({})", fn_out, recv);
                        }
                        "pow" if args.len() == 1 => {
                            let recv = self.emit_expr(target, indent, None, out);
                            let av = eval_args(self, out);
                            return format!("pow({}, {})", recv, av[0]);
                        }
                        "fma" if args.len() == 2 => {
                            let recv = self.emit_expr(target, indent, None, out);
                            let av = eval_args(self, out);
                            return format!("fma({}, {}, {})", recv, av[0], av[1]);
                        }
                        _ => {}
                    }
                }
                let callee_s = self.emit_expr(callee, indent, None, out);
                let av = eval_args(self, out);
                format!("{}({})", callee_s, av.join(", "))
            }
            _ => "0".into(),
        }
    }

    pub(super) fn emit_block_value_into(
        &mut self,
        blk: &Block,
        indent: usize,
        cty: &str,
        dst: &str,
        out: &mut String,
    ) {
        let saved_types = self.var_types.clone();
        let saved_rename = self.rename_env.clone();
        let saved_visible = self.visible_names.clone();
        for stmt in &blk.stmts {
            self.emit_stmt(stmt, indent, out);
        }
        if let Some(tail) = &blk.tail {
            if is_gpu_barrier_call(tail) {
                self.emit_expr_stmt(tail, indent, out);
            } else {
                let tv = self.emit_expr(tail, indent, Some(cty), out);
                let pad = " ".repeat(indent);
                out.push_str(&format!("{}{} = {};\n", pad, dst, tv));
            }
        }
        self.var_types = saved_types;
        self.rename_env = saved_rename;
        self.visible_names = saved_visible;
    }

    pub(super) fn emit_expr_value_into(
        &mut self,
        expr: &Expr,
        indent: usize,
        cty: &str,
        dst: &str,
        out: &mut String,
    ) {
        match &expr.kind {
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
                self.emit_block_value_into(b, indent, cty, dst, out);
            }
            ExprKind::If { cond, then_block, else_branch } if expr_has_stmts(expr) => {
                let pad = " ".repeat(indent);
                let c = self.emit_expr(cond, indent, Some("bool"), out);
                out.push_str(&format!("{}if ({}) {{\n", pad, c));
                self.emit_block_value_into(then_block, indent + 4, cty, dst, out);
                if let Some(eb) = else_branch {
                    out.push_str(&format!("{}}} else {{\n", pad));
                    self.emit_expr_value_into(eb, indent + 4, cty, dst, out);
                }
                out.push_str(&format!("{}}}\n", pad));
            }
            _ => {
                let ev = self.emit_expr(expr, indent, Some(cty), out);
                let pad = " ".repeat(indent);
                out.push_str(&format!("{}{} = {};\n", pad, dst, ev));
            }
        }
    }

    pub(super) fn emit_match_body(
        &mut self,
        scrutinee: &Expr,
        arms: &[MatchArm],
        indent: usize,
        result_dst: Option<(&str, &str)>,
        out: &mut String,
    ) {
        if arms.is_empty() {
            return;
        }
        let pad = " ".repeat(indent);
        let value = self.snapshot_match_value(scrutinee, indent, out);
        let matched = self.fresh_tmp("matched");
        self.emit_temp_decl(indent, "bool", &matched, out);
        for arm in arms {
            let mut alternatives = Vec::new();
            let mut bindings = Vec::new();
            for pattern in &arm.patterns {
                let mut conditions = Vec::new();
                value.pattern(pattern, &mut conditions, &mut bindings);
                if conditions.is_empty() {
                    alternatives.clear();
                    break;
                }
                alternatives.push(conditions.join(" && "));
            }
            let test = if alternatives.is_empty() {
                format!("!{matched}")
            } else {
                format!("!{matched} && ({})", alternatives.join(" || "))
            };
            out.push_str(&format!("{pad}if ({test}) {{\n"));
            let saved_types = self.var_types.clone();
            let saved_rename = self.rename_env.clone();
            let saved_visible = self.visible_names.clone();
            for (binding, ty, value) in bindings {
                let name = self.bind_local(&binding, ty.clone());
                match self.target {
                    ShaderTarget::Msl => out.push_str(&format!("{pad}    const {ty} {name} = {value};\n")),
                    ShaderTarget::Wgsl => out.push_str(&format!("{pad}    let {name} = {value};\n")),
                }
            }
            let mut body_indent = indent + 4;
            if let Some(guard) = &arm.guard {
                let guard = self.emit_expr(guard, body_indent, Some("bool"), out);
                out.push_str(&format!("{pad}    if ({guard}) {{\n"));
                body_indent += 4;
            }
            let body_pad = " ".repeat(body_indent);
            out.push_str(&format!("{body_pad}{matched} = true;\n"));
            if let Some((cty, dst)) = result_dst {
                self.emit_expr_value_into(&arm.body, body_indent, cty, dst, out);
            } else {
                self.emit_expr_stmt(&arm.body, body_indent, out);
            }
            if arm.guard.is_some() {
                out.push_str(&format!("{pad}    }}\n"));
            }
            self.var_types = saved_types;
            self.rename_env = saved_rename;
            self.visible_names = saved_visible;
            out.push_str(&format!("{pad}}}\n"));
        }
    }

    pub(super) fn emit_if_stmt(
        &mut self,
        cond: &Expr,
        then_block: &Block,
        else_branch: Option<&Expr>,
        indent: usize,
        out: &mut String,
    ) {
        let pad = " ".repeat(indent);
        let c = self.emit_expr(cond, indent, Some("bool"), out);
        out.push_str(&format!("{}if ({}) {{\n", pad, c));
        self.emit_block_scoped(then_block, indent + 4, out);
        self.emit_else_tail(else_branch, indent, out);
    }

    pub(super) fn emit_else_tail(&mut self, else_branch: Option<&Expr>, indent: usize, out: &mut String) {
        let pad = " ".repeat(indent);
        if let Some(eb) = else_branch {
            match &eb.kind {
                ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
                    out.push_str(&format!("{}}} else {{\n", pad));
                    self.emit_block_scoped(b, indent + 4, out);
                    out.push_str(&format!("{}}}\n", pad));
                }
                ExprKind::If {
                    cond: ec,
                    then_block: et,
                    else_branch: ee,
                } if !expr_has_stmts(ec) => {
                    let c = self.emit_expr(ec, indent, Some("bool"), out);
                    out.push_str(&format!("{}}} else if ({}) {{\n", pad, c));
                    self.emit_block_scoped(et, indent + 4, out);
                    self.emit_else_tail(ee.as_deref(), indent, out);
                }
                _ => {
                    out.push_str(&format!("{}}} else {{\n", pad));
                    self.emit_expr_stmt(eb, indent + 4, out);
                    out.push_str(&format!("{}}}\n", pad));
                }
            }
        } else {
            out.push_str(&format!("{}}}\n", pad));
        }
    }

    pub(super) fn emit_expr_stmt(&mut self, expr: &Expr, indent: usize, out: &mut String) {
        let pad = " ".repeat(indent);
        match &expr.kind {
            ExprKind::If { cond, then_block, else_branch } => {
                self.emit_if_stmt(cond, then_block, else_branch.as_deref(), indent, out);
            }
            ExprKind::Match { scrutinee, arms } => {
                self.emit_match_body(scrutinee, arms, indent, None, out);
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
                out.push_str(&format!("{}{{\n", pad));
                self.emit_block_scoped(b, indent + 4, out);
                out.push_str(&format!("{}}}\n", pad));
            }
            _ if is_gpu_barrier_call(expr) => match self.target {
                ShaderTarget::Msl => {
                    out.push_str(&format!("{}threadgroup_barrier(mem_flags::mem_threadgroup);\n", pad));
                }
                ShaderTarget::Wgsl => {
                    out.push_str(&format!("{}workgroupBarrier();\n", pad));
                }
            },
            _ => {
                let s = self.emit_expr(expr, indent, None, out);
                let is_value_builtin = matches!(
                    &expr.kind,
                    ExprKind::Call { callee, .. } if matches!(
                        &callee.kind,
                        ExprKind::Ident(f) if matches!(
                            f.as_str(),
                            "gpu_global_id_x"
                                | "gpu_global_id_y"
                                | "gpu_global_id_z"
                                | "gpu_local_id_x"
                                | "gpu_local_id_y"
                                | "gpu_local_id_z"
                                | "gpu_group_id_x"
                                | "gpu_group_id_y"
                                | "gpu_group_id_z"
                                | "gpu_lane_id"
                                | "gpu_simdgroup_id"
                                | "gpu_simd_sum"
                                | "gpu_simd_max"
                                | "gpu_u16_bits_to_f32"
                                | "gpu_u16_bits_to_f16"
                                | "gpu_u8_to_i8_f32"
                                | "gpu_fma"
                                | "gpu_exp"
                                | "gpu_sqrt"
                                | "gpu_rsqrt"
                                | "gpu_cos"
                                | "gpu_sin"
                                | "gpu_pow"
                                | "gpu_tanh"
                                | "max"
                                | "min"
                                | "abs"
                                | "sqrt"
                                | "clamp"
                        )
                    )
                );
                if matches!(&expr.kind, ExprKind::Call { .. }) && !is_value_builtin && s != "0" {
                    out.push_str(&format!("{}{};\n", pad, s));
                } else {
                    self.emit_discard(indent, &s, out);
                }
            }
        }
    }

    pub(super) fn emit_stmt(&mut self, stmt: &Stmt, indent: usize, out: &mut String) {
        let pad = " ".repeat(indent);
        match stmt {
            Stmt::Let { name, ty, value, is_mut, .. } => {
                // `let tile = gpu_shared_{f32,f16,i32,u32}(N)` -> MSL `threadgroup T tile[N];`
                if let ExprKind::Call { callee, args } = &value.kind {
                    if let ExprKind::Ident(s) = &callee.kind {
                        if let Some(kind) = SharedElemKind::from_builtin(s) {
                            if args.len() == 1 {
                                if let ExprKind::Int(sz) = &args[0].value.kind {
                                    let elem_t = map_gpu_scalar(kind.taut_scalar_name(), self.target);
                                    self.var_types.insert(name.clone(), elem_t.to_string());
                                    self.visible_names.insert(name.clone());
                                    if self.target == ShaderTarget::Msl {
                                        out.push_str(&format!(
                                            "{}threadgroup {} {}[{}];\n",
                                            pad,
                                            elem_t,
                                            name,
                                            (*sz).max(1)
                                        ));
                                    }
                                    return;
                                }
                            }
                        }
                    }
                    if matches!(&callee.kind, ExprKind::Ident(s) if s == "gpu_barrier") {
                        match self.target {
                            ShaderTarget::Msl => out.push_str(&format!(
                                "{}threadgroup_barrier(mem_flags::mem_threadgroup);\n",
                                pad
                            )),
                            ShaderTarget::Wgsl => {
                                out.push_str(&format!("{}workgroupBarrier();\n", pad));
                            }
                        }
                        return;
                    }
                }
                if name == "_" {
                    self.emit_expr_stmt(value, indent, out);
                    return;
                }
                // Fixed-size thread-private stack arrays: `var a = [0.0f32; 4]`, `var a Array[Float32, 4] = [0.0; 4]`,
                // or `let xs = [e0, e1, e2, e3]`.
                if let ExprKind::ArrayRepeat { value: init_expr, len } = &value.kind {
                    let count = (*len).max(1);
                    let elem_cty = match ty {
                        Some(TypeExpr::Array { elem, .. }) => map_type_name(elem, self.target),
                        _ => self.infer_expr_type(init_expr),
                    };
                    let init_val = self.emit_expr(init_expr, indent, Some(&elem_cty), out);
                    let init_ref = if is_pure_literal_expr(init_expr) {
                        init_val
                    } else {
                        self.emit_snapshot_const(indent, "arr_init", &elem_cty, &init_val, out)
                    };
                    let emit_name = self.bind_local(name, elem_cty.clone());
                    let is_zero_lit = is_zero_literal_expr(init_expr);
                    match self.target {
                        ShaderTarget::Msl => {
                            if count <= 16 {
                                let qual = if *is_mut { "" } else { "const " };
                                let elems = vec![init_ref; count].join(", ");
                                out.push_str(&format!(
                                    "{}{}{} {}[{}] = {{{}}};\n",
                                    pad, qual, elem_cty, emit_name, count, elems
                                ));
                            } else {
                                let idx_tmp = self.fresh_tmp("ai");
                                out.push_str(&format!("{}{} {}[{}];\n", pad, elem_cty, emit_name, count));
                                out.push_str(&format!(
                                    "{}for (int {idx} = 0; {idx} < {count}; {idx} += 1) {{ {arr}[{idx}] = {val}; }}\n",
                                    pad, idx = idx_tmp, count = count, arr = emit_name, val = init_ref
                                ));
                            }
                        }
                        ShaderTarget::Wgsl => {
                            let kw = if *is_mut { "var" } else { "let" };
                            if count <= 16 {
                                let elems = vec![init_ref; count].join(", ");
                                out.push_str(&format!(
                                    "{}{} {}: array<{}, {}> = array<{}, {}>({});\n",
                                    pad, kw, emit_name, elem_cty, count, elem_cty, count, elems
                                ));
                            } else if is_zero_lit {
                                out.push_str(&format!(
                                    "{}{} {}: array<{}, {}> = array<{}, {}>();\n",
                                    pad, kw, emit_name, elem_cty, count, elem_cty, count
                                ));
                            } else {
                                let idx_tmp = self.fresh_tmp("ai");
                                out.push_str(&format!(
                                    "{}var {}: array<{}, {}>;\n",
                                    pad, emit_name, elem_cty, count
                                ));
                                out.push_str(&format!(
                                    "{}for (var {idx}: i32 = 0; {idx} < {count}; {idx} += 1) {{ {arr}[{idx}] = {val}; }}\n",
                                    pad, idx = idx_tmp, count = count, arr = emit_name, val = init_ref
                                ));
                            }
                        }
                    }
                    return;
                }
                if let ExprKind::List(elems) = &value.kind {
                    if !elems.is_empty() {
                        let count = elems.len();
                        let elem_cty = match ty {
                            Some(TypeExpr::Array { elem, .. }) => map_type_name(elem, self.target),
                            _ => self.infer_expr_type(&elems[0]),
                        };
                        let mut rendered = Vec::with_capacity(count);
                        for el in elems {
                            rendered.push(self.emit_expr(el, indent, Some(&elem_cty), out));
                        }
                        let emit_name = self.bind_local(name, elem_cty.clone());
                        let joined = rendered.join(", ");
                        match self.target {
                            ShaderTarget::Msl => {
                                let qual = if *is_mut { "" } else { "const " };
                                out.push_str(&format!(
                                    "{}{}{} {}[{}] = {{{}}};\n",
                                    pad, qual, elem_cty, emit_name, count, joined
                                ));
                            }
                            ShaderTarget::Wgsl => {
                                let kw = if *is_mut { "var" } else { "let" };
                                out.push_str(&format!(
                                    "{}{} {}: array<{}, {}> = array<{}, {}>({});\n",
                                    pad, kw, emit_name, elem_cty, count, elem_cty, count, joined
                                ));
                            }
                        }
                        return;
                    }
                }
                let declared_cty = ty.as_ref().map(|t| map_type_name_with_aliases(t, self.target, &self.type_aliases));
                let rhs = self.emit_expr(value, indent, declared_cty.as_deref(), out);
                let inferred_cty = declared_cty
                    .clone()
                    .unwrap_or_else(|| self.infer_expr_type(value));
                let emit_name = self.bind_local(name, inferred_cty.clone());
                match self.target {
                    ShaderTarget::Msl => {
                        let qual = if *is_mut { "" } else { "const " };
                        out.push_str(&format!(
                            "{}{}{} {} = {};\n",
                            pad, qual, inferred_cty, emit_name, rhs
                        ));
                    }
                    ShaderTarget::Wgsl => {
                        let kw = if *is_mut { "var" } else { "let" };
                        if let Some(ct) = declared_cty {
                            out.push_str(&format!(
                                "{}{} {}: {} = {};\n",
                                pad, kw, emit_name, ct, rhs
                            ));
                        } else {
                            out.push_str(&format!("{}{} {} = {};\n", pad, kw, emit_name, rhs));
                        }
                    }
                }
            }
            Stmt::Assign { target: lhs, op, value, .. } => {
                let op_s = match op {
                    AssignOp::Set => "=",
                    AssignOp::AddSet => "+=",
                    AssignOp::SubSet => "-=",
                    AssignOp::MulSet => "*=",
                    AssignOp::DivSet => "/=",
                    AssignOp::BitAndSet => "&=",
                    AssignOp::BitOrSet => "|=",
                    AssignOp::BitXorSet => "^=",
                    AssignOp::ShlSet => "<<=",
                    AssignOp::ShrSet => ">>=",
                };
                if let ExprKind::Index { target: arr, index } = &lhs.kind {
                    let arr_s = self.emit_expr(arr, indent, None, out);
                    let mut idx_s = self.emit_expr(index, indent, None, out);
                    if expr_has_stmts(value) && !is_pure_literal_expr(index) {
                        let ity = self.infer_expr_type(index);
                        idx_s = self.emit_snapshot_const(indent, "idx", &ity, &idx_s, out);
                    }
                    let elem_ty = self.infer_expr_type(lhs);
                    let val_s = self.emit_expr(value, indent, Some(&elem_ty), out);
                    if self.target == ShaderTarget::Wgsl {
                        if let ExprKind::Ident(bname) = &arr.kind {
                            if self.bf16_bufs.get(bname).copied().unwrap_or(false) {
                                let bf_i = self.fresh_tmp("bfi");
                                let bf_w = self.fresh_tmp("bfw");
                                let bf_sh = self.fresh_tmp("bfsh");
                                let bf_mask = self.fresh_tmp("bfm");
                                let bf_old = self.fresh_tmp("bfo");
                                let bf_new = self.fresh_tmp("bfn");
                                let bf_v = self.fresh_tmp("bfv");
                                out.push_str(&format!("{pad}{{\n"));
                                out.push_str(&format!("{pad}    let {bf_i} = u32({idx_s});\n"));
                                out.push_str(&format!("{pad}    let {bf_w} = {bf_i} >> 1u;\n"));
                                out.push_str(&format!("{pad}    let {bf_sh} = ({bf_i} & 1u) * 16u;\n"));
                                out.push_str(&format!("{pad}    let {bf_mask} = ~(0xffffu << {bf_sh});\n"));
                                out.push_str(&format!("{pad}    let {bf_v} = f32({val_s});\n"));
                                out.push_str(&format!("{pad}    loop {{\n"));
                                out.push_str(&format!("{pad}        let {bf_old} = atomicLoad(&{arr_s}[{bf_w}]);\n"));
                                let rhs_val = match op {
                                    AssignOp::Set => bf_v.clone(),
                                    AssignOp::AddSet => format!("(taut_bf16_to_f32(({bf_old} >> {bf_sh}) & 0xffffu) + {bf_v})"),
                                    AssignOp::SubSet => format!("(taut_bf16_to_f32(({bf_old} >> {bf_sh}) & 0xffffu) - {bf_v})"),
                                    AssignOp::MulSet => format!("(taut_bf16_to_f32(({bf_old} >> {bf_sh}) & 0xffffu) * {bf_v})"),
                                    AssignOp::DivSet => format!("(taut_bf16_to_f32(({bf_old} >> {bf_sh}) & 0xffffu) / {bf_v})"),
                                    _ => bf_v.clone(),
                                };
                                out.push_str(&format!(
                                    "{pad}        let {bf_new} = ({bf_old} & {bf_mask}) | (taut_f32_to_bf16({rhs_val}) << {bf_sh});\n"
                                ));
                                out.push_str(&format!(
                                    "{pad}        if (atomicCompareExchangeWeak(&{arr_s}[{bf_w}], {bf_old}, {bf_new}).exchanged) {{ break; }}\n"
                                ));
                                out.push_str(&format!("{pad}    }}\n"));
                                out.push_str(&format!("{pad}}}\n"));
                                return;
                            }
                        }
                    }
                    out.push_str(&format!("{}{}[{}] {} {};\n", pad, arr_s, idx_s, op_s, val_s));
                } else {
                    let lhs_ty = self.infer_expr_type(lhs);
                    let lhs_s = self.emit_expr(lhs, indent, None, out);
                    let val_s = self.emit_expr(value, indent, Some(&lhs_ty), out);
                    out.push_str(&format!("{}{} {} {};\n", pad, lhs_s, op_s, val_s));
                }
            }
            Stmt::While { cond, body, .. } => {
                if !expr_has_stmts(cond) {
                    let c = self.emit_expr(cond, indent, Some("bool"), out);
                    out.push_str(&format!("{}while ({}) {{\n", pad, c));
                    self.emit_block_scoped(body, indent + 4, out);
                    out.push_str(&format!("{}}}\n", pad));
                } else {
                    out.push_str(&format!("{}while (true) {{\n", pad));
                    let c = self.emit_expr(cond, indent + 4, Some("bool"), out);
                    out.push_str(&format!("{}    if (!({})) {{\n{}        break;\n{}    }}\n", pad, c, pad, pad));
                    self.emit_block_scoped(body, indent + 4, out);
                    out.push_str(&format!("{}}}\n", pad));
                }
            }
            Stmt::For { binding, iter, step, body, .. } => {
                if let (ForBinding::Ident(vname), ExprKind::Range { start, end }) =
                    (binding, &iter.kind)
                {
                    let int_ty = map_gpu_scalar("Int32", self.target).to_string();
                    let s_val = self.emit_expr(start, indent, Some(&int_ty), out);
                    let s_val = if is_pure_literal_expr(start) {
                        s_val
                    } else {
                        self.emit_snapshot_const(indent, "start", &int_ty, &s_val, out)
                    };
                    let e_val = self.emit_expr(end, indent, Some(&int_ty), out);
                    let end_tmp = self.emit_snapshot_const(indent, "end", &int_ty, &e_val, out);
                    let step_str = if let Some(se) = step {
                        let st_v = self.emit_expr(se, indent, Some(&int_ty), out);
                        if is_pure_literal_expr(se) {
                            st_v
                        } else {
                            self.emit_snapshot_const(indent, "step", &int_ty, &st_v, out)
                        }
                    } else {
                        "1".into()
                    };
                    let saved_types = self.var_types.clone();
                    let saved_rename = self.rename_env.clone();
                    let saved_visible = self.visible_names.clone();
                    let emit_v = self.bind_local(vname, int_ty.clone());
                    match self.target {
                        ShaderTarget::Msl => {
                            out.push_str(&format!(
                                "{}for ({} {} = {}; {} < {}; {} += {}) {{\n",
                                pad, int_ty, emit_v, s_val, emit_v, end_tmp, emit_v, step_str
                            ));
                        }
                        ShaderTarget::Wgsl => {
                            out.push_str(&format!(
                                "{}for (var {}: {} = {}; {} < {}; {} += {}) {{\n",
                                pad, emit_v, int_ty, s_val, emit_v, end_tmp, emit_v, step_str
                            ));
                        }
                    }
                    self.emit_block_scoped(body, indent + 4, out);
                    out.push_str(&format!("{}}}\n", pad));
                    self.var_types = saved_types;
                    self.rename_env = saved_rename;
                    self.visible_names = saved_visible;
                }
            }
            Stmt::Expr { expr, .. } => {
                self.emit_expr_stmt(expr, indent, out);
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    let vs = self.emit_expr(v, indent, None, out);
                    out.push_str(&format!("{}return {};\n", pad, vs));
                } else {
                    out.push_str(&format!("{}return;\n", pad));
                }
            }
            Stmt::Break { .. } => out.push_str(&format!("{}break;\n", pad)),
            Stmt::Continue { .. } => out.push_str(&format!("{}continue;\n", pad)),
            _ => {}
        }
    }

    pub(super) fn emit_block_scoped(&mut self, blk: &Block, indent: usize, out: &mut String) {
        let saved_types = self.var_types.clone();
        let saved_rename = self.rename_env.clone();
        let saved_visible = self.visible_names.clone();
        for stmt in &blk.stmts {
            self.emit_stmt(stmt, indent, out);
        }
        if let Some(tail) = &blk.tail {
            self.emit_expr_stmt(tail, indent, out);
        }
        self.var_types = saved_types;
        self.rename_env = saved_rename;
        self.visible_names = saved_visible;
    }

    pub(super) fn emit_block_inline(&mut self, blk: &Block, indent: usize, out: &mut String) {
        for stmt in &blk.stmts {
            self.emit_stmt(stmt, indent, out);
        }
        if let Some(tail) = &blk.tail {
            self.emit_expr_stmt(tail, indent, out);
        }
    }
}

