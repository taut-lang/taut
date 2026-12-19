use super::*;

#[inline]
pub(super) fn fn_has_self_receiver(m: &FnDecl) -> bool {
    m.params.first().is_some_and(|p| p.name == "self")
}

impl CheckerCtx {
    pub(super) fn type_implements(&self, ty: &TypeExpr, iface_name: &str) -> bool {
        let base = self.resolve_base_type(ty);
        match &base {
            TypeExpr::Dyn { interface, .. } => self
                .expand_supertraits(&[interface.clone()])
                .iter()
                .any(|b| b == iface_name),
            TypeExpr::Tuple(elems, _) => {
                matches!(iface_name, "PartialEq" | "Eq" | "Hash" | "Display" | "Pod")
                    && elems.iter().all(|e| self.type_implements(e, iface_name))
            }
            TypeExpr::Named { name, args, .. } => {
                if name == "Any" {
                    return true;
                }
                if self.defs.interface_impls.contains(&(iface_name.to_string(), name.clone())) {
                    return true;
                }
                if let TypeExpr::Named { name: orig, .. } = ty {
                    if self.defs.interface_impls.contains(&(iface_name.to_string(), orig.clone())) {
                        return true;
                    }
                }
                if let Some(bounds) = self.fn_state.cur_type_param_bounds.get(name) {
                    let all_bounds = self.expand_supertraits(bounds);
                    if all_bounds.iter().any(|b| b == iface_name) {
                        return true;
                    }
                }
                if let Some((ta, _)) = self.distinct_type_info(&base) {
                    if ta.has_distinct_derive(iface_name) {
                        return true;
                    }
                    let derives = ta.distinct_derives();
                    return self
                        .expand_supertraits(&derives)
                        .iter()
                        .any(|b| b == iface_name);
                }
                if matches!(iface_name, "PartialEq" | "Eq" | "Hash" | "Display") {
                    if matches!(
                        name.as_str(),
                        "Option" | "List" | "GhostSeq" | "GhostSet" | "GhostMultiset"
                    ) {
                        return args.first().map_or(true, |a| self.type_implements(a, iface_name));
                    }
                    if name == "Result" || name == "GhostMap" {
                        let ok_ok = args.first().map_or(true, |a| self.type_implements(a, iface_name));
                        let err_ok = args.get(1).map_or(true, |a| self.type_implements(a, iface_name));
                        return ok_ok && err_ok;
                    }
                    if matches!(iface_name, "PartialEq" | "Eq")
                        && let Some(en) = self.defs.enums.get(name)
                    {
                        if iface_name == "PartialEq" {
                            return true;
                        }
                        // For `Eq`, enums without float payloads satisfy total equivalence.
                        let has_float_payload = en.variants.iter().any(|v| {
                            v.fields.iter().any(|ft| self.is_float_ty(&ft.ty))
                        });
                        if !has_float_payload {
                            return true;
                        }
                    }
                }
                false
            }
            _ => false,
        }
    }

    pub(super) fn builtin_structural_method_ret(&self, recv_ty: &TypeExpr, field: &str, arity: usize) -> Option<TypeExpr> {
        let base = self.resolve_base_type(recv_ty);
        if let TypeExpr::Named { name, args, .. } = &base {
            match name.as_str() {
                "GhostSeq" => {
                    let elem = args.first().cloned().unwrap_or_else(|| named_ty("Int"));
                    return match (field, arity) {
                        ("push", 1) | ("set", 2) | ("concat", 1) | ("slice", 2) => Some(base.clone()),
                        ("get", 1) => Some(elem),
                        ("len", 0) => Some(named_ty("Int")),
                        _ => None,
                    };
                }
                "GhostMap" => {
                    let val = args.get(1).cloned().unwrap_or_else(|| named_ty("Int"));
                    return match (field, arity) {
                        ("insert", 2) | ("remove", 1) => Some(base.clone()),
                        ("get", 1) => Some(val),
                        ("contains", 1) => Some(named_ty("Bool")),
                        ("len", 0) => Some(named_ty("Int")),
                        _ => None,
                    };
                }
                "GhostSet" => {
                    return match (field, arity) {
                        ("insert", 1) | ("remove", 1) | ("union", 1) | ("intersect", 1) => {
                            Some(base.clone())
                        }
                        ("contains", 1) | ("subset", 1) => Some(named_ty("Bool")),
                        ("len", 0) => Some(named_ty("Int")),
                        _ => None,
                    };
                }
                "GhostMultiset" => {
                    return match (field, arity) {
                        ("insert", 1) | ("remove", 1) | ("union", 1) => Some(base.clone()),
                        ("count", 1) | ("len", 0) => Some(named_ty("Int")),
                        _ => None,
                    };
                }
                _ => {}
            }
        }
        if let Some((_, base_ty)) = self.distinct_type_info(&base) {
            return match (field, arity) {
                ("raw", 0) => Some(base_ty),
                ("display" | "to_s", 0) if self.type_implements(recv_ty, "Display") => {
                    Some(named_ty("Text"))
                }
                ("hash", 0) if self.type_implements(recv_ty, "Hash") => Some(named_ty("Int")),
                ("eq" | "ne", 1) if self.type_implements(recv_ty, "PartialEq") || self.type_implements(recv_ty, "Eq") => Some(named_ty("Bool")),
                ("cmp", 1) if self.type_implements(recv_ty, "Ord") => Some(named_ty("Int")),
                _ => None,
            };
        }
        let is_structural_ty = match &base {
            TypeExpr::Tuple(_, _) => true,
            TypeExpr::Named { name, .. } => {
                name == "Bool"
                    || name == "Text"
                    || name == "Bytes"
                    || name == "Option"
                    || name == "List"
                    || name == "Result"
                    || self.is_int_type_name(name)
                    || self.is_float_type_name(name)
            }
            _ => false,
        };
        if !is_structural_ty {
            return None;
        }
        match (field, arity) {
            ("display" | "to_s", 0) if self.type_implements(recv_ty, "Display") => {
                Some(named_ty("Text"))
            }
            ("hash", 0) if self.type_implements(recv_ty, "Hash") => Some(named_ty("Int")),
            ("eq" | "ne", 1) if self.type_implements(recv_ty, "PartialEq") || self.type_implements(recv_ty, "Eq") => Some(named_ty("Bool")),
            ("cmp", 1) if self.type_implements(recv_ty, "Ord") => Some(named_ty("Int")),
            _ => None,
        }
    }

    pub(super) fn is_object_safe(&self, iface_name: &str) -> Result<(), String> {
        let Some(iface) = self.defs.interfaces.get(iface_name) else {
            return Err(format!("unknown trait `{}`", iface_name));
        };
        for m in &iface.methods {
            if m.is_verify_law() {
                continue;
            }
            if !m.params.first().is_some_and(|p| p.name == "self") {
                return Err(format!(
                    "trait `{}` is not object-safe: method `{}` has no `self` receiver",
                    iface_name, m.name
                ));
            }
            if !m.type_params.is_empty() {
                return Err(format!(
                    "trait `{}` is not object-safe: method `{}` has generic type parameters",
                    iface_name, m.name
                ));
            }
            for p in m.params.iter().skip(1) {
                if p.ty.display_name().contains("Self") {
                    return Err(format!(
                        "trait `{}` is not object-safe: parameter `{}` of `{}` mentions `Self`",
                        iface_name, p.name, m.name
                    ));
                }
            }
            if let Some(rt) = &m.ret_ty {
                if rt.display_name().contains("Self") {
                    return Err(format!(
                        "trait `{}` is not object-safe: return type of `{}` mentions `Self`",
                        iface_name, m.name
                    ));
                }
            }
        }
        Ok(())
    }

    pub(super) fn check_dyn_type_valid(&mut self, ty: &TypeExpr, span: Span) {
        match ty {
            TypeExpr::Dyn { interface, args, .. } => {
                if !self.defs.interfaces.contains_key(interface) {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0500".into(),
                        message: format!("unknown trait `{}` in `dyn {}`", interface, interface),
                        span,
                        notes: vec![],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                } else if let Err(reason) = self.is_object_safe(interface) {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0506".into(),
                        message: reason,
                        span,
                        notes: vec!["use static generic constraint `[T Interface]` instead of `dyn Interface`".into()],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }
                for a in args {
                    self.check_dyn_type_valid(a, span);
                }
            }
            TypeExpr::Named { args, .. } => {
                for a in args {
                    self.check_dyn_type_valid(a, span);
                }
            }
            TypeExpr::Tuple(es, _) => {
                for e in es {
                    self.check_dyn_type_valid(e, span);
                }
            }
            TypeExpr::Fn { params, ret, .. } => {
                for p in params {
                    self.check_dyn_type_valid(p, span);
                }
                if let Some(r) = ret {
                    self.check_dyn_type_valid(r, span);
                }
            }
            TypeExpr::Array { elem, .. } => {
                self.check_dyn_type_valid(elem, span);
            }
        }
    }

    pub(super) fn resolve_method_candidates(&self, recv_ty: &TypeExpr, method_name: &str) -> Vec<FnDecl> {
        let base = self.resolve_base_type(recv_ty);
        match &base {
            TypeExpr::Dyn { interface, .. } => {
                for b in self.expand_supertraits(&[interface.clone()]) {
                    if let Some(idecl) = self.defs.interfaces.get(&b) {
                        if let Some(m) = idecl.methods.iter().find(|m| m.name == method_name) {
                            return vec![iface_method_to_fn_decl(m, recv_ty)];
                        }
                    }
                }
                Vec::new()
            }
            TypeExpr::Named { name, args, .. } => {
                // 1. Bounded generic type parameter `T` -> check bound interfaces & supertraits
                if let Some(bounds) = self.fn_state.cur_type_param_bounds.get(name) {
                    for b in self.expand_supertraits(bounds) {
                        if let Some(idecl) = self.defs.interfaces.get(&b) {
                            if let Some(m) = idecl.methods.iter().find(|m| m.name == method_name) {
                                return vec![iface_method_to_fn_decl(m, recv_ty)];
                            }
                        }
                    }
                }
                let mut static_fallback: Vec<FnDecl> = Vec::new();
                // 2. Inherent method(s) on exact or base type name
                let lookup_names: Vec<String> = match recv_ty {
                    TypeExpr::Named { name: orig, .. } if orig != name => {
                        vec![orig.clone(), name.clone()]
                    }
                    _ => vec![name.clone()],
                };
                for tn in &lookup_names {
                    if let Some(list) = self.defs.inherent_methods.get(&(tn.clone(), method_name.to_string())) {
                        if !list.is_empty() {
                            let insts: Vec<FnDecl> = list
                                .iter()
                                .map(|m| self.instantiate_container_method(m, tn, args))
                                .collect();
                            let self_insts: Vec<FnDecl> = insts
                                .iter()
                                .filter(|m| fn_has_self_receiver(m))
                                .cloned()
                                .collect();
                            if !self_insts.is_empty() {
                                return self_insts;
                            }
                            if static_fallback.is_empty() {
                                static_fallback = insts;
                            }
                        }
                    }
                }
                // 3. Interface impl method(s) on concrete type (keep first impl per distinct param signature,
                //    preserving first-impl precedence while allowing parameterized impls like `From[E1]` + `From[E2]`)
                for tn in &lookup_names {
                    if let Some(list) = self.defs.impl_methods.get(&(tn.clone(), method_name.to_string())) {
                        if !list.is_empty() {
                            let mut seen_sigs: BTreeSet<Vec<String>> = BTreeSet::new();
                            let mut out = Vec::new();
                            for (_, m) in list {
                                let inst = self.instantiate_container_method(m, tn, args);
                                let sig: Vec<String> = inst
                                    .params
                                    .iter()
                                    .map(|p| self.resolve_base_type(&p.ty).display_name())
                                    .collect();
                                if seen_sigs.insert(sig) {
                                    out.push(inst);
                                }
                            }
                            let self_out: Vec<FnDecl> = out
                                .iter()
                                .filter(|m| fn_has_self_receiver(m))
                                .cloned()
                                .collect();
                            if !self_out.is_empty() {
                                return self_out;
                            }
                            if static_fallback.is_empty() {
                                static_fallback = out;
                            }
                        }
                    }
                }
                // 4. Built-in core container methods (available without `import std.core as ops`)
                if let Some(m) = self.builtin_core_container_method(name, args, method_name) {
                    return vec![m];
                }
                static_fallback
            }
            TypeExpr::Array { .. } => {
                if let Some(m) = self.builtin_core_container_method("Array", &[base.clone()], method_name) {
                    return vec![m];
                }
                Vec::new()
            }
            _ => Vec::new(),
        }
    }

    fn record_has_callable_field(&self, recv_ty: &TypeExpr, field: &str) -> bool {
        let base = self.resolve_base_type(recv_ty);
        let TypeExpr::Named { name, .. } = base else {
            return false;
        };
        let Some(rec) = self.defs.records.get(&name) else {
            return false;
        };
        let Some(fdecl) = rec.fields.iter().find(|f| f.name == field) else {
            return false;
        };
        let fbase = self.resolve_base_type(&fdecl.ty);
        matches!(fbase, TypeExpr::Fn { .. })
            || self
                .resolve_method_candidates(&fdecl.ty, "call")
                .iter()
                .any(fn_has_self_receiver)
    }


    pub(super) fn cur_file_enforces_intrinsic_firewall(&self, span: Span) -> bool {
        let fid = if span.file_id != 0 {
            span.file_id as usize
        } else {
            self.fn_state.cur_file_id as usize
        };
        let Some(path) = self.defs.source_files.get(fid) else {
            return false;
        };
        if path.is_empty() || path.starts_with('<') {
            return false;
        }
        let norm = path.replace('\\', "/");
        if norm.starts_with("std/") || norm.contains("/std/") {
            return false;
        }
        if norm.starts_with("examples/bootstrap/") || norm.contains("/examples/bootstrap/") {
            return false;
        }
        if norm.starts_with("packages/taut-rt/")
            || norm.contains("/packages/taut-rt/")
            || norm.starts_with("packages/taut-rt-core/")
            || norm.contains("/packages/taut-rt-core/")
            || norm.starts_with("packages/taut-gpu/")
            || norm.contains("/packages/taut-gpu/")
            || norm.starts_with("packages/taut-nn/")
            || norm.contains("/packages/taut-nn/")
            || norm.starts_with("packages/taut-ai/")
            || norm.contains("/packages/taut-ai/")
            || norm.starts_with("packages/taut-db/")
            || norm.contains("/packages/taut-db/")
            || norm.starts_with("packages/taut-objc/")
            || norm.contains("/packages/taut-objc/")
        {
            return false;
        }
        true
    }

    pub(super) fn resolve_method_sig(&self, recv_ty: &TypeExpr, method_name: &str) -> Option<FnDecl> {
        self.resolve_method_candidates(recv_ty, method_name)
            .into_iter()
            .find(fn_has_self_receiver)
    }

    pub(super) fn resolve_assoc_method_candidates(&self, type_name: &str, method_name: &str) -> Vec<FnDecl> {
        if let Some(bounds) = self.fn_state.cur_type_param_bounds.get(type_name) {
            for b in self.expand_supertraits(bounds) {
                if let Some(idecl) = self.defs.interfaces.get(&b) {
                    if let Some(m) = idecl.methods.iter().find(|m| m.name == method_name) {
                        return vec![iface_method_to_fn_decl(m, &named_ty(type_name))];
                    }
                }
            }
        }
        if let Some(list) = self
            .defs.inherent_methods
            .get(&(type_name.to_string(), method_name.to_string()))
        {
            if !list.is_empty() {
                return list.clone();
            }
        }
        if let Some(list) = self
            .defs.impl_methods
            .get(&(type_name.to_string(), method_name.to_string()))
        {
            if !list.is_empty() {
                let mut seen_sigs: BTreeSet<Vec<String>> = BTreeSet::new();
                let mut out = Vec::new();
                for (_, m) in list {
                    let sig: Vec<String> = m
                        .params
                        .iter()
                        .map(|p| self.resolve_base_type(&p.ty).display_name())
                        .collect();
                    if seen_sigs.insert(sig) {
                        out.push(m.clone());
                    }
                }
                return out;
            }
        }
        self.builtin_core_assoc_method(type_name, method_name)
    }

    pub(super) fn expand_supertraits(&self, bounds: &[String]) -> Vec<String> {
        let mut out = Vec::new();
        let mut seen = BTreeSet::new();
        let mut queue: Vec<String> = bounds.to_vec();
        while let Some(b) = queue.pop() {
            if seen.insert(b.clone()) {
                out.push(b.clone());
                if let Some(idecl) = self.defs.interfaces.get(&b) {
                    for sup in &idecl.supertraits {
                        let sname = type_head_name(sup);
                        if !seen.contains(&sname) {
                            queue.push(sname);
                        }
                    }
                }
            }
        }
        out
    }

    pub(super) fn has_from_impl(&self, dst: &TypeExpr, src: &TypeExpr) -> bool {
        let bd = self.resolve_base_type(dst);
        let bs = self.resolve_base_type(src);
        self.defs.from_impls.contains(&(dst.display_name(), src.display_name()))
            || self.defs.from_impls.contains(&(bd.display_name(), bs.display_name()))
            || self.defs.from_impls.contains(&(type_head_name(&bd), type_head_name(&bs)))
    }

    /// Strictly single-hop lookup of `impl From[src] for dst` returning `(FnDecl, resolved_sym)`.
    pub(super) fn lookup_from_impl_decl(&self, dst: &TypeExpr, src: &TypeExpr) -> Option<(FnDecl, String)> {
        let bd = self.resolve_base_type(dst);
        let bs = self.resolve_base_type(src);
        self.defs
            .from_impl_decls
            .get(&(dst.display_name(), src.display_name()))
            .or_else(|| self.defs.from_impl_decls.get(&(bd.display_name(), bs.display_name())))
            .or_else(|| self.defs.from_impl_decls.get(&(type_head_name(&bd), type_head_name(&bs))))
            .cloned()
    }

    /// Strictly single-hop lookup of `impl TryFrom[src] for dst` returning `(FnDecl, resolved_sym)`.
    pub(super) fn lookup_try_from_impl_decl(&self, dst: &TypeExpr, src: &TypeExpr) -> Option<(FnDecl, String)> {
        let bd = self.resolve_base_type(dst);
        let bs = self.resolve_base_type(src);
        self.defs
            .try_from_impl_decls
            .get(&(dst.display_name(), src.display_name()))
            .or_else(|| self.defs.try_from_impl_decls.get(&(bd.display_name(), bs.display_name())))
            .or_else(|| self.defs.try_from_impl_decls.get(&(type_head_name(&bd), type_head_name(&bs))))
            .cloned()
    }

    /// Detects whether a 2-hop transitive chain `src -> mid -> dst` exists in `from_impls`
    /// solely to emit a clear diagnostic explaining why multi-hop promotion is rejected.
    pub(super) fn find_two_hop_from_chain(&self, dst: &TypeExpr, src: &TypeExpr) -> Option<String> {
        let bs = self.resolve_base_type(src);
        let bd = self.resolve_base_type(dst);
        let s_keys = [src.display_name(), bs.display_name(), type_head_name(&bs)];
        let d_keys = [dst.display_name(), bd.display_name(), type_head_name(&bd)];
        for (mid, s) in self.defs.from_impls.iter() {
            if s_keys.iter().any(|k| k == s)
                && d_keys.iter().any(|dk| self.defs.from_impls.contains(&(dk.clone(), mid.clone())))
            {
                return Some(mid.clone());
            }
        }
        None
    }

    /// Detects whether a 2-hop transitive chain `src -> mid -> dst` exists in `try_from_impls`.
    pub(super) fn find_two_hop_try_from_chain(&self, dst: &TypeExpr, src: &TypeExpr) -> Option<String> {
        let bs = self.resolve_base_type(src);
        let bd = self.resolve_base_type(dst);
        let s_keys = [src.display_name(), bs.display_name(), type_head_name(&bs)];
        let d_keys = [dst.display_name(), bd.display_name(), type_head_name(&bd)];
        for (mid, s) in self.defs.try_from_impls.iter() {
            if s_keys.iter().any(|k| k == s)
                && d_keys.iter().any(|dk| self.defs.try_from_impls.contains(&(dk.clone(), mid.clone())))
            {
                return Some(mid.clone());
            }
        }
        None
    }

    /// Returns `true` iff `dst_ty` is a non-primitive target requiring `impl TryFrom[S] for dst_ty`
    /// for `.as?(dst_ty)` (scalars, Bool/Ptr/CStr/bitfields, refinements, and nominal `type`s are built-in).
    pub(super) fn is_non_prim_try_cast_target(&self, dst_ty: &TypeExpr) -> bool {
        let db = self.resolve_base_type(dst_ty);
        let is_prim_or_ref = self.scalar_kind_of_ty(&db).is_some()
            || matches!(
                &db,
                TypeExpr::Named { name, .. }
                    if matches!(name.as_str(), "Bool" | "Ptr" | "MutPtr" | "CStr" | "Any")
                        || self.defs.bitfields.contains_key(name)
            )
            || self.fn_state.cur_type_params.contains(&type_head_name(&db));
        !is_prim_or_ref
    }

    pub(super) fn has_any_from_impl_for_src(&self, src: &TypeExpr) -> bool {
        let bs = self.resolve_base_type(src);
        let s1 = src.display_name();
        let s2 = bs.display_name();
        let s3 = type_head_name(&bs);
        self.defs.from_impls
            .iter()
            .any(|(_, s)| s == &s1 || s == &s2 || s == &s3)
    }

    pub(super) fn unique_from_target_for_src(&self, src: &TypeExpr) -> Option<TypeExpr> {
        let bs = self.resolve_base_type(src);
        let s1 = src.display_name();
        let s2 = bs.display_name();
        let s3 = type_head_name(&bs);
        let mut exact: Vec<String> = self
            .defs.from_impls
            .iter()
            .filter(|(_, s)| s == &s1 || s == &s2)
            .map(|(d, _)| d.clone())
            .collect();
        exact.sort();
        exact.dedup();
        if exact.len() == 1 {
            return Some(named_ty(&exact[0]));
        }
        let mut head: Vec<String> = self
            .defs.from_impls
            .iter()
            .filter(|(_, s)| s == &s3)
            .map(|(d, _)| d.clone())
            .collect();
        head.sort();
        head.dedup();
        if head.len() == 1 {
            return Some(named_ty(&head[0]));
        }
        None
    }

    pub(super) fn match_overload_arg_rank(
        &self,
        param_ty: &TypeExpr,
        arg_expr: &Expr,
        cand_tps: &[String],
        cand_eff_params: &[String],
        unify_map: &mut BTreeMap<String, TypeExpr>,
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> Option<u8> {
        let natural_ty = self.infer_expr_type(arg_expr, var_types);
        let natural_base = self.resolve_base_type(&natural_ty);
        // Generic parameter match
        if let TypeExpr::Named { name, args, .. } = param_ty {
            if args.is_empty() && cand_tps.contains(name) {
                if natural_base.display_name() != "Any" {
                    if let Some(prev) = unify_map.get(name) {
                        if !self.types_compatible(prev, &natural_base) {
                            return None;
                        }
                    } else {
                        unify_map.insert(name.clone(), natural_base);
                    }
                }
                return Some(0);
            }
        }
        // Container/compound type containing candidate type parameters (e.g. `List[T]`)
        let uses_cand_tp = !cand_tps.is_empty() && {
            fn contains_tp(ty: &TypeExpr, tps: &[String]) -> bool {
                match ty {
                    TypeExpr::Named { name, args, .. } => {
                        (args.is_empty() && tps.contains(name))
                            || args.iter().any(|a| contains_tp(a, tps))
                    }
                    TypeExpr::Dyn { args, .. } => args.iter().any(|a| contains_tp(a, tps)),
                    TypeExpr::Tuple(es, _) => es.iter().any(|e| contains_tp(e, tps)),
                    TypeExpr::Fn { params, ret, .. } => {
                        params.iter().any(|p| contains_tp(p, tps))
                            || ret.as_deref().is_some_and(|r| contains_tp(r, tps))
                    }
                    TypeExpr::Array { elem, .. } => contains_tp(elem, tps),
                }
            }
            contains_tp(param_ty, cand_tps)
        };
        if uses_cand_tp {
            let mut local_unify = unify_map.clone();
            self.unify_type_pattern(param_ty, &natural_base, cand_tps, &mut local_unify);
            let inst_tp = subst_type_expr(param_ty, &local_unify);
            let mut eff_unify = BTreeMap::new();
            if !cand_eff_params.is_empty() {
                for ep in cand_eff_params {
                    eff_unify.entry(ep.clone()).or_default();
                }
                unify_effect_pattern(&inst_tp, &natural_base, cand_eff_params, &mut eff_unify);
            }
            let inst_p = subst_type_expr_effects(&inst_tp, &eff_unify);
            let hinted_ty = self.infer_expr_type_expected(arg_expr, Some(&inst_p), var_types);
            if self.types_compatible(&inst_p, &hinted_ty) {
                *unify_map = local_unify;
                return Some(0);
            }
            return None;
        }
        // Concrete parameter type: compare erased base type keys first for Exact match (rank 2)
        let p_key = erased_type_key(param_ty, &self.defs.type_aliases);
        let a_key = erased_type_key(&natural_base, &self.defs.type_aliases);
        if natural_base.display_name() != "Any" && !a_key.contains("_Any") && p_key == a_key {
            return Some(2);
        }
        // Fallback: expected-type-directed inference (e.g. `[]` -> `List[Int]`, `None` -> `Option[T]`,
        // `42` -> `Int8`, `dyn Interface` coercion, or lambda inference) gives Compatible match (rank 1).
        let mut eff_unify = BTreeMap::new();
        if !cand_eff_params.is_empty() {
            for ep in cand_eff_params {
                eff_unify.entry(ep.clone()).or_default();
            }
            unify_effect_pattern(param_ty, &natural_base, cand_eff_params, &mut eff_unify);
        }
        let eff_param_ty = subst_type_expr_effects(param_ty, &eff_unify);
        let hinted_ty = self.infer_expr_type_expected(arg_expr, Some(&eff_param_ty), var_types);
        if self.types_compatible(&eff_param_ty, &hinted_ty) {
            return Some(1);
        }
        None
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn select_overload(
        &self,
        label: &str,
        cands: &[FnDecl],
        has_self: bool,
        type_args: &[TypeExpr],
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
        span: Span,
    ) -> Result<FnDecl, Diagnostic> {
        if cands.len() == 1 {
            if has_self && !fn_has_self_receiver(&cands[0]) {
                return Err(Diagnostic {
                    code: "E0205".into(),
                    message: format!(
                        "associated function `{}` has no `self` parameter; call it as `{}(...)` instead of on an instance",
                        label, label
                    ),
                    span,
                    notes: vec![format!(
                        "associated functions without `self` must be called on the type (`{}(...)`)",
                        label
                    )],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
            return Ok(cands[0].clone());
        }
        // Score each matching candidate with a rank vector aligned to explicitly passed `args[0..args.len()]`
        let mut matches: Vec<(FnDecl, Vec<u8>)> = Vec::new();
        for cand in cands {
            let cand_has_self = cand.params.first().is_some_and(|p| p.name == "self");
            if has_self && !cand_has_self {
                continue;
            }
            let explicit_params = if has_self {
                &cand.params[1..]
            } else {
                &cand.params[..]
            };
            if !type_args.is_empty() && type_args.len() > cand.type_params.len() {
                continue;
            }
            // Pre-substitute explicit `type_args` if provided
            let mut pre_subst = BTreeMap::new();
            for (tp, ta) in cand.type_params.iter().zip(type_args.iter()) {
                pre_subst.insert(tp.clone(), ta.clone());
            }
            let eff_params: Vec<ParamDecl> = if pre_subst.is_empty() {
                explicit_params.to_vec()
            } else {
                explicit_params
                    .iter()
                    .map(|p| {
                        let mut p2 = p.clone();
                        p2.ty = subst_type_expr(&p.ty, &pre_subst);
                        p2
                    })
                    .collect()
            };
            let rem_tps: Vec<String> = cand
                .type_params
                .iter()
                .filter(|tp| !pre_subst.contains_key(*tp))
                .cloned()
                .collect();

            // Verify arity + named + default binding
            if resolve_call_args(&eff_params, args, span).is_err() {
                continue;
            }

            // Compute call-order rank for each explicitly passed arg
            let has_var = eff_params.last().is_some_and(|p| p.is_variadic);
            let fixed_n = if has_var {
                eff_params.len() - 1
            } else {
                eff_params.len()
            };
            let cand_eff_params = cand.effect_params();
            let mut ranks = Vec::with_capacity(args.len() + 1);
            let mut unify_map = BTreeMap::new();
            let mut ok = true;
            let mut next_pos = 0usize;
            for a in args {
                let p_ty_opt: Option<&TypeExpr> = if let Some(ref k) = a.name {
                    eff_params[..fixed_n]
                        .iter()
                        .find(|p| p.name == *k)
                        .map(|p| &p.ty)
                } else if next_pos < fixed_n {
                    let idx = next_pos;
                    next_pos += 1;
                    eff_params.get(idx).map(|p| &p.ty)
                } else if has_var {
                    eff_params.get(fixed_n).map(|p| &p.ty)
                } else {
                    None
                };
                let Some(pty) = p_ty_opt else {
                    ok = false;
                    break;
                };
                if let Some(rank) = self.match_overload_arg_rank(
                    pty,
                    &a.value,
                    &rem_tps,
                    &cand_eff_params,
                    &mut unify_map,
                    var_types,
                ) {
                    ranks.push(rank);
                } else {
                    ok = false;
                    break;
                }
            }
            if ok {
                // Non-variadic exact arity overload strictly preferred over variadic overload!
                ranks.push(if has_var { 0 } else { 1 });
                matches.push((cand.clone(), ranks));
            }
        }

        if matches.is_empty() {
            let arg_ty_str: Vec<String> = args
                .iter()
                .map(|a| {
                    let ty = self.infer_expr_type(&a.value, var_types).display_name();
                    if let Some(ref k) = a.name {
                        format!("{}={}", k, ty)
                    } else {
                        ty
                    }
                })
                .collect();
            let notes: Vec<String> = cands
                .iter()
                .map(|c| format!("candidate: `{}{}`", label, format_overload_param_sig(&c.params)))
                .collect();
            return Err(Diagnostic {
                code: "E0202".into(),
                message: format!(
                    "no matching overload for `{}` with arguments `({})`",
                    label,
                    arg_ty_str.join(", ")
                ),
                span,
                notes,
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
        }

        // Keep only non-dominated maximal candidates
        let mut best: Vec<usize> = Vec::new();
        for i in 0..matches.len() {
            let dominated = (0..matches.len()).any(|j| {
                if i == j {
                    return false;
                }
                let ra = &matches[j].1;
                let rb = &matches[i].1;
                ra.len() == rb.len()
                    && ra.iter().zip(rb.iter()).all(|(a, b)| a >= b)
                    && ra.iter().zip(rb.iter()).any(|(a, b)| a > b)
            });
            if !dominated {
                best.push(i);
            }
        }

        if best.len() == 1 {
            return Ok(matches[best[0]].0.clone());
        }

        let notes: Vec<String> = best
            .iter()
            .map(|&idx| {
                format!(
                    "candidate: `{}{}`",
                    label,
                    format_overload_param_sig(&matches[idx].0.params)
                )
            })
            .collect();
        Err(Diagnostic {
            code: "E0202".into(),
            message: format!("ambiguous overload call to `{}`", label),
            span,
            notes,
            counterexample: BTreeMap::new(), counterexample_kind: None,
        })
    }

    pub(super) fn resolve_fn_overload(
        &self,
        fname: &str,
        type_args: &[TypeExpr],
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
        callee_span: Span,
        call_span: Span,
    ) -> Option<Result<FnDecl, Diagnostic>> {
        let cands = self.defs.fn_overloads.get(fname)?;
        let visible: Vec<FnDecl> = cands
            .iter()
            .filter(|c| self.is_symbol_visible_quiet(fname, c.span.file_id, callee_span))
            .cloned()
            .collect();
        if visible.is_empty() {
            return None;
        }
        Some(self.select_overload(fname, &visible, false, type_args, args, var_types, call_span))
    }

    pub(super) fn resolve_fn_overload_best(
        &self,
        fname: &str,
        type_args: &[TypeExpr],
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
        callee_span: Span,
    ) -> Option<FnDecl> {
        let cands = self.defs.fn_overloads.get(fname)?;
        let visible: Vec<FnDecl> = cands
            .iter()
            .filter(|c| self.is_symbol_visible_quiet(fname, c.span.file_id, callee_span))
            .cloned()
            .collect();
        let pool = if visible.is_empty() { cands } else { &visible };
        self.select_overload(fname, pool, false, type_args, args, var_types, Span::default())
            .ok()
            .or_else(|| pool.first().cloned())
    }

    pub(super) fn resolve_method_overload(
        &self,
        recv_ty: &TypeExpr,
        method_name: &str,
        type_args: &[TypeExpr],
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
        span: Span,
    ) -> Option<Result<FnDecl, Diagnostic>> {
        let cands = self.resolve_method_candidates(recv_ty, method_name);
        if cands.is_empty() {
            return None;
        }
        let self_cands: Vec<FnDecl> = cands
            .iter()
            .filter(|c| fn_has_self_receiver(c))
            .cloned()
            .collect();
        let label = format!("{}.{}", recv_ty.display_name(), method_name);
        if self_cands.is_empty() {
            if self.record_has_callable_field(recv_ty, method_name) {
                return None;
            }
            return Some(Err(Diagnostic {
                code: "E0205".into(),
                message: format!(
                    "associated function `{}` has no `self` parameter; call it as `{}(...)` instead of on an instance",
                    label, label
                ),
                span,
                notes: vec![format!(
                    "associated functions without `self` must be called on the type (`{}(...)`)",
                    label
                )],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            }));
        }
        Some(self.select_overload(&label, &self_cands, true, type_args, args, var_types, span))
    }

    pub(super) fn resolve_method_overload_best(
        &self,
        recv_ty: &TypeExpr,
        method_name: &str,
        type_args: &[TypeExpr],
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> Option<FnDecl> {
        let cands: Vec<FnDecl> = self
            .resolve_method_candidates(recv_ty, method_name)
            .into_iter()
            .filter(fn_has_self_receiver)
            .collect();
        if cands.is_empty() {
            return None;
        }
        let label = format!("{}.{}", recv_ty.display_name(), method_name);
        self.select_overload(&label, &cands, true, type_args, args, var_types, Span::default())
            .ok()
            .or_else(|| cands.into_iter().next())
    }

    pub(super) fn resolve_assoc_method_overload(
        &self,
        type_name: &str,
        method_name: &str,
        type_args: &[TypeExpr],
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
        span: Span,
    ) -> Option<Result<FnDecl, Diagnostic>> {
        let cands = self.resolve_assoc_method_candidates(type_name, method_name);
        if cands.is_empty() {
            return None;
        }
        let label = format!("{}.{}", type_name, method_name);
        Some(self.select_overload(&label, &cands, false, type_args, args, var_types, span))
    }

    pub(super) fn resolve_assoc_method_overload_best(
        &self,
        type_name: &str,
        method_name: &str,
        type_args: &[TypeExpr],
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> Option<FnDecl> {
        let cands = self.resolve_assoc_method_candidates(type_name, method_name);
        if cands.is_empty() {
            return None;
        }
        let label = format!("{}.{}", type_name, method_name);
        self.select_overload(&label, &cands, false, type_args, args, var_types, Span::default())
            .ok()
            .or_else(|| cands.into_iter().next())
    }

    pub(super) fn resolve_iterator_elem_ty(&self, iter_ty: &TypeExpr) -> Option<TypeExpr> {
        let base = self.resolve_base_type(iter_ty);
        match &base {
            TypeExpr::Array { .. } => return None,
            TypeExpr::Named { name, .. }
                if matches!(name.as_str(), "Range" | "List" | "Map" | "Any") =>
            {
                return None;
            }
            _ => {}
        }
        let sig = self.resolve_method_sig(iter_ty, "next")?;
        if sig.params.len() != 1 {
            return None;
        }
        let mut ret = sig.ret_ty?;
        if let Some(item_ty) = self.resolve_assoc_for_type(iter_ty, "Item", 0) {
            let mut sub = BTreeMap::new();
            sub.insert("Self.Item".into(), item_ty);
            ret = subst_type_expr(&ret, &sub);
        }
        match self.resolve_base_type(&ret) {
            TypeExpr::Named { name, args, .. } if name == "Option" && args.len() == 1 => {
                Some(args[0].clone())
            }
            _ => None,
        }
    }

    pub(super) fn resolve_op_method(&self, recv_ty: &TypeExpr, method: &str) -> Option<FnDecl> {
        let base = self.resolve_base_type(recv_ty);
        match &base {
            TypeExpr::Array { .. } | TypeExpr::Tuple(_, _) | TypeExpr::Fn { .. } => return None,
            TypeExpr::Named { name, .. } => {
                if self.scalar_kind_of_ty(&base).is_some()
                    || self.defs.bitfields.contains_key(name)
                    || matches!(
                        name.as_str(),
                        "Bool" | "Text" | "Bytes" | "List" | "Any" | "Ptr" | "MutPtr" | "CStr"
                    )
                {
                    return None;
                }
            }
            TypeExpr::Dyn { .. } => {}
        }
        // DEF-96: For primitive-backed `@distinct` types, operator overloading (`+`, `-`, `*`,
        // `/`, unary `-`) may ONLY dispatch to explicit trait impls (`impl Add for T`), NEVER
        // arbitrary inherent methods (`impl T { fn add(self, d Int) T }`).
        let mut sig = if let Some((ta, _)) = self.distinct_type_info(recv_ty) {
            let repr = self.resolve_repr_type(recv_ty);
            let repr_is_prim = matches!(
                &repr,
                TypeExpr::Named { name, .. }
                    if self.scalar_kind_of_ty(&repr).is_some()
                        || self.defs.bitfields.contains_key(name)
                        || matches!(
                            name.as_str(),
                            "Bool" | "Text" | "Bytes" | "List" | "Any" | "Ptr" | "MutPtr" | "CStr"
                        )
            );
            if repr_is_prim {
                let args = match &base {
                    TypeExpr::Named { args, .. } => args.as_slice(),
                    _ => &[],
                };
                self.defs.impl_methods
                    .get(&(ta.name.clone(), method.to_string()))
                    .and_then(|list| list.first())
                    .map(|(_, m)| self.instantiate_container_method(m, &ta.name, args))?
            } else {
                self.resolve_method_sig(recv_ty, method)?
            }
        } else {
            self.resolve_method_sig(recv_ty, method)?
        };
        let mut sub = BTreeMap::new();
        for assoc in ["Key", "Output", "Item"] {
            if let Some(aty) = self.resolve_assoc_for_type(recv_ty, assoc, 0) {
                sub.insert(format!("Self.{assoc}"), aty);
            }
        }
        if !sub.is_empty() {
            for p in &mut sig.params {
                p.ty = subst_type_expr(&p.ty, &sub);
            }
            if let Some(rt) = &sig.ret_ty {
                sig.ret_ty = Some(subst_type_expr(rt, &sub));
            }
        }
        Some(sig)
    }

    pub(super) fn resolve_assoc_for_type(
        &self,
        concrete_ty: &TypeExpr,
        assoc: &str,
        depth: usize,
    ) -> Option<TypeExpr> {
        if depth > 8 {
            return None;
        }
        let base = self.resolve_base_type(concrete_ty);
        let TypeExpr::Named { name, args, .. } = &base else {
            return None;
        };
        let (impl_tps, raw_aty) = self.defs.type_assoc_types.get(&(name.clone(), assoc.to_string()))?;
        if impl_tps.is_empty() {
            return Some(raw_aty.clone());
        }
        let mut local_subst = BTreeMap::new();
        for (tp, ta) in impl_tps.iter().zip(args.iter()) {
            local_subst.insert(tp.clone(), ta.clone());
        }
        self.expand_assoc_projections_depth(&mut local_subst, depth + 1);
        Some(subst_type_expr(raw_aty, &local_subst))
    }

    pub(super) fn expand_assoc_projections(&self, subst: &mut BTreeMap<String, TypeExpr>) {
        self.expand_assoc_projections_depth(subst, 0);
    }

    pub(super) fn expand_assoc_projections_depth(&self, subst: &mut BTreeMap<String, TypeExpr>, depth: usize) {
        if depth > 8 {
            return;
        }
        let base_bindings: Vec<(String, TypeExpr)> = subst
            .iter()
            .filter(|(k, _)| !k.contains('.'))
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        let assoc_names: Vec<String> = self
            .defs.type_assoc_types
            .keys()
            .map(|(_, a)| a.clone())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        for (tp, concrete_ty) in base_bindings {
            for assoc in &assoc_names {
                if let Some(resolved) = self.resolve_assoc_for_type(&concrete_ty, assoc, depth + 1)
                {
                    subst.insert(format!("{tp}.{assoc}"), resolved);
                }
            }
        }
    }

    pub(super) fn instantiate_container_method(&self, m: &FnDecl, _tn: &str, type_args: &[TypeExpr]) -> FnDecl {
        if type_args.is_empty() || m.type_params.is_empty() {
            return m.clone();
        }
        let mut subst = BTreeMap::new();
        for (tp, ta) in m.type_params.iter().zip(type_args.iter()) {
            subst.insert(tp.clone(), ta.clone());
        }
        self.expand_assoc_projections(&mut subst);
        let mut out = m.clone();
        for p in &mut out.params {
            p.ty = subst_type_expr(&p.ty, &subst);
        }
        if let Some(rt) = &out.ret_ty {
            out.ret_ty = Some(subst_type_expr(rt, &subst));
        }
        // Keep only remaining unbound method-level type parameters (e.g. `U` in `List[T].map[U]`)
        out.type_params = m.type_params.iter().skip(type_args.len()).cloned().collect();
        out
    }

    pub(super) fn resolve_assoc_method_sig(&self, type_name: &str, method_name: &str) -> Option<FnDecl> {
        self.resolve_assoc_method_candidates(type_name, method_name)
            .into_iter()
            .next()
    }

    pub(super) fn unify_type_pattern(
        &self,
        pat: &TypeExpr,
        actual: &TypeExpr,
        tps: &[String],
        subst: &mut BTreeMap<String, TypeExpr>,
    ) {
        let act = self.resolve_base_type(actual);
        let pat_res = match pat {
            TypeExpr::Named { name, args, .. } if args.is_empty() && tps.contains(name) => pat.clone(),
            _ => self.resolve_base_type(pat),
        };
        match (&pat_res, &act) {
            (TypeExpr::Named { name, args, .. }, _)
                if args.is_empty() && tps.contains(name) =>
            {
                if act.display_name() != "Any" {
                    subst.entry(name.clone()).or_insert_with(|| act.clone());
                }
            }
            (
                TypeExpr::Named { name: pn, args: pa, .. },
                TypeExpr::Named { name: an, args: aa, .. },
            ) if pn == an && pa.len() == aa.len() => {
                for (x, y) in pa.iter().zip(aa.iter()) {
                    self.unify_type_pattern(x, y, tps, subst);
                }
            }
            (TypeExpr::Tuple(pe, _), TypeExpr::Tuple(ae, _)) if pe.len() == ae.len() => {
                for (x, y) in pe.iter().zip(ae.iter()) {
                    self.unify_type_pattern(x, y, tps, subst);
                }
            }
            (
                TypeExpr::Fn { params: pp, ret: pr, .. },
                TypeExpr::Fn { params: ap, ret: ar, .. },
            ) if pp.len() == ap.len() => {
                for (x, y) in pp.iter().zip(ap.iter()) {
                    self.unify_type_pattern(x, y, tps, subst);
                }
                if let (Some(pr_ty), Some(ar_ty)) = (pr, ar) {
                    self.unify_type_pattern(pr_ty, ar_ty, tps, subst);
                }
            }
            _ => {}
        }
    }

    pub(super) fn instantiate_method_from_args_with_targs(
        &self,
        m: &FnDecl,
        has_self: bool,
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> (FnDecl, Vec<TypeExpr>) {
        if m.type_params.is_empty() {
            return (m.clone(), Vec::new());
        }
        let explicit_params = if has_self && m.params.first().is_some_and(|p| p.name == "self") {
            &m.params[1..]
        } else {
            &m.params[..]
        };
        let mut subst = BTreeMap::new();
        let resolved_slots = resolve_call_args_best_effort(explicit_params, args);
        // Pass 1: unify non-lambda arguments first (e.g. `init U` in `fold(init, |acc, x| ...)`!)
        for (p, opt_ra) in explicit_params.iter().zip(resolved_slots.iter()) {
            let Some(ra) = opt_ra else { continue; };
            let a = &ra.arg;
            if !matches!(a.value.kind, ExprKind::Lambda { .. }) {
                let aty = self.infer_expr_type(&a.value, var_types);
                self.unify_type_pattern(&p.ty, &aty, &m.type_params, &mut subst);
            }
        }
        // Expand associated type projections `T.Assoc` BEFORE lambda unification so unannotated
        // lambdas like `|acc, x| acc + x` receive concrete `I.Item` parameter types!
        self.expand_assoc_projections(&mut subst);
        // Pass 2: unify lambda arguments using expected parameter types after substituting Pass 1!
        for (p, opt_ra) in explicit_params.iter().zip(resolved_slots.iter()) {
            let Some(ra) = opt_ra else { continue; };
            let a = &ra.arg;
            if matches!(a.value.kind, ExprKind::Lambda { .. }) {
                let expected_pty = subst_type_expr(&p.ty, &subst);
                let aty = self.infer_expr_type_expected(&a.value, Some(&expected_pty), var_types);
                self.unify_type_pattern(&p.ty, &aty, &m.type_params, &mut subst);
            }
        }
        let inferred_targs: Vec<TypeExpr> = if m.type_params.iter().any(|tp| subst.contains_key(tp))
        {
            m.type_params
                .iter()
                .map(|tp| subst.get(tp).cloned().unwrap_or_else(|| named_ty("Any")))
                .collect()
        } else {
            Vec::new()
        };
        for tp in &m.type_params {
            subst.entry(tp.clone()).or_insert_with(|| named_ty("Any"));
        }
        self.expand_assoc_projections(&mut subst);
        let mut out = m.clone();
        for p in &mut out.params {
            p.ty = subst_type_expr(&p.ty, &subst);
        }
        if let Some(rt) = &out.ret_ty {
            out.ret_ty = Some(subst_type_expr(rt, &subst));
        }
        out.type_params.clear();
        (out, inferred_targs)
    }

    pub(super) fn instantiate_method_from_args(
        &self,
        m: &FnDecl,
        has_self: bool,
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> FnDecl {
        self.instantiate_method_from_args_with_targs(m, has_self, args, var_types)
            .0
    }

    pub(super) fn instantiate_assoc_method_from_args_with_targs(
        &self,
        m: &FnDecl,
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> (FnDecl, Vec<TypeExpr>) {
        self.instantiate_method_from_args_with_targs(m, false, args, var_types)
    }

    pub(super) fn instantiate_assoc_method_from_args(
        &self,
        m: &FnDecl,
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> FnDecl {
        self.instantiate_method_from_args_with_targs(m, false, args, var_types)
            .0
    }

    pub(super) fn is_const_param_kind_name(name: &str) -> bool {
        ScalarKind::from_name(name).is_some()
            || matches!(name, "Bool" | "Text" | "DType" | "Shape")
    }

    #[inline(never)]
    pub(super) fn check_type_param_where_clauses(
        &mut self,
        item_name: &str,
        type_params: &[String],
        type_param_where: &BTreeMap<String, Expr>,
        subst: &BTreeMap<String, TypeExpr>,
        span: Span,
    ) {
        if type_param_where.is_empty() {
            return;
        }
        let mut const_env = L0Env::default();
        for tp in type_params {
            if let Some(ta) = subst.get(tp) {
                if let Ok(v) = ta.display_name().parse::<i128>() {
                    const_env.set_int(tp.clone(), AbsInt::exact(v));
                }
            }
        }
        for (tp, pred) in type_param_where {
            let Some(ta) = subst.get(tp) else {
                continue;
            };
            let ta_name = ta.display_name();
            let Ok(_v) = ta_name.parse::<i64>() else {
                continue;
            };
            match const_env.eval_const_bool(pred, Some(tp)) {
                Some(true) => {
                    self.push_proof(
                        ObligationKind::FunctionalContract,
                        ObligationCategory::Precondition,
                        ProofTier::L0Fast,
                        span,
                        format!(
                            "const/type parameter `{}` of `{}` satisfies `where` predicate",
                            tp, item_name
                        ),
                    );
                }
                Some(false) => {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0505".into(),
                        message: format!(
                            "const/type argument `{}` does not satisfy `where` predicate for parameter `{}` of `{}`",
                            ta_name, tp, item_name
                        ),
                        span,
                        notes: vec![format!(
                            "ensure `{}` satisfies the inline `where` constraint on `{}`",
                            ta_name, item_name
                        )],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }
                None => {}
            }
        }
    }

}
