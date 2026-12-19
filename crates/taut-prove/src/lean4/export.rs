//! Lean 4 Module Exporter & Fail-Closed Proof Certificate Auditor.
//! Split from `lean4/mod.rs` (`H15`).

use super::*;

fn emit_bitfield_lean4(
    bf: &BitfieldDecl,
    eng: &taut_syntax::layout::LayoutEngine,
    lean: &mut String,
) {
    let short_bf = bf.name.rsplit('.').next().unwrap_or(bf.name.as_str());
    let bname = sanitize_lean_ident(short_bf);
    let Some(bfl) = eng.bitfield_layout(&bf.name) else {
        return;
    };
    lean.push_str(&format!("structure {} where\n", bname));
    for fl in &bfl.fields {
        let fty = if fl.is_bool { "Bool" } else { "Int" };
        lean.push_str(&format!("  {} : {}\n", sanitize_lean_ident(&fl.name), fty));
    }
    lean.push_str("  deriving Inhabited, DecidableEq\n");

    let mut raw_acc: Option<String> = None;
    for fl in &bfl.fields {
        let fname = sanitize_lean_ident(&fl.name);
        let val_expr = if fl.is_bool {
            format!("(if self.{} then (1 : Int) else 0)", fname)
        } else {
            format!("self.{}", fname)
        };
        let masked = if fl.bit_width < 64 {
            format!("(tautBand {} {})", val_expr, fl.mask)
        } else {
            val_expr
        };
        let shifted = if fl.bit_offset == 0 {
            masked
        } else {
            format!("(tautShl {} {})", masked, fl.bit_offset)
        };
        raw_acc = Some(match raw_acc {
            None => shifted,
            Some(prev) => format!("(tautBor {} {})", prev, shifted),
        });
    }
    let mut raw_body = raw_acc.unwrap_or_else(|| "0".to_string());
    if bfl.backing.bit_width() < 64 {
        raw_body = format!("(tautBand {} {})", raw_body, bfl.backing.mask_u64());
    }
    lean.push_str(&format!(
        "def {}.raw (self : {}) : Int :=\n  {}\n",
        bname, bname, raw_body
    ));

    let mut fparts: Vec<String> = Vec::with_capacity(bfl.fields.len());
    for fl in &bfl.fields {
        let fname = sanitize_lean_ident(&fl.name);
        let shifted = if fl.bit_offset == 0 {
            "raw".to_string()
        } else {
            format!("((BitVec.ofInt 64 raw) >>> {}).toInt", fl.bit_offset)
        };
        let masked = if fl.bit_width < 64 {
            format!("(tautBand {} {})", shifted, fl.mask)
        } else {
            shifted
        };
        let fval = if fl.is_bool {
            format!("(decide ({} ≠ 0))", masked)
        } else {
            masked
        };
        fparts.push(format!("{} := {}", fname, fval));
    }
    lean.push_str(&format!(
        "def {}.from_raw (raw : Int) : {} :=\n  {{ {} }}\n\n",
        bname,
        bname,
        fparts.join(", ")
    ));
}

pub fn export_program_to_lean4(program: &Program, module_name: &str) -> Lean4ExportOutput {
    export_program_to_lean4_with_context(program, module_name, &Lean4ExportContext::default())
}

pub fn export_program_to_lean4_with_context(
    program: &Program,
    module_name: &str,
    ctx: &Lean4ExportContext,
) -> Lean4ExportOutput {
    let mod_ident = sanitize_lean_ident(module_name);
    let inferred_pure_fns: BTreeSet<String> = ctx
        .inferred_pure_fns
        .clone()
        .unwrap_or_else(|| crate::purity::infer_private_pure_fns(program));
    let is_imported_std_fid = |fid: u32| -> bool {
        program.source_files.get(fid as usize).is_some_and(|sf| {
            let norm = sf.replace('\\', "/");
            norm.starts_with("std/") || norm.contains("/std/")
        }) && program.source_files.len() > 1
            && fid != 0
    };
    let refined_aliases = build_refined_alias_map(program);
    let domain_resolver = TypeDomainResolver::from_program(program);
    let distinct_types = build_distinct_type_set(program);
    let layout = LayoutEngine::from_program(program);

    let ast_needs_bytes_prelude = program.items.iter().any(|it| match it {
        Item::Fn(f) if !is_imported_std_fid(f.span.file_id) => {
            block_uses_bytes_codec(&f.body)
                || f.requires.iter().any(expr_uses_bytes_codec)
                || f.ensures.iter().any(expr_uses_bytes_codec)
        }
        Item::Impl(imp) if !is_imported_std_fid(imp.span.file_id) => imp.methods.iter().any(|f| {
            block_uses_bytes_codec(&f.body)
                || f.requires.iter().any(expr_uses_bytes_codec)
                || f.ensures.iter().any(expr_uses_bytes_codec)
        }),
        _ => false,
    });
    let ast_needs_bitwise_prelude = ast_needs_bytes_prelude
        || program.items.iter().any(|it| match it {
            Item::Fn(f) if !is_imported_std_fid(f.span.file_id) => {
                block_uses_bitwise(&f.body)
                    || f.requires.iter().any(expr_uses_bitwise)
                    || f.ensures.iter().any(expr_uses_bitwise)
            }
            Item::Impl(imp) if !is_imported_std_fid(imp.span.file_id) => {
                imp.methods.iter().any(|f| {
                    block_uses_bitwise(&f.body)
                        || f.requires.iter().any(expr_uses_bitwise)
                        || f.ensures.iter().any(expr_uses_bitwise)
                })
            }
            Item::Bitfield(bf) if !is_imported_std_fid(bf.span.file_id) => true,
            _ => false,
        });
    let mut lean = String::with_capacity(8192);

    let mut obligations: Vec<Lean4ObligationEntry> = Vec::new();
    let mut emitted_types: BTreeSet<String> = BTreeSet::new();
    let mut enum_names: BTreeSet<String> = BTreeSet::new();
    let mut known_globals: BTreeSet<String> = BTreeSet::new();
    let mut scalar_int_consts: BTreeMap<String, i64> = BTreeMap::new();
    for d in &distinct_types {
        known_globals.insert(d.clone());
    }

    for item in &program.items {
        if let Item::Enum(en) = item {
            enum_names.insert(en.name.clone());
            known_globals.insert(en.name.clone());
            for v in &en.variants {
                known_globals.insert(v.name.clone());
                known_globals.insert(format!("{}.{}", en.name, v.name));
            }
        }
        if let Item::Bitfield(bf) = item {
            let short_bf = bf.name.rsplit('.').next().unwrap_or(bf.name.as_str());
            known_globals.insert(bf.name.clone());
            known_globals.insert(short_bf.to_string());
        }
    }

    // 0. Export Layer-3 De Bruijn kernel `proof fn`s with their complete, sorry-free Lean 4 proof terms!
    let layer3_fns: Vec<&FnDecl> = program
        .items
        .iter()
        .filter_map(|it| match it {
            Item::Fn(f) if is_layer3_proof_fn(f) => Some(f),
            _ => None,
        })
        .collect();
    let mut exported_layer3_names: BTreeSet<String> = BTreeSet::new();
    if !layer3_fns.is_empty() {
        lean.push_str("-- Taut Layer-3 De Bruijn Kernel Prelude (100% sorry-free proof terms)\n");
        lean.push_str("def nat_add (m n : Nat) : Nat := @Nat.rec (fun _ => Nat) n (fun _ ih => Nat.succ ih) m\n");
        lean.push_str("def nat_mul (m n : Nat) : Nat := @Nat.rec (fun _ => Nat) Nat.zero (fun _ ih => nat_add ih n) m\n");
        lean.push_str("def nat_le (a b : Nat) : Prop := @Exists Nat (fun k => @Eq Nat (nat_add a k) b)\n\n");
        let mut kenv = build_default_proof_kernel_env();
        for f in layer3_fns {
            let Some(steps) = f.body.stmts.iter().find_map(|st| match st {
                Stmt::Ghost {
                    proof_steps: Some(s),
                    ..
                } => Some(s),
                _ => None,
            }) else {
                continue;
            };
            let res = check_proof_fn_tactic_block(&mut kenv, f, steps);
            if res.ok
                && let (Some(proof_term), Ok(decl_ty)) =
                    (res.proof_term, kenv.lookup_const_type(&f.name, &[]))
            {
                let thm_name = sanitize_lean_ident(&f.name);
                let ty_lean = render_kernel_term_to_lean4(&decl_ty, &[]);
                let pf_lean = render_kernel_term_to_lean4(&proof_term, &[]);
                let statement = format!("theorem {} : {}", thm_name, ty_lean);
                let stmt_sha = sha256_hex(&statement);
                let obl_id = format!("{}::dep_kernel", f.name);
                lean.push_str(&format!(
                    "-- Taut Layer-3 Certified Proof: {} [dep_kernel] sha256={}\n{} :=\n  {}\n\n",
                    obl_id,
                    &stmt_sha[..16],
                    statement,
                    pf_lean
                ));
                obligations.push(Lean4ObligationEntry {
                    obligation_id: obl_id,
                    fn_name: f.name.clone(),
                    kind: "dep_kernel_proof".to_string(),
                    lean_theorem_name: thm_name,
                    lean_statement: statement,
                    statement_sha256: stmt_sha,
                });
                exported_layer3_names.insert(f.name.clone());
            }
        }
    }

    // Pre-collect exportable functions & pure `impl` methods so transitive type dependencies
    // (including imported `std/` records/enums/aliases like `Handle`) are emitted before use.
    let (mut fn_entries, overloaded_names) = pkg_export::collect_package_export_fns(
        program,
        &exported_layer3_names,
        &is_imported_std_fid,
    );
    for entry in &mut fn_entries {
        let f = &mut entry.decl;
        if (f.is_pure || inferred_pure_fns.contains(&f.name))
            && f.params.iter().all(|p| !p.is_inout)
            && let Some(norm_body) = pure_norm::normalize_pure_early_returns(&f.body)
        {
            f.body = norm_body;
        }
    }
    let needed_types =
        pkg_export::collect_referenced_type_closure(program, &fn_entries, &is_imported_std_fid);
    let should_emit_type = |name: &str, fid: u32| -> bool {
        if !is_imported_std_fid(fid) {
            return true;
        }
        pkg_export::type_in_closure(name, &needed_types)
            && !pkg_export::is_lean4_prelude_builtin_type(name)
    };

    // 1. Export scalar constants (including referenced `std/` scalar consts) & scalar refined aliases.
    //    Nominal `TypeAlias`es referencing user/imported records or enums are emitted after Section 3
    //    so Lean 4 always sees referenced `structure`/`inductive` definitions first.
    let empty_overloaded = BTreeSet::new();
    let empty_locals = BTreeMap::new();
    let fn_keys_preview: Vec<String> = fn_entries.iter().map(|e| e.key.clone()).collect();
    let repr_tag_fns = build_repr_tag_fn_map(program, &fn_keys_preview);
    let repr_from_tag_fns = build_repr_from_tag_fn_map(program, &fn_keys_preview);
    let lifted_method_fns = build_lifted_method_fn_map(program, &fn_keys_preview);
    let record_field_types = build_record_field_type_map(program);
    let fn_ret_types = build_fn_ret_type_map(program);
    let enum_variant_sets = build_enum_variant_sets(program);
    let mut known_const_names: BTreeSet<String> = BTreeSet::new();
    let mut const_deps: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for item in &program.items {
        if let Item::Const(c) = item {
            let short_c = c.name.rsplit('.').next().unwrap_or(c.name.as_str());
            let include_const = !is_imported_std_fid(c.span.file_id)
                || pkg_export::type_in_closure(&c.name, &needed_types);
            if c.is_mutable_static()
                || !include_const
                || !emitted_types.insert(format!("const::{}", short_c))
            {
                continue;
            }
            let cname = sanitize_lean_ident(short_c);
            let cty = render_lean_type_erased(&c.ty, &refined_aliases);
            if matches!(cty.as_str(), "Int" | "Bool" | "String") {
                if let Some(iv) =
                    eval_scalar_const_i64(&c.value, &distinct_types, Some(&layout), &scalar_int_consts)
                {
                    scalar_int_consts.insert(c.name.clone(), iv);
                    scalar_int_consts.insert(short_c.to_string(), iv);
                }
                let refs = pure_norm::collect_const_expr_refs(&c.value, &known_const_names);
                const_deps.insert(short_c.to_string(), refs);
                known_const_names.insert(short_c.to_string());
                known_globals.insert(c.name.clone());
                known_globals.insert(short_c.to_string());
                let const_render_ctx = LeanRenderCtx {
                    overloaded: &empty_overloaded,
                    distinct_types: &distinct_types,
                    layout: Some(&layout),
                    local_types: &empty_locals,
                    record_field_types: &record_field_types,
                    fn_ret_types: &fn_ret_types,
                    repr_tag_fns: &repr_tag_fns,
                    repr_from_tag_fns: &repr_from_tag_fns,
                    lifted_method_fns: &lifted_method_fns,
                    enum_variant_sets: &enum_variant_sets,
                    ret_enum_hint: None,
                    known_consts: &known_const_names,
                };
                lean.push_str(&format!(
                    "def {} : {} := {}\n",
                    cname,
                    cty,
                    render_lean_expr_with_ctx(&c.value, false, &const_render_ctx)
                ));
            }
        }
    }
    let mut deferred_aliases: Vec<&TypeAliasDecl> = Vec::new();
    let emit_type_alias = |ta: &TypeAliasDecl, lean: &mut String| {
        let short = ta.name.rsplit('.').next().unwrap_or(ta.name.as_str());
        let lname = sanitize_lean_ident(short);
        let base = render_lean_type_erased(&ta.base, &refined_aliases);
        let tps = if ta.type_params.is_empty() {
            String::new()
        } else {
            let ps: Vec<String> = ta
                .type_params
                .iter()
                .map(|tp| format!("({} : Type)", sanitize_lean_ident(tp)))
                .collect();
            format!(" {}", ps.join(" "))
        };
        if let Some(pred) = &ta.predicate
            && ta.type_params.is_empty()
        {
            let norm_pred = subst_ident_in_expr(pred, "self", "value");
            let mut ta_locals = BTreeMap::new();
            if let Some(bt) = short_named_type(&ta.base) {
                ta_locals.insert("value".to_string(), bt.clone());
                ta_locals.insert("self".to_string(), bt);
            }
            let ta_ctx = LeanRenderCtx {
                overloaded: &overloaded_names,
                distinct_types: &distinct_types,
                layout: Some(&layout),
                local_types: &ta_locals,
                record_field_types: &record_field_types,
                fn_ret_types: &fn_ret_types,
                repr_tag_fns: &repr_tag_fns,
                repr_from_tag_fns: &repr_from_tag_fns,
                lifted_method_fns: &lifted_method_fns,
                enum_variant_sets: &enum_variant_sets,
                ret_enum_hint: None,
                known_consts: &known_const_names,
            };
            let ta_dom = domain_resolver.resolve(&TypeExpr::Named {
                name: ta.name.clone(),
                version: None,
                args: Vec::new(),
                span: ta.span,
            });
            let pred_prop = render_domain_alias_prop(&ta_dom, "value", "value", &ta_ctx)
                .unwrap_or_else(|| render_lean_expr_with_ctx(&norm_pred, true, &ta_ctx));
            lean.push_str(&format!(
                "def {}{} := {{ value : {} // {} }}\n",
                lname, tps, base, pred_prop
            ));
        } else {
            lean.push_str(&format!("abbrev {}{} := {}\n", lname, tps, base));
        }
    };
    for item in &program.items {
        if let Item::TypeAlias(ta) = item {
            let short = ta.name.rsplit('.').next().unwrap_or(ta.name.as_str());
            if !should_emit_type(&ta.name, ta.span.file_id)
                || !emitted_types.insert(short.to_string())
            {
                continue;
            }
            let base = render_lean_type_erased(&ta.base, &refined_aliases);
            if matches!(base.as_str(), "Int" | "Bool" | "String" | "Float" | "Unit" | "Bytes" | "BytesSlice") {
                emit_type_alias(ta, &mut lean);
            } else {
                deferred_aliases.push(ta);
            }
        }
    }
    lean.push('\n');

    // 2. Export enums as Lean 4 inductive types BEFORE structures so record fields can reference them.
    for item in &program.items {
        if let Item::Enum(en) = item {
            let short = en.name.rsplit('.').next().unwrap_or(en.name.as_str());
            if !should_emit_type(&en.name, en.span.file_id)
                || !emitted_types.insert(short.to_string())
            {
                continue;
            }
            let ename = sanitize_lean_ident(short);
            let tps = if en.type_params.is_empty() {
                String::new()
            } else {
                let ps: Vec<String> = en
                    .type_params
                    .iter()
                    .map(|tp| format!("({} : Type)", sanitize_lean_ident(tp)))
                    .collect();
                format!(" {}", ps.join(" "))
            };
            let ret_ty_app = if en.type_params.is_empty() {
                ename.clone()
            } else {
                format!(
                    "{} {}",
                    ename,
                    en.type_params
                        .iter()
                        .map(|tp| sanitize_lean_ident(tp))
                        .collect::<Vec<_>>()
                        .join(" ")
                )
            };
            lean.push_str(&format!("inductive {}{} where\n", ename, tps));
            let mut all_nullary = true;
            let mut has_fn_field = false;
            for v in &en.variants {
                let vname = sanitize_lean_ident(&v.name);
                if v.fields.is_empty() {
                    if en.type_params.is_empty() {
                        lean.push_str(&format!("  | {}\n", vname));
                    } else {
                        lean.push_str(&format!("  | {} : {}\n", vname, ret_ty_app));
                    }
                } else {
                    all_nullary = false;
                    if v.fields.iter().any(|fld| type_contains_fn_or_dyn(&fld.ty)) {
                        has_fn_field = true;
                    }
                    let ptys: Vec<String> = v
                        .fields
                        .iter()
                        .map(|fld| render_lean_type_erased(&fld.ty, &refined_aliases))
                        .collect();
                    lean.push_str(&format!(
                        "  | {} : {} → {}\n",
                        vname,
                        ptys.join(" → "),
                        ret_ty_app
                    ));
                }
            }
            if en.type_params.is_empty() && !has_fn_field {
                if all_nullary {
                    lean.push_str("  deriving Inhabited, DecidableEq\n");
                } else if en
                    .variants
                    .first()
                    .is_some_and(|v| v.fields.is_empty())
                {
                    lean.push_str("  deriving Inhabited\n");
                }
            }
            lean.push_str(&format!("open {}\n\n", ename));
        }
    }

    // 3. Export records & record invariants in topological dependency order.
    let mut records: Vec<&RecordDecl> = Vec::new();
    let mut rec_index: BTreeMap<String, usize> = BTreeMap::new();
    for item in &program.items {
        if let Item::Record(rec) = item {
            let short = rec.name.rsplit('.').next().unwrap_or(rec.name.as_str());
            if !should_emit_type(&rec.name, rec.span.file_id)
                || !emitted_types.insert(short.to_string())
            {
                continue;
            }
            let idx = records.len();
            rec_index.insert(rec.name.clone(), idx);
            rec_index.entry(short.to_string()).or_insert(idx);
            records.push(rec);
        }
    }
    let rec_edges: Vec<Vec<usize>> = records
        .iter()
        .enumerate()
        .map(|(i, rec)| {
            let mut refs = BTreeSet::new();
            for f in &rec.fields {
                collect_type_named_refs(&f.ty, &mut refs);
            }
            let extra: Vec<String> = refs
                .iter()
                .filter_map(|r| refined_aliases.get(r))
                .flat_map(|entry| {
                    let mut brefs = BTreeSet::new();
                    collect_type_named_refs(&entry.base, &mut brefs);
                    brefs
                })
                .collect();
            refs.extend(extra);
            refs.into_iter()
                .filter_map(|r| rec_index.get(&r).copied())
                .filter(|&d| d != i)
                .collect()
        })
        .collect();
    let rec_order = topo_sort_indices(records.len(), &rec_edges);
    let mut known_records: BTreeSet<String> = BTreeSet::new();
    let mut records_by_name: BTreeMap<String, &RecordDecl> = BTreeMap::new();
    for &idx in &rec_order {
        let rec = records[idx];
        let short = rec.name.rsplit('.').next().unwrap_or(rec.name.as_str());
        known_records.insert(rec.name.clone());
        known_records.insert(short.to_string());
        records_by_name.insert(rec.name.clone(), rec);
        records_by_name.entry(short.to_string()).or_insert(rec);
        let rname = sanitize_lean_ident(short);
        let tps = if rec.type_params.is_empty() {
            String::new()
        } else {
            let ps: Vec<String> = rec
                .type_params
                .iter()
                .map(|tp| format!("({} : Type)", sanitize_lean_ident(tp)))
                .collect();
            format!(" {}", ps.join(" "))
        };
        lean.push_str(&format!("structure {}{} where\n", rname, tps));
        let mut rec_field_names: BTreeSet<String> = BTreeSet::new();
        let mut can_derive_inhabited = rec.type_params.is_empty();
        for f in &rec.fields {
            rec_field_names.insert(f.name.clone());
            if type_contains_fn_or_dyn(&f.ty) {
                can_derive_inhabited = false;
            }
            lean.push_str(&format!(
                "  {} : {}\n",
                sanitize_lean_ident(&f.name),
                render_lean_type_erased(&f.ty, &refined_aliases)
            ));
        }
        if can_derive_inhabited {
            lean.push_str("  deriving Inhabited\n");
        }
        if record_has_inv(rec) {
            let mut rec_locals = BTreeMap::new();
            rec_locals.insert("self".to_string(), short.to_string());
            let rec_ctx = LeanRenderCtx {
                overloaded: &overloaded_names,
                distinct_types: &distinct_types,
                layout: Some(&layout),
                local_types: &rec_locals,
                record_field_types: &record_field_types,
                fn_ret_types: &fn_ret_types,
                repr_tag_fns: &repr_tag_fns,
                repr_from_tag_fns: &repr_from_tag_fns,
                lifted_method_fns: &lifted_method_fns,
                enum_variant_sets: &enum_variant_sets,
                ret_enum_hint: None,
                known_consts: &known_const_names,
            };
            let mut inv_preds: Vec<String> = Vec::new();
            for fld in &rec.fields {
                if let Some(fpred) = &fld.predicate {
                    let with_self = subst_ident_in_expr(fpred, "self", &fld.name);
                    let prefixed = prefix_record_fields_in_expr(&with_self, &rec_field_names);
                    inv_preds.push(render_lean_expr_with_ctx(&prefixed, true, &rec_ctx));
                }
            }
            for inv in &rec.where_clauses {
                let prefixed = prefix_record_fields_in_expr(inv, &rec_field_names);
                inv_preds.push(render_lean_expr_with_ctx(&prefixed, true, &rec_ctx));
            }
            let ty_app = if rec.type_params.is_empty() {
                rname.clone()
            } else {
                format!(
                    "({} {})",
                    rname,
                    rec.type_params
                        .iter()
                        .map(|tp| sanitize_lean_ident(tp))
                        .collect::<Vec<_>>()
                        .join(" ")
                )
            };
            lean.push_str(&format!(
                "def {}.inv{} (self : {}) : Prop :=\n  {}\n",
                rname,
                tps,
                ty_app,
                inv_preds.join(" ∧ ")
            ));
        }
        lean.push('\n');
    }
    if program.items.iter().any(|it| matches!(it, Item::Bitfield(_))) {
        let bf_eng = taut_syntax::layout::LayoutEngine::from_program(program);
        for item in &program.items {
            if let Item::Bitfield(bf) = item {
                let short_bf = bf.name.rsplit('.').next().unwrap_or(bf.name.as_str());
                if !should_emit_type(&bf.name, bf.span.file_id)
                    || !emitted_types.insert(short_bf.to_string())
                {
                    continue;
                }
                emit_bitfield_lean4(bf, &bf_eng, &mut lean);
            }
        }
    }
    if !deferred_aliases.is_empty() {
        for ta in deferred_aliases {
            emit_type_alias(ta, &mut lean);
        }
        lean.push('\n');
    }

    // 4. Run dependency-closed fixed-point pruning on pre-collected package `fn` & `impl` methods
    //    and emit in topological order.
    let fn_list: Vec<&FnDecl> = fn_entries.iter().map(|e| &e.decl).collect();
    let fn_keys: Vec<String> = fn_entries.iter().map(|e| e.key.clone()).collect();
    let fn_index: BTreeMap<String, usize> = fn_keys
        .iter()
        .enumerate()
        .map(|(idx, k)| (k.clone(), idx))
        .collect();

    let mut fn_deps: Vec<BTreeSet<String>> = vec![BTreeSet::new(); fn_list.len()];
    let mut fn_spec_deps: Vec<BTreeSet<String>> = vec![BTreeSet::new(); fn_list.len()];
    let mut can_emit_def: Vec<bool> = vec![false; fn_list.len()];
    for (i, f) in fn_list.iter().enumerate() {
        let mut locals: BTreeSet<String> = f.params.iter().map(|p| p.name.clone()).collect();
        locals.insert(fn_keys[i].clone());
        let fn_local_types =
            build_fn_local_types(f, &record_field_types, &repr_tag_fns, Some(&fn_ret_types));
        let dctx = CallDepCtx {
            known_globals: &known_globals,
            overloaded: &overloaded_names,
            layout: Some(&layout),
            local_types: &fn_local_types,
            record_field_types: &record_field_types,
            repr_tag_fns: &repr_tag_fns,
            repr_from_tag_fns: &repr_from_tag_fns,
            lifted_method_fns: &lifted_method_fns,
        };
        let mut sdeps = BTreeSet::new();
        let mut spec_locals = locals.clone();
        spec_locals.insert("result".to_string());
        for r in &f.requires {
            let _ = collect_expr_call_deps(r, &dctx, &spec_locals, &mut sdeps);
        }
        for e in &f.ensures {
            let _ = collect_expr_call_deps(e, &dctx, &spec_locals, &mut sdeps);
        }
        if f.params.iter().any(|p| p.is_inout) {
            // Collect body pure-callee dependencies so pure helpers emit topologically before
            // projected single-`inout` state-transition definitions (`D-78` Phase 3A.3).
            inout_proj::collect_inout_body_pure_deps(&f.body, &dctx, &locals, &mut sdeps);
        }
        fn_spec_deps[i] = sdeps;
        let fn_is_pure = f.is_pure || inferred_pure_fns.contains(&f.name);
        let base_ok = fn_is_pure
            && f.params.iter().all(|p| !p.is_inout)
            && is_simple_pure_body(&f.body);
        if !base_ok {
            continue;
        }
        let mut deps = BTreeSet::new();
        if collect_block_call_deps(&f.body, &dctx, &locals, &mut deps) {
            fn_deps[i] = deps;
            can_emit_def[i] = true;
        }
    }
    // Fixed-point prune any `def` that depends on an unemittable/unknown function
    loop {
        let mut changed = false;
        for i in 0..fn_list.len() {
            if !can_emit_def[i] {
                continue;
            }
            for dep in &fn_deps[i] {
                let dep_ok = fn_index
                    .get(dep)
                    .is_some_and(|&di| can_emit_def[di]);
                if !dep_ok {
                    can_emit_def[i] = false;
                    changed = true;
                    break;
                }
            }
        }
        if !changed {
            break;
        }
    }

    // Retain ONLY emitted defs in method/tag/from_tag dispatch tables so rendered defs & theorems
    // can never emit a dangling reference to a skipped helper (`DEF-183`).
    let emitted_repr_tag_fns: BTreeMap<String, String> = repr_tag_fns
        .iter()
        .filter(|(_, k)| fn_index.get(*k).is_some_and(|&di| can_emit_def[di]))
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    let emitted_repr_from_tag_fns: BTreeMap<String, String> = repr_from_tag_fns
        .iter()
        .filter(|(_, k)| fn_index.get(*k).is_some_and(|&di| can_emit_def[di]))
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    let emitted_lifted_method_fns: BTreeMap<(String, String), String> = lifted_method_fns
        .iter()
        .filter(|(_, k)| fn_index.get(*k).is_some_and(|&di| can_emit_def[di]))
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();

    let fn_edges: Vec<Vec<usize>> = (0..fn_list.len())
        .map(|i| {
            let mut edges: Vec<usize> = Vec::new();
            if can_emit_def[i] {
                for d in &fn_deps[i] {
                    if let Some(&di) = fn_index.get(d)
                        && di != i
                        && can_emit_def[di]
                    {
                        edges.push(di);
                    }
                }
            }
            for d in &fn_spec_deps[i] {
                if let Some(&di) = fn_index.get(d)
                    && di != i
                    && can_emit_def[di]
                    && !edges.contains(&di)
                {
                    edges.push(di);
                }
            }
            edges
        })
        .collect();
    let fn_order = topo_sort_indices(fn_list.len(), &fn_edges);
    let mut pure_callees: BTreeMap<String, PureCalleeInfo<'_>> = BTreeMap::new();

    for &fidx in &fn_order {
        let f = fn_list[fidx];
        let fn_key = &fn_keys[fidx];
        let fname = sanitize_lean_ident(fn_key);
        let fn_local_types = build_fn_local_types(
            f,
            &record_field_types,
            &emitted_repr_tag_fns,
            Some(&fn_ret_types),
        );
        let ret_enum_hint = extract_ret_enum_hint(f.ret_ty.as_ref(), &enum_variant_sets);
        let render_ctx = LeanRenderCtx {
            overloaded: &overloaded_names,
            distinct_types: &distinct_types,
            layout: Some(&layout),
            local_types: &fn_local_types,
            record_field_types: &record_field_types,
            fn_ret_types: &fn_ret_types,
            repr_tag_fns: &emitted_repr_tag_fns,
            repr_from_tag_fns: &emitted_repr_from_tag_fns,
            lifted_method_fns: &emitted_lifted_method_fns,
            enum_variant_sets: &enum_variant_sets,
            ret_enum_hint: ret_enum_hint.as_deref(),
            known_consts: &known_const_names,
        };
        let is_lemma = f
            .attrs
            .iter()
            .any(|a| a.name == "verify.lemma" || a.name == "verify.induct");
        let ret_ty = f
            .ret_ty
            .as_ref()
            .map(|rt| render_lean_type_erased(rt, &refined_aliases))
            .unwrap_or_else(|| "Unit".to_string());
        let param_binders: Vec<String> = f
            .params
            .iter()
            .map(|p| {
                format!(
                    "({} : {})",
                    sanitize_lean_ident(&p.name),
                    render_lean_type_erased(&p.ty, &refined_aliases)
                )
            })
            .collect();
        let tp_binders: Vec<String> = f
            .type_params
            .iter()
            .map(|tp| format!("{{{} : Type}}", sanitize_lean_ident(tp)))
            .collect();
        let mut all_binders = tp_binders.clone();
        append_d80_tp_class_binders(f, &mut all_binders);
        all_binders.extend(param_binders.clone());

        let is_self_rec =
            fn_deps[fidx].contains(fn_key) || (!overloaded_names.contains(&f.name) && block_mentions_ident(&f.body, &f.name));
        let emitted_def = can_emit_def[fidx];
        if emitted_def {
            let body_str = render_lean_block_with_ctx(&f.body, false, &render_ctx);
            let has_adt_param = f.params.iter().any(|p| {
                matches!(&p.ty, TypeExpr::Named { name, .. } if enum_names.contains(name))
            });
            if is_self_rec && !has_adt_param {
                let dec_int_param = f.params.iter().rev().find(|p| {
                    matches!(&p.ty, TypeExpr::Named { name, .. } if matches!(name.as_str(), "Int" | "Int64" | "Int32"))
                });
                if let Some(dp) = dec_int_param {
                    let pname = sanitize_lean_ident(&dp.name);
                    if body_str.contains(&format!("({} - 1)", pname)) {
                        lean.push_str(&format!(
                            "def {} {} : {} :=\n  {}\ntermination_by {}.toNat\n\n",
                            fname,
                            all_binders.join(" "),
                            ret_ty,
                            body_str,
                            pname
                        ));
                    } else {
                        lean.push_str(&format!(
                            "partial def {} {} : {} :=\n  {}\n\n",
                            fname,
                            all_binders.join(" "),
                            ret_ty,
                            body_str
                        ));
                    }
                } else {
                    lean.push_str(&format!(
                        "partial def {} {} : {} :=\n  {}\n\n",
                        fname,
                        all_binders.join(" "),
                        ret_ty,
                        body_str
                    ));
                }
            } else {
                lean.push_str(&format!(
                    "def {} {} : {} :=\n  {}\n\n",
                    fname,
                    all_binders.join(" "),
                    ret_ty,
                    body_str
                ));
            }
        }

        let fn_is_pure = f.is_pure || inferred_pure_fns.contains(&f.name);
        if !emitted_def && !is_lemma {
            let loop_dctx = CallDepCtx {
                known_globals: &known_globals,
                overloaded: &overloaded_names,
                layout: Some(&layout),
                local_types: &fn_local_types,
                record_field_types: &record_field_types,
                repr_tag_fns: &emitted_repr_tag_fns,
                repr_from_tag_fns: &emitted_repr_from_tag_fns,
                lifted_method_fns: &emitted_lifted_method_fns,
            };
            if loops::try_emit_loop_invariant_theorems(
                f,
                fn_key,
                &fname,
                fn_is_pure,
                &all_binders,
                &refined_aliases,
                &domain_resolver,
                &scalar_int_consts,
                &const_deps,
                &pure_callees,
                &ctx.inferred_loop_invariants,
                &render_ctx,
                &loop_dctx,
                &fn_index,
                &can_emit_def,
                &mut lean,
                &mut obligations,
            ) {
                continue;
            }
        }

        if !emitted_def && !is_lemma && f.params.iter().any(|p| p.is_inout) {
            let inout_dctx = CallDepCtx {
                known_globals: &known_globals,
                overloaded: &overloaded_names,
                layout: Some(&layout),
                local_types: &fn_local_types,
                record_field_types: &record_field_types,
                repr_tag_fns: &emitted_repr_tag_fns,
                repr_from_tag_fns: &emitted_repr_from_tag_fns,
                lifted_method_fns: &emitted_lifted_method_fns,
            };
            match inout_proj::try_emit_single_inout_projection(
                f,
                fn_key,
                &fname,
                &all_binders,
                &records_by_name,
                &refined_aliases,
                &domain_resolver,
                &scalar_int_consts,
                &const_deps,
                &pure_callees,
                &fn_index,
                &can_emit_def,
                &render_ctx,
                &inout_dctx,
                &record_field_types,
                &emitted_repr_tag_fns,
                &mut lean,
                &mut obligations,
            ) {
                Ok(()) => {}
                Err(reason) => {
                    lean.push_str(&format!(
                        "-- Single-inout Lean 4 projection refused fail-closed for `{}`: {} (verified by Taut L0/L1)\n\n",
                        f.name, reason
                    ));
                }
            }
            continue;
        }

        let fn_post_local_types = build_fn_post_local_types(
            f,
            &record_field_types,
            &emitted_repr_tag_fns,
            Some(&fn_ret_types),
        );
        let post_render_ctx = LeanRenderCtx {
            local_types: &fn_post_local_types,
            ..render_ctx
        };
        let mut spec_locals: BTreeSet<String> = f.params.iter().map(|p| p.name.clone()).collect();
        spec_locals.insert("result".to_string());
        spec_locals.insert(fn_key.clone());
        let spec_dctx = CallDepCtx {
            known_globals: &known_globals,
            overloaded: &overloaded_names,
            layout: Some(&layout),
            local_types: &fn_post_local_types,
            record_field_types: &record_field_types,
            repr_tag_fns: &repr_tag_fns,
            repr_from_tag_fns: &repr_from_tag_fns,
            lifted_method_fns: &lifted_method_fns,
        };
        let mut fn_verified_ensures: Vec<(String, &Expr)> = Vec::new();
        let ret_ref_expr: Option<Expr> = if emitted_def && !is_lemma {
            f.ret_ty
                .as_ref()
                .map(|rt| domain_resolver.resolve(rt))
                .and_then(|rdom| build_ret_refinement_expr(&rdom, f.span))
        } else {
            None
        };
        let mut goal_items: Vec<(Option<usize>, &Expr)> = f
            .ensures
            .iter()
            .enumerate()
            .map(|(i, e)| (Some(i), e))
            .collect();
        if let Some(ref rre) = ret_ref_expr {
            goal_items.push((None, rre));
        }
        for (eidx_opt, ens) in goal_items {
            let obl_suffix = match eidx_opt {
                Some(i) => format!("ensures_{}", i),
                None => "ret_refinement".to_string(),
            };
            if !emitted_def && expr_mentions_ident(ens, "result") && !is_lemma {
                lean.push_str(&format!(
                    "-- Imperative/loop obligation `{}::{}` verified by Taut L0/L1 Hoare verifier (not exported as unconstrained result theorem)\n\n",
                    f.name, obl_suffix
                ));
                continue;
            }
            let mut spec_deps = BTreeSet::new();
            let reqs_ok = f
                .requires
                .iter()
                .all(|r| collect_expr_call_deps(r, &spec_dctx, &spec_locals, &mut spec_deps));
            let cb_ok = f.params.iter().all(|p| {
                let Some(cb) = pure_norm::resolve_param_fn_callback(p, &domain_resolver) else {
                    return true;
                };
                let mut cb_locals = spec_locals.clone();
                for (j, _) in cb.arg_types.iter().enumerate() {
                    let an = cb
                        .contract
                        .param_names
                        .get(j)
                        .and_then(|o| o.clone())
                        .unwrap_or_else(|| format!("_cb_arg_{}", j));
                    cb_locals.insert(an);
                }
                cb.contract
                    .requires
                    .iter()
                    .all(|r| collect_expr_call_deps(r, &spec_dctx, &cb_locals, &mut spec_deps))
                    && cb
                        .contract
                        .ensures
                        .iter()
                        .all(|e| collect_expr_call_deps(e, &spec_dctx, &cb_locals, &mut spec_deps))
            });
            let ens_ok = collect_expr_call_deps(ens, &spec_dctx, &spec_locals, &mut spec_deps);
            let callees_emitted = spec_deps
                .iter()
                .all(|dep| fn_index.get(dep).is_some_and(|&di| can_emit_def[di]));
            if !reqs_ok || !cb_ok || !ens_ok || !callees_emitted {
                lean.push_str(&format!(
                    "-- Obligation `{}::{}` references an unexported pure callee/method (skipped fail-closed; verified by Taut L0/L1)\n\n",
                    f.name, obl_suffix
                ));
                continue;
            }
            let obl_id = format!("{}::{}", fn_key, obl_suffix);
            let thm_name = format!(
                "taut_obl_{}_{}",
                sanitize_lean_ident_raw(fn_key),
                obl_suffix
            );
            let mut thm_binders = tp_binders.clone();
            append_d80_tp_class_binders(f, &mut thm_binders);
            thm_binders.extend(param_binders.clone());
            if expr_uses_old_recursive(ens) {
                for p in &f.params {
                    if p.is_inout {
                        thm_binders.push(format!(
                            "({}_old : {})",
                            sanitize_lean_ident_raw(&p.name),
                            render_lean_type_erased(&p.ty, &refined_aliases)
                        ));
                    }
                }
            }
            let result_expr = if emitted_def {
                let pargs: Vec<String> = f
                    .params
                    .iter()
                    .map(|p| sanitize_lean_ident(&p.name))
                    .collect();
                if pargs.is_empty() {
                    fname.clone()
                } else {
                    format!("({} {})", fname, pargs.join(" "))
                }
            } else {
                thm_binders.push(format!("(result : {})", ret_ty));
                "result".to_string()
            };

            let mut hyps = Vec::new();
            for p in &f.params {
                let pname_raw = sanitize_lean_ident_raw(&p.name);
                let pname_lean = sanitize_lean_ident(&p.name);
                let pdom = domain_resolver.resolve(&p.ty);
                if let Some(alias_prop) =
                    render_domain_alias_prop(&pdom, &p.name, &pname_lean, &render_ctx)
                {
                    hyps.push(format!("(h_alias_{} : {})", pname_raw, alias_prop));
                }
                if let TypeExpr::Named { name: rnm, .. } = &pdom.base_ty
                    && let Some(rec) = records_by_name
                        .get(rnm.as_str())
                        .or_else(|| records_by_name.get(rnm.rsplit('.').next().unwrap_or(rnm.as_str())))
                    && record_has_inv(rec)
                {
                    let rsan = sanitize_lean_ident(rnm.rsplit('.').next().unwrap_or(rnm.as_str()));
                    hyps.push(format!("(h_inv_{} : {}.inv {})", pname_raw, rsan, pname_lean));
                }
                if let Some(ed) = pdom.elem_domain.as_deref()
                    && let Some(elem_prop) =
                        render_domain_elem_prop(ed, &p.name, "k_idx", &render_ctx)
                {
                    hyps.push(format!(
                        "(h_elem_{} : ∀ (k_idx : Int), (0 ≤ k_idx ∧ k_idx < (Int.ofNat ({}).length)) → {})",
                        pname_raw, pname_lean, elem_prop
                    ));
                }
                if let Some(pred) = &p.predicate {
                    let ref_prop = render_param_inline_ref_prop(
                        &pdom,
                        pred,
                        &p.name,
                        &pname_lean,
                        &render_ctx,
                    );
                    hyps.push(format!("(h_ref_{} : {})", pname_raw, ref_prop));
                }
                if let Some(cb) = pure_norm::resolve_param_fn_callback(p, &domain_resolver)
                    && let Some(cb_prop) = pure_norm::render_param_callback_contract_prop(
                        &cb,
                        &refined_aliases,
                        &domain_resolver,
                        &render_ctx,
                    )
                {
                    hyps.push(format!("(h_cb_{} : {})", pname_raw, cb_prop));
                }
            }
            for (ridx, req) in f.requires.iter().enumerate() {
                hyps.push(format!(
                    "(h_req_{} : {})",
                    ridx,
                    render_lean_expr_with_ctx(req, true, &render_ctx)
                ));
            }
            let raw_goal = render_lean_expr_with_ctx(ens, true, &post_render_ctx);
            let goal = if emitted_def {
                format!("(let result := {}; {})", result_expr, raw_goal)
            } else {
                raw_goal
            };
            let binder_str = {
                let mut b = thm_binders;
                b.extend(hyps);
                b.join(" ")
            };
            let statement = format!("theorem {} {} : {}", thm_name, binder_str, goal);
            let stmt_sha = sha256_hex(&statement);
            let kind = if f.is_verify_law() {
                "trait_law"
            } else if eidx_opt.is_none() {
                "ret_refinement"
            } else if is_lemma {
                "lemma"
            } else {
                "ensures"
            };
            let synth_proof = synthesize_lean4_proof(
                f,
                ens,
                &fname,
                emitted_def,
                is_self_rec,
                &refined_aliases,
                &domain_resolver,
                &scalar_int_consts,
                &const_deps,
                &repr_tag_fns,
                &pure_callees,
                &post_render_ctx,
            );
            // Implicit `ret_refinement` obligations (auto-synthesized from refined return types
            // like `UInt16` / `NonNegative[T]`) must NEVER inject an unproved `sorry` into
            // `TautSpec.lean` when no Lean 4 auto-tactic exists (the refinement is already
            // discharged by Taut's L0/L1 verifier). Explicit `ensures` / `lemma` clauses keep
            // strict fail-closed emission.
            if eidx_opt.is_none()
                && synth_proof
                    .as_deref()
                    .is_none_or(|p| p.contains("sorry"))
            {
                lean.push_str(&format!(
                    "-- Implicit return refinement `{}` verified by Taut L0/L1 (no Lean 4 auto-tactic; omitted without sorry)\n\n",
                    obl_id
                ));
                continue;
            }
            let proof_body = synth_proof.unwrap_or_else(|| "by\n  sorry".to_string());
            if let Some(i) = eidx_opt
                && !proof_body.contains("sorry")
            {
                fn_verified_ensures.push((thm_name.clone(), &f.ensures[i]));
            }
            lean.push_str(&format!(
                "-- Taut Obligation: {} [{}] sha256={}\n{} := {}\n\n",
                obl_id,
                kind,
                &stmt_sha[..16],
                statement,
                proof_body
            ));
            obligations.push(Lean4ObligationEntry {
                obligation_id: obl_id,
                fn_name: f.name.clone(),
                kind: kind.to_string(),
                lean_theorem_name: thm_name,
                lean_statement: statement,
                statement_sha256: stmt_sha,
            });
        }
        if emitted_def && !is_self_rec && f.type_params.is_empty() {
            let info = PureCalleeInfo {
                fn_decl: f,
                lean_name: fname.clone(),
                verified_ensures: fn_verified_ensures,
            };
            pure_callees.insert(
                fn_key.clone(),
                PureCalleeInfo {
                    fn_decl: info.fn_decl,
                    lean_name: info.lean_name.clone(),
                    verified_ensures: info.verified_ensures.clone(),
                },
            );
            if !overloaded_names.contains(&f.name) && f.name != *fn_key {
                pure_callees.insert(f.name.clone(), info);
            }
        }
    }

    let _ = known_records;
    lean.push_str(&format!("end {}\n", mod_ident));

    // DEF-61: Scan BOTH AST and all actually-emitted Lean 4 `def`/theorem bodies so helper
    // `def`s using bitwise/bytes ops NEVER fail with `Unknown identifier 'tautBand'`.
    let needs_bytes_prelude = ast_needs_bytes_prelude || rendered_lean_uses_bytes_prelude(&lean);
    let needs_bitwise_prelude =
        needs_bytes_prelude || ast_needs_bitwise_prelude || rendered_lean_uses_bitwise_prelude(&lean);
    let mut full_lean = String::with_capacity(lean.len() + 4096);
    full_lean.push_str(&format!(
        "-- Auto-generated by Taut Lean 4 Bridge ({})\n",
        LEAN4_BRIDGE_FORMAT
    ));
    full_lean.push_str("-- Standalone zero-Mathlib Lean 4 formal specification & proof obligations.\n");
    full_lean.push_str("set_option linter.unusedVariables false\n");
    full_lean.push_str("set_option linter.unusedSimpArgs false\n\n");
    full_lean.push_str(&format!("namespace {}\n\n", mod_ident));
    full_lean.push_str(LEAN4_CORE_PRELUDE);
    if lean.contains("tautSet") || lean.contains("tautIdx_append_") || lean.contains("tautListView") {
        full_lean.push_str(LEAN4_SLICE_SET_PRELUDE);
    }
    if needs_bitwise_prelude {
        full_lean.push_str(LEAN4_BITWISE_PRELUDE);
    }
    if needs_bytes_prelude {
        full_lean.push_str(LEAN4_BYTES_PRELUDE);
    }
    if lean.contains("tautFloat")
        || lean.contains("TautUnsignedInt")
        || lean.contains("TautEq")
        || lean.contains("TautOrd")
        || lean.contains("TautBounded")
    {
        full_lean.push_str(LEAN4_D80_PRELUDE);
    }
    full_lean.push_str(&lean);

    let manifest = Lean4Manifest {
        format: LEAN4_BRIDGE_FORMAT.to_string(),
        module_name: mod_ident,
        spec_file: "TautSpec.lean".to_string(),
        obligations,
    };
    Lean4ExportOutput {
        lean_source: full_lean,
        manifest,
    }
}

struct IdentRefCollector<'a>(&'a mut BTreeSet<String>);

impl<'ast> AstVisitor<'ast> for IdentRefCollector<'_> {
    fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
    fn visit_pattern(&mut self, _: &'ast Pattern) {}
    fn visit_expr(&mut self, expr: &'ast Expr) {
        if let ExprKind::Ident(s) = &expr.kind {
            self.0.insert(s.clone());
            if let Some(short) = s.rsplit('.').next() {
                self.0.insert(short.to_string());
            }
        }
        walk_expr(self, expr);
    }
}

fn collect_all_ident_refs_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    IdentRefCollector(out).visit_expr(expr);
}

fn collect_all_ident_refs_block(blk: &Block, out: &mut BTreeSet<String>) {
    IdentRefCollector(out).visit_block(blk);
}

/// Exports single-source `TautSpec.lean` + `namespace TautObligation` for `@verify.lean(...)`
/// functions (cone-scoped to `target_fns` when `Some`, or all `@verify.lean` functions when `None`).
pub(super) fn export_verify_lean_bridge_spec(
    program: &Program,
    module_name: &str,
    target_fns: Option<&BTreeSet<String>>,
) -> bridge::Lean4BridgeSpecOutput {
    let mod_ident = sanitize_lean_ident(module_name);
    let is_imported_std_fid = |fid: u32| -> bool {
        program.source_files.get(fid as usize).is_some_and(|sf| {
            let norm = sf.replace('\\', "/");
            norm.starts_with("std/") || norm.contains("/std/")
        }) && program.source_files.len() > 1
            && fid != 0
    };
    let refined_aliases = build_refined_alias_map(program);
    let domain_resolver = TypeDomainResolver::from_program(program);
    let distinct_types = build_distinct_type_set(program);
    let layout = LayoutEngine::from_program(program);

    // Collect `extern "C"` and `unsafe` symbols across the entire program for fail-closed checking.
    let mut extern_fn_names: BTreeSet<String> = BTreeSet::new();
    let mut unsafe_fn_names: BTreeSet<String> = BTreeSet::new();
    for item in &program.items {
        match item {
            Item::ExternFn(ef) => {
                extern_fn_names.insert(ef.name.clone());
            }
            Item::Fn(f) => {
                if f.is_unsafe || block_has_unsafe_or_raw_ptr(&f.body) {
                    unsafe_fn_names.insert(f.name.clone());
                }
            }
            Item::Impl(imp) => {
                for m in &imp.methods {
                    if m.is_unsafe || block_has_unsafe_or_raw_ptr(&m.body) {
                        unsafe_fn_names.insert(m.name.clone());
                    }
                }
            }
            _ => {}
        }
    }

    let inferred_pure_fns = crate::purity::infer_private_pure_fns(program);
    let empty_l3 = BTreeSet::new();
    let (mut fn_entries, overloaded_names) =
        pkg_export::collect_package_export_fns(program, &empty_l3, &is_imported_std_fid);
    for entry in &mut fn_entries {
        let f = &mut entry.decl;
        if (f.is_pure || inferred_pure_fns.contains(&f.name))
            && f.params.iter().all(|p| !p.is_inout)
            && let Some(norm_body) = pure_norm::normalize_pure_early_returns(&f.body)
        {
            f.body = norm_body;
        }
    }
    let fn_list: Vec<&FnDecl> = fn_entries.iter().map(|e| &e.decl).collect();
    let fn_keys: Vec<String> = fn_entries.iter().map(|e| e.key.clone()).collect();
    let fn_index: BTreeMap<String, usize> = fn_keys
        .iter()
        .enumerate()
        .map(|(idx, k)| (k.clone(), idx))
        .collect();
    let fn_by_raw_name: BTreeMap<String, Vec<usize>> = {
        let mut m: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        for (idx, f) in fn_list.iter().enumerate() {
            m.entry(f.name.clone()).or_default().push(idx);
        }
        m
    };

    let mut enum_names: BTreeSet<String> = BTreeSet::new();
    let mut known_globals: BTreeSet<String> = BTreeSet::new();
    for d in &distinct_types {
        known_globals.insert(d.clone());
    }
    for item in &program.items {
        if let Item::Enum(en) = item {
            enum_names.insert(en.name.clone());
            known_globals.insert(en.name.clone());
            for v in &en.variants {
                known_globals.insert(v.name.clone());
                known_globals.insert(format!("{}.{}", en.name, v.name));
            }
        }
        if let Item::Bitfield(bf) = item {
            let short_bf = bf.name.rsplit('.').next().unwrap_or(bf.name.as_str());
            known_globals.insert(bf.name.clone());
            known_globals.insert(short_bf.to_string());
        }
        if let Item::Const(c) = item
            && !c.is_mutable_static()
        {
            let short_c = c.name.rsplit('.').next().unwrap_or(c.name.as_str());
            known_globals.insert(c.name.clone());
            known_globals.insert(short_c.to_string());
        }
    }

    // Identify root `@verify.lean` function indices.
    let root_indices: Vec<usize> = (0..fn_list.len())
        .filter(|&i| {
            if let Some(targets) = target_fns {
                targets.contains(&fn_list[i].name) || targets.contains(&fn_keys[i])
            } else {
                bridge::has_verify_lean_attr(fn_list[i])
            }
        })
        .collect();

    let repr_tag_fns = build_repr_tag_fn_map(program, &fn_keys);
    let repr_from_tag_fns = build_repr_from_tag_fn_map(program, &fn_keys);
    let lifted_method_fns = build_lifted_method_fn_map(program, &fn_keys);
    let record_field_types = build_record_field_type_map(program);
    let fn_ret_types = build_fn_ret_type_map(program);

    // Collect raw ident references per function (body + requires + ensures) for transitive cone BFS
    // and unsafe/extern detection.
    let mut raw_refs: Vec<BTreeSet<String>> = vec![BTreeSet::new(); fn_list.len()];
    let mut fn_deps: Vec<BTreeSet<String>> = vec![BTreeSet::new(); fn_list.len()];
    let mut can_emit_def: Vec<bool> = vec![false; fn_list.len()];
    for (i, f) in fn_list.iter().enumerate() {
        collect_all_ident_refs_block(&f.body, &mut raw_refs[i]);
        for r in &f.requires {
            collect_all_ident_refs_expr(r, &mut raw_refs[i]);
        }
        for e in &f.ensures {
            collect_all_ident_refs_expr(e, &mut raw_refs[i]);
        }
        let is_target_root = root_indices.contains(&i);
        let base_ok = (f.is_pure || inferred_pure_fns.contains(&f.name) || is_target_root)
            && !f.is_unsafe
            && !block_has_unsafe_or_raw_ptr(&f.body)
            && f.params.iter().all(|p| !p.is_inout)
            && is_simple_pure_body(&f.body);
        if !base_ok {
            continue;
        }
        let mut locals: BTreeSet<String> = f.params.iter().map(|p| p.name.clone()).collect();
        locals.insert(fn_keys[i].clone());
        let fn_local_types =
            build_fn_local_types(f, &record_field_types, &repr_tag_fns, Some(&fn_ret_types));
        let dctx = CallDepCtx {
            known_globals: &known_globals,
            overloaded: &overloaded_names,
            layout: Some(&layout),
            local_types: &fn_local_types,
            record_field_types: &record_field_types,
            repr_tag_fns: &repr_tag_fns,
            repr_from_tag_fns: &repr_from_tag_fns,
            lifted_method_fns: &lifted_method_fns,
        };
        let mut deps = BTreeSet::new();
        if collect_block_call_deps(&f.body, &dctx, &locals, &mut deps) {
            // Also record pure callees mentioned in `requires`/`ensures` as cone dependencies.
            let mut spec_locals = locals.clone();
            spec_locals.insert("result".to_string());
            for r in &f.requires {
                let _ = collect_expr_call_deps(r, &dctx, &spec_locals, &mut deps);
            }
            for e in &f.ensures {
                let _ = collect_expr_call_deps(e, &dctx, &spec_locals, &mut deps);
            }
            fn_deps[i] = deps;
            can_emit_def[i] = true;
        }
    }
    loop {
        let mut changed = false;
        for i in 0..fn_list.len() {
            if !can_emit_def[i] {
                continue;
            }
            for dep in &fn_deps[i] {
                let dep_ok = fn_index.get(dep).is_some_and(|&di| can_emit_def[di]);
                if !dep_ok {
                    can_emit_def[i] = false;
                    changed = true;
                    break;
                }
            }
        }
        if !changed {
            break;
        }
    }

    // BFS transitive cone & per-root unsafe/extern audit.
    let mut cone_indices: BTreeSet<usize> = BTreeSet::new();
    let mut root_unsafe_reason: BTreeMap<usize, String> = BTreeMap::new();
    for &root in &root_indices {
        let mut visited: BTreeSet<usize> = BTreeSet::new();
        let mut queue: std::collections::VecDeque<usize> = std::collections::VecDeque::new();
        visited.insert(root);
        queue.push_back(root);
        while let Some(u) = queue.pop_front() {
            cone_indices.insert(u);
            if fn_list[u].is_unsafe || block_has_unsafe_or_raw_ptr(&fn_list[u].body) {
                root_unsafe_reason.entry(root).or_insert_with(|| {
                    format!(
                        "`{}` contains `unsafe` or raw pointer operations",
                        fn_list[u].name
                    )
                });
            }
            for rname in &raw_refs[u] {
                if extern_fn_names.contains(rname) {
                    root_unsafe_reason.entry(root).or_insert_with(|| {
                        format!(
                            "transitively references `extern \"C\"` function `{}`",
                            rname
                        )
                    });
                }
                if unsafe_fn_names.contains(rname) {
                    root_unsafe_reason.entry(root).or_insert_with(|| {
                        format!(
                            "transitively depends on `unsafe` function `{}`",
                            rname
                        )
                    });
                }
                if let Some(&di) = fn_index.get(rname)
                    && visited.insert(di)
                {
                    queue.push_back(di);
                }
                if let Some(cands) = fn_by_raw_name.get(rname) {
                    for &di in cands {
                        if visited.insert(di) {
                            queue.push_back(di);
                        }
                    }
                }
            }
            for dep in &fn_deps[u] {
                if let Some(&di) = fn_index.get(dep)
                    && visited.insert(di)
                {
                    queue.push_back(di);
                }
            }
        }
    }

    // Build cone-only entries so unrelated types/consts/fns never perturb `TautSpec.lean` or `vc_key`.
    let cone_entries: Vec<pkg_export::ExportFnEntry> = cone_indices
        .iter()
        .map(|&i| pkg_export::ExportFnEntry {
            key: fn_entries[i].key.clone(),
            decl: fn_entries[i].decl.clone(),
        })
        .collect();
    let cone_ident_refs: BTreeSet<String> = cone_indices
        .iter()
        .flat_map(|&i| raw_refs[i].iter().cloned())
        .collect();
    let needed_types =
        pkg_export::collect_referenced_type_closure(program, &cone_entries, &|_| true);
    let should_emit_type = |name: &str| -> bool {
        pkg_export::type_in_closure(name, &needed_types)
            && !pkg_export::is_lean4_prelude_builtin_type(name)
    };

    let ast_needs_bytes_prelude = cone_entries.iter().any(|e| {
        block_uses_bytes_codec(&e.decl.body)
            || e.decl.requires.iter().any(expr_uses_bytes_codec)
            || e.decl.ensures.iter().any(expr_uses_bytes_codec)
    });
    let ast_needs_bitwise_prelude = ast_needs_bytes_prelude
        || program
            .items
            .iter()
            .any(|it| matches!(it, Item::Bitfield(bf) if should_emit_type(&bf.name)))
        || cone_entries.iter().any(|e| {
            block_uses_bitwise(&e.decl.body)
                || e.decl.requires.iter().any(expr_uses_bitwise)
                || e.decl.ensures.iter().any(expr_uses_bitwise)
        });

    let mut lean = String::with_capacity(4096);

    let mut emitted_types: BTreeSet<String> = BTreeSet::new();

    // 1. Referenced scalar constants
    let empty_bridge_locals = BTreeMap::new();
    let bridge_enum_variant_sets = build_enum_variant_sets(program);
    let mut bridge_known_consts: BTreeSet<String> = BTreeSet::new();
    for item in &program.items {
        if let Item::Const(c) = item {
            let short_c = c.name.rsplit('.').next().unwrap_or(c.name.as_str());
            let used = cone_ident_refs.contains(&c.name)
                || cone_ident_refs.contains(short_c)
                || pkg_export::type_in_closure(&c.name, &needed_types);
            if c.is_mutable_static()
                || !used
                || !emitted_types.insert(format!("const::{}", short_c))
            {
                continue;
            }
            let cname = sanitize_lean_ident(short_c);
            let cty = render_lean_type_erased(&c.ty, &refined_aliases);
            if matches!(cty.as_str(), "Int" | "Bool" | "String") {
                bridge_known_consts.insert(short_c.to_string());
                let bridge_const_ctx = LeanRenderCtx {
                    overloaded: &overloaded_names,
                    distinct_types: &distinct_types,
                    layout: Some(&layout),
                    local_types: &empty_bridge_locals,
                    record_field_types: &record_field_types,
                    fn_ret_types: &fn_ret_types,
                    repr_tag_fns: &repr_tag_fns,
                    repr_from_tag_fns: &repr_from_tag_fns,
                    lifted_method_fns: &lifted_method_fns,
                    enum_variant_sets: &bridge_enum_variant_sets,
                    ret_enum_hint: None,
                    known_consts: &bridge_known_consts,
                };
                lean.push_str(&format!(
                    "def {} : {} := {}\n",
                    cname,
                    cty,
                    render_lean_expr_with_ctx(&c.value, false, &bridge_const_ctx)
                ));
            }
        }
    }

    // 2. Type aliases (scalar first, nominal deferred until after enums/records)
    let mut deferred_aliases: Vec<&TypeAliasDecl> = Vec::new();
    let emit_type_alias = |ta: &TypeAliasDecl, out: &mut String| {
        let short_ta = ta.name.rsplit('.').next().unwrap_or(ta.name.as_str());
        let tname = sanitize_lean_ident(short_ta);
        let tps = if ta.type_params.is_empty() {
            String::new()
        } else {
            format!(
                " {}",
                ta.type_params
                    .iter()
                    .map(|tp| format!("({} : Type)", sanitize_lean_ident(tp)))
                    .collect::<Vec<_>>()
                    .join(" ")
            )
        };
        let base_ty = render_lean_type_erased(&ta.base, &refined_aliases);
        out.push_str(&format!("abbrev {}{} := {}\n", tname, tps, base_ty));
        if let Some(pred) = &ta.predicate
            && ta.type_params.is_empty()
        {
            let mut ta_locals = BTreeMap::new();
            if let Some(bt) = short_named_type(&ta.base) {
                ta_locals.insert("self".to_string(), bt);
            }
            let ta_ctx = LeanRenderCtx {
                overloaded: &overloaded_names,
                distinct_types: &distinct_types,
                layout: Some(&layout),
                local_types: &ta_locals,
                record_field_types: &record_field_types,
                fn_ret_types: &fn_ret_types,
                repr_tag_fns: &repr_tag_fns,
                repr_from_tag_fns: &repr_from_tag_fns,
                lifted_method_fns: &lifted_method_fns,
                enum_variant_sets: &bridge_enum_variant_sets,
                ret_enum_hint: None,
                known_consts: &bridge_known_consts,
            };
            let ta_dom = domain_resolver.resolve(&TypeExpr::Named {
                name: ta.name.clone(),
                version: None,
                args: Vec::new(),
                span: ta.span,
            });
            let p_str = render_domain_alias_prop(&ta_dom, "self", "self", &ta_ctx)
                .unwrap_or_else(|| render_lean_expr_with_ctx(pred, true, &ta_ctx));
            let pred_tps = if ta.type_params.is_empty() {
                String::new()
            } else {
                format!(
                    " {}",
                    ta.type_params
                        .iter()
                        .map(|tp| format!("{{{} : Type}}", sanitize_lean_ident(tp)))
                        .collect::<Vec<_>>()
                        .join(" ")
                )
            };
            out.push_str(&format!(
                "def {}.pred{} (self : {}) : Prop := {}\n",
                tname, pred_tps, base_ty, p_str
            ));
        }
    };
    for item in &program.items {
        if let Item::TypeAlias(ta) = item {
            let short_ta = ta.name.rsplit('.').next().unwrap_or(ta.name.as_str());
            if !should_emit_type(&ta.name) || !emitted_types.insert(short_ta.to_string()) {
                continue;
            }
            let base_ty = render_lean_type_erased(&ta.base, &refined_aliases);
            if matches!(
                base_ty.as_str(),
                "Int" | "Bool" | "Float" | "String" | "Bytes" | "Unit"
            ) {
                emit_type_alias(ta, &mut lean);
            } else {
                deferred_aliases.push(ta);
            }
        }
    }
    lean.push('\n');

    // 3. Referenced Enums
    for item in &program.items {
        if let Item::Enum(en) = item {
            let short_en = en.name.rsplit('.').next().unwrap_or(en.name.as_str());
            if !should_emit_type(&en.name) || !emitted_types.insert(short_en.to_string()) {
                continue;
            }
            let ename = sanitize_lean_ident(short_en);
            let tps = if en.type_params.is_empty() {
                String::new()
            } else {
                format!(
                    " {}",
                    en.type_params
                        .iter()
                        .map(|tp| format!("({} : Type)", sanitize_lean_ident(tp)))
                        .collect::<Vec<_>>()
                        .join(" ")
                )
            };
            let ret_app = if en.type_params.is_empty() {
                ename.clone()
            } else {
                format!(
                    "{} {}",
                    ename,
                    en.type_params
                        .iter()
                        .map(|tp| sanitize_lean_ident(tp))
                        .collect::<Vec<_>>()
                        .join(" ")
                )
            };
            lean.push_str(&format!("inductive {}{} where\n", ename, tps));
            for v in &en.variants {
                let vname = sanitize_lean_ident(&v.name);
                if v.fields.is_empty() {
                    lean.push_str(&format!("  | {} : {}\n", vname, ret_app));
                } else {
                    let ptys: Vec<String> = v
                        .fields
                        .iter()
                        .map(|fld| render_lean_type_erased(&fld.ty, &refined_aliases))
                        .collect();
                    lean.push_str(&format!(
                        "  | {} : {} → {}\n",
                        vname,
                        ptys.join(" → "),
                        ret_app
                    ));
                }
            }
            lean.push_str(&format!("open {}\n\n", ename));
        }
    }

    // 4. Referenced Records (topologically ordered)
    let mut rec_list: Vec<&RecordDecl> = Vec::new();
    let mut rec_index: BTreeMap<String, usize> = BTreeMap::new();
    for item in &program.items {
        if let Item::Record(rec) = item {
            let short_rec = rec.name.rsplit('.').next().unwrap_or(rec.name.as_str());
            if !should_emit_type(&rec.name) || !emitted_types.insert(short_rec.to_string()) {
                continue;
            }
            let idx = rec_list.len();
            rec_index.insert(rec.name.clone(), idx);
            rec_index.insert(short_rec.to_string(), idx);
            rec_list.push(rec);
        }
    }
    let rec_edges: Vec<Vec<usize>> = rec_list
        .iter()
        .enumerate()
        .map(|(i, rec)| {
            let mut refs = BTreeSet::new();
            for fld in &rec.fields {
                collect_type_named_refs(&fld.ty, &mut refs);
            }
            let mut resolved = refs.clone();
            for r in &refs {
                if let Some(entry) = refined_aliases.get(r) {
                    collect_type_named_refs(&entry.base, &mut resolved);
                }
            }
            resolved
                .iter()
                .filter_map(|r| rec_index.get(r).copied())
                .filter(|&dep| dep != i)
                .collect()
        })
        .collect();
    for ridx in topo_sort_indices(rec_list.len(), &rec_edges) {
        let rec = rec_list[ridx];
        let short_rec = rec.name.rsplit('.').next().unwrap_or(rec.name.as_str());
        let rname = sanitize_lean_ident(short_rec);
        let tps = if rec.type_params.is_empty() {
            String::new()
        } else {
            format!(
                " {}",
                rec.type_params
                    .iter()
                    .map(|tp| format!("({} : Type)", sanitize_lean_ident(tp)))
                    .collect::<Vec<_>>()
                    .join(" ")
            )
        };
        lean.push_str(&format!("structure {}{} where\n", rname, tps));
        for fld in &rec.fields {
            lean.push_str(&format!(
                "  {} : {}\n",
                sanitize_lean_ident(&fld.name),
                render_lean_type_erased(&fld.ty, &refined_aliases)
            ));
        }
        lean.push('\n');
    }
    if program.items.iter().any(|it| matches!(it, Item::Bitfield(_))) {
        let bf_eng = taut_syntax::layout::LayoutEngine::from_program(program);
        for item in &program.items {
            if let Item::Bitfield(bf) = item {
                let short_bf = bf.name.rsplit('.').next().unwrap_or(bf.name.as_str());
                if !should_emit_type(&bf.name) || !emitted_types.insert(short_bf.to_string()) {
                    continue;
                }
                emit_bitfield_lean4(bf, &bf_eng, &mut lean);
            }
        }
    }
    if !deferred_aliases.is_empty() {
        for ta in deferred_aliases {
            emit_type_alias(ta, &mut lean);
        }
        lean.push('\n');
    }

    // 5. Emit pure function defs in topological order within `cone_indices`
    let fn_edges: Vec<Vec<usize>> = (0..fn_list.len())
        .map(|i| {
            if !cone_indices.contains(&i) || !can_emit_def[i] {
                return Vec::new();
            }
            fn_deps[i]
                .iter()
                .filter_map(|d| fn_index.get(d).copied())
                .filter(|&di| di != i && cone_indices.contains(&di) && can_emit_def[di])
                .collect()
        })
        .collect();
    let fn_order = topo_sort_indices(fn_list.len(), &fn_edges);

    let emitted_repr_tag_fns: BTreeMap<String, String> = repr_tag_fns
        .iter()
        .filter(|(_, k)| {
            fn_index
                .get(*k)
                .is_some_and(|&di| cone_indices.contains(&di) && can_emit_def[di])
        })
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    let emitted_repr_from_tag_fns: BTreeMap<String, String> = repr_from_tag_fns
        .iter()
        .filter(|(_, k)| {
            fn_index
                .get(*k)
                .is_some_and(|&di| cone_indices.contains(&di) && can_emit_def[di])
        })
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    let emitted_lifted_method_fns: BTreeMap<(String, String), String> = lifted_method_fns
        .iter()
        .filter(|(_, k)| {
            fn_index
                .get(*k)
                .is_some_and(|&di| cone_indices.contains(&di) && can_emit_def[di])
        })
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();

    for &fidx in &fn_order {
        if !cone_indices.contains(&fidx) || !can_emit_def[fidx] {
            continue;
        }
        let f = fn_list[fidx];
        let fn_key = &fn_keys[fidx];
        let fname = sanitize_lean_ident(fn_key);
        let ret_ty = f
            .ret_ty
            .as_ref()
            .map(|rt| render_lean_type_erased(rt, &refined_aliases))
            .unwrap_or_else(|| "Unit".to_string());
        let mut all_binders: Vec<String> = f
            .type_params
            .iter()
            .map(|tp| format!("{{{} : Type}}", sanitize_lean_ident(tp)))
            .collect();
        append_d80_tp_class_binders(f, &mut all_binders);
        all_binders.extend(f.params.iter().map(|p| {
            format!(
                "({} : {})",
                sanitize_lean_ident(&p.name),
                render_lean_type_erased(&p.ty, &refined_aliases)
            )
        }));
        let fn_local_types = build_fn_local_types(
            f,
            &record_field_types,
            &emitted_repr_tag_fns,
            Some(&fn_ret_types),
        );
        let ret_enum_hint = extract_ret_enum_hint(f.ret_ty.as_ref(), &bridge_enum_variant_sets);
        let bridge_render_ctx = LeanRenderCtx {
            overloaded: &overloaded_names,
            distinct_types: &distinct_types,
            layout: Some(&layout),
            local_types: &fn_local_types,
            record_field_types: &record_field_types,
            fn_ret_types: &fn_ret_types,
            repr_tag_fns: &emitted_repr_tag_fns,
            repr_from_tag_fns: &emitted_repr_from_tag_fns,
            lifted_method_fns: &emitted_lifted_method_fns,
            enum_variant_sets: &bridge_enum_variant_sets,
            ret_enum_hint: ret_enum_hint.as_deref(),
            known_consts: &bridge_known_consts,
        };
        let is_self_rec = fn_deps[fidx].contains(fn_key)
            || (!overloaded_names.contains(&f.name) && block_mentions_ident(&f.body, &f.name));
        let body_str = render_lean_block_with_ctx(&f.body, false, &bridge_render_ctx);
        let has_adt_param = f.params.iter().any(|p| {
            matches!(&p.ty, TypeExpr::Named { name, .. } if enum_names.contains(name))
        });
        if is_self_rec && !has_adt_param {
            let dec_int_param = f.params.iter().rev().find(|p| {
                matches!(&p.ty, TypeExpr::Named { name, .. } if matches!(name.as_str(), "Int" | "Int64" | "Int32"))
            });
            if let Some(dp) = dec_int_param {
                let pname = sanitize_lean_ident(&dp.name);
                if body_str.contains(&format!("({} - 1)", pname)) {
                    lean.push_str(&format!(
                        "def {} {} : {} :=\n  {}\ntermination_by {}.toNat\n\n",
                        fname,
                        all_binders.join(" "),
                        ret_ty,
                        body_str,
                        pname
                    ));
                } else {
                    lean.push_str(&format!(
                        "partial def {} {} : {} :=\n  {}\n\n",
                        fname,
                        all_binders.join(" "),
                        ret_ty,
                        body_str
                    ));
                }
            } else {
                lean.push_str(&format!(
                    "partial def {} {} : {} :=\n  {}\n\n",
                    fname,
                    all_binders.join(" "),
                    ret_ty,
                    body_str
                ));
            }
        } else {
            lean.push_str(&format!(
                "def {} {} : {} :=\n  {}\n\n",
                fname,
                all_binders.join(" "),
                ret_ty,
                body_str
            ));
        }
    }

    lean.push_str(&format!("end {}\n\nopen {}\n\nnamespace TautObligation\n\n", mod_ident, mod_ident));

    // 6. Emit named single-source `TautObligation.<fn>_ensures*` propositions for root functions
    let mut fn_obligations: BTreeMap<String, bridge::Lean4FnObligationInfo> = BTreeMap::new();
    for &fidx in &fn_order {
        if !root_indices.contains(&fidx) {
            continue;
        }
        let f = fn_list[fidx];
        let fn_key = &fn_keys[fidx];
        let fname = sanitize_lean_ident(fn_key);
        let raw_stem = sanitize_lean_ident_raw(fn_key);
        let emitted_def = can_emit_def[fidx];
        let unsafe_reason = root_unsafe_reason.get(&fidx).cloned();
        let has_unsafe_or_extern_dep = unsafe_reason.is_some();

        let mut clause_prop_names = Vec::new();
        let combined_prop_name = format!("{}_ensures", raw_stem);

        if emitted_def && !has_unsafe_or_extern_dep && !f.ensures.is_empty() {
            let fn_local_types = build_fn_local_types(
                f,
                &record_field_types,
                &emitted_repr_tag_fns,
                Some(&fn_ret_types),
            );
            let fn_post_local_types = build_fn_post_local_types(
                f,
                &record_field_types,
                &emitted_repr_tag_fns,
                Some(&fn_ret_types),
            );
            let ret_enum_hint =
                extract_ret_enum_hint(f.ret_ty.as_ref(), &bridge_enum_variant_sets);
            let bridge_render_ctx = LeanRenderCtx {
                overloaded: &overloaded_names,
                distinct_types: &distinct_types,
                layout: Some(&layout),
                local_types: &fn_local_types,
                record_field_types: &record_field_types,
                fn_ret_types: &fn_ret_types,
                repr_tag_fns: &emitted_repr_tag_fns,
                repr_from_tag_fns: &emitted_repr_from_tag_fns,
                lifted_method_fns: &emitted_lifted_method_fns,
                enum_variant_sets: &bridge_enum_variant_sets,
                ret_enum_hint: ret_enum_hint.as_deref(),
                known_consts: &bridge_known_consts,
            };
            let bridge_post_render_ctx = LeanRenderCtx {
                local_types: &fn_post_local_types,
                ..bridge_render_ctx
            };
            let mut forall_binders: Vec<String> = f
                .type_params
                .iter()
                .map(|tp| format!("({} : Type)", sanitize_lean_ident(tp)))
                .collect();
            append_d80_tp_class_binders(f, &mut forall_binders);
            forall_binders.extend(f.params.iter().map(|p| {
                format!(
                    "({} : {})",
                    sanitize_lean_ident(&p.name),
                    render_lean_type_erased(&p.ty, &refined_aliases)
                )
            }));
            let pargs: Vec<String> = f
                .params
                .iter()
                .map(|p| sanitize_lean_ident(&p.name))
                .collect();
            let result_expr = if pargs.is_empty() {
                fname.clone()
            } else {
                format!("({} {})", fname, pargs.join(" "))
            };

            let mut preconds: Vec<String> = Vec::new();
            for p in &f.params {
                let pname_lean = sanitize_lean_ident(&p.name);
                let pdom = domain_resolver.resolve(&p.ty);
                if let Some(alias_prop) =
                    render_domain_alias_prop(&pdom, &p.name, &pname_lean, &bridge_render_ctx)
                {
                    preconds.push(alias_prop);
                } else if p.predicate.is_none()
                    && let Some(mb) = pdom.lean_machine_bounds(&pname_lean)
                {
                    // `@verify.lean` bridge specs emit implication preconditions (never positional
                    // `KeelMetatheory` binders), so bare unsigned/narrow machine scalars and
                    // unrefined nominal wrappers (`type ByteVal = UInt8`) always receive their
                    // exact machine-integer bounds.
                    preconds.push(mb);
                }
                if let Some(ed) = pdom.elem_domain.as_deref()
                    && let Some(elem_prop) =
                        render_domain_elem_prop(ed, &p.name, "k_idx", &bridge_render_ctx)
                {
                    preconds.push(format!(
                        "∀ (k_idx : Int), (0 ≤ k_idx ∧ k_idx < (Int.ofNat ({}).length)) → {}",
                        pname_lean, elem_prop
                    ));
                }
                if let Some(pred) = &p.predicate {
                    preconds.push(render_param_inline_ref_prop(
                        &pdom,
                        pred,
                        &p.name,
                        &pname_lean,
                        &bridge_render_ctx,
                    ));
                }
                if let Some(cb) = pure_norm::resolve_param_fn_callback(p, &domain_resolver)
                    && let Some(cb_prop) = pure_norm::render_param_callback_contract_prop(
                        &cb,
                        &refined_aliases,
                        &domain_resolver,
                        &bridge_render_ctx,
                    )
                {
                    preconds.push(cb_prop);
                }
            }
            for req in &f.requires {
                preconds.push(render_lean_expr_with_ctx(req, true, &bridge_render_ctx));
            }

            for (eidx, ens) in f.ensures.iter().enumerate() {
                let cname = format!("{}_ensures_{}", raw_stem, eidx);
                let raw_goal = render_lean_expr_with_ctx(ens, true, &bridge_post_render_ctx);
                let body_prop = format!("(let result := {}; {})", result_expr, raw_goal);
                let mut full_prop = body_prop;
                for pre in preconds.iter().rev() {
                    full_prop = format!("({}) → {}", pre, full_prop);
                }
                if !forall_binders.is_empty() {
                    full_prop = format!("∀ {}, {}", forall_binders.join(" "), full_prop);
                }
                lean.push_str(&format!("def {} : Prop :=\n  {}\n\n", cname, full_prop));
                clause_prop_names.push(cname);
            }
            let combined_rhs = if clause_prop_names.len() == 1 {
                clause_prop_names[0].clone()
            } else {
                clause_prop_names.join(" ∧ ")
            };
            lean.push_str(&format!(
                "def {} : Prop :=\n  {}\n\n",
                combined_prop_name, combined_rhs
            ));
        }

        let info = bridge::Lean4FnObligationInfo {
            fn_name: f.name.clone(),
            lean_fn_name: fname,
            emitted_def,
            has_unsafe_or_extern_dep,
            unsafe_reason,
            clause_prop_names,
            combined_prop_name,
        };
        fn_obligations.insert(f.name.clone(), info.clone());
        if fn_key != &f.name {
            fn_obligations.insert(fn_key.clone(), info);
        }
    }

    lean.push_str("end TautObligation\n");

    // Emit reducible top-level `taut_obl_<fn>_ensures*` aliases definitionally equal to
    // `TautObligation.<fn>_ensures*` so user Lean proofs may reference either form interchangeably.
    let mut emitted_obl_aliases: BTreeSet<String> = BTreeSet::new();
    let mut alias_block = String::new();
    for info in fn_obligations.values() {
        if !info.emitted_def || info.has_unsafe_or_extern_dep || info.clause_prop_names.is_empty() {
            continue;
        }
        for cname in &info.clause_prop_names {
            if emitted_obl_aliases.insert(cname.clone()) {
                alias_block.push_str(&format!(
                    "abbrev taut_obl_{} : Prop := TautObligation.{}\n",
                    cname, cname
                ));
            }
        }
        if emitted_obl_aliases.insert(info.combined_prop_name.clone()) {
            alias_block.push_str(&format!(
                "abbrev taut_obl_{} : Prop := TautObligation.{}\n",
                info.combined_prop_name, info.combined_prop_name
            ));
        }
    }
    if !alias_block.is_empty() {
        lean.push('\n');
        lean.push_str(&alias_block);
    }

    let needs_bytes_prelude = ast_needs_bytes_prelude || rendered_lean_uses_bytes_prelude(&lean);
    let needs_bitwise_prelude =
        needs_bytes_prelude || ast_needs_bitwise_prelude || rendered_lean_uses_bitwise_prelude(&lean);
    let mut full_lean = String::with_capacity(lean.len() + 4096);
    full_lean.push_str(&format!(
        "-- Taut Lean 4 Single-Source Specification ({})\n",
        LEAN4_BRIDGE_FORMAT
    ));
    full_lean.push_str("set_option linter.unusedVariables false\n");
    full_lean.push_str("set_option linter.unusedSimpArgs false\n\n");
    full_lean.push_str(&format!("namespace {}\n\n", mod_ident));
    full_lean.push_str(LEAN4_CORE_PRELUDE);
    if lean.contains("tautSet") || lean.contains("tautIdx_append_") || lean.contains("tautListView") {
        full_lean.push_str(LEAN4_SLICE_SET_PRELUDE);
    }
    if needs_bitwise_prelude {
        full_lean.push_str(LEAN4_BITWISE_PRELUDE);
    }
    if needs_bytes_prelude {
        full_lean.push_str(LEAN4_BYTES_PRELUDE);
    }
    if lean.contains("tautFloat")
        || lean.contains("TautUnsignedInt")
        || lean.contains("TautEq")
        || lean.contains("TautOrd")
        || lean.contains("TautBounded")
    {
        full_lean.push_str(LEAN4_D80_PRELUDE);
    }
    full_lean.push_str(&lean);

    bridge::Lean4BridgeSpecOutput {
        module_name: mod_ident,
        spec_lean: full_lean,
        fn_obligations,
    }
}

/// Writes `TautSpec.lean` and `lean4_manifest.json` into `out_dir`.
pub fn write_lean4_export_dir(
    out_dir: &Path,
    program: &Program,
    module_name: &str,
) -> Result<Lean4Manifest, String> {
    write_lean4_export_dir_with_context(
        out_dir,
        program,
        module_name,
        &Lean4ExportContext::default(),
    )
}

/// Writes `TautSpec.lean` and `lean4_manifest.json` into `out_dir` using an explicit
/// [`Lean4ExportContext`] (shared inferred purity / verified loop invariants).
pub fn write_lean4_export_dir_with_context(
    out_dir: &Path,
    program: &Program,
    module_name: &str,
    ctx: &Lean4ExportContext,
) -> Result<Lean4Manifest, String> {
    fs::create_dir_all(out_dir)
        .map_err(|e| format!("failed to create `{}`: {}", out_dir.display(), e))?;
    let exported = export_program_to_lean4_with_context(program, module_name, ctx);
    fs::write(
        out_dir.join(&exported.manifest.spec_file),
        &exported.lean_source,
    )
    .map_err(|e| format!("failed to write TautSpec.lean: {}", e))?;
    let json = serde_json::to_string_pretty(&exported.manifest)
        .map_err(|e| format!("failed to serialize lean4_manifest.json: {}", e))?;
    fs::write(out_dir.join("lean4_manifest.json"), json)
        .map_err(|e| format!("failed to write lean4_manifest.json: {}", e))?;
    Ok(exported.manifest)
}

#[cfg(test)]
pub(super) use super::audit::verify_lean4_certificates_dir_inner;
#[cfg(test)]
pub(super) use super::audit::contains_unsound_lean_token;
pub use super::audit::{verify_lean4_certificates_dir, verify_lean4_certificates_dir_with_opts};

